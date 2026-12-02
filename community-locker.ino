#include <algorithm>
#include <Wire.h>
#include <Preferences.h>
#include <Adafruit_GFX.h>
#include <Adafruit_SSD1306.h>
#include <Keypad.h>
#include <esp_random.h>
#include <esp_sleep.h>
#include <driver/gpio.h>
#include <mbedtls/sha256.h>

// --- OLED ---
#define SCREEN_WIDTH 128
#define SCREEN_HEIGHT 64
#define OLED_RES 16
#define OLED_ADDR 0x3C  // Use the address reported by the I2C scanner

// --- Lockers ---
// One latch driver GPIO per locker. All locker state is keyed by index into
// this array. More lockers need a pin here plus a locker-select step in the
// Deposit and Pickup flows (see startSession()).
const uint8_t LATCH_PINS[] = {23};
const uint8_t NUM_LOCKERS = sizeof(LATCH_PINS);
#define PULSE_MS 1000  // How long the latch stays energized on release

// --- IR strobe detector ---
#define IR_PIN 34
#define LED_PIN 2  // On-board blue LED

const uint32_t MIN_PERIOD_MS = 67;   // 15 Hz
const uint32_t MAX_PERIOD_MS = 200;  // 5 Hz

// Thresholds in 12-bit ADC counts. Tuned on a XIAO ESP32-S3; retune here.
const int THR_IDLE = 360;    // First pulse must clear this
const int THR_LOCKED = 110;  // Lower threshold once an in-band pulse train is found
const int HYST_AC = 90;

const uint32_t REFRACTORY_MS = 35;  // Ignore re-triggers within one pulse
const uint8_t REQUIRED_VALID_INTERVALS = 2;
const uint32_t LED_HOLD_MS = 300;
const bool PRINT_RAW = false;       // true: stream sample/baseline/ac for tuning

// --- Night IR monitoring ---
const uint32_t CHECK_INTERVAL = 60UL * 60 * 1000;  // ms between timer wakes
const uint32_t IR_WINDOW_MS = 2000;                // Detector run per check
// Photodiode baseline (ADC counts). Placeholders: tune from the "Check:"
// Serial lines and PRINT_RAW output. Assumes the reading rises with light.
const int DARK_THR = 500;   // Night starts below this
const int DARK_HYST = 100;  // Night ends above DARK_THR + DARK_HYST
const uint8_t DAY_CHECKS_TO_END_NIGHT = 3;
const uint8_t HISTORY_NIGHTS = 7;  // Also the learning period, in nights
const uint16_t WARN_MARGIN = 3;

// --- Codes and timing ---
const uint8_t OTP_LEN = 6;
const uint8_t ADMIN_LEN = 8;  // Different length so it cannot collide with an OTP
const uint8_t MAX_CODE_LEN = ADMIN_LEN;
const uint8_t SALT_LEN = 16;
const uint8_t HASH_LEN = 32;
const uint8_t LOCKOUT_EVERY = 5;  // Consecutive wrong entries per lockout
const uint32_t LOCKOUT_MS[] = {30000, 120000, 600000, 3600000};  // Last is the cap
const uint8_t NUM_LOCKOUT_STEPS = sizeof(LOCKOUT_MS) / sizeof(LOCKOUT_MS[0]);

const uint32_t MESSAGE_MS = 2000;          // How long result messages stay on screen
const uint32_t SESSION_TIMEOUT_MS = 30000;  // Menu, warning, code entry
const uint32_t OPEN_TIMEOUT_MS = 60000;     // Wait for # after the latch is released
const uint32_t CODE_SHOW_MS = 30000;        // New OTP stays on screen at most this long

// --- Keypad ---
const byte ROWS = 4;
const byte COLS = 3;

char keys[ROWS][COLS] = {
  {'1', '2', '3'},
  {'4', '5', '6'},
  {'7', '8', '9'},
  {'*', '0', '#'}
};

byte rowPins[ROWS] = {26, 27, 14, 13};
byte colPins[COLS] = {32, 33, 25};

Keypad keypad = Keypad(makeKeymap(keys), rowPins, colPins, ROWS, COLS);
Adafruit_SSD1306 display(SCREEN_WIDTH, SCREEN_HEIGHT, &Wire, OLED_RES);
Preferences prefs;

// --- Persistent state (mirrored in NVS namespace "locker") ---
struct Locker {
  bool full;
  uint8_t salt[SALT_LEN];
  uint8_t hash[HASH_LEN];  // Salted SHA-256 of the OTP, valid only when full
  uint16_t fails;          // Consecutive wrong entries; lockout level = fails / LOCKOUT_EVERY
  uint32_t lockoutStart;   // RAM only: no RTC, so a reboot restarts the delay
  uint32_t lockoutMs;      // 0 = not locked out
};
Locker lockers[NUM_LOCKERS];

uint8_t adminSalt[SALT_LEN];
uint8_t adminHash[HASH_LEN];
bool warning = false;
bool nightActive = false;
uint16_t tonight = 0;                   // Windows with a detection, this night
uint16_t history[HISTORY_NIGHTS] = {};  // Past nights' counts, newest first
uint8_t nightsSeen = 0;                 // Saturates at 255

// --- Runtime state ---
bool oledOk = false;
bool dark = false;           // Photodiode hysteresis state
uint8_t dayStreak = 0;       // Consecutive timer checks above the dark threshold
uint32_t lastCheckMs = 0;
bool latchOn = false;
uint32_t latchStart = 0;

enum class Ui { Idle, Waking, Checking, Warning, Menu, Message, DepositOpen, ShowCode, EnterCode, PickupOpen };
Ui ui = Ui::Idle;
uint32_t uiSince = 0;
uint8_t cur = 0;  // Selected locker. Only one exists, so there is no select step yet.
char entry[MAX_CODE_LEN + 1] = "";
uint8_t entryLen = 0;
char otp[OTP_LEN + 1] = "";

// --- IR task handshake ---
TaskHandle_t irTaskHandle = nullptr;
volatile int irSeedBaseline = 0;
volatile bool irBusy = false;  // Set by loop() at window start, cleared when the result is consumed
volatile bool irDone = false;  // Set by irTask when the window ends
volatile bool irDetected = false;

// ---------------------------------------------------------------- NVS

const char *lockerKey(uint8_t i, const char *field) {
  static char buf[16];
  snprintf(buf, sizeof(buf), "l%u%s", i, field);
  return buf;
}

void hashCode(const uint8_t *salt, const char *code, uint8_t *out) {
  mbedtls_sha256_context ctx;
  mbedtls_sha256_init(&ctx);
  mbedtls_sha256_starts(&ctx, 0);
  mbedtls_sha256_update(&ctx, salt, SALT_LEN);
  mbedtls_sha256_update(&ctx, (const uint8_t *)code, strlen(code));
  mbedtls_sha256_finish(&ctx, out);
  mbedtls_sha256_free(&ctx);
}

bool codeMatches(const uint8_t *salt, const uint8_t *hash, const char *code) {
  uint8_t h[HASH_LEN];
  hashCode(salt, code, h);
  uint8_t diff = 0;
  for (uint8_t i = 0; i < HASH_LEN; i++) diff |= h[i] ^ hash[i];  // Constant time
  return diff == 0;
}

// Uniform decimal digits from esp_random().
void randomDigits(char *out, uint8_t n) {
  for (uint8_t i = 0; i < n; i++) {
    uint32_t r;
    do r = esp_random(); while (r >= 4294967290u);  // Drop the range that biases % 10
    out[i] = '0' + r % 10;
  }
  out[n] = '\0';
}

void saveFails(uint8_t i) { prefs.putUShort(lockerKey(i, "fails"), lockers[i].fails); }

bool loadBlob(const char *key, uint8_t *buf, size_t len) {
  return prefs.isKey(key) && prefs.getBytes(key, buf, len) == len;
}

void provisionAdmin() {
  char code[ADMIN_LEN + 1];
  randomDigits(code, ADMIN_LEN);
  esp_fill_random(adminSalt, SALT_LEN);
  hashCode(adminSalt, code, adminHash);
  prefs.putBytes("adSalt", adminSalt, SALT_LEN);
  prefs.putBytes("adHash", adminHash, HASH_LEN);
  Serial.printf("Admin code (shown once, write it down): %s\n", code);
  memset(code, 0, sizeof(code));
}

void loadState() {
  prefs.begin("locker", false);

  for (uint8_t i = 0; i < NUM_LOCKERS; i++) {
    Locker &L = lockers[i];
    L.full = prefs.getBool(lockerKey(i, "full"), false);
    L.fails = prefs.getUShort(lockerKey(i, "fails"), 0);
    // Deposit writes the hash before the full flag, so full implies a hash.
    if (L.full && !(loadBlob(lockerKey(i, "salt"), L.salt, SALT_LEN) &&
                    loadBlob(lockerKey(i, "hash"), L.hash, HASH_LEN))) {
      Serial.printf("Locker %u: marked full without an OTP hash, treating as empty\n", i);
      L.full = false;
    }
    if (L.fails > 0 && L.fails % LOCKOUT_EVERY == 0) startLockout(i);
    Serial.printf("Locker %u: %s, %u failed entries\n", i, L.full ? "full" : "empty", L.fails);
  }

  if (!(loadBlob("adSalt", adminSalt, SALT_LEN) && loadBlob("adHash", adminHash, HASH_LEN))) {
    provisionAdmin();
  }

  warning = prefs.getBool("warn", false);
  nightActive = prefs.getBool("night", false);
  tonight = prefs.getUShort("tonight", 0);
  nightsSeen = prefs.getUChar("nights", 0);
  loadBlob("hist", (uint8_t *)history, sizeof(history));
  Serial.printf("Night log: %u nights recorded, tonight %u, warning %s\n",
                nightsSeen, tonight, warning ? "ON" : "off");
}

// ---------------------------------------------------------------- Display

// Size 2 when the body fits in 2 lines of 10 characters, else size 1.
bool fitsLarge(const char *body) {
  uint8_t lines = 1, len = 0;
  for (const char *p = body; *p; p++) {
    if (*p == '\n') { lines++; len = 0; }
    else if (++len > 10) return false;
  }
  return lines <= 2;
}

void showScreen(const char *title, const char *body) {
  if (!oledOk) return;
  bool large = fitsLarge(body);
  display.clearDisplay();
  display.setTextSize(1);
  display.setCursor(0, 0);
  display.println(title);
  display.drawLine(0, 10, SCREEN_WIDTH, 10, SSD1306_WHITE);
  display.setTextSize(large ? 2 : 1);
  display.setCursor(0, large ? 24 : 16);
  display.println(body);
  display.display();
}

void setUi(Ui next) {
  ui = next;
  uiSince = millis();
}

void showMessage(const char *title, const char *body) {
  showScreen(title, body);
  setUi(Ui::Message);
}

void showMenu() {
  showScreen("Community Locker", "1 Deposit\n2 Pickup");
  setUi(Ui::Menu);
}

void showEntry() {
  char masked[MAX_CODE_LEN + 1];
  memset(masked, '*', entryLen);
  masked[entryLen] = '\0';
  showScreen("Enter code, then #", masked);
}

void clearEntry() {
  memset(entry, 0, sizeof(entry));
  entryLen = 0;
}

// ---------------------------------------------------------------- Latch

// Energizes the latch for PULSE_MS. relock() de-energizes it early if needed.
void releaseLatch(uint8_t i) {
  digitalWrite(LATCH_PINS[i], HIGH);
  latchOn = true;
  latchStart = millis();
  Serial.printf("Latch %u released (%d ms pulse)\n", i, PULSE_MS);
}

void relock(uint8_t i) {
  digitalWrite(LATCH_PINS[i], LOW);
  if (latchOn) Serial.printf("Latch %u OFF\n", i);
  latchOn = false;
}

void goIdle() {
  relock(cur);
  clearEntry();
  memset(otp, 0, sizeof(otp));
  setUi(Ui::Idle);
  if (oledOk) {
    display.clearDisplay();
    display.display();
    display.ssd1306_command(SSD1306_DISPLAYOFF);
  }
}

// ---------------------------------------------------------------- Lockout

void startLockout(uint8_t i) {
  Locker &L = lockers[i];
  uint16_t step = L.fails / LOCKOUT_EVERY - 1;
  if (step >= NUM_LOCKOUT_STEPS) step = NUM_LOCKOUT_STEPS - 1;
  L.lockoutStart = millis();
  L.lockoutMs = LOCKOUT_MS[step];
  Serial.printf("Locker %u: locked out for %lu s\n", i, (unsigned long)(L.lockoutMs / 1000));
}

// Seconds of lockout left, 0 if none.
uint32_t lockoutLeftS(uint8_t i) {
  Locker &L = lockers[i];
  uint32_t elapsed = millis() - L.lockoutStart;
  if (L.lockoutMs == 0 || elapsed >= L.lockoutMs) {
    L.lockoutMs = 0;
    return 0;
  }
  return (L.lockoutMs - elapsed + 999) / 1000;
}

void showLockedOut(uint8_t i) {
  char body[32];
  snprintf(body, sizeof(body), "Try again in\n%lu s", (unsigned long)lockoutLeftS(i));
  showMessage("Locked out", body);
}

// ---------------------------------------------------------------- IR

// Runs the strobe detector for IR_WINDOW_MS. Returns true on the first DETECT.
bool runIrWindow(int baseline) {
  bool inPulse = false;
  bool locked = false;
  uint8_t validIntervals = 0;
  uint32_t lastPulseMs = 0;
  uint32_t lastRawPrintMs = 0;
  uint32_t startMs = millis();
  TickType_t lastWake = xTaskGetTickCount();

  while (millis() - startMs < IR_WINDOW_MS) {
    vTaskDelayUntil(&lastWake, pdMS_TO_TICKS(1));  // ~1 kHz
    uint32_t nowMs = millis();

    int v = analogRead(IR_PIN);
    baseline += (v - baseline) / 8;  // EMA follows ambient light
    int ac = v - baseline;
    int thr = locked ? THR_LOCKED : THR_IDLE;

    if (PRINT_RAW && nowMs - lastRawPrintMs >= 20) {
      lastRawPrintMs = nowMs;
      Serial.printf("sample:%d baseline:%d ac:%d\n", v, baseline, ac);
    }

    if (!inPulse) {
      if (ac >= thr && nowMs - lastPulseMs >= REFRACTORY_MS) {
        if (lastPulseMs != 0) {
          uint32_t period = nowMs - lastPulseMs;
          if (period >= MIN_PERIOD_MS && period <= MAX_PERIOD_MS) {
            validIntervals++;
            locked = true;
          } else {
            validIntervals = 0;
          }

          if (locked && validIntervals >= REQUIRED_VALID_INTERVALS) {
            Serial.printf("IR DETECT: %lu ms period (%.1f Hz)\n",
                          (unsigned long)period, 1000.0 / period);
            digitalWrite(LED_PIN, HIGH);
            vTaskDelay(pdMS_TO_TICKS(LED_HOLD_MS));
            digitalWrite(LED_PIN, LOW);
            return true;
          }
        }
        lastPulseMs = nowMs;
        inPulse = true;
      }
    } else if (ac <= thr - HYST_AC) {
      inPulse = false;
    }
  }
  return false;
}

// IR detector runs in its own task on core 0 at ~1 kHz, so OLED redraws
// in loop() (core 1) cannot block sampling and miss pulses. It sleeps until
// loop() requests a window with startIrWindow().
void irTask(void *) {
  for (;;) {
    ulTaskNotifyTake(pdTRUE, portMAX_DELAY);
    irDetected = runIrWindow(irSeedBaseline);
    irDone = true;
  }
}

void startIrWindow(int baseline) {
  irSeedBaseline = baseline;
  irBusy = true;
  xTaskNotifyGive(irTaskHandle);
}

// Call only while no IR window runs: irTask owns the ADC then.
int readBaseline() {
  long sum = 0;
  for (int i = 0; i < 32; i++) sum += analogRead(IR_PIN);
  return sum / 32;
}

bool updateDark(int baseline) {
  if (baseline < DARK_THR) dark = true;
  else if (baseline > DARK_THR + DARK_HYST) dark = false;
  return dark;
}

void evaluateWarning() {
  if (warning || nightsSeen < HISTORY_NIGHTS) return;  // Learning period
  uint16_t sorted[HISTORY_NIGHTS];
  memcpy(sorted, history, sizeof(sorted));
  std::sort(sorted, sorted + HISTORY_NIGHTS);
  uint16_t median = sorted[HISTORY_NIGHTS / 2];
  if (tonight > median + WARN_MARGIN) {
    warning = true;
    prefs.putBool("warn", true);
    Serial.printf("WARNING set: tonight %u vs median %u\n", tonight, median);
  }
}

void onWindowResult(bool detected) {
  if (!nightActive) {
    nightActive = true;
    prefs.putBool("night", true);
  }
  if (detected) {
    tonight++;
    prefs.putUShort("tonight", tonight);
  }
  Serial.printf("IR window: %s, tonight %u\n", detected ? "DETECT" : "clear", tonight);
  evaluateWarning();
}

void endNight() {
  memmove(&history[1], &history[0], sizeof(history[0]) * (HISTORY_NIGHTS - 1));
  history[0] = tonight;
  if (nightsSeen < 255) nightsSeen++;
  prefs.putBytes("hist", history, sizeof(history));
  prefs.putUChar("nights", nightsSeen);
  Serial.printf("Night over: %u windows with detections (%u nights recorded)\n", tonight, nightsSeen);
  tonight = 0;
  prefs.putUShort("tonight", 0);
  nightActive = false;
  prefs.putBool("night", false);
}

void periodicCheck() {
  int b = readBaseline();
  bool isDark = updateDark(b);
  Serial.printf("Check: baseline %d (%s)\n", b, isDark ? "night" : "day");
  if (isDark) {
    dayStreak = 0;
    startIrWindow(b);
  } else if (++dayStreak >= DAY_CHECKS_TO_END_NIGHT && nightActive) {
    endNight();
  }
}

// ---------------------------------------------------------------- Sleep

// Light sleep until a keypress or the next IR check. Rows are driven low so
// any keypress pulls its column low and wakes the chip.
void lightSleep(uint32_t ms) {
  if (ms < 20) return;
  Serial.flush();
  for (byte r = 0; r < ROWS; r++) {
    pinMode(rowPins[r], OUTPUT);
    digitalWrite(rowPins[r], LOW);
  }
  for (byte c = 0; c < COLS; c++) {
    pinMode(colPins[c], INPUT_PULLUP);
    gpio_wakeup_enable((gpio_num_t)colPins[c], GPIO_INTR_LOW_LEVEL);
  }
  esp_sleep_enable_gpio_wakeup();
  esp_sleep_enable_timer_wakeup((uint64_t)ms * 1000);
  esp_light_sleep_start();
  for (byte c = 0; c < COLS; c++) gpio_wakeup_disable((gpio_num_t)colPins[c]);
  // Keypad::scanKeys() restores row and column pin modes on its next scan.
}

// ---------------------------------------------------------------- Flows

void startSession() {
  if (oledOk) display.ssd1306_command(SSD1306_DISPLAYON);
  cur = 0;  // Locker-select step goes here when there is more than one locker.
  if (irBusy) showScreen("Community Locker", "Checking...");
  setUi(Ui::Waking);
}

// Night check, then warning, then the menu.
void afterCheck() {
  if (warning) {
    showScreen("CAUTION", "Possible new camera\nnearby.\n\nAny key continues.");
    setUi(Ui::Warning);
  } else {
    showMenu();
  }
}

void startDeposit() {
  if (lockers[cur].full) {
    showMessage("Deposit", "Locker in use");
    return;
  }
  releaseLatch(cur);
  showScreen("Deposit", "Place item, close\ndoor, press #\n\n* cancels");
  setUi(Ui::DepositOpen);
}

void finishDeposit() {
  Locker &L = lockers[cur];
  relock(cur);
  randomDigits(otp, OTP_LEN);
  esp_fill_random(L.salt, SALT_LEN);
  hashCode(L.salt, otp, L.hash);
  prefs.putBytes(lockerKey(cur, "salt"), L.salt, SALT_LEN);
  prefs.putBytes(lockerKey(cur, "hash"), L.hash, HASH_LEN);
  L.full = true;
  prefs.putBool(lockerKey(cur, "full"), true);  // After the hash: full implies a hash
  Serial.printf("Locker %u: deposit done, now full\n", cur);
  showScreen("Code:", otp);
  setUi(Ui::ShowCode);
}

void startPickup() {
  if (!lockers[cur].full) {
    showMessage("Pickup", "Locker empty");
  } else if (lockoutLeftS(cur)) {
    showLockedOut(cur);
  } else {
    clearEntry();
    showEntry();
    setUi(Ui::EnterCode);
  }
}

void submitCode() {
  Locker &L = lockers[cur];
  // Count the attempt in NVS before comparing, so a power cycle cannot bypass the limit.
  L.fails++;
  saveFails(cur);

  if (entryLen == ADMIN_LEN && codeMatches(adminSalt, adminHash, entry)) {
    L.fails = 0;
    saveFails(cur);
    warning = false;
    prefs.putBool("warn", false);
    Serial.println("Admin code: warning cleared");
    showMessage("Admin", "Warning\ncleared");
  } else if (entryLen == OTP_LEN && codeMatches(L.salt, L.hash, entry)) {
    L.fails = 0;
    saveFails(cur);
    releaseLatch(cur);
    showScreen("Pickup", "Take item, close\ndoor, press #");
    setUi(Ui::PickupOpen);
  } else {
    Serial.printf("Locker %u: wrong code (%u consecutive)\n", cur, L.fails);
    if (L.fails % LOCKOUT_EVERY == 0) {
      startLockout(cur);
      showLockedOut(cur);
    } else {
      showMessage("Pickup", "Wrong code");
    }
  }
  clearEntry();
}

void finishPickup() {
  Locker &L = lockers[cur];
  relock(cur);
  L.full = false;
  prefs.putBool(lockerKey(cur, "full"), false);  // Before the hash goes: full implies a hash
  prefs.remove(lockerKey(cur, "salt"));
  prefs.remove(lockerKey(cur, "hash"));
  memset(L.hash, 0, HASH_LEN);
  Serial.printf("Locker %u: pickup done, now empty\n", cur);
  goIdle();
}

void handleKey(char key) {
  switch (ui) {
    case Ui::Idle:
      startSession();  // The wake key only wakes.
      break;
    case Ui::Waking:
    case Ui::Checking:
      break;
    case Ui::Warning:
      showMenu();
      break;
    case Ui::Menu:
      if (key == '1') startDeposit();
      else if (key == '2') startPickup();
      else if (key == '*') goIdle();
      break;
    case Ui::Message:
    case Ui::ShowCode:
      goIdle();
      break;
    case Ui::DepositOpen:
      if (key == '#') finishDeposit();
      else if (key == '*') {
        relock(cur);
        showMessage("Deposit", "Cancelled");
      }
      break;
    case Ui::EnterCode:
      if (key == '#') submitCode();
      else if (key == '*') {
        clearEntry();
        showEntry();
      } else if (entryLen < MAX_CODE_LEN) {
        entry[entryLen++] = key;
        showEntry();
      }
      break;
    case Ui::PickupOpen:
      if (key == '#') finishPickup();
      break;
  }
}

// Progress for states that wait on the IR window or on a timeout.
void updateUi(uint32_t now) {
  uint32_t age = now - uiSince;
  switch (ui) {
    case Ui::Waking:
      if (irBusy) break;  // A timer window is running; it counts for tonight too.
      {
        int b = readBaseline();
        if (updateDark(b)) {
          startIrWindow(b);
          showScreen("Community Locker", "Checking...");
          setUi(Ui::Checking);
        } else {
          afterCheck();
        }
      }
      break;
    case Ui::Checking:
      if (!irBusy) afterCheck();
      break;
    case Ui::Warning:
    case Ui::Menu:
    case Ui::EnterCode:
      if (age >= SESSION_TIMEOUT_MS) goIdle();
      break;
    case Ui::Message:
      if (age >= MESSAGE_MS) goIdle();
      break;
    case Ui::ShowCode:
      if (age >= CODE_SHOW_MS) goIdle();
      break;
    case Ui::DepositOpen:  // Timeout leaves the locker empty
    case Ui::PickupOpen:   // Timeout leaves the locker full; the OTP stays valid
      if (age >= OPEN_TIMEOUT_MS) {
        Serial.printf("Locker %u: no # within %lu s, relocking\n", cur, (unsigned long)(OPEN_TIMEOUT_MS / 1000));
        goIdle();
      }
      break;
    case Ui::Idle:
      break;
  }
}

// ---------------------------------------------------------------- Main

void setup() {
  Serial.begin(115200);

  // Latch de-energized before anything else runs.
  for (uint8_t i = 0; i < NUM_LOCKERS; i++) {
    pinMode(LATCH_PINS[i], OUTPUT);
    digitalWrite(LATCH_PINS[i], LOW);
  }

  pinMode(LED_PIN, OUTPUT);
  digitalWrite(LED_PIN, LOW);
  analogReadResolution(12);
  analogSetPinAttenuation(IR_PIN, ADC_11db);  // ~0.1-3.1 V input range
  xTaskCreatePinnedToCore(irTask, "irTask", 4096, nullptr, 1, &irTaskHandle, 0);

  loadState();

  int b = readBaseline();
  Serial.printf("Photodiode baseline: %d counts\n", b);
  if (b < 50) {
    Serial.println("IR detector: baseline near 0, check the 0.3 V bias on op-amp IN+.");
  }

  Wire.begin(21, 22);
  oledOk = display.begin(SSD1306_SWITCHCAPVCC, OLED_ADDR);
  if (oledOk) {
    display.setTextColor(SSD1306_WHITE);
    Serial.println("OLED: OK");
  } else {
    Serial.println("OLED: FAILED (continuing with Serial only)");
  }

  Serial.println("Latch: ready (LOW)");
  lastCheckMs = millis() - CHECK_INTERVAL;  // First IR check runs now
  goIdle();
}

void loop() {
  uint32_t now = millis();

  // End the latch pulse without blocking the keypad.
  if (latchOn && now - latchStart >= PULSE_MS) relock(cur);

  if (irDone) {
    irDone = false;
    irBusy = false;
    onWindowResult(irDetected);
  }

  if (!irBusy && now - lastCheckMs >= CHECK_INTERVAL) {
    lastCheckMs = now;
    periodicCheck();
  }

  updateUi(now);

  char key = keypad.getKey();
  if (key) handleKey(key);

  uint32_t sinceCheck = millis() - lastCheckMs;
  if (ui == Ui::Idle && !irBusy && keypad.getState() == IDLE && sinceCheck < CHECK_INTERVAL) {
    lightSleep(CHECK_INTERVAL - sinceCheck);
  }
}
