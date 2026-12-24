// Counts steps from the vertical movement of the phone, whatever its orientation.
// Each step is one rise and one fall: following the direction, and not only the amount of
// movement, avoids counting the same step twice.

type Vector = { x: number; y: number; z: number }

export type StepResult = {
  signal: number
  // Time of the step, already corrected for the delay of the filter. Null when there is none.
  stepTimeMs: number | null
}

const CUTOFF_HZ = 5
const TAU_S = 1 / (2 * Math.PI * CUTOFF_HZ)
export const FILTER_DELAY_MS = Math.round(2 * TAU_S * 1000)

// Slow steps are weak and far apart, fast steps are strong and close together.
const WEAK_PEAK = 0.2
const STRONG_PEAK = 1.2
const DEFAULT_LONGEST_GAP_MS = 950
const SHORTEST_GAP_MS = 280
const ECHO_RATIO = 0.7
const ECHO_WINDOW_MS = 1700

export class StepDetector {
  threshold = 0.5
  // Least time between two weak steps. During the walk it follows the walker's own rhythm.
  longestGapMs = DEFAULT_LONGEST_GAP_MS
  private gravity: Vector | null = null
  private stage1 = 0
  private stage2 = 0
  private mean = 0
  private lastSampleMs: number | null = null
  private risingSinceMs: number | null = null
  private peak = 0
  private lastStepMs = -Infinity
  private lastStepPeak = 0

  setExpectedInterval(intervalMs: number | null) {
    this.longestGapMs =
      intervalMs === null ? DEFAULT_LONGEST_GAP_MS : Math.min(1500, Math.max(DEFAULT_LONGEST_GAP_MS, intervalMs * 0.5))
    // Never longer than most of the rhythm itself, for short units such as heel to toe.
    if (intervalMs !== null) this.longestGapMs = Math.min(this.longestGapMs, intervalMs * 0.7)
  }

  reset() {
    this.gravity = null
    this.stage1 = this.stage2 = this.mean = 0
    this.lastSampleMs = null
    this.risingSinceMs = null
    this.peak = 0
    this.lastStepMs = -Infinity
    this.lastStepPeak = 0
  }

  update(nowMs: number, linear: Vector | null, withGravity: Vector | null): StepResult {
    const dt = this.lastSampleMs === null ? 1 / 60 : Math.min(0.1, Math.max(0.001, (nowMs - this.lastSampleMs) / 1000))
    this.lastSampleMs = nowMs

    const raw = this.verticalAcceleration(dt, linear, withGravity)
    const k = dt / (TAU_S + dt)
    this.stage1 += k * (raw - this.stage1)
    this.stage2 += k * (this.stage1 - this.stage2)
    this.mean += (dt / (2 + dt)) * (this.stage2 - this.mean)
    const signal = this.stage2 - this.mean

    return { signal, stepTimeMs: this.findStep(nowMs, signal) }
  }

  private verticalAcceleration(dt: number, linear: Vector | null, withGravity: Vector | null) {
    if (!withGravity) return linear ? Math.hypot(linear.x, linear.y, linear.z) : 0

    const measured = linear
      ? { x: withGravity.x - linear.x, y: withGravity.y - linear.y, z: withGravity.z - linear.z }
      : withGravity
    if (!this.gravity) this.gravity = { ...measured }
    const k = dt / (0.6 + dt)
    this.gravity.x += k * (measured.x - this.gravity.x)
    this.gravity.y += k * (measured.y - this.gravity.y)
    this.gravity.z += k * (measured.z - this.gravity.z)

    const g = this.gravity
    const length = Math.hypot(g.x, g.y, g.z) || 1
    const a = linear ?? { x: withGravity.x - g.x, y: withGravity.y - g.y, z: withGravity.z - g.z }
    return (a.x * g.x + a.y * g.y + a.z * g.z) / length
  }

  private findStep(nowMs: number, signal: number): number | null {
    if (this.risingSinceMs === null) {
      if (signal > this.threshold) {
        this.risingSinceMs = nowMs
        this.peak = signal
      }
      return null
    }

    this.peak = Math.max(this.peak, signal)
    if (signal > this.threshold * 0.4) return null

    // The movement has come down again: the peak is complete and can be judged.
    const startedMs = this.risingSinceMs
    const peak = this.peak
    this.risingSinceMs = null

    const strength = Math.min(1, Math.max(0, (peak - WEAK_PEAK) / (STRONG_PEAK - WEAK_PEAK)))
    const gapNeeded = this.longestGapMs - strength * (this.longestGapMs - SHORTEST_GAP_MS)
    const gap = startedMs - this.lastStepMs
    if (gap < gapNeeded) return null
    // A much weaker movement soon after a step is its echo, not another step.
    if (gap < ECHO_WINDOW_MS && peak < this.lastStepPeak * ECHO_RATIO) return null

    this.lastStepMs = startedMs
    this.lastStepPeak = peak
    return startedMs - FILTER_DELAY_MS
  }
}
