import { StepDetector, FILTER_DELAY_MS } from './stepDetector'
import './style.css'
import L from 'leaflet'
import 'leaflet/dist/leaflet.css'
import { toJpeg } from 'html-to-image'

type Page = 'cover' | 'intro' | 'name' | 'setup' | 'moving' | 'calibration' | 'score' | 'performance' | 'results' | 'notes' | 'end'

const APP_VERSION = '3.3.1'
const PROJECT_TITLE = 'EMBODIED X00DPI 3.0'
const RECIPIENT_EMAIL = 'mail.francescopi@gmail.com'

// Address of the Google Apps Script that emails the files. While empty, only sharing is offered.
const SEND_URL: string = ''
const DEFAULT_SENSITIVITY = 2

// 70 A4 copies per minute, fed short side first: 70 x 210 mm = 245 mm/s = 882 m/h.
const SCANNER_SPEED_M_PER_HOUR = 882
const SCANNER_SPEED_M_PER_SECOND = SCANNER_SPEED_M_PER_HOUR / 3600

// Beeps are placed on the audio clock slightly ahead of time, so they do not inherit timer jitter.
const BEEP_LOOKAHEAD_MS = 150
// Common height-based estimate of step length at an ordinary pace (0.415 / 0.413 for men / women).
const STEP_TO_HEIGHT_RATIO = 0.414
const MIN_HEIGHT_CM = 100
const MAX_HEIGHT_CM = 230

const COUNTDOWN_FROM = 3

// Voice recordings, one per screen, in public/audio.
const VOICE_CLIPS = {
  welcome: '1-welcome.mp3',
  name: '1b-nickname.mp3',
  step: '2-step.mp3',
  sensors: '3-sensors.mp3',
  fewSteps: '4-few-steps.mp3',
  score: '5-score.mp3',
  traces: '6-thank-you.mp3',
}
const DRAFT_KEY = 'embodied-x00dpi-3-draft'
const DRAFT_SAVE_EVERY_MS = 5000

type RelativeTimeMs = number | ''

type TheoreticalStep = {
  index: number
  absoluteTimeMs: number
  relativeTimeMs: number
  matched: boolean
  sounded: boolean
}

type DetectedStep = {
  index: number
  absoluteTimeMs: number
  relativeTimeMs: number
  nearestStepIndex: number
  misalignmentMs: number
  matched: boolean
}

type Interruption = {
  startMs: number
  endMs: number | null
}

type GpsPoint = {
  lat: number
  lng: number
  acc: number
  absoluteTimeMs: number
  relativeTimeMs: RelativeTimeMs
}

type ShareNavigator = Navigator & {
  canShare?: (data?: { files?: File[] }) => boolean
}

// 'walk' takes its unit from height, 'heel-to-toe' from the foot, 'other' from what the walker measures.
type MovementMode = 'walk' | 'heel-to-toe' | 'other'

type AppState = {
  page: Page
  consentAccepted: boolean
  nickname: string
  notes: string
  heightCm: string
  stepLengthCm: string
  movementMode: MovementMode
  otherUnitCm: string
  stepLengthSource: 'height' | 'foot' | 'measured' | 'adjusted'
  footLengthCm: string
  alternativeMovementParameters: string
  calculatedIntervalSec: number | null
  calculatedIntervalMs: number | null

  motionEnabled: boolean
  gpsEnabled: boolean
  gpsDenied: boolean
  calibrationRunning: boolean
  countdown: number | null
  sessionRunning: boolean

  sensitivity: number
  peakThreshold: number
  motionSource: string
  motionSignal: number
  calibrationDetectedSteps: number

  elapsedTime: string
  theoreticalSteps: number
  detectedSteps: number
  cumulativeDriftMs: number
  currentMisalignmentMs: number
  distanceMeters: number
  gpsPoints: number
}

const state: AppState = {
  page: 'cover',
  consentAccepted: false,
  nickname: '',
  notes: '',
  heightCm: '',
  stepLengthCm: '',
  movementMode: 'walk',
  otherUnitCm: '',
  stepLengthSource: 'height',
  footLengthCm: '',
  alternativeMovementParameters: '',
  calculatedIntervalSec: null,
  calculatedIntervalMs: null,

  motionEnabled: false,
  gpsEnabled: false,
  gpsDenied: false,
  calibrationRunning: false,
  countdown: null,
  sessionRunning: false,

  sensitivity: DEFAULT_SENSITIVITY,
  peakThreshold: 0.98,
  motionSource: 'none',
  motionSignal: 0,
  calibrationDetectedSteps: 0,

  elapsedTime: '0.0 s',
  theoreticalSteps: 0,
  detectedSteps: 0,
  cumulativeDriftMs: 0,
  currentMisalignmentMs: 0,
  distanceMeters: 0,
  gpsPoints: 0,
}

let startTime: number | null = null
let stopTime: number | null = null
let liveTimer: number | null = null
let theoreticalStepTimeout: number | null = null
let audioContext: AudioContext | null = null

// One single element for every clip: once a tap has started it, phones let it play the next ones.
const voice = new Audio()
let voiceMuted = false
let currentClip = ''

let gpsWatchId: number | null = null
let latestGps: GpsPoint | null = null

const stepDetector = new StepDetector()
type Reading = ReturnType<typeof readVector>
const MOTION_TEST_SAMPLES = 3600
const motionTest: [number, Reading, Reading, number, number | null][] = []
let theoreticalStepIndex = 0

let resultsMap: L.Map | null = null
let resultsTiles: L.TileLayer | null = null
let resultsPolyline: L.Polyline | null = null
let resultsStartMarker: L.CircleMarker | null = null
let resultsEndMarker: L.CircleMarker | null = null

const theoreticalStepsStore: TheoreticalStep[] = []
const gpsTrack: GpsPoint[] = []
const detectedStepsStore: DetectedStep[] = []
const interruptions: Interruption[] = []
const matchedStepIndexes = new Set<number>()

let wakeLock: WakeLockSentinel | null = null
let draftTimer: number | null = null
let pendingOscillators: OscillatorNode[] = []
let audioOutputLatencyMs = 0
let countdownTimer: number | null = null
let endArmedTimer: number | null = null
let preparedFiles: File[] = []
let filesSaved = false

function getClipForScreen(): string {
  switch (state.page) {
    case 'cover':
    case 'end':
      return ''
    case 'name':
      return VOICE_CLIPS.name
    case 'intro':
      return VOICE_CLIPS.welcome
    case 'setup':
    case 'moving':
      // Same clip: opening the options does not interrupt the voice.
      return VOICE_CLIPS.step
    case 'calibration':
      return state.motionEnabled ? VOICE_CLIPS.fewSteps : VOICE_CLIPS.sensors
    case 'score':
      return VOICE_CLIPS.score
    case 'performance':
      // Silent: during the walk nothing may cover the beep.
      return ''
    case 'results':
    case 'notes':
      return VOICE_CLIPS.traces
  }
}

function playVoice() {
  voice.pause()
  if (!currentClip || voiceMuted) return
  voice.src = `audio/${currentClip}`
  voice.play().catch((error) => console.info('Voice not played.', error))
}

// Screens can be redrawn while the voice is speaking: it restarts only when the screen changes.
function updateVoice() {
  const clip = getClipForScreen()
  if (clip === currentClip) return
  currentClip = clip
  playVoice()
}

function preloadVoice() {
  Object.values(VOICE_CLIPS).forEach((clip) => {
    fetch(`audio/${clip}`).catch(() => undefined)
  })
}

function escapeHtml(value: string) {
  return value
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;')
    .replaceAll("'", '&#039;')
}

function csvEscape(value: string | number | boolean | null | undefined) {
  const text = String(value ?? '')
  return `"${text.replaceAll('"', '""')}"`
}

function getWalkerName() {
  return state.nickname.trim() || 'anonymous'
}

function getFilePrefix() {
  const name = getWalkerName()
    .normalize('NFD')
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, '-')
    .replace(/^-+|-+$/g, '')
  return `embodied-x00dpi-3-${name || 'walker'}`
}

function getEmailSubject() {
  return `Scannerspeed walk of ${getWalkerName()}`
}

function safeIsoFilenamePart() {
  return new Date().toISOString().replaceAll(':', '-')
}

// Smallest vertical movement, in m/s2, that can be a step: 0.6 at level 1, 0.12 at level 10.
function getThreshold(level: number) {
  return 0.6 * Math.pow(0.2, (level - 1) / 9)
}

function applySensitivity(value: number) {
  state.sensitivity = value
  state.peakThreshold = getThreshold(value)
  stepDetector.threshold = state.peakThreshold
}

applySensitivity(state.sensitivity)

function formatElapsed(ms: number) {
  return `${(ms / 1000).toFixed(1)} s`
}

function formatMisalignment() {
  if (matchedStepIndexes.size === 0) return '–'
  const value = Math.round(state.currentMisalignmentMs)
  if (value === 0) return 'on the beep'
  return `${Math.abs(value)} ms ${value > 0 ? 'late' : 'early'}`
}

function getElapsedTimeMs() {
  if (state.sessionRunning && startTime !== null) return Math.max(0, Date.now() - startTime)
  if (!state.sessionRunning && startTime !== null && stopTime !== null) return stopTime - startTime
  return 0
}

function resetSignalState() {
  stepDetector.reset()
  state.motionSignal = 0
  state.motionSource = 'none'
}

function resetCalibrationData() {
  state.calibrationDetectedSteps = 0
  motionTest.length = 0
  resetSignalState()
  stepDetector.setExpectedInterval(null)
}

function resetSessionData() {
  state.notes = ''
  startTime = null
  stopTime = null
  theoreticalStepIndex = 0

  state.elapsedTime = '0.0 s'
  state.theoreticalSteps = 0
  state.detectedSteps = 0
  state.currentMisalignmentMs = 0
  state.cumulativeDriftMs = 0
  state.distanceMeters = 0
  state.gpsPoints = 0

  latestGps = null
  gpsTrack.length = 0
  theoreticalStepsStore.length = 0
  detectedStepsStore.length = 0
  interruptions.length = 0
  matchedStepIndexes.clear()
  audioOutputLatencyMs = 0
  preparedFiles = []
  filesSaved = false

  resetSignalState()
}

function clearSessionTimers() {
  if (liveTimer !== null) {
    window.clearInterval(liveTimer)
    liveTimer = null
  }
  if (theoreticalStepTimeout !== null) {
    window.clearTimeout(theoreticalStepTimeout)
    theoreticalStepTimeout = null
  }
  if (draftTimer !== null) {
    window.clearInterval(draftTimer)
    draftTimer = null
  }
  pendingOscillators.forEach((oscillator) => oscillator.stop())
  pendingOscillators = []
}

async function requestWakeLock() {
  if (!('wakeLock' in navigator) || wakeLock) return
  try {
    wakeLock = await navigator.wakeLock.request('screen')
    wakeLock.addEventListener('release', () => {
      wakeLock = null
    })
    if (!state.sessionRunning && state.countdown === null) releaseWakeLock()
  } catch (error) {
    console.warn('Screen wake lock not available.', error)
  }
}

function releaseWakeLock() {
  void wakeLock?.release()
  wakeLock = null
}

// The draft stays on this device only. It exists so that a call or a closed tab does not erase a walk.
function saveDraft() {
  if (startTime === null || theoreticalStepsStore.length === 0) return
  try {
    localStorage.setItem(
      DRAFT_KEY,
      JSON.stringify({
        startTime,
        stopTime: stopTime ?? Date.now(),
        audioOutputLatencyMs,
        state,
        gpsTrack,
        theoreticalStepsStore,
        detectedStepsStore,
        interruptions,
      }),
    )
  } catch (error) {
    console.warn('Session draft could not be saved.', error)
  }
}

function hasDraft() {
  try {
    return localStorage.getItem(DRAFT_KEY) !== null
  } catch {
    return false
  }
}

function clearDraft() {
  try {
    localStorage.removeItem(DRAFT_KEY)
  } catch {
    // Storage unavailable: nothing was saved.
  }
}

function recoverDraft() {
  try {
    const draft = JSON.parse(localStorage.getItem(DRAFT_KEY) ?? '')
    resetSessionData()
    Object.assign(state, draft.state, {
      page: 'results',
      countdown: null,
      sessionRunning: false,
      calibrationRunning: false,
      motionEnabled: false,
      gpsEnabled: false,
    })
    startTime = draft.startTime
    stopTime = draft.stopTime
    audioOutputLatencyMs = draft.audioOutputLatencyMs
    gpsTrack.push(...draft.gpsTrack)
    theoreticalStepsStore.push(...draft.theoreticalStepsStore)
    detectedStepsStore.push(...draft.detectedStepsStore)
    interruptions.push(...draft.interruptions)
    state.elapsedTime = formatElapsed(getElapsedTimeMs())
  } catch (error) {
    console.error(error)
    clearDraft()
    alert('The saved session could not be recovered.')
  }
  renderApp()
}

function handleVisibilityChange() {
  if (document.visibilityState === 'hidden') voice.pause()
  if (!state.sessionRunning || startTime === null) return

  if (document.visibilityState === 'hidden') {
    interruptions.push({ startMs: Date.now() - startTime, endMs: null })
    saveDraft()
    return
  }

  const last = interruptions[interruptions.length - 1]
  if (last && last.endMs === null) last.endMs = Date.now() - startTime
  void requestWakeLock()
  if (audioContext && audioContext.state !== 'running') void audioContext.resume()
}

function stopGpsWatch() {
  if (gpsWatchId !== null && navigator.geolocation) {
    navigator.geolocation.clearWatch(gpsWatchId)
    gpsWatchId = null
  }
}

function destroyResultsMap() {
  if (resultsMap) {
    resultsMap.remove()
    resultsMap = null
    resultsTiles = null
  }
  resultsPolyline = null
  resultsStartMarker = null
  resultsEndMarker = null
}

function resetAllState() {
  clearSessionTimers()
  stopGpsWatch()
  destroyResultsMap()

  state.page = 'cover'
  state.consentAccepted = false
  state.nickname = ''
  state.heightCm = ''
  state.stepLengthCm = ''
  state.movementMode = 'walk'
  state.otherUnitCm = ''
  state.stepLengthSource = 'height'
  state.footLengthCm = ''
  state.alternativeMovementParameters = ''
  state.calculatedIntervalSec = null
  state.calculatedIntervalMs = null

  state.motionEnabled = false
  state.gpsEnabled = false
  state.gpsDenied = false
  state.calibrationRunning = false
  state.sessionRunning = false

  applySensitivity(DEFAULT_SENSITIVITY)

  resetCalibrationData()
  resetSessionData()
}

function playBeep(delayMs: number) {
  if (!audioContext) return

  const now = audioContext.currentTime + Math.max(0, delayMs) / 1000
  const latency = (audioContext.baseLatency || 0) + (audioContext.outputLatency || 0)
  audioOutputLatencyMs = Math.max(audioOutputLatencyMs, Math.round(latency * 1000))
  const oscillator1 = audioContext.createOscillator()
  const oscillator2 = audioContext.createOscillator()
  const gainNode = audioContext.createGain()

  oscillator1.type = 'square'
  oscillator1.frequency.setValueAtTime(1400, now)

  oscillator2.type = 'triangle'
  oscillator2.frequency.setValueAtTime(950, now)

  gainNode.gain.setValueAtTime(0.0001, now)
  gainNode.gain.exponentialRampToValueAtTime(0.45, now + 0.01)
  gainNode.gain.exponentialRampToValueAtTime(0.22, now + 0.07)
  gainNode.gain.exponentialRampToValueAtTime(0.0001, now + 0.2)

  oscillator1.connect(gainNode)
  oscillator2.connect(gainNode)
  gainNode.connect(audioContext.destination)

  oscillator1.start(now)
  oscillator2.start(now)
  oscillator1.stop(now + 0.2)
  oscillator2.stop(now + 0.2)
  pendingOscillators = [oscillator1, oscillator2]
}

function readVector(value: DeviceMotionEventAcceleration | null) {
  return value && value.x != null && value.y != null && value.z != null ? { x: value.x, y: value.y, z: value.z } : null
}

function updatePerformanceMetricsOnly() {
  const elapsed = document.querySelector<HTMLElement>('[data-metric="elapsed-time"]')
  if (elapsed) elapsed.textContent = state.elapsedTime

  const theoretical = document.querySelector<HTMLElement>('[data-metric="theoretical-steps"]')
  if (theoretical) theoretical.textContent = String(state.theoreticalSteps)

  const detected = document.querySelector<HTMLElement>('[data-metric="detected-steps"]')
  if (detected) detected.textContent = String(state.detectedSteps)

  const misalignment = document.querySelector<HTMLElement>('[data-metric="current-misalignment"]')
  if (misalignment) misalignment.textContent = formatMisalignment()

  const drift = document.querySelector<HTMLElement>('[data-metric="cumulative-drift"]')
  if (drift) drift.textContent = `${Math.round(state.cumulativeDriftMs)} ms`

  const distance = document.querySelector<HTMLElement>('[data-metric="distance"]')
  if (distance) distance.textContent = `${state.distanceMeters.toFixed(2)} m`
}

function updateCalibrationMetricsOnly() {
  const values: Record<string, string> = {
    'calibration-steps': String(state.calibrationDetectedSteps),
    'motion-source': state.motionSource,
    'gps-points': state.gpsEnabled ? 'on' : 'off',
    'motion-signal': state.motionSignal.toFixed(3),
    sensitivity: String(state.sensitivity),
    threshold: state.peakThreshold.toFixed(2),
  }
  for (const [name, value] of Object.entries(values)) {
    const element = document.querySelector<HTMLElement>(`[data-metric="${name}"]`)
    if (element) element.textContent = value
  }
}

function refreshPerformanceOrRender() {
  if (state.page === 'performance' && state.sessionRunning) {
    updatePerformanceMetricsOnly()
  } else {
    renderApp()
  }
}

function registerDetectedStep(now: number) {
  if (startTime === null || state.calculatedIntervalMs === null) return
  state.detectedSteps += 1

  // Compare with the nearest beep on the time grid, including one that has not sounded yet:
  // otherwise a step that anticipates its beep could never be recorded as early.
  const relativeTimeMs = now - startTime
  const gridIndex = Math.max(0, Math.round(relativeTimeMs / state.calculatedIntervalMs))
  const misalignment = relativeTimeMs - gridIndex * state.calculatedIntervalMs
  const stepIndex = gridIndex + 1

  // One step per beep. Further detections are kept in the data as unmatched.
  const matched = !matchedStepIndexes.has(stepIndex)
  if (matched) {
    matchedStepIndexes.add(stepIndex)
    const theoretical = theoreticalStepsStore[gridIndex]
    if (theoretical) theoretical.matched = true
    state.currentMisalignmentMs = misalignment
    state.cumulativeDriftMs += misalignment
  }

  detectedStepsStore.push({
    index: state.detectedSteps,
    absoluteTimeMs: now,
    relativeTimeMs,
    nearestStepIndex: stepIndex,
    misalignmentMs: misalignment,
    matched,
  })

  refreshPerformanceOrRender()
}

function handleMotionEvent(event: DeviceMotionEvent) {
  const linear = readVector(event.acceleration)
  const withGravity = readVector(event.accelerationIncludingGravity)
  if (!linear && !withGravity) return

  const now = Date.now()
  state.motionSource = linear ? 'acceleration' : 'accelerationIncludingGravity'
  // Same rule in calibration and during the walk: what is tested is what will be recorded.
  const { signal, stepTimeMs } = stepDetector.update(now, linear, withGravity)
  state.motionSignal = signal

  if (state.calibrationRunning) {
    if (stepTimeMs !== null) state.calibrationDetectedSteps += 1
    motionTest.push([now, linear, withGravity, signal, stepTimeMs])
    if (motionTest.length > MOTION_TEST_SAMPLES) motionTest.shift()
  }

  if (state.sessionRunning && stepTimeMs !== null) registerDetectedStep(stepTimeMs)
  if (state.page === 'calibration') updateCalibrationMetricsOnly()
}

// The last minute of raw movement, saved only on request, to tune step detection on real walks.
function buildMotionTestFile() {
  const n = (value: number | undefined) => (value === undefined ? '' : value.toFixed(4))
  const rows = motionTest.map(([time, a, g, signal, step]) =>
    [time, n(a?.x), n(a?.y), n(a?.z), n(g?.x), n(g?.y), n(g?.z), n(signal), step === null ? '' : 1].join(','),
  )
  const head = `sensitivity,${state.sensitivity},counted,${state.calibrationDetectedSteps},version,${APP_VERSION}`
  return new File([[head, 'timeMs,ax,ay,az,gx,gy,gz,signal,step', ...rows].join('\n')], `${getFilePrefix()}-motion-test-${safeIsoFilenamePart()}.csv`, { type: 'text/csv' })
}

async function saveMotionTest() {
  const file = buildMotionTestFile()
  const shareNavigator = navigator as ShareNavigator
  if (shareNavigator.canShare?.({ files: [file] })) {
    try {
      await navigator.share({ files: [file] })
      return
    } catch (error) {
      if (error instanceof DOMException && error.name === 'AbortError') return
    }
  }
  downloadFile(file)
}

async function enableMotion() {
  try {
    const MotionEventWithPermission = DeviceMotionEvent as typeof DeviceMotionEvent & {
      requestPermission?: () => Promise<'granted' | 'denied'>
    }

    if (typeof MotionEventWithPermission.requestPermission === 'function') {
      const permission = await MotionEventWithPermission.requestPermission()
      if (permission !== 'granted') {
        alert('Motion access was denied. Steps cannot be detected without it.')
        return
      }
    }

    window.removeEventListener('devicemotion', handleMotionEvent)
    window.addEventListener('devicemotion', handleMotionEvent)
    state.motionEnabled = true
  } catch (error) {
    console.error(error)
    alert('Unable to enable motion on this device/browser.')
  }
}

// One tap: motion first (iOS needs the tap for it), then GPS, then step detection starts by itself.
async function activateSensors() {
  await enableMotion()
  if (!state.motionEnabled) return
  startCalibration()
  enableGps()
}

function haversineDistanceMeters(lat1: number, lon1: number, lat2: number, lon2: number) {
  const toRad = (deg: number) => (deg * Math.PI) / 180
  const R = 6371000

  const dLat = toRad(lat2 - lat1)
  const dLon = toRad(lon2 - lon1)

  const a =
    Math.sin(dLat / 2) * Math.sin(dLat / 2) +
    Math.cos(toRad(lat1)) *
      Math.cos(toRad(lat2)) *
      Math.sin(dLon / 2) *
      Math.sin(dLon / 2)

  const c = 2 * Math.atan2(Math.sqrt(a), Math.sqrt(1 - a))
  return R * c
}

function buildGpsPoint(position: GeolocationPosition): GpsPoint {
  return {
    lat: position.coords.latitude,
    lng: position.coords.longitude,
    acc: position.coords.accuracy,
    absoluteTimeMs: position.timestamp,
    relativeTimeMs: startTime !== null ? position.timestamp - startTime : '',
  }
}

function shouldUseGpsPoint(point: GpsPoint) {
  return Number.isFinite(point.acc) && point.acc > 0 && point.acc <= 100
}

function addGpsPoint(position: GeolocationPosition) {
  const point = buildGpsPoint(position)
  latestGps = point

  if (!shouldUseGpsPoint(point)) {
    refreshPerformanceOrRender()
    return
  }

  if (gpsTrack.length === 0) {
    gpsTrack.push(point)
    state.gpsPoints = gpsTrack.length
    refreshPerformanceOrRender()
    return
  }

  const prev = gpsTrack[gpsTrack.length - 1]
  const segmentDistance = haversineDistanceMeters(prev.lat, prev.lng, point.lat, point.lng)

  const timeDiffSec =
    point.absoluteTimeMs > prev.absoluteTimeMs
      ? (point.absoluteTimeMs - prev.absoluteTimeMs) / 1000
      : 0

  const plausibleSpeedMps =
    timeDiffSec > 0 ? segmentDistance / timeDiffSec : Number.POSITIVE_INFINITY

  if (plausibleSpeedMps <= 3.5) {
    state.distanceMeters += segmentDistance
    gpsTrack.push(point)
    state.gpsPoints = gpsTrack.length
  }

  refreshPerformanceOrRender()
}

function enableGps() {
  if (!navigator.geolocation) {
    state.gpsDenied = true
    renderApp()
    return
  }

  state.gpsDenied = false

  navigator.geolocation.getCurrentPosition(
    (position) => {
      const point = buildGpsPoint(position)
      latestGps = point
      state.gpsEnabled = true

      if (shouldUseGpsPoint(point) && gpsTrack.length === 0) {
        gpsTrack.push(point)
        state.gpsPoints = gpsTrack.length
      }

      renderApp()
    },
    (error) => {
      console.error(error)
      state.gpsEnabled = false
      state.gpsDenied = true
      renderApp()
    },
    {
      enableHighAccuracy: true,
      maximumAge: 0,
      timeout: 10000,
    },
  )
}

function startGpsWatch() {
  if (!state.gpsEnabled || !navigator.geolocation) return

  stopGpsWatch()

  gpsWatchId = navigator.geolocation.watchPosition(
    (position) => {
      addGpsPoint(position)
    },
    (error) => {
      console.error(error)
      // A timeout or a lost signal is temporary: keep watching, or the rest of the route is lost.
      if (error.code !== error.PERMISSION_DENIED) return
      state.gpsEnabled = false
      state.gpsDenied = true
      stopGpsWatch()
      renderApp()
    },
    {
      enableHighAccuracy: true,
      maximumAge: 1000,
      timeout: 10000,
    },
  )
}

function startCalibration() {
  if (!state.motionEnabled || state.sessionRunning) return
  state.calibrationRunning = true
  resetCalibrationData()
  renderApp()
}

function pushTheoreticalStep(tsAbsolute: number, sounded: boolean) {
  state.theoreticalSteps += 1

  theoreticalStepsStore.push({
    index: state.theoreticalSteps,
    absoluteTimeMs: tsAbsolute,
    relativeTimeMs: startTime !== null ? tsAbsolute - startTime : 0,
    matched: matchedStepIndexes.has(state.theoreticalSteps),
    sounded,
  })

  refreshPerformanceOrRender()
}

function scheduleNextTheoreticalStep() {
  if (!state.sessionRunning || startTime === null || state.calculatedIntervalMs === null) return

  const interval = state.calculatedIntervalMs
  const targetTime = startTime + theoreticalStepIndex * interval
  const delay = Math.max(0, targetTime - BEEP_LOOKAHEAD_MS - Date.now())

  theoreticalStepTimeout = window.setTimeout(() => {
    if (!state.sessionRunning || startTime === null) return

    // After an interruption, missed beeps are recorded as silent instead of being fired in a burst.
    const remainingMs = targetTime - Date.now()
    const sounded = remainingMs > -interval / 2 && audioContext?.state === 'running'
    pushTheoreticalStep(targetTime, sounded)
    if (sounded) playBeep(remainingMs)

    theoreticalStepIndex += 1
    scheduleNextTheoreticalStep()
  }, delay)
}

async function ensureAudioContext() {
  if (!audioContext) {
    const AudioCtor =
      window.AudioContext ||
      (window as Window & { webkitAudioContext?: typeof AudioContext }).webkitAudioContext

    if (AudioCtor) {
      audioContext = new AudioCtor()
    }
  }

  if (audioContext && audioContext.state !== 'running') {
    await audioContext.resume()
  }
}

async function startSession() {
  if (!state.calculatedIntervalMs || !state.motionEnabled || state.sessionRunning) return
  if (state.countdown !== null) return
  if (
    theoreticalStepsStore.length > 0 &&
    !window.confirm('Start a new walk? The data of the previous one will be erased.')
  ) {
    return
  }

  state.calibrationRunning = false
  clearSessionTimers()
  resetSessionData()
  clearDraft()

  // Sound must be unlocked by the tap itself, before the countdown.
  state.countdown = COUNTDOWN_FROM
  state.page = 'performance'
  renderApp()
  void requestWakeLock()
  await ensureAudioContext()

  countdownTimer = window.setInterval(() => {
    if (state.countdown === null) return
    state.countdown -= 1
    if (state.countdown > 0) {
      const element = document.querySelector<HTMLElement>('#countdown')
      if (element) element.textContent = String(state.countdown)
      return
    }
    clearCountdown()
    beginWalk()
  }, 1000)
}

function clearCountdown() {
  if (countdownTimer !== null) window.clearInterval(countdownTimer)
  countdownTimer = null
  state.countdown = null
}

function cancelCountdown() {
  clearCountdown()
  releaseWakeLock()
  state.page = 'score'
  renderApp()
}

function beginWalk() {
  resetSignalState()
  stepDetector.setExpectedInterval(state.calculatedIntervalMs)
  state.sessionRunning = true
  updateVoice()

  // Time zero coincides with the first beep, right after the countdown.
  startTime = Date.now()
  stopTime = null
  theoreticalStepIndex = 0

  draftTimer = window.setInterval(saveDraft, DRAFT_SAVE_EVERY_MS)

  scheduleNextTheoreticalStep()

  liveTimer = window.setInterval(() => {
    state.elapsedTime = formatElapsed(getElapsedTimeMs())
    refreshPerformanceOrRender()
  }, 100)

  startGpsWatch()
  renderApp()
}

function stopSession() {
  if (!state.sessionRunning) return

  state.sessionRunning = false
  stopTime = Date.now()

  clearSessionTimers()
  stopGpsWatch()
  releaseWakeLock()
  saveDraft()

  state.elapsedTime = formatElapsed(getElapsedTimeMs())
  state.page = 'results'
  renderApp()
}

function buildCsvRows() {
  // Times are whole milliseconds and no value has exactly three decimals: spreadsheets set to
  // Italian or German read "0.439" as 439.
  const rows: (string | number)[][] = []
  const ms = (value: number) => String(Math.round(value))

  rows.push(['section', 'field', 'value'])

  rows.push(['summary', 'project', PROJECT_TITLE])
  rows.push(['summary', 'appVersion', APP_VERSION])
  rows.push(['summary', 'exportedAtIso', new Date().toISOString()])
  rows.push(['summary', 'consentAccepted', String(state.consentAccepted)])
  rows.push(['summary', 'nickname', getWalkerName()])
  rows.push(['summary', 'heightCm', state.heightCm])
  rows.push(['summary', 'stepLengthCm', state.stepLengthCm])
  rows.push(['summary', 'movementMode', state.movementMode])
  rows.push(['summary', 'stepLengthSource', state.stepLengthSource])
  rows.push(['summary', 'footLengthCm', state.footLengthCm])
  rows.push(['summary', 'alternativeMovementParameters', state.alternativeMovementParameters])
  rows.push(['summary', 'scannerSpeedMetersPerHour', SCANNER_SPEED_M_PER_HOUR])
  rows.push(['summary', 'calculatedIntervalMs', ms(state.calculatedIntervalMs ?? 0)])
  rows.push(['summary', 'sensitivity', state.sensitivity])
  rows.push(['summary', 'peakThreshold', state.peakThreshold.toFixed(2)])
  rows.push(['summary', 'stepDetector', 'vertical-1'])
  rows.push(['summary', 'filterDelayCompensationMs', FILTER_DELAY_MS])
  rows.push(['summary', 'elapsedTimeMs', ms(getElapsedTimeMs())])
  rows.push(['summary', 'theoreticalSteps', state.theoreticalSteps])
  rows.push(['summary', 'detectedSteps', state.detectedSteps])
  rows.push(['summary', 'cumulativeDriftMs', ms(state.cumulativeDriftMs)])
  rows.push(['summary', 'matchedSteps', detectedStepsStore.filter((step) => step.matched).length])
  rows.push(['summary', 'audioOutputLatencyMs', audioOutputLatencyMs])
  rows.push(['summary', 'distanceMeters', state.distanceMeters.toFixed(2)])
  rows.push(['summary', 'gpsPoints', state.gpsPoints])

  rows.push([])
  rows.push(['gpsTrack', 'index', 'lat', 'lng', 'accuracyMeters', 'absoluteTimeMs', 'relativeTimeMs'])

  gpsTrack.forEach((point, index) => {
    rows.push([
      'gpsTrack',
      String(index + 1),
      String(point.lat),
      String(point.lng),
      point.acc.toFixed(1),
      String(point.absoluteTimeMs),
      String(point.relativeTimeMs),
    ])
  })

  rows.push([])
  rows.push(['theoreticalSteps', 'index', 'absoluteTimeMs', 'relativeTimeMs', 'matched', 'sounded'])

  theoreticalStepsStore.forEach((step) => {
    rows.push([
      'theoreticalSteps',
      String(step.index),
      ms(step.absoluteTimeMs),
      ms(step.relativeTimeMs),
      String(step.matched),
      String(step.sounded),
    ])
  })

  rows.push([])
  rows.push([
    'detectedSteps',
    'index',
    'absoluteTimeMs',
    'relativeTimeMs',
    'nearestStepIndex',
    'misalignmentMs',
    'matched',
  ])

  detectedStepsStore.forEach((step) => {
    rows.push([
      'detectedSteps',
      step.index,
      ms(step.absoluteTimeMs),
      ms(step.relativeTimeMs),
      step.nearestStepIndex,
      ms(step.misalignmentMs),
      String(step.matched),
    ])
  })

  rows.push([])
  rows.push(['interruptions', 'index', 'startMs', 'endMs'])

  interruptions.forEach((interruption, index) => {
    rows.push([
      'interruptions',
      index + 1,
      ms(interruption.startMs),
      interruption.endMs === null ? '' : ms(interruption.endMs),
    ])
  })

  return rows
}

function buildCsvString() {
  return buildCsvRows()
    .map((row) => row.map((cell) => csvEscape(cell)).join(','))
    .join('\n')
}

function buildCsvFile() {
  const csv = buildCsvString()
  return new File([csv], `${getFilePrefix()}-session-${safeIsoFilenamePart()}.csv`, {
    type: 'text/csv;charset=utf-8;',
  })
}

function buildGpxString() {
  const trackPoints = gpsTrack
    .map((point) => {
      const isoTime = new Date(point.absoluteTimeMs).toISOString()
      return `
      <trkpt lat="${point.lat}" lon="${point.lng}">
        <time>${isoTime}</time>
        <hdop>${point.acc}</hdop>
      </trkpt>`
    })
    .join('')

  return `<?xml version="1.0" encoding="UTF-8"?>
<gpx version="1.1" creator="${PROJECT_TITLE}" xmlns="http://www.topografix.com/GPX/1/1">
  <metadata>
    <name>${PROJECT_TITLE}</name>
    <time>${new Date().toISOString()}</time>
  </metadata>
  <trk>
    <name>${PROJECT_TITLE} Session Track</name>
    <trkseg>${trackPoints}
    </trkseg>
  </trk>
</gpx>`
}

function buildGpxFile() {
  const gpx = buildGpxString()
  return new File([gpx], `${getFilePrefix()}-track-${safeIsoFilenamePart()}.gpx`, {
    type: 'application/gpx+xml',
  })
}

function downloadFile(file: File) {
  const url = URL.createObjectURL(file)
  const anchor = document.createElement('a')
  anchor.href = url
  anchor.download = file.name
  document.body.appendChild(anchor)
  anchor.click()
  anchor.remove()
  window.setTimeout(() => URL.revokeObjectURL(url), 10000)
}

function buildFallbackRouteSvg() {
  if (gpsTrack.length === 0) {
    return `<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="800">
      <rect width="100%" height="100%" fill="#ffffff"/>
      <text x="50%" y="50%" dominant-baseline="middle" text-anchor="middle" font-size="32" fill="#555">
        No GPS trace available
      </text>
    </svg>`
  }

  const width = 1200
  const height = 800
  const padding = 80

  const lats = gpsTrack.map((p) => p.lat)
  const lngs = gpsTrack.map((p) => p.lng)

  const minLat = Math.min(...lats)
  const maxLat = Math.max(...lats)
  const minLng = Math.min(...lngs)
  const maxLng = Math.max(...lngs)

  const latRange = Math.max(maxLat - minLat, 0.00001)
  const lngRange = Math.max(maxLng - minLng, 0.00001)

  const points = gpsTrack.map((point) => {
    const x = padding + ((point.lng - minLng) / lngRange) * (width - padding * 2)
    const y = height - padding - ((point.lat - minLat) / latRange) * (height - padding * 2)
    return { x, y }
  })

  const polyline = points.map((p) => `${p.x.toFixed(2)},${p.y.toFixed(2)}`).join(' ')
  const start = points[0]
  const end = points[points.length - 1]

  return `<svg xmlns="http://www.w3.org/2000/svg" width="${width}" height="${height}">
    <rect width="100%" height="100%" fill="#ffffff"/>
    <polyline points="${polyline}" fill="none" stroke="#1f1b16" stroke-width="8" stroke-linecap="round" stroke-linejoin="round"/>
    <circle cx="${start.x}" cy="${start.y}" r="16" fill="#2b7a3d"/>
    <circle cx="${end.x}" cy="${end.y}" r="16" fill="#8f2d2d"/>
    <text x="60" y="70" font-family="Arial, sans-serif" font-size="28" fill="#1f1b16">${PROJECT_TITLE}</text>
  </svg>`
}

async function svgToJpegFile(svg: string, filename: string) {
  const svgBlob = new Blob([svg], { type: 'image/svg+xml;charset=utf-8' })
  const svgUrl = URL.createObjectURL(svgBlob)

  try {
    const image = new Image()
    image.decoding = 'async'

    const loaded = new Promise<void>((resolve, reject) => {
      image.onload = () => resolve()
      image.onerror = () => reject(new Error('Unable to render SVG image.'))
    })

    image.src = svgUrl
    await loaded

    const canvas = document.createElement('canvas')
    canvas.width = image.width || 1200
    canvas.height = image.height || 800

    const context = canvas.getContext('2d')
    if (!context) throw new Error('Canvas context not available.')

    context.fillStyle = '#ffffff'
    context.fillRect(0, 0, canvas.width, canvas.height)
    context.drawImage(image, 0, 0)

    const blob = await new Promise<Blob | null>((resolve) => {
      canvas.toBlob((result) => resolve(result), 'image/jpeg', 0.92)
    })

    if (!blob) throw new Error('Unable to create JPEG blob.')
    return new File([blob], filename, { type: 'image/jpeg' })
  } finally {
    URL.revokeObjectURL(svgUrl)
  }
}

async function buildMapJpegFile() {
  const filename = `${getFilePrefix()}-map-${safeIsoFilenamePart()}.jpg`
  const mapElement = document.querySelector<HTMLElement>('#results-map')

  if (mapElement && gpsTrack.length > 0) {
    try {
      const dataUrl = await toJpeg(mapElement, {
        cacheBust: true,
        pixelRatio: 2,
        backgroundColor: '#ffffff',
      })
      const response = await fetch(dataUrl)
      const blob = await response.blob()
      return new File([blob], filename, { type: 'image/jpeg' })
    } catch (error) {
      console.warn('Live map JPEG export failed, using fallback route image.', error)
    }
  }

  return svgToJpegFile(buildFallbackRouteSvg(), filename)
}

function waitForMapTiles() {
  return new Promise<void>((resolve) => {
    window.setTimeout(resolve, 4000)
    resultsTiles?.once('load', () => window.setTimeout(resolve, 300))
  })
}

// Files are built while the walker looks at the map: phones only open the share sheet
// if it is called immediately after the tap.
function buildNotesFiles() {
  const notes = state.notes.trim()
  return notes
    ? [new File([notes], `${getFilePrefix()}-notes-${safeIsoFilenamePart()}.txt`, { type: 'text/plain' })]
    : []
}

function saveNotes(text: string) {
  state.notes = text
  if (preparedFiles.length > 0) {
    preparedFiles = [...preparedFiles.filter((file) => !file.name.includes('-notes-')), ...buildNotesFiles()]
    filesSaved = false
  }
  saveDraft()
  goTo('results')
}

async function prepareFiles() {
  if (preparedFiles.length === 0) {
    const files = [buildCsvFile(), ...buildNotesFiles()]
    if (gpsTrack.length > 0) {
      files.push(buildGpxFile())
      await waitForMapTiles()
      if (state.page !== 'results') return
      try {
        files.push(await buildMapJpegFile())
      } catch (error) {
        console.warn('Map image not available.', error)
      }
    }
    if (state.page !== 'results') return
    preparedFiles = files
  }

  document.querySelectorAll<HTMLButtonElement>('[data-needs-files]').forEach((button) => {
    button.disabled = false
  })
  const main = document.querySelector<HTMLButtonElement>('#send-button, #share-button')
  if (main) main.textContent = main.id === 'send-button' ? 'Send to Francesco' : 'Share files'
}

// Some browsers refuse to share .gpx files: the same track then travels as a .txt file.
function getShareableFiles() {
  const shareNavigator = navigator as ShareNavigator
  if (!shareNavigator.share || !shareNavigator.canShare) return null
  if (shareNavigator.canShare({ files: preparedFiles })) return preparedFiles

  const renamed = preparedFiles.map((file) =>
    file.name.endsWith('.gpx') ? new File([file], `${file.name}.txt`, { type: 'text/plain' }) : file,
  )
  return shareNavigator.canShare({ files: renamed }) ? renamed : null
}

async function downloadPreparedFiles() {
  for (const file of preparedFiles) {
    downloadFile(file)
    await new Promise((resolve) => window.setTimeout(resolve, 400))
  }
  filesSaved = true
}

function openEmail() {
  const subject = encodeURIComponent(getEmailSubject())
  const body = encodeURIComponent('Please attach the files just downloaded:\n\n' + preparedFiles.map((file) => file.name).join('\n'))
  window.location.href = `mailto:${RECIPIENT_EMAIL}?subject=${subject}&body=${body}`
}

async function sharePreparedFiles() {
  const files = getShareableFiles()

  // The share sheet cannot be given a recipient, so the address is copied, ready to be pasted.
  navigator.clipboard?.writeText(RECIPIENT_EMAIL).catch(() => undefined)

  if (files) {
    try {
      await navigator.share({ title: getEmailSubject(), text: [getEmailSubject(), state.notes.trim(), `Send to: ${RECIPIENT_EMAIL}`].filter(Boolean).join('\n\n'), files })
      filesSaved = true
      return
    } catch (error) {
      if (error instanceof DOMException && error.name === 'AbortError') return
      console.error(error)
    }
  }

  alert('This browser cannot attach files by itself. They will be downloaded, then an email will open: please attach them.')
  await downloadPreparedFiles()
  openEmail()
}

function fileToBase64(file: File) {
  return new Promise<string>((resolve, reject) => {
    const reader = new FileReader()
    reader.onload = () => resolve(String(reader.result).split(',')[1])
    reader.onerror = () => reject(reader.error)
    reader.readAsDataURL(file)
  })
}

async function sendPreparedFiles(button: HTMLButtonElement) {
  button.disabled = true
  button.textContent = 'Sending…'
  try {
    const files = await Promise.all(
      preparedFiles.map(async (file) => ({ name: file.name, data: await fileToBase64(file) })),
    )
    // Sent as plain text, so that the browser needs no preliminary permission request.
    const response = await fetch(SEND_URL, {
      method: 'POST',
      headers: { 'Content-Type': 'text/plain;charset=utf-8' },
      body: JSON.stringify({ nickname: state.nickname.trim(), files }),
    })
    const result = await response.json()
    if (!result.ok) throw new Error(result.reason)
    filesSaved = true
    button.textContent = 'Sent. Thank you'
  } catch (error) {
    console.error(error)
    button.disabled = false
    button.textContent = 'Try again'
    alert('The files could not be sent. Check your connection and try again, or use Share.')
  }
}

function finishAndDelete() {
  const message = filesSaved
    ? 'Delete this walk from the device and finish?'
    : 'You have not shared or downloaded the files. Delete this walk anyway?'
  if (!window.confirm(message)) return

  resetAllState()
  clearDraft()
  renderApp()
}

function initOrUpdateResultsMap() {
  const mapContainer = document.querySelector<HTMLDivElement>('#results-map')
  if (!mapContainer) return

  if (!resultsMap) {
    resultsMap = L.map(mapContainer, {
      zoomControl: true,
      attributionControl: true,
    })

    resultsTiles = L.tileLayer('https://{s}.tile.openstreetmap.org/{z}/{x}/{y}.png', {
      attribution: '&copy; OpenStreetMap contributors',
      crossOrigin: true,
      maxZoom: 19,
    }).addTo(resultsMap)
  }

  if (resultsPolyline) {
    resultsPolyline.remove()
    resultsPolyline = null
  }
  if (resultsStartMarker) {
    resultsStartMarker.remove()
    resultsStartMarker = null
  }
  if (resultsEndMarker) {
    resultsEndMarker.remove()
    resultsEndMarker = null
  }

  if (gpsTrack.length === 0) {
    resultsMap.setView([0, 0], 2)
    resultsMap.invalidateSize()
    return
  }

  const latLngs = gpsTrack.map((point) => L.latLng(point.lat, point.lng))

  if (latLngs.length === 1) {
    resultsStartMarker = L.circleMarker(latLngs[0], {
      radius: 8,
      color: '#2b7a3d',
      fillColor: '#2b7a3d',
      fillOpacity: 1,
      weight: 2,
    }).addTo(resultsMap)

    resultsMap.setView(latLngs[0], 17)
    resultsMap.invalidateSize()
    return
  }

  resultsPolyline = L.polyline(latLngs, {
    color: '#1f1b16',
    weight: 4,
    opacity: 0.9,
  }).addTo(resultsMap)

  resultsStartMarker = L.circleMarker(latLngs[0], {
    radius: 7,
    color: '#2b7a3d',
    fillColor: '#2b7a3d',
    fillOpacity: 1,
    weight: 2,
  }).addTo(resultsMap)

  resultsEndMarker = L.circleMarker(latLngs[latLngs.length - 1], {
    radius: 7,
    color: '#8f2d2d',
    fillColor: '#8f2d2d',
    fillOpacity: 1,
    weight: 2,
  }).addTo(resultsMap)

  const bounds = L.latLngBounds(latLngs)
  resultsMap.fitBounds(bounds.pad(0.15))
  resultsMap.invalidateSize()
}

type MovementDraft = { mode: MovementMode; footCm: string; name: string; unitCm: string }

function getHeightStep() {
  const height = Number(state.heightCm)
  return height >= MIN_HEIGHT_CM && height <= MAX_HEIGHT_CM ? Math.round(height * STEP_TO_HEIGHT_RATIO) : null
}

function getUnitCm(draft: MovementDraft) {
  if (draft.mode === 'walk') return getHeightStep()
  const value = Number(draft.mode === 'heel-to-toe' ? draft.footCm : draft.unitCm)
  const [min, max] = draft.mode === 'heel-to-toe' ? [15, 40] : [5, 300]
  return value >= min && value <= max ? value : null
}

function readMovementDraft(): MovementDraft {
  const value = (selector: string) => document.querySelector<HTMLInputElement>(selector)?.value ?? ''
  return {
    mode: value('input[name="movement"]:checked') as MovementMode,
    footCm: value('#foot-length-input'),
    name: value('#alternative-input'),
    unitCm: value('#other-unit-input'),
  }
}

function updateMovingPage() {
  const draft = readMovementDraft()
  document.querySelectorAll<HTMLElement>('[data-mode-fields]').forEach((element) => {
    element.hidden = element.dataset.modeFields !== draft.mode
  })
  const unit = getUnitCm(draft)
  const preview = document.querySelector<HTMLElement>('#movement-preview')
  if (preview) {
    preview.textContent =
      unit !== null
        ? `One beep every ${(unit / 100 / SCANNER_SPEED_M_PER_SECOND).toFixed(2)} s`
        : draft.mode === 'walk'
          ? 'Your height will set the rhythm.'
          : 'Write the length to find your rhythm.'
  }
  const apply = document.querySelector<HTMLButtonElement>('#apply-movement')
  if (apply) apply.disabled = unit === null && draft.mode !== 'walk'
}

function applyMovement() {
  const draft = readMovementDraft()
  const unit = getUnitCm(draft)
  state.movementMode = draft.mode
  state.footLengthCm = draft.mode === 'heel-to-toe' ? draft.footCm : ''
  state.alternativeMovementParameters = draft.mode === 'other' ? draft.name.trim() : ''
  state.otherUnitCm = draft.mode === 'other' ? draft.unitCm : ''
  if (unit === null) clearStepLength()
  else setStepLength(unit, draft.mode === 'walk' ? 'height' : draft.mode === 'heel-to-toe' ? 'foot' : 'measured')
  goTo('setup')
}

function getMovementLabel() {
  if (state.movementMode === 'heel-to-toe') return 'Heel to toe'
  if (state.movementMode === 'other') return state.alternativeMovementParameters || 'Your own way'
  return 'Your step'
}

function setStepLength(stepCm: number, source: AppState['stepLengthSource']) {
  state.stepLengthCm = String(stepCm)
  state.stepLengthSource = source
  state.calculatedIntervalSec = stepCm / 100 / SCANNER_SPEED_M_PER_SECOND
  state.calculatedIntervalMs = state.calculatedIntervalSec * 1000
  applySensitivity(state.sensitivity)
}

function clearStepLength() {
  state.stepLengthCm = ''
  state.calculatedIntervalSec = null
  state.calculatedIntervalMs = null
}

function updateSetupValues() {
  const ready = state.calculatedIntervalSec !== null
  const step = document.querySelector<HTMLElement>('#step-value')
  if (step) step.textContent = ready ? `${state.stepLengthCm} cm` : '–'
  const interval = document.querySelector<HTMLElement>('#interval-value')
  if (interval) interval.textContent = ready ? `${state.calculatedIntervalSec!.toFixed(2)} s` : '–'

  document.querySelectorAll<HTMLButtonElement>('[data-needs-step]').forEach((button) => {
    button.disabled = !ready
  })
}

function renderTopbar(label: string, backId = '') {
  return `
      <header class="topbar">
        ${backId ? `<button id="${backId}" class="ghost-button" type="button">Back</button>` : ''}
        <div class="project-tag">${label}</div>
        <button id="voice-button" class="ghost-button voice-button" type="button" aria-pressed="${!voiceMuted}">${voiceMuted ? 'Voice off' : 'Voice on'}</button>
      </header>`
}

function renderCoverPage() {
  return `
    <section class="screen">
      <div class="content cover-content">
        <div class="project-tag">${PROJECT_TITLE}</div>
        <p>Put on your headphones, if you have them. A voice will guide you.</p>
      </div>
      <footer class="footer-actions">
        <button id="begin-button" class="primary-button" type="button">Begin</button>
      </footer>
    </section>
  `
}

function renderIntroPage() {
  const recovery = hasDraft()
    ? `
        <section class="panel">
          <p>A previous walk is saved on this device.</p>
          <div class="button-row">
            <button id="recover-button" class="secondary-button" type="button">Recover</button>
            <button id="discard-button" class="secondary-button danger-button" type="button">Delete</button>
          </div>
        </section>`
    : `
        <p>You are about to adopt the pace of a scanning machine: ${SCANNER_SPEED_M_PER_HOUR} metres per hour, much slower than your usual walking pace. This score will guide you, step by step, in attuning your body to this rhythm.</p>
        <p>Take your time. You are invited to perform the score as part of an everyday errand. Choose a destination you would ordinarily walk to: the nearest bus stop, the library, a grocery shop, the post office, your workplace, or simply your car parked a block away.</p>
        <p>There is no need to invent a journey. Let the score interfere with one you would otherwise undertake.</p>
        <p>Please read the information on data collection and, if you agree, tick the consent box. Then we can begin.</p>`

  return `
    <section class="screen">
      ${renderTopbar(PROJECT_TITLE)}

      <div class="content intro-content">
        <h1>Welcome!</h1>
        ${recovery}
      </div>

      <footer class="footer-actions stacked-actions">
        <label class="checkbox-row">
          <input id="consent-checkbox" type="checkbox" ${state.consentAccepted ? 'checked' : ''} />
          <span>I have read the information on <button id="open-consent" class="link-button" type="button">data collection</button> and I agree.</span>
        </label>
        <button id="start-button" class="primary-button" type="button" ${state.consentAccepted ? '' : 'disabled'}>Let’s start</button>
      </footer>

      <dialog id="consent-dialog" class="sheet">
        <h2>Data processing consent</h2>
        <p>During the walk, this interface may collect step timing data, motion sensor data, and GPS location data. Your height is used to estimate your step and is included in the session file. A nickname is optional: you can stay anonymous. A GPS route can still suggest where someone lives or works: you can refuse access to location and walk without it.</p>
        <p>A copy of the walk is kept on this device only, until you delete it or start a new walk.</p>
        <p>If you choose to submit the session data at the end, these data, and any lines you write, may be stored, processed, and used for artistic research, documentation, and dissemination purposes.</p>
        <p>Data are collected by Francesco Pizzocchero. To have yours deleted, write to ${RECIPIENT_EMAIL}.</p>
        <button class="primary-button" data-close-dialog type="button">Close</button>
      </dialog>
    </section>
  `
}

function renderNamePage() {
  return `
    <section class="screen">
      ${renderTopbar('Your name', 'back-to-intro')}

      <div class="content">
        <h1>How shall I call you?</h1>
        <p>Now, if you like, you can choose a nickname or, if you prefer, you can stay anonymous.</p>
        <label class="field">
          <span>Nickname</span>
          <input id="nickname-input" type="text" maxlength="30" autocomplete="off" autocapitalize="words" value="${escapeHtml(state.nickname)}" />
        </label>
      </div>

      <footer class="footer-actions stacked-actions">
        <button id="nickname-button" class="primary-button" type="button" ${state.nickname.trim() ? '' : 'disabled'}>Continue</button>
        <button id="anonymous-button" class="secondary-button" type="button">Stay anonymous</button>
      </footer>
    </section>
  `
}

function renderSetupPage() {
  return `
    <section class="screen">
      ${renderTopbar('1 / Your step', 'back-to-name')}

      <div class="content setup-content">
        <h1>Let’s begin with your body.</h1>

        <label class="height-row">
          <span>How tall are you?<br>Write it here.</span>
          <span class="big-field">
            <input id="height-input" type="number" inputmode="numeric" min="${MIN_HEIGHT_CM}" max="${MAX_HEIGHT_CM}" placeholder="170" aria-label="Height in centimeters" value="${escapeHtml(state.heightCm)}" />
            <span>cm</span>
          </span>
        </label>

        <p>Your height suggests your step, and your step your rhythm. If it doesn’t feel like yours, make it longer, or shorter.</p>

        <section class="panel">
          <div class="stepper">
            <button id="step-minus" class="round-button" data-needs-step type="button" aria-label="Shorter">−</button>
            <div class="stepper-value">
              <span class="metric-label">${escapeHtml(getMovementLabel())}</span>
              <strong><span id="step-value">–</span> / <span id="interval-value">–</span></strong>
            </div>
            <button id="step-plus" class="round-button" data-needs-step type="button" aria-label="Longer">+</button>
          </div>
        </section>

        <p>Now look at the number. This is your rhythm.</p>

        <p class="big-rule">Every time you hear a beep, take one step.</p>
        <p>One beep, one step: this is how you keep the scanning pace. When it feels right, continue.</p>

        <button id="open-options" class="link-button" type="button">Other ways of moving</button>
      </div>

      <footer class="footer-actions">
        <button id="to-calibration-button" class="primary-button" data-needs-step type="button">Continue</button>
      </footer>
    </section>
  `
}

function renderMovingPage() {
  const checked = (mode: MovementMode) => (state.movementMode === mode ? 'checked' : '')
  return `
    <section class="screen">
      ${renderTopbar('Moving', 'back-to-step')}

      <div class="content moving-content">
        <h1>How will you move?</h1>
        <p>The speed stays the same. The length of your move changes the rhythm.</p>

        <label class="choice"><input type="radio" name="movement" value="walk" ${checked('walk')} /> <span><strong>Walking</strong><br>One beep, one step</span></label>

        <label class="choice"><input type="radio" name="movement" value="heel-to-toe" ${checked('heel-to-toe')} /> <span><strong>Heel to toe</strong><br>One beep, one foot</span></label>
        <label class="field" data-mode-fields="heel-to-toe">
          <span>Length of your shoe, in cm</span>
          <input id="foot-length-input" type="number" inputmode="decimal" step="0.5" placeholder="28" value="${escapeHtml(state.footLengthCm)}" />
        </label>

        <label class="choice"><input type="radio" name="movement" value="other" ${checked('other')} /> <span><strong>Another way</strong><br>Crawling, jumping…</span></label>
        <div class="field-pair" data-mode-fields="other">
          <label class="field">
            <span>What is it?</span>
            <input id="alternative-input" type="text" maxlength="40" placeholder="Jaguar pace" value="${escapeHtml(state.alternativeMovementParameters)}" />
          </label>
          <label class="field">
            <span>Length, cm</span>
            <input id="other-unit-input" type="number" inputmode="decimal" step="1" placeholder="40" value="${escapeHtml(state.otherUnitCm)}" />
          </label>
        </div>

        <p id="movement-preview" class="centered movement-preview"></p>
      </div>

      <footer class="footer-actions">
        <button id="apply-movement" class="primary-button" type="button">Move this way</button>
      </footer>
    </section>
  `
}

function renderCalibrationPage() {
  const gpsText = state.gpsDenied ? 'GPS off: no map' : state.gpsEnabled ? 'GPS on' : 'Looking for GPS…'

  const body = state.motionEnabled
    ? `
        <p>Walk as you normally do. With each step, the number should grow. When it follows you, continue.</p>
        <div class="hero-number" data-metric="calibration-steps">${state.calibrationDetectedSteps}</div>
        <p class="centered muted-text">${gpsText}</p>
        <button id="open-advanced" class="link-button" type="button">Not counting well?</button>`
    : `
        <p>Let’s see if your body and your phone can sense one another, and what trace our walk can leave in space.</p>
        <p>Touch the button. Your phone will ask for access to motion and location.</p>`

  return `
    <section class="screen">
      ${renderTopbar('2 / Calibration', 'back-to-setup')}

      <div class="content">
        <h1>${state.motionEnabled ? 'Take a few steps.' : 'Let’s get to know each other.'}</h1>
        ${body}
      </div>

      <footer class="footer-actions">
        ${
          state.motionEnabled
            ? '<button id="to-score-button" class="primary-button" type="button">Continue</button>'
            : '<button id="activate-button" class="primary-button" type="button">Activate sensors</button>'
        }
      </footer>

      <dialog id="advanced-dialog" class="sheet">
        <h2>Detection sensitivity</h2>
        <p>Move right if steps are missed, left if too many are counted.</p>
        <input id="sensitivity-slider" type="range" min="1" max="10" step="1" aria-label="Detection sensitivity" value="${state.sensitivity}" />
        <div class="mini-info">
          Sensitivity: <strong data-metric="sensitivity">${state.sensitivity}</strong><br>
          Threshold: <strong data-metric="threshold">${state.peakThreshold.toFixed(2)}</strong><br>
          Motion signal: <strong data-metric="motion-signal">${state.motionSignal.toFixed(3)}</strong><br>
          Motion source: <strong data-metric="motion-source">${state.motionSource}</strong>
        </div>
        <button id="save-motion-test" class="link-button" type="button">Save this test</button>
        <button class="primary-button" data-close-dialog type="button">Done</button>
      </dialog>
    </section>
  `
}

function renderScorePage() {
  return `
    <section class="screen">
      ${renderTopbar('3 / Score', 'back-to-calibration')}

      <div class="content score-text">
        <h1>We are now ready to begin.</h1>
        <p>Take a deep breath. After the countdown, let each beep call one step.</p>
        <p>Once we have started, keep walking, whatever happens.</p>
        <p>Notice how your perceptions begin to shift, or how they don’t.</p>
        <p>When you have had enough, just stop.</p>
        <p>When you are ready, touch start. And remember: enjoy the experience as it takes shape.</p>
        <p class="muted-text">Take care of yourself: stay clear of traffic, stairs, escalators and platform edges.</p>
      </div>

      <footer class="footer-actions">
        <button id="start-performance-button" class="primary-button" type="button">Start</button>
      </footer>
    </section>
  `
}

function renderPerformancePage() {
  if (state.countdown !== null) {
    return `
    <section class="screen">
      ${renderTopbar('4 / Performance')}
      <div class="content countdown-content">
        <div id="countdown" class="countdown" role="timer" aria-live="assertive">${state.countdown}</div>
        <p class="centered">Let your first step meet the first beep.</p>
      </div>
      <footer class="footer-actions">
        <button id="cancel-countdown-button" class="secondary-button" type="button">Cancel</button>
      </footer>
    </section>`
  }

  return `
    <section class="screen">
      ${renderTopbar('4 / Performance')}

      <div class="content">
        <div class="hero-number" data-metric="elapsed-time">${state.elapsedTime}</div>
        <p class="centered">Keep walking. Let the beep come to you.</p>

        <section class="metrics-grid">
          <div class="metric-card">
            <span class="metric-label">Beeps</span>
            <span class="metric-value" data-metric="theoretical-steps">${state.theoreticalSteps}</span>
          </div>
          <div class="metric-card">
            <span class="metric-label">Your steps</span>
            <span class="metric-value" data-metric="detected-steps">${state.detectedSteps}</span>
          </div>
          <div class="metric-card">
            <span class="metric-label">Last step</span>
            <span class="metric-value" data-metric="current-misalignment">${formatMisalignment()}</span>
          </div>
          <div class="metric-card">
            <span class="metric-label">Cumulative drift</span>
            <span class="metric-value" data-metric="cumulative-drift">${Math.round(state.cumulativeDriftMs)} ms</span>
          </div>
        </section>
      </div>

      <footer class="footer-actions">
        <button id="end-session-button" class="secondary-button danger-button" type="button">End session</button>
      </footer>
    </section>
  `
}

function renderResultsPage() {
  return `
    <section class="screen">
      ${renderTopbar('5 / Traces')}

      <div class="content traces-content">
        <h1>Thank you for taking part in the EMBODIED X00DPI performance.</h1>
        <p>These are the traces your walk has left behind. Share them, keep them, or let them go.</p>
        <p>And, if you feel like it, please share a few lines about your thoughts, feelings, or impressions of the experience.</p>

        <div class="trace-stats">
          <div><strong>${state.elapsedTime}</strong><span>duration</span></div>
          <div><strong>${state.detectedSteps} / ${state.theoreticalSteps}</strong><span>steps / beeps</span></div>
          <div><strong>${state.gpsPoints}</strong><span>GPS points</span></div>
        </div>

        ${
          gpsTrack.length > 0
            ? '<div id="results-map" class="leaflet-map fill-map"></div>'
            : '<div class="fill-map empty-map">No GPS trace for this walk</div>'
        }

        ${SEND_URL ? '' : `<p class="centered muted-text">Mail to: <button id="copy-email" class="link-button" type="button">${RECIPIENT_EMAIL}</button></p>`}
      </div>

      <footer class="footer-actions stacked-actions">
        <div class="button-row two-buttons">
        ${
          SEND_URL
            ? '<button id="send-button" class="primary-button" data-needs-files type="button" disabled>Preparing files…</button>'
            : '<button id="share-button" class="primary-button" data-needs-files type="button" disabled>Preparing files…</button>'
        }
        <button id="write-button" class="secondary-button" type="button">${state.notes.trim() ? 'Edit your lines' : 'Write a few lines'}</button>
        </div>
        <div class="button-row three-buttons">
          ${SEND_URL ? '<button id="share-button" class="secondary-button" data-needs-files type="button" disabled>Share</button>' : ''}
          <button id="download-button" class="secondary-button" data-needs-files type="button" disabled>${SEND_URL ? 'Save' : 'Download'}</button>
          <button id="finish-button" class="secondary-button" type="button">Delete</button>
          <button id="close-button" class="secondary-button" type="button">Close</button>
        </div>
      </footer>
    </section>
  `
}

function renderNotesPage() {
  return `
    <section class="screen">
      ${renderTopbar('Your lines', 'back-to-results')}
      <div class="content">
        <h1>A few lines</h1>
        <p>Your thoughts, feelings, or impressions of the experience.</p>
        <textarea id="notes-input" class="notes-input" maxlength="2000" aria-label="Your lines">${escapeHtml(state.notes)}</textarea>
      </div>
      <footer class="footer-actions">
        <button id="save-notes" class="primary-button" type="button">Add to my traces</button>
      </footer>
    </section>
  `
}

// Browsers do not let a page close its own tab: this screen says that it can be closed.
function renderEndPage() {
  return `
    <section class="screen">
      <div class="content cover-content">
        <div class="project-tag">${PROJECT_TITLE}</div>
        <p>You can close this page now.</p>
        <p class="muted-text">Your walk stays on this phone until you delete it or start a new one.</p>
      </div>
      <footer class="footer-actions stacked-actions">
        <button id="new-walk-button" class="primary-button" type="button">New walk</button>
        <button id="back-to-traces" class="secondary-button" type="button">Back to the traces</button>
      </footer>
    </section>
  `
}

function getMarkup() {
  switch (state.page) {
    case 'cover':
      return renderCoverPage()
    case 'intro':
      return renderIntroPage()
    case 'name':
      return renderNamePage()
    case 'setup':
      return renderSetupPage()
    case 'moving':
      return renderMovingPage()
    case 'calibration':
      return renderCalibrationPage()
    case 'score':
      return renderScorePage()
    case 'performance':
      return renderPerformancePage()
    case 'results':
      return renderResultsPage()
    case 'notes':
      return renderNotesPage()
    case 'end':
      return renderEndPage()
  }
}

function renderApp() {
  const app = document.querySelector<HTMLDivElement>('#app')
  if (!app) return

  destroyResultsMap()
  updateVoice()

  app.innerHTML = `
    <main class="app-shell">
      ${getMarkup()}
    </main>
  `

  bindEvents()

  if (state.page === 'setup') updateSetupValues()
  if (state.page === 'moving') updateMovingPage()

  if (state.page === 'results') {
    window.requestAnimationFrame(() => {
      initOrUpdateResultsMap()
      void prepareFiles()
    })
  }
}

function onClick(selector: string, handler: (button: HTMLButtonElement) => void) {
  const button = document.querySelector<HTMLButtonElement>(selector)
  button?.addEventListener('click', () => handler(button))
}

function goTo(page: Page) {
  state.page = page
  renderApp()
}

function openDialog(selector: string) {
  document.querySelector<HTMLDialogElement>(selector)?.showModal()
}

function bindEvents() {
  document.querySelectorAll<HTMLButtonElement>('[data-close-dialog]').forEach((button) => {
    button.addEventListener('click', () => button.closest('dialog')?.close())
  })

  onClick('#begin-button', () => {
    goTo('intro')
    preloadVoice()
  })
  onClick('#voice-button', (button) => {
    voiceMuted = !voiceMuted
    button.textContent = voiceMuted ? 'Voice off' : 'Voice on'
    button.setAttribute('aria-pressed', String(!voiceMuted))
    playVoice()
  })

  // Welcome
  document.querySelector<HTMLInputElement>('#consent-checkbox')?.addEventListener('change', (event) => {
    state.consentAccepted = (event.currentTarget as HTMLInputElement).checked
    const start = document.querySelector<HTMLButtonElement>('#start-button')
    if (start) start.disabled = !state.consentAccepted
  })
  onClick('#open-consent', () => openDialog('#consent-dialog'))
  onClick('#start-button', () => goTo('name'))
  onClick('#recover-button', () => recoverDraft())
  onClick('#discard-button', () => {
    if (!window.confirm('Delete the saved walk from this device?')) return
    clearDraft()
    renderApp()
  })

  // Name
  document.querySelector<HTMLInputElement>('#nickname-input')?.addEventListener('input', (event) => {
    state.nickname = (event.currentTarget as HTMLInputElement).value
    const button = document.querySelector<HTMLButtonElement>('#nickname-button')
    if (button) button.disabled = !state.nickname.trim()
  })
  onClick('#nickname-button', () => goTo('setup'))
  onClick('#anonymous-button', () => {
    state.nickname = ''
    goTo('setup')
  })
  onClick('#back-to-name', () => goTo('name'))

  // Step
  onClick('#back-to-intro', () => goTo('intro'))
  document.querySelector<HTMLInputElement>('#height-input')?.addEventListener('input', (event) => {
    state.heightCm = (event.currentTarget as HTMLInputElement).value
    // With another way of moving the unit does not come from height.
    if (state.movementMode !== 'walk') return
    const step = getHeightStep()
    if (step !== null) setStepLength(step, 'height')
    else clearStepLength()
    updateSetupValues()
  })
  const adjustStep = (change: number) => {
    setStepLength(Math.min(300, Math.max(5, Number(state.stepLengthCm) + change)), 'adjusted')
    updateSetupValues()
  }
  onClick('#step-minus', () => adjustStep(-1))
  onClick('#step-plus', () => adjustStep(1))
  onClick('#open-options', () => goTo('moving'))

  // Ways of moving
  onClick('#back-to-step', () => goTo('setup'))
  document.querySelectorAll<HTMLInputElement>('.moving-content input').forEach((input) => {
    input.addEventListener('input', updateMovingPage)
  })
  onClick('#apply-movement', () => applyMovement())
  onClick('#to-calibration-button', () => goTo('calibration'))

  // Calibration
  onClick('#back-to-setup', () => goTo('setup'))
  onClick('#activate-button', () => void activateSensors())
  onClick('#open-advanced', () => openDialog('#advanced-dialog'))
  document.querySelector<HTMLInputElement>('#sensitivity-slider')?.addEventListener('input', (event) => {
    applySensitivity(Number((event.currentTarget as HTMLInputElement).value))
    updateCalibrationMetricsOnly()
  })
  onClick('#save-motion-test', () => void saveMotionTest())
  onClick('#to-score-button', () => goTo('score'))

  // Score and performance
  onClick('#back-to-calibration', () => goTo('calibration'))
  onClick('#start-performance-button', () => void startSession())
  onClick('#cancel-countdown-button', () => cancelCountdown())
  onClick('#end-session-button', (button) => {
    // Two taps, so that a brush of the hand or a pocket does not end the walk.
    if (endArmedTimer !== null) {
      window.clearTimeout(endArmedTimer)
      endArmedTimer = null
      stopSession()
      return
    }
    button.textContent = 'Tap again to end'
    endArmedTimer = window.setTimeout(() => {
      endArmedTimer = null
      button.textContent = 'End session'
    }, 3000)
  })

  // Traces
  onClick('#share-button', () => void sharePreparedFiles())
  onClick('#send-button', (button) => void sendPreparedFiles(button))
  onClick('#download-button', () => void downloadPreparedFiles())
  onClick('#finish-button', () => finishAndDelete())
  onClick('#write-button', () => goTo('notes'))
  const notesInput = () => document.querySelector<HTMLTextAreaElement>('#notes-input')?.value ?? ''
  onClick('#back-to-results', () => saveNotes(notesInput()))
  onClick('#save-notes', () => saveNotes(notesInput()))
  onClick('#close-button', () => goTo('end'))
  onClick('#back-to-traces', () => goTo('results'))
  onClick('#new-walk-button', () => {
    // The walk just made stays saved and can still be recovered from the welcome screen.
    resetAllState()
    renderApp()
  })
  onClick('#copy-email', async (button) => {
    try {
      await navigator.clipboard.writeText(RECIPIENT_EMAIL)
      button.textContent = 'Address copied'
      window.setTimeout(() => (button.textContent = RECIPIENT_EMAIL), 1800)
    } catch {
      window.prompt('Copy this address', RECIPIENT_EMAIL)
    }
  })
}

document.addEventListener('visibilitychange', handleVisibilityChange)

renderApp()
