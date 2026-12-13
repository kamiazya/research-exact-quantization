/-!
# Rounding modes and quantization to a rational step

`quantize h m x` maps a rational `x` to a multiple of the step `h`, rounding `x / h` to an integer
with the mode `m`. Everything is exact rational arithmetic (`Rat` from Lean core).
-/

namespace ExactQuantization

/-- Rounding modes from `Rat` to `Int`. -/
inductive Mode where
  /-- Toward `-∞`. -/
  | floor
  /-- Toward `+∞`. -/
  | ceil
  /-- Toward `0` (truncation). -/
  | towardZero
  /-- Away from `0`. -/
  | awayFromZero
  /-- Nearest integer; ties to the even integer. -/
  | nearestTiesEven
  /-- Nearest integer; ties away from `0`. -/
  | nearestTiesAway
  /-- Nearest integer; ties toward `+∞`. -/
  | nearestTiesUp
  /-- Nearest integer; ties toward `-∞`. -/
  | nearestTiesDown
  deriving DecidableEq, Repr

/-- Nearest integer, ties toward `+∞`: `⌊t + 1/2⌋`. -/
def roundHalfUp (t : Rat) : Int := (t + 1 / 2).floor

/-- Nearest integer, ties toward `-∞`: `⌈t - 1/2⌉`. -/
def roundHalfDown (t : Rat) : Int := (t - 1 / 2).ceil

/-- Nearest integer, ties to even. `roundHalfUp t` and `roundHalfDown t` differ exactly at ties,
and then by one; the even one is chosen. -/
def roundHalfEven (t : Rat) : Int :=
  if roundHalfUp t = roundHalfDown t then roundHalfUp t
  else if roundHalfUp t % 2 = 0 then roundHalfUp t
  else roundHalfDown t

/-- Round a rational number to an integer with mode `m`. -/
def round : Mode → Rat → Int
  | .floor, t => t.floor
  | .ceil, t => t.ceil
  | .towardZero, t => if 0 ≤ t then t.floor else t.ceil
  | .awayFromZero, t => if 0 ≤ t then t.ceil else t.floor
  | .nearestTiesEven, t => roundHalfEven t
  | .nearestTiesAway, t => if 0 ≤ t then roundHalfUp t else roundHalfDown t
  | .nearestTiesUp, t => roundHalfUp t
  | .nearestTiesDown, t => roundHalfDown t

/-- The mode `m'` with `round m (-t) = -round m' t`. -/
def Mode.neg : Mode → Mode
  | .floor => .ceil
  | .ceil => .floor
  | .towardZero => .towardZero
  | .awayFromZero => .awayFromZero
  | .nearestTiesEven => .nearestTiesEven
  | .nearestTiesAway => .nearestTiesAway
  | .nearestTiesUp => .nearestTiesDown
  | .nearestTiesDown => .nearestTiesUp

/-- Quantize `x` to the grid `h ℤ` with rounding mode `m`. Meaningful for `0 < h`. -/
def quantize (h : Rat) (m : Mode) (x : Rat) : Rat := h * (round m (x / h) : Rat)

end ExactQuantization
