import ExactQuantization.Basic

/-!
# Examples

Every example is checked by kernel evaluation (`decide +kernel`); no `native_decide`.
`Rat` arithmetic is `@[irreducible]` for the elaborator, so plain `decide` would not unfold it;
the kernel ignores that attribute.
-/

namespace ExactQuantization

/-! ## Step `1/20` -/

-- 1.234 / 0.05 = 24.68, nearest integer 25, so 1.25.
example : quantize (1 / 20) .nearestTiesEven (1234 / 1000) = 5 / 4 := by decide +kernel

-- 0.125 / 0.05 = 2.5 is a tie.
example : quantize (1 / 20) .nearestTiesEven (125 / 1000) = 1 / 10 := by decide +kernel
example : quantize (1 / 20) .nearestTiesAway (125 / 1000) = 3 / 20 := by decide +kernel
example : quantize (1 / 20) .nearestTiesUp (-125 / 1000) = -1 / 10 := by decide +kernel
example : quantize (1 / 20) .nearestTiesDown (-125 / 1000) = -3 / 20 := by decide +kernel

/-! ## Step `1/100` -/

-- 1.005 / 0.01 = 100.5 is a tie; 100 is even.
example : quantize (1 / 100) .nearestTiesEven (1005 / 1000) = 1 := by decide +kernel
-- 1.015 / 0.01 = 101.5 is a tie; 102 is even.
example : quantize (1 / 100) .nearestTiesEven (1015 / 1000) = 102 / 100 := by decide +kernel
example : quantize (1 / 100) .floor (-1001 / 1000) = -101 / 100 := by decide +kernel
example : quantize (1 / 100) .towardZero (-1009 / 1000) = -1 := by decide +kernel
example : quantize (1 / 100) .awayFromZero (1001 / 1000) = 101 / 100 := by decide +kernel
example : quantize (1 / 100) .ceil (1001 / 1000) = 101 / 100 := by decide +kernel

/-! ## Step `1` -/

example : quantize 1 .nearestTiesEven (5 / 2) = 2 := by decide +kernel
example : quantize 1 .nearestTiesEven (7 / 2) = 4 := by decide +kernel
example : quantize 1 .nearestTiesAway (-5 / 2) = -3 := by decide +kernel
example : quantize 1 .towardZero (-7 / 3) = -2 := by decide +kernel

/-! ## Double rounding

Rounding to `1/100` and then to `1/10` (ties away from zero) differs from rounding directly to
`1/10` at `x = 0.045`: first `0.045 ↦ 0.05`, which is a tie for the step `1/10`, then `0.05 ↦ 0.1`;
directly, `0.045 / 0.1 = 0.45` rounds to `0`.

For the pair `1/100 → 1/20` no counterexample is recorded here: the midpoints of the `1/20` grid
are odd multiples of `1/40`, which are not on the `1/100` grid. This is an argument, not a proof
in this repository; see the README.
-/

example : quantize (1 / 100) .nearestTiesAway (45 / 1000) = 1 / 20 := by decide +kernel
example :
    quantize (1 / 10) .nearestTiesAway (quantize (1 / 100) .nearestTiesAway (45 / 1000)) =
      1 / 10 := by decide +kernel
example : quantize (1 / 10) .nearestTiesAway (45 / 1000) = 0 := by decide +kernel
example :
    quantize (1 / 10) .nearestTiesAway (quantize (1 / 100) .nearestTiesAway (45 / 1000)) ≠
      quantize (1 / 10) .nearestTiesAway (45 / 1000) := by decide +kernel

end ExactQuantization
