import ExactQuantization.Basic

/-!
# Properties of `quantize` for a positive rational step

For `0 < h` and every mode `m`:

* `quantize_mem_grid`: the result is `h * k` for an integer `k`.
* `quantize_idem`: quantizing twice is the same as quantizing once.
* error bounds: `quantize_floor_error`, `quantize_ceil_error`, `quantize_towardZero_error`,
  `quantize_awayFromZero_error` (directed modes, error below `h` with a known sign) and
  `quantize_nearestTiesEven_error`, `quantize_nearestTiesAway_error`, `quantize_nearestTiesUp_error`,
  `quantize_nearestTiesDown_error` (nearest modes, `|q - x| ≤ h / 2`).
* `quantize_mono`: `x ≤ y → quantize h m x ≤ quantize h m y`.
* `quantize_neg`: `quantize h m (-x) = -quantize h m.neg x`.

Only Lean core is used (no Mathlib, no Batteries).
-/

namespace ExactQuantization

/-! ## Rational arithmetic helpers -/

theorem mul_div_cancel_left {h : Rat} (hh : h ≠ 0) (t : Rat) : h * t / h = t := by
  rw [Rat.mul_comm]
  exact Rat.mul_div_cancel hh

theorem mul_div_cancel_right {h : Rat} (hh : h ≠ 0) (x : Rat) : h * (x / h) = x := by
  rw [Rat.mul_comm]
  exact Rat.div_mul_cancel hh

theorem exists_eq_mul {h : Rat} (hh : h ≠ 0) (x : Rat) : ∃ t, x = h * t :=
  ⟨x / h, (mul_div_cancel_right hh x).symm⟩

theorem mul_sub' (h a b : Rat) : h * (a - b) = h * a - h * b := by
  first
  | (rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]; done)
  | grind

theorem mul_half (h : Rat) : h * (1 / 2) = h / 2 := by
  first
  | (rw [Rat.div_def, Rat.div_def, Rat.one_mul]; done)
  | grind

theorem scale_sub_le {h a b c : Rat} (hh : 0 < h) (habc : a - b ≤ c) :
    h * a - h * b ≤ h * c := by
  rw [← mul_sub']
  exact Rat.mul_le_mul_of_nonneg_left habc (Rat.le_of_lt hh)

theorem scale_sub_lt {h a b c : Rat} (hh : 0 < h) (habc : a - b < c) :
    h * a - h * b < h * c := by
  rw [← mul_sub']
  exact Rat.mul_lt_mul_of_pos_left habc hh

theorem div_nonneg_of_pos {h x : Rat} (hh : 0 < h) (hx : 0 ≤ x) : 0 ≤ x / h := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg hx (Rat.le_of_lt (Rat.inv_pos.mpr hh))

theorem div_neg_of_pos {h x : Rat} (hh : 0 < h) (hx : x < 0) : x / h < 0 := by
  rw [Rat.div_def]
  exact (Rat.mul_neg_iff_of_pos_right (Rat.inv_pos.mpr hh)).mpr hx

theorem abs_le_of_bounds {a c : Rat} (h1 : -c ≤ a) (h2 : a ≤ c) : Rat.abs a ≤ c := by
  simp only [Rat.abs]
  split
  · exact h2
  · exact Rat.neg_le_iff.mpr h1

/-! ## Floor and ceiling -/

theorem lt_floor_add_one' (t : Rat) : t < (t.floor : Rat) + 1 := by
  have h := Rat.lt_floor_add_one t
  rw [Rat.intCast_add, Rat.intCast_one] at h
  exact h

theorem floor_eq_of {a : Rat} {k : Int} (h1 : (k : Rat) ≤ a) (h2 : a < (k : Rat) + 1) :
    a.floor = k := by
  have e1 : k ≤ a.floor := Rat.le_floor_iff.mpr h1
  have e2 : a.floor < k + 1 := by
    apply Rat.floor_lt_iff.mpr
    first
    | (rw [Rat.intCast_add, Rat.intCast_one]; exact h2)
    | (push_cast; exact h2)
  omega

theorem ceil_eq_of {a : Rat} {k : Int} (h1 : (k : Rat) - 1 < a) (h2 : a ≤ (k : Rat)) :
    a.ceil = k := by
  have e1 : a.ceil ≤ k := Rat.ceil_le_iff.mpr h2
  have e2 : k - 1 < a.ceil := by
    apply Rat.lt_ceil_iff.mpr
    first
    | (rw [Rat.intCast_sub, Rat.intCast_one]; exact h1)
    | (push_cast; exact h1)
  omega

theorem floor_zero : (0 : Rat).floor = 0 := by
  first
  | exact Rat.floor_intCast 0
  | decide +kernel

theorem ceil_zero : (0 : Rat).ceil = 0 := by
  first
  | exact Rat.ceil_intCast 0
  | decide +kernel

theorem ceil_mono {t u : Rat} (htu : t ≤ u) : t.ceil ≤ u.ceil :=
  Rat.ceil_le_iff.mpr (Rat.le_trans htu Rat.le_ceil)

theorem floor_le_ceil (t : Rat) : t.floor ≤ t.ceil :=
  Rat.intCast_le_intCast.mp (Rat.le_trans (Rat.floor_le t) Rat.le_ceil)

theorem ceil_nonpos {t : Rat} (ht : t ≤ 0) : t.ceil ≤ 0 := by
  apply Rat.ceil_le_iff.mpr
  first
  | exact ht
  | (rw [Rat.intCast_zero]; exact ht)
  | simpa using ht

theorem floor_nonneg {t : Rat} (ht : 0 ≤ t) : 0 ≤ t.floor := by
  apply Rat.le_floor_iff.mpr
  first
  | exact ht
  | (rw [Rat.intCast_zero]; exact ht)
  | simpa using ht

theorem floor_neg (t : Rat) : (-t).floor = -t.ceil := by
  have := Rat.ceil_eq_neg_floor_neg t
  omega

theorem ceil_neg (t : Rat) : (-t).ceil = -t.floor := by
  have h := Rat.ceil_eq_neg_floor_neg (-t)
  rw [Rat.neg_neg] at h
  exact h

/-! ## Rounding to nearest: ties up and ties down -/

theorem roundHalfUp_le (t : Rat) : (roundHalfUp t : Rat) ≤ t + 1 / 2 :=
  Rat.floor_le (t + 1 / 2)

theorem lt_roundHalfUp (t : Rat) : t - 1 / 2 < (roundHalfUp t : Rat) := by
  have h := lt_floor_add_one' (t + 1 / 2)
  unfold roundHalfUp
  grind

theorem le_roundHalfDown (t : Rat) : t - 1 / 2 ≤ (roundHalfDown t : Rat) :=
  Rat.le_ceil (x := t - 1 / 2)

theorem roundHalfDown_lt (t : Rat) : (roundHalfDown t : Rat) < t + 1 / 2 := by
  have h : ((t - 1 / 2).ceil : Rat) < t - 1 / 2 + 1 := Rat.ceil_lt (x := t - 1 / 2)
  unfold roundHalfDown
  grind

theorem roundHalfDown_le_roundHalfUp (t : Rat) : roundHalfDown t ≤ roundHalfUp t := by
  unfold roundHalfDown
  exact Rat.ceil_le_iff.mpr (Rat.le_of_lt (lt_roundHalfUp t))

theorem roundHalfUp_le_roundHalfDown_add_one (t : Rat) :
    roundHalfUp t ≤ roundHalfDown t + 1 := by
  have h : (roundHalfUp t : Rat) ≤ ((roundHalfDown t + 1 : Int) : Rat) := by
    rw [Rat.intCast_add, Rat.intCast_one]
    have h1 := roundHalfUp_le t
    have h2 := le_roundHalfDown t
    grind
  exact Rat.intCast_le_intCast.mp h

theorem roundHalfUp_intCast (k : Int) : roundHalfUp (k : Rat) = k := by
  unfold roundHalfUp
  exact floor_eq_of (by grind) (by grind)

theorem roundHalfDown_intCast (k : Int) : roundHalfDown (k : Rat) = k := by
  unfold roundHalfDown
  exact ceil_eq_of (by grind) (by grind)

theorem roundHalfUp_zero : roundHalfUp 0 = 0 := by
  first
  | exact roundHalfUp_intCast 0
  | decide +kernel

theorem roundHalfUp_neg (t : Rat) : roundHalfUp (-t) = -roundHalfDown t := by
  unfold roundHalfUp roundHalfDown
  rw [show -t + 1 / 2 = -(t - 1 / 2) by grind]
  exact floor_neg (t - 1 / 2)

theorem roundHalfDown_neg (t : Rat) : roundHalfDown (-t) = -roundHalfUp t := by
  unfold roundHalfUp roundHalfDown
  rw [show -t - 1 / 2 = -(t + 1 / 2) by grind]
  exact ceil_neg (t + 1 / 2)

theorem roundHalfEven_neg (t : Rat) : roundHalfEven (-t) = -roundHalfEven t := by
  have hup := roundHalfUp_neg t
  have hdn := roundHalfDown_neg t
  have hle := roundHalfDown_le_roundHalfUp t
  have hle1 := roundHalfUp_le_roundHalfDown_add_one t
  unfold roundHalfEven
  rw [hup, hdn]
  repeat' split
  all_goals omega

/-! ## Integers within one half -/

/-- `k` is within `1/2` of `t`. -/
structure Near (k : Int) (t : Rat) : Prop where
  lower : t - 1 / 2 ≤ (k : Rat)
  upper : (k : Rat) ≤ t + 1 / 2

theorem near_up (t : Rat) : Near (roundHalfUp t) t :=
  ⟨Rat.le_of_lt (lt_roundHalfUp t), roundHalfUp_le t⟩

theorem near_down (t : Rat) : Near (roundHalfDown t) t :=
  ⟨le_roundHalfDown t, Rat.le_of_lt (roundHalfDown_lt t)⟩

theorem near_even (t : Rat) : Near (roundHalfEven t) t := by
  unfold roundHalfEven
  split
  · exact near_up t
  · split
    · exact near_up t
    · exact near_down t

theorem near_round_nearestTiesEven (t : Rat) : Near (round .nearestTiesEven t) t :=
  near_even t

theorem near_round_nearestTiesAway (t : Rat) : Near (round .nearestTiesAway t) t := by
  show Near (if 0 ≤ t then roundHalfUp t else roundHalfDown t) t
  split
  · exact near_up t
  · exact near_down t

theorem near_round_nearestTiesUp (t : Rat) : Near (round .nearestTiesUp t) t :=
  near_up t

theorem near_round_nearestTiesDown (t : Rat) : Near (round .nearestTiesDown t) t :=
  near_down t

/-- Two integers within `1/2` of `t < u` are ordered. -/
theorem near_mono {t u : Rat} {a b : Int} (ha : Near a t) (hb : Near b u) (htu : t < u) :
    a ≤ b := by
  have h : (a : Rat) < ((b + 1 : Int) : Rat) := by
    rw [Rat.intCast_add, Rat.intCast_one]
    have h1 := ha.upper
    have h2 := hb.lower
    grind
  have := Rat.intCast_lt_intCast.mp h
  omega

/-! ## Rounding: integers are fixed points -/

theorem round_intCast (m : Mode) (k : Int) : round m (k : Rat) = k := by
  have hf : (k : Rat).floor = k := Rat.floor_intCast k
  have hc : (k : Rat).ceil = k := Rat.ceil_intCast k
  have hu : roundHalfUp (k : Rat) = k := roundHalfUp_intCast k
  have hd : roundHalfDown (k : Rat) = k := roundHalfDown_intCast k
  cases m with
  | floor => exact hf
  | ceil => exact hc
  | towardZero =>
    show (if 0 ≤ (k : Rat) then (k : Rat).floor else (k : Rat).ceil) = k
    split <;> assumption
  | awayFromZero =>
    show (if 0 ≤ (k : Rat) then (k : Rat).ceil else (k : Rat).floor) = k
    split <;> assumption
  | nearestTiesEven =>
    show roundHalfEven (k : Rat) = k
    unfold roundHalfEven
    rw [hu, hd]
    all_goals simp
  | nearestTiesAway =>
    show (if 0 ≤ (k : Rat) then roundHalfUp (k : Rat) else roundHalfDown (k : Rat)) = k
    split <;> assumption
  | nearestTiesUp => exact hu
  | nearestTiesDown => exact hd

/-! ## Rounding is monotone -/

theorem towardZero_mono {t u : Rat} (htu : t ≤ u) :
    round .towardZero t ≤ round .towardZero u := by
  show (if 0 ≤ t then t.floor else t.ceil) ≤ (if 0 ≤ u then u.floor else u.ceil)
  by_cases ht : 0 ≤ t
  · rw [if_pos ht, if_pos (Rat.le_trans ht htu)]
    exact Rat.floor_monotone htu
  · rw [if_neg ht]
    by_cases hu : 0 ≤ u
    · rw [if_pos hu]
      have h1 := ceil_nonpos (Rat.le_of_lt (Rat.not_le.mp ht))
      have h2 := floor_nonneg hu
      omega
    · rw [if_neg hu]
      exact ceil_mono htu

theorem awayFromZero_mono {t u : Rat} (htu : t ≤ u) :
    round .awayFromZero t ≤ round .awayFromZero u := by
  show (if 0 ≤ t then t.ceil else t.floor) ≤ (if 0 ≤ u then u.ceil else u.floor)
  by_cases ht : 0 ≤ t
  · rw [if_pos ht, if_pos (Rat.le_trans ht htu)]
    exact ceil_mono htu
  · rw [if_neg ht]
    by_cases hu : 0 ≤ u
    · rw [if_pos hu]
      exact Int.le_trans (Rat.floor_monotone htu) (floor_le_ceil u)
    · rw [if_neg hu]
      exact Rat.floor_monotone htu

theorem round_mono_of_near {m : Mode} (hnear : ∀ t, Near (round m t) t) {t u : Rat}
    (htu : t ≤ u) : round m t ≤ round m u := by
  rcases Rat.le_iff_lt_or_eq.mp htu with hlt | heq
  · exact near_mono (hnear t) (hnear u) hlt
  · subst heq
    exact Int.le_refl _

theorem round_mono (m : Mode) {t u : Rat} (htu : t ≤ u) : round m t ≤ round m u := by
  cases m with
  | floor => exact Rat.floor_monotone htu
  | ceil => exact ceil_mono htu
  | towardZero => exact towardZero_mono htu
  | awayFromZero => exact awayFromZero_mono htu
  | nearestTiesEven => exact round_mono_of_near near_round_nearestTiesEven htu
  | nearestTiesAway => exact round_mono_of_near near_round_nearestTiesAway htu
  | nearestTiesUp => exact round_mono_of_near near_round_nearestTiesUp htu
  | nearestTiesDown => exact round_mono_of_near near_round_nearestTiesDown htu

/-! ## Rounding and negation -/

/-- Negation for the modes that branch on the sign. -/
theorem ite_sign_neg {f g : Rat → Int} (hf : ∀ t, f (-t) = -g t) (hg : ∀ t, g (-t) = -f t)
    (h0 : f 0 = 0) (t : Rat) :
    (if 0 ≤ -t then f (-t) else g (-t)) = -(if 0 ≤ t then f t else g t) := by
  by_cases h1 : 0 ≤ t
  · by_cases h2 : 0 ≤ -t
    · have ht : t = 0 := Rat.nonneg_antisymm h1 h2
      subst ht
      rw [if_pos h2, if_pos h1, Rat.neg_zero, h0]
      all_goals omega
    · rw [if_neg h2, if_pos h1, hg]
  · have h2 : 0 ≤ -t := by
      have := Rat.not_le.mp h1
      grind
    rw [if_pos h2, if_neg h1, hf]

theorem round_neg (m : Mode) (t : Rat) : round m (-t) = -round m.neg t := by
  cases m with
  | floor => exact floor_neg t
  | ceil => exact ceil_neg t
  | towardZero =>
    exact ite_sign_neg (f := Rat.floor) (g := Rat.ceil) floor_neg ceil_neg floor_zero t
  | awayFromZero =>
    exact ite_sign_neg (f := Rat.ceil) (g := Rat.floor) ceil_neg floor_neg ceil_zero t
  | nearestTiesEven => exact roundHalfEven_neg t
  | nearestTiesAway =>
    exact ite_sign_neg (f := roundHalfUp) (g := roundHalfDown) roundHalfUp_neg roundHalfDown_neg
      roundHalfUp_zero t
  | nearestTiesUp => exact roundHalfUp_neg t
  | nearestTiesDown => exact roundHalfDown_neg t

/-! ## From rounding to quantization -/

theorem quantize_mul {h : Rat} (hh : h ≠ 0) (m : Mode) (t : Rat) :
    quantize h m (h * t) = h * (round m t : Rat) := by
  unfold quantize
  rw [mul_div_cancel_left hh]

theorem quantize_towardZero_of_nonneg {h x : Rat} (hh : 0 < h) (hx : 0 ≤ x) :
    quantize h .towardZero x = quantize h .floor x := by
  show h * ((if 0 ≤ x / h then (x / h).floor else (x / h).ceil : Int) : Rat) =
    h * ((x / h).floor : Rat)
  rw [if_pos (div_nonneg_of_pos hh hx)]

theorem quantize_towardZero_of_neg {h x : Rat} (hh : 0 < h) (hx : x < 0) :
    quantize h .towardZero x = quantize h .ceil x := by
  show h * ((if 0 ≤ x / h then (x / h).floor else (x / h).ceil : Int) : Rat) =
    h * ((x / h).ceil : Rat)
  rw [if_neg (Rat.not_le.mpr (div_neg_of_pos hh hx))]

theorem quantize_awayFromZero_of_nonneg {h x : Rat} (hh : 0 < h) (hx : 0 ≤ x) :
    quantize h .awayFromZero x = quantize h .ceil x := by
  show h * ((if 0 ≤ x / h then (x / h).ceil else (x / h).floor : Int) : Rat) =
    h * ((x / h).ceil : Rat)
  rw [if_pos (div_nonneg_of_pos hh hx)]

theorem quantize_awayFromZero_of_neg {h x : Rat} (hh : 0 < h) (hx : x < 0) :
    quantize h .awayFromZero x = quantize h .floor x := by
  show h * ((if 0 ≤ x / h then (x / h).ceil else (x / h).floor : Int) : Rat) =
    h * ((x / h).floor : Rat)
  rw [if_neg (Rat.not_le.mpr (div_neg_of_pos hh hx))]

/-! ## (a) The result is on the grid -/

theorem quantize_mem_grid (h : Rat) (m : Mode) (x : Rat) :
    ∃ k : Int, quantize h m x = h * (k : Rat) :=
  ⟨round m (x / h), rfl⟩

/-! ## (b) Idempotence -/

theorem quantize_idem {h : Rat} (hh : 0 < h) (m : Mode) (x : Rat) :
    quantize h m (quantize h m x) = quantize h m x := by
  show quantize h m (h * (round m (x / h) : Rat)) = h * (round m (x / h) : Rat)
  rw [quantize_mul (Rat.ne_of_gt hh), round_intCast]

/-! ## (c) Error bounds -/

theorem quantize_floor_error {h : Rat} (hh : 0 < h) (x : Rat) :
    quantize h .floor x ≤ x ∧ x - quantize h .floor x < h := by
  obtain ⟨t, rfl⟩ := exists_eq_mul (Rat.ne_of_gt hh) x
  rw [quantize_mul (Rat.ne_of_gt hh)]
  have h1 : h * (round .floor t : Rat) - h * t ≤ h * 0 :=
    scale_sub_le hh (by
      have := Rat.floor_le t
      show (t.floor : Rat) - t ≤ 0
      grind)
  have h2 : h * t - h * (round .floor t : Rat) < h * 1 :=
    scale_sub_lt hh (by
      have := lt_floor_add_one' t
      show t - (t.floor : Rat) < 1
      grind)
  rw [Rat.mul_zero] at h1
  rw [Rat.mul_one] at h2
  constructor <;> grind

theorem quantize_ceil_error {h : Rat} (hh : 0 < h) (x : Rat) :
    x ≤ quantize h .ceil x ∧ quantize h .ceil x - x < h := by
  obtain ⟨t, rfl⟩ := exists_eq_mul (Rat.ne_of_gt hh) x
  rw [quantize_mul (Rat.ne_of_gt hh)]
  have h1 : h * t - h * (round .ceil t : Rat) ≤ h * 0 :=
    scale_sub_le hh (by
      have := Rat.le_ceil (x := t)
      show t - (t.ceil : Rat) ≤ 0
      grind)
  have h2 : h * (round .ceil t : Rat) - h * t < h * 1 :=
    scale_sub_lt hh (by
      have := Rat.ceil_lt (x := t)
      show (t.ceil : Rat) - t < 1
      grind)
  rw [Rat.mul_zero] at h1
  rw [Rat.mul_one] at h2
  constructor <;> grind

theorem quantize_towardZero_error {h : Rat} (hh : 0 < h) (x : Rat) :
    (0 ≤ x → quantize h .towardZero x ≤ x ∧ x - quantize h .towardZero x < h) ∧
    (x < 0 → x ≤ quantize h .towardZero x ∧ quantize h .towardZero x - x < h) := by
  constructor
  · intro hx
    rw [quantize_towardZero_of_nonneg hh hx]
    exact quantize_floor_error hh x
  · intro hx
    rw [quantize_towardZero_of_neg hh hx]
    exact quantize_ceil_error hh x

theorem quantize_awayFromZero_error {h : Rat} (hh : 0 < h) (x : Rat) :
    (0 ≤ x → x ≤ quantize h .awayFromZero x ∧ quantize h .awayFromZero x - x < h) ∧
    (x < 0 → quantize h .awayFromZero x ≤ x ∧ x - quantize h .awayFromZero x < h) := by
  constructor
  · intro hx
    rw [quantize_awayFromZero_of_nonneg hh hx]
    exact quantize_ceil_error hh x
  · intro hx
    rw [quantize_awayFromZero_of_neg hh hx]
    exact quantize_floor_error hh x

theorem quantize_error_of_near {h : Rat} (hh : 0 < h) (m : Mode)
    (hnear : ∀ t, Near (round m t) t) (x : Rat) :
    Rat.abs (quantize h m x - x) ≤ h / 2 := by
  obtain ⟨t, rfl⟩ := exists_eq_mul (Rat.ne_of_gt hh) x
  rw [quantize_mul (Rat.ne_of_gt hh)]
  have hk := hnear t
  have h1 : h * (round m t : Rat) - h * t ≤ h * (1 / 2) :=
    scale_sub_le hh (by have := hk.upper; grind)
  have h2 : h * t - h * (round m t : Rat) ≤ h * (1 / 2) :=
    scale_sub_le hh (by have := hk.lower; grind)
  rw [mul_half] at h1 h2
  apply abs_le_of_bounds
  · grind
  · exact h1

theorem quantize_nearestTiesEven_error {h : Rat} (hh : 0 < h) (x : Rat) :
    Rat.abs (quantize h .nearestTiesEven x - x) ≤ h / 2 :=
  quantize_error_of_near hh _ near_round_nearestTiesEven x

theorem quantize_nearestTiesAway_error {h : Rat} (hh : 0 < h) (x : Rat) :
    Rat.abs (quantize h .nearestTiesAway x - x) ≤ h / 2 :=
  quantize_error_of_near hh _ near_round_nearestTiesAway x

theorem quantize_nearestTiesUp_error {h : Rat} (hh : 0 < h) (x : Rat) :
    Rat.abs (quantize h .nearestTiesUp x - x) ≤ h / 2 :=
  quantize_error_of_near hh _ near_round_nearestTiesUp x

theorem quantize_nearestTiesDown_error {h : Rat} (hh : 0 < h) (x : Rat) :
    Rat.abs (quantize h .nearestTiesDown x - x) ≤ h / 2 :=
  quantize_error_of_near hh _ near_round_nearestTiesDown x

/-! ## (d) Monotonicity -/

theorem quantize_mono {h : Rat} (hh : 0 < h) (m : Mode) {x y : Rat} (hxy : x ≤ y) :
    quantize h m x ≤ quantize h m y := by
  obtain ⟨t, rfl⟩ := exists_eq_mul (Rat.ne_of_gt hh) x
  obtain ⟨u, rfl⟩ := exists_eq_mul (Rat.ne_of_gt hh) y
  rw [quantize_mul (Rat.ne_of_gt hh), quantize_mul (Rat.ne_of_gt hh)]
  have htu : t ≤ u := Rat.le_of_mul_le_mul_left hxy hh
  exact Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (round_mono m htu))
    (Rat.le_of_lt hh)

/-! ## (e) Sign symmetry -/

theorem quantize_neg {h : Rat} (hh : 0 < h) (m : Mode) (x : Rat) :
    quantize h m (-x) = -quantize h m.neg x := by
  obtain ⟨t, rfl⟩ := exists_eq_mul (Rat.ne_of_gt hh) x
  rw [← Rat.mul_neg, quantize_mul (Rat.ne_of_gt hh), quantize_mul (Rat.ne_of_gt hh), round_neg,
    Rat.intCast_neg, Rat.mul_neg]

end ExactQuantization
