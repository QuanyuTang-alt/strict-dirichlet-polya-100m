/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Basics.Geometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

/-! # Profiles, cutoffs and the radial parameter -/

/-! ## Real multipliers, level averaging and the masks

Coordinates use zero-based indices. The first fifty axes are numbered 0 to 49.
All decimals denote exact real numbers. The arguments of the masks are the
signed coordinates. The Boolean flag is true on the first list.
-/

@[expose] public section
noncomputable section
namespace StrictPolya

open HighDimPolya MeasureTheory

/-- The reciprocal mixture of exponentials used at the counting level. -/
def levelProfile (s : ℝ) : ℝ :=
  (0.938 * Real.exp (-0.35 * s) + 0.062 * Real.exp (-2 * s))⁻¹

/-- The share of the faster exponential in the denominator. -/
def levelShare (s : ℝ) : ℝ := 0.062 * Real.exp (-2 * s) * levelProfile s

/-- Logarithmic derivative of the reciprocal mixture. -/
def levelSlope (s : ℝ) : ℝ := 0.35 + 1.65 * levelShare s

/-- First derivative of the level profile. -/
def levelProfileDeriv (s : ℝ) : ℝ := levelSlope s * levelProfile s

/-- Inverse of the level profile, evaluated at positive arguments. -/
def levelInverse : ℝ → ℝ := Function.invFun levelProfile

/-- Symmetric triangular density with half-width 0.45 h. -/
def levelWeight (h y : ℝ) : ℝ := max 0 (1 - |y - 1| / (0.45 * h)) / (0.45 * h)

/-- The level average in the two coordinates y and l = F⁻¹(y). -/
def levelAverage (h : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y, levelWeight h y * f y (levelInverse y)

/-- Number of early axes on the first list. -/
def earlyLength (d : ℕ) : ℕ := ⌈300 * Real.log (d : ℝ)⌉₊

/-- Width of the main random shift on the given axis. -/
def shiftWidth (d j : ℕ) : ℝ :=
  if j < 50 then 0.72
  else if j < 1500 then max (0.45 * (0.94 : ℝ) ^ (j - 50)) 0.00025
  else 0.45 * (0.94 : ℝ) ^ (j - 50) + 1 / (d : ℝ) ^ 2

/-- Uniform cap for the sum of the two shifts. -/
def shiftCap (d j : ℕ) : ℝ :=
  shiftWidth d j + if j < 1500 then 0.00025 else 0

/-- Main random variable density. -/
def shiftDensity (z : ℝ) : ℝ :=
  if z ∈ Set.Icc (-1 : ℝ) 1 then 3003 / 2048 * (1 - z ^ 2) ^ 6 else 0

variable {d : ℕ}

/-- Shift in coordinates of the chosen orthogonal frame. The j-th component
of u is the mean of three uniform variables in the head. -/
def frequencyShift (z u : Ambient d) : Ambient d :=
  WithLp.toLp 2 (fun j : Fin d =>
    shiftWidth d j * z j + if j.val < 1500 then 0.0005 * (u j - 1 / 2) else 0)

/-- Normalized energy minus squared frequency. -/
def radialGap (ξ : Ambient d) : ℝ := (d : ℝ) / 2 - ‖ξ‖ ^ 2

/-- Exponential profile used in the pressure argument. -/
def pressureSymbol (ξ : Ambient d) : ℝ := Real.exp (radialGap ξ / (11 / 5))

/-- Shift-independent upper bound for the linear term in the shifted gap. -/
def shiftEnvelope (ξ : Ambient d) : ℝ := 2 * ∑ j : Fin d, shiftCap d j * |ξ j|

/-- Unit ramp clipped at both endpoints. -/
def clipUnit (x : ℝ) : ℝ := min 1 (max 0 x)

/-- Lower cutoff at s + Z = −9.69, reaching one at −3.8. -/
def taper (ξ : Ambient d) : ℝ :=
  clipUnit ((radialGap ξ + shiftEnvelope ξ + 9.69) / 5.89)

/-- Central taper on the interval [0.493, 0.495] in squared radius over d. -/
def centerTaper (ξ : Ambient d) : ℝ :=
  clipUnit ((0.495 - ‖ξ‖ ^ 2 / (d : ℝ)) / 0.002)

/-- Tapered multiplier Q, with displacement ρ and central shift variable z₀. -/
def rowMultiplier (ρ : Ambient d) (z₀ : ℝ) (ξ : Ambient d) : ℝ :=
  taper ξ * levelProfile (radialGap (ξ + ρ) - 0.1 * (1 + z₀) * centerTaper ξ)

/-- Shift-independent majorant Γ. -/
def rowMajorant (ξ : Ambient d) : ℝ :=
  if -9.69 ≤ radialGap ξ + shiftEnvelope ξ then
    3 * levelProfile (radialGap ξ + shiftEnvelope ξ)
  else 0

/-- Left endpoint of the entry mask. -/
def lowerEdge (j : ℕ) : ℝ := if j < 50 then 0.83 else 0.58

/-- Lower endpoint of the interval on which an axis cannot be missed. -/
def missEdge (j : ℕ) : ℝ := lowerEdge j + 0.090002

/-- Mask on the new row. -/
def maskH (first : Bool) (j : ℕ) (x : ℝ) : ℝ :=
  min (clipUnit ((x - lowerEdge j) / 0.000001))
    (if first then clipUnit ((2.4 - x) / 0.000001) else 1)

/-- Rotation angle between the central row and the new row. -/
def maskTheta (first : Bool) (j : ℕ) (x : ℝ) : ℝ :=
  Real.pi / 2 *
    min (clipUnit ((x - lowerEdge j - 0.000001) / 0.09))
      (if first then clipUnit ((2.399999 - x) / 0.09) else 1)

/-- Mask retained on the central row after the rotation. -/
def maskG (first : Bool) (j : ℕ) (x : ℝ) : ℝ :=
  1 - min (clipUnit ((x - lowerEdge j - 0.090001) / 0.000001))
    (if first then clipUnit ((2.309999 - x) / 0.000001) else 1)

/-- An unsigned coordinate misses its target interval. -/
def axisMiss (j : ℕ) (x : ℝ) : Prop := |x| ∉ Set.Icc (missEdge j) 2.309998

end StrictPolya
end
end

/-! ## The three masks for a signed coordinate -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set


theorem clipUnit_bounds (x : ℝ) : 0 ≤ clipUnit x ∧ clipUnit x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem clipUnit_zero {x : ℝ} (hx : x ≤ 0) : clipUnit x = 0 := by
  rw [clipUnit, max_eq_left hx, min_eq_right zero_le_one]

theorem clipUnit_one {x : ℝ} (hx : 1 ≤ x) : clipUnit x = 1 :=
  min_eq_left (hx.trans (le_max_right _ _))

theorem clipUnit_pos {x : ℝ} : 0 < clipUnit x ↔ 0 < x := by
  simp [clipUnit]

theorem clipUnit_continuous : Continuous clipUnit := by
  unfold clipUnit
  fun_prop

theorem lowerEdge_bounds (j : ℕ) : 0.58 ≤ lowerEdge j ∧ lowerEdge j ≤ 0.83 := by
  unfold lowerEdge
  split <;> norm_num

theorem maskH_continuous (first : Bool) (j : ℕ) : Continuous (maskH first j) := by
  unfold maskH clipUnit
  cases first <;> simp <;> fun_prop

theorem maskG_continuous (first : Bool) (j : ℕ) : Continuous (maskG first j) := by
  unfold maskG clipUnit
  cases first <;> simp <;> fun_prop

theorem maskTheta_continuous (first : Bool) (j : ℕ) : Continuous (maskTheta first j) := by
  unfold maskTheta clipUnit
  cases first <;> simp <;> fun_prop

theorem maskH_measurable (first : Bool) (j : ℕ) : Measurable (maskH first j) :=
  (maskH_continuous first j).measurable

theorem maskG_measurable (first : Bool) (j : ℕ) : Measurable (maskG first j) :=
  (maskG_continuous first j).measurable

theorem maskTheta_measurable (first : Bool) (j : ℕ) : Measurable (maskTheta first j) :=
  (maskTheta_continuous first j).measurable

private lemma clip_pair_bounds (first : Bool) (x y : ℝ) :
    0 ≤ min (clipUnit x) (if first then clipUnit y else (1 : ℝ)) ∧
      min (clipUnit x) (if first then clipUnit y else (1 : ℝ)) ≤ 1 := by
  refine ⟨le_min (clipUnit_bounds x).1 ?_, (min_le_left _ _).trans (clipUnit_bounds x).2⟩
  split
  · exact (clipUnit_bounds y).1
  · exact zero_le_one

theorem maskH_bounds (first : Bool) (j : ℕ) (x : ℝ) :
    0 ≤ maskH first j x ∧ maskH first j x ≤ 1 := clip_pair_bounds first _ _

theorem maskG_bounds (first : Bool) (j : ℕ) (x : ℝ) :
    0 ≤ maskG first j x ∧ maskG first j x ≤ 1 :=
  ⟨sub_nonneg.mpr (clip_pair_bounds first _ _).2, sub_le_self _ (clip_pair_bounds first _ _).1⟩

theorem maskTheta_bounds (first : Bool) (j : ℕ) (x : ℝ) :
    0 ≤ maskTheta first j x ∧ maskTheta first j x ≤ Real.pi / 2 :=
  ⟨mul_nonneg (half_pos Real.pi_pos).le (clip_pair_bounds first _ _).1,
    mul_le_of_le_one_right (half_pos Real.pi_pos).le (clip_pair_bounds first _ _).2⟩

private lemma pair_pos {first : Bool} {x y : ℝ}
    (h : 0 < min (clipUnit x) (if first then clipUnit y else (1 : ℝ))) :
    0 < x ∧ (first = true → 0 < y) := by
  obtain ⟨hx,hy⟩ := lt_min_iff.mp h
  refine ⟨clipUnit_pos.mp hx, fun hf => ?_⟩
  rw [ite_eq_left hf] at hy
  exact clipUnit_pos.mp hy

private lemma pair_one {first : Bool} {x y : ℝ}
    (hx : 1 ≤ x) (hy : first = true → 1 ≤ y) :
    min (clipUnit x) (if first then clipUnit y else (1 : ℝ)) = 1 := by
  rw [clipUnit_one hx]
  split
  · rename_i hf
    rw [clipUnit_one (hy hf), min_self]
  · exact min_self _

private lemma pair_pos_of_ne {first : Bool} {x y : ℝ}
    (h : min (clipUnit x) (if first then clipUnit y else (1 : ℝ)) ≠ 0) :
    0 < x ∧ (first = true → 0 < y) :=
  pair_pos ((clip_pair_bounds first x y).1.lt_of_ne h.symm)

theorem maskH_pos {first : Bool} {j : ℕ} {x : ℝ} (hx : 0 < maskH first j x) :
    lowerEdge j < x ∧ (first = true → x < 2.4) := by
  obtain ⟨h,h'⟩ := pair_pos hx
  constructor
  · exact sub_pos.mp ((div_pos_iff_of_pos_right (by norm_num)).mp h)
  · exact fun hf => sub_pos.mp ((div_pos_iff_of_pos_right (by norm_num)).mp (h' hf))

theorem maskG_zero {first : Bool} {j : ℕ} {x : ℝ}
    (hx : missEdge j ≤ x) (hx' : first = true → x ≤ 2.309998) :
    maskG first j x = 0 := by
  unfold missEdge at hx
  unfold maskG
  rw [pair_one _ _, sub_self]
  · apply (le_div_iff₀ (by norm_num)).mpr
    norm_num at hx ⊢
    linarith only [hx]
  · intro hf
    apply (le_div_iff₀ (by norm_num)).mpr
    specialize hx' hf
    norm_num at hx' ⊢
    linarith only [hx']

theorem maskH_eq_one_of_maskTheta_ne_zero {first : Bool} {j : ℕ} {x : ℝ}
    (ht : maskTheta first j x ≠ 0) : maskH first j x = 1 := by
  unfold maskTheta at ht
  obtain ⟨h,h'⟩ := pair_pos_of_ne (right_ne_zero_of_mul ht)
  apply pair_one
  · apply (le_div_iff₀ (by norm_num)).mpr
    have ht' := (div_pos_iff_of_pos_right (by norm_num)).mp h
    norm_num at ht' ⊢
    linarith only [ht']
  · intro hf
    apply (le_div_iff₀ (by norm_num)).mpr
    have ht' := (div_pos_iff_of_pos_right (by norm_num)).mp (h' hf)
    norm_num at ht' ⊢
    linarith only [ht']

theorem maskTheta_eq_half_pi_of_maskG_ne_one {first : Bool} {j : ℕ} {x : ℝ}
    (hg : maskG first j x ≠ 1) : maskTheta first j x = Real.pi / 2 := by
  unfold maskG at hg
  obtain ⟨h,h'⟩ := pair_pos_of_ne (mt (fun e => (congrArg (fun y : ℝ => 1 - y) e).trans
    (sub_zero 1)) hg)
  unfold maskTheta
  rw [pair_one _ _, mul_one]
  · apply (le_div_iff₀ (by norm_num)).mpr
    have ht' := (div_pos_iff_of_pos_right (by norm_num)).mp h
    norm_num at ht' ⊢
    linarith only [ht']
  · intro hf
    apply (le_div_iff₀ (by norm_num)).mpr
    have ht' := (div_pos_iff_of_pos_right (by norm_num)).mp (h' hf)
    norm_num at ht' ⊢
    linarith only [ht']

theorem mask_cases (first : Bool) (j : ℕ) (x : ℝ) :
    maskTheta first j x = 0 ∧ maskG first j x = 1 ∨
    maskH first j x = 1 ∧ maskG first j x = 1 ∨
    maskTheta first j x = Real.pi / 2 ∧ maskH first j x = 1 := by
  by_cases hg : maskG first j x = 1
  · by_cases ht : maskTheta first j x = 0
    · exact .inl ⟨ht,hg⟩
    · exact .inr (.inl ⟨maskH_eq_one_of_maskTheta_ne_zero ht,hg⟩)
  · have ht := maskTheta_eq_half_pi_of_maskG_ne_one hg
    exact .inr (.inr ⟨ht,maskH_eq_one_of_maskTheta_ne_zero (ht ▸ (half_pos Real.pi_pos).ne')⟩)

end StrictPolya
end
end

/-! ## Logarithmic estimates for the early coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 650000

theorem pi_bounds : 3.1415926 < π ∧ π < 3.1415927 :=
  ⟨lt_trans (by norm_num) pi_gt_d20, lt_trans pi_lt_d20 (by norm_num)⟩

/-- A cubic upper bound for the logarithm on the negative half of its Taylor interval. -/
lemma log_one_sub_cubic_le {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    log (1 - x) ≤ -x - x^2 / 2 - x^3 / 3 := by
  let f (u : ℝ) := log (1-u) + u + u^2 / 2 + u^3 / 3
  have hd (u : ℝ) (hu : u ∈ Ico (0:ℝ) 1) : HasDerivAt f (-(u^3) / (1-u)) u := by
    have h := (sub_pos.mpr hu.2).ne'
    have hd := (hasDerivAt_id' u)
    convert ((((hd.const_sub 1).log h).add hd).add ((hd.pow 2).div_const 2)).add
      ((hd.pow 3).div_const 3) using 1
    norm_num
    field_simp
    ring
  have hm : AntitoneOn f (Ico (0:ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _)
      (fun u hu => (hd _ hu).continuousAt.continuousWithinAt)
      (f' := fun u => -(u^3)/(1-u))
      (fun u hu => (hd _ (interior_subset hu)).hasDerivWithinAt) ?_
    intro u hu
    obtain ⟨h0,h1⟩ := interior_subset hu
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg h0 3)) (sub_pos.mpr h1).le
  have h := hm (show (0:ℝ) ∈ Ico 0 1 by norm_num) ⟨hx,hx'⟩ hx
  simp only [f, sub_zero, log_one] at h
  linarith only [h]

lemma log_one_sub_quadratic_le {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    log (1-x) ≤ -x - x^2 / 2 :=
  (log_one_sub_cubic_le hx hx').trans (sub_le_self _ (by positivity))

lemma log_dimension_lower {D : ℝ} (hD : 100000000 ≤ D) : 6 ≤ log D := by
  have h : 0 < D := by linarith only [hD]
  rw [le_log_iff_exp_le h]
  refine le_trans ?_ hD
  rw [show (6:ℝ) = ((6:ℕ):ℝ) * 1 by norm_num, exp_natCast_mul]
  exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 6).trans (by norm_num)

lemma log_base_upper : log 100000000 ≤ 19 := by
  rw [log_le_iff_le_exp (by norm_num), show (19:ℝ) = ((19:ℕ):ℝ)*1 by norm_num, exp_natCast_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 19)

theorem log_square_div_antitone {C : ℝ} (hC : 0 ≤ C) :
    AntitoneOn (fun D : ℝ => (300 * log D + C)^2 / D) (Ici 100000000) := by
  have hd (D : ℝ) (hD : D ∈ Ici (100000000:ℝ)) :
      HasDerivAt (fun x : ℝ => (300 * log x + C)^2 / x)
        ((300 * log D + C) * (600 - (300 * log D + C)) / D^2) D := by
    have h0 : 0 < D := lt_of_lt_of_le (by norm_num) hD
    convert ((((hasDerivAt_log h0.ne').const_mul 300).add_const C).pow 2).div
      (hasDerivAt_id' D) h0.ne' using 1
    norm_num
    field_simp
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x hx => (hd _ hx).continuousAt.continuousWithinAt)
    (f' := fun D => (300 * log D + C) * (600 - (300 * log D + C)) / D^2)
    (fun x hx => (hd _ (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hl := log_dimension_lower (interior_subset hx)
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hC,hl]) (by linarith only [hC,hl]))
    (sq_nonneg _)

theorem log_square_div_bound {D : ℝ} (hD : 100000000 ≤ D) :
    (300 * log D + 4)^2 / D ≤ 0.326 := by
  apply (log_square_div_antitone (by norm_num : (0:ℝ) ≤ 4) (mem_Ici.mpr le_rfl) hD hD).trans
  have hl := log_dimension_lower (D := 100000000) le_rfl
  have hpow := pow_le_pow_left₀ (by linarith only [hl] : 0 ≤ 300*log 100000000 + 4)
    (show 300*log 100000000 + 4 ≤ 5704 by linarith only [log_base_upper]) 2
  exact (div_le_div_of_nonneg_right hpow (by norm_num)).trans (by norm_num)

theorem log_linear_bound {D : ℝ} (hD : 100000000 ≤ D) :
    300 * log D + 4 < D / 10000 := by
  have hD' : 0 < D := by linarith only [hD]
  have hs := (div_le_iff₀ hD').mp (log_square_div_bound hD)
  have ht := mul_le_mul_of_nonneg_right hD hD'.le
  by_contra! h
  have hu := pow_le_pow_left₀ (by positivity) h 2
  norm_num at hs
  linarith only [hs,ht,hu,hD']

theorem earlyLength_bounds {d : ℕ} (hd : 100000000 ≤ d) :
    1500 < earlyLength d ∧ earlyLength d < d - 1 := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hl := log_dimension_lower hd'
  have hu := log_linear_bound hd'
  unfold earlyLength
  have h1 := Nat.le_ceil (300 * log (d:ℝ))
  have h2 := Nat.ceil_lt_add_one (by linarith only [hl] : 0 ≤ 300 * log (d:ℝ))
  have h3 : (1500:ℝ) < ⌈300 * log (d:ℝ)⌉₊ := by linarith only [hl,h1]
  have h4 : (⌈300 * log (d:ℝ)⌉₊:ℝ) + 1 < d := by linarith only [hd',hu,h2]
  have h5 : ⌈300 * log (d:ℝ)⌉₊ + 1 < d := by exact_mod_cast h4
  exact ⟨by exact_mod_cast h3, by omega⟩

theorem earlyLength_upper {d : ℕ} (hd : 100000000 ≤ d) :
    (earlyLength d : ℝ) < 300 * log d + 1 := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  exact Nat.ceil_lt_add_one (by linarith only [log_dimension_lower hd'])

lemma geom_decay_pow {d : ℕ} (hd : 100000000 ≤ d) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (hk : 300 * log a ≤ -(k : ℝ)) :
    a ^ earlyLength d ≤ 1 / (d : ℝ)^k := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) := by linarith only [hd']
  have hlog : 0 ≤ log (d:ℝ) := by linarith only [log_dimension_lower hd']
  have ha' : log a ≤ 0 := by linarith only [hk, Nat.cast_nonneg (α := ℝ) k]
  rw [← log_le_log_iff (pow_pos ha _) (by positivity), log_pow, log_div one_ne_zero
    (pow_pos hp _).ne', log_one, log_pow]
  have hle : 300 * log (d:ℝ) ≤ earlyLength d := Nat.le_ceil _
  linarith only [mul_le_mul_of_nonneg_right hk hlog, mul_le_mul_of_nonpos_right hle ha']

theorem shift_decay_bound {d : ℕ} (hd : 100000000 ≤ d) :
    (0.94:ℝ) ^ earlyLength d ≤ 1 / (d:ℝ)^18 := by
  apply geom_decay_pow hd (by norm_num)
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 0.94)
  norm_num at h ⊢
  linarith only [h]

theorem miss_decay_bound {d : ℕ} (hd : 100000000 ≤ d) :
    (0.70:ℝ) ^ earlyLength d ≤ 1 / (d:ℝ)^106 := by
  apply geom_decay_pow hd (by norm_num)
  have h := log_one_sub_cubic_le (by norm_num : (0:ℝ) ≤ 0.30) (by norm_num)
  norm_num at h ⊢
  linarith only [h]

end StrictPolya
end
end

/-! ## Scalar enclosures from the exponential series -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

def sinSeries (x : ℝ) := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 + x ^ 17 / 355687428096000
def cosSeries (x : ℝ) := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 + x ^ 16 / 20922789888000

/-- A simultaneous Taylor enclosure. The remainder comes from a single complex exponential. -/
theorem trig_enclosure {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 2.5) :
    |sin x - sinSeries x| ≤ x^18 / 3201186852864000 ∧
    |cos x - cosSeries x| ≤ x^18 / 3201186852864000 := by
  have ht := Complex.exp_bound' (x := x * Complex.I) (n := 18) (by
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    norm_num at hb ⊢
    linarith)
  have he : (∑ j ∈ Finset.range 18, ((x : ℂ) * Complex.I) ^ j / j.factorial) =
      cosSeries x + sinSeries x * Complex.I := by
    norm_num [Finset.sum_range_succ, Nat.factorial, mul_pow]
    unfold sinSeries cosSeries
    push_cast
    ring
  rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, Complex.norm_I] at ht
  norm_num [Nat.factorial, show x ^ 18 / 6402373705728000 * 2 =
    x^18 / (3201186852864000 : ℝ) by ring] at ht
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at ht
  constructor
  · simpa only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, zero_add, add_zero,
      sub_zero] using (Complex.abs_im_le_norm _).trans ht
  · simpa only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, zero_add, add_zero,
      sub_zero] using (Complex.abs_re_le_norm _).trans ht


/-- Bounds when the angle is specified by a nearby rational. -/
theorem sin_bounds {x c e l u : ℝ} (hc : 0 ≤ c) (hb : c ≤ 2.5) (he : |x-c| ≤ e)
    (hl : l ≤ sinSeries c - c^18 / 3201186852864000 - e)
    (hu : sinSeries c + c^18 / 3201186852864000 + e ≤ u) :
    l ≤ sin x ∧ sin x ≤ u := by
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_sin_sub_sin_le x c |>.trans he)
  obtain ⟨h3, h4⟩ := abs_le.mp (trig_enclosure hc hb).1
  constructor <;> linarith

theorem cos_bounds {x c e l u : ℝ} (hc : 0 ≤ c) (hb : c ≤ 2.5) (he : |x-c| ≤ e)
    (hl : l ≤ cosSeries c - c^18 / 3201186852864000 - e)
    (hu : cosSeries c + c^18 / 3201186852864000 + e ≤ u) :
    l ≤ cos x ∧ cos x ≤ u := by
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_cos_sub_cos_le x c |>.trans he)
  obtain ⟨h3, h4⟩ := abs_le.mp (trig_enclosure hc hb).2
  constructor <;> linarith

theorem sinc_ge_rational {x l : ℝ} (hx : 0 < x) (hb : x ≤ 2.5)
    (hl : l * x ≤ sinSeries x - x^18 / 3201186852864000) :
    l ≤ sinc x := by
  rw [sinc_of_ne_zero hx.ne', le_div_iff₀ hx]
  linarith [(abs_le.mp (trig_enclosure hx.le hb).1).1]

def expSeries (x : ℝ) := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 + x ^ 10 / 3628800 + x ^ 11 / 39916800 + x ^ 12 / 479001600 + x ^ 13 / 6227020800 + x ^ 14 / 87178291200 + x ^ 15 / 1307674368000 + x ^ 16 / 20922789888000 + x ^ 17 / 355687428096000

theorem exp_enclosure {x : ℝ} (hx : |x| ≤ 1) :
    |exp x - expSeries x| ≤ |x|^18 / 3201186852864000 := by
  have ht := Real.exp_bound hx (n := 18) (by norm_num)
  have he : (∑ j ∈ Finset.range 18, x ^ j / j.factorial) = expSeries x := by
    norm_num [Finset.sum_range_succ, Nat.factorial, expSeries]
  rw [he] at ht
  refine ht.trans ?_
  norm_num [Nat.factorial]
  linarith [pow_nonneg (abs_nonneg x) 18]

theorem exp_bounds {x l u : ℝ} (hx : |x| ≤ 1)
    (hl : l ≤ expSeries x - |x|^18 / 3201186852864000)
    (hu : expSeries x + |x|^18 / 3201186852864000 ≤ u) :
    l ≤ exp x ∧ exp x ≤ u := by
  obtain ⟨h1,h2⟩ := abs_le.mp (exp_enclosure hx)
  constructor <;> linarith

theorem exp_bounds_scaled {x l u : ℝ} {n : ℕ} (hn : n ≠ 0) (hx : |x / n| ≤ 1)
    (hp : 0 ≤ expSeries (x/n) - |x/n|^18 / 3201186852864000)
    (hl : l ≤ (expSeries (x/n) - |x/n|^18 / 3201186852864000)^n)
    (hu : (expSeries (x/n) + |x/n|^18 / 3201186852864000)^n ≤ u) :
    l ≤ exp x ∧ exp x ≤ u := by
  obtain ⟨h1,h2⟩ := exp_bounds hx le_rfl le_rfl
  have he : exp x = exp (x / n) ^ n := by
    rw [← exp_natCast_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]
  rw [he]
  exact ⟨hl.trans (pow_le_pow_left₀ hp h1 _),
    (pow_le_pow_left₀ (exp_pos _).le h2 _).trans hu⟩

theorem rpow_bounds {x l u : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (h1 : l^n ≤ x^m) (h2 : x^m ≤ u^n) :
    l ≤ x ^ ((m:ℝ) / n) ∧ x ^ ((m:ℝ) / n) ≤ u := by
  have he : (x ^ ((m:ℝ) / n)) ^ n = x^m := by
    rw [← rpow_mul_natCast hx, div_mul_cancel₀ _ (by exact_mod_cast hn), rpow_natCast]
  rw [← pow_le_pow_iff_left₀ hl (rpow_nonneg hx _) hn, he,
    ← pow_le_pow_iff_left₀ (rpow_nonneg hx _) hu hn, he]
  exact ⟨h1,h2⟩

theorem sqrt_pi_bounds :
    1.7724538509055 ≤ √π ∧ √π ≤ 1.7724538509056 := by
  constructor
  · rw [le_sqrt (by norm_num) pi_pos.le]
    exact le_trans (by norm_num) pi_gt_d20.le
  · rw [sqrt_le_iff]
    exact ⟨by norm_num, pi_lt_d20.le.trans (by norm_num)⟩


end StrictPolya
end
end

/-! ## Monotonicity and logarithmic derivative of the cardinal sine -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped Topology
set_option maxHeartbeats 600000


theorem inc_Icc_of_deriv {a b : ℝ} {f g : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) (hn : ∀ x ∈ Ioo a b, 0 ≤ g x) :
    MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _) hc
  · rw [interior_Icc]; exact fun x hx => (hd x hx).hasDerivWithinAt
  · rwa [interior_Icc]

theorem dec_Icc_of_deriv {a b : ℝ} {f g : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) (hn : ∀ x ∈ Ioo a b, g x ≤ 0) :
    AntitoneOn f (Icc a b) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _) hc
  · rw [interior_Icc]; exact fun x hx => (hd x hx).hasDerivWithinAt
  · rwa [interior_Icc]

private theorem sin_sub_mul_cos_nonneg {x : ℝ} (hx : x ∈ Icc 0 π) :
    0 ≤ sin x - x*cos x := by
  have h : MonotoneOn (fun t => sin t - t*cos t) (Icc 0 π) := by
    apply inc_Icc_of_deriv (g := fun t => t*sin t) (by fun_prop)
    · intro t ht
      convert (hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t)) using 1
      ring
    · exact fun t ht => mul_nonneg ht.1.le (sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le)
  simpa using h (left_mem_Icc.mpr pi_pos.le) hx hx.1

theorem sinc_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sinc ((cos x * x - sin x) / x^2) x := by
  have h := (hasDerivAt_sin x).div (hasDerivAt_id' x) hx
  rw [mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact sinc_of_ne_zero hy

theorem sinc_antitone : AntitoneOn sinc (Icc 0 π) := by
  apply dec_Icc_of_deriv (g := fun x => (cos x * x - sin x) / x^2) continuous_sinc.continuousOn
  · exact fun _ hx => sinc_deriv hx.1.ne'
  · intro x hx
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [sin_sub_mul_cos_nonneg (Ioo_subset_Icc_self hx)]) (sq_nonneg _)

theorem sinc_mul_eq_sin (x : ℝ) : sinc x * x = sin x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]

/-- Minus the logarithmic derivative of sinc on the positive half of its first lobe. -/
def sincPenalty (x : ℝ) : ℝ := 1 / x - cos x / sin x

@[simp] theorem sincPenalty_zero : sincPenalty 0 = 0 := by simp [sincPenalty]

theorem sinc_log_deriv {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt sinc (-sincPenalty x * sinc x) x := by
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  convert sinc_deriv hx.1.ne' using 1
  rw [sincPenalty, sinc_of_ne_zero hx.1.ne']
  have h := hx.1
  field_simp
  ring

theorem sincPenalty_nonneg {x : ℝ} (hx : x ∈ Ico 0 π) : 0 ≤ sincPenalty x := by
  rcases hx.1.eq_or_lt with h|h
  · simp [← h]
  rw [sincPenalty, sub_nonneg, div_le_div_iff₀ (sin_pos_of_pos_of_lt_pi h hx.2) h]
  linarith [sin_sub_mul_cos_nonneg (Ico_subset_Icc_self hx)]

theorem sincPenalty_deriv {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt sincPenalty ((x^2 - sin x^2) / (x^2 * sin x^2)) x := by
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h := ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx.1.ne').sub
    ((hasDerivAt_cos x).div (hasDerivAt_sin x) hs.ne')
  convert h using 1
  · rfl
  have h0 := hx.1
  field_simp
  linear_combination -x^2 * sin_sq_add_cos_sq x

theorem sincPenalty_mono : MonotoneOn sincPenalty (Ioo 0 π) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun x => (x^2 - sin x^2) / (x^2 * sin x^2)) (convex_Ioo _ _)
  · exact fun x hx => (sincPenalty_deriv hx).continuousAt.continuousWithinAt
  · exact fun x hx => (sincPenalty_deriv (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact div_nonneg (sub_nonneg.mpr (sq_le_sq.mpr abs_sin_le_abs)) (by positivity)


private theorem sincPenalty_linear {c b x : ℝ} (hb : b < π) (hx : x ∈ Icc (0:ℝ) b)
    (h : ∀ t ∈ Ioo (0 : ℝ) b, 0 ≤ (2*c-1)*t*sin t + c*t^2*cos t) :
    sincPenalty x ≤ c*x := by
  have hm : MonotoneOn (fun t => t*cos t - (1-c*t^2)*sin t) (Icc 0 b) := by
    apply inc_Icc_of_deriv (g := fun t => (2*c-1)*t*sin t + c*t^2*cos t) (by fun_prop) _ h
    intro t ht
    have ht' := hasDerivAt_id' t
    convert (ht'.mul (hasDerivAt_cos t)).sub
      (((ht'.pow 2).const_mul c |>.const_sub 1).mul (hasDerivAt_sin t)) using 1
    simp only [Pi.pow_apply]
    ring
  rcases hx.1.eq_or_lt with h0|h0
  · simp [← h0]
  have h1 := hm (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  simp only [sin_zero, cos_zero, zero_mul, mul_zero, sub_zero] at h1
  have hs := sin_pos_of_pos_of_lt_pi h0 (hx.2.trans_lt hb)
  rw [sincPenalty]
  field_simp
  linarith only [h1]

theorem sincPenalty_le_half {x : ℝ} (hx : x ∈ Icc 0 (π/2)) : sincPenalty x ≤ 0.5*x := by
  apply sincPenalty_linear (by linarith [pi_pos] : π/2 < π) hx
  intro t ht
  have h := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [ht.1,pi_pos], ht.2.le⟩)
  norm_num
  positivity

theorem sincPenalty_le_small {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : sincPenalty x ≤ 0.4*x := by
  apply sincPenalty_linear (by linarith [pi_gt_d20] : 1 < π) hx
  intro t ht
  have h : 1/2 ≤ cos t := by nlinarith [one_sub_sq_div_two_le_cos (x := t),ht.1,ht.2]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t),mul_le_mul_of_nonneg_left
    (sin_le ht.1.le) ht.1.le]

theorem sincPenalty_le_large {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2.357) :
    sincPenalty x ≤ 1.45 := by
  rcases hx.1.eq_or_lt with h0|h0
  · rw [← h0, sincPenalty_zero]; norm_num
  have hp : 2.357 < π := by linarith [pi_gt_d20]
  refine (sincPenalty_mono ⟨h0,hx.2.trans_lt hp⟩ ⟨by norm_num,hp⟩ hx.2).trans ?_
  have hs : 0.706 ≤ sin 2.357 ∧ sin 2.357 ≤ 0.707 := by
    apply sin_bounds (c := 2.357) (e := 0) <;> norm_num [sinSeries]
  have hc : -0.708 ≤ cos 2.357 ∧ cos 2.357 ≤ -0.707 := by
    apply cos_bounds (c := 2.357) (e := 0) <;> norm_num [cosSeries]
  rw [sincPenalty]
  have hs' := sin_pos_of_pos_of_lt_pi (by norm_num) hp
  field_simp
  linarith only [hs.1,hc.1]

theorem neg_cos_le_two_sin {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2.357) :
    max 0 (-cos x) ≤ 2*sin x := by
  have hπ : x < π := by linarith [hx.2, pi_gt_d20]
  have h := sin_nonneg_of_nonneg_of_le_pi hx.1 hπ.le
  apply max_le (by positivity)
  rcases hx.1.eq_or_lt with h0|h0
  · rw [← h0]; norm_num
  have h1 := sincPenalty_le_large hx
  rw [sincPenalty] at h1
  have h2 : -cos x / sin x ≤ 2 := by
    rw [neg_div]
    linarith [one_div_pos.mpr h0]
  exact (div_le_iff₀ (sin_pos_of_pos_of_lt_pi h0 hπ)).mp h2


end StrictPolya
end
end

/-! ## Even upper bounds for the symmetrized Gaussian factor -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 600000

variable {u v a z T b : ℝ}

theorem cosh_quartic_upper (hu : 0 ≤ u) (hv : v ∈ Icc (0:ℝ) 1) :
    cosh (u*v) - (1+u^2*v^2/2) ≤ v^4 * (cosh u - (1+u^2/2)) := by
  have h1 := (hasSum_nat_add_iff' 2).mpr (hasSum_cosh (u*v))
  have h2 := ((hasSum_nat_add_iff' 2).mpr (hasSum_cosh u)).mul_left (v^4)
  norm_num [Finset.sum_range_succ, Nat.factorial,mul_pow] at h1 h2
  apply hasSum_le _ h1 h2
  intro n
  have h3 := pow_le_pow_of_le_one hv.1 hv.2 (by omega : 4 ≤ 2*(n+2))
  rw [← mul_div_assoc, mul_comm (v^4)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)

theorem sinh_quartic_upper (hu : 0 ≤ u) (hv : v ∈ Icc (0:ℝ) 1) :
    v * (sinh (u*v) - u*v) ≤ v^4 * (sinh u - u) := by
  have h1 := ((hasSum_nat_add_iff' 1).mpr (hasSum_sinh (u*v))).mul_left v
  have h2 := ((hasSum_nat_add_iff' 1).mpr (hasSum_sinh u)).mul_left (v^4)
  norm_num [Finset.sum_range_succ,mul_pow] at h1 h2
  apply hasSum_le _ h1 h2
  intro n
  have h3 := pow_le_pow_of_le_one hv.1 hv.2 (by omega : 4 ≤ 2*(n+1)+1+1)
  rw [← mul_div_assoc,← mul_div_assoc,mul_left_comm v,
    ← pow_succ',mul_comm (v^4)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)

def endpointHyperbolic (a z : ℝ) := cosh (2*a*z) + (z/a)*sinh (2*a*z)

def endpointNumerator (a z : ℝ) := exp (-z^2) * endpointHyperbolic a z

def endpointQuadratic (a T : ℝ) := 2*T^2*(1+a^2)

theorem endpointHyperbolic_upper (ha : 0 < a) (hT : 0 ≤ T) (hb : b ∈ Icc (0:ℝ) 1) :
    endpointHyperbolic a (T*b) ≤
      1 + endpointQuadratic a T * b^2 + (endpointHyperbolic a T - 1 - endpointQuadratic a T)*b^4 := by
  have h1 := cosh_quartic_upper (show 0 ≤ 2*a*T by positivity) hb
  have h2 := mul_le_mul_of_nonneg_left
    (sinh_quartic_upper (show 0 ≤ 2*a*T by positivity) hb) (div_nonneg hT ha.le)
  have h3 : T / a * (2*a*T) = 2*T^2 := by field_simp
  unfold endpointHyperbolic endpointQuadratic
  rw [← mul_assoc (2*a) T b]
  linear_combination h1 + h2 + (b^2-b^4) * h3

theorem endpointNumerator_deriv (ha : 0 < a) (z : ℝ) :
    HasDerivAt (endpointNumerator a)
      (exp (-z^2) * ((2*a^2 + 1 - 2*z^2) / a) * sinh (2*a*z)) z := by
  have hd := hasDerivAt_id' z
  have h1 := hd.const_mul (2*a)
  have h2 := h1.cosh.add ((hd.div_const a).mul h1.sinh)
  have h3 := (hd.pow 2).neg.exp.mul h2
  convert h3 using 1
  · rfl
  · simp only [Pi.pow_apply, Pi.neg_apply, Pi.mul_apply, Pi.add_apply]
    norm_num
    field_simp
    ring

theorem endpointNumerator_mono (ha : 0 < a) :
    MonotoneOn (endpointNumerator a) (Icc 0 a) := by
  apply inc_Icc_of_deriv (g := fun z => exp (-z^2) *
    ((2*a^2+1-2*z^2)/a) * sinh (2*a*z)) (by unfold endpointNumerator endpointHyperbolic; fun_prop)
    (fun z _ => endpointNumerator_deriv ha z)
  intro z hz
  have hz' := hz.1
  have h1 : 0 ≤ 2*a^2+1-2*z^2 := by nlinarith [hz.2]
  have h2 : 0 ≤ sinh (2*a*z) := by
    rw [sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_self (by positivity)))) (by norm_num)
  exact mul_nonneg (mul_nonneg (exp_pos _).le (div_nonneg h1 ha.le)) h2

theorem endpointNumerator_nonneg (ha : 0 < a) (hz : z ∈ Icc (0:ℝ) a) :
    0 ≤ endpointNumerator a z := by
  refine le_trans ?_ (endpointNumerator_mono ha (left_mem_Icc.mpr ha.le) hz hz.1)
  simp [endpointNumerator,endpointHyperbolic]


end StrictPolya
end
end

/-! ## Integral majorants and one-dimensional monotone pullback -/

@[expose] public section
noncomputable section
namespace StrictPolya
open MeasureTheory Set
open Filter
set_option backward.isDefEq.respectTransparency false

/-- Integrable nonnegative density with a specified integral bound. -/
structure IntegralCap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (b : ℝ) : Prop where
  integrable : Integrable f μ
  nonneg : ∀ᵐ x ∂μ, 0 ≤ f x
  le : (∫ x, f x ∂μ) ≤ b

namespace IntegralCap
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {b c : ℝ}

theorem mono (hf : IntegralCap μ f b) (h : b ≤ c) : IntegralCap μ f c :=
  ⟨hf.integrable,hf.nonneg,hf.le.trans h⟩

theorem dominate (hg : IntegralCap μ g b) (hf : AEStronglyMeasurable f μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ f x) (h : ∀ᵐ x ∂μ, f x ≤ g x) : IntegralCap μ f b := by
  have hi := hg.integrable.mono_nonneg hf hp h
  exact ⟨hi,hp,(integral_mono_ae hi hg.integrable h).trans hg.le⟩

theorem const_mul (hf : IntegralCap μ f b) {a : ℝ} (ha : 0 ≤ a) :
    IntegralCap μ (fun x => a*f x) (a*b) := by
  refine ⟨hf.integrable.const_mul _,?_,?_⟩
  · exact hf.nonneg.mono fun x h => mul_nonneg ha h
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hf.le ha

theorem add (hf : IntegralCap μ f b) (hg : IntegralCap μ g c) :
    IntegralCap μ (fun x => f x + g x) (b+c) := by
  refine ⟨hf.integrable.add hg.integrable,?_,?_⟩
  · exact (hf.nonneg.and hg.nonneg).mono fun x h => add_nonneg h.1 h.2
  · rw [integral_add hf.integrable hg.integrable]
    exact add_le_add hf.le hg.le

/-- The change of variables may omit a null set, such as a finite set of break points. -/
theorem pullback {g F F' : ℝ → ℝ} {s : Set ℝ}
    (hg : IntegralCap volume g b) (hp : ∀ x, 0 ≤ g x)
    (hs : MeasurableSet s) (ha : ∀ᵐ x, x ∈ s)
    (hd : ∀ x ∈ s, HasDerivAt F (F' x) x) (hinj : Set.InjOn F s) :
    IntegralCap volume (fun x => |F' x| * g (F x)) b := by
  have hd' (x) (hx : x ∈ s) := (hd x hx).hasDerivWithinAt (s := s)
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd' hinj g).mp
    hg.integrable.integrableOn
  have he := integral_image_eq_integral_abs_deriv_smul hs hd' hinj g
  unfold IntegrableOn at hi
  simp only [smul_eq_mul,Measure.restrict_eq_self_of_ae_mem ha] at hi he
  refine ⟨hi,?_,he.symm.le.trans ((setIntegral_le_integral hg.integrable hg.nonneg).trans hg.le)⟩
  exact ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (hp _)

end IntegralCap

end StrictPolya
end
end

/-! ## One-dimensional changes of variables in the central taper -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem clipUnit_lipschitz : LipschitzWith 1 clipUnit := by
  simpa only [zero_le_one,max_eq_right] using!
    (LipschitzWith.const (1:ℝ)).min ((LipschitzWith.const (0:ℝ)).max
      (LipschitzWith.id (α:=ℝ)))

theorem clipUnit_sub_le (x y : ℝ) : |clipUnit x - clipUnit y| ≤ |x-y| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using clipUnit_lipschitz.dist_le_mul x y

theorem clipUnit_deriv (x : ℝ) (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    HasDerivAt clipUnit (if 0 < x ∧ x < 1 then 1 else 0) x := by
  rcases h₀.lt_or_gt with h|h
  · rw [ite_eq_right (fun r => h.not_ge r.1.le)]
    exact (hasDerivAt_const _ _).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun y hy => clipUnit_zero (le_of_lt hy))
  rcases h₁.lt_or_gt with t|t
  · rw [ite_eq_left ⟨h,t⟩]
    apply (hasDerivAt_id' x).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h t] with y hy
    exact (congrArg (min (1:ℝ)) (max_eq_right hy.1.le)).trans (min_eq_right hy.2.le)
  · rw [ite_eq_right (fun r => r.2.not_ge t.le)]
    exact (hasDerivAt_const _ _).congr_of_eventuallyEq
      ((lt_mem_nhds t).mono fun y hy => clipUnit_one (le_of_lt hy))

namespace Early
variable {d : ℕ}

/-- Radial argument after the offset at a fixed value of the retained linear functional. -/
def loweredRadius (d : ℕ) (a b H s : ℝ) :=
  s + a - b * clipUnit ((s+H) / (0.002*d))

def loweredRadiusDeriv (d : ℕ) (b H s : ℝ) :=
  let u := (s+H) / (0.002*d)
  1 - b * ((if 0 < u ∧ u < 1 then 1 else 0) * (1/(0.002*d)))

theorem continuous_loweredRadius (d : ℕ) (a b H : ℝ) :
    Continuous (loweredRadius d a b H) := by
  have h := clipUnit_continuous
  unfold loweredRadius
  fun_prop

theorem loweredRadius_strictMono (hd : 100000000 ≤ d)
    {b : ℝ} (hb : b ∈ Icc (0:ℝ) 0.2) (a H : ℝ) :
    StrictMono (loweredRadius d a b H) := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have he : 0 < 0.002*(d:ℝ) := by linarith
  intro x y hxy
  have hh := clipUnit_sub_le ((y+H)/(0.002*d)) ((x+H)/(0.002*d))
  rw [← sub_div,add_sub_add_right_eq_sub,abs_of_pos (div_pos (sub_pos.mpr hxy) he)] at hh
  have hl := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) hb.1
  have hr : b*((y-x)/(0.002*d)) < y-x := by
    rw [← mul_div_assoc,div_lt_iff₀ he,mul_comm b]
    exact mul_lt_mul_of_pos_left (by linarith [hb.2]) (sub_pos.mpr hxy)
  unfold loweredRadius
  linarith only [hl,hr]

theorem loweredRadius_deriv (hd : 100000000 ≤ d) (a b H s : ℝ)
    (hs : s ∉ ({-H,0.002*d-H} : Set ℝ)) :
    HasDerivAt (loweredRadius d a b H) (loweredRadiusDeriv d b H s) s := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have he : 0 < 0.002*(d:ℝ) := by linarith
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hs
  have hu := clipUnit_deriv ((s+H)/(0.002*d))
    (div_ne_zero (fun h => hs.1 (by linarith)) he.ne')
    (fun h => hs.2 (by rw [div_eq_iff he.ne',one_mul] at h; linarith))
  have hh := hu.comp s (((hasDerivAt_id' s).add_const H).div_const (0.002*d))
  simpa only [Function.comp_def,loweredRadius,loweredRadiusDeriv] using!
    ((hasDerivAt_id' s).add_const a).sub (hh.const_mul b)

theorem loweredRadiusDeriv_lower (hd : 100000000 ≤ d)
    {b : ℝ} (hb : b ∈ Icc (0:ℝ) 0.2) (H s : ℝ) :
    0.999999 ≤ loweredRadiusDeriv d b H s := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have he : 0 < 0.002*(d:ℝ) := by linarith
  simp only [loweredRadiusDeriv]
  split_ifs
  · rw [one_mul,← mul_div_assoc,mul_one,le_sub_comm,div_le_iff₀ he]
    linarith only [hb.2,hd']
  · norm_num

theorem loweredRadius_upper (d : ℕ) {a b : ℝ} (ha : a ≤ 0.18^2) (hb : 0 ≤ b) (H s : ℝ) :
    loweredRadius d a b H s ≤ s + 0.18^2 :=
  (sub_le_self _ (mul_nonneg hb (clipUnit_bounds _).1)).trans (by gcongr)

end Early

end StrictPolya
end
end
