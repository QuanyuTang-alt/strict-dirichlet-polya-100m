/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Count
public import HighDimPolya.Operators.CompactSpectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import StrictPolya.Geometry.Defs
import Mathlib.Tactic

/-! # The Gaussian compression and the virial weights -/

/-! ## The two virial weights and the signed crossing coefficient

The zeroth and first level moments of the virial identity can be combined
before summing over the spectrum. The resulting coefficients are rational
functions of the scale and the two eigenvalues. In particular this avoids an
integration by parts of an infinite spectral sum.
-/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure

open Real

set_option maxHeartbeats 1200000

/-- Exponential scale of the pressure symbol. -/
def M : ℝ := 11 / 5

/-- The radial factor at logarithmic level ℓ. -/
def D (p ℓ : ℝ) : ℝ := 1 - ℓ / p

/-- Coefficient of the indicator of the upper spectral interval. -/
def A (p ℓ : ℝ) : ℝ := (D p ℓ)⁻¹

/-- Coefficient of the first positive power of the excess. -/
def B (p ℓ : ℝ) : ℝ := (M - D p ℓ) / D p ℓ ^ 2

/-- Coefficient of the quadratic deficit after eliminating the first power. -/
def C (p ℓ : ℝ) : ℝ := B p ℓ * (M / 2 - D p ℓ)

lemma M_pos : 0 < M := by norm_num [M]

lemma D_bound {p ℓ : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022) :
    0.99999999995 ≤ D p ℓ ∧ D p ℓ ≤ 1.00000000005 := by
  have h : 0 < p := by linarith
  rw [D]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hℓ
  have hu : ℓ / p ≤ 0.00000000005 := (div_le_iff₀ h).mpr (by linarith)
  have hl : -0.00000000005 ≤ ℓ / p := (le_div_iff₀ h).mpr (by linarith)
  constructor <;> linarith

lemma A_bound {p ℓ : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022) :
    0 < A p ℓ ∧ A p ℓ ≤ 1.000001 := by
  obtain ⟨h,h'⟩ := D_bound hp hℓ
  have hD : 0 < D p ℓ := by linarith
  rw [A, ← one_div]
  exact ⟨by positivity, (div_le_iff₀ hD).mpr (by linarith)⟩

lemma B_bound {p ℓ : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022) :
    1.199999999 ≤ B p ℓ ∧ B p ℓ ≤ 1.200001 := by
  obtain ⟨h,h'⟩ := D_bound hp hℓ
  have hD : 0 < D p ℓ := by linarith
  have hw : D p ℓ ^ 2 ≤ 1.00000000005 ^ 2 := by gcongr
  have hl : 0.99999999995 ^ 2 ≤ D p ℓ ^ 2 := by gcongr
  rw [B, M, le_div_iff₀ (sq_pos_of_pos hD), div_le_iff₀ (sq_pos_of_pos hD)]
  constructor <;> linarith

lemma C_lower {p ℓ : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022) :
    0.119999999 ≤ C p ℓ := by
  have hB := (B_bound hp hℓ).1
  have hD := (D_bound hp hℓ).2
  rw [C, M]
  calc
    _ ≤ (1.199999999 : ℝ) * (11 / 5 / 2 - 1.00000000005) := by norm_num
    _ ≤ _ := mul_le_mul hB (by linarith) (by norm_num) (by linarith)

/-- Indicator of an inclusive upper spectral interval. -/
def cut (q x : ℝ) : ℝ := if q ≤ x then 1 else 0

/-- Positive part of the rescaled excess. -/
def ramp (q x : ℝ) : ℝ := max (x / q - 1) 0

/-- The weight applied to the second-moment identity. -/
def slope (p ℓ q x : ℝ) : ℝ := A p ℓ * cut q x + B p ℓ * ramp q x

/-- Primitive of the two weights in the rescaled variable. -/
def primitive (p ℓ q x : ℝ) : ℝ :=
  A p ℓ * ramp q x + B p ℓ / 2 * ramp q x ^ 2

lemma ramp_of_le {x q : ℝ} (hq : 0 < q) (h : q ≤ x) :
    ramp q x = x / q - 1 := by
  exact max_eq_left (sub_nonneg.mpr ((one_le_div hq).mpr h))

lemma ramp_of_lt {x q : ℝ} (hq : 0 < q) (h : x < q) :
    ramp q x = 0 := by
  exact max_eq_right (sub_nonpos.mpr ((div_le_one hq).mpr h.le))

lemma ramp_nonneg (x q : ℝ) : 0 ≤ ramp q x := le_max_right _ _

lemma cut_of_le {x q : ℝ} (h : q ≤ x) : cut q x = 1 := ite_eq_left h
lemma cut_of_lt {x q : ℝ} (h : x < q) : cut q x = 0 := ite_eq_right h.not_ge

lemma slope_of_lt {p ℓ x q : ℝ} (hq : 0 < q) (h : x < q) :
    slope p ℓ q x = 0 := by simp [slope, cut_of_lt h, ramp_of_lt hq h]

lemma primitive_of_lt {p ℓ x q : ℝ} (hq : 0 < q) (h : x < q) :
    primitive p ℓ q x = 0 := by simp [primitive, ramp_of_lt hq h]

/-- The linear term cancels with the given choice of weights. -/
lemma weighted_identity {p ℓ q : ℝ} (hD : D p ℓ ≠ 0) (hq : 0 < q) (x : ℝ) :
    slope p ℓ q x * (x / q) * D p ℓ - M * primitive p ℓ q x =
      cut q x - C p ℓ * ramp q x ^ 2 := by
  rcases le_or_gt q x with h|h
  · rw [slope, primitive, cut_of_le h, ramp_of_le hq h, C, A, B]
    field_simp
    ring
  · simp [slope_of_lt hq h, primitive_of_lt hq h, cut_of_lt h, ramp_of_lt hq h]

/-- One ordered contribution, before pairing the two orientations. -/
def ordered (p ℓ q y z : ℝ) : ℝ :=
  slope p ℓ q y * (y / q) - primitive p ℓ q y * ((y + z) / (y - z))

/-- Signed contribution at a crossing. -/
def signed (q y z : ℝ) : ℝ := 1 - 2 * z * (y - q) / (q * (y - z))

/-- Moment contribution at a crossing. -/
def moment (q y z : ℝ) : ℝ :=
  ((y / q) ^ 2 - 1) / 2 - z * (y / q - 1) ^ 2 / (y - z)

lemma ordered_of_lt {p ℓ q y z : ℝ} (hq : 0 < q) (hy : y < q) :
    ordered p ℓ q y z = 0 := by
  simp [ordered, slope_of_lt hq hy, primitive_of_lt hq hy]

lemma ordered_of_le {p ℓ q y z : ℝ} (hq : 0 < q) (hy : q ≤ y) (hne : y ≠ z) :
    ordered p ℓ q y z = A p ℓ * signed q y z + B p ℓ * moment q y z := by
  rw [ordered, slope, primitive, ramp_of_le hq hy, cut_of_le hy, signed, moment]
  have h : y - z ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  ring

lemma ordered_pair {p ℓ q y z : ℝ} (hq : 0 < q) (hz : q ≤ z) (hy : z < y) :
    ordered p ℓ q y z + ordered p ℓ q z y = B p ℓ * ((y - z)^2 / (2 * q^2)) := by
  rw [ordered_of_le hq (hz.trans hy.le) hy.ne', ordered_of_le hq hz hy.ne,
    signed, signed, moment, moment, ← neg_sub y z]
  have h : y - z ≠ 0 := sub_ne_zero.mpr hy.ne'
  field_simp
  ring

lemma abs_signed_le_one {q y z : ℝ} (hz : 0 ≤ z) (hzq : z < q) (hy : q ≤ y) :
    |signed q y z| ≤ 1 := by
  have hq : 0 < q := hz.trans_lt hzq
  have h : 0 < y - z := sub_pos.mpr (hzq.trans_le hy)
  have h₁ : 0 ≤ 2 * z * (y - q) / (q * (y - z)) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hy)) (by positivity)
  have h₂ : 2 * z * (y - q) / (q * (y - z)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hzq.le) (hq.le.trans hy)]
  rw [signed, abs_le]
  constructor <;> linarith

lemma signed_split {q y z : ℝ} (hq : 0 < q) (hy : z < y) :
    signed q y z = (2*q - y - z) / (y-z) + 2 * ((y-q)*(q-z)) / (q * (y-z)) := by
  have h : 0 < y - z := sub_pos.mpr hy
  rw [signed]
  field_simp
  ring

lemma moment_split {q y z : ℝ} (hq : 0 < q) (hy : z < y) :
    moment q y z = (y-z)^2 / (2 * q^2) + (y-q)*(q-z) / (q * (y-z))
      - (q-z)^2 / (2 * q^2) - (y-q)*(q-z)^2 / (q^2 * (y-z)) := by
  have h : 0 < y - z := sub_pos.mpr hy
  rw [moment]
  field_simp
  ring

lemma moment_upper {q y z : ℝ} (hq : 0 < q) (hz : z < q) (hy : q ≤ y) :
    moment q y z ≤ (y-z)^2 / (2 * q^2) + (y-z) / (4*q) := by
  have h : 0 < y - z := sub_pos.mpr (hz.trans_le hy)
  have hyq := sub_nonneg.mpr hy
  have h₁ : (y-q)*(q-z) / (q * (y-z)) ≤ (y-z) / (4*q) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (y - 2*q + z)) hq.le]
  rw [moment_split hq (hz.trans_le hy)]
  exact (sub_le_self _ (by positivity)).trans
    ((sub_le_self _ (by positivity)).trans (add_le_add le_rfl h₁))

lemma moment_nonneg {q y z : ℝ} (hq : 0 < q) (hz : z < q) (hy : q ≤ y) :
    0 ≤ moment q y z := by
  have h : 0 < y - z := sub_pos.mpr (hz.trans_le hy)
  have hyq := sub_nonneg.mpr hy
  have hqz := sub_nonneg.mpr hz.le
  have he : moment q y z = (y-q)^2/(2*q^2) +
      (y-q)*(q-z)/(q*(y-z)) + (y-q)^2*(q-z)/(q^2*(y-z)) := by
    rw [moment]
    field_simp
    ring
  rw [he]
  positivity

end StrictPolya.Pressure
end
end

/-! ## Differentiated translation and the virial sum

For the positive Gaussian sandwich U, let x be the product of a coordinate
with a unit eigenvector of eigenvalue y. The translated vector has derivative
w. Differentiating its eigenvector equation gives a linear relation between
x and w. Differentiating the translated coordinate mean gives the real
inner product of x and w. This is enough for the virial sum, including the
zero eigenspace and with no division by a repeated eigenvalue.
-/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma virial_entry_complex {y z : ℝ} (hy : 0 < y) (a b : ℂ)
    (he : (M:ℂ) * ((z:ℂ) - (y:ℂ)) * b = ((y:ℂ) + z) * a) :
    (y + z) / (y - z) * ‖a‖ ^ 2 = -M * (conj a * b).re := by
  by_cases h : y = z
  · subst z
    have hn : (y:ℂ) + y ≠ 0 := by exact_mod_cast (by linarith : y + y ≠ 0)
    rw [sub_self, mul_zero, zero_mul] at he
    have ha := (mul_eq_zero.mp he.symm).resolve_left hn
    simp [ha]
  · have hn : (y:ℂ) - z ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have he' : (((y + z) / (y - z) : ℝ) : ℂ) * a = -(M:ℂ) * b := by
      push_cast
      field_simp
      linear_combination -he
    have ht := congrArg (fun v : ℂ => (conj a * v).re) he'
    rw [← mul_assoc, mul_comm (conj a) _, mul_assoc, mul_comm (conj a) a, Complex.mul_conj, ← mul_assoc (conj a),
      mul_comm (conj a) (-(M:ℂ)), mul_assoc] at ht
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, zero_mul, sub_zero, neg_zero] at ht
    simpa only [Complex.normSq_eq_norm_sq, Complex.mul_re] using ht

lemma virial_entry_zero {y : ℝ} (hy : 0 < y) (a b : ℂ)
    (he : (M:ℂ) * ((y:ℂ) - (y:ℂ)) * b = ((y:ℂ) + y) * a) : a = 0 := by
  have hn : (y:ℂ) + y ≠ 0 := by exact_mod_cast (by linarith : y + y ≠ 0)
  rw [sub_self, mul_zero, zero_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hn

variable {U : H →L[ℂ] H} {y z : ℝ} {x w v : H}

lemma virial_entry (hU : IsSelfAdjoint U) (hv : U v = (z:ℂ) • v)
    (hw : (M:ℂ) • (U w - (y:ℂ) • w) = (y:ℂ) • x + U x) :
    (M:ℂ) * ((z:ℂ) - (y:ℂ)) * ⟪v,w⟫_ℂ = ((y:ℂ) + z) * ⟪v,x⟫_ℂ := by
  have hstar : star (z:ℂ) = z := Complex.conj_ofReal z
  have h := congrArg (inner ℂ v) hw
  rw [inner_smul_right, inner_sub_right, inner_smul_right,
    selfAdjoint_eigen_left_entry U hU hv hstar, inner_add_right, inner_smul_right,
    selfAdjoint_eigen_left_entry U hU hv hstar] at h
  linear_combination h

lemma virial_equal_zero (hU : IsSelfAdjoint U) (hy : 0 < y)
    (hv : U v = (y:ℂ) • v)
    (hw : (M:ℂ) • (U w - (y:ℂ) • w) = (y:ℂ) • x + U x) :
    ⟪v,x⟫_ℂ = 0 :=
  virial_entry_zero hy _ _ (virial_entry hU hv hw)

theorem virial_sum (hU : IsSelfAdjoint U) (b : HilbertBasis ι ℂ H)
    (q : ι → ℝ) (he : ∀ i, U (b i) = (q i : ℂ) • b i)
    (hy : 0 < y)
    (hw : (M:ℂ) • (U w - (y:ℂ) • w) = (y:ℂ) • x + U x)
    (hinner : (⟪x,w⟫_ℂ).re = -1/2) :
    HasSum (fun i => (y + q i) / (y - q i) * ‖⟪b i,x⟫_ℂ‖ ^ 2) (M/2) := by
  have ht := (Complex.hasSum_re (b.hasSum_inner_mul_inner x w)).mul_left (-M)
  rw [hinner, show -M * (-1/2) = M/2 by ring] at ht
  refine ht.congr_fun fun i => ?_
  rw [virial_entry_complex hy _ _ (virial_entry hU (he i) hw), inner_conj_symm]

lemma virial_ordered_sum (hU : IsSelfAdjoint U) (b : HilbertBasis ι ℂ H)
    (q : ι → ℝ) (he : ∀ i, U (b i) = (q i : ℂ) • b i)
    (hy : 0 < y)
    (hw : (M:ℂ) • (U w - (y:ℂ) • w) = (y:ℂ) • x + U x)
    (hinner : (⟪x,w⟫_ℂ).re = -1/2) (p ℓ t : ℝ) :
    HasSum (fun i => ordered p ℓ t y (q i) * ‖⟪b i,x⟫_ℂ‖ ^ 2)
      (slope p ℓ t y * (y/t) * ‖x‖ ^ 2 - primitive p ℓ t y * (M/2)) := by
  have ht := ((hasSum_norm_sq_inner b x).mul_left (slope p ℓ t y * (y/t))).sub
    ((virial_sum hU b q he hy hw hinner).mul_left (primitive p ℓ t y))
  simpa only [ordered, sub_mul, mul_assoc] using ht

theorem summed_virial {d : ℕ} (hU : IsSelfAdjoint U) (b : HilbertBasis ι ℂ H)
    (q : ι → ℝ) (he : ∀ i, U (b i) = (q i : ℂ) • b i)
    (hy : 0 < y) (u : Fin d → H)
    (hw : ∀ k, ∃ w : H, (M:ℂ) • (U w - (y:ℂ) • w) = (y:ℂ) • u k + U (u k) ∧
      (⟪u k,w⟫_ℂ).re = -1/2) (p ℓ t : ℝ) :
    HasSum (fun i => ordered p ℓ t y (q i) * ∑ k, ‖⟪b i,u k⟫_ℂ‖ ^ 2)
      (slope p ℓ t y * (y/t) * (∑ k, ‖u k‖ ^ 2) - (d:ℝ)/2 * M * primitive p ℓ t y) := by
  have hs (k : Fin d) : HasSum
      (fun i => ordered p ℓ t y (q i) * ‖⟪b i,u k⟫_ℂ‖ ^ 2)
      (slope p ℓ t y * (y/t) * ‖u k‖ ^ 2 - primitive p ℓ t y * (M/2)) := by
    obtain ⟨w,hw₁,hw₂⟩ := hw k
    exact virial_ordered_sum hU b q he hy hw₁ hw₂ p ℓ t
  have h := hasSum_sum (s := Finset.univ) (fun k _ => hs k)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at h
  convert h using 1
  ring

end StrictPolya.Pressure
end
end

/-! ## Pointwise pressure comparison

A supporting line at each upper eigenvalue accounts for the signed term
containing the squared radius. Its affine error integrates to zero by the
eigenvector identity. Only upper eigenvectors enter the resulting estimate.
-/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure

open HighDimPolya Real
set_option maxHeartbeats 1200000

/-- Level in the spectral variable. -/
def level (ℓ : ℝ) : ℝ := exp (ℓ / M)

lemma level_pos (ℓ : ℝ) : 0 < level ℓ := exp_pos _

lemma level_mono : StrictMono level :=
  fun _ _ h => exp_lt_exp.mpr ((div_lt_div_iff_of_pos_right M_pos).mpr h)

lemma level_le_level {s t : ℝ} : level s ≤ level t ↔ s ≤ t := level_mono.le_iff_le

lemma pressureSymbol_eq_level {d : ℕ} (ξ : Ambient d) : pressureSymbol ξ = level (radialGap ξ) := rfl

lemma level_div (s t : ℝ) : level s / level t = level (s - t) := by
  simp only [level, ← exp_sub, sub_div]

lemma log_level_div (s t : ℝ) : M * log (level s / level t) = s - t := by
  rw [level_div, level, log_exp]
  exact mul_div_cancel₀ _ M_pos.ne'

lemma A_nonneg {p ℓ : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022) :
    0 ≤ A p ℓ := (A_bound hp hℓ).1.le

lemma B_nonneg {p ℓ : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022) :
    0 ≤ B p ℓ := (by norm_num : (0:ℝ) ≤ 1.199999999).trans (B_bound hp hℓ).1

lemma slope_nonneg {p ℓ : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022) (q x : ℝ) :
    0 ≤ slope p ℓ q x := by
  have hc : 0 ≤ cut q x := by rw [cut]; split <;> norm_num
  exact add_nonneg (mul_nonneg (A_nonneg hp hℓ) hc)
    (mul_nonneg (B_nonneg hp hℓ) (ramp_nonneg x q))

/-- First moment of the logarithmic gap. -/
def logMoment (p r : ℝ) : ℝ := M / p * (r * log r)

lemma logMoment_nonneg {p x : ℝ} (hp : 0 < p) (hx : 1 ≤ x) : 0 ≤ logMoment p x :=
  mul_nonneg (div_nonneg M_pos.le hp.le)
    (mul_nonneg (zero_le_one.trans hx) (log_nonneg hx))

lemma logMoment_nonpos {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    logMoment p x ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (div_nonneg M_pos.le hp.le)
    (mul_nonpos_of_nonneg_of_nonpos hx (log_nonpos hx hx'))

lemma logMoment_mono {p x y : ℝ} (hp : 0 < p) (hx : 1 ≤ x) (hy : x ≤ y) :
    logMoment p x ≤ logMoment p y := by
  have hxp := lt_of_lt_of_le zero_lt_one hx
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hy (log_le_log hxp hy) (log_nonneg hx) (hxp.le.trans hy))
    (div_nonneg M_pos.le hp.le)

lemma logMoment_level (p s ℓ : ℝ) :
    logMoment p (level s / level ℓ) = (D p ℓ - D p s) * (level s / level ℓ) := by
  calc
    _ = M * log (level s / level ℓ) / p * (level s / level ℓ) := by rw [logMoment]; ring
    _ = _ := by rw [log_level_div, D, D]; ring

/-- Nonnegative free contribution which exhausts the allowed trace. -/
def freeTerm (p ℓ q x : ℝ) : ℝ := logMoment p (x / q) * slope p ℓ q x

lemma freeTerm_nonneg {p ℓ q : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022)
    (hq : 0 < q) (x : ℝ) : 0 ≤ freeTerm p ℓ q x := by
  rw [freeTerm]
  rcases le_or_gt q x with h|h
  · exact mul_nonneg (logMoment_nonneg (by linarith) ((one_le_div hq).mpr h))
      (slope_nonneg hp hℓ q x)
  · rw [slope_of_lt hq h, mul_zero]

lemma tangent_aux {p ℓ q y x : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022)
    (hq : 0 < q) (hy : q ≤ y) (hx : 0 ≤ x) :
    B p ℓ * logMoment p (y/q) * (x/q - y/q) ≤
      logMoment p (x/q) * (slope p ℓ q x - slope p ℓ q y) := by
  have hp' : 0 < p := by linarith
  have hB := B_nonneg hp hℓ
  have hx' := div_nonneg hx hq.le
  have hy' := (one_le_div hq).mpr hy
  rcases le_or_gt q x with h|h
  · have h₁ : slope p ℓ q x - slope p ℓ q y = B p ℓ * (x/q - y/q) := by
      rw [slope, slope, cut_of_le h, cut_of_le hy, ramp_of_le hq h, ramp_of_le hq hy]
      ring
    rw [h₁, ← mul_assoc, mul_comm (logMoment p (x / q))]
    rcases le_total (y/q) (x/q) with h'|h'
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (logMoment_mono hp' hy' h') hB) (sub_nonneg.mpr h')
    · exact mul_le_mul_of_nonpos_right
        (mul_le_mul_of_nonneg_left (logMoment_mono hp' ((one_le_div hq).mpr h) h') hB)
        (sub_nonpos.mpr h')
  · have hl := logMoment_nonpos hp' hx' ((div_le_one hq).mpr h.le)
    rw [slope_of_lt hq h, zero_sub]
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hB (logMoment_nonneg hp' hy'))
      (sub_nonpos.mpr (div_le_div_of_nonneg_right (h.le.trans hy) hq.le))).trans
        (mul_nonneg_of_nonpos_of_nonpos hl (neg_nonpos.mpr (slope_nonneg hp hℓ q y)))

/-- This coefficient multiplies a term whose expectation is zero. -/
def tangent (p ℓ q y : ℝ) : ℝ :=
  D p ℓ * slope p ℓ q y + B p ℓ * logMoment p (y/q)

lemma tangent_le {p ℓ y : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022)
    (hy : level ℓ ≤ y) (s : ℝ) :
    1 - C p ℓ * ramp (level ℓ) y ^ 2 +
        tangent p ℓ (level ℓ) y * (level s / level ℓ - y / level ℓ) ≤
      slope p ℓ (level ℓ) y * (level s / level ℓ) * D p s -
        M * primitive p ℓ (level ℓ) y + freeTerm p ℓ (level ℓ) (level s) := by
  have hD : D p ℓ ≠ 0 := by linarith [(D_bound hp hℓ).1]
  have ha := tangent_aux hp hℓ (level_pos ℓ) hy (level_pos s).le
  have hw := weighted_identity hD (level_pos ℓ) y
  rw [cut_of_le hy] at hw
  rw [logMoment_level] at ha
  rw [tangent, freeTerm, logMoment_level]
  linarith only [ha, hw]

lemma freeTerm_level {p ℓ : ℝ} (hD : D p ℓ ≠ 0) (s : ℝ) :
    freeTerm p ℓ (level ℓ) (level s) =
      cut (level ℓ) (level s) - C p ℓ * ramp (level ℓ) (level s) ^ 2 -
      (slope p ℓ (level ℓ) (level s) * (level s / level ℓ) * D p s -
        M * primitive p ℓ (level ℓ) (level s)) := by
  rw [freeTerm, logMoment_level, ← weighted_identity hD (level_pos ℓ)]
  ring

end StrictPolya.Pressure
end
end

/-! ## The Gaussian pressure symbol and its square root -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}

/-- Frequency Hilbert space with the angular measure. -/
abbrev Freq (d : ℕ) := Lp ℂ 2 (angularFrequencyMeasure d)

/-- Frequency multiplier space. -/
abbrev Symbol (d : ℕ) := Lp ℂ ⊤ (angularFrequencyMeasure d)

/-- Pointwise square root of the Gaussian. -/
def root (ξ : Ambient d) : ℝ := exp (radialGap ξ / (2*M))

/-- Value of the square root at zero. -/
def peak (d : ℕ) : ℝ := exp (((d:ℝ)/2) / (2*M))

/-- Product of the square root and a coordinate. -/
def coordinate (j : Fin d) (ξ : Ambient d) : ℝ := ξ j * root ξ

lemma root_pos (ξ : Ambient d) : 0 < root ξ := exp_pos _
lemma peak_pos (d : ℕ) : 0 < peak d := exp_pos _
lemma symbol_pos (ξ : Ambient d) : 0 < pressureSymbol ξ := exp_pos _

@[fun_prop] lemma continuous_root : Continuous (root (d := d)) := by
  unfold root radialGap
  fun_prop

@[fun_prop] lemma continuous_symbol : Continuous (pressureSymbol (d := d)) := by
  unfold pressureSymbol radialGap
  fun_prop

@[fun_prop] lemma continuous_coordinate (j : Fin d) : Continuous (coordinate j) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).mul continuous_root

lemma sq_root (ξ : Ambient d) : root ξ ^ 2 = pressureSymbol ξ := by
  rw [root, pow_two, ← exp_add, pressureSymbol_eq_level, level]
  congr 1
  ring

lemma sqrt_symbol (ξ : Ambient d) : Real.sqrt (pressureSymbol ξ) = root ξ := by
  rw [← sq_root, Real.sqrt_sq (root_pos _).le]

lemma root_eq (ξ : Ambient d) :
    root ξ = peak d * exp (-(1/(2*M)) * ‖ξ‖ ^ 2) := by
  rw [root, peak, radialGap, ← exp_add]
  congr 1
  ring

lemma root_bound (ξ : Ambient d) : root ξ ≤ peak d := by
  rw [root_eq]
  apply mul_le_of_le_one_right (peak_pos d).le
  rw [exp_le_one_iff]
  have := M_pos
  exact mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) (sq_nonneg _)

lemma symbol_bound (ξ : Ambient d) : pressureSymbol ξ ≤ peak d ^ 2 := by
  rw [← sq_root]
  exact pow_le_pow_left₀ (root_pos ξ).le (root_bound ξ) 2

lemma coordinate_exp_bound (j : Fin d) (ξ : Ambient d) :
    (ξ j)^2 ≤ 10 * exp (‖ξ‖^2 / (4*M)) ∧
    |ξ j| ≤ 10 * exp (‖ξ‖^2 / (4*M)) := by
  have h : |ξ j| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ j
  have h' := add_one_le_exp (‖ξ‖^2 / (4*M))
  norm_num [M] at h' ⊢
  constructor
  · nlinarith [sq_nonneg ‖ξ‖, pow_le_pow_left₀ (abs_nonneg _) h 2, sq_abs (ξ j)]
  · nlinarith [sq_nonneg (‖ξ‖-1)]

lemma root_exp_cancel (ξ : Ambient d) :
    exp (‖ξ‖^2 / (4*M)) * root ξ = peak d * exp (-(1/(4*M)) * ‖ξ‖^2) := by
  rw [root_eq, mul_left_comm, ← exp_add]
  congr 2
  ring

lemma coordinate_bound_aux (ξ : Ambient d) {a : ℝ}
    (h : a ≤ 10 * exp (‖ξ‖^2 / (4*M))) :
    a * root ξ ≤ 10 * peak d * exp (-(1/(4*M)) * ‖ξ‖^2) := by
  refine (mul_le_mul_of_nonneg_right h (root_pos ξ).le).trans_eq ?_
  rw [mul_assoc, root_exp_cancel, mul_assoc]

lemma coordinate_bound (j : Fin d) (ξ : Ambient d) :
    |coordinate j ξ| ≤ 10 * peak d * exp (-(1/(4*M)) * ‖ξ‖^2) := by
  rw [coordinate, abs_mul, abs_of_pos (root_pos _)]
  exact coordinate_bound_aux ξ (coordinate_exp_bound j ξ).2

lemma coordinate_bounded (j : Fin d) (ξ : Ambient d) :
    |coordinate j ξ| ≤ 10 * peak d := by
  have := M_pos
  have := peak_pos d
  exact (coordinate_bound j ξ).trans (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (sq_nonneg _))))

lemma square_coordinate_bounded (j : Fin d) (ξ : Ambient d) :
    (ξ j)^2 * root ξ ≤ 10 * peak d := by
  have := M_pos
  have := peak_pos d
  exact (coordinate_bound_aux ξ (coordinate_exp_bound j ξ).1).trans
    (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))))

lemma symbol_integrable : Integrable (pressureSymbol (d := d)) (angularFrequencyMeasure d) := by
  have := M_pos
  have h := (integrable_angular_gaussian (d := d) (show 0 < 1/M by positivity)).const_mul
    (peak d ^ 2)
  refine h.congr (Eventually.of_forall fun ξ => ?_)
  change peak d ^ 2 * exp (-(1/M)*‖ξ‖^2) = pressureSymbol ξ
  rw [← sq_root, root_eq, mul_pow, pow_two (exp _), ← exp_add]
  congr 2
  ring

lemma root_memLp : MemLp (fun ξ : Ambient d => (root ξ:ℂ)) 2 (angularFrequencyMeasure d) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_root]
  exact symbol_integrable

lemma coordinate_memLp (j : Fin d) :
    MemLp (fun ξ : Ambient d => (coordinate j ξ:ℂ)) 2 (angularFrequencyMeasure d) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have := M_pos
  apply ((integrable_angular_gaussian (d := d) (show 0 < 1/(2*M) by positivity)).const_mul
    ((10 * peak d) ^ 2)).mono' (by fun_prop)
  exact Eventually.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ht := pow_le_pow_left₀ (abs_nonneg _) (coordinate_bound j ξ) 2
    have he : exp (-(1/(4*M)) * ‖ξ‖^2)^2 = exp (-(1/(2*M)) * ‖ξ‖^2) := by
      rw [pow_two, ← exp_add]
      congr 1
      ring
    simpa only [sq_abs, mul_pow, he] using ht

lemma symbol_memLp_top :
    MemLp (fun ξ : Ambient d => (pressureSymbol ξ:ℂ)) ⊤ (angularFrequencyMeasure d) := by
  refine memLp_top_of_bound (by fun_prop) (peak d ^ 2) (Eventually.of_forall fun ξ => ?_)
  rw [Complex.norm_real, norm_of_nonneg (symbol_pos ξ).le]
  exact symbol_bound ξ

lemma root_memLp_top (r : Ambient d) :
    MemLp (fun ξ : Ambient d => (root (ξ + r):ℂ)) ⊤ (angularFrequencyMeasure d) := by
  refine memLp_top_of_bound (by fun_prop) (peak d) (Eventually.of_forall fun ξ => ?_)
  rw [Complex.norm_real, norm_of_nonneg (root_pos _).le]
  exact root_bound _

lemma coordinate_memLp_top (j : Fin d) :
    MemLp (fun ξ : Ambient d => (coordinate j ξ:ℂ)) ⊤ (angularFrequencyMeasure d) := by
  refine memLp_top_of_bound (by fun_prop) (10 * peak d) (Eventually.of_forall fun ξ => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact coordinate_bounded _ _

/-- Multiplier class for X. -/
def symbolTop (d : ℕ) : Symbol d := symbol_memLp_top.toLp _

/-- Multiplier class for a translated square root. -/
def rootTop (r : Ambient d) : Symbol d := (root_memLp_top r).toLp _

/-- Multiplier class for a coordinate times the square root. -/
def coordTop (j : Fin d) : Symbol d := (coordinate_memLp_top j).toLp _

lemma symbolTop_coeFn (d : ℕ) :
    (symbolTop d : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (pressureSymbol ξ:ℂ) :=
  MemLp.coeFn_toLp _

lemma rootTop_coeFn (r : Ambient d) :
    (rootTop r : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (root (ξ+r):ℂ) :=
  MemLp.coeFn_toLp _

lemma coordTop_coeFn (j : Fin d) :
    (coordTop j : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (coordinate j ξ:ℂ) :=
  MemLp.coeFn_toLp _

/-- Multiplication by the translated square root. -/
def rootOp (r : Ambient d) : Freq d →L[ℂ] Freq d :=
  boundedMultiplier (angularFrequencyMeasure d) (rootTop r)

/-- Multiplication by the square root times a coordinate. -/
def coordOp (j : Fin d) : Freq d →L[ℂ] Freq d :=
  boundedMultiplier (angularFrequencyMeasure d) (coordTop j)

lemma rootOp_coeFn (r : Ambient d) (v : Freq d) :
    (rootOp r v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (root (ξ+r):ℂ) * v ξ := by
  filter_upwards [boundedMultiplier_coeFn _ (rootTop r) v, rootTop_coeFn r] with ξ hv h
  exact hv.trans (congrArg (· * v ξ) h)

lemma coordOp_coeFn (j : Fin d) (v : Freq d) :
    (coordOp j v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (coordinate j ξ:ℂ) * v ξ := by
  filter_upwards [boundedMultiplier_coeFn _ (coordTop j) v, coordTop_coeFn j] with ξ hv h
  exact hv.trans (congrArg (· * v ξ) h)

end StrictPolya.Pressure
end
end

/-! ## Gaussian compression and the normalized eigenvectors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}

lemma rootOp_zero_coeFn (v : Freq d) :
    (rootOp 0 v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (root ξ:ℂ) * v ξ := by
  simpa only [add_zero] using rootOp_coeFn 0 v

lemma rootOp_adjoint (r : Ambient d) : adjoint (rootOp r) = rootOp r := by
  apply (isSelfAdjoint_iff').mp
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [rootTop_coeFn r] with ξ h
  rw [Pi.star_apply, h]
  exact Complex.conj_ofReal _

lemma coordOp_adjoint (j : Fin d) : adjoint (coordOp j) = coordOp j := by
  apply (isSelfAdjoint_iff').mp
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [coordTop_coeFn j] with ξ h
  rw [Pi.star_apply, h]
  exact Complex.conj_ofReal _

lemma rootOp_sq (v : Freq d) :
    rootOp 0 (rootOp 0 v) = boundedMultiplier (angularFrequencyMeasure d) (symbolTop d) v := by
  apply Lp.ext
  filter_upwards [rootOp_zero_coeFn (rootOp 0 v), rootOp_zero_coeFn v, symbolTop_coeFn d,
    boundedMultiplier_coeFn _ (symbolTop d) v] with ξ hh h hs hb
  rw [hh, h, hb, hs, ← mul_assoc, ← Complex.ofReal_mul, ← pow_two, sq_root]

/-- The map √X times the Fourier isometry on the domain. -/
def factor (hs : MeasurableSet Ω) : ComplexDomainL2 Ω →L[ℂ] Freq d :=
  (rootOp 0).comp (domainFourierIsometry hs).toContinuousLinearMap

/-- The Gaussian sandwich on frequency space. -/
def sandwich (hs : MeasurableSet Ω) : Freq d →L[ℂ] Freq d :=
  (factor hs).comp (adjoint (factor hs))

lemma factor_apply (hs : MeasurableSet Ω) (v : ComplexDomainL2 Ω) :
    factor hs v = rootOp 0 (domainFourierIsometry hs v) := rfl

lemma factor_coeFn (hs : MeasurableSet Ω) (v : ComplexDomainL2 Ω) :
    (factor hs v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (root ξ:ℂ) * domainFourierIsometry hs v ξ :=
  rootOp_zero_coeFn _

lemma factor_adjoint (hs : MeasurableSet Ω) :
    adjoint (factor hs) =
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap).comp (rootOp 0) := by
  rw [factor, adjoint_comp, rootOp_adjoint]

lemma sandwich_apply (hs : MeasurableSet Ω) (v : Freq d) :
    sandwich hs v = rootOp 0 (domainFourierProjection hs (rootOp 0 v)) := by
  rw [sandwich, factor_adjoint]
  rfl

lemma sandwich_positive (hs : MeasurableSet Ω) : (sandwich hs).IsPositive :=
  isPositive_self_comp_adjoint _

lemma sandwich_sa (hs : MeasurableSet Ω) : IsSelfAdjoint (sandwich hs) :=
  (sandwich_positive hs).isSelfAdjoint

lemma compression_eq (hs : MeasurableSet Ω) :
    domainMultiplierCompression hs (symbolTop d) = (adjoint (factor hs)).comp (factor hs) := by
  rw [factor_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  rw [comp_apply, comp_apply, factor_apply, rootOp_sq]
  rfl

lemma factor_compact (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] :
    IsCompactOperator (factor hs) := by
  refine weightedFourierFactor_compact hs pressureSymbol continuous_symbol.measurable
    (fun ξ => (symbol_pos ξ).le) symbol_integrable (rootTop 0) ?_
  simpa only [add_zero, sqrt_symbol] using rootTop_coeFn (0 : Ambient d)

lemma sandwich_compact (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] :
    IsCompactOperator (sandwich hs) :=
  (factor_compact hs).comp_clm _

lemma sandwich_count (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {q : ℝ} (hq : 0 < q) :
    compactInclusiveCount (domainMultiplierCompression hs (symbolTop d)) q =
      compactInclusiveCount (sandwich hs) q := by
  rw [compression_eq]
  exact compactInclusiveCount_adjoint_products _ (factor_compact hs) hq

/-- Physical normalized vector associated with a positive eigenvalue. -/
def companion (hs : MeasurableSet Ω) (y : ℝ) (v : Freq d) : ComplexDomainL2 Ω :=
  ((Real.sqrt y)⁻¹ : ℝ) • adjoint (factor hs) v

lemma companion_factor (hs : MeasurableSet Ω) {y : ℝ} (hy : 0 < y)
    {v : Freq d} (hv : sandwich hs v = (y:ℂ) • v) :
    factor hs (companion hs y v) = Real.sqrt y • v := by
  rw [companion, ← Complex.coe_smul, map_smul]
  change (((Real.sqrt y)⁻¹:ℝ):ℂ) • sandwich hs v = _
  rw [hv, Complex.coe_smul, Complex.coe_smul, smul_smul]
  have he : (Real.sqrt y)⁻¹ * y = Real.sqrt y := by
    have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    field_simp
    exact (Real.sq_sqrt hy.le).symm
  rw [he]

lemma companion_norm (hs : MeasurableSet Ω) {y : ℝ} (hy : 0 < y)
    {v : Freq d} (hv : sandwich hs v = (y:ℂ) • v) (hn : ‖v‖ = 1) :
    ‖companion hs y v‖ = 1 := by
  have he : ‖adjoint (factor hs) v‖ ^ 2 = y := by
    have h : ⟪adjoint (factor hs) v, adjoint (factor hs) v⟫_ℂ = (y:ℂ) := by
      rw [adjoint_inner_right]
      change ⟪sandwich hs v, v⟫_ℂ = _
      rw [hv, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hn]
      norm_num
    rw [inner_self_eq_norm_sq_to_K] at h
    exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)
  have he' : ‖adjoint (factor hs) v‖ = Real.sqrt y := by
    rw [← he, Real.sqrt_sq (norm_nonneg _)]
  rw [companion, norm_smul, Real.norm_of_nonneg (by positivity), he',
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hy).ne']

lemma companion_orthonormal {ι : Type*} (hs : MeasurableSet Ω)
    {v : ι → Freq d} (hb : Orthonormal ℂ v) {y : ι → ℝ} (hy : ∀ i, 0 < y i)
    (hv : ∀ i, sandwich hs (v i) = (y i:ℂ) • v i) :
    Orthonormal ℂ (fun i => companion hs (y i) (v i)) := by
  refine ⟨fun i => companion_norm hs (hy i) (hv i) (hb.norm_eq_one i), ?_⟩
  intro i j hij
  change ⟪companion hs (y i) (v i), companion hs (y j) (v j)⟫_ℂ = 0
  rw [companion, companion, ← Complex.coe_smul, ← Complex.coe_smul,
    inner_smul_left, inner_smul_right, adjoint_inner_right]
  change _ * (_ * ⟪sandwich hs (v i), v j⟫_ℂ) = 0
  rw [hv, inner_smul_left, hb.inner_eq_zero hij]
  ring

end StrictPolya.Pressure
end
end
