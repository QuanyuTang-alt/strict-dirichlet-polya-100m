/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Resolvent.Weights
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import StrictPolya.Geometry.Defs
import Mathlib.Tactic

/-! # Three certified upper bounds for the ellipse integrals -/

/-! ## Beta integral for radial profiles -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 800000

/-- Reciprocal profile with arbitrary positive coefficients. -/
def mixedProfile (A B s : ℝ) : ℝ :=
  (A * exp (-0.35 * s) + B * exp (-2 * s))⁻¹

theorem mixedProfile_standard : mixedProfile 0.938 0.062 = levelProfile := rfl

theorem mixedProfile_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (s : ℝ) :
    0 < mixedProfile A B s := by unfold mixedProfile; positivity

/-- Exponent in the substitution from the real line to the beta integral. -/
def profileExponent (m : ℕ) : ℝ := (1 - 0.35 * m) / 1.65

/-- The radial integral of a positive power of a reciprocal profile. -/
def profileIntegral (m : ℕ) (A B : ℝ) : ℝ :=
  ∫ s, exp (-s) * mixedProfile A B s ^ m

private def betaWeight (a b y : ℝ) := y ^ (a - 1) * (1 - y) ^ (b - 1)

private theorem betaWeight_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (betaWeight a b) (Ioo 0 1) ∧
    (∫ y in Ioo 0 1, betaWeight a b y) = Gamma a * Gamma b / Gamma (a+b) := by
  let f : ℝ → ℂ := fun y => (y : ℂ) ^ ((a : ℂ) - 1) * (1 - (y : ℂ)) ^ ((b : ℂ) - 1)
  have he (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : (betaWeight a b y : ℂ) = f y := by
    unfold betaWeight f
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hy.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr hy.2.le)]
    push_cast
    rfl
  have hi : IntegrableOn f (Ioo 0 1) :=
    (Complex.betaIntegral_convergent (u := a) (v := b) ha hb).1.mono_set Ioo_subset_Ioc_self
  constructor
  · apply hi.re.congr_fun _ measurableSet_Ioo
    intro y hy
    dsimp only
    rw [← he y hy]
    rfl
  · apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, setIntegral_congr_fun measurableSet_Ioo he]
    have hb' : Complex.betaIntegral a b = ∫ y in Ioo 0 1, f y := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
    rw [← hb', Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb,
      ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    rfl

private def profileChange (A B s : ℝ) : ℝ := (1 + A / B * exp (1.65 * s))⁻¹

variable {A B : ℝ}

private theorem profileChange_mem (hA : 0 < A) (hB : 0 < B) (s : ℝ) :
    profileChange A B s ∈ Ioo (0 : ℝ) 1 := by
  unfold profileChange
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (by positivity))⟩

private theorem profileChange_hasDerivAt (hA : 0 < A) (hB : 0 < B) (s : ℝ) :
    HasDerivAt (profileChange A B) (-1.65 * profileChange A B s * (1 - profileChange A B s)) s := by
  have h := (((((hasDerivAt_id' s).const_mul 1.65).exp).const_mul (A/B)).const_add 1).inv
    (by dsimp; positivity)
  convert h using 1
  · rfl
  unfold profileChange
  field_simp
  ring

private theorem profileChange_inj (hA : 0 < A) (hB : 0 < B) :
    InjOn (profileChange A B) univ := by
  have h : StrictAnti (profileChange A B) := by
    apply strictAnti_of_deriv_neg
    intro s
    rw [(profileChange_hasDerivAt hA hB s).deriv]
    obtain ⟨hl, hu⟩ := profileChange_mem hA hB s
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hl) (sub_pos.mpr hu)
  exact h.injective.injOn

private theorem profileChange_image (hA : 0 < A) (hB : 0 < B) :
    profileChange A B '' univ = Ioo 0 1 := by
  refine subset_antisymm (image_subset_iff.mpr (fun s _ => profileChange_mem hA hB s)) ?_
  rintro y ⟨hy, hy'⟩
  have hy0 : 0 < 1 - y := sub_pos.mpr hy'
  refine ⟨log ((1 - y) * B / (y * A)) / 1.65, mem_univ _, ?_⟩
  unfold profileChange
  rw [mul_div_cancel₀ _ (by norm_num : (1.65 : ℝ) ≠ 0), exp_log (by positivity)]
  field_simp
  ring


private theorem profileChange_weight (hA : 0 < A) (hB : 0 < B) (m : ℕ) (s : ℝ) :
    let a := profileExponent m
    let y := profileChange A B s
    (A / B) ^ a / (1.65 * A ^ m) *
      (|-1.65 * y * (1 - y)| • betaWeight a (m - a) y) =
      exp (-s) * mixedProfile A B s ^ m := by
  intro a y
  obtain ⟨hy, hy'⟩ : y ∈ Ioo (0 : ℝ) 1 := profileChange_mem hA hB s
  have hz : 0 < 1 - y := sub_pos.mpr hy'
  have hr : A / B * y / (1-y) = exp (-1.65 * s) := by
    rw [neg_mul, exp_neg, div_eq_iff hz.ne']
    dsimp [y, profileChange]
    field_simp
    ring
  have hm : (1-y) / A = exp (-0.35 * s) * mixedProfile A B s := by
    have hex : exp (-2*s) = exp (-0.35*s) / exp (1.65*s) := by
      rw [← exp_sub]; congr 1; ring
    dsimp [y, profileChange, mixedProfile]
    rw [hex]
    field_simp
    ring
  have hn : -1.65 * y * (1-y) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hy) hz
  rw [smul_eq_mul, abs_of_neg hn, betaWeight, rpow_sub_one hy.ne', rpow_sub_one hz.ne',
    rpow_sub hz, rpow_natCast]
  calc
    _ = (A / B * y / (1-y)) ^ a * ((1-y) / A)^m := by
      rw [div_rpow (by positivity) hz.le, mul_rpow (by positivity) hy.le, div_pow]
      field_simp
    _ = _ := by
      rw [hr, hm, mul_pow, ← exp_mul, ← exp_natCast_mul, ← mul_assoc, ← exp_add]
      congr 2
      unfold a profileExponent
      ring

/-- Simultaneous evaluation and convergence in the natural range of the parameter. -/
theorem profileIntegral_eval {m : ℕ} (ha : 0 < profileExponent m)
    (hb : profileExponent m < m) (hA : 0 < A) (hB : 0 < B) :
    Integrable (fun s => exp (-s) * mixedProfile A B s ^ m) ∧
    profileIntegral m A B = (A/B) ^ profileExponent m *
      Gamma (profileExponent m) * Gamma (m - profileExponent m) /
        (1.65 * A^m * Gamma m) := by
  let D := fun s => -1.65 * profileChange A B s * (1-profileChange A B s)
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (profileChange A B) (D x) univ x :=
    fun x _ => (profileChange_hasDerivAt hA hB x).hasDerivWithinAt
  let a := profileExponent m
  let g := betaWeight a (m - a)
  let C := (A / B) ^ a / (1.65 * A ^ m)
  have he : (fun s => exp (-s) * mixedProfile A B s ^ m) =
      fun s => C * (|D s| • g (profileChange A B s)) :=
    funext fun s => (profileChange_weight hA hB m s).symm
  obtain ⟨hi, hv⟩ := betaWeight_integral ha (sub_pos.mpr hb)
  change IntegrableOn g (Ioo 0 1) at hi
  change (∫ y in Ioo 0 1, g y) = _ at hv
  rw [← profileChange_image hA hB,
    integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd
      (profileChange_inj hA hB), integrableOn_univ] at hi
  rw [← profileChange_image hA hB, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
       hd (profileChange_inj hA hB), setIntegral_univ, add_sub_cancel] at hv
  constructor
  · rw [he]; exact hi.const_mul C
  · rw [profileIntegral, he, integral_const_mul, hv]
    unfold C a
    ring


variable {m : ℕ}

theorem profileExponent_bounds (hm : m = 1 ∨ m = 2) :
    0 < profileExponent m ∧ profileExponent m < m := by
  rcases hm with rfl | rfl <;> norm_num [profileExponent]

theorem mixedProfile_integrable (hm : m = 1 ∨ m = 2) (hA : 0 < A) (hB : 0 < B) :
    Integrable (fun s => exp (-s) * mixedProfile A B s ^ m) :=
  (profileIntegral_eval (profileExponent_bounds hm).1 (profileExponent_bounds hm).2 hA hB).1

theorem levelProfile_integrable (hm : m = 1 ∨ m = 2) :
    Integrable (fun s => exp (-s) * levelProfile s ^ m) :=
  mixedProfile_integrable hm (by norm_num : (0 : ℝ) < 0.938) (by norm_num : (0 : ℝ) < 0.062)

theorem profileIntegral_eq (hm : m = 1 ∨ m = 2) (hA : 0 < A) (hB : 0 < B) :
    profileIntegral m A B = (A/B) ^ profileExponent m *
      Gamma (profileExponent m) * Gamma (m - profileExponent m) /
        (1.65 * A^m * Gamma m) :=
  (profileIntegral_eval (profileExponent_bounds hm).1 (profileExponent_bounds hm).2 hA hB).2

theorem profileIntegral_pos (hm : m = 1 ∨ m = 2) (hA : 0 < A) (hB : 0 < B) :
    0 < profileIntegral m A B := by
  obtain ⟨ha,hb⟩ := profileExponent_bounds hm
  have h1 := Gamma_pos_of_pos ha
  have h2 := Gamma_pos_of_pos (sub_pos.mpr hb)
  have h3 := Gamma_pos_of_pos (ha.trans hb)
  rw [profileIntegral_eq hm hA hB]
  positivity

theorem profileIntegral_one (hA : 0 < A) (hB : 0 < B) :
    profileIntegral 1 A B = (A/B) ^ (13/33 : ℝ) * π /
      (1.65 * A * sin (π * (13/33))) := by
  rw [profileIntegral_eq (.inl rfl) hA hB, show profileExponent 1 = 13/33 by
    norm_num [profileExponent], Nat.cast_one, Gamma_one, pow_one, mul_assoc,
      Gamma_mul_Gamma_one_sub]
  ring

theorem profileIntegral_two (hA : 0 < A) (hB : 0 < B) :
    profileIntegral 2 A B = (A/B) ^ (2/11 : ℝ) * (9/11) * π /
      (1.65 * A^2 * sin (π * (2/11))) := by
  rw [profileIntegral_eq (.inr rfl) hA hB, show profileExponent 2 = 2/11 by
    norm_num [profileExponent], Nat.cast_ofNat,
    show (2 : ℝ) - 2/11 = 1 - 2/11 + 1 by norm_num, Gamma_add_one (by norm_num),
    mul_assoc _ (Gamma _), mul_left_comm (Gamma _),
    Gamma_mul_Gamma_one_sub, show Gamma 2 = 1 by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one, one_mul]]
  ring

theorem profileIntegral_mul (hm : m = 1 ∨ m = 2) (hA : 0 < A) (hB : 0 < B)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    profileIntegral m (A*c) (B*d) = profileIntegral m A B *
      c ^ (profileExponent m - m) * d ^ (-profileExponent m) := by
  rw [profileIntegral_eq hm (mul_pos hA hc) (mul_pos hB hd), profileIntegral_eq hm hA hB,
    show A*c/(B*d) = A/B*(c/d) by ring, mul_rpow (by positivity) (by positivity),
    div_rpow hc.le hd.le, rpow_sub hc, rpow_natCast, rpow_neg hd.le, mul_pow]
  ring

theorem profileIntegral_translate (m : ℕ) (A B c : ℝ) :
    (∫ s, exp (-s) * mixedProfile A B (s+c) ^ m) = exp c * profileIntegral m A B := by
  let g := fun s => exp (-s) * mixedProfile A B s ^ m
  have he : (fun s => exp (-s) * mixedProfile A B (s+c) ^ m) = fun s => exp c * g (s+c) := by
    ext s
    dsimp [g]
    rw [← mul_assoc, ← exp_add, show c + -(s+c) = -s by ring]
  rw [he, integral_const_mul, integral_add_right_eq_self]
  rfl

theorem mixedProfile_integrable_translate (hm : m = 1 ∨ m = 2) (hA : 0 < A) (hB : 0 < B)
    (c : ℝ) : Integrable (fun s => exp (-s) * mixedProfile A B (s+c) ^ m) := by
  have hi := ((mixedProfile_integrable hm hA hB).comp_add_right c).const_mul (exp c)
  refine hi.congr (Filter.Eventually.of_forall fun s => ?_)
  dsimp
  rw [← mul_assoc, ← exp_add, show c + -(s+c) = -s by ring]


end StrictPolya
end
end

/-! ## Explicit radial integral enclosures -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real

private theorem sin_pi_13_33 :
    0.94500080 ≤ sin (π * (13/33)) ∧ sin (π * (13/33)) ≤ 0.94500084 := by
  refine sin_bounds (c:=1.237597106) (e:=0.000000001) (by norm_num) (by norm_num) ?_
    (by norm_num [sinSeries]) (by norm_num [sinSeries])
  rw [abs_le]
  constructor <;> linarith [pi_lt_d20,pi_gt_d20]

private theorem sin_pi_2_11 :
    0.54064080 ≤ sin (π * (2/11)) ∧ sin (π * (2/11)) ≤ 0.54064084 := by
  refine sin_bounds (c:=0.571198664) (e:=0.000000001) (by norm_num) (by norm_num) ?_
    (by norm_num [sinSeries]) (by norm_num [sinSeries])
  rw [abs_le]
  constructor <;> linarith [pi_lt_d20,pi_gt_d20]

theorem profileIntegral_standard_one :
    6.26 < profileIntegral 1 (0.938) (0.062) ∧ profileIntegral 1 (0.938) (0.062) < 6.27 := by
  have hr : 2.91590982 ≤ ((0.938 : ℝ) / (0.062)) ^ (13/33 : ℝ) ∧
      ((0.938 : ℝ) / (0.062)) ^ (13/33 : ℝ) ≤ 2.91590983 := by
    simpa using (rpow_bounds (m := 13) (n := 33) (x := (0.938)/(0.062))
      (l := 2.91590982) (u := 2.91590983) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
  have hs := sin_pi_13_33
  have hs' : 0 < sin (π * (13/33)) := lt_of_lt_of_le (by norm_num) hs.1
  have hl := mul_le_mul hr.1 pi_gt_d20.le
    (by norm_num) (by positivity)
  have hu := mul_le_mul hr.2 pi_lt_d20.le
    pi_pos.le (by norm_num)
  rw [profileIntegral_one (by norm_num) (by norm_num),
    lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · exact lt_of_lt_of_le (by linarith only [hs.2]) hl
  · exact lt_of_le_of_lt hu (by linarith only [hs.1])


theorem profileIntegral_standard_two :
    5.36 < profileIntegral 2 (0.938) (0.062) ∧ profileIntegral 2 (0.938) (0.062) < 5.37 := by
  have hr : 1.63874401 ≤ ((0.938 : ℝ) / (0.062)) ^ (2/11 : ℝ) ∧
      ((0.938 : ℝ) / (0.062)) ^ (2/11 : ℝ) ≤ 1.63874402 := by
    simpa using (rpow_bounds (m := 2) (n := 11) (x := (0.938)/(0.062))
      (l := 1.63874401) (u := 1.63874402) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
  have hs := sin_pi_2_11
  have hs' : 0 < sin (π * (2/11)) := lt_of_lt_of_le (by norm_num) hs.1
  have hl := mul_le_mul (mul_le_mul_of_nonneg_right hr.1 (by norm_num : (0 : ℝ) ≤ 9 / 11)) pi_gt_d20.le
    (by norm_num) (by positivity)
  have hu := mul_le_mul (mul_le_mul_of_nonneg_right hr.2 (by norm_num : (0 : ℝ) ≤ 9 / 11)) pi_lt_d20.le
    pi_pos.le (by norm_num)
  rw [profileIntegral_two (by norm_num) (by norm_num),
    lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · exact lt_of_lt_of_le (by linarith only [hs.2]) hl
  · exact lt_of_le_of_lt hu (by linarith only [hs.1])


theorem profileIntegral_deriv_one :
    9.006 < profileIntegral 1 (0.938 * 0.35) (0.062 * 2) ∧ profileIntegral 1 (0.938 * 0.35) (0.062 * 2) < 9.007 := by
  have hr : 1.46749610 ≤ ((0.938 * 0.35 : ℝ) / (0.062 * 2)) ^ (13/33 : ℝ) ∧
      ((0.938 * 0.35 : ℝ) / (0.062 * 2)) ^ (13/33 : ℝ) ≤ 1.46749611 := by
    simpa using (rpow_bounds (m := 13) (n := 33) (x := (0.938 * 0.35)/(0.062 * 2))
      (l := 1.46749610) (u := 1.46749611) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
  have hs := sin_pi_13_33
  have hs' : 0 < sin (π * (13/33)) := lt_of_lt_of_le (by norm_num) hs.1
  have hl := mul_le_mul hr.1 pi_gt_d20.le
    (by norm_num) (by positivity)
  have hu := mul_le_mul hr.2 pi_lt_d20.le
    pi_pos.le (by norm_num)
  rw [profileIntegral_one (by norm_num) (by norm_num),
    lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · exact lt_of_lt_of_le (by linarith only [hs.2]) hl
  · exact lt_of_le_of_lt hu (by linarith only [hs.1])


theorem profileIntegral_deriv_two :
    31.91 < profileIntegral 2 (0.938 * 0.35) (0.062 * 2) ∧ profileIntegral 2 (0.938 * 0.35) (0.062 * 2) < 31.92 := by
  have hr : 1.19366283 ≤ ((0.938 * 0.35 : ℝ) / (0.062 * 2)) ^ (2/11 : ℝ) ∧
      ((0.938 * 0.35 : ℝ) / (0.062 * 2)) ^ (2/11 : ℝ) ≤ 1.19366284 := by
    simpa using (rpow_bounds (m := 2) (n := 11) (x := (0.938 * 0.35)/(0.062 * 2))
      (l := 1.19366283) (u := 1.19366284) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
  have hs := sin_pi_2_11
  have hs' : 0 < sin (π * (2/11)) := lt_of_lt_of_le (by norm_num) hs.1
  have hl := mul_le_mul (mul_le_mul_of_nonneg_right hr.1 (by norm_num : (0 : ℝ) ≤ 9 / 11)) pi_gt_d20.le
    (by norm_num) (by positivity)
  have hu := mul_le_mul (mul_le_mul_of_nonneg_right hr.2 (by norm_num : (0 : ℝ) ≤ 9 / 11)) pi_lt_d20.le
    pi_pos.le (by norm_num)
  rw [profileIntegral_two (by norm_num) (by norm_num),
    lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · exact lt_of_lt_of_le (by linarith only [hs.2]) hl
  · exact lt_of_le_of_lt hu (by linarith only [hs.1])


end StrictPolya
end
end

/-! ## Cauchy–Schwarz for weighted products of radial profiles -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 700000

/-- Cauchy–Schwarz with the weights already incorporated in the two squares. -/
theorem integral_sq_le_product_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g u : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) (hg₀ : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hu : AEStronglyMeasurable u μ) (h : ∀ᵐ x ∂μ, u x ^ 2 ≤ f x * g x) :
    Integrable u μ ∧ (∫ x, u x ∂μ) ≤ √((∫ x, f x ∂μ)*(∫ x, g x ∂μ)) := by
  have h1 : (fun x => (√(f x))^2) =ᵐ[μ] f :=
    hf₀.mono fun _ hx => sq_sqrt hx
  have h2 : (fun x => (√(g x))^2) =ᵐ[μ] g :=
    hg₀.mono fun _ hx => sq_sqrt hx
  obtain ⟨hi,hv⟩ := integral_nonneg_product_le_sqrt
    (continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (hf.congr h1.symm) (hg.congr h2.symm) (fun _ => sqrt_nonneg _) (fun _ => sqrt_nonneg _)
  have h3 : ∀ᵐ x ∂μ, ‖u x‖ ≤ √(f x) * √(g x) := by
    filter_upwards [hf₀,hg₀,h] with x hfx hgx hu'
    rw [← sqrt_mul hfx,Real.norm_eq_abs,← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt hu'
  have hu' := hi.mono' hu h3
  refine ⟨hu',le_trans (integral_mono_ae hu' hi (h3.mono fun x hx => (le_abs_self _).trans hx)) ?_⟩
  rw [integral_congr_ae h1,integral_congr_ae h2,← sqrt_mul (integral_nonneg_of_ae hf₀)] at hv
  exact hv

/-- Two profile arguments translated independently in the radial variable. -/
theorem mixedProfile_product {A B C D : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (α β : ℝ) :
    Integrable (fun s => exp (-s) * mixedProfile A B (s+α) * mixedProfile C D (s+β)) ∧
    (∫ s, exp (-s) * mixedProfile A B (s+α) * mixedProfile C D (s+β)) ≤
      exp ((α+β)/2) * √(profileIntegral 2 A B * profileIntegral 2 C D) := by
  have hf := mixedProfile_integrable_translate (.inr rfl) hA hB α
  have hg := mixedProfile_integrable_translate (.inr rfl) hC hD β
  have h := integral_sq_le_product_sqrt
    (u := fun s => exp (-s) * mixedProfile A B (s+α) * mixedProfile C D (s+β))
    hf hg (Filter.Eventually.of_forall fun s => by positivity)
    (Filter.Eventually.of_forall fun s => by positivity)
    (by unfold mixedProfile; exact (by fun_prop : Measurable _).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => le_of_eq (by ring))
  rw [profileIntegral_translate,profileIntegral_translate,mul_mul_mul_comm,← exp_add,
    sqrt_mul (exp_pos _).le,← exp_half] at h
  exact h


end StrictPolya
end
end

/-! ## Weights and profiles associated with the parabolic contour -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real

/-- Width of the group containing a head row. -/
def groupWidth (j : ℕ) : ℝ := if j < 50 then 0.72 else 0.45

/-- Ratio of the actual width to the width on the first fifty axes. -/
def widthRatio (t : ℝ) := t / 0.72

/-- The polynomial extending the main random shift density. -/
def shiftKernel (z : ℂ) : ℂ := (3003 / 2048) * (1-z^2)^6

/-- The deformation in the upper half plane. -/
def parabolicArc (b : ℝ) : ℂ := b + (1 - (b:ℂ)^2) / 3 * Complex.I

def parabolicVelocity (b : ℝ) : ℂ := 1 - 2 * (b:ℂ) / 3 * Complex.I

def parabolicHeight (t b : ℝ) : ℝ := t * (1 - b^2) / 3

def parabolicPhase (t b x : ℝ) : ℝ := 2 * parabolicHeight t b * (x + t*b + 0.00025)

/-- The parameter ν entering the two reciprocal coefficients. -/
def parabolicCoeff (σ t b x : ℝ) : ℝ :=
  σ * exp (-σ * parabolicHeight t b ^ 2) * sinc (σ * parabolicPhase t b x)

/-- The reciprocal profile on the contour after inserting the two coefficients. -/
def parabolicProfile (t b x s : ℝ) : ℝ :=
  mixedProfile (0.938 * parabolicCoeff 0.35 t b x) (0.062 * parabolicCoeff 2 t b x) s

def parabolicIntegral (m : ℕ) (t b x : ℝ) : ℝ :=
  profileIntegral m (0.938 * parabolicCoeff 0.35 t b x) (0.062 * parabolicCoeff 2 t b x)

/-- Modulus bound for the polynomial times the speed. -/
def parabolicModulus (b : ℝ) : ℝ :=
  3003 / 2048 * (1-b^2)^6 * ((1 + (1-b^2)/9)^2 + 4*b^2/9)^3 * (1+2*b^2/9)

/-- The even density on the parabolic contour, extended by zero at the endpoints. -/
def parabolicWeight (b : ℝ) : ℝ :=
  (parabolicModulus b + (shiftKernel (parabolicArc b) * parabolicVelocity b).re) /
    (4 * π * 0.9999 * 0.24 * (1-b^2))

def parabolicMoment (j : ℕ) : ℝ :=
  ∫ b in Icc (-1 : ℝ) 1, b^(2*j) * parabolicWeight b

/-- The multiplier used in the conditional averaging argument. Here S b is the shifted
radial gap, and M is the value of the common majorant at the unshifted frequency. -/
def headWeight (t x e M : ℝ) (S : ℝ → ℝ) : ℝ :=
  1 / widthRatio t * ∫ b in Icc (-1 : ℝ) 1,
    parabolicWeight b * parabolicProfile t b x (S b) / ((x+t*b+e)*M)

/-- The common bound for the phase without its exponential rate. -/
def phaseBound (T x : ℝ) : ℝ := 2 * (T/3) * (x+0.00025+T^2/(4*(x+0.00025)))

/-- The common bound for the m-th radial integral on the contour. -/
def contourBound (m : ℕ) (T x : ℝ) : ℝ :=
  profileIntegral m (0.938 * 0.35) (0.062 * 2) * exp ((T/3)^2) *
    sinc (0.35 * phaseBound T x) ^ (profileExponent m - m) *
    sinc (2 * phaseBound T x) ^ (-profileExponent m)

/-- Symmetrized mass used to estimate the density at selected points. -/
def endpointMass (t x : ℝ) : ℝ :=
  let a := x - 0.00025
  ∫ b in Icc (-1 : ℝ) 1, parabolicWeight b * (a * exp (a^2 - (a+t*b)^2) / (a+t*b))


end StrictPolya
end
end

/-! ## Gaussian averages and signed coordinate densities -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real

/-- Centered one-dimensional Gaussian with variance one half. -/
def gaussDensity (x : ℝ) : ℝ := exp (-x^2) / √π

/-- The error function in the same scaling. -/
def gaussErf (x : ℝ) : ℝ := 2 * ∫ u in (0 : ℝ)..x, gaussDensity u

/-- Average of a test function under a compactly supported displacement. -/
def shiftAverage (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in Icc (-1 : ℝ) 1, shiftDensity z * f (x + t*z)

/-- Averaged Gaussian density on the first group of axes. -/
def avgDensity (x : ℝ) := shiftAverage 0.72 gaussDensity x

/-- Averaged error function on the first group of axes. -/
def avgErf (x : ℝ) := shiftAverage 0.72 gaussErf x

/-- A bound on either one-sided tail in the presence of a real residual shift. -/
def avgTail (x : ℝ) := (1 - avgErf (x - 0.00025)) / 2

/-- Bound for the probability of missing a particular axis. -/
def missProb (j : ℕ) : ℝ := if j < 50 then 0.7935 else 0.70

/-- Product of the miss probabilities preceding a given axis. -/
def preMissProb (j : ℕ) := ∏ k ∈ Finset.range j, missProb k

/-- Density in the signed coordinate after integration of the radial variable. -/
def axisDensity (t x : ℝ) : ℝ :=
  ∫ b in Icc (-1 : ℝ) 1, parabolicWeight b * (1.006 * parabolicIntegral 1 t b x) *
    (gaussDensity (x + t*b - 0.00025) / (x + t*b - 0.00025))

/-- Density used after a second profile is inserted at a displaced frequency. -/
def pairDensity (t T x : ℝ) : ℝ :=
  1.006 * √(profileIntegral 2 0.938 0.062 * contourBound 2 T 2.4) / widthRatio t *
    ∫ b in Icc (-1 : ℝ) 1,
      let y := x + t*b - 0.00025
      parabolicWeight b *
        (exp (-y^2/2 - (x-0.00025-t)^2/2 + 0.017*y) / (√π*y))


end StrictPolya
end
end

/-! ## Polynomial moments of the compactly supported displacement -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 600000


theorem integral_symm_neg (f : ℝ → ℝ) :
    (∫ x in Icc (-1 : ℝ) 1, f (-x)) = ∫ x in Icc (-1 : ℝ) 1, f x := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_comp_neg, neg_neg,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), integral_Icc_eq_integral_Ioc]

theorem integral_symm_pair {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    (∫ x in Icc (-1 : ℝ) 1, f x) = ∫ x in Icc (-1 : ℝ) 1, (f x + f (-x))/2 := by
  have hn : ContinuousOn (fun x => f (-x)) (Icc (-1 : ℝ) 1) := by
    exact hf.comp (continuous_neg.continuousOn) (by rintro x ⟨hx,hy⟩; exact ⟨by linarith, by linarith⟩)
  rw [integral_div, integral_add hf.integrableOn_Icc hn.integrableOn_Icc, integral_symm_neg]
  ring

/-- Auxiliary unnormalized polynomial moment. -/
def unitMoment (j k : ℕ) : ℝ := ∫ x in Icc (-1 : ℝ) 1, x^j * (1-x^2)^k

private theorem unitMoment_integrable (j k : ℕ) :
    IntegrableOn (fun x : ℝ => x^j * (1-x^2)^k) (Icc (-1 : ℝ) 1) :=
  (show Continuous (fun x : ℝ => x^j * (1-x^2)^k) by fun_prop).continuousOn.integrableOn_Icc

theorem unitMoment_add_two (j k : ℕ) :
    unitMoment (j+2) k = ((j:ℝ) + 1) / (j+3+2*k) * unitMoment j k := by
  let f := fun x : ℝ => x^(j+1) * (1-x^2)^(k+1)
  let g := fun x : ℝ => ((j:ℝ)+1)*(x^j * (1-x^2)^k) -
    ((j:ℝ)+3+2*k)*(x^(j+2)*(1-x^2)^k)
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have h := ((hasDerivAt_id' x).pow (j+1)).mul
      (((hasDerivAt_id' x).pow 2).const_sub 1 |>.pow (k+1))
    convert h using 1
    simp only [g, Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.add_sub_cancel, pow_succ]
    ring
  have hfg : (∫ x in Icc (-1 : ℝ) 1, g x) = 0 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (fun x _ => hd x)
        ((show Continuous g by unfold g; fun_prop).intervalIntegrable _ _)]
    simp [f]
  unfold g at hfg
  rw [integral_sub ((unitMoment_integrable j k).const_mul _)
    ((unitMoment_integrable (j+2) k).const_mul _), integral_const_mul, integral_const_mul] at hfg
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  unfold unitMoment
  linarith only [hfg]

theorem unitMoment_succ (k : ℕ) :
    unitMoment 0 (k+1) = (1 - 1 / (3+2*(k:ℝ))) * unitMoment 0 k := by
  have h : unitMoment 0 (k+1) = unitMoment 0 k - unitMoment (0+2) k := by
    unfold unitMoment
    rw [← integral_sub (unitMoment_integrable 0 k) (unitMoment_integrable (0+2) k)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    dsimp only
    rw [pow_succ]
    ring
  rw [h, unitMoment_add_two, Nat.cast_zero, zero_add, zero_add]
  ring

theorem unitMoment_zero : unitMoment 0 0 = 2 := by
  norm_num [unitMoment, Real.volume_real_Icc]

theorem unitMoment_even (j k : ℕ) :
    unitMoment (2*j) k = unitMoment 0 k *
      ∏ i ∈ Finset.range j, (2*(i:ℝ) + 1) / (2*i + 3 + 2*k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [mul_add, mul_one, unitMoment_add_two, ih, Nat.cast_mul, Nat.cast_ofNat,
      Finset.prod_range_succ]
    ring


theorem unitMoment_zero_five : unitMoment 0 5 = 512/693 := by
  rw [unitMoment_succ 4, unitMoment_succ 3, unitMoment_succ 2, unitMoment_succ 1,
    unitMoment_succ 0, unitMoment_zero]
  norm_num

theorem unitMoment_zero_six : unitMoment 0 6 = 2048/3003 := by
  rw [unitMoment_succ 5, unitMoment_zero_five]
  norm_num

theorem shiftDensity_eq (z : ℝ) :
    shiftDensity z = 3003 / 2048 * max 0 (1 - z^2) ^ 6 := by
  unfold shiftDensity
  split_ifs with h
  · rw [max_eq_right (show (0:ℝ) ≤ 1-z^2 by nlinarith [h.1,h.2])]
  · rw [max_eq_left (show 1-z^2 ≤ (0:ℝ) by
      simp only [mem_Icc, not_and_or, not_le] at h
      rcases h with h | h <;> nlinarith), zero_pow (by decide), mul_zero]

theorem shiftDensity_continuous : Continuous shiftDensity := by
  simp_rw [funext shiftDensity_eq]
  fun_prop

@[simp] theorem shiftDensity_neg (z : ℝ) : shiftDensity (-z) = shiftDensity z := by
  rw [shiftDensity_eq, shiftDensity_eq, neg_sq]

theorem shiftDensity_nonneg (z : ℝ) : 0 ≤ shiftDensity z := by
  rw [shiftDensity_eq]; positivity

theorem shiftDensity_integrable : Integrable shiftDensity := by
  apply (shiftDensity_continuous.continuousOn.integrableOn_Icc (a := -1) (b := 1)
    (μ := volume)).integrable_of_forall_notMem_eq_zero
  intro x hx
  exact ite_eq_right hx

theorem shiftDensity_even_moment (j : ℕ) :
    (∫ x in Icc (-1 : ℝ) 1, shiftDensity x * x^(2*j)) =
      ∏ i ∈ Finset.range j, (2*(i:ℝ)+1)/(2*i+15) := by
  calc
    _ = 3003 / 2048 * unitMoment (2*j) 6 := by
      rw [unitMoment, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      dsimp [shiftDensity]
      rw [ite_eq_left hx]
      ring
    _ = _ := by
      rw [unitMoment_even, unitMoment_zero_six, ← mul_assoc,
        show (3003:ℝ) / 2048 * (2048 / 3003) = 1 by norm_num, one_mul]
      apply Finset.prod_congr rfl
      intro i hi
      push_cast
      ring

theorem shiftDensity_odd_moment (j : ℕ) :
    (∫ x in Icc (-1 : ℝ) 1, shiftDensity x * x^(2*j+1)) = 0 := by
  have h := integral_symm_neg (fun x => shiftDensity x * x^(2*j+1))
  simp only [shiftDensity_neg, (show Odd (2*j+1) from ⟨j,rfl⟩).neg_pow, mul_neg,
    integral_neg] at h
  linarith only [h]

theorem shiftDensity_integral_Icc : (∫ x in Icc (-1 : ℝ) 1, shiftDensity x) = 1 := by
  simpa using shiftDensity_even_moment 0

theorem shiftDensity_integral : (∫ x, shiftDensity x) = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := shiftDensity) (s := Icc (-1 : ℝ) 1) (fun _ hx => ite_eq_right hx), shiftDensity_integral_Icc]


end StrictPolya
end
end

/-! ## Taylor estimates under the compact shift law -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 600000


variable {F : ℕ → ℝ → ℝ}

/-- Smoothness and Taylor estimates in terms of an explicit sequence of derivatives. -/
theorem derivative_sequence_smooth (hd : ∀ n x, HasDerivAt (F n) (F (n+1) x) x) (k m : ℕ) :
    ContDiff ℝ m (F k) := by
  induction m generalizing k with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (hd k x).continuousAt
  | succ m ih =>
    have he : deriv (F k) = F (k+1) := funext (fun x => (hd k x).deriv)
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, he]
    exact ⟨fun x => (hd k x).differentiableAt, fun h => by simp at h, ih _⟩

theorem derivative_sequence_eq (hd : ∀ n x, HasDerivAt (F n) (F (n+1) x) x) (m : ℕ) :
    iteratedDeriv m (F 0) = F m := by
  induction m with
  | zero => exact iteratedDeriv_zero
  | succ m ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun x => (hd m x).deriv

theorem sequence_taylor (hd : ∀ n x, HasDerivAt (F n) (F (n+1) x) x) (n : ℕ)
    (a x : ℝ) {M : ℝ} (hb : ∀ y ∈ uIcc a x, |F (n+1) y| ≤ M) :
    |F 0 x - ∑ k ∈ Finset.range (n+1), F k a / (k.factorial:ℝ) * (x-a)^k| ≤
      M * |x-a|^(n+1) / (n+1).factorial := by
  by_cases hx : a = x
  · subst x
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hn
      simp [zero_pow hn]
    · simp
  have hc : ContDiff ℝ ((n:WithTop ℕ∞)+1) (F 0) := by
    rw [← Nat.cast_succ]
    exact derivative_sequence_smooth hd _ _
  obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx hc.contDiffOn
  have he' : taylorWithinEval (F 0) n (uIcc a x) a x =
      ∑ k ∈ Finset.range (n+1), F k a / (k.factorial:ℝ) * (x-a)^k := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      (derivative_sequence_smooth hd 0 k).contDiffAt left_mem_uIcc,
      derivative_sequence_eq hd,smul_eq_mul]
    ring
  rw [← he',he,derivative_sequence_eq hd,abs_div,abs_mul,abs_pow,abs_of_pos
    (by positivity : (0:ℝ) < (n+1).factorial)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hb _ (Ioo_subset_Icc_self hy)) (by positivity)) (by positivity)

theorem sequence_taylor_shift (hd : ∀ n x, HasDerivAt (F n) (F (n+1) x) x)
    (a t z : ℝ) {M : ℝ} (hb : ∀ y, |F 8 y| ≤ M) :
    |F 0 (a+t*z) - ∑ k ∈ Finset.range 8, (F k a / (k.factorial:ℝ) * t^k) * z^k| ≤
      (M * t^8 / 40320) * z^8 := by
  have h := sequence_taylor hd 7 a (a+t*z) (M:=M) (fun y _ => hb y)
  norm_num [Nat.factorial] at h
  simp only [mul_pow,← mul_assoc,Even.pow_abs (show Even 8 from ⟨4,rfl⟩)] at h
  convert h using 1
  ring


theorem shift_polynomial_integral (C : ℕ → ℝ) :
    (∫ z in Icc (-1:ℝ) 1, shiftDensity z * ∑ k ∈ Finset.range 8, C k * z^k) =
      C 0 + C 2 / 15 + C 4 * (3 / (15 * 17)) + C 6 * (15 / (15 * 17 * 19)) := by
  have h := shiftDensity_continuous
  have he (z : ℝ) : shiftDensity z * ∑ k ∈ Finset.range 8, C k * z^k =
      ∑ k ∈ Finset.range 8, C k * (shiftDensity z * z^k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi; ring
  have hi (k : ℕ) : IntegrableOn (fun z => C k * (shiftDensity z * z^k)) (Icc (-1:ℝ) 1) := by
    apply ContinuousOn.integrableOn_Icc
    fun_prop
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => hi k)]
  simp_rw [integral_const_mul]
  norm_num [Finset.sum_range_succ]
  have hOdd : (∫ z in Icc (-1:ℝ) 1, shiftDensity z * z) = 0 := by
    simpa using shiftDensity_odd_moment 0
  rw [shiftDensity_integral_Icc, hOdd,shiftDensity_even_moment 1,
    shiftDensity_odd_moment 1,shiftDensity_even_moment 2,shiftDensity_odd_moment 2,
    shiftDensity_even_moment 3,shiftDensity_odd_moment 3]
  norm_num [Finset.prod_range_succ]
  ring

def averagedTaylor (F : ℕ → ℝ → ℝ) (t a : ℝ) : ℝ :=
  F 0 a + t^2 * F 2 a / 30 + t^4 * F 4 a / 2040 + t^6 * F 6 a / 232560

theorem shiftAverage_taylor (hd : ∀ n x, HasDerivAt (F n) (F (n+1) x) x)
    (t a : ℝ) {M : ℝ} (hb : ∀ y, |F 8 y| ≤ M) :
    |shiftAverage t (F 0) a - averagedTaylor F t a| ≤ M*t^8 / 39070080 := by
  let C := fun k : ℕ => F k a / (k.factorial:ℝ) * t^k
  let P := fun z : ℝ => ∑ k ∈ Finset.range 8, C k * z^k
  have he : averagedTaylor F t a = ∫ z in Icc (-1:ℝ) 1, shiftDensity z * P z := by
    rw [show (∫ z in Icc (-1:ℝ) 1, shiftDensity z * P z) = _ from shift_polynomial_integral C]
    norm_num [averagedTaylor,C,Nat.factorial]
    ring
  have hc := shiftDensity_continuous
  have hf : Continuous (F 0) := (derivative_sequence_smooth hd 0 0).continuous
  have h1 : IntegrableOn (fun z => shiftDensity z * F 0 (a+t*z)) (Icc (-1:ℝ) 1) := by
    apply ContinuousOn.integrableOn_Icc; fun_prop
  have h2 : IntegrableOn (fun z => shiftDensity z * P z) (Icc (-1:ℝ) 1) := by
    have hP : Continuous P := continuous_finsetSum _ (fun k _ =>
      (continuous_const (y := C k)).mul (continuous_id'.pow k))
    exact (hc.mul hP).continuousOn.integrableOn_Icc
  have h3 : IntegrableOn (fun z => shiftDensity z * z^8) (Icc (-1:ℝ) 1) := by
    apply ContinuousOn.integrableOn_Icc; fun_prop
  rw [he,shiftAverage,← integral_sub h1 h2]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ z in Icc (-1:ℝ) 1, M*t^8/40320 * (shiftDensity z * z^8) := by
      refine integral_mono (h1.sub h2).abs (h3.const_mul _) ?_
      intro z
      dsimp only
      rw [← mul_sub, abs_mul, abs_of_nonneg (shiftDensity_nonneg _), mul_left_comm (M*t^8/40320)]
      exact mul_le_mul_of_nonneg_left (sequence_taylor_shift hd a t z hb) (shiftDensity_nonneg z)
    _ = _ := by
      rw [integral_const_mul,shiftDensity_even_moment 4]
      norm_num [Finset.prod_range_succ]
      ring


end StrictPolya
end
end

/-! ## Polynomial density on the ellipse and the parabolic arc -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 900000

theorem shiftKernel_norm (z : ℂ) :
    ‖shiftKernel z‖ = 3003 / 2048 * ‖1-z^2‖ ^ 6 := by
  rw [shiftKernel, norm_mul, norm_pow, norm_div]
  norm_num

/-- Upper half of the ellipse with vertical semiaxis a. -/
def deformedArc (a θ : ℝ) : ℂ := (cos θ : ℂ) + (↑(a * sin θ)) * Complex.I

def deformedVelocity (a θ : ℝ) : ℂ := ((-sin θ : ℝ) : ℂ) + (↑(a * cos θ)) * Complex.I

theorem deformedArc_hasDerivAt (a θ : ℝ) :
    HasDerivAt (deformedArc a) (deformedVelocity a θ) θ := by
  exact (Real.hasDerivAt_cos θ).ofReal_comp.add
    ((((Real.hasDerivAt_sin θ).const_mul a).ofReal_comp).mul_const Complex.I)

theorem deformedVelocity_norm_le {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (θ : ℝ) :
    ‖deformedVelocity a θ‖ ≤ 1 := by
  rw [deformedVelocity, Complex.norm_add_mul_I, sqrt_le_iff]
  refine ⟨zero_le_one, ?_⟩
  rw [neg_sq, mul_pow]
  nlinarith [sin_sq_add_cos_sq θ, mul_le_mul_of_nonneg_right
    (show a^2 ≤ 1 by nlinarith [ha.1,ha.2]) (sq_nonneg (cos θ))]

theorem deformedArc_sq (a θ : ℝ) :
    ‖1 - deformedArc a θ ^ 2‖ ^ 2 =
      sin θ ^ 2 * (4*a^2 + (1-a^2)^2 * sin θ ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply, deformedArc]
  simp [pow_two, Complex.mul_im, Complex.mul_re]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_re]
  linear_combination (sin θ^2 + cos θ^2 - 1 + 2 * (a^2-1) * sin θ^2) *
    sin_sq_add_cos_sq θ

theorem deformedArc_kernel_le {a θ : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hθ : θ ∈ Icc 0 π) :
    ‖shiftKernel (deformedArc a θ) * deformedVelocity a θ‖ ≤ 100 * sin θ ^ 6 := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have h1 : 4*a^2 + (1-a^2)^2 * sin θ ^ 2 ≤ 4 := by
    have h2 : a^2 ≤ 1 := by nlinarith [ha.1,ha.2]
    have h3 : sin θ ^ 2 ≤ 1 := by nlinarith [sin_le_one θ]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (1-a^2)),sq_nonneg a]
  have he : ‖1 - deformedArc a θ^2‖ ≤ 2*sin θ := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), deformedArc_sq]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (sin θ))]
  rw [norm_mul, shiftKernel_norm]
  calc
    _ ≤ (3003 / 2048 * (2*sin θ)^6) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (by norm_num))
        (deformedVelocity_norm_le ha _) (by positivity) (by positivity)
    _ ≤ _ := by nlinarith [show 0 ≤ sin θ ^ 6 by positivity]

theorem parabolicArc_hasDerivAt (b : ℝ) :
    HasDerivAt parabolicArc (parabolicVelocity b) b := by
  have h := (hasDerivAt_id' b).ofReal_comp
  have h' := h.add ((((h.pow 2).const_sub 1).div_const 3).mul_const Complex.I)
  convert h' using 1
  · rfl
  · simp [parabolicVelocity]
    ring

theorem parabolicArc_factor (b : ℝ) :
    1 - parabolicArc b ^ 2 =
      ↑(1-b^2 : ℝ) * (↑(1 + (1-b^2)/9 : ℝ) + ↑(-2*b/3 : ℝ) * Complex.I) := by
  unfold parabolicArc
  push_cast
  linear_combination -(1 - (b:ℂ)^2)^2 / 9 * Complex.I_sq

theorem parabolicVelocity_norm_le (b : ℝ) :
    ‖parabolicVelocity b‖ ≤ 1+2*b^2/9 := by
  have h : parabolicVelocity b = (↑(1:ℝ) : ℂ) + ↑(-2*b/3:ℝ) * Complex.I := by
    unfold parabolicVelocity
    push_cast
    ring
  rw [h, Complex.norm_add_mul_I, sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_nonneg (b^2)]⟩

theorem parabolicArc_kernel_le (b : ℝ) :
    ‖shiftKernel (parabolicArc b) * parabolicVelocity b‖ ≤ parabolicModulus b := by
  rw [norm_mul, shiftKernel_norm, parabolicArc_factor, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, show |1-b^2|^6 = (1-b^2)^6 from (Even.pow_abs (by exact ⟨3,rfl⟩) _),
    Complex.norm_add_mul_I]
  rw [show (6:ℕ) = 2*3 by rfl, pow_mul, pow_mul, sq_sqrt (by positivity),
    show (-2*b/3)^2 = 4*b^2/9 by ring, ← mul_assoc, parabolicModulus]
  rw [← pow_mul, show 2*3 = (6:ℕ) by rfl]
  apply mul_le_mul_of_nonneg_left (parabolicVelocity_norm_le b)
  positivity

theorem parabolicWeight_nonneg {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) : 0 ≤ parabolicWeight b := by
  apply div_nonneg
  · have h := (Complex.abs_re_le_norm _).trans (parabolicArc_kernel_le b)
    linarith [(abs_le.mp h).1]
  · exact mul_nonneg (by positivity) (by nlinarith [hb.1,hb.2])


end StrictPolya
end
end

/-! ## The ellipse, its separation parameter and its trigonometric moments -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

def ellipseBase (X : ℝ) := 579/700 + 0.72*X

def ellipseD (θ : ℝ) := ellipseBase (cos θ)

def ellipseGap (θ : ℝ) := 0.68*0.18*ellipseD θ*sin θ

def ellipseKernel (θ : ℝ) :=
  ‖shiftKernel (deformedArc (1/4) θ) * deformedVelocity (1/4) θ‖

def ellipseIntegral (p : ℝ) := (∫ θ in Icc (0:ℝ) π, ellipseKernel θ / ellipseGap θ ^ p) / π

theorem ellipseBase_bounds {X : ℝ} (hX : X ∈ Icc (-1:ℝ) 1) :
    0.107 < ellipseBase X ∧ ellipseBase X < 1.548 := by
  unfold ellipseBase
  constructor <;> linarith only [hX.1,hX.2]

theorem ellipseD_bounds (θ : ℝ) : 0.107 < ellipseD θ ∧ ellipseD θ < 1.548 :=
  ellipseBase_bounds ⟨neg_one_le_cos θ,cos_le_one θ⟩

theorem ellipseD_pos (θ : ℝ) : 0 < ellipseD θ := lt_trans (by norm_num) (ellipseD_bounds θ).1

theorem ellipseD_continuous : Continuous ellipseD := by
  unfold ellipseD ellipseBase
  fun_prop

theorem ellipseD_deriv (θ : ℝ) : HasDerivAt ellipseD (0.72*(-sin θ)) θ :=
  ((hasDerivAt_cos θ).const_mul _).const_add _

theorem ellipseGap_continuous : Continuous ellipseGap :=
  (continuous_const.mul ellipseD_continuous).mul continuous_sin

theorem ellipseKernel_continuous : Continuous ellipseKernel := by
  unfold ellipseKernel shiftKernel deformedArc deformedVelocity
  fun_prop

theorem ellipseGap_nonneg {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) π) : 0 ≤ ellipseGap θ :=
  mul_nonneg (mul_nonneg (by norm_num) (ellipseD_pos θ).le)
    (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)

theorem ellipseGap_pos {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) π) : 0 < ellipseGap θ :=
  mul_pos (mul_pos (by norm_num) (ellipseD_pos θ)) (sin_pos_of_mem_Ioo hθ)

theorem ellipseGap_lt (θ : ℝ) : ellipseGap θ < 0.20 := by
  apply lt_of_le_of_lt (mul_le_of_le_one_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.68*0.18) (ellipseD_pos θ).le) (sin_le_one θ))
  linarith only [(ellipseD_bounds θ).2]

theorem ellipseKernel_nonneg (θ : ℝ) : 0 ≤ ellipseKernel θ := norm_nonneg _

/-- The normalized integral over the upper half of the ellipse parameter. -/
def trigMean (f : ℝ → ℝ) := (∫ θ in Icc (0:ℝ) π, f θ) / π

theorem trigMean_interval (f : ℝ → ℝ) :
    trigMean f = (∫ θ in (0:ℝ)..π, f θ)/π := by
  rw [trigMean, integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le pi_pos.le]

theorem trigMean_nonneg {f : ℝ → ℝ} (hf : ∀ θ ∈ Icc (0:ℝ) π, 0 ≤ f θ) : 0 ≤ trigMean f :=
  div_nonneg (setIntegral_nonneg measurableSet_Icc hf) pi_pos.le

theorem trigMean_const_mul (a : ℝ) (f : ℝ → ℝ) :
    trigMean (fun θ => a * f θ) = a * trigMean f := by
  rw [trigMean,integral_const_mul,trigMean,mul_div_assoc]

theorem trigMean_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    trigMean (fun θ => f θ + g θ) = trigMean f + trigMean g := by
  unfold trigMean
  rw [integral_add hf.continuousOn.integrableOn_Icc hg.continuousOn.integrableOn_Icc,add_div]

theorem trigMean_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    trigMean (fun θ => f θ - g θ) = trigMean f - trigMean g := by
  unfold trigMean
  rw [integral_sub hf.continuousOn.integrableOn_Icc hg.continuousOn.integrableOn_Icc,sub_div]

/-- The powers used to integrate the polynomial ellipse majorants. -/
def ellipseBasis (m k : ℕ) (θ : ℝ) := sin θ ^ (2*m) / ellipseD θ ^ k

def ellipseMoment (m k : ℕ) := trigMean (ellipseBasis m k)

theorem ellipseBasis_continuous (m k : ℕ) : Continuous (ellipseBasis m k) :=
  (continuous_sin.pow _).div (ellipseD_continuous.pow _) (fun θ => (pow_pos (ellipseD_pos θ) _).ne')

theorem ellipseMoment_zero (m : ℕ) :
    ellipseMoment m 0 = ∏ i ∈ Finset.range m, (2*(i:ℝ)+1) / (2*(i:ℝ)+2) := by
  rw [ellipseMoment,trigMean_interval]
  simp only [ellipseBasis,pow_zero,div_one,integral_sin_pow_even]
  exact mul_div_cancel_left₀ _ pi_pos.ne'

theorem trigMean_sin_cos (m : ℕ) : trigMean (fun θ => sin θ ^ (2*m) * cos θ) = 0 := by
  rw [trigMean_interval]
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π)
    (fun θ => sin θ ^ (2*m) * cos θ) π
  simp only [sin_pi_sub, cos_pi_sub, mul_neg, intervalIntegral.integral_neg, sub_self,
    sub_zero] at h
  exact div_eq_zero_iff.mpr (.inl (by linarith only [h]))

end StrictPolya
end
end

/-! ## Rational recursions for trigonometric moments of the ellipse -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

private def ellipsePrimitive (θ : ℝ) :=
  (θ - 2 * arctan (7*sin θ / (12+7*cos θ))) / (57/140)

private theorem ellipsePrimitive_deriv (θ : ℝ) :
    HasDerivAt ellipsePrimitive (ellipseBasis 0 1 θ) θ := by
  have hq : 0 < 12 + 7*cos θ := by linarith only [neg_one_le_cos θ]
  have hD := ellipseD_pos θ
  have hs : 1+(7*sin θ/(12+7*cos θ))^2 = (700*ellipseD θ)/(3*(12+7*cos θ)^2) := by
    field_simp
    unfold ellipseD ellipseBase
    linear_combination 147 * sin_sq_add_cos_sq θ
  have hh := (((hasDerivAt_sin θ).const_mul 7).div
    (((hasDerivAt_cos θ).const_mul 7).const_add 12) hq.ne').arctan
  apply (((hasDerivAt_id' θ).sub (hh.const_mul 2)).div_const (57/140)).congr_deriv
  simp only [Pi.div_apply,ellipseBasis,mul_zero,pow_zero,pow_one,hs]
  field_simp
  unfold ellipseD ellipseBase
  linear_combination -41160 * sin_sq_add_cos_sq θ

/-- The arctangent primitive is regular at both endpoints. -/
theorem ellipseMoment_zero_one : ellipseMoment 0 1 = 140/57 := by
  rw [ellipseMoment,trigMean_interval,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => ellipsePrimitive_deriv θ)
      ((ellipseBasis_continuous 0 1).intervalIntegrable _ _)]
  simp only [ellipsePrimitive,sin_zero,sin_pi,mul_zero,zero_div,arctan_zero,sub_zero]
  field_simp

private theorem ellipseD_sq (θ : ℝ) :
    0.72^2 * sin θ ^ 2 = 2*(579/700)*ellipseD θ - ellipseD θ^2 - (57/140)^2 := by
  unfold ellipseD ellipseBase
  linear_combination (0.72:ℝ)^2 * sin_sq_add_cos_sq θ

private theorem ellipseBasis_rec (m k : ℕ) (θ : ℝ) :
    0.72^2 * ellipseBasis (m+1) (k+2) θ =
       2*(579/700)*ellipseBasis m (k+1) θ - ellipseBasis m k θ - (57/140)^2*ellipseBasis m (k+2) θ := by
  have hD := ellipseD_pos θ
  simp only [ellipseBasis, Nat.mul_add, Nat.mul_one, pow_add]
  field_simp
  linear_combination 13720000 * sin θ ^ (2*m) * ellipseD_sq θ

theorem ellipseMoment_rec (m k : ℕ) :
    ellipseMoment (m+1) (k+2) =
      (2*(579/700)*ellipseMoment m (k+1) - ellipseMoment m k -
        (57/140)^2*ellipseMoment m (k+2)) / 0.72^2 := by
  apply (eq_div_iff (by norm_num)).mpr
  rw [mul_comm]
  unfold ellipseMoment
  rw [← trigMean_const_mul]
  simp_rw [ellipseBasis_rec]
  have h₁ := (continuous_const (y := (2*(579/700):ℝ))).mul (ellipseBasis_continuous m (k+1))
  have h₂ := ellipseBasis_continuous m k
  have h₃ := (continuous_const (y := ((57/140)^2:ℝ))).mul (ellipseBasis_continuous m (k+2))
  have h₄ := trigMean_sub (h₁.sub h₂) h₃
  have h₅ := trigMean_sub h₁ h₂
  simp only [Pi.mul_def,Pi.sub_def] at h₄ h₅
  rw [h₄,h₅,trigMean_const_mul,trigMean_const_mul]

private theorem ellipseBasis_rec_one (m : ℕ) (θ : ℝ) :
    0.72^2 * ellipseBasis (m+1) 1 θ = (579/700)*ellipseBasis m 0 θ -
      0.72*(sin θ^(2*m)*cos θ) - (57/140)^2*ellipseBasis m 1 θ := by
  have hD := ellipseD_pos θ
  simp only [ellipseBasis,Nat.mul_add,Nat.mul_one,pow_add,pow_zero,div_one,pow_one]
  field_simp
  unfold ellipseD ellipseBase
  linear_combination 13720000 * (0.72:ℝ)^2 * sin θ ^ (2*m) * sin_sq_add_cos_sq θ

theorem ellipseMoment_rec_one (m : ℕ) :
    ellipseMoment (m+1) 1 = ((579/700)*ellipseMoment m 0 -
      (57/140)^2*ellipseMoment m 1) / 0.72^2 := by
  apply (eq_div_iff (by norm_num)).mpr
  rw [mul_comm]
  unfold ellipseMoment
  rw [← trigMean_const_mul]
  simp_rw [ellipseBasis_rec_one]
  have h₁ := (continuous_const (y := (579/700:ℝ))).mul (ellipseBasis_continuous m 0)
  have h₂ : Continuous (fun θ => 0.72*(sin θ^(2*m)*cos θ)) := by fun_prop
  have h₃ := (continuous_const (y := ((57/140)^2:ℝ))).mul (ellipseBasis_continuous m 1)
  have h₄ := trigMean_sub (h₁.sub h₂) h₃
  have h₅ := trigMean_sub h₁ h₂
  simp only [Pi.mul_def,Pi.sub_def] at h₄ h₅
  rw [h₄,h₅,trigMean_const_mul,
    trigMean_const_mul,trigMean_sin_cos,mul_zero,sub_zero,trigMean_const_mul]


private theorem ellipseBasis_deriv (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun x => 0.72 * sin x / ellipseD x^(k+1))
      (ellipseBasis 0 k θ - (579/700)*ellipseBasis 0 (k+1) θ +
        ((k:ℝ)+1)*0.72^2 * ellipseBasis 1 (k+2) θ) θ := by
  have hD := ellipseD_pos θ
  have hd := ((hasDerivAt_sin θ).const_mul 0.72).div
    ((ellipseD_deriv θ).pow (k+1)) (pow_pos hD _).ne'
  apply hd.congr_deriv
  simp only [ellipseBasis,Pi.pow_apply,mul_zero,mul_one,pow_zero,Nat.cast_add,Nat.cast_one,
    Nat.add_sub_cancel,pow_add,pow_one]
  have hp := pow_pos hD k
  field_simp
  unfold ellipseD ellipseBase
  ring

theorem ellipseMoment_relation (k : ℕ) :
    ellipseMoment 0 k - (579/700)*ellipseMoment 0 (k+1) +
        ((k:ℝ)+1)*0.72^2 * ellipseMoment 1 (k+2) = 0 := by
  have h₁ := ellipseBasis_continuous 0 k
  have h₂ := (continuous_const (y := (579/700:ℝ))).mul (ellipseBasis_continuous 0 (k+1))
  have h₃ := (continuous_const (y := ((k:ℝ)+1)*0.72^2)).mul (ellipseBasis_continuous 1 (k+2))
  have h₄ := trigMean_add (h₁.sub h₂) h₃
  have h₅ := trigMean_sub h₁ h₂
  simp only [Pi.mul_def,Pi.sub_def] at h₄ h₅
  unfold ellipseMoment
  rw [← trigMean_const_mul,← trigMean_const_mul _ (ellipseBasis 1 _),← h₅,← h₄,
    trigMean_interval,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => ellipseBasis_deriv k θ) (((h₁.sub h₂).add h₃).intervalIntegrable _ _)]
  simp

theorem ellipseMoment_rec_zero (k : ℕ) :
    ellipseMoment 0 (k+2) =
      (((2*(k:ℝ)+1)*(579/700))*ellipseMoment 0 (k+1) - (k:ℝ)*ellipseMoment 0 k) /
        (((k:ℝ)+1)*(57/140)^2) := by
  have h := ellipseMoment_relation k
  rw [ellipseMoment_rec 0 k] at h
  apply (eq_div_iff (by positivity)).mpr
  linear_combination -h


end StrictPolya
end
end

/-! ## A polynomial majorant for the two even ellipse integrals -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

/-- Coefficients of (1/4 + (15/16)²s)³(1−15(1−s)/32). -/
def ellipseCoeff : ℕ → ℝ
  | 0 => 17/2048
  | 1 => 12435/131072
  | 2 => 3229875/8388608
  | 3 => 339440625/536870912
  | 4 => 170859375/536870912
  | _ => 0

def ellipseUpper (m k : ℕ) (θ : ℝ) :=
  (3003/2048) / (0.68*0.18)^k *
    ∑ i ∈ Finset.range 5, ellipseCoeff i * ellipseBasis (m+i) k θ

theorem ellipseUpper_continuous (m k : ℕ) : Continuous (ellipseUpper m k) :=
  continuous_const.mul (continuous_finsetSum
    (f := fun i θ => ellipseCoeff i * ellipseBasis (m+i) k θ) (Finset.range 5)
    fun i _ => continuous_const.mul (ellipseBasis_continuous (m+i) k))

theorem ellipseUpper_mean (m k : ℕ) :
    trigMean (ellipseUpper m k) = (3003/2048) / (0.68*0.18)^k *
      ∑ i ∈ Finset.range 5, ellipseCoeff i * ellipseMoment (m+i) k := by
  let f (i : ℕ) (θ : ℝ) := ellipseCoeff i * ellipseBasis (m+i) k θ
  have hf (i : ℕ) : Continuous (f i) := continuous_const.mul (ellipseBasis_continuous _ _)
  unfold ellipseUpper
  rw [trigMean_const_mul,trigMean,integral_finsetSum _ (f := f)
    (fun i _ => (hf i).continuousOn.integrableOn_Icc), Finset.sum_div]
  apply congrArg (fun a : ℝ => (3003/2048) / (0.68*0.18)^k * a)
  exact Finset.sum_congr rfl fun i _ => trigMean_const_mul (ellipseCoeff i) (ellipseBasis (m+i) k)

theorem ellipse_velocity (θ : ℝ) :
    ‖deformedVelocity (1/4) θ‖ ≤ 1 - (15/32)*(1-sin θ^2) := by
  rw [deformedVelocity, Complex.norm_add_mul_I,sqrt_le_iff]
  constructor
  · nlinarith only [sq_nonneg (sin θ)]
  · nlinarith only [sin_sq_add_cos_sq θ, sq_nonneg (1 - sin θ^2)]

theorem ellipseKernel_le (θ : ℝ) :
    ellipseKernel θ ≤ (3003/2048) * (sin θ ^ 2 *
      (4*(1/4)^2+(1-(1/4)^2)^2*sin θ^2))^3 * (1-(15/32)*(1-sin θ^2)) := by
  rw [ellipseKernel, norm_mul,shiftKernel_norm,show (6:ℕ)=2*3 by decide,
    pow_mul,deformedArc_sq]
  exact mul_le_mul_of_nonneg_left (ellipse_velocity θ) (by positivity)

theorem ellipseUpper_le (m k : ℕ) (hm : 2*m+k = 6) {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) π) :
    ellipseKernel θ / ellipseGap θ ^ k ≤ ellipseUpper m k θ := by
  apply (div_le_iff₀ (pow_pos (ellipseGap_pos hθ) _)).mpr
  apply (ellipseKernel_le θ).trans_eq
  have hD := ellipseD_pos θ
  have hp : 0 < (0.68*0.18:ℝ)^k := by positivity
  have hq : 0 < ellipseD θ ^ k := by positivity
  simp only [ellipseUpper,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    ellipseCoeff,ellipseBasis,ellipseGap,mul_pow,Nat.mul_add,pow_add]
  rw [show (sin θ ^ 2)^3 = sin θ ^ (2*m+k) by rw [← pow_mul,hm],
    pow_add]
  field_simp
  ring

theorem ellipseIntegrand_measurable (p : ℝ) :
    Measurable (fun θ => ellipseKernel θ / ellipseGap θ ^ p) :=
  ellipseKernel_continuous.measurable.div (ellipseGap_continuous.measurable.pow_const p)

theorem ellipseIntegrand_nonneg (p : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) π) :
    0 ≤ ellipseKernel θ / ellipseGap θ ^ p :=
  div_nonneg (ellipseKernel_nonneg _) (rpow_nonneg (ellipseGap_nonneg hθ) _)

/-- Pointwise bounds on the open arc suffice, including for integrability. -/
theorem ellipseIntegral_le (p : ℝ) {F : ℝ → ℝ}
    (hi : IntegrableOn F (Icc (0:ℝ) π))
    (hl : ∀ θ ∈ Ioo (0:ℝ) π, ellipseKernel θ / ellipseGap θ ^ p ≤ F θ) :
    IntegrableOn (fun θ => ellipseKernel θ / ellipseGap θ ^ p) (Icc (0:ℝ) π) ∧
    ellipseIntegral p ≤ trigMean F := by
  have ho : ∀ᵐ θ ∂volume.restrict (Icc (0:ℝ) π), θ ∈ Ioo (0:ℝ) π := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hf : IntegrableOn (fun θ => ellipseKernel θ / ellipseGap θ ^ p) (Icc (0:ℝ) π) := by
    apply Integrable.mono' hi (ellipseIntegrand_measurable p).aestronglyMeasurable
    filter_upwards [ho] with θ hθ
    rw [Real.norm_of_nonneg (ellipseIntegrand_nonneg p (Ioo_subset_Icc_self hθ))]
    exact hl θ hθ
  exact ⟨hf,div_le_div_of_nonneg_right
    (integral_mono_ae hf hi (ho.mono fun θ hθ => hl θ hθ)) pi_pos.le⟩

theorem ellipseIntegral_even (m k : ℕ) (hm : 2*m+k = 6) :
    IntegrableOn (fun θ => ellipseKernel θ / ellipseGap θ ^ k) (Icc (0:ℝ) π) ∧
      ellipseIntegral k ≤ trigMean (ellipseUpper m k) := by
  have h := ellipseIntegral_le (k:ℝ) (ellipseUpper_continuous m k).continuousOn.integrableOn_Icc
    (fun θ hθ => by rw [rpow_natCast]; exact ellipseUpper_le m k hm hθ)
  simpa only [rpow_natCast] using h

end StrictPolya
end
end

/-! ## Ellipse Integrals -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem ellipseUpper_two : trigMean (ellipseUpper 2 2) < 68.28 := by
  rw [ellipseUpper_mean]
  norm_num [ellipseMoment_rec,ellipseMoment_rec_one,ellipseMoment_rec_zero,ellipseMoment_zero,
    ellipseMoment_zero_one,ellipseCoeff,Finset.prod_range_succ,Finset.sum_range_succ]

theorem ellipseUpper_four : trigMean (ellipseUpper 1 4) < 25686 := by
  rw [ellipseUpper_mean]
  norm_num [ellipseMoment_rec,ellipseMoment_rec_one,ellipseMoment_rec_zero,ellipseMoment_zero,
    ellipseMoment_zero_one,ellipseCoeff,Finset.prod_range_succ,Finset.sum_range_succ]

theorem ellipseIntegrable_two :
    IntegrableOn (fun θ => ellipseKernel θ / ellipseGap θ ^ 2) (Icc (0:ℝ) π) :=
  (ellipseIntegral_even 2 2 rfl).1

theorem ellipseIntegrable_four :
    IntegrableOn (fun θ => ellipseKernel θ / ellipseGap θ ^ 4) (Icc (0:ℝ) π) :=
  (ellipseIntegral_even 1 4 rfl).1

theorem ellipseIntegral_two_bound : ellipseIntegral 2 < 68.28 := by
  simpa using (ellipseIntegral_even 2 2 rfl).2.trans_lt ellipseUpper_two

theorem ellipseIntegral_four_bound : ellipseIntegral 4 < 25686 := by
  simpa using (ellipseIntegral_even 1 4 rfl).2.trans_lt ellipseUpper_four

theorem ellipseIntegral_two : ellipseIntegral 2 < 69 := ellipseIntegral_two_bound.trans (by norm_num)

theorem ellipseIntegral_four : 0.55 * ellipseIntegral 4 < 14200 := by
  linarith only [ellipseIntegral_four_bound]

/-- Pointwise weighted AM–GM at the rational scale 2.1. This proves
the fractional estimate and integrability simultaneously. -/
theorem inverse_gap_interpolate {g : ℝ} (hg : 0 < g) :
    1 / g ^ (13/4:ℝ) ≤ (3/8*2.1^5) * (1 / g^2) + (5/8/2.1^3) * (1 / g^4) := by
  have hw := geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 3/8) (by norm_num : (0:ℝ) ≤ 5/8)
    (by norm_num : (0:ℝ) ≤ 2.1^8) (show 0 ≤ 1/g^2 by positivity) (by norm_num)
  rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2.1),div_rpow zero_le_one (by positivity),
    one_rpow,← rpow_natCast_mul hg.le] at hw
  norm_num at hw
  have he : g^(13/4:ℝ) = g^2 * g^(5/4:ℝ) := by
    rw [show (13/4:ℝ) = (↑(2:ℕ):ℝ)+5/4 by norm_num,rpow_add hg,rpow_natCast]
  rw [he]
  have hp : 0 < g^(5/4:ℝ) := by positivity
  field_simp at hw ⊢
  linarith only [hw]

private theorem ellipseIntegral_interpolation :
    IntegrableOn (fun θ => ellipseKernel θ / ellipseGap θ ^ (13/4:ℝ)) (Icc (0:ℝ) π) ∧
    ellipseIntegral (13/4) ≤
      (3/8*2.1^5) * ellipseIntegral 2 + (5/8/2.1^3) * ellipseIntegral 4 := by
  have h₂ := (ellipseIntegrable_two.const_mul (3/8*2.1^5))
  have h₄ := (ellipseIntegrable_four.const_mul (5/8/2.1^3))
  have h := ellipseIntegral_le (13/4) (Integrable.add h₂ h₄) (by
    intro θ hθ
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (inverse_gap_interpolate (ellipseGap_pos hθ)) (ellipseKernel_nonneg θ) |>.trans ?_)
    · exact le_of_eq (by ring)
    · exact le_of_eq (by simp only [Pi.add_apply];ring))
  refine ⟨h.1,h.2.trans_eq ?_⟩
  simp only [trigMean,Pi.add_apply]
  rw [integral_add h₂ h₄,integral_const_mul,integral_const_mul]
  unfold ellipseIntegral
  norm_num
  ring

theorem ellipseIntegrable_fractional :
    IntegrableOn (fun θ => ellipseKernel θ / ellipseGap θ ^ (13/4:ℝ)) (Icc (0:ℝ) π) :=
  ellipseIntegral_interpolation.1

theorem ellipseIntegral_fractional : 0.55 * ellipseIntegral (13/4) < 1550 := by
  linarith only [ellipseIntegral_interpolation.2,ellipseIntegral_two_bound,ellipseIntegral_four_bound]

end StrictPolya
end
end
