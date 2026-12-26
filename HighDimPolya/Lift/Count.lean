/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Trial
public import HighDimPolya.Operators.CompactSpectrum
import Mathlib.Tactic

/-! # Rank-one lifting and its counting principle -/

/-! ## Global integrability of the shifted lifted symbol

The frame is a selection of distinct Euclidean coordinates. A sufficiently
large lift scale gives a translated Gaussian majorant. No boundedness of the
position domain, trace estimate, or counting estimate is a hypothesis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace

lemma profile_le_exp_quarter (x : ℝ) : profile x ≤ Real.exp (4 * x) / 4 := by
  unfold profile
  exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mpr
    (profile_log_lt_exp x).le

lemma liftedParameter_lt_ratio_bound (t : ℝ) (B : {b : ℝ // 1 ≤ b}) :
    liftedParameter t B < B.val / profileRatio t := by
  have hB : 0 < B.val := lt_of_lt_of_le zero_lt_one B.property
  have hp : profile (liftedParameter t B) * profileRatio t =
      B.val * profileSlope (liftedParameter t B) := by
    unfold profileRatio
    rw [← mul_div_assoc]
    apply (div_eq_iff (profile_pos t).ne').mpr
    nlinarith [liftedParameter_slope t B]
  have hb : profile (liftedParameter t B) * profileRatio t < B.val := by
    nlinarith [profileSlope_lt_one (liftedParameter t B)]
  exact (lt_div_iff₀ (profileRatio_pos t)).mpr
    ((mul_lt_mul_of_pos_right (lt_profile _) (profileRatio_pos t)).trans hb)

lemma largeLiftedProfile_le_exp (t : ℝ) (B : {b : ℝ // 1 ≤ b}) (s : ℝ) :
    largeLiftedProfile t B s ≤
      Real.exp (4 * (B.val / profileRatio t - s)) / 4 := by
  have hpre : profile t ≤ profile (liftedParameter t B) :=
    strictMono_profile.monotone (liftedParameter_ge t B)
  have hfirst : largeLiftedProfile t B s ≤ profile (liftedParameter t B - s) := by
    unfold largeLiftedProfile
    apply (div_le_iff₀ (profile_pos _)).mpr
    nlinarith [profile_pos (liftedParameter t B - s)]
  exact hfirst.trans ((profile_le_exp_quarter _).trans
    (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [liftedParameter_lt_ratio_bound t B]))
      (by norm_num)))

lemma smallLiftedProfile_le_exp_of_offset (t : ℝ) (B : {b : ℝ // 0 < b})
    (hhalf : (1 : ℝ) / 2 ≤ B.val) (hB : B.val ≤ 1)
    (s A : ℝ) (hA : 0 ≤ A) (hs : -A ≤ s) :
    smallLiftedProfile t B.val s ≤ Real.exp (4 * (t + A - s)) / 4 := by
  have harg : t - s / B.val ≤ t + A - s := by
    have hm : -s ≤ (A - s) * B.val := by
      by_cases hn : 0 ≤ s
      · nlinarith [mul_nonneg hA B.property.le,
          mul_nonneg hn (sub_nonneg.mpr hB)]
      · have hneg : s < 0 := lt_of_not_ge hn
        nlinarith [mul_nonneg (show 0 ≤ A + s by linarith)
          (sub_nonneg.mpr hB), mul_nonneg hA (show 0 ≤ 2 * B.val - 1 by linarith)]
    have hd := (div_le_iff₀ B.property).mpr hm
    rw [neg_div] at hd
    linarith
  exact (strictMono_profile.monotone harg).trans (profile_le_exp_quarter _)

lemma coordinateSelection_sq_le {d K : ℕ} (e : Fin K → Fin d)
    (he : Function.Injective e) (ξ : Ambient d) :
    (∑ j : Fin K, ⟪ξ, coordinate (e j)⟫_ℝ ^ 2) ≤ ‖ξ‖ ^ 2 := by
  classical
  simp only [coordinate, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial]
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    (∑ j : Fin K, (ξ (e j)) ^ 2) =
        ∑ i ∈ Finset.univ.image e, (ξ i) ^ 2 :=
      by simpa using (Finset.sum_image (s := Finset.univ) (g := e)
        (f := fun i : Fin d => (ξ i) ^ 2) (fun _ _ _ _ h => he h)).symm
    _ ≤ ∑ i : Fin d, (ξ i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => sq_nonneg (ξ i))

lemma gradientLiftWeight_le_norm {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (he : Function.Injective e) (ξ : Ambient d) :
    gradientLiftWeight R e ξ ≤ 1 / 2 + ‖ξ‖ ^ 2 / (2 * R ^ 2) := by
  unfold gradientLiftWeight
  gcongr
  exact coordinateSelection_sq_le e he ξ

lemma norm_sq_le_shifted {d : ℕ} (ξ r : Ambient d) :
    ‖ξ‖ ^ 2 ≤ 2 * ‖ξ + r‖ ^ 2 + 2 * ‖r‖ ^ 2 := by
  have ht : ‖ξ‖ ≤ ‖ξ + r‖ + ‖r‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (ξ + r) r
  nlinarith [norm_nonneg ξ, norm_nonneg (ξ + r), norm_nonneg r,
    sq_nonneg (‖ξ + r‖ - ‖r‖)]

/-- Explicit sufficient scale, depending only on the fixed profile parameter. -/
theorem liftedTrialSymbol_gaussian_bound {d K : ℕ} (E t R : ℝ)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (e : Fin K → Fin d)
    (he : Function.Injective e) (r ξ : Ambient d) :
    liftedTrialSymbol E t R e r ξ ≤
      Real.exp (4 * |t| + 8 * |E| + 2 / profileRatio t + 2 * ‖r‖ ^ 2 -
        2 * ‖ξ + r‖ ^ 2) / 4 := by
  have hR : 0 < R ^ 2 := by
    by_contra hn
    have hz : R ^ 2 = 0 := le_antisymm (le_of_not_gt hn) (sq_nonneg R)
    rw [hz, zero_mul] at hscale
    norm_num at hscale
  have hw : 4 * gradientLiftWeight R e ξ / profileRatio t ≤
      2 / profileRatio t + ‖ξ‖ ^ 2 := by
    have hden : 0 < 2 * R ^ 2 := by positivity
    have hh := gradientLiftWeight_le_norm R e he ξ
    have hmul := (le_div_iff₀ hden).mp (show
      gradientLiftWeight R e ξ - 1 / 2 ≤ ‖ξ‖ ^ 2 / (2 * R ^ 2) by linarith)
    apply (div_le_iff₀ (profileRatio_pos t)).mpr
    have htwo : (2 / profileRatio t) * profileRatio t = 2 :=
      div_mul_cancel₀ _ (profileRatio_pos t).ne'
    have hnon := mul_nonneg (sub_nonneg.mpr hscale) (sq_nonneg ‖ξ‖)
    nlinarith
  unfold liftedTrialSymbol
  unfold liftedProfile
  split
  · rename_i hsmall
    have hb := smallLiftedProfile_le_exp_of_offset t
      ⟨gradientLiftWeight R e ξ, gradientLiftWeight_pos R e ξ⟩
      (gradientLiftWeight_half_le R e ξ) hsmall
      (‖ξ + r‖ ^ 2 - E) |E| (abs_nonneg E)
      (by nlinarith [sq_nonneg ‖ξ + r‖, le_abs_self E])
    refine hb.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by norm_num))
    nlinarith [le_abs_self t, le_abs_self E, sq_nonneg ‖ξ + r‖,
      sq_nonneg ‖r‖, (div_pos (by norm_num : (0:ℝ) < 2) (profileRatio_pos t)).le]
  · rename_i hlarge
    have hb := largeLiftedProfile_le_exp t
      ⟨gradientLiftWeight R e ξ, (lt_of_not_ge hlarge).le⟩ (‖ξ + r‖ ^ 2 - E)
    refine hb.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by norm_num))
    dsimp only
    have hw' : 4 * (gradientLiftWeight R e ξ / profileRatio t) ≤
        2 / profileRatio t + ‖ξ‖ ^ 2 := by simpa only [mul_div_assoc] using hw
    nlinarith [norm_sq_le_shifted ξ r, abs_nonneg t, le_abs_self E, abs_nonneg E]

lemma integrable_angular_gaussian {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : Ambient d => Real.exp (-a * ‖ξ‖ ^ 2))
      (angularFrequencyMeasure d) := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (a : ℂ).re from ha) (0 : ℂ) (0 : Ambient d)
  have he (ξ : Ambient d) :
      ‖Complex.exp (-(a : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
        0 * (⟪(0 : Ambient d), ξ⟫_ℝ : ℂ))‖ = Real.exp (-a * ‖ξ‖ ^ 2) := by
    rw [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hg : Integrable (fun ξ : Ambient d => Real.exp (-a * ‖ξ‖ ^ 2)) volume := by
    simpa only [he] using hi.norm
  exact hg.smul_measure ENNReal.ofReal_ne_top

/-- The full-space shifted symbol is integrable; the scale requirement
is explicit and will be supplied by the manuscript's large K choice. -/
theorem integrable_liftedTrialSymbol {d K : ℕ} (E t R : ℝ)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (e : Fin K → Fin d)
    (he : Function.Injective e) (r : Ambient d) :
    Integrable (liftedTrialSymbol E t R e r) (angularFrequencyMeasure d) := by
  let C := 4 * |t| + 8 * |E| + 2 / profileRatio t + 2 * ‖r‖ ^ 2
  have hg := ((measurePreserving_add_right (angularFrequencyMeasure d) r).integrable_comp
    (by fun_prop : AEStronglyMeasurable
      (fun ξ : Ambient d => Real.exp (-(2:ℝ) * ‖ξ‖ ^ 2))
      (angularFrequencyMeasure d))).mpr
        (integrable_angular_gaussian (d := d) (by norm_num : (0:ℝ) < 2))
  refine (hg.const_mul (Real.exp C / 4)).mono'
    (measurable_liftedTrialSymbol E t R e r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (liftedTrialSymbol_pos E t R e r ξ).le]
  have hb := liftedTrialSymbol_gaussian_bound E t R hscale e he r ξ
  convert hb using 1
  dsimp only [C, Function.comp_apply]
  rw [Real.exp_sub, show -2 * ‖ξ + r‖ ^ 2 = -(2 * ‖ξ + r‖ ^ 2) by ring,
    Real.exp_neg]
  ring

end HighDimPolya

end
end

/-! ## Hilbert–Schmidt rank-one vector compression

The source of the square-root factor is a finite product of actual domain L²
spaces. Its target is scalar angular-frequency L². Thus its adjoint is the
source manuscript's operator L, and both products retain their spaces.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal

abbrev VectorDomainL2 {d : ℕ} (Ω : Set (Ambient d)) (n : ℕ) :=
  PiLp 2 (fun _ : Fin n => ComplexDomainL2 Ω)

def gradientLiftDirection {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (ξ : Ambient d) : PiLp 2 (fun _ : Fin (K + 1) => ℂ) :=
  ((Real.sqrt (gradientLiftWeight R e ξ) : ℂ)⁻¹) • gradientLiftCoordinates R e ξ

lemma continuous_gradientLiftCoordinates {d K : ℕ} (R : ℝ) (e : Fin K → Fin d) :
    Continuous (gradientLiftCoordinates R e) := by
  unfold gradientLiftCoordinates
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp only [Fin.cases_zero, Fin.cases_succ] <;>
    fun_prop

lemma continuous_gradientLiftDirection {d K : ℕ} (R : ℝ) (e : Fin K → Fin d) :
    Continuous (gradientLiftDirection R e) := by
  have hc : Continuous (fun ξ : Ambient d =>
      (Real.sqrt (gradientLiftWeight R e ξ) : ℂ)⁻¹) := by
    apply Continuous.inv₀
    · exact Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (continuous_gradientLiftWeight R e))
    · intro ξ
      exact_mod_cast (Real.sqrt_pos.mpr (gradientLiftWeight_pos R e ξ)).ne'
  exact hc.smul (continuous_gradientLiftCoordinates R e)

lemma gradientLiftDirection_norm_sq {d K : ℕ} (R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (ξ : Ambient d) : ‖gradientLiftDirection R e ξ‖ ^ 2 = 1 := by
  rw [gradientLiftDirection, norm_smul, mul_pow, norm_inv, inv_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (gradientLiftWeight_pos R e ξ).le,
    gradientLiftCoordinates_norm_sq R hR e ξ,
    inv_mul_cancel₀ (gradientLiftWeight_pos R e ξ).ne']

lemma gradientLiftDirection_inner_coordinates {d K : ℕ} (R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (ξ : Ambient d) :
    ⟪gradientLiftDirection R e ξ, gradientLiftCoordinates R e ξ⟫_ℂ =
      (Real.sqrt (gradientLiftWeight R e ξ) : ℂ) := by
  have hi : ⟪gradientLiftCoordinates R e ξ, gradientLiftCoordinates R e ξ⟫_ℂ =
      (gradientLiftWeight R e ξ : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    rw [← RCLike.ofReal_pow, gradientLiftCoordinates_norm_sq R hR e ξ]
    rfl
  rw [gradientLiftDirection, inner_smul_left, map_inv₀, Complex.conj_ofReal, hi]
  have hs := Real.sq_sqrt (gradientLiftWeight_pos R e ξ).le
  have hn : (Real.sqrt (gradientLiftWeight R e ξ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (gradientLiftWeight_pos R e ξ)).ne'
  have hsC : (gradientLiftWeight R e ξ : ℂ) =
      (Real.sqrt (gradientLiftWeight R e ξ) : ℂ) ^ 2 := by exact_mod_cast hs.symm
  rw [hsC]
  field_simp

def directionPlaneWaveKernel {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] {n : ℕ}
    (a : Ambient d → PiLp 2 (fun _ : Fin n => ℂ)) (ξ : Ambient d) :
    VectorDomainL2 Ω n :=
  WithLp.toLp 2 (fun k => a ξ k • planeWaveVector Ω ξ)

lemma continuous_directionPlaneWaveKernel {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] {n : ℕ}
    (a : Ambient d → PiLp 2 (fun _ : Fin n => ℂ)) (ha : Continuous a) :
    Continuous (directionPlaneWaveKernel Ω a) := by
  unfold directionPlaneWaveKernel
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro k
  exact ((PiLp.continuous_apply 2 _ k).comp ha).smul (continuous_planeWaveVector Ω)

lemma directionPlaneWaveKernel_norm_sq {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] {n : ℕ}
    (a : Ambient d → PiLp 2 (fun _ : Fin n => ℂ))
    (ha : ∀ ξ, ‖a ξ‖ ^ 2 = 1) (ξ : Ambient d) :
    ‖directionPlaneWaveKernel Ω a ξ‖ ^ 2 = realVolume Ω := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [directionPlaneWaveKernel, PiLp.toLp_apply, norm_smul, mul_pow,
    planeWaveVector_real_sq_norm]
  rw [← Finset.sum_mul, ← PiLp.norm_sq_eq_of_L2, ha ξ, one_mul]

def rankOneMultiplierKernel {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] {n : ℕ}
    (a : Ambient d → PiLp 2 (fun _ : Fin n => ℂ)) (b q : Ambient d → ℝ)
    (ξ : Ambient d) : VectorDomainL2 Ω n :=
  ((b ξ * Real.sqrt (q ξ) : ℝ) : ℂ) • directionPlaneWaveKernel Ω a ξ

lemma rankOneMultiplierKernel_norm_sq {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] {n : ℕ}
    (a : Ambient d → PiLp 2 (fun _ : Fin n => ℂ))
    (ha : ∀ ξ, ‖a ξ‖ ^ 2 = 1) (b q : Ambient d → ℝ)
    (hq : ∀ ξ, 0 ≤ q ξ) (ξ : Ambient d) :
    ‖rankOneMultiplierKernel Ω a b q ξ‖ ^ 2 = realVolume Ω * (b ξ ^ 2 * q ξ) := by
  rw [rankOneMultiplierKernel, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hq ξ),
    directionPlaneWaveKernel_norm_sq Ω a ha ξ, mul_comm]

lemma rankOneMultiplierKernel_memLp {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] {n : ℕ}
    (a : Ambient d → PiLp 2 (fun _ : Fin n => ℂ)) (hac : Continuous a)
    (ha : ∀ ξ, ‖a ξ‖ ^ 2 = 1) (b q : Ambient d → ℝ)
    (hb : Measurable b) (hbound : ∀ ξ, |b ξ| ≤ 1)
    (hqm : Measurable q) (hq : ∀ ξ, 0 ≤ q ξ)
    (hqi : Integrable q (angularFrequencyMeasure d)) :
    MemLp (rankOneMultiplierKernel Ω a b q) 2 (angularFrequencyMeasure d) := by
  have hk : AEStronglyMeasurable (rankOneMultiplierKernel Ω a b q)
      (angularFrequencyMeasure d) :=
    ((Complex.continuous_ofReal.measurable.comp (hb.mul hqm.sqrt)).aestronglyMeasurable).smul
      (continuous_directionPlaneWaveKernel Ω a hac).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hk).mpr
  simp_rw [rankOneMultiplierKernel_norm_sq Ω a ha b q hq]
  have hV : 0 ≤ realVolume Ω := ENNReal.toReal_nonneg
  apply (hqi.const_mul (realVolume Ω)).mono'
    (measurable_const.mul ((hb.pow_const 2).mul hqm)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ξ
  change ‖realVolume Ω * (b ξ ^ 2 * q ξ)‖ ≤ realVolume Ω * q ξ
  rw [Real.norm_of_nonneg (mul_nonneg hV (mul_nonneg (sq_nonneg _) (hq ξ)))]
  have hs : b ξ ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (b ξ), sq_abs (b ξ), hbound ξ]
  nlinarith [mul_nonneg hV (hq ξ),
    mul_nonneg hV (mul_nonneg (sub_nonneg.mpr hs) (hq ξ))]

def rankOneMultiplierFactor {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] {n : ℕ}
    (a : Ambient d → PiLp 2 (fun _ : Fin n => ℂ)) (hac : Continuous a)
    (ha : ∀ ξ, ‖a ξ‖ ^ 2 = 1) (b q : Ambient d → ℝ)
    (hb : Measurable b) (hbound : ∀ ξ, |b ξ| ≤ 1)
    (hqm : Measurable q) (hq : ∀ ξ, 0 ≤ q ξ)
    (hqi : Integrable q (angularFrequencyMeasure d)) :
    VectorDomainL2 Ω n →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  l2KernelEvaluation _ (rankOneMultiplierKernel Ω a b q)
    (rankOneMultiplierKernel_memLp Ω a hac ha b q hb hbound hqm hq hqi)

lemma rankOneMultiplierFactor_coeFn {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] {n : ℕ}
    (a : Ambient d → PiLp 2 (fun _ : Fin n => ℂ)) (hac : Continuous a)
    (ha : ∀ ξ, ‖a ξ‖ ^ 2 = 1) (b q : Ambient d → ℝ)
    (hb : Measurable b) (hbound : ∀ ξ, |b ξ| ≤ 1)
    (hqm : Measurable q) (hq : ∀ ξ, 0 ≤ q ξ)
    (hqi : Integrable q (angularFrequencyMeasure d)) (v : VectorDomainL2 Ω n) :
    (rankOneMultiplierFactor Ω a hac ha b q hb hbound hqm hq hqi v :
      Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ =>
        ((b ξ * Real.sqrt (q ξ) : ℝ) : ℂ) *
          ∑ k : Fin n, (starRingEnd ℂ) (a ξ k) * ⟪planeWaveVector Ω ξ, v k⟫_ℂ := by
  refine (l2KernelEvaluation_coeFn _ (rankOneMultiplierKernel Ω a b q)
    (rankOneMultiplierKernel_memLp Ω a hac ha b q hb hbound hqm hq hqi) v).mono
      fun ξ hξ => ?_
  change rankOneMultiplierFactor Ω a hac ha b q hb hbound hqm hq hqi v ξ =
    ⟪rankOneMultiplierKernel Ω a b q ξ, v⟫_ℂ at hξ
  rw [hξ, rankOneMultiplierKernel, inner_smul_left, Complex.conj_ofReal,
    PiLp.inner_apply]
  simp only [directionPlaneWaveKernel, PiLp.toLp_apply, inner_smul_left]

/-- Exact source energy V ∫ b²q, on the vector domain space. -/
theorem rankOneMultiplierFactor_energy {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] {n : ℕ}
    (a : Ambient d → PiLp 2 (fun _ : Fin n => ℂ)) (hac : Continuous a)
    (ha : ∀ ξ, ‖a ξ‖ ^ 2 = 1) (b q : Ambient d → ℝ)
    (hb : Measurable b) (hbound : ∀ ξ, |b ξ| ≤ 1)
    (hqm : Measurable q) (hq : ∀ ξ, 0 ≤ q ξ)
    (hqi : Integrable q (angularFrequencyMeasure d)) {ι : Type*} [Countable ι]
    (basis : HilbertBasis ι ℂ (VectorDomainL2 Ω n)) :
    hilbertSchmidtEnergy (rankOneMultiplierFactor Ω a hac ha b q hb hbound hqm hq hqi)
      basis = volume Ω * ∫⁻ ξ, ENNReal.ofReal (b ξ ^ 2 * q ξ)
        ∂angularFrequencyMeasure d := by
  rw [rankOneMultiplierFactor, l2KernelEvaluation_hilbertSchmidtEnergy]
  have hV : 0 ≤ realVolume Ω := ENNReal.toReal_nonneg
  simp_rw [rankOneMultiplierKernel_norm_sq Ω a ha b q hq,
    ENNReal.ofReal_mul hV]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hf : volume Ω ≠ ⊤ := by
    simpa using (measure_lt_top (volume.restrict Ω) Set.univ).ne
  rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf]

/-- Compactness follows from actual square-integrable kernel energy. -/
theorem rankOneMultiplierFactor_isCompactOperator {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] {n : ℕ}
    (a : Ambient d → PiLp 2 (fun _ : Fin n => ℂ)) (hac : Continuous a)
    (ha : ∀ ξ, ‖a ξ‖ ^ 2 = 1) (b q : Ambient d → ℝ)
    (hb : Measurable b) (hbound : ∀ ξ, |b ξ| ≤ 1)
    (hqm : Measurable q) (hq : ∀ ξ, 0 ≤ q ξ)
    (hqi : Integrable q (angularFrequencyMeasure d)) :
    IsCompactOperator (rankOneMultiplierFactor Ω a hac ha b q hb hbound hqm hq hqi) := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι, basis, _⟩ := exists_hilbertBasis ℂ (VectorDomainL2 Ω n)
  let : Countable ι := hilbertBasis_countable_of_separable basis
  exact isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ basis
    (l2KernelEvaluation_hilbertSchmidtEnergy_lt_top _ _ _ basis)

end HighDimPolya

end
end

/-! ## The shifted trial space for a compact positive compression

The lifted trial form is consumed as a norm inequality for the literal
Hilbert–Schmidt factor. Both products are compact and positive. No spectral
counting or min–max conclusion is assumed here.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

def shiftedTrialFactor {d K : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    VectorDomainL2 Ω (K + 1) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  rankOneMultiplierFactor Ω (gradientLiftDirection R e)
    (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e)
    (fun _ => 1) (liftedTrialSymbol E t R e r) measurable_const (by intro ξ; norm_num)
    (measurable_liftedTrialSymbol E t R e r) (fun ξ => (liftedTrialSymbol_pos E t R e r ξ).le)
    (integrable_liftedTrialSymbol E t R hscale e he r)

def shiftedTrialVectorCompression {d K : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    VectorDomainL2 Ω (K + 1) →L[ℂ] VectorDomainL2 Ω (K + 1) :=
  (adjoint (shiftedTrialFactor Ω E t R hR e he hscale r)).comp
    (shiftedTrialFactor Ω E t R hR e he hscale r)

def shiftedTrialScalarCompression {d K : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (shiftedTrialFactor Ω E t R hR e he hscale r).comp
    (adjoint (shiftedTrialFactor Ω E t R hR e he hscale r))

lemma shiftedTrialFactor_compact {d K : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    IsCompactOperator (shiftedTrialFactor Ω E t R hR e he hscale r) :=
  rankOneMultiplierFactor_isCompactOperator Ω _ _ _ _ _ _ _ _ _ _

lemma shiftedTrialVectorCompression_compact {d K : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    IsCompactOperator (shiftedTrialVectorCompression Ω E t R hR e he hscale r) :=
  (shiftedTrialFactor_compact Ω E t R hR e he hscale r).clm_comp _

lemma shiftedTrialScalarCompression_compact {d K : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    IsCompactOperator (shiftedTrialScalarCompression Ω E t R hR e he hscale r) :=
  (shiftedTrialFactor_compact Ω E t R hR e he hscale r).comp_clm _

lemma shiftedTrialVectorCompression_positive {d K : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    (shiftedTrialVectorCompression Ω E t R hR e he hscale r).IsPositive :=
  isPositive_adjoint_comp_self _

lemma shiftedTrialScalarCompression_positive {d K : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    (shiftedTrialScalarCompression Ω E t R hR e he hscale r).IsPositive :=
  isPositive_self_comp_adjoint _

/-- The factor acts on every actual lifted vector with the coefficient
sqrt(q B), independently of any spectral min–max theorem. -/
lemma shiftedTrialFactor_on_lift {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E) :
    (shiftedTrialFactor Ω E t R hR e he hscale r
      (shiftedDirichletGradientLift ho hf E R e r v) : Ambient d → ℂ)
      =ᵐ[angularFrequencyMeasure d] fun ξ =>
        (Real.sqrt (liftedTrialSymbol E t R e r ξ) : ℂ) *
        (Real.sqrt (gradientLiftWeight R e ξ) : ℂ) *
          domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ := by
  filter_upwards [rankOneMultiplierFactor_coeFn Ω (gradientLiftDirection R e)
    (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e)
    (fun _ => 1) (liftedTrialSymbol E t R e r) measurable_const (by intro ξ; norm_num)
    (measurable_liftedTrialSymbol E t R e r) (fun ξ => (liftedTrialSymbol_pos E t R e r ξ).le)
    (integrable_liftedTrialSymbol E t R hscale e he r)
    (shiftedDirichletGradientLift ho hf E R e r v),
    angularFourierL2_zeroExtend_coeFn ho.measurableSet (domainModulation Ω r v)]
    with ξ hfactor hfourier
  change shiftedTrialFactor Ω E t R hR e he hscale r
    (shiftedDirichletGradientLift ho hf E R e r v) ξ = _ at hfactor ⊢
  change domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ =
    ⟪planeWaveVector Ω ξ, domainModulation Ω r v⟫_ℂ at hfourier
  rw [hfactor]
  simp only [one_mul]
  simp_rw [shiftedDirichletGradientLift_fourier_pairing ho hf E R hR e r ξ v hv,
    ← mul_assoc]
  rw [← Finset.sum_mul]
  have hinner := gradientLiftDirection_inner_coordinates R hR e ξ
  rw [PiLp.inner_apply] at hinner
  simp only [RCLike.inner_apply'] at hinner
  rw [hinner, hfourier]
  ring

lemma shiftedLift_norm_sq_integral {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (r : Ambient d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E) :
    ‖shiftedDirichletGradientLift ho hf E R e r v‖ ^ 2 =
      ∫ ξ, gradientLiftWeight R e ξ *
        ‖domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ‖ ^ 2
        ∂angularFrequencyMeasure d := by
  let w := shiftedDirichletGradientLift ho hf E R e r v
  have hn (k : Fin (K + 1)) : ‖w k‖ ^ 2 = ∫ ξ,
      ‖domainFourierIsometry ho.measurableSet (w k) ξ‖ ^ 2
        ∂angularFrequencyMeasure d := by
    rw [← sq_norm_L2_eq_integral, LinearIsometry.norm_map]
  change ‖w‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [hn]
  rw [← integral_finsetSum _ (fun k _ =>
    (Lp.memLp (domainFourierIsometry ho.measurableSet (w k))).integrable_norm_pow
      (by decide : (2:ℕ) ≠ 0))]
  exact integral_congr_ae (shiftedDirichletGradientLift_mass_ae ho hf E R hR e r v hv).symm

lemma shiftedTrialFactor_on_lift_norm_sq {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E) :
    ‖shiftedTrialFactor Ω E t R hR e he hscale r
      (shiftedDirichletGradientLift ho hf E R e r v)‖ ^ 2 =
      ∫ ξ, gradientLiftWeight R e ξ * liftedTrialSymbol E t R e r ξ *
        ‖domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ‖ ^ 2
        ∂angularFrequencyMeasure d := by
  rw [sq_norm_L2_eq_integral]
  apply integral_congr_ae
  filter_upwards [shiftedTrialFactor_on_lift ho hf E t R hR e he hscale r v hv]
    with ξ hξ
  rw [hξ, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt (liftedTrialSymbol_pos E t R e r ξ).le,
    Real.sq_sqrt (gradientLiftWeight_pos R e ξ).le]
  ring

/-- The factor satisfies the inclusive Rayleigh inequality on the whole
lifted Dirichlet spectral space. This uses the proved trial form. -/
theorem shiftedTrialFactor_trial_norm {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E) :
    profile t * ‖shiftedDirichletGradientLift ho hf E R e r v‖ ^ 2 ≤
      ‖shiftedTrialFactor Ω E t R hR e he hscale r
        (shiftedDirichletGradientLift ho hf E R e r v)‖ ^ 2 := by
  let mass (ξ : Ambient d) := gradientLiftWeight R e ξ *
    ‖domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ‖ ^ 2
  have hi : Integrable mass (angularFrequencyMeasure d) :=
    shiftedDirichletGradientLift_mass_integrable ho hf E R hR e r v hv
  have hq : Integrable (fun ξ => liftedTrialSymbol E t R e r ξ * mass ξ)
      (angularFrequencyMeasure d) := by
    apply hi.bdd_mul (measurable_liftedTrialSymbol E t R e r).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ξ
    rw [Real.norm_of_nonneg (liftedTrialSymbol_pos E t R e r ξ).le]
    exact liftedTrialSymbol_bound E t R e r ξ
  have hn := shiftedDirichlet_trial_form_nonneg ho hf E t R hR e r v hv
  have hid : (fun ξ => gradientLiftWeight R e ξ *
      (liftedTrialSymbol E t R e r ξ - profile t) *
      ‖domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ‖ ^ 2) =
      (fun ξ => liftedTrialSymbol E t R e r ξ * mass ξ - profile t * mass ξ) := by
    funext ξ
    dsimp [mass]
    ring
  rw [hid, integral_sub hq (hi.const_mul (profile t)), integral_const_mul] at hn
  rw [shiftedLift_norm_sq_integral ho hf E R hR e r v hv,
    shiftedTrialFactor_on_lift_norm_sq ho hf E t R hR e he hscale r v hv]
  have hmass : (fun ξ => gradientLiftWeight R e ξ * liftedTrialSymbol E t R e r ξ *
      ‖domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ‖ ^ 2) =
      (fun ξ => liftedTrialSymbol E t R e r ξ * mass ξ) := by
    funext ξ
    dsimp [mass]
    ring
  rw [hmass]
  exact sub_nonneg.mp hn

/-- The entire trial subspace, with actual dimension N(E) and the quadratic
inequality for the compact positive vector compression, including equality. -/
theorem exists_shiftedTrialVectorSpace {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    ∃ V : Submodule ℂ (VectorDomainL2 Ω (K + 1)),
      FiniteDimensional ℂ V ∧ Module.finrank ℂ V = realDirichletCount ho hf E ∧
      ∀ w ∈ V, profile t * ‖w‖ ^ 2 ≤
        (⟪shiftedTrialVectorCompression Ω E t R hR e he hscale r w, w⟫_ℂ).re := by
  let U := complexDirichletLowSpace ho hf E
  let L := shiftedDirichletGradientLift ho hf E R e r
  let V := U.map L
  let : FiniteDimensional ℂ U := complexDirichletLowSpace_finiteDimensional ho hf E
  let equiv := Submodule.equivMapOfInjective L
    (shiftedDirichletGradientLift_injective ho hf E R e r) U
  have hfinite : FiniteDimensional ℂ V :=
    FiniteDimensional.of_injective equiv.symm.toLinearMap equiv.symm.injective
  refine ⟨V, hfinite, shiftedDirichletGradientLift_finrank ho hf E R e r, ?_⟩
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
  rw [shiftedTrialVectorCompression, comp_apply, adjoint_inner_left,
    ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  exact shiftedTrialFactor_trial_norm ho hf E t R hR e he hscale r v hv

/-- Exact factor energy for weight one, used by the counting construction. -/
theorem shiftedTrialFactor_energy {d K : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    {ι : Type*} [Countable ι] (basis : HilbertBasis ι ℂ (VectorDomainL2 Ω (K + 1))) :
    hilbertSchmidtEnergy (shiftedTrialFactor Ω E t R hR e he hscale r) basis =
      volume Ω * ENNReal.ofReal (∫ ξ, liftedTrialSymbol E t R e r ξ
        ∂angularFrequencyMeasure d) := by
  rw [shiftedTrialFactor, rankOneMultiplierFactor_energy]
  simp only [one_pow, one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_liftedTrialSymbol E t R hscale e he r)
    (Filter.Eventually.of_forall fun ξ => (liftedTrialSymbol_pos E t R e r ξ).le)]

end HighDimPolya

end
end

/-! ## Positive spectral multiplicities of the two factor products

The eigenspace maps are `T` and `μ⁻¹ T*`, not a selected replacement operator.
The threshold-index equivalence preserves the eigenvalue.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Module.End Set
open scoped InnerProductSpace

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Exact multiplicity-preserving identification at every nonzero eigenvalue. -/
def adjointProductEigenspaceEquiv (T : H →L[ℂ] G) (μ : ℂ) (hμ : μ ≠ 0) :
    eigenspace ((adjoint T).comp T).toLinearMap μ ≃ₗ[ℂ]
      eigenspace (T.comp (adjoint T)).toLinearMap μ :=
  { toFun := fun x => ⟨T x, by
      apply mem_eigenspace_iff.mpr
      have hx := mem_eigenspace_iff.mp x.property
      change adjoint T (T (x : H)) = μ • (x : H) at hx
      change T (adjoint T (T (x : H))) = μ • T (x : H)
      rw [hx, map_smul]⟩
    invFun := fun y => ⟨μ⁻¹ • adjoint T y, by
      apply mem_eigenspace_iff.mpr
      have hy := mem_eigenspace_iff.mp y.property
      change T (adjoint T (y : G)) = μ • (y : G) at hy
      change adjoint T (T (μ⁻¹ • adjoint T (y : G))) =
        μ • (μ⁻¹ • adjoint T (y : G))
      rw [map_smul, map_smul, hy, map_smul, smul_smul, smul_smul]
      rw [inv_mul_cancel₀ hμ, mul_inv_cancel₀ hμ]⟩
    left_inv := by
      intro x
      apply Subtype.ext
      have hx := mem_eigenspace_iff.mp x.property
      change adjoint T (T (x : H)) = μ • (x : H) at hx
      change μ⁻¹ • adjoint T (T (x : H)) = (x : H)
      rw [hx, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    right_inv := by
      intro y
      apply Subtype.ext
      have hy := mem_eigenspace_iff.mp y.property
      change T (adjoint T (y : G)) = μ • (y : G) at hy
      change T (μ⁻¹ • adjoint T (y : G)) = (y : G)
      rw [map_smul, hy, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    map_add' := by intro x y; apply Subtype.ext; exact map_add T (x : H) (y : H)
    map_smul' := by intro a x; apply Subtype.ext; exact map_smul T a (x : H) }

lemma compactEigenspaceIndex_finite_above (A : H →L[ℂ] H) (hc : IsCompactOperator A)
    (hA : IsSelfAdjoint A) {s : ℝ} (hs : 0 < s) {μ : ℂ} (hμ : s ≤ μ.re) :
    Finite (compactEigenspaceIndex A μ) := by
  let S := {i : CompactEigenIndex A | s ≤ i.1.re}
  let : Finite S := (compactEigenbasis_threshold_finite A hc hA hs).to_subtype
  let F : compactEigenspaceIndex A μ → S := fun i => ⟨⟨μ, i⟩, hμ⟩
  apply Finite.of_injective F
  intro i j hij
  have h := congrArg (fun z : S => z.val) hij
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- Equality of dimensions is converted to an index equivalence only after
the positive-threshold eigenspaces have been proved finite. -/
def compactEigenspaceIndexEquiv (A : H →L[ℂ] H) (B : G →L[ℂ] G)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B)
    {s : ℝ} (hs : 0 < s) (μ : ℂ) (hμ : s ≤ μ.re)
    (e : eigenspace A.toLinearMap μ ≃ₗ[ℂ] eigenspace B.toLinearMap μ) :
    compactEigenspaceIndex A μ ≃ compactEigenspaceIndex B μ := by
  letI : Finite (compactEigenspaceIndex A μ) :=
    compactEigenspaceIndex_finite_above A hcA hA hs hμ
  letI : Finite (compactEigenspaceIndex B μ) :=
    compactEigenspaceIndex_finite_above B hcB hB hs hμ
  letI := Fintype.ofFinite (compactEigenspaceIndex A μ)
  letI := Fintype.ofFinite (compactEigenspaceIndex B μ)
  apply Fintype.equivOfCardEq
  rw [← Module.finrank_eq_card_basis
      (compactEigenspaceHilbertBasis A μ).toOrthonormalBasis.toBasis,
    ← Module.finrank_eq_card_basis
      (compactEigenspaceHilbertBasis B μ).toOrthonormalBasis.toBasis]
  exact e.finrank_eq

/-- The complete threshold index sets, with multiplicities, are equivalent.
This also retains equality at the threshold. -/
def adjointProductThresholdEquiv (T : H →L[ℂ] G) (hc : IsCompactOperator T)
    {s : ℝ} (hs : 0 < s) :
    {i : CompactEigenIndex ((adjoint T).comp T) | s ≤ i.1.re} ≃
      {i : CompactEigenIndex (T.comp (adjoint T)) | s ≤ i.1.re} := by
  let A := (adjoint T).comp T
  let B := T.comp (adjoint T)
  have hcA : IsCompactOperator A := hc.clm_comp _
  have hcB : IsCompactOperator B := hc.comp_clm _
  have hA : IsSelfAdjoint A := (isPositive_adjoint_comp_self T).isSelfAdjoint
  have hB : IsSelfAdjoint B := (isPositive_self_comp_adjoint T).isSelfAdjoint
  have hne (μ : ℂ) (hμ : s ≤ μ.re) : μ ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hμ
    exact (not_le_of_gt hs) hμ
  let e (μ : ℂ) (hμ : s ≤ μ.re) : compactEigenspaceIndex A μ ≃
      compactEigenspaceIndex B μ :=
    compactEigenspaceIndexEquiv A B hcA hA hcB hB hs μ hμ
      (adjointProductEigenspaceEquiv T μ (hne μ hμ))
  exact
    { toFun := fun i => ⟨⟨i.val.1, e i.val.1 i.property i.val.2⟩, i.property⟩
      invFun := fun i => ⟨⟨i.val.1, (e i.val.1 i.property).symm i.val.2⟩, i.property⟩
      left_inv := by
        intro i
        apply Subtype.ext
        simp only [Equiv.symm_apply_apply]
        exact Sigma.eta i.val
      right_inv := by
        intro i
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply]
        exact Sigma.eta i.val }

theorem compactInclusiveCount_adjoint_products (T : H →L[ℂ] G)
    (hc : IsCompactOperator T) {s : ℝ} (hs : 0 < s) :
    compactInclusiveCount ((adjoint T).comp T) s =
      compactInclusiveCount (T.comp (adjoint T)) s :=
  Nat.card_congr (adjointProductThresholdEquiv T hc hs)

end HighDimPolya

end
end

/-! ## The inclusive shifted trial count

The real Dirichlet count and the compact scalar compression count are different
objects. The entire lifted trial space and the proved product multiplicity
equivalence bridge them. The translated free count is exactly the Weyl term.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap Metric
open scoped InnerProductSpace

theorem realDirichletCount_le_shiftedTrialScalarCount {d K : ℕ}
    {Ω : Set (Ambient d)} (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    realDirichletCount ho hf E ≤
      compactInclusiveCount (shiftedTrialScalarCompression Ω E t R hR e he hscale r)
        (profile t) := by
  obtain ⟨V, hV, hdim, htrial⟩ :=
    exists_shiftedTrialVectorSpace ho hf E t R hR e he hscale r
  let : FiniteDimensional ℂ V := hV
  have hc := shiftedTrialVectorCompression_compact Ω E t R hR e he hscale r
  have hsa := (shiftedTrialVectorCompression_positive Ω E t R hR e he hscale r).isSelfAdjoint
  have hcount := finrank_le_compactInclusiveCount _ hc hsa (profile_pos t) V htrial
  rw [hdim] at hcount
  have heq := compactInclusiveCount_adjoint_products
    (shiftedTrialFactor Ω E t R hR e he hscale r)
    (shiftedTrialFactor_compact Ω E t R hR e he hscale r) (profile_pos t)
  change compactInclusiveCount (shiftedTrialVectorCompression Ω E t R hR e he hscale r)
    (profile t) = compactInclusiveCount
      (shiftedTrialScalarCompression Ω E t R hR e he hscale r) (profile t) at heq
  exact hcount.trans_eq heq

lemma sqrt_pow_eq_half_rpow {E : ℝ} (hE : 0 ≤ E) (d : ℕ) :
    (Real.sqrt E) ^ d = E ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hE]
  congr 1
  ring

/-- The free threshold uses a closed ball, also in odd dimensions. -/
theorem shiftedTrialSymbol_freeCount {d K : ℕ} (Ω : Set (Ambient d))
    {E : ℝ} (hE : 0 < E) (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    realVolume Ω * (∫ ξ, {η | profile t ≤ liftedTrialSymbol E t R e r η}.indicator
      (fun _ => (1 : ℝ)) ξ ∂angularFrequencyMeasure d) = weylTerm Ω E := by
  classical
  have hid : (fun ξ => {η | profile t ≤ liftedTrialSymbol E t R e r η}.indicator
      (fun _ => (1 : ℝ)) ξ) =
      (fun ξ => (closedBall (0 : Ambient d) (Real.sqrt E)).indicator
        (fun _ => (1 : ℝ)) (ξ + r)) := by
    funext ξ
    have hiff : ‖ξ + r‖ ^ 2 ≤ E ↔ ‖ξ + r‖ ≤ Real.sqrt E := by
      constructor <;> intro h <;>
        nlinarith [Real.sq_sqrt hE.le, Real.sqrt_nonneg E, norm_nonneg (ξ + r)]
    change (if profile t ≤ liftedTrialSymbol E t R e r ξ then (1 : ℝ) else 0) =
      (if ξ + r ∈ closedBall (0 : Ambient d) (Real.sqrt E) then 1 else 0)
    simp only [liftedTrialSymbol_ge_iff, mem_closedBall_zero_iff, hiff]
  rw [hid, angularFrequencyMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2 * Real.pi : ℝ) ^ d)⁻¹)]
  rw [integral_add_right_eq_self, integral_indicator_const 1 measurableSet_closedBall]
  simp only [smul_eq_mul, mul_one]
  rw [Measure.addHaar_real_closedBall volume (0 : Ambient d)
      (Real.sqrt_nonneg E), finrank_euclideanSpace_fin, sqrt_pow_eq_half_rpow hE.le d]
  unfold weylTerm unitBallVolume
  rw [measureReal_def]
  simp only [div_eq_mul_inv]
  ring

/-- The trial inequality compares the two spectral counts with the
translated free count, including the contribution at the threshold. -/
theorem shiftedTrial_relative_count_bound {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) [IsFiniteMeasure (volume.restrict Ω)]
    {E : ℝ} (hE : 0 < E) (t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    (realDirichletCount ho hf E : ℝ) - weylTerm Ω E ≤
      (compactInclusiveCount (shiftedTrialScalarCompression Ω E t R hR e he hscale r)
        (profile t) : ℝ) -
      realVolume Ω * (∫ ξ, {η | profile t ≤ liftedTrialSymbol E t R e r η}.indicator
        (fun _ => (1 : ℝ)) ξ ∂angularFrequencyMeasure d) := by
  rw [shiftedTrialSymbol_freeCount Ω hE t R e r]
  exact sub_le_sub_right
    (Nat.cast_le.mpr (realDirichletCount_le_shiftedTrialScalarCount
      ho hf E t R hR e he hscale r)) _

end HighDimPolya

end
end

/-! ## Identification of the lifted scalar compression

The kernel factor is identified on its literal spaces with the finite
coordinate Fourier row. Its scalar product is the manuscript's
`sqrt(q) b a* (P ⊗ Id) a b sqrt(q)`, with the domain Fourier projection.
No trace comparison or counting estimate is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

/-- The finite row `a* U`, where `U` is the zero-extension Fourier
isometry in each coordinate. -/
def directionFourierRow {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    VectorDomainL2 Ω n →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  ∑ k : Fin n, (boundedMultiplier (angularFrequencyMeasure d) (star (A k))).comp
    ((domainFourierIsometry hs).toContinuousLinearMap.comp
      (PiLp.proj 2 (fun _ : Fin n => ComplexDomainL2 Ω) k))

/-- The scalar operator `a* (P ⊗ Id) a`. -/
def directionFourierCompression {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  ∑ k : Fin n, (boundedMultiplier (angularFrequencyMeasure d) (star (A k))).comp
    ((domainFourierProjection hs).comp (boundedMultiplier (angularFrequencyMeasure d) (A k)))

lemma directionFourierRow_coeFn {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d))
    (v : VectorDomainL2 Ω n) :
    (directionFourierRow hs A v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ∑ k : Fin n, (starRingEnd ℂ) (A k ξ) *
        domainFourierIsometry hs (v k) ξ := by
  have hm : ∀ᵐ ξ ∂angularFrequencyMeasure d, ∀ k : Fin n,
      boundedMultiplier (angularFrequencyMeasure d) (star (A k))
        (domainFourierIsometry hs (v k)) ξ =
      (starRingEnd ℂ) (A k ξ) * domainFourierIsometry hs (v k) ξ := by
    rw [ae_all_iff]
    intro k
    filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d)
      (star (A k)) (domainFourierIsometry hs (v k)), Lp.coeFn_star (A k)]
      with ξ hξ hstar
    simpa only [hstar, Pi.star_apply, starRingEnd_apply] using hξ
  have he : directionFourierRow hs A v =
      ∑ k : Fin n, boundedMultiplier (angularFrequencyMeasure d) (star (A k))
        (domainFourierIsometry hs (v k)) := by
    simp [directionFourierRow, PiLp.proj_apply]
  rw [he]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k : Fin n =>
    boundedMultiplier (angularFrequencyMeasure d) (star (A k))
      (domainFourierIsometry hs (v k))), hm] with ξ hsum hξ
  rw [hsum]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun k _ => hξ k)

lemma directionFourierRow_adjoint_apply {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d))
    (u : Lp ℂ 2 (angularFrequencyMeasure d)) :
    adjoint (directionFourierRow hs A) u =
      WithLp.toLp 2 (fun k : Fin n =>
        adjoint (domainFourierIsometry hs).toContinuousLinearMap
          (boundedMultiplier (angularFrequencyMeasure d) (A k) u)) := by
  apply ext_inner_right ℂ
  intro v
  rw [adjoint_inner_left]
  simp only [directionFourierRow, sum_apply, comp_apply,
    PiLp.proj_apply, inner_sum, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [← adjoint_inner_left, boundedMultiplier_adjoint, star_star, adjoint_inner_left]

theorem directionFourierRow_self_comp_adjoint {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    (directionFourierRow hs A).comp (adjoint (directionFourierRow hs A)) =
      directionFourierCompression hs A := by
  ext u
  rw [comp_apply, directionFourierRow_adjoint_apply]
  simp [directionFourierRow, directionFourierCompression, domainFourierProjection,
    PiLp.proj_apply]

lemma directionFourierCompression_positive {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    (directionFourierCompression hs A).IsPositive := by
  rw [← directionFourierRow_self_comp_adjoint]
  exact isPositive_self_comp_adjoint _

/-- Exact identification of the kernel factor from its actual measurable
coordinate representatives. The representation hypotheses are supplied below
by `MemLp.toLp`, not by a replacement operator. -/
theorem rankOneMultiplierFactor_eq_weighted_row {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (a : Ambient d → PiLp 2 (fun _ : Fin n => ℂ)) (hac : Continuous a)
    (ha : ∀ ξ, ‖a ξ‖ ^ 2 = 1) (b q : Ambient d → ℝ)
    (hb : Measurable b) (hbound : ∀ ξ, |b ξ| ≤ 1)
    (hqm : Measurable q) (hq : ∀ ξ, 0 ≤ q ξ)
    (hqi : Integrable q (angularFrequencyMeasure d))
    (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hA : ∀ k, (A k : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => a ξ k)
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hw : (w : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ((b ξ * Real.sqrt (q ξ) : ℝ) : ℂ)) :
    rankOneMultiplierFactor Ω a hac ha b q hb hbound hqm hq hqi =
      (boundedMultiplier (angularFrequencyMeasure d) w).comp (directionFourierRow hs A) := by
  ext v
  have hf : ∀ᵐ ξ ∂angularFrequencyMeasure d, ∀ k : Fin n,
      A k ξ = a ξ k ∧ domainFourierIsometry hs (v k) ξ =
        ⟪planeWaveVector Ω ξ, v k⟫_ℂ := by
    rw [ae_all_iff]
    intro k
    exact (hA k).and (angularFourierL2_zeroExtend_coeFn hs (v k))
  filter_upwards [rankOneMultiplierFactor_coeFn Ω a hac ha b q hb hbound hqm hq hqi v,
    boundedMultiplier_coeFn (angularFrequencyMeasure d) w (directionFourierRow hs A v),
    directionFourierRow_coeFn hs A v, hw, hf] with ξ hkernel hmult hrow hwξ hξ
  change rankOneMultiplierFactor Ω a hac ha b q hb hbound hqm hq hqi v ξ =
    boundedMultiplier (angularFrequencyMeasure d) w (directionFourierRow hs A v) ξ
  rw [hkernel, hmult, hrow, hwξ]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by rw [(hξ k).1, (hξ k).2])

theorem rankOneMultiplierFactor_scalar_product {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (a : Ambient d → PiLp 2 (fun _ : Fin n => ℂ)) (hac : Continuous a)
    (ha : ∀ ξ, ‖a ξ‖ ^ 2 = 1) (b q : Ambient d → ℝ)
    (hb : Measurable b) (hbound : ∀ ξ, |b ξ| ≤ 1)
    (hqm : Measurable q) (hq : ∀ ξ, 0 ≤ q ξ)
    (hqi : Integrable q (angularFrequencyMeasure d))
    (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hA : ∀ k, (A k : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => a ξ k)
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hw : (w : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ((b ξ * Real.sqrt (q ξ) : ℝ) : ℂ)) :
    (rankOneMultiplierFactor Ω a hac ha b q hb hbound hqm hq hqi).comp
      (adjoint (rankOneMultiplierFactor Ω a hac ha b q hb hbound hqm hq hqi)) =
    (boundedMultiplier (angularFrequencyMeasure d) w).comp
      ((directionFourierCompression hs A).comp (boundedMultiplier (angularFrequencyMeasure d) w)) := by
  have hwstar : star w = w := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star w, hw] with ξ hξ hwξ
    simpa only [Pi.star_apply, hξ, hwξ, starRingEnd_apply] using
      Complex.conj_ofReal (b ξ * Real.sqrt (q ξ))
  rw [rankOneMultiplierFactor_eq_weighted_row hs a hac ha b q hb hbound hqm hq hqi A hA w hw,
    adjoint_comp, boundedMultiplier_adjoint, hwstar]
  rw [comp_assoc, ← comp_assoc (directionFourierRow hs A),
    directionFourierRow_self_comp_adjoint]

lemma directionCoordinate_memLp {d n : ℕ}
    (a : Ambient d → PiLp 2 (fun _ : Fin n => ℂ)) (hac : Continuous a)
    (ha : ∀ ξ, ‖a ξ‖ ^ 2 = 1) (k : Fin n) :
    MemLp (fun ξ => a ξ k) ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound (((PiLp.continuous_apply 2 _ k).comp hac).aestronglyMeasurable) 1
  apply Filter.Eventually.of_forall
  intro ξ
  change ‖a ξ k‖ ≤ 1
  have hnorm : ‖a ξ‖ = 1 := by nlinarith [norm_nonneg (a ξ), ha ξ]
  simpa only [hnorm] using PiLp.norm_apply_le (a ξ) k

def directionCoordinateLp {d n : ℕ}
    (a : Ambient d → PiLp 2 (fun _ : Fin n => ℂ)) (hac : Continuous a)
    (ha : ∀ ξ, ‖a ξ‖ ^ 2 = 1) (k : Fin n) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (directionCoordinate_memLp a hac ha k).toLp _

lemma weightedSqrt_memLp {d : ℕ} (b q : Ambient d → ℝ)
    (hb : Measurable b) (hbound : ∀ ξ, |b ξ| ≤ 1) (hqm : Measurable q)
    (_hq : ∀ ξ, 0 ≤ q ξ) (M : ℝ) (_hM : 0 ≤ M) (hqb : ∀ ξ, q ξ ≤ M) :
    MemLp (fun ξ => ((b ξ * Real.sqrt (q ξ) : ℝ) : ℂ)) ⊤
      (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp (hb.mul hqm.sqrt)).aestronglyMeasurable
    (Real.sqrt M)
  apply Filter.Eventually.of_forall
  intro ξ
  change ‖((b ξ * Real.sqrt (q ξ) : ℝ) : ℂ)‖ ≤ Real.sqrt M
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_right (hbound ξ) (Real.sqrt_nonneg _)).trans
    (by simpa only [one_mul] using Real.sqrt_le_sqrt (hqb ξ))

def weightedSqrtLp {d : ℕ} (b q : Ambient d → ℝ)
    (hb : Measurable b) (hbound : ∀ ξ, |b ξ| ≤ 1) (hqm : Measurable q)
    (hq : ∀ ξ, 0 ≤ q ξ) (M : ℝ) (hM : 0 ≤ M) (hqb : ∀ ξ, q ξ ≤ M) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (weightedSqrt_memLp b q hb hbound hqm hq M hM hqb).toLp _

def shiftedTrialSqrtLp {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  weightedSqrtLp (fun _ => 1) (liftedTrialSymbol E t R e r) measurable_const
    (by intro ξ; norm_num) (measurable_liftedTrialSymbol E t R e r)
    (fun ξ => (liftedTrialSymbol_pos E t R e r ξ).le)
    (profile (t + 2 * |E|) + profile t + |E|)
    (add_nonneg (add_nonneg (profile_pos _).le (profile_pos _).le) (abs_nonneg _))
    (liftedTrialSymbol_bound E t R e r)

/-- Equality for the shifted symbol and unit lift direction.
All bounded representatives are constructed from the previously proved
pointwise bounds. -/
theorem shiftedTrialScalarCompression_eq_fourier {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    shiftedTrialScalarCompression Ω E t R hR e he hscale r =
      (boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r)).comp
        ((directionFourierCompression hs
          (directionCoordinateLp (gradientLiftDirection R e)
            (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e))).comp
          (boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r))) := by
  apply rankOneMultiplierFactor_scalar_product hs
    (gradientLiftDirection R e) (continuous_gradientLiftDirection R e)
    (gradientLiftDirection_norm_sq R hR e) (fun _ => 1)
    (liftedTrialSymbol E t R e r) measurable_const (by intro ξ; norm_num)
    (measurable_liftedTrialSymbol E t R e r)
    (fun ξ => (liftedTrialSymbol_pos E t R e r ξ).le)
    (integrable_liftedTrialSymbol E t R hscale e he r)
  · intro k
    exact MemLp.coeFn_toLp _
  · unfold shiftedTrialSqrtLp weightedSqrtLp
    exact MemLp.coeFn_toLp _

/-- The proved inclusive trial comparison now refers literally to the
manuscript's Fourier-space compression, retaining all multiplicities. -/
theorem realDirichletCount_le_shiftedFourierCount {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    realDirichletCount ho hf E ≤
      compactInclusiveCount
        ((boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r)).comp
          ((directionFourierCompression ho.measurableSet
            (directionCoordinateLp (gradientLiftDirection R e)
              (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e))).comp
            (boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r))))
        (profile t) := by
  rw [← shiftedTrialScalarCompression_eq_fourier ho.measurableSet E t R hR e he hscale r]
  exact realDirichletCount_le_shiftedTrialScalarCount ho hf E t R hR e he hscale r

end HighDimPolya

end
end

/-! ## The lifted projection difference kernel

The kernel and Hilbert--Schmidt energy below belong to the scalar
operator `w (C-P) w` on the full Fourier L² space. The Hilbert-valued row
proves the identity on every L² input, without an L¹ restriction.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

def directionCompressionRow {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d)) (ξ : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  ∑ k : Fin n, A k ξ • boundedMultiplier (angularFrequencyMeasure d) (star (A k))
    (domainFourierIsometry hs (planeWaveVector Ω ξ))

lemma directionCompressionRow_aestronglyMeasurable {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    AEStronglyMeasurable (directionCompressionRow hs A) (angularFrequencyMeasure d) := by
  have hm (k : Fin n) : AEStronglyMeasurable (fun ξ => A k ξ •
      boundedMultiplier (angularFrequencyMeasure d) (star (A k))
        (domainFourierIsometry hs (planeWaveVector Ω ξ))) (angularFrequencyMeasure d) :=
    (Lp.aestronglyMeasurable (A k)).smul
      (((boundedMultiplier (angularFrequencyMeasure d) (star (A k))).continuous.comp
        ((domainFourierIsometry hs).continuous.comp (continuous_planeWaveVector Ω))).aestronglyMeasurable)
  have he : directionCompressionRow hs A = ∑ k : Fin n, fun ξ =>
      A k ξ • boundedMultiplier (angularFrequencyMeasure d) (star (A k))
        (domainFourierIsometry hs (planeWaveVector Ω ξ)) := by
    funext ξ
    simp [directionCompressionRow]
  rw [he]
  exact Finset.aestronglyMeasurable_sum Finset.univ (fun k _ => hm k)

lemma directionFourierCompression_row_coeFn {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d))
    (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    (directionFourierCompression hs A v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ⟪directionCompressionRow hs A ξ, v⟫_ℂ := by
  have hf : ∀ᵐ ξ ∂angularFrequencyMeasure d, ∀ k : Fin n,
      domainFourierIsometry hs
        (adjoint (domainFourierIsometry hs).toContinuousLinearMap
          (boundedMultiplier (angularFrequencyMeasure d) (A k) v)) ξ =
      ⟪planeWaveVector Ω ξ, adjoint (domainFourierIsometry hs).toContinuousLinearMap
        (boundedMultiplier (angularFrequencyMeasure d) (A k) v)⟫_ℂ := by
    rw [ae_all_iff]
    intro k
    exact angularFourierL2_zeroExtend_coeFn hs _
  rw [← directionFourierRow_self_comp_adjoint]
  filter_upwards [directionFourierRow_coeFn hs A (adjoint (directionFourierRow hs A) v),
    hf] with ξ hrow hξ
  change directionFourierRow hs A (adjoint (directionFourierRow hs A) v) ξ = _
  rw [hrow, directionFourierRow_adjoint_apply]
  simp only [directionCompressionRow, sum_inner, inner_smul_left]
  apply Finset.sum_congr rfl
  intro k _
  rw [hξ k, ← boundedMultiplier_adjoint, adjoint_inner_left, adjoint_inner_right]
  rfl

lemma directionCompressionRow_coeFn {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d)) (ξ : Ambient d) :
    (directionCompressionRow hs A ξ : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun η => conj ((∑ k : Fin n, conj (A k ξ) * A k η) *
        domainFourierIndicator Ω (ξ - η)) := by
  let u := domainFourierIsometry hs (planeWaveVector Ω ξ)
  have hm : ∀ᵐ η ∂angularFrequencyMeasure d, ∀ k : Fin n,
      (A k ξ • boundedMultiplier (angularFrequencyMeasure d) (star (A k)) u) η =
        A k ξ * conj (A k η) * u η := by
    rw [ae_all_iff]
    intro k
    filter_upwards [Lp.coeFn_smul (A k ξ)
      (boundedMultiplier (angularFrequencyMeasure d) (star (A k)) u),
      boundedMultiplier_coeFn (angularFrequencyMeasure d) (star (A k)) u,
      Lp.coeFn_star (A k)] with η hsm hmul hstar
    rw [hsm]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hmul, hstar]
    change A k ξ * (conj (A k η) * u η) = _
    ring
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k : Fin n =>
    A k ξ • boundedMultiplier (angularFrequencyMeasure d) (star (A k)) u),
    hm, angularFourierL2_zeroExtend_coeFn hs (planeWaveVector Ω ξ)]
      with η hsum hη hu
  change (∑ k : Fin n, A k ξ • boundedMultiplier (angularFrequencyMeasure d) (star (A k)) u) η = _
  rw [hsum]
  simp only [Finset.sum_apply]
  simp_rw [hη]
  change u η = ⟪planeWaveVector Ω η, planeWaveVector Ω ξ⟫_ℂ at hu
  rw [hu, ← inner_conj_symm, planeWaveVector_inner]
  simp only [map_mul, map_sum, Complex.conj_conj, Finset.sum_mul]

def weightedDirectionDifference {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d))
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (boundedMultiplier (angularFrequencyMeasure d) w).comp
    ((directionFourierCompression hs A - domainFourierProjection hs).comp
      (boundedMultiplier (angularFrequencyMeasure d) w))

def weightedDirectionDifferenceRow {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d))
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d)) (ξ : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  conj (w ξ) • boundedMultiplier (angularFrequencyMeasure d) (star w)
    (directionCompressionRow hs A ξ - domainFourierIsometry hs (planeWaveVector Ω ξ))

lemma weightedDirectionDifferenceRow_aestronglyMeasurable {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d))
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    AEStronglyMeasurable (weightedDirectionDifferenceRow hs A w) (angularFrequencyMeasure d) := by
  exact (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)).smul
    ((boundedMultiplier (angularFrequencyMeasure d) (star w)).continuous.comp_aestronglyMeasurable
      ((directionCompressionRow_aestronglyMeasurable hs A).sub
        ((domainFourierIsometry hs).continuous.comp (continuous_planeWaveVector Ω)).aestronglyMeasurable))

lemma weightedDirectionDifference_row_coeFn {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d))
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d)) (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    (weightedDirectionDifference hs A w v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ⟪weightedDirectionDifferenceRow hs A w ξ, v⟫_ℂ := by
  let M := boundedMultiplier (angularFrequencyMeasure d) w
  let C := directionFourierCompression hs A
  let P := domainFourierProjection hs
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) w ((C-P) (M v)),
    Lp.coeFn_sub (C (M v)) (P (M v)),
    directionFourierCompression_row_coeFn hs A (M v),
    angularFourierL2_zeroExtend_coeFn hs (adjoint (domainFourierIsometry hs).toContinuousLinearMap (M v))]
      with ξ hm hsub hC hP
  change M ((C-P) (M v)) ξ = _
  change P (M v) ξ = ⟪planeWaveVector Ω ξ,
    adjoint (domainFourierIsometry hs).toContinuousLinearMap (M v)⟫_ℂ at hP
  rw [hm]
  change w ξ * (C (M v) - P (M v)) ξ = _
  rw [hsub, Pi.sub_apply, hC, hP]
  simp only [weightedDirectionDifferenceRow, inner_smul_left, Complex.conj_conj]
  rw [← boundedMultiplier_adjoint, adjoint_inner_left, inner_sub_left, adjoint_inner_right]
  rfl

lemma weightedDirectionDifferenceRow_coeFn {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d))
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d)) (ξ : Ambient d) :
    (weightedDirectionDifferenceRow hs A w ξ : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun η => conj (w ξ * ((∑ k : Fin n, conj (A k ξ) * A k η) - 1) *
        w η * domainFourierIndicator Ω (ξ - η)) := by
  let u := directionCompressionRow hs A ξ - domainFourierIsometry hs (planeWaveVector Ω ξ)
  filter_upwards [Lp.coeFn_smul (conj (w ξ))
    (boundedMultiplier (angularFrequencyMeasure d) (star w) u),
    boundedMultiplier_coeFn (angularFrequencyMeasure d) (star w) u,
    Lp.coeFn_star w,
    Lp.coeFn_sub (directionCompressionRow hs A ξ) (domainFourierIsometry hs (planeWaveVector Ω ξ)),
    directionCompressionRow_coeFn hs A ξ,
    angularFourierL2_zeroExtend_coeFn hs (planeWaveVector Ω ξ)]
      with η hsm hmul hstar hsub hC hP
  change (conj (w ξ) • boundedMultiplier (angularFrequencyMeasure d) (star w) u) η = _
  rw [hsm]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hmul, hstar]
  change conj (w ξ) * (conj (w η) * u η) = _
  change u η = _ at hsub
  rw [hsub, Pi.sub_apply, hC]
  change domainFourierIsometry hs (planeWaveVector Ω ξ) η =
    ⟪planeWaveVector Ω η, planeWaveVector Ω ξ⟫_ℂ at hP
  rw [hP, ← inner_conj_symm, planeWaveVector_inner]
  simp only [map_mul, map_sub, map_one]
  ring

/-- Exact source difference energy for the full Fourier-space operator.
The formula also allows infinite energy; finiteness is not assumed. -/
theorem weightedDirectionDifference_energy_kernel {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (A : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d))
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d)) {ι : Type*} [Countable ι]
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (weightedDirectionDifference hs A w) basis =
      ∫⁻ ξ, ∫⁻ η, ENNReal.ofReal
        (‖w ξ * ((∑ k : Fin n, conj (A k ξ) * A k η) - 1) *
          w η * domainFourierIndicator Ω (ξ - η)‖ ^ 2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  rw [hilbertSchmidtEnergy_eq_lintegral_kernel _ _ basis _
    (weightedDirectionDifferenceRow_aestronglyMeasurable hs A w)
    (weightedDirectionDifference_row_coeFn hs A w)]
  apply lintegral_congr
  intro ξ
  rw [ofReal_sq_norm_L2]
  apply lintegral_congr_ae
  filter_upwards [weightedDirectionDifferenceRow_coeFn hs A w ξ] with η hη
  rw [hη, Complex.norm_conj]

end HighDimPolya

end
end

/-! ## Exact geometry of the real unit lift direction

The kernel coefficient is the negative half squared chord distance. The
actual affine coordinate vector has a fixed nonzero first component;
polarization therefore gives a quadratic `R⁻²` bound without differentiating
the normalized map.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

lemma gradientLiftCoordinates_star {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (ξ : Ambient d) (k : Fin (K + 1)) :
    conj (gradientLiftCoordinates R e ξ k) = gradientLiftCoordinates R e ξ k := by
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [gradientLiftCoordinates_zero, map_inv₀, Complex.conj_ofReal]
  · rw [gradientLiftCoordinates_succ, Complex.conj_ofReal]

lemma gradientLiftDirection_star {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (ξ : Ambient d) (k : Fin (K + 1)) :
    conj (gradientLiftDirection R e ξ k) = gradientLiftDirection R e ξ k := by
  change conj (((Real.sqrt (gradientLiftWeight R e ξ) : ℂ)⁻¹) *
    gradientLiftCoordinates R e ξ k) = _
  rw [map_mul, map_inv₀, Complex.conj_ofReal, gradientLiftCoordinates_star]
  rfl

/-- The real unit direction has exactly the source chord-distance coefficient. -/
theorem gradientLiftDirection_kernel_coefficient {d K : ℕ} (R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (ξ η : Ambient d) :
    (∑ k : Fin (K + 1), conj (gradientLiftDirection R e ξ k) *
      gradientLiftDirection R e η k) - 1 =
      ((-‖gradientLiftDirection R e ξ - gradientLiftDirection R e η‖ ^ 2 / 2 : ℝ) : ℂ) := by
  let x := gradientLiftDirection R e ξ
  let y := gradientLiftDirection R e η
  have hsymm : ⟪y, x⟫_ℂ = ⟪x, y⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply']
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [x, y]
    rw [gradientLiftDirection_star, gradientLiftDirection_star]
    ring
  have hselfx : ⟪x, x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    dsimp only [x]
    rw [← RCLike.ofReal_pow, gradientLiftDirection_norm_sq R hR e ξ]
    norm_num
  have hselfy : ⟪y, y⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    dsimp only [y]
    rw [← RCLike.ofReal_pow, gradientLiftDirection_norm_sq R hR e η]
    norm_num
  have hdiff := inner_sub_sub_self (𝕜 := ℂ) x y
  rw [inner_self_eq_norm_sq_to_K, hselfx, hselfy, hsymm] at hdiff
  have he : (∑ k : Fin (K + 1), conj (gradientLiftDirection R e ξ k) *
      gradientLiftDirection R e η k) = ⟪x, y⟫_ℂ := by
    simp only [x, y, PiLp.inner_apply, RCLike.inner_apply']
  rw [he, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow]
  change ⟪x, y⟫_ℂ - 1 = -(‖x-y‖ : ℂ) ^ 2 / (2:ℂ)
  linear_combination (1 / 2 : ℂ) * hdiff

lemma gradientLiftCoordinates_eq_sqrt_smul_direction {d K : ℕ} (R : ℝ)
    (e : Fin K → Fin d) (ξ : Ambient d) :
    gradientLiftCoordinates R e ξ =
      (Real.sqrt (gradientLiftWeight R e ξ) : ℂ) • gradientLiftDirection R e ξ := by
  rw [gradientLiftDirection, smul_smul, mul_inv_cancel₀, one_smul]
  exact_mod_cast (Real.sqrt_pos.mpr (gradientLiftWeight_pos R e ξ)).ne'

lemma unit_scaled_distance_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x y : H) (hx : ‖x‖ ^ 2 = 1) (hy : ‖y‖ ^ 2 = 1)
    (b c : ℝ) (hbc : (1 : ℝ) / 2 ≤ b * c) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖(b : ℂ) • x - (c : ℂ) • y‖ ^ 2 := by
  have hs := norm_sub_sq (𝕜 := ℂ) x y
  rw [hx, hy] at hs
  have ht := norm_sub_sq (𝕜 := ℂ) ((b : ℂ) • x) ((c : ℂ) • y)
  simp only [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    hx, hy, mul_one, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at ht
  change ‖(b : ℂ) • x - (c : ℂ) • y‖ ^ 2 =
    b ^ 2 - 2 * ((c : ℂ) * ((b : ℂ) * ⟪x,y⟫_ℂ)).re + c ^ 2 at ht
  change ‖x-y‖ ^ 2 = 1 - 2 * (⟪x,y⟫_ℂ).re + 1 at hs
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at ht
  nlinarith [sq_nonneg (b-c), sq_nonneg ‖x-y‖,
    mul_nonneg (sub_nonneg.mpr hbc) (sq_nonneg ‖x-y‖)]

lemma gradientLiftCoordinates_sub_norm_sq {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (ξ η : Ambient d) :
    ‖gradientLiftCoordinates R e ξ - gradientLiftCoordinates R e η‖ ^ 2 =
      (∑ j : Fin K, ⟪ξ-η, coordinate (e j)⟫_ℝ ^ 2) / (2 * R ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp only [PiLp.sub_apply, gradientLiftCoordinates_zero, sub_self, norm_zero,
    gradientLiftCoordinates_succ, ← Complex.ofReal_sub,
    ← sub_div, ← inner_sub_left, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [← Finset.sum_div]
  norm_num

/-- The kernel perturbation has the exact dimension-free quadratic bound.
At the manuscript scale `R²=K/2` this is of order `|ξ-η|²/K`. -/
theorem gradientLiftDirection_sub_norm_sq_le {d K : ℕ} (R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (he : Function.Injective e) (ξ η : Ambient d) :
    ‖gradientLiftDirection R e ξ - gradientLiftDirection R e η‖ ^ 2 ≤
      ‖ξ - η‖ ^ 2 / R ^ 2 := by
  have hroot (ζ : Ambient d) : (1:ℝ) / Real.sqrt 2 ≤ Real.sqrt (gradientLiftWeight R e ζ) := by
    have h := Real.sqrt_le_sqrt (gradientLiftWeight_half_le R e ζ)
    have heq : Real.sqrt ((1:ℝ)/2) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]
    rwa [heq] at h
  have hbc : (1:ℝ) / 2 ≤ Real.sqrt (gradientLiftWeight R e ξ) *
      Real.sqrt (gradientLiftWeight R e η) := by
    have h := mul_le_mul (hroot ξ) (hroot η)
      (by positivity : (0:ℝ) ≤ 1 / Real.sqrt 2) (Real.sqrt_nonneg _)
    have heq : (1:ℝ) / Real.sqrt 2 * (1 / Real.sqrt 2) = 1 / 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      rw [← mul_div_mul_comm, hsq]
      norm_num
    rwa [heq] at h
  have h := unit_scaled_distance_sq (gradientLiftDirection R e ξ)
    (gradientLiftDirection R e η) (gradientLiftDirection_norm_sq R hR e ξ)
    (gradientLiftDirection_norm_sq R hR e η)
    (Real.sqrt (gradientLiftWeight R e ξ)) (Real.sqrt (gradientLiftWeight R e η)) hbc
  rw [← gradientLiftCoordinates_eq_sqrt_smul_direction,
    ← gradientLiftCoordinates_eq_sqrt_smul_direction,
    gradientLiftCoordinates_sub_norm_sq] at h
  refine h.trans ?_
  have hsel := coordinateSelection_sq_le e he (ξ-η)
  have hR2 : 0 < R ^ 2 := sq_pos_of_ne_zero hR
  have hden : 0 < 2 * R ^ 2 := by positivity
  have hs := (div_le_div_of_nonneg_right hsel hR2.le)
  convert hs using 1; field_simp

def shiftedTrialDifference {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (r : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  weightedDirectionDifference hs
    (directionCoordinateLp (gradientLiftDirection R e)
      (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e))
    (shiftedTrialSqrtLp E t R e r)

/-- The source perturbation is the difference of the lifted compression
and the scalar projection compression with the same square-root weight. -/
theorem shiftedTrialDifference_eq {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    shiftedTrialDifference hs E t R hR e r =
      shiftedTrialScalarCompression Ω E t R hR e he hscale r -
        (boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r)).comp
          ((domainFourierProjection hs).comp
            (boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r))) := by
  rw [shiftedTrialScalarCompression_eq_fourier hs E t R hR e he hscale r]
  simp only [shiftedTrialDifference, weightedDirectionDifference, sub_comp, comp_sub]

lemma shiftedTrialSqrtLp_coeFn {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    (shiftedTrialSqrtLp E t R e r : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (Real.sqrt (liftedTrialSymbol E t R e r ξ) : ℂ) := by
  unfold shiftedTrialSqrtLp weightedSqrtLp
  simpa only [one_mul] using MemLp.coeFn_toLp _

/-- Perturbation energy with the positive symbol and unit
direction; neither kernel nor Hilbert--Schmidt estimate is a hypothesis. -/
theorem shiftedTrialDifference_energy {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (r : Ambient d)
    {ι : Type*} [Countable ι] (basis : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (shiftedTrialDifference hs E t R hR e r) basis =
      ∫⁻ ξ, ∫⁻ η, ENNReal.ofReal
        (liftedTrialSymbol E t R e r ξ * liftedTrialSymbol E t R e r η *
          ‖gradientLiftDirection R e ξ - gradientLiftDirection R e η‖ ^ 4 / 4 *
          ‖domainFourierIndicator Ω (ξ - η)‖ ^ 2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  let A := directionCoordinateLp (gradientLiftDirection R e)
    (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e)
  let w := shiftedTrialSqrtLp E t R e r
  have ha : ∀ᵐ ξ ∂angularFrequencyMeasure d, ∀ k : Fin (K+1),
      A k ξ = gradientLiftDirection R e ξ k := by
    rw [ae_all_iff]
    intro k
    exact MemLp.coeFn_toLp _
  change hilbertSchmidtEnergy (weightedDirectionDifference hs A w) basis = _
  rw [weightedDirectionDifference_energy_kernel]
  apply lintegral_congr_ae
  filter_upwards [ha, shiftedTrialSqrtLp_coeFn E t R e r] with ξ haξ hwξ
  apply lintegral_congr_ae
  filter_upwards [ha, shiftedTrialSqrtLp_coeFn E t R e r] with η haη hwη
  rw [hwξ, hwη]
  simp_rw [haξ, haη]
  rw [gradientLiftDirection_kernel_coefficient R hR e ξ η]
  congr 1
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (liftedTrialSymbol_pos E t R e r ξ).le,
    Real.sq_sqrt (liftedTrialSymbol_pos E t R e r η).le, div_pow]
  ring

/-- Fourth translation moment bound for the perturbation.
At `R² = K/2` the prefactor reduces to `K⁻²`. -/
theorem shiftedTrialDifference_energy_le_fourth_moment {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (r : Ambient d) {ι : Type*} [Countable ι]
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (shiftedTrialDifference hs E t R hR e r) basis ≤
      ∫⁻ ξ, ∫⁻ η, ENNReal.ofReal
        (liftedTrialSymbol E t R e r ξ * liftedTrialSymbol E t R e r η *
          ‖ξ-η‖ ^ 4 / (4 * R ^ 4) * ‖domainFourierIndicator Ω (ξ - η)‖ ^ 2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  rw [shiftedTrialDifference_energy]
  apply lintegral_mono
  intro ξ
  apply lintegral_mono
  intro η
  apply ENNReal.ofReal_le_ofReal
  have h := pow_le_pow_left₀ (sq_nonneg ‖gradientLiftDirection R e ξ -
    gradientLiftDirection R e η‖) (gradientLiftDirection_sub_norm_sq_le R hR e he ξ η) 2
  have hpow : ‖gradientLiftDirection R e ξ - gradientLiftDirection R e η‖ ^ 4 ≤
      ‖ξ-η‖ ^ 4 / R ^ 4 := by
    convert h using 1 <;> ring
  have hq : 0 ≤ liftedTrialSymbol E t R e r ξ * liftedTrialSymbol E t R e r η :=
    mul_nonneg (liftedTrialSymbol_pos E t R e r ξ).le (liftedTrialSymbol_pos E t R e r η).le
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hq) (sq_nonneg ‖domainFourierIndicator Ω (ξ-η)‖)
  have hdiv := div_le_div_of_nonneg_right hmul (by norm_num : (0:ℝ) ≤ 4)
  convert hdiv using 1 <;> ring

end HighDimPolya

end
end

/-! ## Lifted-versus-scalar CFC comparison

The scalar operator is literally sqrt(q) P sqrt(q). Its compactness is
proved from the measurable square-root Fourier kernel, and the
compact CFC Lipschitz theorem is applied to it and the lifted compression.
The last bound retains the explicit fourth translation moment; its
uniform high-dimensional bound is not supplied as a hypothesis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace NNReal ENNReal ComplexConjugate

local instance frequencyL2_realCfc (d : ℕ) :
    ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

/-- Square-integrability of the scalar factor kernel needs only
measurability of the positive symbol, as in the source. -/
lemma positiveMultiplierKernel_memLp_of_measurable {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (q : Ambient d → ℝ)
    (hqm : Measurable q) (hq : ∀ ξ, 0 ≤ q ξ)
    (hqi : Integrable q (angularFrequencyMeasure d)) :
    MemLp (positiveMultiplierKernel Ω q) 2 (angularFrequencyMeasure d) := by
  have hk : AEStronglyMeasurable (positiveMultiplierKernel Ω q) (angularFrequencyMeasure d) :=
    (Complex.continuous_ofReal.measurable.comp hqm.sqrt).aestronglyMeasurable.smul
      (continuous_planeWaveVector Ω).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hk).2
  simp_rw [positiveMultiplierKernel_sq_norm Ω q hq]
  exact hqi.const_mul _

lemma weightedFourierFactor_eq_kernel {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (q : Ambient d → ℝ)
    (hqm : Measurable q) (hq : ∀ ξ, 0 ≤ q ξ)
    (hqi : Integrable q (angularFrequencyMeasure d))
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hw : (w : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (Real.sqrt (q ξ) : ℂ)) :
    (boundedMultiplier (angularFrequencyMeasure d) w).comp
        (domainFourierIsometry hs).toContinuousLinearMap =
      l2KernelEvaluation (angularFrequencyMeasure d) (positiveMultiplierKernel Ω q)
        (positiveMultiplierKernel_memLp_of_measurable Ω q hqm hq hqi) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) w
    (domainFourierIsometry hs u), hw, angularFourierL2_zeroExtend_coeFn hs u,
    l2KernelEvaluation_coeFn (angularFrequencyMeasure d) (positiveMultiplierKernel Ω q)
      (positiveMultiplierKernel_memLp_of_measurable Ω q hqm hq hqi) u]
      with ξ hm hwξ hfour hk
  change boundedMultiplier (angularFrequencyMeasure d) w (domainFourierIsometry hs u) ξ =
    l2KernelEvaluation (angularFrequencyMeasure d) (positiveMultiplierKernel Ω q)
      (positiveMultiplierKernel_memLp_of_measurable Ω q hqm hq hqi) u ξ
  change domainFourierIsometry hs u ξ = ⟪planeWaveVector Ω ξ,u⟫_ℂ at hfour
  rw [hm, hwξ, hfour, hk, positiveMultiplierKernel, inner_smul_left, Complex.conj_ofReal]

lemma weightedFourierFactor_compact {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (q : Ambient d → ℝ)
    (hqm : Measurable q) (hq : ∀ ξ, 0 ≤ q ξ)
    (hqi : Integrable q (angularFrequencyMeasure d))
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hw : (w : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (Real.sqrt (q ξ) : ℂ)) :
    IsCompactOperator ((boundedMultiplier (angularFrequencyMeasure d) w).comp
      (domainFourierIsometry hs).toContinuousLinearMap) := by
  rw [weightedFourierFactor_eq_kernel hs q hqm hq hqi w hw]
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι, basis, _⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable ι := hilbertBasis_countable_of_separable basis
  exact isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ basis
    (l2KernelEvaluation_hilbertSchmidtEnergy_lt_top _ _ _ basis)

def shiftedTrialProjectionFactor {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    ComplexDomainL2 Ω →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r)).comp
    (domainFourierIsometry hs).toContinuousLinearMap

/-- The exact scalar operator A in the manuscript's A+D comparison. -/
def shiftedTrialProjectionCompression {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r)).comp
    ((domainFourierProjection hs).comp
      (boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r)))

lemma shiftedTrialSqrtLp_star {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    star (shiftedTrialSqrtLp E t R e r) = shiftedTrialSqrtLp E t R e r := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (shiftedTrialSqrtLp E t R e r),
    shiftedTrialSqrtLp_coeFn E t R e r] with ξ hstar hw
  simp only [hstar, Pi.star_apply, hw]
  exact Complex.conj_ofReal _

lemma shiftedTrialProjectionCompression_eq_product {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    shiftedTrialProjectionCompression hs E t R e r =
      (shiftedTrialProjectionFactor hs E t R e r).comp
        (adjoint (shiftedTrialProjectionFactor hs E t R e r)) := by
  rw [shiftedTrialProjectionFactor, adjoint_comp, boundedMultiplier_adjoint,
    shiftedTrialSqrtLp_star]
  simp only [shiftedTrialProjectionCompression, domainFourierProjection, comp_assoc]

lemma shiftedTrialProjectionFactor_compact {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    IsCompactOperator (shiftedTrialProjectionFactor hs E t R e r) :=
  weightedFourierFactor_compact hs (liftedTrialSymbol E t R e r)
    (measurable_liftedTrialSymbol E t R e r) (fun ξ => (liftedTrialSymbol_pos E t R e r ξ).le)
    (integrable_liftedTrialSymbol E t R hscale e he r) _
    (shiftedTrialSqrtLp_coeFn E t R e r)

lemma shiftedTrialProjectionCompression_compact {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d) :
    IsCompactOperator (shiftedTrialProjectionCompression hs E t R e r) := by
  rw [shiftedTrialProjectionCompression_eq_product]
  exact (shiftedTrialProjectionFactor_compact hs E t R e he hscale r).comp_clm _

lemma shiftedTrialProjectionCompression_positive {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    (shiftedTrialProjectionCompression hs E t R e r).IsPositive := by
  rw [shiftedTrialProjectionCompression_eq_product]
  exact isPositive_self_comp_adjoint _

/-- The mixed-basis Lipschitz theorem is used by the lifted
and scalar operators. No bound for their difference is assumed. -/
theorem shiftedTrial_cfc_difference_energy_le {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {ι : Type*} (basis : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy
      (cfc (p := IsSelfAdjoint) f (shiftedTrialScalarCompression Ω E t R hR e he hscale r) -
        cfc (p := IsSelfAdjoint) f (shiftedTrialProjectionCompression hs E t R e r)) basis ≤
      ENNReal.ofReal ((L : ℝ)^2) *
        hilbertSchmidtEnergy (shiftedTrialDifference hs E t R hR e r) basis := by
  rw [shiftedTrialDifference_eq hs E t R hR e he hscale r]
  exact compact_cfc_hilbertSchmidtEnergy_le _ _
    (shiftedTrialScalarCompression_compact Ω E t R hR e he hscale r)
    (shiftedTrialScalarCompression_positive Ω E t R hR e he hscale r).isSelfAdjoint
    (shiftedTrialProjectionCompression_compact hs E t R e he hscale r)
    (shiftedTrialProjectionCompression_positive hs E t R e r).isSelfAdjoint hf basis

/-- The functional calculus difference is bounded by the fourth
translation moment of q with the angular Fourier normalization. -/
theorem shiftedTrial_cfc_difference_energy_le_fourth_moment {d K : ℕ}
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {ι : Type*} [Countable ι] (basis : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy
      (cfc (p := IsSelfAdjoint) f (shiftedTrialScalarCompression Ω E t R hR e he hscale r) -
        cfc (p := IsSelfAdjoint) f (shiftedTrialProjectionCompression hs E t R e r)) basis ≤
      ENNReal.ofReal ((L : ℝ)^2) *
        (∫⁻ ξ, ∫⁻ η, ENNReal.ofReal
          (liftedTrialSymbol E t R e r ξ * liftedTrialSymbol E t R e r η *
            ‖ξ-η‖ ^ 4 / (4 * R ^ 4) * ‖domainFourierIndicator Ω (ξ-η)‖ ^ 2)
          ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d) :=
  (shiftedTrial_cfc_difference_energy_le hs E t R hR e he hscale r hf basis).trans
    (mul_le_mul_right (shiftedTrialDifference_energy_le_fourth_moment hs E t R hR e he r basis) _)

end HighDimPolya

end
end
