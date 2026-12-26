/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Trial
public import HighDimPolya.Operators.CompactSpectrum
import Mathlib.Tactic

/-! # Radial test primitives and trace remainders -/

/-! ## Exact test-function positive-part representation

The integral is valid at x=0 as well as at positive x. The derivative data are
ordinary scalar typing data for the integration-by-parts identity.
-/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma test_positivePart_layer {h h' : ℝ → ℝ} (_hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ y, HasDerivAt h (h' y) y) (h0 : h 0=0) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in Ioi (0:ℝ), max (x-y) 0*h' y) = ∫ y in (0:ℝ)..x, h y := by
  have he : (∫ y in Ioi (0:ℝ), max (x-y) 0*h' y) =
      ∫ y in Ioc (0:ℝ) x, max (x-y) 0*h' y := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi Ioc_subset_Ioi_self ?_
    apply Filter.Eventually.of_forall
    intro y hy
    have hxy : x < y := by
      rcases hy with ⟨hy0, hyx⟩
      exact lt_of_not_ge (fun h => hyx ⟨hy0,h⟩)
    rw [max_eq_right (sub_nonpos.mpr hxy.le), zero_mul]
  rw [he, ← intervalIntegral.integral_of_le hx]
  have hf : (∫ y in (0:ℝ)..x, max (x-y) 0*h' y) = ∫ y in (0:ℝ)..x, (x-y)*h' y := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y hy
    rw [uIoc_of_le hx] at hy
    rw [max_eq_left (sub_nonneg.mpr hy.2)]
  rw [hf]
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0:ℝ)) (b := x)
    (u := fun y : ℝ => x-y) (u' := fun _ : ℝ => -1) (v := h) (v' := h')
    (fun y _ => by simpa only [id_eq] using (hasDerivAt_id y).const_sub x)
    (fun y _ => hd y) intervalIntegrable_const (hh'.intervalIntegrable _ _)
  rw [hi]
  simp only [sub_self, zero_mul, sub_zero, h0, mul_zero, zero_sub, neg_one_mul]
  rw [intervalIntegral.integral_neg, neg_neg]

lemma integrableOn_test_positivePart_layer {h' : ℝ → ℝ} (hh' : Continuous h')
    {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y => max (x-y) 0*h' y) (Ioi (0:ℝ)) := by
  have hf : IntegrableOn (fun y => max (x-y) 0*h' y) (Ioc (0:ℝ) x) :=
    (((continuous_const.sub continuous_id).max continuous_const).mul hh').integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hz : IntegrableOn (fun y => max (x-y) 0*h' y) (Ioi x) := by
    apply integrableOn_zero.congr_fun _ measurableSet_Ioi
    intro y hy
    change (0:ℝ) = max (x-y) 0*h' y
    rw [max_eq_right (sub_nonpos.mpr hy.le), zero_mul]
  rw [← Ioc_union_Ioi_eq_Ioi hx]
  exact integrableOn_union.mpr ⟨hf,hz⟩

lemma integrable_test_positivePart_product {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (f : X → ℝ) (hm : StronglyMeasurable f) (hn : ∀ x, 0 ≤ f x)
    (h2 : Integrable (fun x => f x^2) μ) {h' : ℝ → ℝ} (hc : Continuous h')
    {C : ℝ} (_hC : 0 ≤ C) (hb : ∀ y, ‖h' y‖ ≤ C) :
    Integrable (fun z : X × ℝ => max (f z.1-z.2) 0*h' z.2) (μ.prod (volume.restrict (Ioi 0))) := by
  refine ((integrable_positivePart_product μ f hm hn h2).const_mul C).mono' ?_ ?_
  · exact ((((hm.measurable.comp measurable_fst).sub measurable_snd).max measurable_const).mul
      (hc.measurable.comp measurable_snd)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro z
    rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
    exact (mul_le_mul_of_nonneg_left (hb z.2) (le_max_right _ _)).trans_eq (mul_comm _ _)

lemma test_positivePart_integral_swap {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (f : X → ℝ) (hm : StronglyMeasurable f) (hn : ∀ x, 0 ≤ f x)
    (h2 : Integrable (fun x => f x^2) μ) {h h' : ℝ → ℝ} (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ y, HasDerivAt h (h' y) y) (h0 : h 0=0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖h' y‖ ≤ C) :
    (∫ y in Ioi (0:ℝ), (∫ x, max (f x-y) 0 ∂μ)*h' y) =
      ∫ x, (∫ y in (0:ℝ)..f x, h y) ∂μ := by
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap (integrable_test_positivePart_product μ f hm hn h2 hh' hC hb)]
  simp_rw [test_positivePart_layer hh hh' hd h0 (hn _)]

lemma test_positivePart_integral_norm_le {h' : ℝ → ℝ} (hh' : Continuous h')
    {C : ℝ} (_hC : 0 ≤ C) (hb : ∀ y, ‖h' y‖ ≤ C) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in Ioi (0:ℝ), ‖max (x-y) 0*h' y‖) ≤ C*(x^2/2) := by
  have h1 := integral_mono (integrableOn_test_positivePart_layer hh' hx).norm
    ((integrableOn_positivePart_layer hx).const_mul C) (fun y => by
      rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
      exact (mul_le_mul_of_nonneg_left (hb y) (le_max_right _ _)).trans_eq (mul_comm _ _))
  rwa [integral_const_mul, positivePart_layer_integral hx] at h1

end HighDimPolya

end
end

/-! ## Exact test-function formula for the free and spectral traces -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma radialPositivePart_test_free {h h' : ℝ → ℝ} (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ y, HasDerivAt h (h' y) y) (h0 : h 0=0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖h' y‖ ≤ C) (d : ℕ) :
    (∫ y in Ioi (0:ℝ), (∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d)*h' y) =
      ∫ ξ, (∫ y in (0:ℝ)..radialSymbol d ξ, h y) ∂angularFrequencyMeasure d :=
  test_positivePart_integral_swap _ _ (radialSymbol_continuous d).stronglyMeasurable
    (fun ξ => (radialSymbol_pos d ξ).le) (integrable_radialSymbol_sq d) hh hh' hd h0 hC hb

lemma radialPositivePart_test_eigen {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h h' : ℝ → ℝ} (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ y, HasDerivAt h (h' y) y) (h0 : h 0=0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖h' y‖ ≤ C) :
    (∫ y in Ioi (0:ℝ), (∑' i : RadialEigenIndex hs, max (i.1.re-y) 0)*h' y) =
      ∑' i : RadialEigenIndex hs, (∫ y in (0:ℝ)..i.1.re, h y) := by
  have hi (i : RadialEigenIndex hs) : IntegrableOn (fun y => max (i.1.re-y) 0*h' y) (Ioi (0:ℝ)) :=
    integrableOn_test_positivePart_layer hh' (radialEigenbasis_nonneg hs i)
  have hn (i : RadialEigenIndex hs) : 0 ≤ (∫ y in Ioi (0:ℝ), ‖max (i.1.re-y) 0*h' y‖) :=
    integral_nonneg (fun y => norm_nonneg _)
  have hsumm : Summable (fun i : RadialEigenIndex hs => ∫ y in Ioi (0:ℝ), ‖max (i.1.re-y) 0*h' y‖) := by
    have hsum := (radialEigenbasis_square_summable hs).div_const 2 |>.mul_left C
    have he (i : RadialEigenIndex hs) : ‖i.1‖^2=i.1.re^2 := by rw [radialEigenbasis_norm_eq_real hs i]
    simp_rw [he] at hsum
    exact hsum.of_nonneg_of_le hn (fun i => test_positivePart_integral_norm_le hh' hC hb (radialEigenbasis_nonneg hs i))
  simp_rw [← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm hi hsumm]
  simp_rw [test_positivePart_layer hh hh' hd h0 (radialEigenbasis_nonneg hs _)]

lemma integrableOn_radialPositivePart_test_free {d : ℕ} {h' : ℝ → ℝ} (hh' : Continuous h')
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖h' y‖ ≤ C) :
    IntegrableOn (fun y => (∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d)*h' y)
      (Ioi (0:ℝ)) := by
  have hi := (integrable_test_positivePart_product (angularFrequencyMeasure d) (radialSymbol d)
    (radialSymbol_continuous d).stronglyMeasurable (fun ξ => (radialSymbol_pos d ξ).le)
    (integrable_radialSymbol_sq d) hh' hC hb).integral_prod_right
  simp_rw [integral_mul_const] at hi
  exact hi

lemma integrableOn_radialPositivePart_test_eigen {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h' : ℝ → ℝ} (hh' : Continuous h')
    {C : ℝ} (_hC : 0 ≤ C) (hb : ∀ y, ‖h' y‖ ≤ C) :
    IntegrableOn (fun y => (∑' i : RadialEigenIndex hs, max (i.1.re-y) 0)*h' y) (Ioi (0:ℝ)) := by
  refine ((integrableOn_radialPositivePart_eigen hs).const_mul C).mono' ?_ ?_
  · exact ((Measurable.tsum (fun i : RadialEigenIndex hs =>
      (measurable_const.sub measurable_id).max measurable_const)).mul hh'.measurable).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro y
    rw [norm_mul, Real.norm_of_nonneg (tsum_nonneg (fun _ => le_max_right _ _))]
    exact (mul_le_mul_of_nonneg_left (hb y) (tsum_nonneg (fun _ => le_max_right _ _))).trans_eq (mul_comm _ _)

lemma radialPositivePartLoss_test_layer {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h h' : ℝ → ℝ} (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ y, HasDerivAt h (h' y) y) (h0 : h 0=0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖h' y‖ ≤ C) :
    (∫ y in Ioi (0:ℝ), radialPositivePartLoss hs y*h' y) =
      realVolume Ω*(∫ ξ, (∫ y in (0:ℝ)..radialSymbol d ξ, h y) ∂angularFrequencyMeasure d)-
        ∑' i : RadialEigenIndex hs, (∫ y in (0:ℝ)..i.1.re, h y) := by
  have he : (fun y => radialPositivePartLoss hs y*h' y) = fun y =>
      realVolume Ω*((∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d)*h' y)-
        (∑' i : RadialEigenIndex hs, max (i.1.re-y) 0)*h' y := by
    funext y
    unfold radialPositivePartLoss
    ring
  rw [he, integral_sub ((integrableOn_radialPositivePart_test_free hh' hC hb).const_mul (realVolume Ω))
    (integrableOn_radialPositivePart_test_eigen hs hh' hC hb), integral_const_mul,
    radialPositivePart_test_free hh hh' hd h0 hC hb,
    radialPositivePart_test_eigen hs hh hh' hd h0 hC hb]

lemma radialDp_test_layer {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h h' : ℝ → ℝ} (hh : Continuous h) (hh' : Continuous h')
    (hd : ∀ y, HasDerivAt h (h' y) y) (h0 : h 0=0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖h' y‖ ≤ C) :
    (∫ y in Ioi (0:ℝ), radialDp hs y*h' y) =
      (realVolume Ω*(∫ ξ, (∫ y in (0:ℝ)..radialSymbol d ξ, h y) ∂angularFrequencyMeasure d)-
        ∑' i : RadialEigenIndex hs, (∫ y in (0:ℝ)..i.1.re, h y))/
          (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have he : (fun y => radialDp hs y*h' y) = fun y =>
      (radialPositivePartLoss hs y*h' y)/(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
    funext y
    unfold radialDp
    ring
  rw [he, integral_div, radialPositivePartLoss_test_layer hs hh hh' hd h0 hC hb]

end HighDimPolya

end
end

/-! ## Signed bounded-multiplier compression quadratic form -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate NNReal

lemma radial_composed_compression_diagonal {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h)
    (i : RadialEigenIndex hs) :
    Complex.re ⟪domainMultiplierCompression hs (radialComposedSymbolTop hh) (radialEigenbasis hs i),
      radialEigenbasis hs i⟫_ℂ = ∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i := by
  rw [integral_radialEigenMeasure]
  unfold domainMultiplierCompression
  rw [comp_apply, comp_apply, adjoint_inner_left, L2.inner_def]
  change RCLike.re (∫ ξ : Ambient d, ⟪boundedMultiplier (angularFrequencyMeasure d)
      (radialComposedSymbolTop hh) (domainFourierIsometry hs (radialEigenbasis hs i)) ξ,
      domainFourierIsometry hs (radialEigenbasis hs i) ξ⟫_ℂ ∂angularFrequencyMeasure d) = _
  rw [← integral_re]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) (radialComposedSymbolTop hh)
    (domainFourierIsometry hs (radialEigenbasis hs i)), radialComposedSymbolTop_coeFn hh] with ξ hM hg
  rw [hM, hg]
  change Complex.re ⟪(h (radialSymbol d ξ):ℂ)*domainFourierIsometry hs (radialEigenbasis hs i) ξ,
      domainFourierIsometry hs (radialEigenbasis hs i) ξ⟫_ℂ = _
  rw [← smul_eq_mul, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
  change Complex.re ((h (radialSymbol d ξ):ℂ)*((‖domainFourierIsometry hs (radialEigenbasis hs i) ξ‖:ℂ)^2)) = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact L2.integrable_inner (boundedMultiplier (angularFrequencyMeasure d) (radialComposedSymbolTop hh)
    (domainFourierIsometry hs (radialEigenbasis hs i))) (domainFourierIsometry hs (radialEigenbasis hs i))

lemma radial_cfc_diagonal {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h)
    (i : RadialEigenIndex hs) :
    Complex.re ⟪cfc (p := IsSelfAdjoint) h (domainMultiplierCompression hs (radialSymbolTop d))
      (radialEigenbasis hs i), radialEigenbasis hs i⟫_ℂ = h i.1.re := by
  rw [← radialSpectralFunction_eq_cfc hs hh, radialSpectralFunction_eigen, inner_smul_left,
    inner_self_eq_norm_sq_to_K, (radialEigenbasis hs).orthonormal.norm_eq_one]
  change Complex.re ((starRingEnd ℂ) (h i.1.re:ℂ)*(1:ℂ)^2) = _
  rw [one_pow, mul_one, Complex.conj_ofReal, Complex.ofReal_re]

end HighDimPolya

end
end

/-! ## Domain-uniform CWα continuous-functional-calculus HS comparison

This is the full-frequency cfc comparison for the radial
symbol at t=0, not the final Dirichlet counting theorem. -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal

lemma radial_cfc_energy_upper_uniform {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h)
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d) (radialComposedSymbolTop hh)).comp
      (domainFourierProjection hs) - (domainFourierIsometry hs).toContinuousLinearMap.comp
      ((cfc (p := IsSelfAdjoint) h (domainMultiplierCompression hs (radialSymbolTop d))).comp
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap))) c ≤
      ENNReal.ofReal (((L:ℝ)^2/2)*(5*radialTranslationConstant)*
        weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hb := radial_cfc_energy_commutator hs hh c
  have hc := radial_commutator_upper_uniform hd hs hp hf c
  have hm := mul_le_mul_right hc (ENNReal.ofReal ((L:ℝ)^2/2))
  rw [← ENNReal.ofReal_mul (show 0 ≤ (L:ℝ)^2/2 by positivity)] at hm
  have he : ((L:ℝ)^2/2)*(5*radialTranslationConstant*weylTerm Ω ((d:ℝ)/2)*
      heatDeficit Ω ((d:ℝ)/2)) = ((L:ℝ)^2/2)*(5*radialTranslationConstant)*
      weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by ring
  rw [he] at hm
  exact hb.trans hm

end HighDimPolya

end
end

/-! ## Spectral-measure Taylor trace error -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped NNReal

lemma integrable_radialEigenMeasure_taylor {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) {h h' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h') :
    Integrable (fun ξ => h (radialSymbol d ξ)-h i.1.re-(radialSymbol d ξ-i.1.re)*h' i.1.re)
      (radialEigenMeasure hs i) := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  refine ((integrable_radialSymbol_variance hs i).const_mul (L:ℝ)).mono'
    (((hc.comp (radialSymbol_continuous d)).sub continuous_const).sub
      (((radialSymbol_continuous d).sub continuous_const).mul continuous_const)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun ξ => scalar_taylor_error hd hl (radialSymbol d ξ) i.1.re)

lemma radialEigenMeasure_taylor_error {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) {h h' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h') :
    |(∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i)-h i.1.re| ≤
      (L:ℝ)*(∫ ξ, (radialSymbol d ξ-i.1.re)^2 ∂radialEigenMeasure hs i) := by
  have hr := integrable_radialEigenMeasure_taylor hs i hd hl
  have hlin : Integrable (fun ξ => (radialSymbol d ξ-i.1.re)*h' i.1.re) (radialEigenMeasure hs i) :=
    ((integrable_radialSymbol_eigenMeasure hs i).sub (integrable_const _)).mul_const _
  have hdiff : Integrable (fun ξ => h (radialSymbol d ξ)-h i.1.re) (radialEigenMeasure hs i) := by
    convert hr.add hlin using 1
    funext ξ
    change h (radialSymbol d ξ)-h i.1.re =
      (h (radialSymbol d ξ)-h i.1.re-(radialSymbol d ξ-i.1.re)*h' i.1.re)+
        (radialSymbol d ξ-i.1.re)*h' i.1.re
    ring
  have he : (∫ ξ, h (radialSymbol d ξ)-h i.1.re-(radialSymbol d ξ-i.1.re)*h' i.1.re
      ∂radialEigenMeasure hs i) = (∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i)-h i.1.re := by
    have hh : Integrable (fun ξ => h (radialSymbol d ξ)) (radialEigenMeasure hs i) := by
      convert hdiff.add (integrable_const (h i.1.re)) using 1
      funext ξ
      change h (radialSymbol d ξ) = (h (radialSymbol d ξ)-h i.1.re)+h i.1.re
      ring
    rw [integral_sub hdiff hlin, integral_sub hh (integrable_const _), integral_mul_const,
      integral_sub (integrable_radialSymbol_eigenMeasure hs i) (integrable_const _),
      radialEigenMeasure_mean, integral_const, integral_const, probReal_univ, smul_eq_mul,
      smul_eq_mul, one_mul, one_mul, sub_self, zero_mul, sub_zero]
  rw [← he, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  exact integral_mono hr.abs ((integrable_radialSymbol_variance hs i).const_mul (L:ℝ))
    (fun ξ => scalar_taylor_error hd hl (radialSymbol d ξ) i.1.re)

lemma radialEigenMeasure_taylor_errors_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h h' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h') :
    Summable (fun i : RadialEigenIndex hs =>
      |(∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i)-h i.1.re|) :=
  ((radialEigenMeasure_variance_summable hs).mul_left (L:ℝ)).of_nonneg_of_le
    (fun _ => abs_nonneg _) (fun i => radialEigenMeasure_taylor_error hs i hd hl)

lemma radialEigenMeasure_taylor_errors_sum {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h h' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h') :
    (∑' i : RadialEigenIndex hs, |(∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i)-h i.1.re|) ≤
      (L:ℝ)*radialSecondTraceLoss hs (radialEigenbasis hs) := by
  rw [← radialEigenMeasure_variance_sum hs, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun i => radialEigenMeasure_taylor_error hs i hd hl)
    (radialEigenMeasure_taylor_errors_summable hs hd hl)
    ((radialEigenMeasure_variance_summable hs).mul_left (L:ℝ))

/-- Signed Taylor spectral errors are absolutely summable; neither a trace
nor a Taylor estimate is supplied as an assumption. -/
lemma radialEigenMeasure_taylor_signed_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h h' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h') :
    Summable (fun i : RadialEigenIndex hs => (∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i)-h i.1.re) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs] using radialEigenMeasure_taylor_errors_summable hs hd hl

lemma radialEigenMeasure_taylor_signed_sum {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h h' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h') :
    |∑' (i : RadialEigenIndex hs), ((∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i)-h i.1.re)| ≤
      (L:ℝ)*radialSecondTraceLoss hs (radialEigenbasis hs) := by
  have hb := norm_tsum_le_tsum_norm (show Summable (fun i : RadialEigenIndex hs =>
    ‖(∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i)-h i.1.re‖) from by
      simpa only [Real.norm_eq_abs] using radialEigenMeasure_taylor_errors_summable hs hd hl)
  simp only [Real.norm_eq_abs] at hb
  exact hb.trans (radialEigenMeasure_taylor_errors_sum hs hd hl)

/-- The signed spectral Taylor trace error has a domain- and
dimension-uniform CWα bound at t=0. -/
lemma radialEigenMeasure_taylor_signed_sum_upper {d : ℕ} (hDim : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] {h h' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h') :
    |∑' (i : RadialEigenIndex hs), ((∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i)-h i.1.re)| ≤
      ((L:ℝ)*(5*radialTranslationConstant)/2)*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
  let : Fact ((1:ENNReal) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ, c, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable κ := hilbertBasis_countable_of_separable c
  have hc := radial_commutator_upper_uniform hDim hs hp hf c
  rw [← radialSecondTraceLoss_commutator hs (radialEigenbasis hs) c,
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] at hc
  have hr : 2*radialSecondTraceLoss hs (radialEigenbasis hs) ≤
      5*radialTranslationConstant*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
    have hdim : 0 < d := by omega
    have hdR : (0:ℝ) < d := by exact_mod_cast hdim
    have hα := (heatDeficit_bounds hdim hs hp hf (half_pos hdR)).1.le
    have hW : 0 ≤ weylTerm Ω ((d:ℝ)/2) := by
      have he : weylTerm Ω ((d:ℝ)/2) = realVolume Ω*radialWeylDensity d := by
        unfold weylTerm radialWeylDensity
        ring
      rw [he]
      exact mul_nonneg ENNReal.toReal_nonneg (radialWeylDensity_pos hdim).le
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) radialTranslationConstant_nonneg) hW) hα)).mp hc
  have hm := mul_le_mul_of_nonneg_left hr L.coe_nonneg
  have hb := radialEigenMeasure_taylor_signed_sum hs hd hl
  nlinarith only [hm, hb]

end HighDimPolya

end
end

/-! ## Cfc-minus-compression Taylor diagonal trace comparison

The trace difference is absolutely convergent in the compact operator
basis. This does not supply the trace-class norm or shifted trace lemma. -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped NNReal InnerProductSpace

lemma radial_cfc_taylor_diagonal {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h)
    (i : RadialEigenIndex hs) :
    Complex.re ⟪(cfc (p := IsSelfAdjoint) h (domainMultiplierCompression hs (radialSymbolTop d))-
      domainMultiplierCompression hs (radialComposedSymbolTop hh)) (radialEigenbasis hs i),
      radialEigenbasis hs i⟫_ℂ = h i.1.re-(∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i) := by
  rw [sub_apply, inner_sub_left, Complex.sub_re, radial_cfc_diagonal hs hh,
    radial_composed_compression_diagonal hs hh]

lemma radial_cfc_taylor_diagonal_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h h' : ℝ → ℝ} {K L : ℝ≥0} (hh : LipschitzWith K h)
    (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h') :
    Summable (fun i : RadialEigenIndex hs => Complex.re ⟪
      (cfc (p := IsSelfAdjoint) h (domainMultiplierCompression hs (radialSymbolTop d))-
      domainMultiplierCompression hs (radialComposedSymbolTop hh)) (radialEigenbasis hs i),
      radialEigenbasis hs i⟫_ℂ) := by
  have hb := (radialEigenMeasure_taylor_signed_summable hs hd hl).neg
  apply hb.congr
  intro i
  rw [radial_cfc_taylor_diagonal hs hh]
  change -((∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i)-h i.1.re) = _
  ring

lemma radial_cfc_taylor_trace_bound {d : ℕ} (hDim : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] {h h' : ℝ → ℝ} {K L : ℝ≥0} (hh : LipschitzWith K h)
    (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h') :
    |∑' (i : RadialEigenIndex hs), (Complex.re ⟪
      (cfc (p := IsSelfAdjoint) h (domainMultiplierCompression hs (radialSymbolTop d))-
      domainMultiplierCompression hs (radialComposedSymbolTop hh)) (radialEigenbasis hs i),
      radialEigenbasis hs i⟫_ℂ)| ≤
      ((L:ℝ)*(5*radialTranslationConstant)/2)*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
  simp_rw [radial_cfc_taylor_diagonal hs hh, show ∀ i : RadialEigenIndex hs,
    h i.1.re-(∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i) =
    -((∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i)-h i.1.re) from fun _ => by ring]
  rw [tsum_neg, abs_neg]
  exact radialEigenMeasure_taylor_signed_sum_upper hDim hs hp hf hd hl

end HighDimPolya

end
end

/-! ## Signed-symbol free trace and cfc spectral trace comparison -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped NNReal InnerProductSpace

lemma signedSymbol_integrals_trace {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ) (hc : Continuous a)
    (hi : Integrable a (angularFrequencyMeasure d))
    (he : ∀ i : RadialEigenIndex hs, Integrable a (radialEigenMeasure hs i)) :
    (∑' i : RadialEigenIndex hs, ∫ ξ, a ξ ∂radialEigenMeasure hs i) =
      realVolume Ω*∫ ξ, a ξ ∂angularFrequencyMeasure d := by
  have hpos := positiveSymbol_integrals_trace hs (fun ξ => max (a ξ) 0)
    (hc.max continuous_const) (fun _ => le_max_right _ _) hi.pos_part
  have hneg := positiveSymbol_integrals_trace hs (fun ξ => max (-a ξ) 0)
    (hc.neg.max continuous_const) (fun _ => le_max_right _ _) hi.neg_part
  have hspos := positiveSymbol_integrals_summable hs (fun ξ => max (a ξ) 0)
    (hc.max continuous_const) (fun _ => le_max_right _ _) hi.pos_part
  have hsneg := positiveSymbol_integrals_summable hs (fun ξ => max (-a ξ) 0)
    (hc.neg.max continuous_const) (fun _ => le_max_right _ _) hi.neg_part
  have hpoint (i : RadialEigenIndex hs) : (∫ ξ, a ξ ∂radialEigenMeasure hs i) =
      (∫ ξ, max (a ξ) 0 ∂radialEigenMeasure hs i)-(∫ ξ, max (-a ξ) 0 ∂radialEigenMeasure hs i) :=
    integral_eq_integral_pos_part_sub_integral_neg_part (he i)
  simp_rw [hpoint]
  rw [hspos.tsum_sub hsneg, hpos, hneg,
    integral_eq_integral_pos_part_sub_integral_neg_part hi]
  change realVolume Ω*(∫ ξ, max (a ξ) 0 ∂angularFrequencyMeasure d)-
    realVolume Ω*(∫ ξ, max (-a ξ) 0 ∂angularFrequencyMeasure d) =
    realVolume Ω*((∫ ξ, max (a ξ) 0 ∂angularFrequencyMeasure d)-
      (∫ ξ, max (-a ξ) 0 ∂angularFrequencyMeasure d))
  ring

lemma signedSymbol_integrals_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ) (hc : Continuous a)
    (hi : Integrable a (angularFrequencyMeasure d))
    (he : ∀ i : RadialEigenIndex hs, Integrable a (radialEigenMeasure hs i)) :
    Summable (fun i : RadialEigenIndex hs => ∫ ξ, a ξ ∂radialEigenMeasure hs i) := by
  have hspos := positiveSymbol_integrals_summable hs (fun ξ => max (a ξ) 0)
    (hc.max continuous_const) (fun _ => le_max_right _ _) hi.pos_part
  have hsneg := positiveSymbol_integrals_summable hs (fun ξ => max (-a ξ) 0)
    (hc.neg.max continuous_const) (fun _ => le_max_right _ _) hi.neg_part
  apply (hspos.sub hsneg).congr
  intro i
  exact (integral_eq_integral_pos_part_sub_integral_neg_part (he i)).symm

lemma integrable_radialEigenMeasure_composed {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h)
    (i : RadialEigenIndex hs) : Integrable (fun ξ => h (radialSymbol d ξ)) (radialEigenMeasure hs i) := by
  apply Integrable.of_bound (hh.continuous.comp (radialSymbol_continuous d)).aestronglyMeasurable
    (‖h 0‖+(K:ℝ)*profile ((d:ℝ)/2))
  apply Filter.Eventually.of_forall
  intro ξ
  apply lipschitz_value_bound hh (profile_pos _).le
  rw [Real.norm_of_nonneg (radialSymbol_pos d ξ).le]
  exact radialSymbol_le d ξ

lemma radial_cfc_spectral_trace_difference {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h h' : ℝ → ℝ} {K L : ℝ≥0} (hh : LipschitzWith K h)
    (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h')
    (hi : Integrable (fun ξ => h (radialSymbol d ξ)) (angularFrequencyMeasure d)) :
    (∑' (i : RadialEigenIndex hs), (h i.1.re-(∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i))) =
      (∑' i : RadialEigenIndex hs, h i.1.re)-
        realVolume Ω*(∫ ξ, h (radialSymbol d ξ) ∂angularFrequencyMeasure d) := by
  have hsfree := signedSymbol_integrals_summable hs (fun ξ => h (radialSymbol d ξ))
    (hh.continuous.comp (radialSymbol_continuous d)) hi (integrable_radialEigenMeasure_composed hs hh)
  have hserr := (radialEigenMeasure_taylor_signed_summable hs hd hl).neg
  have hscfc : Summable (fun i : RadialEigenIndex hs => h i.1.re) := by
    apply (hserr.add hsfree).congr
    intro i
    change -((∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i)-h i.1.re)+
      (∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i) = h i.1.re
    ring
  rw [hscfc.tsum_sub hsfree, signedSymbol_integrals_trace hs (fun ξ => h (radialSymbol d ξ))
    (hh.continuous.comp (radialSymbol_continuous d)) hi (integrable_radialEigenMeasure_composed hs hh)]

lemma integrable_radialSymbol_composed_of_zero {d : ℕ} {h : ℝ → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h) (hzero : h 0 = 0) :
    Integrable (fun ξ : Ambient d => h (radialSymbol d ξ)) (angularFrequencyMeasure d) := by
  refine ((integrable_radialSymbol d).const_mul (K:ℝ)).mono'
    (hh.continuous.comp (radialSymbol_continuous d)).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  have hb := hh.dist_le_mul (radialSymbol d ξ) 0
  rw [hzero, dist_zero_right, dist_zero_right, Real.norm_of_nonneg (radialSymbol_pos d ξ).le] at hb
  exact hb

lemma radial_spectral_trace_taylor_bound {d : ℕ} (hDim : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] {h h' : ℝ → ℝ} {K L : ℝ≥0} (hh : LipschitzWith K h)
    (hzero : h 0 = 0) (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h') :
    |(∑' i : RadialEigenIndex hs, h i.1.re)-realVolume Ω*(∫ ξ, h (radialSymbol d ξ)
      ∂angularFrequencyMeasure d)| ≤
      ((L:ℝ)*(5*radialTranslationConstant)/2)*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
  rw [← radial_cfc_spectral_trace_difference hs hh hd hl
    (integrable_radialSymbol_composed_of_zero hh hzero)]
  have hb := radialEigenMeasure_taylor_signed_sum_upper hDim hs hp hf hd hl
  have he : (fun i : RadialEigenIndex hs => h i.1.re-(∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i)) =
      fun i => -((∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i)-h i.1.re) := by
    funext i
    ring
  rw [he, tsum_neg, abs_neg]
  exact hb

end HighDimPolya

end
end

/-! ## Primitive test and CFC trace-to-D_p identity -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped NNReal InnerProductSpace

def testPrimitive (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, h y

lemma hasDerivAt_testPrimitive {h : ℝ → ℝ} (hh : Continuous h) (x : ℝ) :
    HasDerivAt (testPrimitive h) (h x) x := by
  exact intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 x)
    hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt

lemma testPrimitive_zero (h : ℝ → ℝ) : testPrimitive h 0=0 := by
  exact intervalIntegral.integral_same

lemma testPrimitive_lipschitz {h : ℝ → ℝ} (hh : Continuous h) {C : ℝ≥0}
    (hb : ∀ y, ‖h y‖ ≤ C) : LipschitzWith C (testPrimitive h) := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun x => (hasDerivAt_testPrimitive hh x).differentiableAt)
  intro x
  rw [(hasDerivAt_testPrimitive hh x).deriv]
  exact_mod_cast hb x

lemma radial_testPrimitive_cfc_trace {d : ℕ} (hdim : 0 < d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (hvol : 0 < volume Ω) (hfinite : volume Ω < ⊤) [IsFiniteMeasure (volume.restrict Ω)] {h h' : ℝ → ℝ} {C L : ℝ≥0}
    (hh : LipschitzWith L h) (hb : ∀ y, ‖h y‖ ≤ C) (hh' : Continuous h')
    (hd : ∀ y, HasDerivAt h (h' y) y) (h0 : h 0=0)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ y, ‖h' y‖ ≤ B) :
    (∑' i : RadialEigenIndex hs, Complex.re ⟪
      (cfc (p := IsSelfAdjoint) (testPrimitive h) (domainMultiplierCompression hs (radialSymbolTop d))-
        domainMultiplierCompression hs (radialComposedSymbolTop (testPrimitive_lipschitz hh.continuous hb)))
          (radialEigenbasis hs i),radialEigenbasis hs i⟫_ℂ) =
      -(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2))*(∫ y in Ioi (0:ℝ), radialDp hs y*h' y) := by
  have hp := testPrimitive_lipschitz hh.continuous hb
  simp_rw [radial_cfc_taylor_diagonal hs hp]
  rw [radial_cfc_spectral_trace_difference hs hp (hasDerivAt_testPrimitive hh.continuous) hh
    (integrable_radialSymbol_composed_of_zero hp (testPrimitive_zero h))]
  have hn : (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) ≠ 0 := by
    have hW : 0 < weylTerm Ω ((d:ℝ)/2) := by
      have heW : weylTerm Ω ((d:ℝ)/2) = realVolume Ω*radialWeylDensity d := by
        unfold weylTerm radialWeylDensity
        ring
      rw [heW]
      exact mul_pos (realVolume_pos hvol hfinite) (radialWeylDensity_pos hdim)
    have hdR : (0:ℝ) < d := by exact_mod_cast hdim
    exact (mul_pos hW (heatDeficit_bounds hdim hs hvol hfinite (half_pos hdR)).1).ne'
  rw [radialDp_test_layer hs hh.continuous hh' hd h0 hB hbound]
  change _ = -_*((realVolume Ω*(∫ ξ, testPrimitive h (radialSymbol d ξ) ∂angularFrequencyMeasure d)-
    ∑' i : RadialEigenIndex hs, testPrimitive h i.1.re)/_)
  rw [neg_mul, mul_div_cancel₀ _ hn]
  ring

end HighDimPolya

end
end

/-! ## Scalar translation under domain compression

Multiplication by exp(−i x·r) is unitary on the domain L² space.
It conjugates the compression of h(ξ) to that of h(ξ+r). This handles
translation of the scalar symbol q₁ in the lifted trace argument.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace NNReal

lemma domainModulation_add {d : ℕ} (Ω : Set (Ambient d)) (r s : Ambient d)
    (v : ComplexDomainL2 Ω) :
    domainModulation Ω r (domainModulation Ω s v) = domainModulation Ω (r+s) v := by
  apply Lp.ext
  filter_upwards [domainModulation_coeFn Ω r (domainModulation Ω s v),
    domainModulation_coeFn Ω s v, domainModulation_coeFn Ω (r+s) v]
    with x hr hs hrs
  rw [hr, hs, hrs, ← mul_assoc]
  congr 1
  simp only [planeWave, inner_neg_right, inner_add_right, Complex.ofReal_neg,
    Complex.ofReal_add, neg_mul, ← Complex.exp_add]
  congr 1
  ring

lemma domainModulation_zero {d : ℕ} (Ω : Set (Ambient d)) (v : ComplexDomainL2 Ω) :
    domainModulation Ω 0 v = v := by
  apply Lp.ext
  filter_upwards [domainModulation_coeFn Ω 0 v] with x hx
  simpa [planeWave] using hx

def domainModulationIsometry {d : ℕ} (Ω : Set (Ambient d)) (r : Ambient d) :
    ComplexDomainL2 Ω →ₗᵢ[ℂ] ComplexDomainL2 Ω :=
  { (domainModulation Ω r).toLinearMap with norm_map' := domainModulation_norm Ω r }

/-- The inverse is modulation by the negative translation. -/
def domainModulationEquiv {d : ℕ} (Ω : Set (Ambient d)) (r : Ambient d) :
    ComplexDomainL2 Ω ≃ₗᵢ[ℂ] ComplexDomainL2 Ω :=
  LinearIsometryEquiv.ofLinearIsometry (domainModulationIsometry Ω r)
    (domainModulation Ω (-r)).toLinearMap
    (by
      apply LinearMap.ext
      intro v
      change domainModulation Ω r (domainModulation Ω (-r) v) = v
      rw [domainModulation_add, add_neg_cancel, domainModulation_zero])
    (by
      apply LinearMap.ext
      intro v
      change domainModulation Ω (-r) (domainModulation Ω r v) = v
      rw [domainModulation_add, neg_add_cancel, domainModulation_zero])

@[simp] lemma domainModulationEquiv_apply {d : ℕ} (Ω : Set (Ambient d)) (r : Ambient d)
    (v : ComplexDomainL2 Ω) :
    domainModulationEquiv Ω r v = domainModulation Ω r v := rfl

@[simp] lemma domainModulationEquiv_symm_apply {d : ℕ} (Ω : Set (Ambient d))
    (r : Ambient d) (v : ComplexDomainL2 Ω) :
    (domainModulationEquiv Ω r).symm v = domainModulation Ω (-r) v := rfl

/-- Translation of the essentially bounded symbol, using the same
angular Fourier measure rather than a change of normalization. -/
def translatedSymbolTop {d : ℕ} (r : Ambient d)
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun ξ => ξ+r)
    (measurePreserving_add_right (angularFrequencyMeasure d) r) h

lemma translatedSymbolTop_coeFn {d : ℕ} (r : Ambient d)
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    (translatedSymbolTop r h : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => h (ξ+r) :=
  Lp.coeFn_compMeasurePreserving h
    (measurePreserving_add_right (angularFrequencyMeasure d) r)

lemma frequencyTranslation_boundedMultiplier {d : ℕ} (r : Ambient d)
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) (u : Lp ℂ 2 (angularFrequencyMeasure d)) :
    boundedMultiplier (angularFrequencyMeasure d) (translatedSymbolTop r h)
        (frequencyTranslation d r u) =
      frequencyTranslation d r (boundedMultiplier (angularFrequencyMeasure d) h u) := by
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d)
      (translatedSymbolTop r h) (frequencyTranslation d r u),
    translatedSymbolTop_coeFn r h, frequencyTranslation_coeFn r u,
    frequencyTranslation_coeFn r (boundedMultiplier (angularFrequencyMeasure d) h u),
    (measurePreserving_add_right (angularFrequencyMeasure d) r).quasiMeasurePreserving.ae
      (boundedMultiplier_coeFn (angularFrequencyMeasure d) h u)]
    with ξ hmul hh hu ht hshift
  rw [hmul, hh, hu, ht, hshift]

lemma translatedCompression_inner {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) (u v : ComplexDomainL2 Ω) :
    ⟪domainMultiplierCompression hs (translatedSymbolTop r h) (domainModulation Ω r u),
      domainModulation Ω r v⟫_ℂ =
      ⟪domainMultiplierCompression hs h u, v⟫_ℂ := by
  simp only [domainMultiplierCompression, comp_apply, adjoint_inner_left]
  change ⟪boundedMultiplier (angularFrequencyMeasure d) (translatedSymbolTop r h)
      (domainFourierIsometry hs (domainModulation Ω r u)),
      domainFourierIsometry hs (domainModulation Ω r v)⟫_ℂ =
    ⟪boundedMultiplier (angularFrequencyMeasure d) h (domainFourierIsometry hs u),
      domainFourierIsometry hs v⟫_ℂ
  rw [domainModulation_fourier hs, domainModulation_fourier hs,
    frequencyTranslation_boundedMultiplier]
  exact (frequencyTranslation d r).inner_map_map _ _

/-- Unitary conjugacy of the compressed operators. -/
theorem translatedCompression_eq_conjugate {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    domainMultiplierCompression hs (translatedSymbolTop r h) =
      (domainModulationEquiv Ω r).conjStarAlgEquiv (domainMultiplierCompression hs h) := by
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨u, rfl⟩ := (domainModulationEquiv Ω r).surjective u
  apply ext_inner_right ℂ
  intro v
  obtain ⟨v, rfl⟩ := (domainModulationEquiv Ω r).surjective v
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, (domainModulationEquiv Ω r).inner_map_map]
  exact translatedCompression_inner hs r h u v

/-- The shifted radial eigenvectors are the modulated actual radial modes,
with their original eigenvalues and all their multiplicities. -/
def shiftedRadialMode {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d) (i : RadialEigenIndex hs) :
    ComplexDomainL2 Ω := domainModulationEquiv Ω r (radialEigenbasis hs i)

/-- The entire actual radial Hilbert basis is transported, including its
kernel and each repeated eigenvalue; no selected family replaces it. -/
def shiftedRadialEigenbasis {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d) :
    HilbertBasis (RadialEigenIndex hs) ℂ (ComplexDomainL2 Ω) :=
  HilbertBasis.ofRepr ((domainModulationEquiv Ω r).symm.trans (radialEigenbasis hs).repr)

lemma shiftedRadialEigenbasis_apply {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    (i : RadialEigenIndex hs) : shiftedRadialEigenbasis hs r i = shiftedRadialMode hs r i := by
  classical
  change domainModulationEquiv Ω r
    ((radialEigenbasis hs).repr.symm (lp.single 2 i (1 : ℂ))) = _
  rw [(radialEigenbasis hs).repr_symm_single]
  rfl

lemma shiftedRadialMode_eigen {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    (i : RadialEigenIndex hs) :
    domainMultiplierCompression hs (translatedSymbolTop r (radialSymbolTop d))
      (shiftedRadialMode hs r i) = i.1 • shiftedRadialMode hs r i := by
  rw [translatedCompression_eq_conjugate, shiftedRadialMode,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, radialEigenbasis_eigen, map_smul]

lemma translatedRadialCompression_isSelfAdjoint {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d) :
    IsSelfAdjoint (domainMultiplierCompression hs (translatedSymbolTop r (radialSymbolTop d))) := by
  rw [translatedCompression_eq_conjugate]
  exact (radial_compression_isSelfAdjoint hs).map
    (domainModulationEquiv Ω r).conjStarAlgEquiv.toStarAlgHom

lemma shiftedRadialMode_cfc {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) (i : RadialEigenIndex hs) :
    cfc (p := IsSelfAdjoint) h
        (domainMultiplierCompression hs (translatedSymbolTop r (radialSymbolTop d)))
        (shiftedRadialMode hs r i) = (h i.1.re : ℂ) • shiftedRadialMode hs r i := by
  apply cfc_real_selfAdjoint_eigen _
    (translatedRadialCompression_isSelfAdjoint hs r) (shiftedRadialMode_eigen hs r i) ?_
    hh.continuous
  intro hz
  have hn : ‖shiftedRadialMode hs r i‖ = 1 := by
    rw [shiftedRadialMode, (domainModulationEquiv Ω r).norm_map]
    exact (radialEigenbasis hs).orthonormal.norm_eq_one i
  rw [hz, norm_zero] at hn
  norm_num at hn

lemma shiftedRadialMode_cfc_diagonal {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) (i : RadialEigenIndex hs) :
    Complex.re ⟪cfc (p := IsSelfAdjoint) h
        (domainMultiplierCompression hs (translatedSymbolTop r (radialSymbolTop d)))
        (shiftedRadialMode hs r i), shiftedRadialMode hs r i⟫_ℂ = h i.1.re := by
  rw [shiftedRadialMode_cfc hs r hh, inner_smul_left, shiftedRadialMode,
    (domainModulationEquiv Ω r).inner_map_map, inner_self_eq_norm_sq_to_K,
    (radialEigenbasis hs).orthonormal.norm_eq_one]
  change Complex.re ((starRingEnd ℂ) (h i.1.re : ℂ) * (1 : ℂ)^2) = _
  rw [one_pow, mul_one, Complex.conj_ofReal, Complex.ofReal_re]

lemma shiftedRadialMode_compression_diagonal {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) (i : RadialEigenIndex hs) :
    Complex.re ⟪domainMultiplierCompression hs (translatedSymbolTop r (radialComposedSymbolTop hh))
      (shiftedRadialMode hs r i), shiftedRadialMode hs r i⟫_ℂ =
      ∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i := by
  rw [shiftedRadialMode, domainModulationEquiv_apply, translatedCompression_inner,
    radial_composed_compression_diagonal hs hh]

/-- CFC itself is transported on the whole domain space. -/
theorem translatedRadialCompression_cfc {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    cfc (p := IsSelfAdjoint) h
      (domainMultiplierCompression hs (translatedSymbolTop r (radialSymbolTop d))) =
    (domainModulationEquiv Ω r).conjStarAlgEquiv
      (cfc (p := IsSelfAdjoint) h (domainMultiplierCompression hs (radialSymbolTop d))) := by
  rw [translatedCompression_eq_conjugate]
  exact (StarAlgHom.map_cfc (R := ℝ) (p := IsSelfAdjoint) (q := IsSelfAdjoint)
    (domainModulationEquiv Ω r).conjStarAlgEquiv.toStarAlgHom h
    (domainMultiplierCompression hs (radialSymbolTop d)) hh.continuous.continuousOn
    (by fun_prop) (radial_compression_isSelfAdjoint hs)
    ((radial_compression_isSelfAdjoint hs).map
      (domainModulationEquiv Ω r).conjStarAlgEquiv.toStarAlgHom)).symm

lemma shiftedRadialMode_cfc_taylor_diagonal {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) (i : RadialEigenIndex hs) :
    Complex.re ⟪(cfc (p := IsSelfAdjoint) h
        (domainMultiplierCompression hs (translatedSymbolTop r (radialSymbolTop d))) -
        domainMultiplierCompression hs (translatedSymbolTop r (radialComposedSymbolTop hh)))
        (shiftedRadialEigenbasis hs r i), shiftedRadialEigenbasis hs r i⟫_ℂ =
      h i.1.re - ∫ ξ, h (radialSymbol d ξ) ∂radialEigenMeasure hs i := by
  rw [shiftedRadialEigenbasis_apply, sub_apply, inner_sub_left, Complex.sub_re,
    shiftedRadialMode_cfc_diagonal hs r hh, shiftedRadialMode_compression_diagonal hs r hh]

lemma shiftedRadialMode_cfc_taylor_summable {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    {h h' : ℝ → ℝ} {K L : ℝ≥0} (hh : LipschitzWith K h)
    (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h') :
    Summable (fun i : RadialEigenIndex hs => Complex.re ⟪(cfc (p := IsSelfAdjoint) h
        (domainMultiplierCompression hs (translatedSymbolTop r (radialSymbolTop d))) -
        domainMultiplierCompression hs (translatedSymbolTop r (radialComposedSymbolTop hh)))
        (shiftedRadialEigenbasis hs r i), shiftedRadialEigenbasis hs r i⟫_ℂ) := by
  have hsum := radial_cfc_taylor_diagonal_summable hs hh hd hl
  simp_rw [radial_cfc_taylor_diagonal hs hh] at hsum
  simpa only [shiftedRadialMode_cfc_taylor_diagonal hs r hh] using hsum

/-- The exact primitive trace-to-D_p identity for the translated scalar
operator, consuming the proved unshifted identity. The D_p is the genuine
radial spectral loss on this same domain, not a Dirichlet spectrum. -/
theorem shifted_radial_testPrimitive_cfc_trace {d : ℕ} (hdim : 0 < d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hvol : 0 < volume Ω)
    (hfinite : volume Ω < ⊤) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    {h h' : ℝ → ℝ} {C L : ℝ≥0} (hh : LipschitzWith L h) (hb : ∀ y, ‖h y‖ ≤ C)
    (hh' : Continuous h') (hd : ∀ y, HasDerivAt h (h' y) y) (h0 : h 0 = 0)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ y, ‖h' y‖ ≤ B) :
    (∑' i : RadialEigenIndex hs, Complex.re ⟪
      (cfc (p := IsSelfAdjoint) (testPrimitive h)
          (domainMultiplierCompression hs (translatedSymbolTop r (radialSymbolTop d))) -
        domainMultiplierCompression hs (translatedSymbolTop r
          (radialComposedSymbolTop (testPrimitive_lipschitz hh.continuous hb))))
        (shiftedRadialEigenbasis hs r i), shiftedRadialEigenbasis hs r i⟫_ℂ) =
      -(weylTerm Ω ((d : ℝ)/2) * heatDeficit Ω ((d : ℝ)/2)) *
        (∫ y in Set.Ioi (0 : ℝ), radialDp hs y * h' y) := by
  have he := radial_testPrimitive_cfc_trace hdim hs hvol hfinite hh hb hh' hd h0 hB hbound
  simp_rw [radial_cfc_taylor_diagonal hs (testPrimitive_lipschitz hh.continuous hb)] at he
  simpa only [shiftedRadialMode_cfc_taylor_diagonal hs r
    (testPrimitive_lipschitz hh.continuous hb)] using he

lemma shiftedRadial_cfc_diagonal_summable {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) (h0 : h 0 = 0) :
    Summable (fun i : RadialEigenIndex hs => Complex.re ⟪cfc (p := IsSelfAdjoint) h
        (domainMultiplierCompression hs (translatedSymbolTop r (radialSymbolTop d)))
        (shiftedRadialEigenbasis hs r i), shiftedRadialEigenbasis hs r i⟫_ℂ) := by
  simp_rw [shiftedRadialEigenbasis_apply, shiftedRadialMode_cfc_diagonal hs r hh]
  apply ((radialEigenbasis_summable hs).mul_left (L : ℝ)).of_norm_bounded
  intro i
  have he := hh.dist_le_mul i.1.re 0
  simpa only [h0, dist_zero_right, Real.norm_of_nonneg (radialEigenbasis_nonneg hs i)] using he

/-- The same identity in the manuscript's spectral-trace-minus-free-integral
form. Both the eigenvalue series and the free integral are convergent:
the former by the previous lemma and the latter by Lipschitz vanishing at
zero and the integrability of the radial symbol. -/
theorem shifted_radial_testPrimitive_spectral_trace {d : ℕ} (hdim : 0 < d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hvol : 0 < volume Ω)
    (hfinite : volume Ω < ⊤) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    {h h' : ℝ → ℝ} {C L : ℝ≥0} (hh : LipschitzWith L h) (hb : ∀ y, ‖h y‖ ≤ C)
    (hh' : Continuous h') (hd : ∀ y, HasDerivAt h (h' y) y) (h0 : h 0 = 0)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ y, ‖h' y‖ ≤ B) :
    (∑' i : RadialEigenIndex hs, Complex.re ⟪cfc (p := IsSelfAdjoint) (testPrimitive h)
        (domainMultiplierCompression hs (translatedSymbolTop r (radialSymbolTop d)))
        (shiftedRadialEigenbasis hs r i), shiftedRadialEigenbasis hs r i⟫_ℂ) -
      realVolume Ω * (∫ ξ, testPrimitive h (radialSymbol d (ξ+r)) ∂angularFrequencyMeasure d) =
      -(weylTerm Ω ((d : ℝ)/2) * heatDeficit Ω ((d : ℝ)/2)) *
        (∫ y in Set.Ioi (0 : ℝ), radialDp hs y * h' y) := by
  let hp := testPrimitive_lipschitz hh.continuous hb
  have he := shifted_radial_testPrimitive_cfc_trace hdim hs hvol hfinite r
    hh hb hh' hd h0 hB hbound
  simp_rw [shiftedRadialMode_cfc_taylor_diagonal hs r hp] at he
  simp_rw [shiftedRadialEigenbasis_apply, shiftedRadialMode_cfc_diagonal hs r hp]
  rw [integral_add_right_eq_self (fun ξ => testPrimitive h (radialSymbol d ξ)) r,
    ← radial_cfc_spectral_trace_difference hs hp
      (hasDerivAt_testPrimitive hh.continuous) hh
      (integrable_radialSymbol_composed_of_zero hp (testPrimitive_zero h))]
  exact he

lemma shiftedRadial_cfc_taylor_trace_bound {d : ℕ} (hDim : 4 ≤ d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    {h h' : ℝ → ℝ} {K L : ℝ≥0} (hh : LipschitzWith K h)
    (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h') :
    |∑' i : RadialEigenIndex hs, Complex.re ⟪(cfc (p := IsSelfAdjoint) h
        (domainMultiplierCompression hs (translatedSymbolTop r (radialSymbolTop d))) -
        domainMultiplierCompression hs (translatedSymbolTop r (radialComposedSymbolTop hh)))
        (shiftedRadialEigenbasis hs r i), shiftedRadialEigenbasis hs r i⟫_ℂ| ≤
      ((L : ℝ) * (5 * radialTranslationConstant)/2) *
        weylTerm Ω ((d : ℝ)/2) * heatDeficit Ω ((d : ℝ)/2) := by
  have he := radial_cfc_taylor_trace_bound hDim hs hp hf hh hd hl
  simp_rw [radial_cfc_taylor_diagonal hs hh] at he
  simpa only [shiftedRadialMode_cfc_taylor_diagonal hs r hh] using he

end HighDimPolya

end
end
