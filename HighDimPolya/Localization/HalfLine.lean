/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Localization.Position
public import HighDimPolya.Localization.Split
import Mathlib.Tactic

/-! # Half-line trace and Fourier synthesis -/

/-! ## Trace norm of the weighted half-line exponential commutator

This identifies the Plancherel projection commutator with the
previous explicit nuclear factor. The endpoint is arbitrary and the
weights are actual L∞∩L² classes.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option backward.isDefEq.respectTransparency false

lemma angularInverseIntegral_boundedWeight {d : ℕ}
    (F : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (f u : Lp ℂ 2 (angularFrequencyMeasure d))
    (hF : (F : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] f) (x : Ambient d) :
    angularInverseIntegral (boundedMultiplier (angularFrequencyMeasure d) F u :
      Ambient d → ℂ) x=∫ ξ,f ξ*planeWave ξ x*u ξ ∂angularFrequencyMeasure d := by
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) F u,hF]
    with ξ hξ hf
  rw [hξ,hf]
  ring

def weightedHalfLineExponentialCommutator
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure 1)) (a τ : ℝ) :
    Lp ℂ 2 (angularFrequencyMeasure 1) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure 1) :=
  (adjoint (boundedMultiplier (angularFrequencyMeasure 1) G)).comp
    ((halfLineExponentialCommutator a τ).comp (boundedMultiplier (angularFrequencyMeasure 1) F))

/-- Equality on every actual L² test, not just equality of off-diagonal kernels. -/
theorem weightedHalfLineExponentialCommutator_eq_factor
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f) (a τ : ℝ) :
    weightedHalfLineExponentialCommutator G F a τ=exponentialHalfLineFactor g f a τ := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [weightedHalfLineExponentialCommutator,comp_apply,comp_apply,adjoint_inner_right,
    halfLineExponentialCommutator_inner_interval a τ _ _
      (boundedMultiplier_weight_integrable F f u hF)
      (boundedMultiplier_weight_integrable G g v hG)]
  simp_rw [angularInverseIntegral_boundedWeight G g v hG,
    angularInverseIntegral_boundedWeight F f u hF]
  rw [exponentialHalfLineFactor_inner,halfLineParameter_integral]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext z
  ring

theorem weightedHalfLineExponentialCommutator_traceNorm_le
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f) (a τ : ℝ) :
    extendedTraceNorm (weightedHalfLineExponentialCommutator G F a τ)≤
      ENNReal.ofReal (|τ| * ‖g‖*‖f‖) := by
  rw [weightedHalfLineExponentialCommutator_eq_factor G F g f hG hF]
  exact exponentialHalfLineFactor_traceNorm_le g f a τ

theorem weightedHalfLineExponentialCommutator_isTraceClass
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f) (a τ : ℝ) :
    IsTraceClass (weightedHalfLineExponentialCommutator G F a τ) :=
  (weightedHalfLineExponentialCommutator_traceNorm_le G F g f hG hF a τ).trans_lt
    ENNReal.ofReal_lt_top

end HighDimPolya

end
end

/-! ## Integrable Fourier synthesis and its multiplier

The parameter is the angular exponential parameter itself, with
ordinary Lebesgue measure. Its coefficient incorporates any Fourier
normalization. All identities are on the Hilbert space.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def lineFourierSynthesis (ρ : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ τ,ρ τ*Complex.exp ((τ*s:ℝ)*Complex.I)

lemma lineFourierSynthesis_continuous {ρ : ℝ → ℂ} (hρ : Integrable ρ) :
    Continuous (lineFourierSynthesis ρ) := by
  apply continuous_of_dominated (bound := fun τ => ‖ρ τ‖)
  · intro s
    exact (hρ.mul_bdd (show Continuous (fun τ : ℝ =>
      Complex.exp ((τ*s:ℝ)*Complex.I)) from by fun_prop).aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun τ =>
        (Complex.norm_exp_ofReal_mul_I (τ*s)).le)).aestronglyMeasurable
  · intro s
    exact Filter.Eventually.of_forall fun τ => by
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  · exact hρ.norm
  · exact Filter.Eventually.of_forall fun τ => by fun_prop

lemma lineFourierSynthesis_norm_le (ρ : ℝ → ℂ) (s : ℝ) :
    ‖lineFourierSynthesis ρ s‖≤∫ τ,‖ρ τ‖ := by
  apply (norm_integral_le_integral_norm _).trans_eq
  congr 1
  funext τ
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

def lineFourierSynthesisClass (ρ : ℝ → ℂ) (hρ : Integrable ρ) :
    Lp ℂ ⊤ (angularFrequencyMeasure 1) :=
  (memLp_top_of_bound
    ((lineFourierSynthesis_continuous hρ).comp (by fun_prop :
      Continuous (fun ξ : Ambient 1 => ξ 0))).aestronglyMeasurable
    (∫ τ,‖ρ τ‖) (Filter.Eventually.of_forall fun ξ =>
      lineFourierSynthesis_norm_le ρ (ξ 0))).toLp
    (fun ξ => lineFourierSynthesis ρ (ξ 0))

lemma lineFourierSynthesisClass_coeFn (ρ : ℝ → ℂ) (hρ : Integrable ρ) :
    (lineFourierSynthesisClass ρ hρ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      fun ξ => lineFourierSynthesis ρ (ξ 0) :=
  MemLp.coeFn_toLp _

lemma lineExponential_inner_integrable (u v : Lp ℂ 2 (angularFrequencyMeasure 1))
    {ρ : ℝ → ℂ} (hρ : Integrable ρ) :
    Integrable (fun τ => ρ τ*⟪v,lineExponentialMultiplier τ u⟫_ℂ) := by
  let F : ℝ → Ambient 1 → ℂ := fun τ ξ =>
    ρ τ*(conj (v ξ)*u ξ)*Complex.exp ((τ*ξ 0:ℝ)*Complex.I)
  have hi : Integrable (fun ξ : Ambient 1 => conj (v ξ)*u ξ)
      (angularFrequencyMeasure 1) := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) v u
  have hF : Integrable (Function.uncurry F)
      (volume.prod (angularFrequencyMeasure 1)) := by
    exact (hρ.mul_prod hi).mul_bdd
      (show Continuous (fun p : ℝ × Ambient 1 =>
        Complex.exp ((p.1*p.2 0:ℝ)*Complex.I)) from by fun_prop).aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun p =>
        (Complex.norm_exp_ofReal_mul_I (p.1*p.2 0)).le)
  apply hF.integral_prod_left.congr
  exact Filter.Eventually.of_forall fun τ => by
    change (∫ ξ,F τ ξ ∂angularFrequencyMeasure 1)=
      ρ τ*⟪v,lineExponentialMultiplier τ u⟫_ℂ
    rw [L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [lineExponentialMultiplier_coeFn τ u] with ξ hξ
    rw [hξ,RCLike.inner_apply']
    dsimp only [F]
    ring

set_option maxHeartbeats 800000 in
theorem lineFourierSynthesisMultiplier_inner (ρ : ℝ → ℂ) (hρ : Integrable ρ)
    (u v : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ⟪v,boundedMultiplier (angularFrequencyMeasure 1) (lineFourierSynthesisClass ρ hρ) u⟫_ℂ=
      ∫ τ,ρ τ*⟪v,lineExponentialMultiplier τ u⟫_ℂ := by
  let μ := angularFrequencyMeasure 1
  let F : ℝ → Ambient 1 → ℂ := fun τ ξ =>
    ρ τ*(conj (v ξ)*u ξ)*Complex.exp ((τ*ξ 0:ℝ)*Complex.I)
  have hi : Integrable (fun ξ : Ambient 1 => conj (v ξ)*u ξ) μ := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) v u
  have hF : Integrable (Function.uncurry F) (volume.prod μ) := by
    exact (hρ.mul_prod hi).mul_bdd
      (show Continuous (fun p : ℝ × Ambient 1 =>
        Complex.exp ((p.1*p.2 0:ℝ)*Complex.I)) from by fun_prop).aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun p =>
        (Complex.norm_exp_ofReal_mul_I (p.1*p.2 0)).le)
  have ht (τ : ℝ) :
      ρ τ*⟪v,lineExponentialMultiplier τ u⟫_ℂ=∫ ξ,F τ ξ ∂μ := by
    rw [L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [lineExponentialMultiplier_coeFn τ u] with ξ hξ
    rw [hξ,RCLike.inner_apply']
    dsimp only [F]
    ring
  simp_rw [ht]
  rw [integral_integral_swap hF,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_coeFn μ (lineFourierSynthesisClass ρ hρ) u,
    lineFourierSynthesisClass_coeFn ρ hρ] with ξ hξ hρξ
  rw [hξ,hρξ,RCLike.inner_apply']
  have he : (fun τ => F τ ξ)=(fun τ =>
      (conj (v ξ)*u ξ)*(ρ τ*Complex.exp ((τ*ξ 0:ℝ)*Complex.I))) := by
    funext τ
    dsimp only [F]
    ring
  rw [he,integral_const_mul]
  dsimp only [lineFourierSynthesis]
  ring

end HighDimPolya

end
end

/-! ## Fourier integration of half-line trace estimates

The moment condition here is the ordinary integrability of a literal
Fourier coefficient. It is verified for actual smooth profiles in the
following module; no trace estimate is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def weightedHalfLineSymbolCommutator
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1)) (a : ℝ) :
    Lp ℂ 2 (angularFrequencyMeasure 1) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure 1) :=
  (adjoint (boundedMultiplier (angularFrequencyMeasure 1) G)).comp
    (((boundedMultiplier (angularFrequencyMeasure 1) Θ).comp
        (domainFourierProjection (measurableSet_lineHalfSpace a))-
      (domainFourierProjection (measurableSet_lineHalfSpace a)).comp
        (boundedMultiplier (angularFrequencyMeasure 1) Θ)).comp
          (boundedMultiplier (angularFrequencyMeasure 1) F))

lemma weightedHalfLineExponentialCommutator_inner_split
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure 1)) (a τ : ℝ)
    (u v : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ⟪v,weightedHalfLineExponentialCommutator G F a τ u⟫_ℂ=
      ⟪boundedMultiplier (angularFrequencyMeasure 1) G v,
        lineExponentialMultiplier τ
          (domainFourierProjection (measurableSet_lineHalfSpace a)
            (boundedMultiplier (angularFrequencyMeasure 1) F u))⟫_ℂ-
      ⟪domainFourierProjection (measurableSet_lineHalfSpace a)
          (boundedMultiplier (angularFrequencyMeasure 1) G v),
        lineExponentialMultiplier τ
          (boundedMultiplier (angularFrequencyMeasure 1) F u)⟫_ℂ := by
  have hP := (ContinuousLinearMap.isSelfAdjoint_iff').mp
    (domainFourierProjection_isSelfAdjoint (measurableSet_lineHalfSpace a))
  rw [weightedHalfLineExponentialCommutator,comp_apply,comp_apply,adjoint_inner_right,
    halfLineExponentialCommutator,sub_apply,comp_apply,comp_apply,inner_sub_right,
    ← adjoint_inner_left (domainFourierProjection (measurableSet_lineHalfSpace a)),hP]

lemma weightedHalfLineExponential_integrable
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure 1)) (a : ℝ)
    {ρ : ℝ → ℂ} (hρ : Integrable ρ)
    (u v : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    Integrable (fun τ => ρ τ*⟪v,weightedHalfLineExponentialCommutator G F a τ u⟫_ℂ) := by
  have h1 := lineExponential_inner_integrable
    (domainFourierProjection (measurableSet_lineHalfSpace a)
      (boundedMultiplier (angularFrequencyMeasure 1) F u))
    (boundedMultiplier (angularFrequencyMeasure 1) G v) hρ
  have h2 := lineExponential_inner_integrable
    (boundedMultiplier (angularFrequencyMeasure 1) F u)
    (domainFourierProjection (measurableSet_lineHalfSpace a)
      (boundedMultiplier (angularFrequencyMeasure 1) G v)) hρ
  apply (h1.sub h2).congr
  exact Filter.Eventually.of_forall fun τ => by
    dsimp only [Pi.sub_apply]
    rw [weightedHalfLineExponentialCommutator_inner_split]
    ring

theorem weightedHalfLineSynthesis_inner
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure 1)) (a : ℝ)
    (ρ : ℝ → ℂ) (hρ : Integrable ρ)
    (u v : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ⟪v,weightedHalfLineSymbolCommutator G F (lineFourierSynthesisClass ρ hρ) a u⟫_ℂ=
      ∫ τ,ρ τ*⟪v,weightedHalfLineExponentialCommutator G F a τ u⟫_ℂ := by
  have hP := (ContinuousLinearMap.isSelfAdjoint_iff').mp
    (domainFourierProjection_isSelfAdjoint (measurableSet_lineHalfSpace a))
  rw [weightedHalfLineSymbolCommutator,comp_apply,comp_apply,adjoint_inner_right,
    sub_apply,comp_apply,comp_apply,inner_sub_right,
    ← adjoint_inner_left (domainFourierProjection (measurableSet_lineHalfSpace a)),hP,
    lineFourierSynthesisMultiplier_inner,lineFourierSynthesisMultiplier_inner,
    ← integral_sub (lineExponential_inner_integrable _ _ hρ)
      (lineExponential_inner_integrable _ _ hρ)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun τ => by
    dsimp only
    rw [weightedHalfLineExponentialCommutator_inner_split]
    ring

set_option maxHeartbeats 800000 in
theorem weightedHalfLineSynthesis_traceNorm_le
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f) (a : ℝ)
    (ρ : ℝ → ℂ) (hρ : Integrable ρ)
    (hm : Integrable (fun τ => ‖ρ τ‖*|τ|)) :
    extendedTraceNorm (weightedHalfLineSymbolCommutator G F (lineFourierSynthesisClass ρ hρ) a)≤
      ENNReal.ofReal ((∫ τ,‖ρ τ‖*|τ|)*‖g‖*‖f‖) := by
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro n u hu v hv
  apply ENNReal.ofReal_le_ofReal
  have hi (i : Fin n) := weightedHalfLineExponential_integrable G F a hρ (u i) (v i)
  have hfinite (τ : ℝ) :
      (∑ i,‖⟪v i,weightedHalfLineExponentialCommutator G F a τ (u i)⟫_ℂ‖)≤
        |τ| * ‖g‖*‖f‖ := by
    have h := (finite_orthonormal_trace_le
      (weightedHalfLineExponentialCommutator G F a τ) hu hv).trans
        (weightedHalfLineExponentialCommutator_traceNorm_le G F g f hG hF a τ)
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa only [ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun i _ => norm_nonneg _),
      ENNReal.toReal_ofReal (by positivity : 0≤|τ| * ‖g‖*‖f‖)] using ht
  calc (∑ i,‖⟪v i,weightedHalfLineSymbolCommutator G F
        (lineFourierSynthesisClass ρ hρ) a (u i)⟫_ℂ‖)
      ≤∑ i,∫ τ,‖ρ τ*⟪v i,weightedHalfLineExponentialCommutator G F a τ (u i)⟫_ℂ‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [weightedHalfLineSynthesis_inner]
        exact norm_integral_le_integral_norm _
    _=∫ τ,∑ i,‖ρ τ*⟪v i,weightedHalfLineExponentialCommutator G F a τ (u i)⟫_ℂ‖ := by
        rw [integral_finsetSum _ (fun i _ => (hi i).norm)]
    _≤∫ τ,(‖ρ τ‖*|τ|)*‖g‖*‖f‖ := by
        apply integral_mono
          (integrable_finsetSum _ (fun i _ => (hi i).norm))
          ((hm.mul_const ‖g‖).mul_const ‖f‖)
        intro τ
        simp only [norm_mul,← Finset.mul_sum,mul_assoc]
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left (hfinite τ) (norm_nonneg (ρ τ))
    _=(∫ τ,‖ρ τ‖*|τ|)*‖g‖*‖f‖ := by
        rw [integral_mul_const,integral_mul_const]

end HighDimPolya

end
end

/-! ## Smooth Fourier profiles and verified coefficient moments

The coefficient uses the angular normalization (2π)⁻¹ 𝓕φ(τ/(2π)).
All polynomial moments are proved from the Schwartz transform.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false

def lineAngularFrequencyScale : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
    (Units.mk0 (2*Real.pi)⁻¹ (by positivity))

def lineAngularFourierCoefficient (φ : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  (((2*Real.pi)⁻¹:ℝ):ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ lineAngularFrequencyScale (𝓕 φ)

lemma lineAngularFourierCoefficient_apply (φ : 𝓢(ℝ,ℂ)) (τ : ℝ) :
    lineAngularFourierCoefficient φ τ=
      (((2*Real.pi)⁻¹:ℝ):ℂ)*(𝓕 φ) (τ/(2*Real.pi)) := by
  change (((2*Real.pi)⁻¹:ℝ):ℂ)*(𝓕 φ) ((2*Real.pi)⁻¹*τ)=_
  congr 2
  ring

theorem lineAngularFourierCoefficient_integrable (φ : 𝓢(ℝ,ℂ)) :
    Integrable (lineAngularFourierCoefficient φ : ℝ → ℂ) :=
  (lineAngularFourierCoefficient φ).integrable

theorem lineAngularFourierCoefficient_moments (φ : 𝓢(ℝ,ℂ)) (k : ℕ) :
    Integrable (fun τ : ℝ => |τ|^k*‖lineAngularFourierCoefficient φ τ‖) := by
  simpa only [Real.norm_eq_abs] using
    (lineAngularFourierCoefficient φ).integrable_pow_mul volume k

set_option maxHeartbeats 800000 in
theorem lineFourierSynthesis_angularFourierCoefficient (φ : 𝓢(ℝ,ℂ)) (s : ℝ) :
    lineFourierSynthesis (lineAngularFourierCoefficient φ : ℝ → ℂ) s=φ s := by
  let α : ℝ := 2*Real.pi
  have hα : 0<α := by dsimp [α]; positivity
  let F : ℝ → ℂ := fun t => (𝓕 φ) t*Complex.exp ((α*t*s:ℝ)*Complex.I)
  have he : (fun τ : ℝ => lineAngularFourierCoefficient φ τ*
      Complex.exp ((τ*s:ℝ)*Complex.I))=
      (fun τ => ((α⁻¹:ℝ):ℂ)*F (τ/α)) := by
    funext τ
    rw [lineAngularFourierCoefficient_apply]
    dsimp only [F,α]
    have hmul : (2*Real.pi)*(τ/(2*Real.pi))*s=τ*s := by
      field_simp
    rw [hmul]
    ring
  rw [lineFourierSynthesis,he,integral_const_mul,Measure.integral_comp_div,
    abs_of_pos hα,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,
    inv_mul_cancel₀ hα.ne',Complex.ofReal_one,one_mul]
  calc
    (∫ t,F t)=𝓕⁻ (𝓕 φ) s := by
      rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        dsimp only [F,α]
        simp only [RCLike.inner_apply,conj_trivial,smul_eq_mul]
        conv_rhs => rw [mul_comm]
        congr 2
        push_cast
        ring
    _=φ s := congrArg (fun ψ : 𝓢(ℝ,ℂ) => ψ s)
      (FourierTransform.fourierInv_fourier_eq φ)

def lineSchwartzClass (φ : 𝓢(ℝ,ℂ)) : Lp ℂ ⊤ (angularFrequencyMeasure 1) :=
  (memLp_top_of_bound
    (φ.continuous.comp (by fun_prop : Continuous (fun ξ : Ambient 1 => ξ 0))).aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 φ) (Filter.Eventually.of_forall fun ξ =>
      φ.norm_le_seminorm ℝ (ξ 0))).toLp (fun ξ => φ (ξ 0))

lemma lineSchwartzClass_coeFn (φ : 𝓢(ℝ,ℂ)) :
    (lineSchwartzClass φ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] fun ξ => φ (ξ 0) :=
  MemLp.coeFn_toLp _

theorem lineSchwartzClass_eq_synthesis (φ : 𝓢(ℝ,ℂ)) :
    lineSchwartzClass φ=lineFourierSynthesisClass
      (lineAngularFourierCoefficient φ : ℝ → ℂ)
        (lineAngularFourierCoefficient_integrable φ) := by
  apply Lp.ext
  filter_upwards [lineSchwartzClass_coeFn φ,
    lineFourierSynthesisClass_coeFn (lineAngularFourierCoefficient φ : ℝ → ℂ)
      (lineAngularFourierCoefficient_integrable φ)] with ξ hx hy
  rw [hx,hy,lineFourierSynthesis_angularFourierCoefficient]

theorem weightedHalfLineSchwartz_traceNorm_le
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f)
    (a : ℝ) (φ : 𝓢(ℝ,ℂ)) :
    extendedTraceNorm (weightedHalfLineSymbolCommutator G F (lineSchwartzClass φ) a)≤
      ENNReal.ofReal ((∫ τ,‖lineAngularFourierCoefficient φ τ‖*|τ|)*‖g‖*‖f‖) := by
  rw [lineSchwartzClass_eq_synthesis]
  apply weightedHalfLineSynthesis_traceNorm_le G F g f hG hF a _
    (lineAngularFourierCoefficient_integrable φ)
  simpa only [pow_one,mul_comm] using lineAngularFourierCoefficient_moments φ 1

theorem weightedHalfLineCompactSmooth_isTraceClass
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f)
    (a : ℝ) (θ : ℝ → ℂ) (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hθ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] fun ξ => θ (ξ 0)) :
    IsTraceClass (weightedHalfLineSymbolCommutator G F Θ a) := by
  let φ : 𝓢(ℝ,ℂ) := hc.toSchwartzMap hs
  have he : Θ=lineSchwartzClass φ := by
    apply Lp.ext
    exact hθ.trans (lineSchwartzClass_coeFn φ).symm
  rw [he]
  exact (weightedHalfLineSchwartz_traceNorm_le G F g f hG hF a φ).trans_lt
    ENNReal.ofReal_lt_top

end HighDimPolya

end
end

/-! ## Fourier inversion for bounded primitives

The derivative coefficient, rather than the nonintegrable Fourier
transform of a function with unequal constant tails, is used throughout.
The value at frequency zero is retained in the scalar interval formula.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
set_option backward.isDefEq.respectTransparency false

def lineExponentialPrimitive (τ s : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..s,Complex.exp ((τ*t:ℝ)*Complex.I)

lemma lineExponentialPrimitive_norm_le (τ s : ℝ) :
    ‖lineExponentialPrimitive τ s‖≤|s| := by
  simpa only [lineExponentialPrimitive,sub_zero,one_mul] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := s) (C := (1:ℝ))
      (fun t _ => (Complex.norm_exp_ofReal_mul_I (τ*t)).le))

lemma lineExponentialPrimitive_mul (τ s : ℝ) :
    ((τ:ℂ)*Complex.I)*lineExponentialPrimitive τ s=
      Complex.exp ((τ*s:ℝ)*Complex.I)-1 := by
  rw [lineExponentialPrimitive,← intervalIntegral.integral_const_mul]
  have hd (t : ℝ) : HasDerivAt
      (fun t : ℝ => Complex.exp ((τ*t:ℝ)*Complex.I))
      (((τ:ℂ)*Complex.I)*Complex.exp ((τ*t:ℝ)*Complex.I)) t := by
    convert (((hasDerivAt_id t).const_mul τ).ofReal_comp.mul_const Complex.I).cexp
      using 1 <;> simp; ring
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((show Continuous (fun t : ℝ =>
      ((τ:ℂ)*Complex.I)*Complex.exp ((τ*t:ℝ)*Complex.I)) from
      by fun_prop).intervalIntegrable 0 s)

lemma lineExponentialPrimitive_eq_div {τ : ℝ} (hτ : τ≠0) (s : ℝ) :
    lineExponentialPrimitive τ s=
      (Complex.exp ((τ*s:ℝ)*Complex.I)-1)/((τ:ℂ)*Complex.I) := by
  apply (eq_div_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ)
    Complex.I_ne_zero)).mpr
  simpa only [mul_comm] using lineExponentialPrimitive_mul τ s

lemma lineExponentialPrimitive_continuous (s : ℝ) :
    Continuous (fun τ => lineExponentialPrimitive τ s) := by
  unfold lineExponentialPrimitive
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (fun p : ℝ × ℝ => Complex.exp ((p.1*p.2:ℝ)*Complex.I)) from
      by fun_prop) 0 s

theorem lineFourierPrimitive_identity
    (θ : ℝ → ℂ) (φ : 𝓢(ℝ,ℂ))
    (hd : ∀ s,HasDerivAt θ (φ s) s) (s : ℝ) :
    θ s-θ 0=∫ τ,lineAngularFourierCoefficient φ τ*
      lineExponentialPrimitive τ s := by
  let ρ : ℝ → ℂ := lineAngularFourierCoefficient φ
  let F : ℝ → ℝ → ℂ := fun t τ => ρ τ*Complex.exp ((τ*t:ℝ)*Complex.I)
  let : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) s)) :=
    Real.isFiniteMeasure_restrict_Ioc _ _
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc (0:ℝ) s)).prod volume) := by
    have hi := (integrable_const (1:ℂ) :
      Integrable (fun _ : ℝ => (1:ℂ)) (volume.restrict (uIoc (0:ℝ) s))).mul_prod
        (lineAngularFourierCoefficient_integrable φ)
    apply (hi.mul_bdd
      (show Continuous (fun p : ℝ × ℝ =>
        Complex.exp ((p.2*p.1:ℝ)*Complex.I)) from by fun_prop).aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun p =>
        (Complex.norm_exp_ofReal_mul_I (p.2*p.1)).le)).congr
    exact Filter.Eventually.of_forall fun p => by simp [F,ρ,Function.uncurry]
  calc
    θ s-θ 0=∫ t in (0:ℝ)..s,φ t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (φ.continuous.intervalIntegrable 0 s)).symm
    _=∫ t in (0:ℝ)..s,∫ τ,F t τ := by
      congr 1
      funext t
      exact (lineFourierSynthesis_angularFourierCoefficient φ t).symm
    _=∫ τ,∫ t in (0:ℝ)..s,F t τ := intervalIntegral_integral_swap hF
    _=_ := by
      congr 1
      funext τ
      exact intervalIntegral.integral_const_mul _ _

theorem lineFourierPrimitive_integrable
    (φ : 𝓢(ℝ,ℂ)) (s : ℝ) :
    Integrable (fun τ => lineAngularFourierCoefficient φ τ*
      lineExponentialPrimitive τ s) := by
  exact (lineAngularFourierCoefficient_integrable φ).mul_bdd
    (lineExponentialPrimitive_continuous s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => lineExponentialPrimitive_norm_le τ s)

end HighDimPolya

end
end

/-! ## Weak Fourier formula for a primitive on frequency space

Only an ordinary first coordinate moment of the test product is used.
The singular coefficient is never assumed integrable by itself.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
set_option backward.isDefEq.respectTransparency false

lemma lineExponentialPrimitive_joint_continuous :
    Continuous (fun p : ℝ × ℝ => lineExponentialPrimitive p.1 p.2) := by
  unfold lineExponentialPrimitive
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (show Continuous (fun p : (ℝ × ℝ) × ℝ =>
      Complex.exp ((p.1.1*p.2:ℝ)*Complex.I)) from by fun_prop) continuous_snd

def linePrimitiveTestKernel (ρ : ℝ → ℂ) (H : Ambient 1 → ℂ)
    (τ : ℝ) (ξ : Ambient 1) : ℂ :=
  ρ τ*H ξ*lineExponentialPrimitive τ (ξ 0)

lemma linePrimitiveTestKernel_integrable
    {ρ : ℝ → ℂ} (hρ : Integrable ρ) {H : Ambient 1 → ℂ}
    (hH : Integrable H (angularFrequencyMeasure 1))
    (hM : Integrable (fun ξ => (ξ 0:ℂ)*H ξ) (angularFrequencyMeasure 1)) :
    Integrable (Function.uncurry (linePrimitiveTestKernel ρ H))
      (volume.prod (angularFrequencyMeasure 1)) := by
  have hb := hρ.norm.mul_prod hM.norm
  apply hb.mono'
    ((hρ.aestronglyMeasurable.comp_fst.mul hH.aestronglyMeasurable.comp_snd).mul
      ((lineExponentialPrimitive_joint_continuous.comp
        (show Continuous (fun p : ℝ × Ambient 1 => (p.1,p.2 0)) from
          by fun_prop)).aestronglyMeasurable))
  exact Filter.Eventually.of_forall fun p => by
    change ‖ρ p.1*H p.2*lineExponentialPrimitive p.1 (p.2 0)‖≤
      ‖ρ p.1‖*‖(p.2 0:ℂ)*H p.2‖
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ (‖ρ p.1‖*‖H p.2‖)*|p.2 0| :=
        mul_le_mul_of_nonneg_left (lineExponentialPrimitive_norm_le _ _) (by positivity)
      _ = _ := by ring

lemma linePrimitiveTestKernel_integral
    (ρ : ℝ → ℂ) (H : Ambient 1 → ℂ) {τ : ℝ} (hτ : τ≠0) :
    (∫ ξ,linePrimitiveTestKernel ρ H τ ξ ∂angularFrequencyMeasure 1)=
      (ρ τ/((τ:ℂ)*Complex.I))*
        ∫ ξ,H ξ*(Complex.exp ((τ*ξ 0:ℝ)*Complex.I)-1)
          ∂angularFrequencyMeasure 1 := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    rw [linePrimitiveTestKernel,lineExponentialPrimitive_eq_div hτ]
    ring

theorem linePrimitiveTest_integral
    (θ : ℝ → ℂ) (φ : 𝓢(ℝ,ℂ)) (hd : ∀ s,HasDerivAt θ (φ s) s)
    (H : Ambient 1 → ℂ) (hH : Integrable H (angularFrequencyMeasure 1))
    (hM : Integrable (fun ξ => (ξ 0:ℂ)*H ξ) (angularFrequencyMeasure 1)) :
    (∫ ξ,H ξ*(θ (ξ 0)-θ 0) ∂angularFrequencyMeasure 1)=
      ∫ τ,(lineAngularFourierCoefficient φ τ/((τ:ℂ)*Complex.I))*
        (∫ ξ,H ξ*(Complex.exp ((τ*ξ 0:ℝ)*Complex.I)-1)
          ∂angularFrequencyMeasure 1) := by
  have hi := linePrimitiveTestKernel_integrable
    (lineAngularFourierCoefficient_integrable φ) hH hM
  calc
    _=(∫ ξ,∫ τ,linePrimitiveTestKernel
      (lineAngularFourierCoefficient φ : ℝ → ℂ) H τ ξ ∂volume
        ∂angularFrequencyMeasure 1) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by
        dsimp only
        rw [lineFourierPrimitive_identity θ φ hd,← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun τ => by
          dsimp only [linePrimitiveTestKernel]
          ring
    _=(∫ τ,∫ ξ,linePrimitiveTestKernel
      (lineAngularFourierCoefficient φ : ℝ → ℂ) H τ ξ
        ∂angularFrequencyMeasure 1) := (integral_integral_swap hi).symm
    _=_ := integral_congr_ae ((volume.ae_ne (0:ℝ)).mono fun τ hτ =>
      linePrimitiveTestKernel_integral _ _ hτ)

theorem linePrimitiveTest_integrable
    (φ : 𝓢(ℝ,ℂ)) (H : Ambient 1 → ℂ)
    (hH : Integrable H (angularFrequencyMeasure 1))
    (hM : Integrable (fun ξ => (ξ 0:ℂ)*H ξ) (angularFrequencyMeasure 1)) :
    Integrable (fun τ => (lineAngularFourierCoefficient φ τ/((τ:ℂ)*Complex.I))*
      (∫ ξ,H ξ*(Complex.exp ((τ*ξ 0:ℝ)*Complex.I)-1)
        ∂angularFrequencyMeasure 1)) := by
  apply (linePrimitiveTestKernel_integrable
    (lineAngularFourierCoefficient_integrable φ) hH hM).integral_prod_left.congr
  exact (volume.ae_ne (0:ℝ)).mono fun τ hτ => linePrimitiveTestKernel_integral _ _ hτ

end HighDimPolya

end
end

/-! ## The half-line trace bound for smooth bounded primitives

We take the Fourier transform of the derivative and impose moment
conditions on the weights. Gaussian weights give the application below.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate SchwartzMap
set_option backward.isDefEq.respectTransparency false

lemma lineExponential_inner_sub_integral (τ : ℝ)
    (u v : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    (∫ ξ,conj (v ξ)*u ξ*(Complex.exp ((τ*ξ 0:ℝ)*Complex.I)-1)
      ∂angularFrequencyMeasure 1)=
        ⟪v,lineExponentialMultiplier τ u⟫_ℂ-⟪v,u⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,← integral_sub (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [lineExponentialMultiplier_coeFn τ u] with ξ hξ
  rw [hξ,RCLike.inner_apply',RCLike.inner_apply']
  ring

lemma linePrimitiveMultiplier_inner
    (Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (θ : ℝ → ℂ) (hθ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      fun ξ => θ (ξ 0))
    (φ : 𝓢(ℝ,ℂ)) (hd : ∀ s,HasDerivAt θ (φ s) s)
    (u v : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hM : Integrable (fun ξ => (ξ 0:ℂ)*(conj (v ξ)*u ξ))
      (angularFrequencyMeasure 1)) :
    ⟪v,boundedMultiplier (angularFrequencyMeasure 1) Θ u⟫_ℂ-
      θ 0*⟪v,u⟫_ℂ=
        ∫ τ,(lineAngularFourierCoefficient φ τ/((τ:ℂ)*Complex.I))*
          (⟪v,lineExponentialMultiplier τ u⟫_ℂ-⟪v,u⟫_ℂ) := by
  have hH : Integrable (fun ξ => conj (v ξ)*u ξ)
      (angularFrequencyMeasure 1) := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) v u
  simp_rw [← lineExponential_inner_sub_integral]
  rw [← linePrimitiveTest_integral θ φ hd _ hH hM,
    L2.inner_def,L2.inner_def,← integral_const_mul,
    ← integral_sub (L2.integrable_inner _ _)
      ((L2.integrable_inner (𝕜 := ℂ) v u).const_mul (θ 0))]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure 1) Θ u,hθ]
    with ξ hξ ht
  rw [hξ,ht,RCLike.inner_apply',RCLike.inner_apply']
  ring

lemma linePrimitiveMultiplier_inner_integrable
    (φ : 𝓢(ℝ,ℂ)) (u v : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hM : Integrable (fun ξ => (ξ 0:ℂ)*(conj (v ξ)*u ξ))
      (angularFrequencyMeasure 1)) :
    Integrable (fun τ => (lineAngularFourierCoefficient φ τ/((τ:ℂ)*Complex.I))*
      (⟪v,lineExponentialMultiplier τ u⟫_ℂ-⟪v,u⟫_ℂ)) := by
  have hH : Integrable (fun ξ => conj (v ξ)*u ξ)
      (angularFrequencyMeasure 1) := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) v u
  simpa only [lineExponential_inner_sub_integral] using
    linePrimitiveTest_integrable φ _ hH hM

lemma weighted_coordinate_pair_integrable_left
    (G : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (hM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*G ξ) ⊤ (angularFrequencyMeasure 1))
    (u v : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    Integrable (fun ξ => (ξ 0:ℂ)*
      (conj (boundedMultiplier (angularFrequencyMeasure 1) G v ξ)*u ξ))
        (angularFrequencyMeasure 1) := by
  let M := hM.toLp (fun ξ => (ξ 0:ℂ)*G ξ)
  apply (L2.integrable_inner (𝕜 := ℂ)
    (boundedMultiplier (angularFrequencyMeasure 1) M v) u).congr
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure 1) M v,
    hM.coeFn_toLp,boundedMultiplier_coeFn (angularFrequencyMeasure 1) G v]
    with ξ hm hmc hg
  rw [hm,hmc,hg,RCLike.inner_apply']
  simp only [map_mul,Complex.conj_ofReal]
  ring

lemma weighted_coordinate_pair_integrable_right
    (F : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (hM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*F ξ) ⊤ (angularFrequencyMeasure 1))
    (u v : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    Integrable (fun ξ => (ξ 0:ℂ)*
      (conj (v ξ)*boundedMultiplier (angularFrequencyMeasure 1) F u ξ))
        (angularFrequencyMeasure 1) := by
  let M := hM.toLp (fun ξ => (ξ 0:ℂ)*F ξ)
  apply (L2.integrable_inner (𝕜 := ℂ) v
    (boundedMultiplier (angularFrequencyMeasure 1) M u)).congr
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure 1) M u,
    hM.coeFn_toLp,boundedMultiplier_coeFn (angularFrequencyMeasure 1) F u]
    with ξ hm hmc hf
  rw [hm,hmc,hf,RCLike.inner_apply']
  ring

theorem weightedHalfLinePrimitive_inner
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (hGM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*G ξ) ⊤ (angularFrequencyMeasure 1))
    (hFM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*F ξ) ⊤ (angularFrequencyMeasure 1))
    (a : ℝ) (θ : ℝ → ℂ)
    (hθ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] fun ξ => θ (ξ 0))
    (φ : 𝓢(ℝ,ℂ)) (hd : ∀ s,HasDerivAt θ (φ s) s)
    (u v : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ⟪v,weightedHalfLineSymbolCommutator G F Θ a u⟫_ℂ=
      ∫ τ,(lineAngularFourierCoefficient φ τ/((τ:ℂ)*Complex.I))*
        ⟪v,weightedHalfLineExponentialCommutator G F a τ u⟫_ℂ := by
  let P := domainFourierProjection (measurableSet_lineHalfSpace a)
  let Fu := boundedMultiplier (angularFrequencyMeasure 1) F u
  let Gv := boundedMultiplier (angularFrequencyMeasure 1) G v
  have hP := (ContinuousLinearMap.isSelfAdjoint_iff').mp
    (domainFourierProjection_isSelfAdjoint (measurableSet_lineHalfSpace a))
  have hM1 := weighted_coordinate_pair_integrable_left G hGM (P Fu) v
  have hM2 := weighted_coordinate_pair_integrable_right F hFM u (P Gv)
  have h1 := linePrimitiveMultiplier_inner Θ θ hθ φ hd (P Fu) Gv hM1
  have h2 := linePrimitiveMultiplier_inner Θ θ hθ φ hd Fu (P Gv) hM2
  have hc : ⟪Gv,P Fu⟫_ℂ=⟪P Gv,Fu⟫_ℂ := by
    rw [← adjoint_inner_left]
    change ⟪adjoint (domainFourierProjection _) Gv,Fu⟫_ℂ=_
    rw [hP]
  rw [weightedHalfLineSymbolCommutator,comp_apply,comp_apply,adjoint_inner_right,
    sub_apply,comp_apply,comp_apply,inner_sub_right,
    ← adjoint_inner_left (domainFourierProjection (measurableSet_lineHalfSpace a)),hP]
  change ⟪Gv,boundedMultiplier _ Θ (P Fu)⟫_ℂ-
    ⟪P Gv,boundedMultiplier _ Θ Fu⟫_ℂ=_
  calc
    _=(⟪Gv,boundedMultiplier _ Θ (P Fu)⟫_ℂ-θ 0*⟪Gv,P Fu⟫_ℂ)-
      (⟪P Gv,boundedMultiplier _ Θ Fu⟫_ℂ-θ 0*⟪P Gv,Fu⟫_ℂ) := by rw [hc]; ring
    _=_ := by
      rw [h1,h2,← integral_sub
        (linePrimitiveMultiplier_inner_integrable φ (P Fu) Gv hM1)
        (linePrimitiveMultiplier_inner_integrable φ Fu (P Gv) hM2)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun τ => by
        dsimp only [Pi.sub_apply]
        rw [weightedHalfLineExponentialCommutator_inner_split]
        change _=_*((⟪Gv,lineExponentialMultiplier τ (P Fu)⟫_ℂ)-
          ⟪P Gv,lineExponentialMultiplier τ Fu⟫_ℂ)
        rw [hc]
        ring

lemma weightedHalfLinePrimitive_integrable
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (hGM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*G ξ) ⊤ (angularFrequencyMeasure 1))
    (hFM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*F ξ) ⊤ (angularFrequencyMeasure 1))
    (a : ℝ) (φ : 𝓢(ℝ,ℂ)) (u v : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    Integrable (fun τ => (lineAngularFourierCoefficient φ τ/((τ:ℂ)*Complex.I))*
      ⟪v,weightedHalfLineExponentialCommutator G F a τ u⟫_ℂ) := by
  let P := domainFourierProjection (measurableSet_lineHalfSpace a)
  let Fu := boundedMultiplier (angularFrequencyMeasure 1) F u
  let Gv := boundedMultiplier (angularFrequencyMeasure 1) G v
  have hP := (ContinuousLinearMap.isSelfAdjoint_iff').mp
    (domainFourierProjection_isSelfAdjoint (measurableSet_lineHalfSpace a))
  have hc : ⟪Gv,P Fu⟫_ℂ=⟪P Gv,Fu⟫_ℂ := by
    rw [← adjoint_inner_left]
    change ⟪adjoint (domainFourierProjection _) Gv,Fu⟫_ℂ=_
    rw [hP]
  apply ((linePrimitiveMultiplier_inner_integrable φ (P Fu) Gv
    (weighted_coordinate_pair_integrable_left G hGM (P Fu) v)).sub
      (linePrimitiveMultiplier_inner_integrable φ Fu (P Gv)
        (weighted_coordinate_pair_integrable_right F hFM u (P Gv)))).congr
  exact Filter.Eventually.of_forall fun τ => by
    dsimp only [Pi.sub_apply]
    rw [weightedHalfLineExponentialCommutator_inner_split]
    change _=_*((⟪Gv,lineExponentialMultiplier τ (P Fu)⟫_ℂ)-
      ⟪P Gv,lineExponentialMultiplier τ Fu⟫_ℂ)
    rw [hc]
    ring

set_option maxHeartbeats 800000 in
theorem weightedHalfLinePrimitive_traceNorm_le
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f)
    (hGM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*G ξ) ⊤ (angularFrequencyMeasure 1))
    (hFM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*F ξ) ⊤ (angularFrequencyMeasure 1))
    (a : ℝ) (θ : ℝ → ℂ)
    (hθ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] fun ξ => θ (ξ 0))
    (φ : 𝓢(ℝ,ℂ)) (hd : ∀ s,HasDerivAt θ (φ s) s) :
    extendedTraceNorm (weightedHalfLineSymbolCommutator G F Θ a)≤
      ENNReal.ofReal ((∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖g‖*‖f‖) := by
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro n u hu v hv
  apply ENNReal.ofReal_le_ofReal
  have hi (i : Fin n) := weightedHalfLinePrimitive_integrable G F hGM hFM a φ (u i) (v i)
  have hfinite (τ : ℝ) :
      (∑ i,‖⟪v i,weightedHalfLineExponentialCommutator G F a τ (u i)⟫_ℂ‖)≤
        |τ| * ‖g‖*‖f‖ := by
    have h := (finite_orthonormal_trace_le
      (weightedHalfLineExponentialCommutator G F a τ) hu hv).trans
        (weightedHalfLineExponentialCommutator_traceNorm_le G F g f hG hF a τ)
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa only [ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun i _ => norm_nonneg _),
      ENNReal.toReal_ofReal (by positivity : 0≤|τ| * ‖g‖*‖f‖)] using ht
  have hbound (τ : ℝ) :
      (∑ i,‖(lineAngularFourierCoefficient φ τ/((τ:ℂ)*Complex.I))*
        ⟪v i,weightedHalfLineExponentialCommutator G F a τ (u i)⟫_ℂ‖)≤
          ‖lineAngularFourierCoefficient φ τ‖*‖g‖*‖f‖ := by
    by_cases hτ : τ=0
    · subst τ
      simp only [Complex.ofReal_zero,zero_mul,div_zero,zero_mul,norm_zero,
        Finset.sum_const_zero]
      positivity
    · simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
        Complex.norm_I,mul_one,← Finset.mul_sum]
      calc
        _≤(‖lineAngularFourierCoefficient φ τ‖/|τ|)*(|τ| * ‖g‖*‖f‖) :=
          mul_le_mul_of_nonneg_left (hfinite τ) (by positivity)
        _=_ := by field_simp
  calc
    (∑ i,‖⟪v i,weightedHalfLineSymbolCommutator G F Θ a (u i)⟫_ℂ‖)
      ≤∑ i,∫ τ,‖(lineAngularFourierCoefficient φ τ/((τ:ℂ)*Complex.I))*
        ⟪v i,weightedHalfLineExponentialCommutator G F a τ (u i)⟫_ℂ‖ := by
          apply Finset.sum_le_sum
          intro i _
          rw [weightedHalfLinePrimitive_inner G F Θ hGM hFM a θ hθ φ hd]
          exact norm_integral_le_integral_norm _
    _=∫ τ,∑ i,‖(lineAngularFourierCoefficient φ τ/((τ:ℂ)*Complex.I))*
        ⟪v i,weightedHalfLineExponentialCommutator G F a τ (u i)⟫_ℂ‖ := by
          rw [integral_finsetSum _ (fun i _ => (hi i).norm)]
    _≤∫ τ,‖lineAngularFourierCoefficient φ τ‖*‖g‖*‖f‖ :=
      integral_mono (integrable_finsetSum _ (fun i _ => (hi i).norm))
        (((lineAngularFourierCoefficient_integrable φ).norm.mul_const ‖g‖).mul_const ‖f‖)
        hbound
    _=(∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖g‖*‖f‖ := by
      rw [integral_mul_const,integral_mul_const]

end HighDimPolya

end
end

/-! ## Trace-class bounds for the flat split factors

The functions are the original high/low cutoffs and every literal
rotation entry. Their derivatives, not the functions, have compact support.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped InnerProductSpace ENNReal ComplexConjugate SchwartzMap Topology ContDiff
set_option backward.isDefEq.respectTransparency false

theorem hasCompactSupport_deriv_of_constant_tails
    (θ : ℝ → ℂ) (A B : ℝ) (L R : ℂ)
    (hl : ∀ x≤A,θ x=L) (hr : ∀ x,B≤x → θ x=R) :
    HasCompactSupport (deriv θ) := by
  apply HasCompactSupport.intro' (isCompact_Icc (a := A) (b := B)) isClosed_Icc
  intro x hx
  by_cases hxA : x<A
  · have he : θ=ᶠ[𝓝 x] fun _ => L := by
      filter_upwards [gt_mem_nhds hxA] with y hy
      exact hl y hy.le
    rw [he.deriv_eq,deriv_const]
  · have hxB : B<x := by
      by_contra h
      exact hx ⟨not_lt.mp hxA,not_lt.mp h⟩
    have he : θ=ᶠ[𝓝 x] fun _ => R := by
      filter_upwards [lt_mem_nhds hxB] with y hy
      exact hr y hy.le
    rw [he.deriv_eq,deriv_const]

theorem weightedHalfLineConstantTails_isTraceClass
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f)
    (hGM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*G ξ) ⊤ (angularFrequencyMeasure 1))
    (hFM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*F ξ) ⊤ (angularFrequencyMeasure 1))
    (a : ℝ) (θ : ℝ → ℂ) (hs : ContDiff ℝ ∞ θ)
    (hθ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] fun ξ => θ (ξ 0))
    (A B : ℝ) (L R : ℂ) (hl : ∀ x≤A,θ x=L) (hr : ∀ x,B≤x → θ x=R) :
    IsTraceClass (weightedHalfLineSymbolCommutator G F Θ a) := by
  have hc := hasCompactSupport_deriv_of_constant_tails θ A B L R hl hr
  have hd := (contDiff_infty_iff_deriv.mp hs)
  let φ : 𝓢(ℝ,ℂ) := hc.toSchwartzMap hd.2
  exact (weightedHalfLinePrimitive_traceNorm_le G F Θ g f hG hF hGM hFM
    a θ hθ φ (fun s => (hd.1 s).hasDerivAt)).trans_lt ENNReal.ofReal_lt_top

theorem weightedHalfLineFlatHigh_isTraceClass
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f)
    (hGM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*G ξ) ⊤ (angularFrequencyMeasure 1))
    (hFM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*F ξ) ⊤ (angularFrequencyMeasure 1))
    (a c δ : ℝ) (hδ : 0<δ)
    (hΘ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      fun ξ => (flatSplitHigh c δ (ξ 0):ℂ)) :
    IsTraceClass (weightedHalfLineSymbolCommutator G F Θ a) := by
  apply weightedHalfLineConstantTails_isTraceClass G F Θ g f hG hF hGM hFM a
    (fun x => (flatSplitHigh c δ x:ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_flatSplitHigh c δ)) hΘ
    (c-δ) (c-δ/2) 0 1
  · intro x hx
    rw [flatSplitHigh_eq_zero hδ hx,Complex.ofReal_zero]
  · intro x hx
    rw [flatSplitHigh_eq_one hδ hx,Complex.ofReal_one]

theorem weightedHalfLineFlatLow_isTraceClass
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f)
    (hGM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*G ξ) ⊤ (angularFrequencyMeasure 1))
    (hFM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*F ξ) ⊤ (angularFrequencyMeasure 1))
    (a c δ : ℝ) (hδ : 0<δ)
    (hΘ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      fun ξ => (flatSplitLow c δ (ξ 0):ℂ)) :
    IsTraceClass (weightedHalfLineSymbolCommutator G F Θ a) := by
  apply weightedHalfLineConstantTails_isTraceClass G F Θ g f hG hF hGM hFM a
    (fun x => (flatSplitLow c δ x:ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_flatSplitLow c δ)) hΘ
    (c+δ/2) (c+δ) 1 0
  · intro x hx
    rw [flatSplitLow_eq_one hδ hx,Complex.ofReal_one]
  · intro x hx
    rw [flatSplitLow_eq_zero hδ hx,Complex.ofReal_zero]

theorem weightedHalfLineFlatRotation_isTraceClass
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f)
    (hGM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*G ξ) ⊤ (angularFrequencyMeasure 1))
    (hFM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*F ξ) ⊤ (angularFrequencyMeasure 1))
    (a c δ : ℝ) (hδ : 0<δ) (i j : Fin 2)
    (hΘ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      fun ξ => (flatSplitRotation c δ (ξ 0) i j:ℂ)) :
    IsTraceClass (weightedHalfLineSymbolCommutator G F Θ a) := by
  have hs : ContDiff ℝ ∞ (fun x => flatSplitRotation c δ x i j) :=
    (contDiff_pi.mp ((contDiff_pi.mp (contDiff_flatSplitRotation c δ)) i)) j
  apply weightedHalfLineConstantTails_isTraceClass G F Θ g f hG hF hGM hFM a
    (fun x => (flatSplitRotation c δ x i j:ℂ))
    (Complex.ofRealCLM.contDiff.comp hs) hΘ
    (c-δ/2) (c+δ/2)
    (flatSplitRotation c δ (c-δ/2) i j)
    (flatSplitRotation c δ (c+δ/2) i j)
  · intro x hx
    simp only [flatSplitRotation,flatSplitAngle_low hδ hx,
      flatSplitAngle_low hδ (le_refl (c-δ/2))]
  · intro x hx
    simp only [flatSplitRotation,flatSplitAngle_high hδ hx,
      flatSplitAngle_high hδ (le_refl (c+δ/2))]

end HighDimPolya

end
end

/-! ## Gaussian weights consume the flat split trace theorem

The L∞, L² and coordinate moment conditions are proved for exp(-c s²).
No weighted trace estimate or unspecified Gaussian representative is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false

def lineGaussianFunction (c : ℝ) (ξ : Ambient 1) : ℂ :=
  (Real.exp (-c*(ξ 0)^2):ℝ)

lemma lineGaussianFunction_continuous (c : ℝ) : Continuous (lineGaussianFunction c) := by
  unfold lineGaussianFunction
  fun_prop

lemma lineGaussianFunction_norm_le {c : ℝ} (hc : 0≤c) (ξ : Ambient 1) :
    ‖lineGaussianFunction c ξ‖≤1 := by
  rw [lineGaussianFunction,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
    (sq_nonneg _))

lemma lineGaussianFunction_memLp_top {c : ℝ} (hc : 0<c) :
    MemLp (lineGaussianFunction c) ⊤ (angularFrequencyMeasure 1) :=
  memLp_top_of_bound (lineGaussianFunction_continuous c).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ξ => lineGaussianFunction_norm_le hc.le ξ)

lemma lineGaussianFunction_memLp_two {c : ℝ} (hc : 0<c) :
    MemLp (lineGaussianFunction c) 2 (angularFrequencyMeasure 1) := by
  apply (memLp_two_iff_integrable_sq_norm
    (lineGaussianFunction_continuous c).aestronglyMeasurable).mpr
  have hi := lineCoordinate.measurePreserving.integrable_comp_of_integrable
    (integrable_exp_neg_mul_sq (by positivity : 0<2*c))
  have hsq : (fun ξ : Ambient 1 => ‖lineGaussianFunction c ξ‖^2)=
      (fun ξ => Real.exp (-(2*c)*(lineCoordinate ξ)^2)) := by
    funext ξ
    rw [lineGaussianFunction,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      pow_two,← Real.exp_add,lineCoordinate_apply]
    congr 1
    ring
  rw [hsq,angularFrequencyMeasure]
  exact hi.smul_measure ENNReal.ofReal_ne_top

lemma lineGaussianFunction_coordinate_memLp_top {c : ℝ} (hc : 0<c) :
    MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*lineGaussianFunction c ξ) ⊤
      (angularFrequencyMeasure 1) := by
  apply memLp_top_of_bound
    (show Continuous (fun ξ : Ambient 1 => (ξ 0:ℂ)*lineGaussianFunction c ξ) from
      (by fun_prop : Continuous (fun ξ : Ambient 1 => (ξ 0:ℂ))).mul
        (lineGaussianFunction_continuous c)).aestronglyMeasurable (Real.sqrt c)⁻¹
  exact Filter.Eventually.of_forall fun ξ => by
    have he : (ξ 0:ℝ)*Real.exp (-c*(ξ 0)^2)=Real.mulExpNegMulSq c (ξ 0) := by
      unfold Real.mulExpNegMulSq
      congr 2
      ring
    rw [lineGaussianFunction,← Complex.ofReal_mul,Complex.norm_real,
      Real.norm_eq_abs,he]
    exact Real.abs_mulExpNegMulSq_le hc

def lineGaussianClass (c : ℝ) (hc : 0<c) : Lp ℂ ⊤ (angularFrequencyMeasure 1) :=
  (lineGaussianFunction_memLp_top hc).toLp (lineGaussianFunction c)

def lineGaussianL2 (c : ℝ) (hc : 0<c) : Lp ℂ 2 (angularFrequencyMeasure 1) :=
  (lineGaussianFunction_memLp_two hc).toLp (lineGaussianFunction c)

lemma lineGaussianClass_coeFn (c : ℝ) (hc : 0<c) :
    (lineGaussianClass c hc : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      lineGaussianFunction c := MemLp.coeFn_toLp _

lemma lineGaussianL2_coeFn (c : ℝ) (hc : 0<c) :
    (lineGaussianL2 c hc : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      lineGaussianFunction c := MemLp.coeFn_toLp _

lemma lineGaussianClass_eq_L2 (c : ℝ) (hc : 0<c) :
    (lineGaussianClass c hc : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      lineGaussianL2 c hc :=
  (lineGaussianClass_coeFn c hc).trans (lineGaussianL2_coeFn c hc).symm

lemma lineGaussianClass_coordinate_memLp_top (c : ℝ) (hc : 0<c) :
    MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*lineGaussianClass c hc ξ) ⊤
      (angularFrequencyMeasure 1) := by
  apply MemLp.ae_eq _ (lineGaussianFunction_coordinate_memLp_top hc)
  filter_upwards [lineGaussianClass_coeFn c hc] with ξ hξ
  rw [hξ]

theorem gaussianWeightedHalfLineFlatHigh_isTraceClass
    (c : ℝ) (hc : 0<c) (Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (a b δ : ℝ) (hδ : 0<δ)
    (hΘ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      fun ξ => (flatSplitHigh b δ (ξ 0):ℂ)) :
    IsTraceClass (weightedHalfLineSymbolCommutator
      (lineGaussianClass c hc) (lineGaussianClass c hc) Θ a) :=
  weightedHalfLineFlatHigh_isTraceClass _ _ _ (lineGaussianL2 c hc) (lineGaussianL2 c hc)
    (lineGaussianClass_eq_L2 c hc) (lineGaussianClass_eq_L2 c hc)
    (lineGaussianClass_coordinate_memLp_top c hc) (lineGaussianClass_coordinate_memLp_top c hc)
    a b δ hδ hΘ

theorem gaussianWeightedHalfLineFlatLow_isTraceClass
    (c : ℝ) (hc : 0<c) (Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (a b δ : ℝ) (hδ : 0<δ)
    (hΘ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      fun ξ => (flatSplitLow b δ (ξ 0):ℂ)) :
    IsTraceClass (weightedHalfLineSymbolCommutator
      (lineGaussianClass c hc) (lineGaussianClass c hc) Θ a) :=
  weightedHalfLineFlatLow_isTraceClass _ _ _ (lineGaussianL2 c hc) (lineGaussianL2 c hc)
    (lineGaussianClass_eq_L2 c hc) (lineGaussianClass_eq_L2 c hc)
    (lineGaussianClass_coordinate_memLp_top c hc) (lineGaussianClass_coordinate_memLp_top c hc)
    a b δ hδ hΘ

theorem gaussianWeightedHalfLineFlatRotation_isTraceClass
    (c : ℝ) (hc : 0<c) (Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (a b δ : ℝ) (hδ : 0<δ) (i j : Fin 2)
    (hΘ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      fun ξ => (flatSplitRotation b δ (ξ 0) i j:ℂ)) :
    IsTraceClass (weightedHalfLineSymbolCommutator
      (lineGaussianClass c hc) (lineGaussianClass c hc) Θ a) :=
  weightedHalfLineFlatRotation_isTraceClass _ _ _ (lineGaussianL2 c hc) (lineGaussianL2 c hc)
    (lineGaussianClass_eq_L2 c hc) (lineGaussianClass_eq_L2 c hc)
    (lineGaussianClass_coordinate_memLp_top c hc) (lineGaussianClass_coordinate_memLp_top c hc)
    a b δ hδ i j hΘ

def lineRealUnitClass (θ : ℝ → ℝ) (hc : Continuous θ) (hb : ∀ x,‖θ x‖≤1) :
    Lp ℂ ⊤ (angularFrequencyMeasure 1) :=
  (memLp_top_of_bound
    (show Continuous (fun ξ : Ambient 1 => (θ (ξ 0):ℂ)) from
      Complex.continuous_ofReal.comp (hc.comp (by fun_prop))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ξ => by
      rw [Complex.norm_real]
      exact hb (ξ 0))).toLp (fun ξ => (θ (ξ 0):ℂ))

lemma lineRealUnitClass_coeFn (θ : ℝ → ℝ) (hc : Continuous θ) (hb : ∀ x,‖θ x‖≤1) :
    (lineRealUnitClass θ hc hb : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      fun ξ => (θ (ξ 0):ℂ) := MemLp.coeFn_toLp _

lemma flatSplitHigh_norm_le_one (b δ x : ℝ) : ‖flatSplitHigh b δ x‖≤1 := by
  rw [Real.norm_of_nonneg (flatSplitHigh_bounds _ _ _).1]
  exact (flatSplitHigh_bounds _ _ _).2

lemma flatSplitLow_norm_le_one (b δ x : ℝ) : ‖flatSplitLow b δ x‖≤1 := by
  rw [Real.norm_of_nonneg (flatSplitLow_bounds _ _ _).1]
  exact (flatSplitLow_bounds _ _ _).2

lemma flatSplitRotation_norm_le_one (b δ x : ℝ) (i j : Fin 2) :
    ‖flatSplitRotation b δ x i j‖≤1 := by
  fin_cases i <;> fin_cases j
  all_goals first
    | simpa [flatSplitRotation,Real.norm_eq_abs] using Real.abs_cos_le_one (flatSplitAngle b δ x)
    | simpa [flatSplitRotation,Real.norm_eq_abs] using Real.abs_sin_le_one (flatSplitAngle b δ x)

def lineFlatHighClass (b δ : ℝ) : Lp ℂ ⊤ (angularFrequencyMeasure 1) :=
  lineRealUnitClass (flatSplitHigh b δ) (contDiff_flatSplitHigh b δ (n := 0)).continuous
    (flatSplitHigh_norm_le_one b δ)

def lineFlatLowClass (b δ : ℝ) : Lp ℂ ⊤ (angularFrequencyMeasure 1) :=
  lineRealUnitClass (flatSplitLow b δ) (contDiff_flatSplitLow b δ (n := 0)).continuous
    (flatSplitLow_norm_le_one b δ)

def lineFlatRotationClass (b δ : ℝ) (i j : Fin 2) : Lp ℂ ⊤ (angularFrequencyMeasure 1) :=
  lineRealUnitClass (fun x => flatSplitRotation b δ x i j)
    (((contDiff_pi.mp ((contDiff_pi.mp (contDiff_flatSplitRotation b δ (n := 0))) i)) j).continuous)
    (fun x => flatSplitRotation_norm_le_one b δ x i j)

theorem gaussianFlatHigh_actual_isTraceClass
    (c : ℝ) (hc : 0<c) (a b δ : ℝ) (hδ : 0<δ) :
    IsTraceClass (weightedHalfLineSymbolCommutator
      (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatHighClass b δ) a) :=
  gaussianWeightedHalfLineFlatHigh_isTraceClass c hc _ a b δ hδ
    (lineRealUnitClass_coeFn _ _ _)

theorem gaussianFlatLow_actual_isTraceClass
    (c : ℝ) (hc : 0<c) (a b δ : ℝ) (hδ : 0<δ) :
    IsTraceClass (weightedHalfLineSymbolCommutator
      (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatLowClass b δ) a) :=
  gaussianWeightedHalfLineFlatLow_isTraceClass c hc _ a b δ hδ
    (lineRealUnitClass_coeFn _ _ _)

theorem gaussianFlatRotation_actual_isTraceClass
    (c : ℝ) (hc : 0<c) (a b δ : ℝ) (hδ : 0<δ) (i j : Fin 2) :
    IsTraceClass (weightedHalfLineSymbolCommutator
      (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatRotationClass b δ i j) a) :=
  gaussianWeightedHalfLineFlatRotation_isTraceClass c hc _ a b δ hδ i j
    (lineRealUnitClass_coeFn _ _ _)

theorem gaussianConstantTails_uniform_traceNorm
    (c : ℝ) (hc : 0<c) (Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (θ : ℝ → ℂ) (hs : ContDiff ℝ ∞ θ)
    (hΘ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] fun ξ => θ (ξ 0))
    (A B : ℝ) (L R : ℂ) (hl : ∀ x≤A,θ x=L) (hr : ∀ x,B≤x → θ x=R) :
    ∃ C : ℝ,0≤C ∧ ∀ a : ℝ,extendedTraceNorm (weightedHalfLineSymbolCommutator
      (lineGaussianClass c hc) (lineGaussianClass c hc) Θ a)≤ENNReal.ofReal C := by
  have hD := hasCompactSupport_deriv_of_constant_tails θ A B L R hl hr
  have hd := contDiff_infty_iff_deriv.mp hs
  let φ : 𝓢(ℝ,ℂ) := hD.toSchwartzMap hd.2
  refine ⟨(∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖lineGaussianL2 c hc‖*
    ‖lineGaussianL2 c hc‖,by positivity,fun a => ?_⟩
  exact weightedHalfLinePrimitive_traceNorm_le _ _ Θ _ _
    (lineGaussianClass_eq_L2 c hc) (lineGaussianClass_eq_L2 c hc)
    (lineGaussianClass_coordinate_memLp_top c hc) (lineGaussianClass_coordinate_memLp_top c hc)
    a θ hΘ φ (fun s => (hd.1 s).hasDerivAt)

theorem gaussianFlatHigh_actual_uniform_traceNorm
    (c : ℝ) (hc : 0<c) (b δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ a : ℝ,extendedTraceNorm (weightedHalfLineSymbolCommutator
      (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatHighClass b δ) a)≤
        ENNReal.ofReal C := by
  apply gaussianConstantTails_uniform_traceNorm c hc _ (fun x => (flatSplitHigh b δ x:ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_flatSplitHigh b δ))
    (lineRealUnitClass_coeFn _ _ _) (b-δ) (b-δ/2) 0 1
  · intro x hx
    rw [flatSplitHigh_eq_zero hδ hx,Complex.ofReal_zero]
  · intro x hx
    rw [flatSplitHigh_eq_one hδ hx,Complex.ofReal_one]

theorem gaussianFlatLow_actual_uniform_traceNorm
    (c : ℝ) (hc : 0<c) (b δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ a : ℝ,extendedTraceNorm (weightedHalfLineSymbolCommutator
      (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatLowClass b δ) a)≤
        ENNReal.ofReal C := by
  apply gaussianConstantTails_uniform_traceNorm c hc _ (fun x => (flatSplitLow b δ x:ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_flatSplitLow b δ))
    (lineRealUnitClass_coeFn _ _ _) (b+δ/2) (b+δ) 1 0
  · intro x hx
    rw [flatSplitLow_eq_one hδ hx,Complex.ofReal_one]
  · intro x hx
    rw [flatSplitLow_eq_zero hδ hx,Complex.ofReal_zero]

theorem gaussianFlatRotation_actual_uniform_traceNorm
    (c : ℝ) (hc : 0<c) (b δ : ℝ) (hδ : 0<δ) (i j : Fin 2) :
    ∃ C : ℝ,0≤C ∧ ∀ a : ℝ,extendedTraceNorm (weightedHalfLineSymbolCommutator
      (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatRotationClass b δ i j) a)≤
        ENNReal.ofReal C := by
  have hs : ContDiff ℝ ∞ (fun x => flatSplitRotation b δ x i j) :=
    (contDiff_pi.mp ((contDiff_pi.mp (contDiff_flatSplitRotation b δ)) i)) j
  apply gaussianConstantTails_uniform_traceNorm c hc _ (fun x => (flatSplitRotation b δ x i j:ℂ))
    (Complex.ofRealCLM.contDiff.comp hs) (lineRealUnitClass_coeFn _ _ _)
    (b-δ/2) (b+δ/2)
    (flatSplitRotation b δ (b-δ/2) i j) (flatSplitRotation b δ (b+δ/2) i j)
  · intro x hx
    simp only [flatSplitRotation,flatSplitAngle_low hδ hx,
      flatSplitAngle_low hδ (le_refl (b-δ/2))]
  · intro x hx
    simp only [flatSplitRotation,flatSplitAngle_high hδ hx,
      flatSplitAngle_high hδ (le_refl (b+δ/2))]

end HighDimPolya

end
end
