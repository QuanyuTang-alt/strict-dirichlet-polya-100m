/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Localization.Signed
import Mathlib.Tactic

/-! # Smooth masks and complex symbols -/

/-! ## Domain Row Factor -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Filter
open scoped Classical ENNReal ComplexConjugate InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {d : ℕ} {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
local notation "freqMeasure" => (angularFrequencyMeasure d)
local notation "ν" => (volume.restrict Ω)

/-- The adjoint is a weighted inverse Fourier integral for arbitrary L² weights. -/
theorem weightedDomainFourier_star_adjoint (f : Lp ℂ 2 freqMeasure) :
    adjoint (weightedDomainFourier Ω (star f)) =
      l2KernelEvaluation ν (weightedFourierPhaseRow f) (weightedFourierPhaseRow_memLp ν f) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  let F := fun ξ x => f ξ*u ξ*conj (v x)*planeWave ξ x
  have hi : Integrable (Function.uncurry F) ((freqMeasure).prod ν) := by
    have hfu : Integrable (fun ξ => f ξ*u ξ) freqMeasure := (Lp.memLp f).integrable_mul (Lp.memLp u)
    have hv : Integrable (fun x => conj (v x)) ν :=
      (RCLike.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp
        ((Lp.memLp v).integrable (by norm_num))
    have hw : Continuous (fun z : Ambient d × Ambient d => planeWave z.1 z.2) := by
      unfold planeWave
      fun_prop
    exact (hfu.mul_prod hv).mul_bdd (c := 1) hw.aestronglyMeasurable
      (Eventually.of_forall fun z => (planeWave_norm z.1 z.2).le)
  rw [adjoint_inner_right,L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards [weightedDomainFourier_coeFn Ω (star f) v,Lp.coeFn_star f] with ξ hξ hs
    change ⟪weightedDomainFourier Ω (star f) v ξ,u ξ⟫_ℂ = ∫ x,F ξ x ∂ν
    rw [RCLike.inner_apply',hξ,hs,Pi.star_apply,map_mul,starRingEnd_apply,star_star,
      L2.inner_def,← integral_conj]
    simp only [F]
    rw [← integral_const_mul,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [planeWaveVector_coeFn Ω ξ] with x hx
    rw [hx,RCLike.inner_apply',map_mul,Complex.conj_conj]
    ring
  · apply integral_congr_ae
    filter_upwards [l2KernelEvaluation_coeFn ν (weightedFourierPhaseRow f)
      (weightedFourierPhaseRow_memLp ν f) u] with x hx
    rw [RCLike.inner_apply',hx,weightedFourierPhaseRow_inner,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    unfold F
    ring

theorem domain_fourierProduct_factor (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (g f : Lp ℂ 2 freqMeasure) :
    (domainPositionData hs hf).fourierProduct g f =
      (weightedDomainFourier Ω (star g)).comp (adjoint (weightedDomainFourier Ω (star f))) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [SignedPositionData.fourierProduct_inner,comp_apply,← adjoint_inner_left, weightedDomainFourier_star_adjoint,
    weightedDomainFourier_star_adjoint, L2.inner_def]
  let F := fun x => conj (∫ ξ,g ξ*planeWave ξ x*v ξ ∂freqMeasure)*(∫ η,f η*planeWave η x*u η ∂freqMeasure)
  refine Eq.trans ?_ ((integral_indicator (μ := volume) hs (f := F)).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x∈Ω <;> simp [domainPositionData,F,hx]
  · apply integral_congr_ae
    filter_upwards [l2KernelEvaluation_coeFn ν (weightedFourierPhaseRow g)
      (weightedFourierPhaseRow_memLp ν g) v,l2KernelEvaluation_coeFn ν (weightedFourierPhaseRow f)
      (weightedFourierPhaseRow_memLp ν f) u] with x hg hf'
    rw [RCLike.inner_apply',hg,hf',weightedFourierPhaseRow_inner,weightedFourierPhaseRow_inner]

end HighDimPolya

end
end

/-! ## One-coordinate symbols intertwine the coordinate lift

These are identities of literal multiplication operators, including
their adjoints, on the original frequency spaces.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false

lemma boundedMultiplier_comp_comm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G F : Lp ℂ ⊤ μ) :
    (boundedMultiplier μ G).comp (boundedMultiplier μ F)=
      (boundedMultiplier μ F).comp (boundedMultiplier μ G) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn μ G (boundedMultiplier μ F u),
    boundedMultiplier_coeFn μ F (boundedMultiplier μ G u),
    boundedMultiplier_coeFn μ F u,boundedMultiplier_coeFn μ G u] with x hGF hFG hF hG
  change boundedMultiplier μ G (boundedMultiplier μ F u) x=
    boundedMultiplier μ F (boundedMultiplier μ G u) x
  rw [hGF,hFG,hF,hG]
  ring

lemma boundedMultiplier_real_adjoint {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : Lp ℂ ⊤ μ) (g : X → ℝ)
    (hG : (G : X → ℂ)=ᵐ[μ] fun x => (g x:ℂ)) :
    adjoint (boundedMultiplier μ G)=boundedMultiplier μ G := by
  rw [boundedMultiplier_adjoint]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_star G,hG] with x hx hgx
  rw [hx]
  change conj (G x)=G x
  rw [hgx,Complex.conj_ofReal]

def coordinateRealUnitClass {n : ℕ} (i : Fin (n+1))
    (θ : ℝ → ℝ) (hθ : Continuous θ) (hb : ∀ s,‖θ s‖≤1) :
    Lp ℂ ⊤ (angularFrequencyMeasure (n+1)) :=
  (memLp_top_of_bound
    (show Continuous (fun ξ : Ambient (n+1) => (θ (ξ i):ℂ)) from
      Complex.continuous_ofReal.comp (hθ.comp (by fun_prop))).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun ξ => by rw [Complex.norm_real]; exact hb _)).toLp
      (fun ξ => (θ (ξ i):ℂ))

lemma coordinateRealUnitClass_coeFn {n : ℕ} (i : Fin (n+1))
    (θ : ℝ → ℝ) (hθ : Continuous θ) (hb : ∀ s,‖θ s‖≤1) :
    (coordinateRealUnitClass i θ hθ hb : Ambient (n+1) → ℂ)=ᵐ[angularFrequencyMeasure (n+1)]
      fun ξ => (θ (ξ i):ℂ) :=
  MemLp.coeFn_toLp _

namespace CoordinateSliceWeight
variable {n : ℕ} (A : CoordinateSliceWeight n) (i : Fin (n+1))
  (θ : ℝ → ℝ) (hθ : Continuous θ) (hb : ∀ s,‖θ s‖≤1)

theorem coordinateSymbol_lift :
    (boundedMultiplier (angularFrequencyMeasure (n+1)) (coordinateRealUnitClass i θ hθ hb)).comp
      (A.lift i)=
        (A.lift i).comp (boundedMultiplier (angularFrequencyMeasure 1) (lineRealUnitClass θ hθ hb)) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  let Q := coordinateFrequencySplit i
  have hpull := (coordinateFrequencySplit_measurePreserving i).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae
      ((boundedMultiplier_coeFn (angularFrequencyMeasure 1) (lineRealUnitClass θ hθ hb) f).and
        (lineRealUnitClass_coeFn θ hθ hb)))
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure (n+1))
      (coordinateRealUnitClass i θ hθ hb) (A.lift i f),
    coordinateRealUnitClass_coeFn i θ hθ hb,A.lift_coeFn i f,
    A.lift_coeFn i (boundedMultiplier (angularFrequencyMeasure 1) (lineRealUnitClass θ hθ hb) f),
    hpull] with ξ hout hΘ hf hline hp
  change boundedMultiplier (angularFrequencyMeasure (n+1)) (coordinateRealUnitClass i θ hθ hb)
    (A.lift i f) ξ=A.lift i
      (boundedMultiplier (angularFrequencyMeasure 1) (lineRealUnitClass θ hθ hb) f) ξ
  rw [hout,hΘ,hf,hline,hp.1,hp.2]
  have hcoord := coordinateFrequencySplit_first i ξ
  change (θ (ξ i):ℂ)*(A.weight (coordinateFrequencySplit i ξ)*f (coordinateFrequencySplit i ξ).1)=
    A.weight (coordinateFrequencySplit i ξ)*
      ((θ ((coordinateFrequencySplit i ξ).1 0):ℂ)*f (coordinateFrequencySplit i ξ).1)
  rw [hcoord]
  ring

theorem lift_adjoint_coordinateSymbol :
    (adjoint (A.lift i)).comp
      (boundedMultiplier (angularFrequencyMeasure (n+1)) (coordinateRealUnitClass i θ hθ hb))=
        (boundedMultiplier (angularFrequencyMeasure 1) (lineRealUnitClass θ hθ hb)).comp
          (adjoint (A.lift i)) := by
  have h := congrArg adjoint (A.coordinateSymbol_lift i θ hθ hb)
  rw [adjoint_comp,adjoint_comp,
    boundedMultiplier_real_adjoint _ _ _ (coordinateRealUnitClass_coeFn i θ hθ hb),
    boundedMultiplier_real_adjoint _ _ _ (lineRealUnitClass_coeFn θ hθ hb)] at h
  exact h

theorem liftedSmoothPositionCommutator_eq_coordinate
    (c : ℝ) (hc : 0<c) (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    liftedSmoothPositionCommutator A A i i
      (lineGaussianClass c hc) (lineGaussianClass c hc) (lineRealUnitClass θ hθ hb) σ=
      (boundedMultiplier (angularFrequencyMeasure (n+1)) (coordinateRealUnitClass i θ hθ hb)).comp
        ((A.lift i).comp ((angularWeightedPositionOperator σ
          (lineGaussianClass c hc) (lineGaussianClass c hc)).comp (adjoint (A.lift i))))-
      ((A.lift i).comp ((angularWeightedPositionOperator σ
        (lineGaussianClass c hc) (lineGaussianClass c hc)).comp (adjoint (A.lift i)))).comp
          (boundedMultiplier (angularFrequencyMeasure (n+1)) (coordinateRealUnitClass i θ hθ hb)) := by
  let T := boundedMultiplier (angularFrequencyMeasure 1) (lineRealUnitClass θ hθ hb)
  let Z := boundedMultiplier (angularFrequencyMeasure (n+1)) (coordinateRealUnitClass i θ hθ hb)
  let G := boundedMultiplier (angularFrequencyMeasure 1) (lineGaussianClass c hc)
  let P := angularPositionOperator σ
  have hZ (f) : Z (A.lift i f)=A.lift i (T f) :=
    congrArg (fun L : Lp ℂ 2 (angularFrequencyMeasure 1) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure (n+1)) => L f) (A.coordinateSymbol_lift i θ hθ hb)
  have hA (f) : adjoint (A.lift i) (Z f)=T (adjoint (A.lift i) f) :=
    congrArg (fun L : Lp ℂ 2 (angularFrequencyMeasure (n+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure 1) => L f) (A.lift_adjoint_coordinateSymbol i θ hθ hb)
  have hTG (f) : T (G f)=G (T f) :=
    congrArg (fun L : Lp ℂ 2 (angularFrequencyMeasure 1) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure 1) => L f) (boundedMultiplier_comp_comm _ _ _)
  apply ContinuousLinearMap.ext
  intro f
  simp only [liftedSmoothPositionCommutator,weightedSmoothPositionCommutator,
    angularWeightedPositionOperator,comp_apply,sub_apply,map_sub]
  rw [lineGaussianMultiplier_adjoint]
  change A.lift i (G (T (P (G (adjoint (A.lift i) f)))))-
    A.lift i (G (P (T (G (adjoint (A.lift i) f)))))=
      Z (A.lift i (G (P (G (adjoint (A.lift i) f)))))-
        A.lift i (G (P (G (adjoint (A.lift i) (Z f)))))
  rw [hZ,hA,hTG,hTG]

end CoordinateSliceWeight
end HighDimPolya

end
end

/-! ## Bounded endpoints on the coordinate lifts

The mass bound follows by domination on every actual transverse slice.
The lift equality is proved on L² representatives.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
set_option backward.isDefEq.respectTransparency false

namespace CoordinateSliceWeight
variable {n : ℕ} (A : CoordinateSliceWeight n) (i : Fin (n+1))
  (a : EndpointUnitMask (n+1))

lemma masked_sq_le (q : Ambient 1 × Ambient n) :
    ‖a.weight ((coordinateFrequencySplit i).symm q)*A.weight q‖^2 ≤ ‖A.weight q‖^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (a.norm_le_one _) (norm_nonneg _)).trans_eq
    (one_mul _)

lemma masked_slice_integrable (s : Ambient 1) :
    Integrable (fun y : Ambient n =>
      ‖a.weight ((coordinateFrequencySplit i).symm (s,y))*A.weight (s,y)‖^2)
        (angularFrequencyMeasure n) := by
  apply (A.slice_integrable s).mono'
  · have hm : Measurable (fun y : Ambient n =>
        a.weight ((coordinateFrequencySplit i).symm (s,y))*A.weight (s,y)) :=
        (a.measurable_weight.comp ((coordinateFrequencySplit i).symm.continuous.measurable.comp
      (measurable_const.prodMk measurable_id))).mul
        (A.measurable_weight.comp (measurable_const.prodMk measurable_id))
    exact hm.aestronglyMeasurable.norm.pow 2
  · exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact A.masked_sq_le i a (s,y)

def masked : CoordinateSliceWeight n where
  weight := fun q => a.weight ((coordinateFrequencySplit i).symm q)*A.weight q
  measurable_weight := (a.measurable_weight.comp
    (coordinateFrequencySplit i).symm.continuous.measurable).mul A.measurable_weight
  bound := A.bound
  bound_nonneg := A.bound_nonneg
  slice_integrable := A.masked_slice_integrable i a
  slice_mass_le := fun s =>
    (integral_mono (A.masked_slice_integrable i a s) (A.slice_integrable s)
      (fun y => A.masked_sq_le i a (s,y))).trans (A.slice_mass_le s)

lemma masked_bound : (A.masked i a).bound=A.bound := rfl

lemma masked_lift :
    (A.masked i a).lift i=a.multiplier.comp (A.lift i) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(A.masked i a).lift_coeFn i f,
    a.multiplier_actual (A.lift i f),A.lift_coeFn i f] with ξ hm ha hA
  change (A.masked i a).lift i f ξ=a.multiplier (A.lift i f) ξ
  rw [hm,ha,hA]
  change (a.weight ((coordinateFrequencySplit i).symm (coordinateFrequencySplit i ξ))*
    A.weight (coordinateFrequencySplit i ξ))*_ = _
  rw [(coordinateFrequencySplit i).symm_apply_apply,mul_assoc]

end CoordinateSliceWeight

theorem liftedSmoothPositionCommutator_masked {n m : ℕ}
    (A : CoordinateSliceWeight n) (B : CoordinateSliceWeight m)
    (i : Fin (n+1)) (j : Fin (m+1))
    (a : EndpointUnitMask (n+1)) (b : EndpointUnitMask (m+1))
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    liftedSmoothPositionCommutator (A.masked i a) (B.masked j b) i j G F Θ σ=
      a.multiplier.comp ((liftedSmoothPositionCommutator A B i j G F Θ σ).comp
        (adjoint b.multiplier)) := by
  simp only [liftedSmoothPositionCommutator,CoordinateSliceWeight.masked_lift,adjoint_comp]
  apply ContinuousLinearMap.ext
  intro f
  rfl

theorem liftedSmoothPositionPrimitive_masked_traceNorm_le {n m : ℕ}
    (A : CoordinateSliceWeight n) (B : CoordinateSliceWeight m)
    (i : Fin (n+1)) (j : Fin (m+1))
    (a : EndpointUnitMask (n+1)) (b : EndpointUnitMask (m+1))
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f)
    (hGM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*G ξ) ⊤ (angularFrequencyMeasure 1))
    (hFM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*F ξ) ⊤ (angularFrequencyMeasure 1))
    (θ : ℝ → ℂ)
    (hθ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] fun ξ => θ (ξ 0))
    (φ : 𝓢(ℝ,ℂ)) (hθd : ∀ s,HasDerivAt θ (φ s) s)
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) (u du : ℝ → ℂ)
    (hσ : (σ : Ambient 1 → ℂ)=ᵐ[volume] fun x => u (x 0))
    (hu : Integrable u) (hd : Integrable du)
    (hderiv : ∀ s,HasDerivAt u (du s) s) :
    extendedTraceNorm (a.multiplier.comp
      ((liftedSmoothPositionCommutator A B i j G F Θ σ).comp (adjoint b.multiplier))) ≤
      ENNReal.ofReal (A.bound*B.bound*
        ((∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖g‖*‖f‖)*(∫ s,‖du s‖)) := by
  rw [← liftedSmoothPositionCommutator_masked]
  exact liftedSmoothPositionPrimitive_traceNorm_le (A.masked i a) (B.masked j b) i j
    G F Θ g f hG hF hGM hFM θ hθ φ hθd σ u du hσ hu hd hderiv

end HighDimPolya

end
end

/-! ## Exponential trace bounds for the smooth position lift

The exact half-line factorization is integrated against the actual
position derivative. No derivative of the exponential is required to
be a Schwartz function.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

lemma weightedHalfLineSymbol_exponential
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure 1)) (a τ : ℝ) :
    weightedHalfLineSymbolCommutator G F (lineExponentialClass τ) a=
      weightedHalfLineExponentialCommutator G F a τ := rfl

theorem liftedSmoothPositionExponential_traceNorm_le {n m : ℕ}
    (A : CoordinateSliceWeight n) (B : CoordinateSliceWeight m)
    (i : Fin (n+1)) (j : Fin (m+1))
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f)
    (τ : ℝ) (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) (u du : ℝ → ℂ)
    (hσ : (σ : Ambient 1 → ℂ)=ᵐ[volume] fun x => u (x 0))
    (hu : Integrable u) (hd : Integrable du)
    (hderiv : ∀ s,HasDerivAt u (du s) s) :
    extendedTraceNorm (liftedSmoothPositionCommutator A B i j G F
      (lineExponentialClass τ) σ) ≤
      ENNReal.ofReal (A.bound*B.bound*(|τ| * ‖g‖*‖f‖)*(∫ a,‖du a‖)) := by
  let C := A.bound*B.bound*(|τ| * ‖g‖*‖f‖)
  have hC : 0 ≤ C := by dsimp [C]; positivity [A.bound_nonneg,B.bound_nonneg]
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro k v hv w hw
  apply ENNReal.ofReal_le_ofReal
  have hint (r : Fin k) := liftedSmoothPosition_halfLine_integrable
    A B i j G F (lineExponentialClass τ) du hd (v r) (w r)
  have hfinite (a : ℝ) :
      (∑ r,‖⟪w r,liftedHalfLineSymbolCommutator A B i j G F
        (lineExponentialClass τ) a (v r)⟫_ℂ‖) ≤ C := by
    have ht := (finite_orthonormal_trace_le _ hv hw).trans
      (liftedHalfLineExponential_traceNorm_le A B i j G F g f hG hF a τ)
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    change (ENNReal.ofReal (∑ r,‖⟪w r,liftedHalfLineSymbolCommutator A B i j G F
      (lineExponentialClass τ) a (v r)⟫_ℂ‖)).toReal ≤ (ENNReal.ofReal C).toReal at hr
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      ENNReal.toReal_ofReal hC] using hr
  calc
    (∑ r,‖⟪w r,liftedSmoothPositionCommutator A B i j G F
        (lineExponentialClass τ) σ (v r)⟫_ℂ‖)
      ≤ ∑ r,∫ a,‖du a*⟪w r,liftedHalfLineSymbolCommutator A B i j G F
        (lineExponentialClass τ) a (v r)⟫_ℂ‖ := by
          apply Finset.sum_le_sum
          intro r _
          rw [liftedSmoothPosition_halfLine_inner A B i j G F
            (lineExponentialClass τ) σ u du hσ hu hd hderiv]
          exact norm_integral_le_integral_norm _
    _=∫ a,∑ r,‖du a*⟪w r,liftedHalfLineSymbolCommutator A B i j G F
      (lineExponentialClass τ) a (v r)⟫_ℂ‖ := by
        rw [integral_finsetSum _ (fun r _ => (hint r).norm)]
    _ ≤ ∫ a,‖du a‖*C := by
      apply integral_mono (integrable_finsetSum _ (fun r _ => (hint r).norm))
        (hd.norm.mul_const C)
      intro a
      simp only [norm_mul,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hfinite a) (norm_nonneg _)
    _=_ := by rw [integral_mul_const]; dsimp only [C]; ring

theorem liftedSmoothPositionExponential_masked_traceNorm_le {n m : ℕ}
    (A : CoordinateSliceWeight n) (B : CoordinateSliceWeight m)
    (i : Fin (n+1)) (j : Fin (m+1))
    (a : EndpointUnitMask (n+1)) (b : EndpointUnitMask (m+1))
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f)
    (τ : ℝ) (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) (u du : ℝ → ℂ)
    (hσ : (σ : Ambient 1 → ℂ)=ᵐ[volume] fun x => u (x 0))
    (hu : Integrable u) (hd : Integrable du)
    (hderiv : ∀ s,HasDerivAt u (du s) s) :
    extendedTraceNorm (a.multiplier.comp
      ((liftedSmoothPositionCommutator A B i j G F (lineExponentialClass τ) σ).comp
        (adjoint b.multiplier))) ≤
      ENNReal.ofReal (A.bound*B.bound*(|τ| * ‖g‖*‖f‖)*(∫ s,‖du s‖)) := by
  rw [← liftedSmoothPositionCommutator_masked]
  exact liftedSmoothPositionExponential_traceNorm_le (A.masked i a) (B.masked j b)
    i j G F g f hG hF τ σ u du hσ hu hd hderiv

end HighDimPolya

end
end

/-! ## Complex coordinate symbols on the original Fourier spaces

The adjoint intertwining is proved with conjugated symbols, without a
self-adjointness assertion for a complex exponential.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false

namespace CoordinateSliceWeight
variable {n : ℕ} (A : CoordinateSliceWeight n) (i : Fin (n+1))
  (Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
  (Ξ : Lp ℂ ⊤ (angularFrequencyMeasure (n+1))) (θ : ℝ → ℂ)
  (hΘ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] fun s => θ (s 0))
  (hΞ : (Ξ : Ambient (n+1) → ℂ)=ᵐ[angularFrequencyMeasure (n+1)] fun ξ => θ (ξ i))

include hΘ hΞ in
theorem complexCoordinateSymbol_lift :
    (boundedMultiplier (angularFrequencyMeasure (n+1)) Ξ).comp (A.lift i)=
      (A.lift i).comp (boundedMultiplier (angularFrequencyMeasure 1) Θ) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hpull := (coordinateFrequencySplit_measurePreserving i).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae
      ((boundedMultiplier_coeFn (angularFrequencyMeasure 1) Θ f).and hΘ))
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure (n+1)) Ξ (A.lift i f),
    hΞ,A.lift_coeFn i f,
    A.lift_coeFn i (boundedMultiplier (angularFrequencyMeasure 1) Θ f),
    hpull] with ξ hout hsymbol hf hline hp
  change boundedMultiplier (angularFrequencyMeasure (n+1)) Ξ (A.lift i f) ξ=
    A.lift i (boundedMultiplier (angularFrequencyMeasure 1) Θ f) ξ
  rw [hout,hsymbol,hf,hline,hp.1,hp.2]
  change θ (ξ i)*(A.weight (coordinateFrequencySplit i ξ)*f (coordinateFrequencySplit i ξ).1)=
    A.weight (coordinateFrequencySplit i ξ)*
      (θ ((coordinateFrequencySplit i ξ).1 0)*f (coordinateFrequencySplit i ξ).1)
  rw [coordinateFrequencySplit_first]
  ring

include hΘ hΞ in
theorem lift_adjoint_complexCoordinateSymbol :
    (adjoint (A.lift i)).comp (boundedMultiplier (angularFrequencyMeasure (n+1)) Ξ)=
      (boundedMultiplier (angularFrequencyMeasure 1) Θ).comp (adjoint (A.lift i)) := by
  have hΘstar : ((star Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1)) : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      fun s => conj (θ (s 0)) := by
    filter_upwards [Lp.coeFn_star Θ,hΘ] with s hs hθs
    exact hs.trans (congrArg conj hθs)
  have hΞstar : ((star Ξ : Lp ℂ ⊤ (angularFrequencyMeasure (n+1))) :
      Ambient (n+1) → ℂ)=ᵐ[angularFrequencyMeasure (n+1)]
      fun ξ => conj (θ (ξ i)) := by
    filter_upwards [Lp.coeFn_star Ξ,hΞ] with ξ hξ hθξ
    exact hξ.trans (congrArg conj hθξ)
  have h := congrArg adjoint
    (A.complexCoordinateSymbol_lift i (star Θ) (star Ξ) (fun s => conj (θ s)) hΘstar hΞstar)
  rw [adjoint_comp,adjoint_comp,boundedMultiplier_adjoint,boundedMultiplier_adjoint,
    star_star,star_star] at h
  exact h

include hΘ hΞ in
theorem liftedSmoothPositionCommutator_eq_complexCoordinate
    (c : ℝ) (hc : 0<c) (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    liftedSmoothPositionCommutator A A i i
      (lineGaussianClass c hc) (lineGaussianClass c hc) Θ σ=
      (boundedMultiplier (angularFrequencyMeasure (n+1)) Ξ).comp
        ((A.lift i).comp ((angularWeightedPositionOperator σ
          (lineGaussianClass c hc) (lineGaussianClass c hc)).comp (adjoint (A.lift i))))-
      ((A.lift i).comp ((angularWeightedPositionOperator σ
        (lineGaussianClass c hc) (lineGaussianClass c hc)).comp (adjoint (A.lift i)))).comp
          (boundedMultiplier (angularFrequencyMeasure (n+1)) Ξ) := by
  let T := boundedMultiplier (angularFrequencyMeasure 1) Θ
  let Z := boundedMultiplier (angularFrequencyMeasure (n+1)) Ξ
  let G := boundedMultiplier (angularFrequencyMeasure 1) (lineGaussianClass c hc)
  let P := angularPositionOperator σ
  have hZ (f) : Z (A.lift i f)=A.lift i (T f) :=
    congrArg (fun L : Lp ℂ 2 (angularFrequencyMeasure 1) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure (n+1)) => L f)
        (A.complexCoordinateSymbol_lift i Θ Ξ θ hΘ hΞ)
  have hA (f) : adjoint (A.lift i) (Z f)=T (adjoint (A.lift i) f) :=
    congrArg (fun L : Lp ℂ 2 (angularFrequencyMeasure (n+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure 1) => L f)
        (A.lift_adjoint_complexCoordinateSymbol i Θ Ξ θ hΘ hΞ)
  have hTG (f) : T (G f)=G (T f) :=
    congrArg (fun L : Lp ℂ 2 (angularFrequencyMeasure 1) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure 1) => L f) (boundedMultiplier_comp_comm _ _ _)
  apply ContinuousLinearMap.ext
  intro f
  simp only [liftedSmoothPositionCommutator,weightedSmoothPositionCommutator,
    angularWeightedPositionOperator,comp_apply,sub_apply,map_sub]
  rw [lineGaussianMultiplier_adjoint]
  change A.lift i (G (T (P (G (adjoint (A.lift i) f)))))-
    A.lift i (G (P (T (G (adjoint (A.lift i) f)))))=
      Z (A.lift i (G (P (G (adjoint (A.lift i) f)))))-
        A.lift i (G (P (G (adjoint (A.lift i) (Z f)))))
  rw [hZ,hA,hTG,hTG]

end CoordinateSliceWeight

def coordinateExponentialMask {d : ℕ} (i : Fin d) (τ : ℝ) : EndpointUnitMask d where
  weight := fun ξ => Complex.exp ((τ*ξ i:ℝ)*Complex.I)
  measurable_weight := (show Continuous (fun ξ : Ambient d =>
    Complex.exp ((τ*ξ i:ℝ)*Complex.I)) from by fun_prop).measurable
  norm_le_one := fun ξ => (Complex.norm_exp_ofReal_mul_I (τ*ξ i)).le

end HighDimPolya

end
end

/-! ## Γ commutators with complex coordinate symbols

The weak transverse identity is on every original L² input and test,
and follows from the previously proved actual Γ position integral.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 8*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (i : Fin ((n+K)+1)) (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/2)
  (Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
  (Ξ : Lp ℂ ⊤ (angularFrequencyMeasure ((n+K)+1))) (θ : ℝ → ℂ)
  (hΘ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] fun s => θ (s 0))
  (hΞ : (Ξ : Ambient ((n+K)+1) → ℂ)=ᵐ[angularFrequencyMeasure ((n+K)+1)]
    fun ξ => θ (ξ i))

def actualShiftComplexSmoothCommutator
    (hglobal : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤) :
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) :=
  let f := sourceShiftMajorantSqrtL2 hK t R M hR hd e he a ha S hS hsum hglobal
  let P := (smoothHeatPositionData Ω hf).fourierProduct f f
  let Z := boundedMultiplier (angularFrequencyMeasure ((n+K)+1)) Ξ
  Z.comp P-P.comp Z

def actualShiftComplexSmoothLineCommutator (y : Ambient (n+K))
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) :=
  let A := actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd
    e he a ha S hS hsum i c hsmall y
  liftedSmoothPositionCommutator A A i i (lineGaussianClass c hc)
    (lineGaussianClass c hc) Θ σ

include hΘ hΞ in
theorem actualShiftComplexSmoothLineCommutator_eq
    (y : Ambient (n+K)) (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    actualShiftComplexSmoothLineCommutator hn hK t R M hR hscale hd e he a ha S hS hsum
      i c hc hsmall Θ y σ=
      (boundedMultiplier (angularFrequencyMeasure ((n+K)+1)) Ξ).comp
        (actualShiftPositionLift hn hK t R M hR hscale hd e he a ha S hS hsum
          i c hc hsmall y σ)-
      (actualShiftPositionLift hn hK t R M hR hscale hd e he a ha S hS hsum
        i c hc hsmall y σ).comp
          (boundedMultiplier (angularFrequencyMeasure ((n+K)+1)) Ξ) :=
  (actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd
    e he a ha S hS hsum i c hsmall y).liftedSmoothPositionCommutator_eq_complexCoordinate
      i Θ Ξ θ hΘ hΞ c hc σ

include hΘ hΞ in
theorem actualShiftComplexSmoothLineCommutator_inner_integrable
    (hglobal : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤)
    (u v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))) :
    Integrable (fun y : Ambient (n+K) =>
      ⟪v,actualShiftComplexSmoothLineCommutator hn hK t R M hR hscale hd e he a ha S hS hsum
        i c hc hsmall Θ y (smoothHeatLineClass Ω hf i y) u⟫_ℂ) := by
  let Z := boundedMultiplier (angularFrequencyMeasure ((n+K)+1)) Ξ
  have h₁ := actualShiftPositionLift_inner_integrable hn hK t R M hR hscale hd e he a ha
    S hS hsum i c hc hsmall hglobal Ω hf u (adjoint Z v)
  have h₂ := actualShiftPositionLift_inner_integrable hn hK t R M hR hscale hd e he a ha
    S hS hsum i c hc hsmall hglobal Ω hf (Z u) v
  apply (h₁.sub h₂).congr
  exact Filter.Eventually.of_forall fun y => by
    change ⟪adjoint Z v,actualShiftPositionLift hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hc hsmall y (smoothHeatLineClass Ω hf i y) u⟫_ℂ-
      ⟪v,actualShiftPositionLift hn hK t R M hR hscale hd e he a ha
        S hS hsum i c hc hsmall y (smoothHeatLineClass Ω hf i y) (Z u)⟫_ℂ=
      ⟪v,actualShiftComplexSmoothLineCommutator hn hK t R M hR hscale hd e he a ha
        S hS hsum i c hc hsmall Θ y (smoothHeatLineClass Ω hf i y) u⟫_ℂ
    rw [actualShiftComplexSmoothLineCommutator_eq hn hK t R M hR hscale hd e he
      a ha S hS hsum i c hc hsmall Θ Ξ θ hΘ hΞ,sub_apply,comp_apply,comp_apply,
      inner_sub_right,adjoint_inner_left Z]

include hΘ hΞ in
theorem actualShiftComplexSmoothCommutator_transverse_inner
    (hglobal : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤)
    (u v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))) :
    ⟪v,actualShiftComplexSmoothCommutator hK t R M hR hd e he a ha S hS hsum Ξ
      hglobal Ω hf u⟫_ℂ=
      ∫ y : Ambient (n+K),
        ⟪v,actualShiftComplexSmoothLineCommutator hn hK t R M hR hscale hd e he a ha S hS hsum
          i c hc hsmall Θ y (smoothHeatLineClass Ω hf i y) u⟫_ℂ := by
  let Z := boundedMultiplier (angularFrequencyMeasure ((n+K)+1)) Ξ
  rw [actualShiftComplexSmoothCommutator,sub_apply,comp_apply,comp_apply,inner_sub_right,
    ← adjoint_inner_left,
    actualShiftSmoothPosition_transverse_integral hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hc hsmall hglobal Ω hf,
    actualShiftSmoothPosition_transverse_integral hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hc hsmall hglobal Ω hf]
  rw [← integral_sub
    (actualShiftPositionLift_inner_integrable hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hc hsmall hglobal Ω hf u (adjoint Z v))
    (actualShiftPositionLift_inner_integrable hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hc hsmall hglobal Ω hf (Z u) v)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change ⟪adjoint Z v,actualShiftPositionLift hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hc hsmall y (smoothHeatLineClass Ω hf i y) u⟫_ℂ-
      ⟪v,actualShiftPositionLift hn hK t R M hR hscale hd e he a ha
        S hS hsum i c hc hsmall y (smoothHeatLineClass Ω hf i y) (Z u)⟫_ℂ=
      ⟪v,actualShiftComplexSmoothLineCommutator hn hK t R M hR hscale hd e he a ha
        S hS hsum i c hc hsmall Θ y (smoothHeatLineClass Ω hf i y) u⟫_ℂ
    rw [actualShiftComplexSmoothLineCommutator_eq hn hK t R M hR hscale hd e he
      a ha S hS hsum i c hc hsmall Θ Ξ θ hΘ hΞ,sub_apply,comp_apply,comp_apply,
      inner_sub_right,adjoint_inner_left Z]

end HighDimPolya

end
end
