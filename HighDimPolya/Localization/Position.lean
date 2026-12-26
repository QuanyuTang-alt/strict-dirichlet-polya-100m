/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Duhamel
import Mathlib.Tactic

/-! # Position compressions and half-line factors -/

/-! ## The Plancherel adjoint on integrable frequency classes

The inverse integral is identified with the adjoint on L¹∩L²
by compact smooth tests.  No inverse or representing operator is chosen.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped SchwartzMap InnerProductSpace ComplexConjugate ContDiff
set_option backward.isDefEq.respectTransparency false

def angularInverseIntegral {d : ℕ} (f : Ambient d → ℂ) (x : Ambient d) : ℂ :=
  ∫ ξ,planeWave ξ x*f ξ ∂angularFrequencyMeasure d

lemma angularInverseIntegral_continuous {d : ℕ} {f : Ambient d → ℂ}
    (hf : Integrable f (angularFrequencyMeasure d)) :
    Continuous (angularInverseIntegral f) := by
  apply continuous_of_dominated (bound := fun ξ => ‖f ξ‖)
  · intro x
    exact (hf.bdd_mul (show Continuous (fun ξ : Ambient d => planeWave ξ x) from by
      unfold planeWave; fun_prop).aestronglyMeasurable (c := 1)
        (Filter.Eventually.of_forall fun ξ => (planeWave_norm ξ x).le)).aestronglyMeasurable
  · intro x
    exact Filter.Eventually.of_forall fun ξ => by rw [norm_mul,planeWave_norm,one_mul]
  · exact hf.norm
  · exact Filter.Eventually.of_forall fun ξ => by unfold planeWave; fun_prop

set_option maxHeartbeats 1000000 in
lemma angularInverseIntegral_real_test {d : ℕ}
    (f : Lp ℂ 2 (angularFrequencyMeasure d))
    (hf : Integrable (f : Ambient d → ℂ) (angularFrequencyMeasure d))
    (g : Ambient d → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (∫ x,(g x:ℂ)*(adjoint (angularFourierL2 d).toContinuousLinearMap f) x)=
      ∫ x,(g x:ℂ)*angularInverseIntegral (f : Ambient d → ℂ) x := by
  let φ : 𝓢(Ambient d, ℂ) :=
    (hgc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
  have hφ (x : Ambient d) : φ x=(g x:ℂ) := rfl
  have hgi : Integrable (fun x => (g x:ℂ)) := by
    exact Complex.ofRealCLM.integrable_comp (hg.continuous.integrable_of_hasCompactSupport hgc)
  let F : Ambient d → Ambient d → ℂ := fun x ξ =>
    (g x:ℂ)*(planeWave ξ x*f ξ)
  have hF : Integrable (Function.uncurry F) (volume.prod (angularFrequencyMeasure d)) := by
    have hh := hgi.mul_prod hf
    have hp : Continuous (fun p : Ambient d × Ambient d => planeWave p.2 p.1) := by
      unfold planeWave
      fun_prop
    convert! hh.mul_bdd hp.aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun p => (planeWave_norm _ _).le) using 1
    ext p
    dsimp only [F,Function.uncurry]
    ring
  have hleft :
      (∫ x,(g x:ℂ)*(adjoint (angularFourierL2 d).toContinuousLinearMap f) x)=
        ⟪φ.toLp 2,adjoint (angularFourierL2 d).toContinuousLinearMap f⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [φ.coeFn_toLp (p := 2) two_ne_zero volume] with x hx
    rw [hx,hφ,RCLike.inner_apply',Complex.conj_ofReal]
  rw [hleft,adjoint_inner_right,L2.inner_def]
  have hfour :
      (∫ ξ,⟪angularFourierL2 d (φ.toLp 2) ξ,f ξ⟫_ℂ ∂angularFrequencyMeasure d)=
        ∫ ξ,conj (angularFourier φ ξ)*f ξ ∂angularFrequencyMeasure d := by
    apply integral_congr_ae
    filter_upwards [angularFourierL2_coeFn_schwartz φ] with ξ hξ
    rw [hξ,RCLike.inner_apply']
  change (∫ ξ,⟪angularFourierL2 d (φ.toLp 2) ξ,f ξ⟫_ℂ
    ∂angularFrequencyMeasure d)=_
  rw [hfour]
  have hinner (ξ : Ambient d) :
      conj (angularFourier φ ξ)*f ξ=∫ x,F x ξ := by
    rw [angularFourier,← integral_conj,← integral_mul_const]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [hφ]
      simp only [map_mul,← Complex.exp_conj,Complex.conj_ofReal,
        map_neg,Complex.conj_I,mul_neg,neg_neg]
      dsimp only [F]
      rw [planeWave]
      ring
  simp_rw [hinner]
  rw [← integral_integral_swap hF]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only [angularInverseIntegral,F]
    rw [← integral_const_mul]

/-- The adjoint agrees a.e. with the inverse integral on every L¹∩L² class. -/
theorem angularFourierL2_adjoint_coeFn_of_integrable {d : ℕ}
    (f : Lp ℂ 2 (angularFrequencyMeasure d))
    (hf : Integrable (f : Ambient d → ℂ) (angularFrequencyMeasure d)) :
    (adjoint (angularFourierL2 d).toContinuousLinearMap f : Ambient d → ℂ)=ᵐ[volume]
      angularInverseIntegral (f : Ambient d → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (adjoint (angularFourierL2 d).toContinuousLinearMap f)).locallyIntegrable
      (by norm_num))
    (angularInverseIntegral_continuous hf).locallyIntegrable
  intro g hg hgc
  simpa only [Complex.real_smul,smul_eq_mul] using
    angularInverseIntegral_real_test f hf g hg hgc

end HighDimPolya

end
end

/-! ## Position multipliers and arbitrary measurable Fourier supports

The support need not have finite measure.  The Fourier projection is
proved equal to conjugation of its literal position indicator. Weighted
bilinear identities use the Plancherel adjoint.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ComplexConjugate ENNReal
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [MeasurableSpace X]

def positionIndicatorClass (μ : Measure X) {s : Set X} (hs : MeasurableSet s) :
    Lp ℂ ⊤ μ :=
  (memLp_top_of_bound (measurable_const.indicator hs).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ s <;> simp [hx])).toLp (s.indicator (fun _ => (1:ℂ)))

lemma positionIndicatorClass_coeFn (μ : Measure X) {s : Set X} (hs : MeasurableSet s) :
    (positionIndicatorClass μ hs : X → ℂ)=ᵐ[μ] s.indicator (fun _ => (1:ℂ)) :=
  MemLp.coeFn_toLp _

/-- The adjoint of the zero extension, without a finite-volume premise. -/
theorem zeroExtendL2_adjoint_eq_restrict (μ : Measure X) {s : Set X}
    (hs : MeasurableSet s) :
    adjoint (zeroExtendL2 (μ := μ) hs).toContinuousLinearMap=
      LpToLpRestrictCLM X ℂ ℂ μ 2 s := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [adjoint_inner_right,L2.inner_def,L2.inner_def]
  calc (∫ x,⟪zeroExtendL2 hs u x,v x⟫_ℂ ∂μ)=
      ∫ x,s.indicator (fun x => ⟪u x,v x⟫_ℂ) x ∂μ := by
        apply integral_congr_ae
        filter_upwards [zeroExtendL2_coeFn hs u] with x hx
        rw [hx]
        by_cases hm : x ∈ s <;> simp [hm]
    _=∫ x in s,⟪u x,v x⟫_ℂ ∂μ := integral_indicator hs
    _=∫ x in s,⟪u x,LpToLpRestrictCLM X ℂ ℂ μ 2 s v x⟫_ℂ ∂μ := by
        apply integral_congr_ae
        filter_upwards [LpToLpRestrictCLM_coeFn ℂ s v] with x hx
        rw [hx]

theorem zeroExtendL2_projection_eq_indicator (μ : Measure X) {s : Set X}
    (hs : MeasurableSet s) :
    (zeroExtendL2 (μ := μ) hs).toContinuousLinearMap.comp
      (adjoint (zeroExtendL2 (μ := μ) hs).toContinuousLinearMap)=
        boundedMultiplier μ (positionIndicatorClass μ hs) := by
  rw [zeroExtendL2_adjoint_eq_restrict]
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [zeroExtendL2_coeFn hs (LpToLpRestrictCLM X ℂ ℂ μ 2 s v),
    (ae_restrict_iff' hs).1 (LpToLpRestrictCLM_coeFn ℂ s v),
    boundedMultiplier_coeFn μ (positionIndicatorClass μ hs) v,
    positionIndicatorClass_coeFn μ hs] with x hz hr hm hi
  change zeroExtendL2 hs (LpToLpRestrictCLM X ℂ ℂ μ 2 s v) x=
    boundedMultiplier μ (positionIndicatorClass μ hs) v x
  rw [hz,hm,hi]
  by_cases hx : x ∈ s <;> simp [hx,hr]

def angularPositionOperator {d : ℕ} (σ : Lp ℂ ⊤ (volume : Measure (Ambient d))) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (angularFourierL2 d).toContinuousLinearMap.comp
    ((boundedMultiplier volume σ).comp (adjoint (angularFourierL2 d).toContinuousLinearMap))

/-- This is the previously defined actual support projection. -/
theorem domainFourierProjection_eq_positionOperator {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) :
    domainFourierProjection hs=angularPositionOperator (positionIndicatorClass volume hs) := by
  let U := (angularFourierL2 d).toContinuousLinearMap
  let Z := (zeroExtendL2 (μ := volume) hs).toContinuousLinearMap
  change (U.comp Z).comp (adjoint (U.comp Z))=
    U.comp ((boundedMultiplier volume (positionIndicatorClass volume hs)).comp (adjoint U))
  rw [adjoint_comp,comp_assoc,← comp_assoc Z,
    zeroExtendL2_projection_eq_indicator]

def angularWeightedPositionOperator {d : ℕ}
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient d)))
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (adjoint (boundedMultiplier (angularFrequencyMeasure d) G)).comp
    ((angularPositionOperator σ).comp (boundedMultiplier (angularFrequencyMeasure d) F))

lemma boundedMultiplier_weight_integrable {d : ℕ}
    (F : Lp ℂ ⊤ (angularFrequencyMeasure d)) (f u : Lp ℂ 2 (angularFrequencyMeasure d))
    (hF : (F : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] f) :
    Integrable (boundedMultiplier (angularFrequencyMeasure d) F u : Ambient d → ℂ)
      (angularFrequencyMeasure d) := by
  apply ((Lp.memLp f).integrable_mul (Lp.memLp u)).congr
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) F u,hF] with ξ hξ hFξ
  rw [hξ,hFξ]
  rfl

set_option maxHeartbeats 800000 in
theorem angularWeightedPositionOperator_inner {d : ℕ}
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient d)))
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (g f : Lp ℂ 2 (angularFrequencyMeasure d))
    (hG : (G : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] g)
    (hF : (F : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] f)
    (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ⟪v,angularWeightedPositionOperator σ G F u⟫_ℂ=
      ∫ x,conj (angularInverseIntegral (fun ξ => g ξ*v ξ) x)*
        (σ x*angularInverseIntegral (fun ξ => f ξ*u ξ) x) := by
  let BF := boundedMultiplier (angularFrequencyMeasure d) F
  let BG := boundedMultiplier (angularFrequencyMeasure d) G
  have hf := angularFourierL2_adjoint_coeFn_of_integrable (BF u)
    (boundedMultiplier_weight_integrable F f u hF)
  have hg := angularFourierL2_adjoint_coeFn_of_integrable (BG v)
    (boundedMultiplier_weight_integrable G g v hG)
  have hfu : (BF u : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] fun ξ => f ξ*u ξ := by
    filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) F u,hF] with ξ hx hy
    rw [hx,hy]
  have hgv : (BG v : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] fun ξ => g ξ*v ξ := by
    filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) G v,hG] with ξ hx hy
    rw [hx,hy]
  rw [angularWeightedPositionOperator,comp_apply,adjoint_inner_right,
    angularPositionOperator,comp_apply,comp_apply,← adjoint_inner_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg,boundedMultiplier_coeFn volume σ
    (adjoint (angularFourierL2 d).toContinuousLinearMap (BF u))] with x hfx hgx hσx
  change ⟪adjoint (angularFourierL2 d).toContinuousLinearMap (BG v) x,
    boundedMultiplier volume σ (adjoint (angularFourierL2 d).toContinuousLinearMap (BF u)) x⟫_ℂ=_
  rw [hσx,hfx,hgx,RCLike.inner_apply']
  have hiF : angularInverseIntegral (BF u : Ambient d → ℂ) x=
      angularInverseIntegral (fun ξ => f ξ*u ξ) x := by
    apply integral_congr_ae
    exact hfu.mono fun ξ hξ => by dsimp only; rw [hξ]
  have hiG : angularInverseIntegral (BG v : Ambient d → ℂ) x=
      angularInverseIntegral (fun ξ => g ξ*v ξ) x := by
    apply integral_congr_ae
    exact hgv.mono fun ξ hξ => by dsimp only; rw [hξ]
  rw [hiF,hiG]

end HighDimPolya

end
end

/-! ## The extended trace norm by finite orthonormal tests

This is the standard variational definition of the Schatten one norm:
the supremum of sums of absolute matrix coefficients on two finite
orthonormal families. The value may be infinite. No basis, factorization,
or choice of a representing operator enters its definition.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal Classical
set_option backward.isDefEq.respectTransparency false

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Canonical extended trace norm, including non-trace-class operators. -/
def extendedTraceNorm (T : H →L[ℂ] G) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → H) (_ : Orthonormal ℂ u)
    (v : Fin n → G) (_ : Orthonormal ℂ v),
      ENNReal.ofReal (∑ i,‖⟪v i,T (u i)⟫_ℂ‖)

lemma finite_orthonormal_trace_le (T : H →L[ℂ] G) {n : ℕ}
    {u : Fin n → H} (hu : Orthonormal ℂ u)
    {v : Fin n → G} (hv : Orthonormal ℂ v) :
    ENNReal.ofReal (∑ i,‖⟪v i,T (u i)⟫_ℂ‖)≤extendedTraceNorm T := by
  exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le hu
    (le_iSup_of_le v (le_iSup_of_le hv le_rfl))))

lemma extendedTraceNorm_le_iff (T : H →L[ℂ] G) (C : ℝ≥0∞) :
    extendedTraceNorm T≤C ↔
      ∀ (n : ℕ) (u : Fin n → H),Orthonormal ℂ u →
        ∀ (v : Fin n → G),Orthonormal ℂ v →
          ENNReal.ofReal (∑ i,‖⟪v i,T (u i)⟫_ℂ‖)≤C := by
  simp only [extendedTraceNorm,iSup_le_iff]

lemma extendedTraceNorm_zero : extendedTraceNorm (0 : H →L[ℂ] G)=0 := by
  simp [extendedTraceNorm]

lemma extendedTraceNorm_neg (T : H →L[ℂ] G) :
    extendedTraceNorm (-T)=extendedTraceNorm T := by
  simp only [extendedTraceNorm,neg_apply,inner_neg_right,norm_neg]

lemma extendedTraceNorm_add_le (S T : H →L[ℂ] G) :
    extendedTraceNorm (S+T)≤extendedTraceNorm S+extendedTraceNorm T := by
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro n u hu v hv
  calc ENNReal.ofReal (∑ i,‖⟪v i,(S+T) (u i)⟫_ℂ‖)
      ≤ENNReal.ofReal ((∑ i,‖⟪v i,S (u i)⟫_ℂ‖)+
        ∑ i,‖⟪v i,T (u i)⟫_ℂ‖) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun i _ => by
            rw [add_apply,inner_add_right]
            exact norm_add_le _ _)
    _=ENNReal.ofReal (∑ i,‖⟪v i,S (u i)⟫_ℂ‖)+
        ENNReal.ofReal (∑ i,‖⟪v i,T (u i)⟫_ℂ‖) := by
          rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => norm_nonneg _)
            (Finset.sum_nonneg fun i _ => norm_nonneg _)]
    _≤extendedTraceNorm S+extendedTraceNorm T :=
      add_le_add (finite_orthonormal_trace_le S hu hv) (finite_orthonormal_trace_le T hu hv)

lemma extendedTraceNorm_sub_le (S T : H →L[ℂ] G) :
    extendedTraceNorm (S-T)≤extendedTraceNorm S+extendedTraceNorm T := by
  simpa only [sub_eq_add_neg,extendedTraceNorm_neg] using extendedTraceNorm_add_le S (-T)

lemma extendedTraceNorm_sum_le {ι : Type*} (s : Finset ι) (T : ι → H →L[ℂ] G) :
    extendedTraceNorm (∑ i ∈ s,T i)≤∑ i ∈ s,extendedTraceNorm (T i) := by
  induction s using Finset.induction_on with
  | empty => simp [extendedTraceNorm_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (extendedTraceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- A finite trace norm is a property of the bounded operator. -/
def IsTraceClass (T : H →L[ℂ] G) : Prop := extendedTraceNorm T<⊤

lemma orthonormal_inner_product_sum_le {n : ℕ} {u : Fin n → H}
    (hu : Orthonormal ℂ u) {v : Fin n → G} (hv : Orthonormal ℂ v)
    (x : H) (y : G) :
    (∑ i,‖⟪x,u i⟫_ℂ‖*‖⟪y,v i⟫_ℂ‖)≤‖x‖*‖y‖ := by
  have hx : (∑ i,‖⟪x,u i⟫_ℂ‖^2)≤‖x‖^2 := by
    simpa only [Finset.mem_univ,ite_true,Finset.sum_const_zero, norm_inner_symm] using
      hu.sum_inner_products_le (s := Finset.univ) x
  have hy : (∑ i,‖⟪y,v i⟫_ℂ‖^2)≤‖y‖^2 := by
    simpa only [Finset.mem_univ,ite_true,Finset.sum_const_zero, norm_inner_symm] using
      hv.sum_inner_products_le (s := Finset.univ) y
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ‖⟪x,u i⟫_ℂ‖) (fun i => ‖⟪y,v i⟫_ℂ‖)
  have hprod := mul_le_mul hx hy
    (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (sq_nonneg ‖x‖)
  rw [← mul_pow] at hprod
  exact (sq_le_sq₀
    (Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp (hh.trans hprod)

end HighDimPolya

end
end

/-! ## Two-kernel factorization and its trace norm

The finite orthonormal test is bounded before integration. Bessel's
inequality supplies both factors without a dimension or row-count loss.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Classical
set_option backward.isDefEq.respectTransparency false

variable {X H G : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def kernelFactorProduct (μ : Measure X) (h : X → G) (hh : MemLp h 2 μ)
    (k : X → H) (hk : MemLp k 2 μ) (σ : Lp ℂ ⊤ μ) : H →L[ℂ] G :=
  (adjoint (l2KernelEvaluation μ h hh)).comp
    ((boundedMultiplier μ σ).comp (l2KernelEvaluation μ k hk))

omit [CompleteSpace H] in
/-- Exact bilinear identity for the factorized operator. -/
theorem kernelFactorProduct_inner (μ : Measure X) (h : X → G) (hh : MemLp h 2 μ)
    (k : X → H) (hk : MemLp k 2 μ) (σ : Lp ℂ ⊤ μ) (u : H) (v : G) :
    ⟪v,kernelFactorProduct μ h hh k hk σ u⟫_ℂ=
      ∫ x,starRingEnd ℂ (⟪h x,v⟫_ℂ)*(σ x*⟪k x,u⟫_ℂ) ∂μ := by
  rw [kernelFactorProduct,comp_apply,adjoint_inner_right,comp_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l2KernelEvaluation_coeFn μ h hh v,
    l2KernelEvaluation_coeFn μ k hk u,
    boundedMultiplier_coeFn μ σ (l2KernelEvaluation μ k hk u)]
    with x hv hu hσ
  rw [hσ,hv,hu]
  exact RCLike.inner_apply' _ _

omit [CompleteSpace H] [CompleteSpace G] in
lemma kernelFactorProduct_integrable (μ : Measure X) (h : X → G) (hh : MemLp h 2 μ)
    (k : X → H) (hk : MemLp k 2 μ) (σ : Lp ℂ ⊤ μ) (u : H) (v : G) :
    Integrable (fun x => starRingEnd ℂ (⟪h x,v⟫_ℂ)*(σ x*⟪k x,u⟫_ℂ)) μ := by
  apply (L2.integrable_inner (l2KernelEvaluation μ h hh v)
    (boundedMultiplier μ σ (l2KernelEvaluation μ k hk u))).congr
  filter_upwards [l2KernelEvaluation_coeFn μ h hh v,
    l2KernelEvaluation_coeFn μ k hk u,
    boundedMultiplier_coeFn μ σ (l2KernelEvaluation μ k hk u)]
    with x hv hu hσ
  rw [hσ,hv,hu]
  exact RCLike.inner_apply' _ _

omit [InnerProductSpace ℂ H] [CompleteSpace H] [InnerProductSpace ℂ G] [CompleteSpace G] in
lemma memLp_norm_product_integrable (μ : Measure X) (h : X → G) (hh : MemLp h 2 μ)
    (k : X → H) (hk : MemLp k 2 μ) :
    Integrable (fun x => ‖h x‖*‖k x‖) μ := by
  exact hh.norm.integrable_mul hk.norm

omit [CompleteSpace H] in
/-- The standard extended trace norm of the kernel product.
The multiplier has modulus at most one; no trace estimate is a premise. -/
theorem kernelFactorProduct_traceNorm_le (μ : Measure X)
    (h : X → G) (hh : MemLp h 2 μ) (k : X → H) (hk : MemLp k 2 μ)
    (σ : Lp ℂ ⊤ μ) (hσ : ∀ᵐ x ∂μ,‖σ x‖≤1) :
    extendedTraceNorm (kernelFactorProduct μ h hh k hk σ)≤
      ENNReal.ofReal (∫ x,‖h x‖*‖k x‖ ∂μ) := by
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro n u hu v hv
  apply ENNReal.ofReal_le_ofReal
  have hi (i : Fin n) := kernelFactorProduct_integrable μ h hh k hk σ (u i) (v i)
  have hint := memLp_norm_product_integrable μ h hh k hk
  calc (∑ i,‖⟪v i,kernelFactorProduct μ h hh k hk σ (u i)⟫_ℂ‖)
      ≤∑ i,∫ x,‖starRingEnd ℂ (⟪h x,v i⟫_ℂ)*(σ x*⟪k x,u i⟫_ℂ)‖ ∂μ := by
        apply Finset.sum_le_sum
        intro i _
        rw [kernelFactorProduct_inner]
        exact norm_integral_le_integral_norm _
    _=∫ x,∑ i,‖starRingEnd ℂ (⟪h x,v i⟫_ℂ)*(σ x*⟪k x,u i⟫_ℂ)‖ ∂μ := by
        rw [integral_finsetSum _ (fun i _ => (hi i).norm)]
    _≤∫ x,‖h x‖*‖k x‖ ∂μ := by
        apply integral_mono_ae (integrable_finsetSum _ (fun i _ => (hi i).norm)) hint
        filter_upwards [hσ] with x hx
        calc (∑ i,‖starRingEnd ℂ (⟪h x,v i⟫_ℂ)*(σ x*⟪k x,u i⟫_ℂ)‖)
            ≤∑ i,‖⟪k x,u i⟫_ℂ‖*‖⟪h x,v i⟫_ℂ‖ := by
              apply Finset.sum_le_sum
              intro i _
              simp only [norm_mul,RCLike.norm_conj]
              have hs := mul_le_mul_of_nonneg_right hx (norm_nonneg ⟪k x,u i⟫_ℂ)
              rw [one_mul] at hs
              exact (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans_eq (mul_comm _ _)
          _≤‖k x‖*‖h x‖ := orthonormal_inner_product_sum_le hu hv _ _
          _=‖h x‖*‖k x‖ := mul_comm _ _

omit [CompleteSpace H] in
theorem kernelFactorProduct_isTraceClass (μ : Measure X)
    (h : X → G) (hh : MemLp h 2 μ) (k : X → H) (hk : MemLp k 2 μ)
    (σ : Lp ℂ ⊤ μ) (hσ : ∀ᵐ x ∂μ,‖σ x‖≤1) :
    IsTraceClass (kernelFactorProduct μ h hh k hk σ) :=
  (kernelFactorProduct_traceNorm_le μ h hh k hk σ hσ).trans_lt ENNReal.ofReal_lt_top

end HighDimPolya

end
end

/-! ## Weighted inverse Fourier phase rows on the frequency L²

The rows are defined on the whole angular-frequency space, with its
`(2 pi)^(-d)` measure. Their norm is the weight norm, independently
of position. The position parameter need not lie in a bounded set.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal Topology Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}

def weightedFourierPhaseFunction (f : Lp ℂ 2 (angularFrequencyMeasure d))
    (x ξ : Ambient d) : ℂ := conj (f ξ)*conj (planeWave ξ x)

lemma weightedFourierPhaseFunction_norm (f : Lp ℂ 2 (angularFrequencyMeasure d))
    (x ξ : Ambient d) :
    ‖weightedFourierPhaseFunction f x ξ‖=‖f ξ‖ := by
  simp only [weightedFourierPhaseFunction,norm_mul,Complex.norm_conj,planeWave_norm,mul_one]

lemma weightedFourierPhaseFunction_memLp (f : Lp ℂ 2 (angularFrequencyMeasure d))
    (x : Ambient d) : MemLp (weightedFourierPhaseFunction f x) 2
      (angularFrequencyMeasure d) := by
  apply (Lp.memLp f).norm.mono'
    ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).mul
      (show Continuous (fun ξ : Ambient d => conj (planeWave ξ x)) from by
        unfold planeWave; fun_prop).aestronglyMeasurable)
  exact Eventually.of_forall (fun ξ => (weightedFourierPhaseFunction_norm f x ξ).le)

def weightedFourierPhaseRow (f : Lp ℂ 2 (angularFrequencyMeasure d))
    (x : Ambient d) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  (weightedFourierPhaseFunction_memLp f x).toLp (weightedFourierPhaseFunction f x)

lemma weightedFourierPhaseRow_coeFn (f : Lp ℂ 2 (angularFrequencyMeasure d))
    (x : Ambient d) :
    (weightedFourierPhaseRow f x : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      weightedFourierPhaseFunction f x := MemLp.coeFn_toLp _

lemma weightedFourierPhaseRow_norm (f : Lp ℂ 2 (angularFrequencyMeasure d))
    (x : Ambient d) : ‖weightedFourierPhaseRow f x‖=‖f‖ := by
  have he : ‖weightedFourierPhaseRow f x‖^2=‖f‖^2 := by
    rw [sq_norm_L2_eq_integral,sq_norm_L2_eq_integral]
    apply integral_congr_ae
    filter_upwards [weightedFourierPhaseRow_coeFn f x] with ξ hξ
    rw [hξ,weightedFourierPhaseFunction_norm]
  nlinarith only [he,norm_nonneg (weightedFourierPhaseRow f x),norm_nonneg f]

lemma weightedFourierPhaseRow_inner (f u : Lp ℂ 2 (angularFrequencyMeasure d))
    (x : Ambient d) :
    ⟪weightedFourierPhaseRow f x,u⟫_ℂ=
      ∫ ξ,f ξ*planeWave ξ x*u ξ ∂angularFrequencyMeasure d := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weightedFourierPhaseRow_coeFn f x] with ξ hξ
  rw [hξ,RCLike.inner_apply',weightedFourierPhaseFunction,map_mul,
    Complex.conj_conj,Complex.conj_conj]

lemma weightedFourierPhaseRow_continuous (f : Lp ℂ 2 (angularFrequencyMeasure d)) :
    Continuous (weightedFourierPhaseRow f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have he (y : Ambient d) : ‖weightedFourierPhaseRow f y-weightedFourierPhaseRow f x‖=
      Real.sqrt (∫ ξ,‖weightedFourierPhaseFunction f y ξ-
        weightedFourierPhaseFunction f x ξ‖^2 ∂angularFrequencyMeasure d) := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (weightedFourierPhaseRow f y) (weightedFourierPhaseRow f x),
      weightedFourierPhaseRow_coeFn f y,weightedFourierPhaseRow_coeFn f x]
      with ξ hsub hy hx
    rw [inner_self_eq_norm_sq,hsub]
    simp only [Pi.sub_apply]
    rw [hy,hx]
  simp_rw [he]
  have ht : Tendsto (fun y : Ambient d => ∫ ξ,
      ‖weightedFourierPhaseFunction f y ξ-weightedFourierPhaseFunction f x ξ‖^2
        ∂angularFrequencyMeasure d) (𝓝 x) (𝓝 (0:ℝ)) := by
    have hi := ((Lp.memLp f).integrable_norm_pow (by decide : (2:ℕ)≠0)).const_mul 4
    have hh := tendsto_integral_filter_of_dominated_convergence
      (μ := angularFrequencyMeasure d)
      (F := fun y : Ambient d => fun ξ => ‖weightedFourierPhaseFunction f y ξ-
        weightedFourierPhaseFunction f x ξ‖^2) (f := fun _ => (0:ℝ))
      (fun ξ => 4*‖f ξ‖^2)
      (Eventually.of_forall (fun y =>
        ((weightedFourierPhaseFunction_memLp f y).aestronglyMeasurable.sub
          (weightedFourierPhaseFunction_memLp f x).aestronglyMeasurable).norm.pow 2))
      (Eventually.of_forall fun y => Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hn := norm_sub_le (weightedFourierPhaseFunction f y ξ)
          (weightedFourierPhaseFunction f x ξ)
        rw [weightedFourierPhaseFunction_norm,weightedFourierPhaseFunction_norm] at hn
        nlinarith only [hn,norm_nonneg (weightedFourierPhaseFunction f y ξ-
          weightedFourierPhaseFunction f x ξ),norm_nonneg (f ξ)])
      hi (Eventually.of_forall fun ξ => by
        have hc : Continuous (fun y : Ambient d => weightedFourierPhaseFunction f y ξ) := by
          unfold weightedFourierPhaseFunction planeWave
          fun_prop
        simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using
          ((hc.continuousAt (x := x)).sub_const (weightedFourierPhaseFunction f x ξ)).norm.pow 2)
    simpa only [integral_zero] using hh
  simpa only [Real.sqrt_zero] using ht.sqrt

lemma weightedFourierPhaseRow_memLp (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (f : Lp ℂ 2 (angularFrequencyMeasure d)) :
    MemLp (weightedFourierPhaseRow f) 2 μ :=
  MemLp.of_bound (weightedFourierPhaseRow_continuous f).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun x => (weightedFourierPhaseRow_norm f x).le)

end HighDimPolya

end
end

/-! ## An explicit nuclear factor for a half-line exponential commutator

The parameter integral is over the interval [0,1].  The two
maps take values in actual one-dimensional angular-frequency L².
This module proves the trace bound and divided-difference formula for
this factor; agreement with the half-line projection is proved separately.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def linePoint (s : ℝ) : Ambient 1 := WithLp.toLp 2 fun _ => s

lemma continuous_linePoint : Continuous linePoint := by
  exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

lemma inner_linePoint (ξ : Ambient 1) (s : ℝ) :
    ⟪ξ,linePoint s⟫_ℝ=ξ 0*s := by
  simp [linePoint,PiLp.inner_apply,RCLike.inner_apply,mul_comm]

def halfLineParameterMeasure : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsFiniteMeasure halfLineParameterMeasure := by
  unfold halfLineParameterMeasure
  infer_instance

lemma halfLineParameterMeasure_real_univ :
    halfLineParameterMeasure.real Set.univ=1 := by
  simp [halfLineParameterMeasure,Measure.real]

def exponentialHalfLineLeft (g : Lp ℂ 2 (angularFrequencyMeasure 1))
    (a τ u : ℝ) : Lp ℂ 2 (angularFrequencyMeasure 1) :=
  (τ:ℂ) • weightedFourierPhaseRow g (linePoint (a-τ*u))

def exponentialHalfLineRight (g : Lp ℂ 2 (angularFrequencyMeasure 1))
    (a τ u : ℝ) : Lp ℂ 2 (angularFrequencyMeasure 1) :=
  weightedFourierPhaseRow g (linePoint (a+τ*(1-u)))

lemma exponentialHalfLineLeft_continuous
    (g : Lp ℂ 2 (angularFrequencyMeasure 1)) (a τ : ℝ) :
    Continuous (exponentialHalfLineLeft g a τ) := by
  exact (continuous_const (y := (τ:ℂ))).smul
    ((weightedFourierPhaseRow_continuous g).comp
    (continuous_linePoint.comp
      (show Continuous (fun u : ℝ => a-τ*u) from by fun_prop)))

lemma exponentialHalfLineRight_continuous
    (g : Lp ℂ 2 (angularFrequencyMeasure 1)) (a τ : ℝ) :
    Continuous (exponentialHalfLineRight g a τ) := by
  exact (weightedFourierPhaseRow_continuous g).comp
    (continuous_linePoint.comp
      (show Continuous (fun u : ℝ => a+τ*(1-u)) from by fun_prop))

lemma exponentialHalfLineLeft_norm
    (g : Lp ℂ 2 (angularFrequencyMeasure 1)) (a τ u : ℝ) :
    ‖exponentialHalfLineLeft g a τ u‖=|τ| * ‖g‖ := by
  simp only [exponentialHalfLineLeft,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,weightedFourierPhaseRow_norm]

lemma exponentialHalfLineRight_norm
    (g : Lp ℂ 2 (angularFrequencyMeasure 1)) (a τ u : ℝ) :
    ‖exponentialHalfLineRight g a τ u‖=‖g‖ :=
  weightedFourierPhaseRow_norm _ _

lemma exponentialHalfLineLeft_memLp
    (g : Lp ℂ 2 (angularFrequencyMeasure 1)) (a τ : ℝ) :
    MemLp (exponentialHalfLineLeft g a τ) 2 halfLineParameterMeasure :=
  MemLp.of_bound (exponentialHalfLineLeft_continuous g a τ).aestronglyMeasurable
    (|τ| * ‖g‖) (Filter.Eventually.of_forall fun u =>
      (exponentialHalfLineLeft_norm g a τ u).le)

lemma exponentialHalfLineRight_memLp
    (g : Lp ℂ 2 (angularFrequencyMeasure 1)) (a τ : ℝ) :
    MemLp (exponentialHalfLineRight g a τ) 2 halfLineParameterMeasure :=
  MemLp.of_bound (exponentialHalfLineRight_continuous g a τ).aestronglyMeasurable
    ‖g‖ (Filter.Eventually.of_forall fun u =>
      (exponentialHalfLineRight_norm g a τ u).le)

def halfLineParameterOne : Lp ℂ ⊤ halfLineParameterMeasure :=
  (memLp_const (1:ℂ)).toLp (fun _ => (1:ℂ))

lemma halfLineParameterOne_coeFn :
    (halfLineParameterOne : ℝ → ℂ)=ᵐ[halfLineParameterMeasure] fun _ => 1 :=
  MemLp.coeFn_toLp _

/-- Nuclear factor, with the half-line endpoint in both phases. -/
def exponentialHalfLineFactor (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (a τ : ℝ) :
    Lp ℂ 2 (angularFrequencyMeasure 1) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure 1) :=
  kernelFactorProduct halfLineParameterMeasure
    (exponentialHalfLineLeft g a τ) (exponentialHalfLineLeft_memLp g a τ)
    (exponentialHalfLineRight f a τ) (exponentialHalfLineRight_memLp f a τ)
    halfLineParameterOne

/-- Uniform in the half-line endpoint; the weights are arbitrary actual L². -/
theorem exponentialHalfLineFactor_traceNorm_le
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1)) (a τ : ℝ) :
    extendedTraceNorm (exponentialHalfLineFactor g f a τ) ≤
      ENNReal.ofReal (|τ| * ‖g‖*‖f‖) := by
  have h := kernelFactorProduct_traceNorm_le halfLineParameterMeasure
    (exponentialHalfLineLeft g a τ) (exponentialHalfLineLeft_memLp g a τ)
    (exponentialHalfLineRight f a τ) (exponentialHalfLineRight_memLp f a τ)
    halfLineParameterOne (halfLineParameterOne_coeFn.mono fun u hu => by
      rw [hu,norm_one])
  simpa only [exponentialHalfLineFactor,exponentialHalfLineLeft_norm,
    exponentialHalfLineRight_norm,integral_const,
    halfLineParameterMeasure_real_univ,one_smul] using h

theorem exponentialHalfLineFactor_isTraceClass
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1)) (a τ : ℝ) :
    IsTraceClass (exponentialHalfLineFactor g f a τ) :=
  (exponentialHalfLineFactor_traceNorm_le g f a τ).trans_lt ENNReal.ofReal_lt_top

/-- The continuous extension includes the diagonal. -/
def exponentialHalfLineKernel (a τ s t : ℝ) : ℂ :=
  (τ:ℂ)*Complex.exp (-(a*(s-t):ℝ)*Complex.I)*
    ∫ u in (0:ℝ)..1,Complex.exp ((τ*(t+u*(s-t)):ℝ)*Complex.I)

lemma exponentialHalfLineKernel_self (a τ s : ℝ) :
    exponentialHalfLineKernel a τ s s=
      (τ:ℂ)*Complex.exp ((τ*s:ℝ)*Complex.I) := by
  simp [exponentialHalfLineKernel]

/-- The exact quotient, with the factor I required by the Fourier convention. -/
theorem exponentialHalfLineKernel_mul (a τ s t : ℝ) :
    (Complex.I*(s-t:ℝ))*exponentialHalfLineKernel a τ s t=
      Complex.exp (-(a*(s-t):ℝ)*Complex.I)*
        (Complex.exp ((τ*s:ℝ)*Complex.I)-Complex.exp ((τ*t:ℝ)*Complex.I)) := by
  have hd (u : ℝ) :
      HasDerivAt (fun v : ℝ => Complex.exp ((τ*(t+v*(s-t)):ℝ)*Complex.I))
        (((τ*(s-t):ℝ)*Complex.I)*
          Complex.exp ((τ*(t+u*(s-t)):ℝ)*Complex.I)) u := by
    convert! (((((hasDerivAt_id u).mul_const (s-t)).const_add t).const_mul τ).ofReal_comp
      |>.mul_const Complex.I |>.cexp) using 1
    dsimp
    push_cast
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun u _ => hd u)
    ((by fun_prop : Continuous (fun u : ℝ =>
      ((τ*(s-t):ℝ)*Complex.I)*
        Complex.exp ((τ*(t+u*(s-t)):ℝ)*Complex.I))).intervalIntegrable 0 1)
  simp only [intervalIntegral.integral_const_mul,zero_mul,add_zero,one_mul,
    add_sub_cancel] at h
  dsimp only [exponentialHalfLineKernel]
  calc _=Complex.exp (-(a*(s-t):ℝ)*Complex.I)*
      (((τ*(s-t):ℝ)*Complex.I)*
        ∫ u in (0:ℝ)..1,Complex.exp ((τ*(t+u*(s-t)):ℝ)*Complex.I)) := by
          push_cast
          ring
    _=_ := by rw [h]

end HighDimPolya

end
end

/-! ## The double kernel of the half-line exponential factor

All Fubini steps are justified on arbitrary actual angular-frequency
L² tests.  The Fourier phases and the diagonal extension are explicit.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

lemma halfLineParameter_integral (F : ℝ → ℂ) :
    (∫ u,F u ∂halfLineParameterMeasure)=∫ u in (0:ℝ)..1,F u := by
  rw [halfLineParameterMeasure,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]

lemma halfLinePhase_pair (a τ u : ℝ) (ξ η : Ambient 1) :
    conj (planeWave ξ (linePoint (a-τ*u)))*
      planeWave η (linePoint (a+τ*(1-u)))=
        Complex.exp (-(a*(ξ 0-η 0):ℝ)*Complex.I)*
          Complex.exp ((τ*(η 0+u*(ξ 0-η 0)):ℝ)*Complex.I) := by
  have hξ : ⟪linePoint (a-τ*u),ξ⟫_ℝ=ξ 0*(a-τ*u) :=
    (real_inner_comm _ _).trans (inner_linePoint ξ _)
  have hη : ⟪linePoint (a+τ*(1-u)),η⟫_ℝ=η 0*(a+τ*(1-u)) :=
    (real_inner_comm _ _).trans (inner_linePoint η _)
  rw [planeWave_conj,planeWave,hξ,hη,
    ← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem exponentialHalfLineFactor_inner
    (g f u v : Lp ℂ 2 (angularFrequencyMeasure 1)) (a τ : ℝ) :
    ⟪v,exponentialHalfLineFactor g f a τ u⟫_ℂ=
      ∫ z,(τ:ℂ)*
        conj (∫ ξ,g ξ*planeWave ξ (linePoint (a-τ*z))*v ξ
          ∂angularFrequencyMeasure 1)*
        (∫ η,f η*planeWave η (linePoint (a+τ*(1-z)))*u η
          ∂angularFrequencyMeasure 1) ∂halfLineParameterMeasure := by
  rw [exponentialHalfLineFactor,kernelFactorProduct_inner]
  apply integral_congr_ae
  filter_upwards [halfLineParameterOne_coeFn] with z hz
  dsimp only [exponentialHalfLineLeft,exponentialHalfLineRight]
  rw [hz,inner_smul_left,weightedFourierPhaseRow_inner,weightedFourierPhaseRow_inner]
  simp only [map_mul,Complex.conj_ofReal,one_mul]

set_option maxHeartbeats 1000000 in
theorem exponentialHalfLineFactor_double_kernel
    (g f u v : Lp ℂ 2 (angularFrequencyMeasure 1)) (a τ : ℝ) :
    ⟪v,exponentialHalfLineFactor g f a τ u⟫_ℂ=
      ∫ p : Ambient 1 × Ambient 1,
        conj (g p.1*v p.1)*(f p.2*u p.2)*
          exponentialHalfLineKernel a τ (p.1 0) (p.2 0)
            ∂(angularFrequencyMeasure 1).prod (angularFrequencyMeasure 1) := by
  let μ := angularFrequencyMeasure 1
  let gv : Ambient 1 → ℂ := fun ξ => g ξ*v ξ
  let fu : Ambient 1 → ℂ := fun η => f η*u η
  have hgv : Integrable gv μ := (Lp.memLp g).integrable_mul (Lp.memLp v)
  have hfu : Integrable fu μ := (Lp.memLp f).integrable_mul (Lp.memLp u)
  have hconj : Integrable (fun ξ => conj (gv ξ)) μ :=
    (RCLike.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp hgv
  let F : ℝ → Ambient 1 × Ambient 1 → ℂ := fun z p =>
    (τ:ℂ)*(conj (gv p.1)*fu p.2)*
      (conj (planeWave p.1 (linePoint (a-τ*z)))*
        planeWave p.2 (linePoint (a+τ*(1-z))))
  have hF : Integrable (Function.uncurry F)
      (halfLineParameterMeasure.prod (μ.prod μ)) := by
    have hh := (integrable_const (τ:ℂ) (μ := halfLineParameterMeasure)).mul_prod
      (hconj.mul_prod hfu)
    have hp : Continuous (fun z : ℝ × (Ambient 1 × Ambient 1) =>
        conj (planeWave z.2.1 (linePoint (a-τ*z.1)))*
          planeWave z.2.2 (linePoint (a+τ*(1-z.1)))) := by
      unfold planeWave linePoint
      fun_prop
    exact hh.mul_bdd (c := 1) hp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        simp only [norm_mul,Complex.norm_conj,planeWave_norm,mul_one,le_refl])
  rw [exponentialHalfLineFactor_inner]
  have he (z : ℝ) :
      (τ:ℂ)*conj (∫ ξ,g ξ*planeWave ξ (linePoint (a-τ*z))*v ξ ∂μ)*
        (∫ η,f η*planeWave η (linePoint (a+τ*(1-z)))*u η ∂μ)=
          ∫ p,F z p ∂μ.prod μ := by
    rw [← integral_conj]
    have hg : (fun ξ : Ambient 1 => conj (g ξ*planeWave ξ (linePoint (a-τ*z))*v ξ))=
        (fun ξ => conj (gv ξ)*conj (planeWave ξ (linePoint (a-τ*z)))) := by
      funext ξ
      dsimp only [gv]
      simp only [map_mul]
      ring
    have hf : (fun η : Ambient 1 => f η*planeWave η (linePoint (a+τ*(1-z)))*u η)=
        (fun η => fu η*planeWave η (linePoint (a+τ*(1-z)))) := by
      funext η
      dsimp only [fu]
      ring
    rw [hg,hf,mul_assoc,← integral_prod_mul,← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by dsimp only [F]; ring
  change (∫ z,(τ:ℂ)*conj (∫ ξ,g ξ*planeWave ξ (linePoint (a-τ*z))*v ξ ∂μ)*
    (∫ η,f η*planeWave η (linePoint (a+τ*(1-z)))*u η ∂μ)
      ∂halfLineParameterMeasure)=_
  simp_rw [he]
  rw [integral_integral_swap hF]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only [F]
    simp_rw [halfLinePhase_pair]
    have hp : (fun z : ℝ => (τ:ℂ)*(conj (gv p.1)*fu p.2)*
        (Complex.exp (-(a*(p.1 0-p.2 0):ℝ)*Complex.I)*
          Complex.exp ((τ*(p.2 0+z*(p.1 0-p.2 0)):ℝ)*Complex.I)))=
        (fun z => (conj (gv p.1)*fu p.2)*
          ((τ:ℂ)*Complex.exp (-(a*(p.1 0-p.2 0):ℝ)*Complex.I))*
            Complex.exp ((τ*(p.2 0+z*(p.1 0-p.2 0)):ℝ)*Complex.I)) := by
      funext z
      ring
    rw [hp,integral_const_mul,halfLineParameter_integral]
    dsimp only [exponentialHalfLineKernel,gv,fu]
    ring

end HighDimPolya

end
end

/-! ## Line coordinates and exponential translation

The line coordinate is an isometry preserving Lebesgue volume. The
exponential multiplier translates the inverse Fourier integral.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def lineCoordinate : Ambient 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq]

lemma lineCoordinate_apply (x : Ambient 1) : lineCoordinate x=x 0 := rfl
lemma lineCoordinate_symm_apply (s : ℝ) : lineCoordinate.symm s=linePoint s := rfl

theorem integral_linePoint (f : Ambient 1 → ℂ) :
    (∫ s : ℝ,f (linePoint s))=∫ x,f x := by
  exact lineCoordinate.symm.measurePreserving.integral_comp
    lineCoordinate.symm.toHomeomorph.measurableEmbedding f

lemma linePoint_coordinate (x : Ambient 1) : linePoint (x 0)=x :=
  lineCoordinate.symm_apply_apply x

def lineExponentialClass (τ : ℝ) : Lp ℂ ⊤ (angularFrequencyMeasure 1) :=
  (memLp_top_of_bound
    (show Continuous (fun ξ : Ambient 1 => Complex.exp ((τ*ξ 0:ℝ)*Complex.I)) from
      by fun_prop).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ξ =>
      (Complex.norm_exp_ofReal_mul_I (τ*ξ 0)).le)).toLp
    (fun ξ => Complex.exp ((τ*ξ 0:ℝ)*Complex.I))

lemma lineExponentialClass_coeFn (τ : ℝ) :
    (lineExponentialClass τ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      fun ξ => Complex.exp ((τ*ξ 0:ℝ)*Complex.I) :=
  MemLp.coeFn_toLp _

def lineExponentialMultiplier (τ : ℝ) :
    Lp ℂ 2 (angularFrequencyMeasure 1) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure 1) :=
  boundedMultiplier (angularFrequencyMeasure 1) (lineExponentialClass τ)

lemma lineExponentialMultiplier_coeFn (τ : ℝ)
    (w : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    (lineExponentialMultiplier τ w : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      fun ξ => Complex.exp ((τ*ξ 0:ℝ)*Complex.I)*w ξ := by
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure 1)
    (lineExponentialClass τ) w,lineExponentialClass_coeFn τ] with ξ hw hτ
  change boundedMultiplier (angularFrequencyMeasure 1) (lineExponentialClass τ) w ξ=_
  rw [hw,hτ]

lemma lineExponentialMultiplier_integrable (τ : ℝ)
    (w : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hw : Integrable (w : Ambient 1 → ℂ) (angularFrequencyMeasure 1)) :
    Integrable (lineExponentialMultiplier τ w : Ambient 1 → ℂ)
      (angularFrequencyMeasure 1) := by
  apply (hw.bdd_mul
    (show Continuous (fun ξ : Ambient 1 => Complex.exp ((τ*ξ 0:ℝ)*Complex.I)) from
      by fun_prop).aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun ξ =>
        (Complex.norm_exp_ofReal_mul_I (τ*ξ 0)).le)).congr
  exact (lineExponentialMultiplier_coeFn τ w).symm

theorem lineExponentialMultiplier_adjoint (τ : ℝ) :
    adjoint (lineExponentialMultiplier τ)=lineExponentialMultiplier (-τ) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [adjoint_inner_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lineExponentialMultiplier_coeFn (-τ) u,
    lineExponentialMultiplier_coeFn τ v] with ξ hu hv
  rw [hu,hv,RCLike.inner_apply',RCLike.inner_apply',map_mul,← Complex.exp_conj]
  simp only [map_neg,map_mul,Complex.conj_ofReal,Complex.conj_I,
    neg_mul,mul_neg,Complex.ofReal_neg,neg_neg]
  ring

theorem angularInverseIntegral_lineExponential (τ : ℝ)
    (w : Lp ℂ 2 (angularFrequencyMeasure 1)) (x : Ambient 1) :
    angularInverseIntegral (lineExponentialMultiplier τ w : Ambient 1 → ℂ) x=
      angularInverseIntegral (w : Ambient 1 → ℂ) (x+linePoint τ) := by
  apply integral_congr_ae
  filter_upwards [lineExponentialMultiplier_coeFn τ w] with ξ hw
  rw [hw,← mul_assoc,planeWave,planeWave,← Complex.exp_add,inner_add_left]
  rw [show ⟪linePoint τ,ξ⟫_ℝ=ξ 0*τ from
    (real_inner_comm _ _).trans (inner_linePoint ξ τ)]
  congr 2
  push_cast
  ring

theorem angularPositionOperator_inner_integrable
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1)))
    (u v : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hu : Integrable (u : Ambient 1 → ℂ) (angularFrequencyMeasure 1))
    (hv : Integrable (v : Ambient 1 → ℂ) (angularFrequencyMeasure 1)) :
    ⟪v,angularPositionOperator σ u⟫_ℂ=
      ∫ x,conj (angularInverseIntegral (v : Ambient 1 → ℂ) x)*
        (σ x*angularInverseIntegral (u : Ambient 1 → ℂ) x) := by
  rw [angularPositionOperator,comp_apply,comp_apply,← adjoint_inner_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [angularFourierL2_adjoint_coeFn_of_integrable u hu,
    angularFourierL2_adjoint_coeFn_of_integrable v hv,
    boundedMultiplier_coeFn volume σ
      (adjoint (angularFourierL2 1).toContinuousLinearMap u)] with x hx hy hz
  rw [hz,hx,hy,RCLike.inner_apply']

end HighDimPolya

end
end

/-! ## The half-line commutator as a finite signed interval

The projection is the original Fourier image of zero extension, with
no finite-volume assumption on the half-line. Both signs of the
exponential parameter and both interval endpoints are retained.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def lineHalfSpace (a : ℝ) : Set (Ambient 1) := {x | a<x 0}

lemma measurableSet_lineHalfSpace (a : ℝ) : MeasurableSet (lineHalfSpace a) :=
  measurableSet_lt measurable_const (by fun_prop)

def halfLineExponentialCommutator (a τ : ℝ) :
    Lp ℂ 2 (angularFrequencyMeasure 1) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure 1) :=
  (lineExponentialMultiplier τ).comp (domainFourierProjection (measurableSet_lineHalfSpace a))-
    (domainFourierProjection (measurableSet_lineHalfSpace a)).comp (lineExponentialMultiplier τ)

lemma linePoint_add (s t : ℝ) : linePoint (s+t)=linePoint s+linePoint t := rfl

lemma inverse_line_pair_integrable
    (u v : Lp ℂ 2 (angularFrequencyMeasure 1)) (τ : ℝ)
    (hu : Integrable (u : Ambient 1 → ℂ) (angularFrequencyMeasure 1))
    (hv : Integrable (v : Ambient 1 → ℂ) (angularFrequencyMeasure 1)) :
    Integrable (fun s : ℝ =>
      conj (angularInverseIntegral (v : Ambient 1 → ℂ) (linePoint s))*
        angularInverseIntegral (u : Ambient 1 → ℂ) (linePoint (s+τ))) := by
  have h := L2.integrable_inner (𝕜 := ℂ)
    (adjoint (angularFourierL2 1).toContinuousLinearMap v)
    (adjoint (angularFourierL2 1).toContinuousLinearMap (lineExponentialMultiplier τ u))
  have hi : Integrable (fun x : Ambient 1 =>
      conj (angularInverseIntegral (v : Ambient 1 → ℂ) x)*
        angularInverseIntegral (u : Ambient 1 → ℂ) (x+linePoint τ)) := by
    apply h.congr
    filter_upwards [angularFourierL2_adjoint_coeFn_of_integrable v hv,
      angularFourierL2_adjoint_coeFn_of_integrable (lineExponentialMultiplier τ u)
        (lineExponentialMultiplier_integrable τ u hu)] with x hx hy
    rw [hx,hy,RCLike.inner_apply',angularInverseIntegral_lineExponential]
  convert! lineCoordinate.symm.measurePreserving.integrable_comp_of_integrable hi using 1

lemma halfLine_shift_integral (a τ : ℝ) (A B : ℝ → ℂ) :
    (∫ s : ℝ,conj (A (s-τ))*((Ioi a).indicator (fun _ => (1:ℂ)) s*B s))=
      ∫ s in Ioi (a-τ),conj (A s)*B (s+τ) := by
  rw [← integral_add_right_eq_self (fun s : ℝ =>
    conj (A (s-τ))*((Ioi a).indicator (fun _ => (1:ℂ)) s*B s)) τ]
  have he : (fun s : ℝ => conj (A (s+τ-τ))*
      ((Ioi a).indicator (fun _ => (1:ℂ)) (s+τ)*B (s+τ)))=
      (Ioi (a-τ)).indicator (fun s => conj (A s)*B (s+τ)) := by
    funext s
    by_cases hs : a-τ<s
    · have ht : a<s+τ := by linarith
      simp [hs,ht]
    · have ht : ¬a<s+τ := by linarith
      simp [hs,ht]
  rw [he,integral_indicator measurableSet_Ioi]

set_option maxHeartbeats 800000 in
theorem halfLineExponentialCommutator_inner_interval
    (a τ : ℝ) (u v : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hu : Integrable (u : Ambient 1 → ℂ) (angularFrequencyMeasure 1))
    (hv : Integrable (v : Ambient 1 → ℂ) (angularFrequencyMeasure 1)) :
    ⟪v,halfLineExponentialCommutator a τ u⟫_ℂ=
      (τ:ℂ)*(∫ z in (0:ℝ)..1,
        conj (angularInverseIntegral (v : Ambient 1 → ℂ) (linePoint (a-τ*z)))*
          angularInverseIntegral (u : Ambient 1 → ℂ) (linePoint (a+τ*(1-z)))) := by
  let A : ℝ → ℂ := fun s => angularInverseIntegral (v : Ambient 1 → ℂ) (linePoint s)
  let B : ℝ → ℂ := fun s => angularInverseIntegral (u : Ambient 1 → ℂ) (linePoint s)
  let H : ℝ → ℂ := fun s => conj (A s)*B (s+τ)
  have hH : Integrable H := inverse_line_pair_integrable u v τ hu hv
  have hfirst :
      ⟪v,(lineExponentialMultiplier τ)
        (domainFourierProjection (measurableSet_lineHalfSpace a) u)⟫_ℂ=
        ∫ s in Ioi (a-τ),H s := by
    rw [← adjoint_inner_left,lineExponentialMultiplier_adjoint,
      domainFourierProjection_eq_positionOperator,
      angularPositionOperator_inner_integrable _ u _ hu
        (lineExponentialMultiplier_integrable (-τ) v hv)]
    simp_rw [angularInverseIntegral_lineExponential]
    rw [← integral_linePoint]
    have he : (fun s : ℝ =>
        conj (angularInverseIntegral (v : Ambient 1 → ℂ)
          (linePoint s+linePoint (-τ)))*
        (positionIndicatorClass volume (measurableSet_lineHalfSpace a) (linePoint s)*
          angularInverseIntegral (u : Ambient 1 → ℂ) (linePoint s)))=ᵐ[volume]
        fun s => conj (A (s-τ))*((Ioi a).indicator (fun _ => (1:ℂ)) s*B s) := by
      filter_upwards [lineCoordinate.symm.measurePreserving.quasiMeasurePreserving.ae
        (positionIndicatorClass_coeFn volume (measurableSet_lineHalfSpace a))] with s hs
      change positionIndicatorClass volume (measurableSet_lineHalfSpace a) (linePoint s)=
        (lineHalfSpace a).indicator (fun _ => (1:ℂ)) (linePoint s)
        at hs
      rw [hs,← linePoint_add]
      by_cases ht : a<s <;> simp [A,B,lineHalfSpace,linePoint,ht,sub_eq_add_neg]
    rw [integral_congr_ae he,halfLine_shift_integral]
  have hsecond :
      ⟪v,domainFourierProjection (measurableSet_lineHalfSpace a)
        (lineExponentialMultiplier τ u)⟫_ℂ=∫ s in Ioi a,H s := by
    rw [domainFourierProjection_eq_positionOperator,
      angularPositionOperator_inner_integrable _ _ v
        (lineExponentialMultiplier_integrable τ u hu) hv]
    simp_rw [angularInverseIntegral_lineExponential]
    rw [← integral_linePoint]
    calc
      _=(∫ s,(Ioi a).indicator H s) := by
        apply integral_congr_ae
        filter_upwards [lineCoordinate.symm.measurePreserving.quasiMeasurePreserving.ae
          (positionIndicatorClass_coeFn volume (measurableSet_lineHalfSpace a))] with s hs
        change positionIndicatorClass volume (measurableSet_lineHalfSpace a) (linePoint s)=
          (lineHalfSpace a).indicator (fun _ => (1:ℂ)) (linePoint s)
          at hs
        rw [hs,← linePoint_add]
        by_cases ht : a<s <;> simp [H,A,B,lineHalfSpace,linePoint,ht]
      _=_ := integral_indicator measurableSet_Ioi
  rw [halfLineExponentialCommutator,sub_apply,comp_apply,comp_apply,inner_sub_right,
    hfirst,hsecond,intervalIntegral.integral_Ioi_sub_Ioi' hH.integrableOn hH.integrableOn]
  have hs := intervalIntegral.smul_integral_comp_sub_mul H τ a
    (a := (0:ℝ)) (b := 1)
  simp only [mul_one,mul_zero,sub_zero,Complex.real_smul] at hs
  rw [← hs]
  congr 2
  funext z
  dsimp only [H,A,B]
  congr 2
  congr 1
  ring

end HighDimPolya

end
end

/-! ## The line position multiplier as a half-line integral

Integrability of the function and its derivative forces the limit at
minus infinity to be zero. The weak operator identity is proved by
Fubini on the position-space matrix coefficient.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false

theorem integrableLine_limit_zero (u du : ℝ → ℂ)
    (hu : Integrable u) (hd : Integrable du)
    (hderiv : ∀ s,HasDerivAt u (du s) s) :
    Tendsto u atBot (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun s _ => hderiv s) hd.integrableOn hu.integrableOn

theorem integrableLine_halfLine_primitive (u du : ℝ → ℂ)
    (hu : Integrable u) (hd : Integrable du)
    (hderiv : ∀ s,HasDerivAt u (du s) s) (s : ℝ) :
    (∫ a in Iio s,du a)=u s := by
  rw [← integral_Iic_eq_integral_Iio]
  simpa only [sub_zero] using integral_Iic_of_hasDerivAt_of_tendsto'
    (fun a _ => hderiv a) hd.integrableOn
    (integrableLine_limit_zero u du hu hd hderiv)

lemma integrableLine_norm_le (u du : ℝ → ℂ)
    (hu : Integrable u) (hd : Integrable du)
    (hderiv : ∀ s,HasDerivAt u (du s) s) (s : ℝ) :
    ‖u s‖≤∫ a,‖du a‖ := by
  rw [← integrableLine_halfLine_primitive u du hu hd hderiv s]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hd.norm (Filter.Eventually.of_forall fun a => norm_nonneg _))

def linePositionPrimitiveKernel (du H : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  if p.1<p.2 then du p.1*H p.2 else 0

lemma linePositionPrimitiveKernel_integrable (du H : ℝ → ℂ)
    (hd : Integrable du) (hH : Integrable H) :
    Integrable (linePositionPrimitiveKernel du H) (volume.prod volume) := by
  apply (hd.norm.mul_prod hH.norm).mono'
    ((hd.aestronglyMeasurable.comp_fst.mul hH.aestronglyMeasurable.comp_snd).indicator
      (measurableSet_lt measurable_fst measurable_snd))
  exact Filter.Eventually.of_forall fun p => by
    change ‖linePositionPrimitiveKernel du H p‖≤‖du p.1‖*‖H p.2‖
    by_cases hp : p.1<p.2
    · simp only [linePositionPrimitiveKernel,hp,ite_true,norm_mul]
      exact le_rfl
    · simp only [linePositionPrimitiveKernel,hp,ite_false,norm_zero]
      positivity

lemma linePositionPrimitiveKernel_integral_left (du H : ℝ → ℂ) (a : ℝ) :
    (∫ s,linePositionPrimitiveKernel du H (a,s))=
      du a*(∫ s in Ioi a,H s) := by
  rw [← integral_const_mul]
  calc
    _=(∫ s,(Ioi a).indicator (fun s => du a*H s) s) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s => by
        by_cases hs : a<s <;> simp [linePositionPrimitiveKernel,hs]
    _=_ := integral_indicator measurableSet_Ioi

lemma linePositionPrimitiveKernel_integral_right (u du H : ℝ → ℂ)
    (hu : Integrable u) (hd : Integrable du)
    (hderiv : ∀ s,HasDerivAt u (du s) s) (s : ℝ) :
    (∫ a,linePositionPrimitiveKernel du H (a,s))=u s*H s := by
  calc
    _=(∫ a,(Iio s).indicator (fun a => du a*H s) a) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun a => by
        by_cases ha : a<s <;> simp [linePositionPrimitiveKernel,ha]
    _=(∫ a in Iio s,du a)*H s := by
      rw [integral_indicator measurableSet_Iio,integral_mul_const]
    _=_ := by rw [integrableLine_halfLine_primitive u du hu hd hderiv]

theorem integrableLine_halfLine_pair (u du H : ℝ → ℂ)
    (hu : Integrable u) (hd : Integrable du)
    (hderiv : ∀ s,HasDerivAt u (du s) s) (hH : Integrable H) :
    (∫ s,u s*H s)=∫ a,du a*(∫ s in Ioi a,H s) := by
  have h := integral_integral_swap (f := fun a s => linePositionPrimitiveKernel du H (a,s))
    (linePositionPrimitiveKernel_integrable du H hd hH)
  simpa only [linePositionPrimitiveKernel_integral_left,
    linePositionPrimitiveKernel_integral_right u du H hu hd hderiv] using h.symm

theorem integrableLine_halfLine_pair_integrable (du H : ℝ → ℂ)
    (hd : Integrable du) (hH : Integrable H) :
    Integrable (fun a => du a*(∫ s in Ioi a,H s)) := by
  simpa only [linePositionPrimitiveKernel_integral_left] using
    (linePositionPrimitiveKernel_integrable du H hd hH).integral_prod_left

def linePositionPair (f g : Lp ℂ 2 (angularFrequencyMeasure 1)) (s : ℝ) : ℂ :=
  conj (adjoint (angularFourierL2 1).toContinuousLinearMap g (linePoint s))*
    adjoint (angularFourierL2 1).toContinuousLinearMap f (linePoint s)

lemma linePositionPair_integrable (f g : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    Integrable (linePositionPair f g) := by
  have h := L2.integrable_inner (𝕜 := ℂ)
    (adjoint (angularFourierL2 1).toContinuousLinearMap g)
    (adjoint (angularFourierL2 1).toContinuousLinearMap f)
  apply (lineCoordinate.symm.measurePreserving.integrable_comp_of_integrable h).congr
  exact Filter.Eventually.of_forall fun s => by
    change ⟪adjoint (angularFourierL2 1).toContinuousLinearMap g (lineCoordinate.symm s),
      adjoint (angularFourierL2 1).toContinuousLinearMap f (lineCoordinate.symm s)⟫_ℂ=_
    rw [lineCoordinate_symm_apply,RCLike.inner_apply']
    rfl

theorem angularPositionOperator_inner_line
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) (u : ℝ → ℂ)
    (hσ : (σ : Ambient 1 → ℂ)=ᵐ[volume] fun x => u (x 0))
    (f g : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ⟪g,angularPositionOperator σ f⟫_ℂ=∫ s,u s*linePositionPair f g s := by
  rw [angularPositionOperator,comp_apply,comp_apply,← adjoint_inner_left,L2.inner_def,
    ← integral_linePoint]
  apply integral_congr_ae
  filter_upwards [lineCoordinate.symm.measurePreserving.quasiMeasurePreserving.ae hσ,
    lineCoordinate.symm.measurePreserving.quasiMeasurePreserving.ae
      (boundedMultiplier_coeFn volume σ
        (adjoint (angularFourierL2 1).toContinuousLinearMap f))] with s hs hm
  change σ (linePoint s)=u s at hs
  simp only [lineCoordinate_symm_apply] at hm
  rw [hm,hs,RCLike.inner_apply']
  dsimp only [linePositionPair]
  ring

theorem domainFourierHalfLine_inner
    (a : ℝ) (f g : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ⟪g,domainFourierProjection (measurableSet_lineHalfSpace a) f⟫_ℂ=
      ∫ s in Ioi a,linePositionPair f g s := by
  rw [domainFourierProjection_eq_positionOperator,
    angularPositionOperator_inner_line _ ((Ioi a).indicator (fun _ => (1:ℂ)))]
  · calc
      _=(∫ s,(Ioi a).indicator (linePositionPair f g) s) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun s => by
          by_cases hs : a<s <;> simp [hs]
      _=_ := integral_indicator measurableSet_Ioi
  · exact (positionIndicatorClass_coeFn volume (measurableSet_lineHalfSpace a)).mono
      fun x hx => by
        rw [hx]
        by_cases hm : a<x 0 <;> simp [lineHalfSpace,hm]

theorem angularPositionOperator_halfLine_primitive
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) (u du : ℝ → ℂ)
    (hσ : (σ : Ambient 1 → ℂ)=ᵐ[volume] fun x => u (x 0))
    (hu : Integrable u) (hd : Integrable du)
    (hderiv : ∀ s,HasDerivAt u (du s) s)
    (f g : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ⟪g,angularPositionOperator σ f⟫_ℂ=
      ∫ a,du a*⟪g,domainFourierProjection (measurableSet_lineHalfSpace a) f⟫_ℂ := by
  rw [angularPositionOperator_inner_line σ u hσ,
    integrableLine_halfLine_pair u du _ hu hd hderiv (linePositionPair_integrable f g)]
  simp only [domainFourierHalfLine_inner]

theorem angularPositionOperator_halfLine_integrable (du : ℝ → ℂ)
    (hd : Integrable du) (f g : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    Integrable (fun a =>
      du a*⟪g,domainFourierProjection (measurableSet_lineHalfSpace a) f⟫_ℂ) := by
  simpa only [domainFourierHalfLine_inner] using
    integrableLine_halfLine_pair_integrable du _ hd (linePositionPair_integrable f g)

end HighDimPolya

end
end
