/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Localization.Heat
import Mathlib.Tactic

/-! # Signed kernels and endpoint estimates -/

/-! ## Signed integrable position multipliers between weighted Fourier maps

Factor through the finite measure `|r(x)| dx` and its actual sign.
The resulting bounded operator has an exact Fourier bilinear form
and the standard trace norm bound `||r||_1 ||f||_2 ||g||_2`.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

structure SignedPositionData (d : ℕ) where
  value : Ambient d → ℝ
  measurable : Measurable value
  integrable : Integrable value

namespace SignedPositionData
variable {d : ℕ} (r : SignedPositionData d)

def absMeasure : Measure (Ambient d) :=
  volume.withDensity (fun x => ENNReal.ofReal |r.value x|)

instance : IsFiniteMeasure r.absMeasure :=
  isFiniteMeasure_withDensity_ofReal r.integrable.abs.2

def signFunction (x : Ambient d) : ℂ := if 0≤r.value x then 1 else -1

lemma signFunction_measurable : Measurable r.signFunction :=
  measurable_const.ite (measurableSet_le measurable_const r.measurable) measurable_const

lemma signFunction_norm (x : Ambient d) : ‖r.signFunction x‖=1 := by
  unfold signFunction
  split_ifs <;> simp

lemma signFunction_mul_abs (x : Ambient d) :
    (↑|r.value x|:ℂ)*r.signFunction x=(r.value x:ℂ) := by
  unfold signFunction
  split_ifs with hx
  · rw [abs_of_nonneg hx,mul_one]
  · rw [abs_of_neg (lt_of_not_ge hx),Complex.ofReal_neg]
    ring

def signLp : Lp ℂ ⊤ r.absMeasure :=
  (MemLp.of_bound (p := ⊤) r.signFunction_measurable.aestronglyMeasurable
    1 (Eventually.of_forall fun x => (r.signFunction_norm x).le)).toLp r.signFunction

lemma signLp_coeFn : (r.signLp : Ambient d → ℂ)=ᵐ[r.absMeasure] r.signFunction :=
  MemLp.coeFn_toLp _

lemma signLp_norm_le : ∀ᵐ x ∂r.absMeasure,‖r.signLp x‖≤1 :=
  r.signLp_coeFn.mono (fun x hx => by rw [hx,r.signFunction_norm])

lemma absMeasure_real_univ : r.absMeasure.real Set.univ=∫ x,|r.value x| := by
  rw [absMeasure,withDensity_real_apply_eq_integral
    r.measurable.abs.ennreal_ofReal.aemeasurable.restrict
    (Eventually.of_forall fun _ _ => ENNReal.ofReal_lt_top) MeasurableSet.univ.nullMeasurableSet]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _),Measure.restrict_univ]

def fourierProduct (g f : Lp ℂ 2 (angularFrequencyMeasure d)) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  kernelFactorProduct r.absMeasure (weightedFourierPhaseRow g)
    (weightedFourierPhaseRow_memLp _ g) (weightedFourierPhaseRow f)
      (weightedFourierPhaseRow_memLp _ f) r.signLp

/-- Weighted Fourier bilinear identity, for every actual L² input.
In particular the sign cannot be replaced by a nonunique default. -/
theorem fourierProduct_inner (g f u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ⟪v,r.fourierProduct g f u⟫_ℂ=
      ∫ x,(r.value x:ℂ)*
        conj (∫ ξ,g ξ*planeWave ξ x*v ξ ∂angularFrequencyMeasure d)*
          (∫ η,f η*planeWave η x*u η ∂angularFrequencyMeasure d) := by
  rw [fourierProduct,kernelFactorProduct_inner]
  have he : (∫ x,conj (⟪weightedFourierPhaseRow g x,v⟫_ℂ)*
      (r.signLp x*⟪weightedFourierPhaseRow f x,u⟫_ℂ) ∂r.absMeasure)=
      ∫ x,conj (⟪weightedFourierPhaseRow g x,v⟫_ℂ)*
        (r.signFunction x*⟪weightedFourierPhaseRow f x,u⟫_ℂ) ∂r.absMeasure := by
    apply integral_congr_ae
    filter_upwards [r.signLp_coeFn] with x hx
    rw [hx]
  rw [he,absMeasure,integral_withDensity_eq_integral_toReal_smul
    r.measurable.abs.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (abs_nonneg _),Complex.real_smul,
      weightedFourierPhaseRow_inner,weightedFourierPhaseRow_inner]
    have hs := r.signFunction_mul_abs x
    calc _=((↑|r.value x|:ℂ)*r.signFunction x)*
        conj (∫ ξ,g ξ*planeWave ξ x*v ξ ∂angularFrequencyMeasure d)*
          (∫ η,f η*planeWave η x*u η ∂angularFrequencyMeasure d) := by ring
      _=_ := by rw [hs]

/-- The bound is a theorem about the signed operator, not a
factorization cost attached to a supplied trace estimate. -/
theorem fourierProduct_traceNorm_le (g f : Lp ℂ 2 (angularFrequencyMeasure d)) :
    extendedTraceNorm (r.fourierProduct g f)≤
      ENNReal.ofReal ((∫ x,|r.value x|)*‖g‖*‖f‖) := by
  have hh := kernelFactorProduct_traceNorm_le r.absMeasure
    (weightedFourierPhaseRow g) (weightedFourierPhaseRow_memLp _ g)
    (weightedFourierPhaseRow f) (weightedFourierPhaseRow_memLp _ f)
    r.signLp r.signLp_norm_le
  simpa only [fourierProduct,weightedFourierPhaseRow_norm,integral_const,smul_eq_mul,
    absMeasure_real_univ,mul_assoc] using hh

theorem fourierProduct_isTraceClass (g f : Lp ℂ 2 (angularFrequencyMeasure d)) :
    IsTraceClass (r.fourierProduct g f) :=
  (r.fourierProduct_traceNorm_le g f).trans_lt ENNReal.ofReal_lt_top

def rowProduct {N : ℕ} (g f : Fin N → Lp ℂ 2 (angularFrequencyMeasure d)) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  ∑ i,r.fourierProduct (g i) (f i)

/-- Finite dimensional rows are summed by Cauchy--Schwarz. The constant
does not grow with the number of components. -/
theorem rowProduct_traceNorm_le {N : ℕ}
    (g f : Fin N → Lp ℂ 2 (angularFrequencyMeasure d)) :
    extendedTraceNorm (r.rowProduct g f)≤
      ENNReal.ofReal ((∫ x,|r.value x|)*Real.sqrt (∑ i,‖g i‖^2)*
        Real.sqrt (∑ i,‖f i‖^2)) := by
  have hmass : 0≤∫ x,|r.value x| := integral_nonneg fun _ => abs_nonneg _
  calc extendedTraceNorm (r.rowProduct g f)
      ≤∑ i,extendedTraceNorm (r.fourierProduct (g i) (f i)) :=
        extendedTraceNorm_sum_le _ _
    _≤∑ i,ENNReal.ofReal ((∫ x,|r.value x|)*‖g i‖*‖f i‖) :=
        Finset.sum_le_sum fun i _ => r.fourierProduct_traceNorm_le _ _
    _=ENNReal.ofReal ((∫ x,|r.value x|)*(∑ i,‖g i‖*‖f i‖)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    _≤ENNReal.ofReal ((∫ x,|r.value x|)*Real.sqrt (∑ i,‖g i‖^2)*
        Real.sqrt (∑ i,‖f i‖^2)) := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖g i‖) (fun i => ‖f i‖)) hmass

end SignedPositionData
end HighDimPolya

end
end

/-! ## The Γ-weighted position operator is a transverse lift integral

The global operator is the original signed Fourier factorization of
the smooth heat-position function.  The right side uses the
original one-coordinate Gaussian lifts.  The integral is an equality
of all L² matrix coefficients, with proved joint integrability.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

lemma angularInverseIntegral_norm_le {d : ℕ} (f : Ambient d → ℂ) (x : Ambient d) :
    ‖angularInverseIntegral f x‖≤∫ ξ,‖f ξ‖ ∂angularFrequencyMeasure d := by
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [norm_mul,planeWave_norm,one_mul]

lemma inversePositionKernel_integrable {d : ℕ} {σ F G : Ambient d → ℂ}
    (hσ : Integrable σ)
    (hF : Integrable F (angularFrequencyMeasure d))
    (hG : Integrable G (angularFrequencyMeasure d)) :
    Integrable (fun x => σ x*conj (angularInverseIntegral G x)*angularInverseIntegral F x) := by
  have h₁ := hσ.mul_bdd
    ((Complex.continuous_conj.comp (angularInverseIntegral_continuous hG)).aestronglyMeasurable)
    (c := ∫ ξ,‖G ξ‖ ∂angularFrequencyMeasure d)
    (Filter.Eventually.of_forall fun x => by
      change ‖conj (angularInverseIntegral G x)‖≤_
      rw [Complex.norm_conj]; exact angularInverseIntegral_norm_le G x)
  change Integrable (fun x => σ x*conj (angularInverseIntegral G x)) at h₁
  exact h₁.mul_bdd (angularInverseIntegral_continuous hF).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => angularInverseIntegral_norm_le F x)

theorem angularPositionOperator_inner {d : ℕ}
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient d)))
    (f g : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ⟪g,angularPositionOperator σ f⟫_ℂ=
      ∫ x,conj ((adjoint (angularFourierL2 d).toContinuousLinearMap g) x)*
        (σ x*(adjoint (angularFourierL2 d).toContinuousLinearMap f) x) := by
  rw [angularPositionOperator,comp_apply,comp_apply,← adjoint_inner_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_coeFn volume σ
    (adjoint (angularFourierL2 d).toContinuousLinearMap f)] with x hx
  change ⟪adjoint (angularFourierL2 d).toContinuousLinearMap g x,
    boundedMultiplier volume σ (adjoint (angularFourierL2 d).toContinuousLinearMap f) x⟫_ℂ=_
  rw [hx,RCLike.inner_apply']

lemma lineGaussianMultiplier_adjoint (c : ℝ) (hc : 0<c) :
    adjoint (boundedMultiplier (angularFrequencyMeasure 1) (lineGaussianClass c hc))=
      boundedMultiplier (angularFrequencyMeasure 1) (lineGaussianClass c hc) := by
  rw [boundedMultiplier_adjoint]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (lineGaussianClass c hc),lineGaussianClass_coeFn c hc] with ξ hs hξ
  rw [hs]
  change conj (lineGaussianClass c hc ξ)=lineGaussianClass c hc ξ
  rw [hξ,lineGaussianFunction,Complex.conj_ofReal]

def smoothHeatPositionData {d : ℕ} (Ω : Set (Ambient d)) (hf : volume Ω<⊤) :
    SignedPositionData d where
  value := smoothHeatPosition Ω
  measurable := (heatPositionCutoff_contDiff.continuous.comp
    (positionHeatAverage_continuous hf (by norm_num))).measurable
  integrable := smoothHeatPosition_integrable hf

variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 8*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (i : Fin ((n+K)+1)) (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/2)

def sourceShiftMajorantSqrtL2 (hglobal : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) :
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) :=
  (sourceShiftMajorant_sqrt_memLp_two hK t R M hR hd e he a ha S hS hsum hglobal).toLp
    (fun ξ => (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ))

theorem sourceShiftMajorantSqrtL2_coeFn
    (hglobal : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) :
    (sourceShiftMajorantSqrtL2 hK t R M hR hd e he a ha S hS hsum hglobal :
      Ambient ((n+K)+1) → ℂ)=ᵐ[angularFrequencyMeasure ((n+K)+1)]
      fun ξ => (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ) :=
  MemLp.coeFn_toLp _

def actualShiftPositionLift (y : Ambient (n+K))
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) :=
  let A := actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd
    e he a ha S hS hsum i c hsmall y
  (A.lift i).comp ((angularWeightedPositionOperator σ
    (lineGaussianClass c hc) (lineGaussianClass c hc)).comp (adjoint (A.lift i)))

theorem actualShiftPositionLift_inner
    (hglobal : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤) (y : Ambient (n+K))
    (u v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))) :
    ⟪v,actualShiftPositionLift hn hK t R M hR hscale hd e he a ha S hS hsum
      i c hc hsmall y (smoothHeatLineClass Ω hf i y) u⟫_ℂ=
      ∫ x : Ambient 1,(smoothHeatPosition Ω ((coordinateFrequencySplit i).symm (x,y)):ℂ)*
        conj (angularInverseIntegral (fun ξ =>
          (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ)*v ξ)
            ((coordinateFrequencySplit i).symm (x,y)))*
        angularInverseIntegral (fun ξ =>
          (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ)*u ξ)
            ((coordinateFrequencySplit i).symm (x,y)) := by
  let A := actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd
    e he a ha S hS hsum i c hsmall y
  have hu := actualShiftMajorantCoordinateLift_partialPlancherel hn hK t R M hR hscale hd
    e he a ha S hS hsum i c hc hsmall hglobal y u
  have hv := actualShiftMajorantCoordinateLift_partialPlancherel hn hK t R M hR hscale hd
    e he a ha S hS hsum i c hc hsmall hglobal y v
  rw [lineGaussianMultiplier_adjoint] at hu hv
  change ⟪v,A.lift i (angularWeightedPositionOperator (smoothHeatLineClass Ω hf i y)
    (lineGaussianClass c hc) (lineGaussianClass c hc) (adjoint (A.lift i) u))⟫_ℂ=_
  rw [← adjoint_inner_left,angularWeightedPositionOperator,comp_apply,comp_apply,
    adjoint_inner_right,angularPositionOperator_inner]
  apply integral_congr_ae
  filter_upwards [hu,hv,smoothHeatLineClass_actual Ω hf i y] with x hux hvx hσx
  change conj (adjoint (angularFourierL2 1).toContinuousLinearMap
    (boundedMultiplier (angularFrequencyMeasure 1) (lineGaussianClass c hc)
      (adjoint (A.lift i) v)) x)*
    (smoothHeatLineClass Ω hf i y x*
      adjoint (angularFourierL2 1).toContinuousLinearMap
        (boundedMultiplier (angularFrequencyMeasure 1) (lineGaussianClass c hc)
          (adjoint (A.lift i) u)) x)=_
  rw [hux,hvx,hσx,smoothHeatLine,coordinatePositionLine,linePoint_coordinate]
  ring

theorem actualShiftPositionLift_inner_integrable
    (hglobal : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤)
    (u v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))) :
    Integrable (fun y : Ambient (n+K) =>
      ⟪v,actualShiftPositionLift hn hK t R M hR hscale hd e he a ha S hS hsum
        i c hc hsmall y (smoothHeatLineClass Ω hf i y) u⟫_ℂ) := by
  let F := fun ξ : Ambient ((n+K)+1) =>
    (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ)*u ξ
  let G := fun ξ : Ambient ((n+K)+1) =>
    (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ)*v ξ
  have hmem := sourceShiftMajorant_sqrt_memLp_two hK t R M hR hd e he a ha S hS hsum hglobal
  have hF : Integrable F (angularFrequencyMeasure ((n+K)+1)) :=
    hmem.integrable_mul (Lp.memLp u)
  have hG : Integrable G (angularFrequencyMeasure ((n+K)+1)) :=
    hmem.integrable_mul (Lp.memLp v)
  have hH := inversePositionKernel_integrable
    (Complex.ofRealCLM.integrable_comp (smoothHeatPosition_integrable hf)) hF hG
  have hm := (coordinatePositionSplit_measurePreserving i).symm
    (coordinateFrequencySplit i).toHomeomorph.toMeasurableEquiv
  rw [Measure.volume_eq_prod] at hm
  have hp := hm.integrable_comp_of_integrable hH
  apply hp.integral_prod_right.congr
  exact Filter.Eventually.of_forall fun y => by
    change (∫ x : Ambient 1,
      (smoothHeatPosition Ω ((coordinateFrequencySplit i).symm (x,y)):ℂ)*
        conj (angularInverseIntegral G ((coordinateFrequencySplit i).symm (x,y)))*
          angularInverseIntegral F ((coordinateFrequencySplit i).symm (x,y)))=_
    exact (actualShiftPositionLift_inner hn hK t R M hR hscale hd e he a ha S hS hsum
      i c hc hsmall hglobal Ω hf y u v).symm

theorem actualShiftSmoothPosition_transverse_integral
    (hglobal : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤)
    (u v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))) :
    ⟪v,(smoothHeatPositionData Ω hf).fourierProduct
      (sourceShiftMajorantSqrtL2 hK t R M hR hd e he a ha S hS hsum hglobal)
      (sourceShiftMajorantSqrtL2 hK t R M hR hd e he a ha S hS hsum hglobal) u⟫_ℂ=
      ∫ y : Ambient (n+K),
        ⟪v,actualShiftPositionLift hn hK t R M hR hscale hd e he a ha S hS hsum
          i c hc hsmall y (smoothHeatLineClass Ω hf i y) u⟫_ℂ := by
  let f := sourceShiftMajorantSqrtL2 hK t R M hR hd e he a ha S hS hsum hglobal
  let F := fun ξ : Ambient ((n+K)+1) =>
    (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ)*u ξ
  let G := fun ξ : Ambient ((n+K)+1) =>
    (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ)*v ξ
  let H := fun x : Ambient ((n+K)+1) =>
    (smoothHeatPosition Ω x:ℂ)*conj (angularInverseIntegral G x)*angularInverseIntegral F x
  have hmem := sourceShiftMajorant_sqrt_memLp_two hK t R M hR hd e he a ha S hS hsum hglobal
  have hF : Integrable F (angularFrequencyMeasure ((n+K)+1)) :=
    hmem.integrable_mul (Lp.memLp u)
  have hG : Integrable G (angularFrequencyMeasure ((n+K)+1)) :=
    hmem.integrable_mul (Lp.memLp v)
  have hH : Integrable H := inversePositionKernel_integrable
    (Complex.ofRealCLM.integrable_comp (smoothHeatPosition_integrable hf)) hF hG
  have hphase (w : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)))
      (x : Ambient ((n+K)+1)) :
      (∫ ξ,f ξ*planeWave ξ x*w ξ ∂angularFrequencyMeasure ((n+K)+1))=
        angularInverseIntegral (fun ξ =>
          (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ)*w ξ) x := by
    apply integral_congr_ae
    filter_upwards [sourceShiftMajorantSqrtL2_coeFn hK t R M hR hd e he a ha S hS hsum hglobal]
      with ξ hξ
    rw [hξ]
    ring
  have hfull :
      ⟪v,(smoothHeatPositionData Ω hf).fourierProduct f f u⟫_ℂ=∫ x,H x := by
    rw [SignedPositionData.fourierProduct_inner]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change (smoothHeatPosition Ω x:ℂ)*
        conj (∫ ξ,f ξ*planeWave ξ x*v ξ ∂angularFrequencyMeasure ((n+K)+1))*
          (∫ ξ,f ξ*planeWave ξ x*u ξ ∂angularFrequencyMeasure ((n+K)+1))=H x
      rw [hphase,hphase]
  have hm := (coordinatePositionSplit_measurePreserving i).symm
    (coordinateFrequencySplit i).toHomeomorph.toMeasurableEquiv
  rw [Measure.volume_eq_prod] at hm
  have hp := hm.integrable_comp_of_integrable hH
  change Integrable (fun q : Ambient 1 × Ambient (n+K) =>
    H ((coordinateFrequencySplit i).symm q)) (volume.prod volume) at hp
  rw [hfull,← hm.integral_comp
    (coordinateFrequencySplit i).symm.toHomeomorph.measurableEmbedding]
  change (∫ q : Ambient 1 × Ambient (n+K),H ((coordinateFrequencySplit i).symm q)
    ∂volume.prod volume)=_
  rw [integral_prod_symm _ hp]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y =>
    (actualShiftPositionLift_inner hn hK t R M hR hscale hd e he a ha S hS hsum
      i c hc hsmall hglobal Ω hf y u v).symm

end HighDimPolya

end
end

/-! ## Weighted finite unit rows and their exact mass

The component weights are genuine frequency L² classes. The squared
component norms sum to the scalar weight mass, without a factor
equal to the number of row entries.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Classical
set_option backward.isDefEq.respectTransparency false

structure FourierUnitRowData (d N : ℕ) where
  weight : Ambient d → ℝ
  weight_memLp : MemLp weight 2 (angularFrequencyMeasure d)
  row : Ambient d → PiLp 2 (fun _ : Fin N => ℂ)
  row_measurable : Measurable row
  row_norm_sq : ∀ ξ,‖row ξ‖^2=1

namespace FourierUnitRowData
variable {d N : ℕ} (A : FourierUnitRowData d N)

lemma row_norm (ξ : Ambient d) : ‖A.row ξ‖=1 := by
  nlinarith only [A.row_norm_sq ξ,norm_nonneg (A.row ξ)]

lemma row_component_norm_le (i : Fin N) (ξ : Ambient d) : ‖A.row ξ i‖≤1 := by
  exact (PiLp.norm_apply_le (p := 2) (A.row ξ) i).trans_eq (A.row_norm ξ)

lemma component_memLp (i : Fin N) :
    MemLp (fun ξ => (A.weight ξ:ℂ)*A.row ξ i) 2 (angularFrequencyMeasure d) := by
  apply A.weight_memLp.norm.mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      A.weight_memLp.aestronglyMeasurable).mul
        ((PiLp.continuous_apply 2 _ i).measurable.comp A.row_measurable).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ξ => by
    change ‖(A.weight ξ:ℂ)*A.row ξ i‖≤‖A.weight ξ‖
    rw [norm_mul,Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left (A.row_component_norm_le i ξ) (norm_nonneg _)).trans_eq
      (mul_one _)

def component (i : Fin N) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  (A.component_memLp i).toLp (fun ξ => (A.weight ξ:ℂ)*A.row ξ i)

lemma component_coeFn (i : Fin N) :
    (A.component i : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => (A.weight ξ:ℂ)*A.row ξ i := MemLp.coeFn_toLp _

def mass : ℝ := ∫ ξ,A.weight ξ^2 ∂angularFrequencyMeasure d

lemma mass_nonneg : 0≤A.mass := integral_nonneg fun _ => sq_nonneg _

/-- Exact row mass identity. No normalization estimate is assumed. -/
theorem component_mass : (∑ i,‖A.component i‖^2)=A.mass := by
  have hi (i : Fin N) : Integrable (fun ξ => ‖A.component i ξ‖^2)
      (angularFrequencyMeasure d) :=
    (Lp.memLp (A.component i)).integrable_norm_pow (by decide : (2:ℕ)≠0)
  simp_rw [sq_norm_L2_eq_integral]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  have he : ∀ᵐ ξ ∂angularFrequencyMeasure d,∀ i : Fin N,
      A.component i ξ=(A.weight ξ:ℂ)*A.row ξ i := by
    exact (ae_all_iff.mpr fun i => A.component_coeFn i)
  filter_upwards [he] with ξ hξ
  simp_rw [hξ,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [← Finset.mul_sum,← PiLp.norm_sq_eq_of_L2,A.row_norm_sq,mul_one]

end FourierUnitRowData

namespace SignedPositionData
variable {d N : ℕ} (r : SignedPositionData d) (A B : FourierUnitRowData d N)

def unitRowProduct : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
    Lp ℂ 2 (angularFrequencyMeasure d) := r.rowProduct A.component B.component

theorem unitRowProduct_traceNorm_le :
    extendedTraceNorm (r.unitRowProduct A B)≤
      ENNReal.ofReal ((∫ x,|r.value x|)*Real.sqrt A.mass*Real.sqrt B.mass) := by
  simpa only [unitRowProduct,A.component_mass,B.component_mass] using
    r.rowProduct_traceNorm_le A.component B.component

theorem unitRowProduct_isTraceClass : IsTraceClass (r.unitRowProduct A B) :=
  (r.unitRowProduct_traceNorm_le A B).trans_lt ENNReal.ofReal_lt_top

end SignedPositionData
end HighDimPolya

end
end

/-! ## Rough heat-remainder blocks have the source trace norm bound

The position multiplier is exactly `indicator Ω - G(exp(Delta/4) indicator Ω)`.
Each weighted unit-row product is built through that multiplier's absolute
measure and sign. Two such products produce the row-difference block.
No rough-L¹, trace norm, or Fourier kernel estimate is a premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Classical ContDiff
set_option backward.isDefEq.respectTransparency false

lemma roughHeatPosition_measurable {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    Measurable (roughHeatPosition Ω) := by
  exact (measurable_const.indicator hs).sub
    (heatPositionCutoff_contDiff.continuous.comp
      (positionHeatAverage_continuous hf (by norm_num : (0:ℝ)<1/4))).measurable

def actualRoughPositionData {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) : SignedPositionData d where
  value := roughHeatPosition Ω
  measurable := roughHeatPosition_measurable hs hf
  integrable := roughHeatPosition_integrable hs hf

/-- One rough block between weighted unit rows. -/
def actualRoughRowProduct {d N : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) (A B : FourierUnitRowData d N) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (actualRoughPositionData hs hf).unitRowProduct A B

/-- The two row systems have the same scalar weights. They represent
the rotated row and the constant-coordinate reference respectively. -/
def actualRoughDifferenceBlock {d N M : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) (A B : FourierUnitRowData d N)
    (C D : FourierUnitRowData d M) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  actualRoughRowProduct hs hf A B-actualRoughRowProduct hs hf C D

theorem actualRoughRowProduct_traceNorm_le {d N : ℕ} (hd : 0<d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (A B : FourierUnitRowData d N) :
    extendedTraceNorm (actualRoughRowProduct hs hf A B)≤
      ENNReal.ofReal ((8*realVolume Ω*heatDeficit Ω ((d:ℝ)/2))*
        Real.sqrt A.mass*Real.sqrt B.mass) := by
  refine ((actualRoughPositionData hs hf).unitRowProduct_traceNorm_le A B).trans ?_
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (roughHeatPosition_L1_le hd hs hp hf) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- Source equation (rough), with a fixed constant sixteen. The scalar
mass is the integral of each squared Fourier weight. -/
theorem actualRoughDifferenceBlock_traceNorm_le {d N M : ℕ} (hd : 0<d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (A B : FourierUnitRowData d N) (C D : FourierUnitRowData d M)
    (hA : A.weight=C.weight) (hB : B.weight=D.weight) :
    extendedTraceNorm (actualRoughDifferenceBlock hs hf A B C D)≤
      ENNReal.ofReal ((16*realVolume Ω*heatDeficit Ω ((d:ℝ)/2))*
        Real.sqrt A.mass*Real.sqrt B.mass) := by
  have hC : C.mass=A.mass := by simp only [FourierUnitRowData.mass,← hA]
  have hD : D.mass=B.mass := by simp only [FourierUnitRowData.mass,← hB]
  have hloss : 0≤heatDeficit Ω ((d:ℝ)/2) :=
    (heatDeficit_bounds hd hs hp hf (by positivity : (0:ℝ)<(d:ℝ)/2)).1.le
  have hV : 0≤realVolume Ω := ENNReal.toReal_nonneg
  refine (extendedTraceNorm_sub_le _ _).trans
    ((add_le_add (actualRoughRowProduct_traceNorm_le hd hs hp hf A B)
      (actualRoughRowProduct_traceNorm_le hd hs hp hf C D)).trans_eq ?_)
  rw [hC,hD,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem actualRoughDifferenceBlock_isTraceClass {d N M : ℕ} (hd : 0<d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (A B : FourierUnitRowData d N) (C D : FourierUnitRowData d M)
    (hA : A.weight=C.weight) (hB : B.weight=D.weight) :
    IsTraceClass (actualRoughDifferenceBlock hs hf A B C D) :=
  (actualRoughDifferenceBlock_traceNorm_le hd hs hp hf A B C D hA hB).trans_lt
    ENNReal.ofReal_lt_top

end HighDimPolya

end
end

/-! ## Exact double Fourier kernel of the signed factorization

Fubini is justified by a literal integrable triple product. The identity
holds on all actual frequency L² inputs, since each weight times an
input is L¹ by Holder. The phase is exactly `-i x dot (xi-eta)`.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

namespace SignedPositionData
variable {d : ℕ} (r : SignedPositionData d)

theorem fourierProduct_double_kernel_integrable
    (g f u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    Integrable (fun p : Ambient d × Ambient d =>
      conj (g p.1*v p.1)*(f p.2*u p.2)*
        angularFourier (fun x => (r.value x:ℂ)) (p.1-p.2))
          ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) := by
  have hr : Integrable (fun x => (r.value x:ℂ)) :=
    Complex.ofRealCLM.integrable_comp r.integrable
  have hc : Continuous (angularFourier (fun x => (r.value x:ℂ))) := by
    apply continuous_of_dominated (bound := fun x => |r.value x|)
    · intro ξ
      exact (hr.bdd_mul
        (show Continuous (fun x : Ambient d =>
          Complex.exp (-(↑(⟪x,ξ⟫_ℝ)*Complex.I))) from by fun_prop).aestronglyMeasurable
        (c := 1) (Filter.Eventually.of_forall fun x => by
          rw [show -(↑(⟪x,ξ⟫_ℝ)*Complex.I)=↑(-⟪x,ξ⟫_ℝ)*Complex.I by simp,
            Complex.norm_exp_ofReal_mul_I])).aestronglyMeasurable
    · intro ξ
      exact Filter.Eventually.of_forall fun x => by
        rw [norm_mul,show -(↑(⟪x,ξ⟫_ℝ)*Complex.I)=↑(-⟪x,ξ⟫_ℝ)*Complex.I by simp,
          Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    · exact r.integrable.abs
    · exact Filter.Eventually.of_forall fun x => by fun_prop
  have hgv := (Lp.memLp g).integrable_mul (Lp.memLp v)
  have hconj : Integrable (fun ξ => conj (g ξ*v ξ)) (angularFrequencyMeasure d) :=
    (RCLike.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp hgv
  have hfu := (Lp.memLp f).integrable_mul (Lp.memLp u)
  apply (hconj.mul_prod hfu).mul_bdd
    (hc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p => by
    unfold angularFourier
    calc _≤∫ x,‖Complex.exp (-(↑(⟪x,p.1-p.2⟫_ℝ)*Complex.I))*(r.value x:ℂ)‖ :=
      norm_integral_le_integral_norm _
    _=∫ x,|r.value x| := by
      congr 1
      funext x
      rw [norm_mul,show -(↑(⟪x,p.1-p.2⟫_ℝ)*Complex.I)=
        ↑(-⟪x,p.1-p.2⟫_ℝ)*Complex.I by simp,
        Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

lemma phase_pair (x ξ η : Ambient d) :
    conj (planeWave ξ x)*planeWave η x=
      Complex.exp (-(↑(⟪x,ξ-η⟫_ℝ)*Complex.I)) := by
  rw [planeWave_conj,planeWave,← Complex.exp_add,inner_sub_right,Complex.ofReal_sub]
  congr 1
  ring

set_option maxHeartbeats 1200000 in
theorem fourierProduct_double_kernel (g f u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ⟪v,r.fourierProduct g f u⟫_ℂ=
      ∫ p : Ambient d × Ambient d,
        conj (g p.1*v p.1)*(f p.2*u p.2)*
          angularFourier (fun x => (r.value x:ℂ)) (p.1-p.2)
            ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d) := by
  let μ := angularFrequencyMeasure d
  let gv : Ambient d → ℂ := fun ξ => g ξ*v ξ
  let fu : Ambient d → ℂ := fun η => f η*u η
  have hgv : Integrable gv μ := (Lp.memLp g).integrable_mul (Lp.memLp v)
  have hfu : Integrable fu μ := (Lp.memLp f).integrable_mul (Lp.memLp u)
  have hconj : Integrable (fun ξ => conj (gv ξ)) μ :=
    (RCLike.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp hgv
  have hr : Integrable (fun x => (r.value x:ℂ)) :=
    Complex.ofRealCLM.integrable_comp r.integrable
  let F : Ambient d → Ambient d × Ambient d → ℂ := fun x p =>
    (r.value x:ℂ)*(conj (gv p.1)*fu p.2)*
      (conj (planeWave p.1 x)*planeWave p.2 x)
  have hF : Integrable (Function.uncurry F) (volume.prod (μ.prod μ)) := by
    have hh := hr.mul_prod (hconj.mul_prod hfu)
    have hp : Continuous (fun z : Ambient d × (Ambient d × Ambient d) =>
        conj (planeWave z.2.1 z.1)*planeWave z.2.2 z.1) := by
      unfold planeWave
      fun_prop
    exact hh.mul_bdd (c := 1) hp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        simp only [norm_mul,Complex.norm_conj,planeWave_norm,mul_one,le_refl])
  rw [r.fourierProduct_inner]
  have he (x : Ambient d) :
      (r.value x:ℂ)*conj (∫ ξ,g ξ*planeWave ξ x*v ξ ∂μ)*
        (∫ η,f η*planeWave η x*u η ∂μ)=∫ p,F x p ∂μ.prod μ := by
    rw [← integral_conj]
    have hg : (fun ξ : Ambient d => conj (g ξ*planeWave ξ x*v ξ))=
        (fun ξ => conj (gv ξ)*conj (planeWave ξ x)) := by
      funext ξ
      dsimp only [gv]
      simp only [map_mul]
      ring
    have hf : (fun η : Ambient d => f η*planeWave η x*u η)=
        (fun η => fu η*planeWave η x) := by
      funext η
      dsimp only [fu]
      ring
    rw [hg,hf,mul_assoc,← integral_prod_mul,← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by dsimp only [F]; ring
  change (∫ x,(r.value x:ℂ)*conj (∫ ξ,g ξ*planeWave ξ x*v ξ ∂μ)*
    (∫ η,f η*planeWave η x*u η ∂μ))=_
  simp_rw [he]
  rw [integral_integral_swap hF]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only [F]
    have hp : (fun x : Ambient d => (r.value x:ℂ)*(conj (gv p.1)*fu p.2)*
        (conj (planeWave p.1 x)*planeWave p.2 x))=
        (fun x => (conj (gv p.1)*fu p.2)*
          (Complex.exp (-(↑(⟪x,p.1-p.2⟫_ℝ)*Complex.I))*(r.value x:ℂ))) := by
      funext x
      rw [phase_pair]
      ring
    rw [hp,integral_const_mul]
    rfl

end SignedPositionData
end HighDimPolya

end
end

/-! ## Row-difference kernel of the rough heat block

The formula holds on every pair of actual frequency L² classes. It
retains both scalar weights, both finite unit rows, and the Fourier
transform of the rough remainder. No kernel identity is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped InnerProductSpace ENNReal Classical ComplexConjugate ContDiff
set_option backward.isDefEq.respectTransparency false

namespace SignedPositionData
variable {d N : ℕ} (r : SignedPositionData d) (A B : FourierUnitRowData d N)

def unitRowKernel (u v : Lp ℂ 2 (angularFrequencyMeasure d))
    (p : Ambient d × Ambient d) : ℂ :=
        ((A.weight p.1*B.weight p.2:ℝ):ℂ)*⟪A.row p.1,B.row p.2⟫_ℂ*
          (conj (v p.1)*u p.2)*
            angularFourier (fun x => (r.value x:ℂ)) (p.1-p.2)

set_option maxHeartbeats 1600000 in
lemma unitRowKernel_ae_sum (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    (fun p : Ambient d × Ambient d =>
      ∑ i,conj (A.component i p.1*v p.1)*(B.component i p.2*u p.2)*
        angularFourier (fun x => (r.value x:ℂ)) (p.1-p.2))=ᵐ[
      (angularFrequencyMeasure d).prod (angularFrequencyMeasure d)] r.unitRowKernel A B u v := by
  have hA : ∀ᵐ p ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d),
      ∀ i : Fin N,A.component i p.1=(A.weight p.1:ℂ)*A.row p.1 i := by
    exact ae_all_iff.mpr fun i =>
      (quasiMeasurePreserving_fst (μ := angularFrequencyMeasure d)
        (ν := angularFrequencyMeasure d)).ae (A.component_coeFn i)
  have hB : ∀ᵐ p ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d),
      ∀ i : Fin N,B.component i p.2=(B.weight p.2:ℂ)*B.row p.2 i := by
    exact ae_all_iff.mpr fun i =>
      (quasiMeasurePreserving_snd (μ := angularFrequencyMeasure d)
        (ν := angularFrequencyMeasure d)).ae (B.component_coeFn i)
  filter_upwards [hA,hB] with p hAp hBp
  dsimp only [unitRowKernel]
  simp_rw [hAp,hBp,PiLp.inner_apply]
  simp_rw [show ∀ i : Fin N,
      conj ((A.weight p.1:ℂ)*A.row p.1 i*v p.1)*
        ((B.weight p.2:ℂ)*B.row p.2 i*u p.2)*
          angularFourier (fun x => (r.value x:ℂ)) (p.1-p.2)=
      ((A.weight p.1:ℂ)*(B.weight p.2:ℂ))*
        (conj (A.row p.1 i)*B.row p.2 i)*(conj (v p.1)*u p.2)*
          angularFourier (fun x => (r.value x:ℂ)) (p.1-p.2) from fun i => by
    simp only [map_mul,Complex.conj_ofReal]; ring]
  simp only [← Finset.mul_sum,← Finset.sum_mul,RCLike.inner_apply',Complex.ofReal_mul]

theorem unitRowKernel_integrable (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    Integrable (r.unitRowKernel A B u v)
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) :=
  (integrable_finsetSum _ (fun i _ =>
    r.fourierProduct_double_kernel_integrable (A.component i) (B.component i) u v)).congr
      (r.unitRowKernel_ae_sum A B u v)

theorem unitRowProduct_double_kernel (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ⟪v,r.unitRowProduct A B u⟫_ℂ=
      ∫ p,r.unitRowKernel A B u v p
        ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d) := by
  simp only [unitRowProduct,rowProduct,_root_.sum_apply,inner_sum]
  simp_rw [r.fourierProduct_double_kernel]
  rw [← integral_finsetSum _ (fun i _ =>
    r.fourierProduct_double_kernel_integrable (A.component i) (B.component i) u v)]
  exact integral_congr_ae (r.unitRowKernel_ae_sum A B u v)

end SignedPositionData

theorem actualRoughRowProduct_double_kernel {d N : ℕ}
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (A B : FourierUnitRowData d N) (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ⟪v,actualRoughRowProduct hs hf A B u⟫_ℂ=
      ∫ p : Ambient d × Ambient d,
        ((A.weight p.1*B.weight p.2:ℝ):ℂ)*⟪A.row p.1,B.row p.2⟫_ℂ*
          (conj (v p.1)*u p.2)*
            angularFourier (fun x => (roughHeatPosition Ω x:ℂ)) (p.1-p.2)
              ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d) :=
  (actualRoughPositionData hs hf).unitRowProduct_double_kernel A B u v

theorem actualRoughDifferenceBlock_double_kernel {d N M : ℕ}
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (A B : FourierUnitRowData d N) (C D : FourierUnitRowData d M)
    (hA : A.weight=C.weight) (hB : B.weight=D.weight)
    (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ⟪v,actualRoughDifferenceBlock hs hf A B C D u⟫_ℂ=
      ∫ p : Ambient d × Ambient d,
        ((A.weight p.1*B.weight p.2:ℝ):ℂ)*
          (⟪A.row p.1,B.row p.2⟫_ℂ-⟪C.row p.1,D.row p.2⟫_ℂ)*
            (conj (v p.1)*u p.2)*
              angularFourier (fun x => (roughHeatPosition Ω x:ℂ)) (p.1-p.2)
                ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d) := by
  let r := actualRoughPositionData hs hf
  rw [actualRoughDifferenceBlock,_root_.sub_apply,inner_sub_right,
    actualRoughRowProduct_double_kernel,actualRoughRowProduct_double_kernel]
  change (∫ p,r.unitRowKernel A B u v p
    ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d))-
    (∫ p,r.unitRowKernel C D u v p
      ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d))=_
  rw [← integral_sub (r.unitRowKernel_integrable A B u v)
    (r.unitRowKernel_integrable C D u v)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only [Pi.sub_apply,SignedPositionData.unitRowKernel,r,actualRoughPositionData]
    rw [← hA,← hB]
    ring

end HighDimPolya

end
end

/-! ## Bounded complex endpoint functions

The representative is part of the data. Products and conjugates keep
the pointwise bound, so this includes the phases in the row expansion.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

structure EndpointUnitMask (d : ℕ) where
  weight : Ambient d → ℂ
  measurable_weight : Measurable weight
  norm_le_one : ∀ ξ,‖weight ξ‖ ≤ 1

namespace EndpointUnitMask
variable {d : ℕ}

def one : EndpointUnitMask d where
  weight := fun _ => 1
  measurable_weight := measurable_const
  norm_le_one := fun _ => by simp

def zero : EndpointUnitMask d where
  weight := fun _ => 0
  measurable_weight := measurable_const
  norm_le_one := fun _ => by simp

def ofReal (f : Ambient d → ℝ) (hf : Measurable f) (hb : ∀ ξ,‖f ξ‖ ≤ 1) :
    EndpointUnitMask d where
  weight := fun ξ => (f ξ:ℂ)
  measurable_weight := Complex.continuous_ofReal.measurable.comp hf
  norm_le_one := fun ξ => by rw [Complex.norm_real]; exact hb ξ

def neg (a : EndpointUnitMask d) : EndpointUnitMask d where
  weight := fun ξ => -a.weight ξ
  measurable_weight := a.measurable_weight.neg
  norm_le_one := fun ξ => by simpa only [norm_neg] using a.norm_le_one ξ

def mul (a b : EndpointUnitMask d) : EndpointUnitMask d where
  weight := fun ξ => a.weight ξ*b.weight ξ
  measurable_weight := a.measurable_weight.mul b.measurable_weight
  norm_le_one := fun ξ => by
    rw [norm_mul]
    exact (mul_le_mul (a.norm_le_one ξ) (b.norm_le_one ξ)
      (norm_nonneg _) (by norm_num)).trans_eq (by ring)

def conjugate (a : EndpointUnitMask d) : EndpointUnitMask d where
  weight := fun ξ => conj (a.weight ξ)
  measurable_weight := Complex.continuous_conj.measurable.comp a.measurable_weight
  norm_le_one := fun ξ => by simpa only [Complex.norm_conj] using a.norm_le_one ξ

def product : List (EndpointUnitMask d) → EndpointUnitMask d
  | [] => one
  | a::as => a.mul (product as)

lemma product_weight (as : List (EndpointUnitMask d)) (ξ : Ambient d) :
    (product as).weight ξ=(as.map fun a => a.weight ξ).prod := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [product,mul,List.map_cons,List.prod_cons,ih]

def linfty (a : EndpointUnitMask d) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (memLp_top_of_bound a.measurable_weight.aestronglyMeasurable 1
    (Filter.Eventually.of_forall a.norm_le_one)).toLp a.weight

lemma linfty_actual (a : EndpointUnitMask d) :
    (a.linfty : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] a.weight :=
  MemLp.coeFn_toLp _

def multiplier (a : EndpointUnitMask d) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  boundedMultiplier (angularFrequencyMeasure d) a.linfty

lemma multiplier_actual (a : EndpointUnitMask d)
    (u : Lp ℂ 2 (angularFrequencyMeasure d)) :
    (a.multiplier u : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => a.weight ξ*u ξ := by
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) a.linfty u,
    a.linfty_actual] with ξ h h'
  change boundedMultiplier (angularFrequencyMeasure d) a.linfty u ξ=_
  rw [h,h']

lemma multiplier_norm_le_one (a : EndpointUnitMask d) : ‖a.multiplier‖ ≤ 1 := by
  apply boundedMultiplier_norm_le _ _ (by norm_num)
  filter_upwards [a.linfty_actual] with ξ h
  rw [h]
  exact a.norm_le_one ξ

lemma multiplier_mul (a b : EndpointUnitMask d) :
    (a.mul b).multiplier=a.multiplier.comp b.multiplier := by
  apply boundedMultiplier_comp_of_ae
  filter_upwards [(a.mul b).linfty_actual,a.linfty_actual,b.linfty_actual] with ξ hab ha hb
  rw [hab,ha,hb]
  rfl

lemma multiplier_one : (one : EndpointUnitMask d).multiplier=1 := by
  change boundedMultiplier (angularFrequencyMeasure d) (one : EndpointUnitMask d).linfty=1
  have h := boundedMultiplier_const_apply (angularFrequencyMeasure d)
    (one : EndpointUnitMask d).linfty 1 (one : EndpointUnitMask d).linfty_actual
  simpa only [one_smul] using h

lemma multiplier_conjugate (a : EndpointUnitMask d) :
    a.conjugate.multiplier=adjoint a.multiplier := by
  change boundedMultiplier (angularFrequencyMeasure d) a.conjugate.linfty=
    adjoint (boundedMultiplier (angularFrequencyMeasure d) a.linfty)
  rw [boundedMultiplier_adjoint]
  congr 1

end EndpointUnitMask
end HighDimPolya

end
end

/-! ## Product differences with bounded endpoints

Each term has a bounded left endpoint, one active factor, and a bounded
right endpoint. There is exactly one term per original factor.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

structure EndpointDifferenceTerm (d : ℕ) where
  left : EndpointUnitMask d
  active : EndpointUnitMask d
  right : EndpointUnitMask d

namespace EndpointDifferenceTerm
variable {d : ℕ}

def value (r : EndpointDifferenceTerm d) (ξ η : Ambient d) : ℂ :=
  r.left.weight ξ*(r.active.weight η-r.active.weight ξ)*r.right.weight η

def prependRight (a : EndpointUnitMask d) (r : EndpointDifferenceTerm d) :
    EndpointDifferenceTerm d :=
  ⟨r.left,r.active,a.mul r.right⟩

lemma prependRight_value (a : EndpointUnitMask d) (r : EndpointDifferenceTerm d)
    (ξ η : Ambient d) :
    (r.prependRight a).value ξ η=a.weight η*r.value ξ η := by
  dsimp [prependRight,value,EndpointUnitMask.mul]
  ring

def operator (P : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
    Lp ℂ 2 (angularFrequencyMeasure d)) (r : EndpointDifferenceTerm d) :=
  r.left.multiplier.comp
    ((P.comp r.active.multiplier-r.active.multiplier.comp P).comp r.right.multiplier)

end EndpointDifferenceTerm

namespace EndpointUnitMask
variable {d : ℕ}

def differenceTerms : List (EndpointUnitMask d) → List (EndpointDifferenceTerm d)
  | [] => []
  | a::as => ⟨product as,a,one⟩::(differenceTerms as).map (fun r => r.prependRight a)

lemma differenceTerms_length (as : List (EndpointUnitMask d)) :
    (differenceTerms as).length=as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [differenceTerms,List.length_cons,List.length_map,ih]

theorem product_difference (as : List (EndpointUnitMask d)) (ξ η : Ambient d) :
    (product as).weight η-(product as).weight ξ=
      ((differenceTerms as).map fun r => r.value ξ η).sum := by
  induction as with
  | nil => simp [product,one,differenceTerms]
  | cons a as ih =>
    simp only [product,mul,differenceTerms,List.map_cons,List.sum_cons,
      List.map_map]
    change a.weight η*(product as).weight η-a.weight ξ*(product as).weight ξ=
      (product as).weight ξ*(a.weight η-a.weight ξ)*1+
        ((differenceTerms as).map fun r => (r.prependRight a).value ξ η).sum
    simp_rw [EndpointDifferenceTerm.prependRight_value]
    rw [List.sum_map_mul_left,← ih]
    ring

lemma multiplier_commute (a b : EndpointUnitMask d) :
    a.multiplier.comp b.multiplier=b.multiplier.comp a.multiplier := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [a.multiplier_actual (b.multiplier u),b.multiplier_actual (a.multiplier u),
    a.multiplier_actual u,b.multiplier_actual u] with ξ hab hba ha hb
  change a.multiplier (b.multiplier u) ξ=b.multiplier (a.multiplier u) ξ
  rw [hab,hba,ha,hb]
  ring

theorem product_position_difference
    (P : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    (as : List (EndpointUnitMask d)) :
    P.comp (product as).multiplier-(product as).multiplier.comp P=
      ((differenceTerms as).map fun r => r.operator P).sum := by
  induction as with
  | nil =>
    simp only [product,multiplier_one,differenceTerms,List.map_nil,List.sum_nil]
    apply ContinuousLinearMap.ext
    intro u
    simp
  | cons a as ih =>
    simp only [product,multiplier_mul,differenceTerms,List.map_cons,List.sum_cons,
      List.map_map]
    change _=EndpointDifferenceTerm.operator P ⟨product as,a,one⟩+
      ((differenceTerms as).map fun r : EndpointDifferenceTerm d => (r.prependRight a).operator P).sum
    have hmap : ((differenceTerms as).map fun r => (r.prependRight a).operator P).sum=
        (((differenceTerms as).map fun r : EndpointDifferenceTerm d => r.operator P).sum).comp
          a.multiplier := by
      have ht (r : EndpointDifferenceTerm d) :
          (r.prependRight a).operator P=(r.operator P).comp a.multiplier := by
        simp only [EndpointDifferenceTerm.prependRight,EndpointDifferenceTerm.operator,
          multiplier_mul]
        rw [multiplier_commute a r.right]
        apply ContinuousLinearMap.ext
        intro u
        rfl
      simp_rw [ht]
      induction differenceTerms as with
      | nil => simp
      | cons r rs ihr =>
        simp only [List.map_cons,List.sum_cons,ihr,add_comp]
    rw [hmap,← ih]
    change _=(product as).multiplier.comp
      ((P.comp a.multiplier-a.multiplier.comp P).comp one.multiplier)+
        (P.comp (product as).multiplier-(product as).multiplier.comp P).comp a.multiplier
    rw [multiplier_one]
    have hc := multiplier_commute a (product as)
    have hcu (u) := congrArg (fun T : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure d) => T u) hc
    change ∀ u,a.multiplier ((product as).multiplier u)=
      (product as).multiplier (a.multiplier u) at hcu
    apply ContinuousLinearMap.ext
    intro u
    simp only [comp_apply,sub_apply,add_apply,map_sub]
    change P (a.multiplier ((product as).multiplier u))-
      a.multiplier ((product as).multiplier (P u))=
        (product as).multiplier (P (a.multiplier u))-
          (product as).multiplier (a.multiplier (P u))+
            (P ((product as).multiplier (a.multiplier u))-
              (product as).multiplier (P (a.multiplier u)))
    rw [hcu u,hcu (P u)]
    abel

theorem product_position_difference_traceNorm_le
    (P : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    (as : List (EndpointUnitMask d)) :
    extendedTraceNorm (P.comp (product as).multiplier-(product as).multiplier.comp P) ≤
      ((differenceTerms as).map fun r => extendedTraceNorm (r.operator P)).sum := by
  rw [product_position_difference]
  induction differenceTerms as with
  | nil => simp [extendedTraceNorm_zero]
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (extendedTraceNorm_add_le _ _).trans (add_le_add le_rfl ih)

end EndpointUnitMask
end HighDimPolya

end
end

/-! ## Exact endpoint and heat-splitting identities for signed Fourier products

These identities concern the operators defined through the absolute
position measure and its sign. Equality of position functions is used only
for linearity; no trace or counting estimate is a premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace SignedPositionData
variable {d : ℕ} (r : SignedPositionData d)

lemma fourierProduct_inner_inverse (g f u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ⟪v,r.fourierProduct g f u⟫_ℂ=
      ∫ x,(r.value x:ℂ)*conj (angularInverseIntegral (fun ξ => g ξ*v ξ) x)*
        angularInverseIntegral (fun ξ => f ξ*u ξ) x := by
  rw [r.fourierProduct_inner]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    have he (a b : Lp ℂ 2 (angularFrequencyMeasure d)) :
        (∫ ξ,a ξ*planeWave ξ x*b ξ ∂angularFrequencyMeasure d)=
          angularInverseIntegral (fun ξ => a ξ*b ξ) x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by
        dsimp only [angularInverseIntegral]
        ring
    dsimp only
    rw [he,he]

theorem fourierProduct_endpoints (A B : EndpointUnitMask d)
    (g f : Lp ℂ 2 (angularFrequencyMeasure d)) :
    r.fourierProduct (A.multiplier g) (B.multiplier f)=
      (adjoint A.multiplier).comp ((r.fourierProduct g f).comp B.multiplier) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [comp_apply,comp_apply,adjoint_inner_right,
    r.fourierProduct_inner_inverse,r.fourierProduct_inner_inverse]
  have hleft (x : Ambient d) :
      angularInverseIntegral (fun ξ => A.multiplier g ξ*v ξ) x=
        angularInverseIntegral (fun ξ => g ξ*A.multiplier v ξ) x := by
    apply integral_congr_ae
    filter_upwards [A.multiplier_actual g,A.multiplier_actual v] with ξ hg hv
    rw [hg,hv]
    ring
  have hright (x : Ambient d) :
      angularInverseIntegral (fun ξ => B.multiplier f ξ*u ξ) x=
        angularInverseIntegral (fun ξ => f ξ*B.multiplier u ξ) x := by
    apply integral_congr_ae
    filter_upwards [B.multiplier_actual f,B.multiplier_actual u] with ξ hf hu
    rw [hf,hu]
    ring
  simp_rw [hleft,hright]

theorem fourierProduct_add (s q : SignedPositionData d)
    (hq : ∀ x,q.value x=r.value x+s.value x)
    (g f : Lp ℂ 2 (angularFrequencyMeasure d)) :
    q.fourierProduct g f=r.fourierProduct g f+s.fourierProduct g f := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [add_apply,inner_add_right,q.fourierProduct_inner_inverse,
    r.fourierProduct_inner_inverse,s.fourierProduct_inner_inverse]
  have hi (a : SignedPositionData d) :
      Integrable (fun x => (a.value x:ℂ)*
        conj (angularInverseIntegral (fun ξ => g ξ*v ξ) x)*
          angularInverseIntegral (fun ξ => f ξ*u ξ) x) :=
    inversePositionKernel_integrable
      (Complex.ofRealCLM.integrable_comp a.integrable)
      ((Lp.memLp f).integrable_mul (Lp.memLp u))
      ((Lp.memLp g).integrable_mul (Lp.memLp v))
  rw [← integral_add (hi r) (hi s)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [hq,Complex.ofReal_add]
    ring

theorem unitRowProduct_add {N : ℕ} (s q : SignedPositionData d)
    (hq : ∀ x,q.value x=r.value x+s.value x) (A B : FourierUnitRowData d N) :
    q.unitRowProduct A B=r.unitRowProduct A B+s.unitRowProduct A B := by
  simp only [unitRowProduct,rowProduct]
  simp_rw [r.fourierProduct_add s q hq]
  exact Finset.sum_add_distrib

end SignedPositionData

def domainPositionData {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) : SignedPositionData d where
  value := Ω.indicator (fun _ => (1:ℝ))
  measurable := measurable_const.indicator hs
  integrable := domainIndicator_integrable hs hf

theorem domainPositionData_fourierProduct_heat_split {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (g f : Lp ℂ 2 (angularFrequencyMeasure d)) :
    (domainPositionData hs hf).fourierProduct g f=
      (actualRoughPositionData hs hf).fourierProduct g f+
        (smoothHeatPositionData Ω hf).fourierProduct g f := by
  apply SignedPositionData.fourierProduct_add
  intro x
  dsimp only [domainPositionData,actualRoughPositionData,smoothHeatPositionData,roughHeatPosition]
  ring

end HighDimPolya

end
end
