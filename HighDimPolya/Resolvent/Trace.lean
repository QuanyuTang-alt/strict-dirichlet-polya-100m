/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Crossings
import Mathlib.Tactic

/-! # Weighted kernels and relative traces -/

/-! ## Paired Trace Class Compression -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {source target smallSource smallTarget : Type*}
  [NormedAddCommGroup source] [InnerProductSpace ℂ source] [CompleteSpace source]
  [NormedAddCommGroup target] [InnerProductSpace ℂ target] [CompleteSpace target]
  [NormedAddCommGroup smallSource] [InnerProductSpace ℂ smallSource] [CompleteSpace smallSource]
  [NormedAddCommGroup smallTarget] [InnerProductSpace ℂ smallTarget] [CompleteSpace smallTarget]

omit [CompleteSpace source] [CompleteSpace target] [CompleteSpace smallSource] in
theorem extendedTraceNorm_comp_linearIsometry_le (operator : source →L[ℂ] target)
    (embed : smallSource →ₗᵢ[ℂ] source) :
    extendedTraceNorm (operator.comp embed.toContinuousLinearMap) ≤ extendedTraceNorm operator := by
  apply (extendedTraceNorm_le_iff _ _).2
  intro count inputs hinput outputs houtput
  have he : Orthonormal ℂ (fun idx => embed (inputs idx)) := by
    rw [orthonormal_iff_ite]
    intro left right
    rw [embed.inner_map_map]
    exact (orthonormal_iff_ite.mp hinput) left right
  exact finite_orthonormal_trace_le operator he houtput

omit [CompleteSpace source] in
theorem extendedTraceNorm_cross_isometry_le (operator : source →L[ℂ] target)
    (input : smallSource →ₗᵢ[ℂ] source) (output : smallTarget →ₗᵢ[ℂ] target) :
    extendedTraceNorm ((adjoint output.toContinuousLinearMap).comp (operator.comp input.toContinuousLinearMap)) ≤
      extendedTraceNorm operator := by
  rw [← extendedTraceNorm_adjoint_eq ((adjoint output.toContinuousLinearMap).comp (operator.comp input.toContinuousLinearMap)),
    adjoint_comp,adjoint_adjoint]
  exact (extendedTraceNorm_comp_linearIsometry_le (adjoint (operator.comp input.toContinuousLinearMap)) output).trans
    ((le_of_eq (extendedTraceNorm_adjoint_eq _)).trans (extendedTraceNorm_comp_linearIsometry_le operator input))

private theorem pairedLinearIsometry_norm_le_one {left right : Type*}
    [NormedAddCommGroup left] [NormedSpace ℂ left]
    [NormedAddCommGroup right] [NormedSpace ℂ right] (embed : left →ₗᵢ[ℂ] right) :
    ‖embed.toContinuousLinearMap‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro point
  change ‖embed point‖ ≤ 1*‖point‖
  rw [embed.norm_map,one_mul]

theorem hilbertSchmidtEnergy_cross_isometry_le {ι κ : Type*} (operator : source →L[ℂ] target)
    (input : smallSource →ₗᵢ[ℂ] source) (output : smallTarget →ₗᵢ[ℂ] target)
    (localBasis : HilbertBasis ι ℂ smallSource) (basis : HilbertBasis κ ℂ source) :
    hilbertSchmidtEnergy ((adjoint output.toContinuousLinearMap).comp (operator.comp input.toContinuousLinearMap)) localBasis ≤
      hilbertSchmidtEnergy operator basis := by
  have hinput : ENNReal.ofReal (‖input.toContinuousLinearMap‖^2) ≤ 1 := by
    simpa only [one_pow,ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (pairedLinearIsometry_norm_le_one input) 2)
  have houtput : ENNReal.ofReal (‖adjoint output.toContinuousLinearMap‖^2) ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    simpa only [one_pow,ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (pairedLinearIsometry_norm_le_one output) 2)
  refine (hilbertSchmidtEnergy_comp_left _ _ localBasis).trans ?_
  calc
    _ ≤ 1 * hilbertSchmidtEnergy (operator.comp input.toContinuousLinearMap) localBasis :=
      mul_le_mul' houtput le_rfl
    _ = _ := one_mul _
    _ ≤ hilbertSchmidtEnergy operator basis * ENNReal.ofReal (‖input.toContinuousLinearMap‖^2) :=
      hilbertSchmidtEnergy_comp_right operator input.toContinuousLinearMap localBasis basis
    _ ≤ hilbertSchmidtEnergy operator basis * 1 := mul_le_mul' le_rfl hinput
    _ = _ := mul_one _

omit [CompleteSpace source] in
theorem hilbertSchmidtEnergy_le_of_extendedTraceNorm_finite {ι : Type*}
    (operator : source →L[ℂ] target) (basis : HilbertBasis ι ℂ source)
    (htrace : extendedTraceNorm operator < ⊤) :
    hilbertSchmidtEnergy operator basis ≤ ENNReal.ofReal ((extendedTraceNorm operator).toReal^2) := by
  rw [hilbertSchmidtEnergy,tsum_eq_iSup_sum]
  apply iSup_le
  intro sectionSet
  let subspace := Submodule.span ℂ ((sectionSet.image (fun idx => basis idx)):Set source)
  let : FiniteDimensional ℂ subspace := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  let : CompleteSpace subspace := FiniteDimensional.completeSpace ℂ subspace
  let localBasis := OrthonormalBasis.span basis.orthonormal sectionSet
  let inclusion : subspace →ₗᵢ[ℂ] source := subspace.subtypeₗᵢ
  let sectionOp := operator.comp inclusion.toContinuousLinearMap
  have hnorm := extendedTraceNorm_comp_linearIsometry_le operator inclusion
  have hreal := ENNReal.toReal_mono htrace.ne hnorm
  have he : hilbertSchmidtEnergy sectionOp localBasis.toHilbertBasis =
      ∑ idx ∈ sectionSet, ENNReal.ofReal (‖operator (basis idx)‖^2) := by
    rw [hilbertSchmidtEnergy,tsum_fintype,← Finset.sum_coe_sort sectionSet
      (fun idx => ENNReal.ofReal (‖operator (basis idx)‖^2))]
    apply Finset.sum_congr rfl
    intro idx _
    have hb : localBasis.toHilbertBasis idx = localBasis idx :=
      congrFun (OrthonormalBasis.coe_toHilbertBasis localBasis) idx
    have hv : inclusion (localBasis idx) = basis idx.val :=
      OrthonormalBasis.span_apply basis.orthonormal sectionSet idx
    rw [hb]
    change ENNReal.ofReal (‖operator (inclusion (localBasis idx))‖^2) = _
    rw [hv]
  have hfin : hilbertSchmidtEnergy sectionOp localBasis.toHilbertBasis < ⊤ := by
    rw [he]
    exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
  let singular := fun idx : PairedPositiveSingularIndex sectionOp => pairedEdgeSingularValue sectionOp idx.val
  have hσ (idx : PairedPositiveSingularIndex sectionOp) : 0 ≤ singular idx := idx.property.le
  have hsum : (∑ idx,singular idx^2) ≤ (∑ idx,singular idx)^2 := by
    rw [pow_two (∑ idx,singular idx),Finset.sum_mul]
    apply Finset.sum_le_sum
    intro idx _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun col _ => hσ col) (Finset.mem_univ idx)) (hσ idx)
  rw [← he,← ENNReal.ofReal_toReal hfin.ne]
  apply ENNReal.ofReal_le_ofReal
  rw [pairedEdge_energy_eq_sum_singular_sq]
  exact hsum.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun idx _ => hσ idx)
    ((pairedEdge_sum_singularValue_le_traceNorm sectionOp).trans hreal) 2)

omit [CompleteSpace source] in
theorem isCompactOperator_of_extendedTraceNorm_finite {ι : Type*}
    (operator : source →L[ℂ] target) (basis : HilbertBasis ι ℂ source)
    (htrace : extendedTraceNorm operator < ⊤) : IsCompactOperator operator :=
  isCompactOperator_of_hilbertSchmidtEnergy_lt_top operator basis
    ((hilbertSchmidtEnergy_le_of_extendedTraceNorm_finite operator basis htrace).trans_lt ENNReal.ofReal_lt_top)

end HighDimPolya

end
end

/-! ## The compression trace of an integrable measurable complex symbol

The formula uses the Fourier inclusion and its plane-wave kernel.
Tonelli proves absolute convergence before the complex sum is interchanged.
Continuity of the symbol is not required.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000 in
theorem measurable_complex_compression_trace {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (q : Ambient d → ℂ) (hi : Integrable q (angularFrequencyMeasure d))
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : (Q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] q)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    Summable (fun i => ‖⟪b i,domainMultiplierCompression hs Q (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,domainMultiplierCompression hs Q (b i)⟫_ℂ)=
      (realVolume Ω:ℂ)*(∫ ξ,q ξ ∂angularFrequencyMeasure d) := by
  let μ := angularFrequencyMeasure d
  let f (i : ι) (ξ : Ambient d) : ℂ :=
    q ξ*(‖⟪b i,planeWaveVector Ω ξ⟫_ℂ‖^2:ℝ)
  have hf (i : ι) : Integrable (f i) μ := by
    apply (hi.norm.const_mul (realVolume Ω)).mono'
      (hi.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp
          ((continuous_const.inner (continuous_planeWaveVector Ω)).norm.pow 2)).aestronglyMeasurable)
    apply Eventually.of_forall
    intro ξ
    change ‖q ξ*(‖⟪b i,planeWaveVector Ω ξ⟫_ℂ‖^2:ℝ)‖≤realVolume Ω*‖q ξ‖
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (b i)
      (planeWaveVector Ω ξ) (𝕜 := ℂ)) 2
    rw [b.orthonormal.norm_eq_one,one_mul,planeWaveVector_real_sq_norm] at h
    nlinarith only [h,norm_nonneg (q ξ)]
  have hnorm (i : ι) (ξ : Ambient d) :
      ENNReal.ofReal (‖f i ξ‖)=ENNReal.ofReal ‖q ξ‖*
        ENNReal.ofReal (‖⟪b i,planeWaveVector Ω ξ⟫_ℂ‖^2) := by
    simp only [f,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
      ENNReal.ofReal_mul (norm_nonneg _)]
  have hsum : Summable (fun i => ∫ ξ,‖f i ξ‖ ∂μ) := by
    apply (ENNReal.summable_toReal (show
      (∑' i,ENNReal.ofReal (∫ ξ,‖f i ξ‖ ∂μ))≠⊤ from ?_)).congr
    · intro i
      exact ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)
    · simp_rw [ofReal_integral_eq_lintegral_ofReal (hf _).norm
        (Eventually.of_forall fun _ => norm_nonneg _)]
      rw [← lintegral_tsum (fun i => (hf i).aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal)]
      simp_rw [hnorm,ENNReal.tsum_mul_left,tsum_ofReal_norm_sq_inner,
        planeWaveVector_real_sq_norm]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hi.norm
          (Eventually.of_forall fun _ => norm_nonneg _)]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  have hdiag (i : ι) :
      ⟪b i,domainMultiplierCompression hs Q (b i)⟫_ℂ=∫ ξ,f i ξ ∂μ := by
    rw [domainMultiplierCompression,comp_apply,adjoint_inner_right,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [angularFourierL2_zeroExtend_coeFn hs (b i),
      boundedMultiplier_coeFn μ Q (domainFourierIsometry hs (b i)),hQ] with ξ hU hM hq
    change ⟪domainFourierIsometry hs (b i) ξ,
      boundedMultiplier μ Q (domainFourierIsometry hs (b i)) ξ⟫_ℂ=f i ξ
    change domainFourierIsometry hs (b i) ξ=⟪planeWaveVector Ω ξ,b i⟫_ℂ at hU
    rw [hM,hq,hU,RCLike.inner_apply']
    change _=q ξ*(‖⟪b i,planeWaveVector Ω ξ⟫_ℂ‖^2:ℝ)
    rw [norm_inner_symm]
    have he := Complex.conj_mul' ⟪planeWaveVector Ω ξ,b i⟫_ℂ
    calc
      _ = q ξ*((starRingEnd ℂ) ⟪planeWaveVector Ω ξ,b i⟫_ℂ*
        ⟪planeWaveVector Ω ξ,b i⟫_ℂ) := by ring
      _ = _ := by
        exact congrArg (fun w : ℂ => q ξ*w) (by simpa only [Complex.ofReal_pow] using he)
  constructor
  · simp_rw [hdiag]
    exact hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_integral_le_integral_norm _)
  · simp_rw [hdiag]
    rw [integral_tsum_of_summable_integral_norm hf hsum]
    have he (ξ : Ambient d) : (∑' i,f i ξ)=q ξ*(realVolume Ω:ℂ) := by
      have h := (hasSum_norm_sq_inner b (planeWaveVector Ω ξ)).mapL
        Complex.ofRealCLM
      rw [planeWaveVector_real_sq_norm] at h
      exact (h.mul_left (q ξ)).tsum_eq
    simp_rw [he]
    rw [integral_mul_const,mul_comm]

end HighDimPolya

end
end

/-! ## Two HS factors of an integrable complex compression

The factors use the fixed functions sqrt(|q|) and q/sqrt(|q|),
including q=0. Their product is the original Fourier compression.
Both HS norms are computed from the integral of |q|.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

def complexSymbolRoot (w : ℂ) : ℂ := (Real.sqrt ‖w‖ : ℝ)
def complexSymbolRemainder (w : ℂ) : ℂ := w/complexSymbolRoot w

lemma complexSymbolRoot_norm_sq (w : ℂ) :
    ‖complexSymbolRoot w‖^2=‖w‖ := by
  rw [complexSymbolRoot,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (norm_nonneg _)]

lemma complexSymbolRoot_mul_remainder (w : ℂ) :
    complexSymbolRoot w*complexSymbolRemainder w=w := by
  by_cases hw : w=0
  · simp [complexSymbolRoot,complexSymbolRemainder,hw]
  · have hr : complexSymbolRoot w≠0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hw)).ne'
    dsimp only [complexSymbolRemainder]
    exact mul_div_cancel₀ w hr

lemma complexSymbolRemainder_norm_sq (w : ℂ) :
    ‖complexSymbolRemainder w‖^2=‖w‖ := by
  by_cases hw : w=0
  · simp [complexSymbolRemainder,hw]
  · rw [complexSymbolRemainder,norm_div,div_pow,complexSymbolRoot_norm_sq]
    field_simp

lemma complexSymbolRemainder_norm (w : ℂ) :
    ‖complexSymbolRemainder w‖=‖complexSymbolRoot w‖ := by
  nlinarith only [complexSymbolRoot_norm_sq w,complexSymbolRemainder_norm_sq w,
    norm_nonneg (complexSymbolRoot w),norm_nonneg (complexSymbolRemainder w)]

lemma measurable_complexSymbolRoot : Measurable complexSymbolRoot :=
  Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
    continuous_norm.measurable)

lemma measurable_complexSymbolRemainder : Measurable complexSymbolRemainder :=
  measurable_id.div measurable_complexSymbolRoot

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (q : X → ℂ)
  (hq : Measurable q) (hi : Integrable q μ)

include hq hi in
lemma complexSymbolRoot_memLp_two :
    MemLp (fun x => complexSymbolRoot (q x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_complexSymbolRoot.comp hq).aestronglyMeasurable).mpr
  change Integrable (fun x => ‖complexSymbolRoot (q x)‖^2) μ
  simpa only [complexSymbolRoot_norm_sq] using hi.norm

include hq hi in
lemma complexSymbolRemainder_memLp_two :
    MemLp (fun x => complexSymbolRemainder (q x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_complexSymbolRemainder.comp hq).aestronglyMeasurable).mpr
  change Integrable (fun x => ‖complexSymbolRemainder (q x)‖^2) μ
  simpa only [complexSymbolRemainder_norm_sq] using hi.norm

variable (B : ℝ) (hB : ∀ x,‖q x‖≤B)

include hq hB in
lemma complexSymbolRoot_memLp_top :
    MemLp (fun x => complexSymbolRoot (q x)) ⊤ μ := by
  apply memLp_top_of_bound (measurable_complexSymbolRoot.comp hq).aestronglyMeasurable
    (Real.sqrt B)
  apply Eventually.of_forall
  intro x
  change ‖complexSymbolRoot (q x)‖≤Real.sqrt B
  rw [complexSymbolRoot,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hB x)

include hq hB in
lemma complexSymbolRemainder_memLp_top :
    MemLp (fun x => complexSymbolRemainder (q x)) ⊤ μ := by
  apply (complexSymbolRoot_memLp_top μ q hq B hB).of_le
    (measurable_complexSymbolRemainder.comp hq).aestronglyMeasurable
  exact Eventually.of_forall (fun x => (complexSymbolRemainder_norm (q x)).le)

variable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

/-- If the two square-integrable factors have bounded representatives,
their column operators factor the compression of their product. -/
lemma domainMultiplierCompression_column_factor
    (r s : Lp ℂ 2 (angularFrequencyMeasure d))
    (R S Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hr : (r : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] R)
    (hs' : (s : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] S)
    (hprod : ∀ᵐ ξ ∂angularFrequencyMeasure d, Q ξ = R ξ * S ξ) :
    domainMultiplierCompression hs Q =
      (columnOperator c (weightedDomainFourierLeftColumns Ω b c r)).comp
        (columnOperator b (weightedDomainFourierColumns Ω b s)) := by
  have hstar : ((star r : Lp ℂ 2 (angularFrequencyMeasure d)) : Ambient d → ℂ)
      =ᵐ[angularFrequencyMeasure d]
        ((star R : Lp ℂ ⊤ (angularFrequencyMeasure d)) : Ambient d → ℂ) := by
    filter_upwards [Lp.coeFn_star r, Lp.coeFn_star R, hr] with ξ ha hb hc
    rw [ha, Pi.star_apply, hb, Pi.star_apply, hc]
  rw [columnOperator_weightedDomainFourierLeftColumns,
    columnOperator_weightedDomainFourierColumns,
    weightedDomainFourier_eq_bounded hs _ _ hstar, adjoint_comp,
    boundedMultiplier_adjoint, star_star, weightedDomainFourier_eq_bounded hs _ _ hs',
    domainMultiplierCompression, boundedMultiplier_comp_of_ae _ _ _ _ hprod,
    comp_assoc, comp_assoc]

set_option maxHeartbeats 1600000 in
/-- Canonically constructed factors and their exact mass. B is only a
boundedness parameter for the symbols; no trace estimate is assumed. -/
theorem measurableComplexCompression_HS_factor
    (q : Ambient d → ℂ) (hq : Measurable q)
    (hi : Integrable q (angularFrequencyMeasure d))
    (B : ℝ) (hB : ∀ ξ,‖q ξ‖≤B)
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : (Q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] q) :
    let r := (complexSymbolRoot_memLp_two _ q hq hi).toLp _
    let s := (complexSymbolRemainder_memLp_two _ q hq hi).toLp _
    let x := weightedDomainFourierLeftColumns Ω b c r
    let y := weightedDomainFourierColumns Ω b s
    domainMultiplierCompression hs Q=(columnOperator c x).comp (columnOperator b y) ∧
    ‖x‖*‖y‖=realVolume Ω*(∫ ξ,‖q ξ‖ ∂angularFrequencyMeasure d) := by
  dsimp only
  let r := (complexSymbolRoot_memLp_two _ q hq hi).toLp _
  let s := (complexSymbolRemainder_memLp_two _ q hq hi).toLp _
  let R := (complexSymbolRoot_memLp_top (angularFrequencyMeasure d) q hq B hB).toLp _
  let S := (complexSymbolRemainder_memLp_top (angularFrequencyMeasure d) q hq B hB).toLp _
  have hr : (r : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => complexSymbolRoot (q ξ) := MemLp.coeFn_toLp _
  have hs' : (s : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => complexSymbolRemainder (q ξ) := MemLp.coeFn_toLp _
  have hR : (R : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => complexSymbolRoot (q ξ) := MemLp.coeFn_toLp _
  have hS : (S : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => complexSymbolRemainder (q ξ) := MemLp.coeFn_toLp _
  have hprod : ∀ᵐ ξ ∂angularFrequencyMeasure d,Q ξ=R ξ*S ξ := by
    filter_upwards [hQ,hR,hS] with ξ hq hr hs
    rw [hq,hr,hs,complexSymbolRoot_mul_remainder]
  change domainMultiplierCompression hs Q=
    (columnOperator c (weightedDomainFourierLeftColumns Ω b c r)).comp
      (columnOperator b (weightedDomainFourierColumns Ω b s)) ∧
    ‖weightedDomainFourierLeftColumns Ω b c r‖*
      ‖weightedDomainFourierColumns Ω b s‖=_
  constructor
  · exact domainMultiplierCompression_column_factor hs b c r s R S Q
      (hr.trans hR.symm) (hs'.trans hS.symm) hprod
  · have he : ‖s‖=‖r‖ := by
      apply le_antisymm
      · apply Lp.norm_le_norm_of_ae_le
        filter_upwards [hr,hs'] with ξ hr hs
        rw [hr,hs,complexSymbolRemainder_norm]
      · apply Lp.norm_le_norm_of_ae_le
        filter_upwards [hr,hs'] with ξ hr hs
        rw [hr,hs,complexSymbolRemainder_norm]
    have hn : ‖r‖^2=∫ ξ,‖q ξ‖ ∂angularFrequencyMeasure d := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,
        ← integral_re (L2.integrable_inner r r)]
      apply integral_congr_ae
      filter_upwards [hr] with ξ hr
      simp only [inner_self_eq_norm_sq (𝕜 := ℂ),hr,complexSymbolRoot_norm_sq]
    rw [weightedDomainFourierLeftColumns_norm,weightedDomainFourierColumns_norm,he]
    calc
      _ = (Real.sqrt (realVolume Ω))^2*‖r‖^2 := by ring
      _ = _ := by
        rw [Real.sq_sqrt (show 0≤realVolume Ω from ENNReal.toReal_nonneg),hn]

end HighDimPolya

end
end

/-! ## Primary Fourier multiplier and compression paths

L² holomorphy is consumed in the rectangular HS norm.
L∞ holomorphy is consumed in the full operator norm. The represented
operators agree exactly, on every measurable finite-volume domain.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def multiplier (z : ℂ) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  boundedMultiplier _ (D.lp D.base_memLp_top z)

lemma multiplier_holomorphic : DifferentiableOn ℂ D.multiplier (primaryStrip n) := by
  change DifferentiableOn ℂ (fun z => boundedMultiplier _ (D.lp D.base_memLp_top z)) _
  intro z hz
  exact (boundedMultiplierComplexMap (angularFrequencyMeasure d)).differentiableAt.comp_differentiableWithinAt
    z (D.lp_top_holomorphic z hz)

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

def compression (z : ℂ) : ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  domainMultiplierCompression hs (D.lp D.base_memLp_top z)

omit [IsFiniteMeasure (volume.restrict Ω)] in
lemma compression_holomorphic : DifferentiableOn ℂ (D.compression hs) (primaryStrip n) := by
  have hU : DifferentiableOn ℂ (fun _ : ℂ => (domainFourierIsometry hs).toContinuousLinearMap)
      (primaryStrip n) := differentiableOn_const _
  have hUs : DifferentiableOn ℂ (fun _ : ℂ => adjoint (domainFourierIsometry hs).toContinuousLinearMap)
      (primaryStrip n) := differentiableOn_const _
  change DifferentiableOn ℂ (fun z => (adjoint (domainFourierIsometry hs).toContinuousLinearMap).comp
    ((D.multiplier z).comp (domainFourierIsometry hs).toContinuousLinearMap)) _
  exact hUs.clm_comp (D.multiplier_holomorphic.clm_comp hU)

def rightColumns (z : ℂ) : ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d)) :=
  weightedDomainFourierColumns Ω b (D.lp D.base_memLp_two z)

lemma rightColumns_holomorphic : DifferentiableOn ℂ (D.rightColumns b) (primaryStrip n) := by
  change DifferentiableOn ℂ (fun z => weightedDomainFourierColumns Ω b (D.lp D.base_memLp_two z)) _
  intro z hz
  exact (weightedDomainFourierColumnMap Ω b).differentiableAt.comp_differentiableWithinAt
    z (D.lp_two_holomorphic z hz)

lemma lp_representatives (z : ℂ) :
    (D.lp D.base_memLp_two z : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      D.lp D.base_memLp_top z :=
  (MemLp.coeFn_toLp (D.extension_memLp D.base_memLp_two z)).trans
    (MemLp.coeFn_toLp (D.extension_memLp D.base_memLp_top z)).symm

lemma rightColumns_operator (z : ℂ) :
    columnOperator b (D.rightColumns b z)=
      (D.multiplier z).comp (domainFourierIsometry hs).toContinuousLinearMap := by
  rw [rightColumns,columnOperator_weightedDomainFourierColumns,
    weightedDomainFourier_eq_bounded hs _ _ (D.lp_representatives z)]
  rfl

variable {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def leftColumns (z : ℂ) : ℓ²(κ,ComplexDomainL2 Ω) :=
  weightedDomainFourierLeftColumns Ω b c (D.lp D.base_memLp_two z)

lemma leftColumns_holomorphic : DifferentiableOn ℂ (D.leftColumns b c) (primaryStrip n) := by
  change DifferentiableOn ℂ (fun z => weightedDomainFourierLeftColumns Ω b c (D.lp D.base_memLp_two z)) _
  intro z hz
  exact (weightedDomainFourierLeftColumnMap Ω b c).differentiableAt.comp_differentiableWithinAt
    z (D.lp_two_holomorphic z hz)

set_option maxHeartbeats 1000000 in
lemma leftColumns_operator (z : ℂ) :
    columnOperator c (D.leftColumns b c z)=
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap).comp (D.multiplier z) := by
  have he :
      ((star (D.lp D.base_memLp_two z) : Lp ℂ 2 (angularFrequencyMeasure d)) :
        Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
        ((star (D.lp D.base_memLp_top z) : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
          Ambient d → ℂ) := by
    filter_upwards [Lp.coeFn_star (D.lp D.base_memLp_two z),
      Lp.coeFn_star (D.lp D.base_memLp_top z),D.lp_representatives z] with ξ hq hQ h
    rw [hq,Pi.star_apply,hQ,Pi.star_apply,h]
  rw [leftColumns,columnOperator_weightedDomainFourierLeftColumns,
    weightedDomainFourier_eq_bounded hs _ _ he,adjoint_comp,
    boundedMultiplier_adjoint,star_star]
  rfl

include b in
lemma compression_isCompact (z : ℂ) :
    IsCompactOperator (D.compression hs z) := by
  apply domainMultiplierCompression_isCompact hs _ _ b
  exact (memLp_congr_ae (D.lp_representatives z)).mp (Lp.memLp (D.lp D.base_memLp_two z))

lemma compression_column_identity (z : ℂ) :
    D.compression hs z=
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap).comp
        (columnOperator b (D.rightColumns b z)) := by
  rw [D.rightColumns_operator hs b z]
  rfl

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The relative resolvent trace in the primary translation

The varying multiplier and both varying HS factors are proved
holomorphic, not supplied as assumptions. The domain in this module
is the intersection of the two resolvent sets at a fixed level.
It does not assert upper-strip invertibility, a trace-log boundary
identity, or the averaged inclusive counting estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def offRightColumns (z : ℂ) : ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d)) :=
  hsColumnsLeftAction b (1-domainFourierProjection hs) (D.rightColumns b z)

def offLeftColumns (z : ℂ) : ℓ²(κ,ComplexDomainL2 Ω) :=
  hsColumnsRightAction c (D.leftColumns b c z) (1-domainFourierProjection hs)

lemma offRightColumns_operator (z : ℂ) :
    columnOperator b (D.offRightColumns hs b z)=
      compressionOffDiagonal (domainFourierIsometry hs) (D.multiplier z) := by
  rw [offRightColumns,columnOperator_leftAction,D.rightColumns_operator hs b z]
  apply ContinuousLinearMap.ext
  intro v
  simp only [comp_apply,sub_apply,one_apply_eq_self,compressionOffDiagonal]
  rfl

lemma offLeftColumns_operator (z : ℂ) :
    columnOperator c (D.offLeftColumns hs b c z)=
      adjoint (compressionOffDiagonal (domainFourierIsometry hs) (adjoint (D.multiplier z))) := by
  rw [offLeftColumns,columnOperator_rightAction,D.leftColumns_operator hs b c z,
    compressionOffDiagonal_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  simp only [comp_apply,sub_apply,one_apply_eq_self,map_sub]
  rfl

def relativeTrace (l : ℂ) (z : ℂ) : ℂ :=
  relativeCompressionResolventTrace (domainFourierIsometry hs) (D.multiplier z) b l

def relativeTraceDomain (l : ℂ) : Set ℂ :=
  primaryStrip n ∩ {z | l ∈ resolventSet ℂ (D.multiplier z) ∧
    l ∈ resolventSet ℂ (D.compression hs z)}

include c in
set_option maxHeartbeats 1800000 in
theorem relativeTrace_holomorphic (l : ℂ) :
    DifferentiableOn ℂ (D.relativeTrace hs b l) (D.relativeTraceDomain hs l) := by
  let U := domainFourierIsometry hs
  let A := D.compression hs
  let M := D.multiplier
  let R (z : ℂ) := resolvent (M z) l
  let C (z : ℂ) := resolvent (A z) l
  let X (z : ℂ) := D.offLeftColumns hs b c z
  let Y (z : ℂ) := D.offRightColumns hs b z
  let x (z : ℂ) := hsColumnsLeftAction c (C z) (X z)
  let y (z : ℂ) := hsColumnsLeftAction b (R z) (hsColumnsRightAction b (Y z) (C z))
  let F (z : ℂ) := -hsRectangularTrace b c (x z) (y z)
  have heq (z : ℂ) (hz : z ∈ D.relativeTraceDomain hs l) :
      D.relativeTrace hs b l z=F z := by
    have hz' := hz.2
    change l ∈ resolventSet ℂ (M z) ∧ l ∈ resolventSet ℂ (A z) at hz'
    dsimp only [F]
    rw [hsRectangularTrace_eq]
    simp only [x,y,X,Y,columnOperator_leftAction,columnOperator_rightAction,
      D.offLeftColumns_operator hs b c,D.offRightColumns_operator hs b]
    unfold relativeTrace relativeCompressionResolventTrace
    rw [relativeCompressionResolvent_fixed_HS_factor U (M z) hz'.1 hz'.2]
    simp only [neg_apply,inner_neg_right,tsum_neg,comp_assoc]
    rfl
  intro z hz
  have hstrip : z ∈ primaryStrip n := hz.1
  have hM := (D.multiplier_holomorphic z hstrip).differentiableAt
    ((primaryStrip_isOpen n).mem_nhds hstrip)
  have hA := (D.compression_holomorphic hs z hstrip).differentiableAt
    ((primaryStrip_isOpen n).mem_nhds hstrip)
  have hR : DifferentiableAt ℂ R z := by
    exact (differentiableAt_const (algebraMap ℂ _ l)).sub hM |>.inverse hz.2.1
  have hC : DifferentiableAt ℂ C z := by
    exact (differentiableAt_const (algebraMap ℂ _ l)).sub hA |>.inverse hz.2.2
  have hleft := (D.leftColumns_holomorphic b c z hstrip).differentiableAt
    ((primaryStrip_isOpen n).mem_nhds hstrip)
  have hright := (D.rightColumns_holomorphic b z hstrip).differentiableAt
    ((primaryStrip_isOpen n).mem_nhds hstrip)
  have hX : DifferentiableAt ℂ X z :=
    hsColumnsRightAction_complex_differentiableAt c hleft (differentiableAt_const _)
  have hY : DifferentiableAt ℂ Y z :=
    hsColumnsLeftAction_complex_differentiableAt b (differentiableAt_const _) hright
  have hx : DifferentiableAt ℂ x z :=
    hsColumnsLeftAction_complex_differentiableAt c hC hX
  have hy : DifferentiableAt ℂ y z :=
    hsColumnsLeftAction_complex_differentiableAt b hR
      (hsColumnsRightAction_complex_differentiableAt b hY hC)
  have hF : DifferentiableAt ℂ F z :=
    (hsRectangularTrace_complex_hasDerivAt b c hx.hasDerivAt hy.hasDerivAt).differentiableAt.neg
  exact hF.differentiableWithinAt.congr heq (heq z hz)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The corrected relative trace on the upper primary strip

Both resolvent conditions are proved for the corrected symbol.
The trace is the original relative resolvent series, represented
by the left and right rectangular Hilbert--Schmidt factors.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

def primaryUpperStrip (n : ℕ) : Set ℂ :=
  primaryStrip n ∩ {z | 0<z.im}

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def correctedOffRightColumns {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d)) :=
  hsColumnsLeftAction b (1-domainFourierProjection hs) (D.correctedRightColumns b hl γ z)

def correctedOffLeftColumns {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    ℓ²(κ,ComplexDomainL2 Ω) :=
  hsColumnsRightAction c (D.correctedLeftColumns b c hl γ z) (1-domainFourierProjection hs)

lemma correctedOffRightColumns_operator {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    columnOperator b (D.correctedOffRightColumns hs b hl γ z)=
      compressionOffDiagonal (domainFourierIsometry hs) (D.correctedMultiplier hl γ z) := by
  rw [correctedOffRightColumns,columnOperator_leftAction,D.correctedRightColumns_operator hs b hl γ z]
  apply ContinuousLinearMap.ext
  intro v
  simp only [comp_apply,sub_apply,one_apply_eq_self,compressionOffDiagonal]
  rfl

lemma correctedOffLeftColumns_operator {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    columnOperator c (D.correctedOffLeftColumns hs b c hl γ z)=
      adjoint (compressionOffDiagonal (domainFourierIsometry hs)
        (adjoint (D.correctedMultiplier hl γ z))) := by
  rw [correctedOffLeftColumns,columnOperator_rightAction,
    D.correctedLeftColumns_operator hs b c hl γ z,compressionOffDiagonal_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  simp only [comp_apply,sub_apply,one_apply_eq_self,map_sub]
  rfl

def correctedRelativeTrace {l : ℝ} (hl : 0<l) (γ a z : ℂ) : ℂ :=
  relativeCompressionResolventTrace (domainFourierIsometry hs) (D.correctedMultiplier hl γ z) b a

include c in
set_option maxHeartbeats 1800000 in
/-- Full upper-strip holomorphy. The caller supplies only actual
primary data, scalar gamma smallness and a positive spectral level. -/
theorem correctedRelativeTrace_upper_holomorphic {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2) :
    DifferentiableOn ℂ (D.correctedRelativeTrace hs b hl (γ:ℂ) (a:ℂ)) (primaryUpperStrip n) := by
  let U := domainFourierIsometry hs
  let A := D.correctedCompression hs hl (γ:ℂ)
  let M := D.correctedMultiplier hl (γ:ℂ)
  let R (z : ℂ) := resolvent (M z) (a:ℂ)
  let C (z : ℂ) := resolvent (A z) (a:ℂ)
  let X (z : ℂ) := D.correctedOffLeftColumns hs b c hl (γ:ℂ) z
  let Y (z : ℂ) := D.correctedOffRightColumns hs b hl (γ:ℂ) z
  let x (z : ℂ) := hsColumnsLeftAction c (C z) (X z)
  let y (z : ℂ) := hsColumnsLeftAction b (R z) (hsColumnsRightAction b (Y z) (C z))
  let F (z : ℂ) := -hsRectangularTrace b c (x z) (y z)
  have hr (z : ℂ) (hz : z ∈ primaryUpperStrip n) :
      (a:ℂ) ∈ resolventSet ℂ (M z) :=
    D.correctedMultiplier_upper_resolvent hl ha γ hγ hz.1 hz.2
  have hc (z : ℂ) (hz : z ∈ primaryUpperStrip n) :
      (a:ℂ) ∈ resolventSet ℂ (A z) :=
    D.correctedCompression_upper_resolvent hs b hl γ hγ hz.1 hz.2
      (Complex.ofReal_ne_zero.mpr ha.ne') (by simp)
  have heq (z : ℂ) (hz : z ∈ primaryUpperStrip n) :
      D.correctedRelativeTrace hs b hl (γ:ℂ) (a:ℂ) z=F z := by
    dsimp only [F]
    rw [hsRectangularTrace_eq]
    simp only [x,y,X,Y,columnOperator_leftAction,columnOperator_rightAction,
      D.correctedOffLeftColumns_operator hs b c,D.correctedOffRightColumns_operator hs b]
    unfold correctedRelativeTrace relativeCompressionResolventTrace
    rw [relativeCompressionResolvent_fixed_HS_factor U (M z) (hr z hz) (hc z hz)]
    simp only [neg_apply,inner_neg_right,tsum_neg,comp_assoc]
    rfl
  intro z hz
  have hstrip : z ∈ primaryStrip n := hz.1
  have hM := (D.correctedMultiplier_holomorphic hl (γ:ℂ) z hstrip).differentiableAt
    ((primaryStrip_isOpen n).mem_nhds hstrip)
  have hA := (D.correctedCompression_holomorphic hs hl (γ:ℂ) z hstrip).differentiableAt
    ((primaryStrip_isOpen n).mem_nhds hstrip)
  have hR : DifferentiableAt ℂ R z :=
    (differentiableAt_const (algebraMap ℂ _ (a:ℂ))).sub hM |>.inverse (hr z hz)
  have hC : DifferentiableAt ℂ C z :=
    (differentiableAt_const (algebraMap ℂ _ (a:ℂ))).sub hA |>.inverse (hc z hz)
  have hleft := (D.correctedLeftColumns_holomorphic b c hl (γ:ℂ) z hstrip).differentiableAt
    ((primaryStrip_isOpen n).mem_nhds hstrip)
  have hright := (D.correctedRightColumns_holomorphic b hl (γ:ℂ) z hstrip).differentiableAt
    ((primaryStrip_isOpen n).mem_nhds hstrip)
  have hX : DifferentiableAt ℂ X z :=
    hsColumnsRightAction_complex_differentiableAt c hleft (differentiableAt_const _)
  have hY : DifferentiableAt ℂ Y z :=
    hsColumnsLeftAction_complex_differentiableAt b (differentiableAt_const _) hright
  have hx : DifferentiableAt ℂ x z := hsColumnsLeftAction_complex_differentiableAt c hC hX
  have hy : DifferentiableAt ℂ y z :=
    hsColumnsLeftAction_complex_differentiableAt b hR
      (hsColumnsRightAction_complex_differentiableAt b hY hC)
  have hF : DifferentiableAt ℂ F z :=
    (hsRectangularTrace_complex_hasDerivAt b c hx.hasDerivAt hy.hasDerivAt).differentiableAt.neg
  exact hF.differentiableWithinAt.congr heq (heq z hz)

variable [Countable κ]

include c in
/-- Kernel bound for the summable relative trace series. The
compressed norm is kept explicit in the estimate. -/
theorem correctedRelativeTrace_kernel_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    Summable (fun i => ⟪b i,relativeCompressionResolvent (domainFourierIsometry hs)
      (D.correctedMultiplier hl (γ:ℂ) z) (a:ℂ) (b i)⟫_ℂ) ∧
      ‖D.correctedRelativeTrace hs b hl (γ:ℂ) (a:ℂ) z‖ ≤
        ‖resolvent (D.correctedCompression hs hl (γ:ℂ) z) (a:ℂ)‖*
          ((D.resolventGap a z)⁻¹)^2*
          (∫⁻ ξ,∫⁻ ν,ENNReal.ofReal
            (‖(D.correctedLp hl (γ:ℂ) D.base_memLp_top z ν-
              D.correctedLp hl (γ:ℂ) D.base_memLp_top z ξ)*
                domainFourierIndicator Ω (ξ-ν)‖^2)
              ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d).toReal := by
  let Q := D.correctedLp hl (γ:ℂ) D.base_memLp_top z
  have hQ : MemLp (Q : Ambient d → ℂ) 2 (angularFrequencyMeasure d) :=
    (memLp_congr_ae (D.correctedLp_representatives hl (γ:ℂ) z)).mp
      (Lp.memLp (D.correctedLp hl (γ:ℂ) D.base_memLp_two z))
  have hD := fourierMultiplierCommutator_complex_energy_lt_top hs Q hQ b c
  rw [fourierMultiplierCommutator_energy_kernel hs Q c] at hD
  exact domainMultiplier_relative_resolvent_kernel_trace hs Q (a:ℂ)
    (D.resolventGap_pos ha hu) (D.correctedLp_separated hl ha γ hγ hz hu)
    (D.correctedCompression_upper_resolvent hs b hl γ hγ hz hu
      (Complex.ofReal_ne_zero.mpr ha.ne') (by simp)) b c hD

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Exact weighted commutator rows and range trace

The weight is applied on the left of the true full Fourier commutator.
The identities below explain why it stays on that kernel after the
non-diagonal block is lifted back to frequency space.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Lifting the true left off-diagonal block removes precisely the
range projection, before any weight is applied. -/
lemma compressionOffDiagonal_adjoint_lift (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) :
    let P := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
    U.toContinuousLinearMap.comp (adjoint (compressionOffDiagonal U (adjoint M)))=
      (P*M-M*P).comp (1-P) := by
  dsimp only
  rw [compressionOffDiagonal_adjoint_commutator]
  let P := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
  have hPP : P*P=P := by
    apply ContinuousLinearMap.ext
    intro v
    change U (adjoint U.toContinuousLinearMap (U (adjoint U.toContinuousLinearMap v)))=
      U (adjoint U.toContinuousLinearMap v)
    rw [isometric_inclusion_adjoint_left_inverse]
  have hPa (A : G →L[ℂ] G) : P*(P*A)=P*A := by rw [← mul_assoc,hPP]
  change P*((P*M-M*P)*(1-P))=(P*M-M*P)*(1-P)
  noncomm_ring [hPP,hPa]

lemma weighted_compressionOffDiagonal_adjoint_energy_le {κ : Type*}
    (U : H →ₗᵢ[ℂ] G) (M W : G →L[ℂ] G) (c : HilbertBasis κ ℂ G) :
    let P := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
    hilbertSchmidtEnergy ((W.comp U.toContinuousLinearMap).comp
      (adjoint (compressionOffDiagonal U (adjoint M)))) c ≤
      hilbertSchmidtEnergy (W.comp (P*M-M*P)) c := by
  dsimp only
  rw [comp_assoc,compressionOffDiagonal_adjoint_lift,← comp_assoc]
  exact hilbertSchmidtEnergy_mul_right_contraction _ _ c (isometricComplement_norm_le U)

variable {d : ℕ} {Ω : Set (Ambient d)}
  (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]

def leftWeightedFourierCommutatorRow (Q W : Lp ℂ ⊤ (angularFrequencyMeasure d)) (ξ : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  conj (W ξ) • fourierCommutatorRow hs Q ξ

lemma leftWeightedFourierCommutatorRow_aestronglyMeasurable
    (Q W : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    AEStronglyMeasurable (leftWeightedFourierCommutatorRow hs Q W) (angularFrequencyMeasure d) :=
  (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable W)).smul
    (fourierCommutatorRow_aestronglyMeasurable hs Q)

lemma leftWeightedFourierCommutator_row_coeFn (Q W : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ((boundedMultiplier _ W).comp (fourierMultiplierCommutator hs Q) v : Ambient d → ℂ)
      =ᵐ[angularFrequencyMeasure d] fun ξ => ⟪leftWeightedFourierCommutatorRow hs Q W ξ,v⟫_ℂ := by
  filter_upwards [boundedMultiplier_coeFn _ W (fourierMultiplierCommutator hs Q v),
    fourierMultiplierCommutator_row_coeFn hs Q v] with ξ hw hq
  change boundedMultiplier _ W (fourierMultiplierCommutator hs Q v) ξ=_
  rw [hw,hq,leftWeightedFourierCommutatorRow,inner_smul_left,Complex.conj_conj]

/-- Weighted double kernel, with the original angular measure.
This equality is valid even when its value is infinite. -/
theorem weightedFourierCommutator_energy_kernel (Q W : Lp ℂ ⊤ (angularFrequencyMeasure d))
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy ((boundedMultiplier _ W).comp (fourierMultiplierCommutator hs Q)) c=
      ∫⁻ ξ,∫⁻ ν,ENNReal.ofReal
        (‖W ξ*((Q ν-Q ξ)*domainFourierIndicator Ω (ξ-ν))‖^2)
          ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  rw [hilbertSchmidtEnergy_eq_lintegral_kernel _ _ c _
    (leftWeightedFourierCommutatorRow_aestronglyMeasurable hs Q W)
    (leftWeightedFourierCommutator_row_coeFn hs Q W)]
  apply lintegral_congr
  intro ξ
  rw [ofReal_sq_norm_L2]
  apply lintegral_congr_ae
  filter_upwards [Lp.coeFn_smul (conj (W ξ)) (fourierCommutatorRow hs Q ξ),
    fourierCommutatorRow_coeFn hs Q ξ] with ν hsm hq
  change ENNReal.ofReal (‖(conj (W ξ) • fourierCommutatorRow hs Q ξ) ν‖^2)=_
  rw [hsm,Pi.smul_apply,hq]
  simp only [smul_eq_mul,norm_mul,Complex.norm_conj]

namespace PrimaryProfileData
variable {K n : ℕ} (D : PrimaryProfileData d K n)
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include b c in
/-- The two-sided range form is consumed columnwise by the
actual relative resolvent trace. Both weighted energies are finite
by the L² multiplier and resolvent construction. -/
theorem correctedRelativeTrace_weighted_commutator_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    let _U := domainFourierIsometry hs
    let P := domainFourierProjection hs
    let M := D.correctedMultiplier hl (γ:ℂ) z
    let W := D.weightMultiplier z
    let R := resolvent M (a:ℂ)
    ‖D.correctedRelativeTrace hs b hl (γ:ℂ) (a:ℂ) z‖ ≤
      D.rangeFormConstant a z*
        Real.sqrt (hilbertSchmidtEnergy (W.comp (P*M-M*P)) c).toReal*
        Real.sqrt (hilbertSchmidtEnergy (W.comp (P*adjoint R-adjoint R*P)) c).toReal := by
  dsimp only
  let U := domainFourierIsometry hs
  let P := domainFourierProjection hs
  let M := D.correctedMultiplier hl (γ:ℂ) z
  let W := D.weightMultiplier z
  let R := resolvent M (a:ℂ)
  let C := resolvent (D.correctedCompression hs hl (γ:ℂ) z) (a:ℂ)
  let X := adjoint (compressionOffDiagonal U (adjoint M))
  let Y := adjoint (compressionOffDiagonal U R)
  let Z := W.comp U.toContinuousLinearMap
  have hM := D.correctedMultiplier_upper_resolvent hl ha γ hγ hz hu
  have hC := D.correctedCompression_upper_resolvent hs b hl γ hγ hz hu
    (Complex.ofReal_ne_zero.mpr ha.ne') (by simp)
  have hQ : MemLp (D.correctedLp hl (γ:ℂ) D.base_memLp_top z : Ambient d → ℂ)
      2 (angularFrequencyMeasure d) :=
    (memLp_congr_ae (D.correctedLp_representatives hl (γ:ℂ) z)).mp
      (Lp.memLp (D.correctedLp hl (γ:ℂ) D.base_memLp_two z))
  have hD : hilbertSchmidtEnergy (P*M-M*P) c<⊤ :=
    fourierMultiplierCommutator_complex_energy_lt_top hs _ hQ b c
  have hXR := compressionOffDiagonal_resolvent_energy_le U M hM b c
  have hY : hilbertSchmidtEnergy Y c<⊤ := by
    dsimp only [Y]
    rw [hilbertSchmidtEnergy_adjoint _ b c]
    exact hXR.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)
  have hWY : hilbertSchmidtEnergy (Z.comp Y) c<⊤ :=
    (hilbertSchmidtEnergy_comp_left Z Y c).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hY)
  have hWXle : hilbertSchmidtEnergy (Z.comp X) c ≤
      hilbertSchmidtEnergy (W.comp (P*M-M*P)) c :=
    weighted_compressionOffDiagonal_adjoint_energy_le U M W c
  have hWDX : hilbertSchmidtEnergy (W.comp (P*M-M*P)) c<⊤ :=
    (hilbertSchmidtEnergy_comp_left W _ c).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)
  have hWYle : hilbertSchmidtEnergy (Z.comp Y) c ≤
      hilbertSchmidtEnergy (W.comp (P*adjoint R-adjoint R*P)) c := by
    simpa only [Y,Z,P,U,domainFourierProjection,adjoint_adjoint] using
      weighted_compressionOffDiagonal_adjoint_energy_le U (adjoint R) W c
  have hWDR : hilbertSchmidtEnergy (W.comp (P*adjoint R-adjoint R*P)) c<⊤ := by
    have hDR : hilbertSchmidtEnergy (P*R-R*P) c<⊤ := by
      rw [operator_resolvent_commutator P M hM]
      change hilbertSchmidtEnergy (R.comp ((P*M-M*P).comp R)) c<⊤
      exact (hilbertSchmidtEnergy_comp_left R _ c).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((hilbertSchmidtEnergy_comp_right _ R c c).trans_lt
            (ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top)))
    have hPa : adjoint P=P := (isSelfAdjoint_iff').mp (domainFourierProjection_isSelfAdjoint hs)
    have hid : P*adjoint R-adjoint R*P= -adjoint (P*R-R*P) := by
      change P.comp (adjoint R)-(adjoint R).comp P= -adjoint (P.comp R-R.comp P)
      simp only [map_sub,adjoint_comp,hPa]
      abel
    have hDRa : hilbertSchmidtEnergy (P*adjoint R-adjoint R*P) c<⊤ := by
      rw [hid]
      have hn : hilbertSchmidtEnergy (-adjoint (P*R-R*P)) c=
          hilbertSchmidtEnergy (adjoint (P*R-R*P)) c := by
        unfold hilbertSchmidtEnergy
        simp only [neg_apply,norm_neg]
      rw [hn,hilbertSchmidtEnergy_adjoint _ c c]
      exact hDR
    exact (hilbertSchmidtEnergy_comp_left W _ c).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDRa)
  have hZ (v : ComplexDomainL2 Ω) : ‖v‖ ≤ ‖Z v‖ := by
    rw [← LinearIsometry.norm_map U v]
    exact D.weightMultiplier_norm_ge z (U v)
  have hη := (D.sectorScale_pos hu).le
  have hB : 0 ≤ D.rangeFormConstant a z := by unfold rangeFormConstant; positivity
  have hf := hs_triple_trace_weighted_bound C X Y Z b c
    hB hZ (hWXle.trans_lt hWDX) hWY
    (D.correctedCompression_weighted_range_form hs b hl ha γ hγ hz hu)
  have he : relativeCompressionResolvent U M (a:ℂ)= -C.comp (X.comp (adjoint Y)) := by
    simpa only [C,X,Y,R,adjoint_adjoint,correctedCompression,domainMultiplierCompression,
      isometricCompression,correctedMultiplier,U,M] using
      relativeCompressionResolvent_factorization U M hM hC
  unfold correctedRelativeTrace relativeCompressionResolventTrace
  change ‖∑' i,⟪b i,relativeCompressionResolvent U M (a:ℂ) (b i)⟫_ℂ‖ ≤ _
  simp_rw [he,neg_apply,inner_neg_right]
  rw [tsum_neg,norm_neg]
  exact hf.2.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (ENNReal.toReal_mono hWDX.ne hWXle)) hB)
    (Real.sqrt_le_sqrt (ENNReal.toReal_mono hWDR.ne hWYle))
    (Real.sqrt_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _)))

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The twelve-weight kernel controls the relative trace

The finite global bound for F₀ proves integrability only.
The final coefficient uses the pointwise weighted reciprocal bound
and the two-sided range form, not the global bound for F₀.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option backward.isDefEq.respectTransparency false

lemma weighted_reciprocal_kernel_norm (a qx qy wx wy χ : ℂ) {δ : ℝ} (hδ : 0<δ)
    (hx : 1 ≤ ‖wx‖) (hy : 1 ≤ ‖wy‖)
    (hnx : a-qx≠0) (hny : a-qy≠0)
    (hrx : ‖(a-qx)⁻¹‖ ≤ ‖wx‖/δ) (hry : ‖(a-qy)⁻¹‖ ≤ ‖wy‖/δ) :
    ‖wx*((conj ((a-qy)⁻¹)-conj ((a-qx)⁻¹))*χ)‖ ≤
      (δ⁻¹)^2*(‖wx‖+‖wy‖)^6*‖(qy-qx)*χ‖ := by
  have hsum : 1 ≤ ‖wx‖+‖wy‖ := by linarith [norm_nonneg wx,norm_nonneg wy]
  have hpoly : ‖wx‖*(‖wy‖*‖wx‖) ≤ (‖wx‖+‖wy‖)^6 := by
    calc
      _ ≤ (‖wx‖+‖wy‖)*((‖wx‖+‖wy‖)*(‖wx‖+‖wy‖)) := by
        gcongr <;> linarith [norm_nonneg wx,norm_nonneg wy]
      _ = (‖wx‖+‖wy‖)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hsum (by norm_num)
  have he : (a-qy)⁻¹-(a-qx)⁻¹=(a-qy)⁻¹*(qy-qx)*(a-qx)⁻¹ := by
    rw [inv_sub_inv' hny hnx]
    congr 2
    ring
  rw [← map_sub,norm_mul,norm_mul,Complex.norm_conj,he,norm_mul,norm_mul,norm_mul]
  calc
    _ = ‖wx‖*(‖(a-qy)⁻¹‖*‖qy-qx‖*‖(a-qx)⁻¹‖)*‖χ‖ := by ring
    _ ≤ ‖wx‖*((‖wy‖/δ)*‖qy-qx‖*(‖wx‖/δ))*‖χ‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg χ)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg wx)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hry (norm_nonneg _)) hrx
        (norm_nonneg _) (mul_nonneg (div_nonneg (norm_nonneg wy) hδ.le) (norm_nonneg _))
    _ = (δ⁻¹)^2*(‖wx‖*(‖wy‖*‖wx‖))*(‖qy-qx‖*‖χ‖) := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

def weightedFourierKernelEnergy {d : ℕ} (Ω : Set (Ambient d))
    (Q W : Lp ℂ ⊤ (angularFrequencyMeasure d)) : ℝ≥0∞ :=
  ∫⁻ ξ,∫⁻ ν,ENNReal.ofReal
    ((‖W ξ‖+‖W ν‖)^12*‖(Q ν-Q ξ)*domainFourierIndicator Ω (ξ-ν)‖^2)
      ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d

variable {d : ℕ} {Ω : Set (Ambient d)}
  (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
  {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

lemma weightedFourierKernelEnergy_lt_top (Q W : Lp ℂ ⊤ (angularFrequencyMeasure d))
    {B : ℝ} (_hB : 0 ≤ B) (hW : ∀ᵐ ξ ∂angularFrequencyMeasure d,‖W ξ‖ ≤ B)
    (hQ : hilbertSchmidtEnergy (fourierMultiplierCommutator hs Q) c<⊤) :
    weightedFourierKernelEnergy Ω Q W<⊤ := by
  have hh : weightedFourierKernelEnergy Ω Q W ≤
      ENNReal.ofReal ((2*B)^12)*hilbertSchmidtEnergy (fourierMultiplierCommutator hs Q) c := by
    rw [fourierMultiplierCommutator_energy_kernel,weightedFourierKernelEnergy,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hW] with ξ hx
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hW] with ν hy
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*B)^12)]
    apply ENNReal.ofReal_le_ofReal
    gcongr
    linarith
  exact hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ)

lemma weightedFourierCommutator_energy_le_twelve (Q W : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hW : ∀ᵐ ξ ∂angularFrequencyMeasure d,1 ≤ ‖W ξ‖) :
    hilbertSchmidtEnergy ((boundedMultiplier _ W).comp (fourierMultiplierCommutator hs Q)) c ≤
      weightedFourierKernelEnergy Ω Q W := by
  rw [weightedFourierCommutator_energy_kernel,weightedFourierKernelEnergy]
  apply lintegral_mono_ae
  filter_upwards [hW] with ξ hx
  apply lintegral_mono_ae
  filter_upwards [hW] with ν hy
  apply ENNReal.ofReal_le_ofReal
  rw [norm_mul,mul_pow]
  have hsum : 1 ≤ ‖W ξ‖+‖W ν‖ := by linarith [norm_nonneg (W ξ),norm_nonneg (W ν)]
  have hp : ‖W ξ‖^2 ≤ (‖W ξ‖+‖W ν‖)^12 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) 2).trans
      (pow_le_pow_right₀ hsum (by norm_num))
  exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)

lemma weightedFourierReciprocal_energy_le_twelve (Q W R : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (a : ℂ) {δ : ℝ} (hδ : 0<δ)
    (hW : ∀ᵐ ξ ∂angularFrequencyMeasure d,1 ≤ ‖W ξ‖)
    (hR : ∀ᵐ ξ ∂angularFrequencyMeasure d,R ξ=(a-Q ξ)⁻¹)
    (hn : ∀ᵐ ξ ∂angularFrequencyMeasure d,a-Q ξ≠0)
    (hr : ∀ᵐ ξ ∂angularFrequencyMeasure d,‖(a-Q ξ)⁻¹‖ ≤ ‖W ξ‖/δ) :
    hilbertSchmidtEnergy ((boundedMultiplier _ W).comp
      (fourierMultiplierCommutator hs (star R))) c ≤
      ENNReal.ofReal ((δ⁻¹)^4)*weightedFourierKernelEnergy Ω Q W := by
  rw [weightedFourierCommutator_energy_kernel,weightedFourierKernelEnergy,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hW,hR,hn,hr,Lp.coeFn_star R] with ξ hx hRx hnx hrx hsx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hW,hR,hn,hr,Lp.coeFn_star R] with ν hy hRy hny hry hsy
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (δ⁻¹)^4)]
  apply ENNReal.ofReal_le_ofReal
  rw [hsx,hsy,Pi.star_apply,Pi.star_apply,hRx,hRy]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (weighted_reciprocal_kernel_norm a (Q ξ) (Q ν) (W ξ) (W ν)
      (domainFourierIndicator Ω (ξ-ν)) hδ hx hy hnx hny hrx hry) 2
  simpa only [mul_pow,← pow_mul,show 2*2=4 by norm_num,show 6*2=12 by norm_num,
    mul_assoc,RCLike.star_def] using h

namespace PrimaryProfileData
variable {K n : ℕ} (D : PrimaryProfileData d K n)

def weightedKernel {l : ℝ} (hl : 0<l) (γ z : ℂ) : ℝ≥0∞ :=
  weightedFourierKernelEnergy Ω (D.correctedLp hl γ D.base_memLp_top z) (D.weightLp z)

omit [IsFiniteMeasure (volume.restrict Ω)] in
/-- Equality with the manuscript's literal F₀ and raw symbol.
No choice of representatives changes the double kernel. -/
lemma weightedKernel_eq_raw {l : ℝ} (hl : 0<l) (γ : ℂ)
    {z : ℂ} (hz : z ∈ primaryStrip n) :
    D.weightedKernel (Ω := Ω) hl γ z=
      ∫⁻ ξ,∫⁻ ν,ENNReal.ofReal
        ((D.weight z ξ+D.weight z ν)^12*
          ‖(D.correctedRaw l γ z ν-D.correctedRaw l γ z ξ)*
            domainFourierIndicator Ω (ξ-ν)‖^2)
          ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  have he : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedRaw l γ z ξ ∧
        ‖D.weightLp z ξ‖=D.weight z ξ := by
    filter_upwards [MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ D.base_memLp_top z),
      MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hQ hW
    change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hQ
    change D.weightLp z ξ=D.weightRaw z ξ at hW
    constructor
    · exact hQ.trans (congrFun (D.correctedExtension_eq hz l γ) ξ)
    · rw [hW,weightRaw,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
  unfold weightedKernel weightedFourierKernelEnergy
  apply lintegral_congr_ae
  filter_upwards [he] with ξ hx
  apply lintegral_congr_ae
  filter_upwards [he] with ν hy
  rw [hx.1,hx.2,hy.1,hy.2]

variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

include hs b c in
lemma weightedKernel_lt_top {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    D.weightedKernel (Ω := Ω) hl γ z<⊤ := by
  apply weightedFourierKernelEnergy_lt_top hs c _ _ (D.weightBound_pos z).le
  · filter_upwards [MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hW
    change D.weightLp z ξ=D.weightRaw z ξ at hW
    rw [hW,weightRaw,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
    exact D.weight_le_bound z ξ
  · exact fourierMultiplierCommutator_complex_energy_lt_top hs _
      ((memLp_congr_ae (D.correctedLp_representatives hl γ z)).mp
        (Lp.memLp (D.correctedLp hl γ D.base_memLp_two z))) b c

include b c in
/-- The source weighted resolvent trace bound, with all weighted
energies, summability and inverses proved for the primary symbol.
The finite global F₀ bound does not occur in the coefficient. -/
theorem correctedRelativeTrace_weighted_kernel_bound {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    ‖D.correctedRelativeTrace hs b hl (γ:ℂ) (a:ℂ) z‖ ≤
      D.rangeFormConstant a z*(min (a/2) (D.sectorScale z*a/2))⁻¹^2*
        (D.weightedKernel (Ω := Ω) hl (γ:ℂ) z).toReal := by
  let Q := D.correctedLp hl (γ:ℂ) D.base_memLp_top z
  let W := D.weightLp z
  let δ := min (a/2) (D.sectorScale z*a/2)
  let R := reciprocalMultiplierSymbol _ Q (a:ℂ)
    (D.resolventGap_pos ha hu) (D.correctedLp_separated hl ha γ hγ hz hu)
  have hδ : 0<δ := lt_min (by positivity) (by
    exact div_pos (mul_pos (D.sectorScale_pos hu) ha) (by norm_num))
  have hW : ∀ᵐ ξ ∂angularFrequencyMeasure d,1 ≤ ‖W ξ‖ := by
    filter_upwards [MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hw
    change W ξ=D.weightRaw z ξ at hw
    rw [hw,weightRaw,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
    exact D.weight_one_le z ξ
  have hpoint : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      (a:ℂ)-Q ξ≠0 ∧ ‖((a:ℂ)-Q ξ)⁻¹‖ ≤ ‖W ξ‖/δ := by
    filter_upwards [MemLp.coeFn_toLp (D.correctedExtension_memLp hl (γ:ℂ) D.base_memLp_top z),
      MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hQ hw
    change Q ξ=D.correctedExtension l (γ:ℂ) z ξ at hQ
    change W ξ=D.weightRaw z ξ at hw
    rw [hQ,congrFun (D.correctedExtension_eq hz l (γ:ℂ)) ξ,
      hw,weightRaw,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
    exact D.correctedRaw_reciprocal_weighted hl ha γ hγ hz hu ξ
  have hX := weightedFourierCommutator_energy_le_twelve hs c Q W hW
  have hY := weightedFourierReciprocal_energy_le_twelve hs c Q W R (a:ℂ) hδ hW
    (reciprocalMultiplierSymbol_coeFn _ Q (a:ℂ)
      (D.resolventGap_pos ha hu) (D.correctedLp_separated hl ha γ hγ hz hu))
    (hpoint.mono fun _ h => h.1) (hpoint.mono fun _ h => h.2)
  have htop := D.weightedKernel_lt_top hs c b hl (γ:ℂ) z
  have hytop := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (δ⁻¹)^4)) htop
  have hx : (hilbertSchmidtEnergy ((boundedMultiplier _ W).comp
      (fourierMultiplierCommutator hs Q)) c).toReal ≤ (D.weightedKernel (Ω := Ω) hl (γ:ℂ) z).toReal :=
    ENNReal.toReal_mono htop.ne hX
  have hy : (hilbertSchmidtEnergy ((boundedMultiplier _ W).comp
      (fourierMultiplierCommutator hs (star R))) c).toReal ≤
      (δ⁻¹)^4*(D.weightedKernel (Ω := Ω) hl (γ:ℂ) z).toReal := by
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (δ⁻¹)^4)]
      using ENNReal.toReal_mono hytop.ne hY
  have htrace := D.correctedRelativeTrace_weighted_commutator_bound hs b c hl ha γ hγ hz hu
  dsimp only at htrace
  rw [D.correctedMultiplier_resolvent_eq hl ha γ hγ hz hu,boundedMultiplier_adjoint] at htrace
  change ‖D.correctedRelativeTrace hs b hl (γ:ℂ) (a:ℂ) z‖ ≤
    D.rangeFormConstant a z*
      Real.sqrt (hilbertSchmidtEnergy ((boundedMultiplier _ W).comp (fourierMultiplierCommutator hs Q)) c).toReal*
      Real.sqrt (hilbertSchmidtEnergy ((boundedMultiplier _ W).comp
        (fourierMultiplierCommutator hs (star R))) c).toReal at htrace
  have hB : 0 ≤ D.rangeFormConstant a z := by
    have hη := (D.sectorScale_pos hu).le
    unfold rangeFormConstant
    positivity
  have hsqrt : Real.sqrt (D.weightedKernel (Ω := Ω) hl (γ:ℂ) z).toReal*
      Real.sqrt ((δ⁻¹)^4*(D.weightedKernel (Ω := Ω) hl (γ:ℂ) z).toReal)=
      (δ⁻¹)^2*(D.weightedKernel (Ω := Ω) hl (γ:ℂ) z).toReal := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ (δ⁻¹)^4),
      show (δ⁻¹)^4=((δ⁻¹)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
    calc
      _ = (δ⁻¹)^2*(Real.sqrt (D.weightedKernel (Ω := Ω) hl (γ:ℂ) z).toReal)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  calc
    _ ≤ _ := htrace
    _ ≤ D.rangeFormConstant a z*Real.sqrt (D.weightedKernel (Ω := Ω) hl (γ:ℂ) z).toReal*
        Real.sqrt ((δ⁻¹)^4*(D.weightedKernel (Ω := Ω) hl (γ:ℂ) z).toReal) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) hB)
        (Real.sqrt_le_sqrt hy) (Real.sqrt_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _))
    _ = _ := by rw [mul_assoc,hsqrt]; dsimp only [δ]; ring

lemma sectorScale_le_one {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im) :
    D.sectorScale z ≤ 1 := by
  have hui : z.im ≤ 1 :=
    (le_abs_self _).trans (hz.2.le.trans (primaryStripHeight_le_one n))
  have he : 1 ≤ Real.exp 8 := Real.one_le_exp_iff.mpr (by norm_num)
  have hnum : profileSlope D.t*z.im ≤ 1 := by
    exact (mul_le_mul (profileSlope_lt_one D.t).le hui hu zero_le_one).trans_eq (one_mul _)
  unfold sectorScale
  apply (div_le_iff₀ (by positivity : 0<600*(Real.exp 8)^2)).mpr
  nlinarith [sq_nonneg (Real.exp 8-1)]

include b c in
/-- The exact source power-three strip bound, with an integrable
positive-level tail a⁻³+a⁻⁴. Its coefficient is independent of the
global F₀ bound, Ω, dimension and primary band index. -/
theorem correctedRelativeTrace_weighted_kernel_power_bound {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    ‖D.correctedRelativeTrace hs b hl (γ:ℂ) (a:ℂ) z‖ ≤
      (4*(1+2*(6*Real.exp 8)))*(D.sectorScale z)⁻¹^3*(a⁻¹^3+a⁻¹^4)*
        (D.weightedKernel (Ω := Ω) hl (γ:ℂ) z).toReal := by
  let η := D.sectorScale z
  let J := 6*Real.exp 8
  have hη : 0<η := D.sectorScale_pos hu
  have hη1 : η ≤ 1 := D.sectorScale_le_one hz hu.le
  have hy : 1 ≤ η⁻¹ := by
    have h : 1 ≤ η⁻¹*1 := (le_inv_mul_iff₀ hη).mpr (by simpa using hη1)
    simpa only [mul_one] using h
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hx : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hy0 : 0 ≤ η⁻¹ := inv_nonneg.mpr hη.le
  have hd : (min (a/2) (η*a/2))⁻¹=2*η⁻¹*a⁻¹ := by
    rw [min_eq_right (by nlinarith)]
    field_simp
  have h1 : a⁻¹ ≤ a⁻¹*η⁻¹ := le_mul_of_one_le_right hx hy
  have h2 : J*(a⁻¹)^2 ≤ J*(a⁻¹)^2*η⁻¹ :=
    le_mul_of_one_le_right (mul_nonneg hJ (sq_nonneg _)) hy
  have hr : D.rangeFormConstant a z ≤ (1+2*J)*η⁻¹*(a⁻¹+(a⁻¹)^2) := by
    change a⁻¹+J*(a⁻¹)^2+J*(a⁻¹)^2*η⁻¹ ≤ _
    nlinarith only [h1,h2,mul_nonneg (sq_nonneg (a⁻¹)) hy0,
      mul_nonneg (mul_nonneg hJ hx) hy0]
  have ht := D.correctedRelativeTrace_weighted_kernel_bound hs c b hl ha γ hγ hz hu
  exact ht.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans_eq (by rw [hd]; dsimp only [J,η]; ring))
    ENNReal.toReal_nonneg)

end PrimaryProfileData
end HighDimPolya

end
end
