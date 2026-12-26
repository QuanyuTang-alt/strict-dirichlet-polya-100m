/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Resolvent.Average
import Mathlib.Tactic

/-! # Basis compressions and finite counts -/

/-! ## Finite sections of the fixed HS compression

Only the fixed left factor is truncated. Every resulting operator
has a concrete finite span range and a literal finite cyclic trace.
The error is bounded in the absolute diagonal series and operator
norm by the same HS tail. This is not a spectral convergence theorem.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Set
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

local instance : DecidableEq κ := Classical.decEq κ

def finiteHSColumns (x : ℓ²(κ,H)) (F : Finset κ) : ℓ²(κ,H) := by
  classical
  exact ∑ k ∈ F,lp.single 2 k (x k)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma finiteHSColumns_apply (x : ℓ²(κ,H)) (F : Finset κ) (k : κ) :
    finiteHSColumns x F k=if k ∈ F then x k else 0 := by
  classical
  simp only [finiteHSColumns,FunLike.coe_sum,Finset.sum_apply,lp.coeFn_single,
    Finset.sum_pi_single]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma finiteHSColumns_tendsto (x : ℓ²(κ,H)) :
    Tendsto (finiteHSColumns x) atTop (𝓝 x) := by
  classical
  exact lp.hasSum_single ENNReal.ofNat_ne_top x

def finiteHSCompression (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) : H →L[ℂ] H :=
  (columnOperator c (finiteHSColumns x F)).comp (columnOperator b y)

lemma finiteHSCompression_apply (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) (v : H) :
    finiteHSCompression b c x y F v=∑ k ∈ F,⟪c k,columnOperator b y v⟫_ℂ • x k := by
  classical
  simp only [finiteHSCompression,finiteHSColumns,map_sum,comp_apply,sum_apply,
    columnOperator_single,smulRight_apply]
  rfl

lemma finiteHSCompression_range (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) :
    LinearMap.range (finiteHSCompression b c x y F).toLinearMap≤
      Submodule.span ℂ (x '' (F:Set κ)) := by
  rintro v ⟨u,rfl⟩
  change finiteHSCompression b c x y F u ∈ Submodule.span ℂ (x '' (F:Set κ))
  rw [finiteHSCompression_apply]
  exact Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k,hk,rfl⟩))

lemma finiteHSCompression_finite_range (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) :
    FiniteDimensional ℂ (LinearMap.range (finiteHSCompression b c x y F).toLinearMap) := by
  let : FiniteDimensional ℂ (Submodule.span ℂ (x '' (F:Set κ))) :=
    FiniteDimensional.span_of_finite ℂ (F.finite_toSet.image x)
  exact Submodule.finiteDimensional_of_le (finiteHSCompression_range b c x y F)

lemma hsRectangularTrace_cyclic (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) :
    hsRectangularTrace b c x y=
      ∑' k,⟪c k,(columnOperator b y).comp (columnOperator c x) (c k)⟫_ℂ := by
  let S := adjoint (columnOperator c x)
  let T := columnOperator b y
  have hS : hilbertSchmidtEnergy S b<⊤ := by
    dsimp only [S]
    rw [hilbertSchmidtEnergy_adjoint]
    exact columnOperator_rectangular_HS c x
  have hT : hilbertSchmidtEnergy T b<⊤ := columnOperator_rectangular_HS b y
  rw [hsRectangularTrace_eq]
  have h := hsProductTrace_adjoint S T b c hS hT
  simpa only [hsProductTrace,S,T,adjoint_inner_left,adjoint_inner_right,
    adjoint_adjoint,comp_apply] using h

theorem finiteHSCompression_trace (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) :
    Summable (fun i => ‖⟪b i,finiteHSCompression b c x y F (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,finiteHSCompression b c x y F (b i)⟫_ℂ)=
      ∑ k ∈ F,⟪c k,columnOperator b y (x k)⟫_ℂ := by
  classical
  refine ⟨(hsRectangularTrace_absolute_bound b c (finiteHSColumns x F) y).1,?_⟩
  dsimp only [finiteHSCompression]
  rw [← hsRectangularTrace_eq,hsRectangularTrace_cyclic]
  simp only [comp_apply,columnOperator_rectangular_basis,finiteHSColumns_apply]
  rw [tsum_eq_sum (s := F) (fun k hk => by simp only [ite_eq_right hk,map_zero,inner_zero_right])]
  exact Finset.sum_congr rfl (fun k hk => by rw [ite_eq_left hk])

theorem finiteHSCompression_absolute_error (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) :
    Summable (fun i => ‖⟪b i,((columnOperator c x).comp (columnOperator b y)-
      finiteHSCompression b c x y F) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,((columnOperator c x).comp (columnOperator b y)-
      finiteHSCompression b c x y F) (b i)⟫_ℂ‖)≤‖x-finiteHSColumns x F‖*‖y‖ := by
  have he : (columnOperator c x).comp (columnOperator b y)-finiteHSCompression b c x y F=
      (columnOperator c (x-finiteHSColumns x F)).comp (columnOperator b y) := by
    rw [finiteHSCompression,map_sub,sub_comp]
  rw [he]
  exact hsRectangularTrace_absolute_bound b c _ _

theorem finiteHSCompression_norm_error (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) :
    ‖(columnOperator c x).comp (columnOperator b y)-finiteHSCompression b c x y F‖≤
      ‖x-finiteHSColumns x F‖*‖y‖ := by
  have he : (columnOperator c x).comp (columnOperator b y)-finiteHSCompression b c x y F=
      (columnOperator c (x-finiteHSColumns x F)).comp (columnOperator b y) := by
    rw [finiteHSCompression,map_sub,sub_comp]
  rw [he]
  have hleft : ‖columnOperator c (x-finiteHSColumns x F)‖≤‖x-finiteHSColumns x F‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    exact columnSeries_bound c _
  have hright : ‖columnOperator b y‖≤‖y‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    exact columnSeries_bound b y
  exact (opNorm_comp_le _ _).trans (mul_le_mul hleft hright (norm_nonneg _) (norm_nonneg _))

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def finiteQuantumCompression {l : ℝ} (hl : 0<l) (γ z : ℂ) (F : Finset κ) :
    ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  finiteHSCompression b c (D.fixedTraceLeft b c) (D.fixedTraceRight b hl γ z) F

theorem finiteQuantumCompression_finite_range {l : ℝ} (hl : 0<l)
    (γ z : ℂ) (F : Finset κ) :
    FiniteDimensional ℂ (LinearMap.range (D.finiteQuantumCompression b c hl γ z F).toLinearMap) :=
  finiteHSCompression_finite_range b c _ _ F

theorem finiteQuantumCompression_trace {l : ℝ} (hl : 0<l) (γ z : ℂ) (F : Finset κ) :
    Summable (fun i => ‖⟪b i,D.finiteQuantumCompression b c hl γ z F (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,D.finiteQuantumCompression b c hl γ z F (b i)⟫_ℂ)=
      ∑ k ∈ F,⟪c k,columnOperator b (D.fixedTraceRight b hl γ z) (D.fixedTraceLeft b c k)⟫_ℂ :=
  finiteHSCompression_trace b c _ _ F

set_option maxHeartbeats 1600000 in
/-- A single finite section works for every z, including both sides
of the analytic strip, and controls both trace and operator
error. No counting or multiplicity statement is inferred from it. -/
theorem finiteQuantumCompression_uniform_error {l : ℝ} (hl : 0<l) (γ : ℂ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ F₀ : Finset κ,∀ F,F₀⊆F → ∀ z : ℂ,
      (∑' i,‖⟪b i,(D.correctedCompression hs hl γ z-
        D.finiteQuantumCompression b c hl γ z F) (b i)⟫_ℂ‖)<ε ∧
      ‖D.correctedCompression hs hl γ z-D.finiteQuantumCompression b c hl γ z F‖<ε := by
  let x := D.fixedTraceLeft b c
  let C := ((1+‖γ‖)*D.boundConstant)*‖x‖
  have ht : Tendsto (fun F => ‖x-finiteHSColumns x F‖*C) atTop (𝓝 (0:ℝ)) := by
    simpa only [sub_self,norm_zero,zero_mul] using
      ((finiteHSColumns_tendsto x).const_sub x).norm.mul_const C
  have he := ht.eventually (gt_mem_nhds hε)
  obtain ⟨F₀,hF₀⟩ := eventually_atTop.mp he
  refine ⟨F₀,fun F hF z => ?_⟩
  have htail := hF₀ F hF
  have hy : ‖D.fixedTraceRight b hl γ z‖≤C := D.fixedTraceRight_norm_le b c hl γ z
  rw [D.correctedCompression_fixed_HS_factor hs b c hl γ]
  constructor
  · exact ((finiteHSCompression_absolute_error b c x (D.fixedTraceRight b hl γ z) F).2.trans
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _))).trans_lt htail
  · exact ((finiteHSCompression_norm_error b c x (D.fixedTraceRight b hl γ z) F).trans
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _))).trans_lt htail

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Paired Basis Compression Limit -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace Filter
open scoped Classical InnerProductSpace ENNReal Topology lp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

section Projections
variable {work ι : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]

def pairedBasisSpan (basis : HilbertBasis ι ℂ work) (indices : Finset ι) : Submodule ℂ work :=
  Submodule.span ℂ ((indices.image (fun idx => basis idx)):Set work)

instance pairedBasisSpan_finiteDimensional (basis : HilbertBasis ι ℂ work) (indices : Finset ι) :
    FiniteDimensional ℂ (pairedBasisSpan basis indices) :=
  FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)

instance pairedBasisSpan_completeSpace (basis : HilbertBasis ι ℂ work) (indices : Finset ι) :
    CompleteSpace (pairedBasisSpan basis indices) :=
  FiniteDimensional.completeSpace ℂ _

def pairedBasisInclusion (basis : HilbertBasis ι ℂ work) (indices : Finset ι) :
    pairedBasisSpan basis indices →ₗᵢ[ℂ] work :=
  (pairedBasisSpan basis indices).subtypeₗᵢ

def pairedBasisProjection (basis : HilbertBasis ι ℂ work) (indices : Finset ι) : work →L[ℂ] work :=
  (pairedBasisSpan basis indices).starProjection

theorem pairedBasisProjection_eq_inclusion_comp_adjoint (basis : HilbertBasis ι ℂ work)
    (indices : Finset ι) :
    pairedBasisProjection basis indices =
      (pairedBasisInclusion basis indices).toContinuousLinearMap.comp
        (adjoint (pairedBasisInclusion basis indices).toContinuousLinearMap) := by
  change (pairedBasisSpan basis indices).starProjection =
    (pairedBasisSpan basis indices).subtypeL.comp (adjoint (pairedBasisSpan basis indices).subtypeL)
  rw [Submodule.adjoint_subtypeL]
  rfl

omit [CompleteSpace work] in
theorem pairedBasisProjection_norm_le (basis : HilbertBasis ι ℂ work) (indices : Finset ι) :
    ‖pairedBasisProjection basis indices‖ ≤ 1 :=
  (pairedBasisSpan basis indices).starProjection_norm_le

theorem pairedBasisProjection_adjoint (basis : HilbertBasis ι ℂ work) (indices : Finset ι) :
    adjoint (pairedBasisProjection basis indices) = pairedBasisProjection basis indices :=
  isSelfAdjoint_iff'.mp (isSelfAdjoint_starProjection (pairedBasisSpan basis indices))

omit [CompleteSpace work] in
theorem pairedBasisProjection_eq_rankOne_sum (basis : HilbertBasis ι ℂ work) (indices : Finset ι) :
    pairedBasisProjection basis indices = ∑ idx ∈ indices,rankOne ℂ (basis idx) (basis idx) := by
  let localBasis : OrthonormalBasis (↥indices) ℂ (pairedBasisSpan basis indices) :=
    OrthonormalBasis.span basis.orthonormal indices
  rw [pairedBasisProjection,localBasis.starProjection_eq_sum_rankOne,
    ← Finset.sum_coe_sort indices (fun idx => rankOne ℂ (basis idx) (basis idx))]
  apply Finset.sum_congr rfl
  intro idx _
  have he : (localBasis idx:work)=basis idx.val := OrthonormalBasis.span_apply basis.orthonormal indices idx
  rw [he]

end Projections

section Limits
variable {source target ι κ : Type*}
  [NormedAddCommGroup source] [InnerProductSpace ℂ source] [CompleteSpace source]
  [NormedAddCommGroup target] [InnerProductSpace ℂ target] [CompleteSpace target]

omit [CompleteSpace source] in
theorem tendsto_comp_pairedBasisProjection_of_energy (operator : source →L[ℂ] target)
    (basis : HilbertBasis ι ℂ source) (henergy : hilbertSchmidtEnergy operator basis < ⊤) :
    Tendsto (fun indices : Finset ι => operator.comp (pairedBasisProjection basis indices)) atTop (𝓝 operator) := by
  let : DecidableEq ι := Classical.decEq ι
  have hs : Summable (fun idx => ‖operator (basis idx)‖^2) := by
    have h := ENNReal.summable_toReal henergy.ne
    simpa only [hilbertSchmidtEnergy,ENNReal.toReal_ofReal (sq_nonneg _)] using h
  have hmem : Memℓp (fun idx => operator (basis idx)) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using hs
  let columns : ℓ²(ι,target) := ⟨fun idx => operator (basis idx),hmem⟩
  have hcolumns : columnOperator basis columns = operator := by
    ext point
    rw [columnOperator_apply]
    exact (by simpa only [basis.repr_apply_apply,map_smul,columns,lp.coe_mk] using ((basis.hasSum_repr point).mapL operator).tsum_eq)
  have hfinite (indices : Finset ι) :
      operator.comp (pairedBasisProjection basis indices) = columnOperator basis (finiteHSColumns columns indices) := by
    ext point
    rw [comp_apply,pairedBasisProjection_eq_rankOne_sum,sum_apply,map_sum,finiteHSColumns,map_sum,sum_apply]
    apply Finset.sum_congr rfl
    intro idx _
    rw [columnOperator_single]
    simp only [rankOne_apply,map_smul,smulRight_apply,innerSL_apply_apply]
    rfl
  have ht := ((columnOperator basis).continuous.tendsto columns).comp (finiteHSColumns_tendsto columns)
  rw [hcolumns] at ht
  exact ht.congr' (Eventually.of_forall fun indices => (hfinite indices).symm)

theorem tendsto_pairedBasisProjection_comp_of_energy (operator : source →L[ℂ] target)
    (input : HilbertBasis ι ℂ source) (output : HilbertBasis κ ℂ target)
    (henergy : hilbertSchmidtEnergy operator input < ⊤) :
    Tendsto (fun indices : Finset κ => (pairedBasisProjection output indices).comp operator) atTop (𝓝 operator) := by
  have ha : hilbertSchmidtEnergy (adjoint operator) output < ⊤ := by
    simpa only [hilbertSchmidtEnergy_adjoint operator input output] using henergy
  have ht := (adjoint.continuous.tendsto (adjoint operator)).comp
    (tendsto_comp_pairedBasisProjection_of_energy (adjoint operator) output ha)
  simpa only [Function.comp_def,adjoint_comp,adjoint_adjoint,pairedBasisProjection_adjoint] using ht

theorem tendsto_pairedBasisProjection_double_of_energy {α : Type*} {filter : Filter α}
    (operator : source →L[ℂ] target) (input : HilbertBasis ι ℂ source) (output : HilbertBasis κ ℂ target)
    (henergy : hilbertSchmidtEnergy operator input < ⊤)
    (inputSections : α → Finset ι) (outputSections : α → Finset κ)
    (hi : Tendsto inputSections filter atTop) (ho : Tendsto outputSections filter atTop) :
    Tendsto (fun index => (pairedBasisProjection output (outputSections index)).comp
      (operator.comp (pairedBasisProjection input (inputSections index)))) filter (𝓝 operator) := by
  have hright := (tendsto_comp_pairedBasisProjection_of_energy operator input henergy).comp hi
  have hleft := (tendsto_pairedBasisProjection_comp_of_energy operator input output henergy).comp ho
  have hnorm := (tendsto_iff_norm_sub_tendsto_zero.mp hright).add (tendsto_iff_norm_sub_tendsto_zero.mp hleft)
  rw [zero_add] at hnorm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun idx => ?_) hnorm
  let right := operator.comp (pairedBasisProjection input (inputSections idx))
  let project := pairedBasisProjection output (outputSections idx)
  change ‖project.comp right-operator‖ ≤ ‖right-operator‖ + ‖project.comp operator-operator‖
  have he : project.comp right-operator =
      project.comp (right-operator)+(project.comp operator-operator) := by rw [comp_sub]; abel
  calc
    _ = _ := congrArg norm he
    _ ≤ ‖project.comp (right-operator)‖ + ‖project.comp operator-operator‖ := norm_add_le _ _
    _ ≤ _ := add_le_add ( (opNorm_comp_le project (right-operator)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (pairedBasisProjection_norm_le output (outputSections idx)))) le_rfl

theorem tendsto_pairedBasisProjection_double_of_trace {α : Type*} {filter : Filter α}
    (operator : source →L[ℂ] target) (input : HilbertBasis ι ℂ source) (output : HilbertBasis κ ℂ target)
    (htrace : extendedTraceNorm operator < ⊤)
    (inputSections : α → Finset ι) (outputSections : α → Finset κ)
    (hi : Tendsto inputSections filter atTop) (ho : Tendsto outputSections filter atTop) :
    Tendsto (fun index => (pairedBasisProjection output (outputSections index)).comp
      (operator.comp (pairedBasisProjection input (inputSections index)))) filter (𝓝 operator) :=
  tendsto_pairedBasisProjection_double_of_energy operator input output
    ((hilbertSchmidtEnergy_le_of_extendedTraceNorm_finite operator input htrace).trans_lt ENNReal.ofReal_lt_top)
    inputSections outputSections hi ho

end Limits

end HighDimPolya

end
end

/-! ## Paired Block Basis Sections -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace Filter
open scoped Classical ENNReal InnerProductSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {label : Type*} [Fintype label] {spaces indices : label → Type*}
  [∀ row, NormedAddCommGroup (spaces row)] [∀ row, InnerProductSpace ℂ (spaces row)]
  [∀ row, CompleteSpace (spaces row)]

omit [∀ (row : label), CompleteSpace (spaces row)] in
private theorem pairedBlock_inner_single_left (row : label) (vector : spaces row)
    (point : PiLp 2 spaces) :
    ⟪PiLp.single 2 row vector, point⟫_ℂ = ⟪vector, point row⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_eq_single row]
  · rw [PiLp.single_eq_same]
  · intro other hne
    rw [PiLp.single_eq_of_ne 2 hne, inner_zero_left]

omit [∀ (row : label), CompleteSpace (spaces row)] in
theorem pairedBlockBasis_orthonormal (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row)) :
    Orthonormal ℂ (fun key : Σ row, indices row => PiLp.single 2 key.1 (basis key.1 key.2)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨row, idx⟩ ⟨col, jdx⟩
  rw [pairedBlock_inner_single_left]
  change ⟪basis row idx, (PiLp.single 2 col (basis col jdx) : PiLp 2 spaces) row⟫_ℂ = _
  by_cases he : row = col
  · subst col
    rw [PiLp.single_eq_same, orthonormal_iff_ite.mp (basis row).orthonormal]
    congr 1
    exact propext ⟨fun h => congrArg (fun coord : indices row => Sigma.mk row coord) h,
      fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  · rw [PiLp.single_eq_of_ne 2 he, inner_zero_right,
      ite_eq_right (fun h => he (congrArg Sigma.fst h))]

omit [∀ (row : label), CompleteSpace (spaces row)] in
theorem pairedBlockBasis_total (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row)) :
    (Submodule.span ℂ (Set.range
      (fun key : Σ row, indices row => PiLp.single 2 key.1 (basis key.1 key.2))))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro point hpoint
  rw [Submodule.mem_bot]
  apply PiLp.ext
  intro row
  have hzero (idx : indices row) : ⟪basis row idx, point row⟫_ℂ = 0 := by
    rw [← pairedBlock_inner_single_left]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (⟨row,idx⟩ : Σ col, indices col))) hpoint
  have hh := hasSum_norm_sq_inner (basis row) (point row)
  simp only [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hh
  have hn : ‖point row‖^2 = 0 := hh.unique hasSum_zero
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (point row)])

def pairedBlockBasis (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row)) :
    HilbertBasis (Σ row, indices row) ℂ (PiLp 2 spaces) :=
  HilbertBasis.mkOfOrthogonalEqBot (pairedBlockBasis_orthonormal basis) (pairedBlockBasis_total basis)

@[simp] theorem pairedBlockBasis_apply (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (key : Σ row, indices row) :
    pairedBlockBasis basis key = PiLp.single 2 key.1 (basis key.1 key.2) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) key

def pairedBlockSectionIndices (cuts : ∀ row, Finset (indices row)) : Finset (Σ row, indices row) :=
  Finset.univ.sigma cuts

theorem tendsto_pairedBlockSectionIndices {sequence : Type*} {filter : Filter sequence}
    (cuts : sequence → ∀ row, Finset (indices row))
    (hcuts : ∀ row, Tendsto (fun step => cuts step row) filter atTop) :
    Tendsto (fun step => pairedBlockSectionIndices (cuts step)) filter atTop := by
  apply tendsto_atTop.2
  intro target
  have hlocal (key : ↥target) : ∀ᶠ step in filter, key.val.2 ∈ cuts step key.val.1 :=
    ((tendsto_atTop.1 (hcuts key.val.1)) {key.val.2}).mono fun _ h =>
      h (Finset.mem_singleton_self _)
  filter_upwards [eventually_all.2 hlocal] with step hstep
  intro key hkey
  exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, hstep ⟨key,hkey⟩⟩

def pairedCountableSection (basisIndex : Type*) [Countable basisIndex] (step : ℕ) : Finset basisIndex :=
  letI := Encodable.ofCountable basisIndex
  (Finset.range step).preimage Encodable.encode Encodable.encode_injective.injOn

theorem tendsto_pairedCountableSection (basisIndex : Type*) [Countable basisIndex] :
    Tendsto (pairedCountableSection basisIndex) atTop atTop := by
  let := Encodable.ofCountable basisIndex
  exact (tendsto_finset_preimage_atTop_atTop Encodable.encode_injective).comp tendsto_finset_range

theorem pairedBlockBasisProjection_apply (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) (point : PiLp 2 spaces) (row : label) :
    (pairedBasisProjection (pairedBlockBasis basis) (pairedBlockSectionIndices cuts) point) row =
      pairedBasisProjection (basis row) (cuts row) (point row) := by
  rw [pairedBasisProjection_eq_rankOne_sum, pairedBasisProjection_eq_rankOne_sum]
  simp only [sum_apply]
  change PiLp.proj (𝕜 := ℂ) 2 spaces row (∑ key ∈ Finset.univ.sigma cuts,
    rankOne ℂ (pairedBlockBasis basis key) (pairedBlockBasis basis key) point) = _
  rw [map_sum, Finset.sum_sigma, Fintype.sum_eq_single row]
  · apply Finset.sum_congr rfl
    intro idx _
    simp only [pairedBlockBasis_apply, rankOne_apply, PiLp.proj_apply, PiLp.smul_apply,
      pairedBlock_inner_single_left, PiLp.single_eq_same]
  · intro col hne
    apply Finset.sum_eq_zero
    intro idx _
    simp only [pairedBlockBasis_apply, rankOne_apply, PiLp.proj_apply, PiLp.smul_apply,
      PiLp.single_eq_of_ne 2 (Ne.symm hne), smul_zero]

abbrev PairedBlockSectionSpace (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) :=
  PiLp 2 (fun row => pairedBasisSpan (basis row) (cuts row))

instance pairedBlockSection_finiteDimensional (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) : FiniteDimensional ℂ (PairedBlockSectionSpace basis cuts) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (∀ row, ↥(pairedBasisSpan (basis row) (cuts row)))).toLinearMap
    (WithLp.linearEquiv 2 ℂ (∀ row, ↥(pairedBasisSpan (basis row) (cuts row)))).injective

def pairedBlockSectionInclusion (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) : PairedBlockSectionSpace basis cuts →ₗᵢ[ℂ] PiLp 2 spaces where
  toFun point := WithLp.toLp 2 fun row => pairedBasisInclusion (basis row) (cuts row) (point row)
  map_add' left right := by ext row; simp
  map_smul' scalar point := by ext row; simp
  norm_map' := by
    intro point
    change ‖WithLp.toLp 2 (fun row : label => pairedBasisInclusion (basis row) (cuts row) (point row))‖ =
      ‖point‖
    simp only [PiLp.norm_eq_of_L2, LinearIsometry.norm_map]

omit [∀ (row : label), CompleteSpace (spaces row)] in
@[simp] theorem pairedBlockSectionInclusion_apply (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) (point : PairedBlockSectionSpace basis cuts) (row : label) :
    (pairedBlockSectionInclusion basis cuts point) row = pairedBasisInclusion (basis row) (cuts row) (point row) :=
  rfl

omit [∀ (row : label), CompleteSpace (spaces row)] in
theorem pairedBlockSectionInclusion_single (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) (col : label) (point : pairedBasisSpan (basis col) (cuts col)) :
    pairedBlockSectionInclusion basis cuts (PiLp.single 2 col point) =
      PiLp.single 2 col (pairedBasisInclusion (basis col) (cuts col) point) := by
  apply PiLp.ext
  intro idx
  rw [pairedBlockSectionInclusion_apply]
  by_cases he : idx = col
  · subst idx
    simp only [PiLp.single_eq_same]
  · rw [PiLp.single_eq_of_ne 2 he, PiLp.single_eq_of_ne 2 he, map_zero]

theorem adjoint_pairedBlockSectionInclusion_apply (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) (point : PiLp 2 spaces) (row : label) :
    (adjoint (pairedBlockSectionInclusion basis cuts).toContinuousLinearMap point) row =
      adjoint (pairedBasisInclusion (basis row) (cuts row)).toContinuousLinearMap (point row) := by
  apply ext_inner_left ℂ
  intro vector
  have h := adjoint_inner_right (pairedBlockSectionInclusion basis cuts).toContinuousLinearMap
    (PiLp.single 2 row vector) point
  rw [pairedBlock_inner_single_left] at h
  change _ = ⟪pairedBlockSectionInclusion basis cuts (PiLp.single 2 row vector),point⟫_ℂ at h
  rw [pairedBlockSectionInclusion_single, pairedBlock_inner_single_left] at h
  exact h.trans (adjoint_inner_right (pairedBasisInclusion (basis row) (cuts row)).toContinuousLinearMap
    vector (point row)).symm

theorem pairedBlockSection_projection (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) :
    let inclusion := (pairedBlockSectionInclusion basis cuts).toContinuousLinearMap
    inclusion.comp (adjoint inclusion) =
      pairedBasisProjection (pairedBlockBasis basis) (pairedBlockSectionIndices cuts) := by
  intro inclusion
  apply ContinuousLinearMap.ext
  intro point
  apply PiLp.ext
  intro row
  change (pairedBlockSectionInclusion basis cuts
    (adjoint (pairedBlockSectionInclusion basis cuts).toContinuousLinearMap point)) row = _
  rw [pairedBlockSectionInclusion_apply, adjoint_pairedBlockSectionInclusion_apply,
    pairedBlockBasisProjection_apply, pairedBasisProjection_eq_inclusion_comp_adjoint]
  rfl

theorem pairedBlockSection_compress_diagonal (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) (operators : ∀ row, spaces row →L[ℂ] spaces row) :
    isometricCompression (pairedBlockSectionInclusion basis cuts) (pairedFiniteBlockDiagonal operators) =
      pairedFiniteBlockDiagonal (fun row => isometricCompression (pairedBasisInclusion (basis row) (cuts row))
        (operators row)) := by
  apply ContinuousLinearMap.ext
  intro point
  apply PiLp.ext
  intro row
  change (adjoint (pairedBlockSectionInclusion basis cuts).toContinuousLinearMap
    (pairedFiniteBlockDiagonal operators (pairedBlockSectionInclusion basis cuts point))) row = _
  rw [adjoint_pairedBlockSectionInclusion_apply]
  change adjoint (pairedBasisInclusion (basis row) (cuts row)).toContinuousLinearMap
    (operators row ((pairedBlockSectionInclusion basis cuts point) row)) = _
  rw [pairedBlockSectionInclusion_apply]
  rfl

theorem pairedBlockSection_compress_entry (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (row col : label) :
    pairedFiniteBlockEntry (isometricCompression (pairedBlockSectionInclusion basis cuts) operator) row col =
      (adjoint (pairedBasisInclusion (basis row) (cuts row)).toContinuousLinearMap).comp
        ((pairedFiniteBlockEntry operator row col).comp (pairedBasisInclusion (basis col) (cuts col)).toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro point
  rw [pairedFiniteBlockEntry_apply]
  change (adjoint (pairedBlockSectionInclusion basis cuts).toContinuousLinearMap
    (operator (pairedBlockSectionInclusion basis cuts (PiLp.single 2 col point)))) row = _
  rw [adjoint_pairedBlockSectionInclusion_apply, pairedBlockSectionInclusion_single]
  rfl

theorem pairedBlockSection_entry_traceNorm_le (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (row col : label) :
    extendedTraceNorm (pairedFiniteBlockEntry (isometricCompression (pairedBlockSectionInclusion basis cuts)
      operator) row col) ≤ extendedTraceNorm (pairedFiniteBlockEntry operator row col) := by
  rw [pairedBlockSection_compress_entry]
  exact extendedTraceNorm_cross_isometry_le _ _ _

theorem pairedBlockSection_entry_energy_le (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (row col : label) :
    hilbertSchmidtEnergy (pairedFiniteBlockEntry (isometricCompression (pairedBlockSectionInclusion basis cuts)
        operator) row col)
      (stdOrthonormalBasis ℂ (pairedBasisSpan (basis col) (cuts col))).toHilbertBasis ≤
      hilbertSchmidtEnergy (pairedFiniteBlockEntry operator row col) (basis col) := by
  rw [pairedBlockSection_compress_entry]
  exact hilbertSchmidtEnergy_cross_isometry_le _ _ _ _ _

theorem pairedBlockBasis_energy_eq_sum (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) :
    hilbertSchmidtEnergy operator (pairedBlockBasis basis) =
      ∑ col, ∑ row, hilbertSchmidtEnergy (pairedFiniteBlockEntry operator row col) (basis col) := by
  unfold hilbertSchmidtEnergy
  rw [tsum_sigma', tsum_fintype]
  apply Finset.sum_congr rfl
  intro col _
  simp only [pairedBlockBasis_apply, PiLp.norm_sq_eq_of_L2, pairedFiniteBlockEntry_apply,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [← tsum_fintype (L := SummationFilter.unconditional label)]
  exact tsum_comm

theorem pairedBlockBasis_energy_lt_top_of_entries (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (htrace : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry operator row col) < ⊤) :
    hilbertSchmidtEnergy operator (pairedBlockBasis basis) < ⊤ := by
  rw [pairedBlockBasis_energy_eq_sum]
  exact ENNReal.sum_lt_top.mpr fun col _ => ENNReal.sum_lt_top.mpr fun row _ =>
    (hilbertSchmidtEnergy_le_of_extendedTraceNorm_finite _ (basis col) (htrace row col)).trans_lt
      ENNReal.ofReal_lt_top

theorem tendsto_pairedBlockSection_double_of_entries {sequence : Type*} {filter : Filter sequence}
    (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : sequence → ∀ row, Finset (indices row))
    (hcuts : ∀ row, Tendsto (fun step => cuts step row) filter atTop)
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (htrace : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry operator row col) < ⊤) :
    Tendsto (fun step =>
      let inclusion := (pairedBlockSectionInclusion basis (cuts step)).toContinuousLinearMap
      let project := inclusion.comp (adjoint inclusion)
      project.comp (operator.comp project)) filter (𝓝 operator) := by
  simpa only [pairedBlockSection_projection] using
    tendsto_pairedBasisProjection_double_of_energy operator (pairedBlockBasis basis) (pairedBlockBasis basis)
      (pairedBlockBasis_energy_lt_top_of_entries basis operator htrace)
      (fun step => pairedBlockSectionIndices (cuts step)) (fun step => pairedBlockSectionIndices (cuts step))
      (tendsto_pairedBlockSectionIndices cuts hcuts) (tendsto_pairedBlockSectionIndices cuts hcuts)

end HighDimPolya

end
end

/-! ## Paired Finite Pencil Integral -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000

section Inertia
variable {space : Type*} [NormedAddCommGroup space] [InnerProductSpace ℂ space]
  [CompleteSpace space] [FiniteDimensional ℂ space]

theorem measurable_finiteNegativeInertia {X : Type*} [MeasurableSpace X] (inclusive : Bool)
    {operator : X → space →L[ℂ] space} (hop : StronglyMeasurable operator)
    (hself : ∀ point,IsSelfAdjoint (operator point)) :
    Measurable (fun point => finiteNegativeInertia inclusive (operator point) (hself point)) := by
  let : MeasurableSpace (space →L[ℂ] space) := borel _
  let : BorelSpace (space →L[ℂ] space) := ⟨rfl⟩
  let Hermitian := {value : space →L[ℂ] space // IsSelfAdjoint value}
  let family : X → Hermitian := fun point => ⟨operator point,hself point⟩
  have hfamily : Measurable family := hop.measurable.subtype_mk
  let count (flag : Bool) (value : Hermitian) := finiteNegativeInertia flag value.val value.property
  have hstrict : LowerSemicontinuous (count false) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro bound
    refine Metric.isOpen_iff.mpr fun value hvalue => ?_
    obtain ⟨radius,hradius,hnear⟩ := exists_finiteNegativeInertia_local_bracket value.val value.property
    refine ⟨radius,hradius,fun other hother => ?_⟩
    change bound < count false other
    change bound < count false value at hvalue
    have hd : ‖other.val-value.val‖<radius := by
      change dist other.val value.val<radius at hother
      simpa only [dist_eq_norm] using hother
    exact hvalue.trans_le (hnear other.val other.property hd false).1
  have hinclusive : UpperSemicontinuous (count true) := by
    rw [upperSemicontinuous_iff_isOpen_preimage]
    intro bound
    refine Metric.isOpen_iff.mpr fun value hvalue => ?_
    obtain ⟨radius,hradius,hnear⟩ := exists_finiteNegativeInertia_local_bracket value.val value.property
    refine ⟨radius,hradius,fun other hother => ?_⟩
    change count true other < bound
    change count true value < bound at hvalue
    have hd : ‖other.val-value.val‖<radius := by
      change dist other.val value.val<radius at hother
      simpa only [dist_eq_norm] using hother
    exact (hnear other.val other.property hd true).2.trans_lt hvalue
  cases inclusive
  · exact hstrict.measurable.comp hfamily
  · exact hinclusive.measurable.comp hfamily

theorem finiteNegativeInertia_le_finrank (inclusive : Bool)
    (operator : space →L[ℂ] space) (hself : IsSelfAdjoint operator) :
    finiteNegativeInertia inclusive operator hself ≤ Module.finrank ℂ space := by
  simpa only [finiteNegativeInertia,Fintype.card_fin] using
    Fintype.card_subtype_le (fun idx => negativeInertiaAccept inclusive (pairedFiniteEigenvalues operator hself idx))

def pairedFinitePencilCount (inclusive : Bool) (reference : space →L[ℂ] space)
    (href : IsSelfAdjoint reference) (level : ℝ) (weight : space →L[ℂ] space)
    (hweight : IsSelfAdjoint weight) : ℕ :=
  finiteNegativeInertia inclusive (pairedPhysicalPencil reference level weight)
    (pairedPhysicalPencil_isSelfAdjoint reference weight href hweight level)

theorem pairedFinitePencilCount_eq_weightedCount (inclusive : Bool) (reference : space →L[ℂ] space)
    (href : IsSelfAdjoint reference) (level : ℝ) (weight : space →L[ℂ] space)
    (hweight : weight.IsPositive) (hunit : IsUnit weight) :
    pairedFinitePencilCount inclusive reference href level weight hweight.isSelfAdjoint =
      finiteEigenCountAbove inclusive (pairedWeightedOperator weight reference)
        (pairedWeightedOperator_isSelfAdjoint weight reference hweight href) level :=
  (finiteEigenCountAbove_pairedWeightedOperator_eq_pencil_inertia inclusive weight reference
    hweight hunit href level).symm

theorem integrable_pairedFinitePencilCount {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (inclusive : Bool) (reference : space →L[ℂ] space)
    (href : IsSelfAdjoint reference) (level : ℝ) {weight : X → space →L[ℂ] space}
    (hweight : StronglyMeasurable weight) (hself : ∀ point,IsSelfAdjoint (weight point)) :
    Integrable (fun point => (pairedFinitePencilCount inclusive reference href level (weight point) (hself point):ℝ)) μ := by
  have hm := measurable_finiteNegativeInertia inclusive
    (pairedPhysicalPencil_stronglyMeasurable hweight reference level)
    (fun point => pairedPhysicalPencil_isSelfAdjoint reference (weight point) href (hself point) level)
  have hcast : Measurable (fun value : ℕ => (value:ℝ)) := measurable_of_countable _
  refine (integrable_const (Module.finrank ℂ space:ℝ)).mono'
    (hcast.comp hm).aestronglyMeasurable (Eventually.of_forall fun point => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast finiteNegativeInertia_le_finrank inclusive (pairedPhysicalPencil reference level (weight point))
    (pairedPhysicalPencil_isSelfAdjoint reference (weight point) href (hself point) level)

end Inertia

section Sum
variable {label : Type*} [Fintype label] {blocks : label → Type*}
  [∀ idx, NormedAddCommGroup (blocks idx)] [∀ idx, InnerProductSpace ℂ (blocks idx)]

theorem pairedFiniteBlockDiagonal_stronglyMeasurable {X : Type*} [MeasurableSpace X]
    {weight : X → ∀ idx, blocks idx →L[ℂ] blocks idx}
    (hweight : ∀ idx,StronglyMeasurable (fun point => weight point idx)) :
    StronglyMeasurable (fun point => pairedFiniteBlockDiagonal (weight point)) := by
  let component (idx : label) (point : X) := (pairedFiniteBlockInclusion idx).comp
    ((weight point idx).comp (PiLp.proj 2 blocks idx))
  have hdecomp (point : X) : pairedFiniteBlockDiagonal (weight point)=∑ idx,component idx point := by
    apply ContinuousLinearMap.ext
    intro source
    apply (PiLp.continuousLinearEquiv 2 ℂ blocks).injective
    rw [sum_apply,map_sum]
    exact (LinearMap.sum_single_apply blocks (fun idx => weight point idx (source idx))).symm
  simp only [hdecomp]
  refine Finset.stronglyMeasurable_fun_sum _ fun idx _ => ?_
  have hcont : Continuous (fun value : blocks idx →L[ℂ] blocks idx => (pairedFiniteBlockInclusion idx).comp
      (value.comp (PiLp.proj 2 blocks idx))) :=
    (continuous_id.clm_comp_const (PiLp.proj 2 blocks idx)).const_clm_comp (pairedFiniteBlockInclusion idx)
  exact hcont.comp_stronglyMeasurable (hweight idx)

end Sum

section Expectation
variable {label : Type*} [Fintype label] {spaces auxiliary : label → Type*}
  [∀ idx, NormedAddCommGroup (spaces idx)] [∀ idx, InnerProductSpace ℂ (spaces idx)]
  [∀ idx, CompleteSpace (spaces idx)] [∀ idx, FiniteDimensional ℂ (spaces idx)]
  [∀ idx, NormedAddCommGroup (auxiliary idx)] [∀ idx, InnerProductSpace ℂ (auxiliary idx)]
  [∀ idx, CompleteSpace (auxiliary idx)] [∀ idx, FiniteDimensional ℂ (auxiliary idx)]

local instance {family : label → Type*} [∀ idx, NormedAddCommGroup (family idx)]
    [∀ idx, InnerProductSpace ℂ (family idx)] [∀ idx, FiniteDimensional ℂ (family idx)] :
    FiniteDimensional ℂ (PiLp 2 family) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).injective

theorem integral_abs_pairedFinitePencilCount_le_filter_sums {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (inclusive : Bool)
    (weight : X → ∀ idx,spaces idx →L[ℂ] spaces idx)
    (hweight : ∀ idx,StronglyMeasurable (fun point => weight point idx))
    (hweightSelf : ∀ point idx,IsSelfAdjoint (weight point idx))
    (reference : ∀ idx,spaces idx →L[ℂ] spaces idx) (href : ∀ idx,IsSelfAdjoint (reference idx))
    (level : ℝ)
    (hregular : ∀ᵐ point ∂μ,∀ idx,(weight point idx).IsPositive ∧ IsUnit (weight point idx) ∧
      IsUnit (pairedPhysicalPencil (reference idx) level (weight point idx)))
    (maps : ∀ idx,auxiliary idx →L[ℂ] spaces idx)
    (sign : PiLp 2 auxiliary →L[ℂ] PiLp 2 auxiliary)
    (hsign : IsSelfAdjoint sign) (hinvol : sign*sign=1)
    (hzero : ∀ idx,pairedFiniteBlockEntry sign idx idx=0) {cutoff : ℝ} (hcut : 0<cutoff) :
    let base := pairedFiniteBlockDiagonal reference
    let hbase := pairedFiniteBlockDiagonal_isSelfAdjoint reference href
    let perturbation := pairedInertiaCoupling (pairedFiniteBlockMap maps) sign
    let hpert := pairedInertiaCoupling_isSelfAdjoint (pairedFiniteBlockMap maps) sign hsign
    let global := fun point => pairedFiniteBlockDiagonal (weight point)
    let hglobal := fun point => pairedFiniteBlockDiagonal_isSelfAdjoint (weight point) (hweightSelf point)
    let reduced := fun point idx => pairedPhysicalZ (reference idx) (maps idx) level (weight point idx)
    let single := fun idx point => (finiteOperatorTraceCLM (pairedRealFilter cutoff⁻¹ (reduced point idx))).re
    let pair := fun row col point => (pairedBlockTrace (pairedFiniteBlockEntry sign row col)
      (pairedRealFilter 1 (reduced point row)) (pairedRealFilter 1 (reduced point col))).re
    let loss := fun point =>
      |(pairedFinitePencilCount inclusive (base+perturbation) (hbase.add hpert) level (global point) (hglobal point):ℝ) -
        pairedFinitePencilCount inclusive base hbase level (global point) (hglobal point)|
    (∀ idx,Integrable (single idx) μ) →
    (∀ row,∀ col ∈ Finset.univ.filter (fun col => row≠col),Integrable (pair row col) μ) →
    Integrable loss μ ∧
      (∫ point,loss point ∂μ) ≤ 2*(∑ idx,∫ point,single idx point ∂μ) +
        (1+cutoff^2)^2 * (∑ row,∑ col ∈ Finset.univ.filter (fun col => row≠col),∫ point,pair row col point ∂μ) := by
  intro base hbase perturbation hpert global hglobal reduced single pair loss hsingle hpair
  have hglobalMeas : StronglyMeasurable global := pairedFiniteBlockDiagonal_stronglyMeasurable hweight
  have hloss : Integrable loss μ :=
    ((integrable_pairedFinitePencilCount μ inclusive (base+perturbation) (hbase.add hpert) level hglobalMeas hglobal).sub
      (integrable_pairedFinitePencilCount μ inclusive base hbase level hglobalMeas hglobal)).abs
  let neighbors := fun row : label => Finset.univ.filter (fun col => row≠col)
  let singleSum := fun point => ∑ idx,single idx point
  let pairSum := fun point => ∑ row,∑ col ∈ neighbors row,pair row col point
  have hsInt : Integrable singleSum μ := integrable_finsetSum _ fun idx _ => hsingle idx
  have hpInt (row : label) : Integrable (fun point => ∑ col ∈ neighbors row,pair row col point) μ :=
    integrable_finsetSum _ (hpair row)
  have hpSumInt : Integrable pairSum μ := integrable_finsetSum _ fun row _ => hpInt row
  have hpointwise : loss ≤ᵐ[μ] (fun point => 2*singleSum point+(1+cutoff^2)^2*pairSum point) := by
    filter_upwards [hregular] with point hpoint
    have hpos : (global point).IsPositive :=
      pairedFiniteBlockDiagonal_isPositive (weight point) (fun idx => (hpoint idx).1)
    have hunit : IsUnit (global point) :=
      (Pi.isUnit_iff.mpr (fun idx => (hpoint idx).2.1)).map pairedFiniteBlockDiagonal
    have hc₁ := pairedFinitePencilCount_eq_weightedCount inclusive (base+perturbation)
      (hbase.add hpert) level (global point) hpos hunit
    have hc₂ := pairedFinitePencilCount_eq_weightedCount inclusive base hbase level (global point) hpos hunit
    change |(pairedFinitePencilCount inclusive (base+perturbation) (hbase.add hpert) level (global point)
        (hglobal point):ℝ) - pairedFinitePencilCount inclusive base hbase level (global point) (hglobal point)| ≤ _
    rw [hc₁,hc₂]
    exact abs_finiteWeightedCount_blockDiagonal_le_filter_sums inclusive (weight point) reference level
      (fun idx => (hpoint idx).1) (fun idx => (hpoint idx).2.1) href (fun idx => (hpoint idx).2.2)
      maps sign hsign hinvol hzero hcut
  refine ⟨hloss,(integral_mono_ae hloss ((hsInt.const_mul _).add (hpSumInt.const_mul _)) hpointwise).trans_eq ?_⟩
  change (∫ point,2*singleSum point+(1+cutoff^2)^2*pairSum point ∂μ)=_
  rw [integral_add (hsInt.const_mul (2:ℝ)) (hpSumInt.const_mul ((1+cutoff^2)^2)),integral_const_mul,integral_const_mul]
  dsimp only [singleSum,pairSum]
  rw [integral_finsetSum _ (fun idx _ => hsingle idx),integral_finsetSum _ (fun row _ => hpInt row)]
  have hinner (row : label) : (∫ point,∑ col ∈ neighbors row,pair row col point ∂μ) =
      ∑ col ∈ neighbors row,∫ point,pair row col point ∂μ := integral_finsetSum _ (hpair row)
  simp only [hinner,neighbors]

end Expectation

end HighDimPolya

end
end

/-! ## Paired Single Label Count -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace Set
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

section Retained
variable {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work]
  [CompleteSpace work] [FiniteDimensional ℂ work]

theorem inertia_congr_operator (inclusive : Bool) {left right : work →L[ℂ] work}
    (hleft : IsSelfAdjoint left) (hright : IsSelfAdjoint right) (he : left = right) :
    finiteNegativeInertia inclusive left hleft = finiteNegativeInertia inclusive right hright := by
  subst right
  rfl

theorem pairedInvolution_inertia_eq_of_norm_lt_one (inclusive : Bool) (sign reduced : work →L[ℂ] work)
    (hsign : IsSelfAdjoint sign) (hinvol : sign * sign = 1)
    (hreduced : IsSelfAdjoint reduced) (hsmall : ‖reduced‖ < 1) :
    finiteNegativeInertia inclusive (sign - reduced) (hsign.sub hreduced) =
      finiteNegativeInertia inclusive sign hsign := by
  have hunit : IsUnit sign := ⟨⟨sign,sign,hinvol,hinvol⟩,rfl⟩
  have hnorm : ‖sign‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [pow_two,← norm_adjoint_comp_self,isSelfAdjoint_iff'.mp hsign]
    change ‖sign * sign‖ ≤ (1:ℝ)^2
    rw [hinvol,one_pow]
    exact norm_id_le
  have haway (time : ℝ) (htime : time ∈ Icc (0:ℝ) 1) :
      IsUnit (pairedAffineInertiaPencil sign reduced time) := by
    have hpert : ‖(time:ℂ) • (sign*reduced)‖ < 1 := by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg htime.1]
      calc
        _ ≤ 1 * (‖sign‖ * ‖reduced‖) :=
          mul_le_mul htime.2 (norm_mul_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ ‖reduced‖ := by
          simp only [one_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) hnorm
        _ < 1 := hsmall
    have he : pairedAffineInertiaPencil sign reduced time = sign*(1 - (time:ℂ) • (sign*reduced)) := by
      rw [pairedAffineInertiaPencil,mul_sub,mul_one,mul_smul_comm,← mul_assoc,hinvol,one_mul]
    rw [he]
    exact hunit.mul (isUnit_one_sub_of_norm_lt_one hpert)
  have hvar := abs_affineInertia_variation_le_sum_nullities inclusive sign reduced hsign hreduced ∅
    (by norm_num : (0:ℝ) ≤ 1) (fun time htime _ => haway time htime)
  dsimp only at hvar
  rw [inertia_congr_operator inclusive (pairedAffineInertiaPencil_isSelfAdjoint sign reduced hsign hreduced 0)
    hsign (by simp [pairedAffineInertiaPencil]),
    inertia_congr_operator inclusive (pairedAffineInertiaPencil_isSelfAdjoint sign reduced hsign hreduced 1)
      (hsign.sub hreduced) (by simp [pairedAffineInertiaPencil])] at hvar
  have hzero : |(finiteNegativeInertia inclusive (sign-reduced) (hsign.sub hreduced):ℤ) -
      finiteNegativeInertia inclusive sign hsign| = 0 :=
    le_antisymm (by simpa only [Finset.sum_empty,Nat.cast_zero] using hvar) (abs_nonneg _)
  exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp hzero)

end Retained

theorem abs_finiteWeightedCount_involution_le_single_filter {work aux : Type*}
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    [NormedAddCommGroup aux] [InnerProductSpace ℂ aux] [CompleteSpace aux] [FiniteDimensional ℂ aux]
    (inclusive : Bool) (weight reference : work →L[ℂ] work) (hweight : weight.IsPositive)
    (hweightUnit : IsUnit weight) (href : IsSelfAdjoint reference) (level : ℝ)
    (hpencil : IsUnit (pairedPhysicalPencil reference level weight))
    (column : aux →L[ℂ] work) (sign : aux →L[ℂ] aux) (hsign : IsSelfAdjoint sign) (hinvol : sign*sign=1) :
    let perturbation := pairedInertiaCoupling column sign
    let hperturbation := pairedInertiaCoupling_isSelfAdjoint column sign hsign
    let reduced := pairedInertiaReduced (pairedPhysicalPencil reference level weight) column
    |(finiteEigenCountAbove inclusive (pairedWeightedOperator weight (reference+perturbation))
        (pairedWeightedOperator_isSelfAdjoint weight _ hweight (href.add hperturbation)) level:ℝ) -
      finiteEigenCountAbove inclusive (pairedWeightedOperator weight reference)
        (pairedWeightedOperator_isSelfAdjoint weight _ hweight href) level| ≤
      2*(finiteOperatorTraceCLM (pairedRealFilter 2 reduced)).re := by
  let reduced := pairedInertiaReduced (pairedPhysicalPencil reference level weight) column
  let hreduced := pairedInertiaReduced_isSelfAdjoint _
    (pairedPhysicalPencil_isSelfAdjoint reference weight href hweight.isSelfAdjoint level) column
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  let retained := pairedSpectralCutoff (1/2) reduced hreduced
  have hretained : ‖retained‖ < 1 :=
    (pairedSpectralCutoff_norm_le hhalf.le reduced hreduced).trans_lt (by norm_num)
  have hnodrift := pairedInvolution_inertia_eq_of_norm_lt_one inclusive sign retained hsign hinvol
    (pairedSpectralCutoff_isSelfAdjoint _ reduced hreduced) hretained
  have hcount := abs_finiteWeightedCount_involution_cutoff_bound inclusive weight reference hweight hweightUnit
    href level hpencil column sign hsign hinvol hhalf.le
  have hreal := (Int.cast_le (R := ℝ)).mpr hcount
  have hrank := finrank_range_sub_pairedSpectralCutoff_le_filter_trace hhalf reduced hreduced
  rw [finrank_range_sub_pairedSpectralCutoff hhalf.le reduced hreduced,← finiteOperatorTraceCLM_apply,
    show ((1/2:ℝ)⁻¹) = 2 by norm_num] at hrank
  push_cast at hreal
  change _ ≤ _ + |(finiteNegativeInertia inclusive (sign-retained)
      (hsign.sub (pairedSpectralCutoff_isSelfAdjoint _ reduced hreduced)):ℝ) -
      finiteNegativeInertia inclusive sign hsign| at hreal
  rw [hnodrift,sub_self,abs_zero,add_zero] at hreal
  exact hreal.trans hrank

end HighDimPolya

end
end

/-! ## Paired Finite Count Bracketing -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

section Monotone
variable {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work]
  [CompleteSpace work] [FiniteDimensional ℂ work]

theorem finiteNegativeInertia_antitone (inclusive : Bool) (left right : work →L[ℂ] work)
    (hleft : IsSelfAdjoint left) (hright : IsSelfAdjoint right) (hle : left ≤ right) :
    finiteNegativeInertia inclusive right hright ≤ finiteNegativeInertia inclusive left hleft := by
  obtain ⟨trial,htrial,hrank⟩ := (finiteNegativeInertia_characterization inclusive right hright).2
  rw [← hrank]
  apply (finiteNegativeInertia_characterization inclusive left hleft).1 trial
  intro point hmem hne
  have hq := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_right point
  simp only [sub_apply,inner_sub_right] at hq
  have hmono : finiteQuadraticReal left point ≤ finiteQuadraticReal right point := sub_nonneg.mp hq
  have hb := htrial point hmem hne
  cases inclusive
  · exact hmono.trans_lt hb
  · exact hmono.trans hb

theorem pairedFinitePencilCount_mono_reference (inclusive : Bool) (left right : work →L[ℂ] work)
    (hleft : IsSelfAdjoint left) (hright : IsSelfAdjoint right) (hle : left ≤ right)
    (level : ℝ) (weight : work →L[ℂ] work) (hweight : IsSelfAdjoint weight) :
    pairedFinitePencilCount inclusive left hleft level weight hweight ≤
      pairedFinitePencilCount inclusive right hright level weight hweight := by
  unfold pairedFinitePencilCount
  apply finiteNegativeInertia_antitone
  unfold pairedPhysicalPencil
  exact sub_le_sub_left hle _

end Monotone

section Blocks
variable {label : Type*} [Fintype label] {spaces : label → Type*}
  [∀ idx, NormedAddCommGroup (spaces idx)] [∀ idx, InnerProductSpace ℂ (spaces idx)]
  [∀ idx, CompleteSpace (spaces idx)] [∀ idx, FiniteDimensional ℂ (spaces idx)]

local instance : FiniteDimensional ℂ (PiLp 2 spaces) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (∀ idx, spaces idx)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (∀ idx, spaces idx)).injective

theorem finiteNegativeInertia_finiteBlockDiagonal (inclusive : Bool)
    (operators : ∀ idx, spaces idx →L[ℂ] spaces idx) (hself : ∀ idx, IsSelfAdjoint (operators idx)) :
    finiteNegativeInertia inclusive (pairedFiniteBlockDiagonal operators)
        (pairedFiniteBlockDiagonal_isSelfAdjoint operators hself) =
      ∑ idx, finiteNegativeInertia inclusive (operators idx) (hself idx) := by
  let localBasis := fun idx => pairedSelfAdjointBasis (operators idx) (hself idx)
  let basis := Pi.orthonormalBasis localBasis
  let eigenvalue := fun entry : Σ idx : label, Fin (Module.finrank ℂ (spaces idx)) =>
    pairedFiniteEigenvalues (operators entry.1) (hself entry.1) entry.2
  have he (entry : Σ idx : label, Fin (Module.finrank ℂ (spaces idx))) :
      pairedFiniteBlockDiagonal operators (basis entry) = (eigenvalue entry:ℂ) • basis entry := by
    obtain ⟨idx,coord⟩ := entry
    have hvec : operators idx (localBasis idx coord) =
        (eigenvalue ⟨idx,coord⟩:ℂ) • localBasis idx coord :=
      (isSelfAdjoint_iff_isSymmetric.mp (hself idx)).apply_eigenvectorBasis rfl coord
    change pairedFiniteBlockDiagonal operators (Pi.orthonormalBasis localBasis ⟨idx,coord⟩) =
      (eigenvalue ⟨idx,coord⟩:ℂ) • Pi.orthonormalBasis localBasis ⟨idx,coord⟩
    rw [Pi.orthonormalBasis_apply]
    ext col
    change operators col ((PiLp.single 2 idx (localBasis idx coord) : PiLp 2 spaces) col) =
      (eigenvalue ⟨idx,coord⟩:ℂ) • ((PiLp.single 2 idx (localBasis idx coord) : PiLp 2 spaces) col)
    by_cases hcol : col = idx
    · subst col
      rw [PiLp.single_eq_same]
      exact hvec
    · rw [PiLp.single_eq_of_ne 2 hcol,map_zero,smul_zero]
  rw [finiteNegativeInertia_eq_of_diagonal_basis _ _ _ basis eigenvalue he]
  let convert : {entry // negativeInertiaAccept inclusive (eigenvalue entry)} ≃
      Σ idx : label, {coord // negativeInertiaAccept inclusive (eigenvalue ⟨idx,coord⟩)} :=
    { toFun := fun entry => ⟨entry.val.1,⟨entry.val.2,entry.property⟩⟩
      invFun := fun entry => ⟨⟨entry.1,entry.2.val⟩,entry.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr convert,Fintype.card_sigma]
  rfl

theorem pairedFinitePencilCount_finiteBlockDiagonal (inclusive : Bool)
    (reference weight : ∀ idx, spaces idx →L[ℂ] spaces idx)
    (href : ∀ idx, IsSelfAdjoint (reference idx)) (hweight : ∀ idx, IsSelfAdjoint (weight idx))
    (hunit : ∀ idx, IsUnit (weight idx)) (level : ℝ) :
    pairedFinitePencilCount inclusive (pairedFiniteBlockDiagonal reference)
      (pairedFiniteBlockDiagonal_isSelfAdjoint reference href) level (pairedFiniteBlockDiagonal weight)
      (pairedFiniteBlockDiagonal_isSelfAdjoint weight hweight) =
      ∑ idx, pairedFinitePencilCount inclusive (reference idx) (href idx) level (weight idx) (hweight idx) := by
  let pencil := fun idx => pairedPhysicalPencil (reference idx) level (weight idx)
  have hself (idx : label) : IsSelfAdjoint (pencil idx) :=
    pairedPhysicalPencil_isSelfAdjoint (reference idx) (weight idx) (href idx) (hweight idx) level
  unfold pairedFinitePencilCount
  rw [inertia_congr_operator inclusive _ (pairedFiniteBlockDiagonal_isSelfAdjoint pencil hself)
    (pairedPhysicalPencil_finiteBlockDiagonal reference weight level hunit)]
  exact finiteNegativeInertia_finiteBlockDiagonal inclusive pencil hself

theorem pairedFinitePencilCount_finiteBlockDiagonal_abs_change_le (inclusive : Bool)
    (left right weight : ∀ idx, spaces idx →L[ℂ] spaces idx)
    (hleft : ∀ idx, IsSelfAdjoint (left idx)) (hright : ∀ idx, IsSelfAdjoint (right idx))
    (hweight : ∀ idx, IsSelfAdjoint (weight idx)) (hunit : ∀ idx, IsUnit (weight idx)) (level : ℝ) :
    |(pairedFinitePencilCount inclusive (pairedFiniteBlockDiagonal left)
        (pairedFiniteBlockDiagonal_isSelfAdjoint left hleft) level (pairedFiniteBlockDiagonal weight)
        (pairedFiniteBlockDiagonal_isSelfAdjoint weight hweight):ℝ) -
      pairedFinitePencilCount inclusive (pairedFiniteBlockDiagonal right)
        (pairedFiniteBlockDiagonal_isSelfAdjoint right hright) level (pairedFiniteBlockDiagonal weight)
        (pairedFiniteBlockDiagonal_isSelfAdjoint weight hweight)| ≤
      ∑ idx, |(pairedFinitePencilCount inclusive (left idx) (hleft idx) level (weight idx) (hweight idx):ℝ) -
        pairedFinitePencilCount inclusive (right idx) (hright idx) level (weight idx) (hweight idx)| := by
  rw [pairedFinitePencilCount_finiteBlockDiagonal inclusive left weight hleft hweight hunit,
    pairedFinitePencilCount_finiteBlockDiagonal inclusive right weight hright hweight hunit]
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

variable [LinearOrder label] {adjacent : label → label → Prop}

theorem pairedFinitePencilCount_actualEdge_bracket (inclusive : Bool)
    (reference operator weight : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (href : IsSelfAdjoint reference) (hop : IsSelfAdjoint operator) (hw : IsSelfAdjoint weight)
    (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) (hloop : ∀ row, ¬ adjacent row row)
    (hzero : ∀ row col, ¬ adjacent row col → pairedFiniteBlockEntry operator row col = 0)
    (level cutoff : ℝ) :
    let retained := pairedActualEdgeCoupling operator hsymm cutoff true
    let diagonal := pairedActualEdgeDiagonalCost operator adjacent cutoff
    let hretained := pairedActualEdgeCoupling_isSelfAdjoint operator hsymm cutoff true
    let hdiag := (pairedActualEdgeCoupling_large_bracket operator hsymm cutoff).1.isSelfAdjoint
    let actual := pairedFinitePencilCount inclusive (reference+operator) (href.add hop) level weight hw
    pairedFinitePencilCount inclusive ((reference-diagonal)+retained) ((href.sub hdiag).add hretained)
        level weight hw ≤ actual ∧
      actual ≤ pairedFinitePencilCount inclusive ((reference+diagonal)+retained)
        ((href.add hdiag).add hretained) level weight hw := by
  intro retained diagonal hretained hdiag actual
  let discarded := pairedActualEdgeCoupling operator hsymm cutoff false
  have hsum : retained+discarded = operator :=
    pairedActualEdgeCoupling_add_complement operator hop hsymm hloop cutoff hzero
  have hbr : (-diagonal) ≤ discarded ∧ discarded ≤ diagonal :=
    (pairedActualEdgeCoupling_large_bracket operator hsymm cutoff).2
  have hlower : (reference-diagonal)+retained ≤ reference+operator := by
    calc
      _ = (reference+retained)+(-diagonal) := by abel
      _ ≤ (reference+retained)+discarded := add_le_add le_rfl hbr.1
      _ = _ := by rw [add_assoc,hsum]
  have hupper : reference+operator ≤ (reference+diagonal)+retained := by
    calc
      _ = (reference+retained)+discarded := by rw [add_assoc,hsum]
      _ ≤ (reference+retained)+diagonal := add_le_add le_rfl hbr.2
      _ = _ := by abel
  exact ⟨pairedFinitePencilCount_mono_reference (work := PiLp 2 spaces) inclusive
    ((reference-diagonal)+retained) (reference+operator) ((href.sub hdiag).add hretained)
    (href.add hop) hlower level weight hw,
    pairedFinitePencilCount_mono_reference (work := PiLp 2 spaces) inclusive
      (reference+operator) ((reference+diagonal)+retained) (href.add hop)
      ((href.add hdiag).add hretained) hupper level weight hw⟩

theorem pairedFinitePencilCount_actualEdge_abs_change_le (inclusive : Bool)
    (reference operator weight : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (href : IsSelfAdjoint reference) (hop : IsSelfAdjoint operator) (hw : IsSelfAdjoint weight)
    (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) (hloop : ∀ row, ¬ adjacent row row)
    (hzero : ∀ row col, ¬ adjacent row col → pairedFiniteBlockEntry operator row col = 0)
    (level cutoff : ℝ) :
    let retained := pairedActualEdgeCoupling operator hsymm cutoff true
    let diagonal := pairedActualEdgeDiagonalCost operator adjacent cutoff
    let hretained := pairedActualEdgeCoupling_isSelfAdjoint operator hsymm cutoff true
    let hdiag := (pairedActualEdgeCoupling_large_bracket operator hsymm cutoff).1.isSelfAdjoint
    let base : ℝ := pairedFinitePencilCount inclusive reference href level weight hw
    let actual : ℝ := pairedFinitePencilCount inclusive (reference+operator) (href.add hop) level weight hw
    let lowerBase : ℝ := pairedFinitePencilCount inclusive (reference-diagonal) (href.sub hdiag) level weight hw
    let upperBase : ℝ := pairedFinitePencilCount inclusive (reference+diagonal) (href.add hdiag) level weight hw
    let lower : ℝ := pairedFinitePencilCount inclusive ((reference-diagonal)+retained)
      ((href.sub hdiag).add hretained) level weight hw
    let upper : ℝ := pairedFinitePencilCount inclusive ((reference+diagonal)+retained)
      ((href.add hdiag).add hretained) level weight hw
    |actual-base| ≤ |lower-lowerBase| + |lowerBase-base| + |upper-upperBase| + |upperBase-base| := by
  intro retained diagonal hretained hdiag base actual lowerBase upperBase lower upper
  have hcount := pairedFinitePencilCount_actualEdge_bracket inclusive reference operator weight href hop hw
    hsymm hloop hzero level cutoff
  have hlower : lower ≤ actual := (Nat.cast_le (α := ℝ)).2 hcount.1
  have hupper : actual ≤ upper := (Nat.cast_le (α := ℝ)).2 hcount.2
  apply abs_le.2
  constructor
  · linarith only [hlower,neg_abs_le (lower-lowerBase),neg_abs_le (lowerBase-base),
      abs_nonneg (upper-upperBase),abs_nonneg (upperBase-base)]
  · linarith only [hupper,le_abs_self (upper-upperBase),le_abs_self (upperBase-base),
      abs_nonneg (lower-lowerBase),abs_nonneg (lowerBase-base)]

end Blocks

end HighDimPolya

end
end
