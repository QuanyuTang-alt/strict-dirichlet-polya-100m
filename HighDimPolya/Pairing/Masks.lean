/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Sections
import Mathlib.Tactic

/-! # Masked finite comparisons and Gram counts -/

/-! ## Compact Gram Block Count -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Module.End
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i,NormedAddCommGroup (H i)]
  [∀ i,InnerProductSpace ℂ (H i)] [∀ i,CompleteSpace (H i)]
  (B : ∀ i,H i →L[ℂ] H i)
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def blockDiagonalEigenspaceEquiv (μ : ℂ) :
    eigenspace (pairedFiniteBlockDiagonal B).toLinearMap μ ≃ₗ[ℂ]
      (∀ i,eigenspace (B i).toLinearMap μ) where
  toFun x i := ⟨x.val i,by
    have h := mem_eigenspace_iff.mp x.property
    exact mem_eigenspace_iff.mpr (congrArg (fun v : PiLp 2 H => v i) h)⟩
  invFun x := ⟨WithLp.toLp 2 (fun i => (x i).val), by
    apply mem_eigenspace_iff.mpr
    apply PiLp.ext
    intro i
    exact mem_eigenspace_iff.mp (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gramBlockEigenspaceEquiv (T : PiLp 2 H →L[ℂ] G)
    (he : (adjoint T).comp T = pairedFiniteBlockDiagonal B) (μ : ℂ) (hμ : μ≠0) :
    eigenspace (T.comp (adjoint T)).toLinearMap μ ≃ₗ[ℂ]
      (∀ i,eigenspace (B i).toLinearMap μ) := by
  have e := adjointProductEigenspaceEquiv T μ hμ
  rw [he] at e
  exact e.symm.trans (blockDiagonalEigenspaceEquiv B μ)

def gramBlockIndexEquiv (T : PiLp 2 H →L[ℂ] G)
    (he : (adjoint T).comp T = pairedFiniteBlockDiagonal B)
    (hc : ∀ i,IsCompactOperator (B i)) (hb : ∀ i,IsSelfAdjoint (B i))
    {s : ℝ} (hs : 0<s) (μ : ℂ) (hμ : s ≤ μ.re) :
    compactEigenspaceIndex (T.comp (adjoint T)) μ ≃ (Σ i,compactEigenspaceIndex (B i) μ) := by
  have hn : μ≠0 := by rintro rfl; exact hs.not_ge hμ
  let e := gramBlockEigenspaceEquiv B T he μ hn
  letI : ∀ i,Fintype (compactEigenspaceIndex (B i) μ) := fun i =>
    @Fintype.ofFinite _ (compactEigenspaceIndex_finite_above (B i) (hc i) (hb i) hs hμ)
  letI : ∀ i,FiniteDimensional ℂ (eigenspace (B i).toLinearMap μ) := fun i =>
    (compactEigenspaceHilbertBasis (B i) μ).toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  letI := e.symm.finiteDimensional
  letI := (compactEigenspaceHilbertBasis (T.comp (adjoint T)) μ).orthonormal.linearIndependent.finite
  letI := Fintype.ofFinite (compactEigenspaceIndex (T.comp (adjoint T)) μ)
  apply Fintype.equivOfCardEq
  rw [← Module.finrank_eq_card_basis (compactEigenspaceHilbertBasis
    (T.comp (adjoint T)) μ).toOrthonormalBasis.toBasis, e.finrank_eq,Module.finrank_pi_fintype,Fintype.card_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    Module.finrank_eq_card_basis (compactEigenspaceHilbertBasis (B i) μ).toOrthonormalBasis.toBasis

/-- Exact inclusive count after passing to the Gram operator on the other
side. Multiplicity and equality at the prescribed positive level are retained. -/
theorem compactInclusiveCount_gram_blocks (T : PiLp 2 H →L[ℂ] G)
    (he : (adjoint T).comp T = pairedFiniteBlockDiagonal B)
    (hc : ∀ i,IsCompactOperator (B i)) (hb : ∀ i,IsSelfAdjoint (B i))
    {s : ℝ} (hs : 0<s) :
    compactInclusiveCount (T.comp (adjoint T)) s = ∑ i,compactInclusiveCount (B i) s := by
  let J := fun i => {j : CompactEigenIndex (B i) | s ≤ j.1.re}
  let : ∀ i,Finite (J i) := fun i => (compactEigenbasis_threshold_finite (B i) (hc i) (hb i) hs).to_subtype
  let A := T.comp (adjoint T)
  let e := gramBlockIndexEquiv B T he hc hb hs
  have h : {j : CompactEigenIndex A | s ≤ j.1.re} ≃ (Σ i,J i) :=
    { toFun := fun j =>
        let x := e j.val.1 j.property j.val.2
        ⟨x.1,⟨⟨j.val.1,x.2⟩,j.property⟩⟩
      invFun := fun j => ⟨⟨j.2.val.1,(e j.2.val.1 j.2.property).symm ⟨j.1,j.2.val.2⟩⟩,j.2.property⟩
      left_inv := by
        rintro ⟨⟨μ,k⟩,hμ⟩
        dsimp only
        rw [Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨i,⟨⟨μ,k⟩,hμ⟩⟩
        exact congrArg (fun x : Σ i,compactEigenspaceIndex (B i) μ =>
          (⟨x.1,⟨⟨μ,x.2⟩,hμ⟩⟩ : Σ i,J i)) ((e μ hμ).apply_symm_apply ⟨i,k⟩) }
  exact (Nat.card_congr h).trans Nat.card_sigma

end HighDimPolya

end
end

/-! ## Weighted Gram Count -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

theorem compactInclusiveCount_weighted_gram {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i,NormedAddCommGroup (H i)] [∀ i,InnerProductSpace ℂ (H i)] [∀ i,CompleteSpace (H i)]
    {G F : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (R : PiLp 2 H →L[ℂ] G) (U : G →L[ℂ] G) (hu : U.IsPositive)
    (A : ∀ i,H i →L[ℂ] F) (hc : ∀ i, IsCompactOperator (A i))
    (he : ∀ v w, ⟪R v,U (R w)⟫_ℂ = ∑ i,⟪A i (v i),A i (w i)⟫_ℂ)
    {level : ℝ} (hl : 0<level) :
    compactInclusiveCount (pairedWeightedOperator U (R.comp (adjoint R))) level =
      ∑ i, compactInclusiveCount ((adjoint (A i)).comp (A i)) level := by
  let W := CFC.sqrt U
  have hw : adjoint W=W := isSelfAdjoint_iff'.mp
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg U)).isSelfAdjoint
  have hsq : W.comp W=U := CFC.sqrt_mul_sqrt_self U (nonneg_iff_isPositive.mpr hu)
  let T := W.comp R
  have hleft : pairedWeightedOperator U (R.comp (adjoint R)) = T.comp (adjoint T) := by
    unfold T
    rw [adjoint_comp,hw]
    rfl
  let B := fun i => (adjoint (A i)).comp (A i)
  have hright : (adjoint T).comp T = pairedFiniteBlockDiagonal B := by
    apply ContinuousLinearMap.ext
    intro w
    apply ext_inner_left ℂ
    intro v
    rw [comp_apply,adjoint_inner_right]
    change ⟪W (R v),W (R w)⟫_ℂ=_
    rw [← adjoint_inner_right,hw,← comp_apply,hsq,he,PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => (adjoint_inner_right (A i) (v i) (A i (w i))).symm
  rw [hleft]
  exact compactInclusiveCount_gram_blocks B T hright (fun i => (hc i).clm_comp (adjoint (A i)))
    (fun i => (isPositive_adjoint_comp_self (A i)).isSelfAdjoint) hl

end HighDimPolya

end
end

/-! ## Physical Quantum Symbol -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 300000

variable {d K : ℕ} (E t R : ℝ) (hscale : 2≤R^2*profileRatio t) (e : Fin K → Fin d)
  (he : Function.Injective e) (r : Ambient d) {threshold : ℝ} (ht : 0<threshold)
  (γ : ℝ) (hγ : |γ| * (1+4/threshold)≤1/2)

def trialQuantumSymbol : IntegrableQuantumSymbol d where
  val := liftedTrialSymbol E t R e r
  meas := measurable_liftedTrialSymbol E t R e r
  nonneg ξ := (liftedTrialSymbol_pos E t R e r ξ).le
  integrable := integrable_liftedTrialSymbol E t R hscale e he r

def physicalQuantumValue (ξ : Ambient d) :=
  realCorrectedProfile threshold ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩ γ
    (liftedTrialSymbol E t R e r ξ)

include ht hγ in
theorem physicalQuantumValue_bounds (ξ : Ambient d) :
    0<physicalQuantumValue E t R e r (threshold := threshold) γ ξ ∧
    physicalQuantumValue E t R e r (threshold := threshold) γ ξ ≤ 3*liftedTrialSymbol E t R e r ξ/2 := by
  let B : {x : ℝ // 0<x} := ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩
  have ha : |γ|/(1+B.val)≤1/2 := by
    refine le_trans (div_le_self (abs_nonneg _) (by linarith [B.property] : 1≤1+B.val)) ?_
    exact (le_mul_of_one_le_right (abs_nonneg γ) (le_add_of_nonneg_right (by positivity))).trans hγ
  have h := realCorrectedProfile_positive_comparable ht (liftedTrialSymbol_pos E t R e r ξ) B γ ha
  exact ⟨h.2.2,h.2.1⟩

def physicalQuantumSymbol : IntegrableQuantumSymbol d where
  val := physicalQuantumValue E t R e r (threshold := threshold) γ
  meas := by
    have hq := measurable_liftedTrialSymbol E t R e r
    have hB : Measurable (gradientLiftWeight R e) := (continuous_gradientLiftWeight R e).measurable
    unfold physicalQuantumValue realCorrectedProfile realRationalCorrection
    fun_prop
  nonneg ξ := (physicalQuantumValue_bounds E t R e r ht γ hγ ξ).1.le
  integrable := by
    have hm : Measurable (physicalQuantumValue E t R e r (threshold := threshold) γ) := by
      have hq := measurable_liftedTrialSymbol E t R e r
      have hB : Measurable (gradientLiftWeight R e) := (continuous_gradientLiftWeight R e).measurable
      unfold physicalQuantumValue realCorrectedProfile realRationalCorrection
      fun_prop
    apply (((integrable_liftedTrialSymbol E t R hscale e he r).const_mul 3).div_const 2).mono' hm.aestronglyMeasurable
    filter_upwards with ξ
    have h := physicalQuantumValue_bounds E t R e r ht γ hγ ξ
    rw [Real.norm_of_nonneg h.1.le]
    exact h.2

variable (hR : R≠0) {M : ℕ} (hM : 2≤M) (width : Fin d → ℝ) (hw : ∀ i,0≤width i)
  (hr : r∈allowedFrequencyShifts width)
  (hmem : MemLp (fun ξ => Real.sqrt (sourceShiftMajorant E t R e M width ξ)) 2 (angularFrequencyMeasure d))
  {ι : Type} [Fintype ι] [DecidableEq ι] (S : FlatPartitionSystem d ι)
  (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
  {label : Type} [Fintype label] (row : label ≃ ι)
  (s : label → Set (Ambient d)) (hs : ∀ i,MeasurableSet (s i))
  (hout : ∀ i ξ,ξ∉s i → S.output ξ (row i)=0)
local notation "Q" => (physicalQuantumSymbol E t R hscale e he r ht γ hγ)
local notation "root" => (fun ξ => Real.sqrt (sourceShiftMajorant E t R e M width ξ))
local notation "V" => (fun i => zeroExtendL2 (μ := angularFrequencyMeasure d) (hs i))

include hout hr in
theorem physicalWeightedGram_count (side : Bool) {level : ℝ} (hl : 0<level) :
    let T := supportedRowFactor (ι := ι) (n := K+1) Ω V (fun i => S.gramRow R hR e root hmem side (row i))
    let U := physicalParamFullBlockWeight s E t R ht e hM width hw γ r
    let A := S.partitionQuantumFactor Ω R hR e Q side
    compactInclusiveCount (pairedWeightedOperator U (T.comp (adjoint T))) level =
      ∑ i,compactInclusiveCount ((adjoint (A i)).comp (A i)) level := by
  intro T U A
  have hU : U.IsPositive := by
    unfold U physicalParamFullBlockWeight
    rw [dite_eq_left hγ]
    exact (physicalShiftFullBlockWeight_positive_injective s E t R ht γ hγ e hM width hw r).1
  refine compactInclusiveCount_weighted_gram T U hU A
    (S.partitionQuantumFactor_compact Ω R hR e Q side) ?_ hl
  intro v w
  let u := fun ξ => (Q).val ξ / sourceShiftMajorant E t R e M width ξ
  have hu (ξ : Ambient d) : u ξ * (root ξ)^2 = (Q).val ξ := by
    have hpos := (liftedTrialSymbol_pos E t R e r ξ).trans_le
      (liftedTrialSymbol_le_sourceShiftMajorant E t R e hM width hw ξ r hr)
    exact (congrArg (u ξ * ·) (Real.sq_sqrt hpos.le)).trans (div_mul_cancel₀ _ hpos.ne')
  let a := fun i => physicalShiftFullSymbol (s i) E t R ht γ hγ e hM width hw r hr
  have ha (i : label) : (a i : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict (s i)]
      fun ξ => (u ξ:ℂ) := physicalShiftFullSymbol_coeFn (s i) E t R ht γ hγ e hM width hw r hr
  have heq : U = pairedFiniteBlockDiagonal (fun i => boundedMultiplier _ (a i)) := by
    unfold U physicalParamFullBlockWeight
    rw [dite_eq_left hγ]
    have eqclip (x : Ambient d) (hx : x∈allowedFrequencyShifts width) (heq : x=r) :
        pairedFiniteBlockDiagonal (fun i => physicalShiftFullWeight (s i) E t R ht γ hγ e hM width hw x hx) =
        pairedFiniteBlockDiagonal (fun i => boundedMultiplier _ (a i)) := by
      subst x
      rfl
    exact eqclip _ (nearestAllowedShift_mem width hw (-r)) (nearestAllowedShift_neg_eq_of_allowed width r hr)
  rw [heq]
  exact S.supportedGram_transport Ω R hR e Q side row s hs root hmem hout u hu a ha v w

end HighDimPolya

end
end

/-! ## Quantum Partition Balance -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

namespace IntegrableQuantumSymbol
variable {d : ℕ} (q : IntegrableQuantumSymbol d)

def freeIndicator (b : Ambient d → ℝ) (level : ℝ) (ξ : Ambient d) : ℝ :=
  if level ≤ q.val ξ * b ξ ^ 2 then 1 else 0

theorem freeIndicator_integrable (b : Ambient d → ℝ) (hm : Measurable b) (hb : ∀ ξ, |b ξ|≤1)
    {level : ℝ} (hl : 0<level) : Integrable (q.freeIndicator b level) (angularFrequencyMeasure d) := by
  have hm' : Measurable (q.freeIndicator b level) := measurable_const.ite
    (measurableSet_le measurable_const (q.meas.mul (hm.pow_const 2))) measurable_const
  apply (q.integrable.div_const level).mono' hm'.aestronglyMeasurable
  filter_upwards with ξ
  unfold freeIndicator
  split
  · rename_i h
    rw [norm_one,le_div_iff₀ hl,one_mul]
    exact h.trans (mul_le_of_le_one_right (q.nonneg ξ) (by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hb ξ)))
  · rw [norm_zero]
    exact div_nonneg (q.nonneg ξ) hl.le

def freeCount (Ω : Set (Ambient d)) (b : Ambient d → ℝ) (level : ℝ) : ℝ :=
  realVolume Ω * ∫ ξ,q.freeIndicator b level ξ ∂angularFrequencyMeasure d
end IntegrableQuantumSymbol

namespace FlatPartitionSystem
variable {d K : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : FlatPartitionSystem d ι)
  (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
  (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)
  (q : IntegrableQuantumSymbol d)

def sideCount (side : Bool) (i : ι) (level : ℝ) : ℝ :=
  let A := S.partitionQuantumFactor Ω R hR e q side i
  compactInclusiveCount ((adjoint A).comp A) level

def sideRelative (side : Bool) (i : ι) (level : ℝ) : ℝ :=
  S.sideCount Ω R hR e q side i level - q.freeCount Ω (S.sideWeight side i) level

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem sideFreeBalance {level : ℝ} (hl : 0<level) :
    (∑ i,q.freeCount Ω (S.sideWeight true i) level) =
      ∑ i,q.freeCount Ω (S.sideWeight false i) level := by
  have hi (side : Bool) (i : ι) := q.freeIndicator_integrable _ (S.sideWeight_measurable side i)
    (S.sideWeight_bound side i) hl
  unfold IntegrableQuantumSymbol.freeCount
  rw [← Finset.mul_sum,← Finset.mul_sum,← integral_finsetSum _ (fun i _ => hi true i),
    ← integral_finsetSum _ (fun i _ => hi false i)]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  have h := congrArg (Nat.cast : ℕ → ℝ) (S.inclusive_count ξ (q.val ξ) level)
  simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,IntegrableQuantumSymbol.freeIndicator,
    sideWeight,Bool.false_eq_true,ite_true,ite_false] using h

theorem sideRelative_balance {level : ℝ} (hl : 0<level) :
    (∑ i,S.sideRelative Ω R hR e q true i level) - (∑ i,S.sideRelative Ω R hR e q false i level) =
    (∑ i,S.sideCount Ω R hR e q true i level) - (∑ i,S.sideCount Ω R hR e q false i level) := by
  unfold sideRelative
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,S.sideFreeBalance Ω q hl]
  ring
end FlatPartitionSystem
end HighDimPolya

end
end

/-! ## Partition Block Adjoint -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem SignedPositionData.fourierProduct_adjoint {d : ℕ} (r : SignedPositionData d)
    (g f : Lp ℂ 2 (angularFrequencyMeasure d)) :
    adjoint (r.fourierProduct g f) = r.fourierProduct f g := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right, ← inner_conj_symm, r.fourierProduct_inner, r.fourierProduct_inner, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem SignedPositionData.unitRowProduct_adjoint {d N : ℕ} (r : SignedPositionData d)
    (A B : FourierUnitRowData d N) : adjoint (r.unitRowProduct A B) = r.unitRowProduct B A := by
  unfold unitRowProduct rowProduct
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => r.fourierProduct_adjoint _ _

theorem FlatPartitionSystem.signedBlock_adjoint {d K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FlatPartitionSystem d ι) (r : SignedPositionData d)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι) :
    adjoint (S.signedBlock r b hb R hR e i j) = S.signedBlock r b hb R hR e j i := by
  unfold signedBlock
  rw [map_sub,r.unitRowProduct_adjoint,r.unitRowProduct_adjoint]

end HighDimPolya

end
end

/-! ## Paired Masked Finite Comparison -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Filter
open scoped Classical ComplexOrder ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000

theorem integrable_pairedFinitePencilAbsDifference {X work : Type*} [MeasurableSpace X]
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    (law : Measure X) [IsFiniteMeasure law] (inclusive : Bool)
    (left right : work →L[ℂ] work) (hl : IsSelfAdjoint left) (hr : IsSelfAdjoint right) (level : ℝ)
    (weight : X → work →L[ℂ] work) (hm : StronglyMeasurable weight) (hw : ∀ point,IsSelfAdjoint (weight point)) :
    Integrable (fun point => pairedFinitePencilAbsDifference inclusive left right hl hr level
      (weight point) (hw point)) law :=
  ((integrable_pairedFinitePencilCount law inclusive left hl level hm hw).sub
    (integrable_pairedFinitePencilCount law inclusive right hr level hm hw)).abs

section Finite
variable {label : Type*} [Fintype label] [LinearOrder label] {spaces : label → Type*}
  [∀ row, NormedAddCommGroup (spaces row)] [∀ row, InnerProductSpace ℂ (spaces row)]
  [∀ row, CompleteSpace (spaces row)] [∀ row, FiniteDimensional ℂ (spaces row)]

local instance pairedMaskedFiniteDimensional : FiniteDimensional ℂ (PiLp 2 spaces) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (∀ row, spaces row)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (∀ row, spaces row)).injective

def pairedMaskMajorant (keep : label → label → Prop) (hsymm : (∀ ⦃i j⦄, keep i j → keep j i))
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hop : IsSelfAdjoint operator) :
    ∀ row, spaces row →L[ℂ] spaces row :=
  pairedExceptionalRowMajorant (pairedBlockMask (fun row col => ¬keep row col) operator)
    (pairedBlockMask_isSelfAdjoint (fun row col => ¬keep row col) (fun _ _ hn hp => hn (hsymm hp)) operator hop)

theorem pairedMaskMajorant_positive (keep : label → label → Prop) (hsymm : (∀ ⦃i j⦄, keep i j → keep j i))
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hop : IsSelfAdjoint operator) (row : label) :
    (pairedMaskMajorant keep hsymm operator hop row).IsPositive :=
  pairedExceptionalRowMajorant_positive _ _ row

def pairedSignedRowChange (majorant : ∀ row, spaces row →L[ℂ] spaces row) (upper : Bool)
    (row : label) : spaces row →L[ℂ] spaces row :=
  if upper then majorant row else -(majorant row)

omit [Fintype label] [LinearOrder label] [∀ (row : label), FiniteDimensional ℂ (spaces row)] in
theorem pairedSignedRowChange_selfAdjoint (majorant : ∀ row, spaces row →L[ℂ] spaces row)
    (hmajorant : ∀ row, IsSelfAdjoint (majorant row)) (upper : Bool) (row : label) :
    IsSelfAdjoint (pairedSignedRowChange majorant upper row) := by
  cases upper
  · exact (hmajorant row).neg
  · exact hmajorant row

variable (keep : label → label → Prop) (hsymm : (∀ ⦃i j⦄, keep i j → keep j i))
  (reference : ∀ row,spaces row →L[ℂ] spaces row) (href : ∀ row,IsSelfAdjoint (reference row))
  (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hop : IsSelfAdjoint operator)

local notation "majorant" => (pairedMaskMajorant keep hsymm operator hop)
local notation "retained" => (pairedBlockMask keep operator)
local notation "hgood" => (pairedBlockMask_isSelfAdjoint keep hsymm operator hop)
local notation "shifted" => (fun upper row => reference row+pairedSignedRowChange majorant upper row)
local notation "hshifted" => (fun upper row => IsSelfAdjoint.add (href row)
  (pairedSignedRowChange_selfAdjoint majorant (fun i => ContinuousLinearMap.IsPositive.isSelfAdjoint (pairedMaskMajorant_positive keep hsymm operator hop i)) upper row))

def pairedMaskedGoodLoss (inclusive upper : Bool) (level : ℝ) (weight : ∀ row,spaces row →L[ℂ] spaces row)
    (hw : ∀ row,IsSelfAdjoint (weight row)) : ℝ :=
  let base := pairedFiniteBlockDiagonal (shifted upper)
  let hbase := pairedFiniteBlockDiagonal_isSelfAdjoint _ (hshifted upper)
  pairedFinitePencilAbsDifference inclusive (base+retained) base (hbase.add hgood) hbase level
    (pairedFiniteBlockDiagonal weight) (pairedFiniteBlockDiagonal_isSelfAdjoint weight hw)

def pairedMaskedRowLoss (inclusive upper : Bool) (level : ℝ) (row : label)
    (weight : spaces row →L[ℂ] spaces row) (hw : IsSelfAdjoint weight) : ℝ :=
  pairedFinitePencilAbsDifference inclusive (shifted upper row) (reference row) (hshifted upper row)
    (href row) level weight hw

theorem pairedMaskedFiniteLoss_pointwise_le (inclusive : Bool) (level : ℝ)
    (weight : ∀ row,spaces row →L[ℂ] spaces row) (hw : ∀ row,IsSelfAdjoint (weight row))
    (hunit : ∀ row,IsUnit (weight row)) :
    let base := pairedFiniteBlockDiagonal reference
    let hbase := pairedFiniteBlockDiagonal_isSelfAdjoint reference href
    let weightGlobal := pairedFiniteBlockDiagonal weight
    let hglobal := pairedFiniteBlockDiagonal_isSelfAdjoint weight hw
    pairedFinitePencilAbsDifference inclusive (base+operator) base (hbase.add hop) hbase level weightGlobal hglobal ≤
      pairedMaskedGoodLoss keep hsymm reference href operator hop inclusive false level weight hw +
      pairedMaskedGoodLoss keep hsymm reference href operator hop inclusive true level weight hw +
      (∑ row, pairedMaskedRowLoss keep hsymm reference href operator hop inclusive false level row (weight row) (hw row)) +
      (∑ row, pairedMaskedRowLoss keep hsymm reference href operator hop inclusive true level row (weight row) (hw row)) := by
  intro base hbase weightGlobal hglobal
  let removed := pairedBlockMask (fun row col => ¬keep row col) operator
  have hremoved := pairedBlockMask_isSelfAdjoint (fun row col => ¬keep row col)
    (fun _ _ hn hp => hn (hsymm hp)) operator hop
  have hsplit : retained+removed=operator := pairedBlockMask_complement_add keep operator
  let T := pairedFiniteBlockDiagonal majorant
  have hbracket : (-T)≤removed ∧ removed≤T := pairedExceptionalRowMajorant_bracket removed hremoved
  let shiftedBlock := fun upper => pairedFiniteBlockDiagonal (shifted upper)
  let hshiftedBlock := fun upper => pairedFiniteBlockDiagonal_isSelfAdjoint _ (hshifted upper)
  have hminus : shiftedBlock false=base-T := by
    change pairedFiniteBlockDiagonal (reference + -majorant)=base-T
    rw [map_add,map_neg,sub_eq_add_neg]
  have hplus : shiftedBlock true=base+T := map_add _ _ _
  have hlo : shiftedBlock false+retained≤base+operator := by
    rw [hminus]
    calc
      _ = (base+retained)+(-T) := by abel
      _ ≤ (base+retained)+removed := add_le_add le_rfl hbracket.1
      _ = _ := by rw [add_assoc,hsplit]
  have hhi : base+operator≤ shiftedBlock true+retained := by
    rw [hplus]
    calc
      _ = (base+retained)+removed := by rw [add_assoc,hsplit]
      _ ≤ (base+retained)+T := add_le_add le_rfl hbracket.2
      _ = _ := by abel
  let Nb : ℝ := pairedFinitePencilCount inclusive base hbase level weightGlobal hglobal
  let Na : ℝ := pairedFinitePencilCount inclusive (base+operator) (hbase.add hop) level weightGlobal hglobal
  let Ns := fun upper => (pairedFinitePencilCount inclusive (shiftedBlock upper) (hshiftedBlock upper)
    level weightGlobal hglobal:ℝ)
  let Ng := fun upper => (pairedFinitePencilCount inclusive (shiftedBlock upper+retained)
    ((hshiftedBlock upper).add hgood) level weightGlobal hglobal:ℝ)
  let rowSum := fun upper => ∑ row, pairedMaskedRowLoss keep hsymm reference href operator hop
    inclusive upper level row (weight row) (hw row)
  have hLowerCount : Ng false≤Na := (Nat.cast_le (α := ℝ)).2
    (pairedFinitePencilCount_mono_reference inclusive _ _ ((hshiftedBlock false).add hgood)
      (hbase.add hop) hlo level weightGlobal hglobal)
  have hUpperCount : Na≤Ng true := (Nat.cast_le (α := ℝ)).2
    (pairedFinitePencilCount_mono_reference inclusive _ _ (hbase.add hop)
      ((hshiftedBlock true).add hgood) hhi level weightGlobal hglobal)
  have hdiag (upper : Bool) : |Ns upper-Nb|≤rowSum upper :=
    pairedFinitePencilCount_finiteBlockDiagonal_abs_change_le inclusive (shifted upper) reference weight
      (hshifted upper) href hw hunit level
  change |Na-Nb|≤|Ng false-Ns false|+|Ng true-Ns true|+rowSum false+rowSum true
  have hzero (upper : Bool) : 0≤rowSum upper := (abs_nonneg _).trans (hdiag upper)
  apply abs_le.2
  constructor
  · linarith only [hLowerCount,neg_abs_le (Ng false-Ns false),neg_abs_le (Ns false-Nb),
      hdiag false,abs_nonneg (Ng true-Ns true),hzero true]
  · linarith only [hUpperCount,le_abs_self (Ng true-Ns true),le_abs_self (Ns true-Nb),
      hdiag true,abs_nonneg (Ng false-Ns false),hzero false]

theorem integral_pairedMaskedFiniteLoss_le {X : Type*} [MeasurableSpace X] (law : Measure X) [IsFiniteMeasure law]
    (inclusive : Bool) (level : ℝ)
    (weight : X → ∀ row,spaces row →L[ℂ] spaces row)
    (hmem : ∀ row,StronglyMeasurable (fun point => weight point row))
    (hw : ∀ point row,IsSelfAdjoint (weight point row))
    (hunit : ∀ᵐ point ∂law,∀ row,IsUnit (weight point row))
    (goodBound : ℝ) (charge : label→ℝ) (hcharge : ∀ row,0≤charge row)
    (hgoodBound : ∀ upper, (∫ point, pairedMaskedGoodLoss keep hsymm reference href operator hop
      inclusive upper level (weight point) (hw point) ∂law)≤goodBound)
    (hrowBound : ∀ upper row, (∫ point, pairedMaskedRowLoss keep hsymm reference href operator hop
      inclusive upper level row (weight point row) (hw point row) ∂law)≤
      charge row*(extendedTraceNorm (majorant row)).toReal) :
    let base := pairedFiniteBlockDiagonal reference
    let hbase := pairedFiniteBlockDiagonal_isSelfAdjoint reference href
    let loss := fun point => pairedFinitePencilAbsDifference inclusive (base+operator) base
      (hbase.add hop) hbase level (pairedFiniteBlockDiagonal (weight point))
      (pairedFiniteBlockDiagonal_isSelfAdjoint _ (hw point))
    Integrable loss law ∧ (∫ point,loss point ∂law)≤2*goodBound+
      2*(∑ row,∑ col, if keep row col then 0 else
        charge row*(extendedTraceNorm (pairedFiniteBlockEntry operator row col)).toReal) := by
  intro base hbase loss
  let global := fun point => pairedFiniteBlockDiagonal (weight point)
  let hglobal := fun point => pairedFiniteBlockDiagonal_isSelfAdjoint _ (hw point)
  have hm : StronglyMeasurable global := pairedFiniteBlockDiagonal_stronglyMeasurable hmem
  have hi : Integrable loss law :=
    integrable_pairedFinitePencilAbsDifference law inclusive _ _ (hbase.add hop) hbase level global hm hglobal
  let goodLoss := fun upper point => pairedMaskedGoodLoss keep hsymm reference href operator hop
    inclusive upper level (weight point) (hw point)
  let rowLoss := fun upper row point => pairedMaskedRowLoss keep hsymm reference href operator hop
    inclusive upper level row (weight point row) (hw point row)
  let rowSum := fun upper point => ∑ row, rowLoss upper row point
  have hgi (upper : Bool) : Integrable (goodLoss upper) law :=
    integrable_pairedFinitePencilAbsDifference law inclusive _ _ ((pairedFiniteBlockDiagonal_isSelfAdjoint
      (shifted upper) (hshifted upper)).add hgood) (pairedFiniteBlockDiagonal_isSelfAdjoint _ (hshifted upper))
      level global hm hglobal
  have hri (upper : Bool) (row : label) : Integrable (rowLoss upper row) law :=
    integrable_pairedFinitePencilAbsDifference law inclusive _ _ (hshifted upper row) (href row)
      level (fun point => weight point row) (hmem row) (fun point => hw point row)
  have hsum (upper : Bool) : Integrable (rowSum upper) law :=
    integrable_finsetSum _ fun row _ => hri upper row
  have hrow (upper : Bool) : (∫ point,rowSum upper point ∂law)≤
      ∑ row, charge row*(extendedTraceNorm (majorant row)).toReal := by
    unfold rowSum
    rw [integral_finsetSum _ (fun row _ => hri upper row)]
    exact Finset.sum_le_sum fun row _ => hrowBound upper row
  have hle : ∀ᵐ point ∂law, loss point≤goodLoss false point+goodLoss true point+rowSum false point+rowSum true point := by
    filter_upwards [hunit] with point hp
    exact pairedMaskedFiniteLoss_pointwise_le keep hsymm reference href operator hop inclusive level
      (weight point) (hw point) hp
  have hsumInt := integral_mono_ae hi ((((hgi false).add (hgi true)).add (hsum false)).add (hsum true)) hle
  rw [integral_add' (((hgi false).add (hgi true)).add (hsum false)) (hsum true),
    integral_add' ((hgi false).add (hgi true)) (hsum false),integral_add' (hgi false) (hgi true)] at hsumInt
  have hcost := pairedBlockMask_exceptionalBudget keep operator
    (pairedBlockMask_isSelfAdjoint (fun row col => ¬keep row col) (fun _ _ hn hp => hn (hsymm hp)) operator hop) charge hcharge
  refine ⟨hi,?_⟩
  refine hsumInt.trans ?_
  rw [two_mul,two_mul,← add_assoc]
  exact add_le_add (add_le_add (add_le_add (hgoodBound false) (hgoodBound true))
    ((hrow false).trans hcost)) ((hrow true).trans hcost)

end Finite
end HighDimPolya

end
end
