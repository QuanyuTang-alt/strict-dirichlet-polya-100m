/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Finite
import Mathlib.Tactic

/-! # Edge budgets and exceptional terms -/

/-! ## Paired Edge Integral -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace MeasureTheory Filter
open scoped Classical InnerProductSpace ComplexOrder ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000

section Difference
variable {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work]
  [CompleteSpace work] [FiniteDimensional ℂ work]

def pairedFinitePencilAbsDifference (inclusive : Bool) (left right : work →L[ℂ] work)
    (hleft : IsSelfAdjoint left) (hright : IsSelfAdjoint right) (level : ℝ)
    (weight : work →L[ℂ] work) (hw : IsSelfAdjoint weight) : ℝ :=
  |(pairedFinitePencilCount inclusive left hleft level weight hw:ℝ) -
    pairedFinitePencilCount inclusive right hright level weight hw|

private theorem pairedFinitePencilAbsDifference_congr (inclusive : Bool)
    {left right left' right' : work →L[ℂ] work}
    (hleft : IsSelfAdjoint left) (hright : IsSelfAdjoint right)
    (hleft' : IsSelfAdjoint left') (hright' : IsSelfAdjoint right') (level : ℝ)
    (weight : work →L[ℂ] work) (hw : IsSelfAdjoint weight) (hl : left=left') (hr : right=right') :
    pairedFinitePencilAbsDifference inclusive left right hleft hright level weight hw =
      pairedFinitePencilAbsDifference inclusive left' right' hleft' hright' level weight hw := by
  subst left'
  subst right'
  rfl

end Difference

section Integral
variable {label : Type*} [Fintype label] [LinearOrder label] {spaces : label → Type*}
  [∀ idx, NormedAddCommGroup (spaces idx)] [∀ idx, InnerProductSpace ℂ (spaces idx)]
  [∀ idx, CompleteSpace (spaces idx)] [∀ idx, FiniteDimensional ℂ (spaces idx)]
  {adjacent : label → label → Prop}

local instance {family : label → Type*} [∀ idx, NormedAddCommGroup (family idx)]
    [∀ idx, InnerProductSpace ℂ (family idx)] [∀ idx, FiniteDimensional ℂ (family idx)] :
    FiniteDimensional ℂ (PiLp 2 family) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).injective

def pairedActualEdgeSignedGram (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (adjacent : label → label → Prop) (cutoff : ℝ) (upper : Bool) (row : label) :
    spaces row →L[ℂ] spaces row :=
  let column := pairedActualEdgeRow operator adjacent cutoff false row
  if upper then column.comp (adjoint column) else -(column.comp (adjoint column))

theorem pairedActualEdgeSignedGram_true_positive (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (adjacent : label → label → Prop) (cutoff : ℝ) (row : label) :
    (pairedActualEdgeSignedGram operator adjacent cutoff true row).IsPositive := by
  simpa only [pairedActualEdgeSignedGram,ite_eq_left rfl,ite_true] using
    isPositive_self_comp_adjoint (pairedActualEdgeRow operator adjacent cutoff false row)

theorem pairedActualEdgeSignedGram_isSelfAdjoint (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (adjacent : label → label → Prop) (cutoff : ℝ) (upper : Bool) (row : label) :
    IsSelfAdjoint (pairedActualEdgeSignedGram operator adjacent cutoff upper row) := by
  have hg := (isPositive_self_comp_adjoint (pairedActualEdgeRow operator adjacent cutoff false row)).isSelfAdjoint
  cases upper
  · exact hg.neg
  · exact hg

theorem integral_pairedActualEdgeLoss_le_four_terms {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (inclusive : Bool)
    (weight : X → ∀ idx,spaces idx →L[ℂ] spaces idx)
    (hmeas : ∀ idx,StronglyMeasurable (fun point => weight point idx))
    (hweight : ∀ point idx,IsSelfAdjoint (weight point idx))
    (hunit : ∀ᵐ point ∂μ,∀ idx,IsUnit (weight point idx))
    (reference : ∀ idx,spaces idx →L[ℂ] spaces idx) (href : ∀ idx,IsSelfAdjoint (reference idx))
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hop : IsSelfAdjoint operator)
    (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) (hloop : ∀ row, ¬ adjacent row row)
    (hzero : ∀ row col, ¬ adjacent row col → pairedFiniteBlockEntry operator row col = 0)
    (level cutoff : ℝ) :
    let retained := pairedActualEdgeCoupling operator hsymm cutoff true
    let hretained := pairedActualEdgeCoupling_isSelfAdjoint operator hsymm cutoff true
    let shifted := fun upper idx => reference idx + pairedActualEdgeSignedGram operator adjacent cutoff upper idx
    let hshifted := fun upper idx => (href idx).add
      (pairedActualEdgeSignedGram_isSelfAdjoint operator adjacent cutoff upper idx)
    let shiftDiag := fun upper => pairedFiniteBlockDiagonal (shifted upper)
    let hshiftDiag := fun upper => pairedFiniteBlockDiagonal_isSelfAdjoint (shifted upper) (hshifted upper)
    let base := pairedFiniteBlockDiagonal reference
    let hbase := pairedFiniteBlockDiagonal_isSelfAdjoint reference href
    let global := fun point => pairedFiniteBlockDiagonal (weight point)
    let hglobal := fun point => pairedFiniteBlockDiagonal_isSelfAdjoint (weight point) (hweight point)
    let retainedLoss := fun upper point =>
      pairedFinitePencilAbsDifference inclusive (shiftDiag upper+retained) (shiftDiag upper)
        ((hshiftDiag upper).add hretained) (hshiftDiag upper) level (global point) (hglobal point)
    let diagonalLoss := fun upper idx point =>
      pairedFinitePencilAbsDifference inclusive (shifted upper idx) (reference idx)
        (hshifted upper idx) (href idx) level (weight point idx) (hweight point idx)
    let loss := fun point => pairedFinitePencilAbsDifference inclusive (base+operator) base
      (hbase.add hop) hbase level (global point) (hglobal point)
    (∀ upper,Integrable (retainedLoss upper) μ) → (∀ upper idx,Integrable (diagonalLoss upper idx) μ) →
      Integrable loss μ ∧ (∫ point,loss point ∂μ) ≤
        (∫ point,retainedLoss false point ∂μ) + (∑ idx,∫ point,diagonalLoss false idx point ∂μ) +
        (∫ point,retainedLoss true point ∂μ) + (∑ idx,∫ point,diagonalLoss true idx point ∂μ) := by
  intro retained hretained shifted hshifted shiftDiag hshiftDiag base hbase global hglobal
    retainedLoss diagonalLoss loss hintRet hintDiag
  let diagonal := pairedActualEdgeDiagonalCost operator adjacent cutoff
  let hdiag := (pairedActualEdgeCoupling_large_bracket operator hsymm cutoff).1.isSelfAdjoint
  have hsign (upper : Bool) :
      shiftDiag upper = if upper then base+diagonal else base-diagonal := by
    cases upper
    · change pairedFiniteBlockDiagonal (reference + -(fun row =>
        (pairedActualEdgeRow operator adjacent cutoff false row).comp
          (adjoint (pairedActualEdgeRow operator adjacent cutoff false row)))) = base-diagonal
      rw [map_add,map_neg,sub_eq_add_neg]
      rfl
    · change pairedFiniteBlockDiagonal (reference + fun row =>
        (pairedActualEdgeRow operator adjacent cutoff false row).comp
          (adjoint (pairedActualEdgeRow operator adjacent cutoff false row))) = base+diagonal
      rw [map_add]
      rfl
  have hlo : shiftDiag false = base-diagonal := hsign false
  have hhi : shiftDiag true = base+diagonal := hsign true
  have hm : StronglyMeasurable global := pairedFiniteBlockDiagonal_stronglyMeasurable hmeas
  have hint : Integrable loss μ :=
    ((integrable_pairedFinitePencilCount μ inclusive (base+operator) (hbase.add hop) level hm hglobal).sub
      (integrable_pairedFinitePencilCount μ inclusive base hbase level hm hglobal)).abs
  let total := fun point => retainedLoss false point+(∑ idx,diagonalLoss false idx point)+
    retainedLoss true point+(∑ idx,diagonalLoss true idx point)
  have hpt : loss ≤ᵐ[μ] total := by
    filter_upwards [hunit] with point hp
    have hd (upper : Bool) :
        pairedFinitePencilAbsDifference inclusive (shiftDiag upper) base
          (hshiftDiag upper) hbase level (global point) (hglobal point) ≤
            ∑ idx,diagonalLoss upper idx point :=
      pairedFinitePencilCount_finiteBlockDiagonal_abs_change_le inclusive (shifted upper) reference (weight point)
        (hshifted upper) href (hweight point) hp level
    have hb := pairedFinitePencilCount_actualEdge_abs_change_le (spaces := spaces) inclusive base operator
      (global point) hbase hop (hglobal point) hsymm hloop hzero level cutoff
    change loss point ≤
      pairedFinitePencilAbsDifference inclusive ((base-diagonal)+retained) (base-diagonal)
        ((hbase.sub hdiag).add hretained) (hbase.sub hdiag) level (global point) (hglobal point) +
      pairedFinitePencilAbsDifference inclusive (base-diagonal) base
        (hbase.sub hdiag) hbase level (global point) (hglobal point) +
      pairedFinitePencilAbsDifference inclusive ((base+diagonal)+retained) (base+diagonal)
        ((hbase.add hdiag).add hretained) (hbase.add hdiag) level (global point) (hglobal point) +
      pairedFinitePencilAbsDifference inclusive (base+diagonal) base
        (hbase.add hdiag) hbase level (global point) (hglobal point) at hb
    rw [pairedFinitePencilAbsDifference_congr inclusive _ _ ((hshiftDiag false).add hretained)
      (hshiftDiag false) level _ _ (congrArg (·+retained) hlo.symm) hlo.symm,
      pairedFinitePencilAbsDifference_congr inclusive _ _ (hshiftDiag false) hbase level _ _ hlo.symm rfl,
      pairedFinitePencilAbsDifference_congr inclusive _ _ ((hshiftDiag true).add hretained)
        (hshiftDiag true) level _ _ (congrArg (·+retained) hhi.symm) hhi.symm,
      pairedFinitePencilAbsDifference_congr inclusive _ _ (hshiftDiag true) hbase level _ _ hhi.symm rfl] at hb
    exact hb.trans (add_le_add (add_le_add (add_le_add le_rfl (hd false)) le_rfl) (hd true))
  have hi (upper : Bool) : Integrable (fun point => ∑ idx,diagonalLoss upper idx point) μ :=
    integrable_finsetSum _ (fun idx _ => hintDiag upper idx)
  have ht : Integrable total μ := (((hintRet false).add (hi false)).add (hintRet true)).add (hi true)
  refine ⟨hint,(integral_mono_ae hint ht hpt).trans_eq ?_⟩
  change (∫ point,((retainedLoss false + (fun point => ∑ idx,diagonalLoss false idx point)) +
    retainedLoss true + (fun point => ∑ idx,diagonalLoss true idx point)) point ∂μ) = _
  rw [integral_add' (((hintRet false).add (hi false)).add (hintRet true)) (hi true),
    integral_add' ((hintRet false).add (hi false)) (hintRet true),integral_add' (hintRet false) (hi false),
    integral_finsetSum _ (fun idx _ => hintDiag false idx),integral_finsetSum _ (fun idx _ => hintDiag true idx)]

end Integral

end HighDimPolya

end
end

/-! ## Paired Edge Budgets -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000

theorem extendedTraceNorm_comp_adjoint_toReal_le_energy {aux work ι : Type*}
    [NormedAddCommGroup aux] [InnerProductSpace ℂ aux] [CompleteSpace aux]
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    (column : aux →L[ℂ] work) (basis : HilbertBasis ι ℂ aux) :
    (extendedTraceNorm (column.comp (adjoint column))).toReal ≤ (hilbertSchmidtEnergy column basis).toReal := by
  let targetBasis := (stdOrthonormalBasis ℂ work).toHilbertBasis
  have hf : hilbertSchmidtEnergy (adjoint column) targetBasis < ⊤ := by
    rw [hilbertSchmidtEnergy,tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  have hb := extendedTraceNorm_adjoint_sandwich_contraction (adjoint column) targetBasis
    (1 : aux →L[ℂ] aux) (1 : work →L[ℂ] work) hf (norm_id_le : ‖(1 : work →L[ℂ] work)‖ ≤ 1)
  have he : extendedTraceNorm (column.comp (adjoint column)) ≤
      ENNReal.ofReal (hilbertSchmidtEnergy column basis).toReal := by
    have hc := hb.trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left ENNReal.toReal_nonneg (norm_id_le : ‖(1 : aux →L[ℂ] aux)‖ ≤ 1)))
    simpa only [adjoint_adjoint,ContinuousLinearMap.one_def,id_comp,comp_id,
      hilbertSchmidtEnergy_adjoint column basis targetBasis] using hc
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal ENNReal.toReal_nonneg)

variable {label : Type*} [Fintype label] [LinearOrder label] {spaces : label → Type*}
  [∀ idx, NormedAddCommGroup (spaces idx)] [∀ idx, InnerProductSpace ℂ (spaces idx)]
  [∀ idx, CompleteSpace (spaces idx)] [∀ idx, FiniteDimensional ℂ (spaces idx)]

def pairedActualEdgeTraceBudget (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (adjacent : label → label → Prop) : ℝ :=
  ∑ row, ∑ col : PairedEdgeNeighbor adjacent row,(extendedTraceNorm (pairedFiniteBlockEntry operator row col.val)).toReal

def pairedActualEdgeSquareBudget (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (adjacent : label → label → Prop) : ℝ :=
  ∑ row, ∑ col : PairedEdgeNeighbor adjacent row,(hilbertSchmidtEnergy (pairedFiniteBlockEntry operator row col.val)
    (stdOrthonormalBasis ℂ (spaces col.val)).toHilbertBasis).toReal

theorem pairedActualEdgeSignedGram_row_traceNorm_le (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hop : IsSelfAdjoint operator) (adjacent : label → label → Prop)
    (cutoff : ℝ) (upper : Bool) (row : label) :
    (extendedTraceNorm (pairedActualEdgeSignedGram operator adjacent cutoff upper row)).toReal ≤
      ∑ col : PairedEdgeNeighbor adjacent row,(extendedTraceNorm (pairedFiniteBlockEntry operator row col.val)).toReal := by
  let column := pairedActualEdgeRow operator adjacent cutoff false row
  let basis := (stdOrthonormalBasis ℂ (PairedActualEdgeRows operator adjacent row)).toHilbertBasis
  have he : extendedTraceNorm (pairedActualEdgeSignedGram operator adjacent cutoff upper row) =
      extendedTraceNorm (column.comp (adjoint column)) := by
    cases upper
    · exact extendedTraceNorm_neg _
    · rfl
  rw [he]
  exact (extendedTraceNorm_comp_adjoint_toReal_le_energy column basis).trans
    (pairedActualEdgeRow_energy_le_traceNorm operator hop adjacent cutoff false row basis)

theorem pairedActualEdgeSignedGram_sum_traceNorm_le (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hop : IsSelfAdjoint operator) (adjacent : label → label → Prop)
    {cutoff : ℝ} (hcut : 0 < cutoff) (upper : Bool) :
    (∑ idx,(extendedTraceNorm (pairedActualEdgeSignedGram operator adjacent cutoff upper idx)).toReal) ≤
      pairedActualEdgeSquareBudget operator adjacent / cutoff := by
  unfold pairedActualEdgeSquareBudget
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro idx _
  let column := pairedActualEdgeRow operator adjacent cutoff false idx
  let basis := (stdOrthonormalBasis ℂ (PairedActualEdgeRows operator adjacent idx)).toHilbertBasis
  have he : extendedTraceNorm (pairedActualEdgeSignedGram operator adjacent cutoff upper idx) =
      extendedTraceNorm (column.comp (adjoint column)) := by
    cases upper
    · exact extendedTraceNorm_neg _
    · rfl
  rw [he,Finset.sum_div]
  exact (extendedTraceNorm_comp_adjoint_toReal_le_energy column basis).trans
    (pairedActualEdgeRow_large_energy_le operator hop adjacent hcut idx basis)

theorem pairedActualEdge_retained_average_cost_le (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hop : IsSelfAdjoint operator) {adjacent : label → label → Prop} (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    {ε cutoff level C : ℝ} (hε : 0 ≤ ε) (hcut : 0 < cutoff) (hl : 0 < level) (hC : 0 ≤ C) :
    let maps := pairedActualEdgeRow operator adjacent ε true
    let sign := pairedActualEdgeSign operator hsymm
    let energy := fun idx => (hilbertSchmidtEnergy (maps idx)
      (stdOrthonormalBasis ℂ (PairedActualEdgeRows operator adjacent idx)).toHilbertBasis).toReal
    2*(∑ idx,(cutoff⁻¹*energy idx/level)*C) +
      (1+cutoff^2)^2*(∑ row,∑ col,
        (‖maps row‖^2*energy col*‖pairedFiniteBlockEntry sign row col‖^2/level^2)*C) ≤
      ((2*cutoff⁻¹/level + (1+cutoff^2)^2*(Fintype.card label:ℝ)^2*ε/level^2) *
        pairedActualEdgeTraceBudget operator adjacent)*C := by
  intro maps sign energy
  let size := (Fintype.card label:ℝ)
  let budget := pairedActualEdgeTraceBudget operator adjacent
  have henergy : (∑ idx,energy idx) ≤ budget :=
    Finset.sum_le_sum fun idx _ => pairedActualEdgeRow_energy_le_traceNorm operator hop adjacent ε true idx _
  have hmap (row : label) : ‖maps row‖^2 ≤ size * ε := by
    refine (pairedActualEdgeRow_small_norm_sq operator adjacent hε row).trans ?_
    apply mul_le_mul_of_nonneg_right _ hε
    change (Fintype.card (PairedEdgeNeighbor adjacent row):ℝ) ≤ (Fintype.card label:ℝ)
    exact_mod_cast Fintype.card_le_of_injective (Subtype.val : PairedEdgeNeighbor adjacent row → label)
      Subtype.val_injective
  have hsign (row col : label) : ‖pairedFiniteBlockEntry sign row col‖^2 ≤ 1 := by
    have hh : ‖pairedFiniteBlockEntry sign row col‖ ≤ 1 :=
      pairedEdgeIncidenceSwap_entry_norm_le (edge := fun _ _ => PairedActualEdgeSpace operator)
        hsymm (fun _ _ => LinearIsometryEquiv.refl ℂ (PairedActualEdgeSpace operator)) (fun _ _ _ => rfl) row col
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (one_pow 2)
  have hp (idx : label) : 0 ≤ energy idx := ENNReal.toReal_nonneg
  let singleCoeff := cutoff⁻¹ / level*C
  let pairCoeff := size * ε / level^2*C
  have hsingle : (∑ idx,(cutoff⁻¹*energy idx/level)*C) ≤ singleCoeff*budget := by
    calc
      _ = singleCoeff*(∑ idx,energy idx) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro idx _
        dsimp only [singleCoeff]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy (by dsimp [singleCoeff]; positivity)
  have hpair : (∑ row,∑ col,
        (‖maps row‖^2*energy col*‖pairedFiniteBlockEntry sign row col‖^2/level^2)*C) ≤ size*(pairCoeff*budget) := by
    calc
      _ ≤ ∑ _row : label,∑ col : label,pairCoeff*energy col := by
        apply Finset.sum_le_sum
        intro row _
        apply Finset.sum_le_sum
        intro col _
        have hmul : ‖maps row‖^2*energy col*‖pairedFiniteBlockEntry sign row col‖^2 ≤
            size*ε*energy col*1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hmap row) (hp col)) (hsign row col)
            (sq_nonneg _) (by dsimp [size]; have := hp col; positivity)
        calc
          _ ≤ (size*ε*energy col*1/level^2)*C :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul (sq_nonneg _)) hC
          _ = pairCoeff*energy col := by dsimp only [pairCoeff]; ring
      _ = size*(pairCoeff*(∑ idx,energy idx)) := by simp [size,nsmul_eq_mul,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left henergy (by dsimp [pairCoeff,size]; positivity)) (by dsimp [size]; positivity)
  calc
    _ ≤ 2*(singleCoeff*budget)+(1+cutoff^2)^2*(size*(pairCoeff*budget)) :=
      add_le_add (mul_le_mul_of_nonneg_left hsingle (by norm_num)) (mul_le_mul_of_nonneg_left hpair (sq_nonneg _))
    _ = _ := by dsimp only [singleCoeff,pairCoeff,size,budget]; ring

end HighDimPolya

end
end

/-! ## Paired Section Good Budgets -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

variable {label : Type*} [Fintype label] {spaces indices : label → Type*}
  [∀ row, NormedAddCommGroup (spaces row)] [∀ row, InnerProductSpace ℂ (spaces row)]
  [∀ row, CompleteSpace (spaces row)]

def pairedCompactEdgeTraceBudget (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (adjacent : label → label → Prop) : ℝ :=
  ∑ row, ∑ col : PairedEdgeNeighbor adjacent row,
    (extendedTraceNorm (pairedFiniteBlockEntry operator row col.val)).toReal

def pairedCompactEdgeSquareBudget (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (adjacent : label → label → Prop) : ℝ :=
  ∑ row, ∑ col : PairedEdgeNeighbor adjacent row,
    (hilbertSchmidtEnergy (pairedFiniteBlockEntry operator row col.val) (basis col.val)).toReal

omit [∀ (row : label), CompleteSpace (spaces row)] in
theorem pairedCompactEdgeTraceBudget_nonneg (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (adjacent : label → label → Prop) : 0 ≤ pairedCompactEdgeTraceBudget operator adjacent :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

omit [∀ (row : label), CompleteSpace (spaces row)] in
theorem pairedCompactEdgeSquareBudget_nonneg (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (adjacent : label → label → Prop) :
    0 ≤ pairedCompactEdgeSquareBudget basis operator adjacent :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem pairedBlockSection_preserves_zero_entry (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (row col : label)
    (hzero : pairedFiniteBlockEntry operator row col = 0) :
    pairedFiniteBlockEntry (isometricCompression (pairedBlockSectionInclusion basis cuts) operator)
      row col = 0 := by
  rw [pairedBlockSection_compress_entry, hzero, zero_comp, comp_zero]

theorem pairedBlockSection_goodBudgets_le [LinearOrder label]
    (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (adjacent : label → label → Prop)
    (htrace : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry operator row col)<⊤) :
    let sectionOp := isometricCompression (pairedBlockSectionInclusion basis cuts) operator
    pairedActualEdgeTraceBudget sectionOp adjacent ≤ pairedCompactEdgeTraceBudget operator adjacent ∧
    pairedActualEdgeSquareBudget sectionOp adjacent ≤ pairedCompactEdgeSquareBudget basis operator adjacent := by
  intro sectionOp
  constructor
  · unfold pairedActualEdgeTraceBudget pairedCompactEdgeTraceBudget
    exact Finset.sum_le_sum fun row _ => Finset.sum_le_sum fun col _ =>
      ENNReal.toReal_mono (htrace row col.val).ne (pairedBlockSection_entry_traceNorm_le basis cuts operator row col.val)
  · unfold pairedActualEdgeSquareBudget pairedCompactEdgeSquareBudget
    refine Finset.sum_le_sum fun row _ => Finset.sum_le_sum fun col _ => ?_
    have henergy := (hilbertSchmidtEnergy_le_of_extendedTraceNorm_finite
      (pairedFiniteBlockEntry operator row col.val) (basis col.val) (htrace row col.val)).trans_lt
      ENNReal.ofReal_lt_top
    exact ENNReal.toReal_mono henergy.ne (pairedBlockSection_entry_energy_le basis cuts operator row col.val)

theorem pairedBlockDiagonal_isSelfAdjoint (operators : ∀ row, spaces row →L[ℂ] spaces row)
    (hself : ∀ row, IsSelfAdjoint (operators row)) : IsSelfAdjoint (pairedFiniteBlockDiagonal operators) := by
  apply isSelfAdjoint_iff_isSymmetric.mpr
  intro first second
  change ⟪pairedFiniteBlockDiagonal operators first,second⟫_ℂ =
    ⟪first,pairedFiniteBlockDiagonal operators second⟫_ℂ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro row _
  exact (isSelfAdjoint_iff_isSymmetric.mp (hself row)) (first row) (second row)

omit [∀ (row : label), CompleteSpace (spaces row)] in
theorem pairedBlockDiagonal_entries_trace_lt_top (operators : ∀ row, spaces row →L[ℂ] spaces row)
    (htrace : ∀ row, extendedTraceNorm (operators row)<⊤) (row col : label) :
    extendedTraceNorm (pairedFiniteBlockEntry (pairedFiniteBlockDiagonal operators) row col)<⊤ := by
  by_cases he : row=col
  · subst col
    have hentry : pairedFiniteBlockEntry (pairedFiniteBlockDiagonal operators) row row = operators row := by
      apply ContinuousLinearMap.ext
      intro point
      change operators row ((PiLp.single 2 row point : PiLp 2 spaces) row) = _
      rw [PiLp.single_eq_same]
    rw [hentry]
    exact htrace row
  · have hentry : pairedFiniteBlockEntry (pairedFiniteBlockDiagonal operators) row col = 0 := by
      apply ContinuousLinearMap.ext
      intro point
      change operators row ((PiLp.single 2 col point : PiLp 2 spaces) row) = 0
      rw [PiLp.single_eq_of_ne 2 he, map_zero]
    simp [hentry, extendedTraceNorm_zero]

omit [∀ (row : label), CompleteSpace (spaces row)] in
theorem pairedBlockEntry_add (left right : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (row col : label) :
    pairedFiniteBlockEntry (left+right) row col =
      pairedFiniteBlockEntry left row col + pairedFiniteBlockEntry right row col := by
  unfold pairedFiniteBlockEntry
  rw [add_comp, comp_add]

theorem pairedBlockSection_compress_add (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) (left right : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) :
    isometricCompression (pairedBlockSectionInclusion basis cuts) (left+right) =
      isometricCompression (pairedBlockSectionInclusion basis cuts) left +
        isometricCompression (pairedBlockSectionInclusion basis cuts) right := by
  unfold isometricCompression
  rw [add_comp, comp_add]

end HighDimPolya

end
end

/-! ## Paired Hermitian Count Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace MeasureTheory Filter
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000

variable {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work]
  [CompleteSpace work] [FiniteDimensional ℂ work]

def pairedHermitianColumn (changeOp : work →L[ℂ] work) (hchange : IsSelfAdjoint changeOp) :
    work →L[ℂ] work :=
  pairedOrthogonalDiagonal (pairedSelfAdjointBasis changeOp hchange)
    (fun idx => Real.sqrt |pairedFiniteEigenvalues changeOp hchange idx|)

def pairedHermitianSign (changeOp : work →L[ℂ] work) (hchange : IsSelfAdjoint changeOp) :
    work →L[ℂ] work :=
  pairedOrthogonalDiagonal (pairedSelfAdjointBasis changeOp hchange)
    (fun idx => if pairedFiniteEigenvalues changeOp hchange idx < 0 then -1 else 1)

theorem pairedHermitianFactors_data (changeOp : work →L[ℂ] work) (hchange : IsSelfAdjoint changeOp) :
    let column := pairedHermitianColumn changeOp hchange
    let sign := pairedHermitianSign changeOp hchange
    IsSelfAdjoint sign ∧ sign*sign=1 ∧ pairedInertiaCoupling column sign=changeOp := by
  intro column sign
  let basis := pairedSelfAdjointBasis changeOp hchange
  let eigenvalue := pairedFiniteEigenvalues changeOp hchange
  let mag := fun idx => Real.sqrt |eigenvalue idx|
  let sgn := fun idx => if eigenvalue idx < 0 then (-1:ℝ) else 1
  have hc : IsSelfAdjoint column := pairedOrthogonalDiagonal_selfAdjoint basis mag
  refine ⟨pairedOrthogonalDiagonal_selfAdjoint basis sgn,?_,?_⟩
  · change pairedOrthogonalDiagonal basis sgn * pairedOrthogonalDiagonal basis sgn = 1
    rw [pairedOrthogonalDiagonal_mul]
    apply hilbertBasis_ext_operator basis.toHilbertBasis
    intro idx
    simp only [OrthonormalBasis.coe_toHilbertBasis,pairedOrthogonalDiagonal_apply_basis,sgn]
    split <;> norm_num
  · change column * (sign * adjoint column) = changeOp
    rw [isSelfAdjoint_iff'.mp hc]
    change pairedOrthogonalDiagonal basis mag *
      (pairedOrthogonalDiagonal basis sgn * pairedOrthogonalDiagonal basis mag) = changeOp
    rw [pairedOrthogonalDiagonal_mul basis sgn mag,pairedOrthogonalDiagonal_mul]
    apply hilbertBasis_ext_operator basis.toHilbertBasis
    intro idx
    simp only [OrthonormalBasis.coe_toHilbertBasis,pairedOrthogonalDiagonal_apply_basis]
    have he : changeOp (basis idx) = (eigenvalue idx:ℂ) • basis idx :=
      (isSelfAdjoint_iff_isSymmetric.mp hchange).apply_eigenvectorBasis rfl idx
    rw [he]
    have hmul : mag idx * (sgn idx * mag idx) = eigenvalue idx := by
      rw [show mag idx * (sgn idx * mag idx) = sgn idx * (mag idx * mag idx) by ring]
      dsimp only [mag,sgn]
      rw [Real.mul_self_sqrt (abs_nonneg _)]
      by_cases hneg : eigenvalue idx < 0
      · rw [ite_eq_left hneg,abs_of_neg hneg]
        ring
      · simp [hneg,abs_of_nonneg (le_of_not_gt hneg)]
    rw [hmul]

theorem pairedHermitianColumn_energy_le_traceNorm {ι : Type*}
    (changeOp : work →L[ℂ] work) (hchange : IsSelfAdjoint changeOp) (basis : HilbertBasis ι ℂ work) :
    (hilbertSchmidtEnergy (pairedHermitianColumn changeOp hchange) basis).toReal ≤
      (extendedTraceNorm changeOp).toReal := by
  let diagonal := pairedSelfAdjointBasis changeOp hchange
  let eigenvalue := pairedFiniteEigenvalues changeOp hchange
  let column := pairedHermitianColumn changeOp hchange
  have henergy : (hilbertSchmidtEnergy column basis).toReal = ∑ idx, |eigenvalue idx| := by
    rw [hilbertSchmidtEnergy_basis_independent column basis diagonal.toHilbertBasis,
      hilbertSchmidtEnergy,tsum_fintype,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    apply Finset.sum_congr rfl
    intro idx _
    rw [ENNReal.toReal_ofReal (sq_nonneg _),OrthonormalBasis.coe_toHilbertBasis]
    change ‖pairedOrthogonalDiagonal diagonal (fun j => Real.sqrt |eigenvalue j|) (diagonal idx)‖^2 = _
    rw [pairedOrthogonalDiagonal_apply_basis,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),diagonal.orthonormal.norm_eq_one,mul_one,
      Real.sq_sqrt (abs_nonneg _)]
  have hentry (idx : Fin (Module.finrank ℂ work)) :
      ‖⟪diagonal idx,changeOp (diagonal idx)⟫_ℂ‖ = |eigenvalue idx| := by
    have he : changeOp (diagonal idx) = (eigenvalue idx:ℂ) • diagonal idx :=
      (isSelfAdjoint_iff_isSymmetric.mp hchange).apply_eigenvectorBasis rfl idx
    have hunit : ⟪diagonal idx,diagonal idx⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K,diagonal.orthonormal.norm_eq_one]
      simp
    rw [he,inner_smul_right,hunit,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hb := finite_orthonormal_trace_le changeOp diagonal.orthonormal diagonal.orthonormal
  simp only [hentry] at hb
  have hc := ENNReal.toReal_mono (pairedEdge_extendedTraceNorm_lt_top changeOp).ne hb
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hc
  exact henergy.trans_le hc

private theorem pairedFinitePencilCount_ref_congr (inclusive : Bool) {left right : work →L[ℂ] work}
    (hleft : IsSelfAdjoint left) (hright : IsSelfAdjoint right) (level : ℝ)
    (weight : work →L[ℂ] work) (hweight : IsSelfAdjoint weight) (he : left = right) :
    pairedFinitePencilCount inclusive left hleft level weight hweight =
      pairedFinitePencilCount inclusive right hright level weight hweight := by
  subst right
  rfl

theorem integral_abs_pairedFinitePencilCount_le_single_filter {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (inclusive : Bool) (weight : X → work →L[ℂ] work)
    (hweight : StronglyMeasurable weight) (hweightSelf : ∀ point, IsSelfAdjoint (weight point))
    (reference changeOp : work →L[ℂ] work) (href : IsSelfAdjoint reference) (hchange : IsSelfAdjoint changeOp)
    (level : ℝ) (hregular : ∀ᵐ point ∂μ, (weight point).IsPositive ∧ IsUnit (weight point) ∧
      IsUnit (pairedPhysicalPencil reference level (weight point))) :
    let column := pairedHermitianColumn changeOp hchange
    let single := fun point => (finiteOperatorTraceCLM
      (pairedRealFilter 2 (pairedPhysicalZ reference column level (weight point)))).re
    let loss := fun point =>
      |(pairedFinitePencilCount inclusive (reference+changeOp) (href.add hchange)
          level (weight point) (hweightSelf point):ℝ) -
        pairedFinitePencilCount inclusive reference href level (weight point) (hweightSelf point)|
    Integrable single μ → Integrable loss μ ∧ (∫ point, loss point ∂μ) ≤ 2 * ∫ point, single point ∂μ := by
  intro column single loss hsingle
  let sign := pairedHermitianSign changeOp hchange
  obtain ⟨hsign,hinv,hfactor⟩ := pairedHermitianFactors_data changeOp hchange
  let perturbation := pairedInertiaCoupling column sign
  let hperturbation := pairedInertiaCoupling_isSelfAdjoint column sign hsign
  have hint : Integrable loss μ :=
    ((integrable_pairedFinitePencilCount μ inclusive (reference+changeOp) (href.add hchange) level hweight hweightSelf).sub
      (integrable_pairedFinitePencilCount μ inclusive reference href level hweight hweightSelf)).abs
  have hpointwise : loss ≤ᵐ[μ] fun point => 2*single point := by
    filter_upwards [hregular] with point hp
    have hb := abs_finiteWeightedCount_involution_le_single_filter inclusive (weight point)
      reference hp.1 hp.2.1 href level hp.2.2 column sign hsign hinv
    have hshift := pairedFinitePencilCount_eq_weightedCount inclusive (reference+perturbation)
      (href.add hperturbation) level (weight point) hp.1 hp.2.1
    have hbase := pairedFinitePencilCount_eq_weightedCount inclusive reference href level (weight point) hp.1 hp.2.1
    dsimp only at hb
    rw [← hshift,← hbase] at hb
    have he : reference+perturbation = reference+changeOp :=
      congrArg (reference+·) hfactor
    rw [pairedFinitePencilCount_ref_congr inclusive (href.add hperturbation)
      (href.add hchange) level (weight point) hp.1.isSelfAdjoint he] at hb
    exact hb
  refine ⟨hint,(integral_mono_ae hint (hsingle.const_mul (2:ℝ)) hpointwise).trans_eq ?_⟩
  exact integral_const_mul _ _

end HighDimPolya

end
end

/-! ## Paired Exceptional Majorant -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexOrder ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

variable {label : Type*} [Fintype label] [LinearOrder label] {spaces : label → Type*}
  [∀ idx, NormedAddCommGroup (spaces idx)] [∀ idx, InnerProductSpace ℂ (spaces idx)]
  [∀ idx, CompleteSpace (spaces idx)] [∀ idx, FiniteDimensional ℂ (spaces idx)]

private theorem pairedEdgeWindowWeight_zero_keep {source target : Type*}
    [NormedAddCommGroup source] [InnerProductSpace ℂ source] [CompleteSpace source] [FiniteDimensional ℂ source]
    [NormedAddCommGroup target] [InnerProductSpace ℂ target] [CompleteSpace target]
    (operator : source →L[ℂ] target) (idx : PairedPositiveSingularIndex operator) :
    pairedEdgeWindowWeight operator 0 true idx = 0 := by
  simp [pairedEdgeWindowWeight,not_le_of_gt idx.property]

private theorem pairedActualEdgeCoupling_zero_keep (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    {adjacent : label → label → Prop} (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) :
    pairedActualEdgeCoupling operator hsymm 0 true = 0 := by
  have hc (row col : label) : pairedActualEdgeColumn operator 0 true row col = 0 := by
    unfold pairedActualEdgeColumn
    split <;> simp [pairedEdgeWindowLeft,pairedEdgeWindowRight,
      pairedEdgeWeightedColumns,pairedEdgeWindowWeight_zero_keep]
  have hr (row : label) : pairedActualEdgeRow operator adjacent 0 true row = 0 := by
    ext point
    simp [pairedActualEdgeRow,hc]
  have hmap : pairedFiniteBlockMap (pairedActualEdgeRow operator adjacent 0 true) = 0 := by
    apply ContinuousLinearMap.ext
    intro point
    ext row
    simp [hr]
  rw [pairedActualEdgeCoupling,pairedInertiaCoupling,hmap,zero_comp]

def pairedExceptionalDiagonalPart (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) :
    PiLp 2 spaces →L[ℂ] PiLp 2 spaces :=
  pairedFiniteBlockDiagonal (fun row => pairedFiniteBlockEntry operator row row)

def pairedExceptionalOffDiagonalPart (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) :
    PiLp 2 spaces →L[ℂ] PiLp 2 spaces :=
  operator-pairedExceptionalDiagonalPart operator

omit [LinearOrder label] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedExceptionalDiagonalEntry_isSelfAdjoint (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hop : IsSelfAdjoint operator) (row : label) :
    IsSelfAdjoint (pairedFiniteBlockEntry operator row row) := by
  apply isSelfAdjoint_iff'.mpr
  exact ((isSelfAdjoint_iff'.mp hop) ▸ pairedFiniteBlockEntry_adjoint operator row row).symm

omit [LinearOrder label] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedExceptionalOffDiagonalPart_isSelfAdjoint (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hop : IsSelfAdjoint operator) : IsSelfAdjoint (pairedExceptionalOffDiagonalPart operator) := by
  have hd : IsSelfAdjoint (pairedExceptionalDiagonalPart operator) :=
    pairedFiniteBlockDiagonal_isSelfAdjoint (fun row => pairedFiniteBlockEntry operator row row)
      (pairedExceptionalDiagonalEntry_isSelfAdjoint operator hop)
  apply isSelfAdjoint_iff'.mpr
  unfold pairedExceptionalOffDiagonalPart
  rw [map_sub,isSelfAdjoint_iff'.mp hop,isSelfAdjoint_iff'.mp hd]

omit [LinearOrder label] [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedExceptionalOffDiagonalPart_same (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (row : label) :
    pairedFiniteBlockEntry (pairedExceptionalOffDiagonalPart operator) row row = 0 := by
  apply ContinuousLinearMap.ext
  intro point
  let : DecidableEq label := fun left right => Classical.propDecidable (left = right)
  rw [pairedFiniteBlockEntry_apply]
  change (operator (PiLp.single 2 row point)) row -
    (pairedExceptionalDiagonalPart operator (PiLp.single 2 row point)) row = 0
  rw [pairedExceptionalDiagonalPart,pairedFiniteBlockDiagonal_apply,PiLp.single_eq_same,
    ← pairedFiniteBlockEntry_apply,sub_self]

omit [LinearOrder label] [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedExceptionalOffDiagonalPart_ne (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) {row col : label}
    (hne : row ≠ col) :
    pairedFiniteBlockEntry (pairedExceptionalOffDiagonalPart operator) row col =
      pairedFiniteBlockEntry operator row col := by
  apply ContinuousLinearMap.ext
  intro point
  let : DecidableEq label := fun left right => Classical.propDecidable (left = right)
  simp only [pairedFiniteBlockEntry_apply]
  change (operator (PiLp.single 2 col point)) row -
    (pairedExceptionalDiagonalPart operator (PiLp.single 2 col point)) row =
      (operator (PiLp.single 2 col point)) row
  rw [pairedExceptionalDiagonalPart,pairedFiniteBlockDiagonal_apply,PiLp.single_eq_of_ne 2 hne,map_zero,sub_zero]

def pairedExceptionalOwnGram (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hop : IsSelfAdjoint operator) (row : label) : spaces row →L[ℂ] spaces row :=
  let column := pairedHermitianColumn (pairedFiniteBlockEntry operator row row)
    (pairedExceptionalDiagonalEntry_isSelfAdjoint operator hop row)
  column.comp (adjoint column)

def pairedExceptionalRowMajorant (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hop : IsSelfAdjoint operator) (row : label) : spaces row →L[ℂ] spaces row :=
  pairedActualEdgeSignedGram (pairedExceptionalOffDiagonalPart operator) (fun left right => left ≠ right) 0 true row +
    pairedExceptionalOwnGram operator hop row

theorem pairedExceptionalRowMajorant_positive (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hop : IsSelfAdjoint operator) (row : label) : (pairedExceptionalRowMajorant operator hop row).IsPositive := by
  let ownColumn := pairedHermitianColumn (pairedFiniteBlockEntry operator row row)
    (pairedExceptionalDiagonalEntry_isSelfAdjoint operator hop row)
  have ho : (pairedExceptionalOwnGram operator hop row).IsPositive := isPositive_self_comp_adjoint ownColumn
  unfold pairedExceptionalRowMajorant
  exact (pairedActualEdgeSignedGram_true_positive (pairedExceptionalOffDiagonalPart operator)
    (fun left right => left ≠ right) 0 row).add ho

omit [LinearOrder label] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
private theorem pairedFiniteBlockDiagonal_mono_order (left right : ∀ row,spaces row →L[ℂ] spaces row)
    (hle : ∀ row,left row ≤ right row) :
    pairedFiniteBlockDiagonal left ≤ pairedFiniteBlockDiagonal right := by
  rw [ContinuousLinearMap.le_def,← map_sub]
  exact pairedFiniteBlockDiagonal_isPositive _ (fun row => ContinuousLinearMap.le_def.mp (hle row))

theorem pairedExceptionalRowMajorant_bracket (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hop : IsSelfAdjoint operator) :
    let majorant := pairedFiniteBlockDiagonal (pairedExceptionalRowMajorant operator hop);
    (-majorant) ≤ operator ∧ operator ≤ majorant := by
  intro majorant
  let adjacent : label → label → Prop := fun row col => row ≠ col
  let off := pairedExceptionalOffDiagonalPart operator
  have hoff := pairedExceptionalOffDiagonalPart_isSelfAdjoint operator hop
  have hswap : (∀ ⦃i j⦄, adjacent i j → adjacent j i) := fun _ _ hne => hne.symm
  let offMajorant := pairedActualEdgeDiagonalCost off adjacent 0
  let ownMajorant := pairedFiniteBlockDiagonal (pairedExceptionalOwnGram operator hop)
  have hsplit : off+pairedExceptionalDiagonalPart operator = operator := sub_add_cancel _ _
  have hmajorant : majorant=offMajorant+ownMajorant := by
    change pairedFiniteBlockDiagonal ((fun row => pairedActualEdgeSignedGram off adjacent 0 true row) +
      pairedExceptionalOwnGram operator hop) = _
    rw [map_add]
    rfl
  have hoffWindow : pairedActualEdgeCoupling off hswap 0 false = off := by
    have hh := pairedActualEdgeCoupling_add_complement off hoff hswap (fun _ => not_not_intro rfl) 0 (by
      intro row col hno
      have he : row=col := not_not.mp hno
      subst col
      exact pairedExceptionalOffDiagonalPart_same operator row)
    rw [pairedActualEdgeCoupling_zero_keep off hswap,zero_add] at hh
    exact hh
  have hb := (pairedActualEdgeCoupling_large_bracket off hswap 0).2
  rw [hoffWindow] at hb
  have hrow (row : label) :
      (-pairedExceptionalOwnGram operator hop row) ≤ pairedFiniteBlockEntry operator row row ∧
        pairedFiniteBlockEntry operator row row ≤ pairedExceptionalOwnGram operator hop row := by
    let entry := pairedFiniteBlockEntry operator row row
    let hentry := pairedExceptionalDiagonalEntry_isSelfAdjoint operator hop row
    obtain ⟨hsign,hinv,hfactor⟩ := pairedHermitianFactors_data entry hentry
    have hh := pairedInertiaCoupling_bracket (pairedHermitianColumn entry hentry)
      (pairedHermitianSign entry hentry) hsign hinv
    rw [hfactor] at hh
    exact hh
  have hownLower : (-ownMajorant) ≤ pairedExceptionalDiagonalPart operator := by
    change -(pairedFiniteBlockDiagonal (pairedExceptionalOwnGram operator hop)) ≤ _
    rw [← map_neg]
    exact pairedFiniteBlockDiagonal_mono_order _ _ (fun row => (hrow row).1)
  have hownUpper : pairedExceptionalDiagonalPart operator ≤ ownMajorant :=
    pairedFiniteBlockDiagonal_mono_order _ _ (fun row => (hrow row).2)
  constructor
  · calc
      _ = (-offMajorant)+(-ownMajorant) := by rw [hmajorant,neg_add]
      _ ≤ off+pairedExceptionalDiagonalPart operator := add_le_add hb.1 hownLower
      _ = _ := hsplit
  · calc
      _ = off+pairedExceptionalDiagonalPart operator := hsplit.symm
      _ ≤ offMajorant+ownMajorant := add_le_add hb.2 hownUpper
      _ = _ := hmajorant.symm

theorem pairedExceptionalRowMajorant_traceNorm_le
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hop : IsSelfAdjoint operator) (row : label) :
    (extendedTraceNorm (pairedExceptionalRowMajorant operator hop row)).toReal ≤
      ∑ col,(extendedTraceNorm (pairedFiniteBlockEntry operator row col)).toReal := by
  let adjacent : label → label → Prop := fun left right => left ≠ right
  let off := pairedExceptionalOffDiagonalPart operator
  let left := pairedActualEdgeSignedGram off adjacent 0 true row
  let right := pairedExceptionalOwnGram operator hop row
  have hleft : (extendedTraceNorm left).toReal ≤
      ∑ col : PairedEdgeNeighbor adjacent row,(extendedTraceNorm (pairedFiniteBlockEntry operator row col.val)).toReal := by
    refine (pairedActualEdgeSignedGram_row_traceNorm_le off
      (pairedExceptionalOffDiagonalPart_isSelfAdjoint operator hop) adjacent 0 true row).trans_eq ?_
    apply Finset.sum_congr
    · ext col
      simp only [Finset.mem_univ]
    · intro col _
      change (extendedTraceNorm (pairedFiniteBlockEntry (pairedExceptionalOffDiagonalPart operator) row col.val)).toReal =
        (extendedTraceNorm (pairedFiniteBlockEntry operator row col.val)).toReal
      rw [pairedExceptionalOffDiagonalPart_ne operator col.property]
  have hright : (extendedTraceNorm right).toReal ≤
      (extendedTraceNorm (pairedFiniteBlockEntry operator row row)).toReal := by
    let entry := pairedFiniteBlockEntry operator row row
    let hentry := pairedExceptionalDiagonalEntry_isSelfAdjoint operator hop row
    let basis := (stdOrthonormalBasis ℂ (spaces row)).toHilbertBasis
    exact (extendedTraceNorm_comp_adjoint_toReal_le_energy (pairedHermitianColumn entry hentry) basis).trans
      (pairedHermitianColumn_energy_le_traceNorm entry hentry basis)
  have hadd := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨(pairedEdge_extendedTraceNorm_lt_top left).ne,(pairedEdge_extendedTraceNorm_lt_top right).ne⟩)
    (extendedTraceNorm_add_le left right)
  rw [ENNReal.toReal_add (pairedEdge_extendedTraceNorm_lt_top left).ne
    (pairedEdge_extendedTraceNorm_lt_top right).ne] at hadd
  refine hadd.trans ((add_le_add hleft hright).trans_eq ?_)
  let cost := fun col => (extendedTraceNorm (pairedFiniteBlockEntry operator row col)).toReal
  have hsum : (∑ col ∈ Finset.univ.erase row,cost col) =
      ∑ col : PairedEdgeNeighbor adjacent row,cost col.val :=
    Finset.sum_subtype _ (fun col => by simp [adjacent,ne_comm]) cost
  change (∑ col : PairedEdgeNeighbor adjacent row,cost col.val)+cost row = ∑ col,cost col
  rw [← hsum]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ row)

theorem pairedExceptionalRowMajorant_weighted_traceNorm_le
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hop : IsSelfAdjoint operator)
    (charge : label → ℝ) (hnonneg : ∀ row,0 ≤ charge row) :
    (∑ row, charge row*(extendedTraceNorm (pairedExceptionalRowMajorant operator hop row)).toReal) ≤
      ∑ row,∑ col,charge row*(extendedTraceNorm (pairedFiniteBlockEntry operator row col)).toReal := by
  apply Finset.sum_le_sum
  intro row _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (pairedExceptionalRowMajorant_traceNorm_le operator hop row) (hnonneg row)

end HighDimPolya

end
end

/-! ## Paired Block Entry Mask -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000

section Mask
variable {label : Type*} [Fintype label] {spaces : label → Type*}
  [∀ row, NormedAddCommGroup (spaces row)] [∀ row, InnerProductSpace ℂ (spaces row)]
  [∀ row, CompleteSpace (spaces row)] [∀ row, FiniteDimensional ℂ (spaces row)]

def pairedBlockFromEntries (entry : ∀ row col, spaces col →L[ℂ] spaces row) :
    PiLp 2 spaces →L[ℂ] PiLp 2 spaces :=
  (PiLp.continuousLinearEquiv 2 ℂ spaces).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun row => ∑ col, (entry row col).comp (PiLp.proj 2 spaces col)))

omit [∀ (row : label), CompleteSpace (spaces row)] [∀ (row : label), FiniteDimensional ℂ (spaces row)] in
theorem pairedBlockFromEntries_apply (entry : ∀ row col, spaces col →L[ℂ] spaces row)
    (point : PiLp 2 spaces) (row : label) :
    (pairedBlockFromEntries entry point) row = ∑ col, entry row col (point col) := by
  change (∑ col, (entry row col).comp (PiLp.proj 2 spaces col)) point = _
  exact sum_apply _ _ _

omit [∀ (row : label), CompleteSpace (spaces row)] [∀ (row : label), FiniteDimensional ℂ (spaces row)] in
@[simp] theorem pairedBlockFromEntries_entry (entry : ∀ row col, spaces col →L[ℂ] spaces row)
    (row col : label) :
    pairedFiniteBlockEntry (pairedBlockFromEntries entry) row col = entry row col := by
  apply ContinuousLinearMap.ext
  intro point
  rw [pairedFiniteBlockEntry_apply, pairedBlockFromEntries_apply, Fintype.sum_eq_single col]
  · rw [PiLp.single_eq_same]
  · intro other hne
    rw [PiLp.single_eq_of_ne 2 hne, map_zero]

omit [∀ (row : label), CompleteSpace (spaces row)] [∀ (row : label), FiniteDimensional ℂ (spaces row)] in
theorem pairedBlock_ext_entries {left right : PiLp 2 spaces →L[ℂ] PiLp 2 spaces}
    (he : ∀ row col, pairedFiniteBlockEntry left row col=pairedFiniteBlockEntry right row col) :
    left=right := by
  apply ContinuousLinearMap.ext
  intro point
  apply PiLp.ext
  intro row
  rw [pairedFiniteBlock_apply_eq_sum_entries left, pairedFiniteBlock_apply_eq_sum_entries right]
  simp only [he]

def pairedBlockMask (keep : label → label → Prop) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) :
    PiLp 2 spaces →L[ℂ] PiLp 2 spaces :=
  pairedBlockFromEntries fun row col => if keep row col then pairedFiniteBlockEntry operator row col else 0

omit [∀ (row : label), CompleteSpace (spaces row)] [∀ (row : label), FiniteDimensional ℂ (spaces row)] in
theorem pairedBlockMask_entry (keep : label → label → Prop) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (row col : label) :
    pairedFiniteBlockEntry (pairedBlockMask keep operator) row col =
      if keep row col then pairedFiniteBlockEntry operator row col else 0 :=
  pairedBlockFromEntries_entry _ row col

omit [∀ (row : label), CompleteSpace (spaces row)] [∀ (row : label), FiniteDimensional ℂ (spaces row)] in
theorem pairedBlockMask_complement_add (keep : label → label → Prop) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) :
    pairedBlockMask keep operator + pairedBlockMask (fun row col => ¬ keep row col) operator = operator := by
  apply pairedBlock_ext_entries
  intro row col
  rw [pairedBlockEntry_add,pairedBlockMask_entry,pairedBlockMask_entry]
  by_cases h : keep row col <;> simp [h]

omit [∀ (row : label), FiniteDimensional ℂ (spaces row)] in
theorem pairedBlockMask_isSelfAdjoint (keep : label → label → Prop) (hsymm : (∀ ⦃i j⦄, keep i j → keep j i))
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hop : IsSelfAdjoint operator) :
    IsSelfAdjoint (pairedBlockMask keep operator) := by
  apply isSelfAdjoint_iff'.2
  apply pairedBlock_ext_entries
  intro row col
  rw [pairedFiniteBlockEntry_adjoint,pairedBlockMask_entry,pairedBlockMask_entry]
  by_cases h : keep row col
  · rw [ite_eq_left h,ite_eq_left (hsymm h)]
    rw [← pairedFiniteBlockEntry_adjoint,isSelfAdjoint_iff'.mp hop]
  · have hh : ¬ keep col row := fun he => h (hsymm he)
    simp [h,hh]

theorem pairedBlockMask_goodBudgets [LinearOrder label] (keep : label → label → Prop)
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) :
    pairedActualEdgeTraceBudget (pairedBlockMask keep operator) keep = pairedActualEdgeTraceBudget operator keep ∧
    pairedActualEdgeSquareBudget (pairedBlockMask keep operator) keep = pairedActualEdgeSquareBudget operator keep := by
  constructor
  · unfold pairedActualEdgeTraceBudget
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro col _
    rw [pairedBlockMask_entry, ite_eq_left col.property]
  · unfold pairedActualEdgeSquareBudget
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro col _
    rw [pairedBlockMask_entry, ite_eq_left col.property]

theorem pairedBlockMask_exceptionalBudget [LinearOrder label] (keep : label → label → Prop)
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hbad : IsSelfAdjoint (pairedBlockMask (fun row col => ¬ keep row col) operator))
    (charge : label→ℝ) (hcharge : ∀ row, 0≤charge row) :
    (∑ row, charge row*(extendedTraceNorm (pairedExceptionalRowMajorant
      (pairedBlockMask (fun row col => ¬ keep row col) operator) hbad row)).toReal) ≤
      ∑ row, ∑ col, if keep row col then 0 else charge row*(extendedTraceNorm (pairedFiniteBlockEntry operator row col)).toReal := by
  refine (pairedExceptionalRowMajorant_weighted_traceNorm_le _ hbad charge hcharge).trans_eq ?_
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  rw [pairedBlockMask_entry]
  by_cases h : keep row col <;> simp [h,extendedTraceNorm_zero]

end Mask
end HighDimPolya

end
end
