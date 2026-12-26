/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.Energy
public import StrictPolya.Rows.Fields
public import StrictPolya.Rows.KernelIntegral
public import StrictPolya.Rows.Shares
import Mathlib.Tactic

/-! # The off-diagonal scalar kernel with the common endpoint factors -/

/-! ## Trace class of the unweighted rows and the derivative correction -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

variable {d n : ℕ} {Ω : Set (Ambient d)}

theorem blockDiagonal_nuclear (B : Index n → ScalarOp d) (h : ∀ i, Nuclear (B i)) :
    Nuclear (pairedFiniteBlockDiagonal B) := by
  have he : pairedFiniteBlockDiagonal B = ∑ i,
      (pairedFiniteBlockInclusion (blocks := fun _ : Index n => Frequency d) i).comp
        ((B i).comp (PiLp.proj 2 _ i)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    simp [-Fintype.sum_option]
  rw [he]
  apply nuclear_sum
  intro i
  exact ((h i).comp_right _).comp_left _

theorem entry_nuclear {D : Operator d n} (h : Nuclear D) (i j : Index n) :
    Nuclear (pairedFiniteBlockEntry D i j) :=
  ((h.comp_right (pairedFiniteBlockInclusion (blocks := fun _ : Index n => Frequency d) j)).comp_left
    (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Index n => Frequency d) i))

theorem diagonal_nuclear {D : Operator d n} (h : Nuclear D) : Nuclear (diagonal D) :=
  blockDiagonal_nuclear _ fun i => entry_nuclear h i i

theorem weighted_nuclear (W : Weights d) (S : System d n) {D : Operator d n} (h : Nuclear D) :
    Nuclear (W.T S * D * W.T S) := (h.mul_left _).mul_right _

variable (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]

theorem factor_product_nuclear (Γ : RealSymbol d) (hn : ∀ ξ, 0 ≤ Γ ξ)
    (hi : Integrable Γ.val (angularFrequencyMeasure d)) :
    Nuclear (Γ.root.op * domainFourierProjection hs * Γ.root.op) := by
  rw [← factor_product]
  exact (factor_energy hs Γ hn hi).gram

theorem base_nuclear (Γ : RealSymbol d) (hn : ∀ ξ, 0 ≤ Γ ξ)
    (hi : Integrable Γ.val (angularFrequencyMeasure d)) (S : System d n) :
    Nuclear (base hs Γ S) := by
  unfold base
  apply Nuclear.mul_right
  apply Nuclear.mul_left
  apply blockDiagonal_nuclear
  intro i
  exact factor_product_nuclear hs Γ hn hi

variable (hd : 100000000 ≤ d)

theorem majorantProjection_energy :
    FiniteEnergy ((majorant hd).root.op * domainFourierProjection hs) :=
  (factor_energy hs (majorant hd) rowMajorant_nonneg (rowMajorant_integrable hd)).comp_right
    (adjoint (domainFourierIsometry hs).toContinuousLinearMap)

theorem weightedProjection_energy (j : Fin (4*d)) :
    FiniteEnergy ((weightedCoordinate hd j).op * domainFourierProjection hs) := by
  rw [weightedCoordinate,RealSymbol.op_mul,mul_assoc]
  exact (majorantProjection_energy hs hd).comp_left (coordinateCut hd j).op

theorem weightedSkew_energy (j : Step) : FiniteEnergy (weightedSkew hs hd j) :=
  ((weightedProjection_energy hs hd (step hd j)).comp_right (reciprocal d).op).sub
    ((majorantProjection_energy hs hd).comp_right (coordinateRatio (step hd j)).op)

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem skew_eq_commutator (j : Step) :
    skew hs hd j =
      (coordinateCut hd (step hd j)).op *
        ((majorant hd).root.op * domainFourierProjection hs * (majorant hd).root.op) -
      ((majorant hd).root.op * domainFourierProjection hs * (majorant hd).root.op) *
        (coordinateCut hd (step hd j)).op := by
  simp only [skew,weightedCoordinate,RealSymbol.op_mul,mul_assoc]
  rw [((coordinateCut hd (step hd j)).op_commute (majorant hd).root).eq]

theorem skew_nuclear (j : Step) : Nuclear (skew hs hd j) := by
  have h := factor_product_nuclear hs (majorant hd) rowMajorant_nonneg (rowMajorant_integrable hd)
  rw [skew_eq_commutator]
  exact (h.mul_left _).sub (h.mul_right _)

variable (f : Field d)

theorem skewRow_nuclear (i : Step) : Nuclear (skewRow hs hd f i) := by
  unfold skewRow
  apply nuclear_sum
  intro j
  exact (skew_nuclear hs hd j).mul_left _

theorem weightedRow_energy (i : Step) : FiniteEnergy (weightedRow hs hd f i) := by
  unfold weightedRow
  apply FiniteEnergy.sum
  intro j
  exact (weightedSkew_energy hs hd j).comp_left (f j i).op

theorem crossTerm_nuclear : Nuclear (crossTerm hs hd f) := by
  unfold crossTerm
  apply nuclear_sum
  intro i
  apply Nuclear.comp_left
  apply Nuclear.comp_right
  exact skewRow_nuclear hs hd f i

theorem corrected_nuclear : Nuclear (corrected hs hd f) :=
  (base_nuclear hs (majorant hd) rowMajorant_nonneg (rowMajorant_integrable hd) (system d)).sub
    ((crossTerm_nuclear hs hd f).add (crossTerm_nuclear hs hd f).adj)

theorem costFactor_energy (b : RealSymbol d) (i : Step) : FiniteEnergy (costFactor hs hd f b i) := by
  rw [costFactor,ContinuousLinearMap.mul_def]
  apply FiniteEnergy.comp_left
  apply FiniteEnergy.comp_right
  exact weightedRow_energy hs hd f i

theorem positiveCorrection_nuclear (b : Step → RealSymbol d) :
    Nuclear (positiveCorrection hs hd f b) := by
  unfold positiveCorrection
  apply nuclear_sum
  intro i
  apply FiniteEnergy.gram
  exact costFactor_energy hs hd f (b i) i

end StrictPolya.Rows
end
end

/-! ## Kernels of the derivative commutators and their signed sums -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ} {Ω : Set (Ambient d)} {z : Ambient d}

theorem signedCoord_sub (i : Fin (4*d)) (ξ η : Ambient d) :
    signedCoord i (ξ-η) = signedCoord i ξ - signedCoord i η := by
  simp only [signedCoord,PiLp.sub_apply,mul_sub]

variable (hd : 100000000 ≤ d) (f : Field d)

/-- Sum of the signed coordinate differences weighted by one output field. -/
def fieldAction (i : Step) (ξ v : Ambient d) : ℝ :=
  ∑ j, f j i ξ * signedCoord (step hd j) v

def fieldMoment (i : Step) (ξ v : Ambient d) : ℝ :=
  ∑ j : Step, (fieldEntry hd j i ξ)^2 * v (axis (step hd j)) ^ 2

theorem signedCoord_sq (i : Fin (4*d)) (v : Ambient d) :
    signedCoord i v ^ 2 = v (axis i) ^ 2 := by
  rw [← sq_abs,abs_signedCoord,sq_abs]

theorem fieldAction_sq (i : Step) (ξ v : Ambient d) :
    (fieldAction hd (fields hd) i ξ v)^2 = fieldMoment hd i ξ v := by
  rw [fieldAction,sq,Finset.sum_mul_sum,fieldMoment]
  simp only [fields_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j),← sq,mul_pow,signedCoord_sq]
  intro k _ hne
  by_cases hj : fieldEntry hd j i ξ = 0
  · rw [hj,zero_mul,zero_mul]
  have h₀ : fieldEntry hd k i ξ = 0 := by
    by_contra hk
    exact hne (fieldEntry_disjoint hd hk hj)
  rw [h₀,zero_mul,mul_zero]

theorem fieldAction_measurable (i : Step) :
    Measurable (fun p : Ambient d × Ambient d => fieldAction hd f i p.1 (p.1-p.2)) := by
  apply Finset.measurable_sum
  intro j _
  exact ((f j i).meas.comp measurable_fst).mul
    ((signedCoord_measurable (step hd j)).comp (measurable_fst.sub measurable_snd))

def fieldKernel (Ω : Set (Ambient d)) (i : Step) (b : RealSymbol d) : Kernel d :=
  fun ξ η => (((majorant hd).root ξ * fieldAction hd f i ξ (ξ-η) * b η : ℝ) : ℂ) *
    domainFourierIndicator Ω (ξ-η)

variable (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]

include hs in
theorem fieldKernel_measurable (i : Step) (b : RealSymbol d) :
    Measurable (Function.uncurry (fieldKernel hd f Ω i b)) := by
  have hf : volume Ω < ⊤ := by simpa using measure_lt_top (volume.restrict Ω) Set.univ
  exact (Complex.measurable_ofReal.comp ((((majorant hd).root.meas.comp measurable_fst).mul
    (fieldAction_measurable hd f i)).mul (b.meas.comp measurable_snd))).mul
      ((domainFourierIndicator_continuous hs hf).measurable.comp (measurable_fst.sub measurable_snd))

theorem skew_kernel (j : Step) :
    HasKernel (skew hs hd j) (fun ξ η =>
      (((majorant hd).root ξ * signedCoord (step hd j) (ξ-η) * (majorant hd).root η : ℝ) : ℂ) *
        domainFourierIndicator Ω (ξ-η)) := by
  have h := HasKernel.projection hs
  apply HasKernel.congr (((h.mul_left (weightedCoordinate hd (step hd j))).mul_right
    (majorant hd).root).sub ((h.mul_left (majorant hd).root).mul_right
      (weightedCoordinate hd (step hd j))))
  intro ξ η
  simp only [weightedCoordinate_apply,signedCoord_sub,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem weightedSkew_kernel (j : Step) :
    HasKernel (weightedSkew hs hd j) (fun ξ η =>
      (((majorant hd).root ξ * signedCoord (step hd j) (ξ-η) * reciprocal d η : ℝ) : ℂ) *
        domainFourierIndicator Ω (ξ-η)) := by
  have h := HasKernel.projection hs
  apply HasKernel.congr (((h.mul_left (weightedCoordinate hd (step hd j))).mul_right
    (reciprocal d)).sub ((h.mul_left (majorant hd).root).mul_right (coordinateRatio (step hd j))))
  intro ξ η
  have he : coordinateRatio (step hd j) η = signedCoord (step hd j) η * reciprocal d η :=
    div_eq_mul_inv _ _
  simp only [weightedCoordinate_apply,he,signedCoord_sub,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem skewRow_kernel (i : Step) :
    HasKernel (skewRow hs hd f i) (fieldKernel hd f Ω i (majorant hd).root) := by
  unfold skewRow
  apply HasKernel.congr (HasKernel.sum fun j => (skew_kernel hd hs j).mul_left (f j i))
  intro ξ η
  simp only [fieldKernel,fieldAction,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem weightedRow_kernel (i : Step) :
    HasKernel (weightedRow hs hd f i) (fieldKernel hd f Ω i (reciprocal d)) := by
  unfold weightedRow
  apply HasKernel.congr (HasKernel.sum fun j => (weightedSkew_kernel hd hs j).mul_left (f j i))
  intro ξ η
  simp only [fieldKernel,fieldAction,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem weightedRow_mul_kernel (i : Step) (b : RealSymbol d) :
    HasKernel (weightedRow hs hd f i * b.op) (fieldKernel hd f Ω i (reciprocal d * b)) := by
  apply HasKernel.congr ((weightedRow_kernel hd f hs i).mul_right b)
  intro ξ η
  simp only [fieldKernel,RealSymbol.mul_apply,Complex.ofReal_mul]
  ring

end StrictPolya.Rows
end
end

/-! ## Block identities for the signed fields and the positive correction -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ} {Ω : Set (Ambient d)}
  (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) (f : Field d)

def assemble (L : Step → RowSpace d (4*d) →L[ℂ] Frequency d) : Operator d (4*d) :=
  ∑ i, (adjoint (rowProj hd i)).comp (L i)

theorem assemble_apply (L : Step → RowSpace d (4*d) →L[ℂ] Frequency d)
    (z : RowSpace d (4*d)) (i : Step) :
    assemble hd L z (row hd i) = L i z := by
  change (rowProj hd i) (assemble hd L z) = _
  rw [assemble,sum_apply,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [comp_apply,rowProj,adjoint_proj,PiLp.proj_apply,pairedFiniteBlockInclusion_apply,
      PiLp.single_eq_same]
  intro j _ hne
  rw [comp_apply,rowProj,rowProj,adjoint_proj,PiLp.proj_apply,pairedFiniteBlockInclusion_apply,
    PiLp.single_apply,ite_eq_right ((row_injective hd).ne hne.symm)]

theorem assemble_other (L : Step → RowSpace d (4*d) →L[ℂ] Frequency d)
    (z : RowSpace d (4*d)) {k : Index (4*d)} (hk : k ∉ Set.range (row hd)) :
    assemble hd L z k = 0 := by
  change (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Index (4*d) => Frequency d) k) (assemble hd L z) = _
  rw [assemble,sum_apply,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hn : k ≠ row hd i := fun h => hk ⟨i,h.symm⟩
  rw [comp_apply,rowProj,adjoint_proj,PiLp.proj_apply,pairedFiniteBlockInclusion_apply,
    PiLp.single_apply,ite_eq_right hn]

theorem crossTerm_apply (z : RowSpace d (4*d)) (i : Step) :
    crossTerm hs hd f z (row hd i) = skewRow hs hd f i (wStar (system d) z) :=
  by rw [crossTerm,← assemble,assemble_apply,comp_apply]

theorem crossTerm_other (z : RowSpace d (4*d)) {k : Index (4*d)} (hk : k ∉ Set.range (row hd)) :
    crossTerm hs hd f z k = 0 :=
  by rw [crossTerm,← assemble,assemble_other hd _ _ hk]

def positiveBlock (b : RealSymbol d) (i : Step) : ScalarOp d :=
  let L := weightedRow hs hd f i * b.op
  L * adjoint L

theorem positiveBlock_positive (b : RealSymbol d) (i : Step) :
    (positiveBlock hs hd f b i).IsPositive :=
  isPositive_self_comp_adjoint (weightedRow hs hd f i * b.op)

theorem positiveCorrection_eq (b : Step → RealSymbol d) :
    positiveCorrection hs hd f b =
      assemble hd (fun i => (positiveBlock hs hd f (b i) i).comp (rowProj hd i)) := by
  rw [positiveCorrection,assemble]
  apply Finset.sum_congr rfl
  intro i _
  rw [costFactor,adjoint_comp,adjoint_adjoint]
  simp only [positiveBlock,ContinuousLinearMap.mul_def,comp_assoc]

theorem positiveCorrection_apply (b : Step → RealSymbol d) (z : RowSpace d (4*d)) (i : Step) :
    positiveCorrection hs hd f b z (row hd i) = positiveBlock hs hd f (b i) i (z (row hd i)) := by
  rw [positiveCorrection_eq,assemble_apply,comp_apply,rowProj_apply]

theorem positiveCorrection_other (b : Step → RealSymbol d) (z : RowSpace d (4*d))
    {k : Index (4*d)} (hk : k ∉ Set.range (row hd)) :
    positiveCorrection hs hd f b z k = 0 := by
  rw [positiveCorrection_eq,assemble_other hd _ _ hk]

theorem positiveCorrection_entry (b : Step → RealSymbol d) (i : Step) :
    pairedFiniteBlockEntry (positiveCorrection hs hd f b) (row hd i) (row hd i) =
      positiveBlock hs hd f (b i) i := by
  apply ContinuousLinearMap.ext
  intro v
  rw [pairedFiniteBlockEntry,comp_apply,comp_apply,PiLp.proj_apply,
    positiveCorrection_apply,pairedFiniteBlockInclusion_apply,PiLp.single_eq_same]

theorem positiveCorrection_diagonal (b : Step → RealSymbol d) :
    diagonal (positiveCorrection hs hd f b) = positiveCorrection hs hd f b := by
  apply ContinuousLinearMap.ext
  intro z
  apply PiLp.ext
  intro k
  rw [diagonal,pairedFiniteBlockDiagonal_apply]
  by_cases hk : k ∈ Set.range (row hd)
  · obtain ⟨i,rfl⟩ := hk
    rw [positiveCorrection_entry,positiveCorrection_apply]
  · rw [pairedFiniteBlockEntry,comp_apply,comp_apply,PiLp.proj_apply,
      positiveCorrection_other hs hd f b _ hk,positiveCorrection_other hs hd f b _ hk]

theorem positiveBlock_nuclear [IsFiniteMeasure (volume.restrict Ω)] (b : RealSymbol d) (i : Step) :
    Nuclear (positiveBlock hs hd f b i) :=
  ((weightedRow_energy hs hd f i).comp_right b.op).gram

end StrictPolya.Rows
end
end

/-! ## Exact trace with a distinguished displacement direction -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ} {Ω : Set (Ambient d)} {z : Ambient d}
  (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
  (hd : 100000000 ≤ d) (hz : ∀ j : Fin d, |z j| ≤ 1)

theorem reciprocal_cost_sq (i : Step) (η : Ambient d) :
    (reciprocal d * costSymbol hd hz i) η ^ 2 = rowLambda hd z i η / inputShare i := by
  have hp := inputShare_pos i
  have hw := (jetWeight_pos η).ne'
  rw [RealSymbol.mul_apply,mul_pow,eq_div_iff hp.ne',mul_comm _ (inputShare i),mul_left_comm,
    costSymbol_sq]
  change (jetWeight η)⁻¹ ^ 2 * (rowLambda hd z i η * jetWeight η ^ 2) = _
  field_simp

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem fieldKernel_norm_sq (i : Step) (ξ v : Ambient d) :
    ‖fieldKernel hd (fields hd) Ω i (reciprocal d * costSymbol hd hz i) ξ (ξ-v)‖^2 =
      ‖domainFourierIndicator Ω v‖^2 * (rowMajorant ξ * rowLambda hd z i (ξ-v) *
        fieldMoment hd i ξ v) / inputShare i := by
  rw [fieldKernel,sub_sub_cancel,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    mul_pow,mul_pow,fieldAction_sq,reciprocal_cost_sq,RealSymbol.root_apply,
    Real.sq_sqrt (show 0 ≤ majorant hd ξ from rowMajorant_nonneg ξ)]
  change rowMajorant ξ * fieldMoment hd i ξ v * (_ / _) * _ = _
  ring

theorem field_trace (i : Step) (w : RealSymbol d) (hw : ∀ ξ, 0 ≤ w ξ) :
    (tr (w.op * positiveBlock hs hd (fields hd) (costSymbol hd hz i) i)).re =
      1/inputShare i * ∫ v, ‖domainFourierIndicator Ω v‖^2 *
        (∫ ξ, w ξ * rowMajorant ξ * rowLambda hd z i (ξ-v) * fieldMoment hd i ξ v
          ∂angularFrequencyMeasure d) ∂angularFrequencyMeasure d := by
  have he := weightedRow_mul_kernel hd (fields hd) hs i (costSymbol hd hz i)
  have hm := fieldKernel_measurable hd (fields hd) hs i (reciprocal d * costSymbol hd hz i)
  have hc := (weightedRow_energy hs hd (fields hd) i).comp_right (costSymbol hd hz i).op
  rw [positiveBlock]
  dsimp only
  rw [he.weighted_trace hc hm w hw,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [fieldKernel_norm_sq]
  ring

end StrictPolya.Rows
end
end

/-! ## Scalar entries of the rotated operator and its derivative correction -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

variable {d n : ℕ} {Ω : Set (Ambient d)}

theorem entry_add (A B : Operator d n) (i l : Index n) :
    pairedFiniteBlockEntry (A+B) i l = pairedFiniteBlockEntry A i l + pairedFiniteBlockEntry B i l := by
  apply ContinuousLinearMap.ext
  intro x
  rw [add_apply,pairedFiniteBlockEntry_apply,pairedFiniteBlockEntry_apply,pairedFiniteBlockEntry_apply,
    add_apply,PiLp.add_apply]

theorem entry_sub (A B : Operator d n) (i l : Index n) :
    pairedFiniteBlockEntry (A-B) i l = pairedFiniteBlockEntry A i l - pairedFiniteBlockEntry B i l := by
  apply ContinuousLinearMap.ext
  intro x
  rw [sub_apply,pairedFiniteBlockEntry_apply,pairedFiniteBlockEntry_apply,pairedFiniteBlockEntry_apply,
    sub_apply,PiLp.sub_apply]

theorem entry_diagonal (A : Operator d n) (i l : Index n) :
    pairedFiniteBlockEntry (diagonal A) i l = if i = l then pairedFiniteBlockEntry A i i else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [pairedFiniteBlockEntry_apply,diagonal,pairedFiniteBlockDiagonal_apply,PiLp.single_apply]
  split
  · rfl
  · rw [map_zero,zero_apply]

theorem entry_offDiagonal (A : Operator d n) (i l : Index n) :
    pairedFiniteBlockEntry (A - diagonal A) i l =
      if i = l then 0 else pairedFiniteBlockEntry A i l := by
  rw [entry_sub,entry_diagonal]
  split
  · subst l; rw [sub_self]
  · rw [sub_zero]

theorem adjoint_rotate_single (S : System d n) (i l : Index n) (v : Frequency d) :
    adjoint (rotate S) (pairedFiniteBlockInclusion l v) i = (rotationEntry S l i).op v := by
  rw [adjoint_rotate]
  exact DFunLike.congr_fun (blockMatrix_entry (fun i j => (rotationEntry S j i).op) i l) v

theorem wStar_single (S : System d n) (l : Index n) (v : Frequency d) :
    wStar S (pairedFiniteBlockInclusion l v) = (rotationEntry S l none).op v := by
  rw [wStar,comp_apply,PiLp.proj_apply,adjoint_rotate_single]

variable (hs : MeasurableSet Ω)

theorem base_entry (Γ : RealSymbol d) (S : System d n) (i l : Index n) :
    pairedFiniteBlockEntry (base hs Γ S) i l =
      ∑ k, (rotationEntry S i k).op * (Γ.root.op * domainFourierProjection hs * Γ.root.op) *
        (rotationEntry S l k).op := by
  apply ContinuousLinearMap.ext
  intro v
  have h (u : RowSpace d n) :
      rotate S u i = ∑ k, (rotationEntry S i k).op (u k) := blockMatrix_apply _ _ _
  rw [pairedFiniteBlockEntry,comp_apply,comp_apply,PiLp.proj_apply]
  simp only [base,ContinuousLinearMap.mul_def,comp_apply,h,pairedFiniteBlockDiagonal_apply,
    adjoint_rotate_single,sum_apply]

variable (hd : 100000000 ≤ d) (f : Field d)

theorem crossTerm_entry (i : Step) (l : Index (4*d)) :
    pairedFiniteBlockEntry (crossTerm hs hd f) (row hd i) l =
      skewRow hs hd f i * (rotationEntry (system d) l none).op := by
  apply ContinuousLinearMap.ext
  intro v
  rw [pairedFiniteBlockEntry,comp_apply,comp_apply,PiLp.proj_apply,crossTerm_apply,wStar_single,
    ContinuousLinearMap.mul_def,comp_apply]

theorem crossTerm_entry_other {i : Index (4*d)} (hi : i ∉ Set.range (row hd)) (l : Index (4*d)) :
    pairedFiniteBlockEntry (crossTerm hs hd f) i l = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [pairedFiniteBlockEntry_apply,crossTerm_other hs hd f _ hi,zero_apply]

theorem corrected_entry (i l : Index (4*d)) :
    pairedFiniteBlockEntry (corrected hs hd f) i l =
      pairedFiniteBlockEntry (base hs (majorant hd) (system d)) i l -
        (pairedFiniteBlockEntry (crossTerm hs hd f) i l +
          adjoint (pairedFiniteBlockEntry (crossTerm hs hd f) l i)) := by
  rw [corrected,entry_sub,entry_add,pairedFiniteBlockEntry_adjoint]

theorem corrected_entry_other {i : Index (4*d)} (hi : i ∉ Set.range (row hd)) :
    pairedFiniteBlockEntry (corrected hs hd f) i i =
      pairedFiniteBlockEntry (base hs (majorant hd) (system d)) i i := by
  rw [corrected_entry,crossTerm_entry_other hs hd f hi,map_zero,add_zero,sub_zero]

/-- The skew-adjoint commutators give the signed difference of diagonal blocks. -/
theorem corrected_entry_difference (i : Step) :
    let w := (rotationEntry (system d) (row hd i) none).op
    pairedFiniteBlockEntry (base hs (majorant hd) (system d)) (row hd i) (row hd i) -
        pairedFiniteBlockEntry (corrected hs hd f) (row hd i) (row hd i) =
      ∑ j, ((f j i).op * skew hs hd j * w - w * skew hs hd j * (f j i).op) := by
  intro w
  rw [corrected_entry,sub_sub_cancel,crossTerm_entry,skewRow,Finset.sum_mul,map_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ContinuousLinearMap.mul_def,adjoint_comp,RealSymbol.adjoint_op,adjoint_skew,
    neg_comp,comp_neg,comp_assoc,sub_eq_add_neg]
  rfl

end StrictPolya.Rows
end
end

/-! ## Base Kernel -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

variable {d n : ℕ} {Ω : Set (Ambient d)}

def rowKernel (Ω : Set (Ambient d)) (Γ : RealSymbol d)
    (a : Ambient d → Ambient d → ℝ) : Kernel d :=
  fun ξ η => ((Γ.root ξ * a ξ η * Γ.root η : ℝ) : ℂ) * domainFourierIndicator Ω (ξ-η)

def rotationProduct (S : System d n) (ξ η : Ambient d) : Matrix (Index n) (Index n) ℝ :=
  S.rotation ξ * (S.rotation η).transpose

theorem rotationProduct_apply (S : System d n) (i l : Index n) (ξ η : Ambient d) :
    rotationProduct S ξ η i l = ∑ k, S.rotation ξ i k * S.rotation η l k := by
  simp only [rotationProduct,Matrix.mul_apply,Matrix.transpose_apply]

variable (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]

theorem base_entry_kernel (Γ : RealSymbol d) (S : System d n) (i l : Index n) :
    HasKernel (pairedFiniteBlockEntry (base hs Γ S) i l)
      (rowKernel Ω Γ (fun ξ η => rotationProduct S ξ η i l)) := by
  rw [base_entry]
  have h := ((HasKernel.projection hs).mul_left Γ.root).mul_right Γ.root
  apply HasKernel.congr (HasKernel.sum fun k =>
    (h.mul_left (rotationEntry S i k)).mul_right (rotationEntry S l k))
  intro ξ η
  simp only [rowKernel,rotationProduct_apply,Complex.ofReal_mul,Complex.ofReal_sum,
    Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [rotationEntry]
  ring

variable (hd : 100000000 ≤ d) (f : Field d)

def rowAction (i : Index (4*d)) (ξ v : Ambient d) : ℝ :=
  ∑ j : Step, if row hd j = i then fieldAction hd f j ξ v else 0

theorem rowAction_row (i : Step) (ξ v : Ambient d) :
    rowAction hd f (row hd i) ξ v = fieldAction hd f i ξ v := by
  simp only [rowAction,(row_injective hd).eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem rowAction_other {i : Index (4*d)} (hi : i ∉ Set.range (row hd)) (ξ v : Ambient d) :
    rowAction hd f i ξ v = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact ite_eq_right (fun he => hi ⟨j,he⟩)

theorem crossTerm_entry_kernel (i l : Index (4*d)) :
    HasKernel (pairedFiniteBlockEntry (crossTerm hs hd f) i l)
      (rowKernel Ω (majorant hd)
        (fun ξ η => rowAction hd f i ξ (ξ-η) * (system d).rotation η l none)) := by
  by_cases h : i ∈ Set.range (row hd)
  · obtain ⟨j,rfl⟩ := h
    rw [crossTerm_entry]
    apply HasKernel.congr ((skewRow_kernel hd f hs j).mul_right
      (rotationEntry (system d) l none))
    intro ξ η
    simp only [rowKernel,fieldKernel,rowAction_row,rotationEntry,Complex.ofReal_mul]
    ring
  · rw [crossTerm_entry_other hs hd f h]
    apply HasKernel.congr HasKernel.zero
    intro ξ η
    simp only [rowKernel,rowAction_other hd f h,zero_mul,mul_zero,Complex.ofReal_zero]

theorem adjoint_skewRow_kernel (i : Step) :
    HasKernel (adjoint (skewRow hs hd f i))
      (rowKernel Ω (majorant hd) (fun ξ η => -fieldAction hd f i η (ξ-η))) := by
  rw [skewRow,map_sum]
  have he (j : Step) :
      adjoint ((f j i).op * skew hs hd j) = 0 - skew hs hd j * (f j i).op := by
    rw [ContinuousLinearMap.mul_def,adjoint_comp,adjoint_skew,RealSymbol.adjoint_op,
      zero_sub,ContinuousLinearMap.mul_def,neg_comp]
  simp_rw [he]
  apply HasKernel.congr (HasKernel.sum fun j => HasKernel.zero.sub
    ((skew_kernel hd hs j).mul_right (f j i)))
  intro ξ η
  simp only [rowKernel,fieldAction,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_sum,← Finset.sum_neg_distrib,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem adjoint_crossTerm_entry_kernel (i l : Index (4*d)) :
    HasKernel (adjoint (pairedFiniteBlockEntry (crossTerm hs hd f) l i))
      (rowKernel Ω (majorant hd)
        (fun ξ η => -(system d).rotation ξ i none * rowAction hd f l η (ξ-η))) := by
  by_cases h : l ∈ Set.range (row hd)
  · obtain ⟨j,rfl⟩ := h
    rw [crossTerm_entry,ContinuousLinearMap.mul_def,adjoint_comp,RealSymbol.adjoint_op]
    apply HasKernel.congr ((adjoint_skewRow_kernel hs hd f j).mul_left
      (rotationEntry (system d) i none))
    intro ξ η
    simp only [rowKernel,rowAction_row,rotationEntry,Complex.ofReal_neg,Complex.ofReal_mul]
    ring
  · rw [crossTerm_entry_other hs hd f h,map_zero]
    apply HasKernel.congr HasKernel.zero
    intro ξ η
    simp only [rowKernel,rowAction_other hd f h,mul_zero,zero_mul,Complex.ofReal_zero]

def correctedCoefficient (i l : Index (4*d)) (ξ η : Ambient d) : ℝ :=
  rotationProduct (system d) ξ η i l -
    rowAction hd f i ξ (ξ-η) * (system d).rotation η l none +
    (system d).rotation ξ i none * rowAction hd f l η (ξ-η)

theorem corrected_entry_kernel (i l : Index (4*d)) :
    HasKernel (pairedFiniteBlockEntry (corrected hs hd f) i l)
      (rowKernel Ω (majorant hd) (correctedCoefficient hd f i l)) := by
  rw [corrected_entry]
  apply HasKernel.congr ((base_entry_kernel hs (majorant hd) (system d) i l).sub
    ((crossTerm_entry_kernel hs hd f i l).add (adjoint_crossTerm_entry_kernel hs hd f i l)))
  intro ξ η
  simp only [rowKernel,correctedCoefficient,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_neg]
  ring

theorem offDiagonal_kernel (i l : Index (4*d)) (hil : i ≠ l) :
    HasKernel (pairedFiniteBlockEntry (corrected hs hd f - diagonal (corrected hs hd f)) i l)
      (rowKernel Ω (majorant hd) (correctedCoefficient hd f i l)) := by
  rw [entry_offDiagonal,ite_eq_right hil]
  exact corrected_entry_kernel hs hd f i l

end StrictPolya.Rows
end
end
