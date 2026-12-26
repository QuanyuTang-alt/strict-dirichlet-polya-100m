/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Complexification
public import HighDimPolya.FreeHeat
public import StrictPolya.Statement
import Mathlib.Tactic

/-! # The complex form and the inclusive count

The Fourier and form estimates use real mode indices. Complexification
identifies all the admissible levels, including their endpoints. -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {d : ℕ} {Ω : Set (Space d)}

theorem trialLevels_eq (ho : IsOpen Ω) (hf : volume Ω < ⊤) (j : ℕ) :
    trialLevels Ω j = DirichletPolya.trialLevels Ω j :=
  DirichletPolya.complexTrialLevels_eq ho hf j

theorem eigenvalue_eq (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hf : volume Ω < ⊤) (n : ℕ) :
    eigenvalue Ω (n + 1) = realDirichletEigenvalue hd ho hne hf n := by
  rw [eigenvalue, trialLevels_eq ho hf]
  exact DirichletPolya.eigenvalue_eq hd ho (ho.measure_pos volume hne) hf n

theorem indices_eq (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) :
    {n : ℕ | E ∈ trialLevels Ω (n+1)} = Iio (realDirichletCount ho hf E) := by
  ext n
  rw [mem_ofPred_eq, trialLevels_eq ho hf, DirichletPolya.mem_trialLevels_iff ho hf, mem_Iio]
  exact Iff.rfl

theorem count_eq (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) :
    count Ω E = realDirichletCount ho hf E := by
  rw [count, indices_eq ho hf, ncard_Iio_nat]

theorem eigenvalue_indices_eq (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hf : volume Ω < ⊤) (E : ℝ) :
    {n : ℕ | eigenvalue Ω (n + 1) ≤ E} = Iio (realDirichletCount ho hf E) := by
  ext n
  rw [mem_ofPred_eq, eigenvalue_eq hd ho hne hf, ← realDirichletCount_ge_iff hd ho hne hf,
    mem_Iio]
  exact Iff.rfl

/-- The zero-measure Hilbert space has no normalized mode. -/
theorem count_empty (d : ℕ) (E : ℝ) : count (∅ : Set (Space d)) E = 0 := by
  have hf : volume (∅ : Set (Space d)) < ⊤ := by simp
  rw [count_eq isOpen_empty hf, realDirichletCount]
  have h : {i : DirichletMode (∅ : Set (Space d)) | i.energy ≤ E} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i _
    have hzero : dirichletModeVector isOpen_empty hf i = 0 := by
      apply Lp.ext
      simp [Filter.EventuallyEq]
    exact (dirichletModeVector_orthonormal isOpen_empty hf).ne_zero i hzero
  rw [h, ncard_empty]

/-- The min–max levels are positive minima. Each inclusive count is finite
and agrees with counting the enumerated eigenvalues, also at a repeated root. -/
theorem minmax_data (d : ℕ) (hd : 0 < d) (Ω : Set (Space d))
    (ho : IsOpen Ω) (hne : Ω.Nonempty) (hf : volume Ω < ⊤) :
    (∀ j : ℕ, 1 ≤ j → 0 < eigenvalue Ω j ∧ IsLeast (trialLevels Ω j) (eigenvalue Ω j)) ∧
    (∀ E : ℝ, {n : ℕ | eigenvalue Ω (n + 1) ≤ E}.Finite ∧
      count Ω E = {n : ℕ | eigenvalue Ω (n + 1) ≤ E}.ncard) := by
  constructor
  · rintro (_ | n) hj
    · exact (Nat.not_succ_le_zero 0 hj).elim
    rw [eigenvalue_eq hd ho hne hf, trialLevels_eq ho hf,
      DirichletPolya.trialLevels_eq_Ici hd ho (ho.measure_pos volume hne) hf]
    exact ⟨dirichletMode_energy_pos hd ho hf _, isLeast_Ici⟩
  · intro E
    rw [eigenvalue_indices_eq hd ho hne hf, count_eq ho hf, ncard_Iio_nat]
    exact ⟨finite_Iio _, rfl⟩

theorem heatContent_eq_pairing (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    (t : NNReal) (ht : 0 < (t : ℝ)) :
    let u := indicatorConstLp 2 ho.measurableSet hf.ne (1 : ℂ)
    (heatContent Ω t : ℂ) = ⟪u, DirichletPolya.FreeHeat.evolution d t u⟫_ℂ :=
  DirichletPolya.FreeHeat.pairing ho.measurableSet hf t ht

/-- The positive-index convention from the counting bound. The empty set
contributes no indices, independently of the infimum of an empty set. -/
theorem count_positive_indices (hd : 0 < d) (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) :
    {j : ℕ | Ω.Nonempty ∧ 1 ≤ j ∧ eigenvalue Ω j ≤ E}.Finite ∧
    {j : ℕ | Ω.Nonempty ∧ 1 ≤ j ∧ eigenvalue Ω j ≤ E}.ncard = count Ω E := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simp [count_empty]
  have he : {j : ℕ | Ω.Nonempty ∧ 1 ≤ j ∧ eigenvalue Ω j ≤ E} =
      Nat.succ '' {n : ℕ | eigenvalue Ω (n + 1) ≤ E} := by
    ext j
    cases j <;> simp [hne]
  obtain ⟨hfin,ha⟩ := (minmax_data d hd Ω ho hne hf).2 E
  rw [he,Set.ncard_image_of_injective _ Nat.succ_injective]
  exact ⟨hfin.image _,ha.symm⟩

end StrictPolya
end
end
