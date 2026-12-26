/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Basics.Geometry
import Mathlib.Tactic

/-! # Smooth splits and partition algebra -/

/-! ## The flat, count-preserving two-row split

This implements the single split in the manuscript, including its
auxiliary input. The rotation changes angle only on the common plateau
of the two cutoffs. The count below uses the inclusive endpoint.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Matrix
open scoped Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

def flatSplitHigh (c δ x : ℝ) : ℝ :=
  Real.smoothTransition (2*(x-(c-δ))/δ)

def flatSplitLow (c δ x : ℝ) : ℝ :=
  1-Real.smoothTransition (2*(x-(c+δ/2))/δ)

def flatSplitAngle (c δ x : ℝ) : ℝ :=
  Real.pi/2*(1-Real.smoothTransition ((x-(c-δ/2))/δ))

def flatSplitRotation (c δ x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (flatSplitAngle c δ x), Real.sin (flatSplitAngle c δ x);
    -Real.sin (flatSplitAngle c δ x), Real.cos (flatSplitAngle c δ x)]

def flatSplitInput (c δ b x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![b^2, 0; 0, (b*flatSplitHigh c δ x*flatSplitLow c δ x)^2]

def flatSplitOutput (c δ b x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(b*flatSplitHigh c δ x)^2, 0; 0, (b*flatSplitLow c δ x)^2]

lemma flatSplitHigh_bounds (c δ x : ℝ) :
    0≤flatSplitHigh c δ x ∧ flatSplitHigh c δ x≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma flatSplitLow_bounds (c δ x : ℝ) :
    0≤flatSplitLow c δ x ∧ flatSplitLow c δ x≤1 := by
  unfold flatSplitLow
  constructor <;> linarith [Real.smoothTransition.nonneg (2*(x-(c+δ/2))/δ),
    Real.smoothTransition.le_one (2*(x-(c+δ/2))/δ)]

lemma flatSplitHigh_eq_zero {c δ x : ℝ} (hδ : 0<δ) (hx : x≤c-δ) :
    flatSplitHigh c δ x=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

lemma flatSplitHigh_eq_one {c δ x : ℝ} (hδ : 0<δ) (hx : c-δ/2≤x) :
    flatSplitHigh c δ x=1 := by
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ hδ).mpr (by linarith)

lemma flatSplitLow_eq_zero {c δ x : ℝ} (hδ : 0<δ) (hx : c+δ≤x) :
    flatSplitLow c δ x=0 := by
  unfold flatSplitLow
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith))]
  ring

lemma flatSplitLow_eq_one {c δ x : ℝ} (hδ : 0<δ) (hx : x≤c+δ/2) :
    flatSplitLow c δ x=1 := by
  unfold flatSplitLow
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
  ring

lemma flatSplitHigh_support {c δ x : ℝ} (hδ : 0<δ)
    (hx : flatSplitHigh c δ x≠0) : c-δ<x := by
  by_contra h
  exact hx (flatSplitHigh_eq_zero hδ (not_lt.mp h))

lemma flatSplitLow_support {c δ x : ℝ} (hδ : 0<δ)
    (hx : flatSplitLow c δ x≠0) : x<c+δ := by
  by_contra h
  exact hx (flatSplitLow_eq_zero hδ (not_lt.mp h))

lemma flatSplit_plateau {c δ : ℝ} (hδ : 0<δ) (x : ℝ) :
    flatSplitHigh c δ x=1 ∨ flatSplitLow c δ x=1 := by
  rcases le_or_gt (c-δ/2) x with h | h
  · exact Or.inl (flatSplitHigh_eq_one hδ h)
  · exact Or.inr (flatSplitLow_eq_one hδ (by linarith))

lemma flatSplitAngle_low {c δ x : ℝ} (hδ : 0<δ) (hx : x≤c-δ/2) :
    flatSplitAngle c δ x=Real.pi/2 := by
  unfold flatSplitAngle
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
  ring

lemma flatSplitAngle_high {c δ x : ℝ} (hδ : 0<δ) (hx : c+δ/2≤x) :
    flatSplitAngle c δ x=0 := by
  unfold flatSplitAngle
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith))]
  ring

@[fun_prop] lemma contDiff_flatSplitHigh (c δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (flatSplitHigh c δ) := by
  unfold flatSplitHigh
  fun_prop

@[fun_prop] lemma contDiff_flatSplitLow (c δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (flatSplitLow c δ) := by
  unfold flatSplitLow
  fun_prop

@[fun_prop] lemma contDiff_flatSplitAngle (c δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (flatSplitAngle c δ) := by
  unfold flatSplitAngle
  fun_prop

lemma contDiff_flatSplitRotation (c δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (flatSplitRotation c δ) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [flatSplitRotation] <;>
    fun_prop

lemma flatSplitRotation_orthogonal (c δ x : ℝ) :
    flatSplitRotation c δ x*(flatSplitRotation c δ x).transpose=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flatSplitRotation,Matrix.mul_apply,Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq (flatSplitAngle c δ x)]

/-- Orthogonal conjugation of the diagonal list, with the
auxiliary weight retained. No count or rotation hypothesis is assumed. -/
theorem flatSplitRotation_conjugates {c δ : ℝ} (hδ : 0<δ) (b x : ℝ) :
    flatSplitRotation c δ x*flatSplitInput c δ b x*
      (flatSplitRotation c δ x).transpose=flatSplitOutput c δ b x := by
  rcases le_or_gt x (c-δ/2) with hx | hx
  · have hl := flatSplitLow_eq_one hδ (show x≤c+δ/2 by linarith)
    have ha := flatSplitAngle_low hδ hx
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [flatSplitRotation,flatSplitInput,flatSplitOutput,Matrix.mul_apply,
        Fin.sum_univ_two,ha,hl]
  · rcases le_or_gt (c+δ/2) x with hx' | hx'
    · have hh := flatSplitHigh_eq_one hδ (show c-δ/2≤x by linarith)
      have ha := flatSplitAngle_high hδ hx'
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [flatSplitRotation,flatSplitInput,flatSplitOutput,Matrix.mul_apply,
          Fin.sum_univ_two,ha,hh]
    · have hh := flatSplitHigh_eq_one hδ hx.le
      have hl := flatSplitLow_eq_one hδ hx'.le
      have htrig := Real.sin_sq_add_cos_sq (flatSplitAngle c δ x)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [flatSplitRotation,flatSplitInput,flatSplitOutput,Matrix.mul_apply,
          Fin.sum_univ_two,hh,hl] <;> nlinarith [sq_nonneg b]

lemma flatSplit_square_sum {c δ : ℝ} (hδ : 0<δ) (b x : ℝ) :
    b^2+(b*flatSplitHigh c δ x*flatSplitLow c δ x)^2 =
      (b*flatSplitHigh c δ x)^2+(b*flatSplitLow c δ x)^2 := by
  rcases flatSplit_plateau (c := c) hδ x with h | h <;> rw [h] <;> ring

/-- Inclusive free count with both copies and their multiplicity.
This is pointwise and holds for every real scalar multiplier q. -/
theorem flatSplit_inclusive_count {c δ : ℝ} (hδ : 0<δ) (b x q E : ℝ) :
    (if E≤q*b^2 then 1 else 0 : ℕ)+
      (if E≤q*(b*flatSplitHigh c δ x*flatSplitLow c δ x)^2 then 1 else 0) =
    (if E≤q*(b*flatSplitHigh c δ x)^2 then 1 else 0)+
      (if E≤q*(b*flatSplitLow c δ x)^2 then 1 else 0) := by
  rcases flatSplit_plateau (c := c) hδ x with h | h
  · simp [h]
  · simp [h,Nat.add_comm]

end HighDimPolya

end
end

/-! ## A rotation after adjoining one auxiliary input

The new coordinate is `none`; old coordinates are `some i`. The selected
old coordinate is the high output and the new coordinate is the low output.
This convention implements the manuscript’s finite iteration without dropping
an overlap input or replacing its orthogonal matrix by a chosen surrogate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def appendRotation (O : Matrix ι ι ℝ) : Matrix (Option ι) (Option ι) ℝ
  | none,none => 1
  | some i,some j => O i j
  | _,_ => 0

omit [DecidableEq ι] in
lemma appendRotation_mul (O P : Matrix ι ι ℝ) :
    appendRotation (O*P)=appendRotation O*appendRotation P := by
  ext i j
  cases i <;> cases j <;>
    simp [appendRotation,Matrix.mul_apply,Fintype.sum_option]

omit [Fintype ι] [DecidableEq ι] in
lemma appendRotation_transpose (O : Matrix ι ι ℝ) :
    appendRotation O.transpose=(appendRotation O).transpose := by
  ext i j
  cases i <;> cases j <;> rfl

omit [Fintype ι] in
lemma appendRotation_one :
    appendRotation (1 : Matrix ι ι ℝ)=1 := by
  ext i j
  cases i <;> cases j <;> simp [appendRotation,Matrix.one_apply]

lemma appendRotation_orthogonal (O : Matrix ι ι ℝ) (hO : O*O.transpose=1) :
    appendRotation O*(appendRotation O).transpose=1 := by
  rw [← appendRotation_transpose,← appendRotation_mul,hO,appendRotation_one]

def partitionGivens (k : ι) (c δ x : ℝ) : Matrix (Option ι) (Option ι) ℝ
  | none,none => Real.cos (flatSplitAngle c δ x)
  | none,some j => if j=k then -Real.sin (flatSplitAngle c δ x) else 0
  | some i,none => if i=k then Real.sin (flatSplitAngle c δ x) else 0
  | some i,some j =>
      if i=k then (if j=k then Real.cos (flatSplitAngle c δ x) else 0)
      else if i=j then 1 else 0

lemma partitionGivens_orthogonal (k : ι) (c δ x : ℝ) :
    partitionGivens k c δ x*(partitionGivens k c δ x).transpose=1 := by
  ext i j
  cases i with
  | none =>
    cases j with
    | none =>
      simp [partitionGivens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option]
      nlinarith [Real.sin_sq_add_cos_sq (flatSplitAngle c δ x)]
    | some j =>
      by_cases hj : j=k
      · subst j
        simp [partitionGivens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option]
        ring
      · simp [partitionGivens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,hj]
  | some i =>
    cases j with
    | none =>
      by_cases hi : i=k
      · subst i
        simp [partitionGivens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option]
        ring
      · simp [partitionGivens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,hi]
    | some j =>
      by_cases hi : i=k <;> by_cases hj : j=k
      · subst i; subst j
        simp [partitionGivens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option]
        nlinarith [Real.sin_sq_add_cos_sq (flatSplitAngle c δ x)]
      · subst i
        simp [partitionGivens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,hj,
          Ne.symm hj]
      · subst j
        simp [partitionGivens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,hi]
      · simp [partitionGivens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,
          hi,hj,Matrix.one_apply]

def appendWeights (b : ι → ℝ) (a : ℝ) : Option ι → ℝ
  | none => a
  | some i => b i

def splitOutputWeights (b : ι → ℝ) (k : ι) (c δ x : ℝ) : Option ι → ℝ
  | none => b k*flatSplitLow c δ x
  | some i => if i=k then b k*flatSplitHigh c δ x else b i

lemma appendRotation_diagonal (O : Matrix ι ι ℝ) (b : ι → ℝ) (a : ℝ) :
    appendRotation O*diagonal (fun i => appendWeights b a i^2)*
      (appendRotation O).transpose=
    fun i j => match i,j with
      | none,none => a^2
      | some i,some j => (O*diagonal (fun k => b k^2)*O.transpose) i j
      | _,_ => 0 := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  cases i <;> cases j <;>
    simp [appendRotation,appendWeights,Fintype.sum_option,Matrix.diagonal_apply]

lemma partitionGivens_diagonal_entry (b : ι → ℝ) (k : ι) (c δ x a : ℝ) :
    partitionGivens k c δ x*diagonal (fun i => appendWeights b a i^2)*
      (partitionGivens k c δ x).transpose=
    fun i j => match i,j with
      | none,none =>
          Real.cos (flatSplitAngle c δ x)^2*a^2+
            Real.sin (flatSplitAngle c δ x)^2*b k^2
      | none,some j => if j=k then
          Real.sin (flatSplitAngle c δ x)*Real.cos (flatSplitAngle c δ x)*
            (a^2-b k^2) else 0
      | some i,none => if i=k then
          Real.sin (flatSplitAngle c δ x)*Real.cos (flatSplitAngle c δ x)*
            (a^2-b k^2) else 0
      | some i,some j => if i=k then (if j=k then
          Real.sin (flatSplitAngle c δ x)^2*a^2+
            Real.cos (flatSplitAngle c δ x)^2*b k^2 else 0)
        else if i=j then b i^2 else 0 := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  cases i with
  | none =>
    cases j with
    | none =>
      simp [partitionGivens,appendWeights,Fintype.sum_option]
      ring
    | some j =>
      by_cases hj : j=k
      · subst j
        simp [partitionGivens,appendWeights,Fintype.sum_option]
        ring
      · simp [partitionGivens,appendWeights,Fintype.sum_option,hj,
          Matrix.diagonal_apply]
  | some i =>
    cases j with
    | none =>
      by_cases hi : i=k
      · subst i
        simp [partitionGivens,appendWeights,Fintype.sum_option]
        ring
      · simp [partitionGivens,appendWeights,Fintype.sum_option,hi]
    | some j =>
      by_cases hi : i=k <;> by_cases hj : j=k
      · subst i; subst j
        simp [partitionGivens,appendWeights,Fintype.sum_option]
        ring
      · subst i
        simp [partitionGivens,appendWeights,Fintype.sum_option,hj,
          Matrix.diagonal_apply]
      · subst j
        simp [partitionGivens,appendWeights,Fintype.sum_option,hi]
      · by_cases hij : i=j <;>
          simp [partitionGivens,appendWeights,Fintype.sum_option,hi,hj,
            Matrix.diagonal_apply,hij]

theorem partitionGivens_conjugates {c δ : ℝ} (hδ : 0<δ)
    (b : ι → ℝ) (k : ι) (x : ℝ) :
    partitionGivens k c δ x*
      diagonal (fun i => appendWeights b (b k*flatSplitHigh c δ x*flatSplitLow c δ x) i^2)*
      (partitionGivens k c δ x).transpose=
        diagonal (fun i => splitOutputWeights b k c δ x i^2) := by
  rw [partitionGivens_diagonal_entry]
  rcases le_or_gt x (c-δ/2) with hx | hx
  · have hl := flatSplitLow_eq_one hδ (show x≤c+δ/2 by linarith)
    have ha := flatSplitAngle_low hδ hx
    ext i j
    cases i <;> cases j <;>
      simp [splitOutputWeights,Matrix.diagonal_apply,ha,hl]; split_ifs <;> simp_all
  · rcases le_or_gt (c+δ/2) x with hx' | hx'
    · have hh := flatSplitHigh_eq_one hδ (show c-δ/2≤x by linarith)
      have ha := flatSplitAngle_high hδ hx'
      ext i j
      cases i <;> cases j <;>
        simp [splitOutputWeights,Matrix.diagonal_apply,ha,hh]; split_ifs <;> simp_all
    · have hh := flatSplitHigh_eq_one hδ hx.le
      have hl := flatSplitLow_eq_one hδ hx'.le
      ext i j
      cases i <;> cases j <;>
        simp [splitOutputWeights,Matrix.diagonal_apply,hh,hl] <;>
          (try split_ifs) <;> (try simp_all) <;>
            nlinarith [Real.sin_sq_add_cos_sq (flatSplitAngle c δ x)]

end HighDimPolya

end
end

/-! ## Finite count-preserving systems built by splits

Each constructor retains the old input list and appends precisely the
overlap input. The output list and orthogonal matrix are explicit. All
structural properties, including inclusive counts, are proved in the
constructor; none is a trace or counting estimate supplied by the caller.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false

structure FlatPartitionSystem (d : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  input : Ambient d → ι → ℝ
  output : Ambient d → ι → ℝ
  rotation : Ambient d → Matrix ι ι ℝ
  input_measurable : ∀ i,Measurable (fun ξ => input ξ i)
  output_measurable : ∀ i,Measurable (fun ξ => output ξ i)
  rotation_measurable : ∀ i j,Measurable (fun ξ => rotation ξ i j)
  input_bounds : ∀ ξ i,0 ≤ input ξ i ∧ input ξ i ≤ 1
  output_bounds : ∀ ξ i,0 ≤ output ξ i ∧ output ξ i ≤ 1
  orthogonal : ∀ ξ,rotation ξ*(rotation ξ).transpose=1
  conjugates : ∀ ξ,rotation ξ*diagonal (fun i => input ξ i^2)*
    (rotation ξ).transpose=diagonal (fun i => output ξ i^2)
  inclusive_count : ∀ ξ q E,
    (∑ i,if E≤q*input ξ i^2 then 1 else 0 : ℕ)=
      ∑ i,if E≤q*output ξ i^2 then 1 else 0

namespace FlatPartitionSystem
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def initial (d : ℕ) : FlatPartitionSystem d Unit where
  input := fun _ _ => 1
  output := fun _ _ => 1
  rotation := fun _ => 1
  input_measurable := fun _ => measurable_const
  output_measurable := fun _ => measurable_const
  rotation_measurable := fun _ _ => measurable_const
  input_bounds := fun _ _ => by norm_num
  output_bounds := fun _ _ => by norm_num
  orthogonal := fun _ => by simp
  conjugates := fun _ => by simp
  inclusive_count := fun _ _ _ => rfl

lemma splitOutputWeights_bounds (S : FlatPartitionSystem d ι) (k : ι)
    (c δ x : ℝ) (ξ : Ambient d) (i : Option ι) :
    0 ≤ splitOutputWeights (S.output ξ) k c δ x i ∧
      splitOutputWeights (S.output ξ) k c δ x i ≤ 1 := by
  have hb := S.output_bounds ξ k
  have hhigh := flatSplitHigh_bounds c δ x
  have hlow := flatSplitLow_bounds c δ x
  cases i with
  | none =>
    exact ⟨mul_nonneg hb.1 hlow.1,
      (mul_le_mul hb.2 hlow.2 hlow.1 (by norm_num)).trans_eq (by ring)⟩
  | some i =>
    by_cases hi : i=k
    · subst i
      simp only [splitOutputWeights,ite_true]
      exact ⟨mul_nonneg hb.1 hhigh.1,
        (mul_le_mul hb.2 hhigh.2 hhigh.1 (by norm_num)).trans_eq (by ring)⟩
    · simpa only [splitOutputWeights,ite_eq_right hi] using S.output_bounds ξ i

lemma split_count {c δ : ℝ} (hδ : 0<δ) (b : ι → ℝ) (k : ι) (x q E : ℝ) :
    (∑ i,if E≤q*(appendWeights b
      (b k*flatSplitHigh c δ x*flatSplitLow c δ x) i)^2 then 1 else 0 : ℕ)=
    ∑ i,if E≤q*(splitOutputWeights b k c δ x i)^2 then 1 else 0 := by
  let old : ι → ℕ := fun i => if E≤q*(b i)^2 then 1 else 0
  let new : ι → ℕ := fun i => if E≤q*(splitOutputWeights b k c δ x (some i))^2 then 1 else 0
  have herase : (∑ i ∈ Finset.univ.erase k,new i)=∑ i ∈ Finset.univ.erase k,old i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hik := (Finset.mem_erase.mp hi).1
    simp only [new,old,splitOutputWeights,ite_eq_right hik]
  have hsumold := Finset.sum_erase_add Finset.univ old (Finset.mem_univ k)
  have hsumnew := Finset.sum_erase_add Finset.univ new (Finset.mem_univ k)
  have hlocal := flatSplit_inclusive_count (c := c) hδ (b k) x q E
  simp only [Fintype.sum_option,appendWeights,splitOutputWeights]
  change (if E≤q*(b k*flatSplitHigh c δ x*flatSplitLow c δ x)^2 then 1 else 0)+
    (∑ i,old i)=
    (if E≤q*(b k*flatSplitLow c δ x)^2 then 1 else 0)+(∑ i,new i)
  rw [← hsumold,← hsumnew,herase]
  dsimp only [old,new,splitOutputWeights] at *
  simp only [ite_true] at *
  omega

def split (S : FlatPartitionSystem d ι) (k : ι) (c δ : ℝ) (hδ : 0<δ)
    (x : Ambient d → ℝ) (hx : Measurable x) : FlatPartitionSystem d (Option ι) where
  input := fun ξ => appendWeights (S.input ξ)
    (S.output ξ k*flatSplitHigh c δ (x ξ)*flatSplitLow c δ (x ξ))
  output := fun ξ => splitOutputWeights (S.output ξ) k c δ (x ξ)
  rotation := fun ξ => partitionGivens k c δ (x ξ)*appendRotation (S.rotation ξ)
  input_measurable := by
    intro i
    cases i with
    | none =>
      exact ((S.output_measurable k).mul
        ((contDiff_flatSplitHigh c δ (n := 1)).continuous.measurable.comp hx)).mul
          ((contDiff_flatSplitLow c δ (n := 1)).continuous.measurable.comp hx)
    | some i => exact S.input_measurable i
  output_measurable := by
    intro i
    cases i with
    | none =>
      exact (S.output_measurable k).mul
        ((contDiff_flatSplitLow c δ (n := 1)).continuous.measurable.comp hx)
    | some i =>
      by_cases hi : i=k
      · subst i
        simp only [splitOutputWeights,ite_true]
        exact (S.output_measurable k).mul
          ((contDiff_flatSplitHigh c δ (n := 1)).continuous.measurable.comp hx)
      · simpa only [splitOutputWeights,ite_eq_right hi] using S.output_measurable i
  rotation_measurable := by
    intro i j
    have hG (i j : Option ι) : Measurable (fun ξ => partitionGivens k c δ (x ξ) i j) := by
      have ha := ((contDiff_flatSplitAngle c δ (n := 1)).continuous.measurable.comp hx)
      cases i <;> cases j <;> simp only [partitionGivens] <;>
        (try split_ifs) <;> first | exact ha.cos | exact ha.sin | exact ha.sin.neg |
          exact measurable_const
    have hO (i j : Option ι) : Measurable (fun ξ => appendRotation (S.rotation ξ) i j) := by
      cases i <;> cases j <;> first | exact measurable_const | exact S.rotation_measurable _ _
    exact Finset.measurable_sum _ (fun a _ => (hG i a).mul (hO a j))
  input_bounds := by
    intro ξ i
    cases i with
    | none =>
      have hb := S.output_bounds ξ k
      have hh := flatSplitHigh_bounds c δ (x ξ)
      have hl := flatSplitLow_bounds c δ (x ξ)
      exact ⟨mul_nonneg (mul_nonneg hb.1 hh.1) hl.1,
        (mul_le_mul (mul_le_mul hb.2 hh.2 hh.1 (by norm_num))
          hl.2 hl.1 (by norm_num)).trans_eq (by ring)⟩
    | some i => exact S.input_bounds ξ i
  output_bounds := fun ξ i => S.splitOutputWeights_bounds k c δ (x ξ) ξ i
  orthogonal := by
    intro ξ
    rw [Matrix.transpose_mul]
    calc
      _=partitionGivens k c δ (x ξ)*
        (appendRotation (S.rotation ξ)*(appendRotation (S.rotation ξ)).transpose)*
          (partitionGivens k c δ (x ξ)).transpose := by simp only [Matrix.mul_assoc]
      _=1 := by rw [appendRotation_orthogonal _ (S.orthogonal ξ),Matrix.mul_one,
        partitionGivens_orthogonal]
  conjugates := by
    intro ξ
    let a := S.output ξ k*flatSplitHigh c δ (x ξ)*flatSplitLow c δ (x ξ)
    have hA : appendRotation (S.rotation ξ)*
        diagonal (fun i => appendWeights (S.input ξ) a i^2)*
          (appendRotation (S.rotation ξ)).transpose=
      diagonal (fun i => appendWeights (S.output ξ) a i^2) := by
      rw [appendRotation_diagonal]
      ext i j
      cases i <;> cases j <;> simp [S.conjugates ξ,Matrix.diagonal_apply,appendWeights]
    rw [Matrix.transpose_mul]
    calc
      _=partitionGivens k c δ (x ξ)*
        (appendRotation (S.rotation ξ)*
          diagonal (fun i => appendWeights (S.input ξ) a i^2)*
            (appendRotation (S.rotation ξ)).transpose)*
              (partitionGivens k c δ (x ξ)).transpose := by
                simp only [Matrix.mul_assoc,a]
      _=diagonal (fun i => splitOutputWeights (S.output ξ) k c δ (x ξ) i^2) := by
        rw [hA]
        exact partitionGivens_conjugates hδ _ _ _
  inclusive_count := by
    intro ξ q E
    simp only [Fintype.sum_option,appendWeights]
    rw [S.inclusive_count ξ q E]
    simpa only [Fintype.sum_option,appendWeights] using
      split_count (c := c) hδ (S.output ξ) k (x ξ) q E

@[simp] lemma split_output_high (S : FlatPartitionSystem d ι) (k : ι) (c δ : ℝ)
    (hδ : 0<δ) (x : Ambient d → ℝ) (hx : Measurable x) (ξ : Ambient d) :
    (S.split k c δ hδ x hx).output ξ (some k)=S.output ξ k*flatSplitHigh c δ (x ξ) := by
  simp [split,splitOutputWeights]

@[simp] lemma split_output_low (S : FlatPartitionSystem d ι) (k : ι) (c δ : ℝ)
    (hδ : 0<δ) (x : Ambient d → ℝ) (hx : Measurable x) (ξ : Ambient d) :
    (S.split k c δ hδ x hx).output ξ none=S.output ξ k*flatSplitLow c δ (x ξ) := rfl

end FlatPartitionSystem
end HighDimPolya

end
end

/-! ## Partition Gram Algebra -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Matrix
open scoped Classical ComplexConjugate InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : FlatPartitionSystem d ι)

theorem FlatPartitionSystem.weighted_columns (ξ : Ambient d) (j k : ι) :
    ∑ i, S.rotation ξ i j * S.output ξ i ^ 2 * S.rotation ξ i k =
      if j=k then S.input ξ j ^ 2 else 0 := by
  have h : (S.rotation ξ).transpose*S.rotation ξ=1 := mul_eq_one_comm.mp (S.orthogonal ξ)
  have he : (S.rotation ξ).transpose * diagonal (fun i => S.output ξ i ^ 2) * S.rotation ξ =
      diagonal (fun i => S.input ξ i ^ 2) := by
    rw [← S.conjugates ξ,← mul_assoc,← mul_assoc,h,one_mul,mul_assoc,h,mul_one]
  have hentry := congrArg (fun M : Matrix ι ι ℝ => M j k) he
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,ite_mul,mul_ite,
    zero_mul,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hentry

theorem FlatPartitionSystem.rotation_inner (ξ : Ambient d) (v w : ι → ℂ) :
    (∑ i, ((S.output ξ i:ℂ)^2) * conj (∑ j,(S.rotation ξ i j:ℂ)*v j) *
      (∑ k,(S.rotation ξ i k:ℂ)*w k)) =
      ∑ j,(S.input ξ j:ℂ)^2 * conj (v j) * w j := by
  simp only [map_sum,map_mul,Complex.conj_ofReal,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have h (k : ι) : (∑ i, (S.output ξ i:ℂ)^2*((S.rotation ξ i k:ℂ)*conj (v k))*
      ((S.rotation ξ i j:ℂ)*w j)) =
        (if k=j then (S.input ξ k:ℂ)^2 else 0)*conj (v k)*w j := by
    have he := congrArg Complex.ofReal (S.weighted_columns ξ k j)
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,apply_ite Complex.ofReal,
      Complex.ofReal_zero] at he
    rw [← he,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h]
  simp [ite_mul]

theorem partitionGram_scalar {q b u : ℝ} (_hq : 0≤q) (he : u*b^2=q)
    (c : ℝ) (v w : ℂ) :
    ⟪((b*c:ℝ):ℂ)*v,(u:ℂ)*(((b*c:ℝ):ℂ)*w)⟫_ℂ =
      (q:ℂ)*((c:ℂ)^2*conj v*w) := by
  rw [← he,RCLike.inner_apply']
  simp only [Complex.ofReal_mul,map_mul,Complex.conj_ofReal,Complex.ofReal_pow]
  ring

theorem partitionGram_scalar_sqrt {q : ℝ} (hq : 0≤q) (c : ℝ) (v w : ℂ) :
    ⟪((c*Real.sqrt q:ℝ):ℂ)*v,((c*Real.sqrt q:ℝ):ℂ)*w⟫_ℂ =
      (q:ℂ)*((c:ℂ)^2*conj v*w) := by
  simpa only [one_mul,Complex.ofReal_one,mul_comm (Real.sqrt q) c] using
    partitionGram_scalar (b := Real.sqrt q) (u := 1) hq (by rw [one_mul,Real.sq_sqrt hq]) c v w

end HighDimPolya

end
end
