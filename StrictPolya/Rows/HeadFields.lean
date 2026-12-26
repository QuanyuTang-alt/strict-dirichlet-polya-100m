/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.BaseKernel
public import StrictPolya.Rows.Energy
import Mathlib.Tactic

/-! # Correction fields on the full signed index set -/

/-! ## Two-endpoint identities for a single coordinate-plane rotation -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Matrix Real
variable {n : ℕ}

theorem givens_relative (j : Fin n) (x y : ℝ) :
    givens j x * (givens j y).transpose = givens j (x-y) := by
  ext i l
  cases i with
  | none =>
    cases l with
    | none =>
      simp [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,givens,Real.cos_sub]
    | some l =>
      by_cases hl : l = j
      · subst l
        simp [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,givens,Real.sin_sub]
        ring
      · simp [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,givens,hl]
  | some i =>
    cases l with
    | none =>
      by_cases hi : i = j
      · subst i
        simp [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,givens,Real.sin_sub]
        ring
      · simp [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,givens,hi]
    | some l =>
      by_cases hi : i = j <;> by_cases hl : l = j
      · subst i; subst l
        simp [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,givens,Real.cos_sub]
        ring
      · subst i
        simp [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,givens,hl]
      · subst l
        simp [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,givens,hi]
      · simp [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,givens,hi,hl]

theorem mul_givens_center (U : Matrix (Index n) (Index n) ℝ) (j : Fin n) (x : ℝ) (i : Index n) :
    (U * givens j x) i none = U i none * cos x + U i (some j) * sin x := by
  simp [Matrix.mul_apply,Fintype.sum_option,givens]

theorem mul_givens_step (U : Matrix (Index n) (Index n) ℝ) (j : Fin n) (x : ℝ) (i : Index n) :
    (U * givens j x) i (some j) = U i (some j) * cos x - U i none * sin x := by
  have he (k : Fin n) : givens j x (some k) (some j) = if k = j then cos x else 0 := by
    by_cases h : k = j <;> simp [givens,h]
  rw [Matrix.mul_apply,Fintype.sum_option]
  simp only [he,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [givens,sub_eq_add_neg,add_comm]

theorem mul_givens_other (U : Matrix (Index n) (Index n) ℝ) (j : Fin n) (x : ℝ)
    (i : Index n) (k : Fin n) (h : k ≠ j) :
    (U * givens j x) i (some k) = U i (some k) := by
  have he (l : Fin n) : givens j x (some l) (some k) = if l = k then 1 else 0 := by
    by_cases h' : l = j
    · subst l
      simp [givens,h,Ne.symm h]
    · simp [givens,h']
  rw [Matrix.mul_apply,Fintype.sum_option]
  simp only [he,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [givens,h]

theorem mul_givens_delta (U V : Matrix (Index n) (Index n) ℝ)
    (j : Fin n) (x : ℝ) (i l : Index n) :
    (U * givens j x * V.transpose) i l - (U * V.transpose) i l =
      sin x * (U i (some j) * V l none - U i none * V l (some j)) +
      (cos x - 1) * (U i none * V l none + U i (some j) * V l (some j)) := by
  rw [Matrix.mul_apply,Matrix.mul_apply (M := U) (N := V.transpose),← Finset.sum_sub_distrib,
    Fintype.sum_option,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [mul_givens_center,mul_givens_step,Matrix.transpose_apply,Matrix.transpose_apply]
    ring
  · intro k _ hkj
    rw [mul_givens_other U j x i k hkj,sub_self]

end StrictPolya.Rows
end
end

/-! ## Telescoping expansion of the two-endpoint rotation product -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Matrix Real
variable {d n : ℕ}

namespace Masks
variable (m : Masks d n) (ξ η : Ambient d)

/-- The product of the rotations strictly after the completed prefix of length k. -/
def suffix (k : ℕ) : Matrix (Index n) (Index n) ℝ := m.between ξ k n

theorem suffix_step (j : Fin n) :
    m.suffix ξ j.val = m.suffix ξ (j.val+1) * givens j (m.θ j ξ) := by
  have he := m.between_comp ξ (l := j.val) (u := n) (show j.val+1 ≤ n from j.isLt)
  rw [m.between_succ,m.between_self ξ j.isLt.le,mul_one] at he
  exact he.symm

theorem suffix_fixes (j : Fin n) (i : Index n) :
    m.suffix ξ (j.val+1) i (some j) = if i = some j then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Index n) (Index n) ℝ => M i (some j))
    (m.between_orthogonal ξ (show j.val+1 ≤ n from j.isLt) le_rfl)
  have he (k : Index n) :
      m.between ξ (j.val+1) n (some j) k = if some j = k then 1 else 0 :=
    m.between_fresh ξ j.isLt le_rfl j (.inl (Nat.lt_succ_self _)) k
  simpa only [suffix,Matrix.mul_apply,Matrix.transpose_apply,he,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.one_apply] using h

def relativeSuffix (k : ℕ) : Matrix (Index n) (Index n) ℝ :=
  m.suffix ξ k * (m.suffix η k).transpose

theorem relativeSuffix_zero :
    m.relativeSuffix ξ η 0 = rotationProduct m.system ξ η := by
  rw [relativeSuffix,suffix,suffix,between_zero,between_zero]
  rfl

theorem relativeSuffix_end : m.relativeSuffix ξ η n = 1 := by
  rw [relativeSuffix,suffix,suffix,between_self _ _ le_rfl,between_self _ _ le_rfl,transpose_one,mul_one]

theorem relativeSuffix_step (j : Fin n) :
    m.relativeSuffix ξ η j.val =
      m.suffix ξ (j.val+1) * givens j (m.θ j ξ - m.θ j η) * (m.suffix η (j.val+1)).transpose := by
  rw [relativeSuffix,m.suffix_step,m.suffix_step η,transpose_mul,mul_assoc,
    ← mul_assoc (givens j _),givens_relative,mul_assoc]

def rotationIncrement (j : Fin n) (i l : Index n) : ℝ :=
  let x := m.θ j ξ - m.θ j η
  let a := m.outgoing ξ (j.val+1) i
  let b := m.outgoing η (j.val+1) l
  let e := if i = some j then (1:ℝ) else 0
  let g := if l = some j then (1:ℝ) else 0
  sin x * (e*b-a*g) + (cos x - 1) * (a*b+e*g)

theorem rotationIncrement_eq (j : Fin n) (i l : Index n) :
    m.rotationIncrement ξ η j i l =
      m.relativeSuffix ξ η j.val i l - m.relativeSuffix ξ η (j.val+1) i l := by
  rw [relativeSuffix_step,relativeSuffix,mul_givens_delta,suffix_fixes,suffix_fixes]
  rfl

theorem telescope (i l : Index n) :
    ∑ j, m.rotationIncrement ξ η j i l =
      rotationProduct m.system ξ η i l - if i = l then 1 else 0 := by
  let F := fun k => m.relativeSuffix ξ η k i l
  have h (q : ℕ) : ∑ k ∈ Finset.range q, (F k - F (k+1)) = F 0 - F q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ,ih]
      ring
  simp_rw [rotationIncrement_eq]
  rw [Fin.sum_univ_eq_sum_range (fun k => m.relativeSuffix ξ η k i l -
    m.relativeSuffix ξ η (k+1) i l),h]
  dsimp only [F]
  rw [relativeSuffix_zero,relativeSuffix_end,Matrix.one_apply]

end Masks

end StrictPolya.Rows
end
end

/-! ## Sine and cosine entries on the ordered head -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real

namespace Masks
variable {d n : ℕ} (m : Masks d n) (ξ η : Ambient d)

/-- The central channel through stages `l ≤ j < k`. -/
def centralProduct (l k : ℕ) : ℝ :=
  ∏ j : Fin n with l ≤ j.val ∧ j.val < k, cos (m.θ j ξ)

theorem between_center {l k : ℕ} (hl : l ≤ k) (hk : k ≤ n) :
    m.between ξ l k none none = m.centralProduct ξ l k := by
  induction k, hl using Nat.le_induction with
  | base =>
    rw [between_self _ _ hk]
    simp [centralProduct,show ∀ a : ℕ, (l ≤ a ∧ a < l) = False from by intro a; simp]
  | succ k h ih =>
    let j : Fin n := ⟨k,hk⟩
    have hs :
        (Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < k + 1)) =
          insert j (Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < k)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_univ,true_and,Fin.ext_iff,j]
      omega
    rw [m.between_center_succ ξ j h,ih (Nat.le_of_succ_le hk)]
    unfold centralProduct
    rw [hs,Finset.prod_insert (by simp [j])]

theorem outgoing_product {l : ℕ} (i : Fin n) (hl : l ≤ i.val) :
    m.outgoing ξ l (some i) = sin (m.θ i ξ) * m.centralProduct ξ l i.val := by
  rw [m.outgoing_step ξ i hl,m.between_center ξ hl i.isLt.le]

theorem rotationIncrement_ordered (j i l : Fin n) (hil : i < l) :
    m.rotationIncrement ξ η j (some i) (some l) =
      (if i = j then sin (m.θ j ξ - m.θ j η) * m.outgoing η (j.val+1) (some l) else 0) +
      if j < i then (cos (m.θ j ξ - m.θ j η) - 1) *
        (m.outgoing ξ (j.val+1) (some i) * m.outgoing η (j.val+1) (some l)) else 0 := by
  unfold rotationIncrement
  rcases lt_trichotomy j i with h|h|h
  · simp [h,h.ne', (h.trans hil).ne']
  · subst j
    simp [hil.ne',m.outgoing_zero ξ i.isLt i (Nat.lt_succ_self _)]
  · simp [h.ne,h.not_gt,m.outgoing_zero ξ j.isLt i (Nat.lt_succ_of_le h.le)]

/-- On two distinct ordered rows the only possible varying steps are the first
    output itself (sine) and the strictly earlier steps (cosine). -/
theorem rotationProduct_ordered (i l : Fin n) (hil : i < l) :
    rotationProduct m.system ξ η (some i) (some l) =
      sin (m.θ i ξ - m.θ i η) * m.outgoing η (i.val+1) (some l) +
      ∑ j : Fin n with j < i, (cos (m.θ j ξ - m.θ j η) - 1) *
        (m.outgoing ξ (j.val+1) (some i) * m.outgoing η (j.val+1) (some l)) := by
  have h := m.telescope ξ η (some i) (some l)
  simp only [Option.some.injEq,ite_eq_right hil.ne,sub_zero,m.rotationIncrement_ordered ξ η _ i l hil,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at h
  rw [h.symm,Finset.sum_filter]

end Masks

end StrictPolya.Rows
end
end

/-! ## Head Fields -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

variable {d : ℕ}

def angle (j : Fin (4*d)) (ξ : Ambient d) : ℝ := (masks d).θ j ξ
def channel (j i : Fin (4*d)) (ξ : Ambient d) : ℝ :=
  (masks d).outgoing ξ (j.val+1) (some i)
def central (i : Fin (4*d)) (ξ : Ambient d) : ℝ :=
  (system d).rotation ξ (some i) none

theorem channel_zero {j i : Fin (4*d)} (hi : i ≤ j) (ξ : Ambient d) :
    channel j i ξ = 0 :=
  (masks d).outgoing_zero ξ j.isLt i (Nat.lt_succ_of_le hi)

theorem channel_bound (j i : Fin (4*d)) (ξ : Ambient d) : |channel j i ξ| ≤ 1 :=
  (masks d).outgoing_bound ξ j.isLt _

theorem channel_eq {j i : Fin (4*d)} (hi : j < i) (ξ : Ambient d) :
    channel j i ξ = sin (angle i ξ) * (masks d).centralProduct ξ (j.val+1) i.val :=
  (masks d).outgoing_product ξ i hi

theorem central_eq (i : Fin (4*d)) (ξ : Ambient d) :
    central i ξ = sin (angle i ξ) * (masks d).centralProduct ξ 0 i.val := by
  rw [central,system,← Masks.outgoing_central,Masks.outgoing_product _ _ _ (Nat.zero_le _)]
  rfl

def headGate (j i : Fin (4*d)) (ξ : Ambient d) : ℝ :=
  if i.val < 100 then gate (axis j) ξ else 0

def bandCos (j : Fin (4*d)) (ξ : Ambient d) : ℝ :=
  if signedCoord j ξ ∈ Icc 0.83 0.920001 then cos (angle j ξ) else 0

def bandSin (j : Fin (4*d)) (ξ : Ambient d) : ℝ :=
  if signedCoord j ξ ∈ Icc 0.830001 0.920002 then sin (angle j ξ) else 0

def headField (j i : Fin (4*d)) (ξ : Ambient d) : ℝ :=
  turnRate * headGate j i ξ *
    ((if i = j then bandCos j ξ else 0) - bandSin j ξ * channel j i ξ)

theorem headField_diagonal (j : Fin (4*d)) (ξ : Ambient d) :
    headField j j ξ = turnRate * headGate j j ξ * bandCos j ξ := by
  simp [headField,channel_zero le_rfl]

theorem headField_later {j i : Fin (4*d)} (hi : j < i) (ξ : Ambient d) :
    headField j i ξ = -(turnRate * headGate j i ξ * bandSin j ξ * channel j i ξ) := by
  rw [headField,ite_eq_right hi.ne']
  ring

theorem headField_earlier {j i : Fin (4*d)} (hi : i < j) (ξ : Ambient d) :
    headField j i ξ = 0 := by simp [headField,hi.ne,channel_zero hi.le]

theorem headField_large {j i : Fin (4*d)} (hi : 100 ≤ i.val) (ξ : Ambient d) :
    headField j i ξ = 0 := by simp [headField,headGate,hi.not_gt]

variable (hd : 100000000 ≤ d)

theorem headField_step (j i : Step) (ξ : Ambient d) :
    headField (step hd j) (step hd i) ξ = fieldEntry hd j i ξ := by
  simp only [headField,fieldEntry,headGate,ite_eq_left (show (step hd i).val < 100 from i.isLt),
    (step_injective hd).eq_iff]
  rfl

theorem rowAction_eq (i : Fin (4*d)) (ξ v : Ambient d) :
    rowAction hd (fields hd) (some i) ξ v = ∑ j, headField j i ξ * signedCoord j v := by
  by_cases hi : i.val < 100
  · let k : Step := ⟨i.val,hi⟩
    have hk : i = step hd k := rfl
    rw [hk,show some (step hd k) = row hd k from rfl,rowAction_row,fieldAction]
    apply Fintype.sum_of_injective (step hd) (step_injective hd)
    · intro j hj
      have hge : 100 ≤ j.val := le_of_not_gt fun h => hj ⟨⟨j.val,h⟩,rfl⟩
      have hgt : step hd k < j := Nat.lt_of_lt_of_le hi hge
      rw [headField_earlier hgt,zero_mul]
    · intro j
      rw [fields_apply,headField_step]
  · have hn : some i ∉ Set.range (row hd) := by
      rintro ⟨j,hj⟩
      have he : step hd j = i := Option.some.inj hj
      exact hi (he ▸ show (step hd j).val < 100 from j.isLt)
    simp [rowAction_other hd (fields hd) hn,headField_large (le_of_not_gt hi)]

end StrictPolya.Rows
end
end
