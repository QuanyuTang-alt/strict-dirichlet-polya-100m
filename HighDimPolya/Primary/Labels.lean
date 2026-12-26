/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Primary.Tree
import Mathlib.Tactic

/-! # Global labels, buffers and overlaps -/

/-! ## Exhaustive labels on the one primary program

An output ray code `(n, false)` is the buffer produced by cut pair `n`.
The code `(n, true)` is main band `n` for `n < count`, and is the terminal
tail for `n = count`. Internal nodes use the cut index and the upper/lower
member of its pair. The coordinate index is its position in the common
order, even if the supplied coordinate list has repetitions.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev PrimaryGlobalLabel := (ℕ × Bool) × (ℕ × Bool)

def primaryRayBandsLeafCode {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ) :
    (start count : ℕ) → (primaryRayBandsTree i σ ρ hρ start count).Leaf → ℕ × Bool
  | start,0,_ => (start,true)
  | start,count+1,.inl (.inl j) => primaryRayBandsLeafCode i σ ρ hρ (start+1) count j
  | start,_+1,.inl (.inr _) => (start+1,false)
  | start,_+1,.inr _ => (start,true)

def primaryRayEntryLeafCode {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (count : ℕ) (next : FlatCutTree d) :
    (primaryRayEntryTree i σ ρ hρ count next).Leaf → Sum (ℕ × Bool) next.Leaf
  | .inl (.inl j) => .inl (primaryRayBandsLeafCode i σ ρ hρ 0 count j)
  | .inl (.inr _) => .inl (0,false)
  | .inr j => .inr j

def primaryRayBandsNodeCode {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ) :
    (start count : ℕ) → (primaryRayBandsTree i σ ρ hρ start count).Node → ℕ × Bool
  | start,_+1,.inl _ => (start+1,false)
  | start,_+1,.inr (.inl (.inl _)) => (start+1,true)
  | start,count+1,.inr (.inl (.inr (.inl j))) =>
      primaryRayBandsNodeCode i σ ρ hρ (start+1) count j

def primaryRayEntryNodeCode {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (count : ℕ) (next : FlatCutTree d) :
    (primaryRayEntryTree i σ ρ hρ count next).Node → Sum (ℕ × Bool) next.Node
  | .inl _ => .inl (0,false)
  | .inr (.inl (.inl _)) => .inl (0,true)
  | .inr (.inl (.inr (.inl j))) =>
      .inl (primaryRayBandsNodeCode i σ ρ hρ 0 count j)
  | .inr (.inr j) => .inr j

def primaryGlobalLeafCode {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (offset : ℕ) :
    (primaryGlobalFlatTree coords count ρ hρ).Leaf → Option PrimaryGlobalLabel :=
  match coords with
  | [] => fun _ => none
  | i::coords => fun j =>
      match primaryRayEntryLeafCode i 1 ρ hρ count
          (primaryRayEntryTree i (-1) ρ hρ count (primaryGlobalFlatTree coords count ρ hρ)) j with
      | .inl p => some ((offset,true),p)
      | .inr j =>
        match primaryRayEntryLeafCode i (-1) ρ hρ count
            (primaryGlobalFlatTree coords count ρ hρ) j with
        | .inl p => some ((offset,false),p)
        | .inr j => primaryGlobalLeafCode coords count ρ hρ (offset+1) j

def primaryGlobalNodeCode {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (offset : ℕ) :
    (primaryGlobalFlatTree coords count ρ hρ).Node → PrimaryGlobalLabel :=
  match coords with
  | [] => fun j => j.elim
  | i::coords => fun j =>
      match primaryRayEntryNodeCode i 1 ρ hρ count
          (primaryRayEntryTree i (-1) ρ hρ count (primaryGlobalFlatTree coords count ρ hρ)) j with
      | .inl p => ((offset,true),p)
      | .inr j =>
        match primaryRayEntryNodeCode i (-1) ρ hρ count
            (primaryGlobalFlatTree coords count ρ hρ) j with
        | .inl p => ((offset,false),p)
        | .inr j => primaryGlobalNodeCode coords count ρ hρ (offset+1) j

section Sums
variable {A : Type*} [AddCommMonoid A]

theorem primaryRayBandsLeafCode_sum {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (start count : ℕ) (f : ℕ × Bool → A) :
    (∑ j,f (primaryRayBandsLeafCode i σ ρ hρ start count j))=
      f (start+count,true)+∑ k ∈ Finset.range count,
        (f (start+k,true)+f (start+k+1,false)) := by
  induction count generalizing start with
  | zero => simp [primaryRayBandsTree,FlatCutTree.Leaf,primaryRayBandsLeafCode]
  | succ count ih =>
    simp only [primaryRayBandsTree,FlatCutTree.Leaf,Fintype.sum_sum_type,
      Fintype.sum_unique,primaryRayBandsLeafCode]
    rw [ih,Finset.sum_range_succ']
    simp [Nat.add_left_comm,Nat.add_comm]
    abel

theorem primaryRayEntryLeafCode_sum {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (count : ℕ) (next : FlatCutTree d) (f : Sum (ℕ × Bool) next.Leaf → A) :
    (∑ j,f (primaryRayEntryLeafCode i σ ρ hρ count next j))=
      (∑ n ∈ Finset.range (count+1),(f (.inl (n,true))+f (.inl (n,false))))+
        ∑ j : next.Leaf,f (.inr j) := by
  simp only [primaryRayEntryTree,FlatCutTree.Leaf,Fintype.sum_sum_type,
    Fintype.sum_unique,primaryRayEntryLeafCode]
  rw [primaryRayBandsLeafCode_sum i σ ρ hρ 0 count (fun p => f (.inl p))]
  simp only [zero_add,Finset.sum_add_distrib]
  rw [Finset.sum_range_succ,Finset.sum_range_succ']
  abel

theorem primaryRayBandsNodeCode_sum {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (start count : ℕ) (f : ℕ × Bool → A) :
    (∑ j,f (primaryRayBandsNodeCode i σ ρ hρ start count j))=
      ∑ k ∈ Finset.range count,(f (start+k+1,false)+f (start+k+1,true)) := by
  induction count generalizing start with
  | zero => simp [primaryRayBandsTree,FlatCutTree.Node]
  | succ count ih =>
    simp only [primaryRayBandsTree,FlatCutTree.Node,Fintype.sum_sum_type,
      Fintype.sum_unique,Fintype.sum_empty,primaryRayBandsNodeCode,add_zero]
    rw [ih,Finset.sum_range_succ']
    simp [Nat.add_left_comm,Nat.add_comm]
    abel

theorem primaryRayEntryNodeCode_sum {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (count : ℕ) (next : FlatCutTree d) (f : Sum (ℕ × Bool) next.Node → A) :
    (∑ j,f (primaryRayEntryNodeCode i σ ρ hρ count next j))=
      (∑ n ∈ Finset.range (count+1),(f (.inl (n,true))+f (.inl (n,false))))+
        ∑ j : next.Node,f (.inr j) := by
  simp only [primaryRayEntryTree,FlatCutTree.Node,Fintype.sum_sum_type,
    Fintype.sum_unique,Fintype.sum_empty,primaryRayEntryNodeCode,add_zero]
  rw [primaryRayBandsNodeCode_sum i σ ρ hρ 0 count (fun p => f (.inl p)),
    Finset.sum_range_succ']
  simp only [zero_add,Finset.sum_add_distrib]
  abel

def primaryGlobalLabelSum (f : PrimaryGlobalLabel → A) (j count : ℕ) :=
  ∑ n ∈ Finset.range (count+1),
    (f ((j,true),(n,true))+f ((j,true),(n,false))+
      (f ((j,false),(n,true))+f ((j,false),(n,false))))

theorem primaryGlobalLeafCode_sum {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (offset : ℕ) (f : Option PrimaryGlobalLabel → A) :
    (∑ j,f (primaryGlobalLeafCode coords count ρ hρ offset j))=
      f none+∑ j ∈ Finset.range coords.length,
        primaryGlobalLabelSum (fun p => f (some p)) (offset+j) count := by
  induction coords generalizing offset with
  | nil => simp [primaryGlobalFlatTree,FlatCutTree.Leaf,primaryGlobalLeafCode]
  | cons i coords ih =>
    rw [show (∑ j,f (primaryGlobalLeafCode (i::coords) count ρ hρ offset j))=_
      from primaryRayEntryLeafCode_sum i 1 ρ hρ count
        (primaryRayEntryTree i (-1) ρ hρ count (primaryGlobalFlatTree coords count ρ hρ))
        (fun x => f (match x with
          | .inl p => some ((offset,true),p)
          | .inr j => match primaryRayEntryLeafCode i (-1) ρ hρ count
              (primaryGlobalFlatTree coords count ρ hρ) j with
            | .inl p => some ((offset,false),p)
            | .inr j => primaryGlobalLeafCode coords count ρ hρ (offset+1) j))]
    dsimp only
    rw [primaryRayEntryLeafCode_sum i (-1) ρ hρ count
      (primaryGlobalFlatTree coords count ρ hρ) (fun x => f (match x with
        | .inl p => some ((offset,false),p)
        | .inr j => primaryGlobalLeafCode coords count ρ hρ (offset+1) j))]
    dsimp only
    rw [ih (offset+1)]
    rw [List.length_cons]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.add_left_comm,Nat.add_comm,primaryGlobalLabelSum,
      Finset.sum_add_distrib]
    abel_nf

theorem primaryGlobalNodeCode_sum {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (offset : ℕ) (f : PrimaryGlobalLabel → A) :
    (∑ j,f (primaryGlobalNodeCode coords count ρ hρ offset j))=
      ∑ j ∈ Finset.range coords.length,primaryGlobalLabelSum f (offset+j) count := by
  induction coords generalizing offset with
  | nil => simp [primaryGlobalFlatTree,FlatCutTree.Node]
  | cons i coords ih =>
    rw [show (∑ j,f (primaryGlobalNodeCode (i::coords) count ρ hρ offset j))=_
      from primaryRayEntryNodeCode_sum i 1 ρ hρ count
        (primaryRayEntryTree i (-1) ρ hρ count (primaryGlobalFlatTree coords count ρ hρ))
        (fun x => f (match x with
          | .inl p => ((offset,true),p)
          | .inr j => match primaryRayEntryNodeCode i (-1) ρ hρ count
              (primaryGlobalFlatTree coords count ρ hρ) j with
            | .inl p => ((offset,false),p)
            | .inr j => primaryGlobalNodeCode coords count ρ hρ (offset+1) j))]
    dsimp only
    rw [primaryRayEntryNodeCode_sum i (-1) ρ hρ count
      (primaryGlobalFlatTree coords count ρ hρ) (fun x => f (match x with
        | .inl p => ((offset,false),p)
        | .inr j => primaryGlobalNodeCode coords count ρ hρ (offset+1) j))]
    dsimp only
    rw [ih (offset+1)]
    rw [List.length_cons]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.add_left_comm,Nat.add_comm,primaryGlobalLabelSum,
      Finset.sum_add_distrib]
    abel_nf

end Sums

end HighDimPolya

end
end

/-! ## Bounded primary multiplicities and summable label costs

Both label maps below are on the rows of the evaluated common
program. The input map retains the original scalar input separately
from all appended overlaps.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primaryGlobalOutputLabel {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) :
    FlatPartitionIndex (primaryGlobalFlatTree coords count ρ hρ).fromOne.length →
      Option PrimaryGlobalLabel :=
  fun i => primaryGlobalLeafCode coords count ρ hρ 0
    ((primaryGlobalFlatTree coords count ρ hρ).outputEquiv.symm i)

def primaryGlobalInputLabel {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) :
    FlatPartitionIndex (primaryGlobalFlatTree coords count ρ hρ).fromOne.length →
      Option PrimaryGlobalLabel :=
  fun i => match ((primaryGlobalFlatTree coords count ρ hρ).inputEquiv .initial ()).symm i with
    | .inl _ => none
    | .inr j => some (primaryGlobalNodeCode coords count ρ hρ 0 j)

theorem primaryGlobalOutputLabel_sum {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) {A : Type*} [AddCommMonoid A]
    (f : Option PrimaryGlobalLabel → A) :
    (∑ i,f (primaryGlobalOutputLabel coords count ρ hρ i))=
      f none+∑ j ∈ Finset.range coords.length,primaryGlobalLabelSum (fun p => f (some p)) j count := by
  rw [← (primaryGlobalFlatTree coords count ρ hρ).outputEquiv.sum_comp
    (fun i => f (primaryGlobalOutputLabel coords count ρ hρ i))]
  simp only [primaryGlobalOutputLabel,Equiv.symm_apply_apply]
  simpa only [zero_add] using primaryGlobalLeafCode_sum coords count ρ hρ 0 f

theorem primaryGlobalInputLabel_sum {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) {A : Type*} [AddCommMonoid A]
    (f : Option PrimaryGlobalLabel → A) :
    (∑ i,f (primaryGlobalInputLabel coords count ρ hρ i))=
      f none+∑ j ∈ Finset.range coords.length,primaryGlobalLabelSum (fun p => f (some p)) j count := by
  dsimp only [FlatCutTree.fromOne] at *
  rw [← ((primaryGlobalFlatTree coords count ρ hρ).inputEquiv .initial ()).sum_comp
    (fun i => f (primaryGlobalInputLabel coords count ρ hρ i))]
  simp only [primaryGlobalInputLabel,Equiv.symm_apply_apply,Fintype.sum_sum_type]
  simp only [FlatPartitionIndex,Fintype.sum_unique]
  rw [primaryGlobalNodeCode_sum coords count ρ hρ 0 (fun p => f (some p))]
  simp only [zero_add]

theorem primaryGlobalLabelSum_fiber (D count j n : ℕ) (σ b : Bool) :
    (∑ k ∈ Finset.range D,primaryGlobalLabelSum
      (fun p => if p=((j,σ),(n,b)) then 1 else 0 : PrimaryGlobalLabel → ℕ) k count)=
      if j<D ∧ n≤count then 1 else 0 := by
  cases σ <;> cases b <;>
    simp [primaryGlobalLabelSum,Prod.ext_iff,ite_and]

theorem primaryGlobalOutputLabel_fiber {d : ℕ} (coords : List (Fin d)) (count j n : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (σ b : Bool) :
    (∑ i,if primaryGlobalOutputLabel coords count ρ hρ i=some ((j,σ),(n,b))
      then 1 else 0 : ℕ)=if j<coords.length ∧ n≤count then 1 else 0 := by
  rw [primaryGlobalOutputLabel_sum coords count ρ hρ
    (fun p => if p=some ((j,σ),(n,b)) then 1 else 0 : Option PrimaryGlobalLabel → ℕ)]
  simpa using
    primaryGlobalLabelSum_fiber coords.length count j n σ b

theorem primaryGlobalInputLabel_fiber {d : ℕ} (coords : List (Fin d)) (count j n : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (σ b : Bool) :
    (∑ i,if primaryGlobalInputLabel coords count ρ hρ i=some ((j,σ),(n,b))
      then 1 else 0 : ℕ)=if j<coords.length ∧ n≤count then 1 else 0 := by
  rw [primaryGlobalInputLabel_sum coords count ρ hρ
    (fun p => if p=some ((j,σ),(n,b)) then 1 else 0 : Option PrimaryGlobalLabel → ℕ)]
  simpa using
    primaryGlobalLabelSum_fiber coords.length count j n σ b

/-- Two output types and the two original overlap inputs per signed cut
index. This is a bound on the two lists, independent of dimension. -/
theorem primaryGlobal_joint_multiplicity {d : ℕ} (coords : List (Fin d)) (count j n : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (σ : Bool) :
    (∑ b : Bool,(∑ i,if primaryGlobalOutputLabel coords count ρ hρ i=some ((j,σ),(n,b))
      then 1 else 0 : ℕ))+
    (∑ b : Bool,(∑ i,if primaryGlobalInputLabel coords count ρ hρ i=some ((j,σ),(n,b))
      then 1 else 0 : ℕ))≤4 := by
  simp only [primaryGlobalOutputLabel_fiber,primaryGlobalInputLabel_fiber]
  by_cases h : j<coords.length ∧ n≤count <;> simp [h]

def primaryPolynomialLabelMass (c : ℝ) (A j n : ℕ) : ℝ :=
  (1+(j:ℝ)+(n:ℝ))^A*Real.exp (-c*(j:ℝ)-c*(n:ℝ)^2)

lemma primaryPolynomialLabelMass_nonneg (c : ℝ) (A j n : ℕ) :
    0≤primaryPolynomialLabelMass c A j n := by
  unfold primaryPolynomialLabelMass
  positivity

lemma primaryPolynomialLabelMass_product_le {c : ℝ} (hc : 0<c) (A j n : ℕ) :
    primaryPolynomialLabelMass c A j n ≤
      ((1+(j:ℝ))^A*Real.exp (-c*(j:ℝ)))*
        ((1+(n:ℝ))^A*Real.exp (-c*(n:ℝ))) := by
  have hn : (n:ℝ)≤(n:ℝ)^2 := by
    exact_mod_cast (show n≤n^2 by nlinarith)
  have hp : (1+(j:ℝ)+(n:ℝ))^A≤((1+(j:ℝ))*(1+(n:ℝ)))^A := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ)≤j) (Nat.cast_nonneg n : (0:ℝ)≤n)]
  have he : Real.exp (-c*(j:ℝ)-c*(n:ℝ)^2) ≤
      Real.exp (-c*(j:ℝ))*Real.exp (-c*(n:ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  exact (mul_le_mul hp he (Real.exp_pos _).le (by positivity)).trans_eq (by
    rw [mul_pow]; ring)

lemma summable_primaryPolynomialCoordinate {c : ℝ} (hc : 0<c) (A : ℕ) :
    Summable (fun j : ℕ => (1+(j:ℝ))^A*Real.exp (-c*(j:ℝ))) := by
  have h := (Real.summable_pow_mul_exp_neg_nat_mul A hc).comp_injective Nat.succ_injective
  convert h.mul_left (Real.exp c) using 1
  ext j
  simp only [Function.comp_apply,Nat.cast_succ]
  rw [mul_left_comm (Real.exp c) ((j+1:ℝ)^A),← Real.exp_add]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

theorem summable_primaryPolynomialLabelMass {c : ℝ} (hc : 0<c) (A : ℕ) :
    Summable (fun p : ℕ × ℕ => primaryPolynomialLabelMass c A p.1 p.2) := by
  have h := summable_primaryPolynomialCoordinate hc A
  have hp := h.mul_of_nonneg h (fun _ => by positivity) (fun _ => by positivity)
  exact hp.of_nonneg_of_le (fun p => primaryPolynomialLabelMass_nonneg _ _ _ _)
    (fun p => primaryPolynomialLabelMass_product_le hc A p.1 p.2)

def primaryPolynomialTotalMass (c : ℝ) (A : ℕ) : ℝ :=
  ∑' p : ℕ × ℕ,primaryPolynomialLabelMass c A p.1 p.2

theorem primaryPolynomialLabelMass_rectangle_le {c : ℝ} (hc : 0<c) (A D count : ℕ) :
    (∑ j ∈ Finset.range D,∑ n ∈ Finset.range (count+1),primaryPolynomialLabelMass c A j n)≤
      primaryPolynomialTotalMass c A := by
  rw [← Finset.sum_product']
  exact (summable_primaryPolynomialLabelMass hc A).sum_le_tsum _
    (fun p _ => primaryPolynomialLabelMass_nonneg _ _ _ _)

def primaryPolynomialRowLabelMass (c : ℝ) (A : ℕ) : Option PrimaryGlobalLabel → ℝ
  | none => 0
  | some p => primaryPolynomialLabelMass c A p.1.1 p.2.1

theorem primaryGlobalOutputLabel_weighted_bound {d : ℕ} (coords : List (Fin d)) (count A : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) {c : ℝ} (hc : 0<c) :
    (∑ i,primaryPolynomialRowLabelMass c A (primaryGlobalOutputLabel coords count ρ hρ i))≤
      4*primaryPolynomialTotalMass c A := by
  rw [primaryGlobalOutputLabel_sum coords count ρ hρ (primaryPolynomialRowLabelMass c A)]
  simp only [primaryPolynomialRowLabelMass,zero_add,primaryGlobalLabelSum]
  have heq : (∑ j ∈ Finset.range coords.length,
      ∑ n ∈ Finset.range (count+1),
        (primaryPolynomialLabelMass c A j n+primaryPolynomialLabelMass c A j n+
          (primaryPolynomialLabelMass c A j n+primaryPolynomialLabelMass c A j n)))=
      4*(∑ j ∈ Finset.range coords.length,
        ∑ n ∈ Finset.range (count+1),primaryPolynomialLabelMass c A j n) := by
    simp only [Finset.sum_add_distrib]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (primaryPolynomialLabelMass_rectangle_le hc A coords.length count) (by norm_num)

theorem primaryGlobalInputLabel_weighted_bound {d : ℕ} (coords : List (Fin d)) (count A : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) {c : ℝ} (hc : 0<c) :
    (∑ i,primaryPolynomialRowLabelMass c A (primaryGlobalInputLabel coords count ρ hρ i))≤
      4*primaryPolynomialTotalMass c A := by
  have h := primaryGlobalOutputLabel_weighted_bound coords count A ρ hρ hc
  rw [primaryGlobalInputLabel_sum coords count ρ hρ (primaryPolynomialRowLabelMass c A)]
  rw [primaryGlobalOutputLabel_sum coords count ρ hρ (primaryPolynomialRowLabelMass c A)] at h
  exact h

end HighDimPolya

end
end

/-! ## Uniform bounds for primary tails with polynomial weights

The bounds for the common lists are uniform in the number of coordinates
and pairs of band cuts. The central region has its own geometric estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Filter
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primaryPolynomialTailTerm (c : ℝ) (A J : ℕ) (p : ℕ × ℕ) : ℝ :=
  if J<p.1 ∨ J<p.2 then primaryPolynomialLabelMass c A p.1 p.2 else 0

lemma primaryPolynomialTailTerm_nonneg (c : ℝ) (A J : ℕ) (p : ℕ × ℕ) :
    0≤primaryPolynomialTailTerm c A J p := by
  unfold primaryPolynomialTailTerm
  split_ifs
  · exact primaryPolynomialLabelMass_nonneg _ _ _ _
  · rfl

lemma primaryPolynomialTailTerm_le (c : ℝ) (A J : ℕ) (p : ℕ × ℕ) :
    primaryPolynomialTailTerm c A J p≤primaryPolynomialLabelMass c A p.1 p.2 := by
  unfold primaryPolynomialTailTerm
  split_ifs
  · rfl
  · exact primaryPolynomialLabelMass_nonneg _ _ _ _

theorem summable_primaryPolynomialTailTerm {c : ℝ} (hc : 0<c) (A J : ℕ) :
    Summable (primaryPolynomialTailTerm c A J) :=
  (summable_primaryPolynomialLabelMass hc A).of_nonneg_of_le
    (primaryPolynomialTailTerm_nonneg c A J) (primaryPolynomialTailTerm_le c A J)

def primaryPolynomialTailMass (c : ℝ) (A J : ℕ) : ℝ :=
  ∑' p,primaryPolynomialTailTerm c A J p

theorem primaryPolynomialTailMass_nonneg (c : ℝ) (A J : ℕ) :
    0≤primaryPolynomialTailMass c A J :=
  tsum_nonneg (primaryPolynomialTailTerm_nonneg c A J)

theorem primaryPolynomialTailMass_tendsto {c : ℝ} (hc : 0<c) (A : ℕ) :
    Tendsto (primaryPolynomialTailMass c A) atTop (𝓝 0) := by
  have ht : Tendsto (fun J : ℕ => ∑' p : ℕ × ℕ,primaryPolynomialTailTerm c A J p)
      atTop (𝓝 (∑' p : ℕ × ℕ,(0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (summable_primaryPolynomialLabelMass hc A)
    · intro p
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (max p.1 p.2)] with J hJ
      have h1 : p.1≤J := (le_max_left _ _).trans hJ
      have h2 : p.2≤J := (le_max_right _ _).trans hJ
      simp [primaryPolynomialTailTerm,not_lt.mpr h1,not_lt.mpr h2]
    · apply Eventually.of_forall
      intro J p
      rw [Real.norm_of_nonneg (primaryPolynomialTailTerm_nonneg c A J p)]
      exact primaryPolynomialTailTerm_le c A J p
  change Tendsto (fun J : ℕ => ∑' p : ℕ × ℕ,primaryPolynomialTailTerm c A J p) atTop (𝓝 0)
  simpa only [tsum_zero] using ht

theorem primaryPolynomialTail_rectangle_le {c : ℝ} (hc : 0<c) (A J D count : ℕ) :
    (∑ j ∈ Finset.range D,∑ n ∈ Finset.range (count+1),primaryPolynomialTailTerm c A J (j,n))≤
      primaryPolynomialTailMass c A J := by
  rw [← Finset.sum_product]
  exact (summable_primaryPolynomialTailTerm hc A J).sum_le_tsum _
    (fun p _ => primaryPolynomialTailTerm_nonneg c A J p)

def primaryPolynomialRowTail (c : ℝ) (A J : ℕ) : Option PrimaryGlobalLabel → ℝ
  | none => 0
  | some p => primaryPolynomialTailTerm c A J (p.1.1,p.2.1)

theorem primaryGlobalOutputLabel_tail_bound {d : ℕ} (coords : List (Fin d))
    (count A J : ℕ) (ρ : ℝ) (hρ : 0<ρ) {c : ℝ} (hc : 0<c) :
    (∑ i,primaryPolynomialRowTail c A J (primaryGlobalOutputLabel coords count ρ hρ i))≤
      4*primaryPolynomialTailMass c A J := by
  rw [primaryGlobalOutputLabel_sum coords count ρ hρ (primaryPolynomialRowTail c A J)]
  simp only [primaryPolynomialRowTail,zero_add,primaryGlobalLabelSum]
  have heq : (∑ j ∈ Finset.range coords.length,
      ∑ n ∈ Finset.range (count+1),
        (primaryPolynomialTailTerm c A J (j,n)+primaryPolynomialTailTerm c A J (j,n)+
          (primaryPolynomialTailTerm c A J (j,n)+primaryPolynomialTailTerm c A J (j,n))))=
      4*(∑ j ∈ Finset.range coords.length,
        ∑ n ∈ Finset.range (count+1),primaryPolynomialTailTerm c A J (j,n)) := by
    simp only [Finset.sum_add_distrib]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (primaryPolynomialTail_rectangle_le hc A J coords.length count) (by norm_num)

theorem primaryGlobalInputLabel_tail_bound {d : ℕ} (coords : List (Fin d))
    (count A J : ℕ) (ρ : ℝ) (hρ : 0<ρ) {c : ℝ} (hc : 0<c) :
    (∑ i,primaryPolynomialRowTail c A J (primaryGlobalInputLabel coords count ρ hρ i))≤
      4*primaryPolynomialTailMass c A J := by
  have h := primaryGlobalOutputLabel_tail_bound coords count A J ρ hρ hc
  rw [primaryGlobalInputLabel_sum coords count ρ hρ (primaryPolynomialRowTail c A J)]
  rw [primaryGlobalOutputLabel_sum coords count ρ hρ (primaryPolynomialRowTail c A J)] at h
  exact h

/-- The cutoff precedes the dimension, coordinate list and cut count.
The central region has a separate estimate. -/
theorem primaryGlobal_joint_tail_small {c : ℝ} (hc : 0<c) (A : ℕ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ J₀ : ℕ,∀ J≥J₀,∀ (d : ℕ) (coords : List (Fin d)) (count : ℕ)
      (ρ : ℝ) (hρ : 0<ρ),
      (∑ i,primaryPolynomialRowTail c A J (primaryGlobalOutputLabel coords count ρ hρ i))+
        (∑ i,primaryPolynomialRowTail c A J (primaryGlobalInputLabel coords count ρ hρ i))<ε := by
  obtain ⟨J₀,hJ⟩ := eventually_atTop.mp
    ((tendsto_order.mp (primaryPolynomialTailMass_tendsto hc A)).2 (ε/8) (by linarith))
  refine ⟨J₀,?_⟩
  intro J hJ₀ d coords count ρ hρ
  have hout := primaryGlobalOutputLabel_tail_bound coords count A J ρ hρ hc
  have hin := primaryGlobalInputLabel_tail_bound coords count A J ρ hρ hc
  have hs := hJ J hJ₀
  linarith

end HighDimPolya

end
end

/-! ## The primary labels control path lengths and buffer strips

The estimates inspect the constructors of the common tree. In particular
buffer codes force both bounding cutoffs in the path, and overlap
inputs are confined to the transition interval of their producing cut.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem primaryRayBandsLeafCode_depth {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (start count : ℕ) (j : (primaryRayBandsTree i σ ρ hρ start count).Leaf) :
    ((primaryRayBandsTree i σ ρ hρ start count).leafCuts j).length+2*start≤
      2*(primaryRayBandsLeafCode i σ ρ hρ start count j).1+1 := by
  induction count generalizing start with
  | zero => simp [primaryRayBandsTree,FlatCutTree.leafCuts,primaryRayBandsLeafCode]
  | succ count ih =>
    rcases j with (j | u) | u
    · have h := ih (start+1) j
      simp only [primaryRayBandsTree,FlatCutTree.leafCuts,List.length_cons,
        primaryRayBandsLeafCode] at h ⊢
      omega
    · simp [primaryRayBandsTree,FlatCutTree.leafCuts,primaryRayBandsLeafCode]
      omega
    · simp [primaryRayBandsTree,FlatCutTree.leafCuts,primaryRayBandsLeafCode]
      omega

theorem primaryGlobalLeafCode_depth {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (offset : ℕ)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf) :
    match primaryGlobalLeafCode coords count ρ hρ offset j with
    | none => ((primaryGlobalFlatTree coords count ρ hρ).leafCuts j).length=2*coords.length
    | some p => ((primaryGlobalFlatTree coords count ρ hρ).leafCuts j).length+2*offset≤
        2*p.1.1+2*p.2.1+4 := by
  induction coords generalizing offset with
  | nil => simp [primaryGlobalFlatTree,FlatCutTree.leafCuts,primaryGlobalLeafCode]
  | cons i coords ih =>
    rcases j with (j | u) | ((j | u) | j)
    · have h := primaryRayBandsLeafCode_depth i 1 ρ hρ 0 count j
      simp only [primaryGlobalLeafCode,primaryRayEntryLeafCode,primaryGlobalFlatTree,
        List.foldr_cons,primaryRayEntryTree,FlatCutTree.leafCuts,List.length_cons]
      omega
    · simp [primaryGlobalLeafCode,primaryRayEntryLeafCode,primaryGlobalFlatTree,
        primaryRayEntryTree,FlatCutTree.leafCuts]
      omega
    · have h := primaryRayBandsLeafCode_depth i (-1) ρ hρ 0 count j
      simp only [primaryGlobalLeafCode,primaryRayEntryLeafCode,primaryGlobalFlatTree,
        List.foldr_cons,primaryRayEntryTree,FlatCutTree.leafCuts,List.length_cons]
      omega
    · simp [primaryGlobalLeafCode,primaryRayEntryLeafCode,primaryGlobalFlatTree,
        primaryRayEntryTree,FlatCutTree.leafCuts]
      omega
    · have h := ih (offset+1) j
      cases hc : primaryGlobalLeafCode coords count ρ hρ (offset+1) j with
      | none =>
        simp only [hc] at h
        simp only [primaryGlobalLeafCode,primaryRayEntryLeafCode,hc]
        change ((primaryGlobalFlatTree coords count ρ hρ).leafCuts j).length+1+1=
          2*(coords.length+1)
        omega
      | some p =>
        simp only [hc] at h
        simp only [primaryGlobalLeafCode,primaryRayEntryLeafCode,hc]
        change ((primaryGlobalFlatTree coords count ρ hρ).leafCuts j).length+1+1+2*offset≤
          2*p.1.1+2*p.2.1+4
        omega

theorem primaryGlobalOutputLabel_depth {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ)
    (i : FlatPartitionIndex (primaryGlobalFlatTree coords count ρ hρ).fromOne.length) :
    match primaryGlobalOutputLabel coords count ρ hρ i with
    | none => (primaryGlobalFlatTree coords count ρ hρ).fromOne.program.rowDepth i=2*coords.length
    | some p => (primaryGlobalFlatTree coords count ρ hρ).fromOne.program.rowDepth i≤
        2*p.1.1+2*p.2.1+4 := by
  obtain ⟨j,rfl⟩ := (primaryGlobalFlatTree coords count ρ hρ).fromOne_leaves_bijective.2 i
  have heq : (primaryGlobalFlatTree coords count ρ hρ).outputEquiv.symm
      ((primaryGlobalFlatTree coords count ρ hρ).fromOne.leaves j)=j :=
    (primaryGlobalFlatTree coords count ρ hρ).outputEquiv.symm_apply_apply j
  simp only [primaryGlobalOutputLabel,heq,FlatCutTree.fromOne_leaf_depth]
  simpa only [Nat.mul_zero,Nat.add_zero] using primaryGlobalLeafCode_depth coords count ρ hρ 0 j

theorem primaryRayBandsLeafCode_buffer_cuts {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (start count : ℕ) (j : (primaryRayBandsTree i σ ρ hρ start count).Leaf)
    (hj : (primaryRayBandsLeafCode i σ ρ hρ start count j).2=false) :
    primaryTreeCut i σ ρ hρ (primaryRayBandsLeafCode i σ ρ hρ start count j).1 false true∈
      (primaryRayBandsTree i σ ρ hρ start count).leafCuts j ∧
    primaryTreeCut i σ ρ hρ (primaryRayBandsLeafCode i σ ρ hρ start count j).1 true false∈
      (primaryRayBandsTree i σ ρ hρ start count).leafCuts j := by
  induction count generalizing start with
  | zero => simp [primaryRayBandsLeafCode] at hj
  | succ count ih =>
    rcases j with (j | u) | u
    · have h := ih (start+1) j hj
      simp only [primaryRayBandsTree,FlatCutTree.leafCuts,primaryRayBandsLeafCode]
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.2)⟩
    · simp [primaryRayBandsTree,FlatCutTree.leafCuts,primaryRayBandsLeafCode]
    · simp [primaryRayBandsLeafCode] at hj

theorem primaryRayEntryLeafCode_buffer_cuts {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (count : ℕ) (next : FlatCutTree d)
    (j : (primaryRayEntryTree i σ ρ hρ count next).Leaf) (p : ℕ × Bool)
    (hj : primaryRayEntryLeafCode i σ ρ hρ count next j=.inl p) (hp : p.2=false) :
    primaryTreeCut i σ ρ hρ p.1 false true∈(primaryRayEntryTree i σ ρ hρ count next).leafCuts j ∧
    primaryTreeCut i σ ρ hρ p.1 true false∈(primaryRayEntryTree i σ ρ hρ count next).leafCuts j := by
  rcases j with (j | u) | j
  · have heq : primaryRayBandsLeafCode i σ ρ hρ 0 count j=p := Sum.inl.inj hj
    subst p
    have h := primaryRayBandsLeafCode_buffer_cuts i σ ρ hρ 0 count j hp
    simp only [primaryRayEntryTree,FlatCutTree.leafCuts]
    exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.1),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.2)⟩
  · have heq : (0,false)=p := Sum.inl.inj hj
    subst p
    simp [primaryRayEntryTree,FlatCutTree.leafCuts]
  · cases hj

lemma flatTree_path_factor_ne_zero {d : ℕ} (cuts : List (FlatPathCut d)) (ξ : Ambient d)
    (h : (cuts.map fun a => a.factor ξ).prod≠0) (a : FlatPathCut d) (ha : a∈cuts) :
    a.factor ξ≠0 := by
  intro hz
  exact h (List.prod_eq_zero (List.mem_map.mpr ⟨a,ha,hz⟩))

theorem primaryRayEntry_buffer_support {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (count : ℕ) (next : FlatCutTree d)
    (j : (primaryRayEntryTree i σ ρ hρ count next).Leaf) (p : ℕ × Bool)
    (hj : primaryRayEntryLeafCode i σ ρ hρ count next j=.inl p) (hp : p.2=false)
    (ξ : Ambient d)
    (hw : (((primaryRayEntryTree i σ ρ hρ count next).leafCuts j).map fun a => a.factor ξ).prod≠0) :
    3/40+(p.1:ℝ)-ρ-ρ/8<σ*ξ i ∧ σ*ξ i<3/40+(p.1:ℝ)+ρ+ρ/8 := by
  obtain ⟨hl,hu⟩ := primaryRayEntryLeafCode_buffer_cuts i σ ρ hρ count next j p hj hp
  have hlow := flatTree_path_factor_ne_zero _ ξ hw _ hl
  have hupp := flatTree_path_factor_ne_zero _ ξ hw _ hu
  have hs := flatSplitHigh_support (show 0<ρ/8 by positivity) hlow
  have ht := flatSplitLow_support (show 0<ρ/8 by positivity) hupp
  exact ⟨hs,ht⟩

theorem FlatCutTree.runInput_support {d N : ℕ} (T : FlatCutTree d)
    (p : FlatSplitProgram d N) (k : FlatPartitionIndex N) (j : T.Node) (ξ : Ambient d)
    (hw : (T.run p k).program.evaluate.input ξ (T.runInput p k j)≠0) :
    (T.nodeCut j).level-(T.nodeCut j).width<(T.nodeCut j).coordinateFn ξ ∧
      (T.nodeCut j).coordinateFn ξ<(T.nodeCut j).level+(T.nodeCut j).width := by
  rw [T.runInput_weight] at hw
  have hh := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).1).2
  have hl := (mul_ne_zero_iff.mp hw).2
  exact ⟨flatSplitHigh_support (T.nodeCut j).width_pos hh,
    flatSplitLow_support (T.nodeCut j).width_pos hl⟩

end HighDimPolya

end
end

/-! ## Global buffers retain all preceding low cuts

The coordinate and signed strip below are recovered from each actual
leaf of the common program. No support or mass estimate is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primaryLabelSign (b : Bool) : ℝ := if b then 1 else -1

lemma primaryLabelSign_cases (b : Bool) :
    primaryLabelSign b=1 ∨ primaryLabelSign b=-1 := by
  cases b <;> simp [primaryLabelSign]

lemma primaryTreePreviousCuts_cons {d : ℕ} (i : Fin d) (pre : List (Fin d))
    (ρ : ℝ) (hρ : 0<ρ) :
    primaryTreePreviousCuts (i::pre) ρ hρ=
      primaryTreeCut i 1 ρ hρ 0 false false::
        primaryTreeCut i (-1) ρ hρ 0 false false::primaryTreePreviousCuts pre ρ hρ := by
  simp [primaryTreePreviousCuts]

theorem primaryGlobalBuffer_cuts {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (offset : ℕ)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf) (p : PrimaryGlobalLabel)
    (hj : primaryGlobalLeafCode coords count ρ hρ offset j=some p) (hp : p.2.2=false) :
    ∃ (pre : List (Fin d)) (i : Fin d) (suffix : List (Fin d)),
      coords=pre++i::suffix ∧ p.1.1=offset+pre.length ∧
      (∀ a∈primaryTreePreviousCuts pre ρ hρ,
        a∈(primaryGlobalFlatTree coords count ρ hρ).leafCuts j) ∧
      primaryTreeCut i (primaryLabelSign p.1.2) ρ hρ p.2.1 false true∈
        (primaryGlobalFlatTree coords count ρ hρ).leafCuts j ∧
      primaryTreeCut i (primaryLabelSign p.1.2) ρ hρ p.2.1 true false∈
        (primaryGlobalFlatTree coords count ρ hρ).leafCuts j := by
  induction coords generalizing offset with
  | nil => simp [primaryGlobalLeafCode] at hj
  | cons i coords ih =>
    rcases j with (j | u) | ((j | u) | j)
    · have heq : ((offset,true),primaryRayBandsLeafCode i 1 ρ hρ 0 count j)=p :=
        Option.some.inj hj
      subst p
      have hcuts := primaryRayEntryLeafCode_buffer_cuts i 1 ρ hρ count
        (primaryRayEntryTree i (-1) ρ hρ count (primaryGlobalFlatTree coords count ρ hρ))
        (.inl (.inl j)) _ rfl hp
      exact ⟨[],i,coords,rfl,by simp,by simp [primaryTreePreviousCuts],
        by simpa [primaryLabelSign,primaryGlobalFlatTree] using hcuts.1,
        by simpa [primaryLabelSign,primaryGlobalFlatTree] using hcuts.2⟩
    · have heq : ((offset,true),(0,false))=p := Option.some.inj hj
      subst p
      refine ⟨[],i,coords,rfl,by simp,by simp [primaryTreePreviousCuts],?_,?_⟩ <;>
        simp [primaryGlobalFlatTree,primaryRayEntryTree,FlatCutTree.leafCuts,primaryLabelSign]
    · have heq : ((offset,false),primaryRayBandsLeafCode i (-1) ρ hρ 0 count j)=p :=
        Option.some.inj hj
      subst p
      have hcuts := primaryRayEntryLeafCode_buffer_cuts i (-1) ρ hρ count
        (primaryGlobalFlatTree coords count ρ hρ) (.inl (.inl j)) _ rfl hp
      refine ⟨[],i,coords,rfl,by simp,by simp [primaryTreePreviousCuts],?_,?_⟩
      · change primaryTreeCut i (-1) ρ hρ _ false true∈_::_
        exact List.mem_cons_of_mem _ hcuts.1
      · change primaryTreeCut i (-1) ρ hρ _ true false∈_::_
        exact List.mem_cons_of_mem _ hcuts.2
    · have heq : ((offset,false),(0,false))=p := Option.some.inj hj
      subst p
      refine ⟨[],i,coords,rfl,by simp,by simp [primaryTreePreviousCuts],?_,?_⟩ <;>
        simp [primaryGlobalFlatTree,primaryRayEntryTree,FlatCutTree.leafCuts,primaryLabelSign]
    · change primaryGlobalLeafCode coords count ρ hρ (offset+1) j=some p at hj
      obtain ⟨pre,k,suffix,hcoords,hindex,hpre,hl,hu⟩ := ih (offset+1) j hj
      refine ⟨i::pre,k,suffix,by simp [hcoords],by simp only [List.length_cons]; omega,?_,?_,?_⟩
      · intro a ha
        rw [primaryTreePreviousCuts_cons] at ha
        change a∈primaryTreeCut i 1 ρ hρ 0 false false::
          primaryTreeCut i (-1) ρ hρ 0 false false::
            (primaryGlobalFlatTree coords count ρ hρ).leafCuts j
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hpre a ha))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)

lemma primaryTreePreviousCuts_mem {d : ℕ} (pre : List (Fin d)) (i : Fin d)
    (hi : i∈pre) (ρ : ℝ) (hρ : 0<ρ) :
    primaryTreeCut i 1 ρ hρ 0 false false∈primaryTreePreviousCuts pre ρ hρ ∧
      primaryTreeCut i (-1) ρ hρ 0 false false∈primaryTreePreviousCuts pre ρ hρ := by
  constructor <;> apply List.mem_flatten.mpr <;>
    refine ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,?_⟩ <;> simp

theorem primaryGlobalBuffer_support {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf) (p : PrimaryGlobalLabel)
    (hj : primaryGlobalLeafCode coords count ρ hρ 0 j=some p) (hp : p.2.2=false) :
    ∃ (pre : List (Fin d)) (i : Fin d) (suffix : List (Fin d)),
      coords=pre++i::suffix ∧ p.1.1=pre.length ∧
      ∀ ξ : Ambient d,
        (primaryGlobalFlatTree coords count ρ hρ).fromOne.program.evaluate.output ξ
          ((primaryGlobalFlatTree coords count ρ hρ).fromOne.leaves j)≠0 →
        (∀ k∈pre,|ξ k|<3/40-ρ+ρ/8) ∧
          3/40+(p.2.1:ℝ)-ρ-ρ/8<primaryLabelSign p.1.2*ξ i ∧
          primaryLabelSign p.1.2*ξ i<3/40+(p.2.1:ℝ)+ρ+ρ/8 := by
  obtain ⟨pre,i,suffix,hcoords,hindex,hpre,hl,hu⟩ :=
    primaryGlobalBuffer_cuts coords count ρ hρ 0 j p hj hp
  refine ⟨pre,i,suffix,hcoords,by simpa using hindex,?_⟩
  intro ξ hw
  rw [FlatCutTree.fromOne_leaf_weight] at hw
  have hlow := flatTree_path_factor_ne_zero _ ξ hw _ hl
  have hupp := flatTree_path_factor_ne_zero _ ξ hw _ hu
  refine ⟨?_,flatSplitHigh_support (show 0<ρ/8 by positivity) hlow,
    flatSplitLow_support (show 0<ρ/8 by positivity) hupp⟩
  intro k hk
  have hc := primaryTreePreviousCuts_mem pre k hk ρ hρ
  have hpos := flatSplitLow_support (show 0<ρ/8 by positivity)
    (flatTree_path_factor_ne_zero _ ξ hw _ (hpre _ hc.1))
  have hneg := flatSplitLow_support (show 0<ρ/8 by positivity)
    (flatTree_path_factor_ne_zero _ ξ hw _ (hpre _ hc.2))
  have hpos' : ξ k<3/40-ρ+ρ/8 := by
    simpa [primaryTreeCut,coordinateFlatPathCut,sub_eq_add_neg] using hpos
  have hneg' : -ξ k<3/40-ρ+ρ/8 := by
    simpa [primaryTreeCut,coordinateFlatPathCut,sub_eq_add_neg] using hneg
  exact abs_lt.mpr ⟨by linarith,hpos'⟩

end HighDimPolya

end
end

/-! ## Narrow strips of the original all-shift majorant

The small factor is the one-coordinate Lebesgue width. Both
Fourier measures retain their angular normalization. The support
premises concern a scalar weight only, not an operator estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primarySignedStrip (σ lo hi : ℝ) : Set (Ambient 1) :=
  {s | lo≤σ*s 0 ∧ σ*s 0≤hi}

lemma primarySignedStrip_eq_box {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (lo hi : ℝ) :
    primarySignedStrip σ lo hi=
      euclideanBox (fun _ => if σ=1 then lo else -hi)
        (fun _ => if σ=1 then hi else -lo) := by
  ext s
  rcases hσ with rfl | rfl <;>
    norm_num [primarySignedStrip,euclideanBox,Pi.le_def,Fin.forall_fin_one]; constructor <;>
      rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

lemma primarySignedStrip_measurable {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (lo hi : ℝ) :
    MeasurableSet (primarySignedStrip σ lo hi) := by
  rw [primarySignedStrip_eq_box hσ]
  exact measurableSet_euclideanBox _ _

lemma primarySignedStrip_measure {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (lo hi : ℝ) :
    angularFrequencyMeasure 1 (primarySignedStrip σ lo hi)=
      ENNReal.ofReal ((2*π)⁻¹)*ENNReal.ofReal (hi-lo) := by
  rw [angularFrequencyMeasure,smul_apply,smul_eq_mul,
    primarySignedStrip_eq_box hσ,volume_euclideanBox]
  rcases hσ with rfl | rfl <;> norm_num; congr 2; ring

variable {n K J b : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1) (hJ : 4*(J+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)

include hn hK hR hscale hd hJ he hg ha hS hsum in
theorem primaryNarrowStrip_weight_mass {σ lo hi : ℝ}
    (hσ : σ=1 ∨ σ=-1) (hlohi : lo≤hi)
    (w : Ambient ((n+K)+1) → ℝ) (hw : Measurable w)
    (hbound : ∀ ξ,‖w ξ‖≤1)
    (hsupport : ∀ ξ,w ξ≠0 →
      primaryBandCoordinates g ξ∈primaryBandBox J b σ 0 ∧
        lo≤σ*ξ (g (Fin.last J)) ∧ σ*ξ (g (Fin.last J))≤hi) :
    Integrable (fun ξ => w ξ^2*
      sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ)
        (angularFrequencyMeasure ((n+K)+1)) ∧
    (∫ ξ,w ξ^2*sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure ((n+K)+1))≤
      radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
        ((hi-lo)/Real.sqrt π)*Real.exp (-(J:ℝ)/4-(b:ℝ)^2/8) := by
  let d := (n+K)+1
  let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
  let μ := angularFrequencyMeasure d
  let i := g (Fin.last J)
  let Q := coordinateFrequencySplit i
  let F := fun ξ : Ambient d => w ξ^2*Γ ξ
  let T := primarySignedStrip σ lo hi
  let C := angularSliceDensity d*primaryShiftMajorantSliceConstant t M S*
    Real.exp (-(J:ℝ)/4-(b:ℝ)^2/8)
  have hC : 0≤C := by
    dsimp [C,d]
    positivity [angularSliceDensity_nonneg (d := (n+K)+1) (by omega),
      primaryShiftMajorantSliceConstant_nonneg t M S]
  have hΓ := (angular_sourceShiftMajorant_mass hK t R M hR hscale
    (by nlinarith only [hd]) e he a ha S hS hsum).1
  have hΓ0 (ξ : Ambient d) : 0≤Γ ξ := sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _
  have hw2 (ξ : Ambient d) : w ξ^2≤1 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hbound ξ) 2
    simpa only [Real.norm_eq_abs,sq_abs,one_pow] using hh
  have hF0 (ξ : Ambient d) : 0≤F ξ := mul_nonneg (sq_nonneg _) (hΓ0 ξ)
  have hFΓ (ξ : Ambient d) : F ξ≤Γ ξ := mul_le_of_le_one_left (hΓ0 ξ) (hw2 ξ)
  have hFi : Integrable F μ := hΓ.mono'
    ((hw.pow_const 2).mul (continuous_sourceShiftMajorant _ _ _ _ _ _ ha).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (hF0 ξ)]
      exact hFΓ ξ)
  have hTi : angularFrequencyMeasure 1 T<⊤ := by
    rw [primarySignedStrip_measure hσ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hTm : MeasurableSet T := primarySignedStrip_measurable hσ lo hi
  have hfixed (s : Ambient 1) (y : Ambient (n+K)) : Q.symm (s,y) i=s 0 := by
    have hh := coordinateFrequencySplit_first i (Q.symm (s,y))
    change (Q (Q.symm (s,y))).1 0=Q.symm (s,y) i at hh
    rw [Q.apply_symm_apply] at hh
    exact hh.symm
  have hslice (s : Ambient 1) :
      Integrable (fun y => F (Q.symm (s,y))) (angularFrequencyMeasure (n+K)) ∧
        (∫ y,F (Q.symm (s,y)) ∂angularFrequencyMeasure (n+K))≤
          T.indicator (fun _ => C) s := by
    let B := fun y : Ambient (n+K) =>
      if primaryBandCoordinates g (Q.symm (s,y))∈primaryBandBox J b σ 0 then
        Γ (Q.symm (s,y)) else 0
    have hB := angular_primary_sourceShiftMajorant_slice (b := b) hn hK t R M hR
      hscale hd hJ e he g hg a ha S hS hsum hσ 0 (by simp) i s
    have hFB (y : Ambient (n+K)) : F (Q.symm (s,y))≤B y := by
      by_cases hz : w (Q.symm (s,y))=0
      · dsimp only [F,B]
        rw [hz,zero_pow (by decide : 2≠0),zero_mul]
        split
        · exact hΓ0 _
        · exact le_rfl
      · dsimp only [B]
        rw [ite_eq_left (hsupport _ hz).1]
        exact hFΓ _
    have hsi : Integrable (fun y => F (Q.symm (s,y)))
        (angularFrequencyMeasure (n+K)) := hB.1.mono'
      (((hw.comp (Q.symm.continuous.comp
        (continuous_const.prodMk continuous_id)).measurable).pow_const 2).mul
        ((continuous_sourceShiftMajorant _ _ _ _ _ _ ha).comp
          (Q.symm.continuous.comp (continuous_const.prodMk continuous_id))).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hF0 _)]
        exact hFB y)
    refine ⟨hsi,?_⟩
    by_cases hs : s∈T
    · rw [Set.indicator_of_mem hs]
      have hle := (integral_mono hsi hB.1 hFB).trans hB.2
      apply hle.trans
      have heq : -(J:ℝ)/4-(b:ℝ)^2/8-(s 0)^2/4≤-(J:ℝ)/4-(b:ℝ)^2/8 := by
        nlinarith only [sq_nonneg (s 0)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr heq)
        (by positivity [angularSliceDensity_nonneg (d := d) (by dsimp [d]; omega),
          primaryShiftMajorantSliceConstant_nonneg t M S])
    · rw [Set.indicator_of_notMem hs]
      have hz (y : Ambient (n+K)) : w (Q.symm (s,y))=0 := by
        by_contra h
        have hh := (hsupport _ h).2
        rw [hfixed] at hh
        exact hs hh
      simp only [F,hz,zero_pow (by decide : 2≠0),zero_mul,integral_zero,le_refl]
  have houterI : Integrable (T.indicator (fun _ : Ambient 1 => C))
      (angularFrequencyMeasure 1) :=
    (integrableOn_const hTi.ne).integrable_indicator hTm
  let Qm := Q.toHomeomorph.toMeasurableEquiv
  have hQi := ((coordinateFrequencySplit_measurePreserving i).symm Qm).integrable_comp_of_integrable hFi
  refine ⟨hFi,?_⟩
  rw [integral_coordinateFrequencySplit i F hFi]
  apply (integral_mono hQi.integral_prod_left houterI (fun s => (hslice s).2)).trans_eq
  rw [integral_indicator hTm,setIntegral_const,smul_eq_mul]
  change (angularFrequencyMeasure 1 T).toReal*C=_
  rw [primarySignedStrip_measure hσ,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ)≤(2*π)⁻¹),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlohi)]
  dsimp only [C,angularSliceDensity,d]
  field_simp

end HighDimPolya

end
end

/-! ## Buffer masses in the common primary program

Each original buffer weight, including both signs at level zero, gains
rho. Its preceding-coordinate and band decay come from the original
majorant slice bound. The dimension condition uses the label.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primaryPrefixCoordinates {d : ℕ} (pre : List (Fin d)) (i : Fin d) :
    Fin (pre.length+1) → Fin d :=
  fun j => (pre++[i]).get (Fin.cast (by simp) j)

lemma primaryPrefixCoordinates_last {d : ℕ} (pre : List (Fin d)) (i : Fin d) :
    primaryPrefixCoordinates pre i (Fin.last pre.length)=i := by
  simp [primaryPrefixCoordinates,List.get_eq_getElem]

lemma primaryPrefixCoordinates_first {d : ℕ} (pre : List (Fin d)) (i : Fin d)
    (j : Fin pre.length) :
    primaryPrefixCoordinates pre i j.castSucc=pre.get j := by
  simp [primaryPrefixCoordinates,List.get_eq_getElem,j.isLt]

lemma primaryPrefixCoordinates_injective {d : ℕ} (pre : List (Fin d)) (i : Fin d)
    (suffix : List (Fin d)) (hnd : (pre++i::suffix).Nodup) :
    Function.Injective (primaryPrefixCoordinates pre i) := by
  have hnd' : (pre++[i]).Nodup := hnd.sublist
    (List.Sublist.append (List.Sublist.refl pre)
      (List.Sublist.cons_cons i (List.nil_sublist suffix)))
  exact hnd'.injective_get.comp (Fin.cast_injective _)

lemma primaryPrefix_buffer_mem_band {d b : ℕ} (pre : List (Fin d)) (i : Fin d)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {ξ : Ambient d} (hpre : ∀ k∈pre,|ξ k|<3/40-ρ+ρ/8)
    (hlo : 3/40+(b:ℝ)-ρ-ρ/8<σ*ξ i)
    (hhi : σ*ξ i<3/40+(b:ℝ)+ρ+ρ/8) :
    primaryBandCoordinates (primaryPrefixCoordinates pre i) ξ∈
      primaryBandBox pre.length b σ 0 := by
  have hactive : (b:ℝ)+1/40≤σ*ξ i ∧ σ*ξ i≤(b:ℝ)+11/10 := by
    constructor <;> linarith
  have hfirst (j : Fin pre.length) :
      -(1/10:ℝ)≤ξ (pre.get j) ∧ ξ (pre.get j)≤1/10 := by
    have h := abs_lt.mp (hpre _ (List.get_mem pre j))
    constructor <;> linarith
  constructor <;> intro j <;> refine Fin.lastCases ?_ (fun k => ?_) j
  · change primaryBandLower pre.length b σ 0 (Fin.last pre.length)≤
      ξ (primaryPrefixCoordinates pre i (Fin.last pre.length))
    rw [primaryPrefixCoordinates_last]
    rcases hσ with rfl | rfl <;>
      norm_num [primaryBandLower] <;>
        linarith [hactive.1,hactive.2]
  · have hk : k.val≠pre.length := by omega
    simpa [primaryBandLower,primaryBandCoordinates,primaryPrefixCoordinates_first,hk]
      using (hfirst k).1
  · change ξ (primaryPrefixCoordinates pre i (Fin.last pre.length))≤
      primaryBandUpper pre.length b σ 0 (Fin.last pre.length)
    rw [primaryPrefixCoordinates_last]
    rcases hσ with rfl | rfl <;>
      norm_num [primaryBandUpper] <;>
        linarith [hactive.1,hactive.2]
  · have hk : k.val≠pre.length := by omega
    simpa [primaryBandUpper,primaryBandCoordinates,primaryPrefixCoordinates_first,hk]
      using (hfirst k).2

theorem primaryGlobalBuffer_actual_mass {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf) (p : PrimaryGlobalLabel)
    (hj : primaryGlobalLeafCode coords count ρ hρ 0 j=some p) (hp : p.2.2=false)
    (hretain : 4*(p.1.1+3)≤(n+K)+1) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    let w := fun ξ => T.fromOne.program.evaluate.output ξ (T.fromOne.leaves j)
    Integrable (fun ξ => w ξ^2*sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ)
      (angularFrequencyMeasure ((n+K)+1)) ∧
    (∫ ξ,w ξ^2*sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure ((n+K)+1))≤
      3*ρ*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
        Real.exp (-(p.1.1:ℝ)/4-(p.2.1:ℝ)^2/8) := by
  dsimp only
  let T := primaryGlobalFlatTree coords count ρ hρ
  let w := fun ξ => T.fromOne.program.evaluate.output ξ (T.fromOne.leaves j)
  obtain ⟨pre,i,suffix,hcoords,hindex,hsupport⟩ :=
    primaryGlobalBuffer_support coords count ρ hρ j p hj hp
  let g := primaryPrefixCoordinates pre i
  have hg : Function.Injective g := primaryPrefixCoordinates_injective pre i suffix (hcoords ▸ hnd)
  let σ := primaryLabelSign p.1.2
  have hσ : σ=1 ∨ σ=-1 := primaryLabelSign_cases _
  let lo := 3/40+(p.2.1:ℝ)-ρ-ρ/8
  let hi := 3/40+(p.2.1:ℝ)+ρ+ρ/8
  have hsupport' (ξ : Ambient ((n+K)+1)) (hw : w ξ≠0) :
      primaryBandCoordinates g ξ∈primaryBandBox pre.length p.2.1 σ 0 ∧
        lo≤σ*ξ (g (Fin.last pre.length)) ∧ σ*ξ (g (Fin.last pre.length))≤hi := by
    have hh := hsupport ξ hw
    refine ⟨primaryPrefix_buffer_mem_band pre i hρ hρ' hσ hh.1 hh.2.1 hh.2.2,?_,?_⟩
    · simpa only [g,primaryPrefixCoordinates_last] using hh.2.1.le
    · simpa only [g,primaryPrefixCoordinates_last] using hh.2.2.le
  have hm := primaryNarrowStrip_weight_mass (b := p.2.1) hn hK t R M hR hscale hd
    (by simpa only [hindex] using hretain) e he g hg a ha S hS hsum hσ
    (show lo≤hi by dsimp [lo,hi]; linarith) w
    (T.fromOne.program.evaluate.output_measurable _)
    (fun ξ => by
      rw [Real.norm_of_nonneg (T.fromOne.program.evaluate.output_bounds ξ _).1]
      exact (T.fromOne.program.evaluate.output_bounds ξ _).2) hsupport'
  refine ⟨hm.1,hm.2.trans ?_⟩
  have hwidth : (hi-lo)/Real.sqrt π≤3*ρ := by
    apply (div_le_iff₀ (by positivity : 0<Real.sqrt π)).mpr
    have hπ : 1≤Real.sqrt π := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    dsimp [hi,lo]
    nlinarith
  have hm' := mul_le_mul_of_nonneg_left hwidth
    (show 0≤radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
      Real.exp (-(pre.length:ℝ)/4-(p.2.1:ℝ)^2/8) by
        positivity [radialWeylDensity_pos (d := (n+K)+1) (by omega),
          primaryShiftMajorantSliceConstant_nonneg t M S])
  rw [hindex]
  convert hm' using 1 <;> ring

end HighDimPolya

end
end

/-! ## Original overlap columns retain the preceding coordinate cuts

Internal nodes enumerate every appended input. Their label identifies
the coordinate and the member of its paired cut.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem primaryRayBands_nodeCut {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (start count : ℕ) (j : (primaryRayBandsTree i σ ρ hρ start count).Node) :
    (primaryRayBandsTree i σ ρ hρ start count).nodeCut j=
      primaryTreeCut i σ ρ hρ (primaryRayBandsNodeCode i σ ρ hρ start count j).1
        (primaryRayBandsNodeCode i σ ρ hρ start count j).2 true := by
  induction count generalizing start with
  | zero => exact j.elim
  | succ count ih =>
    rcases j with u | ((u | (j | j)) | j)
    · rfl
    · rfl
    · exact ih (start+1) j
    · exact j.elim
    · exact j.elim

theorem primaryRayEntry_nodeCut {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (count : ℕ) (next : FlatCutTree d)
    (j : (primaryRayEntryTree i σ ρ hρ count next).Node) (p : ℕ × Bool)
    (hj : primaryRayEntryNodeCode i σ ρ hρ count next j=.inl p) :
    (primaryRayEntryTree i σ ρ hρ count next).nodeCut j=
      primaryTreeCut i σ ρ hρ p.1 p.2 true := by
  rcases j with u | ((u | (j | j)) | j)
  · have heq : (0,false)=p := Sum.inl.inj hj
    subst p
    rfl
  · have heq : (0,true)=p := Sum.inl.inj hj
    subst p
    rfl
  · have heq : primaryRayBandsNodeCode i σ ρ hρ 0 count j=p := Sum.inl.inj hj
    subst p
    exact primaryRayBands_nodeCut i σ ρ hρ 0 count j
  · exact j.elim
  · cases hj

theorem primaryGlobalOverlap_cuts {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (offset : ℕ)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Node) :
    let p := primaryGlobalNodeCode coords count ρ hρ offset j
    ∃ (pre : List (Fin d)) (i : Fin d) (suffix : List (Fin d)),
      coords=pre++i::suffix ∧ p.1.1=offset+pre.length ∧
      (∀ a∈primaryTreePreviousCuts pre ρ hρ,
        a∈(primaryGlobalFlatTree coords count ρ hρ).nodeCuts j) ∧
      (primaryGlobalFlatTree coords count ρ hρ).nodeCut j=
        primaryTreeCut i (primaryLabelSign p.1.2) ρ hρ p.2.1 p.2.2 true := by
  induction coords generalizing offset with
  | nil => exact j.elim
  | cons i coords ih =>
    rcases j with u | ((u | (j | j)) | (u | ((u | (j | j)) | j)))
    · exact ⟨[],i,coords,rfl,by simp [primaryGlobalNodeCode,primaryRayEntryNodeCode],
        by simp [primaryTreePreviousCuts],rfl⟩
    · exact ⟨[],i,coords,rfl,by simp [primaryGlobalNodeCode,primaryRayEntryNodeCode],
        by simp [primaryTreePreviousCuts],rfl⟩
    · refine ⟨[],i,coords,rfl,by simp [primaryGlobalNodeCode,primaryRayEntryNodeCode],
        by simp [primaryTreePreviousCuts],?_⟩
      exact primaryRayBands_nodeCut i 1 ρ hρ 0 count j
    · exact j.elim
    · exact ⟨[],i,coords,rfl,by simp [primaryGlobalNodeCode,primaryRayEntryNodeCode],
        by simp [primaryTreePreviousCuts],rfl⟩
    · exact ⟨[],i,coords,rfl,by simp [primaryGlobalNodeCode,primaryRayEntryNodeCode],
        by simp [primaryTreePreviousCuts],rfl⟩
    · refine ⟨[],i,coords,rfl,by simp [primaryGlobalNodeCode,primaryRayEntryNodeCode],
        by simp [primaryTreePreviousCuts],?_⟩
      exact primaryRayBands_nodeCut i (-1) ρ hρ 0 count j
    · exact j.elim
    · obtain ⟨pre,k,suffix,hcoords,hindex,hpre,hcut⟩ := ih (offset+1) j
      refine ⟨i::pre,k,suffix,by simp [hcoords],?_,?_,hcut⟩
      · change (primaryGlobalNodeCode coords count ρ hρ (offset+1) j).1.1=offset+(i::pre).length
        simp only [List.length_cons]
        omega
      · intro a ha
        rw [primaryTreePreviousCuts_cons] at ha
        change a∈primaryTreeCut i 1 ρ hρ 0 false false::
          primaryTreeCut i (-1) ρ hρ 0 false false::
            (primaryGlobalFlatTree coords count ρ hρ).nodeCuts j
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hpre a ha))

theorem primaryGlobalOverlap_support {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Node) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    let p := primaryGlobalNodeCode coords count ρ hρ 0 j
    ∃ (pre : List (Fin d)) (i : Fin d) (suffix : List (Fin d)),
      coords=pre++i::suffix ∧ p.1.1=pre.length ∧
      ∀ ξ : Ambient d,T.fromOne.program.evaluate.input ξ (T.runInput .initial () j)≠0 →
        (∀ k∈pre,|ξ k|<3/40-ρ+ρ/8) ∧
          3/40+(p.2.1:ℝ)-ρ-ρ/8<primaryLabelSign p.1.2*ξ i ∧
          primaryLabelSign p.1.2*ξ i<3/40+(p.2.1:ℝ)+ρ+ρ/8 := by
  obtain ⟨pre,i,suffix,hcoords,hindex,hpre,hcut⟩ :=
    primaryGlobalOverlap_cuts coords count ρ hρ 0 j
  refine ⟨pre,i,suffix,hcoords,by simpa using hindex,?_⟩
  intro ξ hw
  have hw' := hw
  dsimp only [FlatCutTree.fromOne] at hw'
  rw [FlatCutTree.runInput_weight] at hw'
  have hpath := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw').1).1).2
  have hstrip := (primaryGlobalFlatTree coords count ρ hρ).runInput_support .initial () j ξ hw
  rw [hcut] at hstrip
  refine ⟨?_,?_,?_⟩
  · intro k hk
    have hc := primaryTreePreviousCuts_mem pre k hk ρ hρ
    have hpos := flatSplitLow_support (show 0<ρ/8 by positivity)
      (flatTree_path_factor_ne_zero _ ξ hpath _ (hpre _ hc.1))
    have hneg := flatSplitLow_support (show 0<ρ/8 by positivity)
      (flatTree_path_factor_ne_zero _ ξ hpath _ (hpre _ hc.2))
    have hpos' : ξ k<3/40-ρ+ρ/8 := by
      simpa [primaryTreeCut,coordinateFlatPathCut,sub_eq_add_neg] using hpos
    have hneg' : -ξ k<3/40-ρ+ρ/8 := by
      simpa [primaryTreeCut,coordinateFlatPathCut,sub_eq_add_neg] using hneg
    exact abs_lt.mpr ⟨by linarith,hpos'⟩
  · cases hb : (primaryGlobalNodeCode coords count ρ hρ 0 j).2.2 <;>
      simp [primaryTreeCut,coordinateFlatPathCut,hb] at hstrip <;> linarith [hstrip.1]
  · cases hb : (primaryGlobalNodeCode coords count ρ hρ 0 j).2.2 <;>
      simp [primaryTreeCut,coordinateFlatPathCut,hb] at hstrip <;> linarith [hstrip.2]

end HighDimPolya

end
end

/-! ## Every appended overlap has narrow-strip mass gain -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem primaryGlobalOverlap_actual_mass {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Node)
    (hretain : 4*((primaryGlobalNodeCode coords count ρ hρ 0 j).1.1+3)≤(n+K)+1) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    let p := primaryGlobalNodeCode coords count ρ hρ 0 j
    let w := fun ξ => T.fromOne.program.evaluate.input ξ (T.runInput .initial () j)
    Integrable (fun ξ => w ξ^2*sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ)
      (angularFrequencyMeasure ((n+K)+1)) ∧
    (∫ ξ,w ξ^2*sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure ((n+K)+1))≤
      3*ρ*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
        Real.exp (-(p.1.1:ℝ)/4-(p.2.1:ℝ)^2/8) := by
  dsimp only
  let T := primaryGlobalFlatTree coords count ρ hρ
  let p := primaryGlobalNodeCode coords count ρ hρ 0 j
  let w := fun ξ => T.fromOne.program.evaluate.input ξ (T.runInput .initial () j)
  obtain ⟨pre,i,suffix,hcoords,hindex,hsupport⟩ :=
    primaryGlobalOverlap_support coords count ρ hρ j
  let g := primaryPrefixCoordinates pre i
  have hg : Function.Injective g := primaryPrefixCoordinates_injective pre i suffix (hcoords ▸ hnd)
  let σ := primaryLabelSign p.1.2
  have hσ : σ=1 ∨ σ=-1 := primaryLabelSign_cases _
  let lo := 3/40+(p.2.1:ℝ)-ρ-ρ/8
  let hi := 3/40+(p.2.1:ℝ)+ρ+ρ/8
  have hsupport' (ξ : Ambient ((n+K)+1)) (hw : w ξ≠0) :
      primaryBandCoordinates g ξ∈primaryBandBox pre.length p.2.1 σ 0 ∧
        lo≤σ*ξ (g (Fin.last pre.length)) ∧ σ*ξ (g (Fin.last pre.length))≤hi := by
    have hh := hsupport ξ hw
    refine ⟨primaryPrefix_buffer_mem_band pre i hρ hρ' hσ hh.1 hh.2.1 hh.2.2,?_,?_⟩
    · simpa only [g,primaryPrefixCoordinates_last] using hh.2.1.le
    · simpa only [g,primaryPrefixCoordinates_last] using hh.2.2.le
  have hm := primaryNarrowStrip_weight_mass (b := p.2.1) hn hK t R M hR hscale hd
    (by simpa only [hindex] using hretain) e he g hg a ha S hS hsum hσ
    (show lo≤hi by dsimp [lo,hi]; linarith) w
    (T.fromOne.program.evaluate.input_measurable _)
    (fun ξ => by
      rw [Real.norm_of_nonneg (T.fromOne.program.evaluate.input_bounds ξ _).1]
      exact (T.fromOne.program.evaluate.input_bounds ξ _).2) hsupport'
  refine ⟨hm.1,hm.2.trans ?_⟩
  have hwidth : (hi-lo)/Real.sqrt π≤3*ρ := by
    apply (div_le_iff₀ (by positivity : 0<Real.sqrt π)).mpr
    have hπ : 1≤Real.sqrt π := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    dsimp [hi,lo]
    nlinarith
  have hm' := mul_le_mul_of_nonneg_left hwidth
    (show 0≤radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
      Real.exp (-(pre.length:ℝ)/4-(p.2.1:ℝ)^2/8) by
        positivity [radialWeylDensity_pos (d := (n+K)+1) (by omega),
          primaryShiftMajorantSliceConstant_nonneg t M S])
  rw [hindex]
  convert hm' using 1 <;> ring

theorem primaryGlobalOutputLabel_buffer_mass {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (i : FlatPartitionIndex (primaryGlobalFlatTree coords count ρ hρ).fromOne.length)
    (p : PrimaryGlobalLabel)
    (hi : primaryGlobalOutputLabel coords count ρ hρ i=some p) (hp : p.2.2=false)
    (hretain : 4*(p.1.1+3)≤(n+K)+1) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    (∫ ξ,(T.fromOne.program.evaluate.output ξ i)^2*
      sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure ((n+K)+1))≤
      3*ρ*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
        Real.exp (-(p.1.1:ℝ)/4-(p.2.1:ℝ)^2/8) := by
  let T := primaryGlobalFlatTree coords count ρ hρ
  obtain ⟨j,rfl⟩ := T.fromOne_leaves_bijective.2 i
  have heq : (primaryGlobalFlatTree coords count ρ hρ).outputEquiv.symm
      (T.fromOne.leaves j)=j :=
    (primaryGlobalFlatTree coords count ρ hρ).outputEquiv.symm_apply_apply j
  have hj : primaryGlobalLeafCode coords count ρ hρ 0 j=some p := by
    simpa only [primaryGlobalOutputLabel,heq] using hi
  exact (primaryGlobalBuffer_actual_mass hn hK t R M hR hscale hd e he a ha S hS hsum
    coords hnd count ρ hρ hρ' j p hj hp hretain).2

theorem primaryGlobalInputLabel_overlap_mass {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (i : FlatPartitionIndex (primaryGlobalFlatTree coords count ρ hρ).fromOne.length)
    (p : PrimaryGlobalLabel)
    (hi : primaryGlobalInputLabel coords count ρ hρ i=some p)
    (hretain : 4*(p.1.1+3)≤(n+K)+1) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    (∫ ξ,(T.fromOne.program.evaluate.input ξ i)^2*
      sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure ((n+K)+1))≤
      3*ρ*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
        Real.exp (-(p.1.1:ℝ)/4-(p.2.1:ℝ)^2/8) := by
  let T := primaryGlobalFlatTree coords count ρ hρ
  have hi' := hi
  dsimp only [primaryGlobalInputLabel,FlatCutTree.fromOne] at hi'
  cases hj : ((primaryGlobalFlatTree coords count ρ hρ).inputEquiv .initial ()).symm i with
  | inl u => simp [hj] at hi'
  | inr j =>
    have hlabel : primaryGlobalNodeCode coords count ρ hρ 0 j=p := by
      simpa only [hj,Option.some.injEq] using hi'
    have hieq : i=T.runInput .initial () j := by
      have hh := congrArg ((primaryGlobalFlatTree coords count ρ hρ).inputEquiv .initial ()) hj
      rw [Equiv.apply_symm_apply] at hh
      exact hh
    rw [hieq,← hlabel]
    exact (primaryGlobalOverlap_actual_mass hn hK t R M hR hscale hd e he a ha S hS hsum
      coords hnd count ρ hρ hρ' j (hlabel ▸ hretain)).2

end HighDimPolya

end
end
