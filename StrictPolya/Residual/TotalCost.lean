/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Channel.Blocks
public import StrictPolya.Random.Correction
public import StrictPolya.Residual.Damping
public import StrictPolya.Rows.Envelope
public import StrictPolya.Rows.FrameTranslation
public import StrictPolya.Rows.Unitary
import Mathlib.Tactic

/-! # The full cost of the deterministic commutator -/

/-! ## Measurability and row independence of infinite diagonal sums -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {ι : Type} {F G : Sample d → Ops d}


lemma diagonal_scale (A : Ops d) (c : ℝ) : diagonal (c • A) = c • diagonal A := rfl

lemma diagonal_pull (A : Ops d) (u : RowSymbol d) :
    diagonal (pull A (mulOp u)) = pull (diagonal A) (mulOp u) := by
  rw [pull_self A (mulOp_selfadjoint _),pull_self _ (mulOp_selfadjoint _)]
  unfold mulOp diagonalOp
  rw [diagonal_mul_right,diagonal_mul_left]

lemma diagonal_tsum {X : ι → Ops d} (hs : Summable X) (h : ∀ i, diagonal (X i) = X i) :
    diagonal (∑' i, X i) = ∑' i, X i := by
  have hc : Continuous (fun x : Ops d => diagonal x) :=
    continuous_block (B := fun A i => pairedFiniteBlockEntry A i i)
      (fun i => continuous_entry continuous_id i i)
  have ht := (hc.tendsto _).comp hs.hasSum
  have he (s : Finset ι) : diagonal (∑ i ∈ s, X i) = ∑ i ∈ s, X i := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      rfl
    | @insert i s hi ih => rw [Finset.sum_insert hi,diagonal_add,h,ih]
  suffices hlim : Tendsto (fun s : Finset ι => diagonal (∑ i ∈ s, X i)) atTop (𝓝 (∑' i, X i))
      from tendsto_nhds_unique ht hlim
  simp_rw [he]
  exact hs.hasSum

lemma entry_tsum {X : ι → Ops d} (hs : Summable X) (i j : Index (4*d)) :
    pairedFiniteBlockEntry (∑' k, X k) i j = ∑' k, pairedFiniteBlockEntry (X k) i j := by
  have hc : Continuous (fun A : Ops d => pairedFiniteBlockEntry A i j) :=
    continuous_entry continuous_id i j
  have ht := (hc.tendsto _).comp hs.hasSum
  have he (s : Finset ι) : pairedFiniteBlockEntry (∑ k ∈ s, X k) i j =
      ∑ k ∈ s, pairedFiniteBlockEntry (X k) i j := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,Finset.sum_empty]
      rfl
    | @insert k s hk ih => rw [Finset.sum_insert hk,Finset.sum_insert hk,entry_add,ih]
  symm
  apply HasSum.tsum_eq
  unfold HasSum
  simp_rw [← he]
  exact ht

/-- Properties of diagonal families preserved by all the local compressions. -/
structure Rowwise (F : Sample d → Ops d) : Prop where
  blocks : ∀ ω, diagonal (F ω) = F ω
  indep : ∀ i, Indep i (diag i F)
  fixed : ∀ ω ω' : Sample d, ω.2 = ω'.2 → F ω = F ω'
  meas : StronglyMeasurable F

namespace Rowwise

lemma const (h : diagonal A = A) : Rowwise (fun _ => A) :=
  ⟨fun _ => h,fun i => indep_const i _,fun _ _ _ => rfl,stronglyMeasurable_const⟩

lemma add (h : Rowwise F) (k : Rowwise G) : Rowwise (fun ω => F ω + G ω) := by
  refine ⟨fun ω => by rw [diagonal_add,h.blocks,k.blocks],?_,?_,h.meas.add k.meas⟩
  · intro i ω b
    simp only [diag,entry_add]
    exact congrArg₂ (· + ·) (h.indep i ω b) (k.indep i ω b)
  · intro ω ω' he
    rw [h.fixed _ _ he,k.fixed _ _ he]

lemma scale (h : Rowwise F) (c : ℝ) : Rowwise (fun ω => c • F ω) := by
  refine ⟨fun ω => by rw [diagonal_scale,h.blocks],?_,?_,h.meas.const_smul c⟩
  · intro i ω b
    exact congrArg (c • ·) (h.indep i ω b)
  · intro ω ω' he
    rw [h.fixed _ _ he]

lemma compress (h : Rowwise F) (u : RowSymbol d) :
    Rowwise (fun ω => pull (F ω) (mulOp u)) := by
  refine ⟨fun ω => by rw [diagonal_pull,h.blocks],?_,?_,(h.meas.const_mul _).mul_const _⟩
  · intro i ω b
    simp only [diag,pull_self _ (mulOp_selfadjoint u)]
    simp only [mulOp,diagonalOp,entry_weighted]
    exact congrArg (fun x => (u i).op * x * (u i).op) (h.indep i ω b)
  · intro ω ω' he
    rw [h.fixed _ _ he]

private lemma measurable_series {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Countable ι] {Y : ι → X → H →L[ℂ] H}
    (h : ∀ i, StronglyMeasurable (Y i)) : StronglyMeasurable (fun x => ∑' i, Y i x) :=
  StronglyMeasurable.tsum h

lemma series [Countable ι] {X : ι → Sample d → Ops d} (h : ∀ i, Rowwise (X i))
    (hs : ∀ ω, Summable (fun i => X i ω)) :
    Rowwise (fun ω => ∑' i, X i ω) := by
  refine ⟨fun ω => diagonal_tsum (hs ω) (fun i => (h i).blocks ω),?_,?_,
    measurable_series (Y := X) (fun i => (h i).meas)⟩
  · intro i ω b
    simp only [diag,entry_tsum (hs _)]
    exact tsum_congr (fun k => (h k).indep i ω b)
  · intro ω ω' he
    exact tsum_congr (fun k => (h k).fixed _ _ he)

lemma correction {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
    (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) : Rowwise (Random.correction hs hd) := by
  refine ⟨correction_diagonal hs hd,correction_indep hs hd,?_,(controlled hs hd).meas⟩
  rintro ⟨a,b⟩ ⟨a',b'⟩ (he : b=b')
  subst b'
  rfl

end Rowwise

end StrictPolya.Residual
end
end

/-! ## Uniform positive operator families on the shift space -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {ι : Type} {F G : Sample d → Ops d}


structure PositiveRows (F : Sample d → Ops d) : Prop extends Rowwise F where
  positive : ∀ ω, TracePos (F ω)
  finite : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, traceMass (F ω) ≤ C

namespace PositiveRows

lemma of_control (h : Rowwise F) (hp : ∀ ω, (F ω).IsPositive) (hc : Controlled F) :
    PositiveRows F := by
  obtain ⟨C,hC,hl⟩ := hc.uniform.bounded
  exact ⟨h,fun ω => ⟨hc.nuclear ω,hp ω⟩,C,hC,fun ω =>
    (Complex.re_le_norm _).trans ((norm_tr_le (hc.nuclear ω)).trans (hl ω))⟩

lemma control (h : PositiveRows F) : Controlled F := by
  obtain ⟨C,hC,hl⟩ := h.finite
  exact ⟨h.meas,TracePos.uniform h.positive hC hl⟩

lemma const (h : diagonal A = A) (ha : TracePos A) : PositiveRows (fun _ => A) :=
  ⟨.const h,fun _ => ha,traceMass A,ha.nonneg,fun _ => le_rfl⟩

lemma add (h : PositiveRows F) (k : PositiveRows G) :
    PositiveRows (fun ω => F ω + G ω) :=
  of_control (h.toRowwise.add k.toRowwise) (fun ω =>
    ((h.positive ω).add (k.positive ω)).positive) (h.control.add k.control)

lemma scale (h : PositiveRows F) {c : ℝ} (hc : 0 ≤ c) :
    PositiveRows (fun ω => c • F ω) := by
  obtain ⟨C,hC,hl⟩ := h.finite
  refine ⟨h.toRowwise.scale c,fun ω => (h.positive ω).scale hc,c*C,mul_nonneg hc hC,?_⟩
  intro ω
  rw [← account_one,account_scale,account_one]
  exact mul_le_mul_of_nonneg_left (hl ω) hc

lemma correction {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
    (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) : PositiveRows (Random.correction hs hd) :=
  of_control (.correction hs hd) (correction_positive hs hd) (controlled hs hd)

lemma by_bound {c : ℝ} (h : PositiveRows F) (k : Rowwise G) (hp : ∀ ω, TracePos (G ω))
    (hc : 0 ≤ c) (hb : ∀ ω, traceMass (G ω) ≤ c * traceMass (F ω)) : PositiveRows G := by
  obtain ⟨C,hC,hl⟩ := h.finite
  exact ⟨k,hp,c*C,mul_nonneg hc hC,fun ω => (hb ω).trans
    (mul_le_mul_of_nonneg_left (hl ω) hc)⟩

lemma step (h : PositiveRows F) (hd : 100000000 ≤ d) :
    PositiveRows (fun ω => Iteration.step hd (F ω)) := by
  refine h.by_bound (c := 0.26) ?_ (fun ω => Iteration.step_pos hd (h.positive ω))
    (by norm_num) (fun ω => ?_)
  · refine Rowwise.series (X := fun a ω => Iteration.piece hd (F ω) a)
      (fun a => ?_) (fun ω => (Iteration.pieces hd (h.positive ω)).summable)
    simp only [Iteration.piece,χ,mulOp_mul]
    exact (h.toRowwise.compress _).scale _
  · simpa only [account_one] using Iteration.step_bound hd (h.positive ω) (Weight.one d)

lemma solution (h : PositiveRows F) (hd : 100000000 ≤ d) :
    PositiveRows (fun ω => Iteration.solution hd (F ω)) := by
  have ht (n : ℕ) : PositiveRows (fun ω => Iteration.term hd (F ω) n) := by
    induction n with
    | zero => exact h
    | succ m ih => simp only [Iteration.term_succ]; exact ih.step hd
  refine h.by_bound (c := 0.74⁻¹) ?_ (fun ω => Iteration.positive hd (h.positive ω))
    (by norm_num) (fun ω => ?_)
  · exact Rowwise.series (X := fun n ω => Iteration.term hd (F ω) n)
      (fun n => (ht n).toRowwise) (fun ω => (Iteration.terms hd (h.positive ω)).summable)
  · simpa only [account_one] using Iteration.bound hd (h.positive ω) (Weight.one d)

end PositiveRows

end StrictPolya.Residual
end
end

/-! ## Identification with the weighted row traces -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {ι : Type} {F G : Sample d → Ops d}


def ordinary (hd : 100000000 ≤ d) : Ops d := mulOp (wbar hd)
def activeWeight (hd : 100000000 ≤ d) (ω : Sample d) : Ops d :=
  mulOp (fun i => w hd i ω)

lemma ordinary_weight (hd : 100000000 ≤ d) : Weight (ordinary hd) :=
  Weight.symbol _ (wbar_nonneg hd)

lemma active_weight (hd : 100000000 ≤ d) (ω : Sample d) : Weight (activeWeight hd ω) :=
  Weight.symbol _ (fun i => w_nonneg hd i ω)

lemma account_rows (u : RowSymbol d) (h : Nuclear A) :
    account (mulOp u) A = ∑ i, (tr ((u i).op * pairedFiniteBlockEntry A i i)).re := by
  rw [account,Channel.trace_diagonal (h.mul_left _),Complex.re_sum]
  rfl

lemma account_average (hd : 100000000 ≤ d) (h : Nuclear A) :
    account (ordinary hd) A = totalPrice hd A := account_rows _ h

lemma account_active (hd : 100000000 ≤ d) (ω : Sample d) (h : Nuclear (F ω)) :
    account (activeWeight hd ω) (F ω) = expenditure hd F ω := account_rows _ h

lemma account_integrable (hd : 100000000 ≤ d) (h : Controlled F) :
    Integrable (fun ω => account (activeWeight hd ω) (F ω)) (law d) := by
  simp_rw [fun ω => account_active hd ω (h.nuclear ω)]
  exact integrable_finsetSum _ fun i _ => (h.entry i).price_int hd i

def averageCost (hd : 100000000 ≤ d) (F : Sample d → Ops d) : ℝ :=
  ∫ ω, account (activeWeight hd ω) (F ω) ∂law d

lemma averageCost_const (hd : 100000000 ≤ d) (h : Nuclear A) :
    averageCost hd (fun _ => A) = totalPrice hd A := by
  unfold averageCost
  simp_rw [fun ω => account_active (F := fun _ => A) hd ω h]
  exact integral_expenditure hd h

lemma averageCost_add (hd : 100000000 ≤ d) (h : Controlled F) (k : Controlled G) :
    averageCost hd (fun ω => F ω + G ω) = averageCost hd F + averageCost hd G := by
  unfold averageCost
  simp_rw [fun ω => account_add (activeWeight hd ω) (h.nuclear ω) (k.nuclear ω)]
  exact integral_add (account_integrable hd h) (account_integrable hd k)

lemma averageCost_scale (hd : 100000000 ≤ d) (F : Sample d → Ops d) (c : ℝ) :
    averageCost hd (fun ω => c • F ω) = c * averageCost hd F := by
  simp_rw [averageCost,account_scale,integral_const_mul]

lemma averageCost_le {c : ℝ} (h : Controlled F) (k : Controlled G)
    (hl : ∀ ω, account (activeWeight hd ω) (F ω) ≤ c * account (activeWeight hd ω) (G ω)) :
    averageCost hd F ≤ c * averageCost hd G := by
  rw [averageCost,averageCost,← integral_const_mul]
  exact integral_mono (account_integrable hd h) ((account_integrable hd k).const_mul c) hl

lemma averageCost_eq (hd : 100000000 ≤ d) (h : Controlled F) :
    averageCost hd F = ∫ ω, expenditure hd F ω ∂law d :=
  integral_congr_ae (Eventually.of_forall (fun ω => account_active hd ω (h.nuclear ω)))

lemma averageCost_nonneg (hd : 100000000 ≤ d) (h : PositiveRows F) :
    0 ≤ averageCost hd F :=
  integral_nonneg fun ω => (h.positive ω).account_nonneg (active_weight hd ω).positive

lemma averageCost_solution (hd : 100000000 ≤ d) (h : PositiveRows F) :
    averageCost hd (fun ω => Iteration.solution hd (F ω)) ≤ 0.74⁻¹ * averageCost hd F :=
  averageCost_le (h.solution hd).control h.control (fun ω =>
    Iteration.bound hd (h.positive ω) (active_weight hd ω))

end StrictPolya.Residual
end
end

/-! ## Comparison of integrable row counts -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {ι : Type} {F G : Sample d → Ops d}


lemma PositiveRows.increase (hd : 100000000 ≤ d) (h : PositiveRows G)
    (hF : Rowwise F) (hc : Controlled F) (hs : ∀ ω, IsSelfAdjoint (F ω)) :
    (∫ ω, N hd (fun u => F u + G u) 1 ω - N hd F 1 ω ∂law d) ≤ averageCost hd G := by
  rw [averageCost_eq hd h.control]
  refine Random.increase hd (D := F) (E := G) hF.blocks h.blocks hc.nuclear h.control.nuclear
    hs (fun ω => (h.positive ω).positive) hF.indep h.indep ?_
    (fun i => (h.control.entry i).price_int hd i)
  intro i
  have h₁ := hc.entry i
  have h₂ := h.control.entry i
  have h₃ (ω : Sample d) := entry_selfAdjoint (hs ω) i
  have h₄ (ω : Sample d) := (positive_entry (h.positive ω).positive i).isSelfAdjoint
  exact ((h₁.add h₂).n_int hd i (fun ω => (h₃ ω).add (h₄ ω)) zero_lt_one).sub
    (h₁.n_int hd i h₃ zero_lt_one)

lemma PositiveRows.count_int (hd : 100000000 ≤ d) (h : PositiveRows F)
    {y : ℝ} (hy : 0 < y) : Integrable (N hd F y) (law d) :=
  h.control.N_int hd (fun ω => (h.positive ω).positive.isSelfAdjoint) hy

lemma count_sum_sa (hs : ∀ ω, IsSelfAdjoint (F ω)) (h : PositiveRows G) (ω : Sample d) :
    IsSelfAdjoint (F ω + G ω) :=
  (hs ω).add (h.positive ω).positive.isSelfAdjoint

lemma count_sum_int (hd : 100000000 ≤ d) (hc : Controlled F) (hs : ∀ ω, IsSelfAdjoint (F ω))
    (h : PositiveRows G) {y : ℝ} (hy : 0 < y) :
    Integrable (N hd (fun ω => F ω + G ω) y) (law d) :=
  (hc.add h.control).N_int hd (count_sum_sa hs h) hy

end StrictPolya.Residual
end
end

/-! ## Comparison of the head trace with the averaged row weight -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {ι : Type} {F G : Sample d → Ops d}

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hd : 100000000 ≤ d)


namespace Head

lemma lower : ∃ m : ℝ, 0 < m ∧ ∀ (i : Index (4*d)) ξ,
    m * (headSymbol d i ξ)^2 ≤ wbar hd i ξ := by
  choose m hm hb using wbar_lower hd
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  refine ⟨m i,hm i,fun j ξ => ?_⟩
  rw [headSymbol,maskOn_val]
  split
  · rename_i h
    rw [one_pow,mul_one]
    exact (hi j (Finset.mem_univ _)).trans (hb j ξ h.1)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact wbar_nonneg hd j ξ

lemma form_lower {m : ℝ}
    (h : ∀ (i : Index (4*d)) ξ, m * (headSymbol d i ξ)^2 ≤ wbar hd i ξ)
    (x : Vector d) : m * form (fullHead d) x ≤ form (ordinary hd) x := by
  let r : RowSymbol d := fun i => (wbar hd i).root
  have hr : r*r = wbar hd := funext fun i => RealSymbol.root_mul_self _ (wbar_nonneg hd i)
  have he : factorSquare (mulOp r) = ordinary hd := by
    rw [factorSquare,(mulOp_selfadjoint _).star_eq,mulOp_mul,hr]
    rfl
  have hp : factorSquare (mulOp (headSymbol d)) = fullHead d := by
    rw [factorSquare,(mulOp_selfadjoint _).star_eq]
    exact fullHead_idem _
  rw [← hp,← he,factorSquare_form,factorSquare_form,PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mulOp_subordinate,← mulOp_subordinate,← integral_const_mul]
  refine integral_mono ((integrable_weight (i := i) _ x).const_mul m)
    (integrable_weight (i := i) _ x) (fun ξ => ?_)
  rw [← mul_assoc,show (r i ξ)^2 = wbar hd i ξ from Real.sq_sqrt (wbar_nonneg hd _ _)]
  exact mul_le_mul_of_nonneg_right (h i ξ) (sq_nonneg _)

lemma conversion : ∃ R : ℝ, 0 < R ∧ ∀ A : Ops d, TracePos A →
    traceMass (pull A (fullHead d)) ≤ R * account (ordinary hd) A := by
  obtain ⟨m,hm,h⟩ := lower hd
  refine ⟨m⁻¹,inv_pos.mpr hm,fun A ha => ?_⟩
  rw [← account_one,account_cycle _ _ ha.nuclear,mul_one,star_eq_adjoint,adjoint_fullHead,
    fullHead_idem,← account_linear]
  refine account_test ha _ _ (fun x => ?_)
  rw [form_smul,le_inv_mul_iff₀ hm]
  exact form_lower hd h x

lemma contraction (x : Vector d) : ‖fullHead d x‖ ≤ ‖x‖ := by
  apply mulOp_contract (u := headSymbol d) _ x
  intro i ξ
  simp only [headSymbol,maskOn_val]
  split <;> norm_num

lemma pull_le (h : TracePos A) (hw : Weight W) :
    account W (pull A (fullHead d)) ≤ account W A :=
  hw.symbol_pull (u := headSymbol d) h contraction

end Head

end StrictPolya.Residual
end
end

/-! ## Compression of the deterministic diagonal to the active row supports -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 100000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {ι : Type} {F G : Sample d → Ops d}

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hd : 100000000 ≤ d)


def core : Operator d (4*d) := live d * derivativeDiagonal hs hd * live d

lemma diagonal_sa : IsSelfAdjoint (derivativeDiagonal hs hd) :=
  diagonal_selfAdjoint (corrected_selfAdjoint hs hd (fields hd))

lemma core_sa : IsSelfAdjoint (core hs hd) :=
  Average.sandwich_sa (isSelfAdjoint_iff'.mpr (adjoint_live d)) (diagonal_sa hs hd)

lemma core_diagonal : diagonal (core hs hd) = core hs hd := by
  have he : Rows.diagonal (derivativeDiagonal hs hd) = derivativeDiagonal hs hd :=
    diagonal_blocks (fun i => pairedFiniteBlockEntry (derivativeBase hs hd) i i)
  unfold core live rowProjection
  rw [diagonal_mul_right,diagonal_mul_left,he]

lemma core_nuclear [IsFiniteMeasure (volume.restrict Ω)] : Nuclear (core hs hd) :=
  ((diagonal_nuclear (corrected_nuclear hs hd (fields hd))).mul_left _).mul_right _

lemma core_weighted (a : Shift d) :
    a.weights.T (system d) * core hs hd * a.weights.T (system d) =
      a.weights.T (system d) * derivativeDiagonal hs hd * a.weights.T (system d) := by
  rw [core,← mul_assoc,← mul_assoc,T_live,mul_assoc,live_T]

lemma live_head (d : ℕ) : fullHead d * live d = fullHead d :=
  rowProjection_mul _ _ (fun _ _ h => h.1)

lemma head_mask_eq {i : Index (4*d)} (hi : head i) :
    headSymbol d i = maskOn (support_measurableSet i) := by
  ext ξ
  simp only [headSymbol,maskOn_val,fullHeadSupport,mem_ofPred_eq,hi,and_true]

lemma head_mask_zero {i : Index (4*d)} (hi : ¬head i) : (headSymbol d i).op = 0 := by
  apply norm_le_zero_iff.mp
  refine RealSymbol.op_norm_le _ le_rfl (fun ξ => ?_)
  simp [headSymbol,fullHeadSupport,hi]

lemma head_diagonal (B : Index (4*d) → ScalarOp d) :
    fullHead d * diagonalOp B * live d = fullHead d * diagonalOp B * fullHead d := by
  let e := fun i => (headSymbol d i).op
  let f := fun i : Index (4*d) => (maskOn (support_measurableSet (d := d) i)).op
  change diagonalOp e * diagonalOp B * diagonalOp f = diagonalOp e * diagonalOp B * diagonalOp e
  rw [diagonal_mul,diagonal_mul,diagonal_mul]
  refine congrArg diagonalOp (funext fun i => ?_)
  dsimp only [e,f]
  by_cases hi : head i
  · rw [head_mask_eq hi]
  rw [head_mask_zero hi,zero_mul,zero_mul,zero_mul]

lemma head_core : fullHead d * core hs hd =
    fullHead d * derivativeDiagonal hs hd * fullHead d := by
  rw [core,← mul_assoc,← mul_assoc,live_head]
  exact head_diagonal (fun i => pairedFiniteBlockEntry (derivativeBase hs hd) i i)

lemma head_sa (d : ℕ) : IsSelfAdjoint (fullHead d) :=
  isSelfAdjoint_iff'.mpr (adjoint_fullHead d)

lemma core_head : core hs hd * fullHead d =
    fullHead d * derivativeDiagonal hs hd * fullHead d := by
  have h := congrArg star (head_core hs hd)
  rwa [star_mul,(core_sa hs hd).star_eq,(head_sa d).star_eq,
    (Average.sandwich_sa (head_sa d) (diagonal_sa hs hd)).star_eq] at h

lemma head_commute : Commute (fullHead d) (core hs hd) :=
  (head_core hs hd).trans (core_head hs hd).symm

lemma modulation_head (q : Ambient d) : Commute (modulation q) (fullHead d) :=
  modulation_commute q (headSymbol d)

lemma difference_sa (q : Ambient d) : IsSelfAdjoint (modulationDifference hs hd q) :=
  Average.sandwich_sa (head_sa d)
    (((diagonal_sa hs hd).conjugate (modulation q)).sub (diagonal_sa hs hd))

lemma difference_head (q : Ambient d) :
    fullHead d * modulationDifference hs hd q * fullHead d = modulationDifference hs hd q := by
  unfold modulationDifference
  rw [← mul_assoc,← mul_assoc,fullHead_idem,mul_assoc,fullHead_idem]

set_option backward.isDefEq.respectTransparency true in
lemma difference_apply (q : Ambient d) (x : Vector d) :
    modulationDifference hs hd q (modulation q x) =
      modulation q (fullHead d (core hs hd x)) - core hs hd (modulation q (fullHead d x)) := by
  have he : adjoint (modulation q) (modulation q (fullHead d x)) = fullHead d x :=
    DFunLike.congr_fun (modulation_unitary q).1 (fullHead d x)
  have hq (u : Vector d) : modulation q (fullHead d u) = fullHead d (modulation q u) :=
    DFunLike.congr_fun (modulation_head q).eq u
  have hc := DFunLike.congr_fun (head_core hs hd) x
  have hc' := DFunLike.congr_fun (core_head hs hd) (modulation q x)
  simp only [modulationDifference,mul_apply_eq_comp,sub_apply,map_sub] at hc hc' ⊢
  simp only [hc,hq,hc']
  simp only [← hq,he]

end StrictPolya.Residual
end
end

/-! ## Compressed majorants of modulation differences -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {Ω : Set (Ambient d)} {hs : MeasurableSet Ω}


def translationPrice (Ω : Set (Ambient d)) (q : Ambient d) : ℝ :=
  1200 * phaseDensity d * translationLoss Ω q

lemma translationPrice_nonneg (Ω : Set (Ambient d)) (q : Ambient d) :
    0 ≤ translationPrice Ω q :=
  mul_nonneg (mul_nonneg (by norm_num) (phaseDensity_nonneg d)) (translationLoss_nonneg _ _)

lemma translationPrice_bounded (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q, translationPrice Ω q ≤ C := by
  have hi := spatialIndicator_integrable hs hf
  let I := ∫ x, ‖spatialIndicator Ω x‖
  have hp := mul_nonneg (show (0:ℝ) ≤ 1200 by norm_num) (phaseDensity_nonneg d)
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  refine ⟨1200 * phaseDensity d * (I + I),mul_nonneg hp (add_nonneg hI hI),fun q =>
    mul_le_mul_of_nonneg_left ?_ hp⟩
  refine (integral_mono (translationDifference_integrable hs hf q).norm
    (hi.norm.add (hi.comp_add_right q).norm) (fun x => norm_sub_le _ _)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hi.norm (hi.comp_add_right q).norm]
  exact congrArg (I + ·) (integral_add_right_eq_self (fun x => ‖spatialIndicator Ω x‖) q)

structure Motion (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) where
  U : Ambient d → Ops d
  pos : ∀ q, TracePos (U q)
  blocks : ∀ q, diagonal (U q) = U q
  dominates : ∀ q x, |form (modulationDifference hs hd q) x| ≤ form (U q) x
  price : ∀ q, account (ordinary hd) (U q) ≤ translationPrice Ω q
  finite : ∃ C : ℝ, 0 ≤ C ∧ ∀ q, traceMass (U q) ≤ C

namespace Motion

theorem exists_majorant (hf : volume Ω < ⊤)
    (h : ∀ q, OrderBound hd (modulationDifference hs hd q) (translationPrice Ω q)) :
    Nonempty (Motion hs hd) := by
  choose B hn hp hg ho ht using fun q => (h q).2
  have hb (q : Ambient d) : TracePos (B q) := ⟨hn q,hp q⟩
  have hb' (q : Ambient d) : account (ordinary hd) (B q) ≤ translationPrice Ω q :=
    (account_average hd (hn q)).trans_le (ht q)
  refine ⟨fun q => pull (B q) (fullHead d),(fun q => (hb q).conjugate _),?_,?_,?_,?_⟩
  · intro q
    rw [show fullHead d = mulOp (headSymbol d) by rfl,diagonal_pull,hg]
  · intro q x
    rw [form_pull,← difference_head hs hd q,form_conj (head_sa d)]
    exact ho q _
  · intro q
    exact (Head.pull_le (hb q) (ordinary_weight hd)).trans (hb' q)
  · obtain ⟨R,hR,hc⟩ := Head.conversion hd
    obtain ⟨C,hC,hu⟩ := translationPrice_bounded hs hf
    exact ⟨R*C,mul_nonneg hR.le hC,fun q => (hc _ (hb q)).trans
      (mul_le_mul_of_nonneg_left ((hb' q).trans (hu q)) hR.le)⟩

variable (M : Motion hs hd)

def V (q : Ambient d) : Ops d := pull (M.U q) (modulation q)

lemma V_pos (q : Ambient d) : TracePos (M.V q) := (M.pos q).conjugate _

lemma V_blocks (q : Ambient d) : diagonal (M.V q) = M.V q := by
  unfold V pull
  rw [star_eq_adjoint,adjoint_modulation]
  unfold modulation
  rw [diagonal_mul_right,diagonal_mul_left,M.blocks]

lemma V_mass (q : Ambient d) : traceMass (M.V q) = traceMass (M.U q) := by
  rw [← account_one,V,account_pull_unitary _ (M.pos q).nuclear (modulation_unitary q)
    (Commute.one_right _),account_one]

lemma V_price (q : Ambient d) : account (ordinary hd) (M.V q) ≤ translationPrice Ω q := by
  rw [V,account_pull_unitary (ordinary hd) (M.pos q).nuclear (modulation_unitary q)
    (modulation_commute q (wbar hd))]
  exact M.price q

end Motion

end StrictPolya.Residual
end
end

/-! ## Uniform trace estimates for both sides of a line commutator -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {Ω : Set (Ambient d)} {hs : MeasurableSet Ω}

namespace Motion
variable (M : Motion hs hd)


def both (b : Bool) (q : Ambient d) : Ops d := if b then M.U q else M.V q

lemma both_pos (b : Bool) (q : Ambient d) : TracePos (M.both b q) := by
  cases b
  · exact M.V_pos q
  exact M.pos q

lemma both_blocks (b : Bool) (q : Ambient d) : diagonal (M.both b q) = M.both b q := by
  cases b
  · exact M.V_blocks q
  exact M.blocks q

lemma both_price (b : Bool) (q : Ambient d) :
    account (ordinary hd) (M.both b q) ≤ translationPrice Ω q := by
  cases b
  · exact M.V_price q
  exact M.price q

lemma both_mass (b : Bool) (q : Ambient d) : traceMass (M.both b q) = traceMass (M.U q) := by
  cases b
  · exact M.V_mass q
  rfl

def component (n : ℕ) (j : Fin d) (b : Bool) (l : ℤ) :=
  mass (period d n) l • M.both b (waveVector n j l)

def directional (n : ℕ) (j : Fin d) (b : Bool) := ∑' l, M.component n j b l

lemma component_pos (n : ℕ) (j : Fin d) (b : Bool) (l : ℤ) : TracePos (M.component n j b l) :=
  (M.both_pos _ _).scale (mass_nonneg _ _)

lemma component_blocks (n : ℕ) (j : Fin d) (b : Bool) (l : ℤ) :
    diagonal (M.component n j b l) = M.component n j b l := by
  rw [component,diagonal_scale,both_blocks]

lemma mass_budget (d n : ℕ) : BoundedSum (mass (period d n)) 6 :=
  ⟨mass_nonneg _,mass_summable (period_ge d n),mass_le (period_ge d n)⟩

lemma component_bound (n : ℕ) (j : Fin d) (b : Bool) (hw : W.IsPositive) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ q, account W (M.both b q) ≤ C) :
    BoundedSum (fun l => account W (M.component n j b l)) (6*C) := by
  refine ((mass_budget d n).mul_right hC).bound
    (fun l => (M.component_pos _ _ _ _).account_nonneg hw) (fun l => ?_)
  rw [component,account_scale]
  exact mul_le_mul_of_nonneg_left (h _) (mass_nonneg _ _)

lemma mass_bound (n : ℕ) (j : Fin d) (b : Bool) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ q, traceMass (M.U q) ≤ C) :
    BoundedSum (fun l => traceMass (M.component n j b l)) (6*C) := by
  simpa only [account_one] using M.component_bound n j b isPositive_one hC (fun q => by
    rw [account_one,both_mass]
    exact h q)

lemma components (n : ℕ) (j : Fin d) (b : Bool) : PositiveSeries (M.component n j b) := by
  obtain ⟨C,hC,h⟩ := M.finite
  exact ⟨M.component_pos _ _ _,(M.mass_bound n j b hC h).summable⟩

lemma dir_pos (n : ℕ) (j : Fin d) (b : Bool) : TracePos (M.directional n j b) :=
  (M.components n j b).total

lemma dir_blocks (n : ℕ) (j : Fin d) (b : Bool) :
    diagonal (M.directional n j b) = M.directional n j b :=
  diagonal_tsum (M.components n j b).summable (M.component_blocks n j b)

lemma dir_finite : ∃ C : ℝ, 0 ≤ C ∧ ∀ n j b, traceMass (M.directional n j b) ≤ C := by
  obtain ⟨C,hC,h⟩ := M.finite
  refine ⟨6*C,by positivity,fun n j b => ?_⟩
  exact (M.components n j b).mass_sum.tsum_eq.symm.trans_le (M.mass_bound n j b hC h).total

def linePrice (Ω : Set (Ambient d)) (n : ℕ) (j : Fin d) :=
  ∑' l, mass (period d n) l * translationPrice Ω (waveVector n j l)

lemma linePrice_terms (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (n : ℕ) (j : Fin d) :
    Summable (fun l => mass (period d n) l * translationPrice Ω (waveVector n j l)) := by
  obtain ⟨C,hC,h⟩ := translationPrice_bounded hs hf
  exact Summable.of_nonneg_of_le (fun _ => mul_nonneg (mass_nonneg _ _)
    (translationPrice_nonneg _ _)) (fun l => mul_le_mul_of_nonneg_left (h _) (mass_nonneg _ _))
      ((mass_summable (period_ge d n)).mul_right C)

lemma linePrice_nonneg (Ω : Set (Ambient d)) (n : ℕ) (j : Fin d) :
    0 ≤ linePrice Ω n j :=
  tsum_nonneg (fun _ => mul_nonneg (mass_nonneg _ _) (translationPrice_nonneg _ _))

lemma dir_price (hf : volume Ω < ⊤) (n : ℕ) (j : Fin d) (b : Bool) :
    account (ordinary hd) (M.directional n j b) ≤ linePrice Ω n j := by
  refine hasSum_le ?_ ((M.components n j b).account_sum _) (linePrice_terms hs hf n j).hasSum
  intro l
  rw [component,account_scale]
  exact mul_le_mul_of_nonneg_left (M.both_price _ _) (mass_nonneg _ _)

end Motion

end StrictPolya.Residual
end
end

/-! ## A line commutator from the weak Fourier expansion -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {Ω : Set (Ambient d)} {hs : MeasurableSet Ω}


lemma scaled_domination {A U : H →L[ℂ] H} (ha : IsSelfAdjoint A)
    (hb : ∀ x, |form A x| ≤ form U x) {β : ℝ} (hβ : 0 < β)
    (α : ℂ) (x y : H) :
    2 * (α * ⟪y,A x⟫_ℂ).re ≤ β * (‖α‖ * form U y) + β⁻¹ * (‖α‖ * form U x) := by
  by_cases h : α = 0
  · simp [h]
  have he : ‖α / (‖α‖ : ℂ)‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]
  have hl := mul_le_mul_of_nonneg_left (phase_domination ha hb hβ he x y) (norm_nonneg α)
  rw [← inner_conj_symm,Complex.conj_re,inner_smul_right,← mul_assoc, mul_comm ‖α‖ 2,mul_assoc 2,
    ← Complex.re_ofReal_mul,← mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))] at hl
  exact hl.trans_eq (by ring)

namespace Motion
variable (M : Motion hs hd)

def gap (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) (j : Fin d) (i : LineIndex n)
    (x : Vector d) :=
  line j i (fullHead d (core hs hd x)) - core hs hd (line j i (fullHead d x))

lemma gap_sum (hs : MeasurableSet Ω) (hd : 100000000 ≤ d)
    (j : Fin d) (i : LineIndex n) (x y : Vector d) :
    HasSum (fun l => weightAt d i l *
      ⟪y,modulationDifference hs hd (waveVector n j l) (modulation (waveVector n j l) x)⟫_ℂ)
      ⟪y,gap hs hd j i x⟫_ℂ := by
  have ht := (line_series hd j i (core hs hd x) y).sub (line_series hd j i x (core hs hd y))
  simp only [symm_inner (core_sa hs hd)] at ht
  simp only [difference_apply,inner_sub_right,mul_sub,gap]
  exact ht

lemma component_block (j : Fin d) (i : LineIndex n) (l : ℤ) {β : ℝ} (hβ : 0 < β)
    (x y : Vector d) :
    2 * (weightAt d i l *
      ⟪y,modulationDifference hs hd (waveVector n j l) (modulation (waveVector n j l) x)⟫_ℂ).re ≤
      β * form (M.component n j true l) y + β⁻¹ * form (M.component n j false l) x := by
  have ht := scaled_domination (difference_sa hs hd (waveVector n j l)) (M.dominates _) hβ
    (weightAt d i l) (modulation (waveVector n j l) x) y
  rw [weight_norm] at ht
  simp only [component,form_smul,both,ite_true,Bool.false_eq_true,ite_false,V,form_pull]
  exact ht

lemma block (j : Fin d) (i : LineIndex n) {β : ℝ} (hβ : 0 < β) (x y : Vector d) :
    2 * (⟪gap hs hd j i x, y⟫_ℂ).re ≤
      β * form (M.directional n j true) y + β⁻¹ * form (M.directional n j false) x := by
  rw [← inner_conj_symm,Complex.conj_re]
  exact hasSum_le (fun l => M.component_block j i l hβ x y)
    ((Complex.hasSum_re (gap_sum hs hd j i x y)).mul_left _)
    ((((M.components n j true).form_sum y).mul_left β).add
      (((M.components n j false).form_sum x).mul_left β⁻¹))

end Motion

end StrictPolya.Residual
end
end

/-! ## The two-coordinate commutator and its positive majorants -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {Ω : Set (Ambient d)} {hs : MeasurableSet Ω}

namespace Motion
variable (M : Motion hs hd)

variable (a : Label)


def L (hd : 100000000 ≤ d) (a : Label) := line (a.2.1.i hd) a.2.2.1
def R (hd : 100000000 ≤ d) (a : Label) := line (a.2.1.j hd) a.2.2.2

lemma L_sa : IsSelfAdjoint (L hd a) := mulOp_selfadjoint (first hd a)
lemma R_sa : IsSelfAdjoint (R hd a) := mulOp_selfadjoint (second hd a)

lemma L_comm (u : RowSymbol d) : Commute (L hd a) (mulOp u) := mulOp_comm (first hd a) _
lemma R_comm (u : RowSymbol d) : Commute (R hd a) (mulOp u) := mulOp_comm (second hd a) _

def left (b : Bool) := M.directional a.1 (a.2.1.i hd) b
def right (b : Bool) := M.directional a.1 (a.2.1.j hd) b

def J₀ : Ops d := pull (M.right a true) (L hd a) + M.left a true
def K₀ : Ops d := M.right a false + pull (M.left a false) (R hd a)
def J : Ops d := shape a • M.J₀ a
def K : Ops d := (shape a)⁻¹ • M.K₀ a

lemma left_pos (b : Bool) : TracePos (M.left a b) := M.dir_pos _ _ _
lemma right_pos (b : Bool) : TracePos (M.right a b) := M.dir_pos _ _ _
lemma J₀_pos : TracePos (M.J₀ a) :=
  ((M.right_pos a true).conjugate _).add (M.left_pos _ _)
lemma K₀_pos : TracePos (M.K₀ a) :=
  (M.right_pos a false).add ((M.left_pos _ _).conjugate _)
lemma J_pos : TracePos (M.J a) := (M.J₀_pos a).scale (shape_pos _).le
lemma K_pos : TracePos (M.K a) := (M.K₀_pos a).scale (inv_nonneg.mpr (shape_pos _).le)

lemma J_blocks : diagonal (M.J a) = M.J a := by
  rw [J,diagonal_scale,J₀,diagonal_add,show L hd a = mulOp (first hd a) from rfl,
    diagonal_pull,left,right,dir_blocks,dir_blocks]

lemma K_blocks : diagonal (M.K a) = M.K a := by
  rw [K,diagonal_scale,K₀,diagonal_add,show R hd a = mulOp (second hd a) from rfl,
    diagonal_pull,left,right,dir_blocks,dir_blocks]

lemma split (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) (x : Vector d) :
    χ hd a (core hs hd x) - core hs hd (χ hd a x) =
      L hd a (gap hs hd (a.2.1.j hd) a.2.2.2 x) +
        gap hs hd (a.2.1.i hd) a.2.2.1 (R hd a x) := by
  have he : fullHead d (R hd a x) = R hd a (fullHead d x) :=
    DFunLike.congr_fun (R_comm (hd := hd) a (headSymbol d)).eq.symm x
  have hχ (u : Vector d) : χ hd a u = L hd a (R hd a (fullHead d u)) := by
    rw [χ_eq,mul_apply_eq_comp,mul_apply_eq_comp]
    rfl
  have hc := DFunLike.congr_fun (head_commute hs hd).eq (R hd a x)
  simp only [mul_apply_eq_comp] at hc
  rw [hχ,hχ,gap,gap,map_sub,hc,he]
  unfold L R
  rw [sub_add_sub_cancel]

lemma plane_block (x y : Vector d) :
    2 * (⟪χ hd a (core hs hd x) - core hs hd (χ hd a x), y⟫_ℂ).re ≤
      form (M.J a) y + form (M.K a) x := by
  have h₁ := M.block (a.2.1.j hd) a.2.2.2 (shape_pos a) x (L hd a y)
  have h₂ := M.block (a.2.1.i hd) a.2.2.1 (shape_pos a) (R hd a x) y
  rw [split,inner_add_left,symm_inner (L_sa a),Complex.add_re]
  simp only [J,K,J₀,K₀,left,right,form_smul,form_add,form_pull]
  linarith only [h₁,h₂]

end Motion

end StrictPolya.Residual
end
end

/-! ## Accounting for a single plane by overlap and counting -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {Ω : Set (Ambient d)} {hs : MeasurableSet Ω}


lemma pull_sum (A B C : Ops d) : pull (A+B) C = pull A C + pull B C := by
  rw [pull,mul_add,add_mul]
  rfl

lemma pull_scale (A B : Ops d) (r : ℝ) : pull (r • A) B = r • pull A B := by
  rw [pull,mul_smul_comm,smul_mul_assoc,pull]

lemma pull_swap (A : Ops d) {P Q : Ops d} (hc : Commute P Q) :
    pull (pull A P) Q = pull (pull A Q) P := by
  have he : star Q * star P = star P * star Q := by
    rw [← star_mul,← star_mul,hc.eq]
  simp only [pull,mul_assoc]
  rw [hc.eq,← mul_assoc,he,mul_assoc]

namespace Motion
variable (M : Motion hs hd) (a : Label)

def pair (n : ℕ) (I : Board) (b : Bool) :=
  M.directional n (I.j hd) b + M.directional n (I.i hd) b

def item : Ops d := labelMass a • (pull (M.J a) (χ hd a) + M.K a)
def total : Ops d := ∑' a, M.item a

lemma pair_pos (n : ℕ) (I : Board) (b : Bool) : TracePos (M.pair n I b) :=
  (M.dir_pos _ _ _).add (M.dir_pos _ _ _)

lemma item_pos : TracePos (M.item a) :=
  (((M.J_pos a).conjugate _).add (M.K_pos a)).scale (labelMass_pos a).le

lemma item_blocks : diagonal (M.item a) = M.item a := by
  rw [item,diagonal_scale,diagonal_add,χ,diagonal_pull,J_blocks,K_blocks]

lemma J_bound (hw : Weight W) :
    account W (pull (M.J₀ a) (χ hd a)) ≤ account W (pull (M.pair a.1 a.2.1 true) (χ hd a)) := by
  change _ ≤ account W (pull (M.right a true + M.left a true) (χ hd a))
  rw [J₀,pull_sum,pull_sum,account_add W
    (((M.right_pos a true).conjugate _).conjugate _).nuclear
    ((M.left_pos a true).conjugate _).nuclear,account_add W
    ((M.right_pos a true).conjugate _).nuclear ((M.left_pos a true).conjugate _).nuclear,
    pull_swap (Q := χ hd a) _ (L_comm (hd := hd) a (symbol hd a))]
  exact add_le_add (hw.line_pull ((M.right_pos a true).conjugate _) _ _) le_rfl

lemma K_bound (hw : Weight W) :
    account W (M.K₀ a) ≤ account W (M.pair a.1 a.2.1 false) := by
  change _ ≤ account W (M.right a false + M.left a false)
  rw [K₀,account_add W (M.right_pos a _).nuclear ((M.left_pos a _).conjugate _).nuclear,
    account_add W (M.right_pos a _).nuclear (M.left_pos a _).nuclear]
  exact add_le_add le_rfl (hw.line_pull (M.left_pos a false) _ _)

lemma item_bound (hw : Weight W) :
    account W (M.item a) ≤
      load a * account W (pull (M.pair a.1 a.2.1 true) (χ hd a)) +
      labelMass a * (shape a)⁻¹ * account W (M.pair a.1 a.2.1 false) := by
  rw [item,account_scale,account_add W ((M.J_pos a).conjugate _).nuclear (M.K_pos a).nuclear,
    J,pull_scale,K,account_scale,account_scale,mul_add,← mul_assoc,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (M.J_bound a hw) (load_pos a).le)
    (mul_le_mul_of_nonneg_left (M.K_bound a hw) (reciprocal_sum.nonneg a))

lemma corner_bound (hw : Weight W) (n : ℕ) (I : Board) :
    ∑ c : Corner n, account W (M.item (tile I c)) ≤
      priceAt n I * (account W (M.pair n I true) + account W (M.pair n I false)) := by
  refine le_trans (Finset.sum_le_sum (fun c _ => M.item_bound (tile I c) hw)) ?_
  have he (c : Corner n) : load (tile I c) = tau n I.1 * beta n := rfl
  simp_rw [he]
  rw [Finset.sum_add_distrib,mul_add,← Finset.mul_sum]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (hw.tiles (M.pair_pos n I true) hd I n)
      (mul_pos (tau_pos n I.1) (beta_pos n)).le).trans_eq
        (by rw [← mul_assoc,load_price])
  · change (∑ c : Corner n, labelMass (tile I c) * (shape (tile I c))⁻¹ *
      account W (M.pair n I false)) ≤ _
    rw [← Finset.sum_mul,reciprocal_price]

end Motion

end StrictPolya.Residual
end
end

/-! ## Total Cost -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {Ω : Set (Ambient d)} {hs : MeasurableSet Ω}

namespace Motion
variable (M : Motion hs hd)


lemma pair_account (W : Ops d) (n : ℕ) (I : Board) (b : Bool) :
    account W (M.pair n I b) =
      account W (M.directional n (I.j hd) b) + account W (M.directional n (I.i hd) b) :=
  account_add W (M.dir_pos _ _ _).nuclear (M.dir_pos _ _ _).nuclear

lemma items : PositiveSeries M.item := by
  obtain ⟨C,hC,h⟩ := M.dir_finite
  refine ⟨M.item_pos,?_⟩
  have hsum := planePrice_sum.mul_right
    (show 0 ≤ C + C + (C + C) by positivity)
  refine (hsum.labels (fun a => (M.item_pos a).nonneg) ?_).summable
  intro n I
  have ht := M.corner_bound (Weight.one d) n I
  rw [pair_account,pair_account] at ht
  simp only [account_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (h _ _ _) (h _ _ _)) (add_le_add (h _ _ _) (h _ _ _)))
    (priceAt_pos n I).le)

lemma total_pos : TracePos M.total := M.items.total
lemma total_blocks : diagonal M.total = M.total := diagonal_tsum M.items.summable M.item_blocks

def planeCharge (hd : 100000000 ≤ d) (Ω : Set (Ambient d)) (p : PlaneIndex) :=
  planePrice p * (2 * (linePrice Ω p.1 (p.2.j hd) + linePrice Ω p.1 (p.2.i hd)))

def modulationCost (hd : 100000000 ≤ d) (Ω : Set (Ambient d)) := ∑' p, planeCharge hd Ω p

lemma planeCharge_nonneg (hd : 100000000 ≤ d) (Ω : Set (Ambient d)) (p : PlaneIndex) :
    0 ≤ planeCharge hd Ω p := mul_nonneg (planePrice_pos _).le (mul_nonneg (by norm_num)
  (add_nonneg (linePrice_nonneg _ _ _) (linePrice_nonneg _ _ _)))

lemma modulationCost_nonneg (hd : 100000000 ≤ d) (Ω : Set (Ambient d)) :
    0 ≤ modulationCost hd Ω := tsum_nonneg (planeCharge_nonneg _ _)

lemma linePrice_bound {C : ℝ} (hC : 0 ≤ C) (h : ∀ q, translationPrice Ω q ≤ C)
    (n : ℕ) (j : Fin d) : linePrice Ω n j ≤ 6*C :=
  (((mass_budget d n).mul_right hC).bound
    (g := fun l => mass (period d n) l * translationPrice Ω (waveVector n j l))
    (fun _ => mul_nonneg (mass_nonneg _ _) (translationPrice_nonneg _ _))
    (fun _ => mul_le_mul_of_nonneg_left (h _) (mass_nonneg _ _))).total

lemma planeCharge_series (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Summable (planeCharge hd Ω) := by
  obtain ⟨C,hC,h⟩ := translationPrice_bounded hs hf
  have he (p : PlaneIndex) : planeCharge hd Ω p ≤ planePrice p * (2 * (6*C + 6*C)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (linePrice_bound hC h _ _) (linePrice_bound hC h _ _))
      (by norm_num)) (planePrice_pos _).le
  exact Summable.of_nonneg_of_le (planeCharge_nonneg _ _) he
    (planePrice_sum.summable.mul_right _)

lemma pair_price (hf : volume Ω < ⊤) (n : ℕ) (I : Board) (b : Bool) :
    account (ordinary hd) (M.pair n I b) ≤
      linePrice Ω n (I.j hd) + linePrice Ω n (I.i hd) := by
  rw [pair_account]
  exact add_le_add (M.dir_price hf _ _ _) (M.dir_price hf _ _ _)

lemma total_price (hf : volume Ω < ⊤) :
    account (ordinary hd) M.total ≤ modulationCost hd Ω := by
  have hs' : BoundedSum (planeCharge hd Ω) (modulationCost hd Ω) :=
    ⟨planeCharge_nonneg _ _,planeCharge_series _ hs hf,le_rfl⟩
  rw [total,← (M.items.account_sum _).tsum_eq]
  refine (hs'.labels (fun a => (M.item_pos a).account_nonneg (ordinary_weight hd).positive) ?_).total
  intro n I
  refine (M.corner_bound (ordinary_weight hd) n I).trans ?_
  rw [planeCharge,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (M.pair_price hf n I true)
    (M.pair_price hf n I false)) (priceAt_pos n I).le

end Motion

end StrictPolya.Residual
end
end
