/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Resolvent.Trace
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic

/-! # Nuclear expansions, the trace and positivity -/

/-! ## Rank-one expansions and trace class

We work with a summable family of rank-one operators. A weak expansion
suffices for the ideal properties and for the estimate of the trace norm.
For self-adjoint operators the converse follows from the compact spectral
theorem. -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable {A B : H →L[ℂ] G} {ι : Type}

/-- A nuclear expansion, in matrix elements with respect to arbitrary vectors. -/
structure Expansion (A : H →L[ℂ] G) (u : ι → H) (v : ι → G) : Prop where
  summable : Summable fun i => ‖u i‖ * ‖v i‖
  pairing : ∀ x y, HasSum (fun i => ⟪u i,x⟫_ℂ * ⟪y,v i⟫_ℂ) ⟪y,A x⟫_ℂ

/-- Trace class expressed by an absolutely convergent rank-one expansion. -/
def Nuclear (A : H →L[ℂ] G) : Prop :=
  ∃ (ι : Type) (u : ι → H) (v : ι → G), Expansion A u v

namespace Expansion
variable {u : ι → H} {v : ι → G}

theorem nuclear (h : Expansion A u v) : Nuclear A := ⟨ι,u,v,h⟩

theorem comp_left [CompleteSpace G] [CompleteSpace K] (h : Expansion A u v) (S : G →L[ℂ] K) :
    Expansion (S.comp A) u (S ∘ v) := by
  constructor
  · refine .of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      (h.summable.mul_left ‖S‖)
    rw [Function.comp_apply, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)
  intro x y
  simpa only [adjoint_inner_left, Function.comp_apply, comp_apply] using
    h.pairing x (adjoint S y)

theorem comp_right [CompleteSpace H] [CompleteSpace K] (h : Expansion A u v) (S : K →L[ℂ] H) :
    Expansion (A.comp S) (adjoint S ∘ u) v := by
  constructor
  · refine .of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      (h.summable.mul_left ‖adjoint S‖)
    rw [Function.comp_apply, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((adjoint S).le_opNorm _) (norm_nonneg _)
  intro x y
  simpa only [adjoint_inner_left, Function.comp_apply, comp_apply] using h.pairing (S x) y

theorem smul (h : Expansion A u v) (c : ℂ) :
    Expansion (c • A) u (fun i => c • v i) := by
  constructor
  · simpa only [norm_smul, mul_left_comm ‖c‖] using h.summable.mul_left ‖c‖
  intro x y
  simpa only [smul_apply, inner_smul_right, mul_left_comm c] using (h.pairing x y).mul_left c

theorem add {κ : Type} {x : κ → H} {y : κ → G}
    (h : Expansion A u v) (k : Expansion B x y) :
    Expansion (A+B) (Sum.elim u x) (Sum.elim v y) := by
  constructor
  · exact Summable.sum _ h.summable k.summable
  intro a b
  rw [add_apply, inner_add_right]
  exact HasSum.sum (h.pairing a b) (k.pairing a b)

theorem adj [CompleteSpace H] [CompleteSpace G] (h : Expansion A u v) : Expansion (adjoint A) v u := by
  constructor
  · simpa only [mul_comm] using h.summable
  intro x y
  rw [adjoint_inner_right]
  simpa only [Function.comp_def, map_mul, inner_conj_symm, mul_comm] using
    (h.pairing y x).map (starRingEnd ℂ) (by fun_prop)

theorem trace_norm_le (h : Expansion A u v) :
    extendedTraceNorm A ≤ ENNReal.ofReal (∑' i, ‖u i‖ * ‖v i‖) := by
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro n x hx y hy
  apply ENNReal.ofReal_le_ofReal
  have hs (j : Fin n) : Summable fun i => ‖⟪u i,x j⟫_ℂ * ⟪y j,v i⟫_ℂ‖ :=
    (h.pairing (x j) (y j)).summable.norm
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    (h.pairing (x j) (y j)).norm_le_of_bounded (hs j).hasSum (fun _ => le_rfl))).trans ?_
  have hsum : Summable (fun i => ∑ j, ‖⟪u i,x j⟫_ℂ * ⟪y j,v i⟫_ℂ‖) :=
    summable_sum (fun j _ => hs j)
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun j _ => hs j)]
  apply hsum.tsum_le_tsum _ h.summable
  intro i
  simp only [norm_mul, norm_inner_symm (y _) (v i)]
  exact orthonormal_inner_product_sum_le hx hy _ _

theorem traceClass (h : Expansion A u v) : IsTraceClass A :=
  h.trace_norm_le.trans_lt ENNReal.ofReal_lt_top

end Expansion

namespace Nuclear

theorem zero : Nuclear (0 : H →L[ℂ] G) := by
  exact ⟨Empty, Empty.elim, Empty.elim, (hasSum_fintype _).summable, fun x y => by simp⟩

theorem add (h : Nuclear A) (k : Nuclear B) : Nuclear (A+B) := by
  obtain ⟨_,_,_,ha⟩ := h
  obtain ⟨_,_,_,hb⟩ := k
  exact (ha.add hb).nuclear

theorem smul (h : Nuclear A) (c : ℂ) : Nuclear (c • A) := by
  obtain ⟨_,_,_,ha⟩ := h
  exact (ha.smul c).nuclear

theorem neg (h : Nuclear A) : Nuclear (-A) := by simpa using h.smul (-1)

theorem sub (h : Nuclear A) (k : Nuclear B) : Nuclear (A-B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem adj [CompleteSpace H] [CompleteSpace G] (h : Nuclear A) : Nuclear (adjoint A) := by
  obtain ⟨_,_,_,ha⟩ := h
  exact ha.adj.nuclear

theorem comp_left [CompleteSpace G] [CompleteSpace K] (h : Nuclear A) (S : G →L[ℂ] K) : Nuclear (S.comp A) := by
  obtain ⟨_,_,_,ha⟩ := h
  exact (ha.comp_left S).nuclear

theorem comp_right [CompleteSpace H] [CompleteSpace K] (h : Nuclear A) (S : K →L[ℂ] H) : Nuclear (A.comp S) := by
  obtain ⟨_,_,_,ha⟩ := h
  exact (ha.comp_right S).nuclear

theorem mul_left [CompleteSpace H] {A : H →L[ℂ] H} (h : Nuclear A) (B : H →L[ℂ] H) : Nuclear (B * A) :=
  h.comp_left B

theorem mul_right [CompleteSpace H] {A : H →L[ℂ] H} (h : Nuclear A) (B : H →L[ℂ] H) : Nuclear (A * B) :=
  h.comp_right B

theorem traceClass (h : Nuclear A) : IsTraceClass A := by
  obtain ⟨_,_,_,ha⟩ := h
  exact ha.traceClass

theorem compact [CompleteSpace H] [CompleteSpace G] (h : Nuclear A) : IsCompactOperator A := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
  exact isCompactOperator_of_extendedTraceNorm_finite A b h.traceClass

end Nuclear


/-- Any finite diagonal sum of absolute values is controlled by the trace norm. -/
lemma finite_diagonal_le {T : H →L[ℂ] H} (ht : IsTraceClass T)
    {b : ι → H} (hb : Orthonormal ℂ b) (s : Finset ι) :
    ∑ i ∈ s, ‖⟪b i,T (b i)⟫_ℂ‖ ≤ (extendedTraceNorm T).toReal := by
  let e := (Fintype.equivFin s).symm
  have hbe := (hb.comp (fun i : s => (i : ι)) Subtype.val_injective).comp e e.injective
  have hh := ENNReal.toReal_mono (ne_of_lt ht) (finite_orthonormal_trace_le T hbe hbe)
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => norm_nonneg _)] at hh
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp e]
  exact hh

lemma summable_diagonal {T : H →L[ℂ] H} (ht : IsTraceClass T)
    {b : ι → H} (hb : Orthonormal ℂ b) :
    Summable (fun i => ⟪b i,T (b i)⟫_ℂ) :=
  summable_norm_iff.mp (summable_of_sum_le (fun _ => norm_nonneg _) (finite_diagonal_le ht hb))

lemma eigenvalue_summable [CompleteSpace H] {T : H →L[ℂ] H} (ht : IsTraceClass T)
    (hc : IsCompactOperator T) (hs : IsSelfAdjoint T) :
    Summable (fun i : CompactEigenIndex T => ‖i.1‖) := by
  have h := (summable_diagonal ht (compactEigenbasis T hc hs).orthonormal).norm
  simpa only [compactEigenbasis_eigen T hc hs, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (compactEigenbasis T hc hs).orthonormal.norm_eq_one, one_pow, RCLike.ofReal_one, mul_one] using h

lemma spectral_expansion [CompleteSpace H] {T : H →L[ℂ] H} (ht : IsTraceClass T)
    (hc : IsCompactOperator T) (hs : IsSelfAdjoint T) :
    Expansion T (compactEigenbasis T hc hs) (T ∘ compactEigenbasis T hc hs) := by
  constructor
  · simpa only [Function.comp_apply, compactEigenbasis_eigen T hc hs, norm_smul,
      (compactEigenbasis T hc hs).orthonormal.norm_eq_one, mul_one, one_mul] using
      eigenvalue_summable ht hc hs
  intro x y
  simpa only [adjoint_inner_left, Function.comp_apply, mul_comm] using
    (compactEigenbasis T hc hs).hasSum_inner_mul_inner (adjoint T y) x

theorem nuclear_of_traceClass [CompleteSpace H] {T : H →L[ℂ] H}
    (ht : IsTraceClass T) (hs : IsSelfAdjoint T) : Nuclear T := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ H
  exact (spectral_expansion ht (isCompactOperator_of_extendedTraceNorm_finite T b ht) hs).nuclear

end StrictPolya
end
end

/-! ## Trace, cyclicity, and the continuous trace pairing

The trace is computed on an arbitrary Hilbert basis and agrees with
contraction of every nuclear expansion. This proves independence of the
basis, including on the kernel of a compact operator.
-/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

variable {ι κ : Type} {A B : H →L[ℂ] H}

/-- A fixed Hilbert basis, used only to define the trace. -/
def referenceBasis (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    HilbertBasis (exists_hilbertBasis ℂ H).choose ℂ H :=
  (exists_hilbertBasis ℂ H).choose_spec.choose

/-- The complex operator trace. Its use below is restricted to trace-class operators. -/
def tr (A : H →L[ℂ] H) : ℂ := ∑' i, ⟪referenceBasis H i,A (referenceBasis H i)⟫_ℂ

omit [CompleteSpace H] in
lemma basis_inner_sum_le (b : HilbertBasis κ ℂ H) (u v : H) :
    ∑' j, ‖⟪u,b j⟫_ℂ * ⟪b j,v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := by
  apply (b.summable_inner_mul_inner u v).norm.tsum_le_of_sum_le
  intro s
  let e := (Fintype.equivFin s).symm
  have h := (b.orthonormal.comp (fun i : s => (i : κ)) Subtype.val_injective).comp e e.injective
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp e]
  simp only [norm_mul, norm_inner_symm (b _) v]
  exact orthonormal_inner_product_sum_le h h _ _

omit [CompleteSpace H] in
theorem Expansion.diagonal {u v : ι → H} (h : Expansion A u v) (b : HilbertBasis κ ℂ H) :
    (∑' j, ⟪b j,A (b j)⟫_ℂ) = ∑' i, ⟪u i,v i⟫_ℂ := by
  let f (i : ι) (j : κ) := ⟪u i,b j⟫_ℂ * ⟪b j,v i⟫_ℂ
  have hf : Summable (Function.uncurry f) := by
    apply summable_norm_iff.mp
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    exact ⟨fun i => (b.summable_inner_mul_inner (u i) (v i)).norm,
      .of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
        (fun i => basis_inner_sum_le b (u i) (v i)) h.summable⟩
  calc
    _ = ∑' j, ∑' i, f i j := tsum_congr fun j => (h.pairing (b j) (b j)).tsum_eq.symm
    _ = ∑' i, ∑' j, f i j := hf.tsum_comm
    _ = _ := tsum_congr fun i => b.tsum_inner_mul_inner _ _

theorem Expansion.trace_eq {u v : ι → H} (h : Expansion A u v) :
    tr A = ∑' i, ⟪u i,v i⟫_ℂ := h.diagonal (referenceBasis H)

theorem Expansion.hasSum_trace {u v : ι → H} (h : Expansion A u v) :
    HasSum (fun i => ⟪u i,v i⟫_ℂ) (tr A) := by
  rw [h.trace_eq]
  exact (h.summable.of_norm_bounded fun i => norm_inner_le_norm _ _).hasSum

theorem tr_eq (h : Nuclear A) (b : HilbertBasis ι ℂ H) :
    tr A = ∑' i, ⟪b i,A (b i)⟫_ℂ := by
  obtain ⟨_, _, _, ha⟩ := h
  exact ha.trace_eq.trans (ha.diagonal b).symm

theorem hasSum_tr (h : Nuclear A) (b : HilbertBasis ι ℂ H) :
    HasSum (fun i => ⟪b i,A (b i)⟫_ℂ) (tr A) := by
  rw [tr_eq h b]
  exact (summable_diagonal h.traceClass b.orthonormal).hasSum

theorem norm_tr_le (h : Nuclear A) : ‖tr A‖ ≤ (extendedTraceNorm A).toReal := by
  have hs := (summable_diagonal h.traceClass (referenceBasis H).orthonormal).norm
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_of_sum_le (finite_diagonal_le h.traceClass (referenceBasis H).orthonormal))

@[simp] theorem tr_zero : tr (0 : H →L[ℂ] H) = 0 := by simp [tr]

theorem tr_add (ha : Nuclear A) (hb : Nuclear B) : tr (A+B) = tr A + tr B := by
  simp only [tr, add_apply, inner_add_right]
  exact (summable_diagonal ha.traceClass (referenceBasis H).orthonormal).tsum_add
    (summable_diagonal hb.traceClass (referenceBasis H).orthonormal)

theorem tr_sub (ha : Nuclear A) (hb : Nuclear B) : tr (A-B) = tr A - tr B := by
  simp only [tr, sub_apply, inner_sub_right]
  exact (summable_diagonal ha.traceClass (referenceBasis H).orthonormal).tsum_sub
    (summable_diagonal hb.traceClass (referenceBasis H).orthonormal)

theorem tr_smul (c : ℂ) (A : H →L[ℂ] H) : tr (c • A) = c * tr A := by
  simp only [tr, smul_apply, inner_smul_right, tsum_mul_left]

theorem tr_adjoint (A : H →L[ℂ] H) : tr (adjoint A) = conj (tr A) := by
  simp only [tr, adjoint_inner_right, ← inner_conj_symm (A _) _, Complex.conj_tsum]

theorem tr_comp_comm {T : H →L[ℂ] G} (h : Nuclear T) (S : G →L[ℂ] H) :
    tr (S.comp T) = tr (T.comp S) := by
  obtain ⟨_, _, _, hT⟩ := h
  rw [(hT.comp_left S).trace_eq, (hT.comp_right S).trace_eq]
  simp only [Function.comp_apply, adjoint_inner_left]

theorem tr_mul_comm (h : Nuclear A) (B : H →L[ℂ] H) : tr (B*A) = tr (A*B) :=
  tr_comp_comm h B

theorem norm_tr_mul_le (h : Nuclear A) :
    ∃ C : ℝ, ∀ B : H →L[ℂ] H, ‖tr (B*A)‖ ≤ C * ‖B‖ := by
  obtain ⟨ι,u,v,ha⟩ := h
  refine ⟨∑' i, ‖u i‖ * ‖v i‖, fun B => ?_⟩
  apply (ha.comp_left B).hasSum_trace.norm_le_of_bounded (ha.summable.hasSum.mul_right ‖B‖)
  intro i
  rw [Function.comp_apply, mul_assoc, mul_comm ‖v i‖]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))

/-- The continuous functional R ↦ tr(R A) associated to a nuclear operator. -/
def traceFun (h : Nuclear A) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun R => tr (R * A)
      map_add' := fun R S => by rw [add_mul, tr_add (h.mul_left R) (h.mul_left S)]
      map_smul' := fun c R => by rw [smul_mul_assoc, tr_smul]; rfl }
    (norm_tr_mul_le h).choose (norm_tr_mul_le h).choose_spec

theorem traceFun_apply (h : Nuclear A) (B : H →L[ℂ] H) : traceFun h B = tr (B*A) := rfl

end StrictPolya
end
end

/-! ## Testing quadratic form estimates on positive trace class operators -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}

theorem eigen_nonneg (hc : IsCompactOperator A) (hp : A.IsPositive)
    (i : CompactEigenIndex A) : 0 ≤ i.1.re := by
  let b := compactEigenbasis A hc hp.isSelfAdjoint
  have hh : 0 ≤ (⟪b i,A (b i)⟫_ℂ).re := hp.re_inner_nonneg_right _
  rw [compactEigenbasis_eigen A hc hp.isSelfAdjoint i, inner_smul_right,
    inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one] at hh
  exact hh

lemma spectral_diagonal (hc : IsCompactOperator A) (hs : IsSelfAdjoint A)
    (i : CompactEigenIndex A) (L : H →L[ℂ] H) :
    ⟪compactEigenbasis A hc hs i,(L*A) (compactEigenbasis A hc hs i)⟫_ℂ =
      i.1.re • ⟪compactEigenbasis A hc hs i,L (compactEigenbasis A hc hs i)⟫_ℂ := by
  change ⟪_,L (A _)⟫_ℂ = _
  rw [compactEigenbasis_eigen A hc hs i, map_smul, inner_smul_right, ← Complex.coe_smul,
    Complex.conj_eq_iff_re.mp (compactEigenbasis_conj A hc hs i)]
  rfl

theorem trace_form_le (ha : Nuclear A) (hp : A.IsPositive)
    (L R : H →L[ℂ] H) (l r : ℂ →L[ℝ] ℝ) (h : ∀ x, l ⟪x,L x⟫_ℂ ≤ r ⟪x,R x⟫_ℂ) :
    l (tr (L*A)) ≤ r (tr (R*A)) := by
  let b := compactEigenbasis A ha.compact hp.isSelfAdjoint
  apply hasSum_le _ (l.hasSum (hasSum_tr (ha.mul_left L) b))
    (r.hasSum (hasSum_tr (ha.mul_left R) b))
  intro i
  simp only [b, spectral_diagonal, map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h _) (eigen_nonneg ha.compact hp i)

theorem trace_mono (ha : Nuclear A) (hp : A.IsPositive)
    (L R : H →L[ℂ] H) (h : ∀ x, (⟪x,L x⟫_ℂ).re ≤ (⟪x,R x⟫_ℂ).re) :
    (tr (L*A)).re ≤ (tr (R*A)).re :=
  trace_form_le ha hp _ _ Complex.reCLM Complex.reCLM h

theorem trace_nonneg (ha : Nuclear A) (hp : A.IsPositive) (hb : B.IsPositive) :
    0 ≤ (tr (B*A)).re := by
  simpa [tr] using trace_mono ha hp 0 B (by
    intro x
    simp only [zero_apply, inner_zero_right, Complex.zero_re]
    exact hb.re_inner_nonneg_right x)

lemma sandwich_uniform (ha : Nuclear A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L R : H →L[ℂ] H, ‖L‖ ≤ 1 → ‖R‖ ≤ 1 →
      (extendedTraceNorm (L*A*R)).toReal ≤ C := by
  obtain ⟨ι,u,v,h⟩ := ha
  refine ⟨∑' i, ‖u i‖ * ‖v i‖, tsum_nonneg fun _ => by positivity, ?_⟩
  intro L R hl hr
  have hs := (h.comp_left L).comp_right R
  apply le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs.trace_norm_le)
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ => by positivity)]
  apply hs.summable.tsum_le_tsum _ h.summable
  intro i
  have h' : ‖adjoint R‖ ≤ 1 := by simpa only [adjoint.norm_map] using hr
  exact mul_le_mul (by simpa using (adjoint R).le_of_opNorm_le h' (u i))
    (by simpa using L.le_of_opNorm_le hl (v i)) (norm_nonneg _) (norm_nonneg _)

end StrictPolya
end
end
