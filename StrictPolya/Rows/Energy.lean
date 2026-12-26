/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Replacement
public import HighDimPolya.Pairing.Masks
public import StrictPolya.Geometry.Defs
public import StrictPolya.Trace.Cone
import Mathlib.Tactic

/-! # The row representation and Hilbert–Schmidt energy -/

/-! ## Weighted rows on the full Fourier space -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

/-- The central row is `none`. The signed steps use zero-based finite indices. -/
abbrev Index (n : ℕ) := Option (Fin n)

/-- One row in angular frequency variables, with measure `(2π)⁻ᵈ dξ`. -/
abbrev Frequency (d : ℕ) := Lp ℂ 2 (angularFrequencyMeasure d)

abbrev ScalarOp (d : ℕ) := Frequency d →L[ℂ] Frequency d
abbrev RowSpace (d n : ℕ) := PiLp 2 (fun _ : Index n => Frequency d)
abbrev Operator (d n : ℕ) := RowSpace d n →L[ℂ] RowSpace d n
abbrev DomainRows {d : ℕ} (Ω : Set (Ambient d)) (n : ℕ) :=
  PiLp 2 (fun _ : Index n => ComplexDomainL2 Ω)

/-- The input and output entries of the partition are square roots of the
manuscript's masks. In particular their squares are the entries of the
diagonal interchange. -/
abbrev System (d n : ℕ) := FlatPartitionSystem d (Index n)

variable {d n : ℕ}

/-- The two ordered lists each contain both signs of every axis. -/
def axis (i : Fin (4*d)) : Fin d :=
  ⟨(i.val / 2) % d, Nat.mod_lt _ (by have := i.isLt; omega)⟩

def firstList (i : Fin (4*d)) : Bool := decide (i.val < 2*d)
def sign (i : Fin (4*d)) : ℝ := if i.val % 2 = 0 then 1 else -1
def signedCoord (i : Fin (4*d)) (ξ : Ambient d) : ℝ := sign i * ξ (axis i)

/-- A real bounded Borel function with its pointwise representative. -/
structure RealSymbol (d : ℕ) where
  val : Ambient d → ℝ
  meas : Measurable val
  bound : ∃ C, ∀ ξ, |val ξ| ≤ C

namespace RealSymbol

instance : CoeFun (RealSymbol d) (fun _ => Ambient d → ℝ) := ⟨val⟩

theorem mem (b : RealSymbol d) :
    MemLp (fun ξ => (b ξ : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  obtain ⟨c,hc⟩ := b.bound
  apply memLp_top_of_bound (Complex.measurable_ofReal.comp b.meas).aestronglyMeasurable c
  filter_upwards with ξ
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hc ξ

def lp (b : RealSymbol d) : Lp ℂ ⊤ (angularFrequencyMeasure d) := b.mem.toLp _

def op (b : RealSymbol d) : ScalarOp d :=
  boundedMultiplier (angularFrequencyMeasure d) b.lp

theorem coeFn (b : RealSymbol d) (u : Frequency d) :
    (b.op u : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (b ξ : ℂ) * u ξ := by
  filter_upwards [boundedMultiplier_coeFn _ b.lp u, b.mem.coeFn_toLp] with ξ h h'
  change b.lp ξ = (b ξ : ℂ) at h'
  exact h.trans (congrArg (· * u ξ) h')

@[simp] theorem adjoint_op (b : RealSymbol d) : adjoint b.op = b.op := by
  have he : star b.lp = b.lp := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star b.lp, b.mem.coeFn_toLp] with ξ h h'
    change b.lp ξ = (b ξ : ℂ) at h'
    simp only [h, Pi.star_apply, h', Complex.star_def, Complex.conj_ofReal]
  rw [op, boundedMultiplier_adjoint, he]

theorem selfAdjoint (b : RealSymbol d) : IsSelfAdjoint b.op :=
  isSelfAdjoint_iff'.mpr b.adjoint_op

def root (b : RealSymbol d) : RealSymbol d where
  val ξ := Real.sqrt (b ξ)
  meas := b.meas.sqrt
  bound := by
    obtain ⟨C,hC⟩ := b.bound
    refine ⟨Real.sqrt C, fun ξ => ?_⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hC ξ))

end RealSymbol

/-- A nonnegative integrable multiplier and its integrable dominating
multiplier. At a common zero the ratio is zero by real division. -/
structure Weights (d : ℕ) where
  Q : RealSymbol d
  Γ : RealSymbol d
  nonneg : ∀ ξ, 0 ≤ Q ξ
  le : ∀ ξ, Q ξ ≤ Γ ξ
  integrable : Integrable Γ.val (angularFrequencyMeasure d)

namespace Weights
variable (W : Weights d)

theorem gamma_nonneg (ξ : Ambient d) : 0 ≤ W.Γ ξ := (W.nonneg ξ).trans (W.le ξ)

theorem integrable_q : Integrable W.Q.val (angularFrequencyMeasure d) := by
  apply W.integrable.mono' W.Q.meas.aestronglyMeasurable
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (W.nonneg ξ)]
  exact W.le ξ

theorem ratio_bounds (ξ : Ambient d) : 0 ≤ W.Q ξ / W.Γ ξ ∧ W.Q ξ / W.Γ ξ ≤ 1 := by
  refine ⟨div_nonneg (W.nonneg ξ) (W.gamma_nonneg ξ), ?_⟩
  rcases (W.gamma_nonneg ξ).eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · exact (div_le_one h).mpr (W.le ξ)

theorem root_bound (ξ : Ambient d) : Real.sqrt (W.Q ξ / W.Γ ξ) ≤ 1 :=
  (Real.sqrt_le_sqrt (W.ratio_bounds ξ).2).trans_eq Real.sqrt_one

/-- The row multiplier `sqrt(bᵢ Q / Γ)` acts as zero outside its support. -/
def rootWeight (S : System d n) (i : Index n) : RealSymbol d where
  val ξ := S.output ξ i * Real.sqrt (W.Q ξ / W.Γ ξ)
  meas := (S.output_measurable i).mul ((W.Q.meas.div W.Γ.meas).sqrt)
  bound := by
    refine ⟨1, fun ξ => ?_⟩
    rw [abs_of_nonneg (mul_nonneg (S.output_bounds ξ i).1 (Real.sqrt_nonneg _))]
    exact (mul_le_of_le_one_right (S.output_bounds ξ i).1 (W.root_bound ξ)).trans
      (S.output_bounds ξ i).2

def T (S : System d n) : Operator d n :=
  pairedFiniteBlockDiagonal (fun i => (W.rootWeight S i).op)

/-- The inclusive weighted spectral count at any positive level. -/
def count (S : System d n) (D : Operator d n) (y : ℝ) : ℕ :=
  compactInclusiveCount (W.T S * D * W.T S) y

end Weights

/-- The sum of the diagonal blocks of an operator, acting on the row sum. -/
def diagonal (D : Operator d n) : Operator d n :=
  pairedFiniteBlockDiagonal (fun i => pairedFiniteBlockEntry D i i)

/-- Apply a finite matrix of operators to an orthogonal sum. -/
def blockMatrix (A : Index n → Index n → ScalarOp d) : Operator d n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Index n => Frequency d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => ∑ j, (A i j).comp (PiLp.proj 2 _ j)))

theorem blockMatrix_apply (A : Index n → Index n → ScalarOp d)
    (v : RowSpace d n) (i : Index n) : blockMatrix A v i = ∑ j, A i j (v j) := by
  change (∑ j, (A i j).comp (PiLp.proj 2 (fun _ : Index n => Frequency d) j)) v = _
  simp only [sum_apply, comp_apply, PiLp.proj_apply]

theorem rotation_bound (S : System d n) (ξ : Ambient d) (i j : Index n) :
    |S.rotation ξ i j| ≤ 1 := by
  have hsum : ∑ k, (S.rotation ξ i k)^2 = 1 := by
    have h := congrArg (fun M : Matrix (Index n) (Index n) ℝ => M i i) (S.orthogonal ξ)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using h
  have h := (Finset.single_le_sum (s := Finset.univ) (f := fun k => (S.rotation ξ i k)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hsum
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

def rotationEntry (S : System d n) (i j : Index n) : RealSymbol d where
  val ξ := S.rotation ξ i j
  meas := S.rotation_measurable i j
  bound := ⟨1, fun ξ => rotation_bound S ξ i j⟩

def rotate (S : System d n) : Operator d n :=
  blockMatrix (fun i j => (rotationEntry S i j).op)

/-- The rotated compression before the row scaling. -/
def base {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (Γ : RealSymbol d) (S : System d n) : Operator d n :=
  let R := rotate S
  R * pairedFiniteBlockDiagonal
    (fun _ : Index n => Γ.root.op * domainFourierProjection hs * Γ.root.op) * adjoint R

end StrictPolya.Rows
end
end

/-! ## Compact diagonal sums, with multiplicity at an inclusive level -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

open Module.End

section
variable {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i,NormedAddCommGroup (H i)]
  [∀ i,InnerProductSpace ℂ (H i)] [∀ i,CompleteSpace (H i)]
  (B : ∀ i,H i →L[ℂ] H i)

def diagonalIndexEquiv
    (hc : ∀ i,IsCompactOperator (B i)) (hb : ∀ i,IsSelfAdjoint (B i))
    {s : ℝ} (hs : 0<s) (μ : ℂ) (hμ : s ≤ μ.re) :
    compactEigenspaceIndex (pairedFiniteBlockDiagonal B) μ ≃ (Σ i,compactEigenspaceIndex (B i) μ) := by
  let e := blockDiagonalEigenspaceEquiv B μ
  letI : ∀ i,Fintype (compactEigenspaceIndex (B i) μ) := fun i =>
    @Fintype.ofFinite _ (compactEigenspaceIndex_finite_above (B i) (hc i) (hb i) hs hμ)
  letI : ∀ i,FiniteDimensional ℂ (eigenspace (B i).toLinearMap μ) := fun i =>
    (compactEigenspaceHilbertBasis (B i) μ).toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  letI := e.symm.finiteDimensional
  letI := (compactEigenspaceHilbertBasis (pairedFiniteBlockDiagonal B) μ).orthonormal.linearIndependent.finite
  letI := Fintype.ofFinite (compactEigenspaceIndex (pairedFiniteBlockDiagonal B) μ)
  apply Fintype.equivOfCardEq
  rw [← Module.finrank_eq_card_basis (compactEigenspaceHilbertBasis
    (pairedFiniteBlockDiagonal B) μ).toOrthonormalBasis.toBasis, e.finrank_eq,Module.finrank_pi_fintype,Fintype.card_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    Module.finrank_eq_card_basis (compactEigenspaceHilbertBasis (B i) μ).toOrthonormalBasis.toBasis

/-- Counting on the diagonal commutes with the orthogonal direct sum,
including eigenvalues exactly equal to the positive level. -/
theorem compactInclusiveCount_diagonal
    (hc : ∀ i,IsCompactOperator (B i)) (hb : ∀ i,IsSelfAdjoint (B i))
    {s : ℝ} (hs : 0<s) :
    compactInclusiveCount (pairedFiniteBlockDiagonal B) s = ∑ i,compactInclusiveCount (B i) s := by
  let J := fun i => {j : CompactEigenIndex (B i) | s ≤ j.1.re}
  let : ∀ i,Finite (J i) := fun i => (compactEigenbasis_threshold_finite (B i) (hc i) (hb i) hs).to_subtype
  let A := pairedFiniteBlockDiagonal B
  let e := diagonalIndexEquiv B hc hb hs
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

variable {G : ι → Type*} [∀ i,NormedAddCommGroup (G i)] [∀ i,InnerProductSpace ℂ (G i)]

omit [∀ i,CompleteSpace (H i)] in
theorem blockMap_compact (L : ∀ i, H i →L[ℂ] G i) (hc : ∀ i, IsCompactOperator (L i)) :
    IsCompactOperator (pairedFiniteBlockMap L) := by
  have he : pairedFiniteBlockMap L = ∑ i,
      (pairedFiniteBlockInclusion (blocks := G) i).comp ((L i).comp (PiLp.proj 2 H i)) := by
    ext v i
    simp
  rw [he]
  change (∑ i, (pairedFiniteBlockInclusion (blocks := G) i).comp
    ((L i).comp (PiLp.proj 2 H i))) ∈ compactOperator (RingHom.id ℂ) _ _
  apply Submodule.sum_mem
  intro i _
  exact ((hc i).comp_clm (PiLp.proj 2 H i)).clm_comp (pairedFiniteBlockInclusion i)

omit [∀ i,CompleteSpace (H i)] in
theorem blockDiagonal_compact (hc : ∀ i, IsCompactOperator (B i)) :
    IsCompactOperator (pairedFiniteBlockDiagonal B) :=
  blockMap_compact B hc

end

variable {d n : ℕ}

theorem entry_compact {D : Operator d n} (hc : IsCompactOperator D) (i j : Index n) :
    IsCompactOperator (pairedFiniteBlockEntry D i j) :=
  (hc.comp_clm (pairedFiniteBlockInclusion (blocks := fun _ : Index n => Frequency d) j)).clm_comp
    (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Index n => Frequency d) i)

theorem entry_selfAdjoint {D : Operator d n} (hs : IsSelfAdjoint D) (i : Index n) :
    IsSelfAdjoint (pairedFiniteBlockEntry D i i) := by
  apply isSelfAdjoint_iff'.mpr
  rw [← pairedFiniteBlockEntry_adjoint D i i, isSelfAdjoint_iff'.mp hs]

theorem diagonal_compact {D : Operator d n} (hc : IsCompactOperator D) :
    IsCompactOperator (diagonal D) :=
  blockDiagonal_compact _ (fun i => entry_compact hc i i)

theorem diagonal_selfAdjoint {D : Operator d n} (hs : IsSelfAdjoint D) :
    IsSelfAdjoint (diagonal D) :=
  pairedFiniteBlockDiagonal_isSelfAdjoint _ (entry_selfAdjoint hs)

theorem diagonal_count {D : Operator d n} (hc : IsCompactOperator D) (hs : IsSelfAdjoint D)
    {y : ℝ} (hy : 0 < y) :
    compactInclusiveCount (diagonal D) y =
      ∑ i, compactInclusiveCount (pairedFiniteBlockEntry D i i) y :=
  compactInclusiveCount_diagonal _ (fun i => entry_compact hc i i) (entry_selfAdjoint hs) hy

theorem diagonal_mul_left (A : Index n → ScalarOp d) (D : Operator d n) :
    diagonal (pairedFiniteBlockDiagonal A * D) = pairedFiniteBlockDiagonal A * diagonal D := rfl

theorem diagonal_mul_right (D : Operator d n) (A : Index n → ScalarOp d) :
    diagonal (D * pairedFiniteBlockDiagonal A) = diagonal D * pairedFiniteBlockDiagonal A := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  simp only [diagonal, pairedFiniteBlockDiagonal_apply, pairedFiniteBlockEntry_apply,
    mul_apply_eq_comp]
  apply congrArg (fun x => D x i)
  apply PiLp.ext
  intro j
  simp only [pairedFiniteBlockDiagonal_apply, PiLp.single_apply]
  split
  · subst j; rfl
  · exact map_zero _

end StrictPolya.Rows
end
end

/-! ## Ordered Givens rotations and diagonal interchange -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

open Matrix
variable {d n : ℕ}

/-- The coordinate-plane rotation at one signed step. -/
def givens (k : Fin n) (θ : ℝ) : Matrix (Index n) (Index n) ℝ
  | none,none => Real.cos θ
  | none,some j => if j=k then -Real.sin θ else 0
  | some i,none => if i=k then Real.sin θ else 0
  | some i,some j =>
      if i=k then (if j=k then Real.cos θ else 0)
      else if i=j then 1 else 0

lemma givens_orthogonal (k : Fin n) (θ : ℝ) :
    givens k θ*(givens k θ).transpose=1 := by
  ext i j
  cases i with
  | none =>
    cases j with
    | none =>
      simp [givens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    | some j =>
      by_cases hj : j=k
      · subst j
        simp [givens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option]
        ring
      · simp [givens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,hj]
  | some i =>
    cases j with
    | none =>
      by_cases hi : i=k
      · subst i
        simp [givens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option]
        ring
      · simp [givens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,hi]
    | some j =>
      by_cases hi : i=k <;> by_cases hj : j=k
      · subst i; subst j
        simp [givens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option]
        nlinarith [Real.sin_sq_add_cos_sq θ]
      · subst i
        simp [givens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,hj,
          Ne.symm hj]
      · subst j
        simp [givens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,hi]
      · simp [givens,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,
          hi,hj,Matrix.one_apply]

/-- The masks need only meet the three pointwise cases of the interchange.
These cases allow the taper widths to differ from the rotation width. -/
structure Masks (d n : ℕ) where
  h : Fin n → Ambient d → ℝ
  g : Fin n → Ambient d → ℝ
  θ : Fin n → Ambient d → ℝ
  h_meas : ∀ i, Measurable (h i)
  g_meas : ∀ i, Measurable (g i)
  θ_meas : ∀ i, Measurable (θ i)
  h_bounds : ∀ i ξ, 0 ≤ h i ξ ∧ h i ξ ≤ 1
  g_bounds : ∀ i ξ, 0 ≤ g i ξ ∧ g i ξ ≤ 1
  cases : ∀ i ξ, (θ i ξ = 0 ∧ g i ξ = 1) ∨ (h i ξ = 1 ∧ g i ξ = 1) ∨
    (θ i ξ = Real.pi / 2 ∧ h i ξ = 1)

namespace Masks
variable (m : Masks d n)

/-- The central entry after the first `k` rotations. -/
def remaining (k : ℕ) (ξ : Ambient d) : ℝ :=
  ∏ i : Fin n, if i.val < k then m.g i ξ else 1

@[simp] theorem remaining_zero (ξ : Ambient d) : m.remaining 0 ξ = 1 := by
  simp [remaining]

theorem remaining_succ (i : Fin n) (ξ : Ambient d) :
    m.remaining (i.val + 1) ξ = m.remaining i.val ξ * m.g i ξ := by
  have he (j : Fin n) : (if j.val < i.val + 1 then m.g j ξ else 1) =
      (if j.val < i.val then m.g j ξ else 1) * (if j = i then m.g i ξ else 1) := by
    by_cases h : j = i
    · subst j; simp
    · have hne := mt Fin.ext h
      simp only [ite_eq_right h, mul_one, show j.val < i.val + 1 ↔ j.val < i.val by omega]
  simp only [remaining, he, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true]

theorem remaining_meas (k : ℕ) : Measurable (m.remaining k) := by
  apply Finset.measurable_prod
  intro i _
  by_cases h : i.val < k
  · simp only [ite_eq_left h]; exact m.g_meas i
  · simp only [ite_eq_right h]; exact measurable_const

theorem remaining_bounds (k : ℕ) (ξ : Ambient d) :
    0 ≤ m.remaining k ξ ∧ m.remaining k ξ ≤ 1 := by
  have h (i : Fin n) : 0 ≤ (if i.val < k then m.g i ξ else 1) ∧
      (if i.val < k then m.g i ξ else 1) ≤ 1 := by
    split <;> first | exact m.g_bounds i ξ | exact ⟨zero_le_one,le_rfl⟩
  exact ⟨Finset.prod_nonneg (fun i _ => (h i).1),
    Finset.prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2)⟩

/-- The diagonal after `k` rotations. Unvisited rows still hold input weights. -/
def stage (k : ℕ) (ξ : Ambient d) : Index n → ℝ
  | none => m.remaining k ξ
  | some i => (if i.val < k then m.remaining i.val ξ else m.remaining (i.val+1) ξ) * m.h i ξ

theorem stage_meas (k : ℕ) (i : Index n) : Measurable (fun ξ => m.stage k ξ i) := by
  cases i with
  | none => exact m.remaining_meas k
  | some i =>
    simp only [stage]
    apply Measurable.mul _ (m.h_meas i)
    by_cases h : i.val < k
    · simp only [ite_eq_left h]; exact m.remaining_meas _
    · simp only [ite_eq_right h]; exact m.remaining_meas _

theorem stage_bounds (k : ℕ) (ξ : Ambient d) (i : Index n) :
    0 ≤ m.stage k ξ i ∧ m.stage k ξ i ≤ 1 := by
  cases i with
  | none => exact m.remaining_bounds k ξ
  | some i =>
    have h (l : ℕ) : 0 ≤ m.remaining l ξ * m.h i ξ ∧ m.remaining l ξ * m.h i ξ ≤ 1 :=
      ⟨mul_nonneg (m.remaining_bounds l ξ).1 (m.h_bounds i ξ).1,
       (mul_le_of_le_one_right (m.remaining_bounds l ξ).1 (m.h_bounds i ξ).2).trans
        (m.remaining_bounds l ξ).2⟩
    simp only [stage]
    split <;> exact h _

theorem stage_other (i j : Fin n) (hne : j ≠ i) (ξ : Ambient d) :
    m.stage (i.val + 1) ξ (some j) = m.stage i.val ξ (some j) := by
  have hne' := mt Fin.ext hne
  simp only [stage, show j.val < i.val + 1 ↔ j.val < i.val by omega]

theorem step_intertwines (i : Fin n) (ξ : Ambient d) :
    givens i (m.θ i ξ) * Matrix.diagonal (m.stage i.val ξ) =
      Matrix.diagonal (m.stage (i.val+1) ξ) * givens i (m.θ i ξ) := by
  ext j k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases j with
  | none =>
    cases k with
    | none =>
      rcases m.cases i ξ with ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨ha, _⟩ <;>
        simp [givens, stage, m.remaining_succ, *, mul_comm]
    | some k =>
      by_cases hk : k = i
      · subst k
        rcases m.cases i ξ with ⟨ha, _⟩ | ⟨hh, _⟩ | ⟨_, hh⟩ <;>
          simp [givens, stage, *, mul_comm]
      · simp [givens, hk]
  | some j =>
    cases k with
    | none =>
      by_cases hj : j = i
      · subst j
        rcases m.cases i ξ with ⟨ha, _⟩ | ⟨hh, _⟩ | ⟨_, hh⟩ <;>
          simp [givens, stage, *, mul_comm]
      · simp [givens, hj]
    | some k =>
      by_cases hj : j = i
      · subst j
        by_cases hk : k = i
        · subst k
          rcases m.cases i ξ with ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨ha, _⟩ <;>
            simp [givens, stage, m.remaining_succ, *, mul_comm]
        · simp [givens, hk]
      · rw [m.stage_other i j hj ξ]
        by_cases h : j = k
        · subst k; simp [givens, hj]
        · simp [givens, hj, h]

theorem step_sum {R : Type*} [AddCommMonoid R] (f : ℝ → R) (i : Fin n) (ξ : Ambient d) :
    (∑ j, f (m.stage i.val ξ j)) = ∑ j, f (m.stage (i.val+1) ξ j) := by
  have he : (∑ j ∈ Finset.univ.erase i, f (m.stage (i.val+1) ξ (some j))) =
      (∑ j ∈ Finset.univ.erase i, f (m.stage i.val ξ (some j))) :=
    Finset.sum_congr rfl (fun j hj => congrArg f (m.stage_other i j (Finset.mem_erase.mp hj).1 ξ))
  rw [Fintype.sum_option, Fintype.sum_option,
    ← Finset.sum_erase_add _ (fun j => f (m.stage i.val ξ (some j))) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => f (m.stage (i.val+1) ξ (some j))) (Finset.mem_univ i), he]
  have hs : f (m.stage i.val ξ none) + f (m.stage i.val ξ (some i)) =
      f (m.stage (i.val+1) ξ none) + f (m.stage (i.val+1) ξ (some i)) := by
    rcases m.cases i ξ with ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hh⟩ <;>
      simp [stage, m.remaining_succ, *, add_comm]
  rw [add_left_comm, hs, add_left_comm]

/-- Successive rotation matrices, in chronological action order. -/
def partialRotation (ξ : Ambient d) : ℕ → Matrix (Index n) (Index n) ℝ
  | 0 => 1
  | k+1 => if hk : k < n then
      givens ⟨k,hk⟩ (m.θ ⟨k,hk⟩ ξ) * partialRotation ξ k
    else partialRotation ξ k

theorem partialRotation_succ (ξ : Ambient d) (i : Fin n) :
    m.partialRotation ξ (i.val+1) = givens i (m.θ i ξ) * m.partialRotation ξ i.val := by
  rw [partialRotation, dite_eq_left i.isLt]

theorem partialRotation_spec (ξ : Ambient d) (k : ℕ) (hk : k ≤ n) :
    m.partialRotation ξ k * (m.partialRotation ξ k).transpose = 1 ∧
    m.partialRotation ξ k * Matrix.diagonal (m.stage 0 ξ) =
      Matrix.diagonal (m.stage k ξ) * m.partialRotation ξ k := by
  induction k with
  | zero => simp [partialRotation]
  | succ k ih =>
    let i : Fin n := ⟨k, hk⟩
    have h := ih (by omega)
    have hi : m.partialRotation ξ (k+1) = givens i (m.θ i ξ) * m.partialRotation ξ k :=
      m.partialRotation_succ ξ i
    rw [hi]
    constructor
    · rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc (m.partialRotation ξ k),
        h.1, one_mul, givens_orthogonal]
    · rw [mul_assoc, h.2, ← mul_assoc, m.step_intertwines i ξ, mul_assoc]

theorem partialRotation_meas (k : ℕ) (hk : k ≤ n) (i j : Index n) :
    Measurable (fun ξ => m.partialRotation ξ k i j) := by
  induction k generalizing i j with
  | zero => simp only [partialRotation]; exact measurable_const
  | succ k ih =>
    let u : Fin n := ⟨k, hk⟩
    have he (ξ : Ambient d) : m.partialRotation ξ (k+1) =
        givens u (m.θ u ξ) * m.partialRotation ξ k := m.partialRotation_succ ξ u
    simp only [he, Matrix.mul_apply]
    apply Finset.measurable_sum
    intro a _
    refine Measurable.mul ?_ (ih (by omega) a j)
    have h := m.θ_meas u
    cases i <;> cases a <;> simp only [givens] <;> (try split_ifs) <;>
      first | exact h.cos | exact h.sin | exact h.sin.neg | exact measurable_const

theorem stage_sum {R : Type*} [AddCommMonoid R] (f : ℝ → R) (ξ : Ambient d)
    (k : ℕ) (hk : k ≤ n) :
    (∑ j, f (m.stage 0 ξ j)) = ∑ j, f (m.stage k ξ j) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (ih (by omega)).trans (m.step_sum f ⟨k,hk⟩ ξ)

/-- The full rotation conjugates the input diagonal to the output diagonal. -/
theorem conjugates (ξ : Ambient d) :
    m.partialRotation ξ n * Matrix.diagonal (m.stage 0 ξ) * (m.partialRotation ξ n).transpose =
      Matrix.diagonal (m.stage n ξ) := by
  obtain ⟨ho,he⟩ := m.partialRotation_spec ξ n le_rfl
  rw [he, mul_assoc, ho, mul_one]

def system : System d n where
  input ξ i := Real.sqrt (m.stage 0 ξ i)
  output ξ i := Real.sqrt (m.stage n ξ i)
  rotation ξ := m.partialRotation ξ n
  input_measurable i := (m.stage_meas 0 i).sqrt
  output_measurable i := (m.stage_meas n i).sqrt
  rotation_measurable i j := m.partialRotation_meas n le_rfl i j
  input_bounds ξ i := ⟨Real.sqrt_nonneg _,
    (Real.sqrt_le_sqrt (m.stage_bounds 0 ξ i).2).trans_eq Real.sqrt_one⟩
  output_bounds ξ i := ⟨Real.sqrt_nonneg _,
    (Real.sqrt_le_sqrt (m.stage_bounds n ξ i).2).trans_eq Real.sqrt_one⟩
  orthogonal ξ := (m.partialRotation_spec ξ n le_rfl).1
  conjugates ξ := by
    simp only [Real.sq_sqrt (m.stage_bounds _ _ _).1]
    exact m.conjugates ξ
  inclusive_count ξ q E := by
    simp only [Real.sq_sqrt (m.stage_bounds _ _ _).1]
    exact m.stage_sum (fun t => if E ≤ q*t then (1 : ℕ) else 0) ξ n le_rfl

@[simp] theorem system_input_none (ξ : Ambient d) : m.system.input ξ none = 1 := by
  simp [system, stage]

@[simp] theorem input_sq (ξ : Ambient d) (i : Fin n) :
    m.system.input ξ (some i) ^ 2 = m.remaining (i.val+1) ξ * m.h i ξ := by
  simp only [system, Real.sq_sqrt (m.stage_bounds 0 ξ (some i)).1]
  simp only [stage, Nat.not_lt_zero, ite_false]

@[simp] theorem output_sq (ξ : Ambient d) (i : Fin n) :
    m.system.output ξ (some i) ^ 2 = m.remaining i.val ξ * m.h i ξ := by
  simp only [system, Real.sq_sqrt (m.stage_bounds n ξ (some i)).1]
  simp only [stage, ite_eq_left i.isLt]

@[simp] theorem output_sq_none (ξ : Ambient d) :
    m.system.output ξ none ^ 2 = m.remaining n ξ :=
  Real.sq_sqrt (m.stage_bounds n ξ none).1

end Masks

end StrictPolya.Rows
end
end

/-! ## Partial rotations between two stages and outgoing central vectors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

open Matrix
variable {d n : ℕ}

theorem givens_other (i j : Fin n) (h : i ≠ j) (θ : ℝ) (M : Matrix (Index n) (Index n) ℝ)
    (k : Index n) : (givens j θ * M) (some i) k = M (some i) k := by
  simp [Matrix.mul_apply,Fintype.sum_option,givens,h]

theorem givens_current (j : Fin n) (θ : ℝ) (M : Matrix (Index n) (Index n) ℝ) (k : Index n) :
    (givens j θ * M) (some j) k =
      Real.sin θ * M none k + Real.cos θ * M (some j) k := by
  simp [Matrix.mul_apply,Fintype.sum_option,givens]

theorem givens_central (j : Fin n) (θ : ℝ) (M : Matrix (Index n) (Index n) ℝ) (k : Index n) :
    (givens j θ * M) none k =
      Real.cos θ * M none k - Real.sin θ * M (some j) k := by
  simp [Matrix.mul_apply,Fintype.sum_option,givens,sub_eq_add_neg]

namespace Masks
variable (m : Masks d n) (ξ : Ambient d)

/-- Rotation from stage l to stage k. -/
def between (l k : ℕ) : Matrix (Index n) (Index n) ℝ :=
  m.partialRotation ξ k * (m.partialRotation ξ l).transpose

theorem between_orthogonal {l k : ℕ} (hl : l ≤ n) (hk : k ≤ n) :
    m.between ξ l k * (m.between ξ l k).transpose = 1 := by
  have he : (m.partialRotation ξ l).transpose * m.partialRotation ξ l = 1 :=
    mul_eq_one_comm.mp (m.partialRotation_spec ξ l hl).1
  rw [between,transpose_mul,transpose_transpose,mul_assoc,← mul_assoc _ (m.partialRotation ξ l),he,
    one_mul,(m.partialRotation_spec ξ k hk).1]

theorem between_comp {l k u : ℕ} (hk : k ≤ n) :
    m.between ξ k u * m.between ξ l k = m.between ξ l u := by
  have he : (m.partialRotation ξ k).transpose * m.partialRotation ξ k = 1 :=
    mul_eq_one_comm.mp (m.partialRotation_spec ξ k hk).1
  rw [between,between,between,mul_assoc,← mul_assoc _ (m.partialRotation ξ k),he,one_mul]

theorem between_meas {l k : ℕ} (hl : l ≤ n) (hk : k ≤ n) (i j : Index n) :
    Measurable (fun ξ => m.between ξ l k i j) := by
  simp only [between,Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun u _ =>
    (m.partialRotation_meas k hk i u).mul (m.partialRotation_meas l hl j u)

theorem between_self {l : ℕ} (hl : l ≤ n) : m.between ξ l l = 1 :=
  (m.partialRotation_spec ξ l hl).1

theorem between_zero (k : ℕ) : m.between ξ 0 k = m.partialRotation ξ k := by
  rw [between,partialRotation,transpose_one,mul_one]

theorem between_succ (l : ℕ) (i : Fin n) :
    m.between ξ l (i.val+1) = givens i (m.θ i ξ) * m.between ξ l i.val := by
  rw [between,m.partialRotation_succ,between,mul_assoc]

theorem between_other {l a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) (i : Fin n)
    (hi : i.val < a ∨ b ≤ i.val) (j : Index n) :
    m.between ξ l b (some i) j = m.between ξ l a (some i) j := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    let k : Fin n := ⟨b,hb⟩
    have hne : i ≠ k := by
      intro h
      have he : i.val = b := congrArg Fin.val h
      omega
    rw [show b+1 = k.val+1 from rfl, m.between_succ ξ l k, givens_other i k hne]
    exact ih (by omega) (by omega)

theorem between_fresh {l k : ℕ} (hl : l ≤ k) (hk : k ≤ n) (i : Fin n)
    (hi : i.val < l ∨ k ≤ i.val) (j : Index n) :
    m.between ξ l k (some i) j = if some i = j then 1 else 0 := by
  rw [m.between_other ξ hl hk i hi,m.between_self ξ (hl.trans hk),Matrix.one_apply]

/-- The central vector entering at stage l and rotated through all remaining steps. -/
def outgoing (l : ℕ) (i : Index n) : ℝ := m.between ξ l n i none

theorem outgoing_meas {l : ℕ} (hl : l ≤ n) (i : Index n) :
    Measurable (fun ξ => m.outgoing ξ l i) := m.between_meas hl le_rfl i none

theorem outgoing_sum_sq {l : ℕ} (hl : l ≤ n) : ∑ i, (m.outgoing ξ l i)^2 = 1 := by
  have he : (m.between ξ l n).transpose * m.between ξ l n = 1 :=
    mul_eq_one_comm.mp (m.between_orthogonal ξ hl le_rfl)
  have h := congrArg (fun M : Matrix (Index n) (Index n) ℝ => M none none) he
  simpa only [outgoing,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,sq] using h

theorem outgoing_bound {l : ℕ} (hl : l ≤ n) (i : Index n) : |m.outgoing ξ l i| ≤ 1 := by
  have h := (Finset.single_le_sum (s := Finset.univ) (f := fun j => (m.outgoing ξ l j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (m.outgoing_sum_sq ξ hl)
  exact abs_le.mpr ⟨by nlinarith only [h],by nlinarith only [h]⟩

theorem outgoing_zero {l : ℕ} (hl : l ≤ n) (i : Fin n) (hi : i.val < l) :
    m.outgoing ξ l (some i) = 0 := by
  rw [outgoing,m.between_fresh ξ hl le_rfl i (.inl hi)]
  simp

theorem outgoing_step {l : ℕ} (i : Fin n) (hi : l ≤ i.val) :
    m.outgoing ξ l (some i) =
      Real.sin (m.θ i ξ) * m.between ξ l i.val none none := by
  rw [outgoing,m.between_other ξ (show i.val + 1 ≤ n from i.isLt) le_rfl i
    (.inl (Nat.lt_succ_self _)),m.between_succ,givens_current,
    m.between_fresh ξ hi i.isLt.le i (.inr le_rfl)]
  simp

theorem between_center_succ {l : ℕ} (i : Fin n) (hi : l ≤ i.val) :
    m.between ξ l (i.val+1) none none =
      Real.cos (m.θ i ξ) * m.between ξ l i.val none none := by
  rw [m.between_succ,givens_central,m.between_fresh ξ hi i.isLt.le i (.inr le_rfl)]
  simp

theorem outgoing_central (i : Index n) :
    m.outgoing ξ 0 i = m.system.rotation ξ i none := by
  rw [outgoing,between_zero]
  rfl

end Masks

end StrictPolya.Rows
end
end

/-! ## Positive row supports and the fixed central taper -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ}

theorem signedCoord_measurable (i : Fin (4*d)) : Measurable (signedCoord i) :=
  measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) (axis i)).measurable

/-- The four rows per axis, in list order with signed entries alternating. -/
def masks (d : ℕ) : Masks d (4*d) where
  h i ξ := maskH (firstList i) (axis i) (signedCoord i ξ)
  g i ξ := maskG (firstList i) (axis i) (signedCoord i ξ)
  θ i ξ := maskTheta (firstList i) (axis i) (signedCoord i ξ)
  h_meas i := (maskH_measurable _ _).comp (signedCoord_measurable i)
  g_meas i := (maskG_measurable _ _).comp (signedCoord_measurable i)
  θ_meas i := (maskTheta_measurable _ _).comp (signedCoord_measurable i)
  h_bounds _ _ := maskH_bounds _ _ _
  g_bounds _ _ := maskG_bounds _ _ _
  cases _ _ := mask_cases _ _ _

def system (d : ℕ) : System d (4*d) := (masks d).system

def support (i : Index (4*d)) : Set (Ambient d) :=
  {ξ | 0 < (system d).output ξ i ^ 2 * taper ξ}

theorem mem_support_iff (i : Index (4*d)) (ξ : Ambient d) :
    ξ ∈ support i ↔ 0 < (system d).output ξ i ∧ 0 < taper ξ := by
  change 0 < (system d).output ξ i ^ 2 * taper ξ ↔ _
  have ht : 0 ≤ taper ξ := (clipUnit_bounds _).1
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne ((system d).output_bounds ξ i).1
      (by intro he; rw [← he, zero_pow (by decide : 2 ≠ 0), zero_mul] at h; exact h.false),
      pos_of_mul_pos_right h (sq_nonneg _)⟩
  · exact fun ⟨ho, h⟩ => mul_pos (sq_pos_of_pos ho) h

theorem support_measurableSet (i : Index (4*d)) : MeasurableSet (support i) := by
  have hm : Measurable (@taper d) := by
    unfold taper shiftEnvelope radialGap
    apply clipUnit_continuous.measurable.comp
    dsimp
    fun_prop
  exact measurableSet_lt measurable_const (((system d).output_measurable i).pow_const 2 |>.mul hm)

theorem axes_per_list (i : Fin (4*d)) (hi : firstList i = true) :
    (axis i).val = i.val / 2 := by
  replace hi := of_decide_eq_true hi
  exact Nat.mod_eq_of_lt (by omega)

theorem output_positive (i : Fin (4*d)) (ξ : Ambient d) (h : ξ ∈ support (some i)) :
    0 < (masks d).remaining i.val ξ ∧ 0 < (masks d).h i ξ := by
  have he := sq_pos_of_pos ((mem_support_iff (some i) ξ).mp h).1
  rw [system, Masks.output_sq] at he
  exact ⟨pos_of_mul_pos_left he ((masks d).h_bounds i ξ).1,
    pos_of_mul_pos_right he ((masks d).remaining_bounds _ _).1⟩

theorem support_signedCoord (i : Fin (4*d)) (ξ : Ambient d) (h : ξ ∈ support (some i)) :
    lowerEdge (axis i) < signedCoord i ξ ∧
      (firstList i = true → signedCoord i ξ < 2.4) :=
  maskH_pos (output_positive i ξ h).2

/-- A signed step selected so that its coordinate equals the unsigned absolute value. -/
def matchingStep (j : Fin d) (ξ : Ambient d) (second : Bool) : Fin (4*d) :=
  ⟨(if second then 2*d else 0) + 2*j.val + (if 0 ≤ ξ j then 0 else 1),
    by split_ifs <;> omega⟩

theorem matchingStep_axis (j : Fin d) (ξ : Ambient d) (second : Bool) :
    axis (matchingStep j ξ second) = j := by
  apply Fin.ext
  simp only [axis, matchingStep]
  split_ifs
  all_goals
    first
    | rw [show (2*d + 2*j.val + 0)/2 = j.val + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    | rw [show (2*d + 2*j.val + 1)/2 = j.val + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    | rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem matchingStep_first (j : Fin d) (ξ : Ambient d) (second : Bool) :
    firstList (matchingStep j ξ second) = !second := by
  cases second <;> simp [firstList, matchingStep] <;> split <;> omega

theorem matchingStep_coord (j : Fin d) (ξ : Ambient d) (second : Bool) :
    signedCoord (matchingStep j ξ second) ξ = |ξ j| := by
  rw [signedCoord, matchingStep_axis]
  by_cases h : 0 ≤ ξ j
  · rw [abs_of_nonneg h]
    simp only [sign, matchingStep, ite_eq_left h]
    split_ifs <;> first | omega | ring
  · rw [abs_of_neg (lt_of_not_ge h)]
    simp only [sign, matchingStep, ite_eq_right h]
    split_ifs <;> first | omega | ring

theorem earlier_survives {k : ℕ} {ξ : Ambient d} (h : 0 < (masks d).remaining k ξ)
    (j : Fin (4*d)) (hj : j.val < k) : (masks d).g j ξ ≠ 0 := by
  intro he
  apply h.ne'
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [ite_eq_left hj, he]

theorem earlier_miss {k : ℕ} {ξ : Ambient d} (h : 0 < (masks d).remaining k ξ)
    (j : Fin d) (hj : 2*j.val + 1 < k) : axisMiss j (ξ j) := by
  intro he
  apply earlier_survives h (matchingStep j ξ false)
    (by simp only [matchingStep, Bool.false_eq_true, ite_false]; split_ifs <;> omega)
  simp only [masks, matchingStep_axis, matchingStep_first, matchingStep_coord]
  exact maskG_zero he.1 (fun _ => he.2)

theorem firstList_miss {i : Fin (4*d)} {ξ : Ambient d} (h : ξ ∈ support (some i))
    (hi : firstList i = true) (j : Fin d) (hj : j < axis i) : axisMiss j (ξ j) := by
  apply earlier_miss (output_positive i ξ h).1
  have ha := axes_per_list i hi
  omega

theorem secondList_miss {i : Fin (4*d)} {ξ : Ambient d} (h : ξ ∈ support (some i))
    (hi : firstList i = false) (j : Fin d) : axisMiss j (ξ j) := by
  apply earlier_miss (output_positive i ξ h).1
  simp only [firstList, decide_eq_false_iff_not] at hi
  omega

theorem central_remaining {ξ : Ambient d} (h : ξ ∈ support none) :
    0 < (masks d).remaining (4*d) ξ := by
  have ht := sq_pos_of_pos ((mem_support_iff none ξ).mp h).1
  rwa [system, Masks.output_sq_none] at ht

theorem central_bound {ξ : Ambient d} (h : ξ ∈ support none) (j : Fin d) :
    |ξ j| < missEdge j := by
  by_contra! he
  apply earlier_survives (central_remaining h) (matchingStep j ξ true) (Fin.isLt _)
  simp only [masks, matchingStep_axis, matchingStep_first, matchingStep_coord]
  exact maskG_zero he (by simp)

theorem central_miss {ξ : Ambient d} (h : ξ ∈ support none) (j : Fin d) :
    axisMiss j (ξ j) := fun he => (central_bound h j).not_ge he.1

theorem central_radius {ξ : Ambient d} (h : ξ ∈ support none) :
    ‖ξ‖^2 ≤ d * (0.670002 : ℝ)^2 + 50 * ((0.920002 : ℝ)^2 - 0.670002^2) := by
  let I := Finset.univ.filter (fun i : Fin d => i.val < 50)
  have hc : I.card ≤ 50 := by
    rw [← Finset.card_range 50]
    apply Finset.card_le_card_of_injOn Fin.val
    · intro x hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · exact Fin.val_injective.injOn
  have hc' : (I.card : ℝ) ≤ 50 := by exact_mod_cast hc
  have hb (j : Fin d) : ‖ξ j‖^2 ≤ (0.670002 : ℝ)^2 +
      (if j ∈ I then (0.920002 : ℝ)^2 - 0.670002^2 else 0) := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) (central_bound h j).le 2
    rw [Real.norm_eq_abs]
    refine ht.trans ?_
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, missEdge, lowerEdge]
    split <;> norm_num
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc' (by norm_num))

theorem central_taper (hd : 100000000 ≤ d) {ξ : Ambient d} (h : ξ ∈ support none) :
    centerTaper ξ = 1 := by
  have hd' : (100000000 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : ‖ξ‖^2 / d ≤ (0.493 : ℝ) := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < d)]
    linarith only [central_radius h, hd']
  apply clipUnit_one
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.002)]
  norm_num at hr ⊢
  linarith only [hr]

end StrictPolya.Rows
end
end

/-! ## Rotations and multiplication operators on the row space -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {d n : ℕ}

namespace RealSymbol

@[ext] theorem ext {f g : RealSymbol d} (h : ∀ ξ, f ξ = g ξ) : f = g := by
  cases f; cases g
  congr
  exact funext h

instance : One (RealSymbol d) := ⟨⟨fun _ => 1, measurable_const, ⟨1,fun _ => by norm_num⟩⟩⟩

instance : Mul (RealSymbol d) :=
  ⟨fun f g => ⟨fun ξ => f ξ * g ξ, f.meas.mul g.meas, by
    obtain ⟨a,ha⟩ := f.bound
    obtain ⟨b,hb⟩ := g.bound
    refine ⟨a*b, fun ξ => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (ha ξ) (hb ξ) (abs_nonneg _) ((abs_nonneg _).trans (ha ξ))⟩⟩

@[simp] theorem one_apply (ξ : Ambient d) : (1 : RealSymbol d) ξ = 1 := rfl
@[simp] theorem mul_apply (f g : RealSymbol d) (ξ : Ambient d) : (f*g) ξ = f ξ * g ξ := rfl
@[simp] theorem root_apply (f : RealSymbol d) (ξ : Ambient d) :
    f.root ξ = Real.sqrt (f ξ) := rfl

@[simp] theorem op_one : (1 : RealSymbol d).op = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [coeFn (1 : RealSymbol d) u] with ξ h
  simpa only [one_apply, Complex.ofReal_one, one_mul, one_apply_eq_self] using h

theorem op_mul (f g : RealSymbol d) : (f*g).op = f.op * g.op := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [(f*g).coeFn u, f.coeFn (g.op u), g.coeFn u] with ξ h h' h''
  change (f*g).op u ξ = f.op (g.op u) ξ
  rw [h, h', h'', mul_apply, Complex.ofReal_mul, mul_assoc]

theorem root_mul_self (f : RealSymbol d) (hf : ∀ ξ, 0 ≤ f ξ) :
    f.root * f.root = f := by
  ext ξ
  rw [mul_apply, root_apply, ← sq, Real.sq_sqrt (hf ξ)]

theorem op_commute (f g : RealSymbol d) : Commute f.op g.op := by
  change f.op * g.op = g.op * f.op
  rw [← op_mul, ← op_mul]
  congr 1
  ext ξ
  exact mul_comm _ _

theorem op_norm_le (f : RealSymbol d) {C : ℝ} (hC : 0 ≤ C) (h : ∀ ξ, |f ξ| ≤ C) :
    ‖f.op‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  have hn : ‖f.lp‖ ≤ C := by
    apply Lp.norm_le_of_ae_bound_top hC
    filter_upwards [f.mem.coeFn_toLp] with ξ hξ
    change f.lp ξ = (f ξ : ℂ) at hξ
    rw [hξ, Complex.norm_real, Real.norm_eq_abs]
    exact h ξ
  exact (Lp.norm_smul_le f.lp u).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg u))

end RealSymbol

def inputRoot (S : System d n) (i : Index n) : RealSymbol d where
  val ξ := S.input ξ i
  meas := S.input_measurable i
  bound := ⟨1, fun ξ => by rw [abs_of_nonneg (S.input_bounds ξ i).1]; exact (S.input_bounds ξ i).2⟩

def outputRoot (S : System d n) (i : Index n) : RealSymbol d where
  val ξ := S.output ξ i
  meas := S.output_measurable i
  bound := ⟨1, fun ξ => by rw [abs_of_nonneg (S.output_bounds ξ i).1]; exact (S.output_bounds ξ i).2⟩

theorem adjoint_blockMatrix (A : Index n → Index n → ScalarOp d) :
    adjoint (blockMatrix A) = blockMatrix (fun i j => adjoint (A j i)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  simp only [blockMatrix_apply, sum_inner, inner_sum, adjoint_inner_right]
  rw [Finset.sum_comm]

@[simp] theorem blockMatrix_entry (A : Index n → Index n → ScalarOp d) (i j : Index n) :
    pairedFiniteBlockEntry (blockMatrix A) i j = A i j := by
  apply ContinuousLinearMap.ext
  intro u
  rw [pairedFiniteBlockEntry_apply, blockMatrix_apply, Fintype.sum_eq_single j]
  · rw [PiLp.single_eq_same]
  · intro k hk
    rw [PiLp.single_apply, ite_eq_right hk, map_zero]

theorem blockMatrix_mul (A B : Index n → Index n → ScalarOp d) :
    blockMatrix A * blockMatrix B = blockMatrix (fun i j => ∑ k, A i k * B k j) := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  simp only [mul_apply_eq_comp, blockMatrix_apply, map_sum, sum_apply]
  rw [Finset.sum_comm]

theorem blockMatrix_one :
    blockMatrix (fun i j : Index n => if i = j then (1 : ScalarOp d) else 0) = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  rw [blockMatrix_apply, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    rw [ite_eq_right (Ne.symm hj), zero_apply]


theorem rotate_coeFn (S : System d n) (v : RowSpace d n) (i : Index n) :
    (rotate S v i : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ∑ j, (S.rotation ξ i j : ℂ) * v j ξ := by
  rw [rotate, blockMatrix_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => (rotationEntry S i j).op (v j)),
    ae_all_iff.mpr fun j => (rotationEntry S i j).coeFn (v j)] with ξ h h'
  rw [h, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => h' j

theorem adjoint_rotate (S : System d n) :
    adjoint (rotate S) = blockMatrix (fun i j => (rotationEntry S j i).op) := by
  simp only [rotate, adjoint_blockMatrix, RealSymbol.adjoint_op]

theorem adjoint_rotate_coeFn (S : System d n) (v : RowSpace d n) (i : Index n) :
    (adjoint (rotate S) v i : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ∑ j, (S.rotation ξ j i : ℂ) * v j ξ := by
  rw [adjoint_rotate, blockMatrix_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => (rotationEntry S j i).op (v j)),
    ae_all_iff.mpr fun j => (rotationEntry S j i).coeFn (v j)] with ξ h h'
  rw [h, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => h' j

private theorem dot_operators (A B : Index n → RealSymbol d) {u : ℝ}
    (h : ∀ ξ, ∑ k, A k ξ * B k ξ = u) :
    ∑ k, (A k).op * (B k).op = (u:ℂ) • (1 : ScalarOp d) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [sum_apply, smul_apply, one_apply_eq_self]
  apply Lp.ext
  simp_rw [← RealSymbol.op_mul]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k => (A k * B k).op v),
    ae_all_iff.mpr fun k => (A k * B k).coeFn v, Lp.coeFn_smul (u:ℂ) v] with ξ hs hv hu
  rw [hs, hu]
  simp only [Finset.sum_apply, hv, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul,
    ← Complex.ofReal_sum, RealSymbol.mul_apply, h]

@[simp] theorem rotate_mul_adjoint (S : System d n) : rotate S * adjoint (rotate S) = 1 := by
  rw [adjoint_rotate, rotate, blockMatrix_mul, ← blockMatrix_one]
  apply congrArg blockMatrix
  funext i j
  have h := dot_operators (rotationEntry S i) (rotationEntry S j)
    (u := if i=j then 1 else 0) (fun ξ => S.row_dot ξ i j)
  by_cases e : i = j <;> simpa only [e, ite_true, ite_false, Complex.ofReal_one,
    Complex.ofReal_zero, one_smul, zero_smul ℂ (1:ScalarOp d)] using h

@[simp] theorem adjoint_mul_rotate (S : System d n) : adjoint (rotate S) * rotate S = 1 := by
  rw [adjoint_rotate, rotate, blockMatrix_mul, ← blockMatrix_one]
  apply congrArg blockMatrix
  funext i j
  have h := dot_operators (fun k => rotationEntry S k i) (fun k => rotationEntry S k j)
    (u := if i=j then 1 else 0) (by
      intro ξ
      have ho : (S.rotation ξ).transpose * S.rotation ξ = 1 := mul_eq_one_comm.mp (S.orthogonal ξ)
      have he := congrArg (fun M : Matrix (Index n) (Index n) ℝ => M i j) ho
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, rotationEntry] using he)
  by_cases e : i = j <;> simpa only [e, ite_true, ite_false, Complex.ofReal_one,
    Complex.ofReal_zero, one_smul, zero_smul ℂ (1:ScalarOp d)] using h

theorem rotate_inner (S : System d n) (u v : RowSpace d n) :
    ⟪rotate S u, rotate S v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [← adjoint_inner_right]
  have h := DFunLike.congr_fun (adjoint_mul_rotate S) v
  change adjoint (rotate S) (rotate S v) = v at h
  rw [h]

@[simp] theorem rotate_norm (S : System d n) (u : RowSpace d n) : ‖rotate S u‖ = ‖u‖ :=
  (isometry_iff_adjoint_comp_self (rotate S)).mpr (adjoint_mul_rotate S) |>.norm_map_of_map_zero
    (map_zero _ ) _

theorem rotate_injective (S : System d n) : Function.Injective (rotate S) :=
  ((isometry_iff_adjoint_comp_self (rotate S)).mpr (adjoint_mul_rotate S)).injective

@[simp] theorem Weights.adjoint_T (W : Weights d) (S : System d n) :
    adjoint (W.T S) = W.T S :=
  isSelfAdjoint_iff'.mp (pairedFiniteBlockDiagonal_isSelfAdjoint _
    (fun i => (W.rootWeight S i).selfAdjoint))

theorem Weights.norm_T_le (W : Weights d) (S : System d n) : ‖W.T S‖ ≤ 1 := by
  apply norm_pairedBlockDiagonal_le _ zero_le_one
  intro i
  apply RealSymbol.op_norm_le _ zero_le_one
  intro ξ
  change |S.output ξ i * Real.sqrt (W.Q ξ / W.Γ ξ)| ≤ 1
  rw [abs_of_nonneg (mul_nonneg (S.output_bounds ξ i).1 (Real.sqrt_nonneg _))]
  exact (mul_le_of_le_one_right (S.output_bounds ξ i).1 (W.root_bound ξ)).trans
    (S.output_bounds ξ i).2

end StrictPolya.Rows
end
end

/-! ## Gram identities for the full operator and its diagonal -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {d n : ℕ} {Ω : Set (Ambient d)}

/-- A rotation entry can be nonzero only between matching mask values. -/
theorem matching_weights (S : System d n) (ξ : Ambient d) (i j : Index n)
    (h : S.rotation ξ i j ≠ 0) : S.input ξ j = S.output ξ i := by
  have ht : (S.rotation ξ).transpose * S.rotation ξ = 1 := mul_eq_one_comm.mp (S.orthogonal ξ)
  have he := congrArg (fun M : Matrix (Index n) (Index n) ℝ => M * S.rotation ξ) (S.conjugates ξ)
  rw [mul_assoc, ht, mul_one] at he
  have hx := congrArg (fun M : Matrix (Index n) (Index n) ℝ => M i j) he
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hx
  rw [mul_comm _ (S.rotation ξ i j)] at hx
  exact (sq_eq_sq₀ (S.input_bounds ξ j).1 (S.output_bounds ξ i).1).mp (mul_left_cancel₀ h hx)

theorem rotation_intertwines (S : System d n) (i j : Index n) :
    (outputRoot S i).op * (rotationEntry S i j).op =
      (rotationEntry S i j).op * (inputRoot S j).op := by
  rw [← RealSymbol.op_mul, ← RealSymbol.op_mul]
  apply congrArg RealSymbol.op
  ext ξ
  change S.output ξ i * S.rotation ξ i j = S.rotation ξ i j * S.input ξ j
  by_cases h : S.rotation ξ i j = 0
  · rw [h, mul_zero, zero_mul]
  · rw [matching_weights S ξ i j h, mul_comm]

theorem Weights.rootWeight_gamma (W : Weights d) (S : System d n) (i : Index n) :
    W.rootWeight S i * W.Γ.root = outputRoot S i * W.Q.root := by
  ext ξ
  change S.output ξ i * Real.sqrt (W.Q ξ / W.Γ ξ) * Real.sqrt (W.Γ ξ) =
    S.output ξ i * Real.sqrt (W.Q ξ)
  rw [Real.sqrt_div (W.nonneg ξ), mul_assoc]
  rcases (W.gamma_nonneg ξ).eq_or_lt with h | h
  · have hq := (W.nonneg ξ).antisymm ((W.le ξ).trans_eq h.symm)
    rw [← hq, Real.sqrt_zero, zero_div, zero_mul]
  · rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr h).ne']

/-- Square-root factor on one copy of the Fourier image of the domain. -/
def factor (hs : MeasurableSet Ω) (b : RealSymbol d) : ComplexDomainL2 Ω →L[ℂ] Frequency d :=
  b.root.op.comp (domainFourierIsometry hs).toContinuousLinearMap

def compress (hs : MeasurableSet Ω) (b : RealSymbol d) :
    ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  domainMultiplierCompression hs b.lp

theorem factor_gram (hs : MeasurableSet Ω) (b : RealSymbol d) (hb : ∀ ξ, 0 ≤ b ξ) :
    (adjoint (factor hs b)).comp (factor hs b) = compress hs b := by
  have he : b.root.op.comp b.root.op = b.op :=
    (RealSymbol.op_mul b.root b.root).symm.trans (congrArg _ (b.root_mul_self hb))
  rw [factor, adjoint_comp, RealSymbol.adjoint_op, comp_assoc, ← comp_assoc b.root.op, he]
  rfl

theorem factor_product (hs : MeasurableSet Ω) (b : RealSymbol d) :
    (factor hs b).comp (adjoint (factor hs b)) =
      b.root.op * domainFourierProjection hs * b.root.op := by
  rw [factor, adjoint_comp, RealSymbol.adjoint_op]
  rfl

theorem factor_compact (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (b : RealSymbol d) (hb : ∀ ξ, 0 ≤ b ξ) (hi : Integrable b.val (angularFrequencyMeasure d)) :
    IsCompactOperator (factor hs b) :=
  weightedFourierFactor_compact hs b.val b.meas hb hi b.root.lp b.root.mem.coeFn_toLp

theorem compress_compact (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (b : RealSymbol d) (hb : ∀ ξ, 0 ≤ b ξ) (hi : Integrable b.val (angularFrequencyMeasure d)) :
    IsCompactOperator (compress hs b) := by
  rw [← factor_gram hs b hb]
  exact (factor_compact hs b hb hi).clm_comp (adjoint (factor hs b))

theorem compress_selfAdjoint (hs : MeasurableSet Ω) (b : RealSymbol d) :
    IsSelfAdjoint (compress hs b) := by
  apply isSelfAdjoint_iff'.mpr
  change adjoint ((adjoint (domainFourierIsometry hs).toContinuousLinearMap).comp
    (b.op.comp (domainFourierIsometry hs).toContinuousLinearMap)) = _
  rw [adjoint_comp, adjoint_comp, RealSymbol.adjoint_op, adjoint_adjoint]
  rfl

def baseFactor (hs : MeasurableSet Ω) (Γ : RealSymbol d) (S : System d n) :
    DomainRows Ω n →L[ℂ] RowSpace d n :=
  (rotate S).comp (pairedFiniteBlockMap (fun _ : Index n => factor hs Γ))

theorem base_eq_product (hs : MeasurableSet Ω) (Γ : RealSymbol d) (S : System d n) :
    base hs Γ S = (baseFactor hs Γ S).comp (adjoint (baseFactor hs Γ S)) := by
  rw [baseFactor, adjoint_comp, adjoint_pairedFiniteBlockMap]
  simp_rw [base, ← factor_product]
  rfl

theorem base_positive (hs : MeasurableSet Ω) (Γ : RealSymbol d) (S : System d n) :
    (base hs Γ S).IsPositive := by
  rw [base_eq_product]
  exact isPositive_self_comp_adjoint _

theorem baseFactor_compact (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (Γ : RealSymbol d) (hg : ∀ ξ, 0 ≤ Γ ξ) (hi : Integrable Γ.val (angularFrequencyMeasure d))
    (S : System d n) : IsCompactOperator (baseFactor hs Γ S) :=
  (blockMap_compact (fun _ : Index n => factor hs Γ) (fun _ => factor_compact hs Γ hg hi)).clm_comp
    (rotate S)

theorem base_compact (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (Γ : RealSymbol d) (hg : ∀ ξ, 0 ≤ Γ ξ) (hi : Integrable Γ.val (angularFrequencyMeasure d))
    (S : System d n) : IsCompactOperator (base hs Γ S) := by
  rw [base_eq_product]
  exact (baseFactor_compact hs Γ hg hi S).comp_clm (adjoint (baseFactor hs Γ S))

end StrictPolya.Rows
end
end

/-! ## Finite Hilbert–Schmidt energy and the nuclear Gram expansion -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A fixed basis is used only to abbreviate the Hilbert–Schmidt condition. -/
def FiniteEnergy (L : H →L[ℂ] G) : Prop := hilbertSchmidtEnergy L (referenceBasis H) < ⊤

namespace FiniteEnergy
variable {L A : H →L[ℂ] G}

section Elementary
omit [CompleteSpace G] [CompleteSpace K]

theorem zero : FiniteEnergy (0 : H →L[ℂ] G) := by
  simp [FiniteEnergy,hilbertSchmidtEnergy]

theorem add (h : FiniteEnergy L) (k : FiniteEnergy A) : FiniteEnergy (L+A) :=
  lt_of_le_of_lt (hilbertSchmidtEnergy_add_le L A (referenceBasis H))
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨h,k⟩))

theorem neg (h : FiniteEnergy L) : FiniteEnergy (-L) := by
  unfold FiniteEnergy
  rw [← neg_one_smul ℂ L,hilbertSchmidtEnergy_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

theorem sub (h : FiniteEnergy L) (k : FiniteEnergy A) : FiniteEnergy (L-A) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem sum {ι : Type*} [Fintype ι] (S : ι → H →L[ℂ] G) (h : ∀ i, FiniteEnergy (S i)) :
    FiniteEnergy (∑ i, S i) :=
  Finset.sum_induction _ FiniteEnergy (fun _ _ ha hb => ha.add hb) zero (fun i _ => h i)

theorem comp_left (h : FiniteEnergy L) (S : G →L[ℂ] K) : FiniteEnergy (S.comp L) :=
  lt_of_le_of_lt (hilbertSchmidtEnergy_comp_left S L (referenceBasis H))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

end Elementary

theorem comp_right (h : FiniteEnergy L) (S : K →L[ℂ] H) : FiniteEnergy (L.comp S) :=
  lt_of_le_of_lt (hilbertSchmidtEnergy_comp_right L S (referenceBasis K) (referenceBasis H))
    (ENNReal.mul_lt_top h ENNReal.ofReal_lt_top)

theorem adj (h : FiniteEnergy L) : FiniteEnergy (adjoint L) := by
  unfold FiniteEnergy
  rw [hilbertSchmidtEnergy_adjoint L (referenceBasis H)]
  exact h

theorem any_basis {ι : Type*} (h : FiniteEnergy L) (b : HilbertBasis ι ℂ H) :
    hilbertSchmidtEnergy L b < ⊤ := by
  rw [hilbertSchmidtEnergy_basis_independent _ _ (referenceBasis H)]
  exact h

theorem expansion (h : FiniteEnergy L) :
    Expansion (L.comp (adjoint L)) (L ∘ referenceBasis H) (L ∘ referenceBasis H) := by
  constructor
  · simpa only [Function.comp_apply,sq] using hs_summable_columns L (referenceBasis H) h
  intro x y
  rw [comp_apply,← adjoint_inner_left]
  have he := (referenceBasis H).hasSum_inner_mul_inner (adjoint L y) (adjoint L x)
  simp only [adjoint_inner_left,adjoint_inner_right] at he
  simpa only [Function.comp_apply,mul_comm,adjoint_inner_right] using he

theorem gram (h : FiniteEnergy L) : Nuclear (L.comp (adjoint L)) := h.expansion.nuclear

theorem gram_trace (h : FiniteEnergy L) :
    tr (L.comp (adjoint L)) = ((hilbertSchmidtEnergy L (referenceBasis H)).toReal : ℂ) := by
  rw [h.expansion.trace_eq]
  have hs := hs_summable_columns L (referenceBasis H) h
  unfold hilbertSchmidtEnergy
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs, ENNReal.toReal_ofReal
    (tsum_nonneg (fun _ => sq_nonneg _)), Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  rw [Function.comp_apply,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

end FiniteEnergy

omit [CompleteSpace H] [CompleteSpace G] in
theorem nuclear_sum {ι : Type*} [Fintype ι] (S : ι → H →L[ℂ] G) (h : ∀ i, Nuclear (S i)) :
    Nuclear (∑ i, S i) :=
  Finset.sum_induction _ Nuclear (fun _ _ ha hb => ha.add hb) Nuclear.zero (fun i _ => h i)

theorem factor_energy {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (b : RealSymbol d) (hb : ∀ ξ, 0 ≤ b ξ) (hi : Integrable b.val (angularFrequencyMeasure d)) :
    FiniteEnergy (factor hs b) := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : Countable (exists_hilbertBasis ℂ (ComplexDomainL2 Ω)).choose :=
    hilbertBasis_countable_of_separable (referenceBasis (ComplexDomainL2 Ω))
  exact weightedFourierFactor_energy_lt_top hs b.val b.meas hb hi b.root.lp b.root.mem.coeFn_toLp
    (referenceBasis (ComplexDomainL2 Ω))

end StrictPolya.Rows
end
end
