/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Crossings
public import StrictPolya.Average.Regularized
public import StrictPolya.Pressure.Gram
public import StrictPolya.Residual.Resolvents
public import StrictPolya.Rows.Energy
import Mathlib.Tactic

/-! # One-sided counting for block operators -/

/-! ## The auxiliary subspace for one-sided counting -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The compressed spectral cut has enough vectors to account for any excess,
    and the inverse damping norm of the original pencil is controlled on its basis. -/
theorem exists_trial_cut (U : Damping H) {F D : H →L[ℂ] H}
    (hc : IsCompactOperator F) (hs : IsSelfAdjoint F)
    (hd : IsCompactOperator D) (ht : IsSelfAdjoint D)
    (hb : ∀ x, |form D x| ≤ form U.K x)
    {a : ℝ} (ha : 0 < a) (ha' : a < U.η⁻¹) :
    ∃ L : Cut H,
      compactInclusiveCount (F+D) 1 ≤ compactInclusiveCount (F+a • U.K) (1-a*U.η) +
        Fintype.card L.Idx ∧
      (∀ x ∈ L.high, a * ‖x‖^2 ≤ form D (U.root.Z x)) ∧
      (∀ i : L.Idx, ‖U.root.Z (U.root.Z (L.vec i) - F (U.root.Z (L.vec i)))‖ ≤ 1) := by
  let C : Cut H := ⟨U.matrix F,U.η⁻¹-a,U.matrix_compact hc,U.matrix_sa hs,sub_pos.mpr ha'⟩
  let B : Cut H := ⟨U.matrix (F+D),U.η⁻¹,U.matrix_compact (hc.add hd),
    U.matrix_sa (hs.add ht),inv_pos.mpr U.eta_pos⟩
  refine ⟨C.compress B,?_,?_,?_⟩
  · rw [← U.count_zero_eq (hc.add hd) (hs.add ht), ← U.count_eq hc hs ha',
      (C.compress B).card]
    exact C.index_le B
  · intro x hx
    have h := C.compressed_lower B hx
    change (U.η⁻¹-(U.η⁻¹-a)) * ‖x‖^2 ≤ form (U.matrix (F+D) - U.matrix F) x at h
    rwa [sub_sub_cancel,U.matrix_sub] at h
  · intro i
    rw [← U.matrix_gap]
    exact C.gap_vec_norm B (sub_le_self _ ha.le) (U.matrix_contract hs ht hb) i

/-- The canonical orthonormal basis of a finite spectral cut. -/
def Cut.highBasis (C : Cut H) : OrthonormalBasis C.Idx ℂ C.high := by
  let v : C.Idx → C.high := fun i => ⟨C.vec i,C.mem_high i⟩
  have ho : Orthonormal ℂ v := ⟨C.orthonormal.norm_eq_one,fun _ _ h =>
    C.orthonormal.inner_eq_zero h⟩
  exact OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank'
    (C.card.trans C.dimension.symm)).ge

lemma Cut.highBasis_apply (C : Cut H) (i : C.Idx) : (C.highBasis i : H) = C.vec i := by
  rw [Cut.highBasis,OrthonormalBasis.coe_mk]

end StrictPolya.Residual
end
end

/-! ## Hilbert–Schmidt estimates on a trial subspace -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
open Rows

def energy (T : H →L[ℂ] G) : ℝ := (hilbertSchmidtEnergy T (referenceBasis H)).toReal

omit [CompleteSpace G] in
lemma energy_nonneg (T : H →L[ℂ] G) : 0 ≤ energy T := ENNReal.toReal_nonneg

lemma energy_eq {ι : Type*} (T : H →L[ℂ] G) (b : HilbertBasis ι ℂ H) :
    energy T = (hilbertSchmidtEnergy T b).toReal := by
  rw [energy,hilbertSchmidtEnergy_basis_independent _ _ b]

lemma energy_finite {ι : Type*} [Fintype ι] (T : H →L[ℂ] G) (b : OrthonormalBasis ι ℂ H) :
    energy T = ∑ i, ‖T (b i)‖^2 := by
  rw [energy_eq T b.toHilbertBasis, hilbertSchmidtEnergy, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  simp only [OrthonormalBasis.coe_toHilbertBasis, ENNReal.toReal_ofReal (sq_nonneg _)]

lemma energy_orthonormal {ι : Type*} [Fintype ι] {T : H →L[ℂ] G} (hT : FiniteEnergy T)
    {v : ι → H} (hv : Orthonormal ℂ v) : ∑ i, ‖T (v i)‖^2 ≤ energy T := by
  have h := Pressure.orthonormal_sum_columns T (referenceBasis H) (referenceBasis G) hT hv
  rw [← ENNReal.toReal_ofReal (show 0 ≤ ∑ i, ‖T (v i)‖^2 by positivity)]
  exact ENNReal.toReal_mono (ne_of_lt hT) h

lemma gram_basis (T : H →L[ℂ] G) [FiniteDimensional ℂ H] {n : ℕ}
    (hn : Module.finrank ℂ H = n) :
    ∃ b : OrthonormalBasis (Fin n) ℂ H, ∀ i j, i ≠ j → ⟪T (b i),T (b j)⟫_ℂ = 0 := by
  have hs := (isPositive_adjoint_comp_self T).isSelfAdjoint.isSymmetric
  let b := hs.eigenvectorBasis hn
  refine ⟨b,fun i j hij => ?_⟩
  rw [← adjoint_inner_left]
  change ⟪((adjoint T).comp T).toLinearMap (b i), b j⟫_ℂ = 0
  rw [hs.apply_eigenvectorBasis hn i,inner_smul_left, b.orthonormal.inner_eq_zero hij,mul_zero]

/-- A tangent bound for the reciprocal-square cost, without division by column norms. -/
lemma reciprocal_square_tangent {a C t x : ℝ} (ha : 0 < a) (hc : 0 < C)
    (ht : 0 < t) (hx : a ≤ t*x) :
    3*a^2*C ≤ C^3*x^2 + 2*a^2*t := by
  have h₁ : 2*a*C ≤ C^2*x + a*t := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg C),
      mul_nonneg ha.le (sq_nonneg (C-t))]
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le, mul_nonneg hc.le (sq_nonneg (C*x-a))]

omit [CompleteSpace H] [CompleteSpace G] in
lemma normalized_columns {ι : Type*} {T : H →L[ℂ] G} {b : ι → H}
    (hn : ∀ i, T (b i) ≠ 0) (ho : ∀ i j, i ≠ j → ⟪T (b i),T (b j)⟫_ℂ = 0) :
    Orthonormal ℂ (fun i => ((‖T (b i)‖:ℂ)⁻¹) • T (b i)) := by
  refine ⟨fun i => norm_smul_inv_norm (𝕜 := ℂ) (hn i), ?_⟩
  intro i j hij
  dsimp only
  rw [inner_smul_left,inner_smul_right,ho i j hij,mul_zero,mul_zero]

omit [CompleteSpace H] in
lemma normalized_bound {T : H →L[ℂ] H} {a : ℝ} {x : H} (hx : x ≠ 0)
    (ha : a ≤ form T x) :
    a ≤ ‖x‖^2 * ‖T ((‖x‖:ℂ)⁻¹ • x)‖ := by
  have he := (Complex.re_le_norm ⟪T x,x⟫_ℂ).trans (norm_inner_le_norm _ _)
  refine ha.trans (he.trans_eq ?_)
  have hp := norm_pos_iff.mpr hx
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le]
  field_simp

/-- A lower bound on the Hilbert–Schmidt energy of an operator whose pullback by
    a finite-dimensional column dominates a positive multiple of the identity. -/
theorem index_energy [FiniteDimensional ℂ H] (X : H →L[ℂ] G)
    {L : G →L[ℂ] G} (hl : FiniteEnergy L) {a C : ℝ} (ha : 0 < a) (hc : 0 < C)
    (h₁ : energy X ≤ C * Module.finrank ℂ H)
    (h₂ : ∀ x, a * ‖x‖^2 ≤ form L (X x)) :
    (Module.finrank ℂ H:ℝ) * a^2 ≤ C^2 * energy L := by
  let n := Module.finrank ℂ H
  obtain ⟨b,hb⟩ := gram_basis X (show Module.finrank ℂ H = n from rfl)
  have hx (i : Fin n) : a ≤ form L (X (b i)) := by
    simpa only [b.orthonormal.norm_eq_one, one_pow, mul_one] using h₂ (b i)
  have hn (i : Fin n) : X (b i) ≠ 0 := by
    intro hz
    have h := hx i
    simp [form,hz] at h
    exact ha.not_ge h
  let v := fun i : Fin n => ((‖X (b i)‖:ℂ)⁻¹) • X (b i)
  have ho : Orthonormal ℂ v := normalized_columns hn hb
  have h₃ := energy_orthonormal hl ho
  have h₄ (i : Fin n) : 3*a^2*C ≤ C^3*‖L (v i)‖^2 + 2*a^2*‖X (b i)‖^2 :=
    reciprocal_square_tangent ha hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hn i)))
      (normalized_bound (hn i) (hx i))
  have h₅ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₄ i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← energy_finite X b] at h₅
  change energy X ≤ C * n at h₁
  change (n:ℝ) * a^2 ≤ C^2 * energy L
  apply le_of_mul_le_mul_left _ hc
  linarith only [h₅, mul_le_mul_of_nonneg_left h₁ (sq_nonneg a),
    mul_le_mul_of_nonneg_left h₃ (pow_nonneg hc.le 3)]

end StrictPolya.Residual
end
end

/-! ## A one-sided count estimate by a localized Hilbert–Schmidt energy -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
open Rows

/-- One-sided counting theorem, allowing an error in a finite truncation of
    the localized kernel. The conclusion retains the inclusive endpoint. -/
theorem localized_count (U : Damping H) {F D : H →L[ℂ] H}
    (hf : IsCompactOperator F) (hs : IsSelfAdjoint F)
    (hd : IsCompactOperator D) (ht : IsSelfAdjoint D)
    (hb : ∀ x, |form D x| ≤ form U.K x)
    {a b c : ℝ} (ha : 0 < a) (ha' : a < U.η⁻¹) (hb' : 0 < b) (hc : 0 ≤ c)
    (X : H →L[ℂ] G) {L : G →L[ℂ] G} (hl : FiniteEnergy L)
    (h₁ : ∀ x, ‖X x‖^2 ≤ U.η*‖x‖^2 + form U.K x + c * ‖U.root.Z (x - F x)‖^2)
    (h₂ : ∀ x, form D x - (a-b) * (U.η*‖x‖^2 + form U.K x) ≤ form L (X x)) :
    ((compactInclusiveCount (F+D) 1:ℝ) -
      compactInclusiveCount (F+a • U.K) (1-a*U.η)) * b^2 ≤ (1+c)^2 * energy L := by
  obtain ⟨C,hC,hD,hX⟩ := exists_trial_cut U hf hs hd ht hb ha ha'
  let Y := X.comp (U.root.Z.comp C.high.subtypeL)
  have hy (i : C.Idx) : ‖Y (C.highBasis i)‖^2 ≤ 1+c := by
    change ‖X (U.root.Z (C.highBasis i))‖^2 ≤ _
    rw [C.highBasis_apply]
    refine (h₁ _).trans ?_
    rw [U.root_form, C.orthonormal.norm_eq_one, one_pow]
    exact add_le_add le_rfl (mul_le_of_le_one_right hc (pow_le_one₀
      (norm_nonneg _) (hX i)))
  have hy' : energy Y ≤ (1+c) * Module.finrank ℂ C.high := by
    rw [energy_finite Y C.highBasis,C.dimension,← C.card]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hy i)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  have hz (x : C.high) : b * ‖x‖^2 ≤ form L (Y x) := by
    refine le_trans ?_ (h₂ (U.root.Z x))
    rw [U.root_form]
    change b * ‖(x:H)‖^2 ≤ _
    linarith only [hD x x.2]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg b))
    (index_energy Y hl hb' (by positivity) hy' hz)
  rw [C.dimension, ← C.card,sub_le_iff_le_add', ← Nat.cast_add]
  exact_mod_cast hC

end StrictPolya.Residual
end
end

/-! ## Hilbert–Schmidt energy of finite block matrices -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {ι : Type} [Fintype ι]
open Rows

abbrev Blocks (ι : Type) (H : Type) := PiLp 2 (fun _ : ι => H)

def stack (X : ι → H →L[ℂ] G) : H →L[ℂ] Blocks ι G :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => G)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi X)

omit [CompleteSpace H] [CompleteSpace G] [Fintype ι] in
lemma stack_apply (X : ι → H →L[ℂ] G) (x : H) (i : ι) : stack X x i = X i x := rfl

omit [CompleteSpace H] [CompleteSpace G] in
lemma stack_norm (X : ι → H →L[ℂ] G) (x : H) : ‖stack X x‖^2 = ∑ i, ‖X i x‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ _

omit [CompleteSpace G] in
lemma stack_hs (X : ι → H →L[ℂ] G) :
    hilbertSchmidtEnergy (stack X) (referenceBasis H) =
      ∑ i, hilbertSchmidtEnergy (X i) (referenceBasis H) := by
  unfold hilbertSchmidtEnergy
  conv_lhs =>
    arg 1
    ext j
    rw [stack_norm,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  let f := fun j i => ENNReal.ofReal (‖X i (referenceBasis H j)‖^2)
  calc
    _ = ∑' j, ∑' i, f j i := by simp only [f,tsum_fintype]
    _ = _ := by rw [tsum_comm,tsum_fintype]


omit [CompleteSpace G] in
lemma stack_finite {X : ι → H →L[ℂ] G} (h : ∀ i, FiniteEnergy (X i)) :
    FiniteEnergy (stack X) := by
  rw [FiniteEnergy,stack_hs]
  exact ENNReal.sum_lt_top.mpr (fun i _ => h i)

omit [CompleteSpace G] in
lemma stack_energy {X : ι → H →L[ℂ] G} (h : ∀ i, FiniteEnergy (X i)) :
    energy (stack X) = ∑ i, energy (X i) := by
  rw [energy,stack_hs,ENNReal.toReal_sum (fun i _ => ne_of_lt (h i))]
  rfl

lemma energy_adjoint (X : H →L[ℂ] G) : energy (adjoint X) = energy X := by
  rw [energy,energy,hilbertSchmidtEnergy_adjoint X (referenceBasis H)]

def blocks (L : ι → ι → H →L[ℂ] H) : Blocks ι H →L[ℂ] Blocks ι H :=
  stack (fun i => adjoint (stack (fun j => adjoint (L i j))))

lemma blocks_finite {L : ι → ι → H →L[ℂ] H} (h : ∀ i j, FiniteEnergy (L i j)) :
    FiniteEnergy (blocks L) :=
  stack_finite (fun i => (stack_finite (fun j => (h i j).adj)).adj)

lemma blocks_energy {L : ι → ι → H →L[ℂ] H} (h : ∀ i j, FiniteEnergy (L i j)) :
    energy (blocks L) = ∑ i, ∑ j, energy (L i j) := by
  rw [blocks,stack_energy (fun i => (stack_finite (fun j => (h i j).adj)).adj)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [energy_adjoint,stack_energy (fun j => (h i j).adj)]
  simp only [energy_adjoint]

lemma blocks_form (L : ι → ι → H →L[ℂ] H) (x : Blocks ι H) :
    form (blocks L) x = ∑ i, ∑ j, (⟪L i j (x j), x i⟫_ℂ).re := by
  rw [form,blocks,PiLp.inner_apply]
  simp only [stack_apply, adjoint_inner_left, PiLp.inner_apply, adjoint_inner_right,
    Complex.re_sum]


end StrictPolya.Residual
end
end

/-! ## Pairings of localized columns -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Rows

lemma finite_energy_scale {T : H →L[ℂ] H} (hT : FiniteEnergy T) (c : ℝ) :
    FiniteEnergy (c • T) := by
  rw [← Complex.coe_smul,FiniteEnergy,hilbertSchmidtEnergy_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT

lemma energy_scale (T : H →L[ℂ] H) (c : ℝ) :
    energy (c • T) = c^2 * energy T := by
  rw [← Complex.coe_smul,energy,hilbertSchmidtEnergy_smul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _),Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

omit [CompleteSpace H] in
lemma inner_real_cancel {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (L : H →L[ℂ] H) (x y : H) :
    ⟪((a*b)⁻¹ • L) (b • x), a • y⟫_ℂ = ⟪L x,y⟫_ℂ := by
  rw [smul_apply,map_smul_of_tower, ← Complex.coe_smul, ← Complex.coe_smul,
    ← Complex.coe_smul,inner_smul_left,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.conj_ofReal]
  push_cast
  field_simp

namespace Patch
variable (P Q : Patch H) (U : Base H) {η : ℝ} (hη : 0 < η)

def weighted := Real.sqrt P.τ • ((P.response U hη).column * P.χ)

def entry (E : H →L[ℂ] H) :=
  ((Real.sqrt P.τ) * (Real.sqrt Q.τ))⁻¹ •
    (star (P.response U hη).factor * E * (Q.response U hη).factor)

lemma weighted_norm (x : H) :
    ‖P.weighted U hη x‖^2 = P.τ * ‖(P.response U hη).column (P.χ x)‖^2 := by
  rw [weighted,smul_apply,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt P.τ_pos.le]
  rfl

lemma entry_finite {E : H →L[ℂ] H} (he : FiniteEnergy E) :
    FiniteEnergy (P.entry Q U hη E) :=
  finite_energy_scale ((he.comp_left _).comp_right _) _

lemma entry_energy (E : H →L[ℂ] H) :
    energy (P.entry Q U hη E) =
      (P.τ * Q.τ)⁻¹ * energy (star (P.response U hη).factor * E * (Q.response U hη).factor) := by
  rw [entry,energy_scale,inv_pow,mul_pow,Real.sq_sqrt P.τ_pos.le,Real.sq_sqrt Q.τ_pos.le]

lemma pairing (hp : P.Compatible U) (hq : Q.Compatible U) (E : H →L[ℂ] H) (x : H) :
    (⟪P.entry Q U hη E (Q.weighted U hη x),P.weighted U hη x⟫_ℂ).re =
      form (P.χ * E * Q.χ) (U.T x) := by
  rw [entry,weighted,weighted,smul_apply _ _ x,smul_apply _ _ x,
    inner_real_cancel (Real.sqrt_pos.mpr P.τ_pos).ne' (Real.sqrt_pos.mpr Q.τ_pos).ne']
  let R := P.response U hη
  let S := Q.response U hη
  change (⟪(adjoint R.factor) (E ((S.factor * S.column) (Q.χ x))),R.column (P.χ x)⟫_ℂ).re = _
  rw [adjoint_inner_left, S.factor_column]
  change (⟪E (Q.T (Q.χ x)), (R.factor * R.column) (P.χ x)⟫_ℂ).re = _
  rw [R.factor_column]
  change (⟪E (Q.T (Q.χ x)), P.T (P.χ x)⟫_ℂ).re =
    (⟪P.χ (E (Q.χ (U.T x))),U.T x⟫_ℂ).re
  rw [hp.left,hq.left,symm_inner P.sχ]
end Patch

end StrictPolya.Residual
end
end

/-! ## An index estimate for a finite set of labels -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type} [Fintype ι]
open Rows

omit [CompleteSpace H] in
lemma form_sum (L : ι → H →L[ℂ] H) (x : H) : form (∑ i, L i) x = ∑ i, form (L i) x := by
  simp only [form,sum_apply,sum_inner,Complex.re_sum]

def partialKernel (P : ι → Patch H) (E : ι → ι → H →L[ℂ] H) :=
  ∑ i, ∑ j, (P i).χ * E i j * (P j).χ

lemma pairing_sum {P : ι → Patch H} {U : Base H}
    (E : ι → ι → H →L[ℂ] H) {η : ℝ} (hη : 0 < η)
    (h : ∀ i, (P i).Compatible U) (x : H) :
    form (blocks (fun i j => (P i).entry (P j) U hη (E i j)))
      (stack (fun i => (P i).weighted U hη) x) = form (partialKernel P E) (U.T x) := by
  simp only [blocks_form,stack_apply,partialKernel,form_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (P i).pairing (P j) U hη (h i) (h j) (E i j) x

lemma column_sum {P : ι → Patch H} {U : Base H} {c η : ℝ} (h : Budget P U c)
    (hη : 0 < η) (x : H) :
    ‖stack (fun i => (P i).weighted U hη) x‖^2 ≤ (U.globalDamp hη).η * ‖x‖^2 +
      form (U.globalDamp hη).K x + c * ‖(U.globalDamp hη).root.Z (x-U.F x)‖^2 := by
  simp only [stack_norm,Patch.weighted_norm, U.B_form]
  exact h.sum_bound hη x

namespace Base
variable (U : Base H) {D : H →L[ℂ] H} {η a b c : ℝ}

def difference (D : H →L[ℂ] H) (a η : ℝ) :=
  (compactInclusiveCount (U.T * (U.S+D) * U.T) 1 : ℝ) -
    compactInclusiveCount (U.T * (U.S+a • U.B) * U.T) (1-a*η)

lemma finite_index (hd : IsCompactOperator D) (hs : IsSelfAdjoint D)
    (hB : ∀ x, |form D x| ≤ form U.B x) (hη : 0 < η)
    (ha : 0 < a) (ha' : a < η⁻¹) (hb : 0 < b) (hb' : b ≤ a) (hc : 0 ≤ c)
    {P : ι → Patch H} (h : Budget P U c)
    {E : ι → ι → H →L[ℂ] H} (he : ∀ i j, FiniteEnergy (E i j))
    (happrox : ∀ x, form D (U.T x) - (a-b)*(η*‖x‖^2) ≤ form (partialKernel P E) (U.T x)) :
    U.difference D a η * b^2 ≤
      (1+c)^2 * ∑ i, ∑ j, energy ((P i).entry (P j) U hη (E i j)) := by
  have he' : ∀ i j, FiniteEnergy ((P i).entry (P j) U hη (E i j)) :=
    fun i j => Patch.entry_finite _ _ _ _ (he i j)
  rw [difference,mul_add,mul_add, add_mul, add_mul, mul_smul_comm, smul_mul_assoc,
    ← blocks_energy he']
  refine localized_count (U.globalDamp hη) U.F_compact U.F_sa ((hd.comp_clm U.T).clm_comp U.T)
    (Average.sandwich_sa U.sT hs) ?_ ha ha' hb hc _ (blocks_finite he') (column_sum h hη) ?_
  · intro x
    rw [form_conj U.sT, U.B_form]
    exact hB _
  intro x
  rw [form_conj U.sT,pairing_sum E hη h.compatible]
  refine le_trans (sub_le_sub_left ?_ _) (happrox x)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (form_pos (U.globalDamp hη).pos x)) (sub_nonneg.mpr hb')
end Base


omit [CompleteSpace H] in
lemma form_norm_le (A : H →L[ℂ] H) (x : H) : |form A x| ≤ ‖A‖ * ‖x‖^2 := by
  calc
    _ ≤ ‖⟪A x,x⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖A x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ ‖A‖ * ‖x‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

omit [CompleteSpace H] in
lemma form_approximate {D E T : H →L[ℂ] H} {a b η : ℝ}
    (he : ‖D-E‖ * ‖T‖^2 ≤ (a-b)*η) (x : H) :
    form D (T x) - (a-b)*(η*‖x‖^2) ≤ form E (T x) := by
  rw [sub_le_comm, ← form_sub]
  calc
    _ ≤ ‖D-E‖ * ‖T x‖^2 := le_trans (le_abs_self _) (form_norm_le _ _)
    _ ≤ ‖D-E‖ * (‖T‖ * ‖x‖)^2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (T.le_opNorm _)) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

end StrictPolya.Residual
end
end

/-! ## The joint index estimate with countably many labels -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type}
open Rows

/-- Squared Hilbert–Schmidt energy of a pair of factored local resolvents. -/
def joint (R S : Response H) (E : H →L[ℂ] H) :=
  energy (star R.factor * E * S.factor)

lemma joint_nonneg (R S : Response H) (E : H →L[ℂ] H) : 0 ≤ joint R S E := energy_nonneg _

def weightedJoint (P Q : Patch H) (U : Base H) {η : ℝ} (hη : 0 < η) (E : H →L[ℂ] H) :=
  (P.τ * Q.τ)⁻¹ * joint (P.response U hη) (Q.response U hη) E

lemma weightedJoint_eq (P Q : Patch H) (U : Base H) {η : ℝ} (hη : 0 < η) (E : H →L[ℂ] H) :
    weightedJoint P Q U hη E = energy (P.entry Q U hη E) :=
  (P.entry_energy Q U hη E).symm

lemma weightedJoint_nonneg (P Q : Patch H) (U : Base H) {η : ℝ} (hη : 0 < η)
    (E : H →L[ℂ] H) : 0 ≤ weightedJoint P Q U hη E := by
  rw [weightedJoint_eq]
  exact energy_nonneg _

lemma partial_pair_le (s : Finset ι) (f : ι → ι → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    ENNReal.ofReal (∑ i : s, ∑ j : s, f i j) ≤ ∑' i, ∑' j, ENNReal.ofReal (f i j) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun (i : s) _ => Finset.sum_nonneg (fun (j : s) _ => hf i j))]
  refine le_trans ?_ (sum_le_tsum s)
  rw [Finset.sum_subtype s (fun _ => Iff.rfl)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun (j : s) _ => hf i j)]
  simpa only [Finset.sum_subtype s (fun _ => Iff.rfl)] using
    (sum_le_tsum (f := fun j => ENNReal.ofReal (f i j)) s)

def kernelSum (P : ι → Patch H) (E : ι → ι → H →L[ℂ] H) (s : Finset ι) :=
  partialKernel (fun i : s => P i) (fun i j : s => E i j)

def jointSum (P : ι → Patch H) (U : Base H) {η : ℝ} (hη : 0 < η)
    (E : ι → ι → H →L[ℂ] H) :=
  ∑' i, ∑' j, ENNReal.ofReal (weightedJoint (P i) (P j) U hη (E i j))

/-- Passing through compressed finite matrices avoids the need to select an eigenbasis
measurably. The bound is meaningful even when the sum diverges at an individual sample. -/
theorem Base.joint_index (U : Base H) {D : H →L[ℂ] H} {η a c : ℝ}
    (hd : IsCompactOperator D) (hs : IsSelfAdjoint D)
    (hB : ∀ x, |form D x| ≤ form U.B x) (hη : 0 < η)
    (ha : 0 < a) (ha' : a < η⁻¹) (hc : 0 ≤ c)
    {P : ι → Patch H} (h : ∀ s : Finset ι, Budget (fun i : s => P i) U c)
    {E : ι → ι → H →L[ℂ] H} (he : ∀ i j, FiniteEnergy (E i j))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ s : Finset ι, ‖D - kernelSum P E s‖ * ‖U.T‖^2 ≤ ε) :
    ENNReal.ofReal (U.difference D a η * a^2) ≤ ENNReal.ofReal ((1+c)^2) * jointSum P U hη E := by
  have ht : Tendsto (fun b : ℝ => U.difference D a η * b^2)
      (𝓝[<] a) (𝓝 (U.difference D a η * a^2)) :=
    tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).pow _)
  apply le_of_tendsto (ENNReal.tendsto_ofReal ht)
  filter_upwards [Ioo_mem_nhdsLT ha] with b hb
  obtain ⟨s,hs'⟩ := happrox _ (mul_pos (sub_pos.mpr hb.2) hη)
  refine le_trans (ENNReal.ofReal_le_ofReal
    (U.finite_index hd hs hB hη ha ha' hb.1 hb.2.le hc (h s)
      (fun i j => he i j) (form_approximate hs'))) ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  apply mul_le_mul_right
  simpa only [weightedJoint_eq,jointSum] using
    partial_pair_le s (fun i j => weightedJoint (P i) (P j) U hη (E i j))
      (fun i j => weightedJoint_nonneg _ _ _ _ _)

end StrictPolya.Residual
end
end

/-! ## Block diagonal forms on the full row space -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Average
variable {ι : Type} [Fintype ι]

abbrev diagonalOp (A : ι → H →L[ℂ] H) : Blocks ι H →L[ℂ] Blocks ι H :=
  pairedFiniteBlockDiagonal A

omit [CompleteSpace H] in
lemma diagonal_mul (A B : ι → H →L[ℂ] H) :
    diagonalOp A * diagonalOp B = diagonalOp (fun i => A i * B i) := by
  ext x i : 2
  simp only [diagonalOp,ContinuousLinearMap.mul_def,comp_apply,pairedFiniteBlockDiagonal_apply]

omit [CompleteSpace H] in
lemma diagonal_one : diagonalOp (fun _ : ι => (1 : H →L[ℂ] H)) = 1 := by
  ext x i : 2
  simp only [diagonalOp,pairedFiniteBlockDiagonal_apply]
  rfl

omit [CompleteSpace H] in
lemma diagonal_upper {A : ι → H →L[ℂ] H} {z : ℂ} (h : ∀ i, UpperForm z (A i)) :
    UpperForm z (diagonalOp A) := by
  intro x hx
  have he : ∃ i, A i (x i) ≠ 0 := by
    by_contra! h'
    apply hx
    ext i
    simpa only [diagonalOp,pairedFiniteBlockDiagonal_apply,PiLp.zero_apply] using h' i
  obtain ⟨i,hi⟩ := he
  simp only [diagonalOp,PiLp.inner_apply,Complex.im_sum,pairedFiniteBlockDiagonal_apply,
    PiLp.smul_apply]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ i,h i _ hi⟩
  by_cases hj : A j (x j) = 0
  · simp [hj]
  exact (h j _ hj).le

omit [CompleteSpace H] in
lemma diagonal_slope {A X : ι → H →L[ℂ] H} {z : ℂ} {k : ℝ}
    (h : ∀ i x, k * ‖X i (A i x)‖^2 ≤ (⟪A i x,z • x⟫_ℂ).im) (x : Blocks ι H) :
    k * ‖diagonalOp X (diagonalOp A x)‖^2 ≤ (⟪diagonalOp A x,z • x⟫_ℂ).im := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, PiLp.inner_apply, Complex.im_sum]
  simp only [diagonalOp,pairedFiniteBlockDiagonal_apply,PiLp.smul_apply]
  exact Finset.sum_le_sum fun i _ => h i _

omit [CompleteSpace H] in
lemma diagonal_norm {A : ι → H →L[ℂ] H} {c : ℝ} (hc : 0 ≤ c) (ha : ∀ i, ‖A i‖ ≤ c) :
    ‖diagonalOp A‖ ≤ c := by
  apply opNorm_le_bound _ hc
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  simp only [diagonalOp,pairedFiniteBlockDiagonal_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((A i).le_of_opNorm_le (ha i) _) 2

def repeatOp (ι : Type) [Fintype ι] : (H →L[ℂ] H) →L[ℂ] (Blocks ι H →L[ℂ] Blocks ι H) :=
  ({ toFun := fun A => diagonalOp (fun _ : ι => A)
     map_add' := by
       intro A B
       ext x i : 2
       simp only [diagonalOp,pairedFiniteBlockDiagonal_apply,add_apply,PiLp.add_apply]
     map_smul' := by
       intro c A
       ext x i : 2
       simp only [RingHom.id_apply,diagonalOp,pairedFiniteBlockDiagonal_apply,smul_apply,
        PiLp.smul_apply] } :
    (H →L[ℂ] H) →ₗ[ℂ] (Blocks ι H →L[ℂ] Blocks ι H)).mkContinuous 1 (by
      intro A
      rw [one_mul]
      exact diagonal_norm (norm_nonneg A) (fun _ => le_rfl))

lemma repeat_sa (ι : Type) [Fintype ι] {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) :
    IsSelfAdjoint (repeatOp ι A) :=
  pairedFiniteBlockDiagonal_isSelfAdjoint (fun _ : ι => A) (fun _ => ha)

end StrictPolya.Residual
end
end
