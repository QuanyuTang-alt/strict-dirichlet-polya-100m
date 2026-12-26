/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Center.Roots
public import StrictPolya.Average.Regularized
import Mathlib.Tactic

/-! # Local resolvent estimates -/

/-! ## Finite spectral cuts and their orthogonal complements -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive threshold for a compact self-adjoint operator. -/
structure Cut (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  T : H →L[ℂ] H
  s : ℝ
  compact : IsCompactOperator T
  sa : IsSelfAdjoint T
  pos : 0 < s

namespace Cut
variable (C : Cut H)

abbrev Idx := {i : CompactEigenIndex C.T // C.s ≤ i.1.re}

instance instFintypeIdx : Fintype C.Idx :=
  (compactEigenbasis_threshold_finite C.T C.compact C.sa C.pos).fintype

lemma card : Fintype.card C.Idx = compactInclusiveCount C.T C.s :=
  Nat.card_eq_fintype_card.symm

def basis : HilbertBasis (CompactEigenIndex C.T) ℂ H :=
  compactEigenbasis C.T C.compact C.sa

def vec (i : C.Idx) : H := C.basis i.1

def value (i : C.Idx) : ℝ := i.1.1.re

lemma eigen (i : C.Idx) : C.T (C.vec i) = (C.value i : ℂ) • C.vec i := by
  have he : (C.value i : ℂ) = i.1.1 :=
    Complex.conj_eq_iff_re.mp (compactEigenbasis_conj C.T C.compact C.sa i.1)
  rw [he]
  exact compactEigenbasis_eigen C.T C.compact C.sa _

lemma value_ge (i : C.Idx) : C.s ≤ C.value i := i.2

lemma orthonormal : Orthonormal ℂ C.vec :=
  C.basis.orthonormal.comp Subtype.val Subtype.val_injective

def high : Submodule ℂ H := Submodule.span ℂ (Set.range C.vec)
def low : Submodule ℂ H := C.highᗮ

lemma mem_high (i : C.Idx) : C.vec i ∈ C.high :=
  Submodule.subset_span (Set.mem_range_self i)

instance finite_high : FiniteDimensional ℂ C.high :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range C.vec)

lemma dimension : Module.finrank ℂ C.high = compactInclusiveCount C.T C.s :=
  (finrank_span_eq_card C.orthonormal.linearIndependent).trans C.card

lemma mem_low {x : H} : x ∈ C.low ↔ ∀ i, ⟪C.vec i,x⟫_ℂ = 0 := by
  constructor
  · exact fun h i => (C.high.mem_orthogonal x).mp h _ (C.mem_high i)
  · intro h
    rw [low, Submodule.mem_orthogonal']
    have hs : C.high ≤ LinearMap.ker (innerSL ℂ x).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change ⟪x,C.vec i⟫_ℂ = 0
      rw [← inner_conj_symm, h, map_zero]
    exact fun u hu => hs hu
lemma high_lower {x : H} (hx : x ∈ C.high) :
    C.s * ‖x‖^2 ≤ (⟪C.T x,x⟫_ℂ).re := by
  have hzero (i : CompactEigenIndex C.T) (hi : i.1.re < C.s) :
      ⟪C.basis i,x⟫_ℂ = 0 := by
    have hsub : C.high ≤ LinearMap.ker (innerSL ℂ (C.basis i)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      change ⟪C.basis i,C.basis k.val⟫_ℂ = 0
      exact C.basis.orthonormal.inner_eq_zero
        (fun he => (hi.not_ge (he.symm ▸ k.property)))
    exact hsub hx
  refine hasSum_le ?_ ((hasSum_norm_sq_inner C.basis x).mul_left C.s)
    (compactEigenbasis_quadratic_hasSum C.T C.compact C.sa x)
  intro i
  change C.s * ‖⟪C.basis i,x⟫_ℂ‖^2 ≤ i.1.re * ‖⟪C.basis i,x⟫_ℂ‖^2
  rcases lt_or_ge i.1.re C.s with hi|hi
  · simp [hzero i hi]
  · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)

lemma low_upper {x : H} (hx : x ∈ C.low) :
    (⟪C.T x,x⟫_ℂ).re ≤ C.s * ‖x‖^2 := by
  by_cases h : x = 0
  · simp [h]
  exact (compactEigenbasis_quadratic_lt_of_high_coeff_zero C.T C.compact C.sa C.s x h
    (fun i hi => C.mem_low.mp hx ⟨i,hi⟩)).le

lemma low_invariant {x : H} (hx : x ∈ C.low) : C.T x ∈ C.low := by
  rw [C.mem_low]
  intro i
  rw [← C.sa.adjoint_eq, adjoint_inner_right, C.eigen, inner_smul_left, C.mem_low.mp hx, mul_zero]

def P : H →L[ℂ] H := C.highᗮ.starProjection

lemma P_mem (x : H) : C.P x ∈ C.low :=
  C.highᗮ.starProjection_apply_mem x

lemma P_fix {x : H} (hx : x ∈ C.low) : C.P x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

lemma P_inner (x y : H) : ⟪C.P x,y⟫_ℂ = ⟪x,C.P y⟫_ℂ :=
  C.highᗮ.inner_starProjection_left_eq_right _ _

lemma P_sa : IsSelfAdjoint C.P := by
  apply isSelfAdjoint_iff'.mpr
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left, C.P_inner]

lemma norm_P (x : H) : ‖C.P x‖ ≤ ‖x‖ :=
  C.highᗮ.norm_starProjection_apply_le x

end Cut

end StrictPolya.Residual
end
end

/-! ## Codimension bound at an inclusive spectral level -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Cut
variable (C B : Cut H)

def compress : Cut H where
  T := C.P.comp (B.T.comp C.P)
  s := B.s
  compact := (B.compact.comp_clm C.P).clm_comp C.P
  sa := by simpa only [C.P_sa.adjoint_eq] using B.sa.conj_adjoint C.P
  pos := B.pos

lemma compress_apply (x : H) : (C.compress B).T x = C.P (B.T (C.P x)) := rfl

lemma compress_s : (C.compress B).s = B.s := rfl

lemma compress_form {x : H} (hx : x ∈ C.low) :
    ⟪(C.compress B).T x,x⟫_ℂ = ⟪B.T x,x⟫_ℂ := by
  rw [compress_apply, C.P_inner, C.P_fix hx]

lemma compress_vec_mem (i : (C.compress B).Idx) : (C.compress B).vec i ∈ C.low := by
  let D := C.compress B
  have hn : (D.value i : ℂ) ≠ 0 := by exact_mod_cast (D.pos.trans_le (D.value_ge i)).ne'
  have he : D.vec i = (D.value i : ℂ)⁻¹ • D.T (D.vec i) := by
    rw [D.eigen,inv_smul_smul₀ hn]
  rw [he]
  exact C.low.smul_mem _ (C.P_mem _)

lemma compress_high_le : (C.compress B).high ≤ C.low := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact C.compress_vec_mem B i

def coordinates (V : Submodule ℂ H) : V →ₗ[ℂ] (C.Idx → ℂ) where
  toFun x i := ⟪C.vec i,(x:H)⟫_ℂ
  map_add' x y := by ext i; exact inner_add_right _ _ _
  map_smul' a x := by ext i; exact inner_smul_right _ _ _

lemma index_injective :
    Function.Injective ((C.coordinates B.high).prod ((C.compress B).coordinates B.high)) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  have hc : C.coordinates B.high x = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
  have he : (C.compress B).coordinates B.high x = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
  have h₁ : (x:H) ∈ C.low := C.mem_low.mpr fun i => congrFun hc i
  apply Subtype.val_injective
  change (x:H) = 0
  by_contra hn
  let D := C.compress B
  have h₂ := compactEigenbasis_quadratic_lt_of_high_coeff_zero D.T D.compact D.sa D.s
    (x:H) hn (fun i hi => congrFun he ⟨i,hi⟩)
  change (⟪(C.compress B).T x,x⟫_ℂ).re < B.s * ‖(x:H)‖^2 at h₂
  rw [C.compress_form B h₁] at h₂
  exact h₂.not_ge (B.high_lower x.2)

theorem index_le : compactInclusiveCount B.T B.s ≤
    compactInclusiveCount C.T C.s + compactInclusiveCount (C.compress B).T B.s := by
  have h := LinearMap.finrank_le_finrank_of_injective (C.index_injective B)
  rwa [B.dimension, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, C.card,
    (C.compress B).card, C.compress_s] at h

def gap (b : ℝ) : H →L[ℂ] H := b • (1 : H →L[ℂ] H) - C.T

lemma gap_apply (b : ℝ) (x : H) : C.gap b x = b • x - C.T x := rfl

lemma gap_form (b : ℝ) (x : H) :
    (⟪C.gap b x,x⟫_ℂ).re = b * ‖x‖^2 - (⟪C.T x,x⟫_ℂ).re := by
  rw [gap_apply, inner_sub_left, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K, Complex.sub_re]
  simp [← Complex.ofReal_pow]

lemma gap_mem {x : H} (hx : x ∈ C.low) (b : ℝ) : C.gap b x ∈ C.low := by
  rw [gap_apply, ← Complex.coe_smul]
  exact C.low.sub_mem (C.low.smul_mem _ hx) (C.low_invariant hx)

lemma compressed_lower {x : H} (hx : x ∈ (C.compress B).high) :
    (B.s - C.s) * ‖x‖^2 ≤ (⟪(B.T-C.T) x,x⟫_ℂ).re := by
  have h₁ := C.low_upper (C.compress_high_le B hx)
  have h₂ := (C.compress B).high_lower hx
  rw [compress_s, C.compress_form B (C.compress_high_le B hx)] at h₂
  rw [sub_apply,inner_sub_left,Complex.sub_re,sub_mul]
  exact sub_le_sub h₂ h₁

lemma compressed_eigen (i : (C.compress B).Idx) :
    let y := (C.compress B).vec i
    C.P ((B.T-C.T) y) =
      C.gap B.s y + (((C.compress B).value i - B.s):ℝ) • y := by
  intro y
  have h := C.compress_vec_mem B i
  have h' := (C.compress B).eigen i
  rw [compress_apply, C.P_fix h, Complex.coe_smul] at h'
  rw [sub_apply, map_sub, C.P_fix (C.low_invariant h), h', gap_apply]
  dsimp only [y]
  module

lemma gap_norm {x : H} (hx : x ∈ C.low) (hCB : C.s ≤ B.s) {t : ℝ} (ht : 0 ≤ t) :
    ‖C.gap B.s x‖ ≤ ‖C.gap B.s x + t • x‖ := by
  have hu : 0 ≤ (⟪C.gap B.s x,x⟫_ℂ).re := by
    rw [gap_form]
    exact sub_nonneg.mpr ((C.low_upper hx).trans (mul_le_mul_of_nonneg_right hCB (sq_nonneg _)))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq (𝕜 := ℂ), ← Complex.coe_smul t, inner_smul_right]
  change _ ≤ _ + 2 * ((t:ℂ)*⟪C.gap B.s x,x⟫_ℂ).re + _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)

lemma gap_vec_norm (hCB : C.s ≤ B.s) (hD : ∀ x, ‖(B.T-C.T) x‖ ≤ ‖x‖)
    (i : (C.compress B).Idx) : ‖C.gap B.s ((C.compress B).vec i)‖ ≤ 1 := by
  have ht := sub_nonneg.mpr ((C.compress B).value_ge i)
  refine (C.gap_norm B (C.compress_vec_mem B i) hCB ht).trans ?_
  rw [compress_s, ← C.compressed_eigen B i]
  exact (C.norm_P _).trans ((hD _).trans_eq ((C.compress B).orthonormal.norm_eq_one i))

end Cut

end StrictPolya.Residual
end
end

/-! ## Real quadratic forms and polarization bounds -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def form (A : H →L[ℂ] H) (x : H) : ℝ := (⟪A x,x⟫_ℂ).re

omit [CompleteSpace H] in
lemma form_add (A B : H →L[ℂ] H) (x : H) : form (A+B) x = form A x + form B x := by
  rw [form, add_apply, inner_add_left, Complex.add_re]
  rfl

omit [CompleteSpace H] in
lemma form_sub (A B : H →L[ℂ] H) (x : H) : form (A-B) x = form A x - form B x := by
  rw [form, sub_apply, inner_sub_left, Complex.sub_re]
  rfl

omit [CompleteSpace H] in
lemma form_smul (A : H →L[ℂ] H) (c : ℝ) (x : H) : form (c • A) x = c * form A x := by
  rw [form, smul_apply, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

omit [CompleteSpace H] in
lemma form_one (x : H) : form (1 : H →L[ℂ] H) x = ‖x‖^2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

omit [CompleteSpace H] in
lemma form_pos {A : H →L[ℂ] H} (ha : A.IsPositive) (x : H) : 0 ≤ form A x :=
  ha.re_inner_nonneg_left x

lemma symm_inner {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) (x y : H) :
    ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ := ha.isSymmetric x y

lemma symm_re {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) (x y : H) :
    (⟪A x,y⟫_ℂ).re = (⟪A y,x⟫_ℂ).re := by
  rw [symm_inner ha]
  exact inner_re_symm (𝕜 := ℂ) x (A y)

lemma form_conj {T : H →L[ℂ] H} (ht : IsSelfAdjoint T) (A : H →L[ℂ] H) (x : H) :
    form (T*A*T) x = form A (T x) := by
  change (⟪T (A (T x)),x⟫_ℂ).re = _
  rw [symm_inner ht]
  rfl

omit [CompleteSpace H] in
lemma form_real (A : H →L[ℂ] H) (t : ℝ) (x : H) :
    form A (t • x) = t^2 * form A x := by
  rw [form, ← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, pow_two]
  rfl

omit [CompleteSpace H] in
lemma form_parallelogram (A : H →L[ℂ] H) (x y : H) :
    form A (x+y) + form A (x-y) = 2 * (form A x + form A y) := by
  simp only [form,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    Complex.add_re,Complex.sub_re]
  ring

lemma form_polar {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) (x y : H) :
    form A (x+y) - form A (x-y) = 4 * (⟪A x,y⟫_ℂ).re := by
  simp only [form,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    Complex.add_re,Complex.sub_re]
  rw [symm_re ha y x]
  ring

lemma form_domination {A U : H →L[ℂ] H} (ha : IsSelfAdjoint A)
    (hb : ∀ x, |form A x| ≤ form U x) (x y : H) :
    2 * (⟪A x,y⟫_ℂ).re ≤ form U x + form U y := by
  linarith only [form_polar ha x y, form_parallelogram U x y,
    (abs_le.mp (hb (x+y))).2, (abs_le.mp (hb (x-y))).1]

lemma contraction_of_forms {A : H →L[ℂ] H} (ha : IsSelfAdjoint A)
    (hb : ∀ x, |form A x| ≤ ‖x‖^2) (x : H) : ‖A x‖ ≤ ‖x‖ := by
  have ht := form_domination (U := 1) ha (fun x => by rw [form_one]; exact hb x) x (A x)
  rw [form_one,form_one,show (⟪A x,A x⟫_ℂ).re = _ from
    inner_self_eq_norm_sq (𝕜 := ℂ) (A x)] at ht
  exact le_of_sq_le_sq (by linarith only [ht]) (norm_nonneg _)

lemma weighted_domination {A U : H →L[ℂ] H} (ha : IsSelfAdjoint A)
    (hb : ∀ x, |form A x| ≤ form U x) {β : ℝ} (hβ : 0 < β) (x y : H) :
    2 * (⟪A x,y⟫_ℂ).re ≤ β * form U y + β⁻¹ * form U x := by
  have h := form_domination ha hb x (β • y)
  rw [form_real, ← Complex.coe_smul, inner_smul_right, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  apply le_of_mul_le_mul_left _ hβ
  rw [mul_add, ← mul_assoc β β⁻¹, mul_inv_cancel₀ hβ.ne']
  linarith only [h]

omit [CompleteSpace H] in
lemma form_unit (A : H →L[ℂ] H) {α : ℂ} (hα : ‖α‖ = 1) (x : H) :
    form A (α • x) = form A x := by
  rw [form, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hα]
  simp [form]

lemma phase_domination {A U : H →L[ℂ] H} (ha : IsSelfAdjoint A)
    (hb : ∀ x, |form A x| ≤ form U x) {β : ℝ} (hβ : 0 < β)
    {α : ℂ} (hα : ‖α‖ = 1) (x y : H) :
    2 * (⟪α • A x,y⟫_ℂ).re ≤ β * form U y + β⁻¹ * form U x := by
  simpa only [map_smul, form_unit U hα] using weighted_domination ha hb hβ (α • x) y

omit [CompleteSpace H] in
lemma young_norm {β : ℝ} (hβ : 0 < β) (x y : H) :
    2 * (⟪x,y⟫_ℂ).re ≤ β * ‖y‖^2 + β⁻¹ * ‖x‖^2 := by
  have h := norm_sub_sq (𝕜 := ℂ) x (β • y)
  rw [norm_smul, Real.norm_of_nonneg hβ.le, ← Complex.coe_smul, inner_smul_right] at h
  change _ = _ - 2 * ((β:ℂ) * ⟪x,y⟫_ℂ).re + _ at h
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  apply le_of_mul_le_mul_left _ hβ
  rw [mul_add, ← mul_assoc β β⁻¹, mul_inv_cancel₀ hβ.ne']
  linarith only [h,sq_nonneg ‖x-(β:ℂ) • y‖]

end StrictPolya.Residual
end
end

/-! ## Congruence for a damped compact pencil -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A compact damping term, with a positive regularization and a square root. -/
structure Damping (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  K : H →L[ℂ] H
  η : ℝ
  compact : IsCompactOperator K
  pos : K.IsPositive
  eta_pos : 0 < η
  root : PencilRoot K η

namespace Damping
variable (U : Damping H)

def matrix (F : H →L[ℂ] H) :=
  U.root.Z * (F + U.η⁻¹ • U.K) * U.root.Z

lemma matrix_compact {F : H →L[ℂ] H} (hc : IsCompactOperator F) :
    IsCompactOperator (U.matrix F) :=
  ((hc.add (U.compact.smul U.η⁻¹)).comp_clm U.root.Z).clm_comp U.root.Z

lemma matrix_sa {F : H →L[ℂ] H} (hs : IsSelfAdjoint F) : IsSelfAdjoint (U.matrix F) := by
  have h : IsSelfAdjoint (F + U.η⁻¹ • U.K) :=
    hs.add ((IsSelfAdjoint.all _).smul U.pos.isSelfAdjoint)
  have h' := h.conj_adjoint U.root.Z
  rw [U.root.Z_self.adjoint_eq] at h'
  exact h'

lemma matrix_form (F : H →L[ℂ] H) (x : H) :
    form (U.matrix F) x =
      form F (U.root.Z x) + U.η⁻¹ * form U.K (U.root.Z x) := by
  rw [matrix,form_conj U.root.Z_self,form_add,form_smul]

lemma matrix_sub (F D : H →L[ℂ] H) (x : H) :
    form (U.matrix (F+D)-U.matrix F) x = form D (U.root.Z x) := by
  rw [form_sub, matrix_form, matrix_form, form_add]
  ring

lemma root_form (x : H) :
    U.η * ‖U.root.Z x‖^2 + form U.K (U.root.Z x) = ‖x‖^2 := by
  rw [form, ← U.root.normW, U.root.WZ]

lemma matrix_contract {F D : H →L[ℂ] H} (hs : IsSelfAdjoint F) (hd : IsSelfAdjoint D)
    (hb : ∀ x, |form D x| ≤ form U.K x) (x : H) :
    ‖(U.matrix (F+D) - U.matrix F) x‖ ≤ ‖x‖ := by
  refine contraction_of_forms ((U.matrix_sa (hs.add hd)).sub (U.matrix_sa hs)) ?_ x
  intro y
  rw [matrix_sub, ← U.root_form y]
  exact (hb _).trans (le_add_of_nonneg_left (mul_nonneg U.eta_pos.le (sq_nonneg _)))

lemma matrix_gap (F : H →L[ℂ] H) (x : H) :
    U.η⁻¹ • x - U.matrix F x = U.root.Z (U.root.Z x - F (U.root.Z x)) := by
  have h := congrArg U.root.Z (U.root.solve x)
  rw [map_add, map_smul_of_tower, U.root.ZW] at h
  have h' := congrArg (fun v : H => U.η⁻¹ • v) h
  rw [smul_add, inv_smul_smul₀ U.eta_pos.ne'] at h'
  change U.η⁻¹ • x - U.root.Z (F (U.root.Z x) + U.η⁻¹ • U.K (U.root.Z x)) = _
  rw [← h', map_sub, map_add, map_smul_of_tower]
  abel
lemma level_pos {a : ℝ} (ha : a < U.η⁻¹) : 0 < 1 - a * U.η := by
  rw [← one_div, lt_div_iff₀ U.eta_pos] at ha
  exact sub_pos.mpr ha

lemma pencil_equivalence (F : H →L[ℂ] H) (a : ℝ) (x : H) :
    (U.η⁻¹-a) * ‖x‖^2 ≤ form (U.matrix F) x ↔
      (1-a*U.η) * ‖U.root.Z x‖^2 ≤ form (F+a • U.K) (U.root.Z x) := by
  rw [matrix_form,form_add,form_smul, ← U.root_form x]
  have ht := congrArg (fun b : ℝ => b * ‖U.root.Z x‖^2) (inv_mul_cancel₀ U.eta_pos.ne')
  constructor <;> intro h <;> linarith only [h,ht]

lemma count_eq {F : H →L[ℂ] H} (hc : IsCompactOperator F) (hs : IsSelfAdjoint F)
    {a : ℝ} (ha : a < U.η⁻¹) :
    compactInclusiveCount (U.matrix F) (U.η⁻¹-a) =
      compactInclusiveCount (F+a • U.K) (1-a*U.η) := by
  exact compactInclusiveCount_congruence (U.matrix_compact hc) (U.matrix_sa hs)
    (hc.add (U.compact.smul a)) (hs.add ((IsSelfAdjoint.all _).smul U.pos.isSelfAdjoint))
    (sub_pos.mpr ha) (U.level_pos ha) U.root.Z U.root.W U.root.ZW U.root.WZ
    (U.pencil_equivalence F a)

lemma count_zero_eq {F : H →L[ℂ] H} (hc : IsCompactOperator F) (hs : IsSelfAdjoint F) :
    compactInclusiveCount (U.matrix F) U.η⁻¹ = compactInclusiveCount F 1 := by
  simpa only [sub_zero,zero_smul,add_zero,zero_mul] using
    U.count_eq hc hs (inv_pos.mpr U.eta_pos)
end Damping

end StrictPolya.Residual
end
end

/-! ## Damped resolvents on the whole ambient Hilbert space -/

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

/-- A local response uses zero-extended symbols, keeping the full identity in the inverse. -/
structure Response (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  S : H →L[ℂ] H
  K : H →L[ℂ] H
  T : H →L[ℂ] H
  r : ℝ
  hS : IsCompactOperator S
  hK : IsCompactOperator K
  sS : IsSelfAdjoint S
  sT : IsSelfAdjoint T
  pK : K.IsPositive
  hr : 0 < r

def spectralPoint (t : ℝ) : ℂ := 1 + Complex.I * t

lemma spectralPoint_im (t : ℝ) : (spectralPoint t).im = t := by
  simp [spectralPoint]

lemma spectralPoint_ne (t : ℝ) : spectralPoint t ≠ 0 := by
  intro h
  simpa [spectralPoint] using congrArg Complex.re h

lemma dissipative_shift {S K : H →L[ℂ] H} (hs : IsSelfAdjoint S) (hk : K.IsPositive) :
    Dissipative (S - Complex.I • K) := by
  intro x
  have he : (⟪x,S x⟫_ℂ).im = 0 := hs.isSymmetric.im_inner_self_apply x
  have hn : 0 ≤ (⟪x,K x⟫_ℂ).re := hk.re_inner_nonneg_right x
  rw [sub_apply, smul_apply, inner_sub_right, inner_smul_right, Complex.sub_im,
    Complex.I_mul_im, he]
  linarith

lemma dissipative_sandwich {S T : H →L[ℂ] H} (hs : Dissipative S)
    (ht : IsSelfAdjoint T) : Dissipative (T*S*T) := by
  intro x
  change (⟪x,T (S (T x))⟫_ℂ).im ≤ 0
  rw [← symm_inner ht]
  exact hs _

lemma positive_sandwich {K T : H →L[ℂ] H} (hk : K.IsPositive)
    (ht : IsSelfAdjoint T) : (T*K*T).IsPositive := by
  have h := hk.conj_adjoint T
  rw [ht.adjoint_eq] at h
  exact h

namespace Response
variable (R : Response H)

def D := R.S - Complex.I • R.K
def Z := spectralPoint R.r
def numerator := R.T * R.D * R.T
def A := 1 - R.T*R.S*R.T
def V := R.r • (1 : H →L[ℂ] H) + R.T*R.K*R.T
def inverse := resolvent R.numerator R.Z
def value := rowR R.Z R.D (R.T*R.T)

lemma D_compact : IsCompactOperator R.D := R.hS.sub (R.hK.smul Complex.I)
lemma D_dissipative : Dissipative R.D := dissipative_shift R.sS R.pK
lemma Z_pos : 0 < R.Z.im := by rw [Z, spectralPoint_im]; exact R.hr
lemma A_sa : IsSelfAdjoint R.A := (IsSelfAdjoint.one _).sub (sandwich_sa R.sT R.sS)

lemma numerator_mem : R.Z ∈ resolventSet ℂ R.numerator := by
  have h₁ : IsCompactOperator R.numerator :=
    (R.D_compact.comp_clm R.T).clm_comp R.T
  have h₂ : Dissipative R.numerator := dissipative_sandwich R.D_dissipative R.sT
  have h₃ := row_mem h₁ h₂ (spectralPoint_ne R.r)
    (upper_sq (U := (1 : H →L[ℂ] H)) (IsSelfAdjoint.one _) R.Z_pos)
  simpa only [Z,mul_one] using h₃

lemma value_eq : R.value = R.T * R.inverse * R.T :=
  rowR_sandwich R.numerator_mem (row_mem R.D_compact R.D_dissipative (spectralPoint_ne R.r)
    (upper_sq R.sT R.Z_pos))
lemma V_sa : IsSelfAdjoint R.V := by
  unfold V
  exact ((IsSelfAdjoint.all R.r).smul (IsSelfAdjoint.one _)).add
    (sandwich_sa R.sT R.pK.isSelfAdjoint)

lemma denominator : R.Z • (1 : H →L[ℂ] H) - R.numerator = R.A + Complex.I • R.V := by
  rw [Z,spectralPoint,add_smul,one_smul,mul_smul,Complex.coe_smul,
    numerator,D,mul_sub,mul_smul_comm,sub_mul,smul_mul_assoc,A,V,smul_add]
  abel

lemma inverse_left : R.inverse * (R.A + Complex.I • R.V) = 1 := by
  rw [← R.denominator]
  exact operator_resolvent_left_inverse _ R.numerator_mem

lemma inverse_right : (R.A + Complex.I • R.V) * R.inverse = 1 := by
  rw [← R.denominator]
  exact operator_resolvent_right_inverse _ R.numerator_mem

lemma adjoint_inverse_right : (R.A - Complex.I • R.V) * star R.inverse = 1 := by
  have h := congrArg star R.inverse_left
  rw [star_mul,star_add,star_smul,R.A_sa.star_eq,R.V_sa.star_eq,
    Complex.star_def,Complex.conj_I,neg_smul,← sub_eq_add_neg,star_one] at h
  exact h

lemma inverse_difference :
    star R.inverse - R.inverse =
      (2*Complex.I) • (R.inverse * R.V * star R.inverse) := by
  have h : R.A + Complex.I • R.V - (R.A - Complex.I • R.V) =
      (2*Complex.I) • R.V := by rw [mul_smul,two_smul]; abel
  calc
    _ = R.inverse * (R.A + Complex.I • R.V - (R.A - Complex.I • R.V)) * star R.inverse := by
      rw [mul_sub, R.inverse_left, sub_mul, one_mul, mul_assoc, R.adjoint_inverse_right, mul_one]
    _ = _ := by rw [h,mul_smul_comm,smul_mul_assoc]
end Response

end StrictPolya.Residual
end
end

/-! ## Factoring the local imaginary part -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Response
variable (R : Response H)

/-- The square root in the local positive part of the denominator. -/
def damp : Damping H where
  K := R.T*R.K*R.T
  η := R.r
  compact := (R.hK.comp_clm R.T).clm_comp R.T
  pos := positive_sandwich R.pK R.sT
  eta_pos := R.hr
  root := Classical.choice (PencilRoot.exists_root (positive_sandwich R.pK R.sT) R.hr)

def column := R.damp.root.Z * (R.A + Complex.I • R.V)
def factor := R.T * R.inverse * R.damp.root.W
def G := R.factor * star R.factor

lemma factor_column : R.factor * R.column = R.T := by
  have hw : R.damp.root.W * R.damp.root.Z = 1 := by
    ext x
    exact R.damp.root.WZ x
  rw [factor, column, ← mul_assoc, mul_assoc _ R.damp.root.W, hw, mul_one, mul_assoc,
    R.inverse_left, mul_one]

lemma square : R.damp.root.W * R.damp.root.W = R.V := by
  ext x
  exact R.damp.root.square x

lemma column_apply (x : H) :
    R.column x = R.damp.root.Z (R.A x) + Complex.I • R.damp.root.W x := by
  rw [column,ContinuousLinearMap.mul_def,comp_apply,add_apply,smul_apply,map_add,map_smul,← R.square,ContinuousLinearMap.mul_def,comp_apply,
    R.damp.root.ZW]

lemma column_norm (x : H) :
    ‖R.column x‖^2 = ‖R.damp.root.Z (R.A x)‖^2 + ‖R.damp.root.W x‖^2 := by
  have ho :
      (⟪R.damp.root.Z (R.A x),Complex.I • R.damp.root.W x⟫_ℂ).re = 0 := by
    rw [symm_inner R.damp.root.Z_self, map_smul, R.damp.root.ZW, inner_smul_right,
      Complex.I_mul_re,symm_inner R.A_sa,
      show (⟪x, R.A x⟫_ℂ).im = 0 from R.A_sa.isSymmetric.im_inner_self_apply x,neg_zero]
  rw [R.column_apply,norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_I, one_mul]
  change _ + 2 * (⟪_,_⟫_ℂ).re + _ = _
  rw [ho,mul_zero,add_zero]

lemma W_norm (x : H) :
    ‖R.damp.root.W x‖^2 = R.r*‖x‖^2 + form R.K (R.T x) := by
  rw [R.damp.root.normW]
  exact congrArg (R.r * ‖x‖^2 + ·) (form_conj R.sT R.K x)

lemma G_eq : R.G = R.T * R.inverse * R.V * star R.inverse * R.T := by
  rw [G, factor,star_mul,star_mul,R.sT.star_eq,R.damp.root.self.star_eq,
    ← R.square]
  simp only [mul_assoc]

lemma G_imaginary : star R.value - R.value = (2*Complex.I) • R.G := by
  rw [R.value_eq,star_mul,star_mul,R.sT.star_eq,← mul_assoc,← sub_mul,← mul_sub,
    R.inverse_difference,mul_smul_comm,smul_mul_assoc,R.G_eq]
  simp only [mul_assoc]

lemma G_eq_diff : R.G = (2*Complex.I)⁻¹ • (star R.value - R.value) := by
  rw [R.G_imaginary,inv_smul_smul₀ (by simp : (2*Complex.I) ≠ 0)]
end Response

end StrictPolya.Residual
end
end

/-! ## A local column estimate by quadratic form duality -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma positive_scale {J : H →L[ℂ] H} (hJ : J.IsPositive) {c : ℝ} (hc : 0 ≤ c) :
    (c • J).IsPositive := by
  rw [← Complex.coe_smul]
  exact hJ.smul_of_nonneg (by simpa using hc)

structure Base (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  S : H →L[ℂ] H
  B : H →L[ℂ] H
  T : H →L[ℂ] H
  hS : IsCompactOperator S
  hB : IsCompactOperator B
  sS : IsSelfAdjoint S
  sT : IsSelfAdjoint T
  pB : B.IsPositive

structure Patch (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  χ : H →L[ℂ] H
  T : H →L[ℂ] H
  J : H →L[ℂ] H
  K : H →L[ℂ] H
  β : ℝ
  τ : ℝ
  sχ : IsSelfAdjoint χ
  sT : IsSelfAdjoint T
  hJ : IsCompactOperator J
  pJ : J.IsPositive
  β_pos : 0 < β
  τ_pos : 0 < τ
  contraction : ∀ x, ‖χ x‖ ≤ ‖x‖

namespace Base
variable (U : Base H) {η : ℝ}

def F := U.T * U.S * U.T

def globalDamp (hη : 0 < η) : Damping H where
  K := U.T*U.B*U.T
  η := η
  compact := (U.hB.comp_clm U.T).clm_comp U.T
  pos := positive_sandwich U.pB U.sT
  eta_pos := hη
  root := Classical.choice (PencilRoot.exists_root (positive_sandwich U.pB U.sT) hη)

lemma F_compact : IsCompactOperator U.F := (U.hS.comp_clm U.T).clm_comp U.T
lemma F_sa : IsSelfAdjoint U.F := Average.sandwich_sa U.sT U.sS
lemma B_form (hη : 0 < η) (x : H) :
    form (U.globalDamp hη).K x = form U.B (U.T x) := form_conj U.sT U.B x

lemma W_norm (hη : 0 < η) (x : H) :
    ‖(U.globalDamp hη).root.W x‖^2 = η*‖x‖^2 + form U.B (U.T x) := by
  rw [(U.globalDamp hη).root.normW]
  exact congrArg (η * ‖x‖^2 + ·) (U.B_form hη x)
end Base

namespace Patch
variable (P : Patch H) (U : Base H) {η : ℝ}

def damping := P.β • (P.χ * U.B * P.χ) + P.J

def cost (x : H) := form (P.damping U) (P.χ x) + form P.K x

def response (hη : 0 < η) : Response H where
  S := U.S
  K := P.damping U
  T := P.T
  r := P.β * η
  hS := U.hS
  hK := (((U.hB.comp_clm P.χ).clm_comp P.χ).smul P.β).add P.hJ
  sS := U.sS
  sT := P.sT
  pK := (positive_scale (positive_sandwich U.pB P.sχ) P.β_pos.le).add P.pJ
  hr := mul_pos P.β_pos hη

lemma damping_form (x : H) :
    form (P.damping U) x = P.β * form U.B (P.χ x) + form P.J x := by
  rw [damping, form_add,form_smul, form_conj P.sχ]

/-- The exact intertwining relation and the positive two-by-two commutator estimate. -/
structure Compatible : Prop where
  intertwine : P.T * P.χ = P.χ * U.T
  block : ∀ x y,
    2 * (⟪P.χ (U.S x) - U.S (P.χ x), P.T y⟫_ℂ).re ≤ form P.J (P.T y) + form P.K x

namespace Compatible
variable {P U} (h : Compatible P U)
include h

lemma left (x : H) : P.T (P.χ x) = P.χ (U.T x) := DFunLike.congr_fun h.intertwine x

lemma right (x : H) : U.T (P.χ x) = P.χ (P.T x) := by
  have h' := congrArg star h.intertwine
  rw [star_mul, star_mul,P.sχ.star_eq,P.sT.star_eq,U.sT.star_eq] at h'
  exact DFunLike.congr_fun h'.symm x

lemma local_identity (hη : 0 < η) (x : H) :
    (P.response U hη).A (P.χ x) =
      P.χ (x-U.F x) + P.T (P.χ (U.S (U.T x))-U.S (P.χ (U.T x))) := by
  change P.χ x - P.T (U.S (P.T (P.χ x))) = P.χ (x-U.T (U.S (U.T x))) + _
  rw [h.left,map_sub,map_sub,h.left]
  abel
end Compatible
end Patch

end StrictPolya.Residual
end
end

/-! ## One column of local resolvents -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Damping
variable (U : Damping H)

lemma young {b : ℝ} (hb : 0 < b) (x y : H) :
    2 * (⟪x,y⟫_ℂ).re ≤ b*‖U.root.W y‖^2 + b⁻¹*‖U.root.Z x‖^2 := by
  simpa only [symm_inner U.root.Z_self,U.root.ZW] using
    young_norm hb (U.root.Z x) (U.root.W y)

lemma dual {x : H} {c : ℝ} (h : ∀ y, 2*(⟪x,y⟫_ℂ).re ≤ c + ‖U.root.W y‖^2) :
    ‖U.root.Z x‖^2 ≤ c := by
  specialize h (U.root.Z (U.root.Z x))
  rw [← symm_inner U.root.Z_self,U.root.WZ,
    show (⟪U.root.Z x,U.root.Z x⟫_ℂ).re = _ from
      inner_self_eq_norm_sq (𝕜 := ℂ) (U.root.Z x)] at h
  linarith only [h]
end Damping

namespace Patch.Compatible
variable {P : Patch H} {U : Base H} (h : P.Compatible U) {η : ℝ}
include h

lemma local_bound (hη : 0 < η) (v : H) :
    P.β * ‖(U.globalDamp hη).root.W (P.χ v)‖^2 + form P.J (P.T v) ≤
      ‖(P.response U hη).damp.root.W v‖^2 := by
  rw [U.W_norm,h.right, Response.W_norm]
  change _ ≤ P.β * η * ‖v‖^2 + form (P.damping U) (P.T v)
  rw [P.damping_form, mul_add,mul_assoc]
  have hv := mul_le_mul_of_nonneg_left
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (P.contraction v))
    (mul_pos P.β_pos hη).le
  linarith only [hv]

lemma dual_bound (hη : 0 < η) (x : H) :
    ‖(P.response U hη).damp.root.Z ((P.response U hη).A (P.χ x))‖^2 ≤
      P.β⁻¹ * ‖(U.globalDamp hη).root.Z (x-U.F x)‖^2 + form P.K (U.T x) := by
  apply Damping.dual
  intro y
  rw [h.local_identity hη, inner_add_left, Complex.add_re,symm_inner P.sχ,symm_inner P.sT]
  linarith only [(U.globalDamp hη).young P.β_pos (x-U.F x) (P.χ y),
    h.local_bound hη y,h.block (U.T x) y]

lemma column_bound (hη : 0 < η) (x : H) :
    ‖(P.response U hη).column (P.χ x)‖^2 ≤
      P.β⁻¹ * ‖(U.globalDamp hη).root.Z (x-U.F x)‖^2 + P.cost U (U.T x) +
        P.β * η * ‖P.χ x‖^2 := by
  rw [Response.column_norm,Response.W_norm]
  change _ + (P.β * η * ‖P.χ x‖^2 + form (P.damping U) (P.T (P.χ x))) ≤ _
  rw [h.left,cost]
  linarith only [h.dual_bound hη x]

end Patch.Compatible


variable {ι : Type} [Fintype ι]

/-- The three estimates needed on any finite family of local columns. -/
structure Budget (P : ι → Patch H) (U : Base H) (c : ℝ) : Prop where
  compatible : ∀ i, (P i).Compatible U
  reciprocal : ∑ i, (P i).τ * (P i).β⁻¹ ≤ c
  overlap : ∀ x, ∑ i, (P i).τ * (P i).β * ‖(P i).χ x‖^2 ≤ ‖x‖^2
  damping : ∀ x, ∑ i, (P i).τ * (P i).cost U x ≤ form U.B x

lemma Budget.sum_bound {P : ι → Patch H} {U : Base H} {c η : ℝ} (h : Budget P U c)
    (hη : 0 < η) (x : H) :
    ∑ i, (P i).τ * ‖((P i).response U hη).column ((P i).χ x)‖^2 ≤
      η * ‖x‖^2 + form U.B (U.T x) + c * ‖(U.globalDamp hη).root.Z (x-U.F x)‖^2 := by
  let t := ‖(U.globalDamp hη).root.Z (x-U.F x)‖^2
  have ht : 0 ≤ t := sq_nonneg _
  refine le_trans (b := ∑ i, ((P i).τ*(P i).β*‖(P i).χ x‖^2*η +
    (P i).τ*(P i).cost U (U.T x) + (P i).τ*(P i).β⁻¹*t)) ?_ ?_
  · refine Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left ((h.compatible i).column_bound hη x) (P i).τ_pos.le).trans ?_
    dsimp [t]
    exact le_of_eq (by ring)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    mul_comm η]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (h.overlap x) hη.le)
    (h.damping (U.T x))) (mul_le_mul_of_nonneg_right h.reciprocal ht)

end StrictPolya.Residual
end
end
