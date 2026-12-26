/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Moments.Fractional
import Mathlib.Tactic

/-! # Taylor estimates, inclusive min–max and trace identities -/

/-! ## Hilbert–Schmidt Lipschitz comparison of compact CFC

Two complete spectral Hilbert bases, including both kernels, give the
mixed entries of the operators. The estimate holds for extended
energies before any finiteness assumption, and needs no commutation or
common eigenbasis. It is the comparison used in the scalar and lifted
trace arguments of the manuscript.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

lemma selfAdjoint_difference_mixed_entry (A B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    {μ ν : ℂ} {u v : H} (hA : A u = μ • u) (hBe : B v = ν • v)
    (hν : star ν = ν) :
    ⟪v, (A-B) u⟫_ℂ = (μ-ν) * ⟪v,u⟫_ℂ := by
  rw [sub_apply, inner_sub_right, hA,
    ← adjoint_inner_left B, (isSelfAdjoint_iff').mp hB,
    hBe, inner_smul_right, inner_smul_left]
  change μ * ⟪v,u⟫_ℂ - star ν * ⟪v,u⟫_ℂ = _
  rw [hν, sub_mul]

lemma compact_cfc_mixed_entry (A B : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B)
    {f : ℝ → ℝ} (hf : Continuous f)
    (i : CompactEigenIndex A) (j : CompactEigenIndex B) :
    ⟪compactEigenbasis B hcB hB j,
      (cfc (p := IsSelfAdjoint) f A - cfc (p := IsSelfAdjoint) f B)
        (compactEigenbasis A hcA hA i)⟫_ℂ =
      ((f i.1.re - f j.1.re : ℝ) : ℂ) *
        ⟪compactEigenbasis B hcB hB j, compactEigenbasis A hcA hA i⟫_ℂ := by
  rw [Complex.ofReal_sub]
  exact selfAdjoint_difference_mixed_entry _ _ (cfc_predicate f B)
    (cfc_real_selfAdjoint_eigen A hA (compactEigenbasis_eigen A hcA hA i)
      ((compactEigenbasis A hcA hA).orthonormal.ne_zero i) hf)
    (cfc_real_selfAdjoint_eigen B hB (compactEigenbasis_eigen B hcB hB j)
      ((compactEigenbasis B hcB hB).orthonormal.ne_zero j) hf)
    (Complex.conj_ofReal _)

lemma compact_cfc_mixed_entry_norm_le (A B : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (i : CompactEigenIndex A) (j : CompactEigenIndex B) :
    ‖⟪compactEigenbasis B hcB hB j,
      (cfc (p := IsSelfAdjoint) f A - cfc (p := IsSelfAdjoint) f B)
        (compactEigenbasis A hcA hA i)⟫_ℂ‖ ≤
      (L : ℝ) * ‖⟪compactEigenbasis B hcB hB j,
        (A-B) (compactEigenbasis A hcA hA i)⟫_ℂ‖ := by
  rw [compact_cfc_mixed_entry A B hcA hA hcB hB hf.continuous,
    selfAdjoint_difference_mixed_entry A B hB (compactEigenbasis_eigen A hcA hA i)
      (compactEigenbasis_eigen B hcB hB j) (compactEigenbasis_conj B hcB hB j),
    norm_mul, norm_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hi : i.1 = (i.1.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj A hcA hA i)).symm
  have hj : j.1 = (j.1.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj B hcB hB j)).symm
  have hn := congrArg norm (congrArg₂ (fun x y : ℂ => x-y) hi hj)
  rw [← Complex.ofReal_sub, Complex.norm_real] at hn
  rw [Complex.norm_real, hn]
  have hh := hf.dist_le_mul i.1.re j.1.re
  simpa only [dist_eq_norm] using hh

/-- The CFC difference has at most L² times the operator
difference energy. Non-HS differences keep infinite energy rather than
being assigned a default finite norm. -/
theorem compact_cfc_hilbertSchmidtEnergy_le {ι : Type*} (A B : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (b : HilbertBasis ι ℂ H) :
    hilbertSchmidtEnergy (cfc (p := IsSelfAdjoint) f A - cfc (p := IsSelfAdjoint) f B) b ≤
      ENNReal.ofReal ((L : ℝ)^2) * hilbertSchmidtEnergy (A-B) b := by
  let a := compactEigenbasis A hcA hA
  let c := compactEigenbasis B hcB hB
  rw [hilbertSchmidtEnergy_basis_independent _ b a,
    hilbertSchmidtEnergy_basis_independent (A-B) b a,
    hilbertSchmidtEnergy_columns _ a c, hilbertSchmidtEnergy_columns _ a c,
    ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro i
  dsimp only
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (norm_nonneg _)
    (compact_cfc_mixed_entry_norm_le A B hcA hA hcB hB hf i j) 2

lemma compact_cfc_hilbertSchmidtEnergy_lt_top {ι : Type*} (A B : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (b : HilbertBasis ι ℂ H)
    (hAB : hilbertSchmidtEnergy (A-B) b < ⊤) :
    hilbertSchmidtEnergy (cfc (p := IsSelfAdjoint) f A - cfc (p := IsSelfAdjoint) f B) b < ⊤ :=
  (compact_cfc_hilbertSchmidtEnergy_le A B hcA hA hcB hB hf b).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hAB)

end HighDimPolya

end
end

/-! ## Taylor error in scalar spectral measures -/

public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory
open scoped NNReal

/-- A quadratic Taylor estimate with the Lipschitz constant of the derivative.
The nonsharp numerical constant is sufficient for the trace-error estimate. -/
lemma scalar_taylor_error {h h' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h') (x y : ℝ) :
    |h x-h y-(x-y)*h' y| ≤ (L:ℝ)*(x-y)^2 := by
  let F : ℝ → ℝ := fun t => h (y+t*(x-y))-h y-t*(x-y)*h' y
  let F' : ℝ → ℝ := fun t => (x-y)*(h' (y+t*(x-y))-h' y)
  have hf (t : ℝ) : HasDerivAt F (F' t) t := by
    have hg := (hd (y+t*(x-y))).comp t
      (((hasDerivAt_id t).mul_const (x-y)).const_add y)
    have hr := (((hasDerivAt_id t).mul_const (x-y)).mul_const (h' y))
    convert (hg.sub_const (h y)).sub hr using 1
    · rfl
    · dsimp [F']
      ring
  have hb (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖F' t‖ ≤ (L:ℝ)*(x-y)^2 := by
    have hh := hl.dist_le_mul (y+t*(x-y)) y
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul,
      abs_of_nonneg ht.1] at hh
    have hm := mul_le_mul_of_nonneg_left hh (abs_nonneg (x-y))
    have ht1 : |x-y| * ((L:ℝ)*(t*|x-y|)) ≤ (L:ℝ)*(x-y)^2 := by
      have hn := mul_le_mul_of_nonneg_left ht.2.le
        (show 0 ≤ (L:ℝ)*(x-y)^2 by positivity)
      rw [mul_one] at hn
      calc
        _ = (L:ℝ)*t*|x-y|^2 := by ring
        _ = ((L:ℝ)*(x-y)^2)*t := by rw [sq_abs]; ring
        _ ≤ _ := hn
    change |(x-y)*(h' (y+t*(x-y))-h' y)| ≤ _
    rw [abs_mul]
    exact hm.trans ht1
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hf t).hasDerivWithinAt) hb
  simpa only [F, zero_mul, add_zero, sub_self, mul_zero, one_mul, add_sub_cancel,
    sub_zero, Real.norm_eq_abs] using hh

end HighDimPolya

end
end

/-! ## Sharp scalar Taylor error for the trace comparison -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory
open scoped NNReal

lemma scalar_taylor_error_half {h h' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x, HasDerivAt h (h' x) x) (hl : LipschitzWith L h') (x y : ℝ) :
    |h x-h y-(x-y)*h' y| ≤ (L:ℝ)/2*(x-y)^2 := by
  let F : ℝ → ℝ := fun t => h (y+t*(x-y))-h y-t*(x-y)*h' y
  let F' : ℝ → ℝ := fun t => (x-y)*(h' (y+t*(x-y))-h' y)
  have hf (t : ℝ) : HasDerivAt F (F' t) t := by
    have hg := (hd (y+t*(x-y))).comp t
      (((hasDerivAt_id t).mul_const (x-y)).const_add y)
    have hr := (((hasDerivAt_id t).mul_const (x-y)).mul_const (h' y))
    convert (hg.sub_const (h y)).sub hr using 1
    · rfl
    · dsimp [F']
      ring
  have hc : Continuous F' :=
    continuous_const.mul ((hl.continuous.comp
      (continuous_const.add (continuous_id.mul continuous_const))).sub continuous_const)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => hf t) (hc.intervalIntegrable 0 1)
  have hb : ‖∫ t in (0:ℝ)..1, F' t‖ ≤
      ∫ t in (0:ℝ)..1, ((L:ℝ)*(x-y)^2)*t := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    filter_upwards with t
    intro ht
    have hht : 0 ≤ t := ht.1.le
    have hh := hl.dist_le_mul (y+t*(x-y)) y
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul,
      abs_of_nonneg hht] at hh
    have hm := mul_le_mul_of_nonneg_left hh (abs_nonneg (x-y))
    change |(x-y)*(h' (y+t*(x-y))-h' y)| ≤ _
    rw [abs_mul]
    calc
      _ ≤ |x-y| * ((L:ℝ)*(t*|x-y|)) := hm
      _ = ((L:ℝ)*(x-y)^2)*t := by
        rw [show |x-y| * ((L:ℝ)*(t*|x-y|)) = ((L:ℝ)*|x-y|^2)*t by ring,
          sq_abs]
  rw [hi, intervalIntegral.integral_const_mul, integral_id] at hb
  simp only [F, zero_mul, add_zero, sub_self, one_mul,
    add_sub_cancel, sub_zero, Real.norm_eq_abs, one_pow,
    sub_zero] at hb
  nlinarith only [hb]

end HighDimPolya

end
end

/-! ## Compact CFC Taylor diagonals and their convergent sum

The two spectral bases include both kernels and all multiplicities.
The remainder is the CFC operator difference with its linear
term, not a stipulated scalar error. No common eigenbasis is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace NNReal ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

/-- Operator remainder; its linear term has the manuscript’s order. -/
def compactCfcTaylorRemainder (A B : H →L[ℂ] H) (f f' : ℝ → ℝ) : H →L[ℂ] H :=
  cfc (p := IsSelfAdjoint) f A - cfc (p := IsSelfAdjoint) f B -
    (cfc (p := IsSelfAdjoint) f' B).comp (A-B)

lemma selfAdjoint_eigen_left_entry (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {μ : ℂ} {u : H} (he : T u = μ • u) (hμ : star μ = μ) (v : H) :
    ⟪u, T v⟫_ℂ = μ * ⟪u,v⟫_ℂ := by
  rw [← adjoint_inner_left T, (isSelfAdjoint_iff').mp hT, he, inner_smul_left]
  change star μ * ⟪u,v⟫_ℂ = _
  rw [hμ]

lemma compact_cfc_taylor_diagonal_scalar_linear (A B : H →L[ℂ] H)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B)
    {f f' : ℝ → ℝ} (hf' : Continuous f') (j : CompactEigenIndex B) :
    ⟪compactEigenbasis B hcB hB j,
      compactCfcTaylorRemainder A B f f' (compactEigenbasis B hcB hB j)⟫_ℂ =
    ⟪compactEigenbasis B hcB hB j,
      (cfc (p := IsSelfAdjoint) f A - cfc (p := IsSelfAdjoint) f B -
        (f' j.1.re : ℂ) • (A-B)) (compactEigenbasis B hcB hB j)⟫_ℂ := by
  simp only [compactCfcTaylorRemainder, sub_apply, inner_sub_right, comp_apply,
    smul_apply, inner_smul_right]
  rw [selfAdjoint_eigen_left_entry _ (cfc_predicate f' B)
    (cfc_real_selfAdjoint_eigen B hB (compactEigenbasis_eigen B hcB hB j)
      ((compactEigenbasis B hcB hB).orthonormal.ne_zero j) hf')
    (Complex.conj_ofReal _)]
  rw [inner_sub_right]

lemma compact_cfc_taylor_scalar_mixed_entry (A B : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B)
    {f f' : ℝ → ℝ} (hf : Continuous f)
    (i : CompactEigenIndex A) (j : CompactEigenIndex B) :
    ⟪compactEigenbasis A hcA hA i,
      (cfc (p := IsSelfAdjoint) f A - cfc (p := IsSelfAdjoint) f B -
        (f' j.1.re : ℂ) • (A-B)) (compactEigenbasis B hcB hB j)⟫_ℂ =
    ((f i.1.re - f j.1.re - (i.1.re-j.1.re)*f' j.1.re : ℝ) : ℂ) *
      ⟪compactEigenbasis A hcA hA i, compactEigenbasis B hcB hB j⟫_ℂ := by
  have hi : i.1 = (i.1.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj A hcA hA i)).symm
  have hj : j.1 = (j.1.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj B hcB hB j)).symm
  simp only [sub_apply, inner_sub_right, smul_apply, inner_smul_right]
  rw [selfAdjoint_eigen_left_entry _ (cfc_predicate f A)
    (cfc_real_selfAdjoint_eigen A hA (compactEigenbasis_eigen A hcA hA i)
      ((compactEigenbasis A hcA hA).orthonormal.ne_zero i) hf)
    (Complex.conj_ofReal _),
    cfc_real_selfAdjoint_eigen B hB (compactEigenbasis_eigen B hcB hB j)
      ((compactEigenbasis B hcB hB).orthonormal.ne_zero j) hf,
    inner_smul_right,
    selfAdjoint_eigen_left_entry A hA (compactEigenbasis_eigen A hcA hA i)
      (compactEigenbasis_conj A hcA hA i),
    compactEigenbasis_eigen B hcB hB j, inner_smul_right, hi, hj]
  simp only [Complex.ofReal_re]
  push_cast
  ring

/-- Parseval expansion of the remainder diagonal, with real weights. -/
lemma compact_cfc_taylor_diagonal_hasSum (A B : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B)
    {f f' : ℝ → ℝ} (hf : Continuous f) (hf' : Continuous f')
    (j : CompactEigenIndex B) :
    HasSum (fun i : CompactEigenIndex A =>
      (f i.1.re-f j.1.re-(i.1.re-j.1.re)*f' j.1.re) *
        ‖⟪compactEigenbasis A hcA hA i, compactEigenbasis B hcB hB j⟫_ℂ‖^2)
      (Complex.re ⟪compactEigenbasis B hcB hB j,
        compactCfcTaylorRemainder A B f f' (compactEigenbasis B hcB hB j)⟫_ℂ) := by
  let a := compactEigenbasis A hcA hA
  let v := compactEigenbasis B hcB hB j
  let T := cfc (p := IsSelfAdjoint) f A - cfc (p := IsSelfAdjoint) f B -
    (f' j.1.re : ℂ) • (A-B)
  rw [compact_cfc_taylor_diagonal_scalar_linear A B hcB hB hf']
  have hs := (a.hasSum_inner_mul_inner v (T v)).mapL Complex.reCLM
  have hentry (i : CompactEigenIndex A) :
      Complex.reCLM (⟪v,a i⟫_ℂ * ⟪a i,T v⟫_ℂ) =
      (f i.1.re-f j.1.re-(i.1.re-j.1.re)*f' j.1.re) * ‖⟪a i,v⟫_ℂ‖^2 := by
    dsimp only [a, v, T, Complex.reCLM_apply]
    rw [compact_cfc_taylor_scalar_mixed_entry A B hcA hA hcB hB (f' := f') hf]
    have he : ⟪compactEigenbasis B hcB hB j, compactEigenbasis A hcA hA i⟫_ℂ =
        conj ⟪compactEigenbasis A hcA hA i, compactEigenbasis B hcB hB j⟫_ℂ :=
      (inner_conj_symm _ _).symm
    rw [he, show ∀ (z : ℂ) (s : ℝ), conj z*((s:ℂ)*z) =
      (s:ℂ)*(conj z*z) from fun _ _ => by ring, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  simpa only [hentry, a, v, T, Complex.reCLM_apply] using hs

lemma compact_difference_column_hasSum (A B : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B) (j : CompactEigenIndex B) :
    HasSum (fun i : CompactEigenIndex A =>
      (i.1.re-j.1.re)^2 *
        ‖⟪compactEigenbasis A hcA hA i, compactEigenbasis B hcB hB j⟫_ℂ‖^2)
      (‖(A-B) (compactEigenbasis B hcB hB j)‖^2) := by
  have he (i : CompactEigenIndex A) :
      ‖⟪compactEigenbasis A hcA hA i, (A-B) (compactEigenbasis B hcB hB j)⟫_ℂ‖^2 =
      (i.1.re-j.1.re)^2 *
        ‖⟪compactEigenbasis A hcA hA i, compactEigenbasis B hcB hB j⟫_ℂ‖^2 := by
    rw [sub_apply, inner_sub_right,
      selfAdjoint_eigen_left_entry A hA (compactEigenbasis_eigen A hcA hA i)
        (compactEigenbasis_conj A hcA hA i),
      compactEigenbasis_eigen B hcB hB j, inner_smul_right, ← sub_mul]
    have hi : i.1 = (i.1.re : ℂ) :=
      (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj A hcA hA i)).symm
    have hj : j.1 = (j.1.re : ℂ) :=
      (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj B hcB hB j)).symm
    rw [hi, hj, ← Complex.ofReal_sub, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Complex.ofReal_re, Complex.ofReal_re]
  simpa only [he] using
    hasSum_norm_sq_inner (compactEigenbasis A hcA hA) ((A-B) (compactEigenbasis B hcB hB j))

set_option maxHeartbeats 800000 in
/-- The CFC remainder diagonal has the exact one-half Taylor bound. -/
theorem compact_cfc_taylor_diagonal_bound (A B : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B)
    {f f' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hl : LipschitzWith L f')
    (j : CompactEigenIndex B) :
    |Complex.re ⟪compactEigenbasis B hcB hB j,
      compactCfcTaylorRemainder A B f f' (compactEigenbasis B hcB hB j)⟫_ℂ| ≤
      (L:ℝ)/2 * ‖(A-B) (compactEigenbasis B hcB hB j)‖^2 := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hs := compact_cfc_taylor_diagonal_hasSum A B hcA hA hcB hB hf hl.continuous j
  have hv := compact_difference_column_hasSum A B hcA hA hcB hB j
  have hb (i : CompactEigenIndex A) :
      |(f i.1.re-f j.1.re-(i.1.re-j.1.re)*f' j.1.re) *
        ‖⟪compactEigenbasis A hcA hA i, compactEigenbasis B hcB hB j⟫_ℂ‖^2| ≤
      (L:ℝ)/2 * ((i.1.re-j.1.re)^2 *
        ‖⟪compactEigenbasis A hcA hA i, compactEigenbasis B hcB hB j⟫_ℂ‖^2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg
      (‖⟪compactEigenbasis A hcA hA i, compactEigenbasis B hcB hB j⟫_ℂ‖)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (scalar_taylor_error_half hd hl _ _) (sq_nonneg _)
  have ha := (hv.summable.mul_left ((L:ℝ)/2)).of_nonneg_of_le
    (fun _ => abs_nonneg _) hb
  have hn := norm_tsum_le_tsum_norm (f := fun i : CompactEigenIndex A =>
    (f i.1.re-f j.1.re-(i.1.re-j.1.re)*f' j.1.re) *
      ‖⟪compactEigenbasis A hcA hA i, compactEigenbasis B hcB hB j⟫_ℂ‖^2)
    (by simpa only [Real.norm_eq_abs] using ha)
  simp only [Real.norm_eq_abs] at hn
  rw [← hs.tsum_eq, ← (hv.mul_left ((L:ℝ)/2)).tsum_eq]
  exact hn.trans
    (Summable.tsum_le_tsum hb ha (hv.summable.mul_left ((L:ℝ)/2)))

lemma compact_cfc_taylor_diagonal_abs_summable (A B : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B)
    {f f' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hl : LipschitzWith L f')
    (hAB : hilbertSchmidtEnergy (A-B) (compactEigenbasis B hcB hB) < ⊤) :
    Summable (fun j : CompactEigenIndex B =>
      |Complex.re ⟪compactEigenbasis B hcB hB j,
        compactCfcTaylorRemainder A B f f' (compactEigenbasis B hcB hB j)⟫_ℂ|) :=
  ((hs_summable_columns (A-B) (compactEigenbasis B hcB hB) hAB).mul_left ((L:ℝ)/2)
    ).of_nonneg_of_le (fun _ => abs_nonneg _)
      (compact_cfc_taylor_diagonal_bound A B hcA hA hcB hB hd hl)

set_option maxHeartbeats 800000 in
/-- This is an absolutely convergent diagonal series of the literal
operator remainder. It does not assert a trace-class norm bound. -/
theorem compact_cfc_taylor_diagonal_sum_bound {ι : Type*} (A B : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B)
    {f f' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hl : LipschitzWith L f')
    (b : HilbertBasis ι ℂ H) (hAB : hilbertSchmidtEnergy (A-B) b < ⊤) :
    |∑' j : CompactEigenIndex B, Complex.re ⟪compactEigenbasis B hcB hB j,
      compactCfcTaylorRemainder A B f f' (compactEigenbasis B hcB hB j)⟫_ℂ| ≤
      (L:ℝ)/2 * (hilbertSchmidtEnergy (A-B) b).toReal := by
  have he := hilbertSchmidtEnergy_basis_independent (A-B) b (compactEigenbasis B hcB hB)
  have hAB' : hilbertSchmidtEnergy (A-B) (compactEigenbasis B hcB hB) < ⊤ := by
    rwa [← he]
  have ha := compact_cfc_taylor_diagonal_abs_summable A B hcA hA hcB hB hd hl hAB'
  have hs := hs_summable_columns (A-B) (compactEigenbasis B hcB hB) hAB'
  have hn := norm_tsum_le_tsum_norm (f := fun j : CompactEigenIndex B =>
    Complex.re ⟪compactEigenbasis B hcB hB j,
      compactCfcTaylorRemainder A B f f' (compactEigenbasis B hcB hB j)⟫_ℂ)
    (by simpa only [Real.norm_eq_abs] using ha)
  simp only [Real.norm_eq_abs] at hn
  have hsum : (hilbertSchmidtEnergy (A-B) b).toReal =
      ∑' j : CompactEigenIndex B, ‖(A-B) (compactEigenbasis B hcB hB j)‖^2 := by
    rw [he, hilbertSchmidtEnergy, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs,
      ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))]
  rw [hsum, ← tsum_mul_left]
  exact hn.trans
    (Summable.tsum_le_tsum (compact_cfc_taylor_diagonal_bound A B hcA hA hcB hB hd hl)
      ha (hs.mul_left ((L:ℝ)/2)))

end HighDimPolya

end
end

/-! ## Spectral traces as convergent diagonals

Absolute summability of the eigenvalues of the test function
proves basis independence by a double Parseval sum.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace NNReal ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

lemma compact_cfc_diagonal_hasSum (A : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Continuous f) (v : H) :
    HasSum (fun i : CompactEigenIndex A =>
      f i.1.re * ‖⟪compactEigenbasis A hcA hA i,v⟫_ℂ‖^2)
      (Complex.re ⟪v,cfc (p := IsSelfAdjoint) f A v⟫_ℂ) := by
  let a := compactEigenbasis A hcA hA
  have hs := (a.hasSum_inner_mul_inner v (cfc (p := IsSelfAdjoint) f A v)).mapL Complex.reCLM
  have he (i : CompactEigenIndex A) :
      Complex.reCLM (⟪v,a i⟫_ℂ * ⟪a i,cfc (p := IsSelfAdjoint) f A v⟫_ℂ) =
      f i.1.re * ‖⟪a i,v⟫_ℂ‖^2 := by
    rw [selfAdjoint_eigen_left_entry _ (cfc_predicate f A)
      (cfc_real_selfAdjoint_eigen A hA (compactEigenbasis_eigen A hcA hA i)
        (a.orthonormal.ne_zero i) hf) (Complex.conj_ofReal _)]
    have hconj : ⟪v,a i⟫_ℂ = conj ⟪a i,v⟫_ℂ := (inner_conj_symm _ _).symm
    rw [hconj,
      show ∀ (z : ℂ) (s : ℝ), conj z*((s:ℂ)*z) = (s:ℂ)*(conj z*z)
        from fun _ _ => by ring,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rfl
  simpa only [he, a, Complex.reCLM_apply] using hs

set_option maxHeartbeats 800000 in
lemma compact_cfc_trace_matrix_summable {ι : Type*} (A : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hs : Summable (fun i : CompactEigenIndex A => f i.1.re))
    (b : HilbertBasis ι ℂ H) :
    Summable (fun z : CompactEigenIndex A × ι =>
      f z.1.1.re * ‖⟪compactEigenbasis A hcA hA z.1,b z.2⟫_ℂ‖^2) := by
  have hn (i : CompactEigenIndex A) :
      HasSum (fun j : ι => ‖⟪compactEigenbasis A hcA hA i,b j⟫_ℂ‖^2) 1 := by
    have hsym (j : ι) : ‖⟪b j,compactEigenbasis A hcA hA i⟫_ℂ‖ =
        ‖⟪compactEigenbasis A hcA hA i,b j⟫_ℂ‖ := norm_inner_symm _ _
    simpa only [hsym,
      (compactEigenbasis A hcA hA).orthonormal.norm_eq_one, one_pow] using
      hasSum_norm_sq_inner b (compactEigenbasis A hcA hA i)
  have ha : Summable (fun z : CompactEigenIndex A × ι =>
      |f z.1.1.re| * ‖⟪compactEigenbasis A hcA hA z.1,b z.2⟫_ℂ‖^2) := by
    apply (summable_prod_of_nonneg (f := fun z : CompactEigenIndex A × ι =>
      |f z.1.1.re| * ‖⟪compactEigenbasis A hcA hA z.1,b z.2⟫_ℂ‖^2)
      (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))).2
    refine ⟨fun i => ?_, ?_⟩
    · simpa only using (hn i).summable.mul_left |f i.1.re|
    · have hrow (i : CompactEigenIndex A) :
        (∑' j, |f i.1.re| * ‖⟪compactEigenbasis A hcA hA i,b j⟫_ℂ‖^2) = |f i.1.re| := by
        rw [tsum_mul_left, (hn i).tsum_eq, mul_one]
      simpa only [hrow] using hs.abs
  apply ha.of_norm_bounded
  intro z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg
    (‖⟪compactEigenbasis A hcA hA z.1,b z.2⟫_ℂ‖))]

/-- This identifies the diagonal trace with the full spectral sum. -/
theorem compact_cfc_spectral_trace_in_basis {ι : Type*} (A : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hs : Summable (fun i : CompactEigenIndex A => f i.1.re))
    (b : HilbertBasis ι ℂ H) :
    Summable (fun j => Complex.re ⟪b j,cfc (p := IsSelfAdjoint) f A (b j)⟫_ℂ) ∧
      (∑' j, Complex.re ⟪b j,cfc (p := IsSelfAdjoint) f A (b j)⟫_ℂ) =
        ∑' i : CompactEigenIndex A, f i.1.re := by
  have he (j : ι) := (compact_cfc_diagonal_hasSum A hcA hA hf (b j)).tsum_eq
  have hm := compact_cfc_trace_matrix_summable A hcA hA hs b
  have hm' : Summable (fun z : ι × CompactEigenIndex A =>
      f z.2.1.re * ‖⟪compactEigenbasis A hcA hA z.2,b z.1⟫_ℂ‖^2) := by
    simpa only [Prod.swap] using hm.prod_symm
  constructor
  · exact hm'.prod.congr he
  · simp_rw [← he]
    rw [hm.tsum_comm]
    apply tsum_congr
    intro i
    rw [tsum_mul_left]
    have hn := (hasSum_norm_sq_inner b (compactEigenbasis A hcA hA i)).tsum_eq
    have hsym (j : ι) : ‖⟪b j,compactEigenbasis A hcA hA i⟫_ℂ‖ =
        ‖⟪compactEigenbasis A hcA hA i,b j⟫_ℂ‖ := norm_inner_symm _ _
    simp only [hsym, (compactEigenbasis A hcA hA).orthonormal.norm_eq_one,
      one_pow] at hn
    rw [hn, mul_one]

set_option maxHeartbeats 800000 in
/-- Spectral trace Taylor comparison of two compact operators.
The summability hypotheses concern the test's eigenvalue sums, not an
assumed estimate. They are discharged for the Fourier factors. -/
theorem compact_cfc_spectral_trace_taylor (A B : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B)
    {f f' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hl : LipschitzWith L f')
    (hsA : Summable (fun i : CompactEigenIndex A => f i.1.re))
    (hsB : Summable (fun j : CompactEigenIndex B => f j.1.re))
    (hAB : hilbertSchmidtEnergy (A-B) (compactEigenbasis B hcB hB) < ⊤) :
    Summable (fun j : CompactEigenIndex B => Complex.re ⟪compactEigenbasis B hcB hB j,
      (cfc (p := IsSelfAdjoint) f' B).comp (A-B) (compactEigenbasis B hcB hB j)⟫_ℂ) ∧
    |(∑' i : CompactEigenIndex A, f i.1.re) - (∑' j : CompactEigenIndex B, f j.1.re) -
      (∑' j : CompactEigenIndex B, Complex.re ⟪compactEigenbasis B hcB hB j,
        (cfc (p := IsSelfAdjoint) f' B).comp (A-B) (compactEigenbasis B hcB hB j)⟫_ℂ)| ≤
      (L:ℝ)/2 * (hilbertSchmidtEnergy (A-B) (compactEigenbasis B hcB hB)).toReal := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  let b := compactEigenbasis B hcB hB
  have ha := compact_cfc_spectral_trace_in_basis A hcA hA hf hsA b
  have hb := compact_cfc_spectral_trace_in_basis B hcB hB hf hsB b
  have hr : Summable (fun j : CompactEigenIndex B =>
      Complex.re ⟪b j,compactCfcTaylorRemainder A B f f' (b j)⟫_ℂ) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using
      compact_cfc_taylor_diagonal_abs_summable A B hcA hA hcB hB hd hl hAB
  have he (j : CompactEigenIndex B) :
      Complex.re ⟪b j,(cfc (p := IsSelfAdjoint) f' B).comp (A-B) (b j)⟫_ℂ =
      Complex.re ⟪b j,cfc (p := IsSelfAdjoint) f A (b j)⟫_ℂ -
        Complex.re ⟪b j,cfc (p := IsSelfAdjoint) f B (b j)⟫_ℂ -
        Complex.re ⟪b j,compactCfcTaylorRemainder A B f f' (b j)⟫_ℂ := by
    simp only [compactCfcTaylorRemainder, sub_apply, inner_sub_right, Complex.sub_re]
    ring
  have hs := ((ha.1.sub hb.1).sub hr).congr (fun j => (he j).symm)
  refine ⟨hs, ?_⟩
  have ht : (∑' j : CompactEigenIndex B,
      Complex.re ⟪b j,(cfc (p := IsSelfAdjoint) f' B).comp (A-B) (b j)⟫_ℂ) =
      (∑' i : CompactEigenIndex A, f i.1.re) - (∑' j : CompactEigenIndex B, f j.1.re) -
        (∑' j : CompactEigenIndex B, Complex.re ⟪b j,compactCfcTaylorRemainder A B f f' (b j)⟫_ℂ) := by
    simp_rw [he]
    rw [(ha.1.sub hb.1).tsum_sub hr, ha.1.tsum_sub hb.1, ha.2, hb.2]
  change |(∑' i : CompactEigenIndex A, f i.1.re) - (∑' j : CompactEigenIndex B, f j.1.re) -
    (∑' j : CompactEigenIndex B,
      Complex.re ⟪b j,(cfc (p := IsSelfAdjoint) f' B).comp (A-B) (b j)⟫_ℂ)| ≤ _
  rw [ht, show ∀ x y z : ℝ, x-y-(x-y-z) = z from fun _ _ _ => by ring]
  exact compact_cfc_taylor_diagonal_sum_bound A B hcA hA hcB hB hd hl b hAB

end HighDimPolya

end
end

/-! ## Inclusive min–max for the compact spectral basis

Every eigenspace, including the kernel, is retained. The threshold set is
closed at its lower endpoint. The dimension bound is proved from Parseval;
there is no counting or min–max hypothesis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Module.End Set Metric
open scoped InnerProductSpace

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
lemma finite_complex_orthonormal_of_mem_compact {K : Set H} (hK : IsCompact K)
    {e : ι → H} (he : Orthonormal ℂ e) (hmem : ∀ i, e i ∈ K) : Finite ι := by
  classical
  obtain ⟨S, _, hfin, hcov⟩ := hK.finite_cover_balls (by norm_num : (0 : ℝ) < 1 / 2)
  let : Fintype S := hfin.fintype
  have hex (i : ι) : ∃ y : S, dist (e i) (y : H) < 1 / 2 := by
    obtain ⟨y, hy, hz⟩ := Set.mem_iUnion₂.mp (hcov (hmem i))
    exact ⟨⟨y, hy⟩, Metric.mem_ball.mp hz⟩
  choose g hg using hex
  refine Finite.of_injective g (fun i j h => ?_)
  by_contra hij
  have ht := dist_triangle (e i) (g i : H) (e j)
  have hright : dist (g i : H) (e j) < 1 / 2 := by
    rw [h, dist_comm]
    exact hg j
  have hlt : dist (e i) (e j) < 1 := by linarith [hg i]
  have hs : dist (e i) (e j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), he.norm_eq_one i,
      he.norm_eq_one j, he.inner_eq_zero hij]
    norm_num
  have hnonneg : 0 ≤ dist (e i) (e j) := dist_nonneg
  nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hlt.le)]

lemma compactEigenbasis_threshold_finite (T : H →L[ℂ] H) (hc : IsCompactOperator T)
    (hT : IsSelfAdjoint T) {s : ℝ} (hs : 0 < s) :
    {i : CompactEigenIndex T | s ≤ i.1.re}.Finite := by
  obtain ⟨K, hK, hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := T.toLinearMap) hc (1 / s)
  apply Set.finite_coe_iff.mp
  refine finite_complex_orthonormal_of_mem_compact hK
    ((compactEigenbasis T hc hT).orthonormal.comp Subtype.val Subtype.val_injective) ?_
  intro i
  have hr : 0 < i.val.1.re := hs.trans_le i.property
  have he : (i.val.1.re : ℂ) = i.val.1 :=
    Complex.conj_eq_iff_re.mp (compactEigenbasis_conj T hc hT i.val)
  apply hsub
  refine ⟨(i.val.1.re : ℂ)⁻¹ • compactEigenbasis T hc hT i.val, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr.le, (compactEigenbasis T hc hT).orthonormal.norm_eq_one,
      mul_one, one_div]
    exact inv_le_inv₀ hr hs |>.mpr i.property
  · change T ((i.val.1.re : ℂ)⁻¹ • compactEigenbasis T hc hT i.val) = _
    have hei : T (compactEigenbasis T hc hT i.val) =
        (i.val.1.re : ℂ) • compactEigenbasis T hc hT i.val := by
      rw [he]
      exact compactEigenbasis_eigen T hc hT i.val
    have hne : (i.val.1.re : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [map_smul, hei, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rfl

/-- Compact spectral multiplicity count, inclusive at `s`.
Its finiteness at positive `s` is proved separately. -/
def compactInclusiveCount (T : H →L[ℂ] H) (s : ℝ) : ℕ :=
  Nat.card {i : CompactEigenIndex T | s ≤ i.1.re}

lemma compactEigenbasis_quadratic_hasSum (T : H →L[ℂ] H) (hc : IsCompactOperator T)
    (hT : IsSelfAdjoint T) (w : H) :
    HasSum (fun i : CompactEigenIndex T =>
      i.1.re * ‖⟪compactEigenbasis T hc hT i, w⟫_ℂ‖ ^ 2) (⟪T w, w⟫_ℂ).re := by
  let b := compactEigenbasis T hc hT
  have hh := Complex.hasSum_re (b.hasSum_inner_mul_inner (T w) w)
  convert hh using 1
  funext i
  have hinner : ⟪T w, b i⟫_ℂ = i.1 * (starRingEnd ℂ) ⟪b i, w⟫_ℂ := by
    calc
      _ = ⟪w, T (b i)⟫_ℂ :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT).apply_clm w (b i)
      _ = i.1 * ⟪w, b i⟫_ℂ := by
        rw [compactEigenbasis_eigen, inner_smul_right]
      _ = _ := congrArg (fun z : ℂ => i.1 * z) (inner_conj_symm w (b i)).symm
  rw [hinner]
  change i.1.re * ‖⟪b i, w⟫_ℂ‖ ^ 2 =
    ((i.1 * (starRingEnd ℂ) ⟪b i, w⟫_ℂ) * ⟪b i, w⟫_ℂ).re
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- A nonzero vector with no coefficients at or above the threshold has a
strictly smaller Rayleigh value. No gap below the threshold is required. -/
lemma compactEigenbasis_quadratic_lt_of_high_coeff_zero (T : H →L[ℂ] H)
    (hc : IsCompactOperator T) (hT : IsSelfAdjoint T) (s : ℝ) (w : H) (hw : w ≠ 0)
    (hz : ∀ i : CompactEigenIndex T, s ≤ i.1.re →
      ⟪compactEigenbasis T hc hT i, w⟫_ℂ = 0) :
    (⟪T w, w⟫_ℂ).re < s * ‖w‖ ^ 2 := by
  let b := compactEigenbasis T hc hT
  have hsum := ((hasSum_norm_sq_inner b w).mul_left s).sub
    (compactEigenbasis_quadratic_hasSum T hc hT w)
  have hsum' : HasSum (fun i : CompactEigenIndex T =>
      (s - i.1.re) * ‖⟪b i, w⟫_ℂ‖ ^ 2)
      (s * ‖w‖ ^ 2 - (⟪T w, w⟫_ℂ).re) := by
    simpa only [sub_mul] using hsum
  have hn (i : CompactEigenIndex T) : 0 ≤ (s - i.1.re) * ‖⟪b i, w⟫_ℂ‖ ^ 2 := by
    by_cases hi : s ≤ i.1.re
    · rw [hz i hi, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    · exact mul_nonneg (sub_nonneg.mpr (not_le.mp hi).le) (sq_nonneg _)
  have hex : ∃ i : CompactEigenIndex T, ⟪b i, w⟫_ℂ ≠ 0 := by
    by_contra h
    push Not at h
    apply hw
    apply b.repr.injective
    ext i
    simp only [b.repr_apply_apply, map_zero, FunLike.coe_zero, Pi.zero_apply, h i]
  obtain ⟨i, hi⟩ := hex
  have hl : i.1.re < s := lt_of_not_ge (fun h => hi (hz i h))
  have hp : 0 < (s - i.1.re) * ‖⟪b i, w⟫_ℂ‖ ^ 2 :=
    mul_pos (sub_pos.mpr hl) (pow_pos (norm_pos_iff.mpr hi) _)
  have hpos := hsum'.summable.tsum_pos hn i hp
  rw [hsum'.tsum_eq] at hpos
  exact sub_pos.mp hpos

/-- Inclusive min–max for an actual finite-dimensional trial space. -/
theorem finrank_le_compactInclusiveCount (T : H →L[ℂ] H) (hc : IsCompactOperator T)
    (hT : IsSelfAdjoint T) {s : ℝ} (hs : 0 < s)
    (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (htrial : ∀ w ∈ V, s * ‖w‖ ^ 2 ≤ (⟪T w, w⟫_ℂ).re) :
    Module.finrank ℂ V ≤ compactInclusiveCount T s := by
  classical
  let S := {i : CompactEigenIndex T | s ≤ i.1.re}
  let : Fintype S := (compactEigenbasis_threshold_finite T hc hT hs).fintype
  let F : V →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun w i => ⟪compactEigenbasis T hc hT i.val, (w : H)⟫_ℂ
      map_add' := by intro x y; ext i; exact inner_add_right _ _ _
      map_smul' := by intro a w; ext i; exact inner_smul_right _ _ _ }
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro w hw
    change w = 0
    change F w = 0 at hw
    have hz (i : CompactEigenIndex T) (hi : s ≤ i.1.re) :
        ⟪compactEigenbasis T hc hT i, (w : H)⟫_ℂ = 0 :=
      congrFun hw ⟨i, hi⟩
    have hzero : (w : H) = 0 := by
      by_contra hn
      exact (not_lt_of_ge (htrial w w.property))
        (compactEigenbasis_quadratic_lt_of_high_coeff_zero T hc hT s w hn hz)
    exact Subtype.val_injective hzero
  have hd := F.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_fintype_fun_eq_card, compactInclusiveCount,
    Nat.card_eq_fintype_card] using hd

end HighDimPolya

end
end

/-! ## Compact spectral traces for tests vanishing near zero

The finite spectral support is proved for the complete eigenbasis,
including the kernel and negative eigenvalues. No trace hypothesis is
used. These facts are used by affine spectral trace differentiation.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Set Metric
open scoped InnerProductSpace ENNReal Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

lemma compactEigenbasis_abs_threshold_finite (A : H →L[ℂ] H)
    (hc : IsCompactOperator A) (hA : IsSelfAdjoint A)
    {s : ℝ} (hs : 0 < s) :
    {i : CompactEigenIndex A | s ≤ |i.1.re|}.Finite := by
  obtain ⟨K,hK,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := A.toLinearMap) hc (1/s)
  apply Set.finite_coe_iff.mp
  refine finite_complex_orthonormal_of_mem_compact hK
    ((compactEigenbasis A hc hA).orthonormal.comp Subtype.val Subtype.val_injective) ?_
  intro i
  have hr : 0 < |i.val.1.re| := hs.trans_le i.property
  have he : (i.val.1.re : ℂ)=i.val.1 :=
    Complex.conj_eq_iff_re.mp (compactEigenbasis_conj A hc hA i.val)
  apply hsub
  refine ⟨(i.val.1.re : ℂ)⁻¹ • compactEigenbasis A hc hA i.val,?_,?_⟩
  · rw [mem_closedBall,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,(compactEigenbasis A hc hA).orthonormal.norm_eq_one,mul_one,one_div]
    exact inv_le_inv₀ hr hs |>.mpr i.property
  · change A ((i.val.1.re : ℂ)⁻¹ • compactEigenbasis A hc hA i.val)=_
    have hei : A (compactEigenbasis A hc hA i.val)=
        (i.val.1.re : ℂ) • compactEigenbasis A hc hA i.val := by
      rw [he]
      exact compactEigenbasis_eigen A hc hA i.val
    have hne : (i.val.1.re : ℂ)≠0 := by
      exact_mod_cast (abs_pos.mp hr)
    rw [map_smul,hei,smul_smul,inv_mul_cancel₀ hne,one_smul]
    rfl

lemma compact_cutoff_spectral_summable (A : H →L[ℂ] H)
    (hc : IsCompactOperator A) (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hzero : ∀ x,|x| < s → f x=0) :
    Summable (fun i : CompactEigenIndex A => f i.1.re) := by
  classical
  let S := {i : CompactEigenIndex A | s ≤ |i.1.re|}
  have hS : S.Finite := compactEigenbasis_abs_threshold_finite A hc hA hs
  apply summable_of_ne_finset_zero (s := hS.toFinset)
  intro i hi
  apply hzero
  exact lt_of_not_ge (fun h => hi (hS.mem_toFinset.mpr h))

lemma compact_cutoff_cfc_energy_lt_top {ι : Type*} (A : H →L[ℂ] H)
    (hc : IsCompactOperator A) (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Continuous f) {s : ℝ} (hs : 0 < s)
    (hzero : ∀ x,|x| < s → f x=0) (b : HilbertBasis ι ℂ H) :
    hilbertSchmidtEnergy (cfc (p := IsSelfAdjoint) f A) b < ⊤ := by
  let a := compactEigenbasis A hc hA
  have hsq : Summable (fun i : CompactEigenIndex A => (f i.1.re)^2) :=
    compact_cutoff_spectral_summable A hc hA (f := fun x => (f x)^2)
      hs (fun x hx => by rw [hzero x hx]; norm_num)
  rw [hilbertSchmidtEnergy_basis_independent _ b a]
  have he (i : CompactEigenIndex A) :
      ‖cfc (p := IsSelfAdjoint) f A (a i)‖^2=(f i.1.re)^2 := by
    rw [cfc_real_selfAdjoint_eigen A hA (compactEigenbasis_eigen A hc hA i)
      (a.orthonormal.ne_zero i) hf,norm_smul,Complex.norm_real,
      a.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs,sq_abs]
  simp only [hilbertSchmidtEnergy,he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsq]
  exact ENNReal.ofReal_lt_top

lemma hilbertSchmidt_pair_trace_basis_independent {ι κ : Type*}
    (K D : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (hKb : hilbertSchmidtEnergy K b < ⊤) (hDb : hilbertSchmidtEnergy D b < ⊤) :
    (∑' i,Complex.re ⟪b i,K.comp D (b i)⟫_ℂ)=
      ∑' j,Complex.re ⟪c j,K.comp D (c j)⟫_ℂ := by
  have he (v : H) : ⟪v,K.comp D v⟫_ℂ=⟪K v,D v⟫_ℂ := by
    rw [comp_apply,← adjoint_inner_left K,(isSelfAdjoint_iff').mp hK]
  have hKc : hilbertSchmidtEnergy K c < ⊤ := by
    rwa [← hilbertSchmidtEnergy_basis_independent K b c]
  have hDc : hilbertSchmidtEnergy D c < ⊤ := by
    rwa [← hilbertSchmidtEnergy_basis_independent D b c]
  simp only [he]
  rw [← Complex.re_tsum (hs_summable_diagonal K D b hKb hDb),
    ← Complex.re_tsum (hs_summable_diagonal K D c hKc hDc)]
  exact congrArg Complex.re (hsProductTrace_basis_independent K D b c hKb hDb)

set_option maxHeartbeats 800000 in
/-- A test vanishing at zero has exactly the original compression support.
The complete compact eigenbasis, including its kernel, proves this. -/
lemma compact_cfc_projection_support (A P : H →L[ℂ] H)
    (hc : IsCompactOperator A) (hA : IsSelfAdjoint A) (hP : IsSelfAdjoint P)
    (hPA : P*A=A) {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0=0) :
    P*cfc (p := IsSelfAdjoint) f A=cfc (p := IsSelfAdjoint) f A ∧
      cfc (p := IsSelfAdjoint) f A*P=cfc (p := IsSelfAdjoint) f A := by
  let a := compactEigenbasis A hc hA
  let K := cfc (p := IsSelfAdjoint) f A
  have hleft : P*K=K := by
    apply hilbertBasis_ext_operator a
    intro i
    have hKi : K (a i)=(f i.1.re : ℂ) • a i :=
      cfc_real_selfAdjoint_eigen A hA (compactEigenbasis_eigen A hc hA i)
        (a.orthonormal.ne_zero i) hf
    change P (K (a i))=K (a i)
    rw [hKi,map_smul]
    by_cases hi : i.1=0
    · simp only [hi,Complex.zero_re,h0,Complex.ofReal_zero,zero_smul]
    · have hei : A (a i)=i.1 • a i := compactEigenbasis_eigen A hc hA i
      have hPi : P (a i)=a i := by
        have hh := congrArg (fun T : H →L[ℂ] H => T (a i)) hPA
        change P (A (a i))=A (a i) at hh
        rw [hei,map_smul] at hh
        exact (smul_right_injective H hi) hh
      rw [hPi]
  refine ⟨hleft,?_⟩
  have hh := congrArg adjoint hleft
  change adjoint (P.comp K)=adjoint K at hh
  rw [adjoint_comp,(isSelfAdjoint_iff').mp hP,
    (isSelfAdjoint_iff').mp (cfc_predicate f A)] at hh
  exact hh

lemma selfAdjoint_pair_real_diagonal_swap (A B : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (v : H) :
    Complex.re ⟪v,(A*B) v⟫_ℂ=Complex.re ⟪v,(B*A) v⟫_ℂ := by
  change Complex.re ⟪v,A (B v)⟫_ℂ=Complex.re ⟪v,B (A v)⟫_ℂ
  rw [← adjoint_inner_left A,← adjoint_inner_left B,
    (isSelfAdjoint_iff').mp hA,(isSelfAdjoint_iff').mp hB]
  exact inner_re_symm (𝕜 := ℂ) _ _

lemma cutoff_derivative_zero {f f' : ℝ → ℝ}
    (hd : ∀ x,HasDerivAt f (f' x) x) {s : ℝ}
    (hzero : ∀ x,|x| < s → f x=0) :
    ∀ x,|x| < s → f' x=0 := by
  intro x hx
  have he : f =ᶠ[𝓝 x] fun _ => 0 :=
    ((continuous_abs.tendsto x).eventually (gt_mem_nhds hx)).mono (fun y hy => hzero y hy)
  exact (hd x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he)

end HighDimPolya

end
end

/-! ## Differentiating the full spectral trace along an affine path

The derivative follows from the proved quadratic spectral trace remainder.
The moving eigenbasis is eliminated by the HS trace identity.
There are no assumed trace derivatives or trace estimates.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal NNReal Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

omit [CompleteSpace H] in
lemma hilbertSchmidtEnergy_real_smul {ι : Type*} (D : H →L[ℂ] H)
    (b : HilbertBasis ι ℂ H) (u : ℝ) :
    hilbertSchmidtEnergy (u • D) b=ENNReal.ofReal (u^2)*hilbertSchmidtEnergy D b := by
  have he : u • D=(u:ℂ) • D := (IsScalarTower.algebraMap_smul ℂ u D).symm
  rw [he,hilbertSchmidtEnergy_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs]

set_option maxHeartbeats 1000000 in
theorem compact_affine_spectral_trace_hasDerivAt {ι : Type*}
    (A₀ D : H →L[ℂ] H) (hc₀ : IsCompactOperator A₀)
    (h₀ : IsSelfAdjoint A₀) (hD : IsSelfAdjoint D)
    (b : HilbertBasis ι ℂ H) (hDb : hilbertSchmidtEnergy D b < ⊤)
    {f f' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x,HasDerivAt f (f' x) x) (hLip : LipschitzWith L f')
    {s : ℝ} (hs : 0 < s)
    (hzero : ∀ x,|x| < s → f x=0)
    (hzero' : ∀ x,|x| < s → f' x=0) (u : ℝ) :
    HasDerivAt (fun v : ℝ => ∑' i : CompactEigenIndex (A₀+v • D),f i.1.re)
      (∑' j,Complex.re ⟪b j,(cfc (p := IsSelfAdjoint) f' (A₀+u • D)).comp D (b j)⟫_ℂ) u := by
  let A (v : ℝ) := A₀+v • D
  have hcD : IsCompactOperator D := isCompactOperator_of_hilbertSchmidtEnergy_lt_top D b hDb
  have hc (v : ℝ) : IsCompactOperator (A v) := hc₀.add (hcD.smul v)
  have hA (v : ℝ) : IsSelfAdjoint (A v) := h₀.add ((IsSelfAdjoint.all v).smul hD)
  let a := compactEigenbasis (A u) (hc u) (hA u)
  let K := cfc (p := IsSelfAdjoint) f' (A u)
  have hKa : hilbertSchmidtEnergy K a < ⊤ :=
    compact_cutoff_cfc_energy_lt_top (A u) (hc u) (hA u) hLip.continuous hs hzero' a
  have hDa : hilbertSchmidtEnergy D a < ⊤ := by
    rwa [← hilbertSchmidtEnergy_basis_independent D b a]
  have htrace : (∑' j,Complex.re ⟪a j,K.comp D (a j)⟫_ℂ)=
      ∑' j,Complex.re ⟪b j,K.comp D (b j)⟫_ℂ :=
    hilbertSchmidt_pair_trace_basis_independent K D (cfc_predicate f' (A u)) a b hKa hDa
  have he (v : ℝ) : A v-A u=(v-u) • D := by
    dsimp [A]
    module
  have henergy (v : ℝ) : hilbertSchmidtEnergy (A v-A u) a=
      ENNReal.ofReal ((v-u)^2)*hilbertSchmidtEnergy D b := by
    rw [he,hilbertSchmidtEnergy_real_smul,
      hilbertSchmidtEnergy_basis_independent D a b]
  have hbound (v : ℝ) :
      |(∑' i : CompactEigenIndex (A v),f i.1.re)-
        (∑' i : CompactEigenIndex (A u),f i.1.re)-
        (v-u)*(∑' j,Complex.re ⟪b j,K.comp D (b j)⟫_ℂ)| ≤
        ((L:ℝ)/2*(hilbertSchmidtEnergy D b).toReal)*(v-u)^2 := by
    have hdiff : hilbertSchmidtEnergy (A v-A u) a < ⊤ := by
      rw [henergy]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDb
    have ht := compact_cfc_spectral_trace_taylor (A v) (A u) (hc v) (hA v) (hc u) (hA u)
      hd hLip (compact_cutoff_spectral_summable (A v) (hc v) (hA v) hs hzero)
      (compact_cutoff_spectral_summable (A u) (hc u) (hA u) hs hzero) hdiff
    have hlin : (∑' j : CompactEigenIndex (A u),Complex.re ⟪a j,
        K.comp (A v-A u) (a j)⟫_ℂ)=
        (v-u)*(∑' j,Complex.re ⟪b j,K.comp D (b j)⟫_ℂ) := by
      rw [he,comp_smul]
      have hpoint (j : CompactEigenIndex (A u)) :
          Complex.re ⟪a j,((v-u) • K.comp D) (a j)⟫_ℂ=
            (v-u)*Complex.re ⟪a j,K.comp D (a j)⟫_ℂ := by
        rw [_root_.smul_apply,← IsScalarTower.algebraMap_smul ℂ (v-u) (K.comp D (a j))]
        change Complex.re ⟪a j,((v-u:ℝ):ℂ) • K.comp D (a j)⟫_ℂ=_
        simp only [inner_smul_right,Complex.mul_re,
          Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      simp only [hpoint]
      rw [tsum_mul_left,htrace]
    have ht' : |(∑' i : CompactEigenIndex (A v),f i.1.re)-
        (∑' i : CompactEigenIndex (A u),f i.1.re)-
        (∑' j : CompactEigenIndex (A u),Complex.re ⟪a j,K.comp (A v-A u) (a j)⟫_ℂ)| ≤
          (L:ℝ)/2*(hilbertSchmidtEnergy (A v-A u) a).toReal := ht.2
    rw [hlin,henergy,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] at ht'
    exact ht'.trans_eq (by ring)
  apply HasDerivAt.of_isLittleO
  have hbigo : (fun v : ℝ => (∑' i : CompactEigenIndex (A v),f i.1.re)-
        (∑' i : CompactEigenIndex (A u),f i.1.re)-
        (v-u) • (∑' j,Complex.re ⟪b j,K.comp D (b j)⟫_ℂ)) =O[𝓝 u]
        (fun v : ℝ => ‖v-u‖^2) := by
    apply Asymptotics.IsBigO.of_bound ((L:ℝ)/2*(hilbertSchmidtEnergy D b).toReal)
    exact Eventually.of_forall fun v => by
      simpa only [smul_eq_mul,Real.norm_eq_abs,sq_abs,
        abs_of_nonneg (sq_nonneg (v-u))] using hbound v
  exact hbigo.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub u (by norm_num : 1 < 2))

end HighDimPolya

end
end
