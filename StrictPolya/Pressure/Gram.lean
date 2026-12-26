/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Moments.Compression
import Mathlib.Tactic

/-! # A fourth-moment estimate for finite orthonormal systems -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

variable {H G ι κ I : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The two Gram operators have the same second moment. -/
lemma gram_energy (T : H →L[ℂ] G) (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (hT : hilbertSchmidtEnergy T b < ⊤) :
    hilbertSchmidtEnergy ((adjoint T).comp T) b =
      hilbertSchmidtEnergy (T.comp (adjoint T)) c := by
  have hl := (hilbertSchmidtEnergy_comp_left (adjoint T) T b).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT)
  have hr := (hilbertSchmidtEnergy_comp_right T (adjoint T) c b).trans_lt
    (ENNReal.mul_lt_top hT ENNReal.ofReal_lt_top)
  have ht := (hilbertSchmidtEnergy_comp_left (T.comp (adjoint T)) T b).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT)
  have he := hsProductTrace_adjoint T _ b c hT ht
  rw [adjoint_comp, adjoint_comp, adjoint_adjoint] at he
  rw [hilbertSchmidtEnergy_ofReal_sum _ _ hl, hilbertSchmidtEnergy_ofReal_sum _ _ hr,
    ← hsProductTrace_self_re _ _ hl, ← hsProductTrace_self_re _ _ hr]
  have ha : hsProductTrace ((adjoint T).comp T) ((adjoint T).comp T) b =
      hsProductTrace T ((T.comp (adjoint T)).comp T) b := by
    apply tsum_congr
    intro i
    simp only [comp_apply, adjoint_inner_left]
  rw [ha,he]
  congr 2
  apply tsum_congr
  intro i
  simp only [comp_apply, adjoint_inner_left]


/-- Sum of the squared column norms over a finite orthonormal system. -/
lemma orthonormal_sum_columns [Fintype I] (T : H →L[ℂ] G) (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (hT : hilbertSchmidtEnergy T b < ⊤)
    {v : I → H} (hv : Orthonormal ℂ v) :
    ENNReal.ofReal (∑ i, ‖T (v i)‖^2) ≤ hilbertSchmidtEnergy T b := by
  have hA : hilbertSchmidtEnergy (adjoint T) c < ⊤ := by
    rwa [hilbertSchmidtEnergy_adjoint T b c]
  rw [← hilbertSchmidtEnergy_adjoint T b c, hilbertSchmidtEnergy_ofReal_sum _ _ hA]
  apply ENNReal.ofReal_le_ofReal
  refine hasSum_le ?_ (hasSum_sum fun i _ => hasSum_norm_sq_inner c (T (v i)))
    (hs_summable_columns _ _ hA).hasSum
  intro j
  simp_rw [← adjoint_inner_left, norm_inner_symm (adjoint T (c j))]
  exact hv.sum_inner_products_le _

theorem orthonormal_fourth_moment [Fintype I] (T : H →L[ℂ] G) (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (hT : hilbertSchmidtEnergy T b < ⊤)
    {v : I → H} (hv : Orthonormal ℂ v) :
    ENNReal.ofReal (∑ i, (‖T (v i)‖^2)^2) ≤ hilbertSchmidtEnergy (T.comp (adjoint T)) c := by
  have hl := (hilbertSchmidtEnergy_comp_left (adjoint T) T b).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT)
  rw [← gram_energy T b c hT]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (orthonormal_sum_columns _ b b hl hv)
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (sq_nonneg _)
  have h := norm_inner_le_norm (𝕜 := ℂ) (v i) (adjoint T (T (v i)))
  rw [adjoint_inner_right, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_norm, hv.norm_eq_one, one_mul] at h
  exact h

end StrictPolya.Pressure
end
end
