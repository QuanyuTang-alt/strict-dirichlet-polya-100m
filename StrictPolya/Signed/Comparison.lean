/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Channel.Group
public import StrictPolya.Channel.LateSum
public import StrictPolya.Frames.Integration
public import StrictPolya.Frames.Invariant
public import StrictPolya.Geometry.EllipseIntegrals
public import StrictPolya.Geometry.SignedTable
public import StrictPolya.Random.Correction
public import StrictPolya.Rows.Pointwise
public import StrictPolya.Signed.Kernel
import Mathlib.Tactic

/-! # From signed commutators to the diagonal comparison -/

/-! ## The two multiplication commutators and the two coordinate kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

variable (i : Step) (ω : Random.Sample d) (hθ : θ ∈ Ioo (0:ℝ) π)

theorem price_scale (Ω : Set (Ambient d)) (θ t : ℝ) (a : Ambient d → Ambient d → ℝ) :
    price hd Ω i ω θ (fun ξ η => t * a ξ η) = t * price hd Ω i ω θ a := by
  unfold price
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun η => by dsimp only; split <;> ring

def multiplierComm (A : ScalarOp d) (f : RealSymbol d) := A * f.op - f.op * A

theorem comm_nuc {A : ScalarOp d} (ha : Nuclear A) (f : RealSymbol d) :
    Nuclear (multiplierComm A f) := (ha.mul_right _).sub (ha.mul_left _)

theorem comm_kernel {A : ScalarOp d} {a : Ambient d → Ambient d → ℝ}
    (h : HasKernel A (rowKernel Ω (majorant hd) a)) (f : RealSymbol d) :
    HasKernel (multiplierComm A f)
      (rowKernel Ω (majorant hd) (fun ξ η => a ξ η * (f η - f ξ))) := by
  apply ((h.mul_right f).sub (h.mul_left f)).congr
  intro ξ η
  simp only [rowKernel,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem coord_kernel (j : Step) (f : RealSymbol d) :
    HasKernel (skew hs hd j * f.op)
      (rowKernel Ω (majorant hd) (fun ξ η => signedCoord (Rows.step hd j) (ξ-η) * f η)) := by
  apply ((skew_kernel hd hs j).mul_right f).congr
  intro ξ η
  simp only [rowKernel,Complex.ofReal_mul]
  ring

theorem coord_energy (j : Step) (f : RealSymbol d) :
    energy (wrap (maskWeight hd i ω hθ).op (skew hs hd j * f.op)) =
      price hd Ω i ω θ (fun ξ η =>
        (ξ (axis (Rows.step hd j)) - η (axis (Rows.step hd j))) ^ 2 * f η ^ 2) := by
  rw [energy_eq hd i ω hθ (coord_kernel hd hs j f) ((skew_nuclear hs hd j).mul_right _)]
  simp only [mul_pow,signedCoord_sq,PiLp.sub_apply]

theorem projection_kernel :
    HasKernel ((majorant hd).root.op * domainFourierProjection hs * (majorant hd).root.op)
      (rowKernel Ω (majorant hd) (fun _ _ => 1)) := by
  apply (((HasKernel.projection hs).mul_left (majorant hd).root).mul_right _).congr
  intro ξ η
  simp only [rowKernel,Complex.ofReal_mul,mul_one]
  ring

theorem comm_le (f : RealSymbol d) :
    energy (wrap (maskWeight hd i ω hθ).op (multiplierComm (original hd hs i) f)) ≤
      price hd Ω i ω θ (fun ξ η => (f ξ-f η)^2) := by
  have hh := comm_kernel hd (projection_kernel hd hs) f
  have hn := comm_nuc (factor_product_nuclear hs (majorant hd)
    rowMajorant_nonneg (rowMajorant_integrable hd)) f
  have he := energy_eq hd i ω hθ hh hn
  simp only [one_mul,show (fun ξ η => (f η - f ξ)^2) = fun ξ η => (f ξ - f η)^2 from
    funext fun ξ => funext fun η => sub_sq_comm _ _] at he
  rw [← he]
  have ht := base_entry_kernel hs (majorant hd) (system d) (row hd i) (row hd i)
  apply energy_le hd i ω hθ (comm_kernel hd ht f) (comm_nuc (original_nuc hd hs i) f) hh hn
  intro ξ η
  rw [mul_pow,one_mul]
  apply mul_le_of_le_one_left (sq_nonneg _)
  rw [← sq_abs]
  apply pow_le_one₀ (abs_nonneg _)
  rw [rotationProduct_apply]
  exact (Channel.outgoing (system d) (row hd i)).dot_abs ξ η

end Signed
end StrictPolya
end
end

/-! ## Four weighted energies at a fixed frame, sample and angle -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

variable (i : Step) (ω : Random.Sample d) (hθ : θ ∈ Ioo (0:ℝ) π)

theorem price_nonneg (Ω : Set (Ambient d)) (θ : ℝ) {a : Ambient d → Ambient d → ℝ}
    (h : ∀ ξ η, 0 ≤ a ξ η) : 0 ≤ price hd Ω i ω θ a := by
  refine integral_nonneg fun ξ => integral_nonneg fun η => ?_
  split
  · have hp (v : Ambient d) : 0 < symbol hd i ω θ v := levelProfile_pos _
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (hp _).le (hp _).le)
      (sq_nonneg _)) (sq_nonneg _)) (h _ _)
  exact le_rfl

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem w_energy (j : Step) :
    energy (wrap (maskWeight hd i ω hθ).op (skew hs hd j * (center hd i).op)) =
      price hd Ω i ω θ (wKernel hd j i) := coord_energy hd hs i ω hθ j _

theorem c_energy (j : Step) :
    energy (wrap (maskWeight hd i ω hθ).op (skew hs hd j * (fields hd j i).op)) =
      turnRate^2 * price hd Ω i ω θ (cKernel hd j i) := by
  rw [coord_energy,← price_scale]
  congr 1
  funext ξ η
  rw [fields_apply,← c_scale,cKernel]
  ring

theorem gw_energy :
    energy (wrap (maskWeight hd i ω hθ).op
      (multiplierComm (original hd hs i) (center hd i))) ≤
      price hd Ω i ω θ (gwKernel hd i) := comm_le hd hs i ω hθ _

theorem gc_energy (j : Step) :
    energy (wrap (maskWeight hd i ω hθ).op
      (multiplierComm (original hd hs i) (fields hd j i))) ≤
      turnRate^2 * price hd Ω i ω θ (gcKernel hd j i) := by
  refine (comm_le hd hs i ω hθ (fields hd j i)).trans_eq ?_
  rw [← price_scale]
  congr 1
  funext ξ η
  rw [fields_apply,fields_apply,← c_scale,← c_scale,gcKernel,← mul_sub,mul_pow]

theorem c_hs (j : Step) :
    Defect.hs (wrap (maskWeight hd i ω hθ).op (skew hs hd j * (fields hd j i).op)) =
      turnRate * √(price hd Ω i ω θ (cKernel hd j i)) := by
  rw [Defect.hs,c_energy,sqrt_mul (sq_nonneg _),sqrt_sq turnRate_pos.le]

theorem gc_hs (j : Step) :
    Defect.hs (wrap (maskWeight hd i ω hθ).op
      (multiplierComm (original hd hs i) (fields hd j i))) ≤
      turnRate * √(price hd Ω i ω θ (gcKernel hd j i)) := by
  have h := sqrt_le_sqrt (gc_energy hd hs i ω hθ j)
  rwa [sqrt_mul (sq_nonneg _),sqrt_sq turnRate_pos.le] at h

end Signed
end StrictPolya
end
end

/-! ## Orthogonality in the signed field at the second endpoint -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

variable (i : Step) (ω : Random.Sample d) (hθ : θ ∈ Ioo (0:ℝ) π)

theorem sum_energy {a : Ambient d → Ambient d → ℝ} {A : ScalarOp d}
    (s : Finset Step) (b : Step → Ambient d → Ambient d → ℝ) (B : Step → ScalarOp d)
    (ha : HasKernel A (rowKernel Ω (majorant hd) a)) (hn : Nuclear A)
    (hb : ∀ j, HasKernel (B j) (rowKernel Ω (majorant hd) (b j)))
    (hm : ∀ j, Nuclear (B j))
    (he : ∀ ξ η, a ξ η ^ 2 = ∑ j ∈ s, b j ξ η ^ 2) :
    energy (wrap (maskWeight hd i ω hθ).op A) =
      ∑ j ∈ s, energy (wrap (maskWeight hd i ω hθ).op (B j)) := by
  have hg := kernel_of hd i ω hθ ha
  have hr (j : Step) := kernel_of hd i ω hθ (hb j)
  have ht ξ η : ‖kernel hd i ω Ω hθ a ξ η‖^2 =
      ∑ j ∈ s, ‖kernel hd i ω Ω hθ (b j) ξ η‖^2 := by
    simp only [kernel_eq,he]
    split <;> simp [*,Finset.mul_sum]
  have hi (ξ : Ambient d) :
      (∫ η, ‖kernel hd i ω Ω hθ a ξ η‖^2 ∂angularFrequencyMeasure d) =
      ∑ j ∈ s, ∫ η, ‖kernel hd i ω Ω hθ (b j) ξ η‖^2 ∂angularFrequencyMeasure d := by
    simp_rw [ht]
    exact integral_finsetSum s fun j _ => (hr j).integrable_sq ξ
  rw [energy,(hg.energy (wrap_finite hn _)).2]
  simp_rw [hi]
  have hk (j : Step) := (hr j).energy (wrap_finite (hm j) _)
  rw [integral_finsetSum s (fun j _ => (hk j).1)]
  exact Finset.sum_congr rfl fun j _ => (hk j).2.symm

theorem field_sq_sum (ξ η : Ambient d) :
    (-fieldAction hd (fields hd) i η (ξ-η)) ^ 2 = ∑ j ∈ pairs i,
      (signedCoord (Rows.step hd j) (ξ-η) * fields hd j i η)^2 := by
  rw [neg_sq,fieldAction_sq,fieldMoment]
  simp only [mul_pow,signedCoord_sq,fields_apply]
  symm
  refine Eq.trans (Finset.sum_congr (s₂:=pairs i) rfl (fun j _ => mul_comm _ _)) ?_
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ h
  simp [field_off hd h]

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem skew_sum :
    energy (wrap (maskWeight hd i ω hθ).op (adjoint (skewRow hs hd (fields hd) i))) =
      ∑ j ∈ pairs i, turnRate^2 * price hd Ω i ω θ (cKernel hd j i) := by
  have he := sum_energy hd i ω hθ (pairs i)
    (fun j ξ η => signedCoord (Rows.step hd j) (ξ-η) * fields hd j i η)
    (fun j => skew hs hd j * (fields hd j i).op)
    (adjoint_skewRow_kernel hs hd (fields hd) i) (skewRow_nuclear hs hd (fields hd) i).adj
    (fun j => coord_kernel hd hs j _) (fun j => (skew_nuclear hs hd j).mul_right _)
    (field_sq_sum hd i)
  simp only [c_energy] at he
  exact he

end Signed
end StrictPolya
end
end

/-! ## The quadratic term of a signed perturbation -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

variable (i : Step) (ω : Random.Sample d) (hθ : θ ∈ Ioo (0:ℝ) π)

def quadratic (Ω : Set (Ambient d)) (i : Step) (ω : Random.Sample d) (θ : ℝ) :=
  ∑ j ∈ pairs i, 2 * turnRate^2 * price hd Ω i ω θ (cKernel hd j i)

def crossBlock (i : Step) : ScalarOp d :=
  pairedFiniteBlockEntry (Rows.crossTerm hs hd (fields hd)) (row hd i) (row hd i)

theorem delta_cross :
    delta hd hs i = -(crossBlock hd hs i + adjoint (crossBlock hd hs i)) := by
  rw [delta,modified,original,Diagonal.full,corrected_entry,sub_sub_cancel_left]
  rfl

theorem energy_cross {C : ScalarOp d} (hn : Nuclear C) (w : RealSymbol d) :
    energy (wrap w.op (-(C + adjoint C))) ≤ 4 * energy (wrap w.op (adjoint C)) := by
  have ha : adjoint (wrap w.op (adjoint C)) = wrap w.op C := by
    rw [wrap,Diagonal.adj_product,Diagonal.adj_product,RealSymbol.adjoint_op,adjoint_adjoint,
      ← mul_assoc]
    rfl
  have he (A : ScalarOp d) : energy (-A) = energy A := by
    simpa using en_smul (-1 : ℂ) A
  have h := wrap_finite hn.adj w
  rw [show wrap w.op (-(C + adjoint C)) = -(wrap w.op C + wrap w.op (adjoint C)) by
    simp only [wrap,mul_neg,neg_mul,mul_add,add_mul],he,← ha]
  refine (en_add h.adj h).trans_eq ?_
  rw [en_adj]
  ring

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem cross_nuc : Nuclear (crossBlock hd hs i) :=
  entry_nuclear (crossTerm_nuclear hs hd (fields hd)) _ _

theorem cross_energy :
    energy (wrap (maskWeight hd i ω hθ).op (adjoint (crossBlock hd hs i))) ≤
      energy (wrap (maskWeight hd i ω hθ).op (adjoint (skewRow hs hd (fields hd) i))) := by
  apply energy_le hd i ω hθ
    (adjoint_crossTerm_entry_kernel hs hd (fields hd) (row hd i) (row hd i))
    (cross_nuc hd hs i).adj (adjoint_skewRow_kernel hs hd (fields hd) i)
    (skewRow_nuclear hs hd (fields hd) i).adj
  intro ξ η
  rw [rowAction_row,mul_pow,neg_sq,neg_sq]
  apply mul_le_of_le_one_left (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (rotation_bound ..)

theorem delta_energy :
    energy (wrap (maskWeight hd i ω hθ).op (delta hd hs i)) ≤ 2 * quadratic hd Ω i ω θ := by
  rw [delta_cross]
  refine (energy_cross (cross_nuc hd hs i) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (cross_energy hd hs i ω hθ) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  rw [skew_sum,quadratic,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Signed
end StrictPolya
end
end

/-! ## Bounds on the linear trace term by pairs of Hilbert–Schmidt norms -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

variable (i : Step) (ω : Random.Sample d) (hθ : θ ∈ Ioo (0:ℝ) π)

def item (Ω : Set (Ambient d)) (i j : Step) (ω : Random.Sample d) (θ : ℝ) :=
  turnRate * √(price hd Ω i ω θ (wKernel hd j i) * price hd Ω i ω θ (gcKernel hd j i)) +
    turnRate * √(price hd Ω i ω θ (cKernel hd j i) * price hd Ω i ω θ (gwKernel hd i))

def linear (Ω : Set (Ambient d)) (i : Step) (ω : Random.Sample d) (θ : ℝ) :=
  ∑ j ∈ pairs i, item hd Ω i j ω θ

variable [IsFiniteMeasure (volume.restrict Ω)]
variable {U : ScalarOp d}

theorem item_le (hz : z ∈ resolventSet ℂ (original hd hs i * U))
    (hr : Factor (maskWeight hd i ω hθ).op (rowR z (original hd hs i) U))
    (hu : ∀ b : RealSymbol d, U * b.op = b.op * U) (j : Step) :
    ‖tr (rowR z (original hd hs i) U * term hd hs j i)‖ ≤ item hd Ω i j ω θ := by
  have hA := original_nuc hd hs i
  have hL := skew_nuclear hs hd j
  have h := single hz hr hA hL (hu (center hd i)) (hu (fields hd j i))
    ((center hd i).op_commute (fields hd j i)).eq
    (wrap_finite (comm_nuc hA _) _) (wrap_finite (comm_nuc hA _) _)
    (wrap_finite (hL.mul_right _) _) (wrap_finite (hL.mul_right _) _)
  refine h.trans ?_
  have hw := sqrt_le_sqrt (gw_energy hd hs i ω hθ)
  have hc := gc_hs hd hs i ω hθ j
  have hw' : Defect.hs (wrap (maskWeight hd i ω hθ).op (skew hs hd j * (center hd i).op)) =
      √(price hd Ω i ω θ (wKernel hd j i)) := congrArg sqrt (w_energy hd hs i ω hθ j)
  apply (add_le_add (mul_le_mul_of_nonneg_right hw (hs_pos _))
    (mul_le_mul_of_nonneg_right hc (hs_pos _))).trans_eq
  have wp : 0 ≤ price hd Ω i ω θ (wKernel hd j i) :=
    price_nonneg hd i ω Ω θ fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have cp : 0 ≤ price hd Ω i ω θ (cKernel hd j i) :=
    price_nonneg hd i ω Ω θ fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [hw',c_hs,item,sqrt_mul wp,sqrt_mul cp]
  ring

theorem linear_le (hz : z ∈ resolventSet ℂ (original hd hs i * U))
    (hr : Factor (maskWeight hd i ω hθ).op (rowR z (original hd hs i) U))
    (hu : ∀ b : RealSymbol d, U * b.op = b.op * U) :
    ‖tr (rowR z (original hd hs i) U * delta hd hs i)‖ ≤ linear hd Ω i ω θ := by
  rw [delta_eq,Finset.mul_sum,trace_sum _ _ (fun j _ => (term_nuc hd hs j i).mul_left _)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => item_le hd hs i ω hθ hz hr hu j)

end Signed
end StrictPolya
end
end

/-! ## The inclusive comparison on a single signed row -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

variable (i : Step) (ω : Random.Sample d) (hθ : θ ∈ Ioo (0:ℝ) π)

open Multipliers

def path := Random.line hd (some (Rows.step hd i)) ω

def total (Ω : Set (Ambient d)) (i : Step) (ω : Random.Sample d) (θ : ℝ) :=
  pay (linear hd Ω i ω) θ + pay (quadratic hd Ω i ω) θ

def averaged (A : ScalarOp d) :=
  ∫ b, (path hd i ω).family.n A 1 b ∂shiftLaw

theorem bound_path {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A D W U : H →L[ℂ] H} {a b s : ℝ} (hp : 0 ≤ s)
    (ha : Nuclear A) (hb : IsSelfAdjoint A) (hn : Nuclear D) (hm : IsSelfAdjoint D)
    (hr : ∀ {X : H →L[ℂ] H}, Nuclear X → IsSelfAdjoint X → z ∈ resolventSet ℂ (X*U))
    (hf : ∀ {X : H →L[ℂ] H}, Nuclear X → IsSelfAdjoint X → Factor W (rowR z X U))
    (hd : FiniteEnergy (wrap W D)) (hl : ‖tr (rowR z A U * D)‖ ≤ a)
    (hq : energy (wrap W D) ≤ 2*b) :
    ‖tr (rowR z (A + s • D) U * D)‖ ≤ a + 2 * s * b := by
  have hc := ha.add (nuclear_real hn s)
  have hj := hb.add (sa_real hm s)
  exact from_factor (hr ha hb) hp (hr hc hj) (hf ha hb) (hf hc hj) hn hd hl hq

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem control (hz : Sector z 1) :
    Controls z (original hd hs i) (delta hd hs i) (path hd i ω).profile.op
      (linear hd Ω i ω) (quadratic hd Ω i ω) := by
  intro θ ht s h
  have hd' := deform (path hd i ω) (step_head hd i) hz
  have ha := original_nuc hd hs i
  have hb := original_sa hd hs i
  have hn := delta_nuc hd hs i
  have hm := delta_sa hd hs i
  have hh := arc_mem (Ioo_subset_Icc_self ht)
  have h₀ := row_factor (path hd i ω) ha hb (step_head hd i) (step_axis_lt hd i) ht hz
  have hr := hd'.mem ha hb hh
  have he := bound_path (z:=z) (W:=(maskWeight hd i ω ht).op)
    (U:=(path hd i ω).profile.op (deformedArc (1/4) θ)) h.1 ha hb hn hm
    (fun hx hy => hd'.mem hx hy hh)
    (fun hx hy => row_factor (path hd i ω) hx hy (step_head hd i) (step_axis_lt hd i) ht hz)
    (wrap_finite hn (maskWeight hd i ω ht))
    (linear_le hd hs i ω ht hr h₀ (act_comm ((path hd i ω).profile.value (deformedArc (1/4) θ)))) (delta_energy hd hs i ω ht)
  exact he

theorem local_comparison (hi : IntegrableOn (pay (linear hd Ω i ω)) (Icc (0:ℝ) π))
    (hj : IntegrableOn (pay (quadratic hd Ω i ω)) (Icc (0:ℝ) π)) :
    averaged hd i ω (modified hd hs i) - averaged hd i ω (original hd hs i) ≤
      ∫ θ in Icc (0:ℝ) π, total hd Ω i ω θ := by
  have h := inclusive_change (original_nuc hd hs i) (original_sa hd hs i)
    (delta_nuc hd hs i) (delta_sa hd hs i)
    (fun z hz => ⟨deform (path hd i ω) (step_head hd i) hz,control hd hs i ω hz⟩) hi hj
  rw [delta,add_sub_cancel] at h
  exact h

end Signed
end StrictPolya
end
end

/-! ## Expected bounds for geometric means and conditional averages -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Expected
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {f : X → ℝ} {b : ℝ}

variable {a c : ℝ}

theorem sqrt_product (h : Expected μ f a) (k : Expected μ g b)
    (hp : ∀ x, 0 ≤ f x) (hq : ∀ x, 0 ≤ g x) :
    Expected μ (fun x => √(f x * g x)) √(a * b) := by
  obtain ⟨u,hu,ha,he⟩ := h
  obtain ⟨v,hv,hb,hj⟩ := k
  have hu' := he.mono fun x hx => (hp x).trans hx
  have hv' := hj.mono fun x hx => (hq x).trans hx
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable
    (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable)
  obtain ⟨hi,hc⟩ := integral_sq_le_product_sqrt (u:=fun x => √(u x * v x)) hu hv hu' hv' hm
    (by filter_upwards [hu',hv'] with x h1 h2
        exact (Real.sq_sqrt (mul_nonneg h1 h2)).le)
  refine ⟨_,hi,hc.trans (Real.sqrt_le_sqrt (mul_le_mul ha hb (integral_nonneg_of_ae hv')
    ((integral_nonneg_of_ae hu').trans ha))),?_⟩
  filter_upwards [he,hj] with x hx hy
  exact Real.sqrt_le_sqrt (mul_le_mul hx hy (hq x) ((hp x).trans hx))

theorem sqrt_common (h : Expected μ f (c*a)) (k : Expected μ g (c*b))
    (hp : ∀ x, 0 ≤ f x) (hq : ∀ x, 0 ≤ g x) (hc : 0 ≤ c) :
    Expected μ (fun x => √(f x * g x)) (c * √(a*b)) := by
  refine (h.sqrt_product k hp hq).le (le_of_eq ?_)
  rw [mul_mul_mul_comm,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc]

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite μ] [SFinite ν]

theorem joint {F : X → Y → ℝ} (h : Expected μ (fun x => ∫ y, F x y ∂ν) b)
    (hm : Measurable (Function.uncurry F)) (hp : ∀ x y, 0 ≤ F x y)
    (hi : ∀ x, Integrable (F x) ν) :
    Expected (μ.prod ν) (Function.uncurry F) b := by
  have ht : AEStronglyMeasurable (fun x => ∫ y, F x y ∂ν) μ :=
    hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  obtain ⟨hj,hb⟩ := h.of_nonneg ht (ae_of_all _ fun _ => integral_nonneg (hp _))
  have hk : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    exact ⟨ae_of_all _ hi, by
      simpa only [Function.uncurry_apply_pair,Real.norm_of_nonneg (hp _ _)] using hj⟩
  exact of_integral hk ((integral_prod _ hk).trans_le hb)

end Expected
end StrictPolya
end
end

/-! ## Joint measurability of the scalar bounds on rotating domains -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

open Frames
variable (hf : volume Ω < ⊤) (i : Step) {a : Ambient d → Ambient d → ℝ}

abbrev Space (d : ℕ) := Frame d × Random.Sample d
abbrev spaceLaw (d : ℕ) := (Frames.law d).prod (Random.law d)

theorem symbol_cont :
    Continuous (fun p : (Random.Sample d × ℝ) × Ambient d => symbol hd i p.1.1 p.1.2 p.2) := by
  let k := Rows.step hd i
  change Continuous (fun p : (Random.Sample d × ℝ) × Ambient d =>
    levelProfile ((Random.line hd (some k) p.1.1).raw (cos p.1.2) p.2))
  simp only [Multipliers.Line.raw_axis]
  have h := Random.line_cont hd (some k)
  have hc := Multipliers.signed_cont k
  have ha := continuous_levelProfile
  have hb := radialGap_continuous d
  have hv : Continuous (fun p : (Random.Sample d × ℝ) × Ambient d =>
      (Random.line hd (some k) p.1.1).ρ) := h.comp (continuous_fst.comp continuous_fst)
  have hx : Continuous (fun p : (Random.Sample d × ℝ) × Ambient d => cos p.1.2) :=
    continuous_cos.comp (continuous_snd.comp continuous_fst)
  exact ha.comp (((hb.comp (continuous_snd.add hv)).sub
    ((continuous_const.mul hx).mul ((hc.comp continuous_snd).add (hc.comp hv)))).sub
    ((continuous_const.mul hx).pow 2))

section
variable {X : Type} [MeasurableSpace X] {U : X → Frame d} {ω : X → Random.Sample d}
  {r : X → ℝ} {ξ η : X → Ambient d}
include hs hf

theorem kernel_meas (ha : Admissible a) (hu : Measurable U) (hw : Measurable ω)
    (hr : Measurable r) (hx : Measurable ξ) (hy : Measurable η) :
    Measurable (fun p =>
      if ξ p ∈ support (row hd i) ∧ η p ∈ support (row hd i) then
        symbol hd i (ω p) (r p) (ξ p) * symbol hd i (ω p) (r p) (η p) / (ellipseGap (r p))^2 *
          ‖domainFourierIndicator (domain (U p) Ω) (ξ p-η p)‖^2 * a (ξ p) (η p)
      else 0) := by
  have hM := support_measurableSet (row hd i)
  have hF : Measurable (fun p => domainFourierIndicator (domain (U p) Ω) (ξ p-η p)) := by
    simp_rw [Frames.fourier]
    exact (domainFourierIndicator_continuous hs hf).measurable.comp
      (iso_cont.measurable.comp (hu.prodMk (hx.sub hy)))
  have ht := (symbol_cont hd i).measurable
  refine Measurable.ite ((hx hM).inter (hy hM)) ?_ measurable_const
  exact ((((ht.comp ((hw.prodMk hr).prodMk hx)).mul (ht.comp ((hw.prodMk hr).prodMk hy))).div
    ((ellipseGap_continuous.measurable.comp hr).pow_const 2)).mul (hF.norm.pow_const 2)).mul
    (ha.meas.comp (hx.prodMk hy))

theorem price_meas (ha : Admissible a) (hu : Measurable U) (hw : Measurable ω)
    (hr : Measurable r) :
    Measurable (fun p => price hd (domain (U p) Ω) i (ω p) (r p) a) := by
  have hm := @kernel_meas d Ω hd hs hf i a ((X × Ambient d) × Ambient d) _
    (fun p => U p.1.1) (fun p => ω p.1.1) (fun p => r p.1.1) (fun p => p.1.2) Prod.snd ha
    (hu.comp (measurable_fst.comp measurable_fst))
    (hw.comp (measurable_fst.comp measurable_fst))
    (hr.comp (measurable_fst.comp measurable_fst)) (measurable_snd.comp measurable_fst) measurable_snd
  have h := hm.stronglyMeasurable.integral_prod_right' (ν:=angularFrequencyMeasure d)
  exact h.integral_prod_right'.measurable

end

include hs hf in
theorem joint_price {A : ℝ} (ha : Admissible a) (ht : table hd Ω i θ a A) :
    Expected (spaceLaw d) (fun p => price hd (domain p.1 Ω) i p.2 θ a) (common Ω θ * A) := by
  apply Expected.joint (F:=fun U ω => price hd (domain U Ω) i ω θ a) ht
  · exact price_meas hd hs hf i ha measurable_fst measurable_snd measurable_const
  · exact fun U ω => price_nonneg hd i ω _ _ ha.nonneg
  exact fun U => price_integrable hd (Channel.measurable hs U) (finite_domain U hs hf) i _ ha

end Signed
end StrictPolya
end
end

/-! ## Averaging the two linear products and the quadratic term -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

open Frames
variable (hf : volume Ω < ⊤) (i : Step) {a : Ambient d → Ambient d → ℝ}

structure Tables (Ω : Set (Ambient d)) (θ : ℝ) (i : Step) : Prop where
  w : ∀ j ∈ pairs i, table hd Ω i θ (wKernel hd j i) (wCost i)
  c : ∀ j ∈ pairs i, table hd Ω i θ (cKernel hd j i) (cCost j i)
  gc : ∀ j ∈ pairs i, table hd Ω i θ (gcKernel hd j i) (gcCost j i)
  gw : table hd Ω i θ (gwKernel hd i) (gwCost i)

def rowCost (i : Step) := ∑ j ∈ pairs i, entryCost j i

theorem rowCost_nonneg : 0 ≤ rowCost i := Finset.sum_nonneg fun j _ => entryCost_nonneg j i

def pairTerm (Ω : Set (Ambient d)) (θ : ℝ) (i j : Step) (p : Space d) :=
  item hd (domain p.1 Ω) i j p.2 θ + 2 * turnRate^2 * price hd (domain p.1 Ω) i p.2 θ (cKernel hd j i)

include hs hf

theorem pair_estimate (h : Tables hd Ω θ i) {j : Step} (hj : j ∈ pairs i) :
    Expected (spaceLaw d) (pairTerm hd Ω θ i j) (common Ω θ * entryCost j i) := by
  have hc := common_nonneg hd hs hf θ
  have hh := joint_price hd hs hf i (c_admissible hd j i) (h.c j hj)
  have ht {a : Ambient d → Ambient d → ℝ} (ha : Admissible a) (p : Space d) :
      0 ≤ price hd (domain p.1 Ω) i p.2 θ a :=
    price_nonneg hd i p.2 _ _ ha.nonneg
  have h1 := (joint_price hd hs hf i (w_admissible hd j i) (h.w j hj)).sqrt_common
    (joint_price hd hs hf i (gc_admissible hd j i) (h.gc j hj))
    (ht (w_admissible hd j i)) (ht (gc_admissible hd j i)) hc
  have h2 := hh.sqrt_common (joint_price hd hs hf i (gw_admissible hd i) h.gw)
    (ht (c_admissible hd j i)) (ht (gw_admissible hd i)) hc
  refine (((h1.scale turnRate_pos.le).add (h2.scale turnRate_pos.le)).add
    (hh.scale (by positivity : 0 ≤ 2 * turnRate^2))).le (le_of_eq ?_)
  rw [entryCost]
  ring

theorem total_point (h : Tables hd Ω θ i) :
    Expected (spaceLaw d) (fun p => total hd (domain p.1 Ω) i p.2 θ)
      (ellipseKernel θ / π * (common Ω θ * rowCost i)) := by
  have he := Expected.sum (pairs i) (pairTerm hd Ω θ i)
    (fun j => common Ω θ * entryCost j i) (fun _ hj => pair_estimate hd hs hf i h hj)
  simp only [pairTerm,Finset.sum_add_distrib,← Finset.mul_sum] at he
  simp only [total,pay,quadratic,← Finset.mul_sum,← mul_add]
  exact he.scale (div_nonneg (ellipseKernel_nonneg θ) pi_pos.le)

end Signed
end StrictPolya
end
end

/-! ## Jointly measurable majorants on the product with the angular interval -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

open Frames
variable (hf : volume Ω < ⊤) (i : Step) {a : Ambient d → Ambient d → ℝ}

theorem linear_nonneg (Ω : Set (Ambient d)) (ω : Random.Sample d) (θ : ℝ) :
    0 ≤ pay (linear hd Ω i ω) θ := by
  apply mul_nonneg (div_nonneg (ellipseKernel_nonneg θ) pi_pos.le)
  apply Finset.sum_nonneg
  intro j _
  exact add_nonneg (mul_nonneg turnRate_pos.le (sqrt_nonneg _))
    (mul_nonneg turnRate_pos.le (sqrt_nonneg _))

theorem quadratic_nonneg (Ω : Set (Ambient d)) (ω : Random.Sample d) (θ : ℝ) :
    0 ≤ pay (quadratic hd Ω i ω) θ := by
  apply mul_nonneg (div_nonneg (ellipseKernel_nonneg θ) pi_pos.le)
  exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
    (price_nonneg hd i ω Ω θ (c_admissible hd j i).nonneg)

theorem total_nonneg (Ω : Set (Ambient d)) (ω : Random.Sample d) (θ : ℝ) :
    0 ≤ total hd Ω i ω θ := add_nonneg (linear_nonneg hd i Ω ω θ) (quadratic_nonneg hd i Ω ω θ)

def cost (Ω : Set (Ambient d)) (i : Step) (p : Space d) :=
  total hd (domain p.1 Ω) i p.2

include hs hf

theorem paid_meas (ha : Admissible a) :
    Measurable (fun p : Space d × ℝ => price hd (domain p.1.1 Ω) i p.1.2 p.2 a) :=
  price_meas hd hs hf i ha (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) measurable_snd

theorem linear_meas :
    Measurable (fun p : Space d × ℝ => pay (linear hd (domain p.1.1 Ω) i p.1.2) p.2) := by
  refine ((ellipseKernel_continuous.measurable.comp measurable_snd).div_const _).mul ?_
  unfold linear
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_const.mul ((paid_meas hd hs hf i (w_admissible hd j i)).mul
    (paid_meas hd hs hf i (gc_admissible hd j i))).sqrt).add
    (measurable_const.mul ((paid_meas hd hs hf i (c_admissible hd j i)).mul
      (paid_meas hd hs hf i (gw_admissible hd i))).sqrt)

theorem quadratic_meas :
    Measurable (fun p : Space d × ℝ => pay (quadratic hd (domain p.1.1 Ω) i p.1.2) p.2) := by
  refine ((ellipseKernel_continuous.measurable.comp measurable_snd).div_const _).mul ?_
  unfold quadratic
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul
    (paid_meas hd hs hf i (c_admissible hd j i))

theorem total_meas : Measurable (Function.uncurry (cost hd Ω i)) :=
  (linear_meas hd hs hf i).add (quadratic_meas hd hs hf i)

theorem split_integrable {p : Space d} (hi : IntegrableOn (cost hd Ω i p) (Icc (0:ℝ) π)) :
    IntegrableOn (pay (linear hd (domain p.1 Ω) i p.2)) (Icc (0:ℝ) π) ∧
    IntegrableOn (pay (quadratic hd (domain p.1 Ω) i p.2)) (Icc (0:ℝ) π) := by
  constructor
  · refine Integrable.mono' hi (((linear_meas hd hs hf i).comp
      (measurable_const (a:=p) |>.prodMk measurable_id')).aestronglyMeasurable) ?_
    filter_upwards with θ
    rw [Real.norm_of_nonneg (linear_nonneg hd i _ _ _)]
    exact le_add_of_nonneg_right (quadratic_nonneg hd i _ _ _)
  · refine Integrable.mono' hi (((quadratic_meas hd hs hf i).comp
      (measurable_const (a:=p) |>.prodMk measurable_id')).aestronglyMeasurable) ?_
    filter_upwards with θ
    rw [Real.norm_of_nonneg (quadratic_nonneg hd i _ _ _)]
    exact le_add_of_nonneg_left (linear_nonneg hd i _ _ _)

end Signed
end StrictPolya
end
end

/-! ## The integrable angular envelope and its total coefficient -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

open Frames
variable (hf : volume Ω < ⊤) (i : Step) {a : Ambient d → Ambient d → ℝ}

def coefficient (Ω : Set (Ambient d)) (i : Step) :=
  1.006 * 5.37 * (4.005/d) * upperLoss Ω * rowCost i

def envelope (Ω : Set (Ambient d)) (i : Step) (θ : ℝ) :=
  (ellipseKernel θ / (ellipseGap θ)^2) / π * coefficient Ω i

theorem envelope_eq : envelope Ω i θ = ellipseKernel θ / π * (common Ω θ * rowCost i) := by
  unfold envelope coefficient common
  ring

theorem envelope_int : IntegrableOn (envelope Ω i) (Icc (0:ℝ) π) := by
  exact Integrable.mul_const (Integrable.div_const ellipseIntegrable_two π) _

theorem envelope_mean :
    (∫ θ in Icc (0:ℝ) π, envelope Ω i θ) = ellipseIntegral 2 * coefficient Ω i := by
  simp only [envelope,ellipseIntegral,rpow_two,integral_mul_const,integral_div]

def bill (Ω : Set (Ambient d)) (i : Step) (p : Space d) :=
  ∫ θ in Icc (0:ℝ) π, cost hd Ω i p θ

include hd hs hf

theorem coefficient_nonneg : 0 ≤ coefficient Ω i := by
  have hl := upperLoss_nonneg hd hs hf
  have hi := rowCost_nonneg i
  unfold coefficient
  positivity

theorem angular (ht : ∀ θ ∈ Ioo (0:ℝ) π, Tables hd Ω θ i) :
    (∀ᵐ p ∂spaceLaw d, IntegrableOn (cost hd Ω i p) (Icc (0:ℝ) π)) ∧
    Integrable (bill hd Ω i) (spaceLaw d) ∧
    (∫ p, bill hd Ω i p ∂spaceLaw d) ≤ 69 * coefficient Ω i := by
  have hh : ∀ᵐ θ ∂volume.restrict (Icc (0:ℝ) π),
      Expected (spaceLaw d) (fun p => cost hd Ω i p θ) (envelope Ω i θ) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [envelope_eq]
    exact total_point hd hs hf i (ht θ hθ)
  obtain ⟨hi,hb⟩ := Expected.product (F:=cost hd Ω i)
    (total_meas hd hs hf i).aestronglyMeasurable
    (fun p => total_nonneg hd i _ _) (envelope_int i) hh
  refine ⟨hi.prod_right_ae,hi.integral_prod_left,?_⟩
  rw [envelope_mean] at hb
  exact (integral_integral hi).trans_le (hb.trans
    (mul_le_mul_of_nonneg_right ellipseIntegral_two.le (coefficient_nonneg hd hs hf i)))

theorem all_rows :
    (∑ i : Step, 69 * coefficient Ω i) ≤ 0.137 * upperLoss Ω := by
  have hp := upperLoss_nonneg hd hs hf
  have hn : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have he : 4.005 / (d:ℝ) ≤ 4.005 / 100000000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn
  unfold coefficient
  rw [← Finset.mul_sum,← Finset.mul_sum]
  have hm : (∑ i : Step, rowCost i) ≤ 9150 := SignedPrice.estimate
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity))
    (by norm_num : (0:ℝ) ≤ 69)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he hp,hp]

end Signed
end StrictPolya
end
end

/-! ## Conditioning on one signed main coordinate -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

open Frames
variable (hf : volume Ω < ⊤) (i : Step) {a : Ambient d → Ambient d → ℝ}

def rowN (A : ScalarOp d) := Random.n hd (row hd i) (fun _ => A) 1

theorem averaged_eq (ω : Random.Sample d) (A : ScalarOp d) :
    averaged hd i ω A =
      ∫ b, rowN hd i A (Random.set (row hd i) ω b) ∂Random.mainLaw := by
  rw [averaged,← Random.main_integral]
  simp only [rowN,Random.n,Random.mat_set hd _ (Random.indep_const _ A)]
  rfl

theorem n_int {A : ScalarOp d} (hn : Nuclear A) (ha : IsSelfAdjoint A) :
    Integrable (rowN hd i A) (Random.law d) :=
  Random.n_integrable hd _ continuous_const (fun _ => hn) (fun _ => ha) zero_lt_one

theorem averaged_int {A : ScalarOp d} (hn : Nuclear A) (ha : IsSelfAdjoint A) :
    Integrable (fun ω => averaged hd i ω A) (Random.law d) := by
  simp_rw [averaged_eq]
  exact Random.condition_integrable (n_int hd i hn ha) _

theorem averaged_mean {A : ScalarOp d} (hn : Nuclear A) (ha : IsSelfAdjoint A) :
    (∫ ω, rowN hd i A ω ∂Random.law d) =
      ∫ ω, averaged hd i ω A ∂Random.law d := by
  simp_rw [averaged_eq]
  exact Random.condition (n_int hd i hn ha) _

def increment (i : Step) (ω : Random.Sample d) :=
  rowN hd i (modified hd hs i) ω - rowN hd i (original hd hs i) ω

theorem increment_int [IsFiniteMeasure (volume.restrict Ω)] :
    Integrable (increment hd hs i) (Random.law d) :=
  (n_int hd i (modified_nuc hd hs i) (modified_sa hd hs i)).sub
    (n_int hd i (original_nuc hd hs i) (original_sa hd hs i))

def charge (i : Step) (U : Frame d) :=
  ∫ ω, increment hd (Channel.measurable hs U) i ω ∂Random.law d

include hf

theorem charge_le (U : Frame d)
    (hk : ∀ᵐ ω ∂Random.law d, IntegrableOn (cost hd Ω i (U,ω)) (Icc (0:ℝ) π))
    (hi : Integrable (fun ω => bill hd Ω i (U,ω)) (Random.law d)) :
    charge hd hs i U ≤ ∫ ω, bill hd Ω i (U,ω) ∂Random.law d := by
  let := Channel.finite_domain hs hf U
  have ha := modified_nuc hd (Channel.measurable hs U) i
  have hb := modified_sa hd (Channel.measurable hs U) i
  have hc := original_nuc hd (Channel.measurable hs U) i
  have hd' := original_sa hd (Channel.measurable hs U) i
  rw [charge]
  unfold increment
  rw [integral_sub (n_int hd i ha hb) (n_int hd i hc hd'),averaged_mean hd i ha hb,
    averaged_mean hd i hc hd',← integral_sub (averaged_int hd i ha hb) (averaged_int hd i hc hd')]
  apply integral_mono_ae ((averaged_int hd i ha hb).sub (averaged_int hd i hc hd')) hi
  filter_upwards [hk] with ω hω
  obtain ⟨hu,hv⟩ := split_integrable hd hs hf i hω
  exact local_comparison hd (Channel.measurable hs U) i ω hu hv

theorem one_row (ht : ∀ θ ∈ Ioo (0:ℝ) π, Tables hd Ω θ i) :
    Expected (Frames.law d) (charge hd hs i) (69 * coefficient Ω i) := by
  obtain ⟨hk,hi,hb⟩ := angular hd hs hf i ht
  refine ⟨_,hi.integral_prod_left,(integral_prod _ hi).symm.trans_le hb,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hk,hi.prod_right_ae] with U hU h
  exact charge_le hd hs hf i U hU h

end Signed
end StrictPolya
end
end

/-! ## Summing the changes over the one hundred active rows -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

open Frames
variable (hf : volume Ω < ⊤) (i : Step) {a : Ambient d → Ambient d → ℝ}

def changeAt (ω : Random.Sample d) :=
  Random.N hd (fun _ => derivativeDiagonal hs hd) 1 ω -
    Random.N hd (fun _ => originalDiagonal hs hd) 1 ω

def changeMean (U : Frame d) :=
  ∫ ω, changeAt hd (Channel.measurable hs U) ω ∂Random.law d

theorem split_N {D : Random.Big d} (hn : Nuclear D) (ha : IsSelfAdjoint D)
    (ω : Random.Sample d) :
    Random.N hd (fun _ => Rows.diagonal D) 1 ω =
      ∑ j, Random.n hd j (fun _ => pairedFiniteBlockEntry D j j) 1 ω := by
  rw [Random.N_diagonal hd (D:=fun _ => Rows.diagonal D)
    (fun _ => (diagonal_nuclear hn).compact) (fun _ => diagonal_selfAdjoint ha)
    (fun _ => Random.diagonal_idem _) zero_lt_one]
  apply Finset.sum_congr rfl
  intro j _
  have h : Random.diag j (fun _ => Rows.diagonal D) =
      fun _ => pairedFiniteBlockEntry D j j := by
    funext x
    exact (entry_diagonal D j j).trans (ite_eq_left rfl)
  rw [h]

theorem split_change [IsFiniteMeasure (volume.restrict Ω)] (ω : Random.Sample d) :
    changeAt hd hs ω = ∑ i, increment hd hs i ω := by
  rw [changeAt,derivativeDiagonal,derivativeBase,originalDiagonal,
    split_N hd (corrected_nuclear hs hd (fields hd)) (corrected_selfAdjoint hs hd _) ω]
  change _ - Random.N hd (fun _ => Rows.diagonal (Diagonal.full hd hs)) 1 ω = _
  rw [split_N hd (Diagonal.full_nuclear hd hs) (Diagonal.full_sa hd hs),
    ← Finset.sum_sub_distrib]
  symm
  apply Fintype.sum_of_injective (row hd) (row_injective hd)
  · intro j hj
    simp only [corrected_entry_other hs hd _ hj,Diagonal.full,sub_self]
  intro i
  rfl

theorem change_int [IsFiniteMeasure (volume.restrict Ω)] :
    Integrable (changeAt hd hs) (Random.law d) := by
  rw [show changeAt hd hs = fun ω => ∑ i, increment hd hs i ω from funext (split_change hd hs)]
  exact integrable_finsetSum _ (fun i _ => increment_int hd hs i)

include hf

theorem change_eq (U : Frame d) : changeMean hd hs U = ∑ i, charge hd hs i U := by
  let := Channel.finite_domain hs hf U
  unfold changeMean charge
  simp_rw [split_change]
  exact integral_finsetSum _ (fun i _ => increment_int hd (Channel.measurable hs U) i)

theorem summation (ht : ∀ i, ∀ θ ∈ Ioo (0:ℝ) π, Tables hd Ω θ i) :
    Expected (Frames.law d) (changeMean hd hs) (0.137 * upperLoss Ω) := by
  have hh := Expected.sum Finset.univ (charge hd hs) (fun i => 69 * coefficient Ω i)
    (fun i _ => one_row hd hs hf i (ht i))
  exact (hh.le (all_rows hd hs hf)).mono fun U => (change_eq hd hs hf U).le

end Signed
end StrictPolya
end
end

/-! ## The signed diagonal comparison -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

open Frames
variable (hf : volume Ω < ⊤) (i : Step) {a : Ambient d → Ambient d → ℝ}

include hf in
theorem comparison :
    Expected (Frames.law d) (changeMean hd hs) (0.137 * upperLoss Ω) := by
  apply summation hd hs hf
  intro i θ hθ
  exact ⟨fun _ hj => w_table hd hs hf hθ hj, fun _ hj => c_table hd hs hf hθ hj,
    fun _ hj => gc_table hd hs hf hθ hj, gw_table hd hs hf hθ i⟩

end Signed
end StrictPolya
end
end
