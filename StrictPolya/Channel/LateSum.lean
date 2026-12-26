/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Finite
public import StrictPolya.Channel.Group
public import StrictPolya.Channel.Phase
public import StrictPolya.Defect.Optimize
public import StrictPolya.Geometry.EllipseWeight
public import StrictPolya.Geometry.LateBounds
public import StrictPolya.Rows.BaseKernel
public import StrictPolya.Rows.KernelIntegral
public import StrictPolya.Rows.RampBounds
public import StrictPolya.Translation.Price
import Mathlib.Tactic

/-! # Late and central separated counts -/

/-! ## Entries of the commutator with the Fourier projection -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
variable (L : Channel d n)

variable (hs : MeasurableSet Ω)
local notation "U" => LinearIsometry.toContinuousLinearMap (inclusion hs n)
local notation "V" => LinearIsometry.toContinuousLinearMap (domainFourierIsometry hs)

open Defect

theorem entry_finite {A : Operator d n} (h : FiniteEnergy A) (i j : Index n) :
    FiniteEnergy (pairedFiniteBlockEntry A i j) :=
  (h.comp_left (pr i)).comp_right (inj j)

theorem energy_sum {A : Operator d n} (h : FiniteEnergy A) :
    energy A = ∑ j, ∑ i, energy (pairedFiniteBlockEntry A i j) := by
  let b := fun _ : Index n => referenceBasis (Frequency d)
  rw [energy,hilbertSchmidtEnergy_basis_independent A _ (pairedBlockBasis b),
    pairedBlockBasis_energy_eq_sum]
  have he (j i : Index n) : hilbertSchmidtEnergy (pairedFiniteBlockEntry A i j) (b j) ≠ ⊤ :=
    ne_of_lt (entry_finite h i j)
  rw [ENNReal.toReal_sum fun j _ => ENNReal.sum_ne_top.mpr (fun i _ => he j i)]
  exact Finset.sum_congr rfl fun j _ => ENNReal.toReal_sum fun i _ => he j i

theorem left_entry (A : Operator d n) (B : ScalarOp d) (i j : Index n) :
    pairedFiniteBlockEntry (pairedFiniteBlockDiagonal (fun _ => B) * A) i j =
      B * pairedFiniteBlockEntry A i j := rfl

theorem right_entry (A : Operator d n) (B : ScalarOp d) (i j : Index n) :
    pairedFiniteBlockEntry (A * pairedFiniteBlockDiagonal (fun _ => B)) i j =
      pairedFiniteBlockEntry A i j * B := by
  apply ContinuousLinearMap.ext
  intro v
  rw [pairedFiniteBlockEntry_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    pairedFiniteBlockEntry_apply]
  apply congrArg (fun y => A y i)
  apply PiLp.ext
  intro k
  rw [pairedFiniteBlockDiagonal_apply,PiLp.single_apply,PiLp.single_apply]
  split
  · rfl
  · rw [map_zero]

theorem comm_entry (A : Operator d n) (i j : Index n) :
    pairedFiniteBlockEntry (comm (inclusion hs n) A) i j =
      domainFourierProjection hs * pairedFiniteBlockEntry A i j -
      pairedFiniteBlockEntry A i j * domainFourierProjection hs := by
  rw [Defect.comm,projection,entry_sub,left_entry,right_entry]

def element (f : Ambient d → ℂ) (i j : Index n) (ξ : Ambient d) :=
  f ξ * ↑(L.row i ξ) * ↑(L.row j ξ)

theorem element_meas (f : C(K,ℂ)) (i j : Index n) :
    Measurable (L.element (Multipliers.extend f) i j) :=
  ((extend_measurable f).mul (Complex.measurable_ofReal.comp (L.row i).meas)).mul
    (Complex.measurable_ofReal.comp (L.row j).meas)

theorem entry_apply (f : C(K,ℂ)) (i j : Index n) (v : Frequency d) :
    (pairedFiniteBlockEntry (L.lift K f) i j v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
    fun ξ => L.element (Multipliers.extend f) i j ξ * v ξ := by
  rw [lift_def, L.entry]
  filter_upwards [(L.row i).coeFn (act K f ((L.row j).op v)),act_ae f ((L.row j).op v),
    (L.row j).coeFn v] with ξ hi hf hj
  simp only [mul_apply_eq_comp,hi,hf,hj,element]
  ring

theorem entry_star (f : C(K,ℂ)) (i j : Index n) (v : Frequency d) :
    (adjoint (pairedFiniteBlockEntry (L.lift K f) i j) v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
    fun ξ => conj (L.element (Multipliers.extend f) i j ξ) * v ξ := by
  erw [← pairedFiniteBlockEntry_adjoint (L.lift K f) j i,L.lift_adj]
  filter_upwards [L.entry_apply (star f) j i v] with ξ he
  have hc : Multipliers.extend (star f) ξ = conj (Multipliers.extend f ξ) := by
    by_cases h : ξ ∈ K
    · rw [extend_mem _ h,extend_mem _ h,ContinuousMap.star_apply];rfl
    rw [extend_out _ h,extend_out _ h,map_zero]
  rw [he]
  simp only [element,hc,map_mul,Complex.conj_ofReal]
  ring

end Channel
end StrictPolya
end
end

/-! ## Commutator magnitude as a sum of translation expenses -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
variable (L : Channel d n)

variable (hs : MeasurableSet Ω)
local notation "U" => LinearIsometry.toContinuousLinearMap (inclusion hs n)
local notation "V" => LinearIsometry.toContinuousLinearMap (domainFourierIsometry hs)

variable (f : C(K,ℂ)) (i j : Index n)
local notation "M" => pairedFiniteBlockEntry (L.lift K f) i j
local notation "m" => element L (Multipliers.extend f) i j

theorem kernel_right {A : ScalarOp d} {k : Kernel d} (h : HasKernel A k) :
    HasKernel (A * M) (fun ξ η => k ξ η * m η) := by
  obtain ⟨r,hr,hv,he⟩ := h
  refine ⟨fun ξ => adjoint M (r ξ),(adjoint M).continuous.comp_aestronglyMeasurable hr,?_,?_⟩
  · intro v
    filter_upwards [hv (M v)] with ξ hx
    rw [mul_apply_eq_comp,hx,adjoint_inner_left]
  · intro ξ
    filter_upwards [he ξ,L.entry_star f i j (r ξ)] with η h₁ h₂
    rw [h₂,h₁,map_mul,mul_comm]

theorem kernel_left {A : ScalarOp d} {k : Kernel d} (h : HasKernel A k) :
    HasKernel (M * A) (fun ξ η => m ξ * k ξ η) := by
  obtain ⟨r,hr,hv,he⟩ := h
  have hm : Measurable (fun ξ => conj (m ξ)) :=
    Complex.continuous_conj.measurable.comp (L.element_meas f i j)
  refine ⟨fun ξ => conj (m ξ) • r ξ,hm.aestronglyMeasurable.smul hr,?_,?_⟩
  · intro v
    filter_upwards [hv v,L.entry_apply f i j (A v)] with ξ hx hi
    rw [mul_apply_eq_comp,hi,hx,inner_smul_left,starRingEnd_self_apply]
  · intro ξ
    filter_upwards [he ξ,Lp.coeFn_smul (conj (m ξ)) (r ξ)] with η h₁ h₂
    rw [h₂,Pi.smul_apply,smul_eq_mul,h₁,map_mul]

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem kernel :
    HasKernel (pairedFiniteBlockEntry (Defect.comm (inclusion hs n) (L.lift K f)) i j)
      (fun ξ η => domainFourierIndicator Ω (ξ-η) * (m η - m ξ)) := by
  rw [comm_entry]
  apply ((L.kernel_right f i j (HasKernel.projection hs)).sub
    (L.kernel_left f i j (HasKernel.projection hs))).congr
  intro ξ η
  ring

theorem entry_energy :
    Defect.energy (pairedFiniteBlockEntry (Defect.comm (inclusion hs n) (L.lift K f)) i j) =
      Translation.expense Ω m := by
  have hf : volume Ω < ⊤ := lt_top_iff_ne_top.mpr (isFiniteMeasure_restrict.mp inferInstance)
  have h₀ := (domainFourierIndicator_continuous hs hf).measurable
  have hm := L.element_meas f i j
  rw [Defect.energy,(L.kernel hs f i j).displacement_energy
    (entry_finite (L.lift_localized hs f).comm_finite _ _) (by
      exact (h₀.comp (measurable_fst.sub measurable_snd)).mul
        ((hm.comp measurable_snd).sub (hm.comp measurable_fst)))]
  apply integral_congr_ae
  filter_upwards with v
  simp only [sub_sub_cancel,norm_mul,mul_pow,norm_sub_rev (m (_-v))]
  rw [integral_const_mul]
  rfl

theorem magnitude_sq : L.magnitude hs f ^ 2 =
    ∑ j, ∑ i, Translation.expense Ω (L.element (Multipliers.extend f) i j) := by
  rw [magnitude,Defect.hs_sq,energy_sum (L.lift_localized hs f).comm_finite]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => L.entry_energy hs f i j

end Channel
end StrictPolya
end
end

/-! ## Difference estimate for a single row of the ordered rotation -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

def steps (i : Index n) : Finset (Fin n) := i.elim Finset.univ Finset.Iic

theorem increment (m : Masks d n) (ξ η : Ambient d) (i : Index n) (j : Fin n) :
    |m.rotationIncrement ξ η j i i| ≤
      if j ∈ steps i then (m.θ j ξ - m.θ j η)^2/2 else 0 := by
  have hj : j.val + 1 ≤ n := j.isLt
  by_cases he : i = some j
  · subst i
    have ht : j ∈ steps (some j) := Finset.mem_Iic.mpr le_rfl
    simp only [Masks.rotationIncrement,m.outgoing_zero ξ hj j (lt_add_one _),
      m.outgoing_zero η hj j (lt_add_one _),sub_self,mul_zero,
      ite_true,zero_add,ite_eq_left ht,mul_one]
    exact cos_sub_one_bound _
  have hb : |m.outgoing ξ (j.val+1) i * m.outgoing η (j.val+1) i| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (m.outgoing_bound η hj i)).trans
      (m.outgoing_bound ξ hj i)
  simp only [Masks.rotationIncrement,ite_eq_right he,mul_zero,zero_mul,
    sub_self,zero_add,add_zero]
  rw [abs_mul]
  split
  · exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (cos_sub_one_bound _)
  next h =>
    cases i with
    | none => exact False.elim (h (Finset.mem_univ _))
    | some a =>
      have ha : a < j := lt_of_not_ge (mt Finset.mem_Iic.mpr h)
      rw [m.outgoing_zero ξ hj a (by omega),zero_mul,abs_zero,mul_zero]

theorem angle (j : Fin (4*d)) (ξ η : Ambient d) :
    |(masks d).θ j ξ - (masks d).θ j η| ≤ turnRate * |ξ (axis j)-η (axis j)| := by
  have he : |signedCoord j ξ - signedCoord j η| = |ξ (axis j) - η (axis j)| := by
    rw [signedCoord,signedCoord,← mul_sub,abs_mul,sign_abs,one_mul]
  rw [← he]
  by_cases h : firstList j = true
  · exact angle_lipschitz h ξ η
  have hh (x : Ambient d) :
      (masks d).θ j x = ramp (signedCoord j x - lowerEdge (axis j) - 0.000001) := by
    change maskTheta _ _ _ = _
    rw [maskTheta,ite_eq_right h,min_eq_left (clipUnit_bounds _).2]
    rfl
  rw [hh,hh]
  apply (ramp_lipschitz _ _).trans
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]

def dot (L : Channel d n) (ξ η : Ambient d) : ℝ := ∑ j, L.row j ξ * L.row j η

def oscillation (i : Index (4*d)) (ξ η : Ambient d) :=
  ∑ j ∈ steps i, turnRate ^ 2 * (ξ (axis j)-η (axis j))^2

theorem osc_nonneg (i : Index (4*d)) (ξ η : Ambient d) : 0 ≤ oscillation i ξ η :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem dot_bound (i : Index (4*d)) (out : Bool) (ξ η : Ambient d) :
    2 * (1 - (side i out).dot ξ η) ≤ oscillation i ξ η := by
  cases out with
  | false =>
    have he : (side i false).dot ξ η = 1 := by
      change (∑ j : Index (4*d), (if j = none then (1:ℝ) else 0) * (if j = none then 1 else 0)) = _
      simp
    rw [he,sub_self,mul_zero]
    exact osc_nonneg _ _ _
  | true =>
    have he : (side i true).dot ξ η = rotationProduct (masks d).system ξ η i i := rfl
    rw [he,← neg_sub,← show _ = rotationProduct (masks d).system ξ η i i - 1 by
      simpa only [ite_true] using (masks d).telescope ξ η i i]
    rw [← Finset.sum_neg_distrib,Finset.mul_sum,oscillation,
      ← Finset.univ_inter (steps i),← Finset.filter_mem_eq_inter,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j _
    apply le_trans (mul_le_mul_of_nonneg_left (neg_le_abs _)
      (by norm_num : (0:ℝ) ≤ 2))
    apply le_trans (mul_le_mul_of_nonneg_left (increment _ _ _ _ _) (by norm_num))
    split
    · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (angle j ξ η) 2).trans_eq
        (by rw [mul_pow,sq_abs])
    · rw [mul_zero]

end Channel
end StrictPolya
end
end

/-! ## Exact distances of scalar multiples of real rank-one projections -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

variable (L : Channel d n) (f : Ambient d → ℂ)

theorem row_distance (ξ η : Ambient d) :
    ∑ j, (L.row j ξ - L.row j η)^2 = 2 * (1 - L.dot ξ η) := by
  simp only [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, L.norm, dot]
  ring

theorem dot_abs (ξ η : Ambient d) : |L.dot ξ η| ≤ 1 := by
  apply abs_le.mpr
  have ht : 0 ≤ ∑ j, (L.row j ξ - L.row j η)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [row_distance] at ht
  have hu : 0 ≤ ∑ j, (L.row j ξ + L.row j η)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [add_sq,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,L.norm] at hu
  unfold dot at *
  constructor <;> linarith

theorem norm_element (ξ : Ambient d) (i j : Index n) :
    ‖L.element f i j ξ‖^2 = ‖f ξ‖^2 * (L.row i ξ)^2 * (L.row j ξ)^2 := by
  simp only [element,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem sum_mass (ξ : Ambient d) : ∑ j, ∑ i, ‖L.element f i j ξ‖^2 = ‖f ξ‖^2 := by
  simp only [norm_element,← Finset.sum_mul,← Finset.mul_sum,L.norm,mul_one]

theorem cross_element (ξ η : Ambient d) (i j : Index n) :
    (⟪L.element f i j ξ,L.element f i j η⟫_ℂ).re =
      (⟪f ξ,f η⟫_ℂ).re * (L.row i ξ * L.row i η) * (L.row j ξ * L.row j η) := by
  simp only [element,RCLike.inner_apply,map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem sum_cross (ξ η : Ambient d) :
    ∑ j, ∑ i, (⟪L.element f i j ξ,L.element f i j η⟫_ℂ).re =
      (⟪f ξ,f η⟫_ℂ).re * (L.dot ξ η)^2 := by
  simp only [cross_element,← Finset.sum_mul,← Finset.mul_sum,dot,sq]
  ring

theorem distance (ξ η : Ambient d) :
    ∑ j, ∑ i, ‖L.element f i j ξ - L.element f i j η‖^2 =
      ‖f ξ - f η‖^2 + 2 * (⟪f ξ,f η⟫_ℂ).re * (1-(L.dot ξ η)^2) := by
  simp only [norm_sub_sq (𝕜:=ℂ), RCLike.re_to_complex, Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,sum_mass,sum_cross]
  ring

theorem distance_le (i : Index (4*d)) (out : Bool) (ξ η : Ambient d) :
    ∑ l, ∑ j, ‖(side i out).element f j l ξ - (side i out).element f j l η‖^2 ≤
      ‖f ξ-f η‖^2 + 2 * (‖f ξ‖ * ‖f η‖) * oscillation i ξ η := by
  rw [distance]
  have h := (side i out).dot_abs ξ η
  have hc := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) (f ξ) (f η))
  apply add_le_add_right
  apply mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) _ _ (by positivity)
  · exact le_trans (by nlinarith [sq_nonneg ((side i out).dot ξ η - 1)])
      (dot_bound i out ξ η)
  · exact sub_nonneg.mpr (by rw [← sq_abs];exact pow_le_one₀ (abs_nonneg _) h)

end Channel
end StrictPolya
end
end

/-! ## Lipschitz estimates for the rotating row and its matrix elements -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

variable (i : Index (4*d)) (out : Bool)

theorem oscillation_le (ξ η : Ambient d) :
    oscillation i ξ η ≤ ((steps i).card * turnRate^2) * ‖ξ-η‖^2 := by
  have h (j : Fin d) : (ξ j - η j)^2 ≤ ‖ξ-η‖^2 := by
    have h := PiLp.norm_apply_le (ξ-η) j
    rw [PiLp.sub_apply,Real.norm_eq_abs] at h
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  apply le_trans (b:=∑ _ ∈ steps i,turnRate^2 * ‖ξ-η‖^2)
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (sq_nonneg _)
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]

theorem lip (j : Index (4*d)) :
    LocallyLipschitz (fun ξ => ((side i out).row j ξ : ℂ)) := by
  have hL : LipschitzWith ⟨√((steps i).card * turnRate^2),sqrt_nonneg _⟩
      ((side i out).row j).val := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro ξ η
    rw [Real.norm_eq_abs]
    apply le_of_sq_le_sq _ (by positivity)
    change |_ - _|^2 ≤ (√((steps i).card * turnRate^2) * ‖ξ-η‖)^2
    rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
    have he : ((side i out).row j ξ - (side i out).row j η)^2 ≤
        ∑ l, ((side i out).row l ξ - (side i out).row l η)^2 :=
      Finset.single_le_sum (f:=fun l => ((side i out).row l ξ - (side i out).row l η)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [row_distance] at he
    exact he.trans ((dot_bound i out ξ η).trans (oscillation_le i ξ η))
  exact Complex.ofRealLI.lipschitzWith.locallyLipschitz.comp hL.locallyLipschitz

theorem elem_regular {f : Ambient d → ℂ} (hf : Regular f) (j l : Index (4*d)) :
    Regular ((side i out).element f j l) := by
  exact ⟨Early.lip_mul_complex (Early.lip_mul_complex hf.lip (lip i out j)) (lip i out l),
    (hf.supp.mul_right (f':=fun ξ => ((side i out).row j ξ : ℂ))).mul_right
      (f':=fun ξ => ((side i out).row l ξ : ℂ))⟩

def speed (i : Index (4*d)) (l : Fin d) :=
  ∑ j ∈ steps i, turnRate ^ 2 * ((coordinate l) (axis j))^2

theorem speed_sum : ∑ l, speed i l = (steps i).card * turnRate^2 := by
  unfold speed
  rw [Finset.sum_comm]
  have he (j : Fin (4*d)) : ∑ l, turnRate^2 * ((coordinate l) (axis j))^2 = turnRate^2 := by
    simp [coordinate,EuclideanSpace.single,PiLp.single_apply]
  simp_rw [he]
  rw [Finset.sum_const,nsmul_eq_mul]

theorem osc_line (ξ : Ambient d) (t : ℝ) (l : Fin d) :
    oscillation i (ξ+t • coordinate l) ξ = speed i l * t^2 := by
  rw [oscillation,speed,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [PiLp.add_apply,PiLp.smul_apply,add_sub_cancel_left,smul_eq_mul]
  ring

end Channel
end StrictPolya
end
end

/-! ## Directional energy of the matrix formed from a scalar and a rotating row -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

variable (i : Index (4*d)) (out : Bool) {f : Ambient d → ℂ}

def quotient (f : Ambient d → ℂ) (ξ : Ambient d) (a : Fin d) (t : ℝ) :=
  ‖t⁻¹ • (f (ξ+t • coordinate a) - f ξ)‖^2

theorem lim_quotient (h : DifferentiableAt ℝ f ξ) (a : Fin d) :
    Tendsto (quotient f ξ a) (𝓝[>] 0) (𝓝 (‖partialD f a ξ‖^2)) :=
  (h.hasFDerivAt.hasLineDerivAt (coordinate a)).tendsto_slope_zero_right.norm.pow 2

theorem quotient_le (f : Ambient d → ℂ) (ξ : Ambient d) (a : Fin d) {t : ℝ} (ht : 0 < t) :
    ∑ l, ∑ j, quotient ((side i out).element f j l) ξ a t ≤
      quotient f ξ a t + 2 * (‖f (ξ+t • coordinate a)‖ * ‖f ξ‖) * speed i a := by
  simp only [quotient,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (distance_le f i out (ξ+t • coordinate a) ξ) (sq_nonneg _))
  rw [osc_line,mul_add]
  exact le_of_eq (by field_simp)

theorem partial_le (hf : DifferentiableAt ℝ f ξ)
    (he : ∀ j l, DifferentiableAt ℝ ((side i out).element f j l) ξ) (a : Fin d) :
    ∑ l, ∑ j, ‖partialD ((side i out).element f j l) a ξ‖^2 ≤
      ‖partialD f a ξ‖^2 + 2 * (‖f ξ‖ * ‖f ξ‖) * speed i a := by
  have h1 := tendsto_finsetSum Finset.univ fun l _ =>
    tendsto_finsetSum Finset.univ fun j _ => lim_quotient (he j l) a
  have h2 : Tendsto (fun t : ℝ => ξ + t • coordinate a) (𝓝[>] 0) (𝓝 ξ) := by
    simpa using (tendsto_const_nhds (x:=ξ) |>.add
      ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)) |>.smul (tendsto_const_nhds (x:=coordinate a))))
  have h3 := (lim_quotient hf a).add (tendsto_const_nhds (x:=(2:ℝ)) |>.mul
    ((hf.continuousAt.tendsto.comp h2).norm.mul (tendsto_const_nhds (x:=‖f ξ‖))) |>.mul
      (tendsto_const_nhds (x:=speed i a)))
  exact le_of_tendsto_of_tendsto h1 h3 (eventually_mem_nhdsWithin.mono
    fun _ ht => quotient_le i out f ξ a ht)


def rotation (i : Index (4*d)) : ℝ := 2 * (steps i).card * turnRate^2

theorem grad_ae (hf : Regular f) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d,
      ∑ l, ∑ j, gradMass ((side i out).element f j l) ξ ≤
        gradMass f ξ + rotation i * ‖f ξ‖^2 := by
  have he : ∀ᵐ ξ, ∀ j l, DifferentiableAt ℝ ((side i out).element f j l) ξ :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun l => (elem_regular i out hf j l).diff
  apply Measure.ae_smul_measure
  filter_upwards [hf.diff,he] with ξ hξ hd
  unfold gradMass
  conv_lhs =>
    arg 2
    ext l
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply le_trans (Finset.sum_le_sum fun a _ => partial_le i out hξ hd a)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,speed_sum,rotation]
  exact le_of_eq (by ring)


end Channel
end StrictPolya
end
end

/-! ## Contraction of the scaled resolvent difference -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

variable {Δ : ℝ} {z : ℂ} {f : C(K,ℂ)}
open Multipliers

theorem transform_sub {u v : ℂ} (hΔ : 0 < Δ) (hz : Δ ≤ ‖z‖)
    (hu : Δ ≤ ‖z-u‖) (hv : Δ ≤ ‖z-v‖) :
    ‖transform z Δ u - transform z Δ v‖ ≤ ‖u-v‖ := by
  have hz' := norm_pos_iff.mp (hΔ.trans_le hz)
  have hu' := norm_pos_iff.mp (hΔ.trans_le hu)
  have hv' := norm_pos_iff.mp (hΔ.trans_le hv)
  have he : transform z Δ u - transform z Δ v =
      (↑(Δ^2):ℂ) * (u-v) / ((z-u)*(z-v)) := by
    unfold transform
    field_simp
    ring
  rw [he,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    div_le_iff₀ (by positivity),mul_comm, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hu hv hΔ.le (norm_nonneg _)) (norm_nonneg _)

namespace Separated
variable (h : Separated Δ f) (hz : 0.9988 ≤ z.re) (hi : 0 < z.im)

include hz h in
theorem norm_le (ξ : Ambient d) :
    ‖extend (h.second hi) ξ‖ ≤ ‖extend f ξ‖ := by
  have hv := h.small.trans (hz.trans (Complex.re_le_norm z))
  have he := transform_sub h.pos hv (h.dist hz hi.le ξ) (v:=0) (by simpa)
  rw [h.second_apply]
  simpa only [show transform z Δ 0 = 0 by simp [transform],sub_zero] using he

include hz h in
theorem contraction (ξ η : Ambient d) :
    ‖extend (h.second hi) ξ - extend (h.second hi) η‖ ≤ ‖extend f ξ - extend f η‖ := by
  rw [h.second_apply,h.second_apply]
  exact transform_sub h.pos (h.small.trans (hz.trans (Complex.re_le_norm z)))
    (h.dist hz hi.le ξ) (h.dist hz hi.le η)

include hz h in
theorem regular (hf : Regular (extend f)) : Regular (extend (h.second hi)) := by
  constructor
  · intro x
    obtain ⟨C,s,hs,hc⟩ := hf.lip x
    refine ⟨C,s,hs,LipschitzOnWith.of_dist_le_mul fun ξ hξ η hη => ?_⟩
    apply le_trans _ (hc.dist_le_mul ξ hξ η hη)
    rw [dist_eq_norm,dist_eq_norm]
    exact h.contraction hz hi ξ η
  · apply hf.supp.mono
    intro ξ hξ he
    exact hξ (norm_le_zero_iff.mp ((h.norm_le hz hi ξ).trans_eq (by rw [he,norm_zero])))

include hz h in
theorem grad (hf : Regular (extend f)) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d, gradMass (extend (h.second hi)) ξ ≤ gradMass (extend f) ξ := by
  apply Measure.ae_smul_measure
  filter_upwards [hf.diff,(h.regular hz hi hf).diff] with ξ hξ hg
  refine Finset.sum_le_sum fun a _ => le_of_tendsto_of_tendsto (lim_quotient hg a)
    (lim_quotient hξ a) (Eventually.of_forall fun t => ?_)
  simp only [quotient,norm_smul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (h.contraction hz hi _ _) (norm_nonneg _)) _

end Separated

end Channel
end StrictPolya
end
end

/-! ## Summing the scalar translation costs of a matrix of symbols -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames

def energy (f : Ambient d → ℂ) (c : ℝ) (ξ : Ambient d) :=
  gradMass f ξ + c * ‖f ξ‖^2

theorem energy_int {f : Ambient d → ℂ} (hf : Regular f) (c : ℝ) :
    Integrable (energy f c) (angularFrequencyMeasure d) :=
  hf.grad_int.add ((hf.int_sq.smul_measure ENNReal.ofReal_ne_top).const_mul c)

variable (i : Index (4*d)) (out : Bool) {f : Ambient d → ℂ}

def total (f : Ambient d → ℂ) := ∫ ξ, ‖f ξ‖^2 ∂angularFrequencyMeasure d

theorem mass_sum (hf : Regular f) :
    ∑ l, ∑ j, total ((side i out).element f j l) = total f := by
  let m := (side i out).element f
  have hm (l j) : Integrable (fun ξ => ‖m j l ξ‖^2) (angularFrequencyMeasure d) :=
    (elem_regular i out hf j l).int_sq.smul_measure ENNReal.ofReal_ne_top
  unfold total
  symm
  conv_lhs =>
    arg 2
    ext ξ
    rw [← (side i out).sum_mass f]
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun j _ => hm l j))]
  exact Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun j _ => hm l j

theorem grad_sum (hf : Regular f) {c : ℝ} (hc : rotation i ≤ c) :
    (∑ l, ∑ j, ∫ ξ, gradMass ((side i out).element f j l) ξ ∂angularFrequencyMeasure d) ≤
      ∫ ξ, energy f c ξ ∂angularFrequencyMeasure d := by
  let m := (side i out).element f
  have hm (l j) := (elem_regular i out hf j l).grad_int
  have hn (l) := integrable_finsetSum Finset.univ fun j _ => hm l j
  have he := integral_mono_ae (integrable_finsetSum Finset.univ fun l _ => hn l)
    (energy_int hf c) ((grad_ae i out hf).mono fun ξ hξ =>
      hξ.trans (add_le_add_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) _))
  rw [integral_finsetSum _ (fun l _ => hn l)] at he
  simp_rw [fun l => integral_finsetSum Finset.univ (fun j _ => hm l j)] at he
  exact he

theorem energy_step {g : C(K,ℂ)} {Δ : ℝ} {z : ℂ} (h : Separated Δ g)
    (hz : 0.9988 ≤ z.re) (hi : 0 < z.im) (hf : Regular (extend g)) {c : ℝ} (hc : 0 ≤ c) :
    (∫ ξ, energy (extend (h.second hi)) c ξ ∂angularFrequencyMeasure d) ≤
      ∫ ξ, energy (extend g) c ξ ∂angularFrequencyMeasure d := by
  refine integral_mono_ae (energy_int (h.regular hz hi hf) c) (energy_int hf c) ?_
  exact (h.grad hz hi hf).mono fun ξ hξ => add_le_add hξ
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.norm_le hz hi ξ) 2) hc)

end Channel
end StrictPolya
end
end

/-! ## Spectral curvature charged to the scalar energies -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames Defect
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
  (i : Index (4*d)) (out : Bool) {f : C(K,ℂ)} {c : ℝ}

include hd hf in
theorem magnitude_bound (h : Regular (extend f)) (hc : rotation i ≤ c)
    (a : ℝ) (ha : 0 < a) :
    Expected (law d) (fun U => ((side i out).magnitude (measurable hs U) f)^2)
      (bill Ω a (total (extend f)) (∫ ξ, energy (extend f) c ξ ∂angularFrequencyMeasure d)) := by
  let m := (side i out).element (extend f)
  let M (j l) := total (m j l)
  let D (j l) := ∫ ξ, gradMass (m j l) ξ ∂angularFrequencyMeasure d
  let e (j l) (U : Frame d) := expense (domain U Ω) (m j l)
  have hb (j l) : Expected (law d) (e j l) (bill Ω a (M j l) (D j l)) :=
    Expected.of_integral ((elem_regular i out h j l).expense_int hs hf)
      ((elem_regular i out h j l).expense_le hd hs hf ha)
  have hl := Expected.sum Finset.univ (fun l U => ∑ j, e j l U)
    (fun l => ∑ j, bill Ω a (M j l) (D j l)) fun l _ =>
      Expected.sum Finset.univ (fun j => e j l) (fun j => bill Ω a (M j l) (D j l))
        fun j _ => hb j l
  simp only [bill_sum] at hl
  refine (hl.le (bill_mono Ω a (mass_sum i out h).le (grad_sum i out h hc))).mono ?_
  intro U
  let := finite_domain hs hf U
  exact ((side i out).magnitude_sq (measurable hs U) f).le

include hd hf in
theorem curvature_budget {z : ℂ} {Δ p : ℝ} (h : Separated Δ f) (hc : rotation i ≤ c)
    (hz : 0.9988 ≤ z.re) (hi : 0 < z.im) (hp : 0 ≤ p) (hr : Regular (extend f)) :
    Budget Ω (fun U => p * ‖Defect.curvature ((side i out).localized (measurable hs U) K)
      ((side i out).lift K f) z‖) (p * (3 / (2*Δ^4))) (total (extend f))
      (∫ ξ, energy (extend f) c ξ ∂angularFrequencyMeasure d)
      (total (extend (h.second hi))) := by
  refine Budget.of_sq
    (X:=fun U => (side i out).magnitude (measurable hs U) f)
    (Y:=fun U => (side i out).magnitude (measurable hs U) (h.second hi))
    (by positivity) ?_ (magnitude_bound hd hs hf i out hr hc) ?_
  · intro U
    let := finite_domain hs hf U
    exact (mul_le_mul_of_nonneg_left
      ((side i out).bound (measurable hs U) h hz hi) hp).trans_eq (by ring)
  · intro a ha
    exact (magnitude_bound hd hs hf i out (h.regular hz hi hr) hc a ha).le
      (bill_mono _ _ le_rfl (energy_step h hz hi hr ((by unfold rotation; positivity :
        0 ≤ rotation i).trans hc)))

end Channel
end StrictPolya
end
end

/-! ## Charging the two concrete sides of each contour -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames Defect Average
open StrictPolya.Random (Sample line)
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
  (i : Index (4*d)) {r y θ : ℝ}


def baseCost (i : Index (4*d)) (θ : ℝ) :=
  density (height i) θ * (3 / (2*(separation i θ)^4))

theorem baseCost_nonneg (i : Index (4*d)) (θ : ℝ) : 0 ≤ baseCost i θ :=
  mul_nonneg (density_nonneg _ _) (by positivity)

def snapshot (out : Bool) (θ : ℝ) (ω : Sample d) :=
  scalar (line hd i ω) out (deformedArc (height i) θ)

def transformed (out : Bool) (θ : ℝ) (z : ℂ) (ω : Sample d) :=
  transform z (separation i θ) ∘ snapshot hd i out θ ω

include hf in
theorem fee_budget (out : Bool) (hr : r ∈ Level.small) (hy : y ∈ Level.band)
    (ht : θ ∈ Ioo (0:ℝ) π) (ω : Sample d) {c : ℝ} (hc : rotation i ≤ c)
    (h : Regular (snapshot hd i out θ ω)) :
    Budget Ω (fun U => fee hd i out (side i out) (measurable hs U) r y θ ω)
      (baseCost i θ) (total (snapshot hd i out θ ω))
      (∫ ξ, energy (snapshot hd i out θ ω) c ξ ∂angularFrequencyMeasure d)
      (total (transformed hd i out θ (edge y r) ω)) := by
  let p := line hd i ω
  let f := (data p out).value (deformedArc (height i) θ)
  have hg : Separated (separation i θ) f := separated p out ht
  have he : extend f = snapshot hd i out θ ω :=
    funext (extend_data p out (regular p (ellipse_mem _ (Ioo_subset_Icc_self ht))))
  have hi := Defect.edge_upper y hr.1
  have hz : 0.9988 ≤ (edge y r).re := Level.lower_edge hy hr.2
  have he' : extend (hg.second hi) = transformed hd i out θ (edge y r) ω := by
    funext ξ
    rw [hg.second_apply,he]
    rfl
  rw [← he',← he]
  exact curvature_budget hd hs hf i out hg hc hz hi (density_nonneg _ _) (he.symm ▸ h)

include hf in
theorem cost_cont (U : Frame d) (hr : r ∈ Level.small) (hy : y ∈ Level.band)
    (ht : θ ∈ Ioo (0:ℝ) π) :
    Continuous (rowFee hd (measurable hs U) i r y θ) := by
  have := finite_domain hs hf U
  exact (row_account hd _ i hr).1.on_sample hy (Ioo_subset_Icc_self ht)

theorem charge_pos (U : Frame d) (r y θ : ℝ) (ω : Sample d) :
    0 ≤ rowFee hd (measurable hs U) i r y θ ω := by
  simp only [rowFee,Finset.sum_apply]
  exact Finset.sum_nonneg fun _ _ => fee_nonneg ..

theorem row_eq (U : Frame d) (r y θ : ℝ) (ω : Sample d) :
    rowFee hd (measurable hs U) i r y θ ω =
      ∑ out : Bool, fee hd i out (side i out) (measurable hs U) r y θ ω := by
  simp only [rowFee,Finset.sum_apply]

end Channel
end StrictPolya
end
end

/-! ## Common translation bound outside the early rows -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames Defect Average
open StrictPolya.Random (Sample line)
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
  (i : Index (4*d)) {r y θ : ℝ}

variable (hi : ¬early i) (hr : r ∈ Level.small) (hy : y ∈ Level.band)
  (ht : θ ∈ Ioo (0:ℝ) π)

theorem rotation_late : rotation i ≤ 16*(d:ℝ)*(π/(2*0.09))^2 := by
  have hh := Finset.card_le_univ (steps i)
  rw [Fintype.card_fin] at hh
  unfold rotation turnRate
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (by omega : 2 * (steps i).card ≤ 16*d)

include hr hy ht in
theorem transformed_total (ω : Sample d) (out : Bool)
    (h : Regular (snapshot hd i out θ ω)) :
    total (transformed hd i out θ (edge y r) ω) ≤ total (snapshot hd i out θ ω) := by
  let p := line hd i ω
  have he : extend ((data p out).value (deformedArc (height i) θ)) = snapshot hd i out θ ω :=
    funext (extend_data p out (regular p (ellipse_mem _ (Ioo_subset_Icc_self ht))))
  have hz : 0.9988 ≤ (edge y r).re := Level.lower_edge hy hr.2
  have hg := separated p out ht
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (h.int_sq.smul_measure ENNReal.ofReal_ne_top) (ae_of_all _ fun ξ =>
      pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  have hl := hg.norm_le hz (Defect.edge_upper y hr.1) ξ
  rw [hg.second_apply,he] at hl
  exact hl

include hf hi hr hy ht in
theorem late_fee (ω : Sample d) (out : Bool) :
    Budget Ω (fun U => fee hd i out (side i out) (measurable hs U) r y θ ω)
      (baseCost i θ) (Late.budget d) ((d:ℝ) * Late.budget d * 5000000^2) (Late.budget d) := by
  have h := Late.regular hi ht (line hd i ω) out
  have hm := Late.mass hi ht (line hd i ω) out
  exact (fee_budget hd hs hf i out hr hy ht ω (rotation_late i) h).le
    (baseCost_nonneg _ _) hm (Late.grad hi ht _ _) ((transformed_total hd i hr hy ht ω out h).trans hm)

include hf hi hr hy ht in
theorem late_sample (ω : Sample d) :
    Budget Ω (fun U => rowFee hd (measurable hs U) i r y θ ω)
      (baseCost i θ) (2 * Late.budget d) (2*((d:ℝ) * Late.budget d * 5000000^2))
      (2 * Late.budget d) := by
  have h := Budget.sum Finset.univ (C:=baseCost i θ)
    (f:=fun out U => fee hd i out (side i out) (measurable hs U) r y θ ω)
    (M:=fun _ => Late.budget d) (D:=fun _ => (d:ℝ) * Late.budget d * 5000000^2)
    (R:=fun _ => Late.budget d) (Ω:=Ω) (fun out _ => late_fee hd hs hf i hi hr hy ht ω out)
  simp_rw [row_eq hd hs]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
    using h

def lateCharge (d : ℕ) : ℝ := 2 * 10^50 * 0.70 ^ earlyLength d

include hf hi hr hy ht in
theorem late_price :
    Expected (law d) (fun U => cost hd hs U i r y θ)
      (baseCost i θ * (lateCharge d * heatLoss Ω (1/4)) * 100000000) := by
  have h := Budget.average (q:=fun U => rowFee hd (measurable hs U) i r y θ)
    (fun U => cost_cont hd hs hf _ U hr hy ht) (fun U ω => charge_pos hd hs i U r y θ ω)
    (integrable_const (2*Late.budget d)) (integrable_const (2*((d:ℝ)*Late.budget d*5000000^2)))
    (integrable_const (2*Late.budget d)) (Ω:=Ω) (C:=baseCost i θ) (μ:=Random.law d)
    (fun ω => late_sample hd hs hf i hi hr hy ht ω)
  simp only [integral_const,probReal_univ,one_smul] at h
  apply Budget.common (by omega) hs hf (baseCost_nonneg _ _) (by unfold lateCharge; positivity)
  apply h.le (baseCost_nonneg _ _) <;> unfold Late.budget lateCharge <;> exact le_of_eq (by ring)

end Channel
end StrictPolya
end
end

/-! ## A uniform tail estimate for all late contours -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames Defect Average
open StrictPolya.Random (Sample line)
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
  (i : Index (4*d)) {r y θ : ℝ}

include hd in
theorem late_base (hi : ¬ early i) (ht : θ ∈ Ioo (0:ℝ) π) :
    baseCost i θ ≤ 1000000 * (d:ℝ)^12 := by
  have hp := deformedArc_kernel_le (height_bounds hd i) (Ioo_subset_Icc_self ht)
  have hs := Real.sin_pos_of_mem_Ioo ht
  have hc : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [baseCost,density,separation_late hi,lateCoefficient]
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp pi_pos.le)
    (by positivity))
  calc
    _ = 1500000 * sin θ ^ 2 / π * (d:ℝ)^12 := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ pi_pos]
      nlinarith [sin_sq_add_cos_sq θ,sq_nonneg (cos θ),pi_gt_three]

include hd in
theorem miss_tail : (0.70:ℝ) ^ earlyLength d ≤ ((d:ℝ)^25)⁻¹ := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hp : 0 < (d:ℝ) := by linarith
  have he : (0.70:ℝ) ≤ Real.exp (-0.30) := by linarith [add_one_le_exp (-0.30)]
  apply (pow_le_pow_left₀ (by norm_num) he (earlyLength d)).trans
  rw [← exp_natCast_mul]
  calc
    _ ≤ Real.exp (-((25:ℕ) * Real.log d)) := exp_le_exp.mpr (by
      unfold earlyLength
      push_cast
      linarith [Nat.le_ceil (300 * Real.log (d:ℝ)),log_nonneg hd'])
    _ = _ := by rw [exp_neg,exp_natCast_mul,exp_log hp]

include hd in
theorem late_constant :
    (5*(d:ℝ)) * (1000000*(d:ℝ)^12 * lateCharge d * 100000000) ≤ 10^(-9:ℤ) := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have hh := pow_le_pow_left₀ (by norm_num) hd' 12
  unfold lateCharge
  refine le_trans (b:=5*(d:ℝ) *
    (1000000*(d:ℝ)^12 * (2 * 10^50 * ((d:ℝ)^25)⁻¹) * 100000000)) ?_ ?_
  · gcongr
    exact miss_tail hd
  rw [zpow_neg,zpow_ofNat]
  field_simp
  linarith

theorem index_card (s : Finset (Index (4*d))) (hd' : 0 < d) :
    (s.card:ℝ) ≤ 5*(d:ℝ) := by
  have hl := Finset.card_le_univ s
  rw [Fintype.card_option,Fintype.card_fin] at hl
  exact_mod_cast (by omega : s.card ≤ 5*d)

end Channel
end StrictPolya
end
end

/-! ## Late Sum -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames Defect Average
open StrictPolya.Random (Sample line)
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
  (i : Index (4*d)) {r y θ : ℝ}

variable (s : Finset (Index (4*d))) (htail : ∀ i ∈ s, ¬early i)

include hf htail in
theorem late_total (hr : r ∈ Level.small) (hy : y ∈ Level.band) (ht : θ ∈ Ioo (0:ℝ) π) :
    Expected (law d) (fun U => ∑ i ∈ s, cost hd hs U i r y θ)
      (10^(-9:ℤ) * heatLoss Ω (1/4)) := by
  have hH := heatLoss_nonneg Ω (by norm_num : (0:ℝ) ≤ 1/4)
  have hq : 0 ≤ lateCharge d := by unfold lateCharge; positivity
  apply (Expected.sum s (fun i U => cost hd hs U i r y θ)
    (fun i => baseCost i θ * (lateCharge d * heatLoss Ω (1/4)) * 100000000)
    (fun i hi => late_price hd hs hf i (htail i hi) hr hy ht)).le
  apply le_trans (b:=∑ _ ∈ s, 1000000*(d:ℝ)^12 * (lateCharge d * heatLoss Ω (1/4)) * 100000000)
  · refine Finset.sum_le_sum fun i hi => ?_
    gcongr
    exact late_base hd i (htail i hi) ht
  rw [Finset.sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (index_card s (by omega)) (by positivity))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (late_constant hd) hH)

include hf htail in
theorem late_sum :
    Expected (law d) (fun U => |∑ i ∈ s, dev hd hs U i|)
      (10^(-9:ℤ) * heatLoss Ω (1/4)) := by
  let c := 10^(-9:ℤ) * heatLoss Ω (1/4)
  apply (grouping hd hs hf s (c:=fun _ => c)
    (integrableOn_const (measure_Icc_lt_top.ne)) (fun _ hr _ hy _ ht =>
      late_total hd hs hf s htail hr hy ht)).le
  rw [setIntegral_const,Level.Angles,Real.volume_real_Icc,sub_zero,max_eq_left pi_pos.le,
    smul_eq_mul,← mul_assoc]
  have hp : Level.radius ^ 2 / 12 * π ≤ 1 := by
    norm_num [Level.radius,levelWidth]
    linarith [pi_lt_four]
  exact mul_le_of_le_one_left (mul_nonneg (by positivity) (heatLoss_nonneg _ (by norm_num))) hp

end Channel
end StrictPolya
end
end
