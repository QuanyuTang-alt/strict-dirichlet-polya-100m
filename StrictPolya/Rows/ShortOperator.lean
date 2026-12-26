/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Random.Correction
public import StrictPolya.Rows.Envelope
public import StrictPolya.Rows.FourierSeparated
public import StrictPolya.Rows.RampBounds
import Mathlib.Tactic

/-! # The short operator and its agreement with the retained off-diagonal kernel -/

/-! ## Bounds on the corrected sine pieces -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

variable {d : ℕ} {x y s t a b u v : ℝ} {k : Fin d} {z : Zone}

theorem gateFailure_bounds (k : Fin d) (ξ : Ambient d) :
    gateFailure k ξ ∈ Icc (0:ℝ) 1 := by
  unfold gateFailure
  split <;> simp

theorem gateClear_bounds (k : Fin d) (ξ : Ambient d) :
    gateClear k ξ ∈ Icc (0:ℝ) 1 := by
  unfold gateClear
  split <;> simp

theorem gate_weight (ha : a ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    (1-a)*u ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (sub_nonneg.mpr ha.2) hu.1,
    (mul_le_of_le_one_right (sub_nonneg.mpr ha.2) hu.2).trans (sub_le_self _ ha.1)⟩

theorem longSine_bound (ha : a ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 0.09) (ht : 0 ≤ t) :
    |longSine s t a u v| ≤ turnRate * (s+t) := by
  have hp : |turnRate*s| ≤ π/2 := by
    rw [abs_of_nonneg (mul_nonneg turnRate_pos.le hs.1),← turnRate_width]
    exact mul_le_mul_of_nonneg_left hs.2 turnRate_pos.le
  have h₁ : |(1-a)*u*sinc (turnRate*s) + a*(sinc (turnRate*s)-cos (turnRate*s))| ≤ 1 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul a,abs_of_nonneg (gate_weight ha hu).1,abs_of_nonneg ha.1]
    have h₁ := mul_le_of_le_one_right (gate_weight ha hu).1 (abs_sinc_le_one (turnRate*s))
    have h₂ := mul_le_of_le_one_right ha.1 (abs_sinc_sub_cos_le hp)
    linarith only [h₁,h₂,mul_le_of_le_one_right (sub_nonneg.mpr ha.2) hu.2]
  have h₂ : |a * v * cos (turnRate*s)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg ha.1 hv.1)]
    exact (mul_le_of_le_one_right (mul_nonneg ha.1 hv.1) (abs_cos_le_one _)).trans
      ((mul_le_of_le_one_right ha.1 hv.2).trans ha.2)
  unfold longSine
  rw [mul_assoc (turnRate*t) a v,mul_assoc (turnRate*t),mul_add turnRate s t]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul (turnRate*t),abs_of_nonneg (mul_nonneg turnRate_pos.le hs.1),
    abs_of_nonneg (mul_nonneg turnRate_pos.le ht)]
  exact add_le_add (mul_le_of_le_one_right (mul_nonneg turnRate_pos.le hs.1) h₁)
    (mul_le_of_le_one_right (mul_nonneg turnRate_pos.le ht) h₂)

theorem sine_cubic_bound (hp : |x| ≤ π/2) : |sin x - x*cos x| ≤ |x| := by
  rw [sin_sinc,← mul_sub,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_sub_cos_le hp)

theorem abs_mul_filter_le (x y : ℝ) (n : ℕ) :
    |x * triangleFilter shortRadius y ^ n| ≤ |x| := by
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
    (triangleFilter_bound shortRadius_pos y))

theorem abs_filter_le (x y : ℝ) : |x * triangleFilter shortRadius y| ≤ |x| := by
  simpa only [pow_one] using abs_mul_filter_le x y 1

theorem abs_phase (x y : ℝ) : |turnRate*(x-y)| = turnRate*|x-y| := by
  rw [abs_mul,abs_of_pos turnRate_pos]

theorem Zone.Hit.phase (h : z.Hit x y) : |turnRate*(x-y)| ≤ π/2 := by
  rw [abs_phase,← turnRate_width]
  exact mul_le_mul_of_nonneg_left h.dist turnRate_pos.le

theorem Zone.sinePart_bound (both : Bool) (k : Fin d) (ξ η : Ambient d) (hz : z.Hit x y)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |z.sinePart both k x y a b ξ η| ≤ 2*(turnRate*|x-y|) := by
  have h : |sineLaw x y a b * triangleFilter shortRadius (x-y)| ≤ 2*(turnRate*|x-y|) :=
    ((abs_filter_le _ _).trans (sineLaw_bound _ _ ha hb)).trans
      (by linarith only [mul_nonneg turnRate_pos.le (abs_nonneg (x-y))])
  cases both with
  | false => exact h
  | true =>
    cases z with
    | square =>
      have hs := sine_weights x y (gate_weight ha (gateFailure_bounds k η))
        (gate_weight hb (gateFailure_bounds k ξ))
      simp only [sinePart,ite_true,two_mul]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · exact ((abs_mul_filter_le _ _ 3).trans (sine_cubic_bound hz.phase)).trans_eq
          (abs_phase _ _)
      · apply (abs_filter_le _ _).trans
        rw [abs_mul,abs_phase,abs_of_nonneg hs.1]
        exact mul_le_of_le_one_right (mul_nonneg turnRate_pos.le (abs_nonneg _)) hs.2
    | lowLong =>
      simp only [sinePart,ite_true]
      apply (abs_filter_le _ _).trans
      apply (longSine_bound ha (gateFailure_bounds k η) (gateClear_bounds k η)
        ⟨hz.1.1,hz.1.2.trans (by norm_num)⟩ (neg_nonneg.mpr hz.2.2.le)).trans
      rw [← sub_eq_add_neg,abs_of_nonneg (sub_nonneg.mpr (hz.2.2.le.trans hz.1.1))]
      linarith only [mul_nonneg turnRate_pos.le (sub_nonneg.mpr (hz.2.2.le.trans hz.1.1))]
    | highLong =>
      have hx : 0.09 ≤ x := hz.1.1.le
      have hy : y ∈ Icc (0:ℝ) 0.09 := ⟨le_trans (by norm_num : (0:ℝ) ≤ 0.07525) hz.2.1,hz.2.2⟩
      simp only [sinePart,ite_true]
      apply (abs_filter_le _ _).trans
      apply (longSine_bound hb (gateFailure_bounds k ξ) (gateClear_bounds k ξ)
        ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩ (sub_nonneg.mpr hx)).trans
      rw [abs_of_nonneg (sub_nonneg.mpr (hy.2.trans hx))]
      linarith only [mul_nonneg turnRate_pos.le (sub_nonneg.mpr (hy.2.trans hx))]
    | _ => exact h

theorem filteredSine_bound (both : Bool) (k : Fin d) (ξ η : Ambient d)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |filteredSine both k x y a b ξ η| ≤ 2*(turnRate*|x-y|) := by
  unfold filteredSine
  by_cases he : ∃ z : Zone, z.Hit x y
  · obtain ⟨z,hz⟩ := he
    rw [Zone.collect_at hz]
    exact Zone.sinePart_bound both k ξ η hz ha hb
  · rw [Zone.collect_zero he,abs_zero]
    have := turnRate_pos
    positivity

end StrictPolya.Rows
end
end

/-! ## Pointwise errors of the first three triangle filters -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {x a p t : ℝ}

theorem tri_after_peak (hx : shortRadius ≤ x) (hx' : x ≤ 3*shortRadius) :
    tri shortRadius x = 2*shortRadius-x := by
  have hp := shortRadius_pos
  have h : x/shortRadius ∈ Set.Icc (1:ℝ) 3 :=
    ⟨(le_div_iff₀ hp).mpr (by simpa using hx),(div_le_iff₀ hp).mpr hx'⟩
  rw [tri,Triangle.wave_interval ⟨le_trans (by norm_num) h.1,h.2⟩,Triangle.piece_right h.1,
    mul_sub,mul_div_cancel₀ _ hp.ne',mul_comm]

theorem tri_before_peak (hx : x ≤ -shortRadius) (hx' : -3*shortRadius ≤ x) :
    tri shortRadius x = -2*shortRadius-x := by
  have hp := shortRadius_pos
  have h : x/shortRadius + 4 ∈ Set.Icc (1:ℝ) 3 := by
    have h₁ : -3 ≤ x/shortRadius := (le_div_iff₀ hp).mpr hx'
    have h₂ : x/shortRadius ≤ -1 := (div_le_iff₀ hp).mpr (by simpa using hx)
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have he : ((x/shortRadius + 4 : ℝ) : AddCircle (4:ℝ)) =
      ((x/shortRadius : ℝ) : AddCircle (4:ℝ)) := by
    rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  rw [tri,← he,Triangle.wave_interval ⟨le_trans (by norm_num) h.1,h.2⟩,Triangle.piece_right h.1,
    mul_sub,mul_add,mul_div_cancel₀ _ hp.ne']
  ring

theorem tri_error (hx : |x| ≤ 0.0165) :
    |x - tri shortRadius x| = 2*(max 0 (|x|-shortRadius)) := by
  by_cases h : |x| ≤ shortRadius
  · rw [tri_center shortRadius_pos h,sub_self,abs_zero,max_eq_left (sub_nonpos.mpr h),mul_zero]
  have h' := (lt_of_not_ge h).le
  have h₀ : |x| ≤ 3*shortRadius := hx.trans (by norm_num [shortRadius])
  rw [max_eq_right (sub_nonneg.mpr h')]
  rcases le_total 0 x with hl|hl
  · rw [abs_of_nonneg hl] at h' h₀
    rw [abs_of_nonneg hl,tri_after_peak h' h₀,abs_of_nonneg (by linarith only [h'])]
    ring
  · rw [abs_of_nonpos hl] at h' h₀
    rw [abs_of_nonpos hl,tri_before_peak (by linarith only [h']) (by linarith only [h₀]),
      abs_of_nonpos (by linarith only [h'])]
    ring

theorem filter_phase_error (hx : |x| ≤ 0.0165) :
    |turnRate*x| * |1-triangleFilter shortRadius x| =
      2*turnRate*(max 0 (|x|-shortRadius)) := by
  rw [← abs_mul,mul_assoc,mul_sub,mul_one,triangleFilter_mul shortRadius_pos,abs_mul,
    abs_of_pos turnRate_pos,tri_error hx]
  ring

theorem abs_one_sub_square (ht : |t| ≤ 1) : |1-t^2| ≤ 2*|1-t| := by
  rw [show 1-t^2 = (1+t)*(1-t) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((abs_add_le _ _).trans (by rw [abs_one]; linarith only [ht])) (abs_nonneg _)

theorem abs_one_sub_cube (ht : |t| ≤ 1) : |1-t^3| ≤ 3*|1-t| := by
  rw [show 1-t^3 = (1+t+t^2)*(1-t) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_pow]
  have h₁ := abs_add_le 1 t
  rw [abs_one] at h₁
  linarith only [h₁,ht,pow_le_one₀ (abs_nonneg t) ht (n := 2)]

theorem filtered_linear_error (ha : |a| ≤ |turnRate*x|) (hx : |x| ≤ 0.0165) :
    |a - a*triangleFilter shortRadius x| ≤ 2*turnRate*(max 0 (|x|-shortRadius)) := by
  rw [← filter_phase_error hx,← mul_one_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

theorem filtered_square_error (ha : |a| ≤ |turnRate*x|^2/2) (hx : |x| ≤ 0.0165) :
    |a - a*triangleFilter shortRadius x^2| ≤
      2*turnRate*max 0 (|x|-shortRadius) * (turnRate*0.0165) := by
  rw [← mul_one_sub,abs_mul,← filter_phase_error hx]
  apply (mul_le_mul ha (abs_one_sub_square (triangleFilter_bound shortRadius_pos x))
    (abs_nonneg _) (by positivity)).trans
  rw [show |turnRate*x|^2/2 * (2*|1-triangleFilter shortRadius x|) =
      |turnRate*x| * |1-triangleFilter shortRadius x| * |turnRate*x| by ring]
  exact mul_le_mul_of_nonneg_left (by rw [abs_mul,abs_of_pos turnRate_pos]
                                      exact mul_le_mul_of_nonneg_left hx turnRate_pos.le)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem filtered_cubic_error (ha : |a| ≤ |turnRate*x|^3/3) (hx : |x| ≤ 0.0165) :
    |a - a*triangleFilter shortRadius x^3| ≤
      2*turnRate*max 0 (|x|-shortRadius) * (turnRate*0.0165)^2 := by
  rw [← mul_one_sub,abs_mul,← filter_phase_error hx]
  apply (mul_le_mul ha (abs_one_sub_cube (triangleFilter_bound shortRadius_pos x))
    (abs_nonneg _) (by positivity)).trans
  rw [show |turnRate*x|^3/3 * (3*|1-triangleFilter shortRadius x|) =
      |turnRate*x| * |1-triangleFilter shortRadius x| * |turnRate*x|^2 by ring]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  rw [abs_mul,abs_of_pos turnRate_pos]
  exact mul_le_mul_of_nonneg_left hx turnRate_pos.le

end StrictPolya.Rows
end
end

/-! ## Bounds on the corrected cosine pieces -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

variable {d : ℕ} {x y a b c p t : ℝ} {z : Zone}

theorem cosine_square_bound (p : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    |(cos p - 1) + p*a*sin p| ≤ 1.5 * |p|^2 := by
  apply (abs_add_le _ _).trans
  have h : |p*a*sin p| ≤ |p|^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg ha.1,sq]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) ha.2) abs_sin_le_abs
      (abs_nonneg _) (abs_nonneg _)
  exact (add_le_add (cos_sub_one_bound _) h).trans
    (by rw [sq_abs]; linarith only)

theorem cosine_square_remainder (x y : ℝ) (hc : |c| ≤ 1) :
    |c*cos (ramp x)*sin (ramp y)| ≤ 1 := by
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (abs_sin_le_one _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hc)

theorem phase_filtered_bound (x y : ℝ) :
    |turnRate * (x-y)| * |triangleFilter shortRadius (x-y)| ≤ turnRate * shortRadius := by
  rw [← abs_mul,mul_assoc,triangleFilter_mul shortRadius_pos,abs_mul,abs_of_pos turnRate_pos]
  exact mul_le_mul_of_nonneg_left (tri_bounded shortRadius_pos.le _) turnRate_pos.le

theorem cosine_filter_bound (hc : |c| ≤ 1.5 * |turnRate*(x-y)|^2) :
    |c * triangleFilter shortRadius (x-y)^2| ≤
      (1.5*turnRate*shortRadius) * (turnRate*|x-y|) := by
  have hu := phase_filtered_bound x y
  have hv := triangleFilter_bound shortRadius_pos (x-y)
  rw [abs_mul,abs_pow,← abs_phase]
  apply (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
  calc
    _ = 1.5 * (|turnRate*(x-y)| * |triangleFilter shortRadius (x-y)|) *
        (|turnRate*(x-y)| * |triangleFilter shortRadius (x-y)|) := by ring
    _ ≤ 1.5 * (turnRate * shortRadius) * |turnRate*(x-y)| :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num))
        (mul_le_of_le_one_right (abs_nonneg _) hv)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (by norm_num) (mul_nonneg turnRate_pos.le shortRadius_pos.le))
    _ = _ := by ring

theorem cosine_two_orders (hc : |c| ≤ 1.5 * |turnRate*(x-y)|^2) (ha : |a| ≤ 1) :
    |c * triangleFilter shortRadius (x-y)^2 +
      turnRate*(x-y)*a*triangleFilter shortRadius (x-y)| ≤
      (1+1.5*turnRate*shortRadius) * (turnRate*|x-y|) := by
  apply (abs_add_le _ _).trans
  rw [add_mul 1,one_mul,add_comm (turnRate * |x-y|)]
  apply add_le_add (cosine_filter_bound hc)
  apply (abs_filter_le _ _).trans
  rw [abs_mul,abs_phase]
  exact mul_le_of_le_one_right (mul_nonneg turnRate_pos.le (abs_nonneg _)) ha

theorem cosineLaw_filtered (x y : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |cosineLaw x y a b * triangleFilter shortRadius (x-y)^2| ≤
      (1+1.5*turnRate*shortRadius) * (turnRate*|x-y|) := by
  rw [cosineLaw,add_mul,add_mul 1,one_mul,add_comm (turnRate * |x-y|)]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply cosine_filter_bound
    rw [abs_phase]
    exact (ramp_cosine_bound x y).trans
      (by linarith only [sq_nonneg (turnRate * |x-y|)])
  · apply (abs_mul_filter_le _ _ _).trans
    rw [abs_mul,abs_phase]
    exact mul_le_of_le_one_right (mul_nonneg turnRate_pos.le (abs_nonneg _))
      (cosine_weights x y ha hb)

theorem Zone.cosinePart_bound (z : Zone) (both : Bool) (k : Fin d) (ξ η : Ambient d)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |z.cosinePart both k x y a b ξ η| ≤
      (1+1.5*turnRate*shortRadius) * (turnRate*|x-y|) := by
  cases z with
  | square =>
    cases both with
    | false =>
      apply cosine_two_orders _ (cosine_weights x y ha hb)
      rw [abs_phase]
      exact (ramp_cosine_bound x y).trans
        (by linarith only [sq_nonneg (turnRate * |x-y|)])
    | true =>
      simp only [cosinePart,ite_true]
      rw [mul_assoc (turnRate*(x-y)) (mismatch k ξ η),
        mul_assoc (turnRate*(x-y)) (mismatch k ξ η * _)]
      exact cosine_two_orders (cosine_square_bound _ ha)
        (cosine_square_remainder x y (mismatch_bound k ξ η))
  | _ => exact cosineLaw_filtered x y ha hb

theorem filteredCosine_bound (both : Bool) (k : Fin d) (ξ η : Ambient d)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |filteredCosine both k x y a b ξ η| ≤
      (1+1.5*turnRate*shortRadius) * (turnRate*|x-y|) := by
  unfold filteredCosine
  by_cases he : ∃ z : Zone, z.Hit x y
  · obtain ⟨z,hz⟩ := he
    rw [Zone.collect_at hz]
    exact Zone.cosinePart_bound z both k ξ η ha hb
  · rw [Zone.collect_zero he,abs_zero]
    have := turnRate_pos
    have := shortRadius_pos
    positivity

end StrictPolya.Rows
end
end

/-! ## Prefix bounds and active ranges of the short coefficients -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

variable {d : ℕ} {j i l : Fin (4*d)} {ξ η : Ambient d}

theorem headGate_bounds (i l : Fin (4*d)) (ξ : Ambient d) :
    headGate i l ξ ∈ Icc (0:ℝ) 1 := by
  unfold headGate
  split
  · exact gate_bounds _ _
  · simp

theorem shortSine_bound (i l : Fin (4*d)) (ξ η : Ambient d) :
    |shortSine i l ξ η| ≤ 2*(turnRate*|signedCoord i ξ - signedCoord i η|) := by
  unfold shortSine
  rcases le_total (signedCoord i ξ) 1.6 with hx|hx
  · have hz : filteredSine false (axis i) (signedCoord i ξ-2.309999)
        (signedCoord i η-2.309999) 0 0 ξ η = 0 := Zone.collect_zero (missing_high hx) _
    rw [hz,sub_zero]
    simpa only [sub_sub_sub_cancel_right] using filteredSine_bound
      (x := signedCoord i ξ - lowStart i) (y := signedCoord i η - lowStart i) (decide (l.val < 100))
      (axis i) ξ η (headGate_bounds i i ξ) (headGate_bounds i l η)
  · have hz : filteredSine (decide (l.val < 100)) (axis i) (signedCoord i ξ-lowStart i)
        (signedCoord i η-lowStart i) (headGate i i ξ) (headGate i l η) ξ η = 0 :=
      Zone.collect_zero (missing_low (by linarith only [hx])) _
    rw [hz,zero_sub,abs_neg]
    simpa only [sub_sub_sub_cancel_right] using filteredSine_bound
      (x := signedCoord i ξ - 2.309999) (y := signedCoord i η - 2.309999) false
      (axis i) ξ η (a := 0) (b := 0) (by simp) (by simp)

theorem shortCosine_bound (j i l : Fin (4*d)) (ξ η : Ambient d) :
    |shortCosine j i l ξ η| ≤
      (1+1.5*turnRate*shortRadius)*(turnRate*|signedCoord j ξ - signedCoord j η|) := by
  unfold shortCosine
  rcases le_total (signedCoord j ξ) 1.6 with hx|hx
  · have hz : filteredCosine false (axis j) (signedCoord j ξ-2.309999)
        (signedCoord j η-2.309999) 0 0 ξ η = 0 := Zone.collect_zero (missing_high hx) _
    rw [hz,add_zero]
    simpa only [sub_sub_sub_cancel_right] using filteredCosine_bound
      (x := signedCoord j ξ - lowStart j) (y := signedCoord j η - lowStart j) (decide (l.val < 100))
      (axis j) ξ η (headGate_bounds j i ξ) (headGate_bounds j l η)
  · have hz : filteredCosine (decide (l.val < 100)) (axis j) (signedCoord j ξ-lowStart j)
        (signedCoord j η-lowStart j) (headGate j i ξ) (headGate j l η) ξ η = 0 :=
      Zone.collect_zero (missing_low (by linarith only [hx])) _
    rw [hz,zero_add]
    simpa only [sub_sub_sub_cancel_right] using filteredCosine_bound
      (x := signedCoord j ξ - 2.309999) (y := signedCoord j η - 2.309999) false
      (axis j) ξ η (a := 0) (b := 0) (by simp) (by simp)

def TransitionHit (j : Fin (4*d)) (ξ η : Ambient d) : Prop :=
  (∃ z : Zone, z.Hit (signedCoord j ξ-lowStart j) (signedCoord j η-lowStart j)) ∨
    (∃ z : Zone, z.Hit (signedCoord j ξ-2.309999) (signedCoord j η-2.309999))

theorem TransitionHit.dist (h : TransitionHit j ξ η) :
    |signedCoord j ξ - signedCoord j η| ≤ 0.09 := by
  rcases h with ⟨z,hz⟩|⟨z,hz⟩ <;> simpa only [sub_sub_sub_cancel_right] using hz.dist

theorem TransitionHit.positive (h : TransitionHit j ξ η) :
    0.565 ≤ signedCoord j ξ ∧ 0.565 ≤ signedCoord j η := by
  rcases h with ⟨z,hz⟩|⟨z,hz⟩
  · have h' := hz.range
    unfold lowStart at h'
    constructor <;> linarith only [h'.1.1,h'.2.1,(lowerEdge_bounds (axis j)).1]
  · constructor <;> linarith only [hz.range.1.1,hz.range.2.1]

theorem shortSine_vanish (h : ¬ TransitionHit i ξ η) (l : Fin (4*d)) :
    shortSine i l ξ η = 0 := by
  rw [shortSine,filteredSine,filteredSine,Zone.collect_zero (not_or.mp h).1,
    Zone.collect_zero (not_or.mp h).2,sub_self]

theorem shortCosine_vanish (h : ¬ TransitionHit j ξ η) (i l : Fin (4*d)) :
    shortCosine j i l ξ η = 0 := by
  rw [shortCosine,filteredCosine,filteredCosine,Zone.collect_zero (not_or.mp h).1,
    Zone.collect_zero (not_or.mp h).2,add_zero]

theorem shortSine_uniform (i l : Fin (4*d)) (ξ η : Ambient d) :
    |shortSine i l ξ η| ≤ 4 := by
  by_cases h : TransitionHit i ξ η
  · apply (shortSine_bound i l ξ η).trans
    have h' := mul_le_mul_of_nonneg_left h.dist turnRate_pos.le
    linarith only [h',turnRate_lt]
  · simp [shortSine_vanish h]

theorem shortCosine_uniform (j i l : Fin (4*d)) (ξ η : Ambient d) :
    |shortCosine j i l ξ η| ≤ 4 := by
  by_cases h : TransitionHit j ξ η
  · apply (shortCosine_bound j i l ξ η).trans
    have h' := mul_le_mul_of_nonneg_left h.dist turnRate_pos.le
    have hp := turnRate_pos
    have h₁ : 1+1.5*turnRate*shortRadius ≤ 2 := by
      unfold shortRadius
      linarith only [turnRate_lt]
    exact (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hp.le (abs_nonneg _))).trans
      (by linarith only [h',turnRate_lt])
  · simp [shortCosine_vanish h]

theorem shortOrdered_uniform (hil : i < l) (ξ η : Ambient d) :
    |shortOrdered i l ξ η| ≤ 4+4*(4*(d:ℝ)) := by
  unfold shortOrdered
  split
  · apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul,abs_of_nonneg (sineChannel_nonneg _ _ _ _)]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        ((sineChannel_le hil ξ η).trans ((le_abs_self _).trans (channel_bound _ _ _)))).trans
          (shortSine_uniform _ _ _ _)
    · apply (Finset.abs_sum_le_sum_abs _ _).trans
      let S := Finset.univ.filter (fun j : Fin (4*d) => j < i ∧ axis j < axis i)
      apply le_trans (b := ∑ _j ∈ S, (4:ℝ))
      · apply Finset.sum_le_sum
        intro j hj
        have hji := (Finset.mem_filter.mp hj).2.1
        rw [abs_mul,abs_of_nonneg (cosineChannel_nonneg _ _ _ _ _)]
        refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (shortCosine_uniform _ _ _ _ _)
        apply (cosineChannel_le hji hil ξ η).trans
        exact (mul_le_of_le_one_right (channel_nonneg _ _ _)
          ((le_abs_self _).trans (channel_bound _ _ _))).trans
          ((le_abs_self _).trans (channel_bound _ _ _))
      · have hcard : S.card ≤ 4*d :=
          (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
        simp only [Finset.sum_const,nsmul_eq_mul]
        rw [mul_comm]
        gcongr
        exact_mod_cast hcard
  · rw [abs_zero]
    positivity

theorem shortCoefficient_uniform (u v : Index (4*d)) (ξ η : Ambient d) :
    |shortCoefficient u v ξ η| ≤ 4+4*(4*(d:ℝ)) := by
  have h₀ : |(0:ℝ)| ≤ 4+4*(4*(d:ℝ)) := by rw [abs_zero]; positivity
  unfold shortCoefficient
  split
  · cases u with
    | none => cases v <;> exact h₀
    | some i =>
      cases v with
      | none => exact h₀
      | some l =>
        simp only
        split
        · exact shortOrdered_uniform ‹_› _ _
        · split
          · exact shortOrdered_uniform ‹_› _ _
          · exact h₀
  · exact h₀

end StrictPolya.Rows
end
end

/-! ## Existence and adjoint identities for dominated kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} {K L : Kernel d} {A B : ScalarOp d}

/-- Domination by a nonnegative product with both factors in the correct frequency space. -/
structure DominatedKernel (K : Kernel d) : Prop where
  measurable : Measurable (Function.uncurry K)
  bound : ∃ f g : Ambient d → ℝ, MemLp f 2 (angularFrequencyMeasure d) ∧
    MemLp g 2 (angularFrequencyMeasure d) ∧ ∀ ξ η, ‖K ξ η‖ ≤ ‖f ξ‖ * ‖g η‖

theorem DominatedKernel.exists_operator (h : DominatedKernel K) :
    ∃ A : ScalarOp d, HasKernel A K ∧ FiniteEnergy A := by
  obtain ⟨f,g,hf,hg,he⟩ := h.bound
  let a : Ambient d → Ambient d → ℂ := fun ξ η => conj (K ξ η)
  have hm : Measurable (Function.uncurry a) := continuous_star.measurable.comp h.measurable
  have ha (ξ : Ambient d) : MemLp (a ξ) 2 (angularFrequencyMeasure d) := by
    apply hg.of_le_mul (c := ‖f ξ‖)
      (hm.comp (measurable_prodMk_left (x := ξ))).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun η => by simpa only [Function.comp_apply,Function.uncurry_apply_pair,a,Complex.norm_conj] using he ξ η
  let r (ξ : Ambient d) : Frequency d := (ha ξ).toLp (a ξ)
  have h₂ := Random.frequency_second (d := d)
  have hr : StronglyMeasurable r := stronglyMeasurable_sections ha hm
  have hp : MemLp r 2 (angularFrequencyMeasure d) := by
    apply hf.of_le_mul (c := ‖hg.toLp g‖) hr.aestronglyMeasurable
    filter_upwards with ξ
    rw [mul_comm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(ha ξ).coeFn_toLp,hg.coeFn_toLp] with η h₁ h₂
    rw [show r ξ = (ha ξ).toLp _ from rfl,h₁,h₂]
    simpa only [Function.comp_apply,Function.uncurry_apply_pair,a,Complex.norm_conj] using he ξ η
  exact ⟨rowEvaluation hp,⟨r,hr.aestronglyMeasurable,rowEvaluation_coeFn hp,
    fun ξ => (ha ξ).coeFn_toLp⟩,rowEvaluation_energy hp⟩

/-- The kernel section `K` represents the operator on the full frequency space whenever
    the domination condition holds. -/
def kernelOperator (K : Kernel d) : ScalarOp d :=
  if h : DominatedKernel K then h.exists_operator.choose else 0

theorem DominatedKernel.hasKernel (h : DominatedKernel K) :
    HasKernel (kernelOperator K) K := by
  rw [kernelOperator,dite_eq_left h]
  exact h.exists_operator.choose_spec.1

theorem DominatedKernel.energy (h : DominatedKernel K) :
    FiniteEnergy (kernelOperator K) := by
  rw [kernelOperator,dite_eq_left h]
  exact h.exists_operator.choose_spec.2

theorem DominatedKernel.pair_integrable (h : DominatedKernel K) (u v : Frequency d) :
    Integrable (fun p : Ambient d × Ambient d => conj (u p.1) * (K p.1 p.2 * v p.2))
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) := by
  obtain ⟨f,g,hf,hg,he⟩ := h.bound
  have hi := ((Lp.memLp u).norm.integrable_mul hf.norm).mul_prod
    (hg.norm.integrable_mul (Lp.memLp v).norm)
  apply hi.mono'
  · have hm : Measurable fun p : Ambient d × Ambient d => u p.1 :=
      (Lp.stronglyMeasurable u).measurable.comp measurable_fst
    have hn : Measurable fun p : Ambient d × Ambient d => v p.2 :=
      (Lp.stronglyMeasurable v).measurable.comp measurable_snd
    exact ((continuous_star.measurable.comp hm).mul (h.measurable.mul hn)).aestronglyMeasurable
  filter_upwards with p
  simp only [Pi.mul_apply,norm_mul,Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (he p.1 p.2) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)

theorem HasKernel.adjoint_eq (ha : HasKernel A K) (hb : HasKernel B L)
    (h : DominatedKernel K) (he : ∀ ξ η, conj (K ξ η) = L η ξ) : adjoint A = B := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [adjoint_inner_left,L2.inner_def,L2.inner_def]
  calc
    _ = ∫ ξ, ∫ η, conj (u ξ) * (K ξ η * v η) ∂angularFrequencyMeasure d
        ∂angularFrequencyMeasure d := by
          apply integral_congr_ae
          filter_upwards [ha.integral v] with ξ hx
          rw [RCLike.inner_apply',hx,integral_const_mul]
    _ = ∫ η, ∫ ξ, conj (u ξ) * (K ξ η * v η) ∂angularFrequencyMeasure d
        ∂angularFrequencyMeasure d := integral_integral_swap (h.pair_integrable u v)
    _ = _ := by
          apply integral_congr_ae
          filter_upwards [hb.integral u] with η hy
          rw [RCLike.inner_apply',hy,← integral_conj,← integral_mul_const]
          apply integral_congr_ae
          filter_upwards with ξ
          rw [← he,map_mul,Complex.conj_conj]
          ring

end StrictPolya.Rows
end
end

/-! ## The Hilbert–Schmidt operator representing each short block -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d n : ℕ} {Ω : Set (Ambient d)}

theorem majorant_root_mem (hd : 100000000 ≤ d) :
    MemLp (majorant hd).root.val 2 (angularFrequencyMeasure d) := by
  apply (memLp_two_iff_integrable_sq_norm (majorant hd).root.meas.aestronglyMeasurable).mpr
  simp only [Real.norm_eq_abs,sq_abs,RealSymbol.root,majorant,Real.sq_sqrt (rowMajorant_nonneg _)]
  exact rowMajorant_integrable hd

theorem rowKernel_measurable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (Γ : RealSymbol d) {K : Ambient d → Ambient d → ℝ} (hk : Measurable (Function.uncurry K)) :
    Measurable (Function.uncurry (rowKernel Ω Γ K)) := by
  exact (Complex.measurable_ofReal.comp
    (((Γ.root.meas.comp measurable_fst).mul hk).mul (Γ.root.meas.comp measurable_snd))).mul
    ((domainFourierIndicator_continuous hs hf).measurable.comp
      (measurable_fst.sub measurable_snd))

theorem shortKernel_measurable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) (i l : Index (4*d)) :
    Measurable (Function.uncurry (shortKernel hd Ω i l)) := by
  simp only [Function.uncurry_def,shortKernel,restrictKernel]
  exact Measurable.ite (((headWindow_measurable d).preimage measurable_fst).inter
    ((headWindow_measurable d).preimage measurable_snd))
      (rowKernel_measurable hs hf _ (shortCoefficient_measurable i l)) measurable_const

theorem short_dominated (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) (i l : Index (4*d)) : DominatedKernel (shortKernel hd Ω i l) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hf.ne
  let c := (4+4*(4*(d:ℝ))) * realVolume Ω
  have hc : 0 ≤ c := by unfold c realVolume; positivity
  refine ⟨shortKernel_measurable hs hf hd i l,_,_,(majorant_root_mem hd).const_mul c,
    majorant_root_mem hd,fun ξ η => ?_⟩
  unfold shortKernel restrictKernel
  split
  · rw [rowKernel,norm_mul,Complex.norm_real,norm_mul,norm_mul,norm_mul,
      Real.norm_of_nonneg hc,Real.norm_eq_abs (shortCoefficient i l ξ η)]
    have h₁ := shortCoefficient_uniform i l ξ η
    have h₂ := domainFourierIndicator_norm_le Ω (ξ-η)
    apply le_trans (b := ‖(majorant hd).root ξ‖ * (4+4*(4*(d:ℝ))) *
      ‖(majorant hd).root η‖ * realVolume Ω)
    · gcongr
    · unfold c
      exact le_of_eq (by ring)
  · rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem entry_sum {ι : Type} (s : Finset ι) (D : ι → Operator d n) (i l : Index n) :
    pairedFiniteBlockEntry (∑ j ∈ s, D j) i l =
      ∑ j ∈ s, pairedFiniteBlockEntry (D j) i l := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [pairedFiniteBlockEntry,comp_apply,sum_apply,map_sum]

def assembleBlocks (A : Index n → Index n → ScalarOp d) : Operator d n :=
  ∑ i, ∑ l, place i l (A i l)

@[simp] theorem entry_assembleBlocks (A : Index n → Index n → ScalarOp d) (i l : Index n) :
    pairedFiniteBlockEntry (assembleBlocks A) i l = A i l := by
  simp only [assembleBlocks,entry_sum,entry_place]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · simp

theorem entry_ext {A B : Operator d n}
    (h : ∀ i l, pairedFiniteBlockEntry A i l = pairedFiniteBlockEntry B i l) : A = B := by
  rw [← sum_places A,← sum_places B]
  simp_rw [h]

theorem adjoint_assembleBlocks (A : Index n → Index n → ScalarOp d) :
    adjoint (assembleBlocks A) = assembleBlocks (fun i l => adjoint (A l i)) := by
  simp only [assembleBlocks,map_sum,place_adj]
  rw [Finset.sum_comm]

end StrictPolya.Rows
end
end

/-! ## Short Operator -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} {Ω : Set (Ambient d)}

/-- Sum of both orientations of all the filtered interactions on the head. -/
def shortOperator (_hs : MeasurableSet Ω) (hd : 100000000 ≤ d) : Operator d (4*d) :=
  assembleBlocks (fun i l => kernelOperator (shortKernel hd Ω i l))

variable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d)

include hf

theorem short_kernel (i l : Index (4*d)) :
    HasKernel (pairedFiniteBlockEntry (shortOperator hs hd) i l) (shortKernel hd Ω i l) := by
  rw [shortOperator,entry_assembleBlocks]
  exact (short_dominated hs hf hd i l).hasKernel

theorem short_diagonal (i : Index (4*d)) :
    pairedFiniteBlockEntry (shortOperator hs hd) i i = 0 := by
  have h := short_kernel hs hf hd i i
  rw [shortKernel_same] at h
  exact h.unique HasKernel.zero

theorem diagonal_short : diagonal (shortOperator hs hd) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  rw [diagonal,pairedFiniteBlockDiagonal_apply,short_diagonal hs hf,zero_apply,zero_apply]
  rfl

theorem short_selfAdjoint : IsSelfAdjoint (shortOperator hs hd) := by
  rw [isSelfAdjoint_iff',shortOperator,adjoint_assembleBlocks]
  congr 1
  funext i l
  exact (short_dominated hs hf hd l i).hasKernel.adjoint_eq
    (short_dominated hs hf hd i l).hasKernel (short_dominated hs hf hd l i)
    (fun ξ η => shortKernel_swap hd Ω i l η ξ)

theorem short_head : headProjection d * shortOperator hs hd * headProjection d =
    shortOperator hs hd := by
  apply entry_ext
  intro i l
  rw [headProjection,entry_project]
  have h := short_kernel hs hf hd i l
  apply HasKernel.unique _ h
  apply HasKernel.congr (h.project _ _)
  intro ξ η
  rw [restrictKernel]
  split
  · rfl
  · exact (shortKernel_off hd Ω i l ξ η ‹_›).symm

theorem short_fullHead : fullHead d * shortOperator hs hd * fullHead d =
    shortOperator hs hd := by
  conv_lhs => rw [← short_head hs hf hd]
  rw [← mul_assoc,← mul_assoc,fullHead_headProjection,mul_assoc _ (headProjection d),
    headProjection_fullHead,short_head hs hf]

theorem short_energy : FiniteEnergy (shortOperator hs hd) := by
  unfold shortOperator assembleBlocks
  apply FiniteEnergy.sum
  intro i
  apply FiniteEnergy.sum
  intro l
  exact ((short_dominated hs hf hd i l).energy.comp_right
    (PiLp.proj 2 (fun _ : Index (4*d) => Frequency d) l)).comp_left
    (pairedFiniteBlockInclusion (blocks := fun _ : Index (4*d) => Frequency d) i)

theorem short_entry_energy (i l : Index (4*d)) :
    FiniteEnergy (pairedFiniteBlockEntry (shortOperator hs hd) i l) := by
  rw [shortOperator,entry_assembleBlocks]
  exact (short_dominated hs hf hd i l).energy

end StrictPolya.Rows
end
end
