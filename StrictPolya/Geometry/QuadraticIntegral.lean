/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.Defs
public import StrictPolya.Level.Limit
import Mathlib.Tactic

/-! # Integrating the level majorant with respect to logarithmic measure -/

/-! ## The averaged counting test and its distribution function -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Level

/-- The level test is closed at the threshold, as in the inclusive counting function. -/
def phi (x : ℝ) : ℝ := ∫ y, (Iic x).indicator (fun _ => (1:ℝ)) y ∂law

/-- The lower endpoint of the support has coordinate zero. -/
def scaled (x : ℝ) : ℝ := (x - 1) / radius + 1

def posSquare (a : ℝ) : ℝ := (max 0 a)^2

private theorem posSquare_deriv (a : ℝ) : HasDerivAt posSquare (2 * max 0 a) a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [max_eq_left ha.le, mul_zero]
    apply (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ha] with t ht
    simp [posSquare,max_eq_left (le_of_lt ht)]
  · simp only [max_self,mul_zero,hasDerivAt_iff_tendsto_slope_zero,posSquare,
      zero_add,smul_eq_mul,zero_pow (by decide : 2 ≠ 0),sub_zero]
    have he (x : ℝ) : x⁻¹ * max 0 x ^ 2 = max 0 x := by
      rcases le_or_gt x 0 with hx | hx
      · simp [max_eq_left hx]
      rw [max_eq_right hx.le]
      field_simp
    simp_rw [he]
    simpa only [ContinuousWithinAt,max_self] using ((continuous_const (y := (0:ℝ))).max continuous_id').continuousWithinAt
      (x := 0) (s := {0}ᶜ)
  · rw [max_eq_right ha.le]
    have h : HasDerivAt (fun t : ℝ => t^2) (2*a) a := by
      simpa [Pi.pow_def] using (hasDerivAt_id' a).pow 2
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ha] with t ht
    simp [posSquare,max_eq_right (le_of_lt ht)]

def distribution (a : ℝ) : ℝ := (posSquare a - 2 * posSquare (a-1) + posSquare (a-2)) / 2
def tent (a : ℝ) : ℝ := max 0 (1 - |a-1|)

theorem four_cases (a : ℝ) :
    a ≤ 0 ∨ a ∈ Icc (0:ℝ) 1 ∨ a ∈ Icc (1:ℝ) 2 ∨ 2 ≤ a := by
  simp only [mem_Icc]
  grind

theorem dist_zero {a : ℝ} (ha : a ≤ 0) :
    distribution a = 0 ∧ tent a = 0 := by
  simp [distribution,tent,posSquare,max_eq_left ha,max_eq_left (by linarith : a-1 ≤ 0),
    max_eq_left (by linarith : a-2 ≤ 0),abs_of_nonpos (by linarith : a-1 ≤ 0)]

theorem dist_left {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    distribution a = a^2/2 ∧ tent a = a := by
  rcases ha with ⟨h₁,h₂⟩
  simp [distribution,tent,posSquare,max_eq_right h₁,max_eq_left (by linarith : a-1 ≤ 0),
    max_eq_left (by linarith : a-2 ≤ 0),abs_of_nonpos (by linarith : a-1 ≤ 0)]

theorem dist_right {a : ℝ} (ha : a ∈ Icc (1:ℝ) 2) :
    distribution a = 1-(2-a)^2/2 ∧ tent a = 2-a := by
  rcases ha with ⟨h₁,h₂⟩
  simp only [distribution,tent,posSquare,max_eq_right (by linarith : 0 ≤ a),
    max_eq_right (by linarith : 0 ≤ a-1),max_eq_left (by linarith : a-2 ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ a-1),max_eq_right (by linarith : 0 ≤ 1-(a-1))]
  constructor <;> ring

theorem dist_one {a : ℝ} (ha : 2 ≤ a) :
    distribution a = 1 ∧ tent a = 0 := by
  simp only [distribution,tent,posSquare,max_eq_right (by linarith : 0 ≤ a),
    max_eq_right (by linarith : 0 ≤ a-1),max_eq_right (by linarith : 0 ≤ a-2),
    abs_of_nonneg (by linarith : 0 ≤ a-1),max_eq_left (by linarith : 1-(a-1) ≤ 0)]
  exact ⟨by ring,trivial⟩

theorem distribution_deriv (a : ℝ) : HasDerivAt distribution (tent a) a := by
  have h (b : ℝ) : HasDerivAt (fun t => posSquare (t-b)) (2 * max 0 (a-b)) a := by
    simpa only [mul_one] using! (posSquare_deriv (a-b)).comp a ((hasDerivAt_id' a).sub_const b)
  have he : (2 * max 0 a - 2 * (2 * max 0 (a-1)) + 2 * max 0 (a-2))/2 = tent a := by
    rcases four_cases a with ha | ha | ha | ha
    · rw [(dist_zero ha).2,max_eq_left ha,max_eq_left (by linarith : a-1 ≤ 0),
        max_eq_left (by linarith : a-2 ≤ 0)]
      ring
    · rw [(dist_left ha).2,max_eq_right ha.1,max_eq_left (by linarith [ha.2] : a-1 ≤ 0),
        max_eq_left (by linarith [ha.2] : a-2 ≤ 0)]
      ring
    · rw [(dist_right ha).2,max_eq_right (by linarith [ha.1] : 0 ≤ a),
        max_eq_right (by linarith [ha.1] : 0 ≤ a-1),max_eq_left (by linarith [ha.2] : a-2 ≤ 0)]
      ring
    · rw [(dist_one ha).2,max_eq_right (by linarith : 0 ≤ a),
        max_eq_right (by linarith : 0 ≤ a-1),max_eq_right (by linarith : 0 ≤ a-2)]
      ring
  rw [← he]
  exact (((posSquare_deriv a).sub ((h 1).const_mul 2)).add (h 2)).div_const 2

theorem scaled_deriv (x : ℝ) : HasDerivAt scaled (1 / radius) x :=
  (((hasDerivAt_id' x).sub_const 1).div_const radius).add_const 1

theorem scaled_low {x : ℝ} (h : x ≤ 1-radius) : scaled x ≤ 0 := by
  rw [scaled,← le_sub_iff_add_le,div_le_iff₀ radius_pos]
  linarith

theorem tent_eq (x : ℝ) : tent (scaled x) / radius = levelWeight levelWidth x := by
  simp only [tent,scaled,add_sub_cancel_right,abs_div,abs_of_pos radius_pos]
  rfl

private theorem distrib_scaled_deriv (x : ℝ) :
    HasDerivAt (distribution ∘ scaled) (levelWeight levelWidth x) x := by
  rw [← tent_eq,← mul_one_div]
  exact (distribution_deriv _).comp x (scaled_deriv x)

theorem phi_eq (x : ℝ) : phi x = distribution (scaled x) := by
  have ht : Tendsto (distribution ∘ scaled) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (1-radius)] with y hy
    exact (dist_zero (scaled_low hy)).1.symm
  rw [phi,integral_law]
  simp only [smul_eq_mul,← indicator_mul_right _ (levelWeight levelWidth),mul_one,
    integral_indicator measurableSet_Iic]
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ => distrib_scaled_deriv y)
    (levelWeight_integrable width_pos).integrableOn ht,sub_zero]
  rfl

theorem phi_deriv (x : ℝ) : HasDerivAt phi (levelWeight levelWidth x) x := by
  rw [show phi = distribution ∘ scaled from funext phi_eq]
  exact distrib_scaled_deriv x

theorem phi_continuous : Continuous phi := continuous_iff_continuousAt.mpr
  fun x => (phi_deriv x).continuousAt

theorem phi_zero {x : ℝ} (hx : x ≤ 1-radius) : phi x = 0 :=
  (phi_eq _).trans (dist_zero (scaled_low hx)).1

theorem phi_one {x : ℝ} (hx : 1+radius ≤ x) : phi x = 1 := by
  rw [phi_eq]
  apply (dist_one _).1
  rw [scaled,← sub_le_iff_le_add,le_div_iff₀ radius_pos]
  linarith


end Level

end StrictPolya
end
end

/-! ## Continuous majorant for the level test -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Level

/-- The majorant in coordinates shifted so that its support begins at zero. -/
def quadShape (a : ℝ) : ℝ :=
  (clipUnit a)^2 / (2 * (2 - (clipUnit a)^2)) * (2 / ((max 2 a)^2 - 2))

def quadratic (x : ℝ) : ℝ := quadShape (scaled x) / radius^2

private theorem left_pos (a : ℝ) : 0 < 2 - (clipUnit a)^2 := by
  obtain ⟨h₁,h₂⟩ := clipUnit_bounds a
  nlinarith [mul_nonneg h₁ (sub_nonneg.mpr h₂)]

private theorem right_pos (a : ℝ) : 0 < (max 2 a)^2 - 2 := by
  nlinarith [le_max_left (2:ℝ) a]

theorem quadShape_continuous : Continuous quadShape := by
  have hl (a : ℝ) : 2 * (2 - (clipUnit a)^2) ≠ 0 :=
    (mul_pos (by norm_num : (0:ℝ)<2) (left_pos a)).ne'
  have hr (a : ℝ) : (max 2 a)^2 - 2 ≠ 0 := (right_pos a).ne'
  unfold quadShape
  have := clipUnit_continuous
  fun_prop (disch := first | apply hl | apply hr)

theorem quadShape_nonneg (a : ℝ) : 0 ≤ quadShape a := by
  have := left_pos a
  have := right_pos a
  unfold quadShape
  positivity

theorem quadShape_zero {a : ℝ} (h : a ≤ 0) : quadShape a = 0 := by
  simp [quadShape,clipUnit_zero h]

theorem quadShape_left {a : ℝ} (h : a ∈ Icc (0:ℝ) 1) :
    quadShape a = a^2 / (2 * (2 - a^2)) := by
  have he : clipUnit a = a := by rw [clipUnit,max_eq_right h.1,min_eq_right h.2]
  norm_num [quadShape,he,max_eq_left (by linarith [h.2] : a ≤ 2)]

theorem quadShape_right {a : ℝ} (h : a ∈ Icc (1:ℝ) 2) : quadShape a = 1/2 := by
  norm_num [quadShape,clipUnit_one h.1,max_eq_left h.2]

theorem quadShape_tail {a : ℝ} (h : 2 ≤ a) : quadShape a = 1/(a^2-2) := by
  rw [quadShape,clipUnit_one (by linarith),max_eq_right h]
  ring

theorem quadShape_le (a : ℝ) : quadShape a ≤ 1/2 := by
  rcases four_cases a with ha | ha | ha | ha
  · rw [quadShape_zero ha]
    norm_num
  · rw [quadShape_left ha]
    have h : a^2 ≤ 1 := by nlinarith [ha.1,ha.2]
    rw [div_le_iff₀ (by linarith : 0 < 2 * (2-a^2))]
    linarith
  · exact (quadShape_right ha).le
  · rw [quadShape_tail ha,div_le_iff₀ (by nlinarith : 0 < a^2-2)]
    nlinarith

theorem quadratic_continuous : Continuous quadratic :=
  (quadShape_continuous.comp (continuous_iff_continuousAt.mpr
    fun x => (scaled_deriv x).continuousAt)).div_const _

theorem quadratic_zero {x : ℝ} (h : x ≤ 1-radius) : quadratic x = 0 := by
  rw [quadratic,quadShape_zero (scaled_low h),zero_div]

theorem quadratic_nonneg (x : ℝ) : 0 ≤ quadratic x :=
  div_nonneg (quadShape_nonneg _) (sq_nonneg _)

theorem quadratic_le_half (x : ℝ) : quadratic x ≤ 1/(2*radius^2) := by
  rw [← div_div]
  exact div_le_div_of_nonneg_right (quadShape_le _) (sq_nonneg _)

theorem quadratic_cont : Continuous quadratic := quadratic_continuous

theorem quadratic_le (x : ℝ) : quadratic x ≤ 3/levelWidth^2 :=
  (quadratic_le_half x).trans (by norm_num [radius,levelWidth])

theorem phi_bounds (x : ℝ) : phi x ∈ Icc (0:ℝ) 1 := by
  have hh (y : ℝ) : (Iic x).indicator (fun _ => (1:ℝ)) y ∈ Icc (0:ℝ) 1 := by
    by_cases hy : y ∈ Iic x <;> simp [hy]
  refine ⟨integral_nonneg (fun y => (hh y).1),?_⟩
  simp [phi]


end Level

end StrictPolya
end
end

/-! ## The one-sided quadratic remainder for the inclusive level test -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Level

private theorem rem_left (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    distribution a + tent a * (b-a) - distribution b ≤ quadShape a * (b-a)^2 := by
  have h₀ := mul_nonneg (quadShape_nonneg a) (sq_nonneg (b-a))
  rw [(dist_left ha).1,(dist_left ha).2]
  have ha₂ : a^2 ≤ 1 := by nlinarith [ha.1,ha.2]
  have hd : 0 < 2 * (2-a^2) := by linarith
  rcases four_cases b with hb | hb | hb | hb
  · rw [(dist_zero hb).1]
    linarith [mul_nonpos_of_nonneg_of_nonpos ha.1 hb,sq_nonneg a]
  · rw [(dist_left hb).1]
    linarith [sq_nonneg (a-b)]
  · rw [(dist_right hb).1,quadShape_left ha,div_mul_eq_mul_div,le_div_iff₀ hd]
    have hc : (2-a)*(2-b) ≤ 2-a*b := by
      linarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.1)]
    have hs := pow_le_pow_left₀ (mul_nonneg (by linarith [ha.2]) (sub_nonneg.mpr hb.2)) hc 2
    have he : 2-a^2 ≤ (2-a)^2 := by nlinarith [sq_nonneg (1-a)]
    linarith only [hs,mul_le_mul_of_nonneg_right he (sq_nonneg (2-b))]
  · rw [(dist_one hb).1,quadShape_left ha,div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [sq_nonneg (2-a*b)]

private theorem rem_right (a b : ℝ) (ha : a ∈ Icc (1:ℝ) 2) :
    distribution a + tent a * (b-a) - distribution b ≤ quadShape a * (b-a)^2 := by
  rw [(dist_right ha).1,(dist_right ha).2,quadShape_right ha]
  rcases four_cases b with hb | hb | hb | hb
  · rw [(dist_zero hb).1]
    nlinarith [sq_nonneg b]
  · rw [(dist_left hb).1]
    linarith only [sq_nonneg (1-b)]
  · rw [(dist_right hb).1]
    linarith only
  · rw [(dist_one hb).1]
    linarith only [sq_nonneg (2-b)]

private theorem rem_tail (a b : ℝ) (ha : 2 ≤ a) :
    distribution a + tent a * (b-a) - distribution b ≤ quadShape a * (b-a)^2 := by
  have hd : 0 < a^2 - 2 := by nlinarith
  rw [(dist_one ha).1,(dist_one ha).2,quadShape_tail ha,div_mul_eq_mul_div,le_div_iff₀ hd]
  rcases four_cases b with hb | hb | hb | hb
  · rw [(dist_zero hb).1]
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a) hb,sq_nonneg b]
  · rw [(dist_left hb).1]
    linarith only [sq_nonneg (a*b-2)]
  · rw [(dist_right hb).1]
    have hc : (a-1)*(2-b) ≤ a-b := by
      linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.1)]
    have hs := pow_le_pow_left₀ (mul_nonneg (by linarith) (sub_nonneg.mpr hb.2)) hc 2
    have he : (a^2-2)/2 ≤ (a-1)^2 := by nlinarith [sq_nonneg (a-2)]
    linarith only [hs,mul_le_mul_of_nonneg_right he (sq_nonneg (2-b))]
  · rw [(dist_one hb).1]
    linarith only [sq_nonneg (b-a)]

theorem scaled_remainder (a b : ℝ) :
    distribution a + tent a * (b-a) - distribution b ≤ quadShape a * (b-a)^2 := by
  rcases four_cases a with ha | ha | ha | ha
  · have hb : 0 ≤ distribution b := by
      have he : scaled ((b-1)*radius+1) = b := by
        rw [scaled,add_sub_cancel_right,mul_div_cancel_right₀ _ radius_pos.ne',sub_add_cancel]
      rw [← he,← phi_eq]
      exact (phi_bounds _).1
    rw [(dist_zero ha).1,(dist_zero ha).2,quadShape_zero ha]
    linarith
  · exact rem_left a b ha
  · exact rem_right a b ha
  · exact rem_tail a b ha

theorem remainder_le (x z : ℝ) :
    phi x + levelWeight levelWidth x * (z-x) - phi z ≤ quadratic x * (z-x)^2 := by
  have h := scaled_remainder (scaled x) (scaled z)
  have he : scaled z - scaled x = (z-x) / radius := by unfold scaled; ring
  rw [he,div_pow] at h
  rw [phi_eq,← tent_eq,phi_eq,quadratic]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_div_assoc,mul_div_assoc]
  exact h


end Level

end StrictPolya
end
end

/-! ## Polynomial bounds for the integral of the quadratic majorant -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Level

def reciprocal (z : ℝ) := 1 / (2-z^2)

private def polynomial (z : ℝ) : ℝ :=
  1/2 + z^2/4 + z^4/8 + z^6/16 + z^8/32 + z^10/64 + z^12/128 + z^14/128

theorem reciprocal_pos {z : ℝ} (h : z ∈ Icc (0:ℝ) 1) : 0 < 2-z^2 := by
  nlinarith [h.1,h.2]

theorem reciprocal_integrable : IntegrableOn reciprocal (Icc 0 1) := by
  have hc : ContinuousOn reciprocal (Icc 0 1) := by
    unfold reciprocal
    fun_prop (disch := exact fun z hz => (reciprocal_pos hz).ne')
  exact hc.integrableOn_compact isCompact_Icc

private theorem reciprocal_le {z : ℝ} (h : z ∈ Icc (0:ℝ) 1) :
    reciprocal z ≤ polynomial z := by
  rw [reciprocal,div_le_iff₀ (reciprocal_pos h),polynomial]
  have h' : 0 ≤ 1-z^2 := by nlinarith [h.1,h.2]
  linarith only [mul_nonneg (by positivity : 0 ≤ z^14) h']

theorem reciprocal_bound : (∫ z in Icc 0 1, reciprocal z) ≤ 0.624 := by
  have hc : Continuous polynomial := by unfold polynomial; fun_prop
  refine le_trans (setIntegral_mono_on reciprocal_integrable (hc.integrableOn_Icc)
    measurableSet_Icc (fun z hz => reciprocal_le hz)) ?_
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  unfold polynomial
  repeat' first
    | rw [intervalIntegral.integral_add]
    | exact Continuous.intervalIntegrable (by fun_prop) _ _
  norm_num [intervalIntegral.integral_div,intervalIntegral.integral_const,integral_pow]


end Level

end StrictPolya
end
end

/-! ## Quadratic Integral -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Level

private theorem tail_bound : IntegrableOn quadShape (Ioi 2) ∧
    (∫ a in Ioi 2, quadShape a) ≤ 0.624 := by
  let f (a : ℝ) := 2/a
  let g (a : ℝ) := -2/a^2
  have h' : ∀ a ∈ Ioi 2, HasDerivWithinAt f (g a) (Ioi 2) a := by
    intro a ha
    have ha' : 2 < a := ha
    apply HasDerivAt.hasDerivWithinAt
    simpa [f,g] using! (hasDerivAt_const a (2:ℝ)).div (hasDerivAt_id' a) (by linarith)
  have hf : InjOn f (Ioi 2) := by
    intro a ha b hb he
    have ha' : 2 < a := ha
    have hb' : 2 < b := hb
    have he' : 2/a = 2/b := he
    field_simp at he'
    linarith
  have hs : f '' Ioi 2 ⊆ Icc 0 1 := by
    rintro _ ⟨a,ha,rfl⟩
    have ha' : 2 < a := ha
    unfold f
    exact ⟨by positivity,(div_le_iff₀ (by linarith)).2 (by linarith)⟩
  have he : EqOn (fun a => |g a| • reciprocal (f a)) quadShape (Ioi 2) := by
    intro a ha
    have ha' : 2 < a := ha
    have ha₀ : 0 < a := by linarith
    have ha₂ : 0 < a^2-2 := by nlinarith
    dsimp only [f,g,reciprocal]
    rw [smul_eq_mul,quadShape_tail ha'.le,abs_div,abs_of_nonneg (sq_nonneg a),abs_neg,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hden : 0 < 2-(2/a)^2 := reciprocal_pos (hs ⟨a,ha,rfl⟩)
    field_simp
  constructor
  · exact ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi h' hf
      reciprocal).mp (reciprocal_integrable.mono_set hs)).congr_fun he measurableSet_Ioi
  rw [← setIntegral_congr_fun measurableSet_Ioi he,
    ← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h' hf]
  refine le_trans (setIntegral_mono_set reciprocal_integrable ?_ (ae_of_all _ hs)) reciprocal_bound
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  exact (one_div_pos.mpr (reciprocal_pos hz)).le

private theorem center_bound : (∫ a in Ioc 0 2, quadShape a) ≤ 0.624 := by
  have h (a b : ℝ) : IntegrableOn quadShape (Ioc a b) := quadShape_continuous.integrableOn_Ioc
  rw [← Ioc_union_Ioc_eq_Ioc zero_le_one (by norm_num : (1:ℝ) ≤ 2),
    setIntegral_union (Ioc_disjoint_Ioc.mpr (by norm_num)) measurableSet_Ioc (h _ _) (h _ _)]
  have hl : EqOn quadShape (fun z => reciprocal z - 1/2) (Ioc 0 1) := by
    intro z hz
    have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2⟩
    rw [quadShape_left hz']
    unfold reciprocal
    have := reciprocal_pos hz'
    field_simp
    ring
  have hr : EqOn quadShape (fun _ => 1/2) (Ioc 1 2) :=
    fun _ hz => quadShape_right ⟨hz.1.le,hz.2⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hl,setIntegral_congr_fun measurableSet_Ioc hr,
    integral_sub (reciprocal_integrable.mono_set Ioc_subset_Icc_self) (integrableOn_const
      (by simp : volume (Ioc (0:ℝ) 1) ≠ ∞)),← integral_Icc_eq_integral_Ioc]
  norm_num [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul]
  convert reciprocal_bound using 1
  norm_num

theorem quadShape_integral : Integrable quadShape ∧ (∫ a, quadShape a) ≤ 1.248 := by
  have h₁ : IntegrableOn quadShape (Iic 0) :=
    integrableOn_zero.congr_fun (fun _ ha => (quadShape_zero ha).symm) measurableSet_Iic
  have h₂ : IntegrableOn quadShape (Ioc 0 2) := quadShape_continuous.integrableOn_Ioc
  have h₃ : IntegrableOn quadShape (Iic 2) := by
    rw [← Iic_union_Ioc_eq_Iic (by norm_num : (0:ℝ) ≤ 2)]
    exact h₁.union h₂
  constructor
  · simpa only [Iic_union_Ioi,integrableOn_univ] using h₃.union tail_bound.1
  · rw [← setIntegral_univ,← Iic_union_Ioi (a := (2:ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h₃ tail_bound.1,
      ← Iic_union_Ioc_eq_Iic (by norm_num : (0:ℝ) ≤ 2),
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc h₁ h₂,
      setIntegral_eq_zero_of_forall_eq_zero (fun _ h => quadShape_zero h)]
    linarith [center_bound,tail_bound.2]

theorem quadratic_total : Integrable quadratic ∧ (∫ x, quadratic x) ≤ 1.248 / radius := by
  let p (x : ℝ) := quadShape (x+1)
  have hi : Integrable p := quadShape_integral.1.comp_add_right 1
  constructor
  · exact (((hi.comp_div radius_pos.ne').comp_sub_right 1).div_const _)
  change (∫ x, p ((x-1)/radius) / radius^2) ≤ _
  rw [integral_div,integral_sub_right_eq_self (fun y => p (y/radius)) 1,
    Measure.integral_comp_div,abs_of_pos radius_pos,smul_eq_mul]
  unfold p
  rw [integral_add_right_eq_self]
  have := radius_pos
  field_simp
  exact quadShape_integral.2

theorem quadratic_integral : IntegrableOn (fun x => quadratic x / x) (Ioi 0) ∧
    (∫ x in Ioi 0, quadratic x / x) ≤ 2.78 / levelWidth := by
  have hr : 0 < 1-radius := by norm_num [radius,levelWidth]
  have hb (x : ℝ) (hx : 0 < x) : quadratic x / x ≤ quadratic x / (1-radius) := by
    rcases le_total x (1-radius) with h | h
    · simp [quadratic_zero h]
    exact div_le_div_of_nonneg_left (quadratic_nonneg x) hr h
  have hi := quadratic_total.1.div_const (1-radius)
  have hp : IntegrableOn (fun x => quadratic x / x) (Ioi 0) := by
    refine hi.integrableOn.mono' (quadratic_continuous.measurable.div measurable_id').aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (quadratic_nonneg x) (le_of_lt hx))]
    exact hb x hx
  refine ⟨hp, le_trans (setIntegral_mono_on hp hi.integrableOn measurableSet_Ioi hb) ?_⟩
  have ha := setIntegral_mono_set (t := univ) (s := Ioi 0) hi.integrableOn
    (ae_of_all _ (fun x => div_nonneg (quadratic_nonneg x) hr.le)) (ae_of_all _ (subset_univ _))
  rw [setIntegral_univ] at ha
  refine ha.trans ?_
  rw [integral_div]
  exact (div_le_div_of_nonneg_right quadratic_total.2 hr.le).trans
    (by norm_num [radius,levelWidth])


end Level

end StrictPolya
end
end
