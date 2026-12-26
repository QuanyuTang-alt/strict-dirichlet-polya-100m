/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.Defs
import Mathlib.Tactic

/-! # Triangular level average and comparison with the pressure symbol -/

/-! ## The reciprocal profile and its tangent inequalities -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
set_option maxHeartbeats 750000
open Real

/-- Denominator of the reciprocal profile. -/
def profileDenom (x : ℝ) : ℝ := 0.938 * exp (-0.35 * x) + 0.062 * exp (-2 * x)

lemma profileDenom_pos (x : ℝ) : 0 < profileDenom x := by
  unfold profileDenom
  positivity

lemma levelProfile_pos (x : ℝ) : 0 < levelProfile x := inv_pos.mpr (profileDenom_pos x)

lemma levelProfile_eq_inv (x : ℝ) : levelProfile x = (profileDenom x)⁻¹ := rfl

@[simp] lemma levelProfile_zero : levelProfile 0 = 1 := by norm_num [levelProfile]

@[simp] lemma levelShare_zero : levelShare 0 = 0.062 := by norm_num [levelShare]

@[simp] lemma levelSlope_zero : levelSlope 0 = 0.4523 := by norm_num [levelSlope]

@[simp] lemma levelProfileDeriv_zero : levelProfileDeriv 0 = 0.4523 := by
  rw [levelProfileDeriv, levelProfile_zero, mul_one, levelSlope_zero]

lemma levelShare_bounds (x : ℝ) : 0 < levelShare x ∧ levelShare x < 1 := by
  rw [levelShare, levelProfile_eq_inv, ← div_eq_mul_inv]
  refine ⟨div_pos (by positivity) (profileDenom_pos x), (div_lt_one (profileDenom_pos x)).mpr ?_⟩
  exact lt_add_of_pos_left _ (by positivity)

lemma levelSlope_bounds (x : ℝ) : 0.35 < levelSlope x ∧ levelSlope x < 2 := by
  obtain ⟨h,h'⟩ := levelShare_bounds x
  unfold levelSlope
  norm_num
  constructor <;> linarith

lemma levelSlope_pos (x : ℝ) : 0 < levelSlope x :=
  lt_trans (by norm_num) (levelSlope_bounds x).1

lemma levelProfileDeriv_pos (x : ℝ) : 0 < levelProfileDeriv x :=
  mul_pos (levelSlope_pos x) (levelProfile_pos x)

private lemma exp_linear_deriv (a x : ℝ) :
    HasDerivAt (fun y => exp (a * y)) (exp (a * x) * a) x := by
  simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul a).exp

lemma hasDerivAt_profileDenom (x : ℝ) :
    HasDerivAt profileDenom
      (0.938 * (exp (-0.35 * x) * -0.35) + 0.062 * (exp (-2 * x) * -2)) x :=
  ((exp_linear_deriv (-0.35) x).const_mul 0.938).add ((exp_linear_deriv (-2) x).const_mul 0.062)

theorem hasDerivAt_levelProfile (x : ℝ) :
    HasDerivAt levelProfile (levelProfileDeriv x) x := by
  convert (hasDerivAt_profileDenom x).inv (profileDenom_pos x).ne' using 1
  · rfl
  · unfold levelProfileDeriv levelSlope levelShare
    rw [levelProfile_eq_inv]
    have h := (profileDenom_pos x).ne'
    field_simp
    unfold profileDenom
    norm_num
    ring

theorem deriv_levelProfile : deriv levelProfile = levelProfileDeriv :=
  funext fun x => (hasDerivAt_levelProfile x).deriv

theorem continuous_levelProfile : Continuous levelProfile :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_levelProfile x).continuousAt

theorem strictMono_levelProfile : StrictMono levelProfile := by
  apply strictMono_of_deriv_pos
  rw [deriv_levelProfile]
  exact levelProfileDeriv_pos

theorem hasDerivAt_levelShare (x : ℝ) :
    HasDerivAt levelShare (-1.65 * levelShare x * (1 - levelShare x)) x := by
  convert ((exp_linear_deriv (-2) x).const_mul 0.062).mul (hasDerivAt_levelProfile x) using 1
  · rfl
  · unfold levelProfileDeriv levelSlope levelShare
    norm_num
    ring

theorem hasDerivAt_levelSlope (x : ℝ) :
    HasDerivAt levelSlope (-(1.65 ^ 2) * levelShare x * (1 - levelShare x)) x := by
  convert ((hasDerivAt_levelShare x).const_mul 1.65).const_add 0.35 using 1
  · rfl
  · ring

theorem hasDerivAt_log_levelProfile (x : ℝ) :
    HasDerivAt (fun y => log (levelProfile y)) (levelSlope x) x := by
  convert (hasDerivAt_levelProfile x).log (levelProfile_pos x).ne' using 1
  rw [levelProfileDeriv, mul_div_cancel_right₀ _ (levelProfile_pos x).ne']

theorem strictAnti_levelSlope : StrictAnti levelSlope := by
  apply strictAnti_of_deriv_neg
  intro x
  rw [(hasDerivAt_levelSlope x).deriv]
  obtain ⟨ha,hb⟩ := levelShare_bounds x
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) ha) (sub_pos.mpr hb)

theorem strictConcaveOn_log_levelProfile :
    StrictConcaveOn ℝ univ (fun x => log (levelProfile x)) := by
  apply StrictAnti.strictConcaveOn_univ_of_deriv
    (continuous_levelProfile.log (fun x => (levelProfile_pos x).ne'))
  rw [show deriv (fun x => log (levelProfile x)) = levelSlope from
    funext (fun x => (hasDerivAt_log_levelProfile x).deriv)]
  exact strictAnti_levelSlope

/-- Relative second derivative of the level profile as a quadratic in the fast share. -/
def profileCurvature (a : ℝ) : ℝ := 0.1225 - 1.5675 * a + 5.445 * a ^ 2

lemma profileCurvature_pos (a : ℝ) : 0 < profileCurvature a := by
  unfold profileCurvature
  norm_num
  nlinarith only [sq_nonneg (33 / 10 * a - 19 / 40)]

theorem hasDerivAt_levelProfileDeriv (x : ℝ) :
    HasDerivAt levelProfileDeriv (profileCurvature (levelShare x) * levelProfile x) x := by
  convert (hasDerivAt_levelSlope x).mul (hasDerivAt_levelProfile x) using 1
  · rfl
  · unfold profileCurvature levelProfileDeriv levelSlope
    norm_num
    ring

theorem strictMono_levelProfileDeriv : StrictMono levelProfileDeriv := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_levelProfileDeriv x).deriv]
  exact mul_pos (profileCurvature_pos _) (levelProfile_pos _)

theorem strictConvexOn_levelProfile : StrictConvexOn ℝ univ levelProfile := by
  apply StrictMono.strictConvexOn_univ_of_deriv continuous_levelProfile
  rw [deriv_levelProfile]
  exact strictMono_levelProfileDeriv

end StrictPolya
end
end

/-! ## Sharp tangent lines and the inverse level parameter -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped Topology
set_option maxHeartbeats 600000

theorem strictConvexOn_inv_levelProfile :
    StrictConvexOn ℝ univ (fun x => (levelProfile x)⁻¹) := by
  simp_rw [levelProfile_eq_inv, inv_inv]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have e (c : ℝ) (hc : c ≠ 0) :
      exp (c * (a*x + b*y)) < a * exp (c*x) + b * exp (c*y) := by
    have h := strictConvexOn_exp.2 (mem_univ (c*x)) (mem_univ (c*y))
      (mul_right_injective₀ hc |>.ne hxy) ha hb hab
    simp only [smul_eq_mul] at h
    rwa [show c * (a*x + b*y) = a * (c*x) + b * (c*y) by ring]
  simp only [smul_eq_mul, profileDenom]
  have h1 := e (-0.35) (by norm_num)
  have h2 := e (-2) (by norm_num)
  norm_num at h1 h2 ⊢
  linarith only [h1,h2]

lemma levelProfile_tangent_strict {x : ℝ} (hx : x ≠ 0) :
    1 + 0.4523 * x < levelProfile x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hs := strictConvexOn_levelProfile.slope_lt_of_hasDerivAt
      (mem_univ _) (mem_univ _) h (hasDerivAt_levelProfile 0)
    rw [slope_def_field, levelProfile_zero, levelProfileDeriv_zero,
      div_lt_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · have hs := strictConvexOn_levelProfile.lt_slope_of_hasDerivAt
      (mem_univ _) (mem_univ _) h (hasDerivAt_levelProfile 0)
    rw [slope_def_field, levelProfile_zero, levelProfileDeriv_zero,
      lt_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

lemma levelProfile_tangent (x : ℝ) : 1 + 0.4523 * x ≤ levelProfile x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · exact (levelProfile_tangent_strict h).le

lemma inv_levelProfile_tangent (x : ℝ) :
    1 - 0.4523 * x ≤ (levelProfile x)⁻¹ := by
  rw [levelProfile_eq_inv, inv_inv, profileDenom]
  have h1 := add_one_le_exp (-0.35 * x)
  have h2 := add_one_le_exp (-2 * x)
  norm_num at h1 h2 ⊢
  linarith only [h1,h2]

lemma log_levelProfile_tangent (x l : ℝ) :
    log (levelProfile x) - log (levelProfile l) ≤ levelSlope l * (x - l) := by
  have hc := strictConcaveOn_log_levelProfile.concaveOn
  rcases lt_trichotomy x l with h | h | h
  · have hs := hc.le_slope_of_hasDerivAt
      (mem_univ _) (mem_univ _) h (hasDerivAt_log_levelProfile l)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp [h]
  · have hs := hc.slope_le_of_hasDerivAt
      (mem_univ _) (mem_univ _) h (hasDerivAt_log_levelProfile l)
    rwa [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs

lemma levelProfile_ratio_le_exp (x l : ℝ) :
    levelProfile x / levelProfile l ≤ exp (levelSlope l * (x - l)) := by
  rw [← log_le_iff_le_exp (div_pos (levelProfile_pos x) (levelProfile_pos l)),
    log_div (levelProfile_pos x).ne' (levelProfile_pos l).ne']
  exact log_levelProfile_tangent x l

lemma levelProfile_lower {x : ℝ} (hx : 0 ≤ x) :
    exp (0.35 * x) ≤ levelProfile x := by
  rw [← inv_inv (exp _), ← exp_neg, levelProfile_eq_inv]
  apply (inv_le_inv₀ (exp_pos _) (profileDenom_pos x)).mpr
  rw [profileDenom, ← neg_mul]
  have h := exp_le_exp.mpr (show -2 * x ≤ -0.35 * x by norm_num; linarith)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.062))).trans_eq
    (by norm_num; ring)

lemma levelProfile_upper {x : ℝ} (hx : x ≤ 0) :
    levelProfile x ≤ exp (0.35 * x) := by
  rw [← inv_inv (exp _), ← exp_neg, levelProfile_eq_inv]
  apply (inv_le_inv₀ (profileDenom_pos x) (exp_pos _)).mpr
  rw [profileDenom, ← neg_mul]
  have h := exp_le_exp.mpr (show -0.35 * x ≤ -2 * x by norm_num; linarith)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.062)))
  exact le_of_eq (by norm_num; ring)

theorem range_levelProfile : range levelProfile = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact levelProfile_pos x
  intro hy
  change 0 < y at hy
  let z := log y / 0.35
  have e : 0.35 * z = log y := by unfold z; field_simp
  refine intermediate_value_univ (min 0 z) (max 0 z) continuous_levelProfile ?_
  constructor
  · apply (levelProfile_upper (min_le_left 0 z)).trans
    rw [← le_log_iff_exp_le hy]
    exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) e.le
  · apply le_trans _ (levelProfile_lower (le_max_left 0 z))
    rw [← log_le_iff_le_exp hy, ← e]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

@[simp] theorem levelInverse_levelProfile (x : ℝ) : levelInverse (levelProfile x) = x :=
  Function.leftInverse_invFun strictMono_levelProfile.injective x

theorem levelProfile_levelInverse {y : ℝ} (hy : 0 < y) : levelProfile (levelInverse y) = y :=
  Function.invFun_eq (show y ∈ range levelProfile by rw [range_levelProfile]; exact hy)

theorem continuousAt_levelInverse {y : ℝ} (hy : 0 < y) : ContinuousAt levelInverse y := by
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    have hl : levelProfile a < y := by
      simpa only [levelProfile_levelInverse hy] using strictMono_levelProfile ha
    filter_upwards [Ioi_mem_nhds hl] with x hx
    exact strictMono_levelProfile.lt_iff_lt.mp
      (lt_of_lt_of_eq hx (levelProfile_levelInverse ((levelProfile_pos _).trans hx)).symm)
  · intro b hb
    have hu : y < levelProfile b := by
      simpa only [levelProfile_levelInverse hy] using strictMono_levelProfile hb
    filter_upwards [Ioo_mem_nhds hy hu] with x hx
    apply strictMono_levelProfile.lt_iff_lt.mp
    exact (levelProfile_levelInverse hx.1).trans_lt hx.2

theorem hasDerivAt_levelInverse {y : ℝ} (hy : 0 < y) :
    HasDerivAt levelInverse (levelProfileDeriv (levelInverse y))⁻¹ y := by
  apply HasDerivAt.of_local_left_inverse (continuousAt_levelInverse hy)
    (hasDerivAt_levelProfile (levelInverse y)) (levelProfileDeriv_pos _).ne'
  filter_upwards [Ioi_mem_nhds hy] with x hx
  exact levelProfile_levelInverse hx

end StrictPolya
end
end

/-! ## Derivative bounds on the level interval -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 700000

private lemma small_exp_bounds {u : ℝ} (hu : |u| ≤ 0.0044) :
    0.995 < exp u ∧ exp u < 1.005 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  constructor
  · apply lt_of_lt_of_le _ (add_one_le_exp _)
    norm_num at hl ⊢
    linarith only [hl]
  · exact (exp_le_exp.mpr hr).trans_lt
      ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_lt (by norm_num))

lemma profileDenom_window_bounds {x : ℝ} (hx : |x| ≤ 0.0022) :
    0.995 < profileDenom x ∧ profileDenom x < 1.005 := by
  have h1 := small_exp_bounds (u := -0.35 * x) (by
    rw [abs_mul]
    norm_num at hx ⊢
    linarith only [hx])
  have h2 := small_exp_bounds (u := -2 * x) (by
    rw [abs_mul]
    norm_num at hx ⊢
    linarith only [hx])
  unfold profileDenom
  norm_num at h1 h2 ⊢
  constructor <;> linarith only [h1,h2]

lemma levelProfile_window_bounds {x : ℝ} (hx : |x| ≤ 0.0022) :
    0.99 < levelProfile x ∧ levelProfile x < 1.01 := by
  obtain ⟨hl,hr⟩ := profileDenom_window_bounds hx
  rw [levelProfile_eq_inv, ← one_div, lt_div_iff₀ (profileDenom_pos x),
    div_lt_iff₀ (profileDenom_pos x)]
  norm_num at hl hr ⊢
  constructor <;> linarith only [hl,hr]

lemma levelShare_window_bounds {x : ℝ} (hx : |x| ≤ 0.0022) :
    0.061 < levelShare x ∧ levelShare x < 0.063 := by
  obtain ⟨hl,hr⟩ := profileDenom_window_bounds hx
  have h2 := small_exp_bounds (u := -2 * x) (by
    rw [abs_mul]
    norm_num at hx ⊢
    linarith only [hx])
  rw [levelShare, levelProfile_eq_inv, ← div_eq_mul_inv, lt_div_iff₀ (profileDenom_pos x),
    div_lt_iff₀ (profileDenom_pos x)]
  norm_num at hl hr h2 ⊢
  constructor <;> linarith only [hl,hr,h2]

theorem levelSlope_window_bounds {x : ℝ} (hx : |x| ≤ 0.0022) :
    0 < levelSlope x ∧ levelSlope x < 1 / (11 / 5) := by
  refine ⟨levelSlope_pos _, ?_⟩
  have h := (levelShare_window_bounds hx).2
  unfold levelSlope
  norm_num at h ⊢
  linarith only [h]

lemma profileCurvature_window_bound {x : ℝ} (hx : |x| ≤ 0.0022) :
    profileCurvature (levelShare x) < 0.05 := by
  obtain ⟨hl,hr⟩ := levelShare_window_bounds hx
  have hq := pow_le_pow_left₀ (levelShare_bounds x).1.le hr.le 2
  unfold profileCurvature
  norm_num at hl hq ⊢
  linarith only [hl,hq]

theorem levelProfile_second_deriv_bound {x : ℝ} (hx : |x| ≤ 0.0022) :
    |deriv levelProfileDeriv x| < 0.06 := by
  rw [(hasDerivAt_levelProfileDeriv x).deriv,
    abs_of_pos (mul_pos (profileCurvature_pos _) (levelProfile_pos _))]
  exact (mul_le_mul (profileCurvature_window_bound hx).le
    (levelProfile_window_bounds hx).2.le (levelProfile_pos x).le (by norm_num)).trans_lt
      (by norm_num)

theorem levelProfileDeriv_lipschitz {x y : ℝ} (hx : |x| ≤ 0.0022) (hy : |y| ≤ 0.0022) :
    |levelProfileDeriv x - levelProfileDeriv y| ≤ 0.06 * |x - y| := by
  have hb : ∀ z ∈ Icc (-0.0022 : ℝ) 0.0022, ‖deriv levelProfileDeriv z‖ ≤ 0.06 :=
    fun z hz => (norm_eq_abs _).trans_le (levelProfile_second_deriv_bound (abs_le.mpr hz)).le
  simpa only [norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hasDerivAt_levelProfileDeriv z).differentiableAt)
    hb (convex_Icc _ _) (abs_le.mp hy) (abs_le.mp hx)

theorem levelProfileDeriv_window_bounds {x : ℝ} (hx : |x| ≤ 0.0022) :
    0.45 < levelProfileDeriv x ∧ levelProfileDeriv x < 0.453 := by
  have h := levelProfileDeriv_lipschitz hx (y := 0) (by norm_num)
  rw [levelProfileDeriv_zero, sub_zero] at h
  obtain ⟨h1,h2⟩ := abs_le.mp h
  norm_num at hx h1 h2 ⊢
  constructor <;> linarith only [hx,h1,h2]

end StrictPolya
end
end

/-! ## Levels -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 700000

theorem levelProfile_window_left {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) :
    levelProfile (-h) < 1 - 0.45 * h := by
  have hp := strictConvexOn_levelProfile.lt_slope_of_hasDerivAt
    (mem_univ _) (mem_univ _) (neg_neg_of_pos hh) (hasDerivAt_levelProfile (-h))
  have hl := (levelProfileDeriv_window_bounds
    (show |-h| ≤ 0.0022 by rwa [abs_neg, abs_of_pos hh])).1
  replace hp := hl.trans hp
  rw [slope_def_field, levelProfile_zero, sub_neg_eq_add, zero_add, lt_div_iff₀ hh] at hp
  linarith only [hp]

theorem levelProfile_window_right {h : ℝ} (hh : 0 < h) :
    1 + 0.45 * h < levelProfile h := by
  apply lt_of_lt_of_le _ (levelProfile_tangent h)
  exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) hh) _

theorem levelProfile_window {h l : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022)
    (hl : |levelProfile l - 1| ≤ 0.45 * h) : |l| < h := by
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
  apply abs_lt.mpr
  constructor
  · exact strictMono_levelProfile.lt_iff_lt.mp
      ((levelProfile_window_left hh hu).trans_le (by linarith only [hl₁]))
  · exact strictMono_levelProfile.lt_iff_lt.mp
      (lt_of_le_of_lt (by linarith only [hl₂]) (levelProfile_window_right hh))

theorem levelWindow_pos {h y : ℝ} (hu : h ≤ 0.0022) (hy : |y - 1| ≤ 0.45 * h) :
    0 < y := by
  have h1 := (abs_le.mp hy).1
  norm_num at hu h1
  linarith only [hu,h1]

theorem levelInverse_window {h y : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022)
    (hy : |y - 1| ≤ 0.45 * h) : |levelInverse y| < h :=
  levelProfile_window hh hu (by rwa [levelProfile_levelInverse (levelWindow_pos hu hy)])

theorem measurable_levelInverse : Measurable levelInverse := by
  classical
  have h1 : ContinuousOn levelInverse (Ioi 0) :=
    fun _ hy => (continuousAt_levelInverse hy).continuousWithinAt
  have h2 : ContinuousOn levelInverse (Ioi 0)ᶜ := by
    apply (continuousOn_const (c := Classical.arbitrary ℝ)).congr
    intro y hy
    have h : ¬∃ x, levelProfile x = y := by
      change y ∉ range levelProfile
      rwa [range_levelProfile]
    simp [levelInverse, Function.invFun, h]
  simpa using h1.measurable_piecewise h2 measurableSet_Ioi

/-- The exponential tangent comparison at the level l. -/
theorem levelProfile_sandwich (s : ℝ) {l : ℝ} (hl : |l| ≤ 0.0022) :
    let a := 11 / 5 * levelSlope l
    0 < a ∧ a < 1 ∧
      levelProfile s / levelProfile l ≤ 1 - a + a * exp ((s - l) / (11 / 5)) := by
  let a := 11 / 5 * levelSlope l
  obtain ⟨hh,hu⟩ := levelSlope_window_bounds hl
  have ha : 0 < a := by unfold a; positivity
  have h1 : a < 1 := by unfold a; linarith only [hu]
  refine ⟨ha,h1, (levelProfile_ratio_le_exp s l).trans ?_⟩
  have hc := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ ((s-l)/(11/5)))
    (sub_nonneg.mpr h1.le) ha.le (sub_add_cancel 1 a)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hc
  rwa [show levelSlope l * (s - l) = a * ((s - l) / (11 / 5)) by unfold a; ring]

theorem levelWeight_continuous (h : ℝ) : Continuous (levelWeight h) := by
  unfold levelWeight
  fun_prop

theorem levelWeight_nonneg {h : ℝ} (hh : 0 ≤ h) (y : ℝ) : 0 ≤ levelWeight h y :=
  div_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) hh)

theorem levelWeight_le {h : ℝ} (hh : 0 < h) (y : ℝ) :
    levelWeight h y ≤ 1 / (0.45 * h) := by
  exact div_le_div_of_nonneg_right (max_le zero_le_one
    (sub_le_self _ (div_nonneg (abs_nonneg _) (by positivity)))) (by positivity)

theorem levelWeight_zero {h y : ℝ} (hh : 0 < h) (hy : 0.45 * h ≤ |y - 1|) :
    levelWeight h y = 0 := by
  rw [levelWeight, max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity)).mpr hy)), zero_div]

theorem levelWeight_ne_zero {h y : ℝ} (hh : 0 < h) (hy : levelWeight h y ≠ 0) :
    |y - 1| < 0.45 * h :=
  lt_of_not_ge fun h' => hy (levelWeight_zero hh h')

theorem levelWeight_support {h : ℝ} (hh : 0 < h) :
    Function.support (levelWeight h) ⊆ Ioo (1 - 0.45*h) (1 + 0.45*h) := by
  intro y hy
  obtain ⟨hl,hr⟩ := abs_lt.mp (levelWeight_ne_zero hh hy)
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

theorem hasCompactSupport_levelWeight {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (levelWeight h) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((levelWeight_support hh).trans Ioo_subset_Icc_self)

theorem levelWeight_integrable {h : ℝ} (hh : 0 < h) : Integrable (levelWeight h) :=
  (levelWeight_continuous h).integrable_of_hasCompactSupport (hasCompactSupport_levelWeight hh)

private lemma integral_tent {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, max 0 (1 - |x| / a) / a) = 1 := by
  let f (x : ℝ) := max 0 (1 - |x| / a) / a
  have hc : Continuous f := by unfold f; fun_prop
  have hz : ∀ x ∉ Ioc (-a) a, f x = 0 := by
    intro x hx
    have h : a ≤ |x| := le_of_not_gt (fun h => hx ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩)
    unfold f
    rw [max_eq_left (sub_nonpos.mpr ((one_le_div ha).mpr h)), zero_div]
  have hsymm : (∫ x in (-a)..0, f x) = ∫ x in (0:ℝ)..a, f x := by
    have he := intervalIntegral.integral_comp_neg (a := 0) (b := a) f
    simpa [f] using he.symm
  have hr : (∫ x in (0:ℝ)..a, f x) = 1 / 2 := by
    have he : (∫ x in (0:ℝ)..a, f x) = ∫ x in (0:ℝ)..a, (1 - x / a) / a := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le ha.le] at hx
      unfold f
      rw [abs_of_nonneg hx.1, max_eq_right (sub_nonneg.mpr ((div_le_one ha).mpr hx.2))]
    rw [he, intervalIntegral.integral_div, intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) ((show Continuous (fun x : ℝ => x / a) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id, smul_eq_mul]
    field_simp
    ring
  change (∫ x, f x) = 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← intervalIntegral.integral_of_le (neg_le_self ha.le),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _), hsymm, hr]
  norm_num

theorem integral_levelWeight {h : ℝ} (hh : 0 < h) : (∫ y, levelWeight h y) = 1 := by
  rw [← integral_add_right_eq_self _ 1]
  simpa only [levelWeight, add_sub_cancel_right] using
    (integral_tent (a := 0.45 * h) (by positivity))

theorem levelAverage_const {h : ℝ} (hh : 0 < h) (c : ℝ) :
    levelAverage h (fun _ _ => c) = c := by
  rw [levelAverage, integral_mul_const, integral_levelWeight hh, one_mul]

end StrictPolya
end
end
