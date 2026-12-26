/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Basics.Geometry
import Mathlib.Tactic

/-! # Translated radial density and variance -/

/-! ## Uniform shift control and differentiation of the radial mass -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology

lemma antitone_exp_profile : Antitone (fun x => Real.exp (-4*x) * profile x) := by
  have hd (x : ℝ) : HasDerivAt (fun x => Real.exp (-4*x) * profile x)
      (Real.exp (-4*x) * (profileSlope x - 4 * profile x)) x := by
    have he := ((hasDerivAt_id x).const_mul (-4)).exp
    convert he.mul (hasDerivAt_profile x) using 1
    · rfl
    · dsimp only [id_eq]
      ring
  apply antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (sub_nonpos.mpr (profileSlope_le_four_profile x))

lemma profile_shift_le (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    profile (x+t) ≤ Real.exp (4*t) * profile x := by
  have hh := antitone_exp_profile (show x ≤ x+t by linarith only [ht])
  have hm := mul_le_mul_of_nonneg_left hh (Real.exp_pos (4*(x+t))).le
  have hleft : Real.exp (4*(x+t)) * (Real.exp (-4*(x+t)) * profile (x+t)) = profile (x+t) := by
    rw [← mul_assoc, ← Real.exp_add, show 4*(x+t)+ -4*(x+t) = 0 by ring, Real.exp_zero, one_mul]
  have hright : Real.exp (4*(x+t)) * (Real.exp (-4*x) * profile x) = Real.exp (4*t) * profile x := by
    rw [← mul_assoc, ← Real.exp_add, show 4*(x+t)+ -4*x = 4*t by ring]
  rwa [hleft, hright] at hm

lemma profile_shift_neighborhood_le (s : ℝ) {a : ℝ} (ha : -1 ≤ a) :
    profile (-s-a)^2 ≤ Real.exp 8 * profile (-s)^2 := by
  have hm := strictMono_profile.monotone (show -s-a ≤ -s+1 by linarith only [ha])
  have hb := hm.trans (profile_shift_le (-s) (by norm_num : (0:ℝ) ≤ 1))
  have hs := pow_le_pow_left₀ (profile_pos _).le hb 2
  have he : (Real.exp (4*1) * profile (-s))^2 = Real.exp 8 * profile (-s)^2 := by
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    norm_num
  rwa [he] at hs

lemma radial_shift_neighborhood_bound {p : ℝ} (hp : 2 ≤ p) (s : ℝ) {a : ℝ} (ha : -1 ≤ a) :
    radialDensity p s * profile (-s-a)^2 ≤ Real.exp 8 * profileRadialEnvelope s := by
  calc _ ≤ radialDensity p s * (Real.exp 8 * profile (-s)^2) :=
         mul_le_mul_of_nonneg_left (profile_shift_neighborhood_le s ha) (radialDensity_bounds hp s).1
       _ = Real.exp 8 * (radialDensity p s * profile (-s)^2) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (radialDensity_profile_sq_le hp s) (Real.exp_pos _).le

lemma radial_derivative_neighborhood_bound {p : ℝ} (hp : 2 ≤ p) (s : ℝ) {a : ℝ} (ha : -1 ≤ a) :
    radialDensity p s * (2 * profile (-s-a) * profileSlope (-s-a)) ≤
      (8 * Real.exp 8) * profileRadialEnvelope s := by
  have hf := profile_pos (-s-a)
  have hprod : 2 * profile (-s-a) * profileSlope (-s-a) ≤ 8 * profile (-s-a)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (profileSlope_le_four_profile (-s-a)) hf.le]
  calc _ ≤ radialDensity p s * (8 * profile (-s-a)^2) :=
         mul_le_mul_of_nonneg_left hprod (radialDensity_bounds hp s).1
       _ = 8 * (radialDensity p s * profile (-s-a)^2) := by ring
       _ ≤ 8 * (Real.exp 8 * profileRadialEnvelope s) :=
         mul_le_mul_of_nonneg_left (radial_shift_neighborhood_bound hp s ha) (by norm_num)
       _ = _ := by ring

/-- Differentiation is justified on an actual neighborhood, with a common
integrable majorant. The theorem includes the endpoint a = 0. -/
lemma hasDerivAt_radialProfileSquareShift {p a : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) :
    HasDerivAt (radialProfileSquareShift p)
      (∫ s, -(radialDensity p s * (2 * profile (-s-a) * profileSlope (-s-a)))) a := by
  have hdiff (s x : ℝ) : HasDerivAt (fun x => radialDensity p s * profile (-s-x)^2)
      (-(radialDensity p s * (2 * profile (-s-x) * profileSlope (-s-x)))) x := by
    have hg := (hasDerivAt_profile (-s-x)).comp x ((hasDerivAt_const x (-s)).sub (hasDerivAt_id x))
    convert (hg.pow 2).const_mul (radialDensity p s) using 1
    · rfl
    · simp only [Nat.cast_ofNat, Function.comp_apply]
      ring
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x s => radialDensity p s * profile (-s-x)^2)
    (F' := fun x s => -(radialDensity p s * (2 * profile (-s-x) * profileSlope (-s-x))))
    (bound := fun s => (8 * Real.exp 8) * profileRadialEnvelope s)
    (s := Ioi (-1)) (x₀ := a) ?_ ?_ (integrable_radialProfileSquareShift hp ha) ?_ ?_
    (integrable_profileRadialEnvelope.const_mul _) (Filter.Eventually.of_forall fun s x _ => hdiff s x)).2
  · exact Ioi_mem_nhds (by linarith only [ha])
  · exact Filter.Eventually.of_forall fun x => ((measurable_radialDensity p).mul
      ((continuous_profile.comp (continuous_neg.sub continuous_const)).pow 2).measurable).aestronglyMeasurable
  · have hslope : Continuous profileSlope := continuous_iff_continuousAt.mpr
      (fun x => (hasDerivAt_profileSlope x).continuousAt)
    exact (((measurable_radialDensity p).mul
      ((continuous_const.mul (continuous_profile.comp (continuous_neg.sub continuous_const))).mul
        (hslope.comp (continuous_neg.sub continuous_const))).measurable).neg).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro s x hx
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (radialDensity_bounds hp s).1
      (mul_nonneg (mul_nonneg (by norm_num) (profile_pos _).le) (profileSlope_pos _).le))]
    exact radial_derivative_neighborhood_bound hp s (le_of_lt hx)

/-- The limiting integral has the same justified derivative formula. -/
lemma hasDerivAt_profileSquareShiftLimit {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt (fun a => ∫ s, Real.exp s * profile (-s-a)^2)
      (∫ s, -(Real.exp s * (2 * profile (-s-a) * profileSlope (-s-a)))) a := by
  have hdiff (s x : ℝ) : HasDerivAt (fun x => Real.exp s * profile (-s-x)^2)
      (-(Real.exp s * (2 * profile (-s-x) * profileSlope (-s-x)))) x := by
    have hg := (hasDerivAt_profile (-s-x)).comp x ((hasDerivAt_const x (-s)).sub (hasDerivAt_id x))
    convert (hg.pow 2).const_mul (Real.exp s) using 1
    · rfl
    · simp only [Nat.cast_ofNat, Function.comp_apply]
      ring
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x s => Real.exp s * profile (-s-x)^2)
    (F' := fun x s => -(Real.exp s * (2 * profile (-s-x) * profileSlope (-s-x))))
    (bound := fun s => (8 * Real.exp 8) * profileRadialEnvelope s)
    (s := Ioi (-1)) (x₀ := a) ?_ ?_ (integrable_profileSquareShift ha) ?_ ?_
    (integrable_profileRadialEnvelope.const_mul _) (Filter.Eventually.of_forall fun s x _ => hdiff s x)).2
  · exact Ioi_mem_nhds (by linarith only [ha])
  · exact Filter.Eventually.of_forall fun x => (Real.continuous_exp.mul
      ((continuous_profile.comp (continuous_neg.sub continuous_const)).pow 2)).aestronglyMeasurable
  · have hslope : Continuous profileSlope := continuous_iff_continuousAt.mpr
      (fun x => (hasDerivAt_profileSlope x).continuousAt)
    exact ((Real.continuous_exp.mul
      ((continuous_const.mul (continuous_profile.comp (continuous_neg.sub continuous_const))).mul
        (hslope.comp (continuous_neg.sub continuous_const)))).neg).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro s x hx
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (by norm_num) (profile_pos _).le) (profileSlope_pos _).le))]
    have hprod : 2 * profile (-s-x) * profileSlope (-s-x) ≤ 8 * profile (-s-x)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left (profileSlope_le_four_profile (-s-x)) (profile_pos (-s-x)).le]
    have hsq := profile_shift_neighborhood_le s (le_of_lt hx)
    calc _ ≤ Real.exp s * (8 * profile (-s-x)^2) :=
           mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
         _ ≤ Real.exp s * (8 * (Real.exp 8 * profile (-s)^2)) :=
           mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) (Real.exp_pos _).le
         _ = (8 * Real.exp 8) * (Real.exp s * profile (-s)^2) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (exp_profile_sq_le s) (by positivity)

lemma integral_profileSquare_derivative {a : ℝ} (ha : 0 ≤ a) :
    (∫ s, -(Real.exp s * (2 * profile (-s-a) * profileSlope (-s-a)))) =
      -(Real.exp (-a) * profileSquareMass) := by
  have he : (fun a => ∫ s, Real.exp s * profile (-s-a)^2) =
      fun a => Real.exp (-a) * profileSquareMass := funext integral_profileSquareShift
  have hd := hasDerivAt_profileSquareShiftLimit ha
  rw [he] at hd
  have hex := (((hasDerivAt_id a).neg).exp).mul_const profileSquareMass
  have hh := hd.unique hex
  change (∫ s, -(Real.exp s * (2 * profile (-s-a) * profileSlope (-s-a)))) =
    (Real.exp (-a) * (-1)) * profileSquareMass at hh
  linarith only [hh]

/-- Integrability of the density error used to control every nonnegative shift. -/
lemma integrable_radialProfileDensityError {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun s => |radialDensity p s - Real.exp s| * profile (-s)^2) := by
  apply (integrable_profileRadialEnvelope.const_mul 2).mono'
    (((measurable_radialDensity p).sub Real.continuous_exp.measurable).abs.mul
      ((continuous_profile.comp continuous_neg).pow 2).measurable).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  change ‖|radialDensity p s - Real.exp s| * profile (-s)^2‖ ≤ 2 * profileRadialEnvelope s
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
  have htri : |radialDensity p s - Real.exp s| ≤ radialDensity p s + Real.exp s :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (radialDensity_bounds hp s).1, abs_of_pos (Real.exp_pos _)])
  have hb := mul_le_mul_of_nonneg_right htri (sq_nonneg (profile (-s)))
  nlinarith only [hb, radialDensity_profile_sq_le hp s, exp_profile_sq_le s]

/-- Uniform derivative error: its bound is independent of the nonnegative
shift a, and the right side tends to zero as the dimension parameter grows. -/
lemma radialProfileSquareShift_deriv_error {p a : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) :
    |deriv (radialProfileSquareShift p) a + Real.exp (-a) * profileSquareMass| ≤
      8 * radialProfileDensityError p := by
  rw [(hasDerivAt_radialProfileSquareShift hp ha).deriv]
  have hiρ : Integrable (fun s => -(radialDensity p s * (2 * profile (-s-a) * profileSlope (-s-a)))) := by
    refine (integrable_profileRadialEnvelope.const_mul 8).mono' ?_ ?_
    · have hslope : Continuous profileSlope := continuous_iff_continuousAt.mpr
        (fun x => (hasDerivAt_profileSlope x).continuousAt)
      exact (((measurable_radialDensity p).mul
        ((continuous_const.mul (continuous_profile.comp (continuous_neg.sub continuous_const))).mul
          (hslope.comp (continuous_neg.sub continuous_const))).measurable).neg).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro s
      change ‖-(radialDensity p s * (2 * profile (-s-a) * profileSlope (-s-a)))‖ ≤ 8 * profileRadialEnvelope s
      rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (radialDensity_bounds hp s).1
        (mul_nonneg (mul_nonneg (by norm_num) (profile_pos _).le) (profileSlope_pos _).le))]
      exact radial_profile_derivative_le hp s ha
  have hiE : Integrable (fun s => -(Real.exp s * (2 * profile (-s-a) * profileSlope (-s-a)))) := by
    refine (integrable_profileSquareMass.const_mul 8).mono' ?_ ?_
    · have hslope : Continuous profileSlope := continuous_iff_continuousAt.mpr
        (fun x => (hasDerivAt_profileSlope x).continuousAt)
      exact (Real.continuous_exp.mul
        ((continuous_const.mul (continuous_profile.comp (continuous_neg.sub continuous_const))).mul
          (hslope.comp (continuous_neg.sub continuous_const)))).neg.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro s
      change ‖-(Real.exp s * (2 * profile (-s-a) * profileSlope (-s-a)))‖ ≤ 8 * (Real.exp s * profile (-s)^2)
      rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg (by norm_num) (profile_pos _).le) (profileSlope_pos _).le))]
      have hh := mul_le_mul_of_nonneg_left (profileSlope_le_four_profile (-s-a)) (profile_pos (-s-a)).le
      have hs := shifted_profile_sq_le s ha
      have hb : 2 * profile (-s-a) * profileSlope (-s-a) ≤ 8 * profile (-s)^2 := by
        nlinarith only [hh, hs]
      nlinarith only [mul_le_mul_of_nonneg_left hb (Real.exp_pos s).le]
  have heq : (∫ s, -(radialDensity p s * (2 * profile (-s-a) * profileSlope (-s-a)))) +
      Real.exp (-a) * profileSquareMass =
      (∫ s, -(radialDensity p s * (2 * profile (-s-a) * profileSlope (-s-a)))) -
      (∫ s, -(Real.exp s * (2 * profile (-s-a) * profileSlope (-s-a)))) := by
    rw [integral_profileSquare_derivative ha]
    ring
  rw [heq, ← integral_sub hiρ hiE, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  rw [radialProfileDensityError, ← integral_const_mul]
  apply integral_mono ((hiρ.sub hiE).norm) ((integrable_radialProfileDensityError hp).const_mul 8)
  intro s
  change ‖-(radialDensity p s * (2 * profile (-s-a) * profileSlope (-s-a))) -
    -(Real.exp s * (2 * profile (-s-a) * profileSlope (-s-a)))‖ ≤
    8 * (|radialDensity p s - Real.exp s| * profile (-s)^2)
  have ht : -(radialDensity p s * (2 * profile (-s-a) * profileSlope (-s-a))) -
      -(Real.exp s * (2 * profile (-s-a) * profileSlope (-s-a))) =
      -(radialDensity p s - Real.exp s) * (2 * profile (-s-a) * profileSlope (-s-a)) := by ring
  rw [ht, norm_mul, Real.norm_eq_abs, abs_neg,
    Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (profile_pos _).le) (profileSlope_pos _).le)]
  have hh := mul_le_mul_of_nonneg_left (profileSlope_le_four_profile (-s-a)) (profile_pos (-s-a)).le
  have hs := shifted_profile_sq_le s ha
  have hb : 2 * profile (-s-a) * profileSlope (-s-a) ≤ 8 * profile (-s)^2 := by
    nlinarith only [hh, hs]
  nlinarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg (radialDensity p s - Real.exp s))]

/-- The shifted mass decreases on the complete nonnegative half-line. -/
lemma radialProfileSquareShift_antitoneOn {p : ℝ} (hp : 2 ≤ p) :
    AntitoneOn (radialProfileSquareShift p) (Ici 0) := by
  intro a ha b hb hab
  apply integral_mono (integrable_radialProfileSquareShift hp hb) (integrable_radialProfileSquareShift hp ha)
  intro s
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (profile_pos _).le (strictMono_profile.monotone (by linarith only [hab])) 2)
    (radialDensity_bounds hp s).1

lemma radialProfileDensityError_nonneg {p : ℝ} : 0 ≤ radialProfileDensityError p :=
  integral_nonneg (fun _s => mul_nonneg (abs_nonneg _) (sq_nonneg _))

/-- The uniform derivative error vanishes, with the shift quantified inside
one dimension threshold rather than separately for each shift. -/
lemma radialProfileSquareShift_deriv_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ p₀ : ℝ, ∀ p ≥ p₀, ∀ a ≥ 0,
      |deriv (radialProfileSquareShift p) a + Real.exp (-a) * profileSquareMass| < ε := by
  have hh := radialProfileDensityError_tendsto (Iio_mem_nhds (show (0:ℝ) < ε/8 by positivity))
  obtain ⟨P, hP⟩ := eventually_atTop.mp hh
  refine ⟨max P 2, fun p hp a ha => ?_⟩
  have hp2 := (le_max_right P 2).trans hp
  have he : radialProfileDensityError p < ε/8 := hP p ((le_max_left P 2).trans hp)
  exact (radialProfileSquareShift_deriv_error hp2 ha).trans_lt (by linarith only [he])

end HighDimPolya

end
end

/-! ## Uniform lower bound for the radial mass drop -/

public section
noncomputable section
namespace HighDimPolya
open Set Filter
open scoped Topology

lemma radialProfileSquareShift_zero (p : ℝ) : radialProfileSquareShift p 0 = radialProfileSquare p := by
  simp only [radialProfileSquareShift, sub_zero, radialProfileSquare]

/-- Integrating the proved uniform derivative error via the mean value theorem. -/
lemma radialProfileSquareShift_drop {p a : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) :
    profileSquareMass * (1 - Real.exp (-a)) - 8 * radialProfileDensityError p * a ≤
      radialProfileSquare p - radialProfileSquareShift p a := by
  let δ := 8 * radialProfileDensityError p
  let F : ℝ → ℝ := fun x => radialProfileSquareShift p x -
    profileSquareMass * Real.exp (-x) - δ*x
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt F
      (deriv (radialProfileSquareShift p) x + profileSquareMass * Real.exp (-x) - δ) x := by
    have hI := hasDerivAt_radialProfileSquareShift hp hx
    have hE := (((hasDerivAt_id x).neg).exp).const_mul profileSquareMass
    have hD := (hasDerivAt_id x).const_mul δ
    convert (hI.sub hE).sub hD using 1
    · rfl
    · rw [← hI.deriv]
      change deriv (radialProfileSquareShift p) x + profileSquareMass * Real.exp (-x) - δ =
        deriv (radialProfileSquareShift p) x - profileSquareMass * (Real.exp (-x)* -1) - δ*1
      ring
  have hanti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      have he := (le_abs_self (deriv (radialProfileSquareShift p) x + Real.exp (-x)*profileSquareMass)).trans
        (radialProfileSquareShift_deriv_error hp (interior_subset hx))
      dsimp only [δ]
      linarith only [he]
  have hh := hanti (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl) ha ha
  dsimp only [F, δ] at hh
  rw [radialProfileSquareShift_zero, neg_zero, Real.exp_zero, mul_one, mul_zero, sub_zero] at hh
  linarith only [hh]

lemma shift_le_exp_loss {a A : ℝ} (ha : 0 ≤ a) (hA : a ≤ A) :
    a ≤ Real.exp A * (1 - Real.exp (-a)) := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) (Real.exp_pos (-a)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
  have hm := mul_le_mul_of_nonneg_left (show a * Real.exp (-a) ≤ 1 - Real.exp (-a) by linarith only [he])
    (Real.exp_pos a).le
  have hc : Real.exp a * (a * Real.exp (-a)) = a := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hc] at hm
  have hl : 0 ≤ 1 - Real.exp (-a) := by
    have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    linarith only [hh]
  exact hm.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hA) hl)

/-- Compact-shift lower bound with its explicit vanishing error. -/
lemma radialProfileSquareShift_drop_compact {p a A : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hA : a ≤ A) :
    (profileSquareMass - 8 * radialProfileDensityError p * Real.exp A) * (1 - Real.exp (-a)) ≤
      radialProfileSquare p - radialProfileSquareShift p a := by
  have hh := radialProfileSquareShift_drop hp ha
  have hm := mul_le_mul_of_nonneg_left (shift_le_exp_loss ha hA)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (radialProfileDensityError_nonneg (p := p)))
  nlinarith only [hh, hm]

lemma gaussianLoss_min_product {a A : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) :
    (1 - Real.exp (-A)) * (1 - Real.exp (-a)) ≤ 1 - Real.exp (-min a A) := by
  have hl (x : ℝ) (hx : 0 ≤ x) : 0 ≤ 1 - Real.exp (-x) := by
    have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    linarith only [hh]
  by_cases h : a ≤ A
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg (Real.exp_pos (-A)).le (hl a ha)]
  · rw [min_eq_right (le_of_not_ge h)]
    nlinarith only [mul_nonneg (hl A hA) (Real.exp_pos (-a)).le]

/-- Uniform radial lower bound of the manuscript, with no assumed limit or
uniformity. The same p-threshold works for all nonnegative shifts. -/
lemma radialProfileSquareShift_drop_uniform {ε A : ℝ} (hε : 0 < ε) (hεJ : ε < profileSquareMass)
    (hA : 0 < A) : ∃ p₀ : ℝ, ∀ p ≥ p₀, ∀ a ≥ 0,
      (profileSquareMass - ε) * (1 - Real.exp (-A)) * (1 - Real.exp (-a)) ≤
        radialProfileSquare p - radialProfileSquareShift p a := by
  have he := radialProfileDensityError_tendsto
    (Iio_mem_nhds (show (0:ℝ) < ε / (8 * Real.exp A) by positivity))
  obtain ⟨P, hP⟩ := eventually_atTop.mp he
  refine ⟨max P 2, fun p hp a ha => ?_⟩
  have hp2 : 2 ≤ p := (le_max_right P 2).trans hp
  have herr : radialProfileDensityError p < ε / (8 * Real.exp A) := hP p ((le_max_left P 2).trans hp)
  have hδ : 8 * radialProfileDensityError p * Real.exp A ≤ ε := by
    have hh := (lt_div_iff₀ (show 0 < 8 * Real.exp A by positivity)).mp herr
    nlinarith only [hh]
  have hmin : 0 ≤ min a A := le_min ha hA.le
  have hc := radialProfileSquareShift_drop_compact hp2 hmin (min_le_right a A)
  have hanti := radialProfileSquareShift_antitoneOn hp2 hmin ha (min_le_left a A)
  have hl : 0 ≤ 1 - Real.exp (-min a A) := by
    have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hmin)
    linarith only [hh]
  have hb := mul_le_mul_of_nonneg_right (show profileSquareMass-ε ≤
    profileSquareMass - 8*radialProfileDensityError p*Real.exp A by linarith only [hδ]) hl
  have hm := mul_le_mul_of_nonneg_left (gaussianLoss_min_product ha hA.le) (sub_pos.mpr hεJ).le
  nlinarith only [hc, hanti, hb, hm]

end HighDimPolya

end
end
