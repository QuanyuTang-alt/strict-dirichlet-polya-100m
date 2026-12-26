/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.Fields
public import StrictPolya.Rows.Shift
import Mathlib.Tactic

/-! # Positive diagonal majorants and input weights -/

/-! ## A polynomial lower bound for the negative-gap majorant -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

open Real

theorem derivative_comparison {f g f' g' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (h0 : g 0 ≤ f 0) (h : ∀ x, 0 ≤ x → g' x ≤ f' x) :
    ∀ x, 0 ≤ x → g x ≤ f x := by
  have hd (x : ℝ) : HasDerivAt (f-g) (f' x - g' x) x := (hf x).sub (hg x)
  have hm : MonotoneOn (f-g) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x).deriv]
      exact sub_nonneg.mpr (h x (interior_subset hx))
  intro x hx
  exact sub_nonneg.mp ((sub_nonneg.mpr h0).trans (hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx))

namespace LambdaSeries

private def moment (n : ℕ) (x : ℝ) : ℝ :=
  0.938 * 0.35^n * exp (0.35*x) + 0.062 * 2^n * exp (2*x)

private def factor (x : ℝ) : ℝ := 18*0.4523*x - 19

private def f (x : ℝ) : ℝ := factor x * moment 0 x

private def h (n : ℕ) (x : ℝ) : ℝ :=
  18*0.4523*((n:ℝ)+1) * moment n x + factor x * moment (n+1) x

private theorem moment_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (moment n) (moment (n+1) x) x := by
  apply ((((hasDerivAt_id' x).const_mul (0.35:ℝ)).exp.const_mul (0.938 * 0.35^n)).add
    (((hasDerivAt_id' x).const_mul (2:ℝ)).exp.const_mul (0.062 * 2^n))).congr_deriv
  unfold moment
  ring

private theorem factor_deriv (x : ℝ) : HasDerivAt factor (18*0.4523) x := by
  apply (((hasDerivAt_id' x).const_mul (18*0.4523:ℝ)).sub_const 19).congr_deriv
  ring

private theorem f_deriv (x : ℝ) : HasDerivAt f (h 0 x) x := by
  apply ((factor_deriv x).mul (moment_deriv 0 x)).congr_deriv
  simp only [h,Nat.cast_zero,zero_add,mul_one]

private theorem h_deriv (n : ℕ) (x : ℝ) : HasDerivAt (h n) (h (n+1) x) x := by
  apply (((moment_deriv n x).const_mul (18*0.4523*((n:ℝ)+1))).add
    ((factor_deriv x).mul (moment_deriv (n+1) x))).congr_deriv
  unfold h
  push_cast
  ring

private theorem h_seven_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ h 7 x := by
  unfold h factor moment
  push_cast
  have h₁ := exp_pos (0.35*x)
  have h₂ := exp_pos (2*x)
  linarith only [h₁,h₂,mul_nonneg hx h₁.le,mul_nonneg hx h₂.le]

private def q0 (x : ℝ) : ℝ := (-19) + (-0.4523)*x^1 + 0.234*x^2 + (-0.221)*x^3 + (-0.069)*x^4 + 0.026*x^5 + 0.03*x^6 + 0.014*x^7

private def q1 (x : ℝ) : ℝ := (-0.4523) + 0.468*x^1 + (-0.663)*x^2 + (-0.276)*x^3 + 0.13*x^4 + 0.18*x^5 + 0.098*x^6

private def q2 (x : ℝ) : ℝ := 0.468 + (-1.326)*x^1 + (-0.828)*x^2 + 0.52*x^3 + 0.9*x^4 + 0.588*x^5

private def q3 (x : ℝ) : ℝ := (-1.326) + (-1.656)*x^1 + 1.56*x^2 + 3.6*x^3 + 2.94*x^4

private def q4 (x : ℝ) : ℝ := (-1.656) + 3.12*x^1 + 10.8*x^2 + 11.76*x^3

private def q5 (x : ℝ) : ℝ := 3.12 + 21.6*x^1 + 35.28*x^2

private def q6 (x : ℝ) : ℝ := 21.6 + 70.56*x^1

private def q7 (_x : ℝ) : ℝ := 70.56

private theorem q0_deriv (x : ℝ) : HasDerivAt q0 (q1 x) x := by
  apply ((((((((hasDerivAt_const x (-19:ℝ)).add
    (((hasDerivAt_id' x).pow 1).const_mul (-0.4523:ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul (0.234:ℝ))).add
    (((hasDerivAt_id' x).pow 3).const_mul (-0.221:ℝ))).add
    (((hasDerivAt_id' x).pow 4).const_mul (-0.069:ℝ))).add
    (((hasDerivAt_id' x).pow 5).const_mul (0.026:ℝ))).add
    (((hasDerivAt_id' x).pow 6).const_mul (0.03:ℝ))).add
    (((hasDerivAt_id' x).pow 7).const_mul (0.014:ℝ))).congr_deriv
  unfold q1
  norm_num
  ring

private theorem q1_deriv (x : ℝ) : HasDerivAt q1 (q2 x) x := by
  apply (((((((hasDerivAt_const x (-0.4523:ℝ)).add
    (((hasDerivAt_id' x).pow 1).const_mul (0.468:ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul (-0.663:ℝ))).add
    (((hasDerivAt_id' x).pow 3).const_mul (-0.276:ℝ))).add
    (((hasDerivAt_id' x).pow 4).const_mul (0.13:ℝ))).add
    (((hasDerivAt_id' x).pow 5).const_mul (0.18:ℝ))).add
    (((hasDerivAt_id' x).pow 6).const_mul (0.098:ℝ))).congr_deriv
  unfold q2
  norm_num
  ring

private theorem q2_deriv (x : ℝ) : HasDerivAt q2 (q3 x) x := by
  apply ((((((hasDerivAt_const x (0.468:ℝ)).add
    (((hasDerivAt_id' x).pow 1).const_mul (-1.326:ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul (-0.828:ℝ))).add
    (((hasDerivAt_id' x).pow 3).const_mul (0.52:ℝ))).add
    (((hasDerivAt_id' x).pow 4).const_mul (0.9:ℝ))).add
    (((hasDerivAt_id' x).pow 5).const_mul (0.588:ℝ))).congr_deriv
  unfold q3
  norm_num
  ring

private theorem q3_deriv (x : ℝ) : HasDerivAt q3 (q4 x) x := by
  apply (((((hasDerivAt_const x (-1.326:ℝ)).add
    (((hasDerivAt_id' x).pow 1).const_mul (-1.656:ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul (1.56:ℝ))).add
    (((hasDerivAt_id' x).pow 3).const_mul (3.6:ℝ))).add
    (((hasDerivAt_id' x).pow 4).const_mul (2.94:ℝ))).congr_deriv
  unfold q4
  norm_num
  ring

private theorem q4_deriv (x : ℝ) : HasDerivAt q4 (q5 x) x := by
  apply ((((hasDerivAt_const x (-1.656:ℝ)).add
    (((hasDerivAt_id' x).pow 1).const_mul (3.12:ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul (10.8:ℝ))).add
    (((hasDerivAt_id' x).pow 3).const_mul (11.76:ℝ))).congr_deriv
  unfold q5
  norm_num
  ring

private theorem q5_deriv (x : ℝ) : HasDerivAt q5 (q6 x) x := by
  apply (((hasDerivAt_const x (3.12:ℝ)).add
    (((hasDerivAt_id' x).pow 1).const_mul (21.6:ℝ))).add
    (((hasDerivAt_id' x).pow 2).const_mul (35.28:ℝ))).congr_deriv
  unfold q6
  norm_num
  ring

private theorem q6_deriv (x : ℝ) : HasDerivAt q6 (q7 x) x := by
  apply ((hasDerivAt_const x (21.6:ℝ)).add
    (((hasDerivAt_id' x).pow 1).const_mul (70.56:ℝ))).congr_deriv
  unfold q7
  norm_num

private theorem q7_deriv (x : ℝ) : HasDerivAt q7 (0) x := by
  apply (hasDerivAt_const x (70.56:ℝ)).congr_deriv
  rfl

private theorem q7_bound : ∀ x, 0 ≤ x → q7 x ≤ h 6 x := by
  apply derivative_comparison (h_deriv 6) q7_deriv
  · norm_num [q7, h, factor, moment]
  · exact h_seven_nonneg

private theorem q6_bound : ∀ x, 0 ≤ x → q6 x ≤ h 5 x := by
  apply derivative_comparison (h_deriv 5) q6_deriv
  · norm_num [q6, h, factor, moment]
  · exact q7_bound

private theorem q5_bound : ∀ x, 0 ≤ x → q5 x ≤ h 4 x := by
  apply derivative_comparison (h_deriv 4) q5_deriv
  · norm_num [q5, h, factor, moment]
  · exact q6_bound

private theorem q4_bound : ∀ x, 0 ≤ x → q4 x ≤ h 3 x := by
  apply derivative_comparison (h_deriv 3) q4_deriv
  · norm_num [q4, h, factor, moment]
  · exact q5_bound

private theorem q3_bound : ∀ x, 0 ≤ x → q3 x ≤ h 2 x := by
  apply derivative_comparison (h_deriv 2) q3_deriv
  · norm_num [q3, h, factor, moment]
  · exact q4_bound

private theorem q2_bound : ∀ x, 0 ≤ x → q2 x ≤ h 1 x := by
  apply derivative_comparison (h_deriv 1) q2_deriv
  · norm_num [q2, h, factor, moment]
  · exact q3_bound

private theorem q1_bound : ∀ x, 0 ≤ x → q1 x ≤ h 0 x := by
  apply derivative_comparison (h_deriv 0) q1_deriv
  · norm_num [q1, h, factor, moment]
  · exact q2_bound

private theorem q0_bound : ∀ x, 0 ≤ x → q0 x ≤ f x := by
  apply derivative_comparison f_deriv q0_deriv
  · norm_num [q0, f, factor, moment]
  · exact q1_bound

private theorem shifted_polynomial {t : ℝ} (ht : -1 ≤ t) :
    0 ≤ 14-91*t+329*t^2+286*t^3+100*t^4+14*t^5 := by
  rcases le_total 0 t with h|h
  · have hq : 0 ≤ 14-91*t+329*t^2 := by nlinarith only [sq_nonneg (658*t-91)]
    exact add_nonneg (add_nonneg (add_nonneg hq (by positivity)) (by positivity)) (by positivity)
  · have h₂ : 0 ≤ t^2 * (329+286*t) := mul_nonneg (sq_nonneg _) (by linarith only [ht])
    have h₄ : 0 ≤ t^4 * (100+14*t) := mul_nonneg (by positivity) (by linarith only [ht])
    linarith only [h,h₂,h₄]

private theorem polynomial {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 19 + 0.4523*x + q0 x := by
  have ht := shifted_polynomial (t := x-1) (by linarith only [hx])
  have h := mul_nonneg (sq_nonneg x) ht
  unfold q0
  linarith only [h]

/-- The eighth derivative controls the truncation on the whole positive ray. -/
theorem lower {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 19 + 0.4523*x - (19 - 18*0.4523*x) * profileDenom (-x) := by
  have h := (polynomial hx).trans (add_le_add_right (q0_bound x hx) (19+0.4523*x))
  unfold f factor moment at h
  unfold profileDenom
  simp only [neg_mul_neg,pow_zero,mul_one] at h ⊢
  linarith only [h]

end LambdaSeries

end StrictPolya.Rows
end
end

/-! ## One-sided quadratic bounds for the radial profile -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

open Real

private theorem curvature_lower {s : ℝ} (hs : 0 ≤ s) :
    0.046 ≤ profileCurvature (levelShare s) * levelProfile s := by
  have hz : levelShare s ≤ 0.062 := by
    have h := strictAnti_levelSlope.antitone hs
    rw [levelSlope_zero,levelSlope] at h
    linarith only [h]
  have hq : 0.046 ≤ profileCurvature (levelShare s) := by
    rw [profileCurvature]
    nlinarith only [hz,sq_nonneg (levelShare s - 0.062)]
  have hf : 1 ≤ levelProfile s := levelProfile_zero.ge.trans (strictMono_levelProfile.monotone hs)
  exact hq.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 0.046).trans hq) hf)

private theorem first_derivative_lower : ∀ s, 0 ≤ s → 0.4523 + 0.046*s ≤ levelProfileDeriv s := by
  have hg (s : ℝ) : HasDerivAt (fun t : ℝ => 0.4523 + 0.046*t) 0.046 s := by
    apply (((hasDerivAt_id' s).const_mul (0.046:ℝ)).const_add (0.4523:ℝ)).congr_deriv
    ring
  exact derivative_comparison hasDerivAt_levelProfileDeriv (g' := fun _ => 0.046) hg
    (by simp) (fun _ h => curvature_lower h)

theorem profile_quadratic_lower : ∀ s, 0 ≤ s →
    1 + 0.4523*s + 0.023*s^2 ≤ levelProfile s := by
  have hg (s : ℝ) :
      HasDerivAt (fun t : ℝ => 1 + 0.4523*t + 0.023*t^2) (0.4523 + 0.046*s) s := by
    apply ((((hasDerivAt_id' s).const_mul (0.4523:ℝ)).const_add 1).add
      (((hasDerivAt_id' s).pow 2).const_mul (0.023:ℝ))).congr_deriv
    norm_num
    ring
  exact derivative_comparison hasDerivAt_levelProfile hg (by simp) first_derivative_lower

private theorem profile_large_quadratic {s : ℝ} (hs : 3.8 ≤ s) :
    1 + 0.4523*s + 0.023*s^2 ≤ levelProfile (s-0.2) := by
  have hp : 0 ≤ s-0.2 := by linarith only [hs]
  apply le_trans _ (levelProfile_lower hp)
  apply le_trans _ (quadratic_le_exp_of_nonneg (mul_nonneg (by norm_num) hp))
  nlinarith only [hs,sq_nonneg (s-3.8)]

theorem Shift.quadratic_lower {d : ℕ} (a : Shift d) {ξ : Ambient d} (hs : 0 ≤ a.gap ξ) :
    1 + 0.4523*a.gap ξ + 0.023*(a.gap ξ)^2 ≤ a.weights.Q ξ := by
  rcases le_or_gt (a.gap ξ) 3.8 with hu|hu
  · rw [a.weights_Q,rowMultiplier_eq_levelProfile a.hd a.hρ a.hz ξ ((abs_of_nonneg hs).le.trans hu)]
    exact profile_quadratic_lower _ hs
  apply le_trans (profile_large_quadratic hu.le)
  have ht := taper_eq_one ((show -3.8 ≤ (0:ℝ) by norm_num).trans
    (hs.trans (radialGap_add_le a.hρ ξ)))
  rw [a.weights_Q,rowMultiplier,ht,one_mul]
  apply strictMono_levelProfile.monotone
  apply sub_le_sub_left
  have hz : 1 + a.z₀ ≤ 2 := by linarith only [(abs_le.mp a.hz).2]
  have hmul := mul_le_mul hz (centerTaper_bounds ξ).2 (centerTaper_bounds ξ).1 (by norm_num)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hmul (by norm_num : (0:ℝ) ≤ 0.1)).trans (by norm_num)

private theorem exp_seven_tenths : exp 0.7 ≤ 2.05 := by
  have h₁ := quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.3)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_pos 0.7).le
  rw [← exp_add,show (0.7:ℝ)+0.3=1 by norm_num] at h₂
  linarith only [h₂,exp_one_lt_d9]

private theorem exp_four : exp 4 ≤ 55 := by
  have hp := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 4
  rw [← exp_natCast_mul] at hp
  norm_num at hp
  exact hp.trans (by norm_num)

private theorem profile_neg_two :
    1 + 0.4523*(-2) + 0.09 ≤ levelProfile (-2) := by
  rw [levelProfile_eq_inv,← one_div,le_div_iff₀ (profileDenom_pos _), profileDenom,
    show (-0.35:ℝ)*(-2) = 0.7 by norm_num,show (-2:ℝ)*(-2) = 4 by norm_num]
  linarith only [exp_seven_tenths,exp_four]

theorem profile_negative_gap {s : ℝ} (hs : s ≤ -2) :
    1 + 0.4523*s + 0.09 ≤ levelProfile s := by
  have hx (x : ℝ) : HasDerivAt (fun x : ℝ => -x-2) (-1) x := ((hasDerivAt_id' x).neg).sub_const 2
  have hf (x : ℝ) : HasDerivAt (fun x => levelProfile (-x-2)) (-levelProfileDeriv (-x-2)) x := by
    apply ((hasDerivAt_levelProfile (-x-2)).comp x (hx x)).congr_deriv
    ring
  have hg (x : ℝ) :
      HasDerivAt (fun x : ℝ => 1 + 0.4523*(-x-2) + 0.09) (-0.4523) x := by
    apply ((((hx x).const_mul (0.4523:ℝ)).const_add 1).add_const (0.09:ℝ)).congr_deriv
    ring
  have h0 : 1 + 0.4523*(-(0:ℝ)-2) + 0.09 ≤ levelProfile (-0-2) := by
    simpa using profile_neg_two
  have hd (x : ℝ) (h : 0 ≤ x) : -0.4523 ≤ -levelProfileDeriv (-x-2) := by
    apply neg_le_neg
    rw [← levelProfileDeriv_zero]
    exact strictMono_levelProfileDeriv.monotone (by linarith only [h])
  have h := derivative_comparison hf (g' := fun _ => -0.4523) hg h0 hd (-s-2)
    (by linarith only [hs])
  rwa [show -(-s-2)-2 = s by ring] at h

end StrictPolya.Rows
end
end

/-! ## Monotone scalar envelope for the positive derivative correction -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

def lambdaMain (s : ℝ) : ℝ := 18/(1 + max (-s-2) 0) + 0.46 * max (s-10) 0

def lambdaTail (s : ℝ) : ℝ := 1/(-0.4523*s-1)

/-- The piecewise majorant L of the trial multiplier Λ. -/
def lambdaBound (s : ℝ) : ℝ := if s ≤ -2.4 then min (lambdaMain s) (lambdaTail s) else lambdaMain s

theorem lambdaMain_nonneg (s : ℝ) : 0 ≤ lambdaMain s := by
  unfold lambdaMain
  positivity

theorem lambdaTail_denom {s : ℝ} (hs : s ≤ -2.4) : 0 < -0.4523*s-1 := by
  linarith only [hs]

theorem lambdaBound_nonneg (s : ℝ) : 0 ≤ lambdaBound s := by
  rw [lambdaBound]
  split
  · rename_i h
    exact le_min (lambdaMain_nonneg s) (div_nonneg zero_le_one (lambdaTail_denom h).le)
  · exact lambdaMain_nonneg s

theorem lambdaMain_monotone : Monotone lambdaMain := by
  intro x y hxy
  apply add_le_add
  · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact add_le_add_right (max_le_max (by linarith only [hxy]) le_rfl) _
  · exact mul_le_mul_of_nonneg_left (max_le_max (by linarith only [hxy]) le_rfl) (by norm_num)

theorem lambdaTail_monotone {s t : ℝ} (hst : s ≤ t) (ht : t ≤ -2.4) :
    lambdaTail s ≤ lambdaTail t :=
  div_le_div_of_nonneg_left zero_le_one (lambdaTail_denom ht) (by linarith only [hst])

theorem lambdaBound_monotone : Monotone lambdaBound := by
  intro x y hxy
  rw [lambdaBound,lambdaBound]
  split
  · split
    · rename_i hy
      exact min_le_min (lambdaMain_monotone hxy) (lambdaTail_monotone hxy hy)
    · exact (min_le_left _ _).trans (lambdaMain_monotone hxy)
  · rename_i hx
    rw [ite_eq_right (fun hy => hx (hxy.trans hy))]
    exact lambdaMain_monotone hxy

theorem lambdaBound_measurable : Measurable lambdaBound := lambdaBound_monotone.measurable

theorem lambdaBound_le_tail {s : ℝ} (hs : s ≤ -2.4) : lambdaBound s ≤ lambdaTail s := by
  rw [lambdaBound,ite_eq_left hs]
  exact min_le_right _ _

theorem lambdaBound_le_main (s : ℝ) : lambdaBound s ≤ lambdaMain s := by
  rw [lambdaBound]
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem lambdaTail_le_main {s : ℝ} (hs : s ≤ -2.4) : lambdaTail s ≤ lambdaMain s := by
  rw [lambdaMain,max_eq_left (by linarith only [hs] : (0:ℝ) ≤ -s-2)]
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [lambdaTail,div_le_div_iff₀ (lambdaTail_denom hs) (by linarith only [hs])]
  linarith only [hs]

private theorem upper_far {s Q : ℝ} (hs : s ≤ -2.4) (hq : 0 ≤ Q) (h1 : Q < 1) :
    trialLambda s Q ≤ lambdaTail s := by
  rw [trialLambda,ite_eq_right h1.ne,lambdaTail]
  apply le_trans (sub_le_self _ hq)
  have h := lambdaTail_denom hs
  have hd : -0.4523*s-1 ≤ Q-(1+0.4523*s) := by linarith only [hq]
  apply le_trans _ (div_le_div_of_nonneg_left zero_le_one h hd)
  apply div_le_div_of_nonneg_right _ (h.le.trans hd)
  nlinarith only [hq,h1]

private theorem upper_middle {s Q : ℝ} (hs : -2.4 ≤ s) (ht : s ≤ -2) (hq : 0 ≤ Q)
    (h1 : Q < 1) (he : Q = levelProfile s) : trialLambda s Q ≤ lambdaMain s := by
  have hp := profile_negative_gap ht
  have hd : 0.09 ≤ Q-(1+0.4523*s) := by linarith only [he,hp]
  rw [trialLambda,ite_eq_right h1.ne]
  apply le_trans (sub_le_self _ hq)
  apply le_trans (b := 1 / 0.09)
  · apply le_trans _ (div_le_div_of_nonneg_left zero_le_one (by norm_num) hd)
    apply div_le_div_of_nonneg_right _ (le_trans (by norm_num) hd)
    nlinarith only [hq,h1]
  rw [lambdaMain, max_eq_left (by linarith only [ht] : (0:ℝ) ≤ -s-2)]
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [div_le_div_iff₀ (by norm_num) (by linarith only [ht])]
  linarith only [hs]

private theorem upper_near {s Q : ℝ} (hs : -2 ≤ s) (ht : s < 0)
    (h1 : Q < 1) (he : Q = levelProfile s) (ha : 1+0.4523*s < Q) :
    trialLambda s Q ≤ lambdaMain s := by
  have h := LambdaSeries.lower (x := -s) (neg_nonneg.mpr ht.le)
  rw [neg_neg] at h
  have hw : 19 + 18*0.4523*s ≤ (19-0.4523*s)*Q := by
    rw [he,levelProfile_eq_inv,← div_eq_mul_inv,le_div_iff₀ (profileDenom_pos s)]
    linarith only [h]
  rw [lambdaMain,max_eq_right (by linarith only [hs] : -s-2 ≤ (0:ℝ)),
    max_eq_right (by linarith only [ht] : s-10 ≤ (0:ℝ)),add_zero,div_one,mul_zero,add_zero,
    trialLambda,ite_eq_right h1.ne,sub_le_iff_le_add,div_le_iff₀ (sub_pos.mpr ha)]
  linarith only [hw]

private theorem upper_positive {s Q : ℝ} (hs : 0 < s) (h1 : 1 < Q)
    (ha : 1+0.4523*s < Q) (he : 1 + 0.4523*s + 0.023*s^2 ≤ Q) :
    trialLambda s Q ≤ lambdaMain s := by
  have hr : (0.4523*s)^2 / (Q-(1+0.4523*s)) ≤ 9 := by
    rw [div_le_iff₀ (sub_pos.mpr ha)]
    linarith only [he,sq_nonneg s]
  rw [trialLambda_alt h1.ne' ha,lambdaMain,max_eq_right (by linarith only [hs] : -s-2 ≤ (0:ℝ)),
    add_zero,div_one]
  linarith only [hs,hr,le_max_left (s-10) (0:ℝ)]

theorem Shift.lambda_upper {d : ℕ} (a : Shift d) (ξ : Ambient d) :
    a.Λ ξ ≤ lambdaBound (a.gap ξ) := by
  have he (h : |a.gap ξ| ≤ 3.8) : a.weights.Q ξ = levelProfile (a.gap ξ) :=
    rowMultiplier_eq_levelProfile a.hd a.hρ a.hz ξ h
  rw [lambdaBound]
  split
  · rename_i hs
    have h := upper_far hs (a.weights.nonneg ξ) (a.Q_lt_one (by linarith only [hs]))
    exact le_min (h.trans (lambdaTail_le_main hs)) h
  rename_i hs
  rcases lt_trichotomy (a.gap ξ) 0 with ht|ht|ht
  · have h := he (abs_le.mpr ⟨by linarith only [hs],by linarith only [ht]⟩)
    rcases le_total (a.gap ξ) (-2) with hu|hu
    · exact upper_middle (not_le.mp hs).le hu (a.weights.nonneg ξ) (a.Q_lt_one ht) h
    · exact upper_near hu ht (a.Q_lt_one ht) h (a.strict_tangent ξ (a.Q_lt_one ht).ne)
  · rw [Shift.Λ, (a.Q_eq_one_iff ξ).mpr ht,ht]
    norm_num [trialLambda,lambdaMain]
  · exact upper_positive ht (a.one_lt_Q ht) (a.strict_tangent ξ (a.one_lt_Q ht).ne')
      (a.quadratic_lower ht.le)

end StrictPolya.Rows
end
end

/-! ## Maximizing the input gap over one main shift and all residual variables -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

open Set

variable {d : ℕ}

abbrev BoxParam (d : ℕ) := ℝ × (Fin d → ℝ)

def shiftBox (d : ℕ) : Set (BoxParam d) := Icc (-1,0) (1,1)

theorem shiftBox_compact (d : ℕ) : IsCompact (shiftBox d) := isCompact_Icc

theorem shiftBox_nonempty (d : ℕ) : (shiftBox d).Nonempty :=
  nonempty_Icc.mpr (Prod.mk_le_mk.mpr ⟨by norm_num,zero_le_one⟩)

/-- Replace only the main variable on the unsigned axis k. -/
def replaceMain (k : Fin d) (z : Ambient d) (t : ℝ) : Ambient d :=
  WithLp.toLp 2 (fun j => if j = k then t else z j)

def variedShift (k : Fin d) (z : Ambient d) (r : BoxParam d) : Ambient d :=
  frequencyShift (replaceMain k z r.1) (WithLp.toLp 2 r.2)

theorem variedShift_apply (k : Fin d) (z : Ambient d) (r : BoxParam d) (j : Fin d) :
    variedShift k z r j =
      shiftWidth d j * (if j = k then r.1 else z j) +
        (if j.val < 1500 then 0.0005 * (r.2 j - 1/2) else 0) := rfl

theorem variedShift_continuous (k : Fin d) :
    Continuous (fun p : Ambient d × BoxParam d => variedShift k p.1 p.2) := by
  unfold variedShift frequencyShift
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  change Continuous (fun p : Ambient d × BoxParam d =>
    shiftWidth d j * (if j = k then p.2.1 else p.1 j) +
      (if j.val < 1500 then 0.0005 * (p.2.2 j - 1/2) else 0))
  by_cases h : j = k <;> by_cases hl : j.val < 1500 <;> simp only [hl,ite_true,ite_false] <;>
    simp only [h,ite_true,ite_false] <;> fun_prop

theorem variedShift_bound (k : Fin d) {z : Ambient d} (hz : ∀ j : Fin d, |z j| ≤ 1)
    {r : BoxParam d} (hr : r ∈ shiftBox d) :
    ∀ j : Fin d, |variedShift k z r j| ≤ shiftCap d j := by
  apply frequencyShift_bound
  · intro j
    change |if j = k then r.1 else z j| ≤ 1
    split
    · exact abs_le.mpr ⟨hr.1.1,hr.2.1⟩
    · exact hz _
  · intro j _
    exact ⟨hr.1.2 j,hr.2.2 j⟩

theorem variedShift_mem (k : Fin d) {z u : Ambient d} (hz : ∀ j : Fin d, |z j| ≤ 1)
    (hu : ∀ j : Fin d, j.val < 1500 → u j ∈ Icc (0:ℝ) 1) :
    ∃ r ∈ shiftBox d, variedShift k z r = frequencyShift z u := by
  let r : BoxParam d := (z k,fun j => if j.val < 1500 then u j else 0)
  have hr (j : Fin d) : r.2 j ∈ Icc (0:ℝ) 1 := by
    dsimp [r]
    split
    · exact hu _ ‹_›
    · exact ⟨le_rfl,zero_le_one⟩
  refine ⟨r,⟨⟨(abs_le.mp (hz k)).1,fun j => (hr j).1⟩,
    ⟨(abs_le.mp (hz k)).2,fun j => (hr j).2⟩⟩,?_⟩
  apply PiLp.ext
  intro j
  rw [variedShift_apply,frequencyShift_apply]
  have hm : (if j = k then r.1 else z j) = z j := by split <;> simp_all only [r]
  rw [hm]
  split
  · rename_i h
    simp only [r,h,ite_true]
  · rfl

/-- Maximum over a fixed compact box. The other main shifts are held fixed. -/
def maxGap (k : Fin d) (z ξ : Ambient d) : ℝ :=
  sSup ((fun r => radialGap (ξ + variedShift k z r)) '' shiftBox d)

theorem maxGap_continuous (k : Fin d) :
    Continuous (fun p : Ambient d × Ambient d => maxGap k p.1 p.2) := by
  apply (shiftBox_compact d).continuous_sSup
  exact (radialGap_continuous d).comp ((continuous_snd.comp continuous_fst).add
    ((variedShift_continuous k).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

theorem maxGap_attained (k : Fin d) (z ξ : Ambient d) :
    ∃ r ∈ shiftBox d, maxGap k z ξ = radialGap (ξ + variedShift k z r) ∧
      ∀ y ∈ shiftBox d, radialGap (ξ + variedShift k z y) ≤ radialGap (ξ + variedShift k z r) :=
  (shiftBox_compact d).exists_sSup_image_eq_and_ge (shiftBox_nonempty d)
    ((radialGap_continuous d).comp (continuous_const.add
      ((variedShift_continuous k).comp (continuous_const.prodMk continuous_id)))).continuousOn

theorem le_maxGap (k : Fin d) {z u : Ambient d} (hz : ∀ j : Fin d, |z j| ≤ 1)
    (hu : ∀ j : Fin d, j.val < 1500 → u j ∈ Icc (0:ℝ) 1) (ξ : Ambient d) :
    radialGap (ξ + frequencyShift z u) ≤ maxGap k z ξ := by
  obtain ⟨r,_,he,hm⟩ := maxGap_attained k z ξ
  obtain ⟨y,hy,hy'⟩ := variedShift_mem k hz hu
  rw [he,← hy']
  exact hm _ hy

theorem maxGap_independent {k : Fin d} {z z' : Ambient d}
    (hz : ∀ j, j ≠ k → z j = z' j) : maxGap k z = maxGap k z' := by
  have he : variedShift k z = variedShift k z' := by
    funext r
    apply PiLp.ext
    intro j
    rw [variedShift_apply,variedShift_apply]
    by_cases h : j = k
    · simp only [h,ite_true]
    · rw [hz j h]
  funext ξ
  rw [maxGap,maxGap,he]

end StrictPolya.Rows
end
end

/-! ## The signed input shares and uniform boundedness of the diagonal factors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ}

theorem sum_steps (f : ℕ → ℝ) :
    ∑ i : Step, f (i.val / 2) = 2 * ∑ j ∈ Finset.range 50, f j := by
  rw [← Fin.sum_univ_eq_sum_range, ← (finProdFinEquiv (m := 50) (n := 2)).sum_comp
    (fun i => f (i.val/2)),Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val]
  change f ((0+2*j.val)/2) + f ((1+2*j.val)/2) = _
  rw [show (0+2*j.val)/2 = j.val by omega,show (1+2*j.val)/2 = j.val by omega,two_mul]

/-- Share of one sign of axis i. Both signs have equal shares. -/
def inputShare (i : Step) : ℝ := 0.1 * 0.9^(i.val/2) / (2*(1-0.9^50))

theorem inputShare_pos (i : Step) : 0 < inputShare i :=
  div_pos (by positivity) (by norm_num)

theorem inputShare_sum : ∑ i, inputShare i = 1 := by
  rw [show inputShare = (fun i => (fun j : ℕ => 0.1 * 0.9^j / (2*(1-0.9^50))) (i.val/2))
    from rfl, sum_steps, ← Finset.sum_div, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
  norm_num

theorem inputShare_reciprocal (i : Step) : (inputShare i)⁻¹ ≤ 20 * (1/0.9)^(i.val/2) := by
  rw [inputShare,inv_div,div_pow,one_pow,← mul_div_assoc,mul_one]
  have h : 0 < (0.9:ℝ)^(i.val/2) := by positivity
  rw [div_le_div_iff₀ (by positivity) h]
  linarith only [h]

variable {z : Ambient d} (hd : 100000000 ≤ d) (hz : ∀ j : Fin d, |z j| ≤ 1)

theorem maxGap_le_energy (k : Fin d) (z ξ : Ambient d) :
    maxGap k z ξ ≤ (d:ℝ)/2 := by
  obtain ⟨_,_,he,_⟩ := maxGap_attained k z ξ
  rw [he,radialGap]
  exact sub_le_self _ (sq_nonneg _)

include hd hz in
theorem maxGap_weight (k : Fin d) (ξ : Ambient d) :
    jetWeight ξ ^ 2 ≤ (d:ℝ) + 59 - 2 * maxGap k z ξ := by
  obtain ⟨r,hr,he,_⟩ := maxGap_attained k z ξ
  let ρ := variedShift k z r
  have hp : ‖ρ‖^2 < 29 := shift_sq_lt hd (variedShift_bound k hz hr)
  have hn := norm_le_norm_add_norm_sub (ξ+ρ) ξ
  rw [add_sub_cancel_left] at hn
  have hx := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [jetWeight_sq,he,radialGap]
  change 1+‖ξ‖^2 ≤ (d:ℝ)+59 - 2*((d:ℝ)/2-‖ξ+ρ‖^2)
  linarith only [hp,hx,sq_nonneg (‖ξ+ρ‖-‖ρ‖)]

theorem lambda_weight_bound {D t s : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hs : s ≤ D/2) (h : t ≤ D+59-2*s) :
    lambdaBound s * t ≤ (lambdaBound (D/2) + 10) * (D+67) := by
  have hL := lambdaBound_nonneg s
  have hm := lambdaBound_monotone hs
  rcases le_or_gt s (-4) with h₁|h₁
  · have hp := lambdaTail_denom (show s ≤ -2.4 by linarith only [h₁])
    have h₂ : lambdaBound s * (-2*s) ≤ 10 := by
      apply le_trans (mul_le_mul_of_nonneg_right
        (lambdaBound_le_tail (show s ≤ -2.4 by linarith only [h₁])) (by linarith only [h₁]))
      rw [lambdaTail,div_mul_eq_mul_div,div_le_iff₀ hp]
      linarith only [h₁]
    have h₃ := mul_le_mul_of_nonneg_right hm (show 0 ≤ D+67 by linarith only [hD])
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h hL,hL,hD]
  · exact mul_le_mul (hm.trans (le_add_of_nonneg_right (by norm_num)))
      (by linarith only [h,h₁]) ht (add_nonneg (lambdaBound_nonneg _) (by norm_num))

/-- Rowwise majorant, independent of the current main parameter. -/
def rowLambda (hd : 100000000 ≤ d) (z : Ambient d) (i : Step) (ξ : Ambient d) : ℝ :=
  lambdaBound (maxGap (axis (step hd i)) z ξ)

theorem rowLambda_nonneg (i : Step) (ξ : Ambient d) : 0 ≤ rowLambda hd z i ξ :=
  lambdaBound_nonneg _

theorem rowLambda_measurable (i : Step) :
    Measurable (fun p : Ambient d × Ambient d => rowLambda hd p.1 i p.2) :=
  lambdaBound_measurable.comp (maxGap_continuous _).measurable

theorem rowLambda_independent {z' : Ambient d} (i : Step)
    (he : ∀ j, j ≠ axis (step hd i) → z j = z' j) :
    rowLambda hd z i = rowLambda hd z' i := by
  funext ξ
  rw [rowLambda,rowLambda,maxGap_independent he]

/-- Input factor for B₁, expressed relative to the Sobolev coordinate. -/
def costSymbol (hd : 100000000 ≤ d) (hz : ∀ j : Fin d, |z j| ≤ 1) (i : Step) : RealSymbol d where
  val ξ := Real.sqrt ((rowLambda hd z i ξ * jetWeight ξ ^ 2) / inputShare i)
  meas := by
    have h₁ : Measurable (fun ξ => rowLambda hd z i ξ) := by
      have h : Measurable (fun ξ : Ambient d => (z,ξ)) := measurable_const.prodMk measurable_id
      simpa only [Function.comp_def] using (rowLambda_measurable hd i).comp h
    have h₂ : Measurable (jetWeight (d := d)) := by unfold jetWeight; fun_prop
    exact ((h₁.mul (h₂.pow_const (2:ℕ))).div (measurable_const (a := inputShare i))).sqrt
  bound := by
    refine ⟨Real.sqrt (((lambdaBound ((d:ℝ)/2) + 10) * ((d:ℝ)+67)) / inputShare i),fun ξ => ?_⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (lambda_weight_bound (Nat.cast_nonneg d) (sq_nonneg (jetWeight ξ))
      (maxGap_le_energy (axis (step hd i)) z ξ) (maxGap_weight hd hz _ ξ)) (inputShare_pos i).le

theorem costSymbol_sq (i : Step) (ξ : Ambient d) :
    inputShare i * (costSymbol hd hz i ξ)^2 = rowLambda hd z i ξ * jetWeight ξ ^ 2 := by
  have hp := inputShare_pos i
  have h := mul_nonneg (rowLambda_nonneg (z := z) hd i ξ) (sq_nonneg (jetWeight ξ))
  change _ * (Real.sqrt (_ / _))^2 = _
  rw [Real.sq_sqrt (div_nonneg h hp.le),mul_div_cancel₀ _ hp.ne']

theorem costSymbol_independent {z' : Ambient d} (hz' : ∀ j : Fin d, |z' j| ≤ 1) (i : Step)
    (he : ∀ j, j ≠ axis (step hd i) → z j = z' j) :
    costSymbol hd hz i = costSymbol hd hz' i := by
  ext ξ
  simp only [costSymbol,rowLambda_independent hd i he]

end StrictPolya.Rows
end
end
