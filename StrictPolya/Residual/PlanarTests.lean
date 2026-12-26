/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.MissBounds
public import StrictPolya.Residual.Scale
public import StrictPolya.Residual.Selection
import Mathlib.Tactic

/-! # Probability estimates for the rounded determinant tests -/

/-! ## Gaussian mass of a square compared with an equal-area disk -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set
variable {x y u v a b c : ℝ}


/- The radial comparison is proved by an equivalent one-dimensional argument.
   After dividing the derivative by a positive factor, the sign is controlled
   by a convex function of the squared radius, with value one at zero. -/
private def ratioErf (u : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, exp ((4/π-1-t^2)*u)

private theorem ratioErf_le (hu : 0 ≤ u) (huv : u ≤ v) (hv : ratioErf v ≤ 1) :
    ratioErf u ≤ 1 := by
  rcases eq_or_lt_of_le huv with rfl|h
  · exact hv
  have hv' : 0 < v := lt_of_le_of_lt hu h
  let t := u/v
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one hv').mpr huv
  calc
    _ ≤ ∫ s in (0:ℝ)..1, t * exp ((4/π-1-s^2)*v) + (1-t) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro s _
      have hs := convexOn_exp.2 (x:=(4/π-1-s^2)*v) (y:=0) trivial trivial ht
        (sub_nonneg.mpr ht') (by ring)
      simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at hs
      rw [show t * ((4/π-1-s^2)*v) = (4/π-1-s^2)*u by unfold t; field_simp] at hs
      exact hs
    _ = t * ratioErf v + (1-t) := by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const,sub_zero,one_smul]
      rfl
    _ ≤ 1 := by nlinarith

private theorem ratioErf_eq (x : ℝ) :
    gaussErf x = (2/√π) * x * exp (-((4/π-1)*x^2)) * ratioErf (x^2) := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a:=0) (b:=1)
    (fun t : ℝ => exp (-t^2)) x
  simp only [zero_mul,one_mul,smul_eq_mul] at h
  rw [gaussErf_integral,← h,ratioErf,mul_assoc (_ * x),
    ← intervalIntegral.integral_const_mul (exp _)]
  simp_rw [← exp_add,show ∀ t : ℝ, -((4/π-1)*x^2)+(4/π-1-t^2)*x^2 = -(t*x)^2 by
    intro t; ring]
  ring

private def diskDefect (x : ℝ) := 1-exp (-(4/π*x^2))-gaussErf x ^ 2
private def diskSlope (x : ℝ) := (8/π)*x*exp (-(4/π*x^2))*(1-ratioErf (x^2))

private theorem diskSlope_eq (x : ℝ) :
    HasDerivAt diskDefect (diskSlope x) x := by
  have h := (((((hasDerivAt_id' x).pow 2).const_mul (4/π)).neg.exp).const_sub 1).sub
    ((gaussErf_deriv x).pow 2)
  apply h.congr_deriv
  simp only [Pi.neg_apply,Pi.pow_apply,diskSlope,gaussDensity,ratioErf_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [show exp (-(4/π*x^2)) = exp (-x^2) * exp (-((4/π-1)*x^2)) by
    rw [← exp_add];congr 1; ring]
  have hp := sq_sqrt pi_pos.le
  field_simp
  rw [hp]
  ring

theorem erf_disk (hx : 0 ≤ x) :
    gaussErf x ^ 2 ≤ 1-exp (-(4/π*x^2)) := by
  apply sub_nonneg.mp
  change 0 ≤ diskDefect x
  have hc : Continuous diskDefect :=
    continuous_iff_continuousAt.mpr fun t => (diskSlope_eq t).continuousAt
  by_cases h : ratioErf (x^2) ≤ 1
  · have hi : MonotoneOn diskDefect (Icc 0 x) := by
      apply inc_Icc_of_deriv hc.continuousOn (fun t _ => diskSlope_eq t)
      intro t ht
      have ht' := ht.1.le
      have hs := sub_nonneg.mpr
        (ratioErf_le (sq_nonneg t) (pow_le_pow_left₀ ht' ht.2.le 2) h)
      unfold diskSlope
      positivity
    have hz := hi (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
    simpa [show diskDefect 0 = 0 by simp [diskDefect]] using hz
  have hl : Tendsto (fun y : ℝ => -exp (-(4/π*y^2))) atTop (𝓝 0) := by
    simpa only [neg_zero, Function.comp_def] using
      (tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop
          (by positivity : (0:ℝ) < 4/π))).neg
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop x] with y hy
  have hi : AntitoneOn diskDefect (Icc x y) := by
    apply dec_Icc_of_deriv hc.continuousOn (fun t _ => diskSlope_eq t)
    intro t ht
    have ht' := hx.trans ht.1.le
    have hs : 1 < ratioErf (t^2) := lt_of_not_ge fun hh =>
      h (ratioErf_le (sq_nonneg x) (pow_le_pow_left₀ hx ht.1.le 2) hh)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hs.le)
  refine le_trans ?_ (hi (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy)
  unfold diskDefect
  nlinarith only [(gaussErf_range y).1,(gaussErf_range y).2]

end StrictPolya.Residual
end
end

/-! ## A moving Gaussian interval with a quadratic squared half-width -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set
variable {x y u v a b c : ℝ}


private theorem le_sinh (hx : 0 ≤ x) : x ≤ sinh x := by
  have hm : MonotoneOn (fun t => sinh t - t) (Icc 0 x) := by
    exact inc_Icc_of_deriv (by fun_prop)
      (fun t _ => (hasDerivAt_sinh t).sub (hasDerivAt_id' t))
      (fun t _ => sub_nonneg.mpr (one_le_cosh t))
  simpa using hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx

private theorem width_tanh {w : ℝ} (ha : a^2 ≤ 1) (hu : a^2/2 ≤ u)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hw : w = √(u + a^2*c^2)) :
    a^2*c*cosh (2*c*(w+b)) ≤ w*sinh (2*c*(w+b)) := by
  have hu' : 0 ≤ u := le_trans (by positivity) hu
  have hw' : 0 ≤ w := hw ▸ sqrt_nonneg _
  have hw2 : w^2 = u + a^2*c^2 := hw ▸ sq_sqrt (by positivity)
  let t := 2*c*(w+b)
  have ht : 0 ≤ t := by unfold t; positivity
  have hs : 0 ≤ sinh t := sinh_nonneg_iff.mpr ht
  have h₁ : 4 * c^2 * u ≤ sinh t ^2 := by
    have ht' : 2*c*w ≤ t := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb)
      (by positivity)
    have hw'' : u ≤ w^2 := by rw [hw2]; exact le_add_of_nonneg_right (by positivity)
    nlinarith only [pow_le_pow_left₀ (by positivity) (ht'.trans (le_sinh ht)) 2,
      mul_le_mul_of_nonneg_left hw'' (sq_nonneg c)]
  have h₂ : a^4*c^2 ≤ u*sinh t ^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hu',
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2) (sq_nonneg c)]
  have h₃ : a^4*c^2*sinh t^2 ≤ a^2*c^2*sinh t^2 := by
    gcongr ?_ * _ * _
    nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg a)]
  apply (sq_le_sq₀ (by have := cosh_pos t; change 0 ≤ a^2*c*cosh t; positivity)
    (mul_nonneg hw' hs)).mp
  rw [mul_pow,mul_pow w,cosh_sq,hw2]
  change (a^2*c)^2 * (sinh t^2 + 1) ≤ (u + a^2*c^2)*sinh t^2
  nlinarith only [h₂,h₃]

private theorem width_sign {w : ℝ} (ha : a^2 ≤ 1) (hu : a^2/2 ≤ u)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hw : w = √(u + a^2*c^2)) (hw' : 0 < w) :
    2*gaussDensity (c+(w+b))*(1+a^2*c/w) -
      2*gaussDensity (c-(w+b))*(1-a^2*c/w) ≤ 0 := by
  have h := width_tanh ha hu hb hc hw
  rw [cosh_eq,sinh_eq] at h
  unfold gaussDensity
  rw [show -(c+(w+b))^2 = -(c^2+(w+b)^2) + -(2*c*(w+b)) by ring,
    show -(c-(w+b))^2 = -(c^2+(w+b)^2) + 2*c*(w+b) by ring,
    exp_add,exp_add]
  have h' := mul_le_mul_of_nonneg_left h (exp_pos (-(c^2+(w+b)^2))).le
  field_simp
  nlinarith only [h']

theorem moving_erf (ha : a^2 ≤ 1) (hu : a^2/2 ≤ u) (hu' : 0 < u) (hb : 0 ≤ b)
    (c : ℝ) :
    gaussErf (c+(√(u+a^2*c^2)+b)) - gaussErf (c-(√(u+a^2*c^2)+b)) ≤
      2*gaussErf (√u+b) := by
  let w (t : ℝ) := √(u+a^2*t^2)
  let f (t : ℝ) := gaussErf (t+(w t+b)) - gaussErf (t-(w t+b))
  have hm (x : ℝ) : AntitoneOn f (Icc 0 x) := by
    have := gaussErf_continuous
    apply dec_Icc_of_deriv (g:=fun t => 2*gaussDensity (t+(w t+b))*(1+a^2*t/w t) -
      2*gaussDensity (t-(w t+b))*(1-a^2*t/w t)) (by unfold f w; fun_prop)
    · intro t _
      have hd : HasDerivAt (fun s => w s+b) (a^2*t/w t) t := by
        have h := (((((hasDerivAt_id' t).pow 2).const_mul (a^2)).const_add u).sqrt
          (by change u + a^2*t^2 ≠ 0; positivity)).add_const b
        apply h.congr_deriv
        simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,w]
        ring
      exact ((gaussErf_deriv _).comp t ((hasDerivAt_id' t).add hd)).sub
        ((gaussErf_deriv _).comp t ((hasDerivAt_id' t).sub hd))
    · intro t ht
      exact width_sign ha hu hb ht.1.le rfl (by positivity)
  have hz : f 0 = 2*gaussErf (√u+b) := by
    simp only [f,w,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,zero_add,zero_sub,
      gaussErf_neg]
    ring
  have he : f |c| = f c := by
    rcases le_total 0 c with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    unfold f
    rw [show w (-c) = w c by simp [w],
      show -c+(w c+b) = -(c-(w c+b)) by ring,
      show -c-(w c+b) = -(c+(w c+b)) by ring,gaussErf_neg,gaussErf_neg]
    ring
  change f c ≤ _
  rw [← hz,← he]
  exact hm _ (left_mem_Icc.mpr (abs_nonneg _)) (right_mem_Icc.mpr (abs_nonneg _))
    (abs_nonneg _)

end StrictPolya.Residual
end
end

/-! ## A Gaussian interval selected by a Lipschitz tolerance -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set
variable {x y u v a b c : ℝ}


private theorem radius_shift (x y b c : ℝ) (h : |x-y| ≤ b) :
    √(x^2+c^2) ≤ √(y^2+c^2)+b := by
  have hb := (abs_nonneg _).trans h
  apply (sqrt_le_iff).mpr
  have hx : |x| ≤ |y|+b := by
    linarith only [abs_sub_abs_le_abs_sub x y,h]
  have hy : |y| ≤ √(y^2+c^2) := le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith)
  constructor
  · positivity
  have hs := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs,add_sq,sq_abs] at hs
  nlinarith only [hs,sq_sqrt (by positivity : 0 ≤ y^2+c^2),mul_le_mul_of_nonneg_right hy hb]

private theorem move_inside (x v c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : |x-v| ≤ a*√(x^2+c^2)+(1-a)*b) :
    ∃ y, |x-y| ≤ b ∧ (y-v)^2 ≤ a^2*(y^2+c^2) := by
  by_cases hx : |x-v| ≤ b
  · exact ⟨v,hx,by rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)];positivity⟩
  have hy (y : ℝ) (h₁ : |x-y| ≤ b) (h₂ : |y-v| = |x-v|-b) :
      (y-v)^2 ≤ a^2*(y^2+c^2) := by
    have h₃ : |y-v| ≤ a*√(y^2+c^2) := by
      nlinarith only [h₂,h,mul_le_mul_of_nonneg_left (radius_shift x y b c h₁) ha]
    simpa only [sq_abs,mul_pow,sq_sqrt (by positivity : 0 ≤ y^2+c^2)] using
      pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  rcases le_total v x with h₁|h₁
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at hx
    have ht : |x-(x-b)| ≤ b := by rw [sub_sub_cancel,abs_of_nonneg hb]
    exact ⟨x-b,ht,hy _ ht (by rw [abs_of_nonneg (by linarith),abs_of_nonneg (sub_nonneg.mpr h₁)]; ring)⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h₁)] at hx
    have ht : |x-(x+b)| ≤ b := by rw [show x-(x+b) = -b by ring,abs_neg,abs_of_nonneg hb]
    exact ⟨x+b,ht,hy _ ht (by rw [abs_of_nonpos (by linarith),abs_of_nonpos (sub_nonpos.mpr h₁)]; ring)⟩

theorem moving_mass (v c : ℝ) (ha : 0 ≤ a) (ha' : a^2 < 1)
    (hu : a^2/2 ≤ u) (hu' : 0 < u) (hc : a^2*c^2 ≤ (1-a^2)*u) (hb : 0 ≤ b) :
    (∫ x in {x : ℝ | |x-v| ≤ a*√(x^2+c^2)+(1-a)*b}, gaussDensity x) ≤
      gaussErf (√u+b) := by
  let m := v/(1-a^2)
  let w := √(u+a^2*m^2)+b
  have hw : 0 ≤ w := by unfold w; positivity
  have hm : (1-a^2)*m = v := mul_div_cancel₀ v (by linarith)
  calc
    _ ≤ ∫ x in Icc (m-w) (m+w), gaussDensity x := by
      apply setIntegral_mono_set gaussDensity_integrable.integrableOn
        (Eventually.of_forall fun x => (gaussDensity_pos x).le)
      apply Eventually.of_forall
      intro x hx
      obtain ⟨y,hy,hy'⟩ := move_inside x v c ha hb hx
      have h₁ : |y-m| ≤ √(u+a^2*m^2) := by
        apply le_sqrt_of_sq_le
        rw [sq_abs]
        apply le_of_mul_le_mul_left _ (sub_pos.mpr ha')
        rw [← hm] at hy'
        nlinarith only [hy',hc]
      have h₂ : |x-m| ≤ w := by
        unfold w
        linarith only [abs_sub_le x y m,h₁,hy]
      exact ⟨by linarith only [(abs_le.mp h₂).1],by linarith only [(abs_le.mp h₂).2]⟩
    _ ≤ _ := by
      have h := gaussDensity_add_interval (x:=m-w) (y:=m+w) (by linarith) 0
      simp only [add_zero] at h
      rw [h]
      exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        (by rw [mul_comm]; exact moving_erf ha'.le hu hu' hb m)

end StrictPolya.Residual
end
end

/-! ## A uniform bound for twelve independent failed determinant tests -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set
variable {x y u v a b c : ℝ}


def failureSet : ℕ → ℝ → ℝ → Set ℝ
  | 0, _, _ => univ
  | n+1, v, x => {y : ℝ | |y-v| ≤ 0.32 * dyadic n * √(y^2+x^2) + 0.004*dyadic n}

def exponent : ℕ → ℝ
  | 0 => 1/6
  | n+1 => dyadic n ^ 2 / 27

def failBound : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, x => (1-exp (-(exponent n * max (1/2) (x^2))))^6

theorem exponent_pos (n : ℕ) : 0 < exponent n := by
  cases n <;> simp only [exponent,dyadic] <;> positivity

theorem failBound_nonneg (n : ℕ) (x : ℝ) : 0 ≤ failBound n x := by
  cases n <;> simp only [failBound] <;> positivity

theorem failBound_cont (n : ℕ) : Continuous (failBound n) := by
  cases n with
  | zero => exact continuous_const
  | succ n =>
    change Continuous (fun x : ℝ => (1-exp (-(exponent n * max (1/2) (x^2))))^6)
    fun_prop

private theorem moving_scale {t K B L E : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a^2 < 1)
    (hK : 0 < K) (hB : 0 ≤ B) (hL : K+B/0.7 ≤ L) (hE : 4*L^2 ≤ π*E)
    (haK : a^2 ≤ (1-a^2)*K^2) (hbB : b ≤ (1-a)*B) (v x : ℝ) :
    (∫ y in {y : ℝ | |y-v| ≤ a*t*√(y^2+x^2)+b*t}, gaussDensity y)^2 ≤
      1-exp (-(E*t^2 * max (1/2) (x^2))) := by
  let Y := √(max (1/2) (x^2))
  have hY : 0.7 ≤ Y := le_sqrt_of_sq_le ((by norm_num : (0.7:ℝ)^2 ≤ 1/2).trans
    (le_max_left _ _))
  have hY₀ : 0 < Y := by linarith
  have hY₂ : Y^2 = max (1/2) (x^2) := sq_sqrt (by positivity)
  have hat : (a*t)^2 ≤ a^2 := pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right ha ht') 2
  have hK' : a^2 ≤ K^2 := by nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg K)]
  have htK : (a*t)^2/2 ≤ (K*t*Y)^2 := by
    calc
      _ = a^2*t^2*(1/2) := by ring
      _ ≤ K^2*t^2*Y^2 := by gcongr; rw [hY₂];exact le_max_left _ _
      _ = _ := by ring
  have hb' : b*t ≤ (1-a*t)*(B*t) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbB.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_of_le_one_right ha ht') _) hB)) ht.le
  have hx : (a*t)^2*x^2 ≤ (1-(a*t)^2)*(K*t*Y)^2 := by
    calc
      _ = a^2*t^2*x^2 := by ring
      _ ≤ ((1-a^2)*K^2)*t^2*Y^2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right haK (sq_nonneg _))
          (hY₂.symm ▸ le_max_right _ _) (sq_nonneg _) (by have := sub_pos.mpr ha';positivity)
      _ = (1-a^2)*(K*t*Y)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left hat _) (sq_nonneg _)
  have hw : (∫ y in {y : ℝ | |y-v| ≤ a*t*√(y^2+x^2)+b*t}, gaussDensity y) ≤
      gaussErf (K*t*Y+B*t) := by
    refine le_trans ?_ ((moving_mass v x (mul_nonneg ha ht.le) (hat.trans_lt ha') htK
      (by positivity) hx (mul_nonneg hB ht.le)).trans_eq (by rw [sqrt_sq (by positivity)]))
    apply setIntegral_mono_set gaussDensity_integrable.integrableOn
      (Eventually.of_forall fun z => (gaussDensity_pos z).le)
    exact Eventually.of_forall fun z hz => le_trans hz (add_le_add_right hb' _)
  refine (pow_le_pow_left₀ (integral_nonneg fun z => (gaussDensity_pos z).le) hw 2).trans
    ((erf_disk (by positivity)).trans ?_)
  apply sub_le_sub_left
  rw [exp_le_exp,neg_le_neg_iff]
  have hL' : K*t*Y+B*t ≤ L*t*Y := by
    have h : B ≤ (L-K)*Y := by
      have h' : B ≤ (L-K)*0.7 :=
        (div_le_iff₀ (by norm_num : (0:ℝ) < 0.7)).mp (by linarith)
      exact h'.trans (mul_le_mul_of_nonneg_left hY (by linarith))
    linarith only [mul_le_mul_of_nonneg_right h ht.le]
  calc
    _ ≤ 4/π*(L*t*Y)^2 := by gcongr
    _ = 4*L^2/π*t^2*Y^2 := by ring
    _ ≤ _ := by
      rw [hY₂]
      gcongr ?_ * _ * _
      exact (div_le_iff₀ pi_pos).mpr ((mul_comm E π).symm ▸ hE)


def failRoot : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, x => √(1-exp (-(exponent n * max (1/2) (x^2))))

theorem failRoot_nonneg (n : ℕ) (x : ℝ) : 0 ≤ failRoot n x := by
  cases n <;> simp only [failRoot] <;> positivity

theorem failRoot_pow (n : ℕ) (x : ℝ) : failRoot n x ^ 12 = failBound n x := by
  cases n with
  | zero => simp [failRoot,failBound]
  | succ n =>
    have h := exponent_pos n
    rw [failRoot,failBound,show 12=2*6 by rfl,pow_mul,sq_sqrt]
    exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem failureSet_mass (n : ℕ) (v x : ℝ) :
    (∫ y in failureSet n v x, gaussDensity y) ≤ failRoot n x := by
  cases n with
  | zero => simp [failRoot,failureSet,gaussDensity_integral]
  | succ n =>
    rw [failRoot,failureSet]
    apply le_sqrt_of_sq_le
    cases n with
    | zero =>
      have h := moving_scale (a:=0.32) (b:=0.004) (K:=0.34) (B:=0.006) (L:=0.35)
        (E:=1/6) (t:=1) (by norm_num) le_rfl (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by linarith [pi_gt_three])
        (by norm_num) (by norm_num) v x
      simpa only [exponent,dyadic,pow_zero,one_pow,mul_one] using h
    | succ n =>
      have h := moving_scale (a:=0.16) (b:=0.002) (K:=0.164) (B:=0.0024) (L:=0.17)
        (E:=1/27) (dyadic_pos n) (dyadic_le n) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by linarith [pi_gt_d2])
        (by norm_num) (by norm_num) v x
      rw [exponent,show dyadic (n+1) = dyadic n / 2 by unfold dyadic;rw [pow_succ];ring,
        show 0.32*(dyadic n/2) = 0.16*dyadic n by ring,
        show 0.004*(dyadic n/2) = 0.002*dyadic n by ring,
        show dyadic n ^ 2 / 27 = 1/27 * dyadic n ^ 2 by ring]
      exact h

end StrictPolya.Residual
end
end

/-! ## Rounding a failed planar determinant test -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}

private lemma radius_bound {x y a : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ a) :
    radius (x,y) ≤ 1.415*a := by
  have ha := (abs_nonneg x).trans hx
  apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h₁ h₂
  dsimp only
  nlinarith only [h₁,h₂,sq_nonneg a]

private lemma radius_plane {x y u v e f t : ℝ} (hv : |v| ≤ |u|)
    (he : |e| ≤ 0.00025*t) (hf : |f| ≤ 0.00025*t) :
    radius (x+u/2+e,y+v/2+f) + radius (x-u/2+e,y-v/2+f) ≤
      2*√(y^2+x^2) + 1.415*|u| + 0.000708*t := by
  have ht : 0 ≤ t := by linarith only [he,abs_nonneg e]
  have he' := radius_bound he hf
  have hv' : |v/2| ≤ |u|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];gcongr
  have hu' : |u/2| ≤ |u|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ha := radius_bound hu' hv'
  have hb := radius_bound (show |-(u/2)| ≤ |u|/2 by rwa [abs_neg])
    (show |-(v/2)| ≤ |u|/2 by rwa [abs_neg])
  have h (a b c d : ℝ) : radius (a+c,b+d) ≤ radius (a,b) + radius (c,d) := by
    rw [show (a+c,b+d) = (a,b)-(-c,-d) by ext <;> simp]
    simpa only [show radius (-c,-d) = radius (c,d) by simp [radius]] using
      radius_sub (a,b) (-c,-d)
  have hx : radius (x,y) = √(y^2+x^2) := by simp [radius,add_comm]
  have hg := h x y (-(u/2)) (-(v/2))
  rw [← sub_eq_add_neg,← sub_eq_add_neg] at hg
  linarith only [h (x+u/2) (y+v/2) e f,h (x-u/2) (y-v/2) e f,h x y (u/2) (v/2),
    hg,he',ha,hb,hx,ht]

private lemma failure_plane {x y u v e f : ℝ} (hu : 0.0142 < |u|) (hv : |v| ≤ |u|)
    (he : |e| ≤ 0.00025*dyadic n) (hf : |f| ≤ 0.00025*dyadic n)
    (h : ¬ assigned (ell n) (x+u/2+e,y+v/2+f) (x-u/2+e,y-v/2+f)) :
    y ∈ failureSet (n+1) (v/u*x) x := by
  have h₀ : 0 < |u| := by linarith
  have hne := abs_pos.mp h₀
  have hh := le_of_not_gt h
  have hr := mul_le_mul_of_nonneg_left (radius_plane (x:=x) (y:=y) hv he hf)
    (ell_pos n).le
  have hx : determinant (x+u/2+e,y+v/2+f) (x-u/2+e,y-v/2+f) =
      u*(y-v/u*x)+(u*f-v*e) := by
    simp only [determinant]
    field_simp
    ring
  rw [hx] at hh
  have hy := abs_sub (u*(y-v/u*x)+(u*f-v*e)) (u*f-v*e)
  rw [add_sub_cancel_right,abs_mul u] at hy
  have he' : |u*f-v*e| ≤ 0.0005*dyadic n*|u| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hv' := mul_le_mul hv he (abs_nonneg _) (abs_nonneg _)
    linarith only [hv',mul_le_mul_of_nonneg_left hf (abs_nonneg u)]
  rw [failureSet]
  apply le_of_mul_le_mul_left _ h₀
  have ht := dyadic_pos n
  have ht' := mul_le_mul_of_nonneg_left (dyadic_le n) ht.le
  have hz := mul_le_mul_of_nonneg_left hu.le ht.le
  have hp := mul_le_mul_of_nonneg_left hu.le
    (mul_nonneg ht.le (sqrt_nonneg (y^2+x^2)))
  unfold ell at hr hh
  linarith only [hy,he',hh,hr,ht',hz,hp,ht]

open StrictPolya.Random (Sample realized)
variable {hd : 100000000 ≤ d}

def midShift (ξ η ρ : Ambient d) := (1/2:ℝ) • (ξ+η) + ρ

theorem award_failure {I : Board} {ξ η : Ambient d} {ω : Sample d}
    (h : I.award hd n ω ξ η) (l : Partner) :
    let v := ξ-η
    let z := midShift ξ η (realized hd ω).ρ
    let i := key hd I.1
    let j := key hd (mate I.1 l)
    z j ∈ failureSet n (v j/v i*z i) (z i) := by
  cases n with
  | zero => exact mem_univ _
  | succ n =>
    let i := key hd I.1
    let j := key hd (mate I.1 l)
    let ρ := (realized hd ω).ρ
    let z := midShift ξ η ρ
    let v := ξ-η
    apply failure_plane (e:=rounded hd n ω i-ρ i) (f:=rounded hd n ω j-ρ j)
      h.1.1.1 (h.1.1.2 _) (rounded_error hd n ω i) (rounded_error hd n ω j)
    have he (k : Fin d) : z k+v k/2+(rounded hd n ω k-ρ k) = (ξ+rounded hd n ω) k := by
      simp [z,midShift,v];ring
    have hf (k : Fin d) : z k-v k/2+(rounded hd n ω k-ρ k) = (η+rounded hd n ω) k := by
      simp [z,midShift,v];ring
    change ¬ assigned _ (z i+v i/2+_,z j+v j/2+_) (z i-v i/2+_,z j-v j/2+_)
    rw [he,he,hf,hf]
    exact h.2.2.1 n (by omega) l

end StrictPolya.Residual
end
end
