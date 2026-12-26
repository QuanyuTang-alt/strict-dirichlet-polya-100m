/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import StrictPolya.Geometry.Defs
public import StrictPolya.Geometry.EllipseIntegrals
public import StrictPolya.Geometry.EllipseWeight
public import StrictPolya.Geometry.OuterArc
import Mathlib.Tactic

/-! # Removing the outer taper in the resolvent estimate -/

/-! ## Complex derivative and phase separation of the reciprocal profile -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

/-- The slower and faster contributions to the complex denominator. -/
def slowTerm (w : ℂ) := ↑(0.938:ℝ) * continuedTerm 0.35 w

def fastTerm (w : ℂ) := ↑(0.062:ℝ) * continuedTerm 2 w

def profileNumerator (w : ℂ) := ↑(0.35:ℝ) * slowTerm w + 2 * fastTerm w

def continuedProfileDeriv (w : ℂ) := profileNumerator w * continuedProfile w ^ 2

def shareMix (s : ℝ) := 4 * levelShare s * (1-levelShare s)

theorem shareMix_mem (s : ℝ) : shareMix s ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := levelShare_bounds s
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr h₂.le),
    by unfold shareMix; nlinarith only [sq_nonneg (2*levelShare s-1)]⟩

theorem continuous_shareMix : Continuous shareMix := by
  have h : Continuous levelShare := continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_levelShare x).continuousAt)
  exact (continuous_const.mul h).mul (continuous_const.sub h)

theorem hasDerivAt_continuedTerm (σ : ℝ) (w : ℂ) :
    HasDerivAt (continuedTerm σ) (continuedTerm σ w * (-(σ:ℂ))) w := by
  simpa only [continuedTerm,mul_one] using! ((hasDerivAt_id' w).const_mul (-(σ:ℂ))).cexp

theorem hasDerivAt_complexMixture (w : ℂ) :
    HasDerivAt complexMixture (-profileNumerator w) w := by
  apply (((hasDerivAt_continuedTerm 0.35 w).const_mul ↑(0.938:ℝ)).add
    ((hasDerivAt_continuedTerm 2 w).const_mul ↑(0.062:ℝ))).congr_deriv
  unfold profileNumerator slowTerm fastTerm
  push_cast
  ring

theorem hasDerivAt_continuedProfile {w : ℂ} (hw : complexMixture w ≠ 0) :
    HasDerivAt continuedProfile (continuedProfileDeriv w) w := by
  apply ((hasDerivAt_complexMixture w).inv hw).congr_deriv
  rw [continuedProfileDeriv,continuedProfile,neg_neg,div_eq_mul_inv,inv_pow]

theorem continuedTerm_norm (σ : ℝ) (w : ℂ) : ‖continuedTerm σ w‖ = exp (-σ*w.re) := by
  simp [continuedTerm,Complex.norm_exp]

theorem slowTerm_norm (w : ℂ) : ‖slowTerm w‖ = 0.938 * exp (-0.35*w.re) := by
  rw [slowTerm,norm_mul,continuedTerm_norm,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]

theorem fastTerm_norm (w : ℂ) : ‖fastTerm w‖ = 0.062 * exp (-2*w.re) := by
  rw [fastTerm,norm_mul,continuedTerm_norm,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]

theorem profileDenom_norms (w : ℂ) : profileDenom w.re = ‖slowTerm w‖ + ‖fastTerm w‖ := by
  rw [profileDenom,slowTerm_norm,fastTerm_norm]

theorem share_fast (w : ℂ) : levelShare w.re = ‖fastTerm w‖ * levelProfile w.re := by
  rw [levelShare,fastTerm_norm]

theorem share_slow (w : ℂ) : 1 - levelShare w.re = ‖slowTerm w‖ * levelProfile w.re := by
  rw [share_fast,sub_eq_iff_eq_add,← add_mul,← profileDenom_norms,levelProfile_eq_inv]
  exact (mul_inv_cancel₀ (profileDenom_pos _).ne').symm

theorem profileNumerator_norm (w : ℂ) :
    ‖profileNumerator w‖ ≤ levelSlope w.re * profileDenom w.re := by
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by norm_num),
    Complex.norm_ofNat,levelSlope,share_fast,levelProfile_eq_inv]
  have h := profileDenom_pos w.re
  rw [add_mul,mul_assoc (1.65:ℝ),mul_assoc ‖fastTerm w‖,inv_mul_cancel₀ h.ne',mul_one,
    profileDenom_norms]
  exact le_of_eq (by ring)

theorem profile_cross_term (w : ℂ) :
    (slowTerm w * conj (fastTerm w)).re =
      ‖slowTerm w‖ * ‖fastTerm w‖ * cos (1.65*(-w.im)) := by
  rw [slowTerm_norm,fastTerm_norm,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    slowTerm,fastTerm,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,continuedTerm_re,continuedTerm_re,
    continuedTerm_im,continuedTerm_im,show 1.65*(-w.im) = 2*(-w.im)-0.35*(-w.im) by ring,cos_sub]
  ring

theorem profile_cos_lower {T : ℝ} (hT : T ∈ Icc (0:ℝ) 0.903) : 0.735 ≤ cos (0.825*T) := by
  have hc : 0.735 ≤ cos (0.825*0.903) :=
    (cos_bounds (x := 0.825*0.903) (c := 0.825*0.903) (e := 0) (u := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [cosSeries])
      (by norm_num [cosSeries])).1
  exact hc.trans (cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by norm_num) hT.1)
    (by linarith only [pi_gt_d20]) (mul_le_mul_of_nonneg_left hT.2 (by norm_num)))

theorem profile_cross_nonneg {w : ℂ} (hT : -w.im ∈ Icc (0:ℝ) 0.903) :
    0 ≤ (slowTerm w * conj (fastTerm w)).re := by
  rw [profile_cross_term]
  exact mul_nonneg (by positivity) (cos_nonneg_of_mem_Icc
    ⟨by linarith only [hT.1,pi_pos],by linarith only [hT.2,pi_gt_d20]⟩)

theorem profileNorm_identity (w : ℂ) :
    ‖complexMixture w‖^2 * levelProfile w.re ^ 2 =
      1 - shareMix w.re * (1 - cos (0.825*(-w.im))^2) := by
  have h₁ : complexMixture w = slowTerm w + fastTerm w := rfl
  have h₂ : (‖slowTerm w‖+‖fastTerm w‖)^2 * levelProfile w.re^2 = 1 := by
    rw [← profileDenom_norms, levelProfile_eq_inv, ← mul_pow,
      mul_inv_cancel₀ (profileDenom_pos _).ne',one_pow]
  rw [h₁,Complex.sq_norm,Complex.normSq_add,← Complex.sq_norm,← Complex.sq_norm,
    profile_cross_term,show 1.65*(-w.im) = 2*(0.825*(-w.im)) by ring,cos_two_mul,
    shareMix,share_slow,share_fast]
  linear_combination h₂

end StrictPolya
end
end

/-! ## Secant bounds for the profile and its complex derivative -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- The two denominators differ by one extra power of the squared modulus. -/
def profileSecant (m : ℕ) (s : ℝ) :=
  1 + ((1 / 0.735^2)^m-1)*shareMix s

theorem profileSecant_continuous (m : ℕ) : Continuous (profileSecant m) :=
  continuous_const.add (continuous_const.mul continuous_shareMix)

theorem profileSecant_one_le (m : ℕ) (s : ℝ) : 1 ≤ profileSecant m s :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    (shareMix_mem s).1)

theorem profileSecant_sq (s : ℝ) : profileSecant 1 s ^ 2 ≤ profileSecant 2 s := by
  have h := mul_nonneg (shareMix_mem s).1 (sub_nonneg.mpr (shareMix_mem s).2)
  unfold profileSecant
  norm_num
  linarith only [h]

variable {w : ℂ}

theorem ellipse_mixture_ne (h : -w.im ∈ Icc (0:ℝ) 0.903) : complexMixture w ≠ 0 :=
  complexMixture_ne_zero ⟨h.1,h.2.trans (by norm_num)⟩

theorem ellipse_profile_ne (h : -w.im ∈ Icc (0:ℝ) 0.903) : continuedProfile w ≠ 0 :=
  inv_ne_zero (ellipse_mixture_ne h)

theorem ellipse_profile_norm (h : -w.im ∈ Icc (0:ℝ) 0.903) :
    ‖continuedProfile w‖ ≤ levelProfile w.re / 0.735 := by
  have hp := levelProfile_pos w.re
  rw [continuedProfile,norm_inv,inv_le_comm₀
    (norm_pos_iff.mpr (ellipse_mixture_ne h)) (by positivity),inv_div]
  exact (div_le_div_of_nonneg_right (profile_cos_lower h) hp.le).trans
    (complexMixture_norm_lower w)

theorem profile_secant_denominator (h : -w.im ∈ Icc (0:ℝ) 0.903) :
    1 ≤ ‖complexMixture w‖^2 * levelProfile w.re^2 * profileSecant 1 w.re := by
  rw [profileNorm_identity]
  have hh : 1 - shareMix w.re * (1-0.735^2) ≤
      1 - shareMix w.re * (1 - cos (0.825*(-w.im))^2) :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (pow_le_pow_left₀ (by norm_num) (profile_cos_lower h) 2) _) (shareMix_mem _).1) _
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (le_trans zero_le_one (profileSecant_one_le 1 _)))
  have hh' := mul_nonneg (shareMix_mem w.re).1 (sub_nonneg.mpr (shareMix_mem w.re).2)
  unfold profileSecant
  norm_num
  linarith only [hh']

theorem profile_secant (h : -w.im ∈ Icc (0:ℝ) 0.903) :
    ‖continuedProfile w‖^2 ≤ levelProfile w.re^2 * profileSecant 1 w.re := by
  have hm := norm_pos_iff.mpr (ellipse_mixture_ne h)
  rw [continuedProfile,norm_inv,inv_pow,inv_le_iff_one_le_mul₀ (by positivity),
    mul_comm _ (‖complexMixture w‖^2),← mul_assoc]
  exact profile_secant_denominator h

theorem derivative_secant (h : -w.im ∈ Icc (0:ℝ) 0.903) :
    ‖continuedProfileDeriv w‖^2 ≤
      levelProfile w.re^2 * levelSlope w.re^2 * profileSecant 2 w.re := by
  have hp := levelProfile_pos w.re
  have hd := profileDenom_pos w.re
  rw [continuedProfileDeriv,norm_mul,norm_pow,mul_pow]
  calc
    _ ≤ (levelSlope w.re * profileDenom w.re)^2 *
        (levelProfile w.re^2 * profileSecant 1 w.re)^2 :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (profileNumerator_norm w) 2)
        (pow_le_pow_left₀ (sq_nonneg _) (profile_secant h) 2) (by positivity) (by positivity)
    _ = levelProfile w.re^2 * levelSlope w.re^2 * profileSecant 1 w.re^2 := by
      rw [levelProfile_eq_inv]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (profileSecant_sq _) (by positivity)

end StrictPolya
end
end

/-! ## Positive logarithmic slope of the continued modulus -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
open scoped ComplexConjugate InnerProductSpace
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

/-- The logarithmic derivative of the profile on its domain of analyticity. -/
def complexSlope (w : ℂ) := profileNumerator w / complexMixture w

/-- The point with radial variable s and negative imaginary part T. -/
def horizontalArg (s T : ℝ) : ℂ := (s:ℂ) - ↑T * Complex.I

@[simp] theorem horizontalArg_re (s T : ℝ) : (horizontalArg s T).re = s := by simp [horizontalArg]

@[simp] theorem horizontalArg_im (s T : ℝ) : -(horizontalArg s T).im = T := by simp [horizontalArg]

theorem horizontalArg_continuous (T : ℝ) : Continuous (fun s => horizontalArg s T) := by
  unfold horizontalArg
  fun_prop

theorem complexSlope_identity (w : ℂ) :
    continuedProfileDeriv w = complexSlope w * continuedProfile w := by
  rw [continuedProfileDeriv,complexSlope,continuedProfile,div_eq_mul_inv,sq,mul_assoc]

theorem complexSlope_re {w : ℂ} (hw : -w.im ∈ Icc (0:ℝ) 0.903) :
    0.35 ≤ (complexSlope w).re := by
  have hp := Complex.normSq_pos.mpr (ellipse_mixture_ne hw)
  have ha := profile_cross_nonneg hw
  have hb : 0 ≤ (fastTerm w).re^2 + (fastTerm w).im^2 := by positivity
  rw [Complex.mul_re,Complex.conj_re,Complex.conj_im] at ha
  rw [complexSlope,Complex.div_re,← add_div,le_div_iff₀ hp,
    show complexMixture w = slowTerm w + fastTerm w by rfl,profileNumerator,Complex.normSq_apply]
  norm_num [Complex.mul_re,Complex.mul_im]
  linarith only [ha,hb]

theorem profile_deriv_inner (w : ℂ) :
    ⟪continuedProfile w,continuedProfileDeriv w⟫_ℝ =
      (complexSlope w).re * ‖continuedProfile w‖^2 := by
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply,complexSlope_identity,mul_assoc,
    Complex.mul_conj, Complex.sq_norm]
  exact Complex.re_mul_ofReal _ _

variable {T : ℝ}

theorem horizontal_ne (ht : T ∈ Icc (0:ℝ) 0.903) (s : ℝ) :
    complexMixture (horizontalArg s T) ≠ 0 :=
  ellipse_mixture_ne (by rwa [horizontalArg_im])

theorem horizontal_deriv (ht : T ∈ Icc (0:ℝ) 0.903) (s : ℝ) :
    HasDerivAt (fun y => continuedProfile (horizontalArg y T))
      (continuedProfileDeriv (horizontalArg s T)) s := by
  have ha : HasDerivAt (fun y => horizontalArg y T) (1:ℂ) s := by
    simpa only [horizontalArg,Complex.ofReal_one] using!
      (hasDerivAt_id' s).ofReal_comp.sub_const ((T:ℂ)*Complex.I)
  simpa only [Function.comp_def,mul_one] using!
    (hasDerivAt_continuedProfile (horizontal_ne ht s)).comp s ha

theorem horizontal_norm_deriv (ht : T ∈ Icc (0:ℝ) 0.903) (s : ℝ) :
    HasDerivAt (fun y => ‖continuedProfile (horizontalArg y T)‖)
      ((complexSlope (horizontalArg s T)).re * ‖continuedProfile (horizontalArg s T)‖) s := by
  have hp : 0 < ‖continuedProfile (horizontalArg s T)‖ :=
    norm_pos_iff.mpr (inv_ne_zero (horizontal_ne ht s))
  have hh := (horizontal_deriv ht s).norm_sq.sqrt (sq_pos_of_pos hp).ne'
  simp only [sqrt_sq (norm_nonneg _),profile_deriv_inner] at hh
  apply hh.congr_deriv
  field_simp

def horizontalModulus (a T s : ℝ) := a * ‖continuedProfile (horizontalArg s T)‖

def horizontalModulusDeriv (a T s : ℝ) :=
  (complexSlope (horizontalArg s T)).re * horizontalModulus a T s

theorem horizontalModulus_deriv (ht : T ∈ Icc (0:ℝ) 0.903) (a s : ℝ) :
    HasDerivAt (horizontalModulus a T) (horizontalModulusDeriv a T s) s := by
  apply ((horizontal_norm_deriv ht s).const_mul a).congr_deriv
  exact mul_left_comm _ _ _

theorem horizontalModulus_pos (ht : T ∈ Icc (0:ℝ) 0.903) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    0 < horizontalModulus a T s :=
  mul_pos ha (norm_pos_iff.mpr (inv_ne_zero (horizontal_ne ht s)))

theorem horizontalModulus_growth (ht : T ∈ Icc (0:ℝ) 0.903) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    0.35 * horizontalModulus a T s ≤ horizontalModulusDeriv a T s :=
  mul_le_mul_of_nonneg_right (complexSlope_re (w := horizontalArg s T) (by rwa [horizontalArg_im]))
    (horizontalModulus_pos ht ha s).le

theorem horizontalModulus_strictMono (ht : T ∈ Icc (0:ℝ) 0.903) {a : ℝ} (ha : 0 < a) :
    StrictMono (horizontalModulus a T) :=
  strictMono_of_deriv_pos fun s => by
    rw [(horizontalModulus_deriv ht a s).deriv]
    exact lt_of_lt_of_le (mul_pos (by norm_num) (horizontalModulus_pos ht ha s))
      (horizontalModulus_growth ht ha s)

end StrictPolya
end
end

/-! ## Sector and distance estimates for the continued profile -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {T ψ : ℝ} {w z : ℂ}

theorem ellipse_sin_cmp (ht : T ∈ Icc 0 0.903) :
    sin (0.35*T) ≤ sin (2*T) := by
  have hp := Real.pi_gt_three
  rcases le_total (2*T) (π/2) with h|h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1]) h (by linarith [ht.1])
  · rw [← sin_pi_sub (2*T)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1])
      (by linarith) (by linarith [ht.2])

theorem ellipse_sin_nonneg (ht : T ∈ Icc 0 0.903) : 0 ≤ sin (0.35*T) :=
  sin_nonneg_of_mem_Icc ⟨by linarith [ht.1],by linarith [ht.2,pi_gt_three]⟩

theorem ellipse_cos_nonneg (ht : T ∈ Icc 0 0.903) : 0 ≤ cos (0.35*T) :=
  cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,pi_gt_three],by linarith [ht.2,pi_gt_three]⟩

theorem ellipse_sin_lower (ht : T ∈ Icc 0 0.903) :
    0.68*T ≤ 2*0.9988*sin (0.35*T) := by
  have h₁ := sin_ge_sub_cube (show 0 ≤ 0.35*T by linarith [ht.1])
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) ht.1
  linarith only [h₁,h₂,ht.1]

theorem mixture_cone (ht : -w.im ∈ Icc 0 0.903) :
    ‖complexMixture w‖ * sin (0.35 * -w.im) ≤ (complexMixture w).im := by
  have h₁ : ‖complexMixture w‖ ≤ profileDenom w.re := by
    rw [profileDenom_norms]
    exact norm_add_le _ _
  apply (mul_le_mul_of_nonneg_right h₁ (ellipse_sin_nonneg ht)).trans
  simp only [complexMixture,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,continuedTerm_im,profileDenom,add_mul,mul_assoc]
  gcongr
  exact ellipse_sin_cmp ht

theorem continuedProfile_cone (ht : -w.im ∈ Icc 0 0.903) :
    ‖continuedProfile w‖ * sin (0.35 * -w.im) ≤ -(continuedProfile w).im := by
  have hp := norm_pos_iff.mpr (ellipse_mixture_ne ht)
  rw [continuedProfile,norm_inv,Complex.inv_im,Complex.normSq_eq_norm_sq,neg_div,neg_neg,
    le_div_iff₀ (sq_pos_of_pos hp)]
  apply le_trans _ (mixture_cone ht)
  field_simp
  exact le_rfl

/-- The sector cone expressed in Cartesian coordinates. -/
theorem cone_components (hc : ‖w‖ * sin ψ ≤ -w.im) (hs : 0 ≤ sin ψ) (hp : 0 ≤ cos ψ) :
    w.im ≤ 0 ∧ w.re ≤ ‖w‖ * cos ψ := by
  have ha := mul_nonneg (norm_nonneg w) hs
  refine ⟨neg_nonneg.mp (ha.trans hc),?_⟩
  have he : ‖w‖^2 = w.re^2 + w.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) hp)
  rw [mul_pow,show cos ψ ^ 2 = 1 - sin ψ ^ 2 by linarith only [sin_sq_add_cos_sq ψ]]
  have hh := pow_le_pow_left₀ ha hc 2
  rw [mul_pow,neg_sq] at hh
  linarith only [hh,he]

theorem cone_distance (hc : ‖w‖ * sin ψ ≤ -w.im) (hs : 0 ≤ sin ψ) (hp : 0 ≤ cos ψ)
    (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) :
    (‖w‖ - z.re * cos ψ)^2 + (z.re * sin ψ)^2 ≤ ‖z-w‖^2 := by
  obtain ⟨h₁,h₂⟩ := cone_components hc hs hp
  have he : ‖w‖^2 = w.re^2 + w.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,mul_pow,sin_sq]
  linarith only [he,mul_le_mul_of_nonneg_left h₂ hr,
    mul_nonpos_of_nonneg_of_nonpos hi h₁,sq_nonneg z.im]

theorem cone_smul (hc : ‖w‖ * sin ψ ≤ -w.im) {a : ℝ} (ha : 0 ≤ a) :
    ‖(a:ℂ)*w‖ * sin ψ ≤ -((a:ℂ)*w).im := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha,mul_assoc,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,← mul_neg]
  exact mul_le_mul_of_nonneg_left hc ha

theorem profile_distance (ht : -w.im ∈ Icc 0 0.903)
    {a Δ : ℝ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) (hgap : 2*Δ ≤ 0.68 * -w.im)
    (hr : 0.9988 ≤ z.re) (hi : 0 ≤ z.im) :
    (a * ‖continuedProfile w‖ - z.re * cos (0.35 * -w.im))^2 + Δ^2 ≤
      ‖z - (a:ℂ)*continuedProfile w‖^2 := by
  have he := cone_distance (cone_smul (continuedProfile_cone ht) ha)
    (ellipse_sin_nonneg ht) (ellipse_cos_nonneg ht) (by linarith : 0 ≤ z.re) hi
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha] at he
  refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ hΔ ?_ 2)) he
  exact le_trans (by linarith only [hgap,ellipse_sin_lower ht] :
    Δ ≤ 0.9988 * sin (0.35 * -w.im)) (mul_le_mul_of_nonneg_right hr (ellipse_sin_nonneg ht))

end StrictPolya
end
end

/-! ## Moments of the fast exponential share under the squared profile -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Density times the n-th power of the fast exponential share. -/
def shareDensity (n : ℕ) (s : ℝ) := exp (-s) * levelProfile s ^ 2 * levelShare s ^ n

/-- Rational moment coefficients of the beta law. -/
def shareMoment : ℕ → ℝ
  | 0 => 1
  | n+1 => (2/11 + n) / (2+n) * shareMoment n

theorem continuous_levelShare : Continuous levelShare :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_levelShare x).continuousAt

theorem continuous_levelSlope : Continuous levelSlope :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_levelSlope x).continuousAt

theorem shareDensity_pos (n : ℕ) (s : ℝ) : 0 < shareDensity n s :=
  mul_pos (mul_pos (exp_pos _) (sq_pos_of_pos (levelProfile_pos _)))
    (pow_pos (levelShare_bounds s).1 _)

theorem shareDensity_integrable (n : ℕ) : Integrable (shareDensity n) := by
  have h₀ : Integrable (fun s => exp (-s) * levelProfile s^2) :=
    mixedProfile_integrable (.inr rfl) (by norm_num) (by norm_num)
  apply h₀.mul_bdd (continuous_levelShare.pow n).aestronglyMeasurable (c := 1)
  filter_upwards with s
  obtain ⟨h₁,h₂⟩ := levelShare_bounds s
  rw [Pi.pow_apply,Real.norm_of_nonneg (pow_nonneg h₁.le _)]
  exact pow_le_one₀ h₁.le h₂.le

theorem shareDensity_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (shareDensity n)
      (1.65*(2+n)*shareDensity (n+1) s - 1.65*(2/11+n)*shareDensity n s) s := by
  have he := (hasDerivAt_id' s).neg.exp
  have hw := (he.mul ((hasDerivAt_levelProfile s).fun_pow 2)).mul
    ((hasDerivAt_levelShare s).fun_pow n)
  apply hw.congr_deriv
  simp only [shareDensity,levelProfileDeriv,levelSlope,Pi.neg_apply,Pi.mul_apply]
  cases n with
  | zero => norm_num;ring
  | succ n =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    ring

theorem shareDensity_integral (n : ℕ) :
    (∫ s, shareDensity n s) = shareMoment n * profileIntegral 2 0.938 0.062 := by
  induction n with
  | zero =>
    simp only [shareDensity,shareMoment,pow_zero,mul_one,one_mul,profileIntegral]
    rfl
  | succ n ih =>
    have h₁ := (shareDensity_integrable (n+1)).const_mul (1.65*(2+(n:ℝ)))
    have h₂ := (shareDensity_integrable n).const_mul (1.65*(2/11+(n:ℝ)))
    have h := integral_eq_zero_of_hasDerivAt_of_integrable (shareDensity_deriv n)
      (h₁.sub h₂) (shareDensity_integrable n)
    rw [integral_sub h₁ h₂,integral_const_mul,integral_const_mul,ih] at h
    rw [shareMoment]
    have hp : 0 < 2+(n:ℝ) := by positivity
    field_simp
    linarith only [h]

/-- A secant-weighted share moment. -/
def secantDensity (k n : ℕ) (s : ℝ) := shareDensity n s * profileSecant k s

def secantMoment (k n : ℕ) :=
  shareMoment n + 4*((1/0.735^2)^k-1)*(shareMoment (n+1)-shareMoment (n+2))

theorem secantDensity_integral (k n : ℕ) :
    Integrable (secantDensity k n) ∧
    (∫ s, secantDensity k n s) = secantMoment k n * profileIntegral 2 0.938 0.062 := by
  let c : ℝ := 4*((1/0.735^2)^k-1)
  have he (s) : secantDensity k n s =
      shareDensity n s + c * (shareDensity (n+1) s - shareDensity (n+2) s) := by
    simp only [secantDensity,shareDensity,profileSecant,shareMix,c,pow_add,pow_one]
    ring
  have hi := shareDensity_integrable
  have ht := ((hi (n+1)).sub (hi (n+2))).const_mul c
  have hh : Integrable (secantDensity k n) := ((hi n).add ht).congr
    (ae_of_all _ fun s => (he s).symm)
  refine ⟨hh,?_⟩
  simp_rw [he]
  have ht' : Integrable (fun s => c * (shareDensity (n+1) s - shareDensity (n+2) s)) := ht
  rw [integral_add (hi n) ht',integral_const_mul,integral_sub (hi _) (hi _)]
  simp_rw [shareDensity_integral]
  unfold secantMoment c
  ring

end StrictPolya
end
end

/-! ## Bounds for horizontal profile integrals -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem profileSecant_nonneg (k : ℕ) (s : ℝ) : 0 ≤ profileSecant k s := by
  exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1/0.735^2))) (shareMix_mem s).1)

theorem secantDensity_cap (k n : ℕ) :
    IntegralCap volume (secantDensity k n) (secantMoment k n * 5.37) := by
  obtain ⟨hi,he⟩ := secantDensity_integral k n
  have hp := ae_of_all volume fun s => mul_nonneg
    (shareDensity_pos n s).le (profileSecant_nonneg k s)
  refine ⟨hi,hp,?_⟩
  have h := integral_nonneg_of_ae (f := secantDensity k n) hp
  rw [he] at h ⊢
  obtain ⟨h₁,h₂⟩ := profileIntegral_standard_two
  exact mul_le_mul_of_nonneg_left h₂.le (nonneg_of_mul_nonneg_left h (by linarith))

theorem measurable_continuedTerm (σ : ℝ) : Measurable (continuedTerm σ) := by
  unfold continuedTerm
  fun_prop

theorem measurable_continuedProfile : Measurable continuedProfile := by
  unfold continuedProfile complexMixture
  exact ((measurable_const.mul (measurable_continuedTerm _)).add
    (measurable_const.mul (measurable_continuedTerm _))).inv

theorem measurable_continuedProfileDeriv : Measurable continuedProfileDeriv := by
  unfold continuedProfileDeriv profileNumerator slowTerm fastTerm
  exact ((measurable_const.mul (measurable_const.mul (measurable_continuedTerm _))).add
    (measurable_const.mul (measurable_const.mul (measurable_continuedTerm _)))).mul
      (measurable_continuedProfile.pow_const _)

theorem profile_cap {T : ℝ} (ht : T ∈ Icc 0 0.903) :
    IntegralCap volume (fun s => exp (-s)*‖continuedProfile (horizontalArg s T)‖^2) 6.38 := by
  have h := (secantDensity_cap 1 0).mono
    (show secantMoment 1 0 * 5.37 ≤ 6.38 by norm_num [secantMoment,shareMoment])
  apply h.dominate
  · exact ((measurable_id.neg.exp).mul
      ((measurable_continuedProfile.comp (horizontalArg_continuous T).measurable).norm.pow_const 2)).aestronglyMeasurable
  · exact ae_of_all _ fun s => by positivity
  · filter_upwards with s
    have he := profile_secant (w := horizontalArg s T) (by rwa [horizontalArg_im])
    rw [horizontalArg_re] at he
    simp only [secantDensity,shareDensity,pow_zero,mul_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (exp_pos _).le

theorem derivative_cap {T : ℝ} (ht : T ∈ Icc 0 0.903) :
    IntegralCap volume (fun s => exp (-s)*‖continuedProfileDeriv (horizontalArg s T)‖^2)
      4.09 := by
  have h := ((secantDensity_cap 2 0).const_mul (by norm_num : (0:ℝ) ≤ 0.35^2)).add
    (((secantDensity_cap 2 1).const_mul (by norm_num : (0:ℝ) ≤ 2*0.35*1.65)).add
    ((secantDensity_cap 2 2).const_mul (by norm_num : (0:ℝ) ≤ 1.65^2)))
  refine (h.mono (c := 4.09) (by norm_num [secantMoment,shareMoment])).dominate ?_ ?_ ?_
  · exact ((measurable_id.neg.exp).mul
      ((measurable_continuedProfileDeriv.comp (horizontalArg_continuous T).measurable).norm.pow_const 2)).aestronglyMeasurable
  · exact ae_of_all _ fun s => by positivity
  · filter_upwards with s
    have he := derivative_secant (w := horizontalArg s T) (by rwa [horizontalArg_im])
    rw [horizontalArg_re] at he
    apply (mul_le_mul_of_nonneg_left he (exp_pos (-s)).le).trans_eq
    simp only [levelSlope,secantDensity,shareDensity]
    ring

end StrictPolya
end
end

/-! ## Squared profile and argument derivative after the offset -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

def radialFactor (j : ℕ) : ℝ := if j < 50 then 1.006 else 1.09

def derivCap (j : ℕ) : ℝ := if j < 50 then 4.4 else 5

theorem radialFactor_pos (j : ℕ) : 0 < radialFactor j := by
  unfold radialFactor
  split <;> norm_num

theorem radialFactor_le (j : ℕ) : radialFactor j ≤ 1.09 := by
  unfold radialFactor
  split <;> norm_num

theorem exp_height_le : exp (0.18^2) ≤ 1.033 :=
  (exp_bounds (l := 1) (by norm_num) (by norm_num [expSeries]) (by norm_num [expSeries])).2

theorem loweredRadius_weight (d : ℕ) {a b : ℝ} (ha : a ≤ 0.18^2) (hb : 0 ≤ b)
    (H s : ℝ) :
    exp (-s) ≤ 1.033 * exp (-loweredRadius d a b H s) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right exp_height_le (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only [loweredRadius_upper d ha hb H s]

theorem loweredRadius_cap (hd : 100000000 ≤ d)
    {a b : ℝ} (ha : a ≤ 0.18^2) (hb : b ∈ Icc 0 0.2) (H : ℝ)
    {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f) (fp : ∀ x, 0 ≤ f x)
    (hi : IntegralCap volume (fun s => exp (-s) * f s) C) :
    IntegralCap volume (fun s => exp (-s) * f (loweredRadius d a b H s))
      (1.033/0.999999*C) := by
  let S : Set ℝ := {-H,0.002*d-H}
  have hS : S.Finite := by unfold S; simp
  have haS : ∀ᵐ x, x ∈ Sᶜ := by
    rw [ae_iff]
    simpa using hS.measure_zero (μ := volume)
  have hp := hi.pullback (fun s => mul_nonneg (exp_pos _).le (fp _))
    hS.measurableSet.compl haS (loweredRadius_deriv hd a b H)
    (loweredRadius_strictMono hd hb a H).injective.injOn
  apply (hp.const_mul (by norm_num : (0:ℝ) ≤ 1.033/0.999999)).dominate
  · exact (measurable_id.neg.exp.mul (hf.comp
      (continuous_loweredRadius d a b H).measurable)).aestronglyMeasurable
  · exact ae_of_all _ fun s => mul_nonneg (exp_pos _).le (fp _)
  · filter_upwards with s
    have hh := (loweredRadiusDeriv_lower hd hb H s).trans (le_abs_self _)
    have h₁ := mul_le_mul_of_nonneg_right (loweredRadius_weight d ha hb.1 H s)
      (fp (loweredRadius d a b H s))
    refine h₁.trans ?_
    rw [← mul_assoc,mul_assoc (1.033:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hh]) (mul_nonneg (exp_pos _).le (fp _))

theorem profile_shifted_cap (hd : 100000000 ≤ d)
    {a b T : ℝ} (ha : a ≤ 0.18^2) (hb : b ∈ Icc 0 0.2) (ht : T ∈ Icc 0 0.903)
    (H : ℝ) (j : ℕ) :
    IntegralCap volume (fun s => radialFactor j *
      (exp (-s) * ‖continuedProfile (horizontalArg (loweredRadius d a b H s) T)‖^2))
        (massCap j) := by
  have h := loweredRadius_cap hd ha hb H
    ((measurable_continuedProfile.comp (horizontalArg_continuous T).measurable).norm.pow_const 2)
    (fun s => sq_nonneg _) (profile_cap ht)
  apply (h.const_mul (radialFactor_pos j).le).mono
  unfold radialFactor massCap
  split <;> norm_num

theorem derivative_shifted_cap (hd : 100000000 ≤ d)
    {a b T : ℝ} (ha : a ≤ 0.18^2) (hb : b ∈ Icc 0 0.2) (ht : T ∈ Icc 0 0.903)
    (H : ℝ) (j : ℕ) :
    IntegralCap volume (fun s => radialFactor j *
      (exp (-s) * ‖continuedProfileDeriv (horizontalArg (loweredRadius d a b H s) T)‖^2))
        (derivCap j) := by
  have h := loweredRadius_cap hd ha hb H
    ((measurable_continuedProfileDeriv.comp
      (horizontalArg_continuous T).measurable).norm.pow_const 2)
    (fun s => sq_nonneg _) (derivative_cap ht)
  apply (h.const_mul (radialFactor_pos j).le).mono
  unfold radialFactor derivCap
  split <;> norm_num

end Early

end StrictPolya
end
end

/-! ## Profile decay on the derivative support of the outer taper -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

theorem levelProfile_fast (s : ℝ) : levelProfile s ≤ exp (2*s)/0.062 := by
  rw [levelProfile_eq_inv,← one_div]
  have hp : 0 < 0.062 * exp (-2*s) := by positivity
  refine le_trans (one_div_le_one_div_of_le hp
    (show 0.062*exp (-2*s) ≤ profileDenom s by
      rw [profileDenom]; exact le_add_of_nonneg_left (by positivity))) ?_
  rw [neg_mul,exp_neg]
  exact le_of_eq (by field_simp)

theorem norm_profile_fast {s : ℝ} {w : ℂ} (ht : -w.im ∈ Icc 0 0.903)
    (hs : w.re ≤ s + 0.18^2) :
    ‖continuedProfile w‖ ≤ 24*exp (2*s) := by
  have he : exp (2*0.18^2) ≤ 1.08 :=
    (exp_bounds (l:=0) (by norm_num) (by norm_num [expSeries]) (by norm_num [expSeries])).2
  have h₁ := (exp_le_exp.mpr (show 2*w.re ≤ 2*s+2*0.18^2 by linarith only [hs]))
  rw [exp_add] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  refine (ellipse_profile_norm ht).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  refine (levelProfile_fast w.re).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  linarith only [h₂,exp_pos (2*s)]

theorem norm_profile_taper {s : ℝ} {w : ℂ} (ht : -w.im ∈ Icc 0 0.903)
    (hs : w.re ≤ s + 0.18^2) (hs' : s ≤ -3.8) : ‖continuedProfile w‖ ≤ 0.02 := by
  have he : exp (2*(-3.8)) ≤ 0.0006 :=
    (exp_bounds_scaled (n := 8) (l := 0) (by norm_num) (by norm_num)
      (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).2
  have h₁ := exp_le_exp.mpr (show 2*s ≤ 2*(-3.8) by linarith only [hs'])
  linarith only [norm_profile_fast ht hs,h₁,he]

/-- A squared profile envelope restricted to the outer taper transition. -/
def tailProfile (s : ℝ) : ℝ := if s ≤ -3.8 then 576 * exp (4*s) else 0

theorem tailProfile_nonneg (s : ℝ) : 0 ≤ tailProfile s := by
  unfold tailProfile
  split <;> positivity

theorem tailProfile_measurable : Measurable tailProfile := by
  unfold tailProfile
  exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

theorem norm_sq_le_tailProfile {s : ℝ} {w : ℂ} (ht : -w.im ∈ Icc 0 0.903)
    (hs : w.re ≤ s + 0.18^2) (hs' : s ≤ -3.8) :
    ‖continuedProfile w‖^2 ≤ tailProfile s := by
  rw [tailProfile,ite_eq_left hs',show 4*s = 2*s+2*s by ring,exp_add]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_profile_fast ht hs) 2).trans_eq ?_
  ring

theorem tailProfile_cap (j : ℕ) :
    IntegralCap volume (fun s => radialFactor j * (exp (-s) * tailProfile s)) 0.01 := by
  have hh : IntegralCap volume ((Iic (-3.8:ℝ)).indicator (fun s => exp (3*s))) 0.00001 := by
    refine ⟨(integrable_indicator_iff measurableSet_Iic).mpr
      (integrableOn_exp_mul_Iic (by norm_num) _),
      ae_of_all _ (indicator_nonneg (fun _ _ => (exp_pos _).le)),?_⟩
    rw [integral_indicator measurableSet_Iic,integral_exp_mul_Iic (by norm_num)]
    have he : exp (3*(-3.8)) ≤ 0.000025 :=
      (exp_bounds_scaled (n := 12) (l := 0) (by norm_num) (by norm_num)
        (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).2
    linarith only [he]
  have he : (fun s => exp (-s) * tailProfile s) =
      fun s => 576 * (Iic (-3.8:ℝ)).indicator (fun s => exp (3*s)) s := by
    funext s
    simp only [tailProfile,indicator,mem_Iic]
    split
    · rw [mul_left_comm,← exp_add]; ring_nf
    · simp
  have ha := (hh.const_mul (by norm_num : (0:ℝ) ≤ 576))
  rw [← he] at ha
  exact (ha.const_mul (radialFactor_pos j).le).mono (by linarith only [radialFactor_le j])

end Early

end StrictPolya
end
end

/-! ## Sharp weighted profile bound and the Lorentzian integral -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

/-- A supporting line for the exponential using a logarithmic bound. -/
theorem exp_line {u L : ℝ} (hu : 0 < u) (he : u ≤ exp L) (x : ℝ) :
    u * (x-L+1) ≤ exp x := by
  have hh := (log_le_iff_le_exp hu).mpr he
  refine (mul_le_mul_of_nonneg_left (by linarith : x-L+1 ≤ x-log u+1) hu.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) hu.le).trans_eq ?_
  rw [exp_sub,exp_log hu]
  field_simp

/-- The two supporting lines have cancelling slopes after scaling. -/
theorem weighted_profileDenom (s : ℝ) : 0.628 ≤ exp s * profileDenom s := by
  have h₁ : 0.4 ≤ exp (-0.916) :=
    (exp_bounds (u := 1) (by norm_num) (by norm_num [expSeries]) (by norm_num [expSeries])).1
  have h₂ : 6097/1550 ≤ exp 1.37 :=
    (exp_bounds_scaled (n := 2) (u := 5) (by norm_num) (by norm_num)
      (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).1
  rw [profileDenom,mul_add,mul_left_comm (exp s),mul_left_comm (exp s) 0.062,
    ← exp_add,← exp_add]
  linarith only [exp_line (by norm_num) h₁ (s + -0.35*s),
    exp_line (by norm_num) h₂ (s + -2*s)]

theorem weighted_horizontalModulus (s : ℝ) {T a : ℝ} (ht : T ∈ Icc 0 0.903)
    (ha : a ≤ 1) : exp (-s) * horizontalModulus a T s ≤ 2.24 / 1.033 := by
  have h₁ := ellipse_profile_norm (w := horizontalArg s T) (by rwa [horizontalArg_im])
  rw [horizontalArg_re,levelProfile_eq_inv] at h₁
  have h₂ := (mul_le_of_le_one_left (norm_nonneg _) ha).trans h₁
  refine (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans ?_
  have hp := profileDenom_pos s
  rw [exp_neg,← mul_div_assoc,← mul_inv]
  have he := weighted_profileDenom s
  field_simp
  linarith only [he]

/-- The positive Cauchy kernel with arbitrary center. -/
def cauchyKernel (C Δ x : ℝ) := ((x-C)^2 + Δ^2)⁻¹

theorem cauchyKernel_pos (C : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    0 < cauchyKernel C Δ x := by
  unfold cauchyKernel
  positivity

theorem cauchyKernel_cap (C : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    IntegralCap volume (cauchyKernel C Δ) (π/Δ) := by
  have he : cauchyKernel C Δ =
      fun x => (Δ^2)⁻¹ * (1 + (Δ⁻¹*(x-C))^2)⁻¹ := by
    funext x
    rw [cauchyKernel,← mul_inv,mul_add,mul_one,mul_pow,← mul_assoc,inv_pow,
      mul_inv_cancel₀ (sq_pos_of_pos hΔ).ne',one_mul,add_comm]
  refine ⟨?_,ae_of_all _ fun x => (cauchyKernel_pos C hΔ x).le,?_⟩
  · rw [he]
    exact ((integrable_inv_one_add_mul_sq (inv_ne_zero hΔ.ne')).comp_sub_right C).const_mul _
  · rw [he,integral_const_mul,integral_sub_right_eq_self
      (fun t => (1 + (Δ⁻¹*t)^2)⁻¹) C,integral_univ_inv_one_add_mul_sq,
      abs_of_pos (inv_pos.mpr hΔ)]
    exact le_of_eq (by field_simp)

end Early

end StrictPolya
end
end

/-! ## The radial resolvent estimate by monotone substitution -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

variable {a b A T Δ : ℝ}

/-- Pointwise radial majorant after removing the taper. -/
def resEnvelope (z : ℂ) (Δ A T s : ℝ) :=
  Δ^4 / 0.9988^2 * horizontalModulus A T s ^ 2 *
    cauchyKernel (z.re*cos (0.35*T)) Δ (horizontalModulus A T s)

theorem resEnvelope_nonneg (z : ℂ) (Δ A T s : ℝ) :
    0 ≤ resEnvelope z Δ A T s := by
  unfold resEnvelope cauchyKernel
  positivity

theorem resEnvelope_measurable (z : ℂ) (Δ A T : ℝ) : Measurable (resEnvelope z Δ A T) := by
  have hm := measurable_continuedProfile
  unfold resEnvelope cauchyKernel horizontalModulus horizontalArg
  fun_prop

def resFactor (Δ : ℝ) := Δ^4 / 0.9988^2 * (2.24/1.033) / 0.35

theorem resFactor_nonneg (Δ : ℝ) : 0 ≤ resFactor Δ := by
  unfold resFactor
  positivity

theorem resEnvelope_deriv_le (z : ℂ) (hΔ : 0 < Δ)
    (ht : T ∈ Icc 0 0.903) (hA : A ∈ Ioc 0 1) (s : ℝ) :
    exp (-s) * resEnvelope z Δ A T s ≤ resFactor Δ *
      (|horizontalModulusDeriv A T s| *
        cauchyKernel (z.re*cos (0.35*T)) Δ (horizontalModulus A T s)) := by
  have h₀ := horizontalModulus_pos ht hA.1 s
  have h₁ := weighted_horizontalModulus s ht hA.2
  have h₂ := (horizontalModulus_growth ht hA.1 s).trans (le_abs_self _)
  have h₃ := mul_le_mul h₁ h₂ (mul_nonneg (by norm_num) h₀.le) (by norm_num)
  rw [resEnvelope,resFactor,← mul_assoc,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (cauchyKernel_pos _ hΔ _).le
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ Δ^4/0.9988^2)
  norm_num at h₄ ⊢
  linarith only [h₄]

theorem resEnvelope_cap (z : ℂ) (hΔ : 0 < Δ)
    (ht : T ∈ Icc 0 0.903) (hA : A ∈ Icc 0 1) :
    IntegralCap volume (fun s => exp (-s) * resEnvelope z Δ A T s)
      (resFactor Δ * (π/Δ)) := by
  have hp := ae_of_all volume fun s =>
    mul_nonneg (exp_pos (-s)).le (resEnvelope_nonneg z Δ A T s)
  rcases hA.1.eq_or_lt with he|ha
  · subst A
    simp only [resEnvelope,horizontalModulus,zero_mul,zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero]
    exact ⟨integrable_zero _ _ _,ae_of_all _ fun _ => le_rfl,by
      rw [integral_zero]
      exact mul_nonneg (resFactor_nonneg _) (by positivity)⟩
  · have hh := (cauchyKernel_cap (z.re*cos (0.35*T)) hΔ).pullback
      (fun x => (cauchyKernel_pos _ hΔ x).le) MeasurableSet.univ
      (ae_of_all volume fun x => mem_univ x) (fun x _ => horizontalModulus_deriv ht A x)
      (horizontalModulus_strictMono ht ha).injective.injOn
    exact (hh.const_mul (resFactor_nonneg _)).dominate
      (measurable_id.neg.exp.mul (resEnvelope_measurable _ _ _ _)).aestronglyMeasurable
      hp (ae_of_all _ (resEnvelope_deriv_le z hΔ ht ⟨ha,hA.2⟩))

theorem resEnvelope_shifted_cap (hd : 100000000 ≤ d) (z : ℂ) (hΔ : 0 < Δ)
    (ha : a ≤ 0.18^2) (hb : b ∈ Icc 0 0.2)
    (ht : T ∈ Icc 0 0.903) (hA : A ∈ Icc 0 1) (H : ℝ) (j : ℕ) :
    IntegralCap volume (fun s => radialFactor j *
      (exp (-s) * resEnvelope z Δ A T (loweredRadius d a b H s))) (23*Δ^3) := by
  have hh := loweredRadius_cap hd ha hb H (resEnvelope_measurable z Δ A T)
    (resEnvelope_nonneg z Δ A T) (resEnvelope_cap z hΔ ht hA)
  apply (hh.const_mul (radialFactor_pos j).le).mono
  refine le_trans (mul_le_mul_of_nonneg_right (radialFactor_le j)
    (mul_nonneg (by norm_num) (mul_nonneg (resFactor_nonneg _) (by positivity)))) ?_
  rw [resFactor]
  field_simp
  linarith only [pi_lt_d20]

end Early

end StrictPolya
end
end

/-! ## Resolvent Comparison -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

variable {u z w : ℂ} {A t Δ : ℝ}

theorem shrink_distance (ht : t ∈ Icc 0 1) (h : 2*‖u‖ ≤ ‖z‖) :
    t * ‖z-u‖ ≤ ‖z-(t:ℂ)*u‖ := by
  have h₁ := norm_sub_norm_le z ((t:ℂ)*u)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1] at h₁
  have h₂ : t*‖u‖ ≤ ‖z-(t:ℂ)*u‖ := by
    linarith only [h₁,h,mul_le_of_le_one_left (norm_nonneg u) ht.2]
  have h₃ := norm_sub_le_norm_sub_add_norm_sub z ((t:ℂ)*u) u
  rw [norm_sub_rev ((t:ℂ)*u) u,← one_sub_mul,norm_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at h₃
  linarith only [mul_le_mul_of_nonneg_left h₃ ht.1,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht.2)]

theorem resEnvelope_compare (hΔ : 0 < Δ) (hzr : 0.9988 ≤ z.re) (hzi : 0 ≤ z.im)
    (hp : -w.im ∈ Icc 0 0.903) (hg : 2*Δ ≤ 0.68 * -w.im)
    (hA : A ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (hs : t ≠ 1 → ‖continuedProfile w‖ ≤ 0.02) :
    ‖(↑(Δ^2):ℂ) * (↑(A*t) * continuedProfile w) /
      (z * (z - ↑(A*t) * continuedProfile w))‖^2 ≤
        resEnvelope z Δ A (-w.im) w.re := by
  have he : horizontalArg w.re (-w.im) = w := by
    apply Complex.ext <;> simp [horizontalArg]
  have hz := hzr.trans (Complex.re_le_norm _)
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simp only [mul_zero,Complex.ofReal_zero,zero_mul,zero_div,norm_zero,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact resEnvelope_nonneg _ _ _ _ _
  have hh : t * ‖z - (A:ℂ)*continuedProfile w‖ ≤ ‖z - ↑(A*t)*continuedProfile w‖ := by
    by_cases ht' : t = 1
    · rw [ht',one_mul,mul_one]
    · rw [mul_comm A t,Complex.ofReal_mul,mul_assoc (t:ℂ)]
      apply shrink_distance ht
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hA.1]
      linarith only [hz, hs ht',mul_le_of_le_one_left (norm_nonneg (continuedProfile w)) hA.2]
  let D := (A*‖continuedProfile w‖ - z.re*cos (0.35 * -w.im))^2 + Δ^2
  have hd : 0 < D := by unfold D; positivity
  have hdd : t^2*D ≤ ‖z - ↑(A*t)*continuedProfile w‖^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (profile_distance hp hA.1 hΔ.le hg hzr hzi) (sq_nonneg t)) ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hh _
  have hr := mul_le_mul (pow_le_pow_left₀ (by norm_num) hz 2) hdd (by positivity)
    (sq_nonneg _)
  rw [resEnvelope,cauchyKernel,horizontalModulus,he,norm_div,div_pow,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg Δ),norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hA.1 ht.1),norm_mul,mul_pow ‖z‖]
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hr).trans_eq ?_
  change _ = Δ^4 / 0.9988^2 * (A * ‖continuedProfile w‖)^2 * D⁻¹
  field_simp

end Early

end StrictPolya
end
end
