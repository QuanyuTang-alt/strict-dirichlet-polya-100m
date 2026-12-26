/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.EllipseIntegrals
public import StrictPolya.Geometry.EndpointValues
public import StrictPolya.Geometry.OuterArc
import Mathlib.Tactic

/-! # Masses of the coordinate densities -/

/-! ## Radial profiles on the parabola -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 650000

variable {m : ℕ} {t T c x q b σ A B A' B' : ℝ}

theorem mixedProfile_antitone (hA : 0 < A) (hB : 0 < B) (hA' : A ≤ A') (hB' : B ≤ B')
    (s : ℝ) : mixedProfile A' B' s ≤ mixedProfile A B s := by
  unfold mixedProfile
  exact inv_anti₀ (by positivity) (add_le_add (mul_le_mul_of_nonneg_right hA' (exp_pos _).le)
    (mul_le_mul_of_nonneg_right hB' (exp_pos _).le))

theorem profileIntegral_antitone (hm : m = 1 ∨ m = 2) (hA : 0 < A) (hB : 0 < B)
    (hA' : A ≤ A') (hB' : B ≤ B') : profileIntegral m A' B' ≤ profileIntegral m A B := by
  apply integral_mono (mixedProfile_integrable hm (hA.trans_le hA') (hB.trans_le hB'))
    (mixedProfile_integrable hm hA hB)
  intro s
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mixedProfile_pos (hA.trans_le hA') (hB.trans_le hB') s).le
      (mixedProfile_antitone hA hB hA' hB' s) _) (exp_pos _).le

theorem profileExponent_identity (m : ℕ) :
    (m-profileExponent m)*0.35 + profileExponent m*2 = 1 := by
  unfold profileExponent; ring

/-- Lower coefficient used for a whole group of rows. -/
def contourFactor (σ T x : ℝ) := exp (-σ*(T/3)^2) * sinc (σ*phaseBound T x)

namespace HeadData

theorem factor_pos (h : HeadData t T c) (hx : x ∈ Icc c 2.4) (hσ : σ ∈ Icc (0:ℝ) 2) :
    0 < contourFactor σ T x :=
  mul_pos (exp_pos _) (phase_sinc_pos (h.phaseBound_sigma hx hσ))

theorem factor_anti (h : HeadData t T c) (hq : c ≤ q) (hx : x ∈ Icc q 2.4)
    (hσ : σ ∈ Icc (0:ℝ) 2) : contourFactor σ T x ≤ contourFactor σ T q := by
  have h1 := h.phaseBound_sigma (show q ∈ Icc c 2.4 from ⟨hq,hx.1.trans hx.2⟩) hσ
  have h2 := h.phaseBound_sigma (show x ∈ Icc c 2.4 from ⟨hq.trans hx.1,hx.2⟩) hσ
  exact mul_le_mul_of_nonneg_left (sinc_antitone
    ⟨h1.1,by linarith [h1.2,pi_gt_d20]⟩ ⟨h2.1,by linarith [h2.2,pi_gt_d20]⟩
    (mul_le_mul_of_nonneg_left (h.phaseBound_mono hq hx.1) hσ.1)) (exp_pos _).le

theorem contourBound_eq (h : HeadData t T c) (hm : m = 1 ∨ m = 2) (hx : x ∈ Icc c 2.4) :
    contourBound m T x = profileIntegral m (0.938*0.35*contourFactor 0.35 T x)
      (0.062*2*contourFactor 2 T x) := by
  have hu := phase_sinc_pos (h.phaseBound_sigma hx (σ:=0.35) (by norm_num))
  have hv := phase_sinc_pos (h.phaseBound_sigma hx (σ:=2) (by norm_num))
  rw [profileIntegral_mul hm (by norm_num) (by norm_num)
    (h.factor_pos hx (by norm_num)) (h.factor_pos hx (by norm_num)),
    contourBound, contourFactor, contourFactor, mul_rpow (exp_pos _).le hu.le,
    mul_rpow (exp_pos _).le hv.le, ← exp_mul, ← exp_mul]
  have he : exp ((T/3)^2) =
      exp (-0.35*(T/3)^2*(profileExponent m - m)) *
      exp (-2*(T/3)^2*(-profileExponent m)) := by
    rw [← exp_add]; congr 1
    linear_combination -(T/3)^2 * profileExponent_identity m
  rw [he]
  ring

theorem contourBound_pos (h : HeadData t T c) (hm : m = 1 ∨ m = 2)
    (hx : x ∈ Icc c 2.4) : 0 < contourBound m T x := by
  rw [h.contourBound_eq hm hx]
  exact profileIntegral_pos hm (mul_pos (by norm_num) (h.factor_pos hx (by norm_num)))
    (mul_pos (by norm_num) (h.factor_pos hx (by norm_num)))

theorem integral_le_contourBound (h : HeadData t T c) (hm : m = 1 ∨ m = 2)
    (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1) :
    parabolicIntegral m t b x ≤ contourBound m T x := by
  rw [h.contourBound_eq hm hx, parabolicIntegral]
  apply profileIntegral_antitone hm
    (mul_pos (by norm_num) (h.factor_pos hx (by norm_num)))
    (mul_pos (by norm_num) (h.factor_pos hx (by norm_num)))
  · rw [contourFactor]
    linarith only [h.coeff_lower hx hb (σ:=0.35) (by norm_num)]
  · rw [contourFactor]
    linarith only [h.coeff_lower hx hb (σ:=2) (by norm_num)]

theorem contourBound_mono (h : HeadData t T c) (hm : m = 1 ∨ m = 2)
    (hq : c ≤ q) (hx : x ∈ Icc q 2.4) : contourBound m T q ≤ contourBound m T x := by
  have hx' : x ∈ Icc c 2.4 := ⟨hq.trans hx.1,hx.2⟩
  rw [h.contourBound_eq hm ⟨hq,hx.1.trans hx.2⟩,h.contourBound_eq hm hx']
  apply profileIntegral_antitone hm
    (mul_pos (by norm_num) (h.factor_pos hx' (by norm_num)))
    (mul_pos (by norm_num) (h.factor_pos hx' (by norm_num))) <;>
    exact mul_le_mul_of_nonneg_left (h.factor_anti hq hx (by norm_num)) (by norm_num)

theorem parabolicIntegral_pos (h : HeadData t T c) (hm : m = 1 ∨ m = 2)
    (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1) :
    0 < parabolicIntegral m t b x :=
  profileIntegral_pos hm (mul_pos (by norm_num) (h.coeff_slow hx hb))
    (mul_pos (by norm_num) (h.coeff_fast hx hb))

theorem parabolicIntegral_mono (h : HeadData t T c) (hm : m = 1 ∨ m = 2)
    (hq : c ≤ q) (hx : x ∈ Icc q 2.4) (hb : b ∈ Icc (-1:ℝ) 1) :
    parabolicIntegral m t b q ≤ parabolicIntegral m t b x := by
  have hx' : x ∈ Icc c 2.4 := ⟨hq.trans hx.1,hx.2⟩
  have he (σ : ℝ) (hσ : σ ∈ Icc (0:ℝ) 2) : parabolicCoeff σ t b x ≤ parabolicCoeff σ t b q := by
    have h1 := h.phase_sigma (show q ∈ Icc c 2.4 from ⟨hq,hx.1.trans hx.2⟩) hb hσ
    have h2 := h.phase_sigma hx' hb hσ
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hσ.1 (exp_pos _).le)
    apply sinc_antitone ⟨h1.1,by linarith [h1.2,pi_gt_d20]⟩ ⟨h2.1,by linarith [h2.2,pi_gt_d20]⟩
    rw [parabolicPhase,parabolicPhase]
    gcongr
    exacts [hσ.1, mul_nonneg (by norm_num) (h.height hb).1, hx.1]
  apply profileIntegral_antitone hm (mul_pos (by norm_num) (h.coeff_slow hx' hb))
    (mul_pos (by norm_num) (h.coeff_fast hx' hb)) <;>
    exact mul_le_mul_of_nonneg_left (he _ (by norm_num)) (by norm_num)

end HeadData

end StrictPolya
end
end

/-! ## Numerical bounds for the translated radial profiles -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 600000

private theorem mul_rpow_negative_lt {m n k : ℕ} {A A' u v l r C : ℝ}
    (hn : n ≠ 0) (hA : 0 < A) (hA' : A ≤ A') (hl : 0 < l) (hr : 0 < r)
    (hu : l ≤ u) (hv : r ≤ v) (hC : 0 < C) (he : A'^n < C^n * l^m * r^k) :
    A * u ^ (-((m:ℝ)/n)) * v ^ (-((k:ℝ)/n)) < C := by
  have hu' := hl.trans_le hu
  have hv' := hr.trans_le hv
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [← pow_lt_pow_iff_left₀ (by positivity) hC.le hn, mul_pow, mul_pow,
    rpow_neg hu'.le, rpow_neg hv'.le, inv_pow, inv_pow, ← rpow_mul_natCast hu'.le,
    ← rpow_mul_natCast hv'.le, div_mul_cancel₀ _ hn', div_mul_cancel₀ _ hn',
    rpow_natCast, rpow_natCast, mul_inv_lt_iff₀ (by positivity), mul_inv_lt_iff₀ (by positivity),
    mul_right_comm (C^n)]
  refine (pow_le_pow_left₀ hA.le hA' n).trans_lt (he.trans_le ?_)
  gcongr

variable {T x u v e C : ℝ}

private theorem contour_one_upper (hu : 0 < u) (hv : 0 < v)
    (h1 : u ≤ sinc (0.35*phaseBound T x)) (h2 : v ≤ sinc (2*phaseBound T x))
    (he : exp ((T/3)^2) ≤ e) (hc : 0 < C)
    (hnum : (1.006*9.007*e)^33 < C^33*u^20*v^13) :
    1.006 * contourBound 1 T x < C := by
  have hp : 0 < profileIntegral 1 (0.938*0.35) (0.062*2) :=
    profileIntegral_pos (.inl rfl) (by norm_num) (by norm_num)
  rw [contourBound,← mul_assoc,← mul_assoc,← mul_assoc,
    show profileExponent 1 - (1:ℕ) = -(20/33) by norm_num [profileExponent],
    show profileExponent 1 = 13/33 by norm_num [profileExponent]]
  have hupp := mul_le_mul (mul_le_mul_of_nonneg_left profileIntegral_deriv_one.2.le
    (by norm_num : (0:ℝ) ≤ 1.006)) he (exp_pos _).le (by norm_num)
  simpa only [Nat.cast_ofNat] using (mul_rpow_negative_lt (m := 20) (k := 13) (n := 33)
    (by decide) (by positivity) hupp hu hv h1 h2 hc hnum)

private theorem contour_two_upper (hu : 0 < u) (hv : 0 < v)
    (h1 : u ≤ sinc (0.35*phaseBound T 2.4)) (h2 : v ≤ sinc (2*phaseBound T 2.4))
    (he : exp ((T/3)^2) ≤ e) (hc : 0 < C)
    (hnum : (1.006^2*5.37*31.92*e)^11 < (C^2)^11*u^20*v^2) :
    1.006 * √(profileIntegral 2 0.938 0.062 * contourBound 2 T 2.4) < C := by
  have hp : 0 < profileIntegral 2 (0.938*0.35) (0.062*2) :=
    profileIntegral_pos (.inr rfl) (by norm_num) (by norm_num)
  have hq : 0 < profileIntegral 2 0.938 0.062 :=
    profileIntegral_pos (.inr rfl) (by norm_num) (by norm_num)
  have hpos := hu.trans_le h1
  have hpos' := hv.trans_le h2
  rw [← sq_lt_sq₀ (by positivity) hc.le, mul_pow, sq_sqrt
    (by unfold contourBound; positivity), contourBound,
    show profileExponent 2 - (2:ℕ) = -(20/11) by norm_num [profileExponent],
    show profileExponent 2 = 2/11 by norm_num [profileExponent]]
  have hupp := mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left profileIntegral_standard_two.2.le
      (by norm_num : (0:ℝ) ≤ 1.006^2)) profileIntegral_deriv_two.2.le hp.le (by norm_num))
      he (exp_pos _).le (by norm_num)
  have h := mul_rpow_negative_lt (m := 20) (k := 2) (n := 11)
    (by decide) (by positivity) hupp hu hv h1 h2 (by positivity) hnum
  simpa only [Nat.cast_ofNat,mul_assoc] using h

private theorem exp_first_height : exp ((0.72/3)^2) ≤ 1.059292 :=
  (exp_bounds (l:=1) (by norm_num) (by norm_num [expSeries]) (by norm_num [expSeries])).2

private theorem exp_second_height : exp ((0.45/3)^2) ≤ 1.022756 :=
  (exp_bounds (l:=1) (by norm_num) (by norm_num [expSeries]) (by norm_num [expSeries])).2


theorem contour_first_bound : 1.006 * contourBound 1 0.72 0.83 < 10.23 := by
  refine contour_one_upper (u:=0.995428) (v:=0.857122) (by norm_num) (by norm_num)
    ?_ ?_ exp_first_height (by norm_num) (by norm_num)
  all_goals apply sinc_ge_rational <;> norm_num [phaseBound,sinSeries]

theorem contour_first_mid_bound : 1.006 * contourBound 1 0.72 1.2 < 10.77 := by
  refine contour_one_upper (u:=0.991967) (v:=0.757088) (by norm_num) (by norm_num)
    ?_ ?_ exp_first_height (by norm_num) (by norm_num)
  all_goals apply sinc_ge_rational <;> norm_num [phaseBound,sinSeries]

theorem contour_first_far_bound : 1.006 * contourBound 1 0.72 1.6 < 11.69 := by
  refine contour_one_upper (u:=0.986755) (v:=0.619004) (by norm_num) (by norm_num)
    ?_ ?_ exp_first_height (by norm_num) (by norm_num)
  all_goals apply sinc_ge_rational <;> norm_num [phaseBound,sinSeries]

theorem contour_first_last_bound : 1.006 * contourBound 1 0.72 2.293 < 14.86 := by
  refine contour_one_upper (u:=0.974228) (v:=0.34331) (by norm_num) (by norm_num)
    ?_ ?_ exp_first_height (by norm_num) (by norm_num)
  all_goals apply sinc_ge_rational <;> norm_num [phaseBound,sinSeries]

theorem contour_second_bound : 1.006 * contourBound 1 0.45 0.58 < 9.38 := by
  refine contour_one_upper (u:=0.99918) (v:=0.973479) (by norm_num) (by norm_num)
    ?_ ?_ exp_second_height (by norm_num) (by norm_num)
  all_goals apply sinc_ge_rational <;> norm_num [phaseBound,sinSeries]

theorem contour_first_upper_bound : 1.006 * contourBound 1 0.72 2.4 < 15.7 := by
  refine contour_one_upper (u:=0.971905) (v:=0.300155) (by norm_num) (by norm_num)
    ?_ ?_ exp_first_height (by norm_num) (by norm_num)
  all_goals apply sinc_ge_rational <;> norm_num [phaseBound,sinSeries]

theorem contour_first_pair_bound :
    1.006 * √(profileIntegral 2 0.938 0.062 * contourBound 2 0.72 2.4) < 16 := by
  refine contour_two_upper (u:=0.971905) (v:=0.300155) (by norm_num) (by norm_num)
    ?_ ?_ exp_first_height (by norm_num) (by norm_num)
  all_goals apply sinc_ge_rational <;> norm_num [phaseBound,sinSeries]

theorem contour_second_upper_bound : 1.006 * contourBound 1 0.45 2.4 < 10.85 := by
  refine contour_one_upper (u:=0.98926) (v:=0.683536) (by norm_num) (by norm_num)
    ?_ ?_ exp_second_height (by norm_num) (by norm_num)
  all_goals apply sinc_ge_rational <;> norm_num [phaseBound,sinSeries]

theorem contour_second_pair_bound :
    1.006 * √(profileIntegral 2 0.938 0.062 * contourBound 2 0.45 2.4) < 14.1 := by
  refine contour_two_upper (u:=0.98926) (v:=0.683536) (by norm_num) (by norm_num)
    ?_ ?_ exp_second_height (by norm_num) (by norm_num)
  all_goals apply sinc_ge_rational <;> norm_num [phaseBound,sinSeries]


end StrictPolya
end
end

/-! ## Logarithmic derivatives of positive factors -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped Topology
set_option maxHeartbeats 500000


variable {x q a b : ℝ} {f g : ℝ → ℝ}

theorem rate_mul (hf : HasDerivAt f (a*f x) x) (hg : HasDerivAt g (b*g x) x) :
    HasDerivAt (fun t => f t*g t) ((a+b)*(f x*g x)) x := by
  exact (hf.mul hg).congr_deriv (by ring)

theorem rate_const_mul (hf : HasDerivAt f (a*f x) x) (c : ℝ) :
    HasDerivAt (fun t => c*f t) (a*(c*f x)) x :=
  (hf.const_mul c).congr_deriv (by ring)

theorem rate_div (hf : HasDerivAt f (a*f x) x) (hg : HasDerivAt g (b*g x) x) (hx : 0 < g x) :
    HasDerivAt (fun t => f t / g t) ((a-b)*(f x / g x)) x := by
  exact (hf.div hg hx.ne').congr_deriv (by field_simp)

theorem rate_rpow (hf : HasDerivAt f (a*f x) x) (hx : 0 < f x) (p : ℝ) :
    HasDerivAt (fun t => f t ^ p) (a*p*f x ^ p) x := by
  apply (hf.rpow_const (.inl hx.ne')).congr_deriv
  rw [rpow_sub_one hx.ne']
  field_simp

theorem rate_exp (hf : HasDerivAt f a x) :
    HasDerivAt (fun t => exp (f t)) (a*exp (f x)) x :=
  hf.exp.congr_deriv (mul_comm _ _)

theorem rate_linear (a : ℝ) (hx : 0 < x + a) :
    HasDerivAt (fun t => t + a) ((1/(x+a))*(x+a)) x := by
  rw [div_mul_cancel₀ _ hx.ne']
  exact (hasDerivAt_id' x).add_const a

theorem rate_decrease {φ ψ : ℝ → ℝ} (hqx : q ≤ x) (hf : ContinuousOn f (Icc q x))
    (hp : ∀ t ∈ Ioo q x, 0 ≤ f t) (hφ : Continuous φ) (hψ : ∀ t, HasDerivAt φ (ψ t) t)
    (hd : ∀ t ∈ Ioo q x, ∃ a, a + ψ t ≤ 0 ∧ HasDerivAt f (a*f t) t) :
    f x ≤ f q * exp (φ q - φ x) := by
  choose r hr hr' using hd
  let a := fun t => if h : t ∈ Ioo q x then r t h else 0
  have hm : AntitoneOn (fun t => f t * exp (φ t)) (Icc q x) := by
    apply dec_Icc_of_deriv (g := fun t => (a t + ψ t) * (f t * exp (φ t))) (by fun_prop)
    · intro t ht
      dsimp [a]
      rw [dite_eq_left ht]
      exact rate_mul (hr' t ht) (rate_exp (hψ t))
    · intro t ht
      dsimp [a]
      rw [dite_eq_left ht]
      exact mul_nonpos_of_nonpos_of_nonneg (hr t ht) (mul_nonneg (hp t ht) (exp_pos _).le)
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  exact hm (left_mem_Icc.mpr hqx) (right_mem_Icc.mpr hqx) hqx

theorem gaussDensity_pos (x : ℝ) : 0 < gaussDensity x := by unfold gaussDensity; positivity

theorem gaussDensity_continuous : Continuous gaussDensity := by unfold gaussDensity; fun_prop

theorem gaussDensity_deriv (x : ℝ) :
    HasDerivAt gaussDensity (-2*x*gaussDensity x) x := by
  have h := (((hasDerivAt_id' x).pow 2).neg.exp).div_const (√π)
  apply h.congr_deriv
  simp [gaussDensity]
  ring

variable {t T c σ : ℝ}

def parabolicRate (σ t b x : ℝ) : ℝ :=
  2*σ*parabolicHeight t b * sincPenalty (σ*parabolicPhase t b x)

def contourRate (t b x : ℝ) : ℝ :=
  20/33 * parabolicRate 0.35 t b x + 13/33 * parabolicRate 2 t b x

theorem HeadData.coeff_deriv (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) (hσ : σ ∈ Ioc (0:ℝ) 2) :
    HasDerivAt (parabolicCoeff σ t b)
      (-parabolicRate σ t b x * parabolicCoeff σ t b x) x := by
  rcases (h.height hb).1.eq_or_lt with h0|h0
  · unfold parabolicCoeff parabolicRate parabolicPhase
    simp only [← h0,zero_mul,mul_zero,neg_zero]
    exact hasDerivAt_const x (σ*exp (-σ*0^2)*sinc 0)
  have hp : 0 < σ*parabolicPhase t b x := mul_pos hσ.1 <|
    mul_pos (mul_pos (by norm_num) h0) (h.translated_pos hx.1 hb (by norm_num))
  have hπ : σ*parabolicPhase t b x < π :=
    lt_of_le_of_lt (h.phase_sigma hx hb (Ioc_subset_Icc_self hσ)).2 (by linarith [pi_gt_d20])
  have hd : HasDerivAt (fun y => σ * parabolicPhase t b y) (2*σ*parabolicHeight t b) x := by
    have h' := ((((hasDerivAt_id' x).add_const (t*b)).add_const 0.00025).const_mul
      (2*parabolicHeight t b)).const_mul σ
    exact h'.congr_deriv (by ring)
  have h1 := ((sinc_log_deriv (show σ*parabolicPhase t b x ∈ Ioo 0 π from ⟨hp,hπ⟩)).comp x hd).const_mul (σ*exp (-σ*parabolicHeight t b^2))
  apply h1.congr_deriv
  rw [parabolicRate,parabolicCoeff]
  ring


end StrictPolya
end
end

/-! ## Decay rate of the signed coordinate integrand -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped Topology
set_option maxHeartbeats 700000

variable {t T c x b y : ℝ}

theorem parabolicIntegral_one_eq {t b x : ℝ} (hu : 0 < parabolicCoeff 0.35 t b x)
    (hv : 0 < parabolicCoeff 2 t b x) :
    parabolicIntegral 1 t b x = profileIntegral 1 0.938 0.062 *
      parabolicCoeff 0.35 t b x ^ (-(20/33) : ℝ) *
      parabolicCoeff 2 t b x ^ (-(13/33) : ℝ) := by
  rw [parabolicIntegral,profileIntegral_mul (.inl rfl) (by norm_num) (by norm_num) hu hv,
    show profileExponent 1 - (1:ℕ) = -(20/33) by norm_num [profileExponent],
    show profileExponent 1 = 13/33 by norm_num [profileExponent]]

theorem HeadData.integral_deriv (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (parabolicIntegral 1 t b) (contourRate t b x * parabolicIntegral 1 t b x) x := by
  have hu := h.coeff_slow hx hb
  have hv := h.coeff_fast hx hb
  have du := h.coeff_deriv hx hb (σ:=0.35) (by norm_num)
  have dv := h.coeff_deriv hx hb (σ:=2) (by norm_num)
  have hd := rate_mul
    (rate_const_mul (rate_rpow du hu (-(20/33))) (profileIntegral 1 0.938 0.062))
    (rate_rpow dv hv (-(13/33)))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [parabolicIntegral_one_eq hu hv,contourRate]
    ring
  · filter_upwards [du.continuousAt.eventually (lt_mem_nhds hu),
      dv.continuousAt.eventually (lt_mem_nhds hv)] with z huz hvz
    exact parabolicIntegral_one_eq huz hvz

private theorem contourRate_small {d : ℝ} (hd : 0 ≤ d) (hy : 0 < y)
    (hyx : y = x+t*b-0.00025) (hY : parabolicHeight t b ∈ Icc (0:ℝ) 0.24)
    (hpen : ∀ σ ∈ Icc (0:ℝ) 2, sincPenalty (σ*parabolicPhase t b x) ≤
      d * (σ*parabolicPhase t b x)) :
    contourRate t b x ≤ d * 0.38016 * (y+0.0005) := by
  let Y := parabolicHeight t b
  have h1 : parabolicPhase t b x = 2*Y*(y+0.0005) := by
    dsimp [Y,parabolicPhase]; rw [hyx]; ring
  have h2 (σ : ℝ) (hσ : σ ∈ Icc (0:ℝ) 2) :
      parabolicRate σ t b x ≤ d * σ^2 * (2*Y)^2 * (y+0.0005) := by
    rw [parabolicRate]
    refine (mul_le_mul_of_nonneg_left (hpen σ hσ)
      (mul_nonneg (mul_nonneg (by norm_num) hσ.1) hY.1)).trans ?_
    rw [h1]
    dsimp [Y]
    exact le_of_eq (by ring)
  have hs : (2*Y)^2 ≤ 0.48^2 :=
    pow_le_pow_left₀ (by change 0 ≤ 2*parabolicHeight t b; linarith [hY.1])
      (by change 2*parabolicHeight t b ≤ 0.48; linarith [hY.2]) _
  rw [contourRate]
  linarith only [h2 0.35 (by norm_num),h2 2 (by norm_num),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hd)
      (by positivity : 0 ≤ y+0.0005)]

private theorem contourRate_large (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) : contourRate t b x ≤ 0.696 := by
  have he (σ : ℝ) (hσ : σ ∈ Icc (0:ℝ) 2) :
      parabolicRate σ t b x ≤ 2*σ*0.24*1.45 := by
    rw [parabolicRate]
    exact (mul_le_mul_of_nonneg_left (sincPenalty_le_large (h.phase_sigma hx hb hσ))
      (mul_nonneg (mul_nonneg (by norm_num) hσ.1) (h.height hb).1)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith [(h.height hb).2,h.T_le]) (by linarith [hσ.1])) (by norm_num))
  rw [contourRate]
  linarith only [he 0.35 (by norm_num),he 2 (by norm_num)]

theorem HeadData.contourRate_bound (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) (hyx : y = x+t*b-0.00025) :
    contourRate t b x - 2*y - 1/y + 2.71 ≤ 0 := by
  have hy : 0 < y := by
    rw [hyx,sub_eq_add_neg]
    exact h.translated_pos hx.1 hb le_rfl
  have hY : parabolicHeight t b ∈ Icc (0:ℝ) 0.24 :=
    ⟨(h.height hb).1, by linarith [(h.height hb).2,h.T_le]⟩
  have hp (σ : ℝ) (hσ : σ ∈ Icc (0:ℝ) 2) :
      σ * parabolicPhase t b x ≤ 0.96 * (y+0.0005) := by
    rw [parabolicPhase,show x+t*b+0.00025 = y+0.0005 by linarith]
    have h1 := mul_le_mul hσ.2 hY.2 hY.1 (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ y+0.0005)]
  have hr : 1/y*y = 1 := div_mul_cancel₀ _ hy.ne'
  rcases le_or_gt y 1 with h1|h1
  · have hs := contourRate_small (d:=0.4) (by norm_num) hy hyx hY
      (fun σ hσ => sincPenalty_le_small ⟨(h.phase_sigma hx hb hσ).1,
        by linarith [hp σ hσ]⟩)
    have ha : 2.711 ≤ 1.845*y + 1/y := by
      apply le_of_mul_le_mul_right _ hy
      nlinarith [sq_nonneg (3.69*y-2.711)]
    linarith
  rcases le_or_gt y 1.5 with h2|h2
  · have hs := contourRate_small (d:=0.5) (by norm_num) hy hyx hY
      (fun σ hσ => sincPenalty_le_half ⟨(h.phase_sigma hx hb hσ).1,
        by linarith [hp σ hσ,pi_gt_d20]⟩)
    have ha : 2.809 ≤ 1.809*y + 1/y := by
      apply le_of_mul_le_mul_right _ hy
      nlinarith [sq_nonneg (y-1)]
    linarith
  · have ha : 3+2/3 ≤ 2*y + 1/y := by
      apply le_of_mul_le_mul_right _ hy
      nlinarith [sq_nonneg (y-1.5)]
    linarith [contourRate_large h hx hb]


end StrictPolya
end
end

/-! ## Exponential decay of the signed-coordinate density -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 600000


variable {t T c x q b : ℝ}

theorem gaussDensity_div_antitone {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) :
    gaussDensity v / v ≤ gaussDensity u / u := by
  apply div_le_div₀ (gaussDensity_pos u).le _ hu hv
  unfold gaussDensity
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr
    (neg_le_neg (pow_le_pow_left₀ hu.le hv 2))) (by positivity)

theorem HeadData.parabolicIntegral_continuous (h : HeadData t T c)
    {X : Type*} [TopologicalSpace X] {s : Set X} {x b : X → ℝ}
    (hx : ContinuousOn x s) (hb : ContinuousOn b s)
    (hx' : MapsTo x s (Icc c 2.4)) (hb' : MapsTo b s (Icc (-1:ℝ) 1)) :
    ContinuousOn (fun p => parabolicIntegral 1 t (b p) (x p)) s := by
  have hu := parabolicCoeff_continuous 0.35 t hb hx
  have hv := parabolicCoeff_continuous 2 t hb hx
  refine ContinuousOn.congr (((continuousOn_const (c := profileIntegral 1 0.938 0.062)).mul (hu.rpow_const
    (p := (-(20/33) : ℝ)) (fun p hp => .inl (h.coeff_slow (hx' hp) (hb' hp)).ne'))).mul
    (hv.rpow_const (p := (-(13/33):ℝ)) (fun p hp => .inl
      (h.coeff_fast (hx' hp) (hb' hp)).ne'))) ?_
  exact fun p hp => parabolicIntegral_one_eq (h.coeff_slow (hx' hp) (hb' hp))
    (h.coeff_fast (hx' hp) (hb' hp))

def axisIntegrand (t b x : ℝ) :=
  parabolicWeight b * (1.006 * parabolicIntegral 1 t b x) *
    (gaussDensity (x+t*b-0.00025) / (x+t*b-0.00025))

theorem HeadData.axisIntegrand_continuous (h : HeadData t T c)
    {X : Type*} [TopologicalSpace X] {s : Set X} {x b : X → ℝ}
    (hx : ContinuousOn x s) (hb : ContinuousOn b s)
    (hx' : MapsTo x s (Icc c 2.4)) (hb' : MapsTo b s (Icc (-1:ℝ) 1)) :
    ContinuousOn (fun p => axisIntegrand t (b p) (x p)) s := by
  have hi := h.parabolicIntegral_continuous hx hb hx' hb'
  have hp : ContinuousOn (fun p => x p + t*b p - 0.00025) s := by fun_prop
  have hn (p : X) (hp' : p ∈ s) : x p + t*b p - 0.00025 ≠ 0 :=
    (h.translated_pos (hx' hp').1 (hb' hp') (le_refl (-0.00025:ℝ))).ne'
  exact ((parabolicWeight_continuous.comp_continuousOn hb).mul
    (continuousOn_const.mul hi)).mul
    ((gaussDensity_continuous.comp_continuousOn hp).div hp hn)

theorem HeadData.axisDensity_continuous (h : HeadData t T c) :
    ContinuousOn (axisDensity t) (Icc c 2.4) := by
  apply continuousOn_compact_integral (f := fun x b => axisIntegrand t b x) isCompact_Icc
  exact h.axisIntegrand_continuous continuous_fst.continuousOn continuous_snd.continuousOn
    (fun _ hp => hp.1) (fun _ hp => hp.2)

theorem HeadData.axisIntegrand_nonneg (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) : 0 ≤ axisIntegrand t b x :=
  mul_nonneg (mul_nonneg (parabolicWeight_nonneg hb) (mul_nonneg (by norm_num)
    (h.parabolicIntegral_pos (.inl rfl) hx hb).le)) (div_nonneg (gaussDensity_pos _).le
      (h.translated_pos hx.1 hb (le_refl (-0.00025:ℝ))).le)

theorem HeadData.axisIntegrand_integrable (h : HeadData t T c) (hx : x ∈ Icc c 2.4) :
    IntegrableOn (fun b => axisIntegrand t b x) (Icc (-1:ℝ) 1) :=
  (h.axisIntegrand_continuous (x := fun _ => x) (b := id) (s := Icc (-1:ℝ) 1)
    continuousOn_const continuousOn_id (fun _ _ => hx) (fun _ hp => hp)).integrableOn_Icc

theorem HeadData.axisDensity_nonneg (h : HeadData t T c) (hx : x ∈ Icc c 2.4) :
    0 ≤ axisDensity t x :=
  setIntegral_nonneg measurableSet_Icc (fun _ hb => h.axisIntegrand_nonneg hx hb)

theorem HeadData.axisIntegrand_deriv (h : HeadData t T c)
    (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1) :
    let y := x+t*b-0.00025
    HasDerivAt (axisIntegrand t b) ((contourRate t b x + (-2*y-1/y)) * axisIntegrand t b x) x := by
  intro y
  have hy : 0 < y := h.translated_pos hx.1 hb (le_refl (-0.00025:ℝ))
  have hd : HasDerivAt (fun z => z+t*b-0.00025) 1 x :=
    ((hasDerivAt_id' x).add_const _).sub_const _
  have hd' := hd.congr_deriv (div_mul_cancel₀ (1:ℝ) hy.ne').symm
  have hg := (gaussDensity_deriv y).comp x hd
  rw [mul_one] at hg
  have hp : HasDerivAt (fun z => gaussDensity (z+t*b-0.00025)) (-2*y*gaussDensity y) x := hg
  exact rate_mul (rate_const_mul (rate_const_mul (h.integral_deriv hx hb) 1.006)
      (parabolicWeight b)) (rate_div hp hd' hy)

theorem HeadData.axisIntegrand_decay (h : HeadData t T c) (hq : c ≤ q)
    (hx : x ∈ Icc q 2.4) (hb : b ∈ Icc (-1:ℝ) 1) :
    axisIntegrand t b x ≤ axisIntegrand t b q * exp (-2.71*(x-q)) := by
  have hsub : MapsTo id (Icc q x) (Icc c 2.4) :=
    fun _ hy => ⟨hq.trans hy.1,hy.2.trans hx.2⟩
  rw [show -2.71*(x-q) = 2.71*q - 2.71*x by ring]
  apply rate_decrease (φ := fun y => 2.71*y) (ψ := fun _ => 2.71) hx.1
    (h.axisIntegrand_continuous continuousOn_id (b := fun _ => b) continuousOn_const
      hsub (fun _ _ => hb))
    (fun _ hy => h.axisIntegrand_nonneg (hsub (Ioo_subset_Icc_self hy)) hb)
    (by fun_prop) (fun y => by simpa using (hasDerivAt_id' y).const_mul 2.71)
  intro y hy
  have hy' := hsub (Ioo_subset_Icc_self hy)
  exact ⟨_, by linarith only [h.contourRate_bound hy' hb rfl], h.axisIntegrand_deriv hy' hb⟩

theorem HeadData.axisDensity_decay (h : HeadData t T c) (hq : c ≤ q)
    (hx : x ∈ Icc q 2.4) :
    axisDensity t x ≤ axisDensity t q * exp (-2.71*(x-q)) := by
  change (∫ b in Icc (-1:ℝ) 1, axisIntegrand t b x) ≤
    (∫ b in Icc (-1:ℝ) 1, axisIntegrand t b q) * _
  rw [← integral_mul_const]
  exact setIntegral_mono_on (h.axisIntegrand_integrable ⟨hq.trans hx.1,hx.2⟩)
    ((h.axisIntegrand_integrable ⟨hq,hx.1.trans hx.2⟩).mul_const _) measurableSet_Icc
      (fun _ hb => h.axisIntegrand_decay hq hx hb)


end StrictPolya
end
end

/-! ## Pointwise bounds at the five decay anchors -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 650000

variable {t T c a x : ℝ}

theorem endpointSample_gauss (ha : 0 < a) (z : ℝ) :
    endpointSample a z * (gaussDensity a / a) = gaussDensity (a+z) / (a+z) := by
  rw [endpointSample,gaussDensity,gaussDensity,sub_eq_add_neg,exp_add,exp_neg (a^2)]
  field_simp

theorem endpointMass_nonneg (h : HeadData t T c) (hx : c ≤ x) : 0 ≤ endpointMass t x := by
  have ha : 0 < x-0.00025 := by linarith [h.c_bounds.1]
  apply setIntegral_nonneg measurableSet_Icc
  intro b hb
  have hn : 0 < x-0.00025+t*b := by
    linarith [(abs_le.mp (abs_scaled_le h hb)).1,h.c_sub_T]
  exact mul_nonneg (parabolicWeight_nonneg hb) (div_nonneg (mul_pos ha (exp_pos _)).le hn.le)

theorem HeadData.axisDensity_upper (h : HeadData t T c) (hx : x ∈ Icc c 2.4) :
    axisDensity t x ≤ 1.006 * contourBound 1 T x * endpointMass t x *
      (gaussDensity (x-0.00025) / (x-0.00025)) := by
  let a := x - 0.00025
  have ha : T < a := by dsimp [a]; linarith [h.c_sub_T,hx.1]
  have ha' := h.T_pos.trans ha
  have hf : IntegrableOn (fun b => parabolicWeight b * endpointSample a (t*b))
      (Icc (-1:ℝ) 1) := (parabolicWeight_continuous.continuousOn.mul
        (endpointSample_continuous h ha)).integrableOn_Icc
  change (∫ b in Icc (-1:ℝ) 1, axisIntegrand t b x) ≤
    (1.006 * contourBound 1 T x) * (∫ b in Icc (-1:ℝ) 1, parabolicWeight b * endpointSample a (t*b)) *
      (gaussDensity a / a)
  rw [← integral_const_mul,← integral_mul_const]
  apply setIntegral_mono_on (h.axisIntegrand_integrable hx)
    ((hf.const_mul (1.006 * contourBound 1 T x)).mul_const (gaussDensity a / a)) measurableSet_Icc
  intro b hb
  have hn : 0 < x+t*b-0.00025 := h.translated_pos hx.1 hb (le_refl (-0.00025:ℝ))
  have h1 : 0 ≤ gaussDensity (x+t*b-0.00025) / (x+t*b-0.00025) :=
    div_nonneg (gaussDensity_pos _).le hn.le
  have he : endpointSample a (t*b) * (gaussDensity a/a) =
      gaussDensity (x+t*b-0.00025) / (x+t*b-0.00025) := by
    rw [endpointSample_gauss ha',show a+t*b=x+t*b-0.00025 by dsimp [a];ring]
  rw [mul_assoc _ (parabolicWeight b * _),mul_assoc (parabolicWeight b),he,axisIntegrand]
  rw [mul_left_comm (1.006*contourBound 1 T x), mul_assoc (parabolicWeight b) (1.006*parabolicIntegral 1 t b x)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.integral_le_contourBound (.inl rfl) hx hb) (by norm_num)) h1)
      (parabolicWeight_nonneg hb)

private theorem axisDensity_numeric {C P e B : ℝ} (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hC : 1.006 * contourBound 1 T x ≤ C) (hP : endpointMass t x ≤ P)
    (he : 0 ≤ e) (he' : exp (-(x-0.00025)^2) ≤ e)
    (hb : C*P*(e/1.7724538509055/(x-0.00025)) ≤ B) : axisDensity t x ≤ B := by
  have ha : 0 < x-0.00025 := by linarith [hx.1,h.c_bounds.1]
  have hp := endpointMass_nonneg h hx.1
  have hc := h.contourBound_pos (.inl rfl) hx
  have hc' : 0 ≤ C := le_trans (by positivity) hC
  have hp' := hp.trans hP
  refine (h.axisDensity_upper hx).trans (le_trans ?_ hb)
  exact mul_le_mul (mul_le_mul hC hP hp hc')
    (div_le_div_of_nonneg_right (div_le_div₀ he he' (by norm_num) sqrt_pi_bounds.1) ha.le)
    (div_nonneg (gaussDensity_pos _).le ha.le) (mul_nonneg hc' hp')

theorem axisDensity_first {t : ℝ} (h : HeadData t 0.72 0.83) :
    axisDensity t 0.83 ≤ 4 := by
  apply axisDensity_numeric h (by norm_num) contour_first_bound.le
    (endpointMass_first h) (e:=0.502338) (by norm_num) _ (by norm_num)
  exact (exp_bounds_scaled (l:=0) (n:=1) (by decide) (by norm_num)
    (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).2

theorem axisDensity_first_mid {t : ℝ} (h : HeadData t 0.72 0.83) :
    axisDensity t 1.2 ≤ 1.39 := by
  apply axisDensity_numeric h (by norm_num) contour_first_mid_bound.le
    (endpointMass_first_mid h) (e:=0.237071) (by norm_num) _ (by norm_num)
  exact (exp_bounds_scaled (l:=0) (n:=2) (by decide) (by norm_num)
    (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).2

theorem axisDensity_first_far {t : ℝ} (h : HeadData t 0.72 0.83) :
    axisDensity t 1.6 ≤ 0.386 := by
  apply axisDensity_numeric h (by norm_num) contour_first_far_bound.le
    (endpointMass_first_far h) (e:=0.077368) (by norm_num) _ (by norm_num)
  exact (exp_bounds_scaled (l:=0) (n:=3) (by decide) (by norm_num)
    (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).2

theorem axisDensity_first_last {t : ℝ} (h : HeadData t 0.72 0.83) :
    axisDensity t 2.293 ≤ 0.027 := by
  apply axisDensity_numeric h (by norm_num) contour_first_last_bound.le
    (endpointMass_first_last h) (e:=0.005214) (by norm_num) _ (by norm_num)
  exact (exp_bounds_scaled (l:=0) (n:=6) (by decide) (by norm_num)
    (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).2

theorem axisDensity_second {t : ℝ} (h : HeadData t 0.45 0.58) :
    axisDensity t 0.58 ≤ 7.1 := by
  apply axisDensity_numeric h (by norm_num) contour_second_bound.le
    (endpointMass_second h) (e:=0.714546) (by norm_num) _ (by norm_num)
  exact (exp_bounds_scaled (l:=0) (n:=1) (by decide) (by norm_num)
    (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).2


end StrictPolya
end
end

/-! ## Axis Mass -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 600000


theorem exp_decay_integral {k : ℝ} (hk : 0 < k) (q r : ℝ) :
    (∫ x in q..r, exp (-k*(x-q))) = (1 - exp (-k*(r-q)))/k := by
  have hd (x : ℝ) :
      HasDerivAt (fun t => -exp (-k*(t-q))/k) (exp (-k*(x-q))) x := by
    have h := ((((hasDerivAt_id' x).sub_const q).const_mul (-k)).exp.neg).div_const k
    apply h.congr_deriv
    simp
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun x => exp (-k*(x-q))) by fun_prop).intervalIntegrable _ _)]
  rw [sub_self,mul_zero,exp_zero]
  ring

variable {t T c q r x : ℝ}

theorem HeadData.axisDensity_decay_le (h : HeadData t T c) (hq : c ≤ q)
    (hx : x ∈ Icc q 2.4) {A : ℝ} (hA : axisDensity t q ≤ A) :
    axisDensity t x ≤ A * exp (-2.71*(x-q)) :=
  (h.axisDensity_decay hq hx).trans (mul_le_mul_of_nonneg_right hA (exp_pos _).le)

theorem HeadData.axisDensity_int (h : HeadData t T c)
    (hc : c ≤ q) (hq : q ≤ r) (hr : r ≤ 2.4) :
    IntervalIntegrable (axisDensity t) volume q r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hq]
  exact h.axisDensity_continuous.mono (Icc_subset_Icc hc hr)

theorem HeadData.axisDensity_step (h : HeadData t T c) {A e : ℝ}
    (hc : c ≤ q) (hq : q ≤ r) (hr : r ≤ 2.4)
    (hA : axisDensity t q ≤ A) (he : e ≤ exp (-2.71*(r-q))) :
    (∫ x in q..r, axisDensity t x) ≤ A * ((1-e)/2.71) := by
  have ha := (h.axisDensity_nonneg ⟨hc,hq.trans hr⟩).trans hA
  calc
    _ ≤ ∫ x in q..r, A * exp (-2.71*(x-q)) := by
      apply intervalIntegral.integral_mono_on hq (h.axisDensity_int hc hq hr)
        ((show Continuous (fun x => A * exp (-2.71*(x-q))) by fun_prop).intervalIntegrable _ _)
      exact fun _ hx => h.axisDensity_decay_le hc ⟨hx.1,hx.2.trans hr⟩ hA
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul,
        exp_decay_integral (by norm_num : (0:ℝ) < 2.71)]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_sub_left he _) (by norm_num)) ha

theorem axisDensity_second_tail (h : HeadData t 0.45 0.58) (hx : x ∈ Icc (2.293:ℝ) 2.4) :
    axisDensity t x < 0.07 := by
  have h1 : exp (-2.71*(2.293-0.58)) ≤ 0.0098 :=
    (exp_bounds_scaled (n:=5) (l:=0) (by decide) (by norm_num) (by norm_num [expSeries])
      (by norm_num [expSeries]) (by norm_num [expSeries])).2
  have h2 : exp (-2.71*(x-0.58)) ≤ 0.0098 :=
    le_trans (exp_le_exp.mpr (by linarith [hx.1])) h1
  exact lt_of_le_of_lt (h.axisDensity_decay_le le_rfl
    ⟨by linarith [hx.1],hx.2⟩ (axisDensity_second h)) (by linarith)

theorem axisDensity_first_mass (h : HeadData t 0.72 0.83) :
    (∫ x in Icc (0.83:ℝ) 2.4, axisDensity t x) ≤ 1.40 := by
  have h1 := h.axisDensity_step (r:=1.2) le_rfl (by norm_num) (by norm_num)
    (axisDensity_first h) (e:=0.3668)
    (exp_bounds_scaled (n:=2) (u:=1) (by decide) (by norm_num)
      (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).1
  have h2 := h.axisDensity_step (r:=1.6) (by norm_num) (by norm_num) (by norm_num)
    (axisDensity_first_mid h) (e:=0.3382)
    (exp_bounds_scaled (n:=2) (u:=1) (by decide) (by norm_num)
      (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).1
  have h3 := h.axisDensity_step (r:=2.293) (by norm_num) (by norm_num) (by norm_num)
    (axisDensity_first_far h) (e:=0.1528)
    (exp_bounds_scaled (n:=2) (u:=1) (by decide) (by norm_num)
      (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).1
  have h4 := h.axisDensity_step (r:=2.4) (by norm_num) (by norm_num) (by norm_num)
    (axisDensity_first_last h) (e:=0.7482)
    (exp_bounds (u:=1) (by norm_num)
      (by norm_num [expSeries]) (by norm_num [expSeries])).1
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0.83:ℝ) ≤ 2.4),
    ← intervalIntegral.integral_add_adjacent_intervals
      (h.axisDensity_int (r:=2.293) le_rfl (by norm_num) (by norm_num))
      (h.axisDensity_int (by norm_num) (by norm_num) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (h.axisDensity_int (r:=1.6) le_rfl (by norm_num) (by norm_num))
      (h.axisDensity_int (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (h.axisDensity_int (r:=1.2) le_rfl (by norm_num) (by norm_num))
      (h.axisDensity_int (by norm_num) (by norm_num) (by norm_num))]
  linarith only [h1,h2,h3,h4]

theorem axisDensity_second_mass (h : HeadData t 0.45 0.58) :
    (∫ x in Icc (0.58:ℝ) 2.4, axisDensity t x) ≤ 2.69 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0.58:ℝ) ≤ 2.4)]
  exact (h.axisDensity_step le_rfl (by norm_num) le_rfl (axisDensity_second h)
    (exp_pos _).le).trans (by norm_num)


def axisMixture (t c b : ℝ) : ℝ :=
  parabolicWeight b * (1.006 * parabolicIntegral 1 t b 2.4) / (c+t*b-0.00025)

theorem HeadData.axisMixture_continuous (h : HeadData t T c) :
    ContinuousOn (axisMixture t c) (Icc (-1:ℝ) 1) := by
  have hi := h.parabolicIntegral_continuous (x := fun _ => 2.4) (b := id)
    (s:=Icc (-1:ℝ) 1) continuousOn_const continuousOn_id
    (fun _ _ => ⟨by linarith [h.c_bounds.2],le_rfl⟩) (fun _ hb => hb)
  exact (parabolicWeight_continuous.continuousOn.mul (continuousOn_const.mul hi)).div
    (show ContinuousOn (fun b => c+t*b-0.00025) (Icc (-1:ℝ) 1) by fun_prop)
    (fun _ hb => (h.translated_pos le_rfl hb (le_refl (-0.00025:ℝ))).ne')

theorem HeadData.axisMixture_nonneg (h : HeadData t T c) {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) :
    0 ≤ axisMixture t c b :=
  div_nonneg (mul_nonneg (parabolicWeight_nonneg hb) (mul_nonneg (by norm_num)
    (h.parabolicIntegral_pos (.inl rfl) ⟨by linarith [h.c_bounds.2],le_rfl⟩ hb).le))
      (h.translated_pos le_rfl hb (le_refl (-0.00025:ℝ))).le

theorem HeadData.axisMixture_mass (h : HeadData t T c) :
    (∫ b in Icc (-1:ℝ) 1, axisMixture t c b) < 21 := by
  have hx : (2.4:ℝ) ∈ Icc c 2.4 := ⟨by linarith [h.c_bounds.2],le_rfl⟩
  have hi : ContinuousOn (fun b => parabolicWeight b/(c+t*b-0.00025)) (Icc (-1:ℝ) 1) :=
    parabolicWeight_continuous.continuousOn.div
      (show ContinuousOn (fun b => c+t*b-0.00025) (Icc (-1:ℝ) 1) by fun_prop)
      (fun _ hb => (h.translated_pos le_rfl hb (le_refl (-0.00025:ℝ))).ne')
  have hp := h.contourBound_pos (.inl rfl) hx
  calc
    _ ≤ (1.006 * contourBound 1 T 2.4) *
        ∫ b in Icc (-1:ℝ) 1, parabolicWeight b/(c+t*b-0.00025) := by
      rw [← integral_const_mul]
      apply setIntegral_mono_on h.axisMixture_continuous.integrableOn_Icc
        (hi.integrableOn_Icc.const_mul _) measurableSet_Icc
      intro b hb
      rw [axisMixture,← mul_div_assoc,mul_comm (parabolicWeight b)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (h.integral_le_contourBound (.inl rfl) hx hb) (by norm_num))
          (parabolicWeight_nonneg hb))
        (h.translated_pos le_rfl hb (le_refl (-0.00025:ℝ))).le
    _ ≤ 1.006 * contourBound 1 T 2.4 * reciprocalLimit T :=
      mul_le_mul_of_nonneg_left h.reciprocal_mass_le (by positivity)
    _ < _ := by
      rcases h.group with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [show reciprocalLimit 0.72 = 1.30 by norm_num [reciprocalLimit]]
        linarith only [contour_first_upper_bound]
      · rw [show reciprocalLimit 0.45 = 1.85 by norm_num [reciprocalLimit]]
        linarith only [contour_second_upper_bound]


end StrictPolya
end
end
