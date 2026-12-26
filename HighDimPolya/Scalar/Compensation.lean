/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Scalar.Mixed
import Mathlib.Tactic

/-! # Compensation and reflected products -/

/-! ## The compensated weights in the scalar trace identity

The cancellations are proved before taking operator norms. The bounds
depend on t alone, and hold on the entire real radial line.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya

lemma profile_reflection (a : ℝ) : profile a=a+profile (-a) := by
  have he : 1+Real.exp (4*a)=Real.exp (4*a)*(1+Real.exp (4*(-a))) := by
    rw [mul_add,mul_one,← Real.exp_add]
    simp only [show 4*a+4*(-a)=0 by ring,Real.exp_zero]
    ring
  unfold profile
  rw [he,Real.log_mul (Real.exp_ne_zero _) (by positivity),Real.log_exp]
  ring

lemma profileSlope_reflection (a : ℝ) : profileSlope (-a)=1-profileSlope a := by
  have he : Real.exp (4*(-a))=(Real.exp (4*a))⁻¹ := by
    rw [show 4*(-a)=-(4*a) by ring,Real.exp_neg]
  unfold profileSlope
  rw [he]
  field_simp
  ring

def profileEntropy (a : ℝ) : ℝ := profile a-a*profileSlope a

lemma profileEntropy_reflection (a : ℝ) : profileEntropy (-a)=profileEntropy a := by
  unfold profileEntropy
  rw [profileSlope_reflection,profile_reflection a]
  ring

lemma profileEntropy_nonneg (a : ℝ) : 0≤profileEntropy a := by
  by_cases ha : 0≤a
  · unfold profileEntropy
    rw [profile_reflection a]
    have hh := mul_nonneg ha (sub_nonneg.mpr (profileSlope_lt_one a).le)
    nlinarith only [hh,(profile_pos (-a)).le]
  · unfold profileEntropy
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha)
      (profileSlope_pos a).le).trans (profile_pos a).le)

lemma profileEntropy_bound_nonneg {a : ℝ} (ha : 0≤a) :
    profileEntropy a≤2*Real.exp (-2*a) := by
  have hg := profile_le_exp (-a)
  have hb := profileSlope_le_exp (-a)
  have haexp : a≤Real.exp a := by linarith only [Real.add_one_le_exp a]
  have hab := mul_le_mul haexp hb (profileSlope_pos (-a)).le (Real.exp_pos a).le
  have hex : Real.exp a*Real.exp (4*(-a))=Real.exp (-3*a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hex] at hab
  have h3 := Real.exp_le_exp.mpr (show -3*a≤-2*a by linarith only [ha])
  have h4 := Real.exp_le_exp.mpr (show 4*(-a)≤-2*a by linarith only [ha])
  have he : profileEntropy a=profile (-a)+a*profileSlope (-a) := by
    unfold profileEntropy
    rw [profile_reflection a,profileSlope_reflection]
    ring
  rw [he]
  exact (add_le_add (hg.trans h4) (hab.trans h3)).trans_eq (by ring)

theorem profileEntropy_bound (a : ℝ) :
    profileEntropy a≤2*Real.exp (-2*|a|) := by
  by_cases ha : 0≤a
  · rw [abs_of_nonneg ha]
    exact profileEntropy_bound_nonneg ha
  · rw [← profileEntropy_reflection a,abs_of_nonpos (le_of_not_ge ha)]
    exact profileEntropy_bound_nonneg (neg_nonneg.mpr (le_of_not_ge ha))

lemma profile_le_abs_add_one (a : ℝ) : profile a≤|a|+1 := by
  by_cases ha : 0≤a
  · simpa only [abs_of_nonneg ha] using profile_le_add_one ha
  · have he := Real.exp_le_one_iff.mpr (show 4*a≤0 by linarith only [le_of_not_ge ha])
    exact ((profile_le_exp a).trans he).trans (by linarith only [abs_nonneg a])

lemma profile_mul_entropy_bound (a : ℝ) : profile a*profileEntropy a≤2 := by
  have hg : profile a≤Real.exp |a| :=
    (profile_le_abs_add_one a).trans (Real.add_one_le_exp |a|)
  have hm := mul_le_mul hg (profileEntropy_bound a) (profileEntropy_nonneg a)
    (Real.exp_pos |a|).le
  have he : Real.exp |a| * (2*Real.exp (-2*|a|))=2*Real.exp (-|a|) := by
    rw [← mul_assoc,mul_comm (Real.exp |a|) 2,mul_assoc,← Real.exp_add]
    congr 1
    ring_nf
  rw [he] at hm
  have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg a))
  nlinarith only [hm,hh]

lemma profile_mul_slope_complement_bound (a : ℝ) :
    profile a*(1-profileSlope a)≤1 := by
  have hh := mul_le_mul_of_nonneg_right (profile_le_exp a)
    (sub_nonneg.mpr (profileSlope_lt_one a).le)
  have he : Real.exp (4*a)*(1-profileSlope a)=profileSlope a := by
    unfold profileSlope
    field_simp
    ring
  rw [he] at hh
  exact hh.trans (profileSlope_lt_one a).le

def scalarCompensatedLinear (t s : ℝ) : ℝ :=
  s*profileSlope (t-s)+profile (t-s)

def scalarCompensatedQuadratic (t s : ℝ) : ℝ :=
  s*profile (t-s)*profileSlope (t-s)-t*profile (t-s)+profile (t-s)^2

lemma scalarCompensatedLinear_entropy (t s : ℝ) :
    scalarCompensatedLinear t s=t*profileSlope (t-s)+profileEntropy (t-s) := by
  unfold scalarCompensatedLinear profileEntropy
  ring

lemma scalarCompensatedQuadratic_entropy (t s : ℝ) :
    scalarCompensatedQuadratic t s=
      profile (t-s)*profileEntropy (t-s)-
        t*(profile (t-s)*(1-profileSlope (t-s))) := by
  unfold scalarCompensatedQuadratic profileEntropy
  ring

theorem scalarCompensatedLinear_bound (t s : ℝ) :
    |scalarCompensatedLinear t s|≤|t|+2 := by
  rw [scalarCompensatedLinear_entropy]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (profileSlope_pos _),
    abs_of_nonneg (profileEntropy_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left (profileSlope_lt_one (t-s)).le (abs_nonneg t)
  have h2 := (profileEntropy_bound (t-s)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (show -2*|t-s|≤0 by nlinarith only [abs_nonneg (t-s)])) (by norm_num : (0:ℝ)≤2))
  simpa only [mul_one] using add_le_add h1 h2

theorem scalarCompensatedQuadratic_bound (t s : ℝ) :
    |scalarCompensatedQuadratic t s|≤2+|t| := by
  rw [scalarCompensatedQuadratic_entropy]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (profile_pos _).le (profileEntropy_nonneg _)),
    abs_mul,abs_of_nonneg (mul_nonneg (profile_pos _).le
      (sub_nonneg.mpr (profileSlope_lt_one _).le))]
  have hh := mul_le_mul_of_nonneg_left (profile_mul_slope_complement_bound (t-s))
    (abs_nonneg t)
  simpa only [mul_one] using add_le_add (profile_mul_entropy_bound (t-s)) hh

lemma hasDerivAt_profileEntropy (a : ℝ) :
    HasDerivAt profileEntropy
      (-a*(4*Real.exp (4*a)/(1+Real.exp (4*a))^2)) a := by
  convert (hasDerivAt_profile a).sub
    ((hasDerivAt_id a).mul (hasDerivAt_profileSlope a)) using 1
  · rfl
  · dsimp only [id_eq]
    ring

lemma continuous_scalarCompensatedLinear (t : ℝ) :
    Continuous (scalarCompensatedLinear t) := by
  exact ((continuous_id.mul (continuous_profileSlope.comp
    (continuous_const.sub continuous_id))).add
      (continuous_profile.comp (continuous_const.sub continuous_id)))

lemma continuous_scalarCompensatedQuadratic (t : ℝ) :
    Continuous (scalarCompensatedQuadratic t) := by
  exact (((continuous_id.mul (continuous_profile.comp (continuous_const.sub continuous_id))).mul
    (continuous_profileSlope.comp (continuous_const.sub continuous_id))).sub
      (continuous_const.mul (continuous_profile.comp (continuous_const.sub continuous_id)))).add
        ((continuous_profile.comp (continuous_const.sub continuous_id)).pow 2)

end HighDimPolya

end
end

/-! ## Compensated weights controlled by the three-quarter profile

The weights are not Lipschitz functions of g at zero. Comparing
their derivatives with that of g^(3/4) preserves the correct small-g tail.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya

lemma profile_quarter_bound (a : ℝ) :
    profile a^(1/4:ℝ)≤Real.exp a := by
  by_cases ha : 0≤a
  · have hg := (profile_le_add_one ha).trans (Real.add_one_le_exp a)
    have hh := Real.rpow_le_rpow (profile_pos a).le hg (by norm_num : (0:ℝ)≤1/4)
    rw [← Real.exp_mul] at hh
    exact hh.trans (Real.exp_le_exp.mpr (by nlinarith only [ha]))
  · have hh := Real.rpow_le_rpow (profile_pos a).le (profile_le_exp a)
      (by norm_num : (0:ℝ)≤1/4)
    rw [← Real.exp_mul,show 4*a*(1/4:ℝ)=a by ring] at hh
    exact hh

lemma slope_complement_exp_bound (a : ℝ) :
    1-profileSlope a≤Real.exp (-4*a) := by
  rw [← profileSlope_reflection a]
  convert profileSlope_le_exp (-a) using 1; congr 1; ring

lemma quarter_complement_bound (a : ℝ) :
    profile a^(1/4:ℝ)*(1-profileSlope a)≤1 := by
  by_cases ha : 0≤a
  · have hh := mul_le_mul (profile_quarter_bound a) (slope_complement_exp_bound a)
      (sub_nonneg.mpr (profileSlope_lt_one a).le) (Real.exp_pos a).le
    rw [← Real.exp_add] at hh
    exact hh.trans (Real.exp_le_one_iff.mpr (by linarith only [ha]))
  · have hh := mul_le_mul_of_nonneg_left
      (show 1-profileSlope a≤1 by linarith only [(profileSlope_pos a).le])
      (Real.rpow_pos_of_pos (profile_pos a) (1/4:ℝ)).le
    rw [mul_one] at hh
    exact (hh.trans (profile_quarter_bound a)).trans
      (Real.exp_le_one_iff.mpr (le_of_not_ge ha))

lemma quarter_entropy_bound (a : ℝ) :
    profile a^(1/4:ℝ)*profileEntropy a≤2 := by
  have hh := mul_le_mul (profile_quarter_bound a) (profileEntropy_bound a)
    (profileEntropy_nonneg a) (Real.exp_pos a).le
  have he : Real.exp a*(2*Real.exp (-2*|a|))=2*Real.exp (a-2*|a|) := by
    rw [← mul_assoc,mul_comm (Real.exp a) 2,mul_assoc,← Real.exp_add]
    congr 1
    ring_nf
  rw [he] at hh
  have hx := Real.exp_le_one_iff.mpr (show a-2*|a|≤0 by
    nlinarith only [le_abs_self a,abs_nonneg a])
  nlinarith only [hh,hx]

lemma shifted_quarter_complement_bound (t a : ℝ) :
    |t-a| * (profile a^(1/4:ℝ)*(1-profileSlope a))≤|t|+1 := by
  have hta : |t-a|≤|t|+|a| := abs_sub t a
  by_cases ha : 0≤a
  · have hq := mul_le_mul (profile_quarter_bound a) (slope_complement_exp_bound a)
      (sub_nonneg.mpr (profileSlope_lt_one a).le) (Real.exp_pos a).le
    rw [← Real.exp_add,show a+ -4*a= -3*a by ring] at hq
    have he1 := Real.one_le_exp_iff.mpr ha
    have hae : a≤Real.exp a := by linarith only [Real.add_one_le_exp a]
    have ht : |t-a|≤(|t|+1)*Real.exp a := by
      rw [abs_of_nonneg ha] at hta
      have hm := mul_le_mul_of_nonneg_left he1 (abs_nonneg t)
      nlinarith only [hta,hae,hm]
    have hh := mul_le_mul ht hq
      (mul_nonneg (Real.rpow_pos_of_pos (profile_pos a) _).le
        (sub_nonneg.mpr (profileSlope_lt_one a).le))
      (mul_nonneg (by positivity : 0≤|t|+1) (Real.exp_pos a).le)
    rw [mul_assoc,← Real.exp_add,show a+ -3*a= -2*a by ring] at hh
    exact hh.trans (by
      have hx := Real.exp_le_one_iff.mpr (show -2*a≤0 by linarith only [ha])
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx
        (by positivity : 0≤|t|+1))
  · have hq := (mul_le_mul_of_nonneg_left
      (show 1-profileSlope a≤1 by linarith only [(profileSlope_pos a).le])
      (Real.rpow_pos_of_pos (profile_pos a) (1/4:ℝ)).le)
    rw [mul_one] at hq
    have hh := mul_le_mul hta (hq.trans (profile_quarter_bound a))
      (mul_nonneg (Real.rpow_pos_of_pos (profile_pos a) _).le
        (sub_nonneg.mpr (profileSlope_lt_one a).le))
      (add_nonneg (abs_nonneg t) (abs_nonneg a))
    have hex : |a| * Real.exp a≤1 := by
      have hm := mul_le_mul_of_nonneg_right
        (show |a|≤Real.exp (-a) by
          rw [abs_of_nonpos (le_of_not_ge ha)]
          linarith only [Real.add_one_le_exp (-a)]) (Real.exp_pos a).le
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hm
      exact hm
    have htex := mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (le_of_not_ge ha)) (abs_nonneg t)
    nlinarith only [hh,hex,htex]

lemma profile_shifted_quarter_complement_bound (t a : ℝ) :
    profile a*(|t-a| * (profile a^(1/4:ℝ)*(1-profileSlope a)))≤|t|+1 := by
  by_cases ha : 0≤a
  · have hg := (profile_le_add_one ha).trans (Real.add_one_le_exp a)
    have hq := mul_le_mul (profile_quarter_bound a) (slope_complement_exp_bound a)
      (sub_nonneg.mpr (profileSlope_lt_one a).le) (Real.exp_pos a).le
    rw [← Real.exp_add,show a+ -4*a= -3*a by ring] at hq
    have hta : |t-a|≤(|t|+1)*Real.exp a := by
      have ht := abs_sub t a
      rw [abs_of_nonneg ha] at ht
      have he := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr ha) (abs_nonneg t)
      nlinarith only [ht,he,Real.add_one_le_exp a]
    have h1 := mul_le_mul hta hq
      (mul_nonneg (Real.rpow_pos_of_pos (profile_pos a) _).le
        (sub_nonneg.mpr (profileSlope_lt_one a).le))
      (by positivity : 0≤(|t|+1)*Real.exp a)
    have h2 := mul_le_mul hg h1
      (mul_nonneg (abs_nonneg _) (mul_nonneg (Real.rpow_pos_of_pos (profile_pos a) _).le
        (sub_nonneg.mpr (profileSlope_lt_one a).le))) (Real.exp_pos a).le
    have he : Real.exp a*((|t|+1)*Real.exp a*Real.exp (-3*a))=
        (|t|+1)*Real.exp (-a) := by
      calc _ = (|t|+1)*(Real.exp a*Real.exp a*Real.exp (-3*a)) := by ring
        _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring_nf
    rw [he] at h2
    exact h2.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)) (by positivity : 0≤|t|+1))
  · have hg := (profile_le_exp a).trans
      (Real.exp_le_one_iff.mpr (show 4*a≤0 by linarith only [le_of_not_ge ha]))
    have hh := mul_le_mul_of_nonneg_right hg
      (mul_nonneg (abs_nonneg (t-a)) (mul_nonneg
        (Real.rpow_pos_of_pos (profile_pos a) (1/4:ℝ)).le
        (sub_nonneg.mpr (profileSlope_lt_one a).le)))
    simpa only [one_mul] using hh.trans (by
      simpa only [one_mul] using shifted_quarter_complement_bound t a)

lemma profileSlope_derivative_identity (a : ℝ) :
    4*Real.exp (4*a)/(1+Real.exp (4*a))^2=
      4*profileSlope a*(1-profileSlope a) := by
  unfold profileSlope
  field_simp
  ring

lemma hasDerivAt_compensatedLinear_profile (t a : ℝ) :
    HasDerivAt (fun a => t*profileSlope a+profileEntropy a)
      ((t-a)*(4*profileSlope a*(1-profileSlope a))) a := by
  convert ((hasDerivAt_profileSlope a).const_mul t).add
    (hasDerivAt_profileEntropy a) using 1
  rw [profileSlope_derivative_identity]
  ring

lemma compensatedLinear_derivative_fractional_bound (t a : ℝ) :
    |(t-a)*(4*profileSlope a*(1-profileSlope a))|≤
      (16*(|t|+2))*fractionalProfileSlope (3/4) a := by
  let u := profile a^(-1/4:ℝ)*profileSlope a
  have hu : 0≤u := mul_nonneg (Real.rpow_pos_of_pos (profile_pos a) _).le (profileSlope_pos a).le
  have hpow : profile a^(1/4:ℝ)*profile a^(-1/4:ℝ)=1 := by
    rw [← Real.rpow_add (profile_pos a)]
    norm_num
  have he : |(t-a)*(4*profileSlope a*(1-profileSlope a))|=
      4*(|t-a| * (profile a^(1/4:ℝ)*(1-profileSlope a)))*u := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (profileSlope_pos a).le)
        (sub_nonneg.mpr (profileSlope_lt_one a).le))]
    dsimp [u]
    calc _ = (4*|t-a| * (1-profileSlope a)*profileSlope a)*
          (profile a^(1/4:ℝ)*profile a^(-1/4:ℝ)) := by rw [hpow]; ring
      _ = _ := by ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_right
    (shifted_quarter_complement_bound t a) hu
  have hf : fractionalProfileSlope (3/4) a=(3/4:ℝ)*u := by
    dsimp [fractionalProfileSlope,u]
    norm_num
    ring
  rw [hf]
  nlinarith only [hh,hu,abs_nonneg t]

lemma derivative_comparison_difference
    {f q f' q' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x,HasDerivAt f (f' x) x) (hq : ∀ x,HasDerivAt q (q' x) x)
    (_hL : 0≤L) (hqm : Monotone q) (hbound : ∀ x,|f' x|≤L*q' x)
    (x y : ℝ) : |f x-f y|≤L*|q x-q y| := by
  have hplus : Monotone (fun x => L*q x+f x) := by
    apply monotone_of_deriv_nonneg
      (fun x => ((hq x).const_mul L |>.add (hf x)).differentiableAt)
    intro x
    rw [((hq x).const_mul L |>.add (hf x)).deriv]
    nlinarith only [(abs_le.mp (hbound x)).1]
  have hminus : Monotone (fun x => L*q x-f x) := by
    apply monotone_of_deriv_nonneg
      (fun x => ((hq x).const_mul L |>.sub (hf x)).differentiableAt)
    intro x
    rw [((hq x).const_mul L |>.sub (hf x)).deriv]
    nlinarith only [(abs_le.mp (hbound x)).2]
  wlog hxy : x≤y generalizing x y
  · have hh := this y x (le_of_not_ge hxy)
    simpa only [abs_sub_comm] using hh
  have hp := hplus hxy
  have hm := hminus hxy
  have hqxy := hqm hxy
  rw [abs_of_nonpos (sub_nonpos.mpr hqxy)]
  apply abs_le.mpr
  constructor <;> dsimp only at hp hm <;> nlinarith only [hp,hm]

theorem scalarCompensatedLinear_fractional_difference (t a b : ℝ) :
    |scalarCompensatedLinear t (t-a)-scalarCompensatedLinear t (t-b)|≤
      (16*(|t|+2))*|fractionalProfile (3/4) a-fractionalProfile (3/4) b| := by
  have hh := derivative_comparison_difference (hasDerivAt_compensatedLinear_profile t)
    (hasDerivAt_fractionalProfile (3/4)) (by positivity : 0≤16*(|t|+2))
    (fractionalProfile_monotone (by norm_num : (0:ℝ)≤3/4))
    (compensatedLinear_derivative_fractional_bound t) a b
  simpa only [scalarCompensatedLinear_entropy,sub_sub_cancel] using hh

lemma hasDerivAt_compensatedQuadratic_profile (t a : ℝ) :
    HasDerivAt (fun a => profile a*(t*profileSlope a+profileEntropy a-t))
      (profileSlope a*(t*profileSlope a+profileEntropy a-t)+
        profile a*((t-a)*(4*profileSlope a*(1-profileSlope a)))) a := by
  exact (hasDerivAt_profile a).mul
    ((hasDerivAt_compensatedLinear_profile t a).sub_const t)

lemma compensatedQuadratic_derivative_fractional_bound (t a : ℝ) :
    |profileSlope a*(t*profileSlope a+profileEntropy a-t)+
      profile a*((t-a)*(4*profileSlope a*(1-profileSlope a)))|≤
      (32*(|t|+2))*fractionalProfileSlope (3/4) a := by
  let u := profile a^(-1/4:ℝ)*profileSlope a
  let q := profile a^(1/4:ℝ)
  let c := 1-profileSlope a
  have hu : 0≤u := mul_nonneg (Real.rpow_pos_of_pos (profile_pos a) _).le (profileSlope_pos a).le
  have hq : 0≤q := (Real.rpow_pos_of_pos (profile_pos a) _).le
  have hc : 0≤c := sub_nonneg.mpr (profileSlope_lt_one a).le
  have hqu : q*u=profileSlope a := by
    dsimp [q,u]
    rw [← mul_assoc,← Real.rpow_add (profile_pos a)]
    norm_num
  have hh1 : |t*profileSlope a+profileEntropy a-t|≤profileEntropy a+|t| * c := by
    have he : t*profileSlope a+profileEntropy a-t=profileEntropy a-t*c := by dsimp [c]; ring
    rw [he]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (profileEntropy_nonneg a),
      abs_mul,abs_of_nonneg hc])
  have hterm : |profileSlope a*(t*profileSlope a+profileEntropy a-t)|≤
      profileSlope a*(profileEntropy a+|t| * c) := by
    rw [abs_mul,abs_of_pos (profileSlope_pos a)]
    exact mul_le_mul_of_nonneg_left hh1 (profileSlope_pos a).le
  have hnorm := (abs_add_le
    (profileSlope a*(t*profileSlope a+profileEntropy a-t))
    (profile a*((t-a)*(4*profileSlope a*(1-profileSlope a))))).trans
      (add_le_add hterm
      (le_refl |profile a*((t-a)*(4*profileSlope a*(1-profileSlope a)))|))
  have he2 : |profile a*((t-a)*(4*profileSlope a*(1-profileSlope a)))|=
      4*(profile a*(|t-a| * (q*c)))*u := by
    rw [abs_mul,abs_of_pos (profile_pos a),abs_mul,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (profileSlope_pos a).le) hc)]
    calc _ = 4*profile a*|t-a| * c*(q*u) := by rw [hqu]; dsimp [c]; ring
      _ = _ := by ring
  have he3 : profileSlope a*(profileEntropy a+|t| * c)=
      (q*profileEntropy a+|t| * (q*c))*u := by
    calc _ = (q*u)*(profileEntropy a+|t| * c) := by rw [hqu]
      _ = _ := by ring
  rw [he2,he3] at hnorm
  have h1 := mul_le_mul_of_nonneg_right (quarter_entropy_bound a) hu
  have h2 := mul_le_mul_of_nonneg_right (quarter_complement_bound a) hu
  have h3 := mul_le_mul_of_nonneg_right (profile_shifted_quarter_complement_bound t a) hu
  have hf : fractionalProfileSlope (3/4) a=(3/4:ℝ)*u := by
    dsimp [fractionalProfileSlope,u]
    norm_num
    ring
  rw [hf]
  dsimp only [q,c] at hnorm
  nlinarith only [hnorm,h1,mul_le_mul_of_nonneg_left h2 (abs_nonneg t),h3,hu,
    mul_nonneg (abs_nonneg t) hu]

theorem scalarCompensatedQuadratic_fractional_difference (t a b : ℝ) :
    |scalarCompensatedQuadratic t (t-a)-scalarCompensatedQuadratic t (t-b)|≤
      (32*(|t|+2))*|fractionalProfile (3/4) a-fractionalProfile (3/4) b| := by
  have hh := derivative_comparison_difference (hasDerivAt_compensatedQuadratic_profile t)
    (hasDerivAt_fractionalProfile (3/4)) (by positivity : 0≤32*(|t|+2))
    (fractionalProfile_monotone (by norm_num : (0:ℝ)≤3/4))
    (compensatedQuadratic_derivative_fractional_bound t) a b
  have he (a : ℝ) : scalarCompensatedQuadratic t (t-a)=
      profile a*(t*profileSlope a+profileEntropy a-t) := by
    rw [scalarCompensatedQuadratic_entropy,sub_sub_cancel]
    ring
  simpa only [he] using hh

end HighDimPolya

end
end

/-! ## The bounded remainder in the s g multiplier

Writing a=t-s, the exact identity is s g(a)=t g(a)-g(a)^2+
g(a)g(-a). The remainder is controlled by the three-quarter profile,
including the small-g tail.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya

def profileReflectedProduct (a : ℝ) : ℝ := profile a*profile (-a)

lemma profile_quarter_reflected_bound (a : ℝ) :
    profile a^(1/4:ℝ)*profile (-a)≤1 := by
  by_cases ha : 0≤a
  · have hh := mul_le_mul (profile_quarter_bound a) (profile_le_exp (-a))
      (profile_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add] at hh
    exact hh.trans (Real.exp_le_one_iff.mpr (by linarith only [ha]))
  · have hg : profile (-a)≤Real.exp (-a) := by
      have hh := (profile_le_abs_add_one (-a)).trans (Real.add_one_le_exp |-a|)
      simpa only [abs_of_nonneg (neg_nonneg.mpr (le_of_not_ge ha))] using hh
    have hh := mul_le_mul (profile_quarter_bound a) hg (profile_pos _).le (Real.exp_pos _).le
    simpa only [← Real.exp_add,add_neg_cancel,Real.exp_zero] using hh

lemma profile_quarter_exp_remainder_bound (a : ℝ) :
    profile a^(1/4:ℝ)*profile a*Real.exp (-4*a)≤1 := by
  by_cases ha : 0≤a
  · have hg := (profile_le_add_one ha).trans (Real.add_one_le_exp a)
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul (profile_quarter_bound a) hg (profile_pos _).le (Real.exp_pos _).le)
      (Real.exp_pos (-4*a)).le
    rw [← Real.exp_add,← Real.exp_add] at hh
    exact hh.trans (Real.exp_le_one_iff.mpr (by linarith only [ha]))
  · have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul (profile_quarter_bound a) (profile_le_exp a)
        (profile_pos _).le (Real.exp_pos _).le) (Real.exp_pos (-4*a)).le
    rw [← Real.exp_add,← Real.exp_add] at hh
    exact hh.trans (Real.exp_le_one_iff.mpr (by linarith only [le_of_not_ge ha]))

lemma profileSlope_complement_ratio (a : ℝ) :
    1-profileSlope a=profileSlope a*Real.exp (-4*a) := by
  rw [show -4*a=-(4*a) by ring,Real.exp_neg]
  unfold profileSlope
  field_simp
  ring

lemma hasDerivAt_profileReflectedProduct (a : ℝ) :
    HasDerivAt profileReflectedProduct
      (profileSlope a*profile (-a)-profile a*(1-profileSlope a)) a := by
  convert (hasDerivAt_profile a).mul
    ((hasDerivAt_profile (-a)).comp a (hasDerivAt_neg a)) using 1
  · rfl
  · dsimp only [Function.comp_apply]
    rw [profileSlope_reflection]
    ring

lemma profileReflectedProduct_derivative_fractional_bound (a : ℝ) :
    |profileSlope a*profile (-a)-profile a*(1-profileSlope a)|≤
      4*fractionalProfileSlope (3/4) a := by
  let u := profile a^(-1/4:ℝ)*profileSlope a
  have hu : 0≤u := mul_nonneg (Real.rpow_pos_of_pos (profile_pos a) _).le
    (profileSlope_pos a).le
  have hpow : profile a^(1/4:ℝ)*profile a^(-1/4:ℝ)=1 := by
    rw [← Real.rpow_add (profile_pos a)]
    norm_num
  have he : profileSlope a*profile (-a)-profile a*(1-profileSlope a)=
      u*(profile a^(1/4:ℝ)*profile (-a)-
        profile a^(1/4:ℝ)*profile a*Real.exp (-4*a)) := by
    rw [profileSlope_complement_ratio]
    dsimp [u]
    calc _ = (profileSlope a*profile (-a)-
          profile a*(profileSlope a*Real.exp (-4*a)))*
          (profile a^(1/4:ℝ)*profile a^(-1/4:ℝ)) := by rw [hpow]; ring
      _ = _ := by ring
  have hx : |profile a^(1/4:ℝ)*profile (-a)-
      profile a^(1/4:ℝ)*profile a*Real.exp (-4*a)|≤2 := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos (profile_pos a) _).le
      (profile_pos (-a)).le),abs_of_nonneg (mul_nonneg
        (mul_nonneg (Real.rpow_pos_of_pos (profile_pos a) _).le (profile_pos a).le)
        (Real.exp_pos _).le)]
    convert add_le_add (profile_quarter_reflected_bound a)
      (profile_quarter_exp_remainder_bound a) using 1; norm_num
  rw [he,abs_mul,abs_of_nonneg hu]
  have hf : fractionalProfileSlope (3/4) a=(3/4:ℝ)*u := by
    dsimp [fractionalProfileSlope,u]
    norm_num
    ring
  rw [hf]
  nlinarith only [mul_le_mul_of_nonneg_left hx hu,hu]

theorem profileReflectedProduct_fractional_difference (a b : ℝ) :
    |profileReflectedProduct a-profileReflectedProduct b|≤
      4*|fractionalProfile (3/4) a-fractionalProfile (3/4) b| :=
  derivative_comparison_difference hasDerivAt_profileReflectedProduct
    (hasDerivAt_fractionalProfile (3/4)) (by norm_num)
    (fractionalProfile_monotone (by norm_num : (0:ℝ)≤3/4))
    profileReflectedProduct_derivative_fractional_bound a b

lemma scalar_sg_reflected_identity (t s : ℝ) :
    s*profile (t-s)=t*profile (t-s)-profile (t-s)^2+
      profileReflectedProduct (t-s) := by
  unfold profileReflectedProduct
  have hh := profile_reflection (t-s)
  have hm := congrArg (fun x : ℝ => x*profile (t-s)) hh
  nlinarith only [hm]

end HighDimPolya

end
end

/-! ## Uniform shifted three-quarter profile differences

The translation and shift are arbitrary. The exponential constant depends
only on t, and no frame or lifted rank enters this scalar estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory

lemma profile_reverse_shift_bound (x t : ℝ) :
    profile x≤Real.exp (4*|t|)*profile (x+t) := by
  have hx : x≤x+t+|t| := by nlinarith only [neg_abs_le t]
  exact (strictMono_profile.monotone hx).trans (profile_shift_le (x+t) (abs_nonneg t))

lemma profile_inverse_quarter_shift_bound (x t : ℝ) :
    profile (x+t)^(-1/4:ℝ)≤Real.exp |t| * profile x^(-1/4:ℝ) := by
  have hh := Real.rpow_le_rpow (profile_pos x).le (profile_reverse_shift_bound x t)
    (by norm_num : (0:ℝ)≤1/4)
  rw [Real.mul_rpow (Real.exp_pos _).le (profile_pos _).le,← Real.exp_mul,
    show (4*|t|)*(1/4:ℝ)=|t| by ring] at hh
  rw [show (-1/4:ℝ)=-(1/4:ℝ) by ring,Real.rpow_neg (profile_pos _).le,
    Real.rpow_neg (profile_pos _).le]
  have hdiv : 1/profile (x+t)^(1/4:ℝ)≤Real.exp |t| /profile x^(1/4:ℝ) := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos (profile_pos _) _)
      (Real.rpow_pos_of_pos (profile_pos _) _)).mpr
    simpa only [one_mul] using hh
  simpa only [div_eq_mul_inv,one_mul] using hdiv

lemma fractionalProfileSlope_shift_bound (x t : ℝ) :
    fractionalProfileSlope (3/4) (x+t)≤
      Real.exp (5*|t|)*fractionalProfileSlope (3/4) x := by
  have hh := mul_le_mul (profile_inverse_quarter_shift_bound x t) (profileSlope_shift_le x t)
    (profileSlope_pos _).le
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (profile_pos _) _).le)
  have hm := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤3/4)
  have he : Real.exp |t| * Real.exp (4*|t|)=Real.exp (5*|t|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hx : (3/4:ℝ)-1=(-1/4:ℝ) := by ring
  dsimp [fractionalProfileSlope]
  rw [hx]
  calc _ ≤ (3/4:ℝ)*(Real.exp |t| * profile x^(-1/4:ℝ)*
      (Real.exp (4*|t|)*profileSlope x)) := by convert hm using 1; ring
    _ = Real.exp (5*|t|)*((3/4:ℝ)*profile x^(-1/4:ℝ)*profileSlope x) := by
      calc _ = (Real.exp |t| * Real.exp (4*|t|))*
          ((3/4:ℝ)*profile x^(-1/4:ℝ)*profileSlope x) := by ring
        _ = _ := by rw [he]

theorem fractionalProfile_shift_difference (x y t : ℝ) :
    |fractionalProfile (3/4) (x+t)-fractionalProfile (3/4) (y+t)|≤
      Real.exp (5*|t|)*|fractionalProfile (3/4) x-fractionalProfile (3/4) y| := by
  apply derivative_comparison_difference
    (f := fun x => fractionalProfile (3/4) (x+t))
    (q := fractionalProfile (3/4)) (L := Real.exp (5*|t|))
    (f' := fun x => fractionalProfileSlope (3/4) (x+t))
    (q' := fractionalProfileSlope (3/4)) (x := x) (y := y)
  · intro x
    convert (hasDerivAt_fractionalProfile (3/4) (x+t)).comp x
      ((hasDerivAt_id x).add_const t) using 1 <;> first | rfl | simp
  · exact hasDerivAt_fractionalProfile (3/4)
  · exact (Real.exp_pos _).le
  · exact fractionalProfile_monotone (by norm_num : (0:ℝ)≤3/4)
  · intro x
    rw [abs_of_nonneg (fractionalProfileSlope_nonneg (by norm_num : (0:ℝ)≤3/4) _)]
    exact fractionalProfileSlope_shift_bound x t

set_option maxHeartbeats 800000 in
theorem shiftedFractional_translation_integral_uniform {d : ℕ} (hd : 4≤d)
    (t : ℝ) (r v : Ambient d) :
    Integrable (fun x => (fractionalProfile (3/4) (t-(‖x+v+r‖^2-(d:ℝ)/2))-
      fractionalProfile (3/4) (t-(‖x+r‖^2-(d:ℝ)/2)))^2) (angularFrequencyMeasure d) ∧
    (∫ x,(fractionalProfile (3/4) (t-(‖x+v+r‖^2-(d:ℝ)/2))-
      fractionalProfile (3/4) (t-(‖x+r‖^2-(d:ℝ)/2)))^2 ∂angularFrequencyMeasure d)≤
      (5*Real.exp (5*|t|)^2*fractionalCommutatorConstant)*radialWeylDensity d*
        (1-Real.exp (-‖v‖^2/4)) := by
  let F := fun x : Ambient d =>
    (fractionalProfile (3/4) (t-(‖x+v+r‖^2-(d:ℝ)/2))-
      fractionalProfile (3/4) (t-(‖x+r‖^2-(d:ℝ)/2)))^2
  let G := fun x : Ambient d =>
    (fractionalProfile (3/4) ((d:ℝ)/2-‖x+r+v‖^2)-
      fractionalProfile (3/4) ((d:ℝ)/2-‖x+r‖^2))^2
  have hGi : Integrable G (angularFrequencyMeasure d) :=
    (integrable_radialFractional_difference d v).comp_add_right r
  have hFG (x : Ambient d) : F x≤Real.exp (5*|t|)^2*G x := by
    have hh := pow_le_pow_left₀ (abs_nonneg _)
      (fractionalProfile_shift_difference ((d:ℝ)/2-‖x+v+r‖^2)
        ((d:ℝ)/2-‖x+r‖^2) t) 2
    rw [mul_pow,sq_abs,sq_abs] at hh
    convert hh using 1 <;> dsimp [F,G]
    · congr 3 <;> ring
    · rw [show x+r+v=x+v+r by abel]
  have hFm : Measurable F := ((continuous_fractionalProfile (3/4)).comp (by fun_prop) |>.sub
    ((continuous_fractionalProfile (3/4)).comp (by fun_prop))).measurable.pow_const 2
  have hFi : Integrable F (angularFrequencyMeasure d) :=
    (hGi.const_mul (Real.exp (5*|t|)^2)).mono' hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hFG x)
  refine ⟨hFi,(integral_mono hFi (hGi.const_mul _) hFG).trans ?_⟩
  rw [integral_const_mul,integral_add_right_eq_self
    (fun x => (fractionalProfile (3/4) ((d:ℝ)/2-‖x+v‖^2)-
      fractionalProfile (3/4) ((d:ℝ)/2-‖x‖^2))^2) r]
  have hh := mul_le_mul_of_nonneg_left (radialFractional_translation_uniform hd v)
    (sq_nonneg (Real.exp (5*|t|)))
  convert hh using 1; ring

end HighDimPolya

end
end

/-! ## Fourier commutators of the two compensated weights

False selects sb+g and true selects sgb-tg+g². Both symbols and their
uniform commutator estimates are constructed from the profile.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def scalarCompensatedWeight (quadratic : Bool) (t s : ℝ) : ℝ :=
  if quadratic then scalarCompensatedQuadratic t s else scalarCompensatedLinear t s

lemma scalarCompensatedWeight_bound (k : Bool) (t s : ℝ) :
    |scalarCompensatedWeight k t s|≤|t|+2 := by
  cases k
  · exact scalarCompensatedLinear_bound t s
  · change |scalarCompensatedQuadratic t s|≤|t|+2
    simpa only [add_comm] using scalarCompensatedQuadratic_bound t s

lemma scalarCompensatedWeight_continuous (k : Bool) (t : ℝ) :
    Continuous (scalarCompensatedWeight k t) := by
  cases k
  · exact continuous_scalarCompensatedLinear t
  · exact continuous_scalarCompensatedQuadratic t

lemma scalarCompensatedWeight_fractional_difference (k : Bool) (t a b : ℝ) :
    |scalarCompensatedWeight k t (t-a)-scalarCompensatedWeight k t (t-b)|≤
      (32*(|t|+2))*|fractionalProfile (3/4) a-fractionalProfile (3/4) b| := by
  cases k
  · apply (scalarCompensatedLinear_fractional_difference t a b).trans
    exact mul_le_mul_of_nonneg_right (by nlinarith only [abs_nonneg t]) (abs_nonneg _)
  · exact scalarCompensatedQuadratic_fractional_difference t a b

def scalarCompensatedCommutatorConstant (t : ℝ) : ℝ :=
  (32*(|t|+2))^2*(5*Real.exp (5*|t|)^2*fractionalCommutatorConstant)

lemma scalarCompensatedCommutatorConstant_nonneg (t : ℝ) :
    0 ≤ scalarCompensatedCommutatorConstant t := by
  exact mul_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg (by norm_num) (sq_nonneg _)) fractionalCommutatorConstant_nonneg)

set_option maxHeartbeats 800000 in
theorem scalarCompensated_translation_uniform {d : ℕ} (hd : 4≤d)
    (k : Bool) (t : ℝ) (r v : Ambient d) :
    Integrable (fun x => (scalarCompensatedWeight k t (‖x+v+r‖^2-(d:ℝ)/2)-
      scalarCompensatedWeight k t (‖x+r‖^2-(d:ℝ)/2))^2) (angularFrequencyMeasure d) ∧
    (∫ x,(scalarCompensatedWeight k t (‖x+v+r‖^2-(d:ℝ)/2)-
      scalarCompensatedWeight k t (‖x+r‖^2-(d:ℝ)/2))^2 ∂angularFrequencyMeasure d)≤
      scalarCompensatedCommutatorConstant t*radialWeylDensity d*
        (1-Real.exp (-‖v‖^2/4)) := by
  let F := fun x : Ambient d =>
    (scalarCompensatedWeight k t (‖x+v+r‖^2-(d:ℝ)/2)-
      scalarCompensatedWeight k t (‖x+r‖^2-(d:ℝ)/2))^2
  let G := fun x : Ambient d =>
    (fractionalProfile (3/4) (t-(‖x+v+r‖^2-(d:ℝ)/2))-
      fractionalProfile (3/4) (t-(‖x+r‖^2-(d:ℝ)/2)))^2
  have hG := shiftedFractional_translation_integral_uniform hd t r v
  have hFG (x : Ambient d) : F x≤(32*(|t|+2))^2*G x := by
    have hh := pow_le_pow_left₀ (abs_nonneg _)
      (scalarCompensatedWeight_fractional_difference k t
        (t-(‖x+v+r‖^2-(d:ℝ)/2)) (t-(‖x+r‖^2-(d:ℝ)/2))) 2
    simpa only [sub_sub_cancel,mul_pow,sq_abs] using hh
  have hFm : Measurable F :=
    (((scalarCompensatedWeight_continuous k t).comp (by fun_prop)).sub
      ((scalarCompensatedWeight_continuous k t).comp (by fun_prop))).measurable.pow_const 2
  have hFi : Integrable F (angularFrequencyMeasure d) :=
    (hG.1.const_mul ((32*(|t|+2))^2)).mono' hFm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hFG x)
  refine ⟨hFi,(integral_mono hFi (hG.1.const_mul _) hFG).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hG.2 (sq_nonneg _)).trans_eq (by
    dsimp [scalarCompensatedCommutatorConstant]
    ring)

lemma scalarCompensated_memLp_top {d : ℕ} (k : Bool) (E t : ℝ) (r : Ambient d) :
    MemLp (fun x : Ambient d => (scalarCompensatedWeight k t (‖x+r‖^2-E):ℂ))
      ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.comp ((scalarCompensatedWeight_continuous k t).comp
      (by fun_prop))).aestronglyMeasurable (|t|+2)
  exact Eventually.of_forall fun x => by
    change ‖(scalarCompensatedWeight k t (‖x+r‖^2-E):ℂ)‖≤|t|+2
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact scalarCompensatedWeight_bound k t _

def scalarCompensatedTop {d : ℕ} (k : Bool) (E t : ℝ) (r : Ambient d) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) := (scalarCompensated_memLp_top k E t r).toLp _

lemma scalarCompensatedTop_coeFn {d : ℕ} (k : Bool) (E t : ℝ) (r : Ambient d) :
    (scalarCompensatedTop k E t r : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun x => (scalarCompensatedWeight k t (‖x+r‖^2-E):ℂ) := MemLp.coeFn_toLp _

set_option maxHeartbeats 1000000 in
theorem scalarCompensated_commutator_uniform {d : ℕ} (hd : 4≤d)
    (k : Bool) (t : ℝ) (r : Ambient d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs
      (scalarCompensatedTop k ((d:ℝ)/2) t r)) b≤
      ENNReal.ofReal (scalarCompensatedCommutatorConstant t*
        (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2))) := by
  let p : ℝ := (d:ℝ)/2
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C := scalarCompensatedCommutatorConstant t*radialWeylDensity d
  let L := fun v : Ambient d => 1-Real.exp (-‖v‖^2/4)
  have hdim : 0<d := by omega
  have hL0 (v : Ambient d) : 0≤L v := by
    have hh := Real.exp_le_one_iff.mpr (show -‖v‖^2/4≤0 by
      nlinarith only [sq_nonneg ‖v‖])
    dsimp [L]
    linarith only [hh]
  have hC : 0≤C := mul_nonneg (scalarCompensatedCommutatorConstant_nonneg t)
    (radialWeylDensity_pos hdim).le
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    exact Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hL0 v)]
      dsimp [L]
      linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C*heatDeficit Ω p)=
      ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hdim hs hp hf]
    change ENNReal.ofReal (C*∫ v,L v ∂fourierIntensityMeasure Ω)=_
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Eventually.of_forall fun v => mul_nonneg hC (hL0 v))
  have ht (v : Ambient d) :
      (∫⁻ x,ENNReal.ofReal (‖scalarCompensatedTop k p t r (x+v)-
        scalarCompensatedTop k p t r x‖^2) ∂angularFrequencyMeasure d)≤
      ENNReal.ofReal (C*L v) := by
    have hi := scalarCompensated_translation_uniform hd k t r v
    have hshift := (measurePreserving_add_right (angularFrequencyMeasure d) v).quasiMeasurePreserving.ae
      (scalarCompensatedTop_coeFn k p t r)
    have heq : (∫⁻ x,ENNReal.ofReal (‖scalarCompensatedTop k p t r (x+v)-
        scalarCompensatedTop k p t r x‖^2) ∂angularFrequencyMeasure d)=
        ENNReal.ofReal (∫ x,(scalarCompensatedWeight k t (‖x+v+r‖^2-p)-
          scalarCompensatedWeight k t (‖x+r‖^2-p))^2 ∂angularFrequencyMeasure d) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi.1 (Eventually.of_forall fun x => sq_nonneg _)]
      apply lintegral_congr_ae
      filter_upwards [hshift,scalarCompensatedTop_coeFn k p t r] with x hx hx0
      rw [hx,hx0,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal hi.2
  have hm := mul_le_mul_right (lintegral_mono (μ := fourierIntensityMeasure Ω) ht) (volume Ω)
  rw [← hInt,← fourierMultiplierCommutator_energy_probability hs hp hf
    (scalarCompensatedTop k p t r) b] at hm
  have hV : ENNReal.ofReal (realVolume Ω)=volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  rw [← hV,← ENNReal.ofReal_mul (show 0≤realVolume Ω from ENNReal.toReal_nonneg)] at hm
  convert hm using 1; congr 1; dsimp [C,p,weylTerm,radialWeylDensity]; ring

end HighDimPolya

end
end

/-! ## Uniform translation estimates for the s b and s g weights -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped ENNReal

lemma profile_square_shift_difference (x y t : ℝ) :
    |profile (x+t)^2-profile (y+t)^2|≤
      Real.exp (8*|t|)*|profile x^2-profile y^2| := by
  apply derivative_comparison_difference
    (f := fun x => profile (x+t)^2) (q := fun x => profile x^2)
    (f' := fun x => 2*profile (x+t)*profileSlope (x+t))
    (q' := fun x => 2*profile x*profileSlope x)
  · intro z
    convert (hasDerivAt_profileSquare (z+t)).comp z ((hasDerivAt_id z).add_const t)
      using 1 <;> first | rfl | simp
  · exact hasDerivAt_profileSquare
  · exact (Real.exp_pos _).le
  · intro a b hab
    exact pow_le_pow_left₀ (profile_pos a).le (strictMono_profile.monotone hab) 2
  · intro z
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (profile_pos _).le)
      (profileSlope_pos _).le)]
    have hg : profile (z+t)≤Real.exp (4*|t|)*profile z :=
      (strictMono_profile.monotone (show z+t≤z+|t| by
        linarith only [le_abs_self t])).trans (profile_shift_le z (abs_nonneg t))
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul hg (profileSlope_shift_le z t) (profileSlope_pos _).le
        (mul_nonneg (Real.exp_pos _).le (profile_pos _).le)) (by norm_num : (0:ℝ)≤2)
    have he : Real.exp (4*|t|)*Real.exp (4*|t|)=Real.exp (8*|t|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc _ = 2*(profile (z+t)*profileSlope (z+t)) := by ring
      _ ≤ 2*(Real.exp (4*|t|)*profile z*(Real.exp (4*|t|)*profileSlope z)) := hh
      _ = _ := by
        calc _ = (Real.exp (4*|t|)*Real.exp (4*|t|))*(2*profile z*profileSlope z) := by ring
          _ = _ := by rw [he]

def scalarSquareShiftConstant (t : ℝ) : ℝ :=
  5*Real.exp (8*|t|)^2*radialSquareTranslationConstant

def scalarReflectedShiftConstant (t : ℝ) : ℝ :=
  16*(5*Real.exp (5*|t|)^2*fractionalCommutatorConstant)

lemma scalarSquareShiftConstant_nonneg (t : ℝ) : 0≤ scalarSquareShiftConstant t :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) radialSquareTranslationConstant_nonneg

lemma scalarReflectedShiftConstant_nonneg (t : ℝ) : 0≤ scalarReflectedShiftConstant t := by
  exact mul_nonneg (by norm_num) (mul_nonneg
    (mul_nonneg (by norm_num) (sq_nonneg _)) fractionalCommutatorConstant_nonneg)

set_option maxHeartbeats 800000 in
theorem shiftedSquare_translation_uniform {d : ℕ} (hd : 4≤d) (t : ℝ) (r v : Ambient d) :
    Integrable (fun x => (profile (t-(‖x+v+r‖^2-(d:ℝ)/2))^2-
      profile (t-(‖x+r‖^2-(d:ℝ)/2))^2)^2) (angularFrequencyMeasure d) ∧
    (∫ x,(profile (t-(‖x+v+r‖^2-(d:ℝ)/2))^2-
      profile (t-(‖x+r‖^2-(d:ℝ)/2))^2)^2 ∂angularFrequencyMeasure d)≤
      scalarSquareShiftConstant t*radialWeylDensity d*(1-Real.exp (-‖v‖^2/4)) := by
  let F := fun x : Ambient d => (profile (t-(‖x+v+r‖^2-(d:ℝ)/2))^2-
    profile (t-(‖x+r‖^2-(d:ℝ)/2))^2)^2
  let G := fun x : Ambient d => (radialSymbol d (x+r+v)^2-radialSymbol d (x+r)^2)^2
  have hGi : Integrable G (angularFrequencyMeasure d) :=
    (integrable_radialSquare_difference d v).comp_add_right r
  have hFG (x : Ambient d) : F x≤Real.exp (8*|t|)^2*G x := by
    have hh := pow_le_pow_left₀ (abs_nonneg _)
      (profile_square_shift_difference ((d:ℝ)/2-‖x+v+r‖^2)
        ((d:ℝ)/2-‖x+r‖^2) t) 2
    rw [mul_pow,sq_abs,sq_abs] at hh
    convert hh using 1 <;> dsimp [F,G,radialSymbol]
    · congr 3 <;> ring_nf
    · rw [show x+r+v=x+v+r by abel]
  have hFm : Measurable F := (((continuous_profile.comp (by fun_prop)).pow 2).sub
    ((continuous_profile.comp (by fun_prop)).pow 2)).measurable.pow_const 2
  have hFi : Integrable F (angularFrequencyMeasure d) :=
    (hGi.const_mul (Real.exp (8*|t|)^2)).mono' hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hFG x)
  refine ⟨hFi,(integral_mono hFi (hGi.const_mul _) hFG).trans ?_⟩
  rw [integral_const_mul,integral_add_right_eq_self
    (fun x => (radialSymbol d (x+v)^2-radialSymbol d x^2)^2) r]
  exact (mul_le_mul_of_nonneg_left (radialSquare_translation_upper_uniform hd v)
    (sq_nonneg _)).trans_eq (by dsimp [scalarSquareShiftConstant]; ring)

lemma continuous_profileReflectedProduct : Continuous profileReflectedProduct :=
  continuous_profile.mul (continuous_profile.comp continuous_neg)

set_option maxHeartbeats 800000 in
theorem shiftedReflected_translation_uniform {d : ℕ} (hd : 4≤d) (t : ℝ) (r v : Ambient d) :
    Integrable (fun x => (profileReflectedProduct (t-(‖x+v+r‖^2-(d:ℝ)/2))-
      profileReflectedProduct (t-(‖x+r‖^2-(d:ℝ)/2)))^2) (angularFrequencyMeasure d) ∧
    (∫ x,(profileReflectedProduct (t-(‖x+v+r‖^2-(d:ℝ)/2))-
      profileReflectedProduct (t-(‖x+r‖^2-(d:ℝ)/2)))^2 ∂angularFrequencyMeasure d)≤
      scalarReflectedShiftConstant t*radialWeylDensity d*(1-Real.exp (-‖v‖^2/4)) := by
  let F := fun x : Ambient d => (profileReflectedProduct (t-(‖x+v+r‖^2-(d:ℝ)/2))-
    profileReflectedProduct (t-(‖x+r‖^2-(d:ℝ)/2)))^2
  let G := fun x : Ambient d => (fractionalProfile (3/4) (t-(‖x+v+r‖^2-(d:ℝ)/2))-
    fractionalProfile (3/4) (t-(‖x+r‖^2-(d:ℝ)/2)))^2
  have hG := shiftedFractional_translation_integral_uniform hd t r v
  have hFG (x : Ambient d) : F x≤16*G x := by
    have hh := pow_le_pow_left₀ (abs_nonneg _)
      (profileReflectedProduct_fractional_difference
        (t-(‖x+v+r‖^2-(d:ℝ)/2)) (t-(‖x+r‖^2-(d:ℝ)/2))) 2
    simpa only [mul_pow,sq_abs,show (4:ℝ)^2=16 by norm_num] using hh
  have hFm : Measurable F := ((continuous_profileReflectedProduct.comp (by fun_prop)).sub
    (continuous_profileReflectedProduct.comp (by fun_prop))).measurable.pow_const 2
  have hFi : Integrable F (angularFrequencyMeasure d) :=
    (hG.1.const_mul 16).mono' hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hFG x)
  refine ⟨hFi,(integral_mono hFi (hG.1.const_mul _) hFG).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hG.2 (by norm_num : (0:ℝ)≤16)).trans_eq
    (by dsimp [scalarReflectedShiftConstant]; ring)

def scalarRadialWeight (profileWeight : Bool) (t s : ℝ) : ℝ :=
  if profileWeight then s*profile (t-s) else s*profileSlope (t-s)

lemma continuous_scalarRadialWeight (k : Bool) (t : ℝ) :
    Continuous (scalarRadialWeight k t) := by
  cases k
  · exact continuous_id.mul (continuous_profileSlope.comp (continuous_const.sub continuous_id))
  · exact continuous_id.mul (continuous_profile.comp (continuous_const.sub continuous_id))

def scalarRadialWeightConstant (profileWeight : Bool) (t : ℝ) : ℝ :=
  if profileWeight then
    4*t^2*scalarProfileCommutatorConstant t+4*scalarSquareShiftConstant t+
      2*scalarReflectedShiftConstant t
  else 2*(scalarCompensatedCommutatorConstant t+scalarProfileCommutatorConstant t)

lemma scalarRadialWeightConstant_nonneg (k : Bool) (t : ℝ) :
    0≤ scalarRadialWeightConstant k t := by
  cases k <;> dsimp [scalarRadialWeightConstant]
  · exact mul_nonneg (by norm_num) (add_nonneg
      (scalarCompensatedCommutatorConstant_nonneg t) (scalarProfileCommutatorConstant_nonneg t))
  · exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (scalarProfileCommutatorConstant_nonneg t))
        (mul_nonneg (by norm_num) (scalarSquareShiftConstant_nonneg t)))
      (mul_nonneg (by norm_num) (scalarReflectedShiftConstant_nonneg t))

set_option maxHeartbeats 1200000 in
theorem scalarRadialWeight_translation_uniform {d : ℕ} (hd : 4≤d)
    (k : Bool) (t : ℝ) (r v : Ambient d) :
    Integrable (fun x => (scalarRadialWeight k t (‖x+v+r‖^2-(d:ℝ)/2)-
      scalarRadialWeight k t (‖x+r‖^2-(d:ℝ)/2))^2) (angularFrequencyMeasure d) ∧
    (∫ x,(scalarRadialWeight k t (‖x+v+r‖^2-(d:ℝ)/2)-
      scalarRadialWeight k t (‖x+r‖^2-(d:ℝ)/2))^2 ∂angularFrequencyMeasure d)≤
      scalarRadialWeightConstant k t*radialWeylDensity d*(1-Real.exp (-‖v‖^2/4)) := by
  let μ := angularFrequencyMeasure d
  let s := fun x : Ambient d => ‖x+r‖^2-(d:ℝ)/2
  let g := fun x => profile (t-s x)
  let F := fun x => (scalarRadialWeight k t (s (x+v))-scalarRadialWeight k t (s x))^2
  let G := fun x => (g (x+v)-g x)^2
  let L := radialWeylDensity d*(1-Real.exp (-‖v‖^2/4))
  have hG : Integrable G μ ∧ (∫ x,G x ∂μ)≤ scalarProfileCommutatorConstant t*L := by
    simpa only [scalarProfileCommutatorConstant,mul_assoc] using
      shiftedProfile_translation_integral_uniform hd t r v
  cases k
  · let H := fun x => (scalarCompensatedWeight false t (s (x+v))-
      scalarCompensatedWeight false t (s x))^2
    have hH : Integrable H μ ∧ (∫ x,H x ∂μ)≤ scalarCompensatedCommutatorConstant t*L := by
      simpa only [mul_assoc] using scalarCompensated_translation_uniform hd false t r v
    have hFG (x : Ambient d) : F x≤2*H x+2*G x := by
      dsimp [F,H,G,scalarRadialWeight,scalarCompensatedWeight,scalarCompensatedLinear,g]
      nlinarith only [sq_nonneg
        (s (x+v)*profileSlope (t-s (x+v))+profile (t-s (x+v))-
          (s x*profileSlope (t-s x)+profile (t-s x))+profile (t-s (x+v))-profile (t-s x))]
    have hFm : Measurable F := ((continuous_scalarRadialWeight false t).comp
      (by dsimp [s]; fun_prop) |>.sub ((continuous_scalarRadialWeight false t).comp
        (by dsimp [s]; fun_prop))).measurable.pow_const 2
    have hi : Integrable F μ := ((hH.1.const_mul 2).add (hG.1.const_mul 2)).mono'
      hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hFG x)
    refine ⟨hi,(integral_mono hi ((hH.1.const_mul 2).add (hG.1.const_mul 2)) hFG).trans ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add (hH.1.const_mul 2) (hG.1.const_mul 2),integral_const_mul,integral_const_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0:ℝ)≤2))
      (mul_le_mul_of_nonneg_left hG.2 (by norm_num : (0:ℝ)≤2))).trans_eq
        (by dsimp [scalarRadialWeightConstant,L]; ring)
  · let H := fun x => (g (x+v)^2-g x^2)^2
    let Q := fun x => (profileReflectedProduct (t-s (x+v))-profileReflectedProduct (t-s x))^2
    have hH : Integrable H μ ∧ (∫ x,H x ∂μ)≤ scalarSquareShiftConstant t*L := by
      simpa only [mul_assoc] using shiftedSquare_translation_uniform hd t r v
    have hQ : Integrable Q μ ∧ (∫ x,Q x ∂μ)≤ scalarReflectedShiftConstant t*L := by
      simpa only [mul_assoc] using shiftedReflected_translation_uniform hd t r v
    have hFG (x : Ambient d) : F x≤4*t^2*G x+4*H x+2*Q x := by
      dsimp only [F,scalarRadialWeight,ite_true]
      rw [scalar_sg_reflected_identity t (s (x+v)),scalar_sg_reflected_identity t (s x)]
      dsimp [G,H,Q,g]
      nlinarith only [sq_nonneg (t*(profile (t-s (x+v))-profile (t-s x))+
        (profile (t-s (x+v))^2-profile (t-s x)^2)),
        sq_nonneg ((t*(profile (t-s (x+v))-profile (t-s x))-
          (profile (t-s (x+v))^2-profile (t-s x)^2))-
          (profileReflectedProduct (t-s (x+v))-profileReflectedProduct (t-s x)))]
    have hFm : Measurable F := ((continuous_scalarRadialWeight true t).comp
      (by dsimp [s]; fun_prop) |>.sub ((continuous_scalarRadialWeight true t).comp
        (by dsimp [s]; fun_prop))).measurable.pow_const 2
    have hdom := ((hG.1.const_mul (4*t^2)).add (hH.1.const_mul 4)).add (hQ.1.const_mul 2)
    have hi : Integrable F μ := hdom.mono' hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hFG x)
    refine ⟨hi,(integral_mono hi hdom hFG).trans ?_⟩
    simp only [Pi.add_apply]
    have hGH : Integrable (fun x => 4*t^2*G x+4*H x) μ :=
      (hG.1.const_mul (4*t^2)).add (hH.1.const_mul 4)
    rw [integral_add hGH (hQ.1.const_mul 2),
      integral_add (hG.1.const_mul (4*t^2)) (hH.1.const_mul 4),
      integral_const_mul,integral_const_mul,integral_const_mul]
    exact (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hG.2 (mul_nonneg (by norm_num) (sq_nonneg t)))
      (mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0:ℝ)≤4)))
      (mul_le_mul_of_nonneg_left hQ.2 (by norm_num : (0:ℝ)≤2))).trans_eq
        (by dsimp [scalarRadialWeightConstant,L]; ring)

end HighDimPolya

end
end
