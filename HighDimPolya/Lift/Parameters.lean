/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Gaussian
import Mathlib.Tactic

/-! # Differentiation of the lifted symbol -/

/-! ## Regularity of the parameter t_B

The manuscript obtains t_B from f/f'. Its derivative is positive and
bounded below on [t,infinity). This module proves that fact, a uniform
Lipschitz bound for the already uniquely constructed t_B, and its actual
derivative for B>1. No inverse or derivative estimate is a premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set Filter
open scoped Topology

def profileReciprocalRatio (x : ℝ) : ℝ := profile x / profileSlope x

def profileReciprocalSlope (x : ℝ) : ℝ :=
  1 - Real.log (1 + Real.exp (4*x)) / Real.exp (4*x)

lemma profileReciprocalRatio_pos (x : ℝ) : 0 < profileReciprocalRatio x :=
  div_pos (profile_pos x) (profileSlope_pos x)

lemma profileReciprocalSlope_pos (x : ℝ) : 0 < profileReciprocalSlope x := by
  have h := (div_lt_one (Real.exp_pos (4*x))).mpr (profile_log_lt_exp x)
  unfold profileReciprocalSlope
  linarith

lemma profileReciprocalSlope_lt_one (x : ℝ) : profileReciprocalSlope x < 1 := by
  have h : 0 < Real.log (1+Real.exp (4*x)) :=
    Real.log_pos (by linarith [Real.exp_pos (4*x)])
  unfold profileReciprocalSlope
  linarith [div_pos h (Real.exp_pos (4*x))]

lemma hasDerivAt_profileReciprocalRatio (x : ℝ) :
    HasDerivAt profileReciprocalRatio (profileReciprocalSlope x) x := by
  convert (hasDerivAt_profile x).div (hasDerivAt_profileSlope x)
    (profileSlope_pos x).ne' using 1
  · rfl
  · unfold profileReciprocalSlope profile profileSlope
    have he := (Real.exp_pos (4*x)).ne'
    have ha : 1+Real.exp (4*x) ≠ 0 := by positivity
    field_simp

lemma hasDerivAt_profileReciprocalSlope (x : ℝ) :
    HasDerivAt profileReciprocalSlope
      (4*(Real.log (1+Real.exp (4*x))-profileSlope x)/Real.exp (4*x)) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (4*y)) (Real.exp (4*x)*4) x :=
    (Real.hasDerivAt_exp _).comp x
      (by simpa using (hasDerivAt_id x).const_mul 4)
  have hl := (he.const_add 1).log (show 1+Real.exp (4*x) ≠ 0 by positivity)
  convert (hl.div he (Real.exp_pos _).ne').const_sub 1 using 1
  · rfl
  · unfold profileSlope
    have he0 := (Real.exp_pos (4*x)).ne'
    have ha : 1+Real.exp (4*x) ≠ 0 := by positivity
    field_simp
    ring

lemma profileSlope_le_log (x : ℝ) :
    profileSlope x ≤ Real.log (1+Real.exp (4*x)) := by
  have h := Real.one_sub_inv_le_log_of_pos
    (show 0 < 1+Real.exp (4*x) by positivity)
  have he : profileSlope x = 1-(1+Real.exp (4*x))⁻¹ := by
    unfold profileSlope
    field_simp
    ring
  rwa [← he] at h

lemma monotone_profileReciprocalSlope : Monotone profileReciprocalSlope := by
  apply monotone_of_deriv_nonneg
  · intro x
    exact (hasDerivAt_profileReciprocalSlope x).differentiableAt
  · intro x
    rw [(hasDerivAt_profileReciprocalSlope x).deriv]
    exact div_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (profileSlope_le_log x))) (Real.exp_pos _).le

lemma profileReciprocalRatio_sub_lower {t x y : ℝ}
    (hx : t ≤ x) (hy : t ≤ y) (hxy : x ≤ y) :
    profileReciprocalSlope t*(y-x) ≤ profileReciprocalRatio y-profileReciprocalRatio x := by
  have hd : Differentiable ℝ profileReciprocalRatio :=
    fun z => (hasDerivAt_profileReciprocalRatio z).differentiableAt
  apply (convex_Ici t).mul_sub_le_image_sub_of_le_deriv
    hd.continuous.continuousOn hd.differentiableOn
    (fun z hz => by
      rw [(hasDerivAt_profileReciprocalRatio z).deriv]
      exact monotone_profileReciprocalSlope
        (interior_subset hz)) x hx y hy hxy

lemma liftedParameter_reciprocal_spec (t : ℝ) (B : {b : ℝ // 1 ≤ b}) :
    profileReciprocalRatio (liftedParameter t B) = B.val*profileReciprocalRatio t := by
  have h := liftedParameter_slope t B
  unfold profileReciprocalRatio
  have ht := (profileSlope_pos t).ne'
  have hu := (profileSlope_pos (liftedParameter t B)).ne'
  apply (div_eq_iff hu).mpr
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (eq_div_iff ht).mpr
  nlinarith only [h]

def liftedParameterLipschitzConstant (t : ℝ) : ℝ :=
  profileReciprocalRatio t / profileReciprocalSlope t

lemma liftedParameterLipschitzConstant_pos (t : ℝ) :
    0 < liftedParameterLipschitzConstant t :=
  div_pos (profileReciprocalRatio_pos t) (profileReciprocalSlope_pos t)

lemma liftedParameter_sub_le (t : ℝ) (B C : {b : ℝ // 1 ≤ b}) (hBC : B ≤ C) :
    liftedParameter t C-liftedParameter t B ≤
      liftedParameterLipschitzConstant t*(C.val-B.val) := by
  have h := profileReciprocalRatio_sub_lower (liftedParameter_ge t B)
    (liftedParameter_ge t C) (monotone_liftedParameter t hBC)
  rw [liftedParameter_reciprocal_spec, liftedParameter_reciprocal_spec] at h
  unfold liftedParameterLipschitzConstant
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (profileReciprocalSlope_pos t)).mpr
  nlinarith only [h]

lemma liftedParameter_norm_sub_le (t : ℝ) (B C : {b : ℝ // 1 ≤ b}) :
    ‖liftedParameter t B-liftedParameter t C‖ ≤
      liftedParameterLipschitzConstant t*‖B.val-C.val‖ := by
  wlog hBC : B ≤ C generalizing B C
  · simpa only [norm_sub_rev] using this C B (le_of_not_ge hBC)
  rw [Real.norm_of_nonpos (sub_nonpos.mpr (monotone_liftedParameter t hBC)),
    Real.norm_of_nonpos (sub_nonpos.mpr hBC)]
  simpa only [neg_sub] using liftedParameter_sub_le t B C hBC

lemma extendedLiftedParameter_norm_sub_le (t B C : ℝ) :
    ‖extendedLiftedParameter t B-extendedLiftedParameter t C‖ ≤
      liftedParameterLipschitzConstant t*‖B-C‖ := by
  have h := liftedParameter_norm_sub_le t ⟨max 1 B,le_max_left _ _⟩
    ⟨max 1 C,le_max_left _ _⟩
  apply h.trans
  exact mul_le_mul_of_nonneg_left (by
    simpa only [id_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.id.const_max (1:ℝ)).norm_sub_le B C)
    (liftedParameterLipschitzConstant_pos t).le

lemma lipschitzWith_extendedLiftedParameter (t : ℝ) :
    LipschitzWith ⟨liftedParameterLipschitzConstant t,
      (liftedParameterLipschitzConstant_pos t).le⟩ (extendedLiftedParameter t) :=
  LipschitzWith.of_dist_le_mul fun B C => by
    change dist (extendedLiftedParameter t B) (extendedLiftedParameter t C) ≤
      liftedParameterLipschitzConstant t*dist B C
    simpa only [dist_eq_norm] using extendedLiftedParameter_norm_sub_le t B C

lemma continuous_extendedLiftedParameter (t : ℝ) :
    Continuous (extendedLiftedParameter t) :=
  (lipschitzWith_extendedLiftedParameter t).continuous

lemma hasDerivAt_extendedLiftedParameter (t : ℝ) {B : ℝ} (hB : 1 < B) :
    HasDerivAt (extendedLiftedParameter t)
      (profileReciprocalRatio t/profileReciprocalSlope (extendedLiftedParameter t B)) B := by
  have hl : HasDerivAt (fun C : ℝ => C*profileReciprocalRatio t)
      (profileReciprocalRatio t) B := by
    simpa only [id_eq,one_mul] using (hasDerivAt_id B).mul_const (profileReciprocalRatio t)
  apply HasDerivAt.of_comp_left (continuous_extendedLiftedParameter t).continuousAt
    (hasDerivAt_profileReciprocalRatio _) hl
    (profileReciprocalSlope_pos _).ne'
  filter_upwards [eventually_gt_nhds hB] with C hC
  change profileReciprocalRatio (extendedLiftedParameter t C) = C*profileReciprocalRatio t
  rw [extendedLiftedParameter_eq t ⟨C,hC.le⟩, liftedParameter_reciprocal_spec]

lemma liftedParameter_derivative_bound (t : ℝ) {B : ℝ} (hB : 1 < B) :
    0 < profileReciprocalRatio t/profileReciprocalSlope (extendedLiftedParameter t B) ∧
    profileReciprocalRatio t/profileReciprocalSlope (extendedLiftedParameter t B) ≤
      liftedParameterLipschitzConstant t := by
  refine ⟨div_pos (profileReciprocalRatio_pos t) (profileReciprocalSlope_pos _), ?_⟩
  unfold liftedParameterLipschitzConstant
  apply div_le_div_of_nonneg_left (profileReciprocalRatio_pos t).le
    (profileReciprocalSlope_pos t)
  exact monotone_profileReciprocalSlope (by
    rw [extendedLiftedParameter_eq t ⟨B,hB.le⟩]
    exact liftedParameter_ge t _)

end HighDimPolya

end
end

/-! ## The B derivative and scalar replacement difference

These statements use exactly the manuscript's small and large branches.
The large branch is extended constantly through max(1,B) only to express
its continuity. On B>=1 this extension is the uniquely defined branch.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set Filter
open scoped Topology

def largeProfileArgument (t u s : ℝ) : ℝ :=
  profile t*profile (u-s)/profile u

def largeProfileArgumentDerivative (t u s : ℝ) : ℝ :=
  profile t*profileSlope (u-s)/profile u -
    largeProfileArgument t u s*profileSlope u/profile u

lemma largeProfileArgument_pos (t u s : ℝ) : 0 < largeProfileArgument t u s := by
  unfold largeProfileArgument
  exact div_pos (mul_pos (profile_pos t) (profile_pos _)) (profile_pos u)

lemma hasDerivAt_largeProfileArgument (t u s : ℝ) :
    HasDerivAt (fun v => largeProfileArgument t v s)
      (largeProfileArgumentDerivative t u s) u := by
  have h := ((hasDerivAt_profile (u-s)).comp u
    ((hasDerivAt_id u).sub_const s)).const_mul (profile t)
  convert h.div (hasDerivAt_profile u) (profile_pos u).ne' using 1
  · rfl
  · unfold largeProfileArgumentDerivative largeProfileArgument
    dsimp only [Function.comp_apply,id_eq]
    have hp := (profile_pos u).ne'
    field_simp

lemma largeProfileArgumentDerivative_norm (t u s : ℝ) :
    ‖largeProfileArgumentDerivative t u s‖ ≤ 4*largeProfileArgument t u s := by
  let X := profile t*profileSlope (u-s)/profile u
  let Y := largeProfileArgument t u s*profileSlope u/profile u
  have hX0 : 0 ≤ X := by
    dsimp [X]
    exact div_nonneg (mul_nonneg (profile_pos t).le (profileSlope_pos _).le) (profile_pos u).le
  have hY0 : 0 ≤ Y := by
    dsimp [Y]
    exact div_nonneg (mul_nonneg (largeProfileArgument_pos t u s).le
      (profileSlope_pos u).le) (profile_pos u).le
  have hX : X ≤ 4*largeProfileArgument t u s := by
    dsimp [X,largeProfileArgument]
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (profileSlope_le_four_profile (u-s)) (profile_pos t).le)
      (profile_pos u).le
    convert h using 1; ring
  have hY : Y ≤ 4*largeProfileArgument t u s := by
    dsimp [Y]
    apply (div_le_iff₀ (profile_pos u)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (profileSlope_le_four_profile u)
      (largeProfileArgument_pos t u s).le]
  rw [largeProfileArgumentDerivative,Real.norm_eq_abs]
  change |X-Y| ≤ _
  exact abs_le.mpr ⟨by linarith only [hY,hX0],by linarith only [hX,hY0]⟩

def extendedLargeLiftedProfile (t s B : ℝ) : ℝ :=
  largeProfileArgument t (extendedLiftedParameter t B) s

lemma extendedLargeLiftedProfile_eq (t s : ℝ) (B : {b : ℝ // 1 ≤ b}) :
    extendedLargeLiftedProfile t s B.val = largeLiftedProfile t B s := by
  unfold extendedLargeLiftedProfile largeProfileArgument largeLiftedProfile
  rw [extendedLiftedParameter_eq]

lemma continuous_extendedLargeLiftedProfile (t s : ℝ) :
    Continuous (extendedLargeLiftedProfile t s) := by
  unfold extendedLargeLiftedProfile largeProfileArgument
  exact (continuous_const.mul (continuous_profile.comp
    ((continuous_extendedLiftedParameter t).sub continuous_const))).div
    (continuous_profile.comp (continuous_extendedLiftedParameter t))
    (fun B => (profile_pos _).ne')

lemma hasDerivAt_extendedLargeLiftedProfile (t s : ℝ) {B : ℝ} (hB : 1 < B) :
    HasDerivAt (extendedLargeLiftedProfile t s)
      (largeProfileArgumentDerivative t (extendedLiftedParameter t B) s *
        (profileReciprocalRatio t/profileReciprocalSlope (extendedLiftedParameter t B))) B :=
  (hasDerivAt_largeProfileArgument t _ s).comp B
    (hasDerivAt_extendedLiftedParameter t hB)

lemma extendedLargeLiftedProfile_derivative_norm (t s : ℝ) {B : ℝ} (hB : 1 < B) :
    ‖largeProfileArgumentDerivative t (extendedLiftedParameter t B) s *
      (profileReciprocalRatio t/profileReciprocalSlope (extendedLiftedParameter t B))‖ ≤
      4*liftedParameterLipschitzConstant t*extendedLargeLiftedProfile t s B := by
  have hu := liftedParameter_derivative_bound t hB
  rw [norm_mul,Real.norm_of_nonneg hu.1.le]
  have h := mul_le_mul
    (largeProfileArgumentDerivative_norm t (extendedLiftedParameter t B) s) hu.2 hu.1.le
    (mul_nonneg (by norm_num)
      (largeProfileArgument_pos t (extendedLiftedParameter t B) s).le)
  convert h using 1; unfold extendedLargeLiftedProfile; ring

lemma continuous_liftedProfile_parameter (t s : ℝ) :
    Continuous (fun B : {b : ℝ // 0 < b} => liftedProfile t B s) := by
  have he : (fun B : {b : ℝ // 0 < b} => liftedProfile t B s) =
      fun B => if B.val ≤ 1 then profile (t-s/B.val)
        else extendedLargeLiftedProfile t s B.val := by
    funext B
    rw [liftedProfile_eq_piecewise]
    rfl
  rw [he]
  apply Continuous.if_le
    (continuous_profile.comp (continuous_const.sub
      (continuous_const.div continuous_subtypeVal (fun B => B.property.ne'))))
    ((continuous_extendedLargeLiftedProfile t s).comp continuous_subtypeVal)
    continuous_subtypeVal continuous_const
  intro B hB
  change profile (t-s/B.val) = extendedLargeLiftedProfile t s B.val
  rw [hB,extendedLargeLiftedProfile_eq t s ⟨1,le_refl 1⟩,largeLiftedProfile_one]
  rfl

lemma hasDerivAt_smallLiftedProfile_parameter (t s B : ℝ) (hB : B ≠ 0) :
    HasDerivAt (fun C => smallLiftedProfile t C s)
      (profileSlope (t-s/B)*s/B^2) B := by
  have h := (hasDerivAt_const B s).div (hasDerivAt_id B) hB
  convert (hasDerivAt_profile (t-s/B)).comp B (h.const_sub t) using 1
  · rfl
  · dsimp only [id_eq]
    field_simp
    ring

lemma smallLiftedProfile_parameter_derivative_norm (t s : ℝ)
    {B : ℝ} (hB : (1:ℝ)/2 ≤ B) :
    ‖profileSlope (t-s/B)*s/B^2‖ ≤ 16 * |s| * smallLiftedProfile t B s := by
  have hB0 : 0 < B := by linarith
  rw [norm_div,norm_mul,Real.norm_of_nonneg (profileSlope_pos _).le,
    Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg B)]
  apply (div_le_iff₀ (sq_pos_of_pos hB0)).mpr
  have h1 := mul_le_mul_of_nonneg_right (profileSlope_le_four_profile (t-s/B)) (abs_nonneg s)
  have hsq : 1/4 ≤ B^2 := by nlinarith only [hB]
  have h2 := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ 16 * |s| * smallLiftedProfile t B s by
      exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg s)) (profile_pos _).le)
  unfold smallLiftedProfile at *
  nlinarith only [h1,h2]

def liftedParameterEnvelopeConstant (t : ℝ) : ℝ :=
  (16+4*liftedParameterLipschitzConstant t)*liftedEnvelopeConstant t

lemma liftedParameterEnvelopeConstant_pos (t : ℝ) :
    0 < liftedParameterEnvelopeConstant t := by
  unfold liftedParameterEnvelopeConstant
  have hC := liftedParameterLipschitzConstant_pos t
  have hE := liftedEnvelopeConstant_pos t
  positivity

def liftedParameterEnvelope (t B s : ℝ) : ℝ :=
  liftedParameterEnvelopeConstant t*Real.exp (4*max 1 B/profileRatio t)*
    (1+|s|)^2*Real.exp (-4*max s 0)

lemma liftedParameterEnvelope_nonneg (t B s : ℝ) :
    0 ≤ liftedParameterEnvelope t B s := by
  unfold liftedParameterEnvelope
  have hC := liftedParameterEnvelopeConstant_pos t
  positivity

lemma liftedProfile_parameter_envelope (t s : ℝ) {B C : ℝ}
    (hB : (1:ℝ)/2 ≤ B) (hBC : B ≤ max 1 C) :
    (16 * |s| +4*liftedParameterLipschitzConstant t)*
        liftedProfile t ⟨B,by linarith⟩ s ≤ liftedParameterEnvelope t C s := by
  have henv := liftedProfile_radial_envelope t ⟨B,by linarith⟩ hB s
  have he := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hBC (by norm_num : (0:ℝ) ≤ 4)) (profileRatio_pos t).le)
  have hC := liftedParameterLipschitzConstant_pos t
  have hE := liftedEnvelopeConstant_pos t
  have hc : (16 * |s| +4*liftedParameterLipschitzConstant t)*(1+|s|) ≤
      (16+4*liftedParameterLipschitzConstant t)*(1+|s|)^2 := by
    have hh : 16 * |s| +4*liftedParameterLipschitzConstant t ≤
        (16+4*liftedParameterLipschitzConstant t)*(1+|s|) := by
      nlinarith [mul_nonneg hC.le (abs_nonneg s)]
    have h := mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+|s| by positivity)
    convert h using 1; ring
  have h := mul_le_mul_of_nonneg_left henv
    (show 0 ≤ 16 * |s| +4*liftedParameterLipschitzConstant t by positivity)
  apply h.trans
  unfold liftedParameterEnvelope liftedParameterEnvelopeConstant radialShellEnvelope
  have hb := mul_le_mul hc he (Real.exp_pos _).le
    (show 0 ≤ (16+4*liftedParameterLipschitzConstant t)*(1+|s|)^2 by positivity)
  have hm := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ liftedEnvelopeConstant t*Real.exp (-4*max s 0) by positivity)
  convert hm using 1 <;> ring

/-- A mean-value consequence requiring a derivative only in the open
interval. It is consumed below at the branch boundary B=1. -/
lemma scalar_interval_norm_sub {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b,HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Ioo a b,‖f' x‖ ≤ C) :
    ‖f b-f a‖ ≤ C*(b-a) := by
  rcases hab.eq_or_lt with he | hl
  · rw [he,sub_self,norm_zero,sub_self,mul_zero]
  obtain ⟨x,hx,hs⟩ := exists_hasDerivAt_eq_slope f f' hl hc hd
  have h := hbound x hx
  rw [hs,norm_div,Real.norm_of_nonneg (sub_pos.mpr hl).le] at h
  exact (div_le_iff₀ (sub_pos.mpr hl)).mp h

/-- The q_B-q_1 has the extra |B-1| factor in (qenv).
The constant and exponential growth depend only on t and B; they do
not depend on dimension, the domain, or the radial offset s. -/
theorem liftedProfile_parameter_difference (t s : ℝ) (B : {b : ℝ // 0 < b})
    (hB : (1:ℝ)/2 ≤ B.val) :
    ‖liftedProfile t B s-profile (t-s)‖ ≤
      liftedParameterEnvelope t B.val s*|B.val-1| := by
  by_cases hb : B.val ≤ 1
  · have hc : ContinuousOn (fun C => smallLiftedProfile t C s) (Icc B.val 1) := by
      unfold smallLiftedProfile
      apply continuous_profile.continuousOn.comp
        (continuousOn_const.sub (continuousOn_const.div continuousOn_id ?_))
        (fun _ _ => mem_univ _)
      intro C hC
      exact ne_of_gt (lt_of_lt_of_le B.property hC.1)
    have h := scalar_interval_norm_sub (C := liftedParameterEnvelope t B.val s) hb hc
      (fun C hC => hasDerivAt_smallLiftedProfile_parameter t s C
        (ne_of_gt (lt_of_lt_of_le B.property hC.1.le)))
      (fun C hC => (smallLiftedProfile_parameter_derivative_norm t s
        (hB.trans hC.1.le)).trans (by
          have he := liftedProfile_parameter_envelope t s (hB.trans hC.1.le)
            (hC.2.le.trans (le_max_left 1 B.val))
          rw [liftedProfile,dite_eq_left hC.2.le] at he
          have hq := (smallLiftedProfile_pos t C s).le
          nlinarith [mul_nonneg (liftedParameterLipschitzConstant_pos t).le hq]))
    rw [liftedProfile,dite_eq_left hb,norm_sub_rev]
    have he : smallLiftedProfile t 1 s = profile (t-s) := by
      simp only [smallLiftedProfile,div_one]
    rw [he] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hb),neg_sub]
    exact h
  · have hb1 : 1 < B.val := lt_of_not_ge hb
    have h := scalar_interval_norm_sub (C := liftedParameterEnvelope t B.val s) hb1.le
      (continuous_extendedLargeLiftedProfile t s).continuousOn
      (fun C hC => hasDerivAt_extendedLargeLiftedProfile t s hC.1)
      (fun C hC => (extendedLargeLiftedProfile_derivative_norm t s hC.1).trans (by
        have he := liftedProfile_parameter_envelope t s
          (show (1:ℝ)/2 ≤ C by linarith [hC.1])
          (hC.2.le.trans (le_max_right 1 B.val))
        rw [liftedProfile,dite_eq_right (not_le.mpr hC.1)] at he
        rw [extendedLargeLiftedProfile_eq t s ⟨C,hC.1.le⟩]
        have hq := (largeLiftedProfile_pos t ⟨C,hC.1.le⟩ s).le
        nlinarith [mul_nonneg (abs_nonneg s) hq]))
    rw [liftedProfile,dite_eq_right hb,abs_of_nonneg (sub_nonneg.mpr hb1.le)]
    rw [extendedLargeLiftedProfile_eq t s ⟨B.val,hb1.le⟩,
      extendedLargeLiftedProfile_eq t s ⟨1,le_refl 1⟩,largeLiftedProfile_one] at h
    simpa only [smallLiftedProfile,div_one] using h

end HighDimPolya

end
end

/-! ## The mixed derivative in the lifted profile

The extra |B-1| factor is established for the s derivative as well as q
itself. These are the two scalar estimates needed for dot g in the source
commutator argument; no uniform commutator estimate is claimed here.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set Filter
open scoped Topology

def profileCurvature (x : ℝ) : ℝ :=
  4*Real.exp (4*x)/(1+Real.exp (4*x))^2

lemma profileCurvature_pos (x : ℝ) : 0 < profileCurvature x := by
  unfold profileCurvature
  positivity

lemma profileCurvature_le_four_slope (x : ℝ) :
    profileCurvature x ≤ 4*profileSlope x := by
  unfold profileCurvature profileSlope
  have he := (Real.exp_pos (4*x)).le
  have hd : 0 < (1+Real.exp (4*x))^2 := by positivity
  apply (div_le_iff₀ hd).mpr
  have ha : 1+Real.exp (4*x) ≠ 0 := by positivity
  have hid : (4*(Real.exp (4*x)/(1+Real.exp (4*x))))*(1+Real.exp (4*x))^2 =
      4*Real.exp (4*x)*(1+Real.exp (4*x)) := by field_simp
  rw [hid]
  nlinarith only [sq_nonneg (Real.exp (4*x))]

lemma profileCurvature_le_sixteen_profile (x : ℝ) :
    profileCurvature x ≤ 16*profile x :=
  (profileCurvature_le_four_slope x).trans (by
    nlinarith only [profileSlope_le_four_profile x])

def largeProfileSlopeArgument (t u s : ℝ) : ℝ :=
  -profile t*profileSlope (u-s)/profile u

def largeProfileSlopeArgumentDerivative (t u s : ℝ) : ℝ :=
  -profile t*profileCurvature (u-s)/profile u -
    largeProfileSlopeArgument t u s*profileSlope u/profile u

lemma largeProfileSlopeArgument_norm (t u s : ℝ) :
    ‖largeProfileSlopeArgument t u s‖ ≤ 4*largeProfileArgument t u s := by
  unfold largeProfileSlopeArgument
  rw [norm_div,norm_mul,norm_neg,Real.norm_of_nonneg (profile_pos t).le,
    Real.norm_of_nonneg (profileSlope_pos _).le,Real.norm_of_nonneg (profile_pos u).le]
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (profileSlope_le_four_profile (u-s)) (profile_pos t).le)
    (profile_pos u).le
  convert h using 1; unfold largeProfileArgument; ring

lemma hasDerivAt_largeProfileSlopeArgument (t u s : ℝ) :
    HasDerivAt (fun v => largeProfileSlopeArgument t v s)
      (largeProfileSlopeArgumentDerivative t u s) u := by
  have h := ((hasDerivAt_profileSlope (u-s)).comp u
    ((hasDerivAt_id u).sub_const s)).const_mul (-profile t)
  convert h.div (hasDerivAt_profile u) (profile_pos u).ne' using 1
  · rfl
  · unfold largeProfileSlopeArgumentDerivative largeProfileSlopeArgument profileCurvature
    dsimp only [id_eq,Function.comp_apply]
    have hp := (profile_pos u).ne'
    field_simp

lemma largeProfileSlopeArgumentDerivative_norm (t u s : ℝ) :
    ‖largeProfileSlopeArgumentDerivative t u s‖ ≤ 32*largeProfileArgument t u s := by
  have hX : ‖-profile t*profileCurvature (u-s)/profile u‖ ≤
      16*largeProfileArgument t u s := by
    rw [norm_div,norm_mul,norm_neg,Real.norm_of_nonneg (profile_pos t).le,
      Real.norm_of_nonneg (profileCurvature_pos _).le,Real.norm_of_nonneg (profile_pos u).le]
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (profileCurvature_le_sixteen_profile (u-s)) (profile_pos t).le)
      (profile_pos u).le
    convert h using 1; unfold largeProfileArgument; ring
  have hY : ‖largeProfileSlopeArgument t u s*profileSlope u/profile u‖ ≤
      16*largeProfileArgument t u s := by
    rw [norm_div,norm_mul,Real.norm_of_nonneg (profileSlope_pos u).le,
      Real.norm_of_nonneg (profile_pos u).le]
    have h := mul_le_mul (largeProfileSlopeArgument_norm t u s)
      (profileSlope_le_four_profile u) (profileSlope_pos u).le
      (mul_nonneg (by norm_num) (largeProfileArgument_pos t u s).le)
    have hd := div_le_div_of_nonneg_right h (profile_pos u).le
    have hp := (profile_pos u).ne'
    convert hd using 1
    field_simp
    ring
  exact (norm_sub_le _ _).trans (by
    change ‖-profile t*profileCurvature (u-s)/profile u‖+
      ‖largeProfileSlopeArgument t u s*profileSlope u/profile u‖ ≤ _
    linarith only [hX,hY])

def extendedLargeLiftedProfileSlope (t s B : ℝ) : ℝ :=
  largeProfileSlopeArgument t (extendedLiftedParameter t B) s

lemma continuous_extendedLargeLiftedProfileSlope (t s : ℝ) :
    Continuous (extendedLargeLiftedProfileSlope t s) := by
  unfold extendedLargeLiftedProfileSlope largeProfileSlopeArgument
  exact (continuous_const.mul (continuous_profileSlope.comp
    ((continuous_extendedLiftedParameter t).sub continuous_const))).div
    (continuous_profile.comp (continuous_extendedLiftedParameter t))
    (fun B => (profile_pos _).ne')

lemma hasDerivAt_extendedLargeLiftedProfileSlope (t s : ℝ) {B : ℝ} (hB : 1 < B) :
    HasDerivAt (extendedLargeLiftedProfileSlope t s)
      (largeProfileSlopeArgumentDerivative t (extendedLiftedParameter t B) s*
        (profileReciprocalRatio t/profileReciprocalSlope (extendedLiftedParameter t B))) B :=
  (hasDerivAt_largeProfileSlopeArgument t _ s).comp B
    (hasDerivAt_extendedLiftedParameter t hB)

lemma extendedLargeLiftedProfileSlope_derivative_norm (t s : ℝ) {B : ℝ} (hB : 1 < B) :
    ‖largeProfileSlopeArgumentDerivative t (extendedLiftedParameter t B) s*
      (profileReciprocalRatio t/profileReciprocalSlope (extendedLiftedParameter t B))‖ ≤
      32*liftedParameterLipschitzConstant t*extendedLargeLiftedProfile t s B := by
  have hu := liftedParameter_derivative_bound t hB
  rw [norm_mul,Real.norm_of_nonneg hu.1.le]
  have h := mul_le_mul
    (largeProfileSlopeArgumentDerivative_norm t (extendedLiftedParameter t B) s)
    hu.2 hu.1.le
    (mul_nonneg (by norm_num) (largeProfileArgument_pos t (extendedLiftedParameter t B) s).le)
  convert h using 1; unfold extendedLargeLiftedProfile; ring

def smallLiftedProfileSlope (t s B : ℝ) : ℝ := -profileSlope (t-s/B)/B

lemma hasDerivAt_smallLiftedProfileSlope (t s B : ℝ) (hB : B ≠ 0) :
    HasDerivAt (smallLiftedProfileSlope t s)
      (profileSlope (t-s/B)/B^2-profileCurvature (t-s/B)*s/B^3) B := by
  have h := (hasDerivAt_const B s).div (hasDerivAt_id B) hB
  have hp := (hasDerivAt_profileSlope (t-s/B)).comp B (h.const_sub t)
  convert hp.neg.div (hasDerivAt_id B) hB using 1
  · rfl
  · unfold profileCurvature
    dsimp only [id_eq,Function.comp_apply,Pi.neg_apply,Pi.div_apply]
    field_simp
    ring

lemma smallLiftedProfileSlope_derivative_norm (t s : ℝ) {B : ℝ}
    (hB : (1:ℝ)/2 ≤ B) :
    ‖profileSlope (t-s/B)/B^2-profileCurvature (t-s/B)*s/B^3‖ ≤
      (16+128*|s|)*smallLiftedProfile t B s := by
  have hB0 : 0 < B := by linarith only [hB]
  have hX : ‖profileSlope (t-s/B)/B^2‖ ≤ 16*smallLiftedProfile t B s := by
    rw [norm_div,Real.norm_of_nonneg (profileSlope_pos _).le,
      Real.norm_of_nonneg (sq_nonneg B)]
    apply (div_le_iff₀ (sq_pos_of_pos hB0)).mpr
    have hsq : 1/4 ≤ B^2 := by nlinarith only [hB]
    have hm := mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ 16*smallLiftedProfile t B s from
        mul_nonneg (by norm_num) (smallLiftedProfile_pos t B s).le)
    unfold smallLiftedProfile at *
    nlinarith only [hm,profileSlope_le_four_profile (t-s/B)]
  have hY : ‖profileCurvature (t-s/B)*s/B^3‖ ≤
      128 * |s| * smallLiftedProfile t B s := by
    rw [norm_div,norm_mul,Real.norm_of_nonneg (profileCurvature_pos _).le,
      Real.norm_eq_abs,Real.norm_of_nonneg (pow_nonneg hB0.le 3)]
    apply (div_le_iff₀ (pow_pos hB0 3)).mpr
    have hcube : (1:ℝ)/8 ≤ B^3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hB 3
      norm_num at h
      exact h
    have hm := mul_le_mul_of_nonneg_left hcube
      (show 0 ≤ 128 * |s| * smallLiftedProfile t B s by
        exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg s))
          (smallLiftedProfile_pos t B s).le)
    have hc := mul_le_mul_of_nonneg_right
      (profileCurvature_le_sixteen_profile (t-s/B)) (abs_nonneg s)
    unfold smallLiftedProfile at *
    nlinarith only [hm,hc]
  exact (norm_sub_le _ _).trans (by nlinarith only [hX,hY])

/-- The derivative in the radial offset s, on both source branches. -/
def liftedProfileSlope (t : ℝ) (B : {b : ℝ // 0 < b}) (s : ℝ) : ℝ :=
  if B.val ≤ 1 then smallLiftedProfileSlope t s B.val
  else extendedLargeLiftedProfileSlope t s B.val

lemma hasDerivAt_liftedProfile (t : ℝ) (B : {b : ℝ // 0 < b}) (s : ℝ) :
    HasDerivAt (liftedProfile t B) (liftedProfileSlope t B s) s := by
  by_cases hB : B.val ≤ 1
  · have hf : liftedProfile t B = smallLiftedProfile t B.val := by
      funext x
      rw [liftedProfile,dite_eq_left hB]
    rw [hf,liftedProfileSlope,ite_eq_left hB]
    exact hasDerivAt_smallLiftedProfile t B.val s
  · have hf : liftedProfile t B = largeLiftedProfile t ⟨B.val,(lt_of_not_ge hB).le⟩ := by
      funext x
      rw [liftedProfile,dite_eq_right hB]
    rw [hf,liftedProfileSlope,ite_eq_right hB]
    unfold extendedLargeLiftedProfileSlope largeProfileSlopeArgument
    rw [extendedLiftedParameter_eq t ⟨B.val,(lt_of_not_ge hB).le⟩]
    exact hasDerivAt_largeLiftedProfile t _ s

lemma extendedLargeLiftedProfileSlope_one (t s : ℝ) :
    extendedLargeLiftedProfileSlope t s 1 = -profileSlope (t-s) := by
  unfold extendedLargeLiftedProfileSlope largeProfileSlopeArgument
  rw [extendedLiftedParameter_eq t ⟨1,le_refl 1⟩,liftedParameter_one]
  have hp := (profile_pos t).ne'
  field_simp

lemma continuous_liftedProfileSlope_parameter (t s : ℝ) :
    Continuous (fun B : {b : ℝ // 0 < b} => liftedProfileSlope t B s) := by
  unfold liftedProfileSlope
  apply Continuous.if_le
    (((continuous_profileSlope.comp (continuous_const.sub
      (continuous_const.div continuous_subtypeVal (fun B => B.property.ne')))).neg).div
      continuous_subtypeVal (fun B => B.property.ne'))
    ((continuous_extendedLargeLiftedProfileSlope t s).comp continuous_subtypeVal)
    continuous_subtypeVal continuous_const
  intro B hB
  change -profileSlope (t-s/B.val)/B.val = extendedLargeLiftedProfileSlope t s B.val
  rw [hB,extendedLargeLiftedProfileSlope_one,div_one,div_one]

def liftedMixedEnvelopeConstant (t : ℝ) : ℝ :=
  (128+32*liftedParameterLipschitzConstant t)*liftedEnvelopeConstant t

def liftedMixedEnvelope (t B s : ℝ) : ℝ :=
  liftedMixedEnvelopeConstant t*Real.exp (4*max 1 B/profileRatio t)*
    (1+|s|)^2*Real.exp (-4*max s 0)

lemma liftedMixedEnvelopeConstant_pos (t : ℝ) : 0 < liftedMixedEnvelopeConstant t := by
  unfold liftedMixedEnvelopeConstant
  have hC := liftedParameterLipschitzConstant_pos t
  have hE := liftedEnvelopeConstant_pos t
  positivity

lemma liftedMixedEnvelope_nonneg (t B s : ℝ) : 0 ≤ liftedMixedEnvelope t B s := by
  unfold liftedMixedEnvelope
  have h := liftedMixedEnvelopeConstant_pos t
  positivity

lemma liftedProfile_mixed_envelope (t s : ℝ) {B C : ℝ}
    (hB : (1:ℝ)/2 ≤ B) (hBC : B ≤ max 1 C) :
    (128+128*|s|+32*liftedParameterLipschitzConstant t)*
      liftedProfile t ⟨B,by linarith⟩ s ≤ liftedMixedEnvelope t C s := by
  have henv := liftedProfile_radial_envelope t ⟨B,by linarith⟩ hB s
  have he := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hBC (by norm_num : (0:ℝ) ≤ 4)) (profileRatio_pos t).le)
  have hC := liftedParameterLipschitzConstant_pos t
  have hE := liftedEnvelopeConstant_pos t
  have hc : (128+128*|s|+32*liftedParameterLipschitzConstant t)*(1+|s|) ≤
      (128+32*liftedParameterLipschitzConstant t)*(1+|s|)^2 := by
    have hh : 128+128*|s|+32*liftedParameterLipschitzConstant t ≤
        (128+32*liftedParameterLipschitzConstant t)*(1+|s|) := by
      nlinarith [mul_nonneg hC.le (abs_nonneg s)]
    have h := mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+|s| by positivity)
    convert h using 1; ring
  have h := mul_le_mul_of_nonneg_left henv
    (show 0 ≤ 128+128*|s|+32*liftedParameterLipschitzConstant t by positivity)
  apply h.trans
  unfold liftedMixedEnvelope liftedMixedEnvelopeConstant radialShellEnvelope
  have hb := mul_le_mul hc he (Real.exp_pos _).le
    (show 0 ≤ (128+32*liftedParameterLipschitzConstant t)*(1+|s|)^2 by positivity)
  have hm := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ liftedEnvelopeConstant t*Real.exp (-4*max s 0) by positivity)
  convert hm using 1 <;> ring

/-- The s derivative has the extra |B-1| factor from (qenv),
including the branch endpoint B=1 and every B>=1/2. -/
theorem liftedProfileSlope_parameter_difference (t s : ℝ)
    (B : {b : ℝ // 0 < b}) (hB : (1:ℝ)/2 ≤ B.val) :
    ‖liftedProfileSlope t B s-(-profileSlope (t-s))‖ ≤
      liftedMixedEnvelope t B.val s*|B.val-1| := by
  by_cases hb : B.val ≤ 1
  · have hc : ContinuousOn (smallLiftedProfileSlope t s) (Icc B.val 1) := by
      unfold smallLiftedProfileSlope
      apply (((continuous_profileSlope.continuousOn.comp
        (continuousOn_const.sub (continuousOn_const.div continuousOn_id ?_))
        (fun _ _ => mem_univ _)).neg).div continuousOn_id ?_)
      all_goals
        intro C hC
        exact ne_of_gt (lt_of_lt_of_le B.property hC.1)
    have h := scalar_interval_norm_sub (C := liftedMixedEnvelope t B.val s) hb hc
      (fun C hC => hasDerivAt_smallLiftedProfileSlope t s C
        (ne_of_gt (lt_of_lt_of_le B.property hC.1.le)))
      (fun C hC => (smallLiftedProfileSlope_derivative_norm t s (hB.trans hC.1.le)).trans (by
        have he := liftedProfile_mixed_envelope t s (hB.trans hC.1.le)
          (hC.2.le.trans (le_max_left 1 B.val))
        rw [liftedProfile,dite_eq_left hC.2.le] at he
        have hq := (smallLiftedProfile_pos t C s).le
        nlinarith [mul_nonneg (liftedParameterLipschitzConstant_pos t).le hq]))
    rw [liftedProfileSlope,ite_eq_left hb,norm_sub_rev,
      abs_of_nonpos (sub_nonpos.mpr hb),neg_sub]
    simpa only [smallLiftedProfileSlope,div_one] using h
  · have hb1 : 1 < B.val := lt_of_not_ge hb
    have h := scalar_interval_norm_sub (C := liftedMixedEnvelope t B.val s) hb1.le
      (continuous_extendedLargeLiftedProfileSlope t s).continuousOn
      (fun C hC => hasDerivAt_extendedLargeLiftedProfileSlope t s hC.1)
      (fun C hC => (extendedLargeLiftedProfileSlope_derivative_norm t s hC.1).trans (by
        have he := liftedProfile_mixed_envelope t s
          (show (1:ℝ)/2 ≤ C by linarith [hC.1])
          (hC.2.le.trans (le_max_right 1 B.val))
        rw [liftedProfile,dite_eq_right (not_le.mpr hC.1)] at he
        rw [extendedLargeLiftedProfile_eq t s ⟨C,hC.1.le⟩]
        have hq := (largeLiftedProfile_pos t ⟨C,hC.1.le⟩ s).le
        nlinarith [mul_nonneg (abs_nonneg s) hq]))
    rw [liftedProfileSlope,ite_eq_right hb,abs_of_nonneg (sub_nonneg.mpr hb1.le)]
    rwa [extendedLargeLiftedProfileSlope_one] at h

end HighDimPolya

end
end

/-! ## Pointwise bounds for scalar replacement

We apply both differences in B to the shifted Fourier symbol,
including the derivative in s. Keeping R free separates these pointwise
estimates from the normalization R² = K/2 used in the integrals.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set
open scoped InnerProductSpace

def liftedReplacementConstant (t : ℝ) : ℝ :=
  (liftedParameterEnvelopeConstant t+liftedMixedEnvelopeConstant t)*
    Real.exp (2/profileRatio t)

lemma liftedReplacementConstant_pos (t : ℝ) : 0 < liftedReplacementConstant t := by
  unfold liftedReplacementConstant
  exact mul_pos (add_pos (liftedParameterEnvelopeConstant_pos t)
    (liftedMixedEnvelopeConstant_pos t)) (Real.exp_pos _)

/-- Both differences in (qenv), with the derivative and exactly
the manuscript’s exp(C B) and polynomial radial tail. -/
theorem liftedProfile_replacement_bounds (t : ℝ) (B : {b : ℝ // 0 < b})
    (hB : (1:ℝ)/2 ≤ B.val) (s : ℝ) :
    ‖liftedProfile t B s-profile (t-s)‖+
        ‖deriv (liftedProfile t B) s+profileSlope (t-s)‖ ≤
      liftedReplacementConstant t*Real.exp (4*B.val/profileRatio t)*
        (1+|s|)^2*Real.exp (-4*max s 0)*|B.val-1| := by
  rw [(hasDerivAt_liftedProfile t B s).deriv]
  have hq := liftedProfile_parameter_difference t s B hB
  have hs := liftedProfileSlope_parameter_difference t s B hB
  simp only [sub_neg_eq_add] at hs
  have h := add_le_add hq hs
  apply h.trans
  have hmax : max 1 B.val ≤ B.val+1/2 := by
    apply max_le
    · linarith only [hB]
    · linarith
  have he : Real.exp (4*max 1 B.val/profileRatio t) ≤
      Real.exp (2/profileRatio t)*Real.exp (4*B.val/profileRatio t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmax (by norm_num : (0:ℝ) ≤ 4)) (profileRatio_pos t).le
    convert hm using 1; ring
  have hC : 0 ≤ liftedParameterEnvelopeConstant t+liftedMixedEnvelopeConstant t :=
    add_nonneg (liftedParameterEnvelopeConstant_pos t).le (liftedMixedEnvelopeConstant_pos t).le
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hC)
    (show 0 ≤ (1+|s|)^2*Real.exp (-4*max s 0)*|B.val-1| by positivity)
  convert hm using 1 <;>
    dsimp only [liftedParameterEnvelope,liftedMixedEnvelope,liftedReplacementConstant] <;> ring

/-- Ordinary radial derivatives are bounded by the same q; this
is the derivative estimate needed for the non-small commutator. -/
lemma liftedProfile_s_derivative_norm (t : ℝ) (B : {b : ℝ // 0 < b})
    (hB : (1:ℝ)/2 ≤ B.val) (s : ℝ) :
    ‖deriv (liftedProfile t B) s‖ ≤ 8*liftedProfile t B s := by
  rw [(hasDerivAt_liftedProfile t B s).deriv]
  by_cases hb : B.val ≤ 1
  · rw [liftedProfileSlope,ite_eq_left hb,smallLiftedProfileSlope,
      norm_div,norm_neg,Real.norm_of_nonneg (profileSlope_pos _).le,
      Real.norm_of_nonneg B.property.le,liftedProfile,dite_eq_left hb]
    apply (div_le_iff₀ B.property).mpr
    have hm := mul_le_mul_of_nonneg_left hB
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (smallLiftedProfile_pos t B.val s).le)
    unfold smallLiftedProfile at *
    nlinarith only [profileSlope_le_four_profile (t-s/B.val),hm]
  · rw [liftedProfileSlope,ite_eq_right hb,extendedLargeLiftedProfileSlope]
    have h := largeProfileSlopeArgument_norm t (extendedLiftedParameter t B.val) s
    have hpos := (largeProfileArgument_pos t (extendedLiftedParameter t B.val) s).le
    have h8 : ‖largeProfileSlopeArgument t (extendedLiftedParameter t B.val) s‖ ≤
        8*extendedLargeLiftedProfile t s B.val := by
      change _ ≤ 8*largeProfileArgument t (extendedLiftedParameter t B.val) s
      linarith only [h,hpos]
    rw [extendedLargeLiftedProfile_eq t s ⟨B.val,(lt_of_not_ge hb).le⟩] at h8
    rw [liftedProfile,dite_eq_right hb]
    exact h8

/-- The two source bounds are applied to the same shifted q used
in the compact operator and the spectral trace comparison. -/
theorem liftedTrialSymbol_replacement_bounds {d K : ℕ}
    (E t R : ℝ) (e : Fin K → Fin d) (r ξ : Ambient d) :
    let B := gradientLiftWeight R e ξ
    let s := ‖ξ+r‖^2-E
    ‖liftedTrialSymbol E t R e r ξ-profile (t-s)‖+
      ‖deriv (liftedProfile t ⟨B,gradientLiftWeight_pos R e ξ⟩) s+
        profileSlope (t-s)‖ ≤
      liftedReplacementConstant t*Real.exp (4*B/profileRatio t)*
        (1+|s|)^2*Real.exp (-4*max s 0)*|B-1| := by
  dsimp only
  exact liftedProfile_replacement_bounds t
    ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩
    (gradientLiftWeight_half_le R e ξ) (‖ξ+r‖^2-E)

end HighDimPolya

end
end

/-! ## The small lift replacement integral

This uses the Gaussian B-1 concentration and the full
retained radial density. The Euclidean coordinate chart is only a
measure-preserving chart for the original angular-frequency integral.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace

set_option maxHeartbeats 1000000 in
theorem iterated_retainedReplacement_bound {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (A : ℝ) (hA : 0 ≤ A) (hscale : 8*A ≤ (K:ℝ))
    (hdim : 4*K*(K+2) ≤ n+K) (r : Ambient K) (hr : ‖r‖^2 ≤ 1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
    let F := fun z => (B z-1)^2*Real.exp (A*B z)*
      ∫ y : Ambient n,replacementShell (‖y‖^2-p+‖z‖^2) ∂angularFrequencyMeasure n
    Integrable F (angularFrequencyMeasure K) ∧
    (∫ z,F z ∂angularFrequencyMeasure K) ≤
      radialWeylDensity (n+K)*(1024*retainedShellMass)*retainedLiftSecondConstant A/(K:ℝ) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let ρ := retainedRadialRate p K
  let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
  let H := fun z : Ambient K => (B z-1)^2*Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
  let F := fun z : Ambient K => (B z-1)^2*Real.exp (A*B z)*
    ∫ y : Ambient n,replacementShell (‖y‖^2-p+‖z‖^2) ∂angularFrequencyMeasure n
  let L := (radialWeylDensity (n+K)*(2*π)^K/Real.sqrt π^K)*(1024*retainedShellMass)
  have hw : 0 < radialWeylDensity (n+K) := radialWeylDensity_pos (by omega)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) retainedShellMass_nonneg)
  have hu := uniform_retainedLiftGaussian_second hK A hA hscale hdim r hr
  have hHi : Integrable H (angularFrequencyMeasure K) :=
    hu.1.smul_measure ENNReal.ofReal_ne_top
  have hGi := hHi.const_mul L
  have hrates := retainedLiftGaussian_structural_rates hK A hA hscale hdim
  have hlo : 1/2 ≤ ρ := by
    have hk0 : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have ht : 0 ≤ 2*A/(K:ℝ) := by positivity
    linarith only [hrates.1,ht]
  have hFG (z : Ambient K) : F z ≤ L*H z := by
    have hinner := angular_replacementShell_retained_bound hn hlo (‖z‖^2)
    have h := mul_le_mul_of_nonneg_left hinner
      (show 0 ≤ (B z-1)^2*Real.exp (A*B z) by positivity)
    convert h using 1; dsimp [F,L,H,ρ,p]; ring
  have hsm : StronglyMeasurable
      (fun zy : Ambient K × Ambient n => replacementShell (‖zy.2‖^2-p+‖zy.1‖^2)) :=
    (continuous_replacementShell.comp (by fun_prop)).stronglyMeasurable
  have hFsm : AEStronglyMeasurable F (angularFrequencyMeasure K) :=
    ((by dsimp [B]; fun_prop :
      Continuous (fun z : Ambient K => (B z-1)^2*Real.exp (A*B z))).stronglyMeasurable.mul
        (hsm.integral_prod_right' (ν := angularFrequencyMeasure n))).aestronglyMeasurable
  have hFi : Integrable F (angularFrequencyMeasure K) := hGi.mono' hFsm <|
    Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (by
        dsimp [F]
        exact mul_nonneg (by positivity) (integral_nonneg fun y => (replacementShell_pos _).le))]
      exact hFG z
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  rw [integral_const_mul,angularFrequencyMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  have hm := mul_le_mul_of_nonneg_left hu.2
    (show 0 ≤ radialWeylDensity (n+K)*(1024*retainedShellMass) by
      exact mul_nonneg (radialWeylDensity_pos (by omega)).le
        (mul_nonneg (by norm_num) retainedShellMass_nonneg))
  change radialWeylDensity (n+K)*(1024*retainedShellMass)*
    ((∫ z,H z)/Real.sqrt π^K) ≤
      radialWeylDensity (n+K)*(1024*retainedShellMass)*(retainedLiftSecondConstant A/(K:ℝ)) at hm
  convert hm using 1
  · dsimp only [L]
    have hπ : (2*π:ℝ)^K ≠ 0 := by positivity
    have hsπ : Real.sqrt π^K ≠ 0 := by positivity
    field_simp
  · ring

set_option maxHeartbeats 1000000 in
theorem angular_retainedFrame_replacement_bound {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (A R : ℝ) (hA : 0 ≤ A) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*A ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let F := fun x : Ambient (n+K) =>
      (gradientLiftWeight R e x-1)^2*Real.exp (A*gradientLiftWeight R e x)*
        replacementShell (‖x+r‖^2-p)
    Integrable F (angularFrequencyMeasure (n+K)) ∧
    (∫ x,F x ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*(1024*retainedShellMass)*retainedLiftSecondConstant A/(K:ℝ) := by
  dsimp only
  let Q := retainedFrameSplit e he
  let rz := (Q r).1
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let B := fun z : Ambient K => 1/2+‖z-rz‖^2/(K:ℝ)
  let G := fun zy : Ambient K × Ambient n => (B zy.1-1)^2*Real.exp (A*B zy.1)*
    replacementShell (‖zy.2‖^2-p+‖zy.1‖^2)
  have hrz : ‖rz‖^2 ≤ 1/(K:ℝ) :=
    (retainedFrameSplit_selection e he r).symm.trans_le hr
  have hu := iterated_retainedReplacement_bound hn hK A hA hscale hdim rz hrz
  have hGsm : AEStronglyMeasurable G
      ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) :=
    ((by dsimp [G,B,replacementShell]; fun_prop : Continuous G).stronglyMeasurable).aestronglyMeasurable
  have hGi : Integrable G
      ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) := by
    apply (integrable_prod_iff hGsm).mpr
    constructor
    · exact Filter.Eventually.of_forall fun z =>
        (integrable_angular_replacementShell p (‖z‖^2)).const_mul
          ((B z-1)^2*Real.exp (A*B z))
    · convert hu.1 using 1
      funext z
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change ‖G (z,y)‖=G (z,y)
        exact Real.norm_of_nonneg (mul_nonneg (by dsimp [G]; positivity)
          (replacementShell_pos _).le)
  have hQ := retainedFrameSplit_angular_measurePreserving e he
  have hQi := hQ.integrable_comp_of_integrable hGi
  have htransi := hQi.comp_add_right r
  have hident (x : Ambient (n+K)) :
      G (Q (x+r))=(gradientLiftWeight R e x-1)^2*
        Real.exp (A*gradientLiftWeight R e x)*replacementShell (‖x+r‖^2-p) := by
    have hnorm := retainedFrameSplit_norm_sq e he (x+r)
    have hsel := retainedFrameSplit_selection e he x
    have hb : B (Q (x+r)).1=gradientLiftWeight R e x := by
      dsimp [B,rz]
      rw [map_add,Prod.fst_add,add_sub_cancel_right]
      unfold gradientLiftWeight
      rw [hR,hsel]
      congr 2
      ring
    dsimp only [G]
    rw [hb]
    congr 2
    linarith only [hnorm]
  have hactuali := htransi.congr (Filter.Eventually.of_forall hident)
  refine ⟨hactuali, ?_⟩
  have heq := hQ.integral_comp Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding G
  have hshift := integral_add_right_eq_self (fun x => G (Q x)) r
    (μ := angularFrequencyMeasure (n+K))
  have hprod := integral_prod G hGi
  rw [← integral_congr_ae (Filter.Eventually.of_forall hident),hshift,heq,hprod]
  have hint : (∫ z : Ambient K,∫ y : Ambient n,G (z,y)
      ∂angularFrequencyMeasure n ∂angularFrequencyMeasure K) =
      ∫ z : Ambient K,(B z-1)^2*Real.exp (A*B z)*
        (∫ y : Ambient n,replacementShell (‖y‖^2-p+‖z‖^2)
          ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure K := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      dsimp [G]
      rw [integral_const_mul]
  rw [hint]
  exact hu.2

lemma measurable_liftedProfileSlope {Y : Type*} [MeasurableSpace Y] (t : ℝ)
    (B : Y → {b : ℝ // 0 < b}) (s : Y → ℝ)
    (hB : Measurable (fun x => (B x).val)) (hs : Measurable s) :
    Measurable (fun x => liftedProfileSlope t (B x) (s x)) := by
  have hu := (measurable_extendedLiftedParameter t).comp hB
  simp_rw [liftedProfileSlope,smallLiftedProfileSlope,
    extendedLargeLiftedProfileSlope,largeProfileSlopeArgument]
  exact (((continuous_profileSlope.measurable.comp
    (measurable_const.sub (hs.div hB))).neg).div hB).ite
      (measurableSet_le hB measurable_const)
      ((measurable_const.mul (continuous_profileSlope.measurable.comp (hu.sub hs))).div
        (continuous_profile.measurable.comp hu))

def liftedReplacementIntegralConstant (t : ℝ) : ℝ :=
  (liftedReplacementConstant t)^2*(1024*retainedShellMass)*
    retainedLiftSecondConstant (8/profileRatio t)

lemma liftedReplacementIntegralConstant_nonneg (t : ℝ) :
    0 ≤ liftedReplacementIntegralConstant t := by
  unfold liftedReplacementIntegralConstant
  exact mul_nonneg (mul_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num) retainedShellMass_nonneg))
    (retainedLiftSecondConstant_pos _).le

set_option maxHeartbeats 1000000 in
/-- Both replacement differences have the manuscript’s uniform
K^-1 squared integral. We treat directional derivatives separately. -/
theorem liftedTrialSymbol_replacement_integral_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let B := fun x => gradientLiftWeight R e x
    let s := fun x => ‖x+r‖^2-p
    let F := fun x =>
      (‖liftedTrialSymbol p t R e r x-profile (t-s x)‖+
        ‖deriv (liftedProfile t ⟨B x,gradientLiftWeight_pos R e x⟩) (s x)+
          profileSlope (t-s x)‖)^2
    Integrable F (angularFrequencyMeasure (n+K)) ∧
    (∫ x,F x ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*liftedReplacementIntegralConstant t/(K:ℝ) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let B := fun x => gradientLiftWeight R e x
  let s := fun x : Ambient (n+K) => ‖x+r‖^2-p
  let A := 8/profileRatio t
  let G := fun x : Ambient (n+K) =>
    (B x-1)^2*Real.exp (A*B x)*replacementShell (s x)
  let F := fun x : Ambient (n+K) =>
    (‖liftedTrialSymbol p t R e r x-profile (t-s x)‖+
      ‖deriv (liftedProfile t ⟨B x,gradientLiftWeight_pos R e x⟩) (s x)+
        profileSlope (t-s x)‖)^2
  have hA : 0 ≤ A := div_nonneg (by norm_num) (profileRatio_pos t).le
  have hscale' : 8*A ≤ (K:ℝ) := by
    dsimp [A]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (profileRatio_pos t)).mpr
    nlinarith only [hscale]
  have hu := angular_retainedFrame_replacement_bound hn hK A R hA hR hscale' hdim e he r hr
  have hGi := hu.1.const_mul ((liftedReplacementConstant t)^2)
  have hFG (x : Ambient (n+K)) : F x ≤ (liftedReplacementConstant t)^2*G x := by
    have h := liftedTrialSymbol_replacement_bounds p t R e r x
    dsimp only at h
    have hsq := pow_le_pow_left₀
      (show 0 ≤ ‖liftedTrialSymbol p t R e r x-profile (t-(‖x+r‖^2-p))‖+
        ‖deriv (liftedProfile t
          ⟨gradientLiftWeight R e x,gradientLiftWeight_pos R e x⟩) (‖x+r‖^2-p)+
            profileSlope (t-(‖x+r‖^2-p))‖ by positivity) h 2
    have hexp : Real.exp (4*B x/profileRatio t)^2=Real.exp (A*B x) := by
      rw [pow_two,← Real.exp_add]
      dsimp [A]
      congr 1
      ring
    simp only [mul_pow,sq_abs] at hsq
    change F x ≤ (liftedReplacementConstant t)^2*
      Real.exp (4*B x/profileRatio t)^2*
      ((1+|s x|)^2)^2*Real.exp (-4*max (s x) 0)^2*(B x-1)^2 at hsq
    rw [hexp,pow_two (Real.exp _),← Real.exp_add] at hsq
    rw [show -4*max (s x) 0+ -4*max (s x) 0= -8*max (s x) 0 by ring] at hsq
    convert hsq using 1; dsimp only [G,replacementShell]; ring
  have hBm : Measurable B := continuous_gradientLiftWeight R e |>.measurable
  have hsm : Measurable s := by dsimp [s]; fun_prop
  have hq1 : Measurable (fun x => profile (t-s x)) :=
    continuous_profile.measurable.comp (measurable_const.sub hsm)
  have hs1 : Measurable (fun x => profileSlope (t-s x)) :=
    continuous_profileSlope.measurable.comp (measurable_const.sub hsm)
  have hqs := measurable_liftedProfileSlope t
    (fun x => ⟨B x,gradientLiftWeight_pos R e x⟩) s hBm hsm
  have hFsm : Measurable F := by
    dsimp only [F]
    simp_rw [(hasDerivAt_liftedProfile t
      ⟨B _,gradientLiftWeight_pos R e _⟩ _).deriv]
    exact (((measurable_liftedTrialSymbol p t R e r).sub hq1).norm.add
      (hqs.add hs1).norm).pow_const 2
  have hFi : Integrable F (angularFrequencyMeasure (n+K)) :=
    hGi.mono' hFsm.aestronglyMeasurable <| Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by dsimp [F]; positivity : 0 ≤ F x)]
      exact hFG x
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  rw [integral_const_mul]
  have hm := mul_le_mul_of_nonneg_left hu.2 (sq_nonneg (liftedReplacementConstant t))
  apply hm.trans_eq
  dsimp [liftedReplacementIntegralConstant]
  ring

end HighDimPolya

end
end

/-! ## Full angular-frequency directional replacement integrals

The retained and unretained directions are estimates on the two parts
of the same original Euclidean direction. Both are used here.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace

def retainedDirectionalShellConstant (A : ℝ) : ℝ :=
  (1024*retainedShellMass+300000*retainedShellMass)*retainedLiftSecondConstant A+
    (2048*retainedShellMass)*retainedLiftDirectionalSecondConstant A

lemma retainedDirectionalShellConstant_nonneg (A : ℝ) :
    0 ≤ retainedDirectionalShellConstant A := by
  have hmass : 0 ≤ retainedShellMass := retainedShellMass_nonneg
  unfold retainedDirectionalShellConstant
  exact add_nonneg (mul_nonneg (by positivity)
    (retainedLiftSecondConstant_pos _).le)
    (mul_nonneg (by positivity) (retainedLiftDirectionalSecondConstant_pos _).le)

set_option maxHeartbeats 1500000 in
theorem iterated_directionalReplacement_bound {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (A : ℝ) (hA : 0 ≤ A) (hscale : 8*A ≤ (K:ℝ))
    (hdim : 4*K*(K+2) ≤ n+K) (r vz : Ambient K) (vy : Ambient n)
    (hr : ‖r‖^2 ≤ 1/(K:ℝ)) (hvz : ‖vz‖ ≤ 1) (hvy : ‖vy‖ ≤ 1) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
    let G := fun zy : Ambient K × Ambient n =>
      (B zy.1-1)^2*Real.exp (A*B zy.1)*replacementShell (‖zy.2‖^2-p+‖zy.1‖^2)*
        (1+2*⟪zy.1,vz⟫_ℝ^2+2*⟪zy.2,vy⟫_ℝ^2)
    Integrable G ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) ∧
    (∫ zy,G zy ∂(angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) ≤
      radialWeylDensity (n+K)*retainedDirectionalShellConstant A/(K:ℝ) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let ρ := retainedRadialRate p K
  let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
  let M := fun z : Ambient K => (B z-1)^2*Real.exp (A*B z)
  let S := fun zy : Ambient K × Ambient n => replacementShell (‖zy.2‖^2-p+‖zy.1‖^2)
  let G := fun zy : Ambient K × Ambient n => M zy.1*S zy*
    (1+2*⟪zy.1,vz⟫_ℝ^2+2*⟪zy.2,vy⟫_ℝ^2)
  let J0 := fun z : Ambient K => ∫ y : Ambient n,S (z,y) ∂angularFrequencyMeasure n
  let Jy := fun z : Ambient K => ∫ y : Ambient n,S (z,y)*⟪y,vy⟫_ℝ^2 ∂angularFrequencyMeasure n
  let F := fun z : Ambient K => M z*((1+2*⟪z,vz⟫_ℝ^2)*J0 z+2*Jy z)
  let H0 := fun z : Ambient K => M z*Real.exp (-ρ*‖z‖^2)
  let Hz := fun z : Ambient K => (B z-1)^2*⟪z,vz⟫_ℝ^2*
    Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
  let C0 := 1024*retainedShellMass
  let Cy := 150000*retainedShellMass
  let T := radialWeylDensity (n+K)*(2*π)^K/Real.sqrt π^K
  let L := fun z : Ambient K => T*((C0+2*Cy)*H0 z+(2*C0)*Hz z)
  have hC0 : 0 ≤ C0 := by dsimp [C0]; exact mul_nonneg (by norm_num) retainedShellMass_nonneg
  have hCy : 0 ≤ Cy := by dsimp [Cy]; exact mul_nonneg (by norm_num) retainedShellMass_nonneg
  have hT : 0 ≤ T := by
    dsimp [T]
    exact div_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le (by positivity)) (by positivity)
  have hrates := retainedLiftGaussian_structural_rates hK A hA hscale hdim
  have hlo : 1/2 ≤ ρ := by
    have ht : 0 ≤ 2*A/(K:ℝ) := by positivity
    have hh : 1/2 ≤ ρ-2*A/(K:ℝ) := hrates.1
    linarith only [hh,ht]
  have hnK : K+2 ≤ n := by
    have hc : 4*K*(K+2) ≥ 2*K+2 := by nlinarith only [hK]
    omega
  have hsize : p+1 ≤ 3*(n:ℝ) := by
    have hh : (K:ℝ)+2 ≤ n := by exact_mod_cast hnK
    dsimp [p]
    push_cast
    linarith only [hh]
  have hu := uniform_retainedLiftGaussian_second hK A hA hscale hdim r hr
  have hvu := uniform_retainedLiftGaussian_direction_second hK A hA hscale hdim r vz hr hvz
  have h0i : Integrable H0 (angularFrequencyMeasure K) :=
    hu.1.smul_measure ENNReal.ofReal_ne_top
  have hzi : Integrable Hz (angularFrequencyMeasure K) :=
    hvu.1.smul_measure ENNReal.ofReal_ne_top
  have hLi : Integrable L (angularFrequencyMeasure K) :=
    ((h0i.const_mul (C0+2*Cy)).add (hzi.const_mul (2*C0))).const_mul T
  have hj0 (z : Ambient K) := integrable_angular_replacementShell (n := n) p (‖z‖^2)
  have hjy (z : Ambient K) := angular_replacementShell_direction_retained_bound hn hlo
    hsize (‖z‖^2) (sq_nonneg ‖z‖) vy hvy
  have hJ0 (z : Ambient K) : J0 z ≤ T*(Real.exp (-ρ*‖z‖^2)*C0) := by
    exact angular_replacementShell_retained_bound hn hlo (‖z‖^2)
  have hJy (z : Ambient K) : Jy z ≤ T*(Real.exp (-ρ*‖z‖^2)*Cy) := (hjy z).2
  have hFG (z : Ambient K) : F z ≤ L z := by
    have h := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hJ0 z)
          (show 0 ≤ 1+2*⟪z,vz⟫_ℝ^2 by positivity))
        (mul_le_mul_of_nonneg_left (hJy z) (by norm_num : (0:ℝ) ≤ 2)))
      (show 0 ≤ M z by dsimp [M]; positivity)
    convert h using 1; dsimp [F,L,H0,Hz,M]; ring
  have hSsm : StronglyMeasurable S :=
    (continuous_replacementShell.comp (by fun_prop)).stronglyMeasurable
  have hSysm : StronglyMeasurable
      (fun zy : Ambient K × Ambient n => S zy*⟪zy.2,vy⟫_ℝ^2) :=
    hSsm.mul ((by fun_prop : Continuous (fun zy : Ambient K × Ambient n => ⟪zy.2,vy⟫_ℝ^2)).stronglyMeasurable)
  have hFsm : AEStronglyMeasurable F (angularFrequencyMeasure K) := by
    exact (((by dsimp [M,B]; fun_prop :
      Continuous M).stronglyMeasurable).mul
        (((by fun_prop : Continuous (fun z : Ambient K => 1+2*⟪z,vz⟫_ℝ^2)).stronglyMeasurable.mul
          (hSsm.integral_prod_right' (ν := angularFrequencyMeasure n))).add
            ((hSysm.integral_prod_right' (ν := angularFrequencyMeasure n)).const_mul 2))).aestronglyMeasurable
  have hFnonneg (z : Ambient K) : 0 ≤ F z := by
    dsimp [F,M,J0,Jy]
    apply mul_nonneg (by positivity)
    apply add_nonneg
    · exact mul_nonneg (by positivity) (integral_nonneg fun y => (replacementShell_pos _).le)
    · exact mul_nonneg (by norm_num) (integral_nonneg fun y =>
        mul_nonneg (replacementShell_pos _).le (sq_nonneg _))
  have hFi : Integrable F (angularFrequencyMeasure K) := hLi.mono' hFsm <|
    Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hFnonneg z)]
      exact hFG z
  have hGi (z : Ambient K) : Integrable (fun y : Ambient n => G (z,y))
      (angularFrequencyMeasure n) := by
    have h := ((hj0 z).const_mul (1+2*⟪z,vz⟫_ℝ^2)).add
      ((hjy z).1.const_mul 2) |>.const_mul (M z)
    convert h using 1
    funext y
    dsimp [G,Pi.add_apply]
    ring
  have hinner (z : Ambient K) :
      (∫ y : Ambient n,G (z,y) ∂angularFrequencyMeasure n)=F z := by
    have he : (fun y : Ambient n => G (z,y)) =
        fun y => M z*((1+2*⟪z,vz⟫_ℝ^2)*S (z,y)+2*(S (z,y)*⟪y,vy⟫_ℝ^2)) := by
      funext y
      dsimp [G]
      ring
    rw [he,integral_const_mul,integral_add ((hj0 z).const_mul _) ((hjy z).1.const_mul _),
      integral_const_mul,integral_const_mul]
  have hGsm : AEStronglyMeasurable G
      ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) :=
    (((by dsimp [G,M,B,S,replacementShell]; fun_prop : Continuous G).stronglyMeasurable).aestronglyMeasurable)
  have hprod : Integrable G ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) := by
    apply (integrable_prod_iff hGsm).mpr
    refine ⟨Filter.Eventually.of_forall hGi, ?_⟩
    apply hFi.congr
    exact Filter.Eventually.of_forall fun z => by
      rw [← hinner]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change G (z,y)=‖G (z,y)‖
        rw [Real.norm_of_nonneg (by
          dsimp [G,M]
          exact mul_nonneg (mul_nonneg (by positivity)
            (replacementShell_pos _).le) (by positivity))]
  refine ⟨hprod, ?_⟩
  rw [integral_prod G hprod]
  have he : (∫ z : Ambient K,∫ y : Ambient n,G (z,y)
      ∂angularFrequencyMeasure n ∂angularFrequencyMeasure K) =
      ∫ z : Ambient K,F z ∂angularFrequencyMeasure K :=
    integral_congr_ae (Filter.Eventually.of_forall hinner)
  rw [he]
  apply (integral_mono hFi hLi hFG).trans
  change (∫ z : Ambient K,T*((C0+2*Cy)*H0 z+(2*C0)*Hz z)
    ∂angularFrequencyMeasure K) ≤ _
  rw [integral_const_mul,integral_add (h0i.const_mul _) (hzi.const_mul _),
    integral_const_mul,integral_const_mul]
  have hnorm (f : Ambient K → ℝ) :
      (∫ z,f z ∂angularFrequencyMeasure K)=((2*π:ℝ)^K)⁻¹*(∫ z,f z) := by
    rw [angularFrequencyMeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [hnorm H0,hnorm Hz]
  have hm := add_le_add (mul_le_mul_of_nonneg_left hu.2
    (add_nonneg hC0 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCy)))
    (mul_le_mul_of_nonneg_left hvu.2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC0))
  have hb := mul_le_mul_of_nonneg_left hm (radialWeylDensity_pos (d := n+K) (by omega)).le
  change radialWeylDensity (n+K)*((C0+2*Cy)*((∫ z,H0 z)/Real.sqrt π^K)+
    (2*C0)*((∫ z,Hz z)/Real.sqrt π^K)) ≤
      radialWeylDensity (n+K)*((C0+2*Cy)*(retainedLiftSecondConstant A/(K:ℝ))+
        (2*C0)*(retainedLiftDirectionalSecondConstant A/(K:ℝ))) at hb
  apply (show T*((C0+2*Cy)*(((2*π:ℝ)^K)⁻¹*(∫ z,H0 z))+
      (2*C0)*(((2*π:ℝ)^K)⁻¹*(∫ z,Hz z))) =
      radialWeylDensity (n+K)*((C0+2*Cy)*((∫ z,H0 z)/Real.sqrt π^K)+
        (2*C0)*((∫ z,Hz z)/Real.sqrt π^K)) by
      dsimp [T]
      have hπ : (2*π:ℝ)^K≠0 := by positivity
      field_simp).le.trans
  apply hb.trans_eq
  dsimp [retainedDirectionalShellConstant,C0,Cy]
  ring

lemma retainedFrameSplit_inner {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) (x v : Ambient (n+K)) :
    ⟪x,v⟫_ℝ =
      ⟪(retainedFrameSplit e he x).1,(retainedFrameSplit e he v).1⟫_ℝ+
        ⟪(retainedFrameSplit e he x).2,(retainedFrameSplit e he v).2⟫_ℝ := by
  have hx := retainedFrameSplit_norm_sq e he x
  have hv := retainedFrameSplit_norm_sq e he v
  have ha := retainedFrameSplit_norm_sq e he (x+v)
  rw [norm_add_sq_real,map_add,Prod.fst_add,Prod.snd_add,
    norm_add_sq_real,norm_add_sq_real] at ha
  linarith only [hx,hv,ha]

set_option maxHeartbeats 1500000 in
/-- The full original direction, rather than the norm of its frequency
vector, has the manuscript’s small squared replacement integral. -/
theorem angular_retainedFrame_directionalReplacement_bound {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (A R : ℝ) (hA : 0 ≤ A)
    (hR : R^2=(K:ℝ)/2) (hscale : 8*A ≤ (K:ℝ))
    (hdim : 4*K*(K+2) ≤ n+K) (e : Fin K → Fin (n+K))
    (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (hv : ‖v‖ ≤ 1) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let F := fun x : Ambient (n+K) =>
      (gradientLiftWeight R e x-1)^2*Real.exp (A*gradientLiftWeight R e x)*
        replacementShell (‖x+r‖^2-p)*(1+⟪x+r,v⟫_ℝ^2)
    Integrable F (angularFrequencyMeasure (n+K)) ∧
    (∫ x,F x ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*retainedDirectionalShellConstant A/(K:ℝ) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let Q := retainedFrameSplit e he
  let rz := (Q r).1
  let vz := (Q v).1
  let vy := (Q v).2
  let B := fun z : Ambient K => 1/2+‖z-rz‖^2/(K:ℝ)
  let G := fun zy : Ambient K × Ambient n =>
    (B zy.1-1)^2*Real.exp (A*B zy.1)*replacementShell (‖zy.2‖^2-p+‖zy.1‖^2)*
      (1+2*⟪zy.1,vz⟫_ℝ^2+2*⟪zy.2,vy⟫_ℝ^2)
  let F := fun x : Ambient (n+K) =>
    (gradientLiftWeight R e x-1)^2*Real.exp (A*gradientLiftWeight R e x)*
      replacementShell (‖x+r‖^2-p)*(1+⟪x+r,v⟫_ℝ^2)
  have hrz : ‖rz‖^2 ≤ 1/(K:ℝ) :=
    (retainedFrameSplit_selection e he r).symm.trans_le hr
  have hvsq := retainedFrameSplit_norm_sq e he v
  have hvz : ‖vz‖ ≤ 1 := by
    change ‖v‖^2=‖vz‖^2+‖vy‖^2 at hvsq
    nlinarith only [hvsq,hv,norm_nonneg v,norm_nonneg vz,sq_nonneg ‖vy‖]
  have hvy : ‖vy‖ ≤ 1 := by
    change ‖v‖^2=‖vz‖^2+‖vy‖^2 at hvsq
    nlinarith only [hvsq,hv,norm_nonneg v,norm_nonneg vy,sq_nonneg ‖vz‖]
  have hu := iterated_directionalReplacement_bound hn hK A hA hscale hdim rz vz vy hrz hvz hvy
  have hQ := retainedFrameSplit_angular_measurePreserving e he
  have hQi : Integrable (fun x : Ambient (n+K) => G (Q x))
      (angularFrequencyMeasure (n+K)) := hQ.integrable_comp_of_integrable hu.1
  have htransi := hQi.comp_add_right r
  have hFG (x : Ambient (n+K)) : F x ≤ G (Q (x+r)) := by
    have hnorm := retainedFrameSplit_norm_sq e he (x+r)
    have hsel := retainedFrameSplit_selection e he x
    have hb : B (Q (x+r)).1=gradientLiftWeight R e x := by
      dsimp [B,rz]
      rw [map_add,Prod.fst_add,add_sub_cancel_right]
      unfold gradientLiftWeight
      rw [hR,hsel]
      congr 2
      ring
    have hs := retainedFrameSplit_inner e he (x+r) v
    change ⟪x+r,v⟫_ℝ=⟪(Q (x+r)).1,vz⟫_ℝ+⟪(Q (x+r)).2,vy⟫_ℝ at hs
    have hd : 1+⟪x+r,v⟫_ℝ^2 ≤
        1+2*⟪(Q (x+r)).1,vz⟫_ℝ^2+2*⟪(Q (x+r)).2,vy⟫_ℝ^2 := by
      rw [hs]
      nlinarith only [sq_nonneg (⟪(Q (x+r)).1,vz⟫_ℝ-⟪(Q (x+r)).2,vy⟫_ℝ)]
    dsimp only [F,G]
    rw [hb]
    have hrad : ‖(Q (x+r)).2‖^2-p+‖(Q (x+r)).1‖^2=‖x+r‖^2-p := by
      change ‖x+r‖^2=‖(Q (x+r)).1‖^2+‖(Q (x+r)).2‖^2 at hnorm
      linarith only [hnorm]
    rw [hrad]
    exact mul_le_mul_of_nonneg_left hd
      (mul_nonneg (by positivity) (replacementShell_pos _).le)
  have hFc : Continuous F := by
    dsimp [F,gradientLiftWeight,replacementShell]
    fun_prop
  have hFi : Integrable F (angularFrequencyMeasure (n+K)) := htransi.mono'
    hFc.aestronglyMeasurable <| Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by
        dsimp [F]
        exact mul_nonneg (mul_nonneg (by positivity) (replacementShell_pos _).le) (by positivity))]
      exact hFG x
  refine ⟨hFi,(integral_mono hFi htransi hFG).trans ?_⟩
  have hshift := integral_add_right_eq_self (fun x : Ambient (n+K) => G (Q x)) r
    (μ := angularFrequencyMeasure (n+K))
  have heq := hQ.integral_comp Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding G
  rw [hshift,heq]
  exact hu.2

end HighDimPolya

end
end

/-! ## q and s-derivative replacements with arbitrary direction weight

This uses the pointwise q_B-q_1 estimates and the complete
angular-frequency directional integration, with no assumed estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace

def liftedDirectionalReplacementConstant (t : ℝ) : ℝ :=
  (liftedReplacementConstant t)^2*retainedDirectionalShellConstant (8/profileRatio t)

lemma liftedDirectionalReplacementConstant_nonneg (t : ℝ) :
    0 ≤ liftedDirectionalReplacementConstant t :=
  mul_nonneg (sq_nonneg _) (retainedDirectionalShellConstant_nonneg _)

set_option maxHeartbeats 1500000 in
/-- The radial contribution to the gradient of the lifted symbol,
uniformly in the unit direction. -/
theorem liftedTrialSymbol_directional_replacement_integral_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (hv : ‖v‖ ≤ 1) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let B := fun x => gradientLiftWeight R e x
    let s := fun x => ‖x+r‖^2-p
    let F := fun x =>
      (‖liftedTrialSymbol p t R e r x-profile (t-s x)‖+
        ‖deriv (liftedProfile t ⟨B x,gradientLiftWeight_pos R e x⟩) (s x)+
          profileSlope (t-s x)‖)^2*(1+⟪x+r,v⟫_ℝ^2)
    Integrable F (angularFrequencyMeasure (n+K)) ∧
    (∫ x,F x ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*liftedDirectionalReplacementConstant t/(K:ℝ) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let B := fun x => gradientLiftWeight R e x
  let s := fun x : Ambient (n+K) => ‖x+r‖^2-p
  let A := 8/profileRatio t
  let G := fun x : Ambient (n+K) =>
    (B x-1)^2*Real.exp (A*B x)*replacementShell (s x)*(1+⟪x+r,v⟫_ℝ^2)
  let F := fun x : Ambient (n+K) =>
    (‖liftedTrialSymbol p t R e r x-profile (t-s x)‖+
      ‖deriv (liftedProfile t ⟨B x,gradientLiftWeight_pos R e x⟩) (s x)+
        profileSlope (t-s x)‖)^2*(1+⟪x+r,v⟫_ℝ^2)
  have hA : 0 ≤ A := div_nonneg (by norm_num) (profileRatio_pos t).le
  have hscale' : 8*A ≤ (K:ℝ) := by
    dsimp [A]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (profileRatio_pos t)).mpr
    nlinarith only [hscale]
  have hu := angular_retainedFrame_directionalReplacement_bound hn hK A R hA hR
    hscale' hdim e he r v hr hv
  have hGi := hu.1.const_mul ((liftedReplacementConstant t)^2)
  have hFG (x : Ambient (n+K)) : F x ≤ (liftedReplacementConstant t)^2*G x := by
    have h := liftedTrialSymbol_replacement_bounds p t R e r x
    dsimp only at h
    have hsq := pow_le_pow_left₀
      (show 0 ≤ ‖liftedTrialSymbol p t R e r x-profile (t-(‖x+r‖^2-p))‖+
        ‖deriv (liftedProfile t
          ⟨gradientLiftWeight R e x,gradientLiftWeight_pos R e x⟩) (‖x+r‖^2-p)+
            profileSlope (t-(‖x+r‖^2-p))‖ by positivity) h 2
    have hexp : Real.exp (4*B x/profileRatio t)^2=Real.exp (A*B x) := by
      rw [pow_two,← Real.exp_add]
      dsimp [A]
      congr 1
      ring
    simp only [mul_pow,sq_abs] at hsq
    change (‖liftedTrialSymbol p t R e r x-profile (t-s x)‖+
        ‖deriv (liftedProfile t ⟨B x,gradientLiftWeight_pos R e x⟩) (s x)+
          profileSlope (t-s x)‖)^2 ≤
      (liftedReplacementConstant t)^2*Real.exp (4*B x/profileRatio t)^2*
        ((1+|s x|)^2)^2*Real.exp (-4*max (s x) 0)^2*(B x-1)^2 at hsq
    rw [hexp,pow_two (Real.exp _),← Real.exp_add] at hsq
    rw [show -4*max (s x) 0+ -4*max (s x) 0= -8*max (s x) 0 by ring] at hsq
    have hm := mul_le_mul_of_nonneg_right hsq
      (show 0 ≤ 1+⟪x+r,v⟫_ℝ^2 by positivity)
    convert hm using 1; dsimp only [F,G,replacementShell]; ring
  have hBm : Measurable B := continuous_gradientLiftWeight R e |>.measurable
  have hsm : Measurable s := by dsimp [s]; fun_prop
  have hq1 : Measurable (fun x => profile (t-s x)) :=
    continuous_profile.measurable.comp (measurable_const.sub hsm)
  have hs1 : Measurable (fun x => profileSlope (t-s x)) :=
    continuous_profileSlope.measurable.comp (measurable_const.sub hsm)
  have hqs := measurable_liftedProfileSlope t
    (fun x => ⟨B x,gradientLiftWeight_pos R e x⟩) s hBm hsm
  have hweight : Measurable (fun x : Ambient (n+K) => 1+⟪x+r,v⟫_ℝ^2) := by fun_prop
  have hFsm : Measurable F := by
    dsimp only [F]
    simp_rw [(hasDerivAt_liftedProfile t
      ⟨B _,gradientLiftWeight_pos R e _⟩ _).deriv]
    exact ((((measurable_liftedTrialSymbol p t R e r).sub hq1).norm.add
      (hqs.add hs1).norm).pow_const 2).mul hweight
  have hFi : Integrable F (angularFrequencyMeasure (n+K)) :=
    hGi.mono' hFsm.aestronglyMeasurable <| Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by dsimp [F]; positivity : 0 ≤ F x)]
      exact hFG x
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  rw [integral_const_mul]
  have hm := mul_le_mul_of_nonneg_left hu.2 (sq_nonneg (liftedReplacementConstant t))
  apply hm.trans_eq
  dsimp [liftedDirectionalReplacementConstant]
  ring

end HighDimPolya

end
end

/-! ## The B-derivative envelope integral

The mass estimate and its B/K weighted version use the original angular
measure. No radial or directional integral estimate is a premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace

def retainedParameterMassConstant (A : ℝ) : ℝ :=
  (1024*retainedShellMass)*retainedLiftMassConstant A

lemma retainedParameterMassConstant_nonneg (A : ℝ) :
    0 ≤ retainedParameterMassConstant A :=
  mul_nonneg (mul_nonneg (by norm_num) retainedShellMass_nonneg) (Real.exp_pos _).le

set_option maxHeartbeats 1500000 in
theorem iterated_retainedParameterMass_bound {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (A : ℝ) (hA : 0 ≤ A) (hscale : 8*A ≤ (K:ℝ))
    (hdim : 4*K*(K+2) ≤ n+K) (r : Ambient K) (hr : ‖r‖^2 ≤ 1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
    let F := fun z => Real.exp (A*B z)*
      ∫ y : Ambient n,replacementShell (‖y‖^2-p+‖z‖^2) ∂angularFrequencyMeasure n
    Integrable F (angularFrequencyMeasure K) ∧
    (∫ z,F z ∂angularFrequencyMeasure K) ≤
      radialWeylDensity (n+K)*retainedParameterMassConstant A := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let ρ := retainedRadialRate p K
  let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
  let H := fun z : Ambient K => Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
  let F := fun z : Ambient K => Real.exp (A*B z)*
    ∫ y : Ambient n,replacementShell (‖y‖^2-p+‖z‖^2) ∂angularFrequencyMeasure n
  let L := (radialWeylDensity (n+K)*(2*π)^K/Real.sqrt π^K)*(1024*retainedShellMass)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (div_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
      (by positivity)) (by positivity)) (mul_nonneg (by norm_num) retainedShellMass_nonneg)
  have hu := uniform_retainedLiftGaussian_mass hK A hA hscale hdim r hr
  have hHi : Integrable H (angularFrequencyMeasure K) :=
    hu.1.smul_measure ENNReal.ofReal_ne_top
  have hGi := hHi.const_mul L
  have hrates := retainedLiftGaussian_structural_rates hK A hA hscale hdim
  have hlo : 1/2 ≤ ρ := by
    have ht : 0 ≤ 2*A/(K:ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) hA) (Nat.cast_nonneg K)
    linarith only [hrates.1,ht]
  have hFG (z : Ambient K) : F z ≤ L*H z := by
    have h := mul_le_mul_of_nonneg_left
      (angular_replacementShell_retained_bound hn hlo (‖z‖^2))
      (Real.exp_pos (A*B z)).le
    convert h using 1; dsimp [F,L,H,ρ,p]; ring
  have hsm : StronglyMeasurable
      (fun zy : Ambient K × Ambient n => replacementShell (‖zy.2‖^2-p+‖zy.1‖^2)) :=
    (continuous_replacementShell.comp (by fun_prop)).stronglyMeasurable
  have hFsm : AEStronglyMeasurable F (angularFrequencyMeasure K) :=
    ((by dsimp [B]; fun_prop : Continuous (fun z : Ambient K => Real.exp (A*B z))).stronglyMeasurable.mul
      (hsm.integral_prod_right' (ν := angularFrequencyMeasure n))).aestronglyMeasurable
  have hFi : Integrable F (angularFrequencyMeasure K) := hGi.mono' hFsm <|
    Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (by
        dsimp [F]
        exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun y => (replacementShell_pos _).le))]
      exact hFG z
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  rw [integral_const_mul,angularFrequencyMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  have hm := mul_le_mul_of_nonneg_left hu.2
    (show 0 ≤ radialWeylDensity (n+K)*(1024*retainedShellMass) by
      exact mul_nonneg (radialWeylDensity_pos (by omega)).le
        (mul_nonneg (by norm_num) retainedShellMass_nonneg))
  change radialWeylDensity (n+K)*(1024*retainedShellMass)*
    ((∫ z,H z)/Real.sqrt π^K) ≤
      radialWeylDensity (n+K)*(1024*retainedShellMass)*retainedLiftMassConstant A at hm
  convert hm using 1
  · dsimp [L]
    have hπ : (2*π:ℝ)^K ≠ 0 := by positivity
    field_simp
  · dsimp [retainedParameterMassConstant]
    ring

set_option maxHeartbeats 1500000 in
theorem angular_retainedFrame_parameterMass_bound {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (A R : ℝ) (hA : 0 ≤ A) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*A ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let F := fun x : Ambient (n+K) => Real.exp (A*gradientLiftWeight R e x)*
      replacementShell (‖x+r‖^2-p)
    Integrable F (angularFrequencyMeasure (n+K)) ∧
    (∫ x,F x ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*retainedParameterMassConstant A := by
  dsimp only
  let Q := retainedFrameSplit e he
  let rz := (Q r).1
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let B := fun z : Ambient K => 1/2+‖z-rz‖^2/(K:ℝ)
  let G := fun zy : Ambient K × Ambient n => Real.exp (A*B zy.1)*
    replacementShell (‖zy.2‖^2-p+‖zy.1‖^2)
  have hrz : ‖rz‖^2 ≤ 1/(K:ℝ) :=
    (retainedFrameSplit_selection e he r).symm.trans_le hr
  have hu := iterated_retainedParameterMass_bound hn hK A hA hscale hdim rz hrz
  have hGsm : AEStronglyMeasurable G
      ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) :=
    ((by dsimp [G,B,replacementShell]; fun_prop : Continuous G).stronglyMeasurable).aestronglyMeasurable
  have hGi : Integrable G ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) := by
    apply (integrable_prod_iff hGsm).mpr
    constructor
    · exact Filter.Eventually.of_forall fun z =>
        (integrable_angular_replacementShell p (‖z‖^2)).const_mul (Real.exp (A*B z))
    · convert hu.1 using 1
      funext z
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change ‖G (z,y)‖=G (z,y)
        exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (replacementShell_pos _).le)
  have hQ := retainedFrameSplit_angular_measurePreserving e he
  have htransi := (hQ.integrable_comp_of_integrable hGi).comp_add_right r
  have hident (x : Ambient (n+K)) :
      G (Q (x+r))=Real.exp (A*gradientLiftWeight R e x)*replacementShell (‖x+r‖^2-p) := by
    have hnorm := retainedFrameSplit_norm_sq e he (x+r)
    have hsel := retainedFrameSplit_selection e he x
    have hb : B (Q (x+r)).1=gradientLiftWeight R e x := by
      dsimp [B,rz]
      rw [map_add,Prod.fst_add,add_sub_cancel_right]
      unfold gradientLiftWeight
      rw [hR,hsel]
      congr 2
      ring
    dsimp only [G]
    rw [hb]
    congr 2
    linarith only [hnorm]
  refine ⟨htransi.congr (Filter.Eventually.of_forall hident), ?_⟩
  have heq := hQ.integral_comp Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding G
  have hshift := integral_add_right_eq_self (fun x => G (Q x)) r
    (μ := angularFrequencyMeasure (n+K))
  rw [← integral_congr_ae (Filter.Eventually.of_forall hident),hshift,heq,integral_prod G hGi]
  have hint : (∫ z : Ambient K,∫ y : Ambient n,G (z,y)
      ∂angularFrequencyMeasure n ∂angularFrequencyMeasure K) =
      ∫ z : Ambient K,Real.exp (A*B z)*
        (∫ y : Ambient n,replacementShell (‖y‖^2-p+‖z‖^2)
          ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure K := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by dsimp [G]; rw [integral_const_mul]
  rw [hint]
  exact hu.2

set_option maxHeartbeats 1500000 in
/-- The gradient weight B/K has a small shell integral. -/
theorem angular_retainedFrame_parameterWeight_bound {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (A R : ℝ) (hA : 0 ≤ A) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(A+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let B := fun x => gradientLiftWeight R e x
    let F := fun x => (B x/(K:ℝ))*Real.exp (A*B x)*replacementShell (‖x+r‖^2-p)
    Integrable F (angularFrequencyMeasure (n+K)) ∧
    (∫ x,F x ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*retainedParameterMassConstant (A+1)/(K:ℝ) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let B := fun x => gradientLiftWeight R e x
  let F := fun x : Ambient (n+K) => (B x/(K:ℝ))*Real.exp (A*B x)*replacementShell (‖x+r‖^2-p)
  let G := fun x : Ambient (n+K) => (1/(K:ℝ))*Real.exp ((A+1)*B x)*replacementShell (‖x+r‖^2-p)
  have hu := angular_retainedFrame_parameterMass_bound hn hK (A+1) R
    (by linarith only [hA]) hR hscale hdim e he r hr
  have hGi : Integrable G (angularFrequencyMeasure (n+K)) := by
    convert hu.1.const_mul (1/(K:ℝ)) using 1
    funext x
    dsimp [G]
    ring
  have hFG (x : Ambient (n+K)) : F x ≤ G x := by
    have he : B x ≤ Real.exp (B x) := (Real.add_one_le_exp (B x)).trans' (by linarith)
    have hm := mul_le_mul_of_nonneg_right he
      (show 0 ≤ (1/(K:ℝ))*Real.exp (A*B x)*replacementShell (‖x+r‖^2-p) by
        exact mul_nonneg (by positivity) (replacementShell_pos _).le)
    convert hm using 1
    · dsimp [F]
      ring
    · dsimp [G]
      rw [show (A+1)*B x=A*B x+B x by ring,Real.exp_add]
      ring
  have hFi : Integrable F (angularFrequencyMeasure (n+K)) := hGi.mono'
    ((by dsimp [F,B,replacementShell,gradientLiftWeight]; fun_prop : Continuous F).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by
        dsimp [F]
        exact mul_nonneg (mul_nonneg (div_nonneg (gradientLiftWeight_pos R e x).le
          (Nat.cast_nonneg K)) (Real.exp_pos _).le) (replacementShell_pos _).le)]
      exact hFG x)
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  simp only [G,mul_assoc]
  rw [integral_const_mul]
  convert mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ 1/(K:ℝ)) using 1; ring

end HighDimPolya

end
end

/-! ## Parameter derivatives in Euclidean directions

The parameter derivative uses the two source branches. At B=1
we retain continuity, and do not assert equality of the one-sided derivatives.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace

def liftedProfileParameterDerivative (t : ℝ) (B : {b : ℝ // 0 < b}) (s : ℝ) : ℝ :=
  if B.val ≤ 1 then profileSlope (t-s/B.val)*s/B.val^2 else
    largeProfileArgumentDerivative t (extendedLiftedParameter t B.val) s*
      (profileReciprocalRatio t/profileReciprocalSlope (extendedLiftedParameter t B.val))

lemma liftedProfileParameterDerivative_norm (t : ℝ) (B : {b : ℝ // 0 < b})
    (hB : (1:ℝ)/2 ≤ B.val) (s : ℝ) :
    ‖liftedProfileParameterDerivative t B s‖ ≤
      (16 * |s| +4*liftedParameterLipschitzConstant t)*liftedProfile t B s := by
  by_cases hb : B.val ≤ 1
  · rw [liftedProfileParameterDerivative,ite_eq_left hb,liftedProfile,dite_eq_left hb]
    have h := smallLiftedProfile_parameter_derivative_norm t s hB
    have hp := (smallLiftedProfile_pos t B.val s).le
    nlinarith only [h,mul_nonneg (liftedParameterLipschitzConstant_pos t).le hp]
  · have hb1 := lt_of_not_ge hb
    rw [liftedProfileParameterDerivative,ite_eq_right hb,liftedProfile,dite_eq_right hb]
    have h := extendedLargeLiftedProfile_derivative_norm t s hb1
    rw [extendedLargeLiftedProfile_eq t s ⟨B.val,hb1.le⟩] at h
    have hp := (largeLiftedProfile_pos t ⟨B.val,hb1.le⟩ s).le
    nlinarith only [h,mul_nonneg (abs_nonneg s) hp]

lemma liftedProfileParameterDerivative_envelope (t : ℝ) (B : {b : ℝ // 0 < b})
    (hB : (1:ℝ)/2 ≤ B.val) (s : ℝ) :
    ‖liftedProfileParameterDerivative t B s‖ ≤ liftedParameterEnvelope t B.val s :=
  (liftedProfileParameterDerivative_norm t B hB s).trans
    (liftedProfile_parameter_envelope t s hB (le_max_right 1 B.val))

lemma measurable_liftedProfileParameterDerivative {Y : Type*} [MeasurableSpace Y] (t : ℝ)
    (B : Y → {b : ℝ // 0 < b}) (s : Y → ℝ)
    (hB : Measurable (fun x => (B x).val)) (hs : Measurable s) :
    Measurable (fun x => liftedProfileParameterDerivative t (B x) (s x)) := by
  have hu := (measurable_extendedLiftedParameter t).comp hB
  have hp := continuous_profile.measurable
  have hsp := continuous_profileSlope.measurable
  have hrc : Continuous profileReciprocalSlope :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_profileReciprocalSlope x).continuousAt
  unfold liftedProfileParameterDerivative largeProfileArgumentDerivative largeProfileArgument
  apply Measurable.ite (measurableSet_le hB measurable_const)
  · exact ((hsp.comp (measurable_const.sub (hs.div hB))).mul hs).div (hB.pow_const 2)
  · exact (((measurable_const.mul (hsp.comp (hu.sub hs))).div (hp.comp hu)).sub
      ((((measurable_const.mul (hp.comp (hu.sub hs))).div (hp.comp hu)).mul
        (hsp.comp hu)).div (hp.comp hu))).mul
      (measurable_const.div (hrc.measurable.comp hu))

def gradientLiftWeightDirection {n K : ℕ} (R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (x v : Ambient (n+K)) : ℝ :=
  2*⟪(retainedFrameSplit e he x).1,(retainedFrameSplit e he v).1⟫_ℝ/(2*R^2)

lemma gradientLiftWeight_eq_frame {n K : ℕ} (R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (x : Ambient (n+K)) :
    gradientLiftWeight R e x=1/2+‖(retainedFrameSplit e he x).1‖^2/(2*R^2) := by
  rw [gradientLiftWeight,retainedFrameSplit_selection]

lemma hasDerivAt_gradientLiftWeight_line {n K : ℕ} (R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (x v : Ambient (n+K)) :
    HasDerivAt (fun τ : ℝ => gradientLiftWeight R e (x+τ • v))
      (gradientLiftWeightDirection R e he x v) 0 := by
  let Q := retainedFrameSplit e he
  have h := ((hasDerivAt_id (0:ℝ)).smul_const (Q v).1).const_add (Q x).1
  have hn := h.norm_sq.div_const (2*R^2) |>.const_add (1/2)
  convert hn using 1
  · funext τ
    rw [gradientLiftWeight_eq_frame R e he]
    have heq : (Q (x+τ • v)).1=(Q x).1+τ • (Q v).1 := by simp [map_add]
    change 1/2+‖(Q (x+τ • v)).1‖^2/(2*R^2)=_
    rw [heq]
    rfl
  · simp only [id_eq,zero_smul,one_smul,add_zero]
    rfl

lemma retainedFrameSplit_fst_norm_le {n K : ℕ}
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (x : Ambient (n+K)) :
    ‖(retainedFrameSplit e he x).1‖ ≤ ‖x‖ := by
  have h := retainedFrameSplit_norm_sq e he x
  nlinarith only [h,sq_nonneg ‖(retainedFrameSplit e he x).2‖,
    norm_nonneg x,norm_nonneg (retainedFrameSplit e he x).1]

lemma gradientLiftWeightDirection_sq_bound {n K : ℕ} (hK : 1 ≤ K)
    (R : ℝ) (hR : R^2=(K:ℝ)/2)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (x v : Ambient (n+K)) (hv : ‖v‖ ≤ 1) :
    (gradientLiftWeightDirection R e he x v)^2 ≤ 4*gradientLiftWeight R e x/(K:ℝ) := by
  let z := (retainedFrameSplit e he x).1
  let w := (retainedFrameSplit e he v).1
  have hw : ‖w‖ ≤ 1 := (retainedFrameSplit_fst_norm_le e he v).trans hv
  have hi : |⟪z,w⟫_ℝ| ≤ ‖z‖ := by
    exact (abs_real_inner_le_norm z w).trans (mul_le_of_le_one_right (norm_nonneg z) hw)
  have hisq : ⟪z,w⟫_ℝ^2 ≤ ‖z‖^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hi 2
    simpa only [sq_abs] using h
  have hk0 : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  rw [gradientLiftWeightDirection,gradientLiftWeight_eq_frame,hR]
  change (2*⟪z,w⟫_ℝ/(2*((K:ℝ)/2)))^2 ≤ 4*(1/2+‖z‖^2/(2*((K:ℝ)/2)))/(K:ℝ)
  field_simp
  nlinarith only [hisq,hk0]

lemma gradientLiftWeightDirection_norm_bound {n K : ℕ} (hK : 1 ≤ K)
    (R : ℝ) (hR : R^2=(K:ℝ)/2)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (x v : Ambient (n+K)) (hv : ‖v‖ ≤ 1) :
    ‖gradientLiftWeightDirection R e he x v‖ ≤ 2*Real.sqrt (gradientLiftWeight R e x/(K:ℝ)) := by
  have h := gradientLiftWeightDirection_sq_bound hK R hR e he x v hv
  have hq : 0 ≤ gradientLiftWeight R e x/(K:ℝ) :=
    div_nonneg (gradientLiftWeight_pos R e x).le (Nat.cast_nonneg K)
  have hs := Real.sq_sqrt hq
  rw [mul_div_assoc] at h
  rw [Real.norm_eq_abs]
  nlinarith only [h,hs,sq_abs (gradientLiftWeightDirection R e he x v),
    abs_nonneg (gradientLiftWeightDirection R e he x v),Real.sqrt_nonneg (gradientLiftWeight R e x/(K:ℝ))]

def liftedParameterDirectionConstant (t : ℝ) : ℝ :=
  4*(liftedParameterEnvelopeConstant t)^2*Real.exp (4/profileRatio t)*
    retainedParameterMassConstant (8/profileRatio t+1)

lemma liftedParameterDirectionConstant_nonneg (t : ℝ) : 0 ≤ liftedParameterDirectionConstant t :=
  mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (retainedParameterMassConstant_nonneg _)

set_option maxHeartbeats 1500000 in
/-- The parameter contribution to the directional derivative
has the manuscript’s O(w/K) squared integral. -/
theorem liftedTrialSymbol_parameter_direction_integral {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(8/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) (hv : ‖v‖ ≤ 1) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let B := fun x => gradientLiftWeight R e x
    let F := fun x => (liftedProfileParameterDerivative t
      ⟨B x,gradientLiftWeight_pos R e x⟩ (‖x+r‖^2-p)*
        gradientLiftWeightDirection R e he x v)^2
    Integrable F (angularFrequencyMeasure (n+K)) ∧
    (∫ x,F x ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*liftedParameterDirectionConstant t/(K:ℝ) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let B := fun x => gradientLiftWeight R e x
  let s := fun x : Ambient (n+K) => ‖x+r‖^2-p
  let A := 8/profileRatio t
  let C := 4*(liftedParameterEnvelopeConstant t)^2*Real.exp (4/profileRatio t)
  let G := fun x : Ambient (n+K) => (B x/(K:ℝ))*Real.exp (A*B x)*replacementShell (s x)
  let F := fun x : Ambient (n+K) => (liftedProfileParameterDerivative t
      ⟨B x,gradientLiftWeight_pos R e x⟩ (s x)*gradientLiftWeightDirection R e he x v)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hu := angular_retainedFrame_parameterWeight_bound hn hK A R
    (div_nonneg (by norm_num) (profileRatio_pos t).le) hR hscale hdim e he r hr
  have hGi := hu.1.const_mul C
  have hFG (x : Ambient (n+K)) : F x ≤ C*G x := by
    have hq := liftedProfileParameterDerivative_envelope t
      ⟨B x,gradientLiftWeight_pos R e x⟩ (gradientLiftWeight_half_le R e x) (s x)
    have hmax : max 1 (B x) ≤ B x+1/2 := by
      apply max_le
      · have hh := gradientLiftWeight_half_le R e x
        change 1/2 ≤ B x at hh
        linarith only [hh]
      · linarith
    have hexp : Real.exp (4*max 1 (B x)/profileRatio t)^2 ≤
        Real.exp (4/profileRatio t)*Real.exp (A*B x) := by
      rw [pow_two,← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmax (by norm_num : (0:ℝ) ≤ 8)) (profileRatio_pos t).le
      simp only [A]
      convert hm using 1 <;> ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hq 2
    rw [Real.norm_eq_abs,sq_abs,liftedParameterEnvelope,mul_pow,mul_pow,mul_pow] at hsq
    have htail : ((1+|s x|)^2)^2*Real.exp (-4*max (s x) 0)^2=replacementShell (s x) := by
      rw [← pow_mul,pow_two (Real.exp _),← Real.exp_add]
      unfold replacementShell
      congr 1
      congr 1
      ring
    have hb := gradientLiftWeightDirection_sq_bound hK R hR e he x v hv
    have hm := mul_le_mul hsq hb (sq_nonneg _)
      (by dsimp [liftedParameterEnvelope]; positivity)
    have henv : (liftedParameterEnvelopeConstant t)^2*
        Real.exp (4*max 1 (B x)/profileRatio t)^2*
          ((1+|s x|)^2)^2*Real.exp (-4*max (s x) 0)^2*
            (4*B x/(K:ℝ)) ≤ C*G x := by
      have hh := mul_le_mul_of_nonneg_right hexp
        (show 0 ≤ (liftedParameterEnvelopeConstant t)^2*replacementShell (s x)*(4*B x/(K:ℝ)) by
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (replacementShell_pos _).le)
            (div_nonneg (mul_nonneg (by norm_num) (gradientLiftWeight_pos R e x).le)
              (Nat.cast_nonneg K)))
      convert hh using 1
      · calc
          _ = Real.exp (4*max 1 (B x)/profileRatio t)^2*
            ((liftedParameterEnvelopeConstant t)^2*
              (((1+|s x|)^2)^2*Real.exp (-4*max (s x) 0)^2)*(4*B x/(K:ℝ))) := by ring
          _ = _ := by rw [htail]
      · dsimp [C,G]
        ring
    exact (show F x ≤ _ by simpa only [F,mul_pow] using hm).trans henv
  have hsm : Measurable s := by dsimp [s]; fun_prop
  have hpm := measurable_liftedProfileParameterDerivative t
    (fun x => ⟨B x,gradientLiftWeight_pos R e x⟩) s
    (continuous_gradientLiftWeight R e).measurable hsm
  have hdm : Measurable (fun x : Ambient (n+K) => gradientLiftWeightDirection R e he x v) := by
    unfold gradientLiftWeightDirection
    fun_prop
  have hFi : Integrable F (angularFrequencyMeasure (n+K)) :=
    hGi.mono' ((hpm.mul hdm).pow_const 2).aestronglyMeasurable <|
      Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hFG x
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  rw [integral_const_mul]
  have hm := mul_le_mul_of_nonneg_left hu.2 hC
  convert hm using 1; dsimp [liftedParameterDirectionConstant,C]; ring

end HighDimPolya

end
end

/-! ## The complete derivative of the shifted lifted symbol

These are derivatives of the function used in the trial operator,
not of a substitute mode. The branch boundary is explicitly excluded
only from the pointwise derivative statement; continuity holds there.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace Topology

lemma continuous_liftedProfile_joint (t : ℝ) :
    Continuous (fun q : {b : ℝ // 0 < b} × ℝ => liftedProfile t q.1 q.2) := by
  have he : (fun q : {b : ℝ // 0 < b} × ℝ => liftedProfile t q.1 q.2) =
      fun q => if q.1.val ≤ 1 then profile (t-q.2/q.1.val)
        else largeProfileArgument t (extendedLiftedParameter t q.1.val) q.2 := by
    funext q
    rw [liftedProfile_eq_piecewise]
    rfl
  rw [he]
  have hB : Continuous (fun q : {b : ℝ // 0 < b} × ℝ => q.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hu := (continuous_extendedLiftedParameter t).comp hB
  apply Continuous.if_le
    (continuous_profile.comp (continuous_const.sub
      (continuous_snd.div hB (fun q => q.1.property.ne'))))
    ((continuous_const.mul (continuous_profile.comp (hu.sub continuous_snd))).div
      (continuous_profile.comp hu) (fun q => (profile_pos _).ne'))
    hB continuous_const
  intro q hq
  change profile (t-q.2/q.1.val)=largeProfileArgument t
    (extendedLiftedParameter t q.1.val) q.2
  rw [hq,extendedLiftedParameter_eq t ⟨1,le_refl 1⟩,liftedParameter_one]
  unfold largeProfileArgument
  have hp := (profile_pos t).ne'
  field_simp

lemma continuous_liftedTrialSymbol {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    Continuous (liftedTrialSymbol E t R e r) := by
  exact (continuous_liftedProfile_joint t).comp
    (((continuous_gradientLiftWeight R e).subtype_mk
      (fun x => gradientLiftWeight_pos R e x)).prodMk
        (by fun_prop : Continuous (fun x : Ambient d => ‖x+r‖^2-E)))

def liftedTrialSymbolDirection {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r x v : Ambient (n+K)) : ℝ :=
  let B := ⟨gradientLiftWeight R e x,gradientLiftWeight_pos R e x⟩
  let s := ‖x+r‖^2-E
  liftedProfileParameterDerivative t B s*gradientLiftWeightDirection R e he x v+
    liftedProfileSlope t B s*(2*⟪x+r,v⟫_ℝ)

set_option maxHeartbeats 1500000 in
/-- The full actual derivative in ξ, including both B and s terms. -/
theorem hasDerivAt_liftedTrialSymbol_line {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r x v : Ambient (n+K))
    (hbranch : gradientLiftWeight R e x ≠ 1) :
    HasDerivAt (fun τ : ℝ => liftedTrialSymbol E t R e r (x+τ • v))
      (liftedTrialSymbolDirection E t R e he r x v) 0 := by
  let B := fun τ : ℝ => gradientLiftWeight R e (x+τ • v)
  let s := fun τ : ℝ => ‖x+τ • v+r‖^2-E
  let b := gradientLiftWeightDirection R e he x v
  let a := 2*⟪x+r,v⟫_ℝ
  have hB : HasDerivAt B b 0 := hasDerivAt_gradientLiftWeight_line R e he x v
  have hs : HasDerivAt s a 0 := by
    have h := (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x).add_const r
    convert h.norm_sq.sub_const E using 1 <;> simp [s,a]
  have hB0 : B 0=gradientLiftWeight R e x := by simp [B]
  have hs0 : s 0=‖x+r‖^2-E := by simp [s]
  by_cases hb : gradientLiftWeight R e x ≤ 1
  · have hlt : B 0 < 1 := hB0.trans_lt (lt_of_le_of_ne hb hbranch)
    have hev : ∀ᶠ τ in 𝓝 0,B τ ≤ 1 :=
      (hB.continuousAt.eventually (Iio_mem_nhds hlt)).mono fun τ hτ => hτ.le
    have hd := (hasDerivAt_profile (t-s 0/B 0)).comp 0
      ((hs.div hB (by rw [hB0]; exact (gradientLiftWeight_pos R e x).ne')).const_sub t)
    have heq : (fun τ : ℝ => liftedTrialSymbol E t R e r (x+τ • v)) =ᶠ[𝓝 0]
        (fun τ => profile (t-s τ/B τ)) := hev.mono fun τ hτ => by
      change liftedProfile t ⟨B τ,gradientLiftWeight_pos R e (x+τ • v)⟩ (s τ)=_
      rw [liftedProfile,dite_eq_left hτ]
      rfl
    have hd' := hd.congr_of_eventuallyEq heq
    convert hd' using 1
    unfold liftedTrialSymbolDirection liftedProfileParameterDerivative liftedProfileSlope
      smallLiftedProfileSlope
    dsimp only
    rw [ite_eq_left hb,ite_eq_left hb]
    simp only [hB0,hs0]
    dsimp only [b,a]
    have hp := (gradientLiftWeight_pos R e x).ne'
    field_simp
    ring
  · have hlt : 1 < B 0 := by rw [hB0]; exact lt_of_not_ge hb
    have hev : ∀ᶠ τ in 𝓝 0,1 < B τ := hB.continuousAt.eventually (Ioi_mem_nhds hlt)
    let u := fun τ => extendedLiftedParameter t (B τ)
    let D := profileReciprocalRatio t/profileReciprocalSlope (u 0)
    have hu : HasDerivAt u (D*b) 0 :=
      (hasDerivAt_extendedLiftedParameter t hlt).comp 0 hB
    have hd := (((hasDerivAt_profile (u 0-s 0)).comp 0 (hu.sub hs)).const_mul (profile t)).div
      ((hasDerivAt_profile (u 0)).comp 0 hu) (profile_pos _).ne'
    have heq : (fun τ : ℝ => liftedTrialSymbol E t R e r (x+τ • v)) =ᶠ[𝓝 0]
        (fun τ => profile t*profile (u τ-s τ)/profile (u τ)) := hev.mono fun τ hτ => by
      change liftedProfile t ⟨B τ,gradientLiftWeight_pos R e (x+τ • v)⟩ (s τ)=_
      rw [liftedProfile,dite_eq_right (not_le.mpr hτ)]
      unfold largeLiftedProfile u
      change profile t*profile (liftedParameter t ⟨B τ,hτ.le⟩-s τ)/
        profile (liftedParameter t ⟨B τ,hτ.le⟩)=
          profile t*profile (extendedLiftedParameter t (B τ)-s τ)/
            profile (extendedLiftedParameter t (B τ))
      rw [extendedLiftedParameter_eq t ⟨B τ,hτ.le⟩]
    have hd' := hd.congr_of_eventuallyEq heq
    convert hd' using 1
    unfold liftedTrialSymbolDirection liftedProfileParameterDerivative liftedProfileSlope
      extendedLargeLiftedProfileSlope largeProfileSlopeArgument
      largeProfileArgumentDerivative largeProfileArgument
    dsimp only
    rw [ite_eq_right hb,ite_eq_right hb]
    simp only [Function.comp_apply,hs0]
    dsimp only [u,D,b,a]
    simp only [Pi.sub_apply,hB0,hs0]
    have hp := (profile_pos (extendedLiftedParameter t (gradientLiftWeight R e x))).ne'
    field_simp
    ring

def liftedReplacementDirection {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r x v : Ambient (n+K)) : ℝ :=
  liftedTrialSymbolDirection E t R e he r x v+
    profileSlope (t-(‖x+r‖^2-E))*(2*⟪x+r,v⟫_ℝ)

/-- The derivative of the q_B-q_1 replacement, with its sign fixed. -/
theorem hasDerivAt_liftedReplacement_line {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r x v : Ambient (n+K))
    (hbranch : gradientLiftWeight R e x ≠ 1) :
    HasDerivAt (fun τ : ℝ => liftedTrialSymbol E t R e r (x+τ • v)-
      profile (t-(‖x+τ • v+r‖^2-E)))
      (liftedReplacementDirection E t R e he r x v) 0 := by
  have hs := ((((hasDerivAt_id (0:ℝ)).smul_const v).const_add x).add_const r).norm_sq.sub_const E
  simp only [id_eq,zero_smul,one_smul,add_zero] at hs
  have h := (hasDerivAt_liftedTrialSymbol_line E t R e he r x v hbranch).sub
    ((hasDerivAt_profile (t-(‖x+(0:ℝ) • v+r‖^2-E))).comp 0 (hs.const_sub t))
  convert h using 1
  · rfl
  · simp only [zero_smul,add_zero,liftedReplacementDirection]
    ring

end HighDimPolya

end
end

/-! ## The complete small directional integral

The B derivative and actual radial derivative are now consumed
together. The expression is the derivative of q_B-q_1 wherever B≠1;
the symbol remains continuous at B=1.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace

def liftedFullDirectionConstant (t : ℝ) : ℝ :=
  2*liftedParameterDirectionConstant t+8*liftedDirectionalReplacementConstant t

lemma liftedFullDirectionConstant_nonneg (t : ℝ) : 0 ≤ liftedFullDirectionConstant t :=
  add_nonneg (mul_nonneg (by norm_num) (liftedParameterDirectionConstant_nonneg t))
    (mul_nonneg (by norm_num) (liftedDirectionalReplacementConstant_nonneg t))

set_option maxHeartbeats 1500000 in
/-- The two contributions to the full directional replacement
have O(w/K) squared integral for every unit original Euclidean direction. -/
theorem liftedReplacementDirection_integral_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(8/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) (hv : ‖v‖ ≤ 1) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    Integrable (fun x => (liftedReplacementDirection p t R e he r x v)^2)
      (angularFrequencyMeasure (n+K)) ∧
    (∫ x,(liftedReplacementDirection p t R e he r x v)^2
      ∂angularFrequencyMeasure (n+K)) ≤
        radialWeylDensity (n+K)*liftedFullDirectionConstant t/(K:ℝ) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let B := fun x => gradientLiftWeight R e x
  let s := fun x : Ambient (n+K) => ‖x+r‖^2-p
  let P := fun x : Ambient (n+K) => liftedProfileParameterDerivative t
    ⟨B x,gradientLiftWeight_pos R e x⟩ (s x)*gradientLiftWeightDirection R e he x v
  let S := fun x : Ambient (n+K) => liftedProfileSlope t
    ⟨B x,gradientLiftWeight_pos R e x⟩ (s x)+profileSlope (t-s x)
  let J := fun x : Ambient (n+K) => ⟪x+r,v⟫_ℝ
  let H := fun x : Ambient (n+K) =>
    (‖liftedTrialSymbol p t R e r x-profile (t-s x)‖+‖S x‖)^2*(1+J x^2)
  let F := fun x : Ambient (n+K) => (liftedReplacementDirection p t R e he r x v)^2
  let G := fun x : Ambient (n+K) => 2*(P x)^2+8*H x
  have hscale' : 64 ≤ (K:ℝ)*profileRatio t := by
    have hh : 8*(8/profileRatio t) ≤ (K:ℝ) := by linarith only [hscale]
    rw [← mul_div_assoc] at hh
    have h := (div_le_iff₀ (profileRatio_pos t)).mp hh
    norm_num at h
    exact h
  have hpar := liftedTrialSymbol_parameter_direction_integral hn hK t R hR hscale hdim
    e he r v hr hv
  have hdir := liftedTrialSymbol_directional_replacement_integral_uniform hn hK
    t R hR hscale' hdim e he r v hr hv
  dsimp only at hpar hdir
  simp_rw [(hasDerivAt_liftedProfile t
    ⟨gradientLiftWeight R e _,gradientLiftWeight_pos R e _⟩ _).deriv] at hdir
  have hPi : Integrable (fun x => (P x)^2) (angularFrequencyMeasure (n+K)) := hpar.1
  have hHi : Integrable H (angularFrequencyMeasure (n+K)) := hdir.1
  have hGi : Integrable G (angularFrequencyMeasure (n+K)) :=
    (hPi.const_mul 2).add (hHi.const_mul 8)
  have hFG (x : Ambient (n+K)) : F x ≤ G x := by
    have hs : (S x)^2 ≤
        (‖liftedTrialSymbol p t R e r x-profile (t-s x)‖+‖S x‖)^2 := by
      have h := pow_le_pow_left₀ (norm_nonneg (S x))
        (show ‖S x‖ ≤ ‖liftedTrialSymbol p t R e r x-profile (t-s x)‖+‖S x‖ by
          linarith only [norm_nonneg (liftedTrialSymbol p t R e r x-profile (t-s x))]) 2
      simpa only [Real.norm_eq_abs,sq_abs] using h
    have hh := mul_le_mul hs
      (show J x^2 ≤ 1+J x^2 by linarith) (sq_nonneg _)
      (sq_nonneg (‖liftedTrialSymbol p t R e r x-profile (t-s x)‖+‖S x‖))
    have heq : liftedReplacementDirection p t R e he r x v=P x+S x*(2*J x) := by
      dsimp [liftedReplacementDirection,liftedTrialSymbolDirection,P,S,J,B,s]
      ring
    dsimp only [F]
    rw [heq]
    change (P x+S x*(2*J x))^2 ≤ 2*(P x)^2+8*H x
    change (S x)^2*J x^2 ≤ H x at hh
    nlinarith only [hh,sq_nonneg (P x-S x*(2*J x))]
  have hBm : Measurable B := (continuous_gradientLiftWeight R e).measurable
  have hsm : Measurable s := by dsimp [s]; fun_prop
  have hpm := measurable_liftedProfileParameterDerivative t
    (fun x => ⟨B x,gradientLiftWeight_pos R e x⟩) s hBm hsm
  have hdm : Measurable (fun x : Ambient (n+K) => gradientLiftWeightDirection R e he x v) := by
    unfold gradientLiftWeightDirection
    fun_prop
  have hSm : Measurable S :=
    (measurable_liftedProfileSlope t
      (fun x => ⟨B x,gradientLiftWeight_pos R e x⟩) s hBm hsm).add
        (continuous_profileSlope.measurable.comp (measurable_const.sub hsm))
  have hJm : Measurable J := by dsimp [J]; fun_prop
  have hFm : Measurable F := by
    have heq : F=fun x => (P x+S x*(2*J x))^2 := by
      funext x
      dsimp [F,liftedReplacementDirection,liftedTrialSymbolDirection,P,S,J,B,s]
      ring
    rw [heq]
    exact ((hpm.mul hdm).add (hSm.mul (measurable_const.mul hJm))).pow_const 2
  have hFi : Integrable F (angularFrequencyMeasure (n+K)) := hGi.mono'
    hFm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hFG x)
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  change (∫ x,2*(P x)^2+8*H x ∂angularFrequencyMeasure (n+K)) ≤ _
  rw [integral_add (hPi.const_mul _) (hHi.const_mul _),integral_const_mul,integral_const_mul]
  have hm := add_le_add (mul_le_mul_of_nonneg_left hpar.2 (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hdir.2 (by norm_num : (0:ℝ) ≤ 8))
  convert hm using 1; dsimp [liftedFullDirectionConstant]; ring

end HighDimPolya

end
end

/-! ## Integral of the derivative of the replacement function

The sole nonsmooth parameter locus B=1 is a null cylinder under the
actual measure-preserving coordinate chart. This connects the complete
directional expression to `deriv` of the shifted symbol.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter Metric
open scoped Real InnerProductSpace Topology

set_option maxHeartbeats 1500000 in
lemma gradientLiftWeight_ae_ne_one {n K : ℕ} (hK : 1 ≤ K)
    (R : ℝ) (hR : R^2=(K:ℝ)/2)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) :
    ∀ᵐ x ∂angularFrequencyMeasure (n+K),gradientLiftWeight R e x ≠ 1 := by
  let : NeZero K := ⟨by omega⟩
  let Q := retainedFrameSplit e he
  let T : Set (Ambient K × Ambient n) :=
    sphere (0 : Ambient K) (Real.sqrt ((K:ℝ)/2)) ×ˢ univ
  have hT : MeasurableSet T := isClosed_sphere.measurableSet.prod MeasurableSet.univ
  have hzero : (angularFrequencyMeasure K) (sphere (0 : Ambient K) (Real.sqrt ((K:ℝ)/2)))=0 := by
    rw [angularFrequencyMeasure,smul_apply]
    rw [Measure.addHaar_sphere volume]
    simp
  have hprod : ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) T=0 := by
    dsimp only [T]
    rw [Measure.prod_prod,hzero,zero_mul]
  have hQ := retainedFrameSplit_angular_measurePreserving e he
  have hpre : (angularFrequencyMeasure (n+K)) (Q ⁻¹' T)=0 :=
    (hQ.measure_preimage hT.nullMeasurableSet).trans hprod
  apply ae_iff.mpr
  apply measure_mono_null _ hpre
  intro x hx
  have hx1 : gradientLiftWeight R e x=1 := by
    change ¬ gradientLiftWeight R e x ≠ 1 at hx
    exact not_not.mp hx
  have hk0 : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hz : ‖(Q x).1‖^2=(K:ℝ)/2 := by
    rw [gradientLiftWeight_eq_frame R e he,hR] at hx1
    change 1/2+‖(Q x).1‖^2/(2*((K:ℝ)/2))=1 at hx1
    have hd : 2*((K:ℝ)/2)≠0 := by positivity
    field_simp at hx1
    nlinarith only [hx1]
  have hn : ‖(Q x).1‖=Real.sqrt ((K:ℝ)/2) := by
    have hs := Real.sq_sqrt (show 0 ≤ (K:ℝ)/2 by positivity)
    nlinarith only [hz,hs,norm_nonneg (Q x).1,Real.sqrt_nonneg ((K:ℝ)/2)]
  change (Q x).1 ∈ sphere (0 : Ambient K) (Real.sqrt ((K:ℝ)/2)) ∧ (Q x).2 ∈ univ
  exact ⟨by simpa only [mem_sphere,dist_zero_right] using hn,mem_univ _⟩

def actualLiftedReplacementDerivative {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (r x v : Ambient (n+K)) : ℝ :=
  deriv (fun τ : ℝ => liftedTrialSymbol E t R e r (x+τ • v)-
    profile (t-(‖x+τ • v+r‖^2-E))) 0

lemma actualLiftedReplacementDerivative_ae_eq {n K : ℕ} (hK : 1 ≤ K)
    (E t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K)) :
    (fun x => actualLiftedReplacementDerivative E t R e r x v) =ᵐ[angularFrequencyMeasure (n+K)]
      (fun x => liftedReplacementDirection E t R e he r x v) := by
  filter_upwards [gradientLiftWeight_ae_ne_one hK R hR e he] with x hx
  exact (hasDerivAt_liftedReplacement_line E t R e he r x v hx).deriv

set_option maxHeartbeats 1500000 in
/-- Small squared integral of the `deriv` in the original ξ
direction. All branch hypotheses have been discharged almost everywhere. -/
theorem actualLiftedReplacementDerivative_integral_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(8/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) (hv : ‖v‖ ≤ 1) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    Integrable (fun x => (actualLiftedReplacementDerivative p t R e r x v)^2)
      (angularFrequencyMeasure (n+K)) ∧
    (∫ x,(actualLiftedReplacementDerivative p t R e r x v)^2
      ∂angularFrequencyMeasure (n+K)) ≤
        radialWeylDensity (n+K)*liftedFullDirectionConstant t/(K:ℝ) := by
  dsimp only
  have h := liftedReplacementDirection_integral_uniform hn hK t R hR hscale hdim e he r v hr hv
  have heq := actualLiftedReplacementDerivative_ae_eq hK (((n+K:ℕ):ℝ)/2) t R hR e he r v
  have hsq := heq.fun_comp (fun z : ℝ => z^2)
  exact ⟨h.1.congr hsq.symm,(integral_congr_ae hsq).trans_le h.2⟩

end HighDimPolya

end
end
