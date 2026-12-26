/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Localization.Heat
public import HighDimPolya.Primary.Moments
import Mathlib.Tactic

/-! # Matrix derivatives and the corrected profile -/

/-! ## Real parameter derivatives of the complex lifted profile

The real parameter B and the complex radial offset vary independently.
The uniquely constructed t_B is retained on the large branch.
The joint curve theorem excludes B=1; no derivative at that corner is
assigned by convention.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def complexLargeProfileArgument (t u : ℝ) (s : ℂ) : ℂ :=
  (profile t:ℂ)*complexProfile ((u:ℂ)-s)/(profile u:ℂ)

def complexLargeProfileArgumentDerivative (t u : ℝ) (s : ℂ) : ℂ :=
  (profile t:ℂ)*complexProfileSlope ((u:ℂ)-s)/(profile u:ℂ)-
    complexLargeProfileArgument t u s*(profileSlope u:ℂ)/(profile u:ℂ)

lemma hasDerivAt_complexLargeProfileArgument (t u : ℝ) {s : ℂ}
    (hs : |s.im|<Real.pi/8) :
    HasDerivAt (fun v : ℝ => complexLargeProfileArgument t v s)
      (complexLargeProfileArgumentDerivative t u s) u := by
  have hz : |((u:ℂ)-s).im|<Real.pi/8 := by simpa using hs
  have hp := (((hasDerivAt_complexProfile hz).comp (u:ℂ)
    ((hasDerivAt_id (u:ℂ)).sub_const s)).comp_ofReal).const_mul (profile t:ℂ)
  convert! hp.div (hasDerivAt_profile u).ofReal_comp
    (Complex.ofReal_ne_zero.mpr (profile_pos u).ne') using 1
  unfold complexLargeProfileArgumentDerivative complexLargeProfileArgument
  dsimp only [Function.comp_apply,id_eq]
  have hq := Complex.ofReal_ne_zero.mpr (profile_pos u).ne'
  field_simp

lemma complexLargeProfileArgumentDerivative_norm (t u : ℝ) {s : ℂ}
    (hs : |s.im|≤Real.pi/12) :
    ‖complexLargeProfileArgumentDerivative t u s‖≤
      24*largeProfileArgument t u s.re := by
  have hz : |((u:ℂ)-s).im|≤Real.pi/12 := by simpa using hs
  have hX : ‖(profile t:ℂ)*complexProfileSlope ((u:ℂ)-s)/(profile u:ℂ)‖≤
      8*largeProfileArgument t u s.re := by
    rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos (profile_pos t),abs_of_pos (profile_pos u)]
    have h : ‖complexProfileSlope ((u:ℂ)-s)‖≤8*profile (u-s.re) := by
      have hh := complexProfileSlope_norm_le hz
      simp only [Complex.sub_re,Complex.ofReal_re] at hh
      linarith only [hh,profileSlope_le_four_profile (u-s.re)]
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (profile_pos t).le) (profile_pos u).le
    convert hh using 1; dsimp only [largeProfileArgument]; ring
  have hq : ‖complexLargeProfileArgument t u s‖≤4*largeProfileArgument t u s.re := by
    rw [complexLargeProfileArgument,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (profile_pos t),abs_of_pos (profile_pos u)]
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (complexProfile_norm_le_four hz) (profile_pos t).le)
      (profile_pos u).le
    convert hh using 1; dsimp only [largeProfileArgument];
      simp only [Complex.sub_re,Complex.ofReal_re]; ring
  have hY : ‖complexLargeProfileArgument t u s*(profileSlope u:ℂ)/(profile u:ℂ)‖≤
      16*largeProfileArgument t u s.re := by
    rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos (profileSlope_pos u),abs_of_pos (profile_pos u)]
    have hh := div_le_div_of_nonneg_right (mul_le_mul hq (profileSlope_le_four_profile u)
      (profileSlope_pos u).le (mul_nonneg (by norm_num)
        (largeProfileArgument_pos t u s.re).le)) (profile_pos u).le
    convert hh using 1
    field_simp [(profile_pos u).ne']
    ring
  -- The two summands have bounds 8q and 16q; retain their full sum.
  have hsum := norm_sub_le
    ((profile t:ℂ)*complexProfileSlope ((u:ℂ)-s)/(profile u:ℂ))
    (complexLargeProfileArgument t u s*(profileSlope u:ℂ)/(profile u:ℂ))
  unfold complexLargeProfileArgumentDerivative
  exact hsum.trans (by linarith only [hX,hY])

def complexLiftedProfileParameterDerivative (t : ℝ) (B : {b : ℝ // 0<b})
    (s : ℂ) : ℂ :=
  if B.val≤1 then complexProfileSlope ((t:ℂ)-s/(B.val:ℂ))*s/(B.val:ℂ)^2
  else complexLargeProfileArgumentDerivative t (extendedLiftedParameter t B.val) s*
    (profileReciprocalRatio t/profileReciprocalSlope (extendedLiftedParameter t B.val):ℝ)

set_option maxHeartbeats 800000 in
theorem hasDerivAt_complexLiftedProfile_curve (t : ℝ)
    (B : ℝ → ℝ) (s : ℝ → ℂ) (b : ℝ) (a : ℂ)
    (hpos : ∀ τ,0<B τ) (hB : HasDerivAt B b 0) (hs : HasDerivAt s a 0)
    (hbranch : B 0≠1) (hstrip : |(s 0).im|<Real.pi/8*min (B 0) 1) :
    HasDerivAt (fun τ => complexLiftedProfile t ⟨B τ,hpos τ⟩ (s τ))
      (complexLiftedProfileParameterDerivative t ⟨B 0,hpos 0⟩ (s 0)*(b:ℂ)+
        complexLiftedProfileSlope t ⟨B 0,hpos 0⟩ (s 0)*a) 0 := by
  by_cases hb : B 0≤1
  · have hlt : B 0<1 := lt_of_le_of_ne hb hbranch
    have hev : ∀ᶠ τ in 𝓝 0,B τ≤1 :=
      (hB.continuousAt.eventually (Iio_mem_nhds hlt)).mono fun τ hτ => hτ.le
    have hz := complex_lifted_small_argument_strip t ⟨B 0,hpos 0⟩ hstrip
    have hd := (hasDerivAt_complexProfile hz).scomp 0
      ((hs.div hB.ofReal_comp (Complex.ofReal_ne_zero.mpr (hpos 0).ne')).const_sub (t:ℂ))
    have heq : (fun τ => complexLiftedProfile t ⟨B τ,hpos τ⟩ (s τ)) =ᶠ[𝓝 0]
        (fun τ => complexProfile ((t:ℂ)-s τ/(B τ:ℂ))) :=
      hev.mono fun τ hτ => by
        change complexLiftedProfile t ⟨B τ,hpos τ⟩ (s τ)=
          complexProfile ((t:ℂ)-s τ/(B τ:ℂ))
        rw [complexLiftedProfile,dite_eq_left hτ]
    have hd' := hd.congr_of_eventuallyEq heq
    convert! hd' using 1
    unfold complexLiftedProfileParameterDerivative complexLiftedProfileSlope
    dsimp only
    rw [ite_eq_left hb,dite_eq_left hb]
    simp only [smul_eq_mul]
    have hp := Complex.ofReal_ne_zero.mpr (hpos 0).ne'
    field_simp
    ring
  · have hlt : 1<B 0 := lt_of_not_ge hb
    have hev : ∀ᶠ τ in 𝓝 0,1<B τ := hB.continuousAt.eventually (Ioi_mem_nhds hlt)
    let u := fun τ => extendedLiftedParameter t (B τ)
    let D := profileReciprocalRatio t/profileReciprocalSlope (u 0)
    have hu : HasDerivAt u (D*b) 0 :=
      (hasDerivAt_extendedLiftedParameter t hlt).comp 0 hB
    have hz := complex_lifted_large_argument_strip (u 0) ⟨B 0,hpos 0⟩ hstrip
    have hd := (((hasDerivAt_complexProfile hz).scomp 0 (hu.ofReal_comp.sub hs)).const_mul
      (profile t:ℂ)).div ((hasDerivAt_profile (u 0)).comp 0 hu).ofReal_comp
        (Complex.ofReal_ne_zero.mpr (profile_pos _).ne')
    have heq : (fun τ => complexLiftedProfile t ⟨B τ,hpos τ⟩ (s τ)) =ᶠ[𝓝 0]
        (fun τ => (profile t:ℂ)*complexProfile ((u τ:ℂ)-s τ)/(profile (u τ):ℂ)) :=
      hev.mono fun τ hτ => by
        change complexLiftedProfile t ⟨B τ,hpos τ⟩ (s τ)=
          (profile t:ℂ)*complexProfile ((u τ:ℂ)-s τ)/(profile (u τ):ℂ)
        rw [complexLiftedProfile,dite_eq_right (not_le.mpr hτ)]
        dsimp only [u]
        rw [extendedLiftedParameter_eq t ⟨B τ,hτ.le⟩]
    have hd' := hd.congr_of_eventuallyEq heq
    convert! hd' using 1
    unfold complexLiftedProfileParameterDerivative complexLiftedProfileSlope
      complexLargeProfileArgumentDerivative complexLargeProfileArgument
    dsimp only
    rw [ite_eq_right hb,dite_eq_right hb]
    rw [← extendedLiftedParameter_eq t ⟨B 0,hlt.le⟩]
    simp only [Function.comp_apply,Pi.sub_apply,smul_eq_mul,Complex.ofReal_mul]
    dsimp only [u,D]
    have hp := Complex.ofReal_ne_zero.mpr (profile_pos (extendedLiftedParameter t (B 0))).ne'
    field_simp
    ring

lemma complexLiftedProfileSlope_norm (t : ℝ) (B : {b : ℝ // 0<b})
    (hB : (1:ℝ)/2≤B.val) {s : ℂ}
    (hs : |s.im|≤Real.pi/12*min B.val 1) :
    ‖complexLiftedProfileSlope t B s‖≤16*liftedProfile t B s.re := by
  by_cases hb : B.val≤1
  · have hz := (complex_lifted_argument_narrow_strip t B hs).1
    have hq : ‖complexProfileSlope ((t:ℂ)-s/(B.val:ℂ))‖≤
        8*profile (t-s.re/B.val) := by
      have hh := complexProfileSlope_norm_le hz
      simp only [Complex.sub_re,Complex.ofReal_re,Complex.div_ofReal_re] at hh
      linarith only [hh,profileSlope_le_four_profile (t-s.re/B.val)]
    rw [complexLiftedProfileSlope,dite_eq_left hb,norm_div,norm_neg,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos B.property,
      liftedProfile,dite_eq_left hb]
    change ‖complexProfileSlope ((t:ℂ)-s/(B.val:ℂ))‖/B.val≤
      16*profile (t-s.re/B.val)
    apply (div_le_iff₀ B.property).mpr
    have hm := mul_le_mul_of_nonneg_left hB (mul_nonneg (by norm_num : (0:ℝ)≤16)
      (profile_pos (t-s.re/B.val)).le)
    nlinarith only [hq,hm]
  · let C : {b : ℝ // 1≤b} := ⟨B.val,(lt_of_not_ge hb).le⟩
    have hz := (complex_lifted_argument_narrow_strip (liftedParameter t C) B hs).2
    have hq : ‖complexProfileSlope ((liftedParameter t C:ℂ)-s)‖≤
        8*profile (liftedParameter t C-s.re) := by
      have hh := complexProfileSlope_norm_le hz
      simp only [Complex.sub_re,Complex.ofReal_re] at hh
      linarith only [hh,profileSlope_le_four_profile (liftedParameter t C-s.re)]
    rw [complexLiftedProfileSlope,dite_eq_right hb,liftedProfile,dite_eq_right hb]
    simp only [norm_div,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (profile_pos _)]
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq (profile_pos t).le) (profile_pos (liftedParameter t C)).le
    have hpos := (largeLiftedProfile_pos t C s.re).le
    have hh' : profile t*‖complexProfileSlope ((liftedParameter t C:ℂ)-s)‖/
        profile (liftedParameter t C)≤8*largeLiftedProfile t C s.re := by
      convert hh using 1; dsimp only [largeLiftedProfile]; ring
    exact hh'.trans (by linarith only [hpos])

lemma complexLiftedProfileParameterDerivative_norm (t : ℝ) (B : {b : ℝ // 0<b})
    (hB : (1:ℝ)/2≤B.val) {s : ℂ}
    (hs : |s.im|≤Real.pi/12*min B.val 1) :
    ‖complexLiftedProfileParameterDerivative t B s‖≤
      (32*‖s‖+24*liftedParameterLipschitzConstant t)*liftedProfile t B s.re := by
  by_cases hb : B.val≤1
  · have hz := (complex_lifted_argument_narrow_strip t B hs).1
    have hq : ‖complexProfileSlope ((t:ℂ)-s/(B.val:ℂ))‖≤
        8*profile (t-s.re/B.val) := by
      have hh := complexProfileSlope_norm_le hz
      simp only [Complex.sub_re,Complex.ofReal_re,Complex.div_ofReal_re] at hh
      linarith only [hh,profileSlope_le_four_profile (t-s.re/B.val)]
    have hh : ‖complexProfileSlope ((t:ℂ)-s/(B.val:ℂ))*s/(B.val:ℂ)^2‖≤
        32*‖s‖*profile (t-s.re/B.val) := by
      rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos B.property]
      apply (div_le_iff₀ (sq_pos_of_pos B.property)).mpr
      have hm := mul_le_mul_of_nonneg_right hq (norm_nonneg s)
      have hsq : 1/4≤B.val^2 := by nlinarith only [hB]
      have hn := mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤32) (norm_nonneg s))
          (profile_pos (t-s.re/B.val)).le)
      nlinarith only [hm,hn]
    rw [complexLiftedProfileParameterDerivative,ite_eq_left hb,
      liftedProfile,dite_eq_left hb]
    dsimp only [smallLiftedProfile]
    exact hh.trans (by
      nlinarith only [mul_nonneg (liftedParameterLipschitzConstant_pos t).le
        (profile_pos (t-s.re/B.val)).le])
  · have hb' : 1<B.val := lt_of_not_ge hb
    let u := extendedLiftedParameter t B.val
    have hsim : |s.im|≤Real.pi/12 := by
      simpa only [min_eq_right hb'.le,mul_one] using hs
    have hu := liftedParameter_derivative_bound t hb'
    rw [complexLiftedProfileParameterDerivative,ite_eq_right hb,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu.1]
    have hh := mul_le_mul (complexLargeProfileArgumentDerivative_norm t u hsim)
      hu.2 hu.1.le (mul_nonneg (by norm_num) (largeProfileArgument_pos t u s.re).le)
    have he : liftedProfile t B s.re=largeProfileArgument t u s.re := by
      rw [liftedProfile,dite_eq_right hb]
      dsimp only [largeLiftedProfile,largeProfileArgument,u]
      rw [extendedLiftedParameter_eq t ⟨B.val,hb'.le⟩]
    rw [he]
    change ‖complexLargeProfileArgumentDerivative t u s‖*
      (profileReciprocalRatio t/profileReciprocalSlope u)≤_
    exact hh.trans (by
      nlinarith only [mul_nonneg (norm_nonneg s) (largeProfileArgument_pos t u s.re).le])

lemma measurable_complexLiftedProfileParameterDerivative {Y : Type*}
    [MeasurableSpace Y] (t : ℝ) (B : Y → {b : ℝ // 0<b}) (s : Y → ℂ)
    (hB : Measurable (fun x => (B x).val)) (hs : Measurable s) :
    Measurable (fun x => complexLiftedProfileParameterDerivative t (B x) (s x)) := by
  have hBc := Complex.continuous_ofReal.measurable.comp hB
  have hu := (measurable_extendedLiftedParameter t).comp hB
  have huc := Complex.continuous_ofReal.measurable.comp hu
  have hp := Complex.continuous_ofReal.measurable.comp (continuous_profile.measurable.comp hu)
  have ha := measurable_complexProfile.comp (huc.sub hs)
  have hv := measurable_complexProfileSlope.comp (huc.sub hs)
  have hf := Complex.continuous_ofReal.measurable.comp (continuous_profileSlope.measurable.comp hu)
  have hD : Measurable (fun x => (profileReciprocalRatio t/
      profileReciprocalSlope (extendedLiftedParameter t (B x).val):ℝ)) := by
    unfold profileReciprocalSlope
    have he : Measurable (fun x => Real.exp (4*extendedLiftedParameter t (B x).val)) :=
      Real.continuous_exp.measurable.comp ((measurable_const (a := (4:ℝ))).mul hu)
    exact measurable_const.div (measurable_const.sub
      ((Real.measurable_log.comp (measurable_const.add he)).div he))
  unfold complexLiftedProfileParameterDerivative complexLargeProfileArgumentDerivative
    complexLargeProfileArgument
  exact (((measurable_complexProfileSlope.comp (measurable_const.sub (hs.div hBc))).mul
    hs).div (hBc.pow_const 2)).ite (measurableSet_le hB measurable_const)
      ((((measurable_const.mul hv).div hp).sub
        ((((measurable_const.mul ha).div hp).mul hf).div hp)).mul
          (Complex.continuous_ofReal.measurable.comp hD))

end HighDimPolya

end
end

/-! ## Chain rule for the two lifted profile branches

Both scalar arguments vary along the same curve. The value at the branch
boundary is continuous; the derivative statement excludes that boundary.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem hasDerivAt_liftedProfile_curve (t : ℝ) (B s : ℝ → ℝ) (b a : ℝ)
    (hpos : ∀ τ, 0 < B τ) (hB : HasDerivAt B b 0) (hs : HasDerivAt s a 0)
    (hbranch : B 0 ≠ 1) :
    HasDerivAt (fun τ => liftedProfile t ⟨B τ,hpos τ⟩ (s τ))
      (liftedProfileParameterDerivative t ⟨B 0,hpos 0⟩ (s 0)*b+
        liftedProfileSlope t ⟨B 0,hpos 0⟩ (s 0)*a) 0 := by
  by_cases hb : B 0 ≤ 1
  · have hlt : B 0 < 1 := lt_of_le_of_ne hb hbranch
    have hev : ∀ᶠ τ in 𝓝 0,B τ ≤ 1 :=
      (hB.continuousAt.eventually (Iio_mem_nhds hlt)).mono fun τ hτ => hτ.le
    have hd := (hasDerivAt_profile (t-s 0/B 0)).comp 0
      ((hs.div hB (hpos 0).ne').const_sub t)
    have heq : (fun τ => liftedProfile t ⟨B τ,hpos τ⟩ (s τ)) =ᶠ[𝓝 0]
        (fun τ => profile (t-s τ/B τ)) := hev.mono fun τ hτ => by
      change liftedProfile t ⟨B τ,hpos τ⟩ (s τ)=profile (t-s τ/B τ)
      rw [liftedProfile,dite_eq_left hτ]
      rfl
    have hd' := hd.congr_of_eventuallyEq heq
    convert hd' using 1
    unfold liftedProfileParameterDerivative liftedProfileSlope smallLiftedProfileSlope
    dsimp only
    rw [ite_eq_left hb,ite_eq_left hb]
    have hp := (hpos 0).ne'
    field_simp
    ring
  · have hlt : 1 < B 0 := lt_of_not_ge hb
    have hev : ∀ᶠ τ in 𝓝 0,1 < B τ :=
      hB.continuousAt.eventually (Ioi_mem_nhds hlt)
    let u := fun τ => extendedLiftedParameter t (B τ)
    let D := profileReciprocalRatio t/profileReciprocalSlope (u 0)
    have hu : HasDerivAt u (D*b) 0 :=
      (hasDerivAt_extendedLiftedParameter t hlt).comp 0 hB
    have hd := (((hasDerivAt_profile (u 0-s 0)).comp 0 (hu.sub hs)).const_mul
      (profile t)).div ((hasDerivAt_profile (u 0)).comp 0 hu) (profile_pos _).ne'
    have heq : (fun τ => liftedProfile t ⟨B τ,hpos τ⟩ (s τ)) =ᶠ[𝓝 0]
        (fun τ => profile t*profile (u τ-s τ)/profile (u τ)) :=
      hev.mono fun τ hτ => by
        change liftedProfile t ⟨B τ,hpos τ⟩ (s τ)=
          profile t*profile (u τ-s τ)/profile (u τ)
        rw [liftedProfile,dite_eq_right (not_le.mpr hτ)]
        unfold largeLiftedProfile u
        rw [extendedLiftedParameter_eq t ⟨B τ,hτ.le⟩]
    have hd' := hd.congr_of_eventuallyEq heq
    convert hd' using 1
    unfold liftedProfileParameterDerivative liftedProfileSlope
      extendedLargeLiftedProfileSlope largeProfileSlopeArgument
      largeProfileArgumentDerivative largeProfileArgument
    dsimp only
    rw [ite_eq_right hb,ite_eq_right hb]
    dsimp only [Function.comp_apply,Pi.sub_apply]
    dsimp only [u,D]
    have hp := (profile_pos (extendedLiftedParameter t (B 0))).ne'
    field_simp
    ring

end HighDimPolya

end
end

/-! ## Primary symbol derivatives and their fourth mass

The derivative includes the parameter and radial terms. The coordinate
formula is identified with the derivative of the ambient symbol,
and the preceding actual profile mass estimates are consumed below.
The multiplier's real base translation is zero in this module.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter Metric
open scoped Real ENNReal InnerProductSpace Topology Classical
set_option backward.isDefEq.respectTransparency false

lemma primary_gradientLiftWeight_eq {n J K : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (ξ : Ambient (n+((J+1)+K))) :
    gradientLiftWeight (Real.sqrt ((K:ℝ)/2)) (fun i => e (Fin.natAdd (J+1) i)) ξ =
      1/2+‖(primarySupportFrame e he ξ).1.1‖^2/(K:ℝ) := by
  exact congrArg Subtype.val (primaryPowerLift_eq_actual hK e he ξ).symm

def primarySymbolDirection {n J K : ℕ} (E t : ℝ)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (ξ v : Ambient (n+((J+1)+K))) : ℝ :=
  let B := ⟨gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
    (fun i => e (Fin.natAdd (J+1) i)) ξ,gradientLiftWeight_pos _ _ ξ⟩
  let s := ‖ξ‖^2-E
  liftedProfileParameterDerivative t B s*
    (2*⟪(primarySupportFrame e he ξ).1.1,(primarySupportFrame e he v).1.1⟫_ℝ/(K:ℝ))+
      liftedProfileSlope t B s*(2*⟪ξ,v⟫_ℝ)

lemma hasDerivAt_primarySymbol_line {n J K : ℕ} (hK : 1≤K) (E t : ℝ)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (ξ v : Ambient (n+((J+1)+K)))
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ≠1) :
    HasDerivAt (fun τ : ℝ => liftedTrialSymbol E t (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) 0 (ξ+τ • v))
        (primarySymbolDirection E t e he ξ v) 0 := by
  let Q := primarySupportFrame e he
  let B := fun τ : ℝ => gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
    (fun i => e (Fin.natAdd (J+1) i)) (ξ+τ • v)
  let s := fun τ : ℝ => ‖ξ+τ • v‖^2-E
  have hB : HasDerivAt B (2*⟪(Q ξ).1.1,(Q v).1.1⟫_ℝ/(K:ℝ)) 0 := by
    have h := (((hasDerivAt_id (0:ℝ)).smul_const (Q v).1.1).const_add
      (Q ξ).1.1).norm_sq.div_const (K:ℝ) |>.const_add (1/2)
    convert h using 1
    · funext τ
      dsimp only [B]
      rw [primary_gradientLiftWeight_eq hK e he]
      simp only [Q,map_add,map_smul,Prod.fst_add]
      rfl
    · simp
  have hs : HasDerivAt s (2*⟪ξ,v⟫_ℝ) 0 := by
    convert ((((hasDerivAt_id (0:ℝ)).smul_const v).const_add ξ).norm_sq.sub_const E)
      using 1 <;> simp [s]
  have hh := hasDerivAt_liftedProfile_curve t B s
    (2*⟪(Q ξ).1.1,(Q v).1.1⟫_ℝ/(K:ℝ)) (2*⟪ξ,v⟫_ℝ)
    (fun τ => gradientLiftWeight_pos _ _ _) hB hs (by simpa [B] using hbranch)
  simpa only [B,s,primarySymbolDirection,liftedTrialSymbol,Q,zero_smul,add_zero] using hh

lemma measurable_primarySymbolDirection {n J K : ℕ} (E t : ℝ)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (v : Ambient (n+((J+1)+K))) :
    Measurable (fun ξ => primarySymbolDirection E t e he ξ v) := by
  let B := fun ξ : Ambient (n+((J+1)+K)) => gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
    (fun i => e (Fin.natAdd (J+1) i)) ξ
  let s := fun ξ : Ambient (n+((J+1)+K)) => ‖ξ‖^2-E
  have hB : Measurable B := (continuous_gradientLiftWeight _ _).measurable
  have hs : Measurable s := by dsimp [s]; fun_prop
  have hb : Measurable (fun ξ : Ambient (n+((J+1)+K)) =>
      2*⟪(primarySupportFrame e he ξ).1.1,(primarySupportFrame e he v).1.1⟫_ℝ/(K:ℝ)) :=
    (by fun_prop : Continuous _).measurable
  have ha : Measurable (fun ξ : Ambient (n+((J+1)+K)) => 2*⟪ξ,v⟫_ℝ) :=
    (by fun_prop : Continuous _).measurable
  exact ((measurable_liftedProfileParameterDerivative t
    (fun ξ => ⟨B ξ,gradientLiftWeight_pos _ _ ξ⟩) s hB hs).mul hb).add
      ((measurable_liftedProfileSlope t
        (fun ξ => ⟨B ξ,gradientLiftWeight_pos _ _ ξ⟩) s hB hs).mul ha)

lemma primary_parameter_direction_norm {n J K : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (ξ v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    ‖2*⟪(primarySupportFrame e he ξ).1.1,(primarySupportFrame e he v).1.1⟫_ℝ/(K:ℝ)‖ ≤
      2*(1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
        (fun i => e (Fin.natAdd (J+1) i)) ξ) := by
  let z := (primarySupportFrame e he ξ).1.1
  let w := (primarySupportFrame e he v).1.1
  have hw : ‖w‖≤1 := (primarySupportFrame_component_norms e he v).1.trans hv
  have hi : |⟪z,w⟫_ℝ|≤‖z‖ :=
    (abs_real_inner_le_norm z w).trans (mul_le_of_le_one_right (norm_nonneg z) hw)
  have hk0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hk1 : (1:ℝ)≤K := by exact_mod_cast hK
  rw [norm_div,norm_mul,show ‖(2:ℝ)‖=2 by norm_num,Real.norm_eq_abs,
    Real.norm_of_nonneg (Nat.cast_nonneg K),primary_gradientLiftWeight_eq hK e he]
  apply (div_le_iff₀ hk0).mpr
  have hz : ‖z‖≤(3/2:ℝ)*(K:ℝ)+‖z‖^2 := by
    nlinarith only [sq_nonneg (‖z‖-1/2),hk1]
  have hh := mul_le_mul_of_nonneg_left (hi.trans hz) (by norm_num : (0:ℝ)≤2)
  convert hh using 1; dsimp only [z,w]; field_simp; ring

def primarySymbolParameterConstant (t : ℝ) : ℝ := 2*(16+4*liftedParameterLipschitzConstant t)

lemma primarySymbolParameterConstant_nonneg (t : ℝ) :
    0≤primarySymbolParameterConstant t := by
  dsimp [primarySymbolParameterConstant]
  have h := (liftedParameterLipschitzConstant_pos t).le
  positivity

lemma primarySymbolDirection_fourth_pointwise {n J K : ℕ} (hK : 1≤K) (E t : ℝ)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (ξ v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let B := gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ
    let s := ‖ξ‖^2-E
    let q := liftedTrialSymbol E t (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) 0 ξ
    ‖primarySymbolDirection E t e he ξ v‖^4 ≤
      8*(primarySymbolParameterConstant t^4*((1+B)^4*(1+|s|)^4*q^4)+
        16^4*(q^4*⟪ξ,v⟫_ℝ^4)) := by
  dsimp only
  let B : {b : ℝ // 0<b} := ⟨gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
    (fun i => e (Fin.natAdd (J+1) i)) ξ,gradientLiftWeight_pos _ _ ξ⟩
  let s := ‖ξ‖^2-E
  let b := 2*⟪(primarySupportFrame e he ξ).1.1,(primarySupportFrame e he v).1.1⟫_ℝ/(K:ℝ)
  let q := liftedProfile t B s
  have hq : 0≤q := (liftedProfile_pos t B s).le
  have hB := gradientLiftWeight_half_le (Real.sqrt ((K:ℝ)/2))
    (fun i => e (Fin.natAdd (J+1) i)) ξ
  have hparam := liftedProfileParameterDerivative_norm t B hB s
  have hb := primary_parameter_direction_norm hK e he ξ v hv
  have hc : 16*|s|+4*liftedParameterLipschitzConstant t ≤
      (16+4*liftedParameterLipschitzConstant t)*(1+|s|) := by
    nlinarith only [mul_nonneg (liftedParameterLipschitzConstant_pos t).le (abs_nonneg s)]
  have hP : ‖liftedProfileParameterDerivative t B s*b‖ ≤
      primarySymbolParameterConstant t*(1+B.val)*(1+|s|)*q := by
    rw [norm_mul]
    have hm := mul_le_mul (hparam.trans (mul_le_mul_of_nonneg_right hc hq)) hb
      (norm_nonneg _) (by
        exact mul_nonneg (mul_nonneg (by linarith [(liftedParameterLipschitzConstant_pos t).le])
          (by positivity)) hq)
    convert hm using 1; dsimp only [primarySymbolParameterConstant,b]; ring
  have hS : ‖liftedProfileSlope t B s*(2*⟪ξ,v⟫_ℝ)‖≤16*q*|⟪ξ,v⟫_ℝ| := by
    rw [norm_mul,norm_mul,show ‖(2:ℝ)‖=2 by norm_num,Real.norm_eq_abs]
    have hh := liftedProfile_s_derivative_norm t B hB s
    rw [(hasDerivAt_liftedProfile t B s).deriv] at hh
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0≤2*|⟪ξ,v⟫_ℝ|)).trans_eq (by ring)
  have hP4 := pow_le_pow_left₀ (norm_nonneg _) hP 4
  have hS4 := pow_le_pow_left₀ (norm_nonneg _) hS 4
  rw [mul_pow,mul_pow,← abs_pow,abs_of_nonneg (by positivity : 0≤⟪ξ,v⟫_ℝ^4)] at hS4
  have hadd := real_add_fourth_le (liftedProfileParameterDerivative t B s*b)
    (liftedProfileSlope t B s*(2*⟪ξ,v⟫_ℝ))
  have hnorm4 (x : ℝ) : ‖x‖^4=x^4 := by rw [Real.norm_eq_abs,← abs_pow,abs_of_nonneg (by positivity)]
  rw [hnorm4] at hP4 hS4 ⊢
  have hh := hadd.trans (mul_le_mul_of_nonneg_left (add_le_add hP4 hS4)
    (by norm_num : (0:ℝ)≤8))
  convert hh using 1 <;> dsimp only [primarySymbolDirection,B,s,b,q,liftedTrialSymbol]
  simp only [add_zero]
  ring

def primarySymbolFourthMassConstant (t : ℝ) (M N : ℕ) : ℝ :=
  8*(primarySymbolParameterConstant t^4*primaryPowerMassConstant t (M+4) (N+4) 4+
    16^4*primaryFullDirectionalMassConstant t M N 4)

lemma primarySymbolFourthMassConstant_nonneg (t : ℝ) (M N : ℕ) :
    0≤primarySymbolFourthMassConstant t M N := by
  unfold primarySymbolFourthMassConstant
  exact mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg (by positivity) (primaryPowerMassConstant_nonneg _ _ _ _))
    (mul_nonneg (by positivity) (primaryFullDirectionalMassConstant_nonneg _ _ _ _)))

set_option maxHeartbeats 1200000 in
/-- The complete parameter-plus-radius derivative has a uniform fourth
mass on the primary band. All mass bounds used here are proved. -/
theorem primarySymbolDirection_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1))
    (hr : |r (Fin.last J)|≤1/1000) (hrnorm : ‖r‖≤1)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let B := fun ξ => gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ
    Integrable (fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ r then
        (1+B ξ)^M*(1+|‖ξ‖^2-p|)^N*‖primarySymbolDirection p t e he ξ v‖^4
      else 0) (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ : Ambient (n+((J+1)+K)),
      if (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ r then
        (1+B ξ)^M*(1+|‖ξ‖^2-p|)^N*‖primarySymbolDirection p t e he ξ v‖^4
      else 0 ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
        radialWeylDensity (n+((J+1)+K))*primarySymbolFourthMassConstant t M N*
          Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
  let B := fun ξ : Ambient (n+((J+1)+K)) => gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
    (fun i => e (Fin.natAdd (J+1) i)) ξ
  let s := fun ξ : Ambient (n+((J+1)+K)) => ‖ξ‖^2-p
  let q := liftedTrialSymbol p t (Real.sqrt ((K:ℝ)/2))
    (fun i => e (Fin.natAdd (J+1) i)) 0
  let S := primaryBandBox J m σ r
  let F := fun ξ : Ambient (n+((J+1)+K)) =>
    if (primarySupportFrame e he ξ).1.2∈S then
      (1+B ξ)^M*(1+|s ξ|)^N*‖primarySymbolDirection p t e he ξ v‖^4 else 0
  let A := fun ξ : Ambient (n+((J+1)+K)) =>
    if (primarySupportFrame e he ξ).1.2∈S then
      (1+B ξ)^(M+4)*(1+|s ξ|)^(N+4)*q ξ^4 else 0
  let Z := fun ξ : Ambient (n+((J+1)+K)) =>
    if (primarySupportFrame e he ξ).1.2∈S then
      (1+B ξ)^M*(1+|s ξ|)^N*q ξ^4*⟪ξ,v⟫_ℝ^4 else 0
  let C := primarySymbolParameterConstant t^4
  let G := fun ξ => 8*(C*A ξ+16^4*Z ξ)
  let w := radialWeylDensity (n+((J+1)+K))
  let D := Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)
  have hBpos (ξ : Ambient (n+((J+1)+K))) : 0<B ξ := gradientLiftWeight_pos _ _ ξ
  have hscaleA : 8*((((M+4:ℕ):ℝ))+4*(4:ℝ)/profileRatio t)≤K := by
    simpa only [show (4:ℝ)*4=16 by norm_num] using hscale
  have hscaleZ : 8*((((M+2:ℕ):ℝ))+4*(4:ℝ)/profileRatio t)≤K := by
    push_cast at hscale ⊢
    linarith only [hscale]
  have hS : MeasurableSet S := measurableSet_euclideanBox _ _
  have hAi : Integrable A (angularFrequencyMeasure (n+((J+1)+K))) :=
    primary_frame_profile_indicator_integrable hK e he p t (M+4) (N+4)
      (by norm_num : 1≤4) hscaleA hS
  have hZmass := primary_frame_band_actual_full_fourth_mass (m := m) hn hK e he t M N
    (by norm_num : 1≤4) hscaleZ hdim hretain hσ r hr hrnorm v
  have hZi : Integrable Z (angularFrequencyMeasure (n+((J+1)+K))) := hZmass.1
  have hGi : Integrable G (angularFrequencyMeasure (n+((J+1)+K))) :=
    ((hAi.const_mul C).add (hZi.const_mul (16^4:ℝ))).const_mul 8
  have hF0 (ξ : Ambient (n+((J+1)+K))) : 0≤F ξ := by
    dsimp only [F]
    split
    · exact mul_nonneg (mul_nonneg
        (pow_nonneg (by linarith [hBpos ξ]) M) (by positivity))
        (by positivity)
    · exact le_rfl
  have hFG (ξ : Ambient (n+((J+1)+K))) : F ξ≤G ξ := by
    dsimp only [F,G,A,Z]
    split
    · have hh := mul_le_mul_of_nonneg_left
        (primarySymbolDirection_fourth_pointwise hK p t e he ξ v hv)
        (show 0≤(1+B ξ)^M*(1+|s ξ|)^N from mul_nonneg
          (pow_nonneg (by linarith [hBpos ξ]) M) (by positivity))
      convert hh using 1; dsimp only [C,B,s,q]; rw [pow_add,pow_add]; ring
    · simp
  have hFm : Measurable F := by
    have hW : Measurable (fun ξ : Ambient (n+((J+1)+K)) => (1+B ξ)^M*(1+|s ξ|)^N) := by
      have hBc : Continuous B := continuous_gradientLiftWeight _ _
      have hsc : Continuous s := by dsimp [s]; fun_prop
      exact (((continuous_const.add hBc).pow M).mul
        ((continuous_const.add hsc.abs).pow N)).measurable
    exact (hW.mul ((measurable_primarySymbolDirection p t e he v).norm.pow_const 4)).ite
      (hS.preimage (by fun_prop : Measurable
        (fun ξ : Ambient (n+((J+1)+K)) => (primarySupportFrame e he ξ).1.2))) measurable_const
  have hFi : Integrable F (angularFrequencyMeasure (n+((J+1)+K))) :=
    hGi.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (hF0 ξ)]
      exact hFG ξ)
  have hcmp := integral_mono hFi hGi hFG
  have hsum := integral_add (hAi.const_mul C) (hZi.const_mul (16^4:ℝ))
  dsimp only [G] at hcmp
  rw [integral_const_mul,hsum,integral_const_mul,integral_const_mul] at hcmp
  have hAmass := primary_frame_band_profile_mass (m := m) hn hK e he t (M+4) (N+4)
    (by norm_num : 1≤4) hscaleA hdim hretain hσ r hr
  have hfast : Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2)≤D := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hAfin : (∫ ξ,A ξ ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      w*primaryPowerMassConstant t (M+4) (N+4) 4*D :=
    hAmass.trans (mul_le_mul_of_nonneg_left hfast
      (mul_nonneg (radialWeylDensity_pos (by omega)).le (primaryPowerMassConstant_nonneg _ _ _ _)))
  have hZfin : (∫ ξ,Z ξ ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      w*primaryFullDirectionalMassConstant t M N 4*D := by
    apply hZmass.2.trans
    have hnv : ‖v‖^4≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 4
    have hw : 0≤w := (radialWeylDensity_pos (by omega : 0<n+((J+1)+K))).le
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnv hw)
      (primaryFullDirectionalMassConstant_nonneg t M N 4)) (Real.exp_pos (-(J:ℝ)/8-(m:ℝ)^2/4)).le
    simpa only [mul_one] using hh
  refine ⟨hFi,hcmp.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hAfin (by dsimp [C]; positivity))
    (mul_le_mul_of_nonneg_left hZfin (by norm_num : (0:ℝ)≤16^4)))
      (by norm_num : (0:ℝ)≤8)).trans_eq ?_)⟩
  dsimp only [w,D,C,primarySymbolFourthMassConstant]
  ring

set_option maxHeartbeats 800000 in
lemma primary_gradientLiftWeight_ae_ne_one {n J K : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e) :
    ∀ᵐ ξ ∂angularFrequencyMeasure (n+((J+1)+K)),
      gradientLiftWeight (Real.sqrt ((K:ℝ)/2)) (fun i => e (Fin.natAdd (J+1) i)) ξ≠1 := by
  let : NeZero K := ⟨by omega⟩
  let Q := primarySupportFrame e he
  let T : Set ((Ambient K × Ambient (J+1)) × Ambient n) :=
    (sphere (0 : Ambient K) (Real.sqrt ((K:ℝ)/2)) ×ˢ univ) ×ˢ univ
  have hT : MeasurableSet T := (isClosed_sphere.measurableSet.prod MeasurableSet.univ).prod
    MeasurableSet.univ
  have hzero : angularFrequencyMeasure K (sphere (0 : Ambient K) (Real.sqrt ((K:ℝ)/2)))=0 := by
    rw [angularFrequencyMeasure,smul_apply,Measure.addHaar_sphere volume]
    simp
  have hprod : (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
      (angularFrequencyMeasure n)) T=0 := by
    dsimp only [T]
    rw [Measure.prod_prod,Measure.prod_prod,hzero,zero_mul,zero_mul]
  have hpre : angularFrequencyMeasure (n+((J+1)+K)) (Q ⁻¹' T)=0 :=
    ((primarySupportFrame_measurePreserving e he).measure_preimage hT.nullMeasurableSet).trans hprod
  apply ae_iff.mpr
  apply measure_mono_null _ hpre
  intro ξ hξ
  have hξ1 : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ=1 := not_not.mp hξ
  rw [primary_gradientLiftWeight_eq hK e he] at hξ1
  have hk0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hz : ‖(Q ξ).1.1‖^2=(K:ℝ)/2 := by
    change 1/2+‖(Q ξ).1.1‖^2/(K:ℝ)=1 at hξ1
    field_simp at hξ1
    nlinarith only [hξ1]
  have hn : ‖(Q ξ).1.1‖=Real.sqrt ((K:ℝ)/2) := by
    nlinarith only [hz,Real.sq_sqrt (show 0≤(K:ℝ)/2 by positivity),
      norm_nonneg (Q ξ).1.1,Real.sqrt_nonneg ((K:ℝ)/2)]
  exact ⟨⟨by simpa only [mem_sphere,dist_zero_right] using hn,mem_univ _⟩,mem_univ _⟩

set_option maxHeartbeats 1200000 in
/-- The derivative of the original symbol, with the branch
exclusion discharged almost everywhere, retains the proved fourth mass. -/
theorem primary_actual_symbol_derivative_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1))
    (hr : |r (Fin.last J)|≤1/1000) (hrnorm : ‖r‖≤1)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let eK := fun i => e (Fin.natAdd (J+1) i)
    let R := Real.sqrt ((K:ℝ)/2)
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ r then
        (1+gradientLiftWeight R eK ξ)^M*(1+|‖ξ‖^2-p|)^N*
          (deriv (fun τ : ℝ => liftedTrialSymbol p t R eK 0 (ξ+τ • v)) 0)^4
      else 0
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primarySymbolFourthMassConstant t M N*
        Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  have hh := primarySymbolDirection_fourth_mass (m := m) hn hK e he t M N hscale hdim hretain
    hσ r hr hrnorm v hv
  dsimp only at hh
  have heq : (fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ r then
        (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2)) (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*
          (1+|‖ξ‖^2-((n+((J+1)+K):ℕ):ℝ)/2|)^N*
            (deriv (fun τ : ℝ => liftedTrialSymbol (((n+((J+1)+K):ℕ):ℝ)/2) t
              (Real.sqrt ((K:ℝ)/2)) (fun i => e (Fin.natAdd (J+1) i)) 0 (ξ+τ • v)) 0)^4
      else 0) =ᵐ[angularFrequencyMeasure (n+((J+1)+K))]
    (fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ r then
        (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2)) (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*
          (1+|‖ξ‖^2-((n+((J+1)+K):ℕ):ℝ)/2|)^N*
            ‖primarySymbolDirection (((n+((J+1)+K):ℕ):ℝ)/2) t e he ξ v‖^4
      else 0) := by
    filter_upwards [primary_gradientLiftWeight_ae_ne_one hK e he] with ξ hξ
    rw [(hasDerivAt_primarySymbol_line hK (((n+((J+1)+K):ℕ):ℝ)/2) t e he ξ v hξ).deriv]
    have hfour (x : ℝ) : ‖x‖^4=x^4 := by
      rw [Real.norm_eq_abs,← abs_pow,abs_of_nonneg (by positivity)]
    simp only [hfour]
  exact ⟨hh.1.congr heq.symm,(integral_congr_ae heq).trans_le hh.2⟩

end HighDimPolya

end
end

/-! ## The rank-one matrix projector in the lifted multiplier

All matrix norms in this module are the Frobenius, hence
Hilbert--Schmidt, norms. The matrix is formed from the existing
normalized gradient lift direction, with its literal conjugate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Matrix
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false

def vectorOuterMatrix {N : ℕ} (a b : PiLp 2 (fun _ : Fin N => ℂ)) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun i j => a i*conj (b j)

lemma frobenius_matrix_norm_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖A‖^2=∑ i : Fin N,∑ j : Fin N,‖A i j‖^2 := by
  change ‖WithLp.toLp 2 (fun i : Fin N => WithLp.toLp 2 (fun j : Fin N => A i j))‖^2=_
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.norm_sq_eq_of_L2]

lemma vectorOuterMatrix_norm_sq {N : ℕ} (a b : PiLp 2 (fun _ : Fin N => ℂ)) :
    ‖vectorOuterMatrix a b‖^2=‖a‖^2*‖b‖^2 := by
  rw [frobenius_matrix_norm_sq,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp only [vectorOuterMatrix,norm_mul,Complex.norm_conj,mul_pow,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

lemma vectorOuterMatrix_norm {N : ℕ} (a b : PiLp 2 (fun _ : Fin N => ℂ)) :
    ‖vectorOuterMatrix a b‖=‖a‖*‖b‖ := by
  have hh := vectorOuterMatrix_norm_sq a b
  nlinarith only [hh,norm_nonneg (vectorOuterMatrix a b),norm_nonneg a,norm_nonneg b,
    mul_nonneg (norm_nonneg a) (norm_nonneg b)]

lemma vectorOuterMatrix_self_sub {N : ℕ} (a b : PiLp 2 (fun _ : Fin N => ℂ)) :
    vectorOuterMatrix a a-vectorOuterMatrix b b =
      vectorOuterMatrix (a-b) a+vectorOuterMatrix b (a-b) := by
  ext i j
  simp only [vectorOuterMatrix,Matrix.sub_apply,Matrix.add_apply,PiLp.sub_apply,map_sub]
  ring

lemma vectorOuterMatrix_self_sub_norm {N : ℕ} (a b : PiLp 2 (fun _ : Fin N => ℂ)) :
    ‖vectorOuterMatrix a a-vectorOuterMatrix b b‖≤(‖a‖+‖b‖)*‖a-b‖ := by
  rw [vectorOuterMatrix_self_sub]
  exact (norm_add_le _ _).trans_eq (by rw [vectorOuterMatrix_norm,vectorOuterMatrix_norm]; ring)

lemma vectorOuterMatrix_mulVec {N : ℕ} (a b : PiLp 2 (fun _ : Fin N => ℂ))
    (x : Fin N → ℂ) (i : Fin N) :
    (vectorOuterMatrix a b).mulVec x i=a i*(∑ j : Fin N,conj (b j)*x j) := by
  simp only [Matrix.mulVec,dotProduct,vectorOuterMatrix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma vectorOuterMatrix_self_trace {N : ℕ} (a : PiLp 2 (fun _ : Fin N => ℂ)) :
    Matrix.trace (vectorOuterMatrix a a)=(‖a‖^2:ℝ) := by
  have hh := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) a
  rw [← RCLike.ofReal_pow] at hh
  rw [PiLp.inner_apply] at hh
  change (∑ i : Fin N,a i*conj (a i))=(‖a‖^2:ℝ)
  convert hh using 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [RCLike.inner_apply']
  ring

lemma vectorOuterMatrix_self_idempotent {N : ℕ} (a : PiLp 2 (fun _ : Fin N => ℂ))
    (ha : ‖a‖^2=1) :
    vectorOuterMatrix a a*vectorOuterMatrix a a=vectorOuterMatrix a a := by
  have hsum : (∑ j : Fin N,conj (a j)*a j)=1 := by
    have hh := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) a
    rw [← RCLike.ofReal_pow,ha] at hh
    simpa only [PiLp.inner_apply,RCLike.inner_apply',RCLike.ofReal_one] using! hh
  ext i k
  simp only [Matrix.mul_apply,vectorOuterMatrix]
  calc
    (∑ j : Fin N,a i*conj (a j)*(a j*conj (a k))) =
        a i*(∑ j : Fin N,conj (a j)*a j)*conj (a k) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = a i*conj (a k) := by rw [hsum,mul_one]

lemma vectorOuterMatrix_self_conjTranspose {N : ℕ} (a : PiLp 2 (fun _ : Fin N => ℂ)) :
    (vectorOuterMatrix a a).conjTranspose=vectorOuterMatrix a a := by
  ext i j
  simp only [Matrix.conjTranspose_apply,vectorOuterMatrix,star_mul,RCLike.star_def,
    Complex.conj_conj]

def gradientLiftProjector {d K : ℕ} (R : ℝ) (e : Fin K → Fin d) (ξ : Ambient d) :
    Matrix (Fin (K+1)) (Fin (K+1)) ℂ :=
  vectorOuterMatrix (gradientLiftDirection R e ξ) (gradientLiftDirection R e ξ)

lemma gradientLiftProjector_norm {d K : ℕ} (R : ℝ) (hR : R≠0)
    (e : Fin K → Fin d) (ξ : Ambient d) :
    ‖gradientLiftProjector R e ξ‖=1 := by
  rw [gradientLiftProjector,vectorOuterMatrix_norm]
  nlinarith only [gradientLiftDirection_norm_sq R hR e ξ]

lemma gradientLiftProjector_trace {d K : ℕ} (R : ℝ) (hR : R≠0)
    (e : Fin K → Fin d) (ξ : Ambient d) :
    Matrix.trace (gradientLiftProjector R e ξ)=1 := by
  rw [gradientLiftProjector,vectorOuterMatrix_self_trace,gradientLiftDirection_norm_sq R hR e ξ]
  norm_num

lemma gradientLiftProjector_idempotent {d K : ℕ} (R : ℝ) (hR : R≠0)
    (e : Fin K → Fin d) (ξ : Ambient d) :
    gradientLiftProjector R e ξ*gradientLiftProjector R e ξ=gradientLiftProjector R e ξ :=
  vectorOuterMatrix_self_idempotent _ (gradientLiftDirection_norm_sq R hR e ξ)

lemma gradientLiftProjector_conjTranspose {d K : ℕ} (R : ℝ)
    (e : Fin K → Fin d) (ξ : Ambient d) :
    (gradientLiftProjector R e ξ).conjTranspose=gradientLiftProjector R e ξ :=
  vectorOuterMatrix_self_conjTranspose _

lemma gradientLiftProjector_mulVec {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (ξ : Ambient d) (x : Fin (K+1) → ℂ) (i : Fin (K+1)) :
    (gradientLiftProjector R e ξ).mulVec x i =
      gradientLiftDirection R e ξ i*
        (∑ j : Fin (K+1),conj (gradientLiftDirection R e ξ j)*x j) :=
  vectorOuterMatrix_mulVec _ _ x i

/-- Frobenius chord estimate for the projector. -/
lemma gradientLiftProjector_sub_norm_sq {d K : ℕ} (R : ℝ) (hR : R≠0)
    (e : Fin K → Fin d) (he : Function.Injective e) (ξ η : Ambient d) :
    ‖gradientLiftProjector R e ξ-gradientLiftProjector R e η‖^2≤4*‖ξ-η‖^2/R^2 := by
  have hunit (x : Ambient d) : ‖gradientLiftDirection R e x‖=1 := by
    nlinarith only [gradientLiftDirection_norm_sq R hR e x,norm_nonneg (gradientLiftDirection R e x)]
  have hh := vectorOuterMatrix_self_sub_norm (gradientLiftDirection R e ξ)
    (gradientLiftDirection R e η)
  rw [hunit ξ,hunit η] at hh
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hc := mul_le_mul_of_nonneg_left (gradientLiftDirection_sub_norm_sq_le R hR e he ξ η)
    (by norm_num : (0:ℝ)≤4)
  exact hs.trans (by convert hc using 1 <;> ring)

/-- The source scale gives a dimension-uniform `K⁻¹` squared chord bound. -/
theorem gradientLiftProjector_sub_norm_sq_source {d K : ℕ} (hK : 1≤K)
    (e : Fin K → Fin d) (he : Function.Injective e) (ξ η : Ambient d) :
    ‖gradientLiftProjector (Real.sqrt ((K:ℝ)/2)) e ξ-
      gradientLiftProjector (Real.sqrt ((K:ℝ)/2)) e η‖^2≤8*‖ξ-η‖^2/(K:ℝ) := by
  have hR : Real.sqrt ((K:ℝ)/2)≠0 := by
    exact (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)/2)).ne'
  have hh := gradientLiftProjector_sub_norm_sq (Real.sqrt ((K:ℝ)/2)) hR e he ξ η
  rw [Real.sq_sqrt (by positivity : 0≤(K:ℝ)/2)] at hh
  exact hh.trans_eq (by ring)

lemma gradientLiftProjector_apply {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (ξ : Ambient d) (i j : Fin (K+1)) :
    gradientLiftProjector R e ξ i j =
      gradientLiftCoordinates R e ξ i*conj (gradientLiftCoordinates R e ξ j)/
        (gradientLiftWeight R e ξ:ℂ) := by
  let B := gradientLiftWeight R e ξ
  have hs : (Real.sqrt B:ℂ)^2=(B:ℂ) := by
    exact_mod_cast Real.sq_sqrt (gradientLiftWeight_pos R e ξ).le
  have hn : (Real.sqrt B:ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (gradientLiftWeight_pos R e ξ)).ne'
  dsimp only [gradientLiftProjector,vectorOuterMatrix,gradientLiftDirection]
  simp only [PiLp.smul_apply,smul_eq_mul,map_mul,map_inv₀,Complex.conj_ofReal]
  change (Real.sqrt B:ℂ)⁻¹*gradientLiftCoordinates R e ξ i*
    ((Real.sqrt B:ℂ)⁻¹*conj (gradientLiftCoordinates R e ξ j))=_
  rw [← hs]
  field_simp

lemma differentiable_gradientLiftWeight {d K : ℕ} (R : ℝ) (e : Fin K → Fin d) :
    Differentiable ℝ (gradientLiftWeight R e) := by
  have hi (j : Fin K) : Differentiable ℝ (fun ξ : Ambient d => ⟪ξ,coordinate (e j)⟫_ℝ) :=
    differentiable_id.inner ℝ (differentiable_const _)
  unfold gradientLiftWeight
  fun_prop

lemma differentiable_gradientLiftCoordinates_entry {d K : ℕ} (R : ℝ)
    (e : Fin K → Fin d) (i : Fin (K+1)) :
    Differentiable ℝ (fun ξ => gradientLiftCoordinates R e ξ i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [gradientLiftCoordinates_zero]
    exact differentiable_const _
  · simp only [gradientLiftCoordinates_succ]
    have hi : Differentiable ℝ (fun ξ : Ambient d => ⟪ξ,coordinate (e j)⟫_ℝ) :=
      differentiable_id.inner ℝ (differentiable_const _)
    fun_prop

/-- The matrix is smooth even at the scalar profile branch
boundary. Its denominator is the proved positive squared lift norm. -/
theorem differentiable_gradientLiftProjector {d K : ℕ} (R : ℝ) (e : Fin K → Fin d) :
    Differentiable ℝ (gradientLiftProjector R e) := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro j
  simp_rw [gradientLiftProjector_apply]
  have hi := differentiable_gradientLiftCoordinates_entry R e i
  have hj := differentiable_gradientLiftCoordinates_entry R e j
  have hB := differentiable_gradientLiftWeight R e
  have hconj : Differentiable ℝ (fun ξ => conj (gradientLiftCoordinates R e ξ j)) := by fun_prop
  have hBc : Differentiable ℝ (fun ξ => (gradientLiftWeight R e ξ:ℂ)) := by fun_prop
  simpa only [div_eq_mul_inv] using! (hi.mul hconj).mul
    (hBc.inv (fun ξ => Complex.ofReal_ne_zero.mpr (gradientLiftWeight_pos R e ξ).ne'))

theorem differentiable_gradientLiftProjector_line {d K : ℕ} (R : ℝ)
    (e : Fin K → Fin d) (ξ v : Ambient d) :
    Differentiable ℝ (fun τ : ℝ => gradientLiftProjector R e (ξ+τ • v)) :=
  (differentiable_gradientLiftProjector R e).comp (by fun_prop)

/-- The derivative is the Frobenius matrix derivative. The
smoothness above rules out relying on the default value of `deriv`. -/
theorem gradientLiftProjector_derivative_sq_source {d K : ℕ} (hK : 1≤K)
    (e : Fin K → Fin d) (he : Function.Injective e) (ξ v : Ambient d) :
    ‖deriv (fun τ : ℝ => gradientLiftProjector (Real.sqrt ((K:ℝ)/2)) e (ξ+τ • v)) 0‖^2≤
      8*‖v‖^2/(K:ℝ) := by
  let f := fun τ : ℝ => gradientLiftProjector (Real.sqrt ((K:ℝ)/2)) e (ξ+τ • v)
  let C := Real.sqrt (8/(K:ℝ))*‖v‖
  have hk : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hC : 0≤C := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)
  have hCsq : C^2=8*‖v‖^2/(K:ℝ) := by
    dsimp only [C]
    rw [mul_pow,Real.sq_sqrt (by positivity : 0≤8/(K:ℝ))]
    ring
  have hbound (τ : ℝ) : ‖f τ-f 0‖≤C*‖τ-0‖ := by
    have hh := gradientLiftProjector_sub_norm_sq_source hK e he (ξ+τ • v) ξ
    simp only [add_sub_cancel_left,norm_smul,mul_pow] at hh
    have hsq : ‖f τ-f 0‖^2≤(C*‖τ-0‖)^2 := by
      convert hh using 1 <;> simp only [f,zero_smul,add_zero,sub_zero,mul_pow,hCsq]; ring
    nlinarith only [hsq,norm_nonneg (f τ-f 0),mul_nonneg hC (norm_nonneg (τ-0))]
  have hd := norm_deriv_le_of_lip' hC (Filter.Eventually.of_forall hbound)
  have hs := pow_le_pow_left₀ (norm_nonneg (deriv f 0)) hd 2
  exact hs.trans_eq hCsq

end HighDimPolya

end
end

/-! ## Fourth derivative mass of the matrix multiplier q_B Π

The Frobenius norm is the Hilbert–Schmidt norm on the matrix space.
We combine the scalar and projector derivatives before integration.
The base translation is zero at this step.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace ComplexConjugate Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

def liftedMatrixSymbol {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (r ξ : Ambient d) : Matrix (Fin (K+1)) (Fin (K+1)) ℂ :=
  liftedTrialSymbol E t R e r ξ • gradientLiftProjector R e ξ

lemma liftedMatrixSymbol_apply {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (r ξ : Ambient d) (i j : Fin (K+1)) :
    liftedMatrixSymbol E t R e r ξ i j =
      (liftedTrialSymbol E t R e r ξ:ℂ)*gradientLiftDirection R e ξ i*
        conj (gradientLiftDirection R e ξ j) := by
  simp only [liftedMatrixSymbol,gradientLiftProjector,vectorOuterMatrix,Matrix.smul_apply,
    RCLike.real_smul_eq_coe_mul]
  change (liftedTrialSymbol E t R e r ξ:ℂ)*
    (gradientLiftDirection R e ξ i*conj (gradientLiftDirection R e ξ j))=_
  ring

lemma continuous_liftedMatrixSymbol {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    Continuous (liftedMatrixSymbol E t R e r) :=
  (continuous_liftedTrialSymbol E t R e r).smul
    (differentiable_gradientLiftProjector R e).continuous

lemma liftedMatrixSymbol_norm {d K : ℕ} (E t R : ℝ) (hR : R≠0)
    (e : Fin K → Fin d) (r ξ : Ambient d) :
    ‖liftedMatrixSymbol E t R e r ξ‖=liftedTrialSymbol E t R e r ξ := by
  rw [liftedMatrixSymbol,norm_smul,gradientLiftProjector_norm R hR e ξ,mul_one,
    Real.norm_of_nonneg (liftedTrialSymbol_pos E t R e r ξ).le]

lemma measurable_liftedMatrixSymbol_lineDerivative {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r v : Ambient d) :
    Measurable (fun ξ => deriv (fun τ : ℝ => liftedMatrixSymbol E t R e r (ξ+τ • v)) 0) :=
  measurable_lineDeriv (𝕜 := ℝ) (v := v) (continuous_liftedMatrixSymbol E t R e r)

lemma primaryMatrixSymbol_derivative_fourth_pointwise {n J K : ℕ} (hK : 1≤K)
    (E t : ℝ) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (ξ v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1)
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ≠1) :
    let R := Real.sqrt ((K:ℝ)/2)
    let eK := fun i => e (Fin.natAdd (J+1) i)
    ‖deriv (fun τ : ℝ => liftedMatrixSymbol E t R eK 0 (ξ+τ • v)) 0‖^4 ≤
      8*(‖primarySymbolDirection E t e he ξ v‖^4+
        64*liftedTrialSymbol E t R eK 0 ξ^4) := by
  dsimp only
  let R := Real.sqrt ((K:ℝ)/2)
  let eK := fun i => e (Fin.natAdd (J+1) i)
  let q := liftedTrialSymbol E t R eK 0 ξ
  let q' := primarySymbolDirection E t e he ξ v
  let A := gradientLiftProjector R eK ξ
  let A' := deriv (fun τ : ℝ => gradientLiftProjector R eK (ξ+τ • v)) 0
  have heK : Function.Injective eK := he.comp (Fin.natAdd_injective K (J+1))
  have hR : R≠0 := (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)/2)).ne'
  have hq : HasDerivAt (fun τ : ℝ => liftedTrialSymbol E t R eK 0 (ξ+τ • v)) q' 0 :=
    hasDerivAt_primarySymbol_line hK E t e he ξ v hbranch
  have hA : HasDerivAt (fun τ : ℝ => gradientLiftProjector R eK (ξ+τ • v)) A' 0 :=
    ((differentiable_gradientLiftProjector_line R eK ξ v) 0).hasDerivAt
  have hder : deriv (fun τ : ℝ => liftedMatrixSymbol E t R eK 0 (ξ+τ • v)) 0 =
      q • A'+q' • A := by
    simpa only [liftedMatrixSymbol,Pi.smul_apply,zero_smul,add_zero,q,q',A,A'] using! (hq.smul hA).deriv
  have hq0 : 0≤q := (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have htri : ‖q • A'+q' • A‖≤q*‖A'‖+‖q'‖ := by
    have hh := norm_add_le (q • A') (q' • A)
    simpa only [norm_smul,Real.norm_of_nonneg hq0,A,gradientLiftProjector_norm R hR eK ξ,
      mul_one] using hh
  have hAsq := gradientLiftProjector_derivative_sq_source hK eK heK ξ v
  have hv2 : ‖v‖^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 2
  have hk0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hk1 : (1:ℝ)≤K := by exact_mod_cast hK
  have hA8 : ‖A'‖^2≤8 := hAsq.trans ((div_le_iff₀ hk0).mpr (by nlinarith only [hv2,hk1]))
  have hA64 : ‖A'‖^4≤64 := by
    have hh := pow_le_pow_left₀ (sq_nonneg ‖A'‖) hA8 2
    convert hh using 1 <;> ring
  have h4 := pow_le_pow_left₀ (norm_nonneg _) htri 4
  have hadd := real_add_fourth_le (q*‖A'‖) ‖q'‖
  have hmul := mul_le_mul_of_nonneg_left hA64 (show 0≤q^4 by positivity)
  rw [hder]
  apply (h4.trans hadd).trans
  have hh := mul_le_mul_of_nonneg_left (add_le_add_right hmul (‖q'‖^4))
    (by norm_num : (0:ℝ)≤8)
  convert hh using 1 <;> dsimp only [q,q',R,eK] <;> (try rw [mul_pow]) <;> ring

def primaryMatrixFourthMassConstant (t : ℝ) (M N : ℕ) : ℝ :=
  8*(primarySymbolFourthMassConstant t M N+64*primaryPowerMassConstant t M N 4)

lemma primaryMatrixFourthMassConstant_nonneg (t : ℝ) (M N : ℕ) :
    0≤primaryMatrixFourthMassConstant t M N :=
  mul_nonneg (by norm_num) (add_nonneg (primarySymbolFourthMassConstant_nonneg _ _ _)
    (mul_nonneg (by norm_num) (primaryPowerMassConstant_nonneg _ _ _ _)))

set_option maxHeartbeats 1400000 in
/-- Uniform primary fourth mass of the derivative of the matrix
multiplier q_B Pi. No matrix, derivative or mass estimate is assumed. -/
theorem primary_actual_matrix_derivative_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1))
    (hr : |r (Fin.last J)|≤1/1000) (hrnorm : ‖r‖≤1)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let R := Real.sqrt ((K:ℝ)/2)
    let eK := fun i => e (Fin.natAdd (J+1) i)
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ r then
        (1+gradientLiftWeight R eK ξ)^M*(1+|‖ξ‖^2-p|)^N*
          ‖deriv (fun τ : ℝ => liftedMatrixSymbol p t R eK 0 (ξ+τ • v)) 0‖^4
      else 0
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryMatrixFourthMassConstant t M N*
        Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
  let R := Real.sqrt ((K:ℝ)/2)
  let eK := fun i => e (Fin.natAdd (J+1) i)
  let W := fun ξ : Ambient (n+((J+1)+K)) =>
    (1+gradientLiftWeight R eK ξ)^M*(1+|‖ξ‖^2-p|)^N
  let S := primaryBandBox J m σ r
  let F := fun ξ : Ambient (n+((J+1)+K)) =>
    if (primarySupportFrame e he ξ).1.2∈S then
      W ξ*‖deriv (fun τ : ℝ => liftedMatrixSymbol p t R eK 0 (ξ+τ • v)) 0‖^4 else 0
  let A := fun ξ : Ambient (n+((J+1)+K)) =>
    if (primarySupportFrame e he ξ).1.2∈S then W ξ*‖primarySymbolDirection p t e he ξ v‖^4 else 0
  let Z := fun ξ : Ambient (n+((J+1)+K)) =>
    if (primarySupportFrame e he ξ).1.2∈S then W ξ*liftedTrialSymbol p t R eK 0 ξ^4 else 0
  let G := fun ξ => 8*(A ξ+64*Z ξ)
  let w := radialWeylDensity (n+((J+1)+K))
  let D := Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)
  have hW0 (ξ : Ambient (n+((J+1)+K))) : 0≤W ξ := by
    dsimp only [W]
    exact mul_nonneg (pow_nonneg (by linarith [gradientLiftWeight_pos R eK ξ]) M) (by positivity)
  have hS : MeasurableSet S := measurableSet_euclideanBox _ _
  have hscaleZ : 8*((M:ℝ)+4*(4:ℝ)/profileRatio t)≤K := by
    push_cast at hscale ⊢
    linarith only [hscale]
  have hAmass := primarySymbolDirection_fourth_mass (m := m) hn hK e he t M N hscale
    hdim hretain hσ r hr hrnorm v hv
  have hAi : Integrable A (angularFrequencyMeasure (n+((J+1)+K))) := hAmass.1
  have hZi : Integrable Z (angularFrequencyMeasure (n+((J+1)+K))) :=
    primary_frame_profile_indicator_integrable hK e he p t M N (by norm_num : 1≤4) hscaleZ hS
  have hGi : Integrable G (angularFrequencyMeasure (n+((J+1)+K))) :=
    (hAi.add (hZi.const_mul 64)).const_mul 8
  have hFG : ∀ᵐ ξ ∂angularFrequencyMeasure (n+((J+1)+K)),F ξ≤G ξ := by
    filter_upwards [primary_gradientLiftWeight_ae_ne_one hK e he] with ξ hξ
    dsimp only [F,G,A,Z]
    split
    · have hh := mul_le_mul_of_nonneg_left
        (primaryMatrixSymbol_derivative_fourth_pointwise hK p t e he ξ v hv hξ) (hW0 ξ)
      convert hh using 1; ring
    · simp
  have hFm : Measurable F := by
    have hW : Continuous W := by
      exact (((continuous_const.add (continuous_gradientLiftWeight R eK)).pow M).mul
        ((continuous_const.add (by fun_prop : Continuous
          (fun ξ : Ambient (n+((J+1)+K)) => |‖ξ‖^2-p|))).pow N))
    exact (hW.measurable.mul
      ((measurable_liftedMatrixSymbol_lineDerivative p t R eK 0 v).norm.pow_const 4)).ite
      (hS.preimage (by fun_prop : Measurable
        (fun ξ : Ambient (n+((J+1)+K)) => (primarySupportFrame e he ξ).1.2))) measurable_const
  have hFi : Integrable F (angularFrequencyMeasure (n+((J+1)+K))) :=
    hGi.mono' hFm.aestronglyMeasurable (hFG.mono fun ξ hξ => by
      rw [Real.norm_of_nonneg (show 0≤F ξ by
        dsimp only [F]
        split
        · exact mul_nonneg (hW0 ξ) (by positivity)
        · exact le_rfl)]
      exact hξ)
  have hcmp := integral_mono_ae hFi hGi hFG
  have hsum := integral_add hAi (hZi.const_mul 64)
  dsimp only [G] at hcmp
  rw [integral_const_mul,hsum,integral_const_mul] at hcmp
  have hZmass := primary_frame_band_profile_mass (m := m) hn hK e he t M N
    (by norm_num : 1≤4) hscaleZ hdim hretain hσ r hr
  have hfast : Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2)≤D := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hZfin : (∫ ξ,Z ξ ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      w*primaryPowerMassConstant t M N 4*D := hZmass.trans
    (mul_le_mul_of_nonneg_left hfast (mul_nonneg
      (radialWeylDensity_pos (by omega)).le (primaryPowerMassConstant_nonneg _ _ _ _)))
  refine ⟨hFi,hcmp.trans ((mul_le_mul_of_nonneg_left (add_le_add hAmass.2
    (mul_le_mul_of_nonneg_left hZfin (by norm_num : (0:ℝ)≤64)))
      (by norm_num : (0:ℝ)≤8)).trans_eq ?_)⟩
  dsimp only [w,D,primaryMatrixFourthMassConstant]
  ring

end HighDimPolya

end
end

/-! ## Fourth derivative mass of the primary cutoff matrix

We differentiate the ambient multiplier, including both its cutoff
and rank-one projection, at zero base translation and zero correction.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real NNReal InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

lemma primaryPathDerivativeBound_nonneg (J m : ℕ) {ρ : ℝ} (hρ : 0<ρ) :
    0≤primaryPathDerivativeBound J m ρ := by
  exact mul_nonneg (by positivity) (flatCutDerivativeBound_nonneg hρ)

theorem primaryAmbientMainWeight_curve_bound {n J K m : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    {ρ σ : ℝ} (hρ : 0<ρ) (hσ : σ=1 ∨ σ=-1)
    (ξ v : Ambient (n+((J+1)+K))) :
    UnitCurveBound (fun τ => primaryAmbientMainWeight e he m ρ σ (ξ+τ • v))
      (primaryPathDerivativeBound J m ρ*‖v‖) := by
  let Q := primarySupportFrame e he
  have hv : ‖(Q v).1.2‖≤‖v‖ := by
    have hh := primarySupportFrame_norm_sq e he v
    nlinarith only [hh,norm_nonneg (Q v).1.2,norm_nonneg v,
      sq_nonneg ‖(Q v).1.1‖,sq_nonneg ‖(Q v).2‖]
  have hh := (primaryMainWeight_curve_bound hρ hσ (Q ξ).1.2 (Q v).1.2).mono
    (mul_le_mul_of_nonneg_left hv (primaryPathDerivativeBound_nonneg J m hρ))
  convert hh using 1
  funext τ
  dsimp only [primaryAmbientMainWeight,Q]
  simp only [map_add,map_smul,Prod.fst_add,Prod.snd_add]
  rfl

def primaryFlatMatrixSymbol {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (m : ℕ) (ρ σ E t : ℝ) (ξ : Ambient (n+((J+1)+K))) :
    Matrix (Fin (K+1)) (Fin (K+1)) ℂ :=
  primaryAmbientMainWeight e he m ρ σ ξ^2 •
    liftedMatrixSymbol E t (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) 0 ξ

lemma continuous_primaryFlatMatrixSymbol {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (m : ℕ) (ρ σ E t : ℝ) :
    Continuous (primaryFlatMatrixSymbol e he m ρ σ E t) :=
  ((contDiff_primaryAmbientMainWeight e he m ρ σ (s := 1)).continuous.pow 2).smul
    (continuous_liftedMatrixSymbol _ _ _ _ _)

lemma measurable_primaryFlatMatrixSymbol_lineDerivative {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (m : ℕ) (ρ σ E t : ℝ) (v : Ambient (n+((J+1)+K))) :
    Measurable (fun ξ => deriv
      (fun τ : ℝ => primaryFlatMatrixSymbol e he m ρ σ E t (ξ+τ • v)) 0) :=
  measurable_lineDeriv (𝕜 := ℝ) (v := v) (continuous_primaryFlatMatrixSymbol e he m ρ σ E t)

/-- The product is differentiable off the already proved null
branch sphere. Its product-rule derivative, not a substitute, is used. -/
lemma primaryFlatMatrixSymbol_line_derivative {n J K m : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    {ρ σ : ℝ} (hρ : 0<ρ) (hσ : σ=1 ∨ σ=-1) (E t : ℝ)
    (ξ v : Ambient (n+((J+1)+K)))
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ≠1) :
    DifferentiableAt ℝ
      (fun τ : ℝ => primaryFlatMatrixSymbol e he m ρ σ E t (ξ+τ • v)) 0 ∧
    deriv (fun τ : ℝ => primaryFlatMatrixSymbol e he m ρ σ E t (ξ+τ • v)) 0 =
      primaryAmbientMainWeight e he m ρ σ ξ^2 •
        deriv (fun τ : ℝ => liftedMatrixSymbol E t (Real.sqrt ((K:ℝ)/2))
          (fun i => e (Fin.natAdd (J+1) i)) 0 (ξ+τ • v)) 0+
      (2*primaryAmbientMainWeight e he m ρ σ ξ*
        deriv (fun τ : ℝ => primaryAmbientMainWeight e he m ρ σ (ξ+τ • v)) 0) •
          liftedMatrixSymbol E t (Real.sqrt ((K:ℝ)/2))
            (fun i => e (Fin.natAdd (J+1) i)) 0 ξ := by
  have hb := (primaryAmbientMainWeight_curve_bound (m := m) e he hρ hσ ξ v).1.hasDerivAt
  have hq := hasDerivAt_primarySymbol_line hK E t e he ξ v hbranch
  have hA : DifferentiableAt ℝ (fun τ : ℝ =>
      liftedMatrixSymbol E t (Real.sqrt ((K:ℝ)/2))
        (fun i => e (Fin.natAdd (J+1) i)) 0 (ξ+τ • v)) 0 := by
    simpa only [liftedMatrixSymbol] using! hq.differentiableAt.smul
      ((differentiable_gradientLiftProjector_line _ _ ξ v) 0)
  have hh := (hb.pow 2).smul hA.hasDerivAt
  refine ⟨hh.differentiableAt,?_⟩
  simpa only [primaryFlatMatrixSymbol,Pi.smul_apply,zero_smul,add_zero,
    Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] using! hh.deriv

lemma primaryFlatMatrixSymbol_derivative_fourth_pointwise {n J K m : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    {ρ σ : ℝ} (hρ : 0<ρ) (hσ : σ=1 ∨ σ=-1) (E t : ℝ)
    (ξ v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1)
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ≠1) :
    ‖deriv (fun τ : ℝ => primaryFlatMatrixSymbol e he m ρ σ E t (ξ+τ • v)) 0‖^4 ≤
      8*(‖deriv (fun τ : ℝ => liftedMatrixSymbol E t (Real.sqrt ((K:ℝ)/2))
        (fun i => e (Fin.natAdd (J+1) i)) 0 (ξ+τ • v)) 0‖^4+
      16*primaryPathDerivativeBound J m ρ^4*
        liftedTrialSymbol E t (Real.sqrt ((K:ℝ)/2))
          (fun i => e (Fin.natAdd (J+1) i)) 0 ξ^4) := by
  let b := primaryAmbientMainWeight e he m ρ σ ξ
  let b' := deriv (fun τ : ℝ => primaryAmbientMainWeight e he m ρ σ (ξ+τ • v)) 0
  let L := primaryPathDerivativeBound J m ρ
  let A := liftedMatrixSymbol E t (Real.sqrt ((K:ℝ)/2))
    (fun i => e (Fin.natAdd (J+1) i)) 0 ξ
  let A' := deriv (fun τ : ℝ => liftedMatrixSymbol E t (Real.sqrt ((K:ℝ)/2))
    (fun i => e (Fin.natAdd (J+1) i)) 0 (ξ+τ • v)) 0
  let q := liftedTrialSymbol E t (Real.sqrt ((K:ℝ)/2))
    (fun i => e (Fin.natAdd (J+1) i)) 0 ξ
  have hb := primaryMainWeight_bounds J m ρ σ (primarySupportFrame e he ξ).1.2
  have hL : 0≤L := primaryPathDerivativeBound_nonneg J m hρ
  have hb' : ‖b'‖≤L := (primaryAmbientMainWeight_curve_bound (m := m) e he hρ hσ ξ v).2.2.trans
    (by simpa [L] using mul_le_mul_of_nonneg_left hv hL)
  have hR : Real.sqrt ((K:ℝ)/2)≠0 :=
    (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)/2)).ne'
  have hAnorm : ‖A‖=q := liftedMatrixSymbol_norm _ _ _ hR _ _ _
  have hq0 : 0≤q := (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have hb0 : 0≤b := hb.1
  have hb1 : b≤1 := hb.2
  have hbb : ‖b^2‖≤1 := by
    rw [Real.norm_of_nonneg (sq_nonneg b)]
    nlinarith only [hb0,hb1]
  have h2 : ‖2*b*b'‖≤2*L := by
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2),
      Real.norm_of_nonneg hb0]
    have hh := mul_le_mul hb1 hb' (norm_nonneg b') (by norm_num)
    nlinarith only [hh]
  have htri : ‖b^2 • A'+(2*b*b') • A‖≤‖A'‖+2*L*q := by
    apply (norm_add_le _ _).trans
    simp only [norm_smul,hAnorm]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hbb (norm_nonneg A'))
      (mul_le_mul_of_nonneg_right h2 hq0)
  rw [(primaryFlatMatrixSymbol_line_derivative hK e he hρ hσ E t ξ v hbranch).2]
  have h4 := (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans
    (real_add_fourth_le ‖A'‖ (2*L*q))
  convert h4 using 1; dsimp only [b,b',L,A,A',q]; ring

def primaryFlatMatrixFourthMassConstant (J m : ℕ) (ρ t : ℝ) (M N : ℕ) : ℝ :=
  8*(primaryMatrixFourthMassConstant t M N+
    16*primaryPathDerivativeBound J m ρ^4*primaryPowerMassConstant t M N 4)

set_option maxHeartbeats 1400000 in
/-- Fourth mass of the b_i^2 q_B Pi derivative. The concrete
cutoff supplies its own support and derivative bound. -/
theorem primary_actual_flat_matrix_derivative_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let R := Real.sqrt ((K:ℝ)/2)
    let eK := fun i => e (Fin.natAdd (J+1) i)
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+gradientLiftWeight R eK ξ)^M*(1+|‖ξ‖^2-p|)^N*
        ‖deriv (fun τ : ℝ => primaryFlatMatrixSymbol e he m ρ σ p t (ξ+τ • v)) 0‖^4
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryFlatMatrixFourthMassConstant J m ρ t M N*
        Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
  let R := Real.sqrt ((K:ℝ)/2)
  let eK := fun i => e (Fin.natAdd (J+1) i)
  let W := fun ξ : Ambient (n+((J+1)+K)) =>
    (1+gradientLiftWeight R eK ξ)^M*(1+|‖ξ‖^2-p|)^N
  let S := primaryBandBox J m σ (0:Ambient (J+1))
  let F := fun ξ : Ambient (n+((J+1)+K)) => W ξ*
    ‖deriv (fun τ : ℝ => primaryFlatMatrixSymbol e he m ρ σ p t (ξ+τ • v)) 0‖^4
  let A := fun ξ : Ambient (n+((J+1)+K)) =>
    if (primarySupportFrame e he ξ).1.2∈S then W ξ*
      ‖deriv (fun τ : ℝ => liftedMatrixSymbol p t R eK 0 (ξ+τ • v)) 0‖^4 else 0
  let Z := fun ξ : Ambient (n+((J+1)+K)) =>
    if (primarySupportFrame e he ξ).1.2∈S then W ξ*liftedTrialSymbol p t R eK 0 ξ^4 else 0
  let C := 16*primaryPathDerivativeBound J m ρ^4
  let G := fun ξ => 8*(A ξ+C*Z ξ)
  let w := radialWeylDensity (n+((J+1)+K))
  let D := Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)
  have hC : 0≤C := by dsimp only [C]; positivity
  have hW0 (ξ : Ambient (n+((J+1)+K))) : 0≤W ξ := by
    dsimp only [W]
    exact mul_nonneg (pow_nonneg (by linarith [gradientLiftWeight_pos R eK ξ]) M) (by positivity)
  have hS : MeasurableSet S := measurableSet_euclideanBox _ _
  have hscaleZ : 8*((M:ℝ)+4*(4:ℝ)/profileRatio t)≤K := by
    push_cast at hscale ⊢
    linarith only [hscale]
  have hAmass := primary_actual_matrix_derivative_fourth_mass (m := m) hn hK e he t M N
    hscale hdim hretain hσ (0:Ambient (J+1)) (by simp) (by simp) v hv
  have hAi : Integrable A (angularFrequencyMeasure (n+((J+1)+K))) := hAmass.1
  have hZi : Integrable Z (angularFrequencyMeasure (n+((J+1)+K))) :=
    primary_frame_profile_indicator_integrable hK e he p t M N (by norm_num : 1≤4) hscaleZ hS
  have hGi : Integrable G (angularFrequencyMeasure (n+((J+1)+K))) :=
    (hAi.add (hZi.const_mul C)).const_mul 8
  have hFG : ∀ᵐ ξ ∂angularFrequencyMeasure (n+((J+1)+K)),F ξ≤G ξ := by
    filter_upwards [primary_gradientLiftWeight_ae_ne_one hK e he] with ξ hξ
    by_cases hs : (primarySupportFrame e he ξ).1.2∈S
    · have hh := mul_le_mul_of_nonneg_left
        (primaryFlatMatrixSymbol_derivative_fourth_pointwise (m := m) hK e he hρ hσ p t ξ v hv hξ) (hW0 ξ)
      dsimp only [F,G,A,Z]
      rw [ite_eq_left hs,ite_eq_left hs]
      convert hh using 1; dsimp only [C,R,eK]; ring
    · have hb : primaryAmbientMainWeight e he m ρ σ ξ=0 := by
        by_contra hb
        exact hs (primaryAmbientMainWeight_support e he hρ hρ' hσ hb)
      have hd := (primaryFlatMatrixSymbol_line_derivative (m := m) hK e he hρ hσ p t ξ v hξ).2
      simp only [hb,zero_pow (by norm_num : 2≠0),zero_mul,mul_zero,zero_smul,zero_add] at hd
      dsimp only [F,G,A,Z]
      simp only [ite_eq_right hs,hd,norm_zero,zero_pow (by norm_num : 4≠0),mul_zero,add_zero,le_refl]
  have hW : Continuous W := by
    exact (((continuous_const.add (continuous_gradientLiftWeight R eK)).pow M).mul
      ((continuous_const.add (by fun_prop : Continuous
        (fun ξ : Ambient (n+((J+1)+K)) => |‖ξ‖^2-p|))).pow N))
  have hFm : Measurable F := hW.measurable.mul
    ((measurable_primaryFlatMatrixSymbol_lineDerivative e he m ρ σ p t v).norm.pow_const 4)
  have hFi : Integrable F (angularFrequencyMeasure (n+((J+1)+K))) :=
    hGi.mono' hFm.aestronglyMeasurable (hFG.mono fun ξ hξ => by
      rw [Real.norm_of_nonneg (mul_nonneg (hW0 ξ) (by positivity))]
      exact hξ)
  have hcmp := integral_mono_ae hFi hGi hFG
  dsimp only [G] at hcmp
  rw [integral_const_mul,integral_add hAi (hZi.const_mul C),integral_const_mul] at hcmp
  have hZmass := primary_frame_band_profile_mass (m := m) hn hK e he t M N
    (by norm_num : 1≤4) hscaleZ hdim hretain hσ (0:Ambient (J+1)) (by simp)
  have hfast : Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2)≤D := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hZfin : (∫ ξ,Z ξ ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      w*primaryPowerMassConstant t M N 4*D := hZmass.trans
    (mul_le_mul_of_nonneg_left hfast (mul_nonneg
      (radialWeylDensity_pos (by omega)).le (primaryPowerMassConstant_nonneg _ _ _ _)))
  refine ⟨hFi,hcmp.trans ((mul_le_mul_of_nonneg_left (add_le_add hAmass.2
    (mul_le_mul_of_nonneg_left hZfin hC)) (by norm_num : (0:ℝ)≤8)).trans_eq ?_)⟩
  dsimp only [w,D,C,primaryFlatMatrixFourthMassConstant]
  ring

end HighDimPolya

end
end
