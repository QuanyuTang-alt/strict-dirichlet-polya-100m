/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Replacement
import Mathlib.Tactic

/-! # Mixed traces from second order Duhamel estimates -/

/-! ## Uniform scalar midpoint correlation in angular frequencies

The exact Euclidean midpoint shift is |v|²/4. Radial integration keeps
the real dimension parameter d/2, including odd dimensions, and yields
the displacement decay exp(-|v|²/8). This is the scalar product entering
the X_j commutator kernel.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

lemma profile_shift_abs_le (x t : ℝ) :
    profile (x+t) ≤ Real.exp (4*|t|)*profile x :=
  (strictMono_profile.monotone (show x+t≤x+|t| by linarith only [le_abs_self t])).trans
    (profile_shift_le x (abs_nonneg t))

lemma exponential_radial_profile_fourth_le (s : ℝ) :
    Real.exp (if s≤0 then s/2 else s)*profile (-s)^4 ≤ profileFourthEnvelope s := by
  by_cases hs : s≤0
  · rw [ite_eq_left hs,profileFourthEnvelope,ite_eq_left hs]
    have hf := pow_le_pow_left₀ (profile_pos _).le
      (profile_le_exp_sixteenth (neg_nonneg.mpr hs)) 4
    apply (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans_eq
    rw [mul_pow,← Real.exp_natCast_mul]
    norm_num only [Nat.cast_ofNat,show (16:ℝ)^4=65536 by norm_num]
    rw [← mul_assoc,mul_comm (Real.exp (s/2)) (65536:ℝ),mul_assoc,← Real.exp_add]
    congr 1
    ring_nf
  · rw [ite_eq_right hs,profileFourthEnvelope,ite_eq_right hs]
    have hf := pow_le_pow_left₀ (profile_pos _).le (profile_le_exp (-s)) 4
    have h := mul_le_mul_of_nonneg_left hf (Real.exp_pos s).le
    rw [← Real.exp_natCast_mul,← Real.exp_add] at h
    norm_num only [Nat.cast_ofNat] at h
    exact h.trans (Real.exp_le_exp.mpr (by nlinarith [lt_of_not_ge hs]))

lemma radialDensity_midpoint_shift_le {p : ℝ} (hp : 2≤p)
    {h : ℝ} (hh : 0≤h) (s : ℝ) :
    radialDensity p s ≤ Real.exp (-h/2)*
      Real.exp (if s+h≤0 then (s+h)/2 else s+h) := by
  apply (radialDensity_bounds hp s).2.trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  by_cases hs : s≤0
  · rw [ite_eq_left hs]
    split_ifs <;> linarith
  · rw [ite_eq_right hs,ite_eq_right (by linarith : ¬s+h≤0)]
    linarith

lemma radialDensity_midpoint_fourth_le {p : ℝ} (hp : 2≤p)
    {h : ℝ} (hh : 0≤h) (t s : ℝ) :
    radialDensity p s*profile (t-s-h)^4 ≤
      Real.exp (16*|t|)*Real.exp (-h/2)*profileFourthEnvelope (s+h) := by
  have hf : profile (t-s-h)^4 ≤ Real.exp (16*|t|)*profile (-(s+h))^4 := by
    have ht := pow_le_pow_left₀ (profile_pos _).le (profile_shift_abs_le (-(s+h)) t) 4
    rw [mul_pow,← Real.exp_natCast_mul] at ht
    norm_num only [Nat.cast_ofNat] at ht
    convert ht using 1 <;> congr 1 <;> ring_nf
  have hρ := radialDensity_midpoint_shift_le hp hh s
  calc
    _ ≤ (Real.exp (-h/2)*Real.exp (if s+h≤0 then (s+h)/2 else s+h))*
        (Real.exp (16*|t|)*profile (-(s+h))^4) :=
      mul_le_mul hρ hf (pow_nonneg (profile_pos _).le 4) (by positivity)
    _ = (Real.exp (16*|t|)*Real.exp (-h/2))*
        (Real.exp (if s+h≤0 then (s+h)/2 else s+h)*profile (-(s+h))^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exponential_radial_profile_fourth_le (s+h))
      (by positivity)

def scalarMidpointFourthConstant (t : ℝ) : ℝ :=
  Real.exp (16*|t|)*∫ s,profileFourthEnvelope s

lemma scalarMidpointFourthConstant_nonneg (t : ℝ) :
    0 ≤ scalarMidpointFourthConstant t :=
  mul_nonneg (Real.exp_pos _).le (integral_nonneg profileFourthEnvelope_nonneg)

set_option maxHeartbeats 800000 in
theorem angular_shifted_profile_fourth_uniform {d : ℕ} (hd : 4≤d)
    (t h : ℝ) (hh : 0≤h) :
    Integrable (fun x : Ambient d => profile (t- (‖x‖^2-(d:ℝ)/2)-h)^4)
      (angularFrequencyMeasure d) ∧
    (∫ x : Ambient d,profile (t- (‖x‖^2-(d:ℝ)/2)-h)^4
      ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*scalarMidpointFourthConstant t*Real.exp (-h/2) := by
  have hdim : 0<d := by omega
  have hp : (2:ℝ)≤(d:ℝ)/2 := by
    have h : (4:ℝ)≤d := by exact_mod_cast hd
    linarith
  let C := Real.exp (16*|t|)
  have hi : Integrable (fun x : Ambient d => profile (t- (‖x‖^2-(d:ℝ)/2)-h)^4)
      (angularFrequencyMeasure d) := by
    apply ((integrable_radialSymbol_fourth d).const_mul C).mono'
      ((continuous_profile.comp (by fun_prop)).pow 4).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      change ‖profile (t- (‖x‖^2-(d:ℝ)/2)-h)^4‖ ≤ C*radialSymbol d x^4
      rw [Real.norm_of_nonneg (pow_nonneg (profile_pos _).le 4)]
      have hf := pow_le_pow_left₀ (profile_pos _).le
        ((strictMono_profile.monotone (show
          t- (‖x‖^2-(d:ℝ)/2)-h ≤ ((d:ℝ)/2-‖x‖^2)+t by linarith)).trans
          (profile_shift_abs_le ((d:ℝ)/2-‖x‖^2) t)) 4
      rw [mul_pow,← Real.exp_natCast_mul] at hf
      norm_num only [Nat.cast_ofNat] at hf
      simpa only [C,radialSymbol,show (4:ℝ)*(4*|t|)=16*|t| by ring] using hf
  refine ⟨hi,?_⟩
  have hmajor : Integrable (fun s : ℝ =>
      Real.exp (16*|t|)*Real.exp (-h/2)*profileFourthEnvelope (s+h)) :=
    (integrable_profileFourthEnvelope.comp_add_right h).const_mul _
  have hactual : Integrable (fun s : ℝ => radialDensity ((d:ℝ)/2) s*profile (t-s-h)^4) := by
    apply hmajor.mono' (by
      exact ((measurable_radialDensity _).mul
        ((continuous_profile.comp (by fun_prop)).pow 4).measurable).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (mul_nonneg (radialDensity_bounds hp s).1
        (pow_nonneg (profile_pos _).le 4))]
      exact radialDensity_midpoint_fourth_le hp hh t s
  have ht := integral_mono hactual hmajor (radialDensity_midpoint_fourth_le hp hh t)
  rw [integral_const_mul,integral_add_right_eq_self] at ht
  have he := angular_integral_radialDensity hdim (fun s => profile (t-s-h)^4)
  rw [he]
  apply (mul_le_mul_of_nonneg_left ht (radialWeylDensity_pos hdim).le).trans_eq
  dsimp [scalarMidpointFourthConstant]
  ring

set_option maxHeartbeats 800000 in
/-- The shifted scalar endpoint correlation, with a constant
independent of the domain, dimension and translation. -/
theorem actualScalar_midpoint_correlation_uniform {d : ℕ} (hd : 4≤d)
    (t : ℝ) (r v : Ambient d) :
    Integrable (fun x : Ambient d =>
      profile (t- (‖x+r‖^2-(d:ℝ)/2))^2*
      profile (t- (‖x+v+r‖^2-(d:ℝ)/2))^2) (angularFrequencyMeasure d) ∧
    (∫ x : Ambient d,profile (t- (‖x+r‖^2-(d:ℝ)/2))^2*
      profile (t- (‖x+v+r‖^2-(d:ℝ)/2))^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*scalarMidpointFourthConstant t*Real.exp (-‖v‖^2/8) := by
  let F := fun x : Ambient d => profile (t- (‖x+r‖^2-(d:ℝ)/2))^2*
    profile (t- (‖x+v+r‖^2-(d:ℝ)/2))^2
  let H := fun x : Ambient d =>
    profile (t- (‖x+(r+(1/2:ℝ) • v)‖^2-(d:ℝ)/2)-‖v‖^2/4)^4
  have hu := angular_shifted_profile_fourth_uniform hd t (‖v‖^2/4) (by positivity)
  have hiH : Integrable H (angularFrequencyMeasure d) := hu.1.comp_add_right (r+(1/2:ℝ) • v)
  have hb (x : Ambient d) : F x ≤ H x := by
    have h := pow_le_pow_left₀
      (mul_nonneg (profile_pos _).le (profile_pos _).le)
      (radial_profile_correlation_le ((d:ℝ)/2+t) (x+r) v) 2
    have he1 : t- (‖x+r‖^2-(d:ℝ)/2)=(d:ℝ)/2+t-‖x+r‖^2 := by ring
    have he2 : t- (‖x+v+r‖^2-(d:ℝ)/2)=(d:ℝ)/2+t-‖x+r+v‖^2 := by
      rw [add_right_comm x v r]; ring
    have he3 : t- (‖x+(r+(1/2:ℝ) • v)‖^2-(d:ℝ)/2)-‖v‖^2/4=
        (d:ℝ)/2+t-‖x+r+(1/2:ℝ) • v‖^2-‖v‖^2/4 := by
      rw [show x+(r+(1/2:ℝ) • v)=x+r+(1/2:ℝ) • v by abel]; ring
    dsimp only [F,H]
    rw [he1,he2,he3]
    simpa only [mul_pow,← pow_mul] using h
  have hiF : Integrable F (angularFrequencyMeasure d) := by
    apply hiH.mono' (((continuous_profile.comp (by fun_prop)).pow 2).mul
      ((continuous_profile.comp (by fun_prop)).pow 2)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      change ‖profile (t- (‖x+r‖^2-(d:ℝ)/2))^2*
        profile (t- (‖x+v+r‖^2-(d:ℝ)/2))^2‖ ≤ H x
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hb x
  refine ⟨hiF,(integral_mono hiF hiH hb).trans ?_⟩
  change (∫ x : Ambient d, (fun y : Ambient d =>
    profile (t- (‖y‖^2-(d:ℝ)/2)-‖v‖^2/4)^4) (x+(r+(1/2:ℝ) • v))
      ∂angularFrequencyMeasure d) ≤ _
  rw [integral_add_right_eq_self
    (fun y : Ambient d => profile (t- (‖y‖^2-(d:ℝ)/2)-‖v‖^2/4)^4)
    (r+(1/2:ℝ) • v) (μ := angularFrequencyMeasure d)]
  convert hu.2 using 1; congr 2; ring

lemma squaredDisplacement_midpoint_heat_bound {a : ℝ} (ha : 0≤a) :
    a*Real.exp (-a/8) ≤ 40*(1-Real.exp (-a/4)) := by
  have hgauss : 0≤Real.exp (-a/8) := (Real.exp_pos _).le
  have hcap : a*Real.exp (-a/8) ≤ 8 := by
    have h := mul_le_mul_of_nonneg_right
      (show a ≤ 8*Real.exp (a/8) by linarith only [Real.add_one_le_exp (a/8)]) hgauss
    have he : 8*Real.exp (a/8)*Real.exp (-a/8)=8 := by
      rw [mul_assoc,← Real.exp_add]
      rw [show a/8+ -a/8=0 by ring,Real.exp_zero]
      norm_num
    exact h.trans_eq he
  have hm : a*Real.exp (-a/8) ≤ 8*min 1 a := by
    by_cases h : a≤1
    · rw [min_eq_right h]
      have he := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by linarith : -a/8≤0)) ha
      nlinarith only [he,ha]
    · rw [min_eq_left (le_of_not_ge h),mul_one]
      exact hcap
  exact hm.trans ((mul_le_mul_of_nonneg_left (min_one_le_gaussianLoss ha)
    (by norm_num : (0:ℝ)≤8)).trans_eq (by ring))

/-- The summed coordinate displacement factor retains a uniform heat-loss
bound. This is the scalar kernel integral, before outside P factors. -/
theorem actualScalar_coordinate_kernel_translation_uniform {d : ℕ} (hd : 4≤d)
    (t : ℝ) (r v : Ambient d) :
    ‖v‖^2*(∫ x : Ambient d,profile (t- (‖x+r‖^2-(d:ℝ)/2))^2*
      profile (t- (‖x+v+r‖^2-(d:ℝ)/2))^2 ∂angularFrequencyMeasure d) ≤
      40*scalarMidpointFourthConstant t*radialWeylDensity d*
        (1-Real.exp (-‖v‖^2/4)) := by
  have hw := (radialWeylDensity_pos (show 0<d by omega)).le
  have hC := scalarMidpointFourthConstant_nonneg t
  have h := mul_le_mul_of_nonneg_left
    (actualScalar_midpoint_correlation_uniform hd t r v).2 (sq_nonneg ‖v‖)
  have hh := mul_le_mul_of_nonneg_left
    (squaredDisplacement_midpoint_heat_bound (sq_nonneg ‖v‖))
      (mul_nonneg hw hC)
  apply h.trans
  convert hh using 1 <;> ring

set_option maxHeartbeats 800000 in
/-- The summed X-coordinate kernel mass has a domain- and
dimension-uniform Wα bound, with the exact angular normalization.
Its identification with the raw two-multiplier commutator is separate. -/
theorem actualScalar_coordinate_kernel_mass_uniform {d : ℕ} (hd : 4≤d)
    (t : ℝ) (r : Ambient d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    volume Ω*(∫⁻ v,ENNReal.ofReal (‖v‖^2*
      (∫ x : Ambient d,profile (t- (‖x+r‖^2-(d:ℝ)/2))^2*
        profile (t- (‖x+v+r‖^2-(d:ℝ)/2))^2 ∂angularFrequencyMeasure d))
      ∂fourierIntensityMeasure Ω) ≤
      ENNReal.ofReal (40*scalarMidpointFourthConstant t*
        weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hdim : 0<d := by omega
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C := 40*scalarMidpointFourthConstant t*radialWeylDensity d
  let L := fun v : Ambient d => 1-Real.exp (-‖v‖^2/4)
  have hC : 0≤C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (by norm_num) (scalarMidpointFourthConstant_nonneg t))
      (radialWeylDensity_pos hdim).le
  have hL (v : Ambient d) : 0≤L v := by
    dsimp [L]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg ‖v‖]))
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by dsimp [L]; fun_prop) 1
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hL v)]
      dsimp [L]
      linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C*heatDeficit Ω ((d:ℝ)/2))=
      ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hdim hs hp hf]
    change ENNReal.ofReal (C*∫ v,L v ∂fourierIntensityMeasure Ω)=_
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Filter.Eventually.of_forall fun v => mul_nonneg hC (hL v))
  have hle := lintegral_mono (μ := fourierIntensityMeasure Ω) (fun v =>
    ENNReal.ofReal_le_ofReal (actualScalar_coordinate_kernel_translation_uniform hd t r v))
  change _ ≤ ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω at hle
  rw [← hInt] at hle
  have hm := mul_le_mul_right hle (volume Ω)
  have hV : ENNReal.ofReal (realVolume Ω)=volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  rw [← hV,← ENNReal.ofReal_mul (show 0≤realVolume Ω from ENNReal.toReal_nonneg)] at hm
  have he : realVolume Ω*(C*heatDeficit Ω ((d:ℝ)/2))=
      40*scalarMidpointFourthConstant t*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
    dsimp [C,weylTerm,radialWeylDensity]
    ring
  rw [he,hV] at hm
  exact hm

end HighDimPolya

end
end

/-! ## The fourth radial moment at a displaced midpoint

The displacement decay and the p² radius factor are kept together.
Spherical symmetry will reduce the directional part by the true dimension.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

def profileFourthRadiusEnvelope (s : ℝ) : ℝ :=
  if s≤0 then 65536*Real.exp (s/4) else Real.exp (-5*s)

lemma profileFourthRadiusEnvelope_nonneg (s : ℝ) :
    0≤profileFourthRadiusEnvelope s := by
  unfold profileFourthRadiusEnvelope
  split <;> positivity

lemma integrable_profileFourthRadiusEnvelope :
    Integrable profileFourthRadiusEnvelope := by
  rw [← integrableOn_univ,← Iic_union_Ioi (a := (0:ℝ)),integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun s : ℝ => 65536*Real.exp ((1/4)*s)) (Iic 0) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<1/4) 0).const_mul 65536
    apply hi.congr_fun _ measurableSet_Iic
    intro s hs
    simp only [profileFourthRadiusEnvelope,ite_eq_left (show s≤0 from hs)]
    congr 2
    ring
  · have hi := integrableOn_exp_mul_Ioi (by norm_num : (-5:ℝ)<0) 0
    apply hi.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [profileFourthRadiusEnvelope,ite_eq_right (not_le.mpr (show 0<s from hs))]

lemma radialDensity_midpoint_radius_fourth_le {p : ℝ} (hp : 2≤p)
    {h : ℝ} (hh : 0≤h) (t s : ℝ) :
    radialDensity p s*((p+s)^2*profile (t-s-h)^4) ≤
      p^2*Real.exp (16*|t|)*Real.exp (-h/2)*profileFourthRadiusEnvelope (s+h) := by
  by_cases hs : -p<s
  · have hps : 0≤p+s := by linarith
    have hb := radialDensity_midpoint_fourth_le hp hh t s
    by_cases hq : s+h≤0
    · have hr : (p+s)^2≤p^2 :=
        pow_le_pow_left₀ hps (by linarith : p+s≤p) 2
      rw [profileFourthRadiusEnvelope,ite_eq_left hq]
      rw [profileFourthEnvelope,ite_eq_left hq] at hb
      calc
        _ = (p+s)^2*(radialDensity p s*profile (t-s-h)^4) := by ring
        _ ≤ p^2*(Real.exp (16*|t|)*Real.exp (-h/2)*(65536*Real.exp ((s+h)/4))) :=
          mul_le_mul hr hb
            (mul_nonneg (radialDensity_bounds hp s).1 (by positivity)) (by positivity)
        _ = _ := by ring
    · have hq0 : 0 ≤ s+h := (lt_of_not_ge hq).le
      have hr : p+s ≤ p*Real.exp (s+h) := by
        have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s+h))
          (by linarith : 0≤p)
        have hmul : s+h≤p*(s+h) := by nlinarith only [hp,hq0]
        nlinarith only [he,hmul,hh]
      have hr2 := pow_le_pow_left₀ hps hr 2
      rw [profileFourthRadiusEnvelope,ite_eq_right hq]
      rw [profileFourthEnvelope,ite_eq_right hq] at hb
      calc
        _ = (p+s)^2*(radialDensity p s*profile (t-s-h)^4) := by ring
        _ ≤ (p*Real.exp (s+h))^2*
            (Real.exp (16*|t|)*Real.exp (-h/2)*Real.exp (-7*(s+h))) :=
          mul_le_mul hr2 hb
            (mul_nonneg (radialDensity_bounds hp s).1 (by positivity)) (by positivity)
        _ = _ := by
          rw [mul_pow,← Real.exp_natCast_mul]
          norm_num only [Nat.cast_ofNat]
          rw [show p^2*Real.exp (2*(s+h))*
            (Real.exp (16*|t|)*Real.exp (-h/2)*Real.exp (-7*(s+h)))=
              p^2*Real.exp (16*|t|)*Real.exp (-h/2)*
                (Real.exp (2*(s+h))*Real.exp (-7*(s+h))) by ring,
            ← Real.exp_add,show 2*(s+h)+ -7*(s+h)= -5*(s+h) by ring]
  · have hz : radialDensity p s=0 := by simp only [radialDensity,ite_eq_right hs]
    rw [hz,zero_mul]
    exact mul_nonneg (by positivity) (profileFourthRadiusEnvelope_nonneg _)

def scalarMidpointRadiusConstant (t : ℝ) : ℝ :=
  Real.exp (16*|t|)*∫ s,profileFourthRadiusEnvelope s

lemma scalarMidpointRadiusConstant_nonneg (t : ℝ) :
    0 ≤ scalarMidpointRadiusConstant t :=
  mul_nonneg (Real.exp_pos _).le (integral_nonneg profileFourthRadiusEnvelope_nonneg)

lemma radius_fourth_profile_gaussian (p t h a : ℝ) (ha : 0≤a) (hh : 0≤h) :
    a^2*profile (t-(a-p)-h)^4 ≤ Real.exp (16*(t+p))*Real.exp (-14*a) := by
  have haexp : a≤Real.exp a := by linarith only [Real.add_one_le_exp a]
  have hr := pow_le_pow_left₀ ha haexp 2
  have hg := pow_le_pow_left₀ (profile_pos _).le
    ((strictMono_profile.monotone (show t-(a-p)-h≤t+p-a by linarith)).trans
      (profile_le_exp (t+p-a))) 4
  apply (mul_le_mul hr hg (by positivity) (by positivity)).trans_eq
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul]
  norm_num only [Nat.cast_ofNat]
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem angular_midpoint_radius_fourth_uniform {d : ℕ} (hd : 4≤d)
    (t h : ℝ) (hh : 0≤h) :
    Integrable (fun x : Ambient d =>
      ‖x‖^4*profile (t-(‖x‖^2-(d:ℝ)/2)-h)^4) (angularFrequencyMeasure d) ∧
    (∫ x : Ambient d,‖x‖^4*profile (t-(‖x‖^2-(d:ℝ)/2)-h)^4
      ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*((d:ℝ)/2)^2*scalarMidpointRadiusConstant t*Real.exp (-h/2) := by
  have hdim : 0<d := by omega
  have hp : (2:ℝ)≤(d:ℝ)/2 := by
    have h : (4:ℝ)≤d := by exact_mod_cast hd
    linarith
  have hi : Integrable (fun x : Ambient d =>
      ‖x‖^4*profile (t-(‖x‖^2-(d:ℝ)/2)-h)^4) (angularFrequencyMeasure d) := by
    apply ((integrable_angular_gaussian (d := d) (by norm_num : (0:ℝ)<14)).const_mul
      (Real.exp (16*(t+(d:ℝ)/2)))).mono'
        ((continuous_norm.pow 4).mul
          ((continuous_profile.comp (by fun_prop)).pow 4)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      change ‖‖x‖^4*profile (t-(‖x‖^2-(d:ℝ)/2)-h)^4‖ ≤
        Real.exp (16*(t+(d:ℝ)/2))*Real.exp (-14*‖x‖^2)
      rw [Real.norm_of_nonneg (by positivity)]
      simpa only [← pow_mul,show 2*2=4 by norm_num] using
        radius_fourth_profile_gaussian ((d:ℝ)/2) t h (‖x‖^2) (sq_nonneg _) hh
  refine ⟨hi,?_⟩
  have hmajor : Integrable (fun s : ℝ => ((d:ℝ)/2)^2*Real.exp (16*|t|)*
      Real.exp (-h/2)*profileFourthRadiusEnvelope (s+h)) :=
    (integrable_profileFourthRadiusEnvelope.comp_add_right h).const_mul _
  have hactual : Integrable (fun s : ℝ => radialDensity ((d:ℝ)/2) s*
      (((d:ℝ)/2+s)^2*profile (t-s-h)^4)) := by
    apply hmajor.mono' (by
      exact ((measurable_radialDensity _).mul
        (((by fun_prop : Continuous (fun s : ℝ => ((d:ℝ)/2+s)^2)).mul
          ((continuous_profile.comp (by fun_prop)).pow 4)).measurable)).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (mul_nonneg (radialDensity_bounds hp s).1 (by positivity))]
      exact radialDensity_midpoint_radius_fourth_le hp hh t s
  have ht := integral_mono hactual hmajor (radialDensity_midpoint_radius_fourth_le hp hh t)
  rw [integral_const_mul,integral_add_right_eq_self] at ht
  have he := angular_integral_radialDensity hdim
    (fun s => (((d:ℝ)/2+s)^2*profile (t-s-h)^4))
  have hl : (∫ x : Ambient d,‖x‖^4*profile (t-(‖x‖^2-(d:ℝ)/2)-h)^4
      ∂angularFrequencyMeasure d)=
      radialWeylDensity d*(∫ s,radialDensity ((d:ℝ)/2) s*
        (((d:ℝ)/2+s)^2*profile (t-s-h)^4)) := by
    convert he using 1
    · congr 1
      funext x
      congr 1
      ring
    · rfl
  rw [hl]
  apply (mul_le_mul_of_nonneg_left ht (radialWeylDensity_pos hdim).le).trans_eq
  dsimp [scalarMidpointRadiusConstant]
  ring

end HighDimPolya

end
end

/-! ## A global bound for the logarithmic derivative

This controls b/g in the Y-coordinate kernel. The derivative and
all bounds are proved from the profile, not supplied as premises.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya

lemma profileRatio_le_four (x : ℝ) : profileRatio x ≤ 4 := by
  exact (div_le_iff₀ (profile_pos x)).mpr (profileSlope_le_four_profile x)

lemma profileRatio_mul_profile (x : ℝ) :
    profileRatio x*profile x=profileSlope x := by
  exact div_mul_cancel₀ _ (profile_pos x).ne'

lemma profileSlope_derivative_le_four (x : ℝ) :
    4*Real.exp (4*x)/(1+Real.exp (4*x))^2 ≤ 4*profileSlope x := by
  have he := Real.exp_pos (4*x)
  have hd : 0<1+Real.exp (4*x) := by positivity
  apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
  dsimp [profileSlope]
  field_simp
  nlinarith only [he]

lemma norm_deriv_profileRatio_le (x : ℝ) : ‖deriv profileRatio x‖ ≤ (32:ℝ) := by
  rw [(hasDerivAt_profileRatio x).deriv,Real.norm_eq_abs]
  have hp := profile_pos x
  have hb := profileSlope_pos x
  have hb4 := profileSlope_le_four_profile x
  have hd := profileSlope_derivative_le_four x
  have hd0 : 0≤4*Real.exp (4*x)/(1+Real.exp (4*x))^2 := by positivity
  apply (abs_le).mpr
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
    nlinarith only [mul_nonneg hd0 hp.le,
      mul_le_mul hb4 hb4 hb.le (by positivity : 0≤4*profile x)]
  · apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hd hp.le,
      mul_le_mul_of_nonneg_right hb4 hp.le,sq_nonneg (profileSlope x)]

theorem profileRatio_lipschitz : LipschitzWith 32 profileRatio := by
  apply lipschitzWith_of_nnNorm_deriv_le
    (fun x => (hasDerivAt_profileRatio x).differentiableAt)
  intro x
  exact_mod_cast norm_deriv_profileRatio_le x

lemma profileRatio_sub_bound (x y : ℝ) :
    |profileRatio x-profileRatio y| ≤ 32*|x-y| := by
  simpa only [Real.norm_eq_abs,NNReal.coe_ofNat] using
    profileRatio_lipschitz.norm_sub_le x y

end HighDimPolya

end
end

/-! ## The vector Y kernel, with its directional radius moment

This is an alternative proof of the vector estimate in manuscript line
121. It uses the logarithmic derivative and exact second spherical moment
at the midpoint, retaining a single factor p rather than p².
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

def scalarYCenteredKernel {d : ℕ} (p t : ℝ) (v u : Ambient d) : Ambient d :=
  profile (t-(‖u-(1/2:ℝ) • v‖^2-p)) •
      (profileSlope (t-(‖u+(1/2:ℝ) • v‖^2-p)) • (u+(1/2:ℝ) • v))-
    profileSlope (t-(‖u-(1/2:ℝ) • v‖^2-p)) •
      (profile (t-(‖u+(1/2:ℝ) • v‖^2-p)) • (u-(1/2:ℝ) • v))

lemma scalar_midpoint_argument_sub {d : ℕ} (p t : ℝ) (v u : Ambient d) :
    (t-(‖u+(1/2:ℝ) • v‖^2-p))-(t-(‖u-(1/2:ℝ) • v‖^2-p)) =
      -2*⟪u,v⟫_ℝ := by
  rw [norm_add_sq_real,norm_sub_sq_real,inner_smul_right,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  ring

set_option maxHeartbeats 800000 in
lemma scalarYCenteredKernel_pointwise {d : ℕ} (p t : ℝ) (v u : Ambient d) :
    ‖scalarYCenteredKernel p t v u‖^2 ≤
      (8192*‖u‖^2*⟪u,v⟫_ℝ^2+32*‖v‖^2)*
        profile (t-(‖u‖^2-p)-‖v‖^2/4)^4 := by
  let a := t-(‖u-(1/2:ℝ) • v‖^2-p)
  let b := t-(‖u+(1/2:ℝ) • v‖^2-p)
  let c := profile a*profile b
  have hβ : |profileRatio b-profileRatio a| ≤ 64*|⟪u,v⟫_ℝ| := by
    have h := profileRatio_sub_bound b a
    have he : b-a= -2*⟪u,v⟫_ℝ := scalar_midpoint_argument_sub p t v u
    rw [he,abs_mul] at h
    norm_num at h
    exact h.trans_eq (by ring)
  have hβ2 : (profileRatio b-profileRatio a)^2 ≤ 4096*⟪u,v⟫_ℝ^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hβ 2
    simpa only [mul_pow,sq_abs,show (64:ℝ)^2=4096 by norm_num] using h
  have hs : |(profileRatio b+profileRatio a)/2| ≤ 4 := by
    rw [abs_of_nonneg (div_nonneg
      (add_nonneg (profileRatio_pos b).le (profileRatio_pos a).le) (by norm_num))]
    linarith only [profileRatio_le_four b,profileRatio_le_four a]
  have hs2 : ((profileRatio b+profileRatio a)/2)^2 ≤ 16 := by
    simpa only [sq_abs,show (4:ℝ)^2=16 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) hs 2
  have he : scalarYCenteredKernel p t v u=
      c • ((profileRatio b-profileRatio a) • u+
        ((profileRatio b+profileRatio a)/2) • v) := by
    have ha := profileRatio_mul_profile a
    have hb := profileRatio_mul_profile b
    unfold scalarYCenteredKernel
    change profile a • (profileSlope b • (u+(1/2:ℝ) • v))-
      profileSlope a • (profile b • (u-(1/2:ℝ) • v))=_
    rw [← ha,← hb]
    ext j
    simp only [PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul,c]
    ring
  have hn := norm_add_sq_le_two ((profileRatio b-profileRatio a) • u)
    (((profileRatio b+profileRatio a)/2) • v)
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hn
  have hn' : ‖(profileRatio b-profileRatio a) • u+
      ((profileRatio b+profileRatio a)/2) • v‖^2 ≤
      8192*‖u‖^2*⟪u,v⟫_ℝ^2+32*‖v‖^2 := by
    nlinarith only [hn,mul_le_mul_of_nonneg_right hβ2 (sq_nonneg ‖u‖),
      mul_le_mul_of_nonneg_right hs2 (sq_nonneg ‖v‖)]
  have hc : c^2 ≤ profile (t-(‖u‖^2-p)-‖v‖^2/4)^4 := by
    have h := radial_profile_correlation_le (p+t) (u-(1/2:ℝ) • v) v
    have hx : u-(1/2:ℝ) • v+v=u+(1/2:ℝ) • v := by module
    have hm : u-(1/2:ℝ) • v+(1/2:ℝ) • v=u := by module
    rw [hx,hm] at h
    have ha : p+t-‖u-(1/2:ℝ) • v‖^2=a := by dsimp [a]; ring
    have hb : p+t-‖u+(1/2:ℝ) • v‖^2=b := by dsimp [b]; ring
    have hm' : p+t-‖u‖^2-‖v‖^2/4=t-(‖u‖^2-p)-‖v‖^2/4 := by ring
    rw [ha,hb,hm'] at h
    simpa only [← pow_mul,show 2*2=4 by norm_num,c] using
      pow_le_pow_left₀ (mul_nonneg (profile_pos a).le (profile_pos b).le) h 2
  rw [he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  exact (mul_le_mul (le_refl (c^2)) hn' (sq_nonneg _) (sq_nonneg c)).trans
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (mul_comm _ _))

set_option maxHeartbeats 800000 in
theorem angular_midpoint_directional_radius_uniform {d : ℕ} (hd : 4≤d)
    (t h : ℝ) (hh : 0≤h) (v : Ambient d) :
    Integrable (fun u : Ambient d =>
      ‖u‖^2*⟪u,v⟫_ℝ^2*profile (t-(‖u‖^2-(d:ℝ)/2)-h)^4)
        (angularFrequencyMeasure d) ∧
    (∫ u : Ambient d,‖u‖^2*⟪u,v⟫_ℝ^2*
      profile (t-(‖u‖^2-(d:ℝ)/2)-h)^4 ∂angularFrequencyMeasure d) ≤
      (d:ℝ)/4*‖v‖^2*radialWeylDensity d*scalarMidpointRadiusConstant t*Real.exp (-h/2) := by
  let F : ℝ → ℝ := fun a => a*profile (t-(a-(d:ℝ)/2)-h)^4
  have hm : Measurable F :=
    (continuous_id.mul ((continuous_profile.comp (by fun_prop)).pow 4)).measurable
  have hi : Integrable (fun u : Ambient d => F (‖u‖^2)*‖u‖^2)
      (angularFrequencyMeasure d) := by
    convert (angular_midpoint_radius_fourth_uniform hd t h hh).1 using 1
    funext u
    dsimp [F]
    ring
  have hiD := integrable_radial_direction F hm hi v
  have hi' : Integrable (fun u : Ambient d =>
      ‖u‖^2*⟪u,v⟫_ℝ^2*profile (t-(‖u‖^2-(d:ℝ)/2)-h)^4)
        (angularFrequencyMeasure d) := by
    convert hiD using 1
    funext u
    dsimp [F]
    ring
  refine ⟨hi',?_⟩
  have he := radial_direction_second_moment F hm hi v
  have he' : (d:ℝ)*(∫ u : Ambient d,‖u‖^2*⟪u,v⟫_ℝ^2*
      profile (t-(‖u‖^2-(d:ℝ)/2)-h)^4 ∂angularFrequencyMeasure d)=
      ‖v‖^2*(∫ u : Ambient d,‖u‖^4*profile (t-(‖u‖^2-(d:ℝ)/2)-h)^4
        ∂angularFrequencyMeasure d) := by
    convert he using 1 <;> congr 1 <;> apply integral_congr_ae <;>
      exact Filter.Eventually.of_forall (fun u => by dsimp [F]; ring)
  have ht := mul_le_mul_of_nonneg_left
    (angular_midpoint_radius_fourth_uniform hd t h hh).2 (sq_nonneg ‖v‖)
  have hdim : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  apply (mul_le_mul_iff_right₀ hdim).mp
  rw [he']
  exact ht.trans_eq (by ring)

def scalarYKernelConstant (t : ℝ) : ℝ :=
  4096*scalarMidpointRadiusConstant t+32*scalarMidpointFourthConstant t

lemma scalarYKernelConstant_nonneg (t : ℝ) : 0 ≤ scalarYKernelConstant t := by
  dsimp [scalarYKernelConstant]
  exact add_nonneg (mul_nonneg (by norm_num) (scalarMidpointRadiusConstant_nonneg t))
    (mul_nonneg (by norm_num) (scalarMidpointFourthConstant_nonneg t))

set_option maxHeartbeats 800000 in
theorem scalarYCenteredKernel_integral_uniform {d : ℕ} (hd : 4≤d)
    (t : ℝ) (v : Ambient d) :
    Integrable (fun u => ‖scalarYCenteredKernel ((d:ℝ)/2) t v u‖^2)
      (angularFrequencyMeasure d) ∧
    (∫ u,‖scalarYCenteredKernel ((d:ℝ)/2) t v u‖^2 ∂angularFrequencyMeasure d) ≤
      ((d:ℝ)/2)*scalarYKernelConstant t*radialWeylDensity d*
        (‖v‖^2*Real.exp (-‖v‖^2/8)) := by
  let F : Ambient d → ℝ := fun u =>
    profile (t-(‖u‖^2-(d:ℝ)/2)-‖v‖^2/4)^4
  let D : Ambient d → ℝ := fun u => ‖u‖^2*⟪u,v⟫_ℝ^2*F u
  have hF := angular_shifted_profile_fourth_uniform hd t (‖v‖^2/4) (by positivity)
  have hD := angular_midpoint_directional_radius_uniform hd t (‖v‖^2/4) (by positivity) v
  have hiMajor : Integrable (fun u => 8192*D u+(32*‖v‖^2)*F u)
      (angularFrequencyMeasure d) := (hD.1.const_mul 8192).add (hF.1.const_mul _)
  have hb (u : Ambient d) : ‖scalarYCenteredKernel ((d:ℝ)/2) t v u‖^2 ≤
      8192*D u+(32*‖v‖^2)*F u := by
    exact (scalarYCenteredKernel_pointwise ((d:ℝ)/2) t v u).trans_eq (by dsimp [D,F]; ring)
  have hi : Integrable (fun u => ‖scalarYCenteredKernel ((d:ℝ)/2) t v u‖^2)
      (angularFrequencyMeasure d) := by
    apply hiMajor.mono' (by
      unfold scalarYCenteredKernel
      exact (((continuous_profile.comp (by fun_prop)).smul
        ((continuous_profileSlope.comp (by fun_prop)).smul (by fun_prop))).sub
          ((continuous_profileSlope.comp (by fun_prop)).smul
            ((continuous_profile.comp (by fun_prop)).smul (by fun_prop)))).norm.pow 2
              |>.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hb u
  refine ⟨hi,?_⟩
  have ht := integral_mono hi hiMajor hb
  rw [integral_add (hD.1.const_mul 8192) (hF.1.const_mul _),
    integral_const_mul,integral_const_mul] at ht
  apply ht.trans
  have hu := add_le_add (mul_le_mul_of_nonneg_left hD.2 (by norm_num : (0:ℝ)≤8192))
    (mul_le_mul_of_nonneg_left hF.2 (by positivity : 0≤32*‖v‖^2))
  change 8192*(∫ u,D u ∂angularFrequencyMeasure d)+(32*‖v‖^2)*
    (∫ u,F u ∂angularFrequencyMeasure d) ≤ _ at hu
  apply hu.trans
  have hdR : (4:ℝ)≤d := by exact_mod_cast hd
  have hC0 := scalarMidpointFourthConstant_nonneg t
  have hW := (radialWeylDensity_pos (show 0<d by omega)).le
  have he : Real.exp (-(‖v‖^2/4)/2)=Real.exp (-‖v‖^2/8) := by congr 1; ring
  rw [he]
  dsimp [scalarYKernelConstant]
  have hn : 0≤32*scalarMidpointFourthConstant t*radialWeylDensity d*
      (‖v‖^2*Real.exp (-‖v‖^2/8)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) hW)
      (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hz := mul_le_mul_of_nonneg_right
    (show (1:ℝ)≤(d:ℝ)/2 by linarith only [hdR]) hn
  nlinarith only [hz]

end HighDimPolya

end
end

/-! ## The vanishing first-order compression and the second-order integral

The off-diagonal exponential is obtained by differentiating an actual
operator product. Substitution into the existing compression identity
leaves two off-diagonal factors. All endpoints are oriented real endpoints.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace ENNReal
attribute [local fun_prop] continuous_operatorEvolution

section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def offDiagonalEvolutionIntegrand (P X : A) (v s : ℝ) : A :=
  P*operatorEvolution (P*X*P) s*P*X*(1-P)*
    operatorEvolution X (v-s)*(1-P)

lemma continuous_offDiagonalEvolutionIntegrand (P X : A) (v : ℝ) :
    Continuous (offDiagonalEvolutionIntegrand P X v) := by
  unfold offDiagonalEvolutionIntegrand
  fun_prop

attribute [local fun_prop] continuous_offDiagonalEvolutionIntegrand

set_option maxHeartbeats 800000 in
lemma offDiagonalEvolution_path_hasDerivAt (P X : A) (hPP : P*P=P) (v s : ℝ) :
    HasDerivAt (fun z => -(P*operatorEvolution (P*X*P) z*P*
      operatorEvolution X (v-z)*(1-P)))
      (offDiagonalEvolutionIntegrand P X v s) s := by
  have he := operatorEvolution_hasDerivAt (P*X*P) s
  have hf := (operatorEvolution_hasDerivAt_left X (v-s)).scomp s
    ((hasDerivAt_const s v).sub (hasDerivAt_id s))
  have hd := ((((he.const_mul P).mul_const P).mul hf).mul_const (1-P)).neg
  simp only [Function.comp_def, Pi.mul_apply, zero_sub, neg_one_smul] at hd
  convert hd using 1
  unfold offDiagonalEvolutionIntegrand
  have hPa (Y : A) : P*(P*Y)=P*Y := by rw [← mul_assoc,hPP]
  noncomm_ring [hPP,hPa]

set_option maxHeartbeats 800000 in
theorem offDiagonalEvolution_identity (P X : A) (hPP : P*P=P) (v : ℝ) :
    P*operatorEvolution X v*(1-P)=
      ∫ s in (0:ℝ)..v,offDiagonalEvolutionIntegrand P X v s := by
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := v) (fun s _ => offDiagonalEvolution_path_hasDerivAt P X hPP v s)
    ((continuous_offDiagonalEvolutionIntegrand P X v).intervalIntegrable 0 v)
  have hPa (Y : A) : P*(P*Y)=P*Y := by rw [← mul_assoc,hPP]
  have hend : P*operatorEvolution (P*X*P) v*P*(1-P)=0 := by
    noncomm_ring [hPP,hPa]
  simp only [sub_self,sub_zero,operatorEvolution_zero,mul_one,hend,neg_zero,
    zero_sub,neg_neg] at ht
  simpa only [mul_assoc,hPa] using ht.symm

def secondOrderCompressionIntegrand (P X : A) (h v s : ℝ) : A :=
  offDiagonalEvolutionIntegrand P X v s*X*P*
    operatorEvolution (P*X*P) (h-v)*P

lemma continuous_secondOrderCompressionIntegrand (P X : A) (h v : ℝ) :
    Continuous (secondOrderCompressionIntegrand P X h v) := by
  unfold secondOrderCompressionIntegrand
  fun_prop

set_option maxHeartbeats 800000 in
theorem compressionDuhamelIntegrand_secondOrder (P X : A) (hPP : P*P=P)
    (h v : ℝ) :
    compressionDuhamelIntegrand P X h v=
      ∫ s in (0:ℝ)..v,secondOrderCompressionIntegrand P X h v s := by
  let L : A →L[ℝ] A := mulLeftRight ℝ A 1
    (X*P*operatorEvolution (P*X*P) (h-v)*P)
  have hint := (continuous_offDiagonalEvolutionIntegrand P X v).intervalIntegrable
    (μ := volume) 0 v
  have he := L.intervalIntegral_comp_comm hint
  have hL (Y : A) : L Y=Y*X*P*operatorEvolution (P*X*P) (h-v)*P := by
    change 1*Y*(X*P*operatorEvolution (P*X*P) (h-v)*P)=_
    simp only [one_mul,mul_assoc]
  simp only [hL] at he
  rw [← offDiagonalEvolution_identity P X hPP v] at he
  exact he.symm

/-- The first-order P-block is absent: the compression error is exactly
the integral of products containing two off-diagonal couplings. -/
theorem secondOrderCompression_identity (P X : A) (hPP : P*P=P) (h : ℝ) :
    P*operatorEvolution X h*P-P*operatorEvolution (P*X*P) h*P=
      ∫ v in (0:ℝ)..h,∫ s in (0:ℝ)..v,secondOrderCompressionIntegrand P X h v s := by
  rw [compressionDuhamel_identity P X hPP h]
  simp_rw [compressionDuhamelIntegrand_secondOrder P X hPP]

end Algebra

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def secondOrderUnitaryIntegrand (P G : H →L[ℂ] H) (h v s : ℝ) : H →L[ℂ] H :=
  P*operatorEvolution (Complex.I • (P*G*P)) s*P*G*(1-P)*
    operatorEvolution (Complex.I • G) (v-s)*(1-P)*G*P*
      operatorEvolution (Complex.I • (P*G*P)) (h-v)*P

lemma continuous_secondOrderUnitaryIntegrand (P G : H →L[ℂ] H) (h v : ℝ) :
    Continuous (secondOrderUnitaryIntegrand P G h v) := by
  unfold secondOrderUnitaryIntegrand
  fun_prop

lemma secondOrderCompressionIntegrand_imaginary (P G : H →L[ℂ] H) (h v s : ℝ) :
    secondOrderCompressionIntegrand P (Complex.I • G) h v s=
      -secondOrderUnitaryIntegrand P G h v s := by
  unfold secondOrderCompressionIntegrand offDiagonalEvolutionIntegrand
    secondOrderUnitaryIntegrand
  rw [compression_imaginary_generator]
  simp only [mul_smul_comm,smul_mul_assoc,smul_smul,Complex.I_mul_I,neg_one_smul,neg_mul]

theorem secondOrderUnitary_identity (P G : H →L[ℂ] H) (hPP : P*P=P) (h : ℝ) :
    P*operatorEvolution (Complex.I • G) h*P-
      P*operatorEvolution (Complex.I • (P*G*P)) h*P=
      -(∫ v in (0:ℝ)..h,∫ s in (0:ℝ)..v,secondOrderUnitaryIntegrand P G h v s) := by
  rw [← compression_imaginary_generator,secondOrderCompression_identity P _ hPP]
  simp_rw [secondOrderCompressionIntegrand_imaginary,intervalIntegral.integral_neg]

end Hilbert
end HighDimPolya

end
end

/-! ## Absolute traces of the second-order compression error

Two Hilbert--Schmidt factors bound the diagonal series before
integration. The triangular integral has area h²/2 for either sign of h.
The weight is an arbitrary actual bounded operator.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set
open scoped InnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1200000 in
theorem secondOrderUnitary_absolute_integrand {ι : Type*}
    (P G B : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hG : IsSelfAdjoint G) (b : HilbertBasis ι ℂ H) (C : ℝ) (hC : 0 ≤ C)
    (hcomm : hilbertSchmidtEnergy (P*G-G*P) b ≤ ENNReal.ofReal C)
    (h v s : ℝ) :
    Summable (fun i => ‖⟪b i,(B*secondOrderUnitaryIntegrand P G h v s) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,(B*secondOrderUnitaryIntegrand P G h v s) (b i)⟫_ℂ‖) ≤ ‖B‖*C := by
  let Q := 1-P
  let U := operatorEvolution (Complex.I • (P*G*P)) s
  let V := operatorEvolution (Complex.I • G) (v-s)
  let Z := operatorEvolution (Complex.I • (P*G*P)) (h-v)
  let A := P*G*Q
  let D := Q*G*P
  let S := B*(P*U*P*A)
  let T := V*D*Z*P
  have hPn := selfAdjoint_projection_norm_le P hP hPP
  have hQn := selfAdjoint_complement_norm_le P hP hPP
  have hUn := selfAdjoint_operatorEvolution_norm_le (P*G*P) (hG.conjugate_self hP) s
  have hVn := selfAdjoint_operatorEvolution_norm_le G hG (v-s)
  have hZn := selfAdjoint_operatorEvolution_norm_le (P*G*P) (hG.conjugate_self hP) (h-v)
  have hPa (Y : H →L[ℂ] H) : P*(P*Y)=P*Y := by rw [← mul_assoc,hPP]
  have hAe : A=P*(P*G-G*P)*Q := by dsimp [A,Q]; noncomm_ring [hPP,hPa]
  have hDe : D=-(Q*(P*G-G*P)*P) := by dsimp [D,Q]; noncomm_ring [hPP,hPa]
  have hA : hilbertSchmidtEnergy A b ≤ ENNReal.ofReal C := by
    rw [hAe]
    exact (hilbertSchmidtEnergy_mul_right_contraction _ _ b hQn).trans
      ((hilbertSchmidtEnergy_mul_left_contraction _ _ b hPn).trans hcomm)
  have hD : hilbertSchmidtEnergy D b ≤ ENNReal.ofReal C := by
    rw [hDe,hilbertSchmidtEnergy_neg_eq]
    exact (hilbertSchmidtEnergy_mul_right_contraction _ _ b hPn).trans
      ((hilbertSchmidtEnergy_mul_left_contraction _ _ b hQn).trans hcomm)
  have hS : hilbertSchmidtEnergy S b ≤ ENNReal.ofReal (‖B‖^2*C) := by
    apply (hilbertSchmidtEnergy_comp_left B (P*U*P*A) b).trans
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    apply mul_le_mul_right
    rw [mul_assoc,mul_assoc]
    exact (hilbertSchmidtEnergy_mul_left_contraction _ _ b hPn).trans
      ((hilbertSchmidtEnergy_mul_left_contraction _ _ b hUn).trans
        ((hilbertSchmidtEnergy_mul_left_contraction _ _ b hPn).trans hA))
  have hT : hilbertSchmidtEnergy T b ≤ ENNReal.ofReal C := by
    exact (hilbertSchmidtEnergy_mul_right_contraction _ _ b hPn).trans
      ((hilbertSchmidtEnergy_mul_right_contraction _ _ b hZn).trans
        ((hilbertSchmidtEnergy_mul_left_contraction _ _ b hVn).trans hD))
  have hSr : (hilbertSchmidtEnergy S b).toReal ≤ ‖B‖^2*C := by
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) hC)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
  have hTr : (hilbertSchmidtEnergy T b).toReal ≤ C := by
    simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
  have ht := hilbertSchmidt_pair_absolute_trace_sq_le S T b
    (hS.trans_lt ENNReal.ofReal_lt_top) (hT.trans_lt ENNReal.ofReal_lt_top)
  change Summable (fun i => ‖⟪b i,(S*T) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,(S*T) (b i)⟫_ℂ‖)^2 ≤
      (hilbertSchmidtEnergy S b).toReal*(hilbertSchmidtEnergy T b).toReal at ht
  have he : S*T=B*secondOrderUnitaryIntegrand P G h v s := by
    dsimp [S,T,A,D,Q,U,V,Z,secondOrderUnitaryIntegrand]
    noncomm_ring [hPP,hPa]
  rw [he] at ht
  refine ⟨ht.1,?_⟩
  have hh := ht.2.trans (mul_le_mul hSr hTr ENNReal.toReal_nonneg
    (mul_nonneg (sq_nonneg _) hC))
  have hn : 0 ≤ ‖B‖*C := mul_nonneg (norm_nonneg B) hC
  nlinarith only [hh,hn]

set_option maxHeartbeats 800000 in
lemma weightedCompression_secondOrder_inner (P G B : H →L[ℂ] H)
    (hPP : P*P=P) (h v : ℝ) :
    B*compressionDuhamelIntegrand P (Complex.I • G) h v=
      -(∫ s in (0:ℝ)..v,B*secondOrderUnitaryIntegrand P G h v s) := by
  rw [compressionDuhamelIntegrand_secondOrder P _ hPP]
  have hi := (continuous_secondOrderCompressionIntegrand P (Complex.I • G) h v).intervalIntegrable
    (μ := volume) 0 v
  have ht := (ContinuousLinearMap.mul ℝ (H →L[ℂ] H) B).intervalIntegral_comp_comm hi
  change (∫ s in (0:ℝ)..v,B*secondOrderCompressionIntegrand P (Complex.I • G) h v s)=
    B*(∫ s in (0:ℝ)..v,secondOrderCompressionIntegrand P (Complex.I • G) h v s) at ht
  rw [← ht]
  simp_rw [secondOrderCompressionIntegrand_imaginary,mul_neg,intervalIntegral.integral_neg]

theorem secondOrder_absolute_inner_trace {ι : Type*} [Countable ι]
    (P G B : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hG : IsSelfAdjoint G) (b : HilbertBasis ι ℂ H) (C : ℝ) (hC : 0 ≤ C)
    (hcomm : hilbertSchmidtEnergy (P*G-G*P) b ≤ ENNReal.ofReal C) (h v : ℝ) :
    Summable (fun i => ‖⟪b i,(B*compressionDuhamelIntegrand P (Complex.I • G) h v) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,(B*compressionDuhamelIntegrand P (Complex.I • G) h v) (b i)⟫_ℂ‖) ≤
      ‖B‖*C*|v| := by
  have hc : Continuous (fun s => B*secondOrderUnitaryIntegrand P G h v s) :=
    continuous_const.mul (continuous_secondOrderUnitaryIntegrand P G h v)
  have ht := continuousOperatorTrace_intervalIntegral_absolute _ hc b 0 v (‖B‖*C)
    (fun s _ => (secondOrderUnitary_absolute_integrand P G B hP hPP hG b C hC hcomm h v s).1)
    (fun s _ => (secondOrderUnitary_absolute_integrand P G B hP hPP hG b C hC hcomm h v s).2)
  rw [weightedCompression_secondOrder_inner P G B hPP]
  simpa only [neg_apply,inner_neg_right,norm_neg,sub_zero] using ht

/-- The exact unsigned area of the triangle between 0 and h. -/
lemma integral_abs_uIoc_zero (h : ℝ) :
    (∫ v in uIoc (0:ℝ) h,|v|)=h^2/2 := by
  simpa [one_add_one_eq_two] using
    (integral_pow_abs_sub_uIoc (a := (0:ℝ)) (b := h) (n := 1))

set_option maxHeartbeats 1000000 in
/-- The manuscript’s second-order estimate, with an arbitrary actual bounded
weight and no assumed Duhamel, trace, or first-order cancellation estimate. -/
theorem secondOrder_absolute_exponential_trace {ι : Type*} [Countable ι]
    (P G B : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hG : IsSelfAdjoint G) (b : HilbertBasis ι ℂ H) (C : ℝ) (hC : 0 ≤ C)
    (hcomm : hilbertSchmidtEnergy (P*G-G*P) b ≤ ENNReal.ofReal C) (h : ℝ) :
    let T := B*(P*operatorEvolution (Complex.I • G) h*P-
      P*operatorEvolution (Complex.I • (P*G*P)) h*P)
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,T (b i)⟫_ℂ‖) ≤ ‖B‖*C*h^2/2 := by
  dsimp only
  let F (v : ℝ) := B*compressionDuhamelIntegrand P (Complex.I • G) h v
  have hc : Continuous F :=
    continuous_const.mul (continuous_compressionDuhamelIntegrand P (Complex.I • G) h)
  have hi : Integrable F (volume.restrict (uIoc (0:ℝ) h)) := (hc.intervalIntegrable 0 h).def'
  have hbi : Integrable (fun v : ℝ => ‖B‖*C*|v|) (volume.restrict (uIoc (0:ℝ) h)) :=
    ((continuous_const.mul continuous_id.abs).intervalIntegrable 0 h).def'
  have ht := operatorTrace_integral_absolute (volume.restrict (uIoc (0:ℝ) h)) F hi b
    (fun v => ‖B‖*C*|v|) hbi
    (by exact Filter.Eventually.of_forall fun v =>
      (secondOrder_absolute_inner_trace P G B hP hPP hG b C hC hcomm h v).1)
    (by exact Filter.Eventually.of_forall fun v =>
      (secondOrder_absolute_inner_trace P G B hP hPP hG b C hC hcomm h v).2)
  have he (i : ι) : ‖⟪b i,(∫ v in (0:ℝ)..h,F v) (b i)⟫_ℂ‖=
      ‖⟪b i,(∫ v in uIoc (0:ℝ) h,F v) (b i)⟫_ℂ‖ := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    split_ifs <;> simp only [one_smul,neg_one_smul,neg_apply,inner_neg_right,norm_neg]
  have heq : B*(P*operatorEvolution (Complex.I • G) h*P-
      P*operatorEvolution (Complex.I • (P*G*P)) h*P)=∫ v in (0:ℝ)..h,F v := by
    rw [← compression_imaginary_generator,compressionDuhamel_identity P _ hPP]
    exact ((ContinuousLinearMap.mul ℝ (H →L[ℂ] H) B).intervalIntegral_comp_comm
      ((continuous_compressionDuhamelIntegrand P (Complex.I • G) h).intervalIntegrable 0 h)).symm
  rw [heq]
  simp_rw [he]
  refine ⟨ht.1,ht.2.2.trans_eq ?_⟩
  rw [integral_const_mul,integral_abs_uIoc_zero]
  ring

end HighDimPolya

end
end

/-! ## Two-multiplier kernels and compressed commutators

The operator is G P H - H P G on full angular-frequency L².
Its Hilbert-valued row proves the kernel identity on all L²
inputs. Sandwiching by the orthogonal projection gives exactly
the commutator of P G P and P H P.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

def twoMultiplierKernelOperator {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (g h : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  boundedMultiplier _ g*domainFourierProjection hs*boundedMultiplier _ h-
    boundedMultiplier _ h*domainFourierProjection hs*boundedMultiplier _ g

def twoMultiplierKernelRow {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (g h : Lp ℂ ⊤ (angularFrequencyMeasure d)) (ξ : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  conj (g ξ) • adjoint (boundedMultiplier _ h)
    (domainFourierIsometry hs (planeWaveVector Ω ξ))-
  conj (h ξ) • adjoint (boundedMultiplier _ g)
    (domainFourierIsometry hs (planeWaveVector Ω ξ))

lemma twoMultiplierKernelRow_aestronglyMeasurable {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (g h : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    AEStronglyMeasurable (twoMultiplierKernelRow hs g h) (angularFrequencyMeasure d) := by
  have hc := (domainFourierIsometry hs).continuous.comp (continuous_planeWaveVector Ω)
  exact ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)).smul
    (((adjoint (boundedMultiplier _ h)).continuous.comp hc).aestronglyMeasurable)).sub
      ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h)).smul
        (((adjoint (boundedMultiplier _ g)).continuous.comp hc).aestronglyMeasurable))

lemma twoMultiplierKernelOperator_row_coeFn {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (g h : Lp ℂ ⊤ (angularFrequencyMeasure d)) (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    (twoMultiplierKernelOperator hs g h v : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => ⟪twoMultiplierKernelRow hs g h ξ,v⟫_ℂ := by
  let U := (domainFourierIsometry hs).toContinuousLinearMap
  let G := boundedMultiplier (angularFrequencyMeasure d) g
  let H := boundedMultiplier (angularFrequencyMeasure d) h
  let P := domainFourierProjection hs
  filter_upwards [Lp.coeFn_sub (G (P (H v))) (H (P (G v))),
    boundedMultiplier_coeFn _ g (P (H v)), boundedMultiplier_coeFn _ h (P (G v)),
    angularFourierL2_zeroExtend_coeFn hs (adjoint U (H v)),
    angularFourierL2_zeroExtend_coeFn hs (adjoint U (G v))]
      with ξ hsub hG hH hPH hPG
  change (G (P (H v))-H (P (G v))) ξ=_
  change P (H v) ξ=⟪planeWaveVector Ω ξ,adjoint U (H v)⟫_ℂ at hPH
  change P (G v) ξ=⟪planeWaveVector Ω ξ,adjoint U (G v)⟫_ℂ at hPG
  rw [hsub,Pi.sub_apply,hG,hH,hPH,hPG]
  simp only [twoMultiplierKernelRow,inner_sub_left,inner_smul_left,Complex.conj_conj]
  rw [adjoint_inner_left,adjoint_inner_left,adjoint_inner_right,adjoint_inner_right]
  rfl

lemma twoMultiplierKernelRow_coeFn {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (g h : Lp ℂ ⊤ (angularFrequencyMeasure d)) (ξ : Ambient d) :
    (twoMultiplierKernelRow hs g h ξ : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun η => conj ((g ξ*h η-h ξ*g η)*domainFourierIndicator Ω (ξ-η)) := by
  let u := domainFourierIsometry hs (planeWaveVector Ω ξ)
  rw [twoMultiplierKernelRow,boundedMultiplier_adjoint,boundedMultiplier_adjoint]
  filter_upwards [Lp.coeFn_sub (conj (g ξ) • boundedMultiplier _ (star h) u)
      (conj (h ξ) • boundedMultiplier _ (star g) u),
    Lp.coeFn_smul (conj (g ξ)) (boundedMultiplier _ (star h) u),
    Lp.coeFn_smul (conj (h ξ)) (boundedMultiplier _ (star g) u),
    boundedMultiplier_coeFn _ (star h) u,boundedMultiplier_coeFn _ (star g) u,
    Lp.coeFn_star h,Lp.coeFn_star g,
    angularFourierL2_zeroExtend_coeFn hs (planeWaveVector Ω ξ)]
      with η hsub hsmg hsmh hmulh hmulg hstarh hstarg hu
  change (conj (g ξ) • boundedMultiplier _ (star h) u-
    conj (h ξ) • boundedMultiplier _ (star g) u) η=_
  rw [hsub,Pi.sub_apply,hsmg,hsmh]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [hmulh,hmulg,hstarh,hstarg]
  change conj (g ξ)*(conj (h η)*u η)-conj (h ξ)*(conj (g η)*u η)=_
  change u η=⟪planeWaveVector Ω η,planeWaveVector Ω ξ⟫_ℂ at hu
  rw [hu,← inner_conj_symm,planeWaveVector_inner]
  simp only [map_mul,map_sub]
  ring

theorem twoMultiplierKernelOperator_energy_kernel {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (g h : Lp ℂ ⊤ (angularFrequencyMeasure d)) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (twoMultiplierKernelOperator hs g h) b=
      ∫⁻ ξ,∫⁻ η,ENNReal.ofReal
        (‖(g ξ*h η-h ξ*g η)*domainFourierIndicator Ω (ξ-η)‖^2)
          ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  rw [hilbertSchmidtEnergy_eq_lintegral_kernel _ _ b _
    (twoMultiplierKernelRow_aestronglyMeasurable hs g h)
    (twoMultiplierKernelOperator_row_coeFn hs g h)]
  apply lintegral_congr
  intro ξ
  rw [ofReal_sq_norm_L2]
  apply lintegral_congr_ae
  filter_upwards [twoMultiplierKernelRow_coeFn hs g h ξ] with η he
  rw [he,Complex.norm_conj]

theorem twoMultiplierKernelOperator_energy_translation {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (g h : Lp ℂ ⊤ (angularFrequencyMeasure d)) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (twoMultiplierKernelOperator hs g h) b=
      ∫⁻ v,ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)*
        (∫⁻ ξ,ENNReal.ofReal (‖g ξ*h (ξ+v)-h ξ*g (ξ+v)‖^2)
          ∂angularFrequencyMeasure d) ∂angularFrequencyMeasure d := by
  rw [twoMultiplierKernelOperator_energy_kernel]
  have hf : volume Ω<⊤ := by simpa using measure_lt_top (volume.restrict Ω) univ
  have ht (ξ : Ambient d) :
      (∫⁻ η,ENNReal.ofReal (‖(g ξ*h η-h ξ*g η)*domainFourierIndicator Ω (ξ-η)‖^2)
        ∂angularFrequencyMeasure d)=
      ∫⁻ v,ENNReal.ofReal (‖g ξ*h (ξ+v)-h ξ*g (ξ+v)‖^2)*
        ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2) ∂angularFrequencyMeasure d := by
    rw [← lintegral_add_left_eq_self (μ := angularFrequencyMeasure d) _ ξ]
    apply lintegral_congr
    intro v
    rw [show ξ-(ξ+v) = -v by abel,norm_mul,mul_pow,domainFourierIndicator_norm_neg,
      ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [ht]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro v
    rw [lintegral_mul_const',mul_comm]
    exact ENNReal.ofReal_ne_top
  · apply Measurable.aemeasurable
    have hg := Lp.stronglyMeasurable g
    have hh := Lp.stronglyMeasurable h
    exact (((hg.comp_measurable measurable_fst).mul
      (hh.comp_measurable (measurable_fst.add measurable_snd))).sub
      ((hh.comp_measurable measurable_fst).mul
        (hg.comp_measurable (measurable_fst.add measurable_snd)))).norm.measurable.pow_const 2
          |>.ennreal_ofReal.mul (((domainFourierIndicator_continuous hs hf).norm.pow 2
            ).measurable.comp measurable_snd |>.ennreal_ofReal)

theorem twoMultiplierKernelOperator_energy_probability {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    [IsFiniteMeasure (volume.restrict Ω)]
    (g h : Lp ℂ ⊤ (angularFrequencyMeasure d)) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (twoMultiplierKernelOperator hs g h) b=
      volume Ω*(∫⁻ v,∫⁻ ξ,ENNReal.ofReal (‖g ξ*h (ξ+v)-h ξ*g (ξ+v)‖^2)
        ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω) := by
  rw [twoMultiplierKernelOperator_energy_translation]
  apply (lintegral_fourierIntensityMeasure hs hp hf _ _).symm
  have hg := Lp.stronglyMeasurable g
  have hh := Lp.stronglyMeasurable h
  have hm : Measurable (fun q : Ambient d×Ambient d =>
      ENNReal.ofReal (‖g q.2*h (q.2+q.1)-h q.2*g (q.2+q.1)‖^2)) :=
    (((hg.comp_measurable measurable_snd).mul
      (hh.comp_measurable (measurable_snd.add measurable_fst))).sub
        ((hh.comp_measurable measurable_snd).mul
          (hg.comp_measurable (measurable_snd.add measurable_fst)))).norm.measurable.pow_const 2
            |>.ennreal_ofReal
  exact hm.lintegral_prod_right'

set_option maxHeartbeats 800000 in
/-- Finite coordinate sum is taken before any estimate or high-dimensional limit. -/
theorem twoMultiplierKernelOperator_sum_energy_probability {d n : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    [IsFiniteMeasure (volume.restrict Ω)]
    (g : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (h : Fin n → Lp ℂ ⊤ (angularFrequencyMeasure d)) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    (∑ j : Fin n,hilbertSchmidtEnergy (twoMultiplierKernelOperator hs g (h j)) b)=
      volume Ω*(∫⁻ v,∫⁻ ξ,∑ j : Fin n,
        ENNReal.ofReal (‖g ξ*h j (ξ+v)-h j ξ*g (ξ+v)‖^2)
          ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω) := by
  let F : Fin n → Ambient d×Ambient d → ℝ≥0∞ := fun j q =>
    ENNReal.ofReal (‖g q.2*h j (q.2+q.1)-h j q.2*g (q.2+q.1)‖^2)
  have hm (j : Fin n) : Measurable (F j) :=
    (((Lp.stronglyMeasurable g).comp_measurable measurable_snd).mul
      ((Lp.stronglyMeasurable (h j)).comp_measurable (measurable_snd.add measurable_fst))).sub
        (((Lp.stronglyMeasurable (h j)).comp_measurable measurable_snd).mul
          ((Lp.stronglyMeasurable g).comp_measurable (measurable_snd.add measurable_fst)))
            |>.norm.measurable.pow_const 2 |>.ennreal_ofReal
  calc
    _ = ∑ j : Fin n,volume Ω*(∫⁻ v,∫⁻ ξ,F j (v,ξ)
        ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω) :=
      Finset.sum_congr rfl fun j _ => twoMultiplierKernelOperator_energy_probability hs hp hf g (h j) b
    _ = volume Ω*(∑ j : Fin n,∫⁻ v,∫⁻ ξ,F j (v,ξ)
        ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω) := (Finset.mul_sum _ _ _).symm
    _ = volume Ω*(∫⁻ v,∑ j : Fin n,∫⁻ ξ,F j (v,ξ)
        ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω) := by
      congr 1
      exact (lintegral_finsetSum Finset.univ (fun j _ => (hm j).lintegral_prod_right')).symm
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro v
      exact (lintegral_finsetSum Finset.univ
        (fun j _ => (hm j).comp (measurable_const.prodMk measurable_id))).symm

lemma compressed_commutator_eq_twoMultiplier_sandwich {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (g h : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d) g
    let H := boundedMultiplier (angularFrequencyMeasure d) h
    (P*G*P)*(P*H*P)-(P*H*P)*(P*G*P)=P*twoMultiplierKernelOperator hs g h*P := by
  dsimp only
  let P := domainFourierProjection hs
  have hPP : P*P=P := domainFourierProjection_idempotent hs
  change (P*boundedMultiplier _ g*P)*(P*boundedMultiplier _ h*P)-
    (P*boundedMultiplier _ h*P)*(P*boundedMultiplier _ g*P)=_
  have hPa (A : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) :
      P*(P*A)=P*A := by rw [← mul_assoc,hPP]
  dsimp [twoMultiplierKernelOperator]
  noncomm_ring [hPP,hPa]

theorem compressed_commutator_energy_le_twoMultiplier {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (g h : Lp ℂ ⊤ (angularFrequencyMeasure d))
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d) g
    let H := boundedMultiplier (angularFrequencyMeasure d) h
    hilbertSchmidtEnergy ((P*G*P)*(P*H*P)-(P*H*P)*(P*G*P)) b ≤
      hilbertSchmidtEnergy (twoMultiplierKernelOperator hs g h) b := by
  dsimp only
  rw [compressed_commutator_eq_twoMultiplier_sandwich]
  have hPn := selfAdjoint_projection_norm_le (domainFourierProjection hs)
    (domainFourierProjection_isSelfAdjoint hs) (domainFourierProjection_idempotent hs)
  exact (hilbertSchmidtEnergy_mul_right_contraction _ _ b hPn).trans
    (hilbertSchmidtEnergy_mul_left_contraction _ _ b hPn)

end HighDimPolya

end
end

/-! ## Fourier inversion of the second-order compression error

The absolute trace series is interchanged with the operator-norm Bochner
integral. The constant is the second Fourier moment of the test.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped FourierTransform SchwartzMap InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def schwartzSecondOrderWeight (f : 𝓢(ℝ,ℂ)) (h : ℝ) : ℝ :=
  ‖(𝓕 f) h‖*(2*Real.pi*h)^2/2

def schwartzSecondOrderMoment (f : 𝓢(ℝ,ℂ)) : ℝ :=
  ∫ h,schwartzSecondOrderWeight f h

lemma schwartzSecondOrderWeight_integrable (f : 𝓢(ℝ,ℂ)) :
    Integrable (schwartzSecondOrderWeight f) := by
  have hi := ((𝓕 f).integrable_pow_mul volume 2).const_mul ((2*Real.pi)^2/2)
  convert hi using 1
  funext h
  simp only [schwartzSecondOrderWeight,Real.norm_eq_abs,sq_abs]
  ring

lemma schwartzSecondOrderMoment_nonneg (f : 𝓢(ℝ,ℂ)) :
    0 ≤ schwartzSecondOrderMoment f :=
  integral_nonneg (fun _ => by unfold schwartzSecondOrderWeight; positivity)

set_option maxHeartbeats 800000 in
theorem secondOrder_schwartz_fourier_identity (f : 𝓢(ℝ,ℂ)) (P G B : H →L[ℂ] H)
    (hP : IsSelfAdjoint P) (hG : IsSelfAdjoint G) :
    let T (h : ℝ) := B*(P*operatorEvolution (Complex.I • G) h*P-
      P*operatorEvolution (Complex.I • (P*G*P)) h*P)
    Integrable (fun h : ℝ => (𝓕 f) h • T (2*Real.pi*h)) ∧
    B*(P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G*P-
      P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) (P*G*P)*P)=
      ∫ h : ℝ,(𝓕 f) h • T (2*Real.pi*h) := by
  dsimp only
  let A := H →L[ℂ] H
  let L : A →L[ℂ] A := mulLeftRight ℂ A (B*P) P
  let a (h : ℝ) := (𝓕 f) h • operatorEvolution (Complex.I • G) (2*Real.pi*h)
  let z (h : ℝ) := (𝓕 f) h • operatorEvolution (Complex.I • (P*G*P)) (2*Real.pi*h)
  have ha := selfAdjoint_schwartz_fourier f G hG
  have hz := selfAdjoint_schwartz_fourier f (P*G*P) (hG.conjugate_self hP)
  have hi : Integrable (fun h => a h-z h) := ha.1.sub hz.1
  have he (h : ℝ) : L (a h-z h) =
      (𝓕 f) h • (B*(P*operatorEvolution (Complex.I • G) (2*Real.pi*h)*P-
        P*operatorEvolution (Complex.I • (P*G*P)) (2*Real.pi*h)*P)) := by
    change (B*P)*(a h-z h)*P=_
    dsimp only [a,z]
    rw [← smul_sub,mul_smul_comm,smul_mul_assoc]
    congr 1
    noncomm_ring
  refine ⟨by simpa only [he] using L.integrable_comp hi,?_⟩
  have ht := L.integral_comp_comm hi
  rw [integral_sub ha.1 hz.1,← ha.2,← hz.2] at ht
  simp_rw [he] at ht
  rw [ht]
  change _=(B*P)*(cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G-
    cfc (p := IsStarNormal) (fun z : ℂ => f z.re) (P*G*P))*P
  noncomm_ring

set_option maxHeartbeats 1000000 in
/-- The complete weighted smooth second-order estimate. Its only analytic
input is the Hilbert--Schmidt energy, discharged in the scalar
profile specialization. No trace-class or Fourier estimate is assumed. -/
theorem secondOrder_schwartz_absolute_trace {ι : Type*} [Countable ι]
    (f : 𝓢(ℝ,ℂ)) (P G B : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hG : IsSelfAdjoint G) (b : HilbertBasis ι ℂ H) (C : ℝ) (hC : 0 ≤ C)
    (hcomm : hilbertSchmidtEnergy (P*G-G*P) b ≤ ENNReal.ofReal C) :
    let S := B*(P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G*P-
      P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) (P*G*P)*P)
    Summable (fun i => ‖⟪b i,S (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,S (b i)⟫_ℂ‖) ≤ ‖B‖*C*schwartzSecondOrderMoment f := by
  dsimp only
  let T (β : ℝ) := B*(P*operatorEvolution (Complex.I • G) β*P-
    P*operatorEvolution (Complex.I • (P*G*P)) β*P)
  let F (h : ℝ) := (𝓕 f) h • T (2*Real.pi*h)
  have hF := secondOrder_schwartz_fourier_identity f P G B hP hG
  have hsum (h : ℝ) : Summable (fun i => ‖⟪b i,F h (b i)⟫_ℂ‖) := by
    simpa only [F,smul_apply,inner_smul_right,norm_mul] using
      (secondOrder_absolute_exponential_trace P G B hP hPP hG b C hC hcomm
        (2*Real.pi*h)).1.mul_left ‖(𝓕 f) h‖
  have hbound (h : ℝ) : (∑' i,‖⟪b i,F h (b i)⟫_ℂ‖) ≤
      (‖B‖*C)*schwartzSecondOrderWeight f h := by
    simp only [F,smul_apply,inner_smul_right,norm_mul,tsum_mul_left]
    have hh := mul_le_mul_of_nonneg_left
      (secondOrder_absolute_exponential_trace P G B hP hPP hG b C hC hcomm
        (2*Real.pi*h)).2 (norm_nonneg ((𝓕 f) h))
    convert hh using 1; dsimp only [schwartzSecondOrderWeight,T]; ring
  have ht := operatorTrace_integral_absolute volume F hF.1 b
    (fun h => (‖B‖*C)*schwartzSecondOrderWeight f h)
    ((schwartzSecondOrderWeight_integrable f).const_mul (‖B‖*C))
    (Filter.Eventually.of_forall hsum) (Filter.Eventually.of_forall hbound)
  rw [← hF.2] at ht
  exact ⟨ht.1,by simpa only [integral_const_mul,schwartzSecondOrderMoment] using ht.2.2⟩

end HighDimPolya

end
end

/-! ## Second-order trace comparison for the shifted scalar multiplier

The u=0 endpoint is exactly the q₁ symbol already used by the lifted
interpolation. Its commutator estimate holds for every translation, without
any rank-one lift or frame restriction. The dimension-independent constant
depends only on t and the scalar test.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped InnerProductSpace ENNReal SchwartzMap ContDiff

local instance actualScalarSecondOrderRealCfc (d : ℕ) :
    ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

def scalarProfileCommutatorConstant (t : ℝ) : ℝ :=
  5*Real.exp (4*|t|)^2*radialTranslationConstant

lemma scalarProfileCommutatorConstant_nonneg (t : ℝ) :
    0 ≤ scalarProfileCommutatorConstant t := by
  unfold scalarProfileCommutatorConstant
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) radialTranslationConstant_nonneg

@[simp] lemma liftedInterpolationSymbol_zero {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r x : Ambient d) :
    liftedInterpolationSymbol E t R e r 0 x=profile (t-(‖x+r‖^2-E)) := by
  simp only [liftedInterpolationSymbol,zero_mul,add_zero]

set_option maxHeartbeats 1500000 in
/-- Source scalar commutator bound for the q₁ endpoint. Neither
the lift's rank nor its shift/frame restrictions occur in this theorem. -/
theorem actualScalar_commutator_upper_uniform {d K : ℕ} (hd : 4 ≤ d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)) b ≤
      ENNReal.ofReal (scalarProfileCommutatorConstant t*
        weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  let p : ℝ := (d:ℝ)/2
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C := scalarProfileCommutatorConstant t*radialWeylDensity d
  let L := fun v : Ambient d => 1-Real.exp (-‖v‖^2/4)
  have hdim : 0 < d := by omega
  have hL0 (v : Ambient d) : 0 ≤ L v := by
    have hh := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    dsimp [L]
    linarith only [hh]
  have hC : 0 ≤ C := mul_nonneg (scalarProfileCommutatorConstant_nonneg t)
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
      (∫⁻ x,ENNReal.ofReal (‖liftedInterpolationSymbolTop p t R e r 0 (x+v)-
        liftedInterpolationSymbolTop p t R e r 0 x‖^2) ∂angularFrequencyMeasure d) ≤
      ENNReal.ofReal (C*L v) := by
    have hi := shiftedProfile_translation_integral_uniform hd t r v
    have hshift := (measurePreserving_add_right (angularFrequencyMeasure d) v).quasiMeasurePreserving.ae
      (liftedInterpolationSymbolTop_coeFn p t R e r 0)
    have heq : (∫⁻ x,ENNReal.ofReal (‖liftedInterpolationSymbolTop p t R e r 0 (x+v)-
        liftedInterpolationSymbolTop p t R e r 0 x‖^2) ∂angularFrequencyMeasure d)=
        ENNReal.ofReal (∫ x,(profile (t-(‖x+v+r‖^2-p))-
          profile (t-(‖x+r‖^2-p)))^2 ∂angularFrequencyMeasure d) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi.1 (Eventually.of_forall fun x => sq_nonneg _)]
      apply lintegral_congr_ae
      filter_upwards [hshift,liftedInterpolationSymbolTop_coeFn p t R e r 0] with x hx hx0
      rw [hx,hx0,liftedInterpolationSymbol_zero,liftedInterpolationSymbol_zero,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal hi.2
  have hm := mul_le_mul_right (lintegral_mono (μ := fourierIntensityMeasure Ω) ht) (volume Ω)
  rw [← hInt,← fourierMultiplierCommutator_energy_probability hs hp hf
    (liftedInterpolationSymbolTop p t R e r 0) b] at hm
  have hV : ENNReal.ofReal (realVolume Ω)=volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  rw [← hV,← ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)] at hm
  have heq : realVolume Ω*(C*heatDeficit Ω p)=
      scalarProfileCommutatorConstant t*weylTerm Ω p*heatDeficit Ω p := by
    dsimp [C,p]
    unfold weylTerm radialWeylDensity
    ring
  rwa [heq] at hm

set_option maxHeartbeats 800000 in
/-- The scalar exponential compression error for every bounded
weight, with its second-order h²/2 coefficient. -/
theorem actualScalar_secondOrder_exponential {d K : ℕ} (hd : 4 ≤ d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (B : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) (h : ℝ) :
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let T := B*(P*operatorEvolution (Complex.I • G) h*P-
      P*operatorEvolution (Complex.I • (P*G*P)) h*P)
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,T (b i)⟫_ℂ‖) ≤
      ‖B‖*scalarProfileCommutatorConstant t*h^2/2*
        (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  dsimp only
  have hd0 : 0 < d := by omega
  have hp0 : (0:ℝ) < (d:ℝ)/2 := half_pos (by exact_mod_cast hd0)
  have hα := (heatDeficit_bounds hd0 hs hp hf hp0).1.le
  have hW : 0 ≤ weylTerm Ω ((d:ℝ)/2) := by
    convert mul_nonneg (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)
      (radialWeylDensity_pos hd0).le using 1
    unfold weylTerm radialWeylDensity
    ring
  have hC : 0 ≤ scalarProfileCommutatorConstant t*
      weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
    exact mul_nonneg (mul_nonneg (scalarProfileCommutatorConstant_nonneg t) hW) hα
  have ht := secondOrder_absolute_exponential_trace _ _ B
    (domainFourierProjection_isSelfAdjoint hs) (domainFourierProjection_idempotent hs)
    (liftedInterpolationMultiplier_isSelfAdjoint ((d:ℝ)/2) t R e r 0) b _ hC
    (actualScalar_commutator_upper_uniform hd t R e r hs hp hf b) h
  exact ⟨ht.1,ht.2.trans_eq (by ring)⟩

set_option maxHeartbeats 1000000 in
/-- The q₁ functional calculus estimate for real smooth tests with
compact support. -/
theorem actualScalar_secondOrder_realCompact {d K : ℕ} (hd : 4 ≤ d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (B : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    (f : ℝ → ℝ) (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f) :
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let T := B*(P*cfc (p := IsSelfAdjoint) f G*P-
      P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,T (b i)⟫_ℂ‖) ≤
      ‖B‖*scalarProfileCommutatorConstant t*
        schwartzSecondOrderMoment (realCompactSchwartzTest f hc hsmooth)*
          (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  dsimp only
  have hd0 : 0 < d := by omega
  have hp0 : (0:ℝ) < (d:ℝ)/2 := half_pos (by exact_mod_cast hd0)
  have hα := (heatDeficit_bounds hd0 hs hp hf hp0).1.le
  have hW : 0 ≤ weylTerm Ω ((d:ℝ)/2) := by
    convert mul_nonneg (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)
      (radialWeylDensity_pos hd0).le using 1
    unfold weylTerm radialWeylDensity
    ring
  have hC : 0 ≤ scalarProfileCommutatorConstant t*
      weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) :=
    mul_nonneg (mul_nonneg (scalarProfileCommutatorConstant_nonneg t) hW) hα
  have hP := domainFourierProjection_isSelfAdjoint hs
  have hG := liftedInterpolationMultiplier_isSelfAdjoint ((d:ℝ)/2) t R e r 0
  have ht := secondOrder_schwartz_absolute_trace (realCompactSchwartzTest f hc hsmooth)
    _ _ B hP (domainFourierProjection_idempotent hs) hG b _ hC
    (actualScalar_commutator_upper_uniform hd t R e r hs hp hf b)
  dsimp only at ht
  rw [realCompactSchwartzTest_cfc _ hG f hc hsmooth,
    realCompactSchwartzTest_cfc _ (hG.conjugate_self hP) f hc hsmooth] at ht
  exact ⟨ht.1,ht.2.trans_eq (by ring)⟩

end HighDimPolya

end
end

/-! ## Second-order and off-diagonal estimates

We treat bounded Lipschitz weights H(g) at the scalar endpoint. The
compensated profiles are estimated separately.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal BoundedContinuousFunction SchwartzMap ContDiff

local instance actualScalarMixedRealCfc (d : ℕ) :
    ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

lemma scalarProfileCommutatorMass_nonneg {d : ℕ} (hd : 0 < d) (t : ℝ)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    0 ≤ scalarProfileCommutatorConstant t*
      (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hp0 : (0:ℝ) < (d:ℝ)/2 := half_pos (by exact_mod_cast hd)
  have hα := (heatDeficit_bounds hd hs hp hf hp0).1.le
  have hW : 0 ≤ weylTerm Ω ((d:ℝ)/2) := by
    convert mul_nonneg (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)
      (radialWeylDensity_pos hd).le using 1
    unfold weylTerm radialWeylDensity
    ring
  exact mul_nonneg (scalarProfileCommutatorConstant_nonneg t) (mul_nonneg hW hα)

set_option maxHeartbeats 800000 in
theorem actualScalar_test_commutator_complex {d K : ℕ} (hd : 4 ≤ d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {f : ℝ → ℂ} {L : ℝ≥0} (hLip : LipschitzWith L f) :
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let F := cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G
    hilbertSchmidtEnergy (P*F-F*P) b ≤
      ENNReal.ofReal ((L:ℝ)^2*scalarProfileCommutatorConstant t*
        (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2))) := by
  dsimp only
  let μ := angularFrequencyMeasure d
  let q := liftedInterpolationBounded ((d:ℝ)/2) t R e r 0
  let Q := liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0
  let F := continuousSymbolClass μ (continuousTestSymbol q hLip)
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hQ : (Q : Ambient d → ℂ)=ᵐ[μ] q :=
    liftedInterpolationSymbolTop_coeFn ((d:ℝ)/2) t R e r 0
  have hF : (F : Ambient d → ℂ)=ᵐ[μ] fun x =>
      f (liftedInterpolationSymbol ((d:ℝ)/2) t R e r 0 x) := by
    filter_upwards [continuousSymbolClass_coeFn μ (continuousTestSymbol q hLip)] with x hx
    change F x=f ((liftedInterpolationSymbol ((d:ℝ)/2) t R e r 0 x : ℂ).re) at hx
    simpa only [Complex.ofReal_re] using hx
  rw [← continuousTestMultiplier_eq_cfc μ q Q hQ hLip]
  have ht := (fourierTestCommutator_energy_le hs _ Q F
    (liftedInterpolationSymbolTop_coeFn ((d:ℝ)/2) t R e r 0) hLip hF b).trans
      (mul_le_mul_right (actualScalar_commutator_upper_uniform hd t R e r hs hp hf b) _)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)] at ht
  convert ht using 1 <;> congr 1; ring

theorem actualScalar_test_commutator_real {d K : ℕ} (hd : 4 ≤ d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {f : ℝ → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L f) :
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let F := cfc (p := IsSelfAdjoint) f G
    hilbertSchmidtEnergy (P*F-F*P) b ≤
      ENNReal.ofReal ((L:ℝ)^2*scalarProfileCommutatorConstant t*
        (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2))) := by
  have ht := actualScalar_test_commutator_complex hd t R e r hs hp hf b
    (realTest_complex_lipschitz hLip)
  dsimp only at ht ⊢
  rw [← cfc_real_eq_complex f
    (liftedInterpolationMultiplier_isSelfAdjoint ((d:ℝ)/2) t R e r 0)] at ht
  exact ht

set_option maxHeartbeats 1000000 in
theorem actualScalar_offDiagonal_real {d K : ℕ} (hd : 4 ≤ d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {H f : ℝ → ℝ} {LH Lf : ℝ≥0} (hH : LipschitzWith LH H) (hfLip : LipschitzWith Lf f) :
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let D := cfc (p := IsSelfAdjoint) H G
    let F := cfc (p := IsSelfAdjoint) f G
    Summable (fun i => ‖⟪b i,(P*D*(1-P)*F*P) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,(P*D*(1-P)*F*P) (b i)⟫_ℂ‖) ≤
      (LH:ℝ)*(Lf:ℝ)*scalarProfileCommutatorConstant t*
        (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  dsimp only
  let C := scalarProfileCommutatorConstant t*
    (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2))
  have hC : 0 ≤ C := scalarProfileCommutatorMass_nonneg (by omega) t hs hp hf
  have hD := actualScalar_test_commutator_real hd t R e r hs hp hf b hH
  have hF := actualScalar_test_commutator_real hd t R e r hs hp hf b hfLip
  dsimp only at hD hF
  have hD' : hilbertSchmidtEnergy
      (domainFourierProjection hs*cfc (p := IsSelfAdjoint) H
        (boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0))-
        cfc (p := IsSelfAdjoint) H
          (boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0))*
            domainFourierProjection hs) b ≤ ENNReal.ofReal ((LH:ℝ)^2*C) := by
    convert hD using 1; congr 1; dsimp [C]; ring
  have hF' : hilbertSchmidtEnergy
      (domainFourierProjection hs*cfc (p := IsSelfAdjoint) f
        (boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0))-
        cfc (p := IsSelfAdjoint) f
          (boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0))*
            domainFourierProjection hs) b ≤ ENNReal.ofReal ((Lf:ℝ)^2*C) := by
    convert hF using 1; congr 1; dsimp [C]; ring
  have ht := offDiagonal_absolute_trace_bound _ _ _
    (domainFourierProjection_isSelfAdjoint hs) (domainFourierProjection_idempotent hs) b
    ((LH:ℝ)^2*C) ((Lf:ℝ)^2*C) (mul_nonneg (sq_nonneg _) hC)
    (mul_nonneg (sq_nonneg _) hC) hD' hF'
  have hn : 0 ≤ (LH:ℝ)*(Lf:ℝ)*C := by positivity
  have he : ((LH:ℝ)*(Lf:ℝ)*C)^2=((LH:ℝ)^2*C)*((Lf:ℝ)^2*C) := by ring
  rw [← he] at ht
  refine ⟨ht.1,?_⟩
  rw [show (LH:ℝ)*(Lf:ℝ)*scalarProfileCommutatorConstant t*
      (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2))=(LH:ℝ)*(Lf:ℝ)*C by dsimp [C]; ring]
  nlinarith only [ht.2,hn]

lemma scalarMixed_operator_identity {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (P D F A : V →L[ℂ] V) (hPP : P*P=P) :
    (P*D*P)*(P*A*P)-P*D*F*P=
      -((P*D*P)*(P*F*P-P*A*P)+P*D*(1-P)*F*P) := by
  have hPa (Y : V →L[ℂ] V) : P*(P*Y)=P*Y := by rw [← mul_assoc,hPP]
  noncomm_ring [hPP,hPa]

set_option maxHeartbeats 1000000 in
/-- Source mixed replacement for bounded Lipschitz scalar weights.
Both terms have explicit constants independent of the dimension and domain.
The hypothesis bounds only the supplied scalar H, not an analytic estimate. -/
theorem actualScalar_mixed_realCompact {d K : ℕ} (hd : 4 ≤ d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {H : ℝ → ℝ} {LH : ℝ≥0} (hH : LipschitzWith LH H)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x,‖H x‖ ≤ B)
    (f : ℝ → ℝ) (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f) :
    ∃ Lf : ℝ≥0,LipschitzWith Lf f ∧
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let D := cfc (p := IsSelfAdjoint) H G
    let T := (P*D*P)*(P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)-
      P*D*cfc (p := IsSelfAdjoint) f G*P
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,T (b i)⟫_ℂ‖) ≤
      (B*schwartzSecondOrderMoment (realCompactSchwartzTest f hc hsmooth)+(LH:ℝ)*(Lf:ℝ))*
        scalarProfileCommutatorConstant t*
          (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨Lf,hfLip⟩ := realCompactSmooth_lipschitz f hc hsmooth
  refine ⟨Lf,hfLip,?_⟩
  dsimp only
  let P := domainFourierProjection hs
  let G := boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
  let D := cfc (p := IsSelfAdjoint) H G
  let A := (P*D*P)*(P*cfc (p := IsSelfAdjoint) f G*P-
    P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)
  let Z := P*D*(1-P)*cfc (p := IsSelfAdjoint) f G*P
  let C := scalarProfileCommutatorConstant t*
    (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2))
  have hC : 0 ≤ C := scalarProfileCommutatorMass_nonneg (by omega) t hs hp hf
  have hP := domainFourierProjection_isSelfAdjoint hs
  have hPP : P*P=P := domainFourierProjection_idempotent hs
  have hPn := selfAdjoint_projection_norm_le P hP hPP
  have hDnorm : ‖D‖ ≤ B := norm_cfc_le hB (fun x _ => hbound x)
  have hnorm : ‖P*D*P‖ ≤ B := by
    calc _ ≤ ‖P*D‖*‖P‖ := norm_mul_le _ _
      _ ≤ (‖P‖*‖D‖)*‖P‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1*B)*1 := mul_le_mul
        (mul_le_mul hPn hDnorm (norm_nonneg _) zero_le_one) hPn
        (norm_nonneg _) (by simpa only [one_mul] using hB)
      _ = B := by ring
  have hA := actualScalar_secondOrder_realCompact hd t R e r hs hp hf b (P*D*P) f hc hsmooth
  have hZ := actualScalar_offDiagonal_real hd t R e r hs hp hf b hH hfLip
  dsimp only at hA hZ
  have hpoint (i : ι) :
      ‖⟪b i,((P*D*P)*(P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)-
        P*D*cfc (p := IsSelfAdjoint) f G*P) (b i)⟫_ℂ‖ ≤
      ‖⟪b i,A (b i)⟫_ℂ‖+‖⟪b i,Z (b i)⟫_ℂ‖ := by
    have he : (P*D*P)*(P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)-
        P*D*cfc (p := IsSelfAdjoint) f G*P=-(A+Z) := by
      exact scalarMixed_operator_identity P D (cfc (p := IsSelfAdjoint) f G)
        (cfc (p := IsSelfAdjoint) f (P*G*P)) hPP
    rw [he]
    simpa only [neg_apply,add_apply,inner_neg_right,inner_add_right,norm_neg] using
      norm_add_le ⟪b i,A (b i)⟫_ℂ ⟪b i,Z (b i)⟫_ℂ
  have hsum := (hA.1.add hZ.1).of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨hsum,(hsum.tsum_le_tsum hpoint (hA.1.add hZ.1)).trans ?_⟩
  rw [hA.1.tsum_add hZ.1]
  have hAm : (∑' i,‖⟪b i,A (b i)⟫_ℂ‖) ≤
      B*schwartzSecondOrderMoment (realCompactSchwartzTest f hc hsmooth)*C := by
    apply hA.2.trans
    have hh := mul_le_mul_of_nonneg_right hnorm
      (mul_nonneg (schwartzSecondOrderMoment_nonneg
        (realCompactSchwartzTest f hc hsmooth)) hC)
    convert hh using 1 <;> dsimp [C] <;> ring
  apply (add_le_add hAm hZ.2).trans_eq
  dsimp [C]
  ring

end HighDimPolya

end
end

/-! ## The mixed scalar trace and its free phase-space integral

The free product is the multiplication operator for H(g) f(g). The signed
Fourier trace formula proves its absolute summability and exact integral.
The preceding mixed comparison then applies to the weighted trace.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal NNReal SchwartzMap ContDiff BoundedContinuousFunction

local instance actualScalarMixedIntegralRealCfc (d : ℕ) :
    ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

set_option maxHeartbeats 1000000 in
theorem actualScalar_mixed_free_trace {d K : ℕ}
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {H f : ℝ → ℝ} {LH Lf : ℝ≥0} (hH : LipschitzWith LH H) (hf : LipschitzWith Lf f)
    {B : ℝ} (hbound : ∀ x,‖H x‖ ≤ B) (h0 : f 0=0) :
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop E t R e r 0)
    let D := cfc (p := IsSelfAdjoint) H G
    let F := cfc (p := IsSelfAdjoint) f G
    Integrable (fun x => H (liftedInterpolationSymbol E t R e r 0 x)*
      f (liftedInterpolationSymbol E t R e r 0 x)) (angularFrequencyMeasure d) ∧
    Summable (fun i => ‖⟪b i,(P*D*F*P) (b i)⟫_ℂ‖) ∧
    (∑' i,Complex.re ⟪b i,(P*D*F*P) (b i)⟫_ℂ)=
      realVolume Ω*(∫ x,H (liftedInterpolationSymbol E t R e r 0 x)*
        f (liftedInterpolationSymbol E t R e r 0 x) ∂angularFrequencyMeasure d) := by
  dsimp only
  let μ := angularFrequencyMeasure d
  let q := liftedInterpolationBounded E t R e r 0
  let Q := liftedInterpolationSymbolTop E t R e r 0
  let G := boundedMultiplier μ Q
  let D₀ := continuousSymbolClass μ (continuousTestSymbol q (realTest_complex_lipschitz hH))
  let F₀ := continuousSymbolClass μ (continuousTestSymbol q (realTest_complex_lipschitz hf))
  let A : Lp ℂ ⊤ μ := D₀ • F₀
  let a := fun x => H (liftedInterpolationSymbol E t R e r 0 x)*
    f (liftedInterpolationSymbol E t R e r 0 x)
  have hQ : (Q : Ambient d → ℂ)=ᵐ[μ] q := liftedInterpolationSymbolTop_coeFn E t R e r 0
  have hD₀ : (D₀ : Ambient d → ℂ)=ᵐ[μ] fun x =>
      (H (liftedInterpolationSymbol E t R e r 0 x):ℂ) := by
    filter_upwards [continuousSymbolClass_coeFn μ
      (continuousTestSymbol q (realTest_complex_lipschitz hH))] with x hx
    rw [hx]
    rfl
  have hF₀ : (F₀ : Ambient d → ℂ)=ᵐ[μ] fun x =>
      (f (liftedInterpolationSymbol E t R e r 0 x):ℂ) := by
    filter_upwards [continuousSymbolClass_coeFn μ
      (continuousTestSymbol q (realTest_complex_lipschitz hf))] with x hx
    rw [hx]
    rfl
  have hG := liftedInterpolationMultiplier_isSelfAdjoint E t R e r 0
  have hD : boundedMultiplier μ D₀=cfc (p := IsSelfAdjoint) H G :=
    (continuousTestMultiplier_eq_cfc μ q Q hQ (realTest_complex_lipschitz hH)).trans
      (cfc_real_eq_complex H hG).symm
  have hF : boundedMultiplier μ F₀=cfc (p := IsSelfAdjoint) f G :=
    (continuousTestMultiplier_eq_cfc μ q Q hQ (realTest_complex_lipschitz hf)).trans
      (cfc_real_eq_complex f hG).symm
  have hmul : boundedMultiplier μ A=
      cfc (p := IsSelfAdjoint) H G*cfc (p := IsSelfAdjoint) f G := by
    rw [← hD,← hF]
    exact boundedMultiplier_comp_of_ae μ D₀ F₀ A (Lp.coeFn_lpSMul D₀ F₀)
  have hA : (A : Ambient d → ℂ)=ᵐ[μ] fun x => (a x:ℂ) := by
    filter_upwards [Lp.coeFn_lpSMul (r := ⊤) D₀ F₀,hD₀,hF₀] with x hx hD hF
    rw [hx]
    change D₀ x*F₀ x=(a x:ℂ)
    rw [hD,hF,← Complex.ofReal_mul]
  have hiF : Integrable (fun x => f (liftedInterpolationSymbol E t R e r 0 x)) μ := by
    have hi := (integrable_shiftedScalarProfile E t r).norm.const_mul (Lf:ℝ)
    apply hi.mono' (hf.continuous.comp (continuous_liftedInterpolationSymbol E t R e r 0)).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa only [liftedInterpolationSymbol_zero,h0,sub_zero,Function.comp_apply] using
        hf.norm_sub_le (profile (t-(‖x+r‖^2-E))) 0
  have hcont : Continuous a :=
    (hH.continuous.comp (continuous_liftedInterpolationSymbol E t R e r 0)).mul
      (hf.continuous.comp (continuous_liftedInterpolationSymbol E t R e r 0))
  have hi : Integrable a μ := by
    apply (hiF.norm.const_mul B).mono' hcont.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      dsimp [a]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hbound (liftedInterpolationSymbol E t R e r 0 x))
        (abs_nonneg (f (liftedInterpolationSymbol E t R e r 0 x)))
  have ht := signed_fullFrequency_multiplier_trace hs a hcont hi A hA b
  rw [hmul] at ht
  simp only [← mul_assoc] at ht
  exact ⟨hi,ht⟩

set_option maxHeartbeats 1200000 in
/-- A literal weighted spectral trace minus the free phase-space integral.
The weight is bounded Lipschitz H(g); the special admissible source weights
are not silently asserted to belong to this class. -/
theorem actualScalar_mixed_trace_minus_free {d K : ℕ} (hd : 4 ≤ d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {H : ℝ → ℝ} {LH : ℝ≥0} (hH : LipschitzWith LH H)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x,‖H x‖ ≤ B)
    (f : ℝ → ℝ) (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f) (h0 : f 0=0) :
    ∃ Lf : ℝ≥0,LipschitzWith Lf f ∧
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let D := cfc (p := IsSelfAdjoint) H G
    let T := (P*D*P)*(P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    |(∑' i,Complex.re ⟪b i,T (b i)⟫_ℂ)-
      realVolume Ω*(∫ x,H (liftedInterpolationSymbol ((d:ℝ)/2) t R e r 0 x)*
        f (liftedInterpolationSymbol ((d:ℝ)/2) t R e r 0 x) ∂angularFrequencyMeasure d)| ≤
      (B*schwartzSecondOrderMoment (realCompactSchwartzTest f hc hsmooth)+(LH:ℝ)*(Lf:ℝ))*
        scalarProfileCommutatorConstant t*
          (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨Lf,hfLip,hcomp⟩ := actualScalar_mixed_realCompact hd t R e r hs hp hf b hH hB hbound f hc hsmooth
  refine ⟨Lf,hfLip,?_⟩
  dsimp only
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let P := domainFourierProjection hs
  let G := boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
  let D := cfc (p := IsSelfAdjoint) H G
  let T := (P*D*P)*(P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)
  let A := P*D*cfc (p := IsSelfAdjoint) f G*P
  have hfree := actualScalar_mixed_free_trace ((d:ℝ)/2) t R e r hs b hH hfLip hbound h0
  dsimp only at hcomp hfree
  have hpoint (i : ι) : ‖⟪b i,T (b i)⟫_ℂ‖ ≤
      ‖⟪b i,(T-A) (b i)⟫_ℂ‖+‖⟪b i,A (b i)⟫_ℂ‖ := by
    have he : T=(T-A)+A := sub_add_cancel T A |>.symm
    conv_lhs => rw [he]
    rw [add_apply,inner_add_right]
    exact norm_add_le _ _
  have hT : Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) :=
    (hcomp.1.add hfree.2.1).of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  have hTr : Summable (fun i => Complex.re ⟪b i,T (b i)⟫_ℂ) := by
    set_option backward.isDefEq.respectTransparency false in
      exact (hT.of_norm.hasSum.mapL Complex.reCLM).summable
  have hAr : Summable (fun i => Complex.re ⟪b i,A (b i)⟫_ℂ) := by
    set_option backward.isDefEq.respectTransparency false in
      exact (hfree.2.1.of_norm.hasSum.mapL Complex.reCLM).summable
  have hdiff : (∑' i,Complex.re ⟪b i,T (b i)⟫_ℂ)-
      (∑' i,Complex.re ⟪b i,A (b i)⟫_ℂ)=
      Complex.re (∑' i,⟪b i,(T-A) (b i)⟫_ℂ) := by
    rw [← hTr.tsum_sub hAr,Complex.re_tsum hcomp.1.of_norm]
    apply tsum_congr
    intro i
    rw [sub_apply,inner_sub_right,Complex.sub_re]
  refine ⟨hT,?_⟩
  rw [← hfree.2.2]
  change |(∑' i,Complex.re ⟪b i,T (b i)⟫_ℂ)-
    (∑' i,Complex.re ⟪b i,A (b i)⟫_ℂ)| ≤ _
  rw [hdiff]
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hcomp.1).trans hcomp.2)

end HighDimPolya

end
end
