/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Moments.Radial
import Mathlib.Tactic

/-! # Moment envelopes and the compression variance -/

/-! ## Radial slope moments and their dimension-uniform bounds -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace

lemma integrable_radialSlope_sq (d : ℕ) :
    Integrable (fun ξ : Ambient d => profileSlope ((d:ℝ)/2-‖ξ‖^2)^2)
      (angularFrequencyMeasure d) := by
  refine ((integrable_gaussian_norm d (by norm_num : (0:ℝ) < 8)).const_mul
    (Real.exp (8*((d:ℝ)/2)))).mono'
    ((continuous_profileSlope.comp (continuous_const.sub (continuous_norm.pow 2))).pow 2).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hh := pow_le_pow_left₀ (profileSlope_pos _).le (profileSlope_le_exp ((d:ℝ)/2-‖ξ‖^2)) 2
  have he : Real.exp (4*((d:ℝ)/2-‖ξ‖^2))^2 =
      Real.exp (8*((d:ℝ)/2))*Real.exp (-8*‖ξ‖^2) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  exact hh.trans_eq he

lemma integrable_radius_radialSlope_sq (d : ℕ) :
    Integrable (fun ξ : Ambient d => ‖ξ‖^2*profileSlope ((d:ℝ)/2-‖ξ‖^2)^2)
      (angularFrequencyMeasure d) := by
  refine ((integrable_gaussian_norm d (by norm_num : (0:ℝ) < 7)).const_mul
    (Real.exp (8*((d:ℝ)/2)))).mono'
    ((continuous_norm.pow 2).mul ((continuous_profileSlope.comp
      (continuous_const.sub (continuous_norm.pow 2))).pow 2)).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hh := pow_le_pow_left₀ (profileSlope_pos _).le (profileSlope_le_exp ((d:ℝ)/2-‖ξ‖^2)) 2
  have he : Real.exp (4*((d:ℝ)/2-‖ξ‖^2))^2 =
      Real.exp (8*((d:ℝ)/2))*Real.exp (-8*‖ξ‖^2) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he] at hh
  have hr : ‖ξ‖^2 ≤ Real.exp (‖ξ‖^2) := by
    linarith only [Real.add_one_le_exp (‖ξ‖^2)]
  calc
    _ ≤ ‖ξ‖^2*(Real.exp (8*((d:ℝ)/2))*Real.exp (-8*‖ξ‖^2)) :=
      mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ ≤ Real.exp (‖ξ‖^2)*(Real.exp (8*((d:ℝ)/2))*Real.exp (-8*‖ξ‖^2)) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = Real.exp (8*((d:ℝ)/2))*(Real.exp (‖ξ‖^2)*Real.exp (-8*‖ξ‖^2)) := by ring
    _ = _ := by rw [← Real.exp_add, show ‖ξ‖^2 + -8*‖ξ‖^2 = -7*‖ξ‖^2 by ring]

lemma integrable_radialDensity_slope_sq {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun s => radialDensity p s*profileSlope (-s)^2) := by
  refine integrable_slopeRadialEnvelope.mono'
    ((measurable_radialDensity p).mul ((continuous_profileSlope.comp continuous_neg).pow 2).measurable).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_of_nonneg (mul_nonneg (radialDensity_bounds hp s).1 (sq_nonneg _))]
  exact radialDensity_slope_sq_le hp s

lemma radialDensity_radius_slope_nonneg {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    0 ≤ radialDensity p s*((p+s)*profileSlope (-s)^2) := by
  by_cases hs : -p < s
  · exact mul_nonneg (radialDensity_bounds hp s).1
      (mul_nonneg (by linarith only [hs]) (sq_nonneg _))
  · rw [radialDensity, ite_eq_right hs, zero_mul]

lemma integrable_radialDensity_radius_slope_sq {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun s => radialDensity p s*((p+s)*profileSlope (-s)^2)) := by
  refine (integrable_slopeRadiusEnvelope.const_mul p).mono'
    ((measurable_radialDensity p).mul ((measurable_const.add measurable_id).mul
      ((continuous_profileSlope.comp continuous_neg).pow 2).measurable)).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_of_nonneg (radialDensity_radius_slope_nonneg hp s)]
  exact radialDensity_radius_slope_sq_le hp s

lemma integral_radialSlope_sq_le {d : ℕ} (hd : 4 ≤ d) :
    (∫ ξ : Ambient d, profileSlope ((d:ℝ)/2-‖ξ‖^2)^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d * ∫ s, slopeRadialEnvelope s := by
  have hdim : 0 < d := by omega
  have hdR : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2:ℝ) ≤ (d:ℝ)/2 := by linarith only [hdR]
  have he := angular_integral_radialDensity hdim (fun s => profileSlope (-s)^2)
  dsimp only at he
  simp only [neg_sub] at he
  rw [he]
  change radialWeylDensity d * (∫ s, radialDensity ((d:ℝ)/2) s*profileSlope (-s)^2) ≤ _
  apply mul_le_mul_of_nonneg_left _ (radialWeylDensity_pos hdim).le
  exact integral_mono (integrable_radialDensity_slope_sq hp) integrable_slopeRadialEnvelope
    (radialDensity_slope_sq_le hp)

lemma integral_radius_radialSlope_sq_le {d : ℕ} (hd : 4 ≤ d) :
    (∫ ξ : Ambient d, ‖ξ‖^2*profileSlope ((d:ℝ)/2-‖ξ‖^2)^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d * ((d:ℝ)/2) * ∫ s, slopeRadiusEnvelope s := by
  have hdim : 0 < d := by omega
  have hdR : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2:ℝ) ≤ (d:ℝ)/2 := by linarith only [hdR]
  have he := angular_integral_radialDensity hdim
    (fun s => (((d:ℝ)/2)+s)*profileSlope (-s)^2)
  dsimp only at he
  simp only [neg_sub, add_sub_cancel] at he
  rw [he]
  change radialWeylDensity d * (∫ s, radialDensity ((d:ℝ)/2) s*
    ((((d:ℝ)/2)+s)*profileSlope (-s)^2)) ≤ _
  have hi := integral_mono (integrable_radialDensity_radius_slope_sq hp)
    (integrable_slopeRadiusEnvelope.const_mul ((d:ℝ)/2)) (radialDensity_radius_slope_sq_le hp)
  rw [integral_const_mul] at hi
  have hh := mul_le_mul_of_nonneg_left hi (radialWeylDensity_pos hdim).le
  simpa only [mul_assoc] using hh

end HighDimPolya

end
end

/-! ## Fixed radial envelopes for the manuscript's three-quarter power -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

def fractionalSlopeEnvelope (s : ℝ) : ℝ :=
  if s ≤ 0 then Real.exp (s/2) else Real.exp (-5*s)

def fractionalRadiusEnvelope (s : ℝ) : ℝ :=
  if s ≤ 0 then Real.exp (s/2) else 2*Real.exp (-4*s)

lemma fractionalSlopeEnvelope_nonneg (s : ℝ) : 0 ≤ fractionalSlopeEnvelope s := by
  unfold fractionalSlopeEnvelope
  split <;> positivity

lemma fractionalRadiusEnvelope_nonneg (s : ℝ) : 0 ≤ fractionalRadiusEnvelope s := by
  unfold fractionalRadiusEnvelope
  split <;> positivity

lemma fractionalProfile_threeQuarter_sq_le_exp (x : ℝ) :
    fractionalProfile (3/4) x^2 ≤ Real.exp (6*x) := by
  have hh := Real.rpow_le_rpow (profile_pos x).le (profile_le_exp x) (by norm_num : (0:ℝ) ≤ 3/4)
  rw [← Real.exp_mul, show (4*x)*(3/4:ℝ)=3*x by ring] at hh
  have hs := pow_le_pow_left₀ (Real.rpow_pos_of_pos (profile_pos x) (3/4)).le hh 2
  rw [pow_two (Real.exp _), ← Real.exp_add, show 3*x+3*x=6*x by ring] at hs
  exact hs

lemma fractionalCutoff_nonneg (x : ℝ) : 0 ≤ min 1 (fractionalProfile (3/4) x) :=
  le_min (by norm_num) (Real.rpow_pos_of_pos (profile_pos x) _).le

lemma radialDensity_fractionalCutoff_le {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    radialDensity p s*(min 1 (fractionalProfile (3/4) (-s)))^2 ≤ fractionalSlopeEnvelope s := by
  have hρ := (radialDensity_bounds hp s).2
  by_cases hs : s ≤ 0
  · rw [ite_eq_left hs] at hρ
    rw [fractionalSlopeEnvelope, ite_eq_left hs]
    have hc := pow_le_pow_left₀ (fractionalCutoff_nonneg (-s)) (min_le_left 1 (fractionalProfile (3/4) (-s))) 2
    simp only [one_pow] at hc
    exact (mul_le_mul hρ hc (sq_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)
  · rw [ite_eq_right hs] at hρ
    rw [fractionalSlopeEnvelope, ite_eq_right hs]
    have hc := (pow_le_pow_left₀ (fractionalCutoff_nonneg (-s))
      (min_le_right 1 (fractionalProfile (3/4) (-s))) 2).trans (fractionalProfile_threeQuarter_sq_le_exp (-s))
    have hm := mul_le_mul hρ hc (sq_nonneg _) (Real.exp_pos _).le
    apply hm.trans_eq
    rw [← Real.exp_add]
    congr 1
    ring

lemma radialDensity_radius_fractionalCutoff_le {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    radialDensity p s*((p+s)*(min 1 (fractionalProfile (3/4) (-s)))^2) ≤ p*fractionalRadiusEnvelope s := by
  have hp0 : 0 < p := by linarith only [hp]
  have hρ := (radialDensity_bounds hp s).1
  have hh := radialDensity_fractionalCutoff_le hp s
  by_cases hs : s ≤ 0
  · rw [fractionalSlopeEnvelope, ite_eq_left hs, fractionalRadiusEnvelope, ite_eq_left hs] at *
    calc _ = (p+s)*(radialDensity p s*(min 1 (fractionalProfile (3/4) (-s)))^2) := by ring
         _ ≤ p*(radialDensity p s*(min 1 (fractionalProfile (3/4) (-s)))^2) :=
           mul_le_mul_of_nonneg_right (by linarith only [hs]) (mul_nonneg hρ (sq_nonneg _))
         _ ≤ _ := mul_le_mul_of_nonneg_left hh hp0.le
  · have hs0 : 0 ≤ s := (lt_of_not_ge hs).le
    rw [fractionalSlopeEnvelope, ite_eq_right hs, fractionalRadiusEnvelope, ite_eq_right hs] at *
    have he : p+s ≤ 2*p*Real.exp s := by
      have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) hp0.le
      have hsp : s ≤ p*s := by nlinarith only [hp, hs0]
      nlinarith only [hm, hsp, mul_nonneg hp0.le (Real.exp_pos s).le]
    calc _ = (p+s)*(radialDensity p s*(min 1 (fractionalProfile (3/4) (-s)))^2) := by ring
         _ ≤ (p+s)*Real.exp (-5*s) := mul_le_mul_of_nonneg_left hh (add_nonneg hp0.le hs0)
         _ ≤ (2*p*Real.exp s)*Real.exp (-5*s) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
         _ = (2*p)*(Real.exp s*Real.exp (-5*s)) := by ring
         _ = _ := by rw [← Real.exp_add, show s + -5*s = -4*s by ring]; ring

lemma integrable_fractionalSlopeEnvelope : Integrable fractionalSlopeEnvelope := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · have hi := integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/2) 0
    apply hi.congr_fun _ measurableSet_Iic
    intro s hs
    simp only [fractionalSlopeEnvelope, ite_eq_left (show s ≤ 0 from hs)]
    congr 1
    ring
  · have hi := integrableOn_exp_mul_Ioi (by norm_num : (-5:ℝ) < 0) 0
    apply hi.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [fractionalSlopeEnvelope, ite_eq_right (not_le.mpr (show 0 < s from hs))]

lemma integrable_fractionalRadiusEnvelope : Integrable fractionalRadiusEnvelope := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · have hi := integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/2) 0
    apply hi.congr_fun _ measurableSet_Iic
    intro s hs
    simp only [fractionalRadiusEnvelope, ite_eq_left (show s ≤ 0 from hs)]
    congr 1
    ring
  · have hi : IntegrableOn (fun s : ℝ => 2*Real.exp (-4*s)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-4:ℝ) < 0) 0).const_mul 2
    apply hi.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [fractionalRadiusEnvelope, ite_eq_right (not_le.mpr (show 0 < s from hs))]

lemma integrable_radialDensity_fractionalCutoff {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun s => radialDensity p s*(min 1 (fractionalProfile (3/4) (-s)))^2) := by
  have hc : Continuous (fun s : ℝ => (min 1 (fractionalProfile (3/4) (-s)))^2) :=
    (continuous_const.min ((continuous_fractionalProfile (3/4)).comp continuous_neg)).pow 2
  refine integrable_fractionalSlopeEnvelope.mono'
    ((measurable_radialDensity p).mul hc.measurable).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_of_nonneg (mul_nonneg (radialDensity_bounds hp s).1 (sq_nonneg _))]
  exact radialDensity_fractionalCutoff_le hp s

lemma integrable_radialDensity_radius_fractionalCutoff {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun s => radialDensity p s*((p+s)*(min 1 (fractionalProfile (3/4) (-s)))^2)) := by
  have hc : Continuous (fun s : ℝ => (p+s)*(min 1 (fractionalProfile (3/4) (-s)))^2) :=
    (continuous_const.add continuous_id).mul
      ((continuous_const.min ((continuous_fractionalProfile (3/4)).comp continuous_neg)).pow 2)
  refine (integrable_fractionalRadiusEnvelope.const_mul p).mono'
    ((measurable_radialDensity p).mul hc.measurable).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro s
  have hn : 0 ≤ radialDensity p s*((p+s)*(min 1 (fractionalProfile (3/4) (-s)))^2) := by
    by_cases hs : -p < s
    · exact mul_nonneg (radialDensity_bounds hp s).1
        (mul_nonneg (by linarith only [hs]) (sq_nonneg _))
    · rw [radialDensity, ite_eq_right hs, zero_mul]
  rw [Real.norm_of_nonneg hn]
  exact radialDensity_radius_fractionalCutoff_le hp s

end HighDimPolya

end
end

/-! ## Convex endpoint bound for the square of the profile -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped InnerProductSpace
open Set

lemma hasDerivAt_profileSquare (x : ℝ) : HasDerivAt (fun x => profile x^2)
    (2*profile x*profileSlope x) x := by
  convert (hasDerivAt_profile x).pow 2 using 1; simp only [Nat.cast_ofNat]; ring

lemma convexOn_profileSquare : ConvexOn ℝ univ (fun x => profile x^2) := by
  exact convexOn_profile.pow (fun x _ => (profile_pos x).le) 2

lemma profileSquare_sub_le_slope {x y : ℝ} (hxy : x ≤ y) :
    profile y^2-profile x^2 ≤ (y-x)*(2*profile y*profileSlope y) := by
  rcases hxy.eq_or_lt with he | hl
  · rw [he, sub_self, sub_self, zero_mul]
  · have hh := convexOn_profileSquare.slope_le_of_hasDerivAt (mem_univ x) (mem_univ y) hl
      (hasDerivAt_profileSquare y)
    rw [slope_def_field] at hh
    have hd : 0 < y-x := sub_pos.mpr hl
    have hm := (div_le_iff₀ hd).mp hh
    simpa only [mul_comm] using hm

lemma profileSquare_difference_sq_le (x y : ℝ) :
    (profile x^2-profile y^2)^2 ≤ (x-y)^2*
      ((2*profile x*profileSlope x)^2+(2*profile y*profileSlope y)^2) := by
  wlog hxy : x ≤ y generalizing x y
  · have hh := this y x (le_of_not_ge hxy)
    have he : (profile y^2-profile x^2)^2 = (profile x^2-profile y^2)^2 := by ring
    have he' : (y-x)^2 = (x-y)^2 := by ring
    rw [he, he', add_comm] at hh
    exact hh
  have hn : 0 ≤ profile y^2-profile x^2 := sub_nonneg.mpr
    (pow_le_pow_left₀ (profile_pos x).le (strictMono_profile.monotone hxy) 2)
  have hh := profileSquare_sub_le_slope hxy
  have hs := pow_le_pow_left₀ hn hh 2
  rw [mul_pow] at hs
  have he : (profile y^2-profile x^2)^2 = (profile x^2-profile y^2)^2 := by ring
  have he' : (y-x)^2 = (x-y)^2 := by ring
  rw [he, he'] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))

lemma radialSymbolSquare_translation_difference_sq_le {d : ℕ} (ξ v : Ambient d) :
    (radialSymbol d (ξ+v)^2-radialSymbol d ξ^2)^2 ≤
      (8*(⟪ξ,v⟫_ℝ)^2+2*‖v‖^4)*(2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2+
      (8*(⟪ξ+v,v⟫_ℝ)^2+2*‖v‖^4)*(2*radialSymbol d (ξ+v)*profileSlope ((d:ℝ)/2-‖ξ+v‖^2))^2 := by
  have hh := profileSquare_difference_sq_le ((d:ℝ)/2-‖ξ‖^2) ((d:ℝ)/2-‖ξ+v‖^2)
  have he : (((d:ℝ)/2-‖ξ‖^2)-((d:ℝ)/2-‖ξ+v‖^2))^2 = (‖ξ+v‖^2-‖ξ‖^2)^2 := by ring
  rw [he, mul_add] at hh
  have hl := norm_square_translation_difference ξ v
  have hr := norm_square_translation_difference (ξ+v) (-v)
  simp only [add_neg_cancel_right, inner_neg_right, norm_neg, neg_sq] at hr
  have hrev : (‖ξ‖^2-‖ξ+v‖^2)^2 = (‖ξ+v‖^2-‖ξ‖^2)^2 := by ring
  rw [hrev] at hr
  have he' : (profile ((d:ℝ)/2-‖ξ‖^2)^2-profile ((d:ℝ)/2-‖ξ+v‖^2)^2)^2 =
      (radialSymbol d (ξ+v)^2-radialSymbol d ξ^2)^2 := by unfold radialSymbol; ring
  rw [he'] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hr (sq_nonneg _)))

end HighDimPolya

end
end

/-! ## Uniform radial envelopes for the squared profile and its derivative -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

def squareSlopeEnvelope (s : ℝ) : ℝ :=
  if s ≤ 0 then 256*Real.exp (s/4) else 4*Real.exp (-7*s)

def squareSlopeRadiusEnvelope (s : ℝ) : ℝ :=
  if s ≤ 0 then 256*Real.exp (s/4) else 8*Real.exp (-6*s)

def profileFourthEnvelope (s : ℝ) : ℝ :=
  if s ≤ 0 then 65536*Real.exp (s/4) else Real.exp (-7*s)

lemma squareSlopeEnvelope_nonneg (s : ℝ) : 0 ≤ squareSlopeEnvelope s := by
  unfold squareSlopeEnvelope
  split <;> positivity
lemma squareSlopeRadiusEnvelope_nonneg (s : ℝ) : 0 ≤ squareSlopeRadiusEnvelope s := by
  unfold squareSlopeRadiusEnvelope
  split <;> positivity
lemma profileFourthEnvelope_nonneg (s : ℝ) : 0 ≤ profileFourthEnvelope s := by
  unfold profileFourthEnvelope
  split <;> positivity

lemma radialDensity_squareSlope_le {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    radialDensity p s*(2*profile (-s)*profileSlope (-s))^2 ≤ squareSlopeEnvelope s := by
  have hf := radialDensity_profile_sq_le hp s
  by_cases hs : s ≤ 0
  · rw [squareSlopeEnvelope, ite_eq_left hs, profileRadialEnvelope, ite_eq_left hs] at *
    have hb : profileSlope (-s)^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (profileSlope_pos _).le (profileSlope_lt_one (-s)).le 2
    have hm := mul_le_mul_of_nonneg_left hb
      (mul_nonneg (radialDensity_bounds hp s).1 (sq_nonneg (profile (-s))))
    nlinarith only [hf, hm]
  · rw [squareSlopeEnvelope, ite_eq_right hs, profileRadialEnvelope, ite_eq_right hs] at *
    have hb : profileSlope (-s)^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (profileSlope_pos _).le (profileSlope_lt_one (-s)).le 2
    have hm := mul_le_mul_of_nonneg_left hb
      (mul_nonneg (radialDensity_bounds hp s).1 (sq_nonneg (profile (-s))))
    nlinarith only [hf, hm]

lemma radialDensity_radius_squareSlope_le {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    radialDensity p s*((p+s)*(2*profile (-s)*profileSlope (-s))^2) ≤ p*squareSlopeRadiusEnvelope s := by
  have hp0 : 0 < p := by linarith only [hp]
  have hρ := (radialDensity_bounds hp s).1
  have hh := radialDensity_squareSlope_le hp s
  by_cases hs : s ≤ 0
  · rw [squareSlopeRadiusEnvelope, ite_eq_left hs, squareSlopeEnvelope, ite_eq_left hs] at *
    calc _ = (p+s)*(radialDensity p s*(2*profile (-s)*profileSlope (-s))^2) := by ring
         _ ≤ p*(radialDensity p s*(2*profile (-s)*profileSlope (-s))^2) :=
           mul_le_mul_of_nonneg_right (by linarith only [hs]) (mul_nonneg hρ (sq_nonneg _))
         _ ≤ _ := mul_le_mul_of_nonneg_left hh hp0.le
  · have hs0 : 0 ≤ s := (lt_of_not_ge hs).le
    rw [squareSlopeRadiusEnvelope, ite_eq_right hs, squareSlopeEnvelope, ite_eq_right hs] at *
    have he : p+s ≤ 2*p*Real.exp s := by
      have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) hp0.le
      have hsp : s ≤ p*s := by nlinarith only [hp, hs0]
      nlinarith only [hm, hsp, mul_nonneg hp0.le (Real.exp_pos s).le]
    calc _ = (p+s)*(radialDensity p s*(2*profile (-s)*profileSlope (-s))^2) := by ring
         _ ≤ (p+s)*(4*Real.exp (-7*s)) := mul_le_mul_of_nonneg_left hh (add_nonneg hp0.le hs0)
         _ ≤ (2*p*Real.exp s)*(4*Real.exp (-7*s)) := mul_le_mul_of_nonneg_right he (by positivity)
         _ = (8*p)*(Real.exp s*Real.exp (-7*s)) := by ring
         _ = _ := by rw [← Real.exp_add, show s + -7*s = -6*s by ring]; ring

lemma integrable_squareSlopeEnvelope : Integrable squareSlopeEnvelope := by
  have he : squareSlopeEnvelope = fun s => 4*profileRadialEnvelope s := by
    funext s
    unfold squareSlopeEnvelope profileRadialEnvelope
    split <;> ring
  rw [he]
  exact integrable_profileRadialEnvelope.const_mul 4

lemma integrable_squareSlopeRadiusEnvelope : Integrable squareSlopeRadiusEnvelope := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun s : ℝ => 256*Real.exp ((1/4)*s)) (Iic 0) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/4) 0).const_mul 256
    apply hi.congr_fun _ measurableSet_Iic
    intro s hs
    simp only [squareSlopeRadiusEnvelope, ite_eq_left (show s ≤ 0 from hs)]
    congr 2
    ring
  · have hi : IntegrableOn (fun s : ℝ => 8*Real.exp (-6*s)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-6:ℝ) < 0) 0).const_mul 8
    apply hi.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [squareSlopeRadiusEnvelope, ite_eq_right (not_le.mpr (show 0 < s from hs))]

lemma profile_le_exp_sixteenth {x : ℝ} (hx : 0 ≤ x) : profile x ≤ 16*Real.exp (x/16) := by
  have he := Real.add_one_le_exp (x/16)
  exact (profile_le_add_one hx).trans (by linarith only [he])

lemma radialDensity_profile_fourth_le {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    radialDensity p s*profile (-s)^4 ≤ profileFourthEnvelope s := by
  have hρ := (radialDensity_bounds hp s).2
  by_cases hs : s ≤ 0
  · rw [ite_eq_left hs] at hρ
    rw [profileFourthEnvelope, ite_eq_left hs]
    have hf := pow_le_pow_left₀ (profile_pos _).le
      (profile_le_exp_sixteenth (show 0 ≤ -s by linarith only [hs])) 4
    calc _ ≤ Real.exp (s/2)*(16*Real.exp (-s/16))^4 :=
           mul_le_mul hρ hf (pow_nonneg (profile_pos _).le 4) (Real.exp_pos _).le
         _ = _ := by
           rw [mul_pow, ← Real.exp_natCast_mul, ← mul_assoc,
             mul_comm (Real.exp (s/2)) (16^4), mul_assoc, ← Real.exp_add]
           norm_num
           ring
  · rw [ite_eq_right hs] at hρ
    rw [profileFourthEnvelope, ite_eq_right hs]
    have hf := pow_le_pow_left₀ (profile_pos _).le (profile_le_exp (-s)) 4
    have he : Real.exp s*Real.exp (4*(-s))^4 = Real.exp (-15*s) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    calc _ ≤ Real.exp s*Real.exp (4*(-s))^4 :=
           mul_le_mul hρ hf (pow_nonneg (profile_pos _).le 4) (Real.exp_pos _).le
         _ = _ := he
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [lt_of_not_ge hs])

lemma integrable_profileFourthEnvelope : Integrable profileFourthEnvelope := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun s : ℝ => 65536*Real.exp ((1/4)*s)) (Iic 0) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/4) 0).const_mul 65536
    apply hi.congr_fun _ measurableSet_Iic
    intro s hs
    simp only [profileFourthEnvelope, ite_eq_left (show s ≤ 0 from hs)]
    congr 2
    ring
  · have hi := integrableOn_exp_mul_Ioi (by norm_num : (-7:ℝ) < 0) 0
    apply hi.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [profileFourthEnvelope, ite_eq_right (not_le.mpr (show 0 < s from hs))]

end HighDimPolya

end
end

/-! ## Orthogonal compression and variance identities -/

public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

lemma isometric_inclusion_adjoint_left_inverse (U : H →ₗᵢ[ℂ] G) (u : H) :
    adjoint U.toContinuousLinearMap (U u) = u := by
  have hh := (isometry_iff_adjoint_comp_self U.toContinuousLinearMap).mp U.isometry
  exact congrArg (fun T : H →L[ℂ] H => T u) hh

/-- Orthogonal splitting of the norm under an actual Hilbert-space inclusion. -/
lemma isometric_inclusion_variance_norm (U : H →ₗᵢ[ℂ] G) (v : G) :
    ‖v - U (adjoint U.toContinuousLinearMap v)‖^2 =
      ‖v‖^2 - ‖adjoint U.toContinuousLinearMap v‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ), LinearIsometry.norm_map]
  have hi : RCLike.re ⟪v, U (adjoint U.toContinuousLinearMap v)⟫_ℂ =
      ‖adjoint U.toContinuousLinearMap v‖^2 := by
    change RCLike.re ⟪v, U.toContinuousLinearMap (adjoint U.toContinuousLinearMap v)⟫_ℂ = _
    rw [← adjoint_inner_left U.toContinuousLinearMap]
    exact inner_self_eq_norm_sq _
  rw [hi]
  ring

/-- The compression is self-adjoint whenever the multiplier is. -/
lemma isometric_compression_isSelfAdjoint (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    (hM : IsSelfAdjoint M) : IsSelfAdjoint
      ((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)) := by
  apply isSelfAdjoint_iff'.mpr
  rw [adjoint_comp, adjoint_comp, adjoint_adjoint, (isSelfAdjoint_iff').mp hM, comp_assoc]

/-- Source-normalized diagonal variance of the compressed multiplier.
No eigenspace or trace premise is used in this pointwise identity. -/
lemma isometric_compression_variance (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    (hM : IsSelfAdjoint M) (u : H) :
    Complex.re ⟪((adjoint U.toContinuousLinearMap).comp ((M.comp M).comp U.toContinuousLinearMap)) u, u⟫_ℂ -
      ‖((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)) u‖^2 =
      ‖M (U u) - U (adjoint U.toContinuousLinearMap (M (U u)))‖^2 := by
  have he : Complex.re ⟪((adjoint U.toContinuousLinearMap).comp
      ((M.comp M).comp U.toContinuousLinearMap)) u, u⟫_ℂ = ‖M (U u)‖^2 := by
    rw [comp_apply, comp_apply, comp_apply, adjoint_inner_left]
    change Complex.re ⟪M (M (U u)), U u⟫_ℂ = _
    rw [← adjoint_inner_right M, (isSelfAdjoint_iff').mp hM]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (M (U u))
  rw [he, isometric_inclusion_variance_norm]
  rfl

omit [CompleteSpace H] [CompleteSpace G] in
lemma hilbertSchmidtEnergy_sub_of_orthogonal {ι : Type*}
    (S T : H →L[ℂ] G) (b : HilbertBasis ι ℂ H)
    (h : ∀ u, ⟪S u, T u⟫_ℂ = 0) :
    hilbertSchmidtEnergy (S-T) b = hilbertSchmidtEnergy S b + hilbertSchmidtEnergy T b := by
  unfold hilbertSchmidtEnergy
  rw [← tsum_add]
  apply tsum_congr
  intro i
  rw [sub_apply, norm_sub_sq (𝕜 := ℂ), h, RCLike.zero_re, mul_zero, sub_zero,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

/-- The two off-diagonal blocks have the same energy and orthogonal images. -/
lemma offDiagonal_commutator_energy {ι κ : Type*}
    (U : H →ₗᵢ[ℂ] G) (T : H →L[ℂ] G)
    (hT : (adjoint U.toContinuousLinearMap).comp T = 0)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G) :
    hilbertSchmidtEnergy (U.toContinuousLinearMap.comp (adjoint T) -
      T.comp (adjoint U.toContinuousLinearMap)) c = 2 * hilbertSchmidtEnergy T b := by
  have ho (v : G) : ⟪(U.toContinuousLinearMap.comp (adjoint T)) v,
      (T.comp (adjoint U.toContinuousLinearMap)) v⟫_ℂ = 0 := by
    rw [comp_apply, comp_apply, ← adjoint_inner_right U.toContinuousLinearMap]
    have hz := congrArg (fun A : H →L[ℂ] H => A (adjoint U.toContinuousLinearMap v)) hT
    change adjoint U.toContinuousLinearMap (T (adjoint U.toContinuousLinearMap v)) = 0 at hz
    rw [hz, inner_zero_right]
  rw [hilbertSchmidtEnergy_sub_of_orthogonal _ _ c ho,
    hilbertSchmidtEnergy_comp_isometry_adjoint _ U b c]
  have he : hilbertSchmidtEnergy (U.toContinuousLinearMap.comp (adjoint T)) c =
      hilbertSchmidtEnergy T b := by
    have hn : hilbertSchmidtEnergy (U.toContinuousLinearMap.comp (adjoint T)) c =
        hilbertSchmidtEnergy (adjoint T) c := by
      unfold hilbertSchmidtEnergy
      apply tsum_congr
      intro i
      change ENNReal.ofReal (‖U (adjoint T (c i))‖^2) = _
      rw [LinearIsometry.norm_map]
    rw [hn, hilbertSchmidtEnergy_adjoint T b c]
  rw [he, two_mul]

/-- The off-diagonal map of a genuine orthogonal compression. -/
@[expose] def compressionOffDiagonal (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) : H →L[ℂ] G :=
  M.comp U.toContinuousLinearMap - U.toContinuousLinearMap.comp
    ((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap))

lemma compressionOffDiagonal_orthogonal (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) :
    (adjoint U.toContinuousLinearMap).comp (compressionOffDiagonal U M) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  change adjoint U.toContinuousLinearMap (M (U u) -
    U (adjoint U.toContinuousLinearMap (M (U u)))) = 0
  rw [map_sub, isometric_inclusion_adjoint_left_inverse, sub_self]

lemma compressionOffDiagonal_commutator (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    (hM : IsSelfAdjoint M) :
    (U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)).comp M -
      M.comp (U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)) =
    U.toContinuousLinearMap.comp (adjoint (compressionOffDiagonal U M)) -
      (compressionOffDiagonal U M).comp (adjoint U.toContinuousLinearMap) := by
  have hC := (isSelfAdjoint_iff').mp (isometric_compression_isSelfAdjoint U M hM)
  rw [compressionOffDiagonal, map_sub, adjoint_comp, adjoint_comp,
    (isSelfAdjoint_iff').mp hM, comp_sub, sub_comp]
  rw [hC]
  simp only [comp_assoc]
  abel

lemma compression_commutator_energy {ι κ : Type*} (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) (hM : IsSelfAdjoint M)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G) :
    hilbertSchmidtEnergy ((U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)).comp M -
      M.comp (U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap))) c =
      2 * hilbertSchmidtEnergy (compressionOffDiagonal U M) b := by
  rw [compressionOffDiagonal_commutator U M hM]
  exact offDiagonal_commutator_energy U _ (compressionOffDiagonal_orthogonal U M) b c

/-- Inclusive diagonal sum of the compression variance is half the actual
commutator energy. It is an extended sum, so the equality also precedes any
trace-class finiteness argument. -/
lemma compression_variance_sum {ι κ : Type*} (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) (hM : IsSelfAdjoint M)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G) :
    2 * (∑' i, ENNReal.ofReal (
      Complex.re ⟪((adjoint U.toContinuousLinearMap).comp
        ((M.comp M).comp U.toContinuousLinearMap)) (b i), b i⟫_ℂ -
      ‖((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)) (b i)‖^2)) =
    hilbertSchmidtEnergy ((U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)).comp M -
      M.comp (U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap))) c := by
  rw [compression_commutator_energy U M hM b c]
  congr 1
  unfold hilbertSchmidtEnergy
  apply tsum_congr
  intro i
  rw [isometric_compression_variance U M hM]
  rfl

/-- The finite Hilbert–Schmidt variance is the difference of the two genuine
absolutely convergent squared-column traces. -/
lemma compression_variance_energy {ι : Type*} (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) (b : HilbertBasis ι ℂ H)
    (hMU : hilbertSchmidtEnergy (M.comp U.toContinuousLinearMap) b < ⊤) :
    ENNReal.ofReal ((∑' i, ‖M (U (b i))‖^2) -
      ∑' i, ‖adjoint U.toContinuousLinearMap (M (U (b i)))‖^2) =
      hilbertSchmidtEnergy (compressionOffDiagonal U M) b := by
  have hv (i : ι) : ‖M (U (b i)) - U (adjoint U.toContinuousLinearMap (M (U (b i))))‖^2 =
      ‖M (U (b i))‖^2 - ‖adjoint U.toContinuousLinearMap (M (U (b i)))‖^2 :=
    isometric_inclusion_variance_norm U _
  have hle (i : ι) : ‖adjoint U.toContinuousLinearMap (M (U (b i)))‖^2 ≤
      ‖M (U (b i))‖^2 := by
    have hh := sq_nonneg ‖M (U (b i)) - U (adjoint U.toContinuousLinearMap (M (U (b i))))‖
    rw [hv] at hh
    exact sub_nonneg.mp hh
  have hS : Summable (fun i => ‖M (U (b i))‖^2) := by
    have hh := hs_summable_columns (M.comp U.toContinuousLinearMap) b hMU
    change Summable (fun i => ‖M (U (b i))‖^2) at hh
    exact hh
  have hC : Summable (fun i => ‖adjoint U.toContinuousLinearMap (M (U (b i)))‖^2) :=
    hS.of_nonneg_of_le (fun _ => sq_nonneg _) hle
  rw [← hS.tsum_sub hC, ENNReal.ofReal_tsum_of_nonneg
    (fun i => sub_nonneg.mpr (hle i)) (hS.sub hC)]
  unfold hilbertSchmidtEnergy
  apply tsum_congr
  intro i
  rw [← hv]
  rfl

omit [CompleteSpace H] [CompleteSpace G] in
lemma hsProductTrace_self_re {ι : Type*} (T : H →L[ℂ] G) (b : HilbertBasis ι ℂ H)
    (hT : hilbertSchmidtEnergy T b < ⊤) :
    (hsProductTrace T T b).re = ∑' i, ‖T (b i)‖^2 := by
  rw [hsProductTrace, Complex.re_tsum (hs_summable_diagonal T T b hT hT)]
  apply tsum_congr
  intro i
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

omit [CompleteSpace H] [CompleteSpace G] in
lemma hilbertSchmidtEnergy_ofReal_sum {ι : Type*} (T : H →L[ℂ] G)
    (b : HilbertBasis ι ℂ H) (hT : hilbertSchmidtEnergy T b < ⊤) :
    hilbertSchmidtEnergy T b = ENNReal.ofReal (∑' i, ‖T (b i)‖^2) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hs_summable_columns T b hT)]
  rfl

omit [CompleteSpace H] in
lemma hilbertBasis_countable_of_separable {ι : Type*} [TopologicalSpace.SeparableSpace H]
    (b : HilbertBasis ι ℂ H) : Countable ι := by
  have hd : Pairwise (fun i j => Disjoint (Metric.ball (b i) (1/2:ℝ)) (Metric.ball (b j) (1/2:ℝ))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have he : dist (b i) (b j)^2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), b.orthonormal.inner_eq_zero hij,
        RCLike.zero_re, b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one]
      norm_num
    have hn := dist_nonneg (x := b i) (y := b j)
    nlinarith only [he, hn]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)

end HighDimPolya

end
end

/-! ## Positive compression off-diagonal comparison for the cubic moment -/

public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

lemma compressionOffDiagonal_apply_orthogonal (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) (u v : H) :
    ⟪compressionOffDiagonal U M u, U v⟫_ℂ = 0 := by
  change ⟪compressionOffDiagonal U M u, U.toContinuousLinearMap v⟫_ℂ = 0
  rw [← adjoint_inner_left U.toContinuousLinearMap]
  have hh := congrArg (fun T : H →L[ℂ] H => T u) (compressionOffDiagonal_orthogonal U M)
  change adjoint U.toContinuousLinearMap (compressionOffDiagonal U M u) = 0 at hh
  rw [hh, inner_zero_left]

lemma compressionOffDiagonal_square_eigen (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    (u : H) (μ : ℝ) (he : adjoint U.toContinuousLinearMap (M (U u)) = (μ:ℂ) • u) :
    compressionOffDiagonal U (M.comp M) u = (μ:ℂ) • compressionOffDiagonal U M u +
      (M (compressionOffDiagonal U M u) - U (adjoint U.toContinuousLinearMap
        (M (compressionOffDiagonal U M u)))) := by
  change M (M (U u))-U (adjoint U.toContinuousLinearMap (M (M (U u)))) = _
  change _ = (μ:ℂ) • (M (U u)-U (adjoint U.toContinuousLinearMap (M (U u)))) +
    (M (M (U u)-U (adjoint U.toContinuousLinearMap (M (U u))))-
      U (adjoint U.toContinuousLinearMap (M (M (U u)-U (adjoint U.toContinuousLinearMap (M (U u)))))))
  simp only [he, map_sub, map_smul]
  module

/-- Positivity of the multiplier controls the compressed off-diagonal
factor at an eigenvector. No commutator estimate is assumed. -/
lemma compressionOffDiagonal_square_eigen_norm (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    (hM : M.IsPositive) (u : H) (μ : ℝ) (hμ : 0 ≤ μ)
    (he : adjoint U.toContinuousLinearMap (M (U u)) = (μ:ℂ) • u) :
    μ * ‖compressionOffDiagonal U M u‖ ≤ ‖compressionOffDiagonal U (M.comp M) u‖ := by
  let t := compressionOffDiagonal U M u
  let z := M t-U (adjoint U.toContinuousLinearMap (M t))
  have hi : ⟪t, U (adjoint U.toContinuousLinearMap (M t))⟫_ℂ = 0 :=
    compressionOffDiagonal_apply_orthogonal U M u _
  have hn : 0 ≤ Complex.re ⟪t,z⟫_ℂ := by
    change 0 ≤ Complex.re ⟪t, M t-U (adjoint U.toContinuousLinearMap (M t))⟫_ℂ
    rw [inner_sub_right, hi, sub_zero]
    exact hM.re_inner_nonneg_right t
  have hb := norm_add_sq (𝕜 := ℂ) ((μ:ℂ) • t) z
  rw [inner_smul_left, Complex.conj_ofReal] at hb
  have heR : RCLike.re ((μ:ℂ)*⟪t,z⟫_ℂ) = μ*Complex.re ⟪t,z⟫_ℂ := by
    change Complex.re ((μ:ℂ)*⟪t,z⟫_ℂ) = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [heR, norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ, mul_pow] at hb
  have hp := mul_nonneg hμ hn
  have ht := norm_nonneg (compressionOffDiagonal U (M.comp M) u)
  have heq := compressionOffDiagonal_square_eigen U M u μ he
  change compressionOffDiagonal U (M.comp M) u = (μ:ℂ) • t+z at heq
  rw [← heq] at hb
  have hl := mul_nonneg hμ (norm_nonneg t)
  nlinarith only [hb, hp, sq_nonneg ‖z‖, ht, hl]

end HighDimPolya

end
end

/-! ## Cubic compression loss at a real eigenvalue -/

public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

lemma compression_cubic_eigen_loss (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) (hM : IsSelfAdjoint M)
    (u : H) (μ : ℝ) (he : adjoint U.toContinuousLinearMap (M (U u)) = (μ:ℂ) • u) :
    Complex.re ⟪M (M (M (U u))), U u⟫_ℂ - μ^3*‖u‖^2 =
      μ*‖compressionOffDiagonal U M u‖^2 +
      Complex.re ⟪compressionOffDiagonal U M u, compressionOffDiagonal U (M.comp M) u⟫_ℂ := by
  let t := compressionOffDiagonal U M u
  let z := compressionOffDiagonal U (M.comp M) u
  have horth : ⟪t,U u⟫_ℂ = 0 := compressionOffDiagonal_apply_orthogonal U M u u
  have hMu : M (U u) = (μ:ℂ) • U u+t := by
    dsimp [t]
    change M (U u) = (μ:ℂ) • U u+(M (U u)-U (adjoint U.toContinuousLinearMap (M (U u))))
    rw [he, map_smul]
    module
  have hz : M (M (U u)) = U (adjoint U.toContinuousLinearMap (M (M (U u))))+z := by
    dsimp [z]
    change M (M (U u)) = U (adjoint U.toContinuousLinearMap (M (M (U u))))+
      (M (M (U u))-U (adjoint U.toContinuousLinearMap (M (M (U u)))))
    abel
  have htOrth : ⟪t,U (adjoint U.toContinuousLinearMap (M (M (U u))))⟫_ℂ = 0 :=
    compressionOffDiagonal_apply_orthogonal U M u _
  have hsq : Complex.re ⟪M (M (U u)), U u⟫_ℂ = μ^2*‖u‖^2+‖t‖^2 := by
    have hi := adjoint_inner_right M (M (U u)) (U u)
    rw [(isSelfAdjoint_iff').mp hM] at hi
    rw [← hi]
    change RCLike.re ⟪M (U u), M (U u)⟫_ℂ = _
    rw [inner_self_eq_norm_sq, hMu, norm_add_sq (𝕜 := ℂ), inner_smul_left,
      inner_eq_zero_symm.mpr horth, mul_zero, RCLike.zero_re, mul_zero, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, LinearIsometry.norm_map]
    ring
  have hi := adjoint_inner_left M (U u) (M (M (U u)))
  rw [(isSelfAdjoint_iff').mp hM] at hi
  have hsplit := congrArg (fun v : G => ⟪M (M (U u)), v⟫_ℂ) hMu
  simp only [inner_add_right, inner_smul_right] at hsplit
  have hreal : Complex.re ((μ:ℂ)*⟪M (M (U u)), U u⟫_ℂ) =
      μ*Complex.re ⟪M (M (U u)), U u⟫_ℂ := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hi, hsplit, Complex.add_re, hreal, hsq, hz, inner_add_left,
    inner_eq_zero_symm.mpr htOrth, zero_add]
  have hre : Complex.re ⟪z,t⟫_ℂ = Complex.re ⟪t,z⟫_ℂ := inner_re_symm (𝕜 := ℂ) z t
  rw [hre]
  change _ = μ*‖t‖^2+Complex.re ⟪t,z⟫_ℂ
  ring

/-- The cubic compression loss is bounded by the squared off-diagonal
columns of M and M², using positivity rather than an operator-norm factor. -/
lemma compression_cubic_eigen_loss_upper (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    (hM : M.IsPositive) (u : H) (μ : ℝ) (hμ : 0 ≤ μ)
    (he : adjoint U.toContinuousLinearMap (M (U u)) = (μ:ℂ) • u) :
    Complex.re ⟪M (M (M (U u))), U u⟫_ℂ - μ^3*‖u‖^2 ≤
      ‖compressionOffDiagonal U M u‖^2 + ‖compressionOffDiagonal U (M.comp M) u‖^2 := by
  rw [compression_cubic_eigen_loss U M hM.isSelfAdjoint u μ he]
  have hn := compressionOffDiagonal_square_eigen_norm U M hM u μ hμ he
  have hm := mul_le_mul_of_nonneg_right hn (norm_nonneg (compressionOffDiagonal U M u))
  have hi : Complex.re ⟪compressionOffDiagonal U M u, compressionOffDiagonal U (M.comp M) u⟫_ℂ ≤
      ‖compressionOffDiagonal U M u‖ * ‖compressionOffDiagonal U (M.comp M) u‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
  have hs := sq_nonneg (‖compressionOffDiagonal U M u‖-‖compressionOffDiagonal U (M.comp M) u‖)
  nlinarith only [hm, hi, hs]

end HighDimPolya

end
end

/-! ## Radial compression variance and the sharp second trace loss -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ComplexConjugate ENNReal

lemma radial_multiplier_isSelfAdjoint (d : ℕ) :
    IsSelfAdjoint (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)) := by
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [radialSymbolTop_coeFn d] with ξ hx
  change star (radialSymbolTop d ξ) = radialSymbolTop d ξ
  rw [hx]
  change conj (radialSymbol d ξ : ℂ) = (radialSymbol d ξ : ℂ)
  exact Complex.conj_ofReal _

lemma radial_compression_isPositive {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] :
    (domainMultiplierCompression hs (radialSymbolTop d)).IsPositive := by
  rw [← positiveMultiplierCompression_eq_domainMultiplierCompression hs (radialSymbol d)
    (radialSymbol_continuous d) (fun ξ => (radialSymbol_pos d ξ).le)
    (integrable_radialSymbol d) (radialSymbolTop d) (radialSymbolTop_coeFn d)]
  exact positiveMultiplierCompression_isPositive _ _ _ _ _

lemma radial_compression_isSelfAdjoint {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) : IsSelfAdjoint (domainMultiplierCompression hs (radialSymbolTop d)) :=
  isometric_compression_isSelfAdjoint (domainFourierIsometry hs) _ (radial_multiplier_isSelfAdjoint d)

lemma radial_multiplier_inclusion_energy {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)).comp
      (domainFourierIsometry hs).toContinuousLinearMap) b =
      volume Ω * ENNReal.ofReal (‖radialSymbolTwo d‖^2) := by
  rw [← weightedDomainFourier_eq_bounded hs (radialSymbolTwo d) (radialSymbolTop d)
    (radialSymbolTwo_eq_top d), weightedDomainFourier_energy]

lemma radial_multiplier_inclusion_energy_lt_top {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)).comp
      (domainFourierIsometry hs).toContinuousLinearMap) b < ⊤ := by
  rw [radial_multiplier_inclusion_energy hs b]
  exact ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) univ) ENNReal.ofReal_lt_top

lemma radial_compression_variance_identity {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι κ : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    2 * ENNReal.ofReal ((∑' i, ‖boundedMultiplier (angularFrequencyMeasure d)
        (radialSymbolTop d) (domainFourierIsometry hs (b i))‖^2) -
      ∑' i, ‖domainMultiplierCompression hs (radialSymbolTop d) (b i)‖^2) =
      hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbolTop d)) c := by
  have he := compression_variance_energy (domainFourierIsometry hs)
    (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)) b
    (radial_multiplier_inclusion_energy_lt_top hs b)
  have hc := compression_commutator_energy (domainFourierIsometry hs)
    (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d))
    (radial_multiplier_isSelfAdjoint d) b c
  change 2 * ENNReal.ofReal ((∑' i, ‖boundedMultiplier (angularFrequencyMeasure d)
    (radialSymbolTop d) (domainFourierIsometry hs (b i))‖^2) -
    ∑' i, ‖adjoint (domainFourierIsometry hs).toContinuousLinearMap
      (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d) (domainFourierIsometry hs (b i)))‖^2) = _
  rw [he]
  exact hc.symm

lemma radialSymbolTwo_sq_norm (d : ℕ) :
    ‖radialSymbolTwo d‖^2 = ∫ ξ, radialSymbol d ξ^2 ∂angularFrequencyMeasure d := by
  rw [sq_norm_L2_eq_integral]
  apply integral_congr_ae
  filter_upwards [radialSymbolTwo_coeFn d] with ξ hx
  rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma radial_multiplier_free_trace {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    (∑' i, ‖boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
      (domainFourierIsometry hs (b i))‖^2) =
      realVolume Ω * ∫ ξ, radialSymbol d ξ^2 ∂angularFrequencyMeasure d := by
  have he := radial_multiplier_inclusion_energy hs b
  rw [hilbertSchmidtEnergy_ofReal_sum _ b (radial_multiplier_inclusion_energy_lt_top hs b)] at he
  have hf : volume Ω ≠ ⊤ := by
    exact (show volume Ω < ⊤ from by simpa using measure_lt_top (volume.restrict Ω) univ).ne
  have hV : volume Ω = ENNReal.ofReal (realVolume Ω) := by
    rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf]
  rw [hV, ← ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg), radialSymbolTwo_sq_norm] at he
  apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (fun _ => sq_nonneg _))
    (mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun _ => sq_nonneg _)))).mp
  exact he

lemma radial_compression_energy_lt_top {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    hilbertSchmidtEnergy (domainMultiplierCompression hs (radialSymbolTop d)) b < ⊤ := by
  have hb := hilbertSchmidtEnergy_comp_left (adjoint (domainFourierIsometry hs).toContinuousLinearMap)
    ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)).comp
      (domainFourierIsometry hs).toContinuousLinearMap) b
  exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (radial_multiplier_inclusion_energy_lt_top hs b))

/-- Second trace loss of the compression. Both terms are
finite; the second is the absolutely convergent trace of its square. -/
def radialSecondTraceLoss {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    {ι : Type*} (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) : ℝ :=
    realVolume Ω * (∫ ξ, radialSymbol d ξ^2 ∂angularFrequencyMeasure d) -
      (hsProductTrace (domainMultiplierCompression hs (radialSymbolTop d))
        (domainMultiplierCompression hs (radialSymbolTop d)) b).re

lemma radialSecondTraceLoss_eq_columns {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    radialSecondTraceLoss hs b =
      (∑' i, ‖boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
        (domainFourierIsometry hs (b i))‖^2) -
      ∑' i, ‖domainMultiplierCompression hs (radialSymbolTop d) (b i)‖^2 := by
  rw [radialSecondTraceLoss, hsProductTrace_self_re _ b (radial_compression_energy_lt_top hs b),
    radial_multiplier_free_trace hs b]

lemma radialSecondTraceLoss_nonneg {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    0 ≤ radialSecondTraceLoss hs b := by
  rw [radialSecondTraceLoss_eq_columns hs b]
  apply sub_nonneg.mpr
  apply Summable.tsum_le_tsum
  · intro i
    have hh := isometric_inclusion_variance_norm (domainFourierIsometry hs)
      (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d) (domainFourierIsometry hs (b i)))
    have hn := sq_nonneg ‖boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
      (domainFourierIsometry hs (b i)) - domainFourierIsometry hs
      (domainMultiplierCompression hs (radialSymbolTop d) (b i))‖
    change 0 ≤ ‖boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
      (domainFourierIsometry hs (b i)) - domainFourierIsometry hs
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap
        (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d) (domainFourierIsometry hs (b i))))‖^2 at hn
    rw [hh] at hn
    exact sub_nonneg.mp hn
  · exact hs_summable_columns _ b (radial_compression_energy_lt_top hs b)
  · exact hs_summable_columns ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)).comp
      (domainFourierIsometry hs).toContinuousLinearMap) b (radial_multiplier_inclusion_energy_lt_top hs b)

lemma radialSecondTraceLoss_commutator {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι κ : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    2 * ENNReal.ofReal (radialSecondTraceLoss hs b) =
      hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbolTop d)) c := by
  rw [radialSecondTraceLoss_eq_columns hs b]
  exact radial_compression_variance_identity hs b c

/-- The sharp asymptotic lower bound for the second trace loss.
The dimension threshold precedes the domain and the Hilbert basis. -/
lemma radialSecondTraceLoss_lower {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ < 1) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d),
      ∀ hs : MeasurableSet Ω, ∀ _hp : 0 < volume Ω, ∀ _hf : volume Ω < ⊤,
      ∀ (ι : Type*) [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)),
      (1-c₀) * profileSquareMass * weylTerm Ω ((d:ℝ)/2) * heatDeficit Ω ((d:ℝ)/2) ≤
        radialSecondTraceLoss hs b := by
  obtain ⟨D, hD⟩ := radial_commutator_lower_sharp hc₀ hc₁
  refine ⟨D, fun d hd Ω hs hp hf ι _ b => ?_⟩
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : TopologicalSpace.SeparableSpace (Lp ℂ 2 (angularFrequencyMeasure d)) := inferInstance
  obtain ⟨κ, c, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable κ := hilbertBasis_countable_of_separable c
  have hh := hD d hd Ω hs hp hf κ c
  rw [← radialSecondTraceLoss_commutator hs b c] at hh
  have hl : 2 * (1-c₀) * profileSquareMass * weylTerm Ω ((d:ℝ)/2) *
      heatDeficit Ω ((d:ℝ)/2) = 2 * ((1-c₀) * profileSquareMass * weylTerm Ω ((d:ℝ)/2) *
      heatDeficit Ω ((d:ℝ)/2)) := by ring
  rw [hl, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] at hh
  have hcancel := (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).mp hh
  exact (ENNReal.ofReal_le_ofReal_iff (radialSecondTraceLoss_nonneg hs b)).mp hcancel

/-- The positive compression has precisely the manuscript's free
first trace, in any countable domain Hilbert basis. -/
lemma radial_compression_positive_trace {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    positiveDiagonalTrace (domainMultiplierCompression hs (radialSymbolTop d)) b =
      volume Ω * ENNReal.ofReal (∫ ξ, radialSymbol d ξ ∂angularFrequencyMeasure d) := by
  rw [← positiveMultiplierCompression_eq_domainMultiplierCompression hs (radialSymbol d)
    (radialSymbol_continuous d) (fun ξ => (radialSymbol_pos d ξ).le)
    (integrable_radialSymbol d) (radialSymbolTop d) (radialSymbolTop_coeFn d)]
  exact positiveMultiplierCompression_trace Ω _ _ _ _ b

lemma radialSecondTraceLoss_basis_independent {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι κ : Type*} [Countable ι] [Countable κ] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (ComplexDomainL2 Ω)) :
    radialSecondTraceLoss hs b = radialSecondTraceLoss hs c := by
  unfold radialSecondTraceLoss
  rw [hsProductTrace_basis_independent _ _ b c (radial_compression_energy_lt_top hs b)
    (radial_compression_energy_lt_top hs b)]

end HighDimPolya

end
end
