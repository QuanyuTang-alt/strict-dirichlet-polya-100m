/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Moments.Cubic
import Mathlib.Tactic

/-! # Uniform commutator estimates -/

/-! ## Three-quarter profile and cutoff moments -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma integrable_radialFractional_sq (d : ℕ) :
    Integrable (fun ξ : Ambient d => fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)^2)
      (angularFrequencyMeasure d) := by
  have hc : Continuous (fun ξ : Ambient d => fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)^2) :=
    ((continuous_fractionalProfile (3/4)).comp (continuous_const.sub (continuous_norm.pow 2))).pow 2
  refine ((integrable_gaussian_norm d (by norm_num : (0:ℝ) < 6)).const_mul
    (Real.exp (6*((d:ℝ)/2)))).mono' hc.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hh := fractionalProfile_threeQuarter_sq_le_exp ((d:ℝ)/2-‖ξ‖^2)
  have he : Real.exp (6*((d:ℝ)/2-‖ξ‖^2)) = Real.exp (6*((d:ℝ)/2))*Real.exp (-6*‖ξ‖^2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  exact hh.trans_eq he

lemma integrable_radialFractionalCutoff_sq (d : ℕ) :
    Integrable (fun ξ : Ambient d => (min 1 (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2)
      (angularFrequencyMeasure d) := by
  have hc : Continuous (fun ξ : Ambient d => (min 1 (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2) :=
    (continuous_const.min ((continuous_fractionalProfile (3/4)).comp (continuous_const.sub (continuous_norm.pow 2)))).pow 2
  refine (integrable_radialFractional_sq d).mono' hc.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (fractionalCutoff_nonneg _) (min_le_right _ _) 2

lemma integrable_radius_radialFractionalCutoff_sq (d : ℕ) :
    Integrable (fun ξ : Ambient d => ‖ξ‖^2*(min 1 (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2)
      (angularFrequencyMeasure d) := by
  have hc : Continuous (fun ξ : Ambient d => ‖ξ‖^2*(min 1 (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2) :=
    (continuous_norm.pow 2).mul ((continuous_const.min ((continuous_fractionalProfile (3/4)).comp
      (continuous_const.sub (continuous_norm.pow 2)))).pow 2)
  refine ((integrable_gaussian_norm d (by norm_num : (0:ℝ) < 5)).const_mul
    (Real.exp (6*((d:ℝ)/2)))).mono' hc.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hh := (pow_le_pow_left₀ (fractionalCutoff_nonneg ((d:ℝ)/2-‖ξ‖^2)) (min_le_right _ _) 2).trans
    (fractionalProfile_threeQuarter_sq_le_exp ((d:ℝ)/2-‖ξ‖^2))
  have he : Real.exp (6*((d:ℝ)/2-‖ξ‖^2)) = Real.exp (6*((d:ℝ)/2))*Real.exp (-6*‖ξ‖^2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hh
  have hr : ‖ξ‖^2 ≤ Real.exp (‖ξ‖^2) := by linarith only [Real.add_one_le_exp (‖ξ‖^2)]
  calc _ ≤ ‖ξ‖^2*(Real.exp (6*((d:ℝ)/2))*Real.exp (-6*‖ξ‖^2)) :=
         mul_le_mul_of_nonneg_left hh (sq_nonneg _)
       _ ≤ Real.exp (‖ξ‖^2)*(Real.exp (6*((d:ℝ)/2))*Real.exp (-6*‖ξ‖^2)) :=
         mul_le_mul_of_nonneg_right hr (by positivity)
       _ = _ := by
         rw [mul_comm (Real.exp (‖ξ‖^2)), mul_assoc, ← Real.exp_add]
         congr 2
         ring

lemma integral_radialFractionalCutoff_sq_le {d : ℕ} (hd : 4 ≤ d) :
    (∫ ξ : Ambient d, (min 1 (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*∫ s, fractionalSlopeEnvelope s := by
  have hdim : 0 < d := by omega
  have hdR : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2:ℝ) ≤ (d:ℝ)/2 := by linarith only [hdR]
  have he := angular_integral_radialDensity hdim (fun s => (min 1 (fractionalProfile (3/4) (-s)))^2)
  dsimp only at he
  simp only [neg_sub] at he
  rw [he]
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_radialDensity_fractionalCutoff hp)
    integrable_fractionalSlopeEnvelope (radialDensity_fractionalCutoff_le hp)) (radialWeylDensity_pos hdim).le

lemma integral_radius_radialFractionalCutoff_sq_le {d : ℕ} (hd : 4 ≤ d) :
    (∫ ξ : Ambient d, ‖ξ‖^2*(min 1 (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*((d:ℝ)/2)*∫ s, fractionalRadiusEnvelope s := by
  have hdim : 0 < d := by omega
  have hdR : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2:ℝ) ≤ (d:ℝ)/2 := by linarith only [hdR]
  have he := angular_integral_radialDensity hdim
    (fun s => (((d:ℝ)/2)+s)*(min 1 (fractionalProfile (3/4) (-s)))^2)
  dsimp only at he
  simp only [neg_sub, add_sub_cancel] at he
  rw [he]
  have hi := integral_mono (integrable_radialDensity_radius_fractionalCutoff hp)
    (integrable_fractionalRadiusEnvelope.const_mul ((d:ℝ)/2)) (radialDensity_radius_fractionalCutoff_le hp)
  rw [integral_const_mul] at hi
  have hh := mul_le_mul_of_nonneg_left hi (radialWeylDensity_pos hdim).le
  simpa only [radialWeylDensity, mul_assoc] using hh

end HighDimPolya

end
end

/-! ## Three-quarter profile translation integral -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace

lemma integrable_radialFractional_difference (d : ℕ) (v : Ambient d) :
    Integrable (fun ξ : Ambient d => (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ+v‖^2)-
      fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2))^2) (angularFrequencyMeasure d) := by
  let f : Ambient d → ℝ := fun ξ => fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)
  have hc : Continuous f := (continuous_fractionalProfile (3/4)).comp (continuous_const.sub (continuous_norm.pow 2))
  have hm : MemLp f 2 (angularFrequencyMeasure d) := by
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    simpa only [Real.norm_eq_abs, sq_abs] using integrable_radialFractional_sq d
  have ht := hm.comp_measurePreserving (measurePreserving_add_right (angularFrequencyMeasure d) v)
  have hh := (ht.sub hm).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  simpa only [f, Function.comp_apply, Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hh

lemma integrable_radialFractionalCutoff_direction (d : ℕ) (v : Ambient d) :
    Integrable (fun ξ : Ambient d => (⟪ξ,v⟫_ℝ)^2*(min 1
      (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2) (angularFrequencyMeasure d) := by
  have hi : Integrable (fun ξ : Ambient d => (min 1
      (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2*‖ξ‖^2) (angularFrequencyMeasure d) := by
    simpa only [mul_comm] using integrable_radius_radialFractionalCutoff_sq d
  have hc : Continuous (fun r : ℝ => (min 1 (fractionalProfile (3/4) ((d:ℝ)/2-r)))^2) :=
    (continuous_const.min ((continuous_fractionalProfile (3/4)).comp (continuous_const.sub continuous_id))).pow 2
  have hh := integrable_radial_direction _ hc.measurable hi v
  simpa only [mul_comm] using hh

lemma integral_radialFractionalCutoff_direction {d : ℕ} (hd : 0 < d) (v : Ambient d) :
    (∫ ξ : Ambient d, (⟪ξ,v⟫_ℝ)^2*(min 1 (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2
      ∂angularFrequencyMeasure d) = (‖v‖^2/(d:ℝ))*∫ ξ : Ambient d,
      ‖ξ‖^2*(min 1 (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2 ∂angularFrequencyMeasure d := by
  have hi : Integrable (fun ξ : Ambient d => (min 1
      (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2*‖ξ‖^2) (angularFrequencyMeasure d) := by
    simpa only [mul_comm] using integrable_radius_radialFractionalCutoff_sq d
  have hc : Continuous (fun r : ℝ => (min 1 (fractionalProfile (3/4) ((d:ℝ)/2-r)))^2) :=
    (continuous_const.min ((continuous_fractionalProfile (3/4)).comp (continuous_const.sub continuous_id))).pow 2
  have hh := radial_direction_second_moment _ hc.measurable hi v
  simp only [mul_comm ((min 1 (fractionalProfile (3/4) _))^2)] at hh
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  calc _ = (‖v‖^2*∫ ξ : Ambient d, ‖ξ‖^2*(min 1
          (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2 ∂angularFrequencyMeasure d)/(d:ℝ) :=
          (eq_div_iff hd0).mpr (by simpa only [mul_comm] using hh)
       _ = _ := by ring

lemma radialFractional_translation_integral_upper {d : ℕ} (hd : 0 < d) (v : Ambient d) :
    (∫ ξ : Ambient d, (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ+v‖^2)-
      fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2))^2 ∂angularFrequencyMeasure d) ≤
      (144*‖v‖^2/(d:ℝ))*(∫ ξ : Ambient d,
        ‖ξ‖^2*(min 1 (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2 ∂angularFrequencyMeasure d)+
      36*‖v‖^4*(∫ ξ : Ambient d, (min 1
        (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2 ∂angularFrequencyMeasure d) := by
  let q : Ambient d → ℝ := fun ξ => (8*(⟪ξ,v⟫_ℝ)^2+2*‖v‖^4)*
    (min 1 (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2
  have hq : Integrable q (angularFrequencyMeasure d) := by
    have hi := ((integrable_radialFractionalCutoff_direction d v).const_mul 8).add
      ((integrable_radialFractionalCutoff_sq d).const_mul (2*‖v‖^4))
    convert hi using 1
    funext ξ
    dsimp [q]
    ring
  have hqt := hq.comp_add_right v
  have hb := integral_mono (integrable_radialFractional_difference d v) ((hq.add hqt).const_mul 9)
    (fun ξ => by
      have hh := radialFractional_translation_difference_sq_le (by norm_num : (3/4:ℝ) ∈ Icc 0 1) ξ v
      norm_num at hh
      exact hh)
  change _ ≤ ∫ ξ, 9*(q ξ+q (ξ+v)) ∂angularFrequencyMeasure d at hb
  rw [integral_const_mul, integral_add hq hqt, integral_add_right_eq_self q v] at hb
  have he : (∫ ξ, q ξ ∂angularFrequencyMeasure d) =
      8*(∫ ξ : Ambient d, (⟪ξ,v⟫_ℝ)^2*(min 1
        (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2 ∂angularFrequencyMeasure d)+
      2*‖v‖^4*(∫ ξ : Ambient d, (min 1
        (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2 ∂angularFrequencyMeasure d) := by
    have hf : q = fun ξ => 8*((⟪ξ,v⟫_ℝ)^2*(min 1
        (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2)+(2*‖v‖^4)*(min 1
        (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)))^2 := by funext ξ; dsimp [q]; ring
    rw [hf, integral_add ((integrable_radialFractionalCutoff_direction d v).const_mul 8)
      ((integrable_radialFractionalCutoff_sq d).const_mul (2*‖v‖^4)), integral_const_mul, integral_const_mul]
  rw [he, integral_radialFractionalCutoff_direction hd v] at hb
  convert hb using 1; ring

end HighDimPolya

end
end

/-! ## Dimension-uniform small-shift estimate for the three-quarter power -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

def fractionalTranslationConstant : ℝ :=
  72*(∫ s, fractionalRadiusEnvelope s)+36*(∫ s, fractionalSlopeEnvelope s)

lemma fractionalTranslationConstant_nonneg : 0 ≤ fractionalTranslationConstant := by
  have hR : 0 ≤ ∫ s, fractionalRadiusEnvelope s := integral_nonneg fractionalRadiusEnvelope_nonneg
  have hS : 0 ≤ ∫ s, fractionalSlopeEnvelope s := integral_nonneg fractionalSlopeEnvelope_nonneg
  unfold fractionalTranslationConstant
  positivity

lemma radialFractional_translation_small {d : ℕ} (hd : 4 ≤ d) (v : Ambient d) (hv : ‖v‖^2 ≤ 1) :
    (∫ ξ : Ambient d, (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ+v‖^2)-
      fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2))^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*‖v‖^2*fractionalTranslationConstant := by
  have hdim : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hdim
  have hw := (radialWeylDensity_pos hdim).le
  have hR : 0 ≤ ∫ s, fractionalRadiusEnvelope s := integral_nonneg fractionalRadiusEnvelope_nonneg
  have hS : 0 ≤ ∫ s, fractionalSlopeEnvelope s := integral_nonneg fractionalSlopeEnvelope_nonneg
  have hb := radialFractional_translation_integral_upper hdim v
  have h1 := mul_le_mul_of_nonneg_left (integral_radius_radialFractionalCutoff_sq_le hd)
    (show 0 ≤ 144*‖v‖^2/(d:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (integral_radialFractionalCutoff_sq_le hd)
    (show 0 ≤ 36*‖v‖^4 by positivity)
  have he : (144*‖v‖^2/(d:ℝ))*(radialWeylDensity d*((d:ℝ)/2)*(∫ s, fractionalRadiusEnvelope s)) =
      72*radialWeylDensity d*‖v‖^2*(∫ s, fractionalRadiusEnvelope s) := by field_simp; ring
  rw [he] at h1
  have hr : ‖v‖^4 ≤ ‖v‖^2 := by nlinarith only [sq_nonneg ‖v‖, hv]
  have h3 := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ 36*radialWeylDensity d*(∫ s, fractionalSlopeEnvelope s) by positivity)
  unfold fractionalTranslationConstant
  nlinarith only [hb, h1, h2, h3]

end HighDimPolya

end
end

/-! ## Uniform free mass of the three-quarter profile -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

def fractionalMassEnvelope (s : ℝ) : ℝ :=
  if s ≤ 0 then 65*Real.exp (s/4) else Real.exp (-5*s)

lemma fractionalMassEnvelope_nonneg (s : ℝ) : 0 ≤ fractionalMassEnvelope s := by
  unfold fractionalMassEnvelope
  split <;> positivity

lemma fractionalProfile_sq_le_one_add (x : ℝ) :
    fractionalProfile (3/4) x^2 ≤ 1+profile x^2 := by
  have he : fractionalProfile (3/4) x^2=profile x^(3/2:ℝ) := by
    unfold fractionalProfile
    rw [← Real.rpow_mul_natCast (profile_pos x).le (3/4) 2]
    norm_num
  rw [he]
  by_cases hx : profile x ≤ 1
  · exact (Real.rpow_le_one (profile_pos x).le hx (by norm_num)).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) (by norm_num : (3/2:ℝ) ≤ 2)
    rw [Real.rpow_two] at hh
    exact hh.trans (le_add_of_nonneg_left (by norm_num))

lemma radialDensity_fractionalMass_le {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    radialDensity p s*fractionalProfile (3/4) (-s)^2 ≤ fractionalMassEnvelope s := by
  have hρ := (radialDensity_bounds hp s).2
  by_cases hs : s ≤ 0
  · rw [ite_eq_left hs] at hρ
    rw [fractionalMassEnvelope, ite_eq_left hs]
    have h1 := mul_le_mul_of_nonneg_left (fractionalProfile_sq_le_one_add (-s))
      (radialDensity_bounds hp s).1
    have h2 := radialDensity_profile_sq_le hp s
    rw [profileRadialEnvelope, ite_eq_left hs] at h2
    have he := Real.exp_le_exp.mpr (show s/2 ≤ s/4 by linarith only [hs])
    nlinarith only [h1, h2, hρ, he]
  · rw [ite_eq_right hs] at hρ
    rw [fractionalMassEnvelope, ite_eq_right hs]
    have hm := mul_le_mul hρ (fractionalProfile_threeQuarter_sq_le_exp (-s))
      (sq_nonneg _) (Real.exp_pos _).le
    apply hm.trans_eq
    rw [← Real.exp_add]
    congr 1
    ring

lemma integrable_fractionalMassEnvelope : Integrable fractionalMassEnvelope := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun s : ℝ => 65*Real.exp ((1/4)*s)) (Iic 0) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/4) 0).const_mul 65
    apply hi.congr_fun _ measurableSet_Iic
    intro s hs
    simp only [fractionalMassEnvelope, ite_eq_left (show s ≤ 0 from hs)]
    congr 2
    ring
  · have hi := integrableOn_exp_mul_Ioi (by norm_num : (-5:ℝ) < 0) 0
    apply hi.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [fractionalMassEnvelope, ite_eq_right (not_le.mpr (show 0 < s from hs))]

lemma integrable_radialDensity_fractionalMass {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun s => radialDensity p s*fractionalProfile (3/4) (-s)^2) := by
  have hc : Continuous (fun s : ℝ => fractionalProfile (3/4) (-s)^2) :=
    ((continuous_fractionalProfile (3/4)).comp continuous_neg).pow 2
  refine integrable_fractionalMassEnvelope.mono'
    ((measurable_radialDensity p).mul hc.measurable).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_of_nonneg (mul_nonneg (radialDensity_bounds hp s).1 (sq_nonneg _))]
  exact radialDensity_fractionalMass_le hp s

lemma integral_radialFractional_sq_le {d : ℕ} (hd : 4 ≤ d) :
    (∫ ξ : Ambient d, fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*∫ s, fractionalMassEnvelope s := by
  have hdim : 0 < d := by omega
  have hdR : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2:ℝ) ≤ (d:ℝ)/2 := by linarith only [hdR]
  have he := angular_integral_radialDensity hdim (fun s => fractionalProfile (3/4) (-s)^2)
  dsimp only at he
  simp only [neg_sub] at he
  rw [he]
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_radialDensity_fractionalMass hp)
    integrable_fractionalMassEnvelope (radialDensity_fractionalMass_le hp)) (radialWeylDensity_pos hdim).le

lemma radialFractional_translation_large (d : ℕ) (v : Ambient d) :
    (∫ ξ : Ambient d, (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ+v‖^2)-
      fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2))^2 ∂angularFrequencyMeasure d) ≤
      4*(∫ ξ : Ambient d, fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)^2 ∂angularFrequencyMeasure d) := by
  let f : Ambient d → ℝ := fun ξ => fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2)
  have h1 := (integrable_radialFractional_sq d).comp_add_right v
  have h2 := integrable_radialFractional_sq d
  have he : (∫ ξ, 2*f (ξ+v)^2+2*f ξ^2 ∂angularFrequencyMeasure d) =
      4*(∫ ξ, f ξ^2 ∂angularFrequencyMeasure d) := by
    rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul,
      integral_add_right_eq_self (fun ξ => f ξ^2) v]
    ring
  apply le_trans _ he.le
  apply integral_mono (integrable_radialFractional_difference d v) ((h1.const_mul 2).add (h2.const_mul 2))
  intro ξ
  change (f (ξ+v)-f ξ)^2 ≤ 2*f (ξ+v)^2+2*f ξ^2
  nlinarith only [sq_nonneg (f (ξ+v)+f ξ)]

end HighDimPolya

end
end

/-! ## Integrated small-translation upper bound for the radial symbol -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace

lemma integrable_radialSlope_direction (d : ℕ) (v : Ambient d) :
    Integrable (fun ξ : Ambient d => (⟪ξ,v⟫_ℝ)^2*profileSlope ((d:ℝ)/2-‖ξ‖^2)^2)
      (angularFrequencyMeasure d) := by
  have hi : Integrable (fun ξ : Ambient d => profileSlope ((d:ℝ)/2-‖ξ‖^2)^2*‖ξ‖^2)
      (angularFrequencyMeasure d) := by
    simpa only [mul_comm] using integrable_radius_radialSlope_sq d
  have hh := integrable_radial_direction (fun r => profileSlope ((d:ℝ)/2-r)^2)
    ((continuous_profileSlope.comp (continuous_const.sub continuous_id)).pow 2).measurable hi v
  simpa only [mul_comm] using hh

lemma integral_radialSlope_direction {d : ℕ} (hd : 0 < d) (v : Ambient d) :
    (∫ ξ : Ambient d, (⟪ξ,v⟫_ℝ)^2*profileSlope ((d:ℝ)/2-‖ξ‖^2)^2 ∂angularFrequencyMeasure d) =
      (‖v‖^2/(d:ℝ)) * ∫ ξ : Ambient d,
        ‖ξ‖^2*profileSlope ((d:ℝ)/2-‖ξ‖^2)^2 ∂angularFrequencyMeasure d := by
  have hi : Integrable (fun ξ : Ambient d => profileSlope ((d:ℝ)/2-‖ξ‖^2)^2*‖ξ‖^2)
      (angularFrequencyMeasure d) := by
    simpa only [mul_comm] using integrable_radius_radialSlope_sq d
  have hh := radial_direction_second_moment (fun r => profileSlope ((d:ℝ)/2-r)^2)
    ((continuous_profileSlope.comp (continuous_const.sub continuous_id)).pow 2).measurable hi v
  simp only [mul_comm (profileSlope _^2)] at hh
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  calc
    _ = (‖v‖^2 * ∫ ξ : Ambient d, ‖ξ‖^2*profileSlope ((d:ℝ)/2-‖ξ‖^2)^2
        ∂angularFrequencyMeasure d)/(d:ℝ) :=
      (eq_div_iff hd0).mpr (by simpa only [mul_comm] using hh)
    _ = _ := by ring

lemma radialSymbol_translation_integral_upper {d : ℕ} (hd : 0 < d) (v : Ambient d) :
    (∫ ξ, (radialSymbol d (ξ+v)-radialSymbol d ξ)^2 ∂angularFrequencyMeasure d) ≤
      (16*‖v‖^2/(d:ℝ))*(∫ ξ : Ambient d,
        ‖ξ‖^2*profileSlope ((d:ℝ)/2-‖ξ‖^2)^2 ∂angularFrequencyMeasure d) +
      4*‖v‖^4*(∫ ξ : Ambient d, profileSlope ((d:ℝ)/2-‖ξ‖^2)^2 ∂angularFrequencyMeasure d) := by
  let q : Ambient d → ℝ := fun ξ => (8*(⟪ξ,v⟫_ℝ)^2+2*‖v‖^4)*
    profileSlope ((d:ℝ)/2-‖ξ‖^2)^2
  have hq : Integrable q (angularFrequencyMeasure d) := by
    have hi := ((integrable_radialSlope_direction d v).const_mul 8).add
      ((integrable_radialSlope_sq d).const_mul (2*‖v‖^4))
    convert hi using 1
    funext ξ
    dsimp [q]
    ring
  have hqt : Integrable (fun ξ => q (ξ+v)) (angularFrequencyMeasure d) := hq.comp_add_right v
  have hb := integral_mono (integrable_radialSymbol_difference_sq d v) (hq.add hqt)
    (radialSymbol_translation_difference_sq_le_symmetric · v)
  change _ ≤ ∫ ξ, q ξ+q (ξ+v) ∂angularFrequencyMeasure d at hb
  rw [integral_add hq hqt, integral_add_right_eq_self q v] at hb
  have he : (∫ ξ, q ξ ∂angularFrequencyMeasure d) =
      8*(∫ ξ : Ambient d, (⟪ξ,v⟫_ℝ)^2*profileSlope ((d:ℝ)/2-‖ξ‖^2)^2 ∂angularFrequencyMeasure d) +
      2*‖v‖^4*(∫ ξ : Ambient d, profileSlope ((d:ℝ)/2-‖ξ‖^2)^2 ∂angularFrequencyMeasure d) := by
    have hf : q = fun ξ => 8*((⟪ξ,v⟫_ℝ)^2*profileSlope ((d:ℝ)/2-‖ξ‖^2)^2) +
      (2*‖v‖^4)*profileSlope ((d:ℝ)/2-‖ξ‖^2)^2 := by funext ξ; dsimp [q]; ring
    rw [hf, integral_add ((integrable_radialSlope_direction d v).const_mul 8)
      ((integrable_radialSlope_sq d).const_mul (2*‖v‖^4)), integral_const_mul, integral_const_mul]
  rw [he, integral_radialSlope_direction hd v] at hb
  convert hb using 1; ring

end HighDimPolya

end
end

/-! ## Domain- and dimension-uniform upper bound for the radial commutator -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

def radialTranslationConstant : ℝ :=
  8*(∫ s, slopeRadiusEnvelope s)+4*(∫ s, slopeRadialEnvelope s)+2*(∫ s, profileRadialEnvelope s)

lemma radialTranslationConstant_nonneg : 0 ≤ radialTranslationConstant := by
  have hR : 0 ≤ ∫ s, slopeRadiusEnvelope s := integral_nonneg slopeRadiusEnvelope_nonneg
  have hS : 0 ≤ ∫ s, slopeRadialEnvelope s := integral_nonneg slopeRadialEnvelope_nonneg
  have hF : 0 ≤ ∫ s, profileRadialEnvelope s := integral_nonneg profileRadialEnvelope_nonneg
  unfold radialTranslationConstant
  positivity

lemma radialSymbol_translation_small {d : ℕ} (hd : 4 ≤ d) (v : Ambient d) (hv : ‖v‖^2 ≤ 1) :
    (∫ ξ, (radialSymbol d (ξ+v)-radialSymbol d ξ)^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*‖v‖^2*radialTranslationConstant := by
  have hdim : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hdim
  have hw := (radialWeylDensity_pos hdim).le
  have hR : 0 ≤ ∫ s, slopeRadiusEnvelope s := integral_nonneg slopeRadiusEnvelope_nonneg
  have hS : 0 ≤ ∫ s, slopeRadialEnvelope s := integral_nonneg slopeRadialEnvelope_nonneg
  have hF : 0 ≤ ∫ s, profileRadialEnvelope s := integral_nonneg profileRadialEnvelope_nonneg
  have hb := radialSymbol_translation_integral_upper hdim v
  have h1 := mul_le_mul_of_nonneg_left (integral_radius_radialSlope_sq_le hd)
    (show 0 ≤ 16*‖v‖^2/(d:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (integral_radialSlope_sq_le hd)
    (show 0 ≤ 4*‖v‖^4 by positivity)
  have he : (16*‖v‖^2/(d:ℝ))*(radialWeylDensity d*((d:ℝ)/2)*(∫ s, slopeRadiusEnvelope s)) =
      8*radialWeylDensity d*‖v‖^2*(∫ s, slopeRadiusEnvelope s) := by field_simp; ring
  rw [he] at h1
  have hr : ‖v‖^4 ≤ ‖v‖^2 := by nlinarith only [sq_nonneg ‖v‖, hv]
  have h3 := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ 4*radialWeylDensity d*(∫ s, slopeRadialEnvelope s) by positivity)
  have h4 := mul_nonneg (show 0 ≤ 2*radialWeylDensity d*‖v‖^2 by positivity) hF
  unfold radialTranslationConstant
  nlinarith only [hb, h1, h2, h3, h4]

lemma radialSymbol_translation_large {d : ℕ} (hd : 4 ≤ d) (v : Ambient d) :
    (∫ ξ, (radialSymbol d (ξ+v)-radialSymbol d ξ)^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*radialTranslationConstant := by
  have hdim : 0 < d := by omega
  have hdR : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2:ℝ) ≤ (d:ℝ)/2 := by linarith only [hdR]
  rw [integral_radialSymbol_difference_sq]
  have hc : 0 ≤ ∫ ξ, radialSymbol d ξ*radialSymbol d (ξ+v) ∂angularFrequencyMeasure d :=
    integral_nonneg (fun ξ => mul_nonneg (radialSymbol_pos d ξ).le (radialSymbol_pos d (ξ+v)).le)
  have hb := integral_mono (integrable_radialProfileSquare hp) integrable_profileRadialEnvelope
    (radialDensity_profile_sq_le hp)
  have hm := mul_le_mul_of_nonneg_left hb (radialWeylDensity_pos hdim).le
  rw [integral_radialSymbol_sq hdim]
  have hR : 0 ≤ ∫ s, slopeRadiusEnvelope s := integral_nonneg slopeRadiusEnvelope_nonneg
  have hS : 0 ≤ ∫ s, slopeRadialEnvelope s := integral_nonneg slopeRadialEnvelope_nonneg
  have hw := (radialWeylDensity_pos hdim).le
  change radialWeylDensity d*radialProfileSquare ((d:ℝ)/2) ≤ _ at hm
  unfold radialTranslationConstant
  change 2*(radialWeylDensity d*radialProfileSquare ((d:ℝ)/2)-_) ≤ _
  nlinarith only [hc, hm, mul_nonneg hw hR, mul_nonneg hw hS]

lemma radialSymbol_translation_upper_uniform {d : ℕ} (hd : 4 ≤ d) (v : Ambient d) :
    (∫ ξ, (radialSymbol d (ξ+v)-radialSymbol d ξ)^2 ∂angularFrequencyMeasure d) ≤
      5*radialTranslationConstant*radialWeylDensity d*(1-Real.exp (-‖v‖^2/4)) := by
  have hw := (radialWeylDensity_pos (show 0 < d by omega)).le
  have hc := radialTranslationConstant_nonneg
  have hm : (∫ ξ, (radialSymbol d (ξ+v)-radialSymbol d ξ)^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*radialTranslationConstant*min 1 (‖v‖^2) := by
    by_cases hv : ‖v‖^2 ≤ 1
    · rw [min_eq_right hv]
      convert radialSymbol_translation_small hd v hv using 1; ring
    · rw [min_eq_left (le_of_not_ge hv), mul_one]
      exact radialSymbol_translation_large hd v
  have hh := mul_le_mul_of_nonneg_left (min_one_le_gaussianLoss (sq_nonneg ‖v‖)) (mul_nonneg hw hc)
  have he : radialWeylDensity d*radialTranslationConstant*(5*(1-Real.exp (-‖v‖^2/4))) =
      5*radialTranslationConstant*radialWeylDensity d*(1-Real.exp (-‖v‖^2/4)) := by ring
  exact hm.trans (hh.trans_eq he)

/-- The radial commutator has a CWα upper bound with a constant that
is independent of the measurable finite-positive-volume domain and dimension. -/
lemma radial_commutator_upper_uniform {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbolTop d)) c ≤
      ENNReal.ofReal (5*radialTranslationConstant*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hdim : 0 < d := by omega
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C : ℝ := 5*radialTranslationConstant*radialWeylDensity d
  let L : Ambient d → ℝ := fun v => 1-Real.exp (-‖v‖^2/4)
  have hL0 (v : Ambient d) : 0 ≤ L v := by
    have hh := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    dsimp [L]
    linarith only [hh]
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) radialTranslationConstant_nonneg)
    (radialWeylDensity_pos hdim).le
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    apply Filter.Eventually.of_forall
    intro v
    rw [Real.norm_of_nonneg (hL0 v)]
    dsimp [L]
    linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C*heatDeficit Ω ((d:ℝ)/2)) =
      ∫⁻ v, ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hdim hs hp hf]
    change ENNReal.ofReal (C*∫ v, L v ∂fourierIntensityMeasure Ω) = _
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Filter.Eventually.of_forall fun v => mul_nonneg hC (hL0 v))
  have hle := lintegral_mono (μ := fourierIntensityMeasure Ω) (fun v =>
    ENNReal.ofReal_le_ofReal (radialSymbol_translation_upper_uniform hd v))
  change _ ≤ ∫⁻ v, ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω at hle
  rw [← hInt] at hle
  have hm := mul_le_mul_right hle (volume Ω)
  rw [← radial_commutator_energy_integral hs hp hf c] at hm
  have hV : ENNReal.ofReal (realVolume Ω) = volume Ω := by
    rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf.ne]
  rw [← hV] at hm
  rw [← ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)] at hm
  have he : realVolume Ω*(C*heatDeficit Ω ((d:ℝ)/2)) =
      5*radialTranslationConstant*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
    dsimp [C]
    unfold weylTerm radialWeylDensity
    ring
  rwa [he] at hm

end HighDimPolya

end
end

/-! ## Square-symbol commutator with a domain/dimension-uniform bound -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

def radialSquareTranslationConstant : ℝ :=
  8*(∫ s, squareSlopeRadiusEnvelope s)+4*(∫ s, squareSlopeEnvelope s)+4*(∫ s, profileFourthEnvelope s)

lemma radialSquareTranslationConstant_nonneg : 0 ≤ radialSquareTranslationConstant := by
  have hR : 0 ≤ ∫ s, squareSlopeRadiusEnvelope s := integral_nonneg squareSlopeRadiusEnvelope_nonneg
  have hS : 0 ≤ ∫ s, squareSlopeEnvelope s := integral_nonneg squareSlopeEnvelope_nonneg
  have hF : 0 ≤ ∫ s, profileFourthEnvelope s := integral_nonneg profileFourthEnvelope_nonneg
  unfold radialSquareTranslationConstant
  positivity

lemma radialSquare_translation_small {d : ℕ} (hd : 4 ≤ d) (v : Ambient d) (hv : ‖v‖^2 ≤ 1) :
    (∫ ξ, (radialSymbol d (ξ+v)^2-radialSymbol d ξ^2)^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*‖v‖^2*radialSquareTranslationConstant := by
  have hdim : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hdim
  have hw := (radialWeylDensity_pos hdim).le
  have hR : 0 ≤ ∫ s, squareSlopeRadiusEnvelope s := integral_nonneg squareSlopeRadiusEnvelope_nonneg
  have hS : 0 ≤ ∫ s, squareSlopeEnvelope s := integral_nonneg squareSlopeEnvelope_nonneg
  have hF : 0 ≤ ∫ s, profileFourthEnvelope s := integral_nonneg profileFourthEnvelope_nonneg
  have hb := radialSquare_translation_integral_upper hdim v
  have h1 := mul_le_mul_of_nonneg_left (integral_radius_squareSlope_le hd)
    (show 0 ≤ 16*‖v‖^2/(d:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (integral_squareSlope_le hd)
    (show 0 ≤ 4*‖v‖^4 by positivity)
  have he : (16*‖v‖^2/(d:ℝ))*(radialWeylDensity d*((d:ℝ)/2)*(∫ s, squareSlopeRadiusEnvelope s)) =
      8*radialWeylDensity d*‖v‖^2*(∫ s, squareSlopeRadiusEnvelope s) := by field_simp; ring
  rw [he] at h1
  have hr : ‖v‖^4 ≤ ‖v‖^2 := by nlinarith only [sq_nonneg ‖v‖, hv]
  have h3 := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ 4*radialWeylDensity d*(∫ s, squareSlopeEnvelope s) by positivity)
  have h4 := mul_nonneg (show 0 ≤ 4*radialWeylDensity d*‖v‖^2 by positivity) hF
  unfold radialSquareTranslationConstant
  nlinarith only [hb, h1, h2, h3, h4]

lemma radialSquare_translation_upper_uniform {d : ℕ} (hd : 4 ≤ d) (v : Ambient d) :
    (∫ ξ, (radialSymbol d (ξ+v)^2-radialSymbol d ξ^2)^2 ∂angularFrequencyMeasure d) ≤
      5*radialSquareTranslationConstant*radialWeylDensity d*(1-Real.exp (-‖v‖^2/4)) := by
  have hw := (radialWeylDensity_pos (show 0 < d by omega)).le
  have hc := radialSquareTranslationConstant_nonneg
  have hm : (∫ ξ, (radialSymbol d (ξ+v)^2-radialSymbol d ξ^2)^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*radialSquareTranslationConstant*min 1 (‖v‖^2) := by
    by_cases hv : ‖v‖^2 ≤ 1
    · rw [min_eq_right hv]
      convert radialSquare_translation_small hd v hv using 1; ring
    · rw [min_eq_left (le_of_not_ge hv), mul_one]
      have hb := (radialSquare_translation_large d v).trans
        (mul_le_mul_of_nonneg_left (integral_radialSymbol_fourth_le hd) (by norm_num : (0:ℝ) ≤ 4))
      have hR : (0:ℝ) ≤ ∫ s, squareSlopeRadiusEnvelope s := integral_nonneg squareSlopeRadiusEnvelope_nonneg
      have hS : (0:ℝ) ≤ ∫ s, squareSlopeEnvelope s := integral_nonneg squareSlopeEnvelope_nonneg
      unfold radialSquareTranslationConstant
      nlinarith only [hb, mul_nonneg hw hR, mul_nonneg hw hS]
  have hh := mul_le_mul_of_nonneg_left (min_one_le_gaussianLoss (sq_nonneg ‖v‖)) (mul_nonneg hw hc)
  have he : radialWeylDensity d*radialSquareTranslationConstant*(5*(1-Real.exp (-‖v‖^2/4))) =
      5*radialSquareTranslationConstant*radialWeylDensity d*(1-Real.exp (-‖v‖^2/4)) := by ring
  exact hm.trans (hh.trans_eq he)

lemma radialSquare_complex_memLp_top (d : ℕ) :
    MemLp (fun ξ => (radialSymbol d ξ^2 : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  have hc : Continuous (fun ξ : Ambient d => (radialSymbol d ξ : ℂ)^2) :=
    (Complex.continuous_ofReal.comp (radialSymbol_continuous d)).pow 2
  apply memLp_top_of_bound hc.aestronglyMeasurable (profile ((d:ℝ)/2)^2)
  apply Filter.Eventually.of_forall
  intro ξ
  change ‖(radialSymbol d ξ^2 : ℂ)‖ ≤ profile ((d:ℝ)/2)^2
  rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (radialSymbol_pos d ξ).le (radialSymbol_le d ξ) 2

def radialSquareTop (d : ℕ) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (radialSquare_complex_memLp_top d).toLp (fun ξ => (radialSymbol d ξ^2 : ℂ))

lemma radialSquareTop_coeFn (d : ℕ) :
    (radialSquareTop d : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (radialSymbol d ξ^2 : ℂ) :=
  (radialSquare_complex_memLp_top d).coeFn_toLp

lemma radialSquareTop_translation (d : ℕ) (v : Ambient d) :
    (∫⁻ ξ, ENNReal.ofReal (‖radialSquareTop d (ξ+v)-radialSquareTop d ξ‖^2) ∂angularFrequencyMeasure d) =
      ENNReal.ofReal (∫ ξ, (radialSymbol d (ξ+v)^2-radialSymbol d ξ^2)^2 ∂angularFrequencyMeasure d) := by
  have ht := (measurePreserving_add_right (angularFrequencyMeasure d) v).quasiMeasurePreserving.ae
    (radialSquareTop_coeFn d)
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_radialSquare_difference d v)
    (Filter.Eventually.of_forall fun ξ => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [ht, radialSquareTop_coeFn d] with ξ hshift hbase
  rw [hshift, hbase, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma radialSquare_commutator_energy_integral {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] {κ : Type*} [Countable κ]
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSquareTop d)) c =
      volume Ω*(∫⁻ v, ENNReal.ofReal (∫ ξ, (radialSymbol d (ξ+v)^2-radialSymbol d ξ^2)^2
        ∂angularFrequencyMeasure d) ∂fourierIntensityMeasure Ω) := by
  rw [fourierMultiplierCommutator_energy_probability hs hp hf]
  congr 1
  apply lintegral_congr
  intro v
  exact radialSquareTop_translation d v

lemma radialSquare_commutator_upper_uniform {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSquareTop d)) c ≤
      ENNReal.ofReal (5*radialSquareTranslationConstant*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hdim : 0 < d := by omega
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C : ℝ := 5*radialSquareTranslationConstant*radialWeylDensity d
  let L : Ambient d → ℝ := fun v => 1-Real.exp (-‖v‖^2/4)
  have hL0 (v : Ambient d) : 0 ≤ L v := by
    have hh := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    dsimp [L]
    linarith only [hh]
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) radialSquareTranslationConstant_nonneg)
    (radialWeylDensity_pos hdim).le
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    apply Filter.Eventually.of_forall
    intro v
    rw [Real.norm_of_nonneg (hL0 v)]
    dsimp [L]
    linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C*heatDeficit Ω ((d:ℝ)/2)) =
      ∫⁻ v, ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hdim hs hp hf]
    change ENNReal.ofReal (C*∫ v, L v ∂fourierIntensityMeasure Ω) = _
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Filter.Eventually.of_forall fun v => mul_nonneg hC (hL0 v))
  have hle := lintegral_mono (μ := fourierIntensityMeasure Ω) (fun v =>
    ENNReal.ofReal_le_ofReal (radialSquare_translation_upper_uniform hd v))
  change _ ≤ ∫⁻ v, ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω at hle
  rw [← hInt] at hle
  have hm := mul_le_mul_right hle (volume Ω)
  rw [← radialSquare_commutator_energy_integral hs hp hf c] at hm
  have hV : ENNReal.ofReal (realVolume Ω) = volume Ω := by
    rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf.ne]
  rw [← hV, ← ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)] at hm
  have he : realVolume Ω*(C*heatDeficit Ω ((d:ℝ)/2)) =
      5*radialSquareTranslationConstant*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
    dsimp [C]
    unfold weylTerm radialWeylDensity
    ring
  rwa [he] at hm

end HighDimPolya

end
end

/-! ## Three-quarter multiplier and its uniform commutator estimate -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped ENNReal

def fractionalCommutatorConstant : ℝ := fractionalTranslationConstant+4*(∫ s, fractionalMassEnvelope s)

lemma fractionalCommutatorConstant_nonneg : 0 ≤ fractionalCommutatorConstant := by
  exact add_nonneg fractionalTranslationConstant_nonneg
    (mul_nonneg (by norm_num) (integral_nonneg fractionalMassEnvelope_nonneg))

lemma radialFractional_translation_uniform {d : ℕ} (hd : 4 ≤ d) (v : Ambient d) :
    (∫ ξ : Ambient d, (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ+v‖^2)-
      fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2))^2 ∂angularFrequencyMeasure d) ≤
      5*fractionalCommutatorConstant*radialWeylDensity d*(1-Real.exp (-‖v‖^2/4)) := by
  have hw := (radialWeylDensity_pos (show 0 < d by omega)).le
  have hF : 0 ≤ ∫ s, fractionalMassEnvelope s := integral_nonneg fractionalMassEnvelope_nonneg
  have hc := fractionalCommutatorConstant_nonneg
  have hm : (∫ ξ : Ambient d, (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ+v‖^2)-
      fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2))^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*fractionalCommutatorConstant*min 1 (‖v‖^2) := by
    by_cases hv : ‖v‖^2 ≤ 1
    · rw [min_eq_right hv]
      have hh := radialFractional_translation_small hd v hv
      have he := mul_nonneg (show 0 ≤ 4*radialWeylDensity d*‖v‖^2 by positivity) hF
      unfold fractionalCommutatorConstant
      nlinarith only [hh, he]
    · rw [min_eq_left (le_of_not_ge hv), mul_one]
      have hh := (radialFractional_translation_large d v).trans
        (mul_le_mul_of_nonneg_left (integral_radialFractional_sq_le hd) (by norm_num : (0:ℝ) ≤ 4))
      have he := mul_nonneg hw fractionalTranslationConstant_nonneg
      unfold fractionalCommutatorConstant
      nlinarith only [hh, he]
  have hh := mul_le_mul_of_nonneg_left (min_one_le_gaussianLoss (sq_nonneg ‖v‖)) (mul_nonneg hw hc)
  apply hm.trans
  convert hh using 1; ring

lemma radialFractional_memLp_top (d : ℕ) :
    MemLp (fun ξ : Ambient d => ((fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2):ℝ):ℂ)) ⊤
      (angularFrequencyMeasure d) := by
  have hc : Continuous (fun ξ : Ambient d => ((fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2):ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_fractionalProfile (3/4)).comp
      (continuous_const.sub (continuous_norm.pow 2)))
  apply memLp_top_of_bound hc.aestronglyMeasurable (fractionalProfile (3/4) ((d:ℝ)/2))
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Complex.norm_real]
  have hn : 0 ≤ fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2) :=
    (Real.rpow_pos_of_pos (profile_pos _) (3/4)).le
  rw [Real.norm_of_nonneg hn]
  apply fractionalProfile_monotone (by norm_num : (0:ℝ) ≤ 3/4)
  exact sub_le_self _ (sq_nonneg _)

def radialFractionalTop (d : ℕ) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (radialFractional_memLp_top d).toLp
    (fun ξ => ((fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2):ℝ):ℂ))

lemma radialFractionalTop_coeFn (d : ℕ) :
    (radialFractionalTop d : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ((fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2):ℝ):ℂ) :=
  (radialFractional_memLp_top d).coeFn_toLp

lemma radialFractionalTop_translation (d : ℕ) (v : Ambient d) :
    (∫⁻ ξ, ENNReal.ofReal (‖radialFractionalTop d (ξ+v)-radialFractionalTop d ξ‖^2)
      ∂angularFrequencyMeasure d) = ENNReal.ofReal (∫ ξ : Ambient d,
        (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ+v‖^2)-fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2))^2
          ∂angularFrequencyMeasure d) := by
  have ht := (measurePreserving_add_right (angularFrequencyMeasure d) v).quasiMeasurePreserving.ae
    (radialFractionalTop_coeFn d)
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_radialFractional_difference d v)
    (Filter.Eventually.of_forall fun ξ => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [ht, radialFractionalTop_coeFn d] with ξ hshift hbase
  rw [hshift, hbase, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma radialFractional_commutator_energy_integral {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] {κ : Type*} [Countable κ]
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialFractionalTop d)) c =
      volume Ω*(∫⁻ v, ENNReal.ofReal (∫ ξ : Ambient d,
        (fractionalProfile (3/4) ((d:ℝ)/2-‖ξ+v‖^2)-fractionalProfile (3/4) ((d:ℝ)/2-‖ξ‖^2))^2
          ∂angularFrequencyMeasure d) ∂fourierIntensityMeasure Ω) := by
  rw [fourierMultiplierCommutator_energy_probability hs hp hf]
  congr 1
  apply lintegral_congr
  intro v
  exact radialFractionalTop_translation d v

lemma radialFractional_commutator_upper_uniform {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialFractionalTop d)) c ≤
      ENNReal.ofReal (5*fractionalCommutatorConstant*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hdim : 0 < d := by omega
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C : ℝ := 5*fractionalCommutatorConstant*radialWeylDensity d
  let L : Ambient d → ℝ := fun v => 1-Real.exp (-‖v‖^2/4)
  have hL0 (v : Ambient d) : 0 ≤ L v := by
    have hh := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    dsimp [L]
    linarith only [hh]
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) fractionalCommutatorConstant_nonneg)
    (radialWeylDensity_pos hdim).le
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    apply Filter.Eventually.of_forall
    intro v
    rw [Real.norm_of_nonneg (hL0 v)]
    dsimp [L]
    linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C*heatDeficit Ω ((d:ℝ)/2)) =
      ∫⁻ v, ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hdim hs hp hf]
    change ENNReal.ofReal (C*∫ v, L v ∂fourierIntensityMeasure Ω) = _
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Filter.Eventually.of_forall fun v => mul_nonneg hC (hL0 v))
  have hle := lintegral_mono (μ := fourierIntensityMeasure Ω) (fun v =>
    ENNReal.ofReal_le_ofReal (radialFractional_translation_uniform hd v))
  change _ ≤ ∫⁻ v, ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω at hle
  rw [← hInt] at hle
  have hm := mul_le_mul_right hle (volume Ω)
  rw [← radialFractional_commutator_energy_integral hs hp hf c] at hm
  have hV : ENNReal.ofReal (realVolume Ω) = volume Ω := by
    rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf.ne]
  rw [← hV, ← ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)] at hm
  have he : realVolume Ω*(C*heatDeficit Ω ((d:ℝ)/2)) =
      5*fractionalCommutatorConstant*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
    dsimp [C]
    unfold weylTerm radialWeylDensity
    ring
  rwa [he] at hm

end HighDimPolya

end
end
