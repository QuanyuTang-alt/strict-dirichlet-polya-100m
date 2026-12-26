/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Resolvent.Trace
import Mathlib.Tactic

/-! # Holomorphic operator logarithms -/

/-! ## The noncentral complex gamma disk

The radius is a fixed positive multiple of the strip height at fixed
profile parameter. The rational perturbation is controlled with both
parts of min(1,|q|), retaining the F₀ at the same momentum.
No imaginary-part, inverse or trace estimate is a caller premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

lemma correctedProfile_parameter_difference (l : ℝ) (B : {b : ℝ // 0<b})
    (γ γ₀ q : ℂ) :
    correctedProfile l B γ q-correctedProfile l B γ₀ q=
      (γ-γ₀)/(1+(B.val:ℂ))*rationalCorrection l q := by
  unfold correctedProfile
  ring

lemma correctedProfile_parameter_difference_norm (l : ℝ) (B : {b : ℝ // 0<b})
    (γ γ₀ q : ℂ) :
    ‖correctedProfile l B γ q-correctedProfile l B γ₀ q‖=
      ‖γ-γ₀‖*‖rationalCorrection l q‖/(1+B.val) := by
  rw [correctedProfile_parameter_difference,norm_mul,norm_div]
  have hB : ‖1+(B.val:ℂ)‖=1+B.val := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by linarith [B.property] : 0<1+B.val)]
  rw [hB]
  ring

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def gammaDiskRadius (z : ℂ) : ℝ :=
  profileSlope D.t*z.im/(400*Real.exp 8*(4*Real.exp 8+1))

def gammaDiskSector (z : ℂ) : ℝ := D.sectorScale z/8

lemma gammaDiskRadius_pos {z : ℂ} (hu : 0<z.im) :
    0<D.gammaDiskRadius z := by
  unfold gammaDiskRadius
  exact div_pos (mul_pos (profileSlope_pos D.t) hu) (by positivity)

lemma gammaDiskSector_pos {z : ℂ} (hu : 0<z.im) :
    0<D.gammaDiskSector z := div_pos (D.sectorScale_pos hu) (by norm_num)

lemma gammaDiskSector_le_one {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im) :
    D.gammaDiskSector z ≤ 1 := by
  unfold gammaDiskSector
  linarith [D.sectorScale_le_one hz hu]

lemma gammaDiskRadius_le_half {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im) :
    D.gammaDiskRadius z ≤ 1/2 := by
  have hui : z.im ≤ 1 :=
    (le_abs_self _).trans (hz.2.le.trans (primaryStripHeight_le_one n))
  have hnum : profileSlope D.t*z.im ≤ 1 :=
    (mul_le_mul (profileSlope_lt_one D.t).le hui hu zero_le_one).trans_eq (one_mul _)
  have he : 1 ≤ Real.exp 8 := Real.one_le_exp_iff.mpr (by norm_num)
  unfold gammaDiskRadius
  apply (div_le_iff₀ (by positivity : 0<400*Real.exp 8*(4*Real.exp 8+1))).mpr
  nlinarith [sq_nonneg (Real.exp 8-1)]

lemma gamma_norm_le_one {l : ℝ} (hl : 0<l) (γ₀ : ℝ)
    (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) : ‖γ‖ ≤ 1 := by
  have hreal : |γ₀| ≤ 1/2 :=
    (le_mul_of_one_le_right (abs_nonneg γ₀)
      (le_add_of_nonneg_right (by positivity : 0 ≤ 4/l))).trans hγ₀
  have hh := norm_le_norm_sub_add γ (γ₀:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  linarith [D.gammaDiskRadius_le_half hz hu]

/-- Both halves of the rational bound are needed: this is the
source's min(1,q_r)/(1+B) estimate, with the full weight retained. -/
lemma rationalCorrection_weighted_bound {l : ℝ} (hl : 0<l) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im) {ξ : Ambient d} (hb : D.b ξ≠0) :
    D.weight z ξ*‖rationalCorrection l (D.profile z ξ)‖/(1+(D.B ξ).val) ≤
      (4*Real.exp 8+1)*D.realProfile z ξ := by
  have hs := D.profile_source_sector hb hz hu
  have hk := rationalCorrection_norm_le hl (D.profile_re_pos hb hz.1.le hz.2.le).le
  have hq : 0 ≤ D.realProfile z ξ := (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have hB : 1 ≤ 1+(D.B ξ).val := by linarith [(D.B ξ).property]
  have hfirst : ‖rationalCorrection l (D.profile z ξ)‖/(1+(D.B ξ).val) ≤
      4*Real.exp 8*D.realProfile z ξ :=
    (div_le_self (norm_nonneg _) hB).trans ((hk.trans (min_le_right _ _)).trans hs.1)
  have hsecond : D.realProfile z ξ*‖rationalCorrection l (D.profile z ξ)‖ ≤
      D.realProfile z ξ :=
    mul_le_of_le_one_right hq (hk.trans (min_le_left _ _))
  have he : D.weight z ξ*‖rationalCorrection l (D.profile z ξ)‖/(1+(D.B ξ).val)=
      ‖rationalCorrection l (D.profile z ξ)‖/(1+(D.B ξ).val)+
        D.realProfile z ξ*‖rationalCorrection l (D.profile z ξ)‖ := by
    unfold weight
    field_simp

  rw [he]
  nlinarith only [hfirst,hsecond]

lemma correctedProfile_disk_difference_weighted {l : ℝ} (hl : 0<l) (γ₀ : ℝ)
    {γ z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) {ξ : Ambient d} (hb : D.b ξ≠0) :
    ‖correctedProfile l (D.B ξ) γ (D.profile z ξ)-
        correctedProfile l (D.B ξ) (γ₀:ℂ) (D.profile z ξ)‖*D.weight z ξ ≤
      profileSlope D.t*z.im*D.realProfile z ξ/(400*Real.exp 8) := by
  rw [correctedProfile_parameter_difference_norm]
  have hk := D.rationalCorrection_weighted_bound hl hz hu hb
  have hq : 0 ≤ D.realProfile z ξ := (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have ht := mul_le_mul hγ hk
    (div_nonneg (mul_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))
      (norm_nonneg _)) (by linarith [(D.B ξ).property]))
    (by unfold gammaDiskRadius
        exact div_nonneg (mul_nonneg (profileSlope_pos D.t).le hu) (by positivity))
  convert ht using 1
  · ring
  · unfold gammaDiskRadius
    field_simp

lemma correctedProfile_disk_imaginary_lower {l : ℝ} (hl : 0<l) (γ₀ : ℝ)
    (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) {ξ : Ambient d} (hb : D.b ξ≠0) :
    profileSlope D.t*z.im*D.realProfile z ξ/(200*Real.exp 8) ≤
      -(correctedProfile l (D.B ξ) γ (D.profile z ξ)).im*D.weight z ξ := by
  have hs := D.profile_source_sector hb hz hu.le
  have hsmall : |γ₀| * (1+4/l)/(1+(D.B ξ).val) ≤ 1/2 :=
    (div_le_self (by positivity) (by linarith [(D.B ξ).property])).trans hγ₀
  have hi := correctedProfile_imaginary_sign hl (D.B ξ) γ₀
    (D.profile_re_pos hb hz.1.le hz.2.le).le (D.profile_im_neg hb hz hu).le hsmall
  have hw : 0 ≤ D.weight z ξ := le_trans (by norm_num) (D.weight_one_le z ξ)
  have hwi := mul_le_mul_of_nonneg_right hi hw
  have hbase : profileSlope D.t*z.im*D.realProfile z ξ/(100*Real.exp 8) ≤
      -(correctedProfile l (D.B ξ) (γ₀:ℂ) (D.profile z ξ)).im*D.weight z ξ := by
    apply (div_le_iff₀ (by positivity : 0<100*Real.exp 8)).mpr
    have ht := mul_le_mul_of_nonneg_left hwi (Real.exp_pos 8).le
    nlinarith only [hs.2.2,ht]
  have hd := D.correctedProfile_disk_difference_weighted hl γ₀ hz hu.le hγ hb
  have him := mul_le_mul_of_nonneg_right
    (Complex.im_le_norm (correctedProfile l (D.B ξ) γ (D.profile z ξ)-
      correctedProfile l (D.B ξ) (γ₀:ℂ) (D.profile z ξ))) hw
  rw [Complex.sub_im] at him
  have hq : 0 ≤ D.realProfile z ξ := (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have hp : 0 ≤ profileSlope D.t*z.im*D.realProfile z ξ :=
    mul_nonneg (mul_nonneg (profileSlope_pos D.t).le hu.le) hq
  have he : 0<Real.exp 8 := Real.exp_pos 8
  have ht : profileSlope D.t*z.im*D.realProfile z ξ/(100*Real.exp 8)-
      profileSlope D.t*z.im*D.realProfile z ξ/(400*Real.exp 8) ≥
      profileSlope D.t*z.im*D.realProfile z ξ/(200*Real.exp 8) := by
    field_simp
    nlinarith
  linarith only [hbase,hd,him,ht]

lemma correctedRaw_disk_norm_le_weight {l : ℝ} (hl : 0<l) (γ₀ : ℝ)
    (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) (ξ : Ambient d) :
    ‖D.correctedRaw l γ z ξ‖ ≤ (8*Real.exp 8)*D.weight z ξ := by
  by_cases hb : D.b ξ=0
  · simp only [correctedRaw,hb,Complex.ofReal_zero,zero_pow (by norm_num : 2≠0),
      zero_mul,norm_zero]
    exact mul_nonneg (by positivity) (le_trans (by norm_num) (D.weight_one_le z ξ))
  · have hs := D.profile_source_sector hb hz hu
    have hn := correctedProfile_norm_le hl (D.B ξ) γ
      (D.profile_re_pos hb hz.1.le hz.2.le).le
    have hcomplex := D.gamma_norm_le_one hl γ₀ hγ₀ hz hu hγ
    have ht : ‖correctedProfile l (D.B ξ) γ (D.profile z ξ)‖ ≤
        8*Real.exp 8*D.realProfile z ξ := by
      exact hn.trans ((mul_le_mul
        (by linarith : 1+‖γ‖ ≤ 2) hs.1 (norm_nonneg _) (by norm_num : (0:ℝ)≤2)).trans_eq
          (by ring))
    have hb2 : ‖(D.b ξ:ℂ)^2‖ ≤ 1 := by
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (D.hb_bound ξ)
    have hqW : D.realProfile z ξ ≤ D.weight z ξ := by
      unfold weight
      have hq : 0 ≤ D.realProfile z ξ := (liftedTrialSymbol_pos _ _ _ _ _ _).le
      nlinarith [(D.B ξ).property,mul_nonneg (D.B ξ).property.le hq]
    rw [correctedRaw,norm_mul]
    exact ((mul_le_mul_of_nonneg_right hb2 (norm_nonneg _)).trans_eq (one_mul _)).trans
      (ht.trans (mul_le_mul_of_nonneg_left hqW (by positivity : 0 ≤ 8*Real.exp 8)))

/-- Sector persistence on the entire closed complex disk,
including b=0 and its boundary. -/
theorem correctedRaw_disk_weighted_sector {l : ℝ} (hl : 0<l) (γ₀ : ℝ)
    (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) (ξ : Ambient d) :
    D.gammaDiskSector z*‖D.correctedRaw l γ z ξ‖ ≤
      -(D.correctedRaw l γ z ξ).im*D.weight z ξ := by
  by_cases hb : D.b ξ=0
  · simp [correctedRaw,hb]
  · have hs := D.profile_source_sector hb hz hu.le
    have hn := correctedProfile_norm_le hl (D.B ξ) γ
      (D.profile_re_pos hb hz.1.le hz.2.le).le
    have hγ1 := D.gamma_norm_le_one hl γ₀ hγ₀ hz hu.le hγ
    have ht : ‖correctedProfile l (D.B ξ) γ (D.profile z ξ)‖ ≤
        8*Real.exp 8*D.realProfile z ξ :=
      hn.trans ((mul_le_mul (by linarith : 1+‖γ‖ ≤ 2) hs.1
        (norm_nonneg _) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
    have hi := D.correctedProfile_disk_imaginary_lower hl γ₀ hγ₀ hz hu hγ hb
    have hh : D.gammaDiskSector z*
        ‖correctedProfile l (D.B ξ) γ (D.profile z ξ)‖ ≤
        -(correctedProfile l (D.B ξ) γ (D.profile z ξ)).im*D.weight z ξ := by
      have hm := mul_le_mul_of_nonneg_left ht
        (mul_nonneg (profileSlope_pos D.t).le hu.le)
      have hq : 0 ≤ profileSlope D.t*z.im*D.realProfile z ξ := by
        exact mul_nonneg (mul_nonneg (profileSlope_pos D.t).le hu.le)
          (liftedTrialSymbol_pos _ _ _ _ _ _).le
      unfold gammaDiskSector sectorScale
      rw [div_div,div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0<600*(Real.exp 8)^2*8)).mpr
      have hi' := (div_le_iff₀ (by positivity : 0<200*Real.exp 8)).mp hi
      have hi'' := mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ 24*Real.exp 8)
      nlinarith only [hm,hi'',hq,mul_nonneg (Real.exp_pos 8).le hq]
    unfold correctedRaw
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      ← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,add_zero]
    have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg (D.b ξ))
    nlinarith only [hm]

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Inverses on the complex gamma disk

The full multiplier inverse and the compact compression inverse
are different operators. Both are proved from the disk sector.
The finite global F₀ bound constructs the former only; the weighted
reciprocal and sandwich estimates retain the pointwise weight.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def gammaDiskGap (a : ℝ) (z : ℂ) : ℝ :=
  min (a/2) (D.gammaDiskSector z*a/2)/D.weightBound z

lemma gammaDiskGap_pos {a : ℝ} (ha : 0<a) {z : ℂ} (hu : 0<z.im) :
    0<D.gammaDiskGap a z := by
  unfold gammaDiskGap
  exact div_pos (lt_min (by positivity) (by
    exact div_pos (mul_pos (D.gammaDiskSector_pos hu) ha) (by norm_num)))
      (D.weightBound_pos z)

theorem correctedRaw_disk_reciprocal_weighted {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) (ξ : Ambient d) :
    (a:ℂ)-D.correctedRaw l γ z ξ≠0 ∧
      ‖((a:ℂ)-D.correctedRaw l γ z ξ)⁻¹‖ ≤
        D.weight z ξ/(min (a/2) (D.gammaDiskSector z*a/2)) :=
  complex_weighted_reciprocal (D.gammaDiskSector_pos hu) (D.weight_one_le z ξ) ha
    (D.correctedRaw_disk_weighted_sector hl γ₀ hγ₀ hz hu hγ ξ)

theorem correctedRaw_disk_separated {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) (ξ : Ambient d) :
    D.gammaDiskGap a z ≤ ‖(a:ℂ)-D.correctedRaw l γ z ξ‖ := by
  have hh := complex_weighted_separation (D.gammaDiskSector_pos hu)
    (D.weight_one_le z ξ) ha (D.correctedRaw_disk_weighted_sector hl γ₀ hγ₀ hz hu hγ ξ)
  unfold gammaDiskGap
  apply (div_le_iff₀ (D.weightBound_pos z)).mpr
  exact hh.trans (by simpa only [mul_comm] using
    mul_le_mul_of_nonneg_right (D.weight_le_bound z ξ) (norm_nonneg _))

lemma correctedLp_disk_separated {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d,D.gammaDiskGap a z ≤
      ‖(a:ℂ)-D.correctedLp hl γ D.base_memLp_top z ξ‖ := by
  filter_upwards [MemLp.coeFn_toLp
    (D.correctedExtension_memLp hl γ D.base_memLp_top z)] with ξ hξ
  change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hξ
  rw [hξ,congrFun (D.correctedExtension_eq hz l γ) ξ]
  exact D.correctedRaw_disk_separated hl ha γ₀ hγ₀ hz hu hγ ξ

theorem correctedMultiplier_disk_resolvent {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) :
    (a:ℂ) ∈ resolventSet ℂ (D.correctedMultiplier hl γ z) :=
  boundedMultiplier_mem_resolventSet _ _ (a:ℂ) (D.gammaDiskGap_pos ha hu)
    (D.correctedLp_disk_separated hl ha γ₀ hγ₀ hz hu hγ)

theorem correctedMultiplier_disk_resolvent_eq {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) :
    resolvent (D.correctedMultiplier hl γ z) (a:ℂ)=
      boundedMultiplier _ (reciprocalMultiplierSymbol _
        (D.correctedLp hl γ D.base_memLp_top z) (a:ℂ) (D.gammaDiskGap_pos ha hu)
        (D.correctedLp_disk_separated hl ha γ₀ hγ₀ hz hu hγ)) :=
  boundedMultiplier_resolvent_eq _ _ (a:ℂ) (D.gammaDiskGap_pos ha hu)
    (D.correctedLp_disk_separated hl ha γ₀ hγ₀ hz hu hγ)

lemma correctedRaw_disk_strict_sign {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) (ξ : Ambient d) :
    D.correctedRaw l γ z ξ=0 ∨ (D.correctedRaw l γ z ξ).im<0 := by
  by_cases hq : D.correctedRaw l γ z ξ=0
  · exact Or.inl hq
  · right
    have hh := D.correctedRaw_disk_weighted_sector hl γ₀ hγ₀ hz hu hγ ξ
    have hp := mul_pos (D.gammaDiskSector_pos hu) (norm_pos_iff.mpr hq)
    have hw : 0<D.weight z ξ := lt_of_lt_of_le (by norm_num) (D.weight_one_le z ξ)
    nlinarith

lemma rootMultiplier_disk_energy {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z)
    (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    D.gammaDiskSector z*‖D.rootMultiplier hl γ hz v‖^2 ≤
      -(⟪v,D.correctedMultiplier hl γ z v⟫_ℂ).im := by
  apply boundedMultiplier_weighted_imaginary_energy
  filter_upwards [MemLp.coeFn_toLp (D.rootRaw_memLp hl γ hz),
    MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ D.base_memLp_top z)]
    with ξ hroot hQ
  change D.rootLp hl γ hz ξ=D.rootRaw l γ z ξ at hroot
  change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hQ
  rw [hroot,hQ,congrFun (D.correctedExtension_eq hz l γ) ξ,D.rootRaw_norm_sq,
    ← mul_div_assoc]
  exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    (D.weight_one_le z ξ))).mpr
    (D.correctedRaw_disk_weighted_sector hl γ₀ hγ₀ hz hu hγ ξ)

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

include b in
theorem correctedCompression_disk_resolvent {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z)
    {a : ℂ} (ha : a≠0) (haim : 0 ≤ a.im) :
    a ∈ resolventSet ℂ (D.correctedCompression hs hl γ z) := by
  apply domainMultiplierCompression_mem_resolventSet_of_strict_sign hs _ _ b _ ha haim
  · exact (memLp_congr_ae (D.correctedLp_representatives hl γ z)).mp
      (Lp.memLp (D.correctedLp hl γ D.base_memLp_two z))
  · filter_upwards [MemLp.coeFn_toLp
      (D.correctedExtension_memLp hl γ D.base_memLp_top z)] with ξ hξ
    change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hξ
    rw [hξ,congrFun (D.correctedExtension_eq hz l γ) ξ]
    exact D.correctedRaw_disk_strict_sign hl γ₀ hγ₀ hz hu hγ ξ

include b in
theorem correctedCompression_disk_sandwich_norm_le {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2)
    {γ z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) :
    ‖((D.rootMultiplier hl γ hz).comp (domainFourierIsometry hs).toContinuousLinearMap).comp
      ((resolvent (D.correctedCompression hs hl γ z) (a:ℂ)).comp
        (adjoint ((D.rootMultiplier hl γ hz).comp
          (domainFourierIsometry hs).toContinuousLinearMap)))‖ ≤ (D.gammaDiskSector z)⁻¹ := by
  apply isometricCompression_weighted_resolvent_norm_le
    (domainFourierIsometry hs) (D.correctedMultiplier hl γ z)
    (D.rootMultiplier hl γ hz) (D.gammaDiskSector_pos hu)
    (D.rootMultiplier_disk_energy hl γ₀ hγ₀ hz hu hγ)
  exact D.correctedCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hγ
    (Complex.ofReal_ne_zero.mpr ha.ne') (by simp)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Range form throughout the gamma disk

This uses the disk sector and both inverses.
The original rootRaw and remainderRaw, including their zero parts,
are reused. Both ordered factorizations and adjoint bounds are
proved rather than assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

lemma remainderRaw_disk_norm_le_weight {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) (ξ : Ambient d) :
    ‖D.remainderRaw l γ z ξ‖ ≤ Real.sqrt (8*Real.exp 8)*D.weight z ξ := by
  have hF : 0 ≤ D.weight z ξ := le_trans (by norm_num) (D.weight_one_le z ξ)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hF)).mp
  rw [D.remainderRaw_norm_sq,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 8*Real.exp 8)]
  exact (mul_le_mul_of_nonneg_right
    (D.correctedRaw_disk_norm_le_weight hl γ₀ hγ₀ hz hu hγ ξ) hF).trans_eq (by ring)

lemma remainderRaw_disk_memLp {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) :
    MemLp (D.remainderRaw l γ z) ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound (D.measurable_remainderRaw l γ z).aestronglyMeasurable
    (Real.sqrt (8*Real.exp 8)*D.weightBound z)
  apply Eventually.of_forall
  intro ξ
  exact (D.remainderRaw_disk_norm_le_weight hl γ₀ hγ₀ hz hu hγ ξ).trans
    (mul_le_mul_of_nonneg_left (D.weight_le_bound z ξ) (Real.sqrt_nonneg _))

def remainderLpDisk {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (D.remainderRaw_disk_memLp hl γ₀ hγ₀ hz hu hγ).toLp _

def remainderMultiplierDisk {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  boundedMultiplier _ (D.remainderLpDisk hl γ₀ hγ₀ hz hu hγ)

lemma correctedMultiplier_disk_root_factor {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) :
    D.correctedMultiplier hl γ z=
      (D.rootMultiplier hl γ hz).comp (D.remainderMultiplierDisk hl γ₀ hγ₀ hz hu hγ) ∧
    D.correctedMultiplier hl γ z=
      (D.remainderMultiplierDisk hl γ₀ hγ₀ hz hu hγ).comp (D.rootMultiplier hl γ hz) := by
  have he : ∀ᵐ ξ ∂angularFrequencyMeasure d,D.correctedLp hl γ D.base_memLp_top z ξ=
      D.rootLp hl γ hz ξ*D.remainderLpDisk hl γ₀ hγ₀ hz hu hγ ξ := by
    filter_upwards [MemLp.coeFn_toLp
      (D.correctedExtension_memLp hl γ D.base_memLp_top z),
      MemLp.coeFn_toLp (D.rootRaw_memLp hl γ hz),
      MemLp.coeFn_toLp (D.remainderRaw_disk_memLp hl γ₀ hγ₀ hz hu hγ)] with ξ hQ hS hT
    change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hQ
    change D.rootLp hl γ hz ξ=D.rootRaw l γ z ξ at hS
    change D.remainderLpDisk hl γ₀ hγ₀ hz hu hγ ξ=D.remainderRaw l γ z ξ at hT
    rw [hQ,hS,hT,congrFun (D.correctedExtension_eq hz l γ) ξ]
    exact (D.rootRaw_remainderRaw l γ z ξ).symm
  exact ⟨boundedMultiplier_comp_of_ae _ _ _ _ he,
    boundedMultiplier_comp_of_ae _ _ _ _ (he.mono fun ξ h => h.trans (mul_comm _ _))⟩

lemma remainderMultiplierDisk_norm_le_weight {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z)
    (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ‖D.remainderMultiplierDisk hl γ₀ hγ₀ hz hu hγ v‖ ≤
      Real.sqrt (8*Real.exp 8)*‖D.weightMultiplier z v‖ ∧
    ‖adjoint (D.remainderMultiplierDisk hl γ₀ hγ₀ hz hu hγ) v‖ ≤
      Real.sqrt (8*Real.exp 8)*‖D.weightMultiplier z v‖ := by
  have he : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      ‖D.remainderLpDisk hl γ₀ hγ₀ hz hu hγ ξ‖ ≤ Real.sqrt (8*Real.exp 8)*‖D.weightLp z ξ‖ := by
    filter_upwards [MemLp.coeFn_toLp (D.remainderRaw_disk_memLp hl γ₀ hγ₀ hz hu hγ),
      MemLp.coeFn_toLp (D.weight_memLp z)] with ξ ht hw
    change D.remainderLpDisk hl γ₀ hγ₀ hz hu hγ ξ=D.remainderRaw l γ z ξ at ht
    change D.weightLp z ξ=D.weightRaw z ξ at hw
    rw [ht,hw,weightRaw,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
    exact D.remainderRaw_disk_norm_le_weight hl γ₀ hγ₀ hz hu hγ ξ
  constructor
  · exact boundedMultiplier_norm_le_weighted _ _ _ he v
  · rw [remainderMultiplierDisk,boundedMultiplier_adjoint]
    apply boundedMultiplier_norm_le_weighted
    filter_upwards [he,Lp.coeFn_star (D.remainderLpDisk hl γ₀ hγ₀ hz hu hγ)] with ξ h hstar
    rw [hstar,Pi.star_apply,norm_star]
    exact h

lemma correctedMultiplier_disk_adjoint_norm_le_weight {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z)
    (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ‖adjoint (D.correctedMultiplier hl γ z) v‖ ≤ (8*Real.exp 8)*‖D.weightMultiplier z v‖ := by
  rw [correctedMultiplier,boundedMultiplier_adjoint]
  apply boundedMultiplier_norm_le_weighted
  filter_upwards [Lp.coeFn_star (D.correctedLp hl γ D.base_memLp_top z),
    MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ D.base_memLp_top z),
    MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hstar hQ hw
  change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hQ
  change D.weightLp z ξ=D.weightRaw z ξ at hw
  rw [hstar,Pi.star_apply,norm_star,hQ,congrFun (D.correctedExtension_eq hz l γ) ξ,
    hw,weightRaw,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
  exact D.correctedRaw_disk_norm_le_weight hl γ₀ hγ₀ hz hu hγ ξ

def diskRangeFormConstant (a : ℝ) (z : ℂ) : ℝ :=
  a⁻¹+(8*Real.exp 8)*(a⁻¹)^2+(8*Real.exp 8)*(a⁻¹)^2*(D.gammaDiskSector z)⁻¹

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

include b in
/-- The source range form with the closed-disk parameters.
F₀ stays outside U on both sides; no projection commutation is used. -/
theorem correctedCompression_disk_range_form {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) (v h : ComplexDomainL2 Ω) :
    ‖⟪v,resolvent (D.correctedCompression hs hl γ z) (a:ℂ) h⟫_ℂ‖ ≤
      D.diskRangeFormConstant a z*
        ‖D.weightMultiplier z (domainFourierIsometry hs v)‖*
        ‖D.weightMultiplier z (domainFourierIsometry hs h)‖ := by
  have he := D.correctedMultiplier_disk_root_factor hl γ₀ hγ₀ hz hu.le hγ
  have ht := isometricCompression_weighted_range_form
    (domainFourierIsometry hs) (D.correctedMultiplier hl γ z)
    (D.rootMultiplier hl γ hz) (D.remainderMultiplierDisk hl γ₀ hγ₀ hz hu.le hγ)
    (D.weightMultiplier z) he.1 he.2 (D.rootMultiplier_adjoint hl γ hz)
    ha (D.gammaDiskSector_pos hu) (Real.sqrt_nonneg (8*Real.exp 8)) (by positivity)
    (D.correctedCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hγ
      (Complex.ofReal_ne_zero.mpr ha.ne') (by simp))
    (D.weightMultiplier_norm_ge z)
    (fun v => (D.remainderMultiplierDisk_norm_le_weight hl γ₀ hγ₀ hz hu.le hγ v).1)
    (fun v => (D.remainderMultiplierDisk_norm_le_weight hl γ₀ hγ₀ hz hu.le hγ v).2)
    (D.correctedMultiplier_disk_adjoint_norm_le_weight hl γ₀ hγ₀ hz hu.le hγ)
    (D.correctedCompression_disk_sandwich_norm_le hs b hl ha γ₀ hγ₀ hz hu hγ) v h
  simpa only [Real.sq_sqrt (by positivity : 0 ≤ 8*Real.exp 8),diskRangeFormConstant,
    correctedCompression,domainMultiplierCompression,isometricCompression,correctedMultiplier] using ht

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Relative resolvent trace on the complex gamma disk

The existing relative trace and twelve-weight kernel are reused.
Every inverse, weighted range estimate and finite Hilbert--Schmidt
energy is proved for the symbol, not supplied as a premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include b c in
theorem correctedRelativeTrace_disk_weighted_commutator_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2)
    {γ z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) :
    let P := domainFourierProjection hs
    let M := D.correctedMultiplier hl γ z
    let W := D.weightMultiplier z
    let R := resolvent M (a:ℂ)
    ‖D.correctedRelativeTrace hs b hl γ (a:ℂ) z‖ ≤ D.diskRangeFormConstant a z*
      Real.sqrt (hilbertSchmidtEnergy (W.comp (P*M-M*P)) c).toReal*
      Real.sqrt (hilbertSchmidtEnergy (W.comp (P*adjoint R-adjoint R*P)) c).toReal := by
  dsimp only
  let U := domainFourierIsometry hs
  let P := domainFourierProjection hs
  let M := D.correctedMultiplier hl γ z
  let W := D.weightMultiplier z
  let R := resolvent M (a:ℂ)
  let C := resolvent (D.correctedCompression hs hl γ z) (a:ℂ)
  let X := adjoint (compressionOffDiagonal U (adjoint M))
  let Y := adjoint (compressionOffDiagonal U R)
  let Z := W.comp U.toContinuousLinearMap
  have hM := D.correctedMultiplier_disk_resolvent hl ha γ₀ hγ₀ hz hu hγ
  have hC := D.correctedCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hγ
    (Complex.ofReal_ne_zero.mpr ha.ne') (by simp)
  have hQ : MemLp (D.correctedLp hl γ D.base_memLp_top z : Ambient d → ℂ)
      2 (angularFrequencyMeasure d) :=
    (memLp_congr_ae (D.correctedLp_representatives hl γ z)).mp
      (Lp.memLp (D.correctedLp hl γ D.base_memLp_two z))
  have hD : hilbertSchmidtEnergy (P*M-M*P) c<⊤ :=
    fourierMultiplierCommutator_complex_energy_lt_top hs _ hQ b c
  have hXR := compressionOffDiagonal_resolvent_energy_le U M hM b c
  have hY : hilbertSchmidtEnergy Y c<⊤ := by
    dsimp only [Y]
    rw [hilbertSchmidtEnergy_adjoint _ b c]
    exact hXR.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)
  have hWY : hilbertSchmidtEnergy (Z.comp Y) c<⊤ :=
    (hilbertSchmidtEnergy_comp_left Z Y c).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hY)
  have hWXle : hilbertSchmidtEnergy (Z.comp X) c ≤
      hilbertSchmidtEnergy (W.comp (P*M-M*P)) c :=
    weighted_compressionOffDiagonal_adjoint_energy_le U M W c
  have hWDX : hilbertSchmidtEnergy (W.comp (P*M-M*P)) c<⊤ :=
    (hilbertSchmidtEnergy_comp_left W _ c).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)
  have hWYle : hilbertSchmidtEnergy (Z.comp Y) c ≤
      hilbertSchmidtEnergy (W.comp (P*adjoint R-adjoint R*P)) c := by
    simpa only [Y,Z,P,U,domainFourierProjection,adjoint_adjoint] using
      weighted_compressionOffDiagonal_adjoint_energy_le U (adjoint R) W c
  have hWDR : hilbertSchmidtEnergy (W.comp (P*adjoint R-adjoint R*P)) c<⊤ := by
    have hDR : hilbertSchmidtEnergy (P*R-R*P) c<⊤ := by
      rw [operator_resolvent_commutator P M hM]
      change hilbertSchmidtEnergy (R.comp ((P*M-M*P).comp R)) c<⊤
      exact (hilbertSchmidtEnergy_comp_left R _ c).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((hilbertSchmidtEnergy_comp_right _ R c c).trans_lt
            (ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top)))
    have hPa : adjoint P=P := (isSelfAdjoint_iff').mp (domainFourierProjection_isSelfAdjoint hs)
    have hid : P*adjoint R-adjoint R*P= -adjoint (P*R-R*P) := by
      change P.comp (adjoint R)-(adjoint R).comp P= -adjoint (P.comp R-R.comp P)
      simp only [map_sub,adjoint_comp,hPa]
      abel
    have hDRa : hilbertSchmidtEnergy (P*adjoint R-adjoint R*P) c<⊤ := by
      rw [hid]
      have hn : hilbertSchmidtEnergy (-adjoint (P*R-R*P)) c=
          hilbertSchmidtEnergy (adjoint (P*R-R*P)) c := by
        unfold hilbertSchmidtEnergy
        simp only [neg_apply,norm_neg]
      rw [hn,hilbertSchmidtEnergy_adjoint _ c c]
      exact hDR
    exact (hilbertSchmidtEnergy_comp_left W _ c).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDRa)
  have hZ (v : ComplexDomainL2 Ω) : ‖v‖ ≤ ‖Z v‖ := by
    rw [← LinearIsometry.norm_map U v]
    exact D.weightMultiplier_norm_ge z (U v)
  have hη := (D.gammaDiskSector_pos hu).le
  have hB : 0 ≤ D.diskRangeFormConstant a z := by unfold diskRangeFormConstant; positivity
  have hf := hs_triple_trace_weighted_bound C X Y Z b c hB hZ (hWXle.trans_lt hWDX) hWY
    (D.correctedCompression_disk_range_form hs b hl ha γ₀ hγ₀ hz hu hγ)
  have he : relativeCompressionResolvent U M (a:ℂ)= -C.comp (X.comp (adjoint Y)) := by
    simpa only [C,X,Y,R,adjoint_adjoint,correctedCompression,domainMultiplierCompression,
      isometricCompression,correctedMultiplier,U,M] using
      relativeCompressionResolvent_factorization U M hM hC
  unfold correctedRelativeTrace relativeCompressionResolventTrace
  change ‖∑' i,⟪b i,relativeCompressionResolvent U M (a:ℂ) (b i)⟫_ℂ‖ ≤ _
  simp_rw [he,neg_apply,inner_neg_right]
  rw [tsum_neg,norm_neg]
  exact hf.2.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ENNReal.toReal_mono hWDX.ne hWXle)) hB)
    (Real.sqrt_le_sqrt (ENNReal.toReal_mono hWDR.ne hWYle))
    (Real.sqrt_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _)))

include b c in
theorem correctedRelativeTrace_disk_weighted_kernel_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2)
    {γ z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) :
    ‖D.correctedRelativeTrace hs b hl γ (a:ℂ) z‖ ≤
      D.diskRangeFormConstant a z*(min (a/2) (D.gammaDiskSector z*a/2))⁻¹^2*
        (D.weightedKernel (Ω := Ω) hl γ z).toReal := by
  let Q := D.correctedLp hl γ D.base_memLp_top z
  let W := D.weightLp z
  let δ := min (a/2) (D.gammaDiskSector z*a/2)
  let R := reciprocalMultiplierSymbol _ Q (a:ℂ)
    (D.gammaDiskGap_pos ha hu) (D.correctedLp_disk_separated hl ha γ₀ hγ₀ hz hu hγ)
  have hδ : 0<δ := lt_min (by positivity) (by
    exact div_pos (mul_pos (D.gammaDiskSector_pos hu) ha) (by norm_num))
  have hW : ∀ᵐ ξ ∂angularFrequencyMeasure d,1 ≤ ‖W ξ‖ := by
    filter_upwards [MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hw
    change W ξ=D.weightRaw z ξ at hw
    rw [hw,weightRaw,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
    exact D.weight_one_le z ξ
  have hpoint : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      (a:ℂ)-Q ξ≠0 ∧ ‖((a:ℂ)-Q ξ)⁻¹‖ ≤ ‖W ξ‖/δ := by
    filter_upwards [MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ D.base_memLp_top z),
      MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hQ hw
    change Q ξ=D.correctedExtension l γ z ξ at hQ
    change W ξ=D.weightRaw z ξ at hw
    rw [hQ,congrFun (D.correctedExtension_eq hz l γ) ξ,hw,weightRaw,
      Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
    exact D.correctedRaw_disk_reciprocal_weighted hl ha γ₀ hγ₀ hz hu hγ ξ
  have hX := weightedFourierCommutator_energy_le_twelve hs c Q W hW
  have hY := weightedFourierReciprocal_energy_le_twelve hs c Q W R (a:ℂ) hδ hW
    (reciprocalMultiplierSymbol_coeFn _ Q (a:ℂ) (D.gammaDiskGap_pos ha hu)
      (D.correctedLp_disk_separated hl ha γ₀ hγ₀ hz hu hγ))
    (hpoint.mono fun _ h => h.1) (hpoint.mono fun _ h => h.2)
  have htop := D.weightedKernel_lt_top hs c b hl γ z
  have hytop := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (δ⁻¹)^4)) htop
  have hx : (hilbertSchmidtEnergy ((boundedMultiplier _ W).comp
      (fourierMultiplierCommutator hs Q)) c).toReal ≤ (D.weightedKernel (Ω := Ω) hl γ z).toReal :=
    ENNReal.toReal_mono htop.ne hX
  have hy : (hilbertSchmidtEnergy ((boundedMultiplier _ W).comp
      (fourierMultiplierCommutator hs (star R))) c).toReal ≤
      (δ⁻¹)^4*(D.weightedKernel (Ω := Ω) hl γ z).toReal := by
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (δ⁻¹)^4)]
      using ENNReal.toReal_mono hytop.ne hY
  have htrace := D.correctedRelativeTrace_disk_weighted_commutator_bound hs b c hl ha γ₀ hγ₀ hz hu hγ
  dsimp only at htrace
  rw [D.correctedMultiplier_disk_resolvent_eq hl ha γ₀ hγ₀ hz hu hγ,
    boundedMultiplier_adjoint] at htrace
  change ‖D.correctedRelativeTrace hs b hl γ (a:ℂ) z‖ ≤ D.diskRangeFormConstant a z*
    Real.sqrt (hilbertSchmidtEnergy ((boundedMultiplier _ W).comp (fourierMultiplierCommutator hs Q)) c).toReal*
    Real.sqrt (hilbertSchmidtEnergy ((boundedMultiplier _ W).comp
      (fourierMultiplierCommutator hs (star R))) c).toReal at htrace
  have hB : 0 ≤ D.diskRangeFormConstant a z := by
    have hη := (D.gammaDiskSector_pos hu).le
    unfold diskRangeFormConstant
    positivity
  have hsqrt : Real.sqrt ((δ⁻¹)^4*(D.weightedKernel (Ω := Ω) hl γ z).toReal)=
      (δ⁻¹)^2*Real.sqrt (D.weightedKernel (Ω := Ω) hl γ z).toReal := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ (δ⁻¹)^4),
      show (δ⁻¹)^4=((δ⁻¹)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  exact htrace.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) hB)
    ((Real.sqrt_le_sqrt hy).trans_eq hsqrt) (Real.sqrt_nonneg _)
    (mul_nonneg hB (Real.sqrt_nonneg _))).trans_eq (by
      rw [show D.diskRangeFormConstant a z*
          Real.sqrt (D.weightedKernel (Ω := Ω) hl γ z).toReal*
          ((δ⁻¹)^2*Real.sqrt (D.weightedKernel (Ω := Ω) hl γ z).toReal)=
        D.diskRangeFormConstant a z*(δ⁻¹)^2*
          (Real.sqrt (D.weightedKernel (Ω := Ω) hl γ z).toReal)^2 by ring,
        Real.sq_sqrt ENNReal.toReal_nonneg]))

include b c in
/-- The original power-three strip bound is uniform on the whole disk.
Its coefficient does not use the finite global F₀ bound. -/
theorem correctedRelativeTrace_disk_weighted_kernel_power_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2)
    {γ z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) :
    ‖D.correctedRelativeTrace hs b hl γ (a:ℂ) z‖ ≤
      (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*(a⁻¹^3+a⁻¹^4)*
        (D.weightedKernel (Ω := Ω) hl γ z).toReal := by
  let η := D.gammaDiskSector z
  let J := 8*Real.exp 8
  have hη : 0<η := D.gammaDiskSector_pos hu
  have hη1 : η ≤ 1 := D.gammaDiskSector_le_one hz hu.le
  have hy : 1 ≤ η⁻¹ := by
    have h : 1 ≤ η⁻¹*1 := (le_inv_mul_iff₀ hη).mpr (by simpa using hη1)
    simpa only [mul_one] using h
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hx : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hy0 : 0 ≤ η⁻¹ := inv_nonneg.mpr hη.le
  have hd : (min (a/2) (η*a/2))⁻¹=2*η⁻¹*a⁻¹ := by
    rw [min_eq_right (by nlinarith)]
    field_simp
  have h1 : a⁻¹ ≤ a⁻¹*η⁻¹ := le_mul_of_one_le_right hx hy
  have h2 : J*(a⁻¹)^2 ≤ J*(a⁻¹)^2*η⁻¹ :=
    le_mul_of_one_le_right (mul_nonneg hJ (sq_nonneg _)) hy
  have hr : D.diskRangeFormConstant a z ≤ (1+2*J)*η⁻¹*(a⁻¹+(a⁻¹)^2) := by
    change a⁻¹+J*(a⁻¹)^2+J*(a⁻¹)^2*η⁻¹ ≤ _
    nlinarith only [h1,h2,mul_nonneg (sq_nonneg (a⁻¹)) hy0,
      mul_nonneg (mul_nonneg hJ hx) hy0]
  have ht := D.correctedRelativeTrace_disk_weighted_kernel_bound hs b c hl ha γ₀ hγ₀ hz hu hγ
  exact ht.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans_eq
      (by rw [hd]; dsimp only [J,η]; ring)) ENNReal.toReal_nonneg)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Gamma holomorphy and Cauchy representation

The L² and L∞ symbols are literal affine paths in gamma.
The Hilbert--Schmidt columns vary through existing complex linear maps.
On the disk, both inverses are proved by PrimaryComplexGammaResolvent.
No holomorphy or trace assumption is imposed on the path.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Metric Set
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

lemma correctedLp_gamma_affine {l : ℝ} (hl : 0<l) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hbase : MemLp (fun ξ => (liftedTrialSymbol D.E D.t D.R D.e D.r ξ:ℂ))
      p (angularFrequencyMeasure d)) (z γ : ℂ) :
    D.correctedLp hl γ hbase z=D.correctedLp hl 0 hbase z+
      γ • (D.correctedLp hl 1 hbase z-D.correctedLp hl 0 hbase z) := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ hbase z),
    MemLp.coeFn_toLp (D.correctedExtension_memLp hl 0 hbase z),
    MemLp.coeFn_toLp (D.correctedExtension_memLp hl 1 hbase z),
    Lp.coeFn_add (D.correctedLp hl 0 hbase z)
      (γ • (D.correctedLp hl 1 hbase z-D.correctedLp hl 0 hbase z)),
    Lp.coeFn_smul γ (D.correctedLp hl 1 hbase z-D.correctedLp hl 0 hbase z),
    Lp.coeFn_sub (D.correctedLp hl 1 hbase z) (D.correctedLp hl 0 hbase z)]
    with ξ hγ h0 h1 hadd hsm hsub
  change D.correctedLp hl γ hbase z ξ=D.correctedExtension l γ z ξ at hγ
  change D.correctedLp hl 0 hbase z ξ=D.correctedExtension l 0 z ξ at h0
  change D.correctedLp hl 1 hbase z ξ=D.correctedExtension l 1 z ξ at h1
  rw [hγ,hadd,Pi.add_apply,hsm,Pi.smul_apply,hsub,Pi.sub_apply,h0,h1,smul_eq_mul]
  unfold correctedExtension correctedRaw correctedProfile
  ring

lemma correctedLp_gamma_differentiable {l : ℝ} (hl : 0<l) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hbase : MemLp (fun ξ => (liftedTrialSymbol D.E D.t D.R D.e D.r ξ:ℂ))
      p (angularFrequencyMeasure d)) (z : ℂ) :
    Differentiable ℂ (fun γ => D.correctedLp hl γ hbase z) := by
  have he : (fun γ => D.correctedLp hl γ hbase z)=
      (fun γ => D.correctedLp hl 0 hbase z+
        γ • (D.correctedLp hl 1 hbase z-D.correctedLp hl 0 hbase z)) := by
    funext γ
    exact D.correctedLp_gamma_affine hl hbase z γ
  rw [he]
  convert
    (differentiable_const (D.correctedLp hl 0 hbase z)).add
      ((differentiable_id : Differentiable ℂ (fun γ : ℂ => γ)).smul
        (differentiable_const (D.correctedLp hl 1 hbase z-D.correctedLp hl 0 hbase z))) using 1
  funext γ
  simp only [Pi.add_apply,Pi.smul_def',id_eq]

lemma correctedMultiplier_gamma_differentiable {l : ℝ} (hl : 0<l) (z : ℂ) :
    Differentiable ℂ (fun γ => D.correctedMultiplier hl γ z) := by
  intro γ
  exact (boundedMultiplierComplexMap (angularFrequencyMeasure d)).differentiableAt.comp γ
    (D.correctedLp_gamma_differentiable hl D.base_memLp_top z γ)

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

omit [IsFiniteMeasure (volume.restrict Ω)] in
lemma correctedCompression_gamma_differentiable {l : ℝ} (hl : 0<l) (z : ℂ) :
    Differentiable ℂ (fun γ => D.correctedCompression hs hl γ z) := by
  change Differentiable ℂ (fun γ =>
    (adjoint (domainFourierIsometry hs).toContinuousLinearMap).comp
      ((D.correctedMultiplier hl γ z).comp (domainFourierIsometry hs).toContinuousLinearMap))
  exact (differentiable_const _).clm_comp
    ((D.correctedMultiplier_gamma_differentiable hl z).clm_comp (differentiable_const _))

lemma correctedRightColumns_gamma_differentiable {l : ℝ} (hl : 0<l) (z : ℂ) :
    Differentiable ℂ (fun γ => D.correctedRightColumns b hl γ z) := by
  intro γ
  exact (weightedDomainFourierColumnMap Ω b).differentiableAt.comp γ
    (D.correctedLp_gamma_differentiable hl D.base_memLp_two z γ)

lemma correctedLeftColumns_gamma_differentiable {l : ℝ} (hl : 0<l) (z : ℂ) :
    Differentiable ℂ (fun γ => D.correctedLeftColumns b c hl γ z) := by
  intro γ
  exact (weightedDomainFourierLeftColumnMap Ω b c).differentiableAt.comp γ
    (D.correctedLp_gamma_differentiable hl D.base_memLp_two z γ)

def gammaResolventDomain {l : ℝ} (hl : 0<l) (a z : ℂ) : Set ℂ :=
  {γ | a ∈ resolventSet ℂ (D.correctedMultiplier hl γ z) ∧
    a ∈ resolventSet ℂ (D.correctedCompression hs hl γ z)}

include c in
set_option maxHeartbeats 1800000 in
theorem correctedRelativeTrace_gamma_holomorphic {l : ℝ} (hl : 0<l) (a z : ℂ) :
    DifferentiableOn ℂ (fun γ => D.correctedRelativeTrace hs b hl γ a z)
      (D.gammaResolventDomain hs hl a z) := by
  let U := domainFourierIsometry hs
  let A (γ : ℂ) := D.correctedCompression hs hl γ z
  let M (γ : ℂ) := D.correctedMultiplier hl γ z
  let R (γ : ℂ) := resolvent (M γ) a
  let C (γ : ℂ) := resolvent (A γ) a
  let X (γ : ℂ) := D.correctedOffLeftColumns hs b c hl γ z
  let Y (γ : ℂ) := D.correctedOffRightColumns hs b hl γ z
  let x (γ : ℂ) := hsColumnsLeftAction c (C γ) (X γ)
  let y (γ : ℂ) := hsColumnsLeftAction b (R γ) (hsColumnsRightAction b (Y γ) (C γ))
  let F (γ : ℂ) := -hsRectangularTrace b c (x γ) (y γ)
  have heq (γ : ℂ) (hγ : γ ∈ D.gammaResolventDomain hs hl a z) :
      D.correctedRelativeTrace hs b hl γ a z=F γ := by
    dsimp only [F]
    rw [hsRectangularTrace_eq]
    simp only [x,y,X,Y,columnOperator_leftAction,columnOperator_rightAction,
      D.correctedOffLeftColumns_operator hs b c,D.correctedOffRightColumns_operator hs b]
    unfold correctedRelativeTrace relativeCompressionResolventTrace
    rw [relativeCompressionResolvent_fixed_HS_factor U (M γ) hγ.1 hγ.2]
    simp only [neg_apply,inner_neg_right,tsum_neg,comp_assoc]
    rfl
  intro γ hγ
  have hM := D.correctedMultiplier_gamma_differentiable hl z γ
  have hA := D.correctedCompression_gamma_differentiable hs hl z γ
  have hR : DifferentiableAt ℂ R γ :=
    (differentiableAt_const (algebraMap ℂ _ a)).sub hM |>.inverse hγ.1
  have hC : DifferentiableAt ℂ C γ :=
    (differentiableAt_const (algebraMap ℂ _ a)).sub hA |>.inverse hγ.2
  have hleft := D.correctedLeftColumns_gamma_differentiable b c hl z γ
  have hright := D.correctedRightColumns_gamma_differentiable b hl z γ
  have hX : DifferentiableAt ℂ X γ :=
    hsColumnsRightAction_complex_differentiableAt c hleft (differentiableAt_const _)
  have hY : DifferentiableAt ℂ Y γ :=
    hsColumnsLeftAction_complex_differentiableAt b (differentiableAt_const _) hright
  have hx : DifferentiableAt ℂ x γ := hsColumnsLeftAction_complex_differentiableAt c hC hX
  have hy : DifferentiableAt ℂ y γ :=
    hsColumnsLeftAction_complex_differentiableAt b hR
      (hsColumnsRightAction_complex_differentiableAt b hY hC)
  have hF : DifferentiableAt ℂ F γ :=
    (hsRectangularTrace_complex_hasDerivAt b c hx.hasDerivAt hy.hasDerivAt).differentiableAt.neg
  exact hF.differentiableWithinAt.congr heq (heq γ hγ)

include c in
/-- The entire closed disk lies in the two-inverse domain.
This uses the proved disk resolvents; domain membership is not
an assumption of this theorem. -/
theorem correctedRelativeTrace_gamma_disk_differentiableOn {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    DifferentiableOn ℂ (fun γ => D.correctedRelativeTrace hs b hl γ (a:ℂ) z)
      (closedBall (γ₀:ℂ) (D.gammaDiskRadius z)) := by
  apply (D.correctedRelativeTrace_gamma_holomorphic hs b c hl (a:ℂ) z).mono
  intro γ hγ
  have hnorm : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z := mem_closedBall_iff_norm.mp hγ
  exact ⟨D.correctedMultiplier_disk_resolvent hl ha γ₀ hγ₀ hz hu hnorm,
    D.correctedCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hnorm
      (Complex.ofReal_ne_zero.mpr ha.ne') (by simp)⟩

include c in
/-- Cauchy formula for the relative resolvent trace on the complex
gamma circle. -/
theorem correctedRelativeTrace_gamma_cauchy {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    ∮ γ in C((γ₀:ℂ),D.gammaDiskRadius z),
      (1/(γ-(γ₀:ℂ))^2) • D.correctedRelativeTrace hs b hl γ (a:ℂ) z=
      (2*Real.pi*Complex.I) •
        deriv (fun γ => D.correctedRelativeTrace hs b hl γ (a:ℂ) z) (γ₀:ℂ) := by
  exact DifferentiableOn.deriv_eq_smul_circleIntegral (D.gammaDiskRadius_pos hu)
    (D.correctedRelativeTrace_gamma_disk_differentiableOn hs b c hl ha γ₀ hγ₀ hz hu)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Trace logarithm of the primary compression

Define both logarithms by operator integrals along the principal ray.
Their difference has an absolutely convergent diagonal trace.
After constructing fixed Hilbert–Schmidt factors, we apply the
absolute trace integral theorem to interchange the sum and integral.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

lemma hsRectangularTrace_absolute_bound (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) :
    Summable (fun i => ‖⟪b i,(columnOperator c x).comp (columnOperator b y) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,(columnOperator c x).comp (columnOperator b y) (b i)⟫_ℂ‖)≤‖x‖*‖y‖ := by
  let S := adjoint (columnOperator c x)
  let T := columnOperator b y
  have hS : hilbertSchmidtEnergy S b<⊤ := by
    dsimp only [S]
    rw [hilbertSchmidtEnergy_adjoint]
    exact columnOperator_rectangular_HS c x
  have hT : hilbertSchmidtEnergy T b<⊤ := columnOperator_rectangular_HS b y
  have he (i : ι) :
      ⟪b i,(columnOperator c x).comp (columnOperator b y) (b i)⟫_ℂ=
        ⟪S (b i),T (b i)⟫_ℂ := by
    rw [adjoint_inner_left]
    rfl
  have hsum := (hs_summable_diagonal S T b hS hT).norm
  have hn := hs_column_norm_product_bound S T b hS hT
  have hle : (∑' i,‖⟪S (b i),T (b i)⟫_ℂ‖)≤‖x‖*‖y‖ := by
    calc
      _ ≤ ∑' i,‖S (b i)‖*‖T (b i)‖ :=
        hsum.tsum_le_tsum (fun i => norm_inner_le_norm _ _) hn.1
      _ ≤ _ := by
        have hne := hn.2
        dsimp only [S,T] at hne
        rw [hilbertSchmidtEnergy_adjoint _ c b,columnOperator_rectangular_energy,
          columnOperator_rectangular_energy,ENNReal.toReal_ofReal (sq_nonneg _),
          ENNReal.toReal_ofReal (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _)] at hne
        exact hne
  simpa only [he] using (show Summable (fun i => ‖⟪S (b i),T (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪S (b i),T (b i)⟫_ℂ‖)≤‖x‖*‖y‖ from ⟨hsum,hle⟩)

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def correctedPrincipalLog {l : ℝ} (hl : 0<l) (γ : ℂ) (a : ℝ) (z : ℂ) :
    ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  relativePrincipalRayLog (domainFourierIsometry hs) (D.correctedMultiplier hl γ z) a

def correctedPrincipalLogTrace {l : ℝ} (hl : 0<l) (γ : ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  ∑' i,⟪b i,D.correctedPrincipalLog hs hl γ a z (b i)⟫_ℂ

include b in
theorem correctedPrincipalLog_ray_regular {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    LogRayRegular ((a:ℂ)⁻¹ • D.correctedMultiplier hl γ z) ∧
    LogRayRegular ((a:ℂ)⁻¹ • D.correctedCompression hs hl γ z) := by
  constructor
  · exact logRayRegular_of_positive_resolvent _ ha (fun s hs' =>
      D.correctedMultiplier_disk_resolvent hl hs' γ₀ hγ₀ hz hu hγ)
  · exact logRayRegular_of_positive_resolvent _ ha (fun s hs' =>
      D.correctedCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hγ
        (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp))

include b in
theorem correctedPrincipalLog_eq_integral {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    D.correctedPrincipalLog hs hl γ a z=
      ∫ t in (0:ℝ)..1,relativeRayLogIntegrand (domainFourierIsometry hs)
        (D.correctedMultiplier hl γ z) a t := by
  have hreg := D.correctedPrincipalLog_ray_regular hs b hl ha γ₀ hγ₀ hz hu hγ
  exact relativePrincipalRayLog_eq_integral _ _ hreg.1 hreg.2

include c in
set_option maxHeartbeats 2400000 in
/-- Absolute summability and trace/integral interchange for the actual
primary log difference. No trace or range estimate is a hypothesis. -/
theorem correctedPrincipalLogTrace_ray_identity {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    Summable (fun i => ‖⟪b i,D.correctedPrincipalLog hs hl γ a z (b i)⟫_ℂ‖) ∧
    D.correctedPrincipalLogTrace hs b hl γ a z=
      ∫ t in (0:ℝ)..1,
        -((a/t^2:ℝ):ℂ)*D.correctedRelativeTrace hs b hl γ ((a/t:ℝ):ℂ) z := by
  let U := domainFourierIsometry hs
  let M := D.correctedMultiplier hl γ z
  let A := isometricCompression U M
  let R (t : ℝ) := logRayInverse ((a:ℂ)⁻¹ • M) t
  let C (t : ℝ) := logRayInverse ((a:ℂ)⁻¹ • A) t
  let X := D.correctedOffLeftColumns hs b c hl γ z
  let Y := D.correctedOffRightColumns hs b hl γ z
  let x (t : ℝ) := ((t/a^2:ℝ):ℂ) • hsColumnsLeftAction c (C t) X
  let y (t : ℝ) := hsColumnsLeftAction b (R t) (hsColumnsRightAction b Y (C t))
  let F (t : ℝ) := (columnOperator c (x t)).comp (columnOperator b (y t))
  have hreg := D.correctedPrincipalLog_ray_regular hs b hl ha γ₀ hγ₀ hz hu hγ
  have hR : ContinuousOn R (Icc (0:ℝ) 1) := logRayInverse_continuousOn _ hreg.1
  have hC : ContinuousOn C (Icc (0:ℝ) 1) := logRayInverse_continuousOn _ hreg.2
  have hx : ContinuousOn x (Icc (0:ℝ) 1) := by
    apply (show ContinuousOn (fun t : ℝ => ((t/a^2:ℝ):ℂ)) (Icc 0 1) by fun_prop).smul
    simpa only [Function.comp_def,hsColumnsLeftMap_apply] using
      ((hsColumnsLeftMap c).continuous.comp_continuousOn hC).clm_apply continuousOn_const
  have hy0 : ContinuousOn (fun t => hsColumnsRightAction b Y (C t)) (Icc (0:ℝ) 1) := by
    simpa only [Function.comp_def,hsColumnsRightMap_apply] using
      ((hsColumnsRightMap b).continuous.comp_continuousOn
        (continuousOn_const (c := Y))).clm_apply hC
  have hy : ContinuousOn y (Icc (0:ℝ) 1) := by
    simpa only [Function.comp_def,hsColumnsLeftMap_apply] using
      ((hsColumnsLeftMap b).continuous.comp_continuousOn hR).clm_apply hy0
  have hF : ContinuousOn F (Icc (0:ℝ) 1) :=
    ((columnOperator c).continuous.comp_continuousOn hx).clm_comp
      ((columnOperator b).continuous.comp_continuousOn hy)
  have hMpos (s : ℝ) (hs' : 0<s) : (s:ℂ) ∈ resolventSet ℂ M :=
    D.correctedMultiplier_disk_resolvent hl hs' γ₀ hγ₀ hz hu hγ
  have hApos (s : ℝ) (hs' : 0<s) : (s:ℂ) ∈ resolventSet ℂ A :=
    D.correctedCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hγ
      (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp)
  have heF (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      F t=relativeRayLogIntegrand U M a t := by
    dsimp only [F,x,y,X,Y]
    simp only [map_smul,columnOperator_leftAction,columnOperator_rightAction,
      D.correctedOffLeftColumns_operator hs b c,D.correctedOffRightColumns_operator hs b,
      smul_comp,comp_assoc]
    exact (relativeRayLogIntegrand_fixed_HS_factor U M ha hMpos hApos ht).symm
  obtain ⟨Bx,hBx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  obtain ⟨By,hBy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  let B := max Bx 0*max By 0
  have habs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Summable (fun i => ‖⟪b i,F t (b i)⟫_ℂ‖) ∧
      (∑' i,‖⟪b i,F t (b i)⟫_ℂ‖)≤B := by
    have h := hsRectangularTrace_absolute_bound b c (x t) (y t)
    exact ⟨h.1,h.2.trans (mul_le_mul
      ((hBx t ht).trans (le_max_left _ _)) ((hBy t ht).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _))⟩
  have hiF : IntegrableOn F (Ioc (0:ℝ) 1) :=
    (hF.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have ht := operatorTrace_integral_absolute (volume.restrict (Ioc (0:ℝ) 1)) F hiF b
    (fun _ => B) (integrable_const B)
    ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => (habs t ⟨ht.1.le,ht.2⟩).1))
    ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => (habs t ⟨ht.1.le,ht.2⟩).2))
  have heInt : (∫ t in Ioc (0:ℝ) 1,F t)=D.correctedPrincipalLog hs hl γ a z := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      D.correctedPrincipalLog_eq_integral hs b hl ha γ₀ hγ₀ hz hu hγ]
    exact intervalIntegral.integral_congr (fun t ht =>
      heF t (by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht))
  rw [heInt] at ht
  refine ⟨ht.1,ht.2.1.trans ?_⟩
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp_rw [heF t ⟨ht.1.le,ht.2⟩,
    relativeRayLogIntegrand_eq_resolvent U M ha ht.1
      (hMpos (a/t) (div_pos ha ht.1)) (hApos (a/t) (div_pos ha ht.1)),
    smul_apply,inner_smul_right]
  rw [tsum_mul_left]
  rfl

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## A fixed HS factorization of the principal ray logarithm

The second factor is an integral in the HS column space.
This establishes absolute trace and basis independence for nonnormal
operators; it does not assert Lidskii's spectral trace identity.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)

def principalRayHSRightIntegrand (y : ℓ²(ι,G)) (A : H →L[ℂ] H)
    (a : ℝ) (t : ℝ) : ℓ²(ι,G) :=
  -((a:ℂ)⁻¹ • hsColumnsRightAction b y (logRayInverse ((a:ℂ)⁻¹ • A) t))

def principalRayHSRight (y : ℓ²(ι,G)) (A : H →L[ℂ] H) (a : ℝ) : ℓ²(ι,G) :=
  ∫ t in (0:ℝ)..1,principalRayHSRightIntegrand b y A a t

lemma principalRayHSRightIntegrand_continuousOn
    (y : ℓ²(ι,G)) (A : H →L[ℂ] H) (a : ℝ)
    (hreg : LogRayRegular ((a:ℂ)⁻¹ • A)) :
    ContinuousOn (principalRayHSRightIntegrand b y A a) (Icc (0:ℝ) 1) := by
  have h := ((hsColumnsRightMap b y).continuous.comp_continuousOn
    (logRayInverse_continuousOn _ hreg)).const_smul (a:ℂ)⁻¹
  intro t ht
  exact (h t ht).neg

lemma principalRayHSRightIntegrand_intervalIntegrable
    (y : ℓ²(ι,G)) (A : H →L[ℂ] H) (a : ℝ)
    (hreg : LogRayRegular ((a:ℂ)⁻¹ • A)) :
    IntervalIntegrable (principalRayHSRightIntegrand b y A a) volume 0 1 :=
  (principalRayHSRightIntegrand_continuousOn b y A a hreg).intervalIntegrable_of_Icc
    (by norm_num)

set_option maxHeartbeats 1600000 in
/-- The operator logarithm has a fixed rectangular HS product
factorization. The ray regularity is an inverse condition, not a trace
estimate; actual primary operators supply it from their proved sector. -/
theorem principalRayLog_HS_factor (x : ℓ²(κ,H)) (y : ℓ²(ι,G))
    (A : H →L[ℂ] H) (a : ℝ)
    (hA : A=(columnOperator c x).comp (columnOperator b y))
    (hreg : LogRayRegular ((a:ℂ)⁻¹ • A)) :
    principalRayLog ((a:ℂ)⁻¹ • A)=
      (columnOperator c x).comp (columnOperator b (principalRayHSRight b y A a)) := by
  let L := (compL ℂ H G H (columnOperator c x)).comp (columnOperator b)
  have hi := principalRayHSRightIntegrand_intervalIntegrable b y A a hreg
  have he := L.intervalIntegral_comp_comm hi
  change (∫ t in (0:ℝ)..1,
      (columnOperator c x).comp
        (columnOperator b (principalRayHSRightIntegrand b y A a t)))=
    (columnOperator c x).comp (columnOperator b (principalRayHSRight b y A a)) at he
  rw [← he,principalRayLog]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [principalRayHSRightIntegrand,map_neg,map_smul,columnOperator_rightAction,
    comp_neg,comp_smul]
  change -((a:ℂ)⁻¹ • A)*logRayInverse ((a:ℂ)⁻¹ • A) t=
    -((a:ℂ)⁻¹ • ((columnOperator c x).comp
      ((columnOperator b y).comp (logRayInverse ((a:ℂ)⁻¹ • A) t))))
  rw [hA]
  rfl

theorem principalRayLog_trace_HS_identity
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (A : H →L[ℂ] H) (a : ℝ)
    (hA : A=(columnOperator c x).comp (columnOperator b y))
    (hreg : LogRayRegular ((a:ℂ)⁻¹ • A)) :
    Summable (fun i => ‖⟪b i,principalRayLog ((a:ℂ)⁻¹ • A) (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ • A) (b i)⟫_ℂ)=
      hsRectangularTrace b c x (principalRayHSRight b y A a) := by
  rw [principalRayLog_HS_factor b c x y A a hA hreg]
  exact ⟨(hsRectangularTrace_absolute_bound b c x _).1,
    (hsRectangularTrace_eq b c x _).symm⟩

theorem principalRayLog_trace_absolute_bound
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (A : H →L[ℂ] H) (a : ℝ)
    (hA : A=(columnOperator c x).comp (columnOperator b y))
    (hreg : LogRayRegular ((a:ℂ)⁻¹ • A)) :
    (∑' i,‖⟪b i,principalRayLog ((a:ℂ)⁻¹ • A) (b i)⟫_ℂ‖)≤
      ‖x‖*‖principalRayHSRight b y A a‖ := by
  rw [principalRayLog_HS_factor b c x y A a hA hreg]
  exact (hsRectangularTrace_absolute_bound b c x _).2

set_option maxHeartbeats 1600000 in
theorem principalRayLog_trace_basis_independent {ι' : Type*}
    (b' : HilbertBasis ι' ℂ H)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (A : H →L[ℂ] H) (a : ℝ)
    (hA : A=(columnOperator c x).comp (columnOperator b y))
    (hreg : LogRayRegular ((a:ℂ)⁻¹ • A)) :
    (∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ • A) (b i)⟫_ℂ)=
      ∑' i,⟪b' i,principalRayLog ((a:ℂ)⁻¹ • A) (b' i)⟫_ℂ := by
  let S := adjoint (columnOperator c x)
  let T := columnOperator b (principalRayHSRight b y A a)
  have hS : hilbertSchmidtEnergy S b<⊤ := by
    dsimp only [S]
    rw [hilbertSchmidtEnergy_adjoint]
    exact columnOperator_rectangular_HS c x
  have hT : hilbertSchmidtEnergy T b<⊤ :=
    columnOperator_rectangular_HS b _
  have h := hsProductTrace_basis_independent S T b b' hS hT
  rw [principalRayLog_HS_factor b c x y A a hA hreg]
  simpa only [hsProductTrace,S,T,adjoint_inner_left,comp_apply] using h

end HighDimPolya

end
end

/-! ## Principal scalar fidelity on the entire measurable multiplier

The equality is on full frequency L², not only on eigenvectors.
The ring inverse is identified pointwise. A dominated Fubini
argument then identifies the operator integral with principal Complex.log.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

lemma scalar_ray_log_norm_le {q : ℂ} {δ : ℝ} (hδ : 0<δ)
    (hq : 1-q ∈ Complex.slitPlane)
    (hsep : ∀ t ∈ Icc (0:ℝ) 1,δ≤‖1-(t:ℂ)*q‖) :
    ‖Complex.log (1-q)‖≤δ⁻¹*‖q‖ := by
  have he : Complex.log (1-q)=-q*∫ t in (0:ℝ)..1,(1-(t:ℂ)*q)⁻¹ := by
    simpa only [sub_eq_add_neg,Complex.real_smul,mul_neg] using
      Complex.log_eq_integral (z := -q) hq
  have hi : ‖∫ t in (0:ℝ)..1,(1-(t:ℂ)*q)⁻¹‖≤δ⁻¹ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => (1-(t:ℂ)*q)⁻¹) (a := 0) (b := 1) (C := δ⁻¹) (fun t ht => by
        rw [norm_inv]
        rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at ht
        exact inv_anti₀ hδ (hsep t ⟨ht.1.le,ht.2⟩))
    simpa using h
  rw [he,norm_mul,norm_neg]
  nlinarith only [hi,norm_nonneg q]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : X → ℂ) (hq : Measurable q) (Q : Lp ℂ ⊤ μ)
    (hQ : (Q : X → ℂ)=ᵐ[μ] q)
    {δ : ℝ} (hδ : 0<δ)
    (hsep : ∀ t ∈ Icc (0:ℝ) 1,∀ x,δ≤‖1-(t:ℂ)*q x‖)

include hQ hδ hsep

lemma measurableMultiplier_ray_regular :
    LogRayRegular (boundedMultiplier μ Q) := by
  intro t ht
  have hs : ∀ᵐ x ∂μ,δ≤‖(1:ℂ)-((t:ℂ) • Q) x‖ := by
    filter_upwards [Lp.coeFn_smul (t:ℂ) Q,hQ] with x hs hq'
    rw [hs,Pi.smul_apply,hq',smul_eq_mul]
    exact hsep t ht x
  have hu := boundedMultiplier_mem_resolventSet μ ((t:ℂ) • Q) 1 hδ hs
  change IsUnit (algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) 1-
    boundedMultiplier μ ((t:ℂ) • Q)) at hu
  simpa only [map_one,boundedMultiplier_complex_smul,logRayDenominator] using hu

lemma measurableMultiplier_ray_inverse_coeFn (v : Lp ℂ 2 μ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (logRayInverse (boundedMultiplier μ Q) t v : X → ℂ)=ᵐ[μ]
      fun x => (1-(t:ℂ)*q x)⁻¹*v x := by
  have hs : ∀ᵐ x ∂μ,δ≤‖(1:ℂ)-((t:ℂ) • Q) x‖ := by
    filter_upwards [Lp.coeFn_smul (t:ℂ) Q,hQ] with x hs hq'
    rw [hs,Pi.smul_apply,hq',smul_eq_mul]
    exact hsep t ht x
  let S := reciprocalMultiplierSymbol μ ((t:ℂ) • Q) 1 hδ hs
  have he : logRayInverse (boundedMultiplier μ Q) t=boundedMultiplier μ S := by
    have h := boundedMultiplier_resolvent_eq μ ((t:ℂ) • Q) 1 hδ hs
    simpa only [resolvent,map_one,boundedMultiplier_complex_smul,
      logRayInverse,logRayDenominator] using h
  rw [he]
  filter_upwards [boundedMultiplier_coeFn μ S v,
    reciprocalMultiplierSymbol_coeFn μ ((t:ℂ) • Q) 1 hδ hs,
    Lp.coeFn_smul (t:ℂ) Q,hQ] with x hM hS hsm hq'
  rw [hM,hS,hsm,Pi.smul_apply,hq',smul_eq_mul]

include hq in
lemma measurableMultiplier_log_memLp
    (hslit : ∀ x,1-q x ∈ Complex.slitPlane) :
    MemLp (fun x => Complex.log (1-q x)) ⊤ μ := by
  have hqp : MemLp q ⊤ μ := (memLp_congr_ae hQ).mp (Lp.memLp Q)
  apply hqp.of_le_mul (Complex.measurable_log.comp
    (measurable_const.sub hq)).aestronglyMeasurable (c := δ⁻¹)
  exact Eventually.of_forall fun x => scalar_ray_log_norm_le hδ (hslit x)
    (fun t ht => hsep t ht x)

include hq in
set_option maxHeartbeats 1600000 in
/-- The ray integral equals multiplication by the principal logarithm
on every full-frequency L² vector. All scalar and operator inverses agree. -/
theorem principalRayLog_measurableMultiplier [SFinite μ]
    (hslit : ∀ x,1-q x ∈ Complex.slitPlane) (F : Lp ℂ ⊤ μ)
    (hF : (F : X → ℂ)=ᵐ[μ] fun x => Complex.log (1-q x)) :
    principalRayLog (boundedMultiplier μ Q)=boundedMultiplier μ F := by
  let M := boundedMultiplier μ Q
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  have hreg := measurableMultiplier_ray_regular μ q Q hQ hδ hsep
  have hi := logRayIntegrand_intervalIntegrable M hreg
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  let H (x : X) : ℂ := star (u x)*(q x*v x)
  have hH : Integrable H μ := by
    refine (L2.integrable_inner u (M v)).congr ?_
    filter_upwards [boundedMultiplier_coeFn μ Q v,hQ] with x hM hq'
    change ⟪u x,M v x⟫_ℂ=H x
    rw [hM,hq',RCLike.inner_apply']
    rfl
  let f (t : ℝ) (x : X) : ℂ := -(1-(t:ℂ)*q x)⁻¹*H x
  have hp : ∀ᵐ p : ℝ×X ∂ν.prod μ,p.1 ∈ Ioc (0:ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Eventually.of_forall fun _ => ht)
  have hf : Integrable (Function.uncurry f) (ν.prod μ) := by
    apply ((integrable_const (δ⁻¹) : Integrable (fun _ : ℝ => δ⁻¹) ν).mul_prod
      hH.norm).mono'
    · exact ((measurable_const.sub
        ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul
          (hq.comp measurable_snd))).inv.neg).aestronglyMeasurable.mul
        hH.aestronglyMeasurable.comp_snd
    · filter_upwards [hp] with p hp'
      dsimp only [Function.uncurry,f]
      rw [norm_mul,norm_neg,norm_inv]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ
        (hsep p.1 ⟨hp'.1.le,hp'.2⟩ p.2)) (norm_nonneg _)
  have hpair (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      ⟪u,logRayIntegrand M t v⟫_ℂ=∫ x,f t x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [measurableMultiplier_ray_inverse_coeFn μ q Q hQ hδ hsep v
        ⟨ht.1.le,ht.2⟩,
      boundedMultiplier_coeFn μ Q (logRayInverse M t v),hQ,
      Lp.coeFn_neg (M (logRayInverse M t v))] with x hR hM hq' hn
    change ⟪u x,(-M (logRayInverse M t v)) x⟫_ℂ=f t x
    rw [hn,Pi.neg_apply,hM,hq',hR,RCLike.inner_apply']
    dsimp only [f,H]
    simp only [starRingEnd_apply]
    ring
  have hscalar (x : X) :
      (∫ t,f t x ∂ν)=star (u x)*(Complex.log (1-q x)*v x) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    dsimp only [f,H]
    simp_rw [neg_mul]
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_mul_const]
    have he : Complex.log (1-q x)=-q x*∫ t in (0:ℝ)..1,(1-(t:ℂ)*q x)⁻¹ := by
      simpa only [sub_eq_add_neg,Complex.real_smul,mul_neg] using
        Complex.log_eq_integral (z := -q x) (hslit x)
    rw [he]
    ring
  have hiv : Integrable (fun t => logRayIntegrand M t v) ν :=
    (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) v).integrable_comp hi.1
  rw [principalRayLog,ContinuousLinearMap.intervalIntegral_apply hi v,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),← integral_inner hiv]
  calc
    _ = ∫ t,∫ x,f t x ∂μ ∂ν := integral_congr_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hpair t ht)
    _ = ∫ x,∫ t,f t x ∂ν ∂μ := integral_integral_swap hf
    _ = ⟪u,boundedMultiplier μ F v⟫_ℂ := by
      simp_rw [hscalar]
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [boundedMultiplier_coeFn μ F v,hF] with x hM hFx
      rw [hM,hFx,RCLike.inner_apply']
      rfl

end HighDimPolya

end
end

/-! ## The classical principal-log term of the primary trace

The log is the scalar principal branch at the same corrected raw symbol.
The full multiplier ray logarithm and its compressed trace are identified
with it, without a classical trace or functional-calculus hypothesis.
The correction level l and the spectral level a remain independent.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

lemma complex_nonnegative_scale_weighted_sector {q : ℂ} {η F r : ℝ}
    (hr : 0≤r) (hq : η*‖q‖≤-q.im*F) :
    η*‖(r:ℂ)*q‖≤-((r:ℂ)*q).im*F := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  nlinarith only [mul_le_mul_of_nonneg_left hq hr]

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def correctedNormalizedRaw (l : ℝ) (γ : ℂ) (a : ℝ) (z : ℂ) (ξ : Ambient d) : ℂ :=
  (a:ℂ)⁻¹*D.correctedRaw l γ z ξ

def correctedClassicalLogRaw (l : ℝ) (γ : ℂ) (a : ℝ) (z : ℂ) (ξ : Ambient d) : ℂ :=
  Complex.log (1-D.correctedNormalizedRaw l γ a z ξ)

lemma measurable_correctedNormalizedRaw (l : ℝ) (γ : ℂ) (a : ℝ) (z : ℂ) :
    Measurable (D.correctedNormalizedRaw l γ a z) :=
  measurable_const.mul (D.measurable_correctedRaw l γ z)

lemma measurable_correctedClassicalLogRaw (l : ℝ) (γ : ℂ) (a : ℝ) (z : ℂ) :
    Measurable (D.correctedClassicalLogRaw l γ a z) :=
  Complex.measurable_log.comp
    (measurable_const.sub (D.measurable_correctedNormalizedRaw l γ a z))

lemma correctedNormalizedRaw_representative {l : ℝ} (hl : 0<l) (γ : ℂ) (a : ℝ)
    {z : ℂ} (hz : z ∈ primaryStrip n) :
    (((a:ℂ)⁻¹ • D.correctedLp hl γ D.base_memLp_top z :
      Lp ℂ ⊤ (angularFrequencyMeasure d)) : Ambient d → ℂ)
      =ᵐ[angularFrequencyMeasure d] D.correctedNormalizedRaw l γ a z := by
  filter_upwards [Lp.coeFn_smul (a:ℂ)⁻¹ (D.correctedLp hl γ D.base_memLp_top z),
    MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ D.base_memLp_top z)]
      with ξ hs hQ
  change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hQ
  rw [hs,Pi.smul_apply,hQ,congrFun (D.correctedExtension_eq hz l γ) ξ]
  rfl

lemma correctedNormalizedRaw_slit {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) (ξ : Ambient d) :
    1-D.correctedNormalizedRaw l γ a z ξ ∈ Complex.slitPlane := by
  rcases D.correctedRaw_disk_strict_sign hl γ₀ hγ₀ hz hu hγ ξ with hzero | hneg
  · simp [correctedNormalizedRaw,hzero]
  · apply Complex.mem_slitPlane_iff.mpr
    right
    have he : (D.correctedNormalizedRaw l γ a z ξ).im=
        a⁻¹*(D.correctedRaw l γ z ξ).im := by
      simp only [correctedNormalizedRaw,← Complex.ofReal_inv,Complex.mul_im,
        Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
    rw [Complex.sub_im,Complex.one_im,zero_sub,neg_ne_zero,he]
    exact (mul_neg_of_pos_of_neg (inv_pos.mpr ha) hneg).ne

/-- Uniform separation on the complete unit ray, including t=0. The
pointwise F₀ bound proves existence only; no dimension-uniform claim is made. -/
lemma correctedNormalizedRaw_ray_separation {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (ξ : Ambient d) :
    D.gammaDiskGap 1 z≤‖1-(t:ℂ)*D.correctedNormalizedRaw l γ a z ξ‖ := by
  have hsign := complex_nonnegative_scale_weighted_sector (div_nonneg ht.1 ha.le)
    (D.correctedRaw_disk_weighted_sector hl γ₀ hγ₀ hz hu hγ ξ)
  have h := complex_weighted_separation (D.gammaDiskSector_pos hu)
    (D.weight_one_le z ξ) (by norm_num : (0:ℝ)<1) hsign
  have he : (t:ℂ)*D.correctedNormalizedRaw l γ a z ξ=
      ((t/a:ℝ):ℂ)*D.correctedRaw l γ z ξ := by
    simp only [correctedNormalizedRaw,Complex.ofReal_div]
    rw [div_eq_mul_inv]
    ring
  rw [he]
  unfold gammaDiskGap
  apply (div_le_iff₀ (D.weightBound_pos z)).mpr
  simp only [Complex.ofReal_one] at h
  exact h.trans (by simpa only [mul_comm] using
    mul_le_mul_of_nonneg_right (D.weight_le_bound z ξ) (norm_nonneg _))

lemma correctedClassicalLogRaw_memLp_top {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    MemLp (D.correctedClassicalLogRaw l γ a z) ⊤ (angularFrequencyMeasure d) :=
  measurableMultiplier_log_memLp _ _ (D.measurable_correctedNormalizedRaw l γ a z)
    ((a:ℂ)⁻¹ • D.correctedLp hl γ D.base_memLp_top z)
    (D.correctedNormalizedRaw_representative hl γ a hz)
    (D.gammaDiskGap_pos (by norm_num) hu)
    (D.correctedNormalizedRaw_ray_separation hl ha γ₀ hγ₀ hz hu hγ)
    (D.correctedNormalizedRaw_slit hl ha γ₀ hγ₀ hz hu hγ)

lemma correctedClassicalLogRaw_integrable {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    Integrable (D.correctedClassicalLogRaw l γ a z) (angularFrequencyMeasure d) := by
  have hbase := integrable_liftedTrialSymbol D.E D.t D.R D.hscale D.e D.he D.r
  let C := (D.gammaDiskGap 1 z)⁻¹*a⁻¹*((1+‖γ‖)*D.boundConstant)
  apply (hbase.const_mul C).mono'
    (D.measurable_correctedClassicalLogRaw l γ a z).aestronglyMeasurable
  apply Eventually.of_forall
  intro ξ
  have hlog := scalar_ray_log_norm_le (D.gammaDiskGap_pos (by norm_num) hu)
    (D.correctedNormalizedRaw_slit hl ha γ₀ hγ₀ hz hu hγ ξ)
    (fun t ht => D.correctedNormalizedRaw_ray_separation hl ha γ₀ hγ₀ hz hu hγ t ht ξ)
  have hraw := D.correctedExtension_norm_bound hl γ z ξ
  rw [congrFun (D.correctedExtension_eq hz l γ) ξ] at hraw
  have hnorm : ‖D.correctedNormalizedRaw l γ a z ξ‖=
      a⁻¹*‖D.correctedRaw l γ z ξ‖ := by
    rw [correctedNormalizedRaw,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg ha.le]
  rw [hnorm] at hlog
  exact hlog.trans (by
    dsimp only [C]
    have hh := mul_le_mul_of_nonneg_left hraw
      (mul_nonneg (inv_nonneg.mpr (D.gammaDiskGap_pos (a := 1) (by norm_num) hu).le)
        (inv_nonneg.mpr ha.le))
    nlinarith only [hh])

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

set_option maxHeartbeats 1600000 in
/-- The classical term in the source G_M is exactly the compressed actual
full-multiplier logarithm, with absolute diagonal summability proved. -/
theorem correctedClassicalLog_trace {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    let T := isometricCompression (domainFourierIsometry hs)
      (principalRayLog ((a:ℂ)⁻¹ • D.correctedMultiplier hl γ z))
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,T (b i)⟫_ℂ)=
      (realVolume Ω:ℂ)*(∫ ξ,D.correctedClassicalLogRaw l γ a z ξ
        ∂angularFrequencyMeasure d) := by
  let F := (D.correctedClassicalLogRaw_memLp_top hl ha γ₀ hγ₀ hz hu hγ).toLp _
  have hF : (F : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      D.correctedClassicalLogRaw l γ a z := MemLp.coeFn_toLp _
  have he := principalRayLog_measurableMultiplier _ _
    (D.measurable_correctedNormalizedRaw l γ a z)
    ((a:ℂ)⁻¹ • D.correctedLp hl γ D.base_memLp_top z)
    (D.correctedNormalizedRaw_representative hl γ a hz)
    (D.gammaDiskGap_pos (by norm_num) hu)
    (D.correctedNormalizedRaw_ray_separation hl ha γ₀ hγ₀ hz hu hγ)
    (D.correctedNormalizedRaw_slit hl ha γ₀ hγ₀ hz hu hγ) F hF
  rw [boundedMultiplier_complex_smul] at he
  dsimp only [correctedMultiplier]
  rw [he]
  exact measurable_complex_compression_trace hs _
    (D.correctedClassicalLogRaw_integrable hl ha γ₀ hγ₀ hz hu hγ) F hF b

variable {κ : Type*}
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
set_option maxHeartbeats 1600000 in
/-- Both log terms have absolutely summable diagonals. The original
G_M trace equals the quantum log trace minus the classical integral.
This is not a nonnormal spectral trace or a real boundary count theorem. -/
theorem correctedPrincipalLogTrace_eq_quantum_sub_classical {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    let T := principalRayLog ((a:ℂ)⁻¹ • D.correctedCompression hs hl γ z)
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    D.correctedPrincipalLogTrace hs b hl γ a z=
      (∑' i,⟪b i,T (b i)⟫_ℂ)-
        (realVolume Ω:ℂ)*(∫ ξ,D.correctedClassicalLogRaw l γ a z ξ
          ∂angularFrequencyMeasure d) := by
  let T := principalRayLog ((a:ℂ)⁻¹ • D.correctedCompression hs hl γ z)
  let C := isometricCompression (domainFourierIsometry hs)
    (principalRayLog ((a:ℂ)⁻¹ • D.correctedMultiplier hl γ z))
  have hc := D.correctedClassicalLog_trace hs b hl ha γ₀ hγ₀ hz hu hγ
  dsimp only at hc
  have hr := D.correctedPrincipalLogTrace_ray_identity hs b c hl ha γ₀ hγ₀ hz hu hγ
  have hd (i : ι) :
      ⟪b i,D.correctedPrincipalLog hs hl γ a z (b i)⟫_ℂ=
        ⟪b i,T (b i)⟫_ℂ-⟪b i,C (b i)⟫_ℂ := by
    rw [correctedPrincipalLog,relativePrincipalRayLog,sub_apply,inner_sub_right]
    rfl
  have hqs : Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) := by
    apply (hr.1.add hc.1).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [eq_add_of_sub_eq (hd i).symm]
    exact norm_add_le _ _
  refine ⟨hqs,?_⟩
  change (∑' i,⟪b i,D.correctedPrincipalLog hs hl γ a z (b i)⟫_ℂ)=_
  simp_rw [hd]
  rw [hqs.of_norm.tsum_sub hc.1.of_norm,hc.2]

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Primary quantum logarithm and its trace-class factors

The original corrected multiplier supplies every integrability,
boundedness and ray inverse premise. No spectral trace or counting
estimate is assumed. This is the quantum operator on L²(Ω), not
the Dirichlet Laplacian or the radial compressed operator.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

lemma correctedRaw_integrable {l : ℝ} (hl : 0<l) (γ : ℂ)
    {z : ℂ} (hz : z ∈ primaryStrip n) :
    Integrable (D.correctedRaw l γ z) (angularFrequencyMeasure d) := by
  apply ((integrable_liftedTrialSymbol D.E D.t D.R D.hscale D.e D.he D.r).const_mul
    ((1+‖γ‖)*D.boundConstant)).mono'
      (D.measurable_correctedRaw l γ z).aestronglyMeasurable
  apply Eventually.of_forall
  intro ξ
  have h := D.correctedExtension_norm_bound hl γ z ξ
  rw [congrFun (D.correctedExtension_eq hz l γ) ξ] at h
  exact h

def quantumTraceRoot {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ}
    (hz : z ∈ primaryStrip n) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  (complexSymbolRoot_memLp_two _ (D.correctedRaw l γ z)
    (D.measurable_correctedRaw l γ z) (D.correctedRaw_integrable hl γ hz)).toLp _

def quantumTraceRemainder {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ}
    (hz : z ∈ primaryStrip n) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  (complexSymbolRemainder_memLp_two _ (D.correctedRaw l γ z)
    (D.measurable_correctedRaw l γ z) (D.correctedRaw_integrable hl γ hz)).toLp _

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def quantumTraceLeft {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ}
    (hz : z ∈ primaryStrip n) : ℓ²(κ,ComplexDomainL2 Ω) :=
  weightedDomainFourierLeftColumns Ω b c (D.quantumTraceRoot hl γ hz)

def quantumTraceRight {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ}
    (hz : z ∈ primaryStrip n) : ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d)) :=
  weightedDomainFourierColumns Ω b (D.quantumTraceRemainder hl γ hz)

set_option maxHeartbeats 1600000 in
theorem correctedCompression_HS_factor {l : ℝ} (hl : 0<l) (γ : ℂ)
    {z : ℂ} (hz : z ∈ primaryStrip n) :
    D.correctedCompression hs hl γ z=
      (columnOperator c (D.quantumTraceLeft b c hl γ hz)).comp
        (columnOperator b (D.quantumTraceRight b hl γ hz)) ∧
    ‖D.quantumTraceLeft b c hl γ hz‖*‖D.quantumTraceRight b hl γ hz‖=
      realVolume Ω*(∫ ξ,‖D.correctedRaw l γ z ξ‖ ∂angularFrequencyMeasure d) := by
  have hQ : (D.correctedLp hl γ D.base_memLp_top z : Ambient d → ℂ)
      =ᵐ[angularFrequencyMeasure d] D.correctedRaw l γ z := by
    filter_upwards [MemLp.coeFn_toLp
      (D.correctedExtension_memLp hl γ D.base_memLp_top z)] with ξ hξ
    change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hξ
    rw [hξ,congrFun (D.correctedExtension_eq hz l γ) ξ]
  exact measurableComplexCompression_HS_factor hs b c (D.correctedRaw l γ z)
    (D.measurable_correctedRaw l γ z) (D.correctedRaw_integrable hl γ hz)
    (D.amplitudeBound γ) (D.correctedRaw_norm_le_bound hl γ hz)
    (D.correctedLp hl γ D.base_memLp_top z) hQ

def quantumPrincipalLogTrace {l : ℝ} (hl : 0<l) (γ : ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  ∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ • D.correctedCompression hs hl γ z) (b i)⟫_ℂ

def quantumLogRight {l : ℝ} (hl : 0<l) (γ : ℂ) (a : ℝ)
    {z : ℂ} (hz : z ∈ primaryStrip n) :
    ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d)) :=
  principalRayHSRight b (D.quantumTraceRight b hl γ hz)
    (D.correctedCompression hs hl γ z) a

set_option maxHeartbeats 1600000 in
theorem quantumPrincipalLog_HS_factor {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    principalRayLog ((a:ℂ)⁻¹ • D.correctedCompression hs hl γ z)=
      (columnOperator c (D.quantumTraceLeft b c hl γ hz)).comp
        (columnOperator b (D.quantumLogRight hs b hl γ a hz)) :=
  principalRayLog_HS_factor b c _ _ _ _
    (D.correctedCompression_HS_factor hs b c hl γ hz).1
    (D.correctedPrincipalLog_ray_regular hs b hl ha γ₀ hγ₀ hz hu hγ).2

set_option maxHeartbeats 1600000 in
theorem quantumPrincipalLogTrace_HS_identity {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    Summable (fun i =>
      ‖⟪b i,principalRayLog ((a:ℂ)⁻¹ • D.correctedCompression hs hl γ z) (b i)⟫_ℂ‖) ∧
    D.quantumPrincipalLogTrace hs b hl γ a z=
      hsRectangularTrace b c (D.quantumTraceLeft b c hl γ hz)
        (D.quantumLogRight hs b hl γ a hz) :=
  principalRayLog_trace_HS_identity b c _ _ _ _
    (D.correctedCompression_HS_factor hs b c hl γ hz).1
    (D.correctedPrincipalLog_ray_regular hs b hl ha γ₀ hγ₀ hz hu hγ).2

include c in
set_option maxHeartbeats 1600000 in
theorem quantumPrincipalLogTrace_basis_independent {ι' : Type*}
    (b' : HilbertBasis ι' ℂ (ComplexDomainL2 Ω))
    {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    D.quantumPrincipalLogTrace hs b hl γ a z=
      ∑' i,⟪b' i,principalRayLog ((a:ℂ)⁻¹ • D.correctedCompression hs hl γ z) (b' i)⟫_ℂ :=
  principalRayLog_trace_basis_independent b c b' _ _ _ _
    (D.correctedCompression_HS_factor hs b c hl γ hz).1
    (D.correctedPrincipalLog_ray_regular hs b hl ha γ₀ hγ₀ hz hu hγ).2

set_option maxHeartbeats 1600000 in
/-- Consume the HS trace identity in the original relative trace. -/
theorem correctedPrincipalLogTrace_eq_HS_sub_classical {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    D.correctedPrincipalLogTrace hs b hl γ a z=
      hsRectangularTrace b c (D.quantumTraceLeft b c hl γ hz)
        (D.quantumLogRight hs b hl γ a hz)-
      (realVolume Ω:ℂ)*(∫ ξ,D.correctedClassicalLogRaw l γ a z ξ
        ∂angularFrequencyMeasure d) := by
  have h := (D.correctedPrincipalLogTrace_eq_quantum_sub_classical
    hs b c hl ha γ₀ hγ₀ hz hu hγ).2
  change D.correctedPrincipalLogTrace hs b hl γ a z=
    D.quantumPrincipalLogTrace hs b hl γ a z-_ at h
  rw [(D.quantumPrincipalLogTrace_HS_identity hs b c hl ha γ₀ hγ₀ hz hu hγ).2] at h
  exact h

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## A fixed majorant HS factor of the primary compression

The left factor is the square root of the unshifted positive
lifted symbol. The right factor is the original corrected symbol
divided by that square root. It is holomorphic on the two-sided strip.
These are factors of the original operator, not substitute modes.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Metric Set
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def baseRootRaw (ξ : Ambient d) : ℂ :=
  (Real.sqrt (liftedTrialSymbol D.E D.t D.R D.e D.r ξ):ℝ)

lemma measurable_baseRootRaw : Measurable D.baseRootRaw :=
  Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
    (measurable_liftedTrialSymbol D.E D.t D.R D.e D.r))

lemma baseRootRaw_norm (ξ : Ambient d) :
    ‖D.baseRootRaw ξ‖=Real.sqrt (liftedTrialSymbol D.E D.t D.R D.e D.r ξ) := by
  rw [baseRootRaw,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma baseRootRaw_norm_sq (ξ : Ambient d) :
    ‖D.baseRootRaw ξ‖^2=liftedTrialSymbol D.E D.t D.R D.e D.r ξ := by
  rw [D.baseRootRaw_norm,Real.sq_sqrt (liftedTrialSymbol_pos _ _ _ _ _ _).le]

lemma baseRootRaw_ne_zero (ξ : Ambient d) : D.baseRootRaw ξ≠0 :=
  Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (liftedTrialSymbol_pos _ _ _ _ _ _)).ne'

lemma baseRootRaw_memLp_two : MemLp D.baseRootRaw 2 (angularFrequencyMeasure d) := by
  apply (memLp_two_iff_integrable_sq_norm D.measurable_baseRootRaw.aestronglyMeasurable).mpr
  change Integrable (fun ξ => ‖D.baseRootRaw ξ‖^2) (angularFrequencyMeasure d)
  simpa only [D.baseRootRaw_norm_sq] using
    integrable_liftedTrialSymbol D.E D.t D.R D.hscale D.e D.he D.r

lemma baseRootRaw_memLp_top : MemLp D.baseRootRaw ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound D.measurable_baseRootRaw.aestronglyMeasurable
    (Real.sqrt (HighDimPolya.profile (D.t+2*|D.E|)+HighDimPolya.profile D.t+|D.E|))
  exact Eventually.of_forall (fun ξ => by
    rw [D.baseRootRaw_norm]
    exact Real.sqrt_le_sqrt (liftedTrialSymbol_bound D.E D.t D.R D.e D.r ξ))

def baseRootLp : Lp ℂ 2 (angularFrequencyMeasure d) := D.baseRootRaw_memLp_two.toLp _

def fixedRemainderRaw (l : ℝ) (γ z : ℂ) (ξ : Ambient d) : ℂ :=
  D.correctedExtension l γ z ξ/D.baseRootRaw ξ

lemma measurable_fixedRemainderRaw (l : ℝ) (γ z : ℂ) :
    Measurable (D.fixedRemainderRaw l γ z) :=
  (D.measurable_correctedRaw l γ (primaryClip n z)).div D.measurable_baseRootRaw

lemma fixedRemainderRaw_norm_le {l : ℝ} (hl : 0<l) (γ z : ℂ) (ξ : Ambient d) :
    ‖D.fixedRemainderRaw l γ z ξ‖≤((1+‖γ‖)*D.boundConstant)*‖D.baseRootRaw ξ‖ := by
  rw [fixedRemainderRaw,norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr (D.baseRootRaw_ne_zero ξ))).mpr
  calc
    _ ≤ ((1+‖γ‖)*D.boundConstant)*liftedTrialSymbol D.E D.t D.R D.e D.r ξ :=
      D.correctedExtension_norm_bound hl γ z ξ
    _ = _ := by rw [← D.baseRootRaw_norm_sq]; ring

lemma fixedRemainderRaw_memLp {l : ℝ} (hl : 0<l) (γ : ℂ) {p : ℝ≥0∞}
    (hp : MemLp D.baseRootRaw p (angularFrequencyMeasure d)) (z : ℂ) :
    MemLp (D.fixedRemainderRaw l γ z) p (angularFrequencyMeasure d) :=
  hp.of_le_mul (D.measurable_fixedRemainderRaw l γ z).aestronglyMeasurable
    (Eventually.of_forall (D.fixedRemainderRaw_norm_le hl γ z))

def fixedRemainderLp {l : ℝ} (hl : 0<l) (γ : ℂ) {p : ℝ≥0∞}
    (hp : MemLp D.baseRootRaw p (angularFrequencyMeasure d)) (z : ℂ) :
    Lp ℂ p (angularFrequencyMeasure d) :=
  (D.fixedRemainderRaw_memLp hl γ hp z).toLp _

lemma fixedRemainderRaw_hasDerivAt {l : ℝ} (hl : 0<l) (γ : ℂ)
    {ξ : Ambient d} {z : ℂ} (hz : z ∈ primaryStrip n) :
    HasDerivAt (fun w => D.fixedRemainderRaw l γ w ξ)
      (D.correctedSlope l γ z ξ/D.baseRootRaw ξ) z :=
  (D.correctedExtension_hasDerivAt hl γ hz).div_const _

set_option maxHeartbeats 1000000 in
theorem fixedRemainderLp_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ)
    {p : ℝ≥0∞} [Fact (1≤p)]
    (hp : MemLp D.baseRootRaw p (angularFrequencyMeasure d)) :
    DifferentiableOn ℂ (D.fixedRemainderLp hl γ hp) (primaryStrip n) := by
  intro z hz
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (primaryStrip_isOpen n) z hz
  have hR : 0<ε/4 := by positivity
  have hball' : ball z (4*(ε/4))⊆primaryStrip n := by
    rw [show 4*(ε/4)=ε by ring]
    exact hball
  let C := (1+‖γ‖)*D.boundConstant
  let G (ξ : Ambient d) : ℂ := (C:ℂ)*D.baseRootRaw ξ
  have hG : MemLp G p (angularFrequencyMeasure d) := hp.const_mul _
  have hb (w : ℂ) (ξ : Ambient d) (_ : w ∈ ball z (4*(ε/4))) :
      ‖D.fixedRemainderRaw l γ w ξ‖≤‖G ξ‖ := by
    have hc : 0<C := by dsimp [C,boundConstant]; positivity
    simpa only [G,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc] using
      D.fixedRemainderRaw_norm_le hl γ w ξ
  exact (complex_lp_differentiableAt_of_local_bound (angularFrequencyMeasure d)
    (D.fixedRemainderRaw l γ) (fun ξ => D.correctedSlope l γ z ξ/D.baseRootRaw ξ)
    G (D.fixedRemainderLp hl γ hp) z hR (fun _ => MemLp.coeFn_toLp _) hG
    ((D.measurable_correctedSlope l γ z).div D.measurable_baseRootRaw).aestronglyMeasurable
    (fun ξ w hw => (D.fixedRemainderRaw_hasDerivAt hl γ (hball' hw)).differentiableAt.differentiableWithinAt)
    (fun _ => D.fixedRemainderRaw_hasDerivAt hl γ hz) hb).differentiableWithinAt

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def fixedTraceLeft : ℓ²(κ,ComplexDomainL2 Ω) :=
  weightedDomainFourierLeftColumns Ω b c D.baseRootLp

def fixedTraceRight {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d)) :=
  weightedDomainFourierColumns Ω b (D.fixedRemainderLp hl γ D.baseRootRaw_memLp_two z)

theorem fixedTraceRight_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ) :
    DifferentiableOn ℂ (D.fixedTraceRight b hl γ) (primaryStrip n) := by
  change DifferentiableOn ℂ (fun z =>
    weightedDomainFourierColumns Ω b (D.fixedRemainderLp hl γ D.baseRootRaw_memLp_two z)) _
  intro z hz
  exact (weightedDomainFourierColumnMap Ω b).differentiableAt.comp_differentiableWithinAt
    z (D.fixedRemainderLp_holomorphic hl γ D.baseRootRaw_memLp_two z hz)

set_option maxHeartbeats 1600000 in
/-- The factorization is for the corrected compression; the
fixed left factor is independent of both complex parameters. -/
theorem correctedCompression_fixed_HS_factor {l : ℝ} (hl : 0<l) (γ : ℂ)
    {z : ℂ} :
    D.correctedCompression hs hl γ z=
      (columnOperator c (D.fixedTraceLeft b c)).comp
        (columnOperator b (D.fixedTraceRight b hl γ z)) := by
  let r := D.baseRootLp
  let s := D.fixedRemainderLp hl γ D.baseRootRaw_memLp_two z
  let R := D.baseRootRaw_memLp_top.toLp D.baseRootRaw
  let S := (D.fixedRemainderRaw_memLp hl γ D.baseRootRaw_memLp_top z).toLp _
  have hr : (r : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] D.baseRootRaw :=
    MemLp.coeFn_toLp _
  have hs' : (s : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] D.fixedRemainderRaw l γ z :=
    MemLp.coeFn_toLp _
  have hR : (R : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] D.baseRootRaw :=
    MemLp.coeFn_toLp _
  have hS : (S : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] D.fixedRemainderRaw l γ z :=
    MemLp.coeFn_toLp _
  have hprod : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      D.correctedLp hl γ D.base_memLp_top z ξ=R ξ*S ξ := by
    filter_upwards [MemLp.coeFn_toLp
      (D.correctedExtension_memLp hl γ D.base_memLp_top z),hR,hS] with ξ hq hr hs
    change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hq
    rw [hq,hr,hs,fixedRemainderRaw,mul_div_cancel₀ _ (D.baseRootRaw_ne_zero ξ)]
  exact domainMultiplierCompression_column_factor hs b c r s R S _
    (hr.trans hR.symm) (hs'.trans hS.symm) hprod

theorem fixedTraceLeft_norm_sq :
    ‖D.fixedTraceLeft b c‖^2=realVolume Ω*
      (∫ ξ,liftedTrialSymbol D.E D.t D.R D.e D.r ξ ∂angularFrequencyMeasure d) := by
  have hn : ‖D.baseRootLp‖^2=
      ∫ ξ,liftedTrialSymbol D.E D.t D.R D.e D.r ξ ∂angularFrequencyMeasure d := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,
      ← integral_re (L2.integrable_inner D.baseRootLp D.baseRootLp)]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp D.baseRootRaw_memLp_two] with ξ hξ
    change D.baseRootLp ξ=D.baseRootRaw ξ at hξ
    simp only [inner_self_eq_norm_sq (𝕜 := ℂ),hξ,D.baseRootRaw_norm_sq]
  rw [fixedTraceLeft,weightedDomainFourierLeftColumns_norm,mul_pow,
    Real.sq_sqrt (show 0≤realVolume Ω from ENNReal.toReal_nonneg),hn]

theorem fixedTraceRight_norm_le {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    ‖D.fixedTraceRight b hl γ z‖≤((1+‖γ‖)*D.boundConstant)*‖D.fixedTraceLeft b c‖ := by
  have hn : ‖D.fixedRemainderLp hl γ D.baseRootRaw_memLp_two z‖≤
      ((1+‖γ‖)*D.boundConstant)*‖D.baseRootLp‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [MemLp.coeFn_toLp
      (D.fixedRemainderRaw_memLp hl γ D.baseRootRaw_memLp_two z),
      MemLp.coeFn_toLp D.baseRootRaw_memLp_two] with ξ hs hr
    change D.fixedRemainderLp hl γ D.baseRootRaw_memLp_two z ξ=
      D.fixedRemainderRaw l γ z ξ at hs
    change D.baseRootLp ξ=D.baseRootRaw ξ at hr
    rw [hs,hr]
    exact D.fixedRemainderRaw_norm_le hl γ z ξ
  rw [fixedTraceRight,weightedDomainFourierColumns_norm,fixedTraceLeft,
    weightedDomainFourierLeftColumns_norm]
  calc
    _ ≤ Real.sqrt (realVolume Ω)*(((1+‖γ‖)*D.boundConstant)*‖D.baseRootLp‖) :=
      mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)
    _ = _ := by ring

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Principal log trace and the spectral-level integral

The reciprocal change of variables is proved on the open unit
interval, with its exact Jacobian. Positive resolvents and HS
factors establish continuity and integrability before the trace bound
is used. The level `a` is independent of the correction level `l`.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

lemma reciprocalRay_image {a : ℝ} (ha : 0<a) :
    (fun t : ℝ => a/t) '' Ioo (0:ℝ) 1=Ioi a := by
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (lt_div_iff₀ ht.1).mpr (by nlinarith [mul_pos ha (sub_pos.mpr ht.2)])
  · intro hs
    have hspos : 0<s := ha.trans hs
    refine ⟨a/s,⟨div_pos ha hspos,(div_lt_one hspos).mpr hs⟩,?_⟩
    field_simp

lemma reciprocalRay_hasDerivWithinAt {a : ℝ} {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (fun t : ℝ => a/t) (-a/t^2) (Ioo (0:ℝ) 1) t := by
  convert ((hasDerivAt_inv ht.1.ne').const_mul a).hasDerivWithinAt using 1
  · funext s
    simp only [div_eq_mul_inv]
  · simp only [div_eq_mul_inv,mul_neg,neg_mul]

lemma reciprocalRay_injOn {a : ℝ} (ha : 0<a) :
    InjOn (fun t : ℝ => a/t) (Ioo (0:ℝ) 1) := by
  intro x hx y hy h
  have he := (div_eq_div_iff hx.1.ne' hy.1.ne').mp h
  nlinarith

/-- A change of variables for the Lebesgue integral. -/
theorem spectralIntegral_eq_reciprocalRay {a : ℝ} (ha : 0<a) (g : ℝ → ℂ) :
    (∫ s in Ioi a,g s)=∫ t in Ioo (0:ℝ) 1,(a/t^2) • g (a/t) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t ht => reciprocalRay_hasDerivWithinAt (a := a) ht) (reciprocalRay_injOn ha) g
  rw [reciprocalRay_image ha] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg t)),
    neg_div,neg_neg]

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
omit [Countable κ] in
/-- Exact identity for the trace of the two operator logarithms,
with the manuscript’s normalization at spectral infinity. -/
theorem correctedPrincipalLogTrace_spectral_identity {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    D.correctedPrincipalLogTrace hs b hl γ a z=
      -(∫ s in Ioi a,D.correctedRelativeTrace hs b hl γ (s:ℂ) z) := by
  rw [(D.correctedPrincipalLogTrace_ray_identity hs b c hl ha γ₀ hγ₀ hz hu hγ).2,
    spectralIntegral_eq_reciprocalRay ha]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    integral_Ioc_eq_integral_Ioo,← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by
    change -((a/t^2:ℝ):ℂ)*_= -((a/t^2) • _)
    rw [Complex.real_smul,neg_mul])

include c in
omit [Countable κ] in
theorem correctedRelativeTrace_level_continuousOn {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    ContinuousOn (fun s : ℝ => D.correctedRelativeTrace hs b hl γ (s:ℂ) z) (Ioi (0:ℝ)) := by
  let U := domainFourierIsometry hs
  let M := D.correctedMultiplier hl γ z
  let X := D.correctedOffLeftColumns hs b c hl γ z
  let Y := D.correctedOffRightColumns hs b hl γ z
  have hX : hilbertSchmidtEnergy (compressionOffDiagonal U (adjoint M)) b<⊤ := by
    rw [← hilbertSchmidtEnergy_adjoint _ b c,
      ← D.correctedOffLeftColumns_operator hs b c hl γ z]
    exact columnOperator_rectangular_HS c X
  have hY : hilbertSchmidtEnergy (compressionOffDiagonal U M) b<⊤ := by
    rw [← D.correctedOffRightColumns_operator hs b hl γ z]
    exact columnOperator_rectangular_HS b Y
  have hc := (relativeCompressionResolventTrace_holomorphic U M b c hX hY).continuousOn
  exact hc.comp Complex.continuous_ofReal.continuousOn (fun s hs' =>
    ⟨D.correctedMultiplier_disk_resolvent hl hs' γ₀ hγ₀ hz hu hγ,
      D.correctedCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hγ
        (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp)⟩)

include c in
theorem correctedRelativeTrace_level_integrableOn {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    IntegrableOn (fun s : ℝ => D.correctedRelativeTrace hs b hl γ (s:ℂ) z) (Ioi a) := by
  have h3 : IntegrableOn (fun s : ℝ => s⁻¹^3) (Ioi a) := by
    simpa only [Real.rpow_neg_ofNat,zpow_neg,zpow_ofNat,inv_pow] using
      integrableOn_Ioi_rpow_of_lt (a := -(3:ℝ)) (by norm_num) ha
  have h4 : IntegrableOn (fun s : ℝ => s⁻¹^4) (Ioi a) := by
    simpa only [Real.rpow_neg_ofNat,zpow_neg,zpow_ofNat,inv_pow] using
      integrableOn_Ioi_rpow_of_lt (a := -(4:ℝ)) (by norm_num) ha
  let B := (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
    (D.weightedKernel (Ω := Ω) hl γ z).toReal
  have hi : IntegrableOn (fun s : ℝ => B*(s⁻¹^3+s⁻¹^4)) (Ioi a) := (h3.add h4).const_mul B
  apply hi.mono'
    (((D.correctedRelativeTrace_level_continuousOn hs b c hl γ₀ hγ₀ hz hu hγ).mono
      (Ioi_subset_Ioi ha.le)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
  exact (D.correctedRelativeTrace_disk_weighted_kernel_power_bound hs b c hl
    (ha.trans hs') γ₀ hγ₀ hz hu hγ).trans_eq (by dsimp only [B]; ring)

include c in
/-- The log trace bound is obtained by integrating the proved relative
resolvent bound, retaining the exact powers of the independent level. -/
theorem correctedPrincipalLogTrace_weighted_bound {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    ‖D.correctedPrincipalLogTrace hs b hl γ a z‖≤
      (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
        (a⁻¹^2/2+a⁻¹^3/3)*(D.weightedKernel (Ω := Ω) hl γ z).toReal := by
  let B := (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
    (D.weightedKernel (Ω := Ω) hl γ z).toReal
  have h3 : IntegrableOn (fun s : ℝ => s⁻¹^3) (Ioi a) := by
    simpa only [Real.rpow_neg_ofNat,zpow_neg,zpow_ofNat,inv_pow] using
      integrableOn_Ioi_rpow_of_lt (a := -(3:ℝ)) (by norm_num) ha
  have h4 : IntegrableOn (fun s : ℝ => s⁻¹^4) (Ioi a) := by
    simpa only [Real.rpow_neg_ofNat,zpow_neg,zpow_ofNat,inv_pow] using
      integrableOn_Ioi_rpow_of_lt (a := -(4:ℝ)) (by norm_num) ha
  have hv3 : (∫ s in Ioi a,s⁻¹^3)=a⁻¹^2/2 := by
    convert integral_Ioi_rpow_of_lt (a := -(3:ℝ)) (by norm_num) ha using 1 <;>
      norm_num [Real.rpow_neg,Real.rpow_natCast,inv_pow]
  have hv4 : (∫ s in Ioi a,s⁻¹^4)=a⁻¹^3/3 := by
    convert integral_Ioi_rpow_of_lt (a := -(4:ℝ)) (by norm_num) ha using 1 <;>
      norm_num [Real.rpow_neg,Real.rpow_natCast,inv_pow]
  rw [D.correctedPrincipalLogTrace_spectral_identity hs b c hl ha γ₀ hγ₀ hz hu hγ,norm_neg]
  have hb : ∀ᵐ (s : ℝ) ∂(volume.restrict (Ioi a)),
      ‖D.correctedRelativeTrace hs b hl γ (s:ℂ) z‖≤B*(s⁻¹^3+s⁻¹^4) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
    exact (D.correctedRelativeTrace_disk_weighted_kernel_power_bound hs b c hl
      (ha.trans hs') γ₀ hγ₀ hz hu hγ).trans_eq (by dsimp only [B]; ring)
  have h := norm_integral_le_of_norm_le ((h3.add h4).const_mul B) hb
  rw [integral_const_mul] at h
  simp only [Pi.add_apply] at h
  rw [integral_add h3 h4,hv3,hv4] at h
  exact h.trans_eq (by dsimp only [B]; ring)

include c in
/-- Differentiation in the independent spectral level gives the exact
relative resolvent trace. The correction level `l` stays fixed. -/
theorem correctedPrincipalLogTrace_level_hasDerivAt {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    HasDerivAt (fun a' : ℝ => D.correctedPrincipalLogTrace hs b hl γ a' z)
      (D.correctedRelativeTrace hs b hl γ (a:ℂ) z) a := by
  let g (s : ℝ) := D.correctedRelativeTrace hs b hl γ (s:ℂ) z
  have hc : ContinuousOn g (Ioi (0:ℝ)) :=
    D.correctedRelativeTrace_level_continuousOn hs b c hl γ₀ hγ₀ hz hu hγ
  have hca : ContinuousAt g a := (hc a ha).continuousAt (isOpen_Ioi.mem_nhds ha)
  have hm : StronglyMeasurableAtFilter g (𝓝 a) := by
    rw [← nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds ha)]
    exact hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi a
  have hcc : ContinuousOn g (Icc (a/2) a) := hc.mono (fun s hs' => by
    exact lt_of_lt_of_le (by positivity : 0<a/2) hs'.1)
  have hi : IntervalIntegrable g volume (a/2) a :=
    hcc.intervalIntegrable_of_Icc (by linarith)
  have hp := intervalIntegral.integral_hasDerivAt_right hi hm hca
  have hbase : IntegrableOn g (Ioi (a/2)) :=
    D.correctedRelativeTrace_level_integrableOn hs b c hl (by positivity) γ₀ hγ₀ hz hu hγ
  have hd : HasDerivAt (fun a' : ℝ => -(∫ s in Ioi (a/2),g s)+∫ s in (a/2)..a',g s)
      (g a) a := by
    simpa only [Pi.add_def,zero_add] using
      (hasDerivAt_const a (-(∫ s in Ioi (a/2),g s))).add hp
  have he : (fun a' : ℝ => D.correctedPrincipalLogTrace hs b hl γ a' z)=ᶠ[𝓝 a]
      (fun a' : ℝ => -(∫ s in Ioi (a/2),g s)+∫ s in (a/2)..a',g s) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with a' ha'
    rw [D.correctedPrincipalLogTrace_spectral_identity hs b c hl ha' γ₀ hγ₀ hz hu hγ]
    change -(∫ s in Ioi a',g s)=_
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hbase
      (D.correctedRelativeTrace_level_integrableOn hs b c hl ha' γ₀ hγ₀ hz hu hγ)]
    abel
  exact hd.congr_of_eventuallyEq he

include c in
theorem correctedPrincipalLogTrace_level_derivative_bound {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    ‖deriv (fun a' : ℝ => D.correctedPrincipalLogTrace hs b hl γ a' z) a‖≤
      (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*(a⁻¹^3+a⁻¹^4)*
        (D.weightedKernel (Ω := Ω) hl γ z).toReal := by
  rw [(D.correctedPrincipalLogTrace_level_hasDerivAt hs b c hl ha γ₀ hγ₀ hz hu hγ).deriv]
  exact D.correctedRelativeTrace_disk_weighted_kernel_power_bound hs b c hl ha γ₀ hγ₀ hz hu hγ

end PrimaryProfileData
end HighDimPolya

end
end
