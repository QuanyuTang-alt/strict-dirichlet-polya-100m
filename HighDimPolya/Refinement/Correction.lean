/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Refinement.Profile
import Mathlib.Tactic

/-! # Corrected symbols and momentum bounds -/

/-! ## The rational correction in (gamma)

The parameter lambda is real and positive. All half-plane bounds
are proved for the rational function, including at its zero
lambda. No trace or counting comparison is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def rationalCorrection (l : ℝ) (z : ℂ) : ℂ :=
  z/(1+z)*((z-(l:ℂ))/(z+(l:ℂ)))^2

def rationalCorrectionSlope (l : ℝ) (z : ℂ) : ℂ :=
  (1/(1+z)^2)*((z-(l:ℂ))/(z+(l:ℂ)))^2+
    (z/(1+z))*(2*((z-(l:ℂ))/(z+(l:ℂ)))*(2*(l:ℂ)/(z+(l:ℂ))^2))

def realRationalCorrection (l q : ℝ) : ℝ :=
  q/(1+q)*((q-l)/(q+l))^2

lemma rationalCorrection_ofReal (l q : ℝ) :
    rationalCorrection l (q:ℂ)=(realRationalCorrection l q:ℂ) := by
  unfold rationalCorrection realRationalCorrection
  push_cast
  rfl

lemma halfPlane_add_ne_zero {z : ℂ} {a : ℝ} (hz : 0 ≤ z.re) (ha : 0<a) :
    z+(a:ℂ)≠0 := by
  intro h
  have := congrArg Complex.re h
  simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at this
  linarith

lemma halfPlane_real_le_norm_add {z : ℂ} {a : ℝ}
    (hz : 0 ≤ z.re) (_ha : 0 ≤ a) : a≤‖z+(a:ℂ)‖ := by
  have h := Complex.re_le_norm (z+(a:ℂ))
  simp only [Complex.add_re,Complex.ofReal_re] at h
  linarith

lemma halfPlane_norm_le_norm_add {z : ℂ} {a : ℝ}
    (hz : 0 ≤ z.re) (ha : 0 ≤ a) : ‖z‖≤‖z+(a:ℂ)‖ := by
  have hs : ‖z+(a:ℂ)‖^2=‖z‖^2+2*a*z.re+a^2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
    ring
  nlinarith [norm_nonneg z,norm_nonneg (z+(a:ℂ)),mul_nonneg ha hz]

lemma halfPlane_norm_sub_le_norm_add {z : ℂ} {a : ℝ}
    (hz : 0 ≤ z.re) (ha : 0 ≤ a) : ‖z-(a:ℂ)‖≤‖z+(a:ℂ)‖ := by
  have hs : ‖z+(a:ℂ)‖^2-‖z-(a:ℂ)‖^2=4*a*z.re := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,add_zero,sub_zero]
    ring
  nlinarith [norm_nonneg (z-(a:ℂ)),norm_nonneg (z+(a:ℂ)),mul_nonneg ha hz]

lemma rationalCorrection_ratio_norm_le_one {l : ℝ} {z : ℂ}
    (hl : 0<l) (hz : 0 ≤ z.re) :
    ‖(z-(l:ℂ))/(z+(l:ℂ))‖≤1 := by
  rw [norm_div]
  exact (div_le_one (norm_pos_iff.mpr (halfPlane_add_ne_zero hz hl))).mpr
    (halfPlane_norm_sub_le_norm_add hz hl.le)

theorem rationalCorrection_norm_le {l : ℝ} {z : ℂ}
    (hl : 0<l) (hz : 0 ≤ z.re) :
    ‖rationalCorrection l z‖ ≤ min 1 ‖z‖ := by
  have hden : 0<‖1+z‖ := by
    rw [add_comm]
    exact norm_pos_iff.mpr (halfPlane_add_ne_zero hz (by norm_num : (0:ℝ)<1))
  have hden1 : 1≤‖1+z‖ := by
    simpa only [add_comm,Complex.ofReal_one] using
      halfPlane_real_le_norm_add hz (by norm_num : (0:ℝ)≤1)
  have hf1 : ‖z/(1+z)‖≤1 := by
    rw [norm_div]
    apply (div_le_one hden).mpr
    simpa only [add_comm,Complex.ofReal_one] using
      halfPlane_norm_le_norm_add hz (by norm_num : (0:ℝ)≤1)
  have hfz : ‖z/(1+z)‖≤‖z‖ := by
    rw [norm_div]
    exact div_le_self (norm_nonneg _) hden1
  have hg := rationalCorrection_ratio_norm_le_one hl hz
  have hg2 : ‖(z-(l:ℂ))/(z+(l:ℂ))‖^2≤1 := by
    nlinarith [norm_nonneg ((z-(l:ℂ))/(z+(l:ℂ)))]
  rw [rationalCorrection,norm_mul,norm_pow]
  have hm := mul_le_mul_of_nonneg_left hg2 (norm_nonneg (z/(1+z)))
  simp only [mul_one] at hm
  exact le_min (hm.trans hf1) (hm.trans hfz)

lemma hasDerivAt_rationalCorrection {l : ℝ} {z : ℂ}
    (hl : 0<l) (hz : 0 ≤ z.re) :
    HasDerivAt (rationalCorrection l) (rationalCorrectionSlope l z) z := by
  have hd1 : 1+z≠0 := by
    simpa only [add_comm,Complex.ofReal_one] using
      halfPlane_add_ne_zero hz (by norm_num : (0:ℝ)<1)
  have hdl := halfPlane_add_ne_zero hz hl
  have hf : HasDerivAt (fun w : ℂ => w/(1+w)) (1/(1+z)^2) z := by
    convert (hasDerivAt_id z).div ((hasDerivAt_id z).const_add 1) hd1 using 1
    · funext w
      simp only [Pi.div_apply,id_eq]
    · simp only [one_mul,mul_one]
      congr 1
      ring
  have hg : HasDerivAt (fun w : ℂ => (w-(l:ℂ))/(w+(l:ℂ)))
      (2*(l:ℂ)/(z+(l:ℂ))^2) z := by
    convert ((hasDerivAt_id z).sub_const (l:ℂ)).div
      ((hasDerivAt_id z).add_const (l:ℂ)) hdl using 1
    · funext w
      rfl
    · simp only [one_mul,mul_one]
      congr 1
      ring
  convert hf.mul (hg.pow 2) using 1
  · rfl
  · unfold rationalCorrectionSlope
    simp only [Pi.pow_apply]
    ring

theorem rationalCorrectionSlope_norm_le {l : ℝ} {z : ℂ}
    (hl : 0<l) (hz : 0 ≤ z.re) :
    ‖rationalCorrectionSlope l z‖≤1+4/l := by
  have h1 : 1≤‖1+z‖ := by
    simpa only [add_comm,Complex.ofReal_one] using
      halfPlane_real_le_norm_add hz (by norm_num : (0:ℝ)≤1)
  have hln := halfPlane_real_le_norm_add hz hl.le
  have hf : ‖z/(1+z)‖≤1 := by
    rw [norm_div]
    apply (div_le_one (by linarith : 0<‖1+z‖)).mpr
    simpa only [add_comm,Complex.ofReal_one] using
      halfPlane_norm_le_norm_add hz (by norm_num : (0:ℝ)≤1)
  have hg := rationalCorrection_ratio_norm_le_one hl hz
  have hdf : ‖(1:ℂ)/(1+z)^2‖≤1 := by
    rw [norm_div,norm_one,norm_pow]
    apply (div_le_one (by positivity : 0<‖1+z‖^2)).mpr
    nlinarith
  have hdg : ‖2*(l:ℂ)/(z+(l:ℂ))^2‖≤2/l := by
    rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hl,norm_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos (hl.trans_le hln)) hl).mpr
    nlinarith [sq_nonneg (‖z+(l:ℂ)‖-l)]
  have hg2 : ‖(z-(l:ℂ))/(z+(l:ℂ))‖^2≤1 := by
    nlinarith [norm_nonneg ((z-(l:ℂ))/(z+(l:ℂ)))]
  unfold rationalCorrectionSlope
  calc
    _ ≤ ‖(1:ℂ)/(1+z)^2‖*‖(z-(l:ℂ))/(z+(l:ℂ))‖^2+
        ‖z/(1+z)‖*(2*‖(z-(l:ℂ))/(z+(l:ℂ))‖*
          ‖2*(l:ℂ)/(z+(l:ℂ))^2‖) := by
      convert norm_add_le
        (((1:ℂ)/(1+z)^2)*((z-(l:ℂ))/(z+(l:ℂ)))^2)
        ((z/(1+z))*(2*((z-(l:ℂ))/(z+(l:ℂ)))*(2*(l:ℂ)/(z+(l:ℂ))^2))) using 1
      rw [norm_mul,norm_pow,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
    _ ≤ 1*1+1*(2*1*(2/l)) := by gcongr
    _ = _ := by ring

lemma realRationalCorrection_nonneg {l q : ℝ} (hq : 0 ≤ q) :
    0 ≤ realRationalCorrection l q := by
  unfold realRationalCorrection
  positivity

lemma realRationalCorrection_le {l q : ℝ} (hl : 0<l) (hq : 0 ≤ q) :
    realRationalCorrection l q ≤ min 1 q := by
  have h := rationalCorrection_norm_le hl (show 0 ≤ (q:ℂ).re by exact hq)
  rw [rationalCorrection_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (realRationalCorrection_nonneg hq),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq] at h
  exact h

lemma realRationalCorrection_self (l : ℝ) : realRationalCorrection l l=0 := by
  simp [realRationalCorrection]

theorem rationalCorrection_lipschitz {l : ℝ} (hl : 0<l)
    {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    ‖rationalCorrection l z-rationalCorrection l w‖≤(1+4/l)*‖z-w‖ := by
  let S : Set ℂ := {u | 0 ≤ u.re}
  have hS : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    change 0 ≤ (a • u+b • v).re
    simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  exact hS.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hasDerivAt_rationalCorrection hl hu).hasDerivWithinAt)
    (fun u hu => rationalCorrectionSlope_norm_le hl hu) hw hz

theorem rationalCorrection_im_bound {l : ℝ} {z : ℂ}
    (hl : 0<l) (hz : 0 ≤ z.re) :
    |(rationalCorrection l z).im|≤(1+4/l)*|z.im| := by
  have h := rationalCorrection_lipschitz hl hz
    (show 0 ≤ (z.re:ℂ).re by exact hz)
  have hi : (rationalCorrection l (z.re:ℂ)).im=0 := by
    rw [rationalCorrection_ofReal,Complex.ofReal_im]
  have hn : ‖z-(z.re:ℂ)‖=|z.im| := by
    rw [show z-(z.re:ℂ)=(z.im:ℂ)*Complex.I by apply Complex.ext <;> simp,
      norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hab := Complex.abs_im_le_norm
    (rationalCorrection l z-rationalCorrection l (z.re:ℂ))
  simpa only [Complex.sub_im,hi,sub_zero,hn] using hab.trans h

end HighDimPolya

end
end

/-! ## Corrected scalar Q and the central gamma path

The correction precedes multiplication by b². Smallness conditions
are explicit scalar conditions on gamma; they are not estimates
assumed about an operator, trace, count, or averaging procedure.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def correctedProfile (l : ℝ) (B : {b : ℝ // 0<b}) (γ q : ℂ) : ℂ :=
  q+γ/(1+(B.val:ℂ))*rationalCorrection l q

def realCorrectedProfile (l : ℝ) (B : {b : ℝ // 0<b}) (γ q : ℝ) : ℝ :=
  q+γ/(1+B.val)*realRationalCorrection l q

lemma correctedProfile_ofReal (l : ℝ) (B : {b : ℝ // 0<b}) (γ q : ℝ) :
    correctedProfile l B (γ:ℂ) (q:ℂ)=(realCorrectedProfile l B γ q:ℂ) := by
  rw [correctedProfile,rationalCorrection_ofReal,realCorrectedProfile]
  push_cast
  rfl

lemma correctedProfile_zero (l : ℝ) (B : {b : ℝ // 0<b}) (q : ℂ) :
    correctedProfile l B 0 q=q := by simp [correctedProfile]

theorem correctedProfile_norm_le {l : ℝ} (hl : 0<l)
    (B : {b : ℝ // 0<b}) (γ : ℂ) {q : ℂ} (hq : 0 ≤ q.re) :
    ‖correctedProfile l B γ q‖≤(1+‖γ‖)*‖q‖ := by
  have hk := (rationalCorrection_norm_le hl hq).trans (min_le_right _ _)
  have hB : ‖1+(B.val:ℂ)‖=1+B.val := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by linarith [B.property] : 0<1+B.val)]
  have hd : ‖γ/(1+(B.val:ℂ))‖≤‖γ‖ := by
    rw [norm_div,hB]
    exact div_le_self (norm_nonneg _) (by linarith [B.property])
  unfold correctedProfile
  calc
    _ ≤ ‖q‖+‖γ/(1+(B.val:ℂ))‖*‖rationalCorrection l q‖ := by
      simpa only [norm_mul] using norm_add_le q (γ/(1+(B.val:ℂ))*rationalCorrection l q)
    _ ≤ ‖q‖+‖γ‖*‖q‖ := by gcongr
    _ = _ := by ring

lemma correctedProfile_hasDerivAt {l : ℝ} (hl : 0<l)
    (B : {b : ℝ // 0<b}) (γ : ℂ) {q : ℂ} (hq : 0 ≤ q.re) :
    HasDerivAt (correctedProfile l B γ)
      (1+γ/(1+(B.val:ℂ))*rationalCorrectionSlope l q) q := by
  convert (hasDerivAt_id q).add
    ((hasDerivAt_rationalCorrection hl hq).const_mul (γ/(1+(B.val:ℂ)))) using 1
  · rfl

lemma realCorrectedProfile_error_le {l q : ℝ} (hl : 0<l) (hq : 0 ≤ q)
    (B : {b : ℝ // 0<b}) (γ : ℝ) :
    |realCorrectedProfile l B γ q-q|≤|γ|/(1+B.val)*q := by
  rw [realCorrectedProfile,add_sub_cancel_left,abs_mul,abs_div,
    abs_of_pos (by linarith [B.property] : 0<1+B.val),
    abs_of_nonneg (realRationalCorrection_nonneg hq)]
  exact mul_le_mul_of_nonneg_left
    ((realRationalCorrection_le hl hq).trans (min_le_right _ _))
    (div_nonneg (abs_nonneg _) (by linarith [B.property]))

theorem realCorrectedProfile_positive_comparable {l q : ℝ}
    (hl : 0<l) (hq : 0<q) (B : {b : ℝ // 0<b}) (γ : ℝ)
    (hγ : |γ|/(1+B.val)≤1/2) :
    q/2≤realCorrectedProfile l B γ q ∧
      realCorrectedProfile l B γ q≤3*q/2 ∧ 0<realCorrectedProfile l B γ q := by
  have h := realCorrectedProfile_error_le hl hq.le B γ
  have h' := mul_le_mul_of_nonneg_right hγ hq.le
  have ha := abs_le.mp h
  constructor
  · linarith
  constructor <;> linarith

lemma realCorrectedProfile_order {l q : ℝ} (hq : 0 ≤ q)
    (B : {b : ℝ // 0<b}) {γ : ℝ} :
    (0 ≤ γ → q≤realCorrectedProfile l B γ q) ∧
      (γ≤0 → realCorrectedProfile l B γ q≤q) := by
  constructor
  · intro hγ
    unfold realCorrectedProfile
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hγ (by linarith [B.property]))
      (realRationalCorrection_nonneg hq))
  · intro hγ
    unfold realCorrectedProfile
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hγ (by linarith [B.property]))
      (realRationalCorrection_nonneg hq))

lemma realCorrectedProfile_threshold_error {l q : ℝ} (hl : 0<l) (hq : 0 ≤ q)
    (B : {b : ℝ // 0<b}) (γ : ℝ) :
    |realCorrectedProfile l B γ q-q|≤
      (|γ| * (1+4/l)/(1+B.val)) * |q-l| := by
  have hk := rationalCorrection_lipschitz hl (z := (q:ℂ)) (w := (l:ℂ)) hq hl.le
  rw [rationalCorrection_ofReal,rationalCorrection_ofReal,realRationalCorrection_self,
    Complex.ofReal_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (realRationalCorrection_nonneg hq),
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hk
  unfold realCorrectedProfile
  rw [add_sub_cancel_left,abs_mul,abs_div,
    abs_of_pos (by linarith [B.property] : 0<1+B.val),
    abs_of_nonneg (realRationalCorrection_nonneg hq)]
  have h := mul_le_mul_of_nonneg_left hk
    (show 0 ≤ |γ|/(1+B.val) by exact div_nonneg (abs_nonneg _) (by linarith [B.property]))
  convert h using 1; ring

/-- Both endpoint conventions follow from the strict comparisons,
including the fixed threshold where k is exactly zero. -/
theorem realCorrectedProfile_threshold {l q : ℝ} (hl : 0<l) (hq : 0 ≤ q)
    (B : {b : ℝ // 0<b}) (γ : ℝ)
    (hγ : |γ| * (1+4/l)/(1+B.val)<1) :
    (realCorrectedProfile l B γ q<l ↔ q<l) ∧
      (l≤realCorrectedProfile l B γ q ↔ l≤q) ∧
      (realCorrectedProfile l B γ q=l ↔ q=l) := by
  have h := abs_le.mp (realCorrectedProfile_threshold_error hl hq B γ)
  have hs (hql : q<l) : realCorrectedProfile l B γ q<l := by
    have he := mul_lt_mul_of_pos_right hγ (by linarith : 0<l-q)
    rw [abs_of_neg (by linarith : q-l<0)] at h
    linarith
  have ht (hql : l<q) : l<realCorrectedProfile l B γ q := by
    have he := mul_lt_mul_of_pos_right hγ (by linarith : 0<q-l)
    rw [abs_of_pos (by linarith : 0<q-l)] at h
    linarith
  have he (hql : q=l) : realCorrectedProfile l B γ q=l := by
    rw [hql,realCorrectedProfile,realRationalCorrection_self,mul_zero,add_zero]
  have hlt : realCorrectedProfile l B γ q<l ↔ q<l := by
    constructor
    · intro hQ
      rcases lt_trichotomy q l with hq' | hq' | hq'
      · exact hq'
      · linarith [he hq']
      · linarith [ht hq']
    · exact hs
  refine ⟨hlt,?_,?_⟩
  · simpa only [not_lt] using not_congr hlt
  · constructor
    · intro hQ
      rcases lt_trichotomy q l with hq' | hq' | hq'
      · linarith [hs hq']
      · exact hq'
      · linarith [ht hq']
    · exact he

theorem correctedProfile_imaginary_sign {l : ℝ} (hl : 0<l)
    (B : {b : ℝ // 0<b}) (γ : ℝ) {q : ℂ}
    (hq : 0 ≤ q.re) (him : q.im≤0)
    (hγ : |γ| * (1+4/l)/(1+B.val)≤1/2) :
    -q.im/2≤-(correctedProfile l B (γ:ℂ) q).im := by
  have hk := rationalCorrection_im_bound hl hq
  rw [abs_of_nonpos him] at hk
  have he : (correctedProfile l B (γ:ℂ) q).im=
      q.im+γ/(1+B.val)*(rationalCorrection l q).im := by
    simp [correctedProfile,← Complex.ofReal_one,← Complex.ofReal_add,
      ← Complex.ofReal_div,Complex.mul_im]
  have ha : |γ/(1+B.val)*(rationalCorrection l q).im|≤
      (|γ| * (1+4/l)/(1+B.val))*(-q.im) := by
    rw [abs_mul,abs_div,abs_of_pos (by linarith [B.property] : 0<1+B.val)]
    convert mul_le_mul_of_nonneg_left hk
      (show 0 ≤ |γ|/(1+B.val) by exact div_nonneg (abs_nonneg _) (by linarith [B.property]))
      using 1; ring
  have hb := mul_le_mul_of_nonneg_right hγ (neg_nonneg.mpr him)
  have hc := (abs_le.mp ha).2
  rw [he]
  linarith

/-- The correction's smallness is uniform on a positive threshold
interval. This is a scalar auxiliary dimension bound, not d₀(c). -/
theorem correctedProfile_smallness_of_dimension {a l : ℝ} (ha : 0<a) (hal : a≤l)
    {d : ℕ} (hd : 0<d) (hdim : 4*(1+4/a)≤(d:ℝ))
    {γ : ℝ} (hγ : |γ|≤2/(d:ℝ)) :
    |γ| * (1+4/l)≤1/2 := by
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hl : 0<l := ha.trans_le hal
  have hratio : 4/l≤4/a := div_le_div_of_nonneg_left (by norm_num) ha hal
  have hmul := mul_le_mul hγ (add_le_add (le_refl 1) hratio)
    (by positivity : 0 ≤ 1+4/l) (by positivity : 0 ≤ 2/(d:ℝ))
  have hbound : (2/(d:ℝ))*(1+4/a)≤1/2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd').mpr
    linarith
  exact hmul.trans hbound

theorem exists_correctedProfile_dimension (a : ℝ) (ha : 0<a) :
    ∃ d₁ : ℕ, ∀ d : ℕ, d₁≤d → ∀ l γ : ℝ, a≤l → |γ|≤2/(d:ℝ) →
      |γ| * (1+4/l)≤1/2 := by
  obtain ⟨d₁,hd₁⟩ := exists_nat_ge (4*(1+4/a))
  refine ⟨d₁,?_⟩
  intro d hd l γ hl hγ
  have hdim : 4*(1+4/a)≤(d:ℝ) := hd₁.trans (by exact_mod_cast hd)
  have hd' : 0<(d:ℝ) := lt_of_lt_of_le (by positivity : 0<4*(1+4/a)) hdim
  exact correctedProfile_smallness_of_dimension ha hl (by exact_mod_cast hd') hdim hγ

def centralGamma (d : ℕ) (σ : ℝ) (z : ℂ) : ℂ :=
  ((σ*3/(2*(d:ℝ)):ℝ):ℂ)-z/(d:ℂ)

lemma centralGamma_real_bound {d : ℕ} (hd : 0<d) {σ x : ℝ}
    (hσ : σ=1 ∨ σ=-1) (hx : |x|≤1/2) :
    |(centralGamma d σ (x:ℂ)).re|≤2/(d:ℝ) := by
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hs : |σ|=1 := by rcases hσ with rfl | rfl <;> norm_num
  have h := abs_sub (σ*3/(2*(d:ℝ))) (x/(d:ℝ))
  simp only [centralGamma,Complex.sub_re,Complex.ofReal_re,← Complex.ofReal_natCast,
    ← Complex.ofReal_div,Complex.ofReal_re]
  rw [abs_div,abs_mul,abs_mul,hs,abs_of_pos hd',abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<3)] at h
  have ht := div_le_div_of_nonneg_right hx hd'.le
  calc
    _ ≤ 3/(2*(d:ℝ))+|x|/(d:ℝ) := by
      simpa only [abs_div,abs_of_pos hd',one_mul] using h
    _ ≤ 3/(2*(d:ℝ))+(1/2)/(d:ℝ) := add_le_add_right ht _
    _ = _ := by field_simp; ring

lemma centralCorrectedProfile_im (d : ℕ) (σ l : ℝ)
    (B : {b : ℝ // 0<b}) (q : ℝ) (z : ℂ) :
    -(correctedProfile l B (centralGamma d σ z) (q:ℂ)).im=
      z.im/(d:ℝ)/(1+B.val)*realRationalCorrection l q := by
  rw [correctedProfile,rationalCorrection_ofReal]
  have hγ : (centralGamma d σ z).im=-z.im/(d:ℝ) := by
    unfold centralGamma
    rw [Complex.sub_im,Complex.ofReal_im,← Complex.ofReal_natCast,Complex.div_ofReal_im]
    ring
  rw [Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_im,
    Complex.ofReal_im,mul_zero,Complex.ofReal_re,zero_add,
    ← Complex.ofReal_one,← Complex.ofReal_add,Complex.div_ofReal_im,hγ]
  ring

theorem realRationalCorrection_large_lower {l q : ℝ}
    (hl : 0<l) (hq : 1≤q) (hql : 2*l≤q) :
    1/18≤realRationalCorrection l q := by
  have hq' : 0<q := by linarith
  have hf : 1/2≤q/(1+q) := by
    apply (le_div_iff₀ (by positivity : 0<1+q)).mpr
    linarith
  have hg : 1/3≤(q-l)/(q+l) := by
    apply (le_div_iff₀ (by positivity : 0<q+l)).mpr
    linarith
  have hg2 : 1/9≤((q-l)/(q+l))^2 := by nlinarith
  unfold realRationalCorrection
  have h := mul_le_mul hf hg2 (by norm_num : (0:ℝ)≤1/9) (by positivity : 0 ≤ q/(1+q))
  norm_num at h ⊢
  exact h

theorem centralCorrectedProfile_im_lower {d : ℕ} (hd : 0<d) (σ : ℝ)
    {l q : ℝ} (hl : 0<l) (B : {b : ℝ // 0<b})
    (hq : 1≤q) (hql : 2*l≤q) {z : ℂ} (hz : 0 ≤ z.im) :
    z.im/(18*(d:ℝ)*(1+B.val))≤
      -(correctedProfile l B (centralGamma d σ z) (q:ℂ)).im := by
  rw [centralCorrectedProfile_im]
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  convert mul_le_mul_of_nonneg_left (realRationalCorrection_large_lower hl hq hql)
    (show 0 ≤ z.im/(d:ℝ)/(1+B.val) from
      div_nonneg (div_nonneg hz hd'.le) (by linarith [B.property]))
    using 1; field_simp

end HighDimPolya

end
end

/-! ## The corrected primary multiplier in L² and L∞

The symbol is b² (q + gamma k_l(q)/(1+B)), with the same real
gradient weight and primary translation as the manuscript.
The rational correction is applied to q, never to b² q.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Filter Metric Set
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def profile (z : ℂ) (ξ : Ambient d) : ℂ :=
  complexLiftedProfile D.t (D.B ξ) (actualPrimaryOffset D.E D.r ξ D.j D.σ z)

lemma measurable_profile (z : ℂ) : Measurable (D.profile z) :=
  measurable_complexLiftedProfile D.t D.B _ (continuous_gradientLiftWeight D.R D.e).measurable
    (D.measurable_offset z)

lemma profile_re_pos {ξ : Ambient d} (hb : D.b ξ≠0) {z : ℂ}
    (hzre : |z.re|≤1/1000) (hzim : |z.im|≤primaryStripHeight n) :
    0<(D.profile z ξ).re := by
  apply complexLiftedProfile_re_pos
  exact (D.offset_narrow_strip hb hzre hzim).trans_lt
    (mul_lt_mul_of_pos_right (by linarith [Real.pi_pos] : Real.pi/12<Real.pi/8)
      (lt_min (D.B ξ).property (by norm_num)))

lemma profile_hasDerivAt {ξ : Ambient d} (hb : D.b ξ≠0) {z : ℂ}
    (hz : z ∈ primaryStrip n) :
    HasDerivAt (fun w => D.profile w ξ)
      (complexLiftedProfileSlope D.t (D.B ξ)
        (actualPrimaryOffset D.E D.r ξ D.j D.σ z)*
          (2*(D.σ*(ξ+D.r) D.j:ℝ)+2*z)) z := by
  have hs := D.offset_narrow_strip hb hz.1.le hz.2.le
  have hs' := hs.trans_lt (mul_lt_mul_of_pos_right
    (by linarith [Real.pi_pos] : Real.pi/12<Real.pi/8)
    (lt_min (D.B ξ).property (by norm_num)))
  have ho : HasDerivAt (actualPrimaryOffset D.E D.r ξ D.j D.σ)
      (2*(D.σ*(ξ+D.r) D.j:ℝ)+2*z) z := by
    unfold actualPrimaryOffset primaryOffset
    convert (((hasDerivAt_id z).const_mul (2*((D.σ*(ξ+D.r) D.j:ℝ):ℂ))).add
      ((hasDerivAt_id z).pow 2)).const_add ((‖ξ+D.r‖^2-D.E:ℝ):ℂ) using 1
    · funext w
      simp only [Pi.add_apply,Pi.pow_apply,id_eq]
      ring
    · simp
  exact (hasDerivAt_complexLiftedProfile D.t (D.B ξ) hs').comp z ho

def correctedRaw (l : ℝ) (γ z : ℂ) (ξ : Ambient d) : ℂ :=
  (D.b ξ:ℂ)^2*correctedProfile l (D.B ξ) γ (D.profile z ξ)

def correctedExtension (l : ℝ) (γ z : ℂ) (ξ : Ambient d) : ℂ :=
  D.correctedRaw l γ (primaryClip n z) ξ

def correctedSlope (l : ℝ) (γ z : ℂ) (ξ : Ambient d) : ℂ :=
  (D.b ξ:ℂ)^2*(1+γ/(1+((D.B ξ).val:ℂ))*rationalCorrectionSlope l (D.profile z ξ))*
    complexLiftedProfileSlope D.t (D.B ξ) (actualPrimaryOffset D.E D.r ξ D.j D.σ z)*
      (2*(D.σ*(ξ+D.r) D.j:ℝ)+2*z)

lemma correctedRaw_real (l γ x : ℝ) (ξ : Ambient d) :
    D.correctedRaw l (γ:ℂ) (x:ℂ) ξ=
      ((D.b ξ)^2*realCorrectedProfile l (D.B ξ) γ
        (liftedTrialSymbol D.E D.t D.R D.e
          (D.r+(D.σ*x) • EuclideanSpace.single D.j (1:ℝ)) ξ):ℝ) := by
  unfold correctedRaw profile
  rw [actualPrimaryOffset_real _ _ _ _ _ D.hσ,complexLiftedProfile_ofReal,
    correctedProfile_ofReal]
  push_cast
  rfl

lemma correctedExtension_eq {z : ℂ} (hz : z ∈ primaryStrip n) (l : ℝ) (γ : ℂ) :
    D.correctedExtension l γ z=D.correctedRaw l γ z := by
  unfold correctedExtension
  rw [primaryClip_eq hz]

lemma measurable_correctedRaw (l : ℝ) (γ z : ℂ) : Measurable (D.correctedRaw l γ z) := by
  have hq := D.measurable_profile z
  have hB := (Complex.continuous_ofReal.measurable.comp
    (continuous_gradientLiftWeight D.R D.e).measurable)
  unfold correctedRaw correctedProfile rationalCorrection
  exact ((Complex.continuous_ofReal.measurable.comp D.hb).pow_const 2).mul
    (hq.add ((measurable_const.div (measurable_const.add hB)).mul
      ((hq.div (measurable_const.add hq)).mul
        (((hq.sub measurable_const).div (hq.add measurable_const)).pow_const 2))))

lemma measurable_correctedSlope (l : ℝ) (γ z : ℂ) : Measurable (D.correctedSlope l γ z) := by
  have hq := D.measurable_profile z
  have hB := (Complex.continuous_ofReal.measurable.comp
    (continuous_gradientLiftWeight D.R D.e).measurable)
  have hk : Measurable (fun ξ => rationalCorrectionSlope l (D.profile z ξ)) := by
    unfold rationalCorrectionSlope
    exact ((measurable_const.div ((measurable_const.add hq).pow_const 2)).mul
      (((hq.sub measurable_const).div (hq.add measurable_const)).pow_const 2)).add
      ((hq.div (measurable_const.add hq)).mul
        ((measurable_const.mul ((hq.sub measurable_const).div (hq.add measurable_const))).mul
          (measurable_const.div ((hq.add measurable_const).pow_const 2))))
  have he : Measurable (fun ξ => (1:ℂ)+γ/(1+((D.B ξ).val:ℂ))*
      rationalCorrectionSlope l (D.profile z ξ)) :=
    measurable_const.add ((measurable_const.div (measurable_const.add hB)).mul hk)
  convert he.mul (D.measurable_slope z) using 1
  funext ξ
  simp only [Pi.mul_apply]
  unfold correctedSlope slope
  ring

lemma correctedRaw_hasDerivAt {l : ℝ} (hl : 0<l) (γ : ℂ) {ξ : Ambient d} {z : ℂ}
    (hz : z ∈ primaryStrip n) :
    HasDerivAt (fun w => D.correctedRaw l γ w ξ) (D.correctedSlope l γ z ξ) z := by
  by_cases hb : D.b ξ=0
  · simp only [correctedRaw,correctedSlope,hb,Complex.ofReal_zero,
      zero_pow (by norm_num : 2≠0),zero_mul]
    exact hasDerivAt_const z 0
  · have hq := D.profile_hasDerivAt hb hz
    have hc := (correctedProfile_hasDerivAt hl (D.B ξ) γ
      (D.profile_re_pos hb hz.1.le hz.2.le).le).comp z hq
    convert hc.const_mul ((D.b ξ:ℂ)^2) using 1
    · rfl
    · unfold correctedSlope
      ring

lemma correctedExtension_hasDerivAt {l : ℝ} (hl : 0<l) (γ : ℂ)
    {ξ : Ambient d} {z : ℂ} (hz : z ∈ primaryStrip n) :
    HasDerivAt (fun w => D.correctedExtension l γ w ξ) (D.correctedSlope l γ z ξ) z := by
  apply (D.correctedRaw_hasDerivAt hl γ hz).congr_of_eventuallyEq
  filter_upwards [(primaryStrip_isOpen n).mem_nhds hz] with w hw
  exact congrFun (D.correctedExtension_eq hw l γ) ξ

lemma correctedExtension_norm_bound {l : ℝ} (hl : 0<l) (γ z : ℂ) (ξ : Ambient d) :
    ‖D.correctedExtension l γ z ξ‖≤
      ((1+‖γ‖)*D.boundConstant)*liftedTrialSymbol D.E D.t D.R D.e D.r ξ := by
  by_cases hb : D.b ξ=0
  · simp only [correctedExtension,correctedRaw,hb,Complex.ofReal_zero,
      zero_pow (by norm_num : 2≠0),zero_mul,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (by unfold boundConstant; positivity))
      (liftedTrialSymbol_pos _ _ _ _ _ _).le
  · have hc := correctedProfile_norm_le hl (D.B ξ) γ
      (D.profile_re_pos hb (primaryClip_bounds n z).1 (primaryClip_bounds n z).2).le
    have h := mul_le_mul_of_nonneg_left hc (norm_nonneg ((D.b ξ:ℂ)^2))
    have he : ‖D.extension z ξ‖=‖(D.b ξ:ℂ)^2‖*‖D.profile (primaryClip n z) ξ‖ := by
      rw [extension,raw,norm_mul]
      rfl
    unfold correctedExtension correctedRaw
    rw [norm_mul]
    calc
      _ ≤ (1+‖γ‖)*‖D.extension z ξ‖ := by rw [he]; nlinarith only [h]
      _ ≤ (1+‖γ‖)*(D.boundConstant*liftedTrialSymbol D.E D.t D.R D.e D.r ξ) := by
        gcongr
        exact D.extension_norm_bound z ξ
      _ = _ := by ring

lemma correctedExtension_memLp {l : ℝ} (hl : 0<l) (γ : ℂ) {p : ℝ≥0∞}
    (hbase : MemLp (fun ξ => (liftedTrialSymbol D.E D.t D.R D.e D.r ξ:ℂ))
      p (angularFrequencyMeasure d)) (z : ℂ) :
    MemLp (D.correctedExtension l γ z) p (angularFrequencyMeasure d) := by
  apply hbase.of_le_mul (D.measurable_correctedRaw l γ (primaryClip n z)).aestronglyMeasurable
    (c := (1+‖γ‖)*D.boundConstant)
  apply Eventually.of_forall
  intro ξ
  simpa only [correctedExtension,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (liftedTrialSymbol_pos _ _ _ _ _ _)] using D.correctedExtension_norm_bound hl γ z ξ

def correctedLp {l : ℝ} (hl : 0<l) (γ : ℂ) {p : ℝ≥0∞}
    (hbase : MemLp (fun ξ => (liftedTrialSymbol D.E D.t D.R D.e D.r ξ:ℂ))
      p (angularFrequencyMeasure d)) (z : ℂ) : Lp ℂ p (angularFrequencyMeasure d) :=
  (D.correctedExtension_memLp hl γ hbase z).toLp _

theorem correctedLp_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hbase : MemLp (fun ξ => (liftedTrialSymbol D.E D.t D.R D.e D.r ξ:ℂ))
      p (angularFrequencyMeasure d)) :
    DifferentiableOn ℂ (D.correctedLp hl γ hbase) (primaryStrip n) := by
  intro z hz
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (primaryStrip_isOpen n) z hz
  have hR : 0<ε/4 := by positivity
  have hball' : ball z (4*(ε/4)) ⊆ primaryStrip n := by
    rw [show 4*(ε/4)=ε by ring]
    exact hball
  let C := (1+‖γ‖)*D.boundConstant
  let G (ξ : Ambient d) : ℂ := (C:ℂ)*
    (liftedTrialSymbol D.E D.t D.R D.e D.r ξ:ℂ)
  have hG : MemLp G p (angularFrequencyMeasure d) := hbase.const_mul _
  have hb (w : ℂ) (ξ : Ambient d) (_ : w ∈ ball z (4*(ε/4))) :
      ‖D.correctedExtension l γ w ξ‖≤‖G ξ‖ := by
    have hc : 0<C := by dsimp [C,boundConstant]; positivity
    simpa only [G,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,
      abs_of_pos (liftedTrialSymbol_pos _ _ _ _ _ _)] using
      D.correctedExtension_norm_bound hl γ w ξ
  exact (complex_lp_differentiableAt_of_local_bound (angularFrequencyMeasure d)
    (D.correctedExtension l γ) (D.correctedSlope l γ z) G (D.correctedLp hl γ hbase)
    z hR (fun _ => MemLp.coeFn_toLp _) hG
    (D.measurable_correctedSlope l γ z).aestronglyMeasurable
    (fun ξ w hw => (D.correctedExtension_hasDerivAt hl γ (hball' hw)).differentiableAt.differentiableWithinAt)
    (fun _ => D.correctedExtension_hasDerivAt hl γ hz) hb).differentiableWithinAt

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Corrected complex primary profile powers in the original frame

The continuation changes the active translation coordinate only.
The real base translation here is zero. The primary support includes the
preceding restricted coordinates, and the correction is applied
to q before multiplication by b². No derivative or shift supremum
estimate is asserted in this module.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

def primaryCorrectedFrameMassConstant (t : ℝ) (M N k : ℕ) (γ : ℂ) : ℝ :=
  ((1+‖γ‖)*4)^k*primaryPowerMassConstant t M N k*
    Real.exp (64*(k:ℝ)^2+24*(k:ℝ))

lemma primaryCorrectedFrameMassConstant_nonneg (t : ℝ) (M N k : ℕ) (γ : ℂ) :
    0≤primaryCorrectedFrameMassConstant t M N k γ := by
  exact mul_nonneg (mul_nonneg (by positivity) (primaryPowerMassConstant_nonneg t M N k))
    (Real.exp_pos _).le

lemma primary_complex_band_decay (k m J : ℕ) :
    (4*Real.exp (8*((m:ℝ)+3)))^k*Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) ≤
      4^k*Real.exp (64*(k:ℝ)^2+24*(k:ℝ))*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4) := by
  rw [mul_pow,← Real.exp_natCast_mul]
  have he : (k:ℝ)*(8*((m:ℝ)+3))+(-(J:ℝ)/4-(m:ℝ)^2/2) ≤
      (64*(k:ℝ)^2+24*(k:ℝ))+(-(J:ℝ)/4-(m:ℝ)^2/4) := by
    nlinarith only [sq_nonneg ((m:ℝ)/2-8*(k:ℝ))]
  have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (by positivity : (0:ℝ)≤4^k)
  simpa only [Real.exp_add,mul_assoc] using hh

set_option maxHeartbeats 400000 in
/-- Complex corrected primary powers, uniformly in the active
strip parameter and the correction. The structural identities identify
the existing profile data with the original Euclidean frame. -/
theorem primary_corrected_frame_power_mass {n J K m : ℕ} (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (D : PrimaryProfileData (n+((J+1)+K)) K m)
    (hE : D.E=(((n+((J+1)+K):ℕ):ℝ)/2))
    (hR : D.R=Real.sqrt ((K:ℝ)/2))
    (hde : D.e=(fun i => e (Fin.natAdd (J+1) i))) (hr : D.r=0)
    (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio D.t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1)) (hband : |r (Fin.last J)|≤1/1000)
    (hsupport : ∀ ξ,D.b ξ≠0 →
      (primarySupportFrame e he ξ).1.2 ∈ primaryBandBox J m σ r)
    {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    Integrable (fun ξ : Ambient (n+((J+1)+K)) =>
      (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
        (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*
          (1+|‖ξ‖^2-((n+((J+1)+K):ℕ):ℝ)/2|)^N*
            ‖D.correctedExtension l γ z ξ‖^k)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ : Ambient (n+((J+1)+K)),
      (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
        (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*
          (1+|‖ξ‖^2-((n+((J+1)+K):ℕ):ℝ)/2|)^N*
            ‖D.correctedExtension l γ z ξ‖^k
      ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryCorrectedFrameMassConstant D.t M N k γ*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4) := by
  let p : ℝ := (((n+((J+1)+K):ℕ):ℝ)/2)
  let B (ξ : Ambient (n+((J+1)+K))) :=
    gradientLiftWeight (Real.sqrt ((K:ℝ)/2)) (fun i => e (Fin.natAdd (J+1) i)) ξ
  let q := liftedTrialSymbol p D.t (Real.sqrt ((K:ℝ)/2))
    (fun i => e (Fin.natAdd (J+1) i)) 0
  let w (ξ : Ambient (n+((J+1)+K))) := (1+B ξ)^M*(1+|‖ξ‖^2-p|)^N
  let S := primaryBandBox J m σ r
  let g (ξ : Ambient (n+((J+1)+K))) :=
    if (primarySupportFrame e he ξ).1.2 ∈ S then w ξ*q ξ^k else 0
  let f (ξ : Ambient (n+((J+1)+K))) := w ξ*‖D.correctedExtension l γ z ξ‖^k
  let C := (1+‖γ‖)*D.boundConstant
  have hB0 (ξ : Ambient (n+((J+1)+K))) : 0<B ξ :=
    gradientLiftWeight_pos _ _ ξ
  have hw (ξ : Ambient (n+((J+1)+K))) : 0≤w ξ := by
    exact mul_nonneg (pow_nonneg (by linarith [hB0 ξ]) M) (by positivity)
  have hg (ξ : Ambient (n+((J+1)+K))) : 0≤g ξ := by
    dsimp [g]
    split
    · exact mul_nonneg (hw ξ) (pow_nonneg (liftedTrialSymbol_pos _ _ _ _ _ _).le k)
    · exact le_rfl
  have hf (ξ : Ambient (n+((J+1)+K))) : 0≤f ξ :=
    mul_nonneg (hw ξ) (pow_nonneg (norm_nonneg _) k)
  have hC : 0≤C := by dsimp [C,PrimaryProfileData.boundConstant]; positivity
  have hfg (ξ : Ambient (n+((J+1)+K))) : f ξ≤C^k*g ξ := by
    by_cases hb : D.b ξ=0
    · have hz : D.correctedExtension l γ z ξ=0 := by
        simp [PrimaryProfileData.correctedExtension,PrimaryProfileData.correctedRaw,hb]
      dsimp [f]
      rw [hz,norm_zero,zero_pow (by omega : k≠0),mul_zero]
      exact mul_nonneg (pow_nonneg hC k) (hg ξ)
    · have hh : ‖D.correctedExtension l γ z ξ‖≤C*q ξ := by
        simpa only [hE,hR,hde,hr,p,q,C] using D.correctedExtension_norm_bound hl γ z ξ
      have hp := pow_le_pow_left₀ (norm_nonneg _) hh k
      rw [mul_pow] at hp
      dsimp [g,f]
      rw [ite_eq_left (hsupport ξ hb)]
      exact (mul_le_mul_of_nonneg_left hp (hw ξ)).trans_eq (by ring)
  have hgi : Integrable g (angularFrequencyMeasure (n+((J+1)+K))) :=
    primary_frame_profile_indicator_integrable hK e he p D.t M N hk hscale
      (measurableSet_euclideanBox (primaryBandLower J m σ r) (primaryBandUpper J m σ r))
  have hfi : Integrable f (angularFrequencyMeasure (n+((J+1)+K))) := by
    have hsm : AEStronglyMeasurable f (angularFrequencyMeasure (n+((J+1)+K))) := by
      have hwsm : Measurable w := by
        have hB := continuous_gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
          (fun i => e (Fin.natAdd (J+1) i))
        exact (((continuous_const.add hB).pow M).mul
          ((continuous_const.add (by fun_prop : Continuous
            (fun ξ : Ambient (n+((J+1)+K)) => |‖ξ‖^2-p|))).pow N)).measurable
      exact (hwsm.mul
        ((D.measurable_correctedRaw l γ (primaryClip m z)).norm.pow_const k)).aestronglyMeasurable
    apply (hgi.const_mul (C^k)).mono' hsm
    exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (hf ξ)]
      exact hfg ξ
  refine ⟨hfi,?_⟩
  have hi := integral_mono hfi (hgi.const_mul (C^k)) hfg
  rw [integral_const_mul] at hi
  have hmass := primary_frame_band_profile_mass (m := m) hn hK e he D.t M N hk hscale
    hdim hretain hσ r hband
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hmass (pow_nonneg hC k))
  have hdecay := primary_complex_band_decay k m J
  have hh := mul_le_mul_of_nonneg_left hdecay
    (show 0≤radialWeylDensity (n+((J+1)+K))*(1+‖γ‖)^k*
      primaryPowerMassConstant D.t M N k from
        mul_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le (by positivity))
          (primaryPowerMassConstant_nonneg _ _ _ _))
  apply hi'.trans
  convert hh using 1 <;> dsimp [C,PrimaryProfileData.boundConstant,primaryCorrectedFrameMassConstant]
    <;> rw [mul_pow] <;> ring

end HighDimPolya

end
end

/-! ## The main-band corrected matrix

The cutoff is the flat split path, and the correction is applied
to q before multiplication by b². Only the active coordinate is
continued; the other real base translations are zero.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

lemma primaryProfile_scale_of_power {K M k : ℕ} {t : ℝ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K) :
    4≤(K:ℝ)*profileRatio t := by
  have hp := profileRatio_pos t
  have hh := mul_le_mul_of_nonneg_right hscale hp.le
  have hd : (4*(k:ℝ)/profileRatio t)*profileRatio t=4*(k:ℝ) :=
    div_mul_cancel₀ _ hp.ne'
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  nlinarith only [hh,hd,hk',Nat.cast_nonneg (α := ℝ) M,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hp.le]

def actualPrimaryProfileData {n J K m : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (_hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1) :
    PrimaryProfileData (n+((J+1)+K)) K m where
  E := ((n+((J+1)+K):ℕ):ℝ)/2
  t := t
  R := Real.sqrt ((K:ℝ)/2)
  e := fun i => e (Fin.natAdd (J+1) i)
  he := he.comp (Fin.natAdd_injective K (J+1))
  hscale := by
    rw [Real.sq_sqrt (by positivity : (0:ℝ)≤(K:ℝ)/2)]
    nlinarith only [hscale]
  r := 0
  j := e (Fin.castAdd K (Fin.last J))
  σ := σ
  hσ := hσ
  b := primaryAmbientMainWeight e he m ρ σ
  hb := (contDiff_primaryAmbientMainWeight e he m ρ σ (s := 1)).continuous.measurable
  hb_bound := by
    intro ξ
    have hb := primaryMainWeight_bounds J m ρ σ (primarySupportFrame e he ξ).1.2
    dsimp only [primaryAmbientMainWeight]
    rw [abs_of_nonneg hb.1]
    exact hb.2
  hr := by simp
  support := by
    intro ξ hb
    have hh := primaryMainWeight_support hρ hb
    rw [primarySupportFrame_band_coordinate e he] at hh
    push_cast at hh
    constructor <;> linarith only [hh.2.1,hh.2.2,hρ,_hρ']

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

def correctedMatrix (l : ℝ) (γ z : ℂ) (ξ : Ambient d) :
    Matrix (Fin (K+1)) (Fin (K+1)) ℂ :=
  D.correctedExtension l γ z ξ • gradientLiftProjector D.R D.e ξ

lemma correctedMatrix_norm (hR : D.R≠0) (l : ℝ) (γ z : ℂ) (ξ : Ambient d) :
    ‖D.correctedMatrix l γ z ξ‖=‖D.correctedExtension l γ z ξ‖ := by
  rw [correctedMatrix,norm_smul,gradientLiftProjector_norm D.R hR D.e ξ,mul_one]

lemma measurable_correctedMatrix (l : ℝ) (γ z : ℂ) :
    Measurable (D.correctedMatrix l γ z) :=
  (D.measurable_correctedRaw l γ (primaryClip m z)).smul
    (differentiable_gradientLiftProjector D.R D.e).continuous.measurable

def correctedGammaMatrix (l : ℝ) (z : ℂ) (ξ : Ambient d) :
    Matrix (Fin (K+1)) (Fin (K+1)) ℂ :=
  ((D.b ξ:ℂ)^2/(1+((D.B ξ).val:ℂ))*
    rationalCorrection l (D.profile (primaryClip m z) ξ)) •
      gradientLiftProjector D.R D.e ξ

lemma correctedMatrix_hasDerivAt_gamma (l : ℝ) (γ z : ℂ) (ξ : Ambient d) :
    HasDerivAt (fun w => D.correctedMatrix l w z ξ)
      (D.correctedGammaMatrix l z ξ) γ := by
  have hh := ((((hasDerivAt_id γ).div_const (1+((D.B ξ).val:ℂ))).mul_const
    (rationalCorrection l (D.profile (primaryClip m z) ξ))).const_add
      (D.profile (primaryClip m z) ξ)).const_mul ((D.b ξ:ℂ)^2)
  convert! hh.smul_const (gradientLiftProjector D.R D.e ξ) using 1
  dsimp only [correctedGammaMatrix]
  congr 1
  ring

lemma measurable_correctedGammaMatrix (l : ℝ) (z : ℂ) :
    Measurable (D.correctedGammaMatrix l z) := by
  have hb := (Complex.continuous_ofReal.measurable.comp D.hb).pow_const 2
  have hB := Complex.continuous_ofReal.measurable.comp
    (continuous_gradientLiftWeight D.R D.e).measurable
  have hq := D.measurable_profile (primaryClip m z)
  have hk : Measurable (fun ξ => rationalCorrection l (D.profile (primaryClip m z) ξ)) := by
    unfold rationalCorrection
    exact (hq.div (measurable_const.add hq)).mul
      (((hq.sub measurable_const).div (hq.add measurable_const)).pow_const 2)
  exact ((hb.div (measurable_const.add hB)).mul hk).smul
    (differentiable_gradientLiftProjector D.R D.e).continuous.measurable

lemma correctedGammaMatrix_norm_le (hR : D.R≠0) {l : ℝ} (hl : 0<l)
    (z : ℂ) (ξ : Ambient d) :
    ‖D.correctedGammaMatrix l z ξ‖≤‖D.correctedExtension l 0 z ξ‖ := by
  by_cases hb : D.b ξ=0
  · simp [correctedGammaMatrix,correctedExtension,correctedRaw,hb]
  · have hq := D.profile_re_pos hb (primaryClip_bounds m z).1 (primaryClip_bounds m z).2
    have hk := (rationalCorrection_norm_le hl hq.le).trans (min_le_right _ _)
    have hB : ‖1+((D.B ξ).val:ℂ)‖=1+(D.B ξ).val := by
      rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (by linarith [(D.B ξ).property] : 0<1+(D.B ξ).val)]
    rw [correctedGammaMatrix,norm_smul,gradientLiftProjector_norm D.R hR D.e ξ,
      mul_one,norm_mul,norm_div,hB]
    have hd : ‖(D.b ξ:ℂ)^2‖/(1+(D.B ξ).val)≤‖(D.b ξ:ℂ)^2‖ :=
      div_le_self (norm_nonneg _) (by linarith [(D.B ξ).property])
    have hh := mul_le_mul hd hk (norm_nonneg _) (norm_nonneg _)
    simpa only [correctedExtension,correctedRaw,correctedProfile_zero,norm_mul] using hh

end PrimaryProfileData

set_option maxHeartbeats 500000 in
/-- Matrix powers on the whole original Fourier space, for every
complex correction and active strip parameter (clamped outside the strip).
No abstract cutoff data or support estimate is assumed. -/
theorem actual_primary_corrected_matrix_power_mass {n J K m : ℕ} (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power hk hscale) hρ hρ' hσ
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let W := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+gradientLiftWeight D.R D.e ξ)^M*(1+|‖ξ‖^2-p|)^N
    Integrable (fun ξ => W ξ*‖D.correctedMatrix l γ z ξ‖^k)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,W ξ*‖D.correctedMatrix l γ z ξ‖^k
      ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryCorrectedFrameMassConstant t M N k γ*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power hk hscale) hρ hρ' hσ
  let W := fun ξ : Ambient (n+((J+1)+K)) =>
    (1+gradientLiftWeight D.R D.e ξ)^M*
      (1+|‖ξ‖^2-((n+((J+1)+K):ℕ):ℝ)/2|)^N
  change Integrable (fun ξ => W ξ*‖D.correctedMatrix l γ z ξ‖^k)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,W ξ*‖D.correctedMatrix l γ z ξ‖^k
      ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryCorrectedFrameMassConstant t M N k γ*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4)
  have hR : D.R≠0 :=
    (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)/2)).ne'
  have hh := primary_corrected_frame_power_mass (m := m) hn hK e he D rfl rfl rfl rfl
    M N hk hscale hdim hretain hσ (0:Ambient (J+1)) (by simp)
    (fun ξ hb => primaryAmbientMainWeight_support e he hρ hρ' hσ hb) hl γ z
  simpa only [W,D.correctedMatrix_norm hR] using! hh

set_option maxHeartbeats 600000 in
/-- The derivative with respect to gamma is the affine rational
correction matrix. Its weighted powers obey the same primary decay. -/
theorem actual_primary_gamma_matrix_power_mass {n J K m : ℕ} (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (z : ℂ) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power hk hscale) hρ hρ' hσ
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let W := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+gradientLiftWeight D.R D.e ξ)^M*(1+|‖ξ‖^2-p|)^N
    Integrable (fun ξ => W ξ*‖D.correctedGammaMatrix l z ξ‖^k)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,W ξ*‖D.correctedGammaMatrix l z ξ‖^k
      ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryCorrectedFrameMassConstant t M N k 0*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power hk hscale) hρ hρ' hσ
  let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
  let W := fun ξ : Ambient (n+((J+1)+K)) =>
    (1+gradientLiftWeight D.R D.e ξ)^M*(1+|‖ξ‖^2-p|)^N
  let F := fun ξ => W ξ*‖D.correctedGammaMatrix l z ξ‖^k
  let G := fun ξ => W ξ*‖D.correctedMatrix l 0 z ξ‖^k
  have hR : D.R≠0 :=
    (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)/2)).ne'
  have hW (ξ : Ambient (n+((J+1)+K))) : 0≤W ξ := by
    dsimp only [W]
    exact mul_nonneg (pow_nonneg
      (by linarith [gradientLiftWeight_pos D.R D.e ξ]) M) (by positivity)
  have hFG (ξ : Ambient (n+((J+1)+K))) : F ξ≤G ξ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((D.correctedGammaMatrix_norm_le hR hl z ξ).trans_eq
        (D.correctedMatrix_norm hR l 0 z ξ).symm) k) (hW ξ)
  have hG := actual_primary_corrected_matrix_power_mass (m := m) hn hK e he t M N hk
    hscale hdim hretain hρ hρ' hσ hl 0 z
  have hWc : Continuous W :=
    ((continuous_const.add (continuous_gradientLiftWeight D.R D.e)).pow M).mul
      ((continuous_const.add (by fun_prop : Continuous
        (fun ξ : Ambient (n+((J+1)+K)) => |‖ξ‖^2-p|))).pow N)
  have hF : Integrable F (angularFrequencyMeasure (n+((J+1)+K))) := by
    apply hG.1.mono'
    · exact (hWc.measurable.mul
        ((D.measurable_correctedGammaMatrix l z).norm.pow_const k)).aestronglyMeasurable
    · exact Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (mul_nonneg (hW ξ) (pow_nonneg (norm_nonneg _) k))]
        exact hFG ξ
  exact ⟨hF,(integral_mono hF hG.1 hFG).trans hG.2⟩

end HighDimPolya

end
end

/-! ## Momentum derivatives of the corrected primary matrix

The active complex translation is frozen, whereas the original real
momentum varies in an arbitrary direction. Both B and the literal
complex squared-radius polynomial are differentiated. The cutoff and
Pi are then included by the product rule.

The pointwise derivative formula applies on the nonzero primary support
away from B=1.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Filter Set
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

def offsetMomentumSlope (z : ℂ) (ξ v : Ambient d) : ℂ :=
  (2*⟪ξ+D.r,v⟫_ℝ:ℝ)+2*(D.σ*v D.j:ℝ)*z

lemma offset_hasDerivAt_momentum (z : ℂ) (ξ v : Ambient d) :
    HasDerivAt (fun τ : ℝ =>
      actualPrimaryOffset D.E D.r (ξ+τ • v) D.j D.σ z)
      (D.offsetMomentumSlope z ξ v) 0 := by
  have hr : HasDerivAt (fun τ : ℝ => ‖ξ+τ • v+D.r‖^2-D.E)
      (2*⟪ξ+D.r,v⟫_ℝ) 0 := by
    convert! ((((hasDerivAt_id (0:ℝ)).smul_const v).const_add
      (ξ+D.r)).norm_sq.sub_const D.E) using 1
    · funext τ
      simp only [id_eq]
      rw [show ξ+τ • v+D.r=ξ+D.r+τ • v by abel]
    · simp
  have hj : HasDerivAt (fun τ : ℝ => D.σ*(ξ+τ • v+D.r) D.j)
      (D.σ*v D.j) 0 := by
    convert! ((((hasDerivAt_id (0:ℝ)).mul_const (v D.j)).const_add
      (ξ D.j+D.r D.j)).const_mul D.σ) using 1
    · funext τ
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,id_eq]
      ring
    · simp
  convert! hr.ofReal_comp.add ((hj.ofReal_comp.const_mul 2).mul_const z) |>.add_const (z^2)
    using 1

def parameterMomentumSlope (ξ v : Ambient d) : ℝ :=
  deriv (fun τ : ℝ => gradientLiftWeight D.R D.e (ξ+τ • v)) 0

lemma parameter_hasDerivAt_momentum (ξ v : Ambient d) :
    HasDerivAt (fun τ : ℝ => gradientLiftWeight D.R D.e (ξ+τ • v))
      (D.parameterMomentumSlope ξ v) 0 :=
  ((differentiable_gradientLiftWeight D.R D.e).comp
    (by fun_prop : Differentiable ℝ (fun τ : ℝ => ξ+τ • v)) 0).hasDerivAt

def profileMomentumSlope (z : ℂ) (ξ v : Ambient d) : ℂ :=
  complexLiftedProfileParameterDerivative D.t (D.B ξ)
      (actualPrimaryOffset D.E D.r ξ D.j D.σ z)*(D.parameterMomentumSlope ξ v:ℂ)+
    complexLiftedProfileSlope D.t (D.B ξ)
      (actualPrimaryOffset D.E D.r ξ D.j D.σ z)*D.offsetMomentumSlope z ξ v

lemma profile_hasDerivAt_momentum {z : ℂ} (hz : z∈primaryStrip m)
    {ξ : Ambient d} (hb : D.b ξ≠0) (v : Ambient d)
    (hbranch : (D.B ξ).val≠1) :
    HasDerivAt (fun τ : ℝ => D.profile z (ξ+τ • v))
      (D.profileMomentumSlope z ξ v) 0 := by
  have hstrip := (D.offset_narrow_strip hb hz.1.le hz.2.le).trans_lt
    (mul_lt_mul_of_pos_right (by linarith [Real.pi_pos] : Real.pi/12<Real.pi/8)
      (lt_min (D.B ξ).property (by norm_num)))
  have hh := hasDerivAt_complexLiftedProfile_curve D.t
    (fun τ : ℝ => gradientLiftWeight D.R D.e (ξ+τ • v))
    (fun τ : ℝ => actualPrimaryOffset D.E D.r (ξ+τ • v) D.j D.σ z)
    (D.parameterMomentumSlope ξ v) (D.offsetMomentumSlope z ξ v)
    (fun _ => gradientLiftWeight_pos _ _ _)
    (D.parameter_hasDerivAt_momentum ξ v) (D.offset_hasDerivAt_momentum z ξ v)
    (by simpa only [B,zero_smul,add_zero] using hbranch)
    (by simpa only [B,zero_smul,add_zero] using hstrip)
  simpa only [profileMomentumSlope,profile,B,zero_smul,add_zero] using! hh

lemma profileMomentumSlope_norm {z : ℂ} (hz : z∈primaryStrip m)
    {ξ : Ambient d} (hb : D.b ξ≠0) (v : Ambient d) :
    let s := actualPrimaryOffset D.E D.r ξ D.j D.σ z
    ‖D.profileMomentumSlope z ξ v‖≤
      ((32*‖s‖+24*liftedParameterLipschitzConstant D.t)*‖D.parameterMomentumSlope ξ v‖+
        16*‖D.offsetMomentumSlope z ξ v‖)*liftedProfile D.t (D.B ξ) s.re := by
  dsimp only
  let s := actualPrimaryOffset D.E D.r ξ D.j D.σ z
  have hs := D.offset_narrow_strip hb hz.1.le hz.2.le
  have hB := gradientLiftWeight_half_le D.R D.e ξ
  have hP := mul_le_mul_of_nonneg_right
    (complexLiftedProfileParameterDerivative_norm D.t (D.B ξ) hB hs)
    (norm_nonneg (D.parameterMomentumSlope ξ v))
  have hS := mul_le_mul_of_nonneg_right
    (complexLiftedProfileSlope_norm D.t (D.B ξ) hB hs)
    (norm_nonneg (D.offsetMomentumSlope z ξ v))
  unfold profileMomentumSlope
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real]
  exact (add_le_add hP hS).trans_eq (by ring)

end PrimaryProfileData

def correctedProfileCurveSlope (l : ℝ) (B b : ℝ) (γ q q' : ℂ) : ℂ :=
  (1+γ/(1+(B:ℂ))*rationalCorrectionSlope l q)*q'-
    γ*(b:ℂ)/(1+(B:ℂ))^2*rationalCorrection l q

lemma correctedProfile_hasDerivAt_curve {l : ℝ} (hl : 0<l)
    (B : ℝ → ℝ) (q : ℝ → ℂ) (b : ℝ) (q' γ : ℂ)
    (hpos : ∀ τ,0<B τ) (hB : HasDerivAt B b 0)
    (hq : HasDerivAt q q' 0) (hre : 0≤(q 0).re) :
    HasDerivAt (fun τ => correctedProfile l ⟨B τ,hpos τ⟩ γ (q τ))
      (correctedProfileCurveSlope l (B 0) b γ (q 0) q') 0 := by
  have hd : (1:ℂ)+(B 0:ℂ)≠0 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [hpos 0])
  have hk := (hasDerivAt_rationalCorrection hl hre).scomp 0 hq
  have hh := hq.add (((hasDerivAt_const (0:ℝ) γ).div
    (hB.ofReal_comp.const_add 1) hd).mul hk)
  convert! hh using 1
  unfold correctedProfileCurveSlope
  simp only [Function.comp_apply,Pi.div_apply,smul_eq_mul]
  field_simp
  ring

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

def correctedProfileMomentumSlope (l : ℝ) (γ z : ℂ) (ξ v : Ambient d) : ℂ :=
  correctedProfileCurveSlope l (D.B ξ).val (D.parameterMomentumSlope ξ v)
    γ (D.profile z ξ) (D.profileMomentumSlope z ξ v)

lemma correctedProfile_hasDerivAt_momentum {l : ℝ} (hl : 0<l)
    (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m) {ξ : Ambient d} (hb : D.b ξ≠0)
    (v : Ambient d) (hbranch : (D.B ξ).val≠1) :
    HasDerivAt (fun τ : ℝ => correctedProfile l (D.B (ξ+τ • v)) γ
      (D.profile z (ξ+τ • v))) (D.correctedProfileMomentumSlope l γ z ξ v) 0 := by
  simpa only [correctedProfileMomentumSlope,zero_smul,add_zero,B] using!
    correctedProfile_hasDerivAt_curve hl
      (fun τ : ℝ => gradientLiftWeight D.R D.e (ξ+τ • v))
      (fun τ : ℝ => D.profile z (ξ+τ • v))
      (D.parameterMomentumSlope ξ v) (D.profileMomentumSlope z ξ v) γ
      (fun _ => gradientLiftWeight_pos _ _ _)
      (D.parameter_hasDerivAt_momentum ξ v) (D.profile_hasDerivAt_momentum hz hb v hbranch)
      (by simpa using (D.profile_re_pos hb hz.1.le hz.2.le).le)

def correctedRawMomentumSlope (l : ℝ) (γ z : ℂ) (ξ v : Ambient d) : ℂ :=
  (D.b ξ:ℂ)^2*D.correctedProfileMomentumSlope l γ z ξ v+
    (2*D.b ξ*deriv (fun τ : ℝ => D.b (ξ+τ • v)) 0:ℝ)*
      correctedProfile l (D.B ξ) γ (D.profile z ξ)

def correctedMomentumMatrix (l : ℝ) (γ z : ℂ) (ξ v : Ambient d) :
    Matrix (Fin (K+1)) (Fin (K+1)) ℂ :=
  D.correctedRawMomentumSlope l γ z ξ v • gradientLiftProjector D.R D.e ξ+
    D.correctedRaw l γ z ξ •
      deriv (fun τ : ℝ => gradientLiftProjector D.R D.e (ξ+τ • v)) 0

end PrimaryProfileData

set_option maxHeartbeats 700000 in
/-- Product-rule derivative of the main-band corrected matrix
in an arbitrary original real momentum direction. The statement is on
its nonzero support and excludes the null branch sphere B=1. -/
theorem actual_primary_corrected_matrix_hasDerivAt_momentum {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient (n+((J+1)+K)))
    (hb : primaryAmbientMainWeight e he m ρ σ ξ≠0)
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ≠1) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    HasDerivAt (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v))
      (D.correctedMomentumMatrix l γ z ξ v) 0 := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
  have hb' : HasDerivAt (fun τ : ℝ => D.b (ξ+τ • v))
      (deriv (fun τ : ℝ => D.b (ξ+τ • v)) 0) 0 :=
    (primaryAmbientMainWeight_curve_bound (m := m) e he hρ hσ ξ v).1.hasDerivAt
  have hq := D.correctedProfile_hasDerivAt_momentum hl γ hz hb v hbranch
  have hr := (hb'.ofReal_comp.pow 2).mul hq
  have hA := ((differentiable_gradientLiftProjector_line D.R D.e ξ v) 0).hasDerivAt
  have hh := hr.smul hA
  have hs : D.correctedRawMomentumSlope l γ z ξ v=
      (2*(D.b ξ:ℂ)*
        ((deriv (fun τ : ℝ => D.b (ξ+τ • v)) 0:ℝ):ℂ))*
          correctedProfile l (D.B ξ) γ (D.profile z ξ)+
        (D.b ξ:ℂ)^2*D.correctedProfileMomentumSlope l γ z ξ v := by
    dsimp only [PrimaryProfileData.correctedRawMomentumSlope]
    simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  rw [PrimaryProfileData.correctedMomentumMatrix,hs]
  simpa only [PrimaryProfileData.correctedMatrix,PrimaryProfileData.correctedExtension,
    primaryClip_eq hz,PrimaryProfileData.correctedRaw,zero_smul,add_zero,
    Pi.mul_apply,Pi.smul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    add_comm] using! hh

end HighDimPolya

end
end

/-! ## Momentum derivative at zero-cutoff points

A squared smooth cutoff times a locally bounded matrix has derivative
zero wherever the cutoff vanishes. The local bound below is proved
for the corrected extension, with the b² factor retained.
No regularity of the uncut profile at a zero-cutoff point is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Filter Set Asymptotics
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

lemma profile_clip_norm_bound {ξ : Ambient d} (hb : D.b ξ≠0) (z : ℂ) :
    ‖D.profile (primaryClip m z) ξ‖≤
      D.boundConstant*liftedTrialSymbol D.E D.t D.R D.e D.r ξ := by
  let w := primaryClip m z
  let c := ‖ξ+D.r‖^2-D.E
  let h := D.σ*(ξ+D.r) D.j
  have hw := primaryClip_bounds m z
  have hs := D.offset_narrow_strip hb hw.1 hw.2
  have hn := (complexLiftedProfile_strip_comparison D.t (D.B ξ) hs).1
  have hh := D.support ξ hb
  have hh' := actual_primary_direction_bounds D.r ξ D.j D.hσ hh.1 hh.2 D.hr
  change (1:ℝ)/40-1/1000≤h ∧ h ≤ (m:ℝ)+11/10+1/1000 at hh'
  have hreal : c-((m:ℝ)+3)≤(primaryOffset c h w).re := by
    have hu : |w.im|≤1 := hw.2.trans (primaryStripHeight_le_one m)
    have hx : |w.re|≤1/1000 := hw.1
    have hhpos : 0<h := by linarith [hh'.1]
    have hhhi : h≤(m:ℝ)+2 := by linarith [hh'.2]
    have hp := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hhpos.le
    have hp' := mul_le_mul_of_nonneg_right hhhi (by norm_num : (0:ℝ)≤1/1000)
    have hsq : w.im^2≤1 := by nlinarith [(abs_le.mp hu).1,(abs_le.mp hu).2]
    rw [primaryOffset_re]
    nlinarith [sq_nonneg w.re,Nat.cast_nonneg (α := ℝ) m]
  have hq := (strictAnti_liftedProfile D.t (D.B ξ)).antitone hreal
  have hshift := liftedProfile_backward_shift_le D.t (D.B ξ)
    (gradientLiftWeight_half_le _ _ _) c (by positivity : 0≤(m:ℝ)+3)
  change ‖complexLiftedProfile D.t (D.B ξ) (primaryOffset c h w)‖≤
    4*Real.exp (8*((m:ℝ)+3))*liftedProfile D.t (D.B ξ) c
  change ‖complexLiftedProfile D.t (D.B ξ) (primaryOffset c h w)‖≤
    4*liftedProfile D.t (D.B ξ) (primaryOffset c h w).re at hn
  change liftedProfile D.t (D.B ξ) (primaryOffset c h w).re≤
    liftedProfile D.t (D.B ξ) (c-((m:ℝ)+3)) at hq
  nlinarith only [hn,hq,hshift]

lemma correctedMatrix_norm_bound_square (hR : D.R≠0) {l : ℝ} (hl : 0<l)
    (γ z : ℂ) (ξ : Ambient d) :
    ‖D.correctedMatrix l γ z ξ‖≤D.b ξ^2*
      (((1+‖γ‖)*D.boundConstant)*liftedTrialSymbol D.E D.t D.R D.e D.r ξ) := by
  rw [D.correctedMatrix_norm hR]
  by_cases hb : D.b ξ=0
  · simp only [correctedExtension,correctedRaw,hb,Complex.ofReal_zero,
      zero_pow (by norm_num : 2≠0),zero_mul,norm_zero,le_refl]
  · have hc := correctedProfile_norm_le hl (D.B ξ) γ
      (D.profile_re_pos hb (primaryClip_bounds m z).1 (primaryClip_bounds m z).2).le
    have hh := (mul_le_mul_of_nonneg_left
      (hc.trans (mul_le_mul_of_nonneg_left (D.profile_clip_norm_bound hb z)
        (by positivity : 0≤1+‖γ‖))) (sq_nonneg (D.b ξ)))
    rw [correctedExtension,correctedRaw,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
    exact hh.trans_eq (by ring)

lemma correctedMomentumMatrix_eq_zero {ξ : Ambient d} (hb : D.b ξ=0)
    (l : ℝ) (γ z : ℂ) (v : Ambient d) :
    D.correctedMomentumMatrix l γ z ξ v=0 := by
  simp only [correctedMomentumMatrix,correctedRawMomentumSlope,correctedRaw,hb,
    Complex.ofReal_zero,zero_pow (by norm_num : 2≠0),zero_mul,mul_zero,
    zero_smul,add_zero]

end PrimaryProfileData

/-- A direct little-o proof. The zero derivative is the derivative of
the product, and is not obtained from the default value of deriv. -/
lemma hasDerivAt_zero_of_square_cutoff_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (b H : ℝ → ℝ) (f : ℝ → F) {b' : ℝ}
    (hb : HasDerivAt b b' 0) (hb0 : b 0=0) (hH : ContinuousAt H 0)
    (hH0 : ∀ τ,0≤H τ) (hbound : ∀ τ,‖f τ‖≤b τ^2*H τ) :
    HasDerivAt f 0 0 := by
  have hf0 : f 0=0 := by
    apply norm_eq_zero.mp
    have hh := hbound 0
    simp only [hb0,zero_pow (by norm_num : 2≠0),zero_mul] at hh
    exact le_antisymm hh (norm_nonneg _)
  have hsmall : b =o[𝓝 0] (fun _ : ℝ => (1:ℝ)) :=
    (isLittleO_one_iff (F := ℝ)).mpr (by
      have hh : Tendsto b (𝓝 0) (𝓝 (b 0)) := hb.continuousAt
      rwa [hb0] at hh)
  have hbig : b =O[𝓝 0] (fun τ : ℝ => τ) := by
    simpa only [hb0,sub_zero] using hb.isBigO_sub
  have hsq : (fun τ : ℝ => b τ^2) =o[𝓝 0] (fun τ : ℝ => τ) := by
    simpa only [Pi.mul_apply,one_mul,pow_two] using hsmall.mul_isBigO hbig
  have hprod : (fun τ : ℝ => b τ^2*H τ) =o[𝓝 0] (fun τ : ℝ => τ) := by
    simpa only [Pi.mul_apply,mul_one] using hsq.mul_isBigO (hH.isBigO_one ℝ)
  have hf : f =O[𝓝 0] (fun τ : ℝ => b τ^2*H τ) := by
    apply IsBigO.of_bound 1
    exact Eventually.of_forall fun τ => by
      simpa only [one_mul,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hH0 τ))]
        using hbound τ
  apply HasDerivAt.of_isLittleO
  simpa only [hf0,sub_zero,smul_zero] using hf.trans_isLittleO hprod

set_option maxHeartbeats 600000 in
/-- At every zero of the main cutoff, even on B=1, the actual
corrected matrix momentum curve has derivative zero. -/
theorem actual_primary_corrected_matrix_hasDerivAt_momentum_zero {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ z : ℂ) (ξ v : Ambient (n+((J+1)+K)))
    (hb : primaryAmbientMainWeight e he m ρ σ ξ=0) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    HasDerivAt (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v)) 0 0 := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
  let H := fun τ : ℝ => ((1+‖γ‖)*D.boundConstant)*
    liftedTrialSymbol D.E D.t D.R D.e D.r (ξ+τ • v)
  have hR : D.R≠0 := (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)/2)).ne'
  have hH : Continuous H := continuous_const.mul
    ((continuous_liftedTrialSymbol D.E D.t D.R D.e D.r).comp (by fun_prop))
  have hH0 (τ : ℝ) : 0≤H τ := by
    dsimp only [H,PrimaryProfileData.boundConstant]
    positivity [liftedTrialSymbol_pos D.E D.t D.R D.e D.r (ξ+τ • v)]
  exact hasDerivAt_zero_of_square_cutoff_bound
    (fun τ : ℝ => D.b (ξ+τ • v)) H
    (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v))
    (primaryAmbientMainWeight_curve_bound (m := m) e he hρ hσ ξ v).1.hasDerivAt
    (by simpa only [D,actualPrimaryProfileData,zero_smul,add_zero] using hb) hH.continuousAt hH0
    (fun τ => D.correctedMatrix_norm_bound_square hR hl γ z (ξ+τ • v))

set_option maxHeartbeats 650000 in
/-- The corrected momentum product rule now holds at every point off
the previously proved null sphere B=1, with no nonzero-cutoff premise. -/
theorem actual_primary_corrected_matrix_hasDerivAt_momentum_full {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient (n+((J+1)+K)))
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ≠1) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    HasDerivAt (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v))
      (D.correctedMomentumMatrix l γ z ξ v) 0 := by
  dsimp only
  by_cases hb : primaryAmbientMainWeight e he m ρ σ ξ=0
  · let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    have hh := actual_primary_corrected_matrix_hasDerivAt_momentum_zero
      hK e he t hscale hρ hρ' hσ hl γ z ξ v hb
    rw [D.correctedMomentumMatrix_eq_zero hb l γ z v]
    exact hh
  · exact actual_primary_corrected_matrix_hasDerivAt_momentum
      hK e he t hscale hρ hρ' hσ hl γ hz ξ v hb hbranch

set_option maxHeartbeats 650000 in
/-- The branch sphere is removed using its actual original Fourier
measure zero. The derivative is proved to exist almost everywhere
before its equality with the product rule is used. -/
theorem actual_primary_corrected_matrix_momentum_ae {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    ∀ᵐ ξ ∂angularFrequencyMeasure (n+((J+1)+K)),
      HasDerivAt (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v))
        (D.correctedMomentumMatrix l γ z ξ v) 0 ∧
      deriv (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v)) 0=
        D.correctedMomentumMatrix l γ z ξ v := by
  dsimp only
  filter_upwards [primary_gradientLiftWeight_ae_ne_one hK e he] with ξ hξ
  have hh := actual_primary_corrected_matrix_hasDerivAt_momentum_full
    hK e he t hscale hρ hρ' hσ hl γ hz ξ v hξ
  exact ⟨hh,hh.deriv⟩

end HighDimPolya

end
end

/-! ## Bounds for the complete corrected momentum derivative

All factors of b² Q Pi are retained. The polynomial radial term and the
directional inner product are kept separate for their different mass
estimates. The active complex coordinate is frozen in the strip.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace Topology Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

lemma primaryStrip_norm_le_two {m : ℕ} {z : ℂ} (hz : z∈primaryStrip m) :
    ‖z‖≤2 := by
  have hh := Complex.norm_le_abs_re_add_abs_im z
  have him : |z.im|≤1 := hz.2.le.trans (primaryStripHeight_le_one m)
  linarith [hz.1.le]

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

lemma offset_norm_polynomial {z : ℂ} (hz : z∈primaryStrip m)
    {ξ : Ambient d} (hb : D.b ξ≠0) :
    ‖actualPrimaryOffset D.E D.r ξ D.j D.σ z‖≤
      (4*(m:ℝ)+13)*(1+|‖ξ+D.r‖^2-D.E|) := by
  let c := ‖ξ+D.r‖^2-D.E
  let h := D.σ*(ξ+D.r) D.j
  have hh := D.support ξ hb
  have hh' := actual_primary_direction_bounds D.r ξ D.j D.hσ hh.1 hh.2 D.hr
  change (1:ℝ)/40-1/1000≤h ∧ h ≤ (m:ℝ)+11/10+1/1000 at hh'
  have habs : |h|≤(m:ℝ)+2 := by
    rw [abs_of_nonneg (by linarith [hh'.1] : 0≤h)]
    linarith [hh'.2]
  have htri := (norm_add_le ((c:ℂ)+2*(h:ℂ)*z) (z^2)).trans
    (add_le_add (norm_add_le (c:ℂ) (2*(h:ℂ)*z)) (le_refl ‖z^2‖))
  change ‖actualPrimaryOffset D.E D.r ξ D.j D.σ z‖≤_ at htri
  simp only [norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs] at htri
  have hz2 := primaryStrip_norm_le_two hz
  have hp := pow_le_pow_left₀ (norm_nonneg z) hz2 2
  have hm := mul_le_mul habs hz2 (norm_nonneg z) (by positivity : 0≤(m:ℝ)+2)
  nlinarith only [htri,hp,hm,abs_nonneg c,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (abs_nonneg c)]

lemma profile_real_offset_bound {z : ℂ} (hz : z∈primaryStrip m)
    {ξ : Ambient d} (hb : D.b ξ≠0) :
    liftedProfile D.t (D.B ξ) (actualPrimaryOffset D.E D.r ξ D.j D.σ z).re≤
      D.boundConstant*liftedTrialSymbol D.E D.t D.R D.e D.r ξ := by
  let c := ‖ξ+D.r‖^2-D.E
  let h := D.σ*(ξ+D.r) D.j
  have hh := D.support ξ hb
  have hh' := actual_primary_direction_bounds D.r ξ D.j D.hσ hh.1 hh.2 D.hr
  change (1:ℝ)/40-1/1000≤h ∧ h ≤ (m:ℝ)+11/10+1/1000 at hh'
  have hreal : c-((m:ℝ)+3)≤(primaryOffset c h z).re := by
    have hu : |z.im|≤1 := hz.2.le.trans (primaryStripHeight_le_one m)
    have hx : |z.re|≤1/1000 := hz.1.le
    have hhpos : 0<h := by linarith [hh'.1]
    have hhhi : h≤(m:ℝ)+2 := by linarith [hh'.2]
    have hp := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hhpos.le
    have hp' := mul_le_mul_of_nonneg_right hhhi (by norm_num : (0:ℝ)≤1/1000)
    have hsq : z.im^2≤1 := by nlinarith [(abs_le.mp hu).1,(abs_le.mp hu).2]
    rw [primaryOffset_re]
    nlinarith [sq_nonneg z.re,Nat.cast_nonneg (α := ℝ) m]
  have hq := (strictAnti_liftedProfile D.t (D.B ξ)).antitone hreal
  have hshift := liftedProfile_backward_shift_le D.t (D.B ξ)
    (gradientLiftWeight_half_le _ _ _) c (by positivity : 0≤(m:ℝ)+3)
  change liftedProfile D.t (D.B ξ) (primaryOffset c h z).re≤
    4*Real.exp (8*((m:ℝ)+3))*liftedProfile D.t (D.B ξ) c
  exact (hq.trans hshift).trans (by
    have hpos := liftedProfile_pos D.t (D.B ξ) c
    nlinarith only [mul_pos (Real.exp_pos (8*((m:ℝ)+3))) hpos])

lemma offsetMomentumSlope_norm {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient d) (hv : ‖v‖≤1) :
    ‖D.offsetMomentumSlope z ξ v‖≤2*|⟪ξ+D.r,v⟫_ℝ|+4 := by
  have hj : |v D.j|≤1 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le v D.j).trans hv
  have hσ : |D.σ|=1 := by rcases D.hσ with h | h <;> rw [h] <;> norm_num
  have hz2 := primaryStrip_norm_le_two hz
  have hm := mul_le_mul hj hz2 (norm_nonneg z) (by norm_num : (0:ℝ)≤1)
  have hh := norm_add_le ((2*⟪ξ+D.r,v⟫_ℝ:ℝ):ℂ)
    (2*(D.σ*v D.j:ℝ)*z)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    show |(2:ℝ)|=2 by norm_num,
    Complex.norm_ofNat,hσ,one_mul] at hh
  exact hh.trans (by nlinarith only [hm])

lemma correctedProfileCurveSlope_norm {l : ℝ} (hl : 0<l)
    (B : {b : ℝ // 0<b}) (b : ℝ) (γ q q' : ℂ) (hq : 0≤q.re) :
    ‖correctedProfileCurveSlope l B.val b γ q q'‖≤
      (1+‖γ‖*(1+4/l))*‖q'‖+‖γ‖*‖b‖*‖q‖ := by
  have hden : ‖1+(B.val:ℂ)‖=1+B.val := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by linarith [B.property] : 0<1+B.val)]
  have hd : ‖γ/(1+(B.val:ℂ))‖≤‖γ‖ := by
    rw [norm_div,hden]
    exact div_le_self (norm_nonneg _) (by linarith [B.property])
  have hcoef : ‖1+γ/(1+(B.val:ℂ))*rationalCorrectionSlope l q‖≤
      1+‖γ‖*(1+4/l) :=
    (norm_add_le _ _).trans (by
      simp only [norm_one,norm_mul]
      exact add_le_add (le_refl (1:ℝ)) (mul_le_mul hd (rationalCorrectionSlope_norm_le hl hq)
        (norm_nonneg _) (norm_nonneg _)))
  have hdiv : ‖γ*(b:ℂ)/(1+(B.val:ℂ))^2‖≤‖γ‖*‖b‖ := by
    rw [norm_div,norm_mul,Complex.norm_real,norm_pow,hden]
    apply div_le_self (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith only [B.property]
  unfold correctedProfileCurveSlope
  apply (norm_sub_le _ _).trans
  simp only [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hcoef (norm_nonneg q'))
    ((mul_le_mul hdiv ((rationalCorrection_norm_le hl hq).trans (min_le_right _ _))
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring))

end PrimaryProfileData

lemma actual_primary_parameterMomentumSlope_eq {n J K m : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (ξ v : Ambient (n+((J+1)+K))) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    D.parameterMomentumSlope ξ v=
      2*⟪(primarySupportFrame e he ξ).1.1,(primarySupportFrame e he v).1.1⟫_ℝ/(K:ℝ) := by
  dsimp only [PrimaryProfileData.parameterMomentumSlope,actualPrimaryProfileData]
  let Q := primarySupportFrame e he
  have hh := (((hasDerivAt_id (0:ℝ)).smul_const (Q v).1.1).const_add
    (Q ξ).1.1).norm_sq.div_const (K:ℝ) |>.const_add (1/2)
  have hd : HasDerivAt (fun τ : ℝ => gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) (ξ+τ • v))
      (2*⟪(Q ξ).1.1,(Q v).1.1⟫_ℝ/(K:ℝ)) 0 := by
    convert! hh using 1
    · funext τ
      rw [primary_gradientLiftWeight_eq hK e he]
      simp only [Q,map_add,map_smul,Prod.fst_add]
      rfl
    · simp
  exact hd.deriv

def primaryMomentumProfileCoefficient (t : ℝ) (m : ℕ) : ℝ :=
  64*(4*(m:ℝ)+13)+48*liftedParameterLipschitzConstant t+64

lemma primaryMomentumProfileCoefficient_nonneg (t : ℝ) (m : ℕ) :
    0≤primaryMomentumProfileCoefficient t m := by
  dsimp only [primaryMomentumProfileCoefficient]
  positivity [liftedParameterLipschitzConstant_pos t]

set_option maxHeartbeats 650000 in
lemma actual_primary_profileMomentumSlope_norm {n J K m : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {z : ℂ} (hz : z∈primaryStrip m) (ξ v : Ambient (n+((J+1)+K)))
    (hv : ‖v‖≤1) (hb : primaryAmbientMainWeight e he m ρ σ ξ≠0) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    ‖D.profileMomentumSlope z ξ v‖≤D.boundConstant*
      (primaryMomentumProfileCoefficient t m*(1+(D.B ξ).val)*
        (1+|‖ξ‖^2-D.E|)+32*|⟪ξ,v⟫_ℝ|)*
          liftedTrialSymbol D.E D.t D.R D.e 0 ξ := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
  let s := actualPrimaryOffset D.E D.r ξ D.j D.σ z
  let c := |‖ξ‖^2-D.E|
  let B := (D.B ξ).val
  let P := primaryMomentumProfileCoefficient t m
  have hparam : ‖D.parameterMomentumSlope ξ v‖≤2*(1+B) := by
    rw [actual_primary_parameterMomentumSlope_eq hK e he t hscale hρ hρ' hσ]
    exact primary_parameter_direction_norm hK e he ξ v hv
  have hs : ‖s‖≤(4*(m:ℝ)+13)*(1+c) := by
    simpa only [s,c,D,actualPrimaryProfileData,add_zero] using D.offset_norm_polynomial hz hb
  have hoff : ‖D.offsetMomentumSlope z ξ v‖≤2*|⟪ξ,v⟫_ℝ|+4 := by
    simpa only [D,actualPrimaryProfileData,add_zero] using D.offsetMomentumSlope_norm hz ξ v hv
  have hB : 0<B := (D.B ξ).property
  have hc : 0≤c := abs_nonneg _
  have hL := (liftedParameterLipschitzConstant_pos t).le
  have hpol : (32*‖s‖+24*liftedParameterLipschitzConstant D.t)*
      ‖D.parameterMomentumSlope ξ v‖+16*‖D.offsetMomentumSlope z ξ v‖≤
      P*(1+B)*(1+c)+32*|⟪ξ,v⟫_ℝ| := by
    have hh := add_le_add (mul_le_mul
      (show 32*‖s‖+24*liftedParameterLipschitzConstant D.t≤
        32*((4*(m:ℝ)+13)*(1+c))+24*liftedParameterLipschitzConstant t by
          change 32*‖s‖+24*liftedParameterLipschitzConstant t≤_
          linarith only [hs]) hparam (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hoff (by norm_num : (0:ℝ)≤16))
    apply hh.trans
    dsimp only [P,primaryMomentumProfileCoefficient]
    nlinarith only [hB,hc,hL,mul_nonneg hB.le hc,
      mul_nonneg hL hc,mul_nonneg hL (mul_nonneg hB.le hc)]
  have hq := D.profile_real_offset_bound hz hb
  have hh := (D.profileMomentumSlope_norm hz hb v).trans
    (mul_le_mul_of_nonneg_right hpol (liftedProfile_pos D.t (D.B ξ) s.re).le)
  apply hh.trans
  have hp : 0≤P*(1+B)*(1+c)+32*|⟪ξ,v⟫_ℝ| := by
    dsimp only [P]
    positivity [primaryMomentumProfileCoefficient_nonneg t m]
  convert mul_le_mul_of_nonneg_left hq hp using 1;
    dsimp only [s,c,B,P,D,actualPrimaryProfileData]; ring

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

lemma measurable_parameterMomentumSlope (v : Ambient d) :
    Measurable (fun ξ => D.parameterMomentumSlope ξ v) :=
  measurable_lineDeriv (𝕜 := ℝ) (v := v) (continuous_gradientLiftWeight D.R D.e)

lemma measurable_profileMomentumSlope (z : ℂ) (v : Ambient d) :
    Measurable (fun ξ => D.profileMomentumSlope z ξ v) := by
  have hB := (continuous_gradientLiftWeight D.R D.e).measurable
  have hs : Measurable (fun ξ : Ambient d =>
      actualPrimaryOffset D.E D.r ξ D.j D.σ z) := by
    dsimp only [actualPrimaryOffset,primaryOffset]
    fun_prop
  have hb := Complex.continuous_ofReal.measurable.comp (D.measurable_parameterMomentumSlope v)
  have ha : Measurable (fun ξ : Ambient d => D.offsetMomentumSlope z ξ v) := by
    dsimp only [offsetMomentumSlope]
    fun_prop
  exact ((measurable_complexLiftedProfileParameterDerivative D.t D.B _ hB hs).mul hb).add
    ((measurable_complexLiftedProfileSlope D.t D.B _ hB hs).mul ha)

lemma measurable_correctedMomentumMatrix (hb : Continuous D.b)
    (l : ℝ) (γ z : ℂ) (v : Ambient d) :
    Measurable (fun ξ => D.correctedMomentumMatrix l γ z ξ v) := by
  have hq := D.measurable_profile z
  have hq' := D.measurable_profileMomentumSlope z v
  have hB := Complex.continuous_ofReal.measurable.comp
    (continuous_gradientLiftWeight D.R D.e).measurable
  have hB' := Complex.continuous_ofReal.measurable.comp (D.measurable_parameterMomentumSlope v)
  have hk : Measurable (fun ξ => rationalCorrection l (D.profile z ξ)) := by
    unfold rationalCorrection
    exact (hq.div (measurable_const.add hq)).mul
      (((hq.sub measurable_const).div (hq.add measurable_const)).pow_const 2)
  have hk' : Measurable (fun ξ => rationalCorrectionSlope l (D.profile z ξ)) := by
    unfold rationalCorrectionSlope
    measurability
  have hQ' : Measurable (fun ξ => D.correctedProfileMomentumSlope l γ z ξ v) := by
    unfold correctedProfileMomentumSlope correctedProfileCurveSlope
    exact ((measurable_const.add
      ((measurable_const.div (measurable_const.add hB)).mul hk')).mul hq').sub
        (((measurable_const.mul hB').div ((measurable_const.add hB).pow_const 2)).mul hk)
  have hQ : Measurable (fun ξ => correctedProfile l (D.B ξ) γ (D.profile z ξ)) :=
    hq.add ((measurable_const.div (measurable_const.add hB)).mul hk)
  have hbc := Complex.continuous_ofReal.measurable.comp hb.measurable
  have hbd := measurable_lineDeriv (𝕜 := ℝ) (v := v) hb
  have hbr : Measurable (fun ξ : Ambient d =>
      ((2*D.b ξ*deriv (fun τ : ℝ => D.b (ξ+τ • v)) 0:ℝ):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul hb.measurable).mul hbd)
  have hraw : Measurable (fun ξ => D.correctedRawMomentumSlope l γ z ξ v) :=
    ((hbc.pow_const 2).mul hQ').add (hbr.mul hQ)
  exact (hraw.smul (differentiable_gradientLiftProjector D.R D.e).continuous.measurable).add
    ((D.measurable_correctedRaw l γ z).smul
      (measurable_lineDeriv (𝕜 := ℝ) (v := v)
        (differentiable_gradientLiftProjector D.R D.e).continuous))

lemma correctedMomentumMatrix_norm_product_bound (hR : D.R≠0)
    (l : ℝ) (γ z : ℂ) (ξ v : Ambient d) {L : ℝ}
    (_hL : 0≤L) (hb' : ‖deriv (fun τ : ℝ => D.b (ξ+τ • v)) 0‖≤L)
    (hPi : ‖deriv (fun τ : ℝ => gradientLiftProjector D.R D.e (ξ+τ • v)) 0‖≤3) :
    ‖D.correctedMomentumMatrix l γ z ξ v‖≤
      ‖D.correctedProfileMomentumSlope l γ z ξ v‖+
        (2*L+3)*‖correctedProfile l (D.B ξ) γ (D.profile z ξ)‖ := by
  have hb1 := D.hb_bound ξ
  have hb2 : |D.b ξ|^2≤1 := by nlinarith only [hb1,abs_nonneg (D.b ξ)]
  have htw : ‖((2*D.b ξ*deriv (fun τ : ℝ => D.b (ξ+τ • v)) 0:ℝ):ℂ)‖≤2*L := by
    simp only [Complex.norm_real,norm_mul,Real.norm_eq_abs,show |(2:ℝ)|=2 by norm_num]
    have hh := mul_le_mul hb1 (show |deriv (fun τ : ℝ => D.b (ξ+τ • v)) 0|≤L
      from by simpa only [Real.norm_eq_abs] using hb') (abs_nonneg _) (by norm_num)
    nlinarith only [hh]
  have hraw : ‖D.correctedRawMomentumSlope l γ z ξ v‖≤
      ‖D.correctedProfileMomentumSlope l γ z ξ v‖+
        2*L*‖correctedProfile l (D.B ξ) γ (D.profile z ξ)‖ := by
    unfold correctedRawMomentumSlope
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right
        (by simpa only [Complex.norm_real,norm_mul,Real.norm_eq_abs] using htw) (norm_nonneg _))
  have hbase : ‖D.correctedRaw l γ z ξ‖≤
      ‖correctedProfile l (D.B ξ) γ (D.profile z ξ)‖ := by
    rw [correctedRaw,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb2 (norm_nonneg _)
  unfold correctedMomentumMatrix
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,gradientLiftProjector_norm D.R hR D.e ξ,mul_one]
  exact (add_le_add hraw (mul_le_mul hbase hPi (norm_nonneg _) (norm_nonneg _))).trans_eq
    (by ring)

end PrimaryProfileData

def primaryMomentumCorrectionCoefficient (l : ℝ) (γ : ℂ) : ℝ :=
  1+‖γ‖*(1+4/l)

def primaryMomentumMatrixCoefficient (J m : ℕ) (ρ t l : ℝ) (γ : ℂ) : ℝ :=
  primaryMomentumCorrectionCoefficient l γ*primaryMomentumProfileCoefficient t m+
    2*‖γ‖+(2*primaryPathDerivativeBound J m ρ+3)*(1+‖γ‖)

lemma primaryMomentumCorrectionCoefficient_nonneg {l : ℝ} (hl : 0<l) (γ : ℂ) :
    0≤primaryMomentumCorrectionCoefficient l γ := by
  dsimp only [primaryMomentumCorrectionCoefficient]
  positivity

lemma primaryMomentumMatrixCoefficient_nonneg (J m : ℕ) {ρ l : ℝ}
    (hρ : 0<ρ) (t : ℝ) (hl : 0<l) (γ : ℂ) :
    0≤primaryMomentumMatrixCoefficient J m ρ t l γ := by
  dsimp only [primaryMomentumMatrixCoefficient]
  positivity [primaryMomentumCorrectionCoefficient_nonneg hl γ,
    primaryMomentumProfileCoefficient_nonneg t m,primaryPathDerivativeBound_nonneg J m hρ]

set_option maxHeartbeats 900000 in
/-- The complete actual matrix derivative, on the whole original
momentum space. No cutoff or branch exclusion is imposed in this bound. -/
theorem actual_primary_correctedMomentumMatrix_norm {n J K m : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    ‖D.correctedMomentumMatrix l γ z ξ v‖≤D.boundConstant*
      (primaryMomentumMatrixCoefficient J m ρ t l γ*(1+(D.B ξ).val)*
        (1+|‖ξ‖^2-D.E|)+
          32*primaryMomentumCorrectionCoefficient l γ*|⟪ξ,v⟫_ℝ|)*
            liftedTrialSymbol D.E D.t D.R D.e 0 ξ := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
  let a := primaryMomentumCorrectionCoefficient l γ
  let P := primaryMomentumProfileCoefficient t m
  let L := primaryPathDerivativeBound J m ρ
  let C := D.boundConstant
  let T := (1+(D.B ξ).val)*(1+|‖ξ‖^2-D.E|)
  let q := liftedTrialSymbol D.E D.t D.R D.e 0 ξ
  have ha : 0≤a := primaryMomentumCorrectionCoefficient_nonneg hl γ
  have hL : 0≤L := primaryPathDerivativeBound_nonneg J m hρ
  have hC : 0≤C := by dsimp only [C,PrimaryProfileData.boundConstant]; positivity
  have hq : 0≤q := (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have hT : 1≤T := by
    dsimp only [T]
    nlinarith only [(D.B ξ).property,abs_nonneg (‖ξ‖^2-D.E),
      mul_nonneg (D.B ξ).property.le (abs_nonneg (‖ξ‖^2-D.E))]
  by_cases hb : D.b ξ=0
  · rw [D.correctedMomentumMatrix_eq_zero hb l γ z v,norm_zero]
    exact mul_nonneg (mul_nonneg hC (add_nonneg
      (mul_nonneg (mul_nonneg (primaryMomentumMatrixCoefficient_nonneg J m hρ t hl γ)
        (by linarith [(D.B ξ).property])) (by positivity))
      (mul_nonneg (mul_nonneg (by norm_num) ha) (abs_nonneg _)))) hq
  have hparam : ‖D.parameterMomentumSlope ξ v‖≤2*T := by
    rw [actual_primary_parameterMomentumSlope_eq hK e he t hscale hρ hρ' hσ]
    have hh := primary_parameter_direction_norm hK e he ξ v hv
    change _≤2*(1+(D.B ξ).val) at hh
    apply hh.trans
    have hB : 0<1+(D.B ξ).val := by linarith [(D.B ξ).property]
    dsimp only [T]
    nlinarith only [hB,abs_nonneg (‖ξ‖^2-D.E)]
  have hqnorm : ‖D.profile z ξ‖≤C*q := by
    simpa only [C,q,D,actualPrimaryProfileData,primaryClip_eq hz] using
      D.profile_clip_norm_bound hb z
  have hqp := actual_primary_profileMomentumSlope_norm hK e he t hscale
    hρ hρ' hσ hz ξ v hv hb
  change ‖D.profileMomentumSlope z ξ v‖≤
    C*(P*(1+(D.B ξ).val)*(1+|‖ξ‖^2-D.E|)+32*|⟪ξ,v⟫_ℝ|)*q at hqp
  have hQ : ‖correctedProfile l (D.B ξ) γ (D.profile z ξ)‖≤(1+‖γ‖)*C*q :=
    ((correctedProfile_norm_le hl (D.B ξ) γ (D.profile_re_pos hb hz.1.le hz.2.le).le).trans
      (mul_le_mul_of_nonneg_left hqnorm (by positivity))).trans_eq (by ring)
  have hQ' : ‖D.correctedProfileMomentumSlope l γ z ξ v‖≤
      C*((a*P+2*‖γ‖)*T+32*a*|⟪ξ,v⟫_ℝ|)*q := by
    have hh := PrimaryProfileData.correctedProfileCurveSlope_norm hl (D.B ξ)
      (D.parameterMomentumSlope ξ v)
      γ (D.profile z ξ) (D.profileMomentumSlope z ξ v) (D.profile_re_pos hb hz.1.le hz.2.le).le
    apply hh.trans
    have hp := add_le_add (mul_le_mul_of_nonneg_left hqp ha)
      (mul_le_mul (mul_le_mul_of_nonneg_left hparam (norm_nonneg γ))
        hqnorm (norm_nonneg _) (by positivity : 0≤‖γ‖*(2*T)))
    convert hp using 1 <;>
      dsimp only [a,primaryMomentumCorrectionCoefficient,P,C,T,q,
        PrimaryProfileData.correctedProfileMomentumSlope]; ring
  have hb' : ‖deriv (fun τ : ℝ => D.b (ξ+τ • v)) 0‖≤L := by
    exact (primaryAmbientMainWeight_curve_bound (m := m) e he hρ hσ ξ v).2.2.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hL)
  have hPi : ‖deriv (fun τ : ℝ => gradientLiftProjector D.R D.e (ξ+τ • v)) 0‖≤3 := by
    have hs := gradientLiftProjector_derivative_sq_source hK D.e D.he ξ v
    have hv2 : ‖v‖^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 2
    have hK1 : (1:ℝ)≤K := by exact_mod_cast hK
    have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
    have hs8 : ‖deriv (fun τ : ℝ =>
        gradientLiftProjector D.R D.e (ξ+τ • v)) 0‖^2≤8 :=
      hs.trans ((div_le_iff₀ hK0).mpr (by nlinarith only [hv2,hK1]))
    nlinarith only [hs8,norm_nonneg
      (deriv (fun τ : ℝ => gradientLiftProjector D.R D.e (ξ+τ • v)) 0)]
  have hR : D.R≠0 := (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)/2)).ne'
  apply (D.correctedMomentumMatrix_norm_product_bound hR l γ z ξ v hL hb' hPi).trans
  have hh := add_le_add hQ' (mul_le_mul_of_nonneg_left hQ (by positivity : 0≤2*L+3))
  have hmore : (2*L+3)*((1+‖γ‖)*C*q)≤(2*L+3)*((1+‖γ‖)*C*q)*T := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hT
      (show 0≤(2*L+3)*((1+‖γ‖)*C*q) by positivity)
  have hfinal := hh.trans (add_le_add (le_refl _) hmore)
  convert hfinal using 1;
    dsimp only [primaryMomentumMatrixCoefficient,a,P,L,C,T,q]; ring

end HighDimPolya

end
end

/-! ## Fourth mass of the complete corrected primary matrix

The zero-cutoff product rule, complex profile parameter/radius
derivatives, rational correction and Pi derivative are consumed together.
The displayed constants retain their explicit index dependence here.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace Topology Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

lemma primaryMomentum_scale_of_fourth {K M : ℕ} {t : ℝ}
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K) :
    4≤(K:ℝ)*profileRatio t :=
  primaryProfile_scale_of_power (M := M+4) (by norm_num : 1≤4)
    (by norm_num at hscale ⊢; exact hscale)

def primaryMomentumFourthMassConstant (J m : ℕ) (ρ t l : ℝ) (γ : ℂ) (M N : ℕ) : ℝ :=
  8*(4*Real.exp (8*((m:ℝ)+3)))^4*
    (primaryMomentumMatrixCoefficient J m ρ t l γ^4*primaryPowerMassConstant t (M+4) (N+4) 4+
      (32*primaryMomentumCorrectionCoefficient l γ)^4*primaryFullDirectionalMassConstant t M N 4)

lemma primaryMomentumFourthMassConstant_nonneg (J m : ℕ) (ρ t l : ℝ) (γ : ℂ) (M N : ℕ) :
    0≤primaryMomentumFourthMassConstant J m ρ t l γ M N := by
  unfold primaryMomentumFourthMassConstant
  positivity [primaryPowerMassConstant_nonneg t (M+4) (N+4) 4,
    primaryFullDirectionalMassConstant_nonneg t M N 4]

set_option maxHeartbeats 1400000 in
/-- Fourth powers of the complete actual corrected momentum matrix are
integrable and have a Weyl-normalized band mass, uniformly in d and v.
The coefficient here depends on J and m. -/
theorem actual_primary_corrected_momentum_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    let W := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(D.B ξ).val)^M*(1+|‖ξ‖^2-D.E|)^N
    Integrable (fun ξ => W ξ*‖D.correctedMomentumMatrix l γ z ξ v‖^4)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,W ξ*‖D.correctedMomentumMatrix l γ z ξ v‖^4
      ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryMomentumFourthMassConstant J m ρ t l γ M N*
        Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  let W := fun ξ : Ambient (n+((J+1)+K)) => (1+(D.B ξ).val)^M*(1+|‖ξ‖^2-D.E|)^N
  let q := liftedTrialSymbol D.E D.t D.R D.e 0
  let S := primaryBandBox J m σ (0:Ambient (J+1))
  let F := fun ξ => W ξ*‖D.correctedMomentumMatrix l γ z ξ v‖^4
  let A := fun ξ : Ambient (n+((J+1)+K)) =>
    if (primarySupportFrame e he ξ).1.2∈S then
      (1+(D.B ξ).val)^(M+4)*(1+|‖ξ‖^2-D.E|)^(N+4)*q ξ^4 else 0
  let Z := fun ξ : Ambient (n+((J+1)+K)) =>
    if (primarySupportFrame e he ξ).1.2∈S then W ξ*q ξ^4*⟪ξ,v⟫_ℝ^4 else 0
  let a := primaryMomentumMatrixCoefficient J m ρ t l γ
  let b := 32*primaryMomentumCorrectionCoefficient l γ
  let C := D.boundConstant
  let G := fun ξ => 8*C^4*(a^4*A ξ+b^4*Z ξ)
  let w := radialWeylDensity (n+((J+1)+K))
  let Δ := Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)
  have ha : 0≤a := primaryMomentumMatrixCoefficient_nonneg J m hρ t hl γ
  have hb : 0≤b := mul_nonneg (by norm_num) (primaryMomentumCorrectionCoefficient_nonneg hl γ)
  have hC : 0≤C := by dsimp only [C,PrimaryProfileData.boundConstant]; positivity
  have hW0 (ξ : Ambient (n+((J+1)+K))) : 0≤W ξ := by
    dsimp only [W]
    positivity [(D.B ξ).property]
  have hq0 (ξ : Ambient (n+((J+1)+K))) : 0≤q ξ := (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have hS : MeasurableSet S := measurableSet_euclideanBox _ _
  have hscaleA : 8*((((M+4:ℕ):ℝ))+4*(4:ℝ)/profileRatio t)≤K := by
    simpa only [show (4:ℝ)*4=16 by norm_num] using hscale
  have hscaleZ : 8*((((M+2:ℕ):ℝ))+4*(4:ℝ)/profileRatio t)≤K := by
    push_cast at hscale ⊢
    linarith only [hscale]
  have hAi : Integrable A (angularFrequencyMeasure (n+((J+1)+K))) :=
    primary_frame_profile_indicator_integrable hK e he D.E t (M+4) (N+4)
      (by norm_num : 1≤4) hscaleA hS
  have hZmass := primary_frame_band_actual_full_fourth_mass (m := m) hn hK e he t M N
    (by norm_num : 1≤4) hscaleZ hdim hretain hσ (0:Ambient (J+1)) (by simp) (by simp) v
  have hZi : Integrable Z (angularFrequencyMeasure (n+((J+1)+K))) := hZmass.1
  have hGi : Integrable G (angularFrequencyMeasure (n+((J+1)+K))) :=
    ((hAi.const_mul (a^4)).add (hZi.const_mul (b^4))).const_mul (8*C^4)
  have hFG (ξ : Ambient (n+((J+1)+K))) : F ξ≤G ξ := by
    by_cases hcut : D.b ξ=0
    · have hzero := D.correctedMomentumMatrix_eq_zero hcut l γ z v
      dsimp only [F]
      rw [hzero,norm_zero,zero_pow (by norm_num : 4≠0),mul_zero]
      dsimp only [G,A,Z,W]
      split <;> positivity [(D.B ξ).property,hq0 ξ]
    · have hs := primaryAmbientMainWeight_support e he hρ hρ' hσ hcut
      have hnrm := actual_primary_correctedMomentumMatrix_norm hK e he t
        (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ hl γ hz ξ v hv
      change ‖D.correctedMomentumMatrix l γ z ξ v‖≤
        C*(a*(1+(D.B ξ).val)*(1+|‖ξ‖^2-D.E|)+b*|⟪ξ,v⟫_ℝ|)*q ξ at hnrm
      let X := a*(1+(D.B ξ).val)*(1+|‖ξ‖^2-D.E|)
      let Y := b*|⟪ξ,v⟫_ℝ|
      have hp := pow_le_pow_left₀ (norm_nonneg _) hnrm 4
      have hsum := real_add_fourth_le X Y
      have hm := mul_le_mul_of_nonneg_left hsum
        (show 0≤C^4*q ξ^4 by positivity)
      have hraw : ‖D.correctedMomentumMatrix l γ z ξ v‖^4≤
          8*C^4*(a^4*((1+(D.B ξ).val)^4*(1+|‖ξ‖^2-D.E|)^4*q ξ^4)+
            b^4*(q ξ^4*⟪ξ,v⟫_ℝ^4)) := by
        apply hp.trans
        have habs : |⟪ξ,v⟫_ℝ|^4=⟪ξ,v⟫_ℝ^4 := by
          rw [← abs_pow,abs_of_nonneg (by positivity : 0≤⟪ξ,v⟫_ℝ^4)]
        convert hm using 1 <;> dsimp only [X,Y] <;>
          simp only [mul_pow,habs] <;> ring
      have hh := mul_le_mul_of_nonneg_left hraw (hW0 ξ)
      dsimp only [F,G,A,Z]
      rw [ite_eq_left hs,ite_eq_left hs]
      convert hh using 1; dsimp only [W]; rw [pow_add,pow_add]; ring
  have hWc : Continuous W := ((continuous_const.add
    (continuous_gradientLiftWeight D.R D.e)).pow M).mul
      ((continuous_const.add (by fun_prop : Continuous
        (fun ξ : Ambient (n+((J+1)+K)) => |‖ξ‖^2-D.E|))).pow N)
  have hbc : Continuous D.b := (contDiff_primaryAmbientMainWeight e he m ρ σ (s := 1)).continuous
  have hFm : Measurable F := hWc.measurable.mul
    ((D.measurable_correctedMomentumMatrix hbc l γ z v).norm.pow_const 4)
  have hFi : Integrable F (angularFrequencyMeasure (n+((J+1)+K))) :=
    hGi.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (mul_nonneg (hW0 ξ) (by positivity))]
      exact hFG ξ)
  have hcmp := integral_mono hFi hGi hFG
  dsimp only [G] at hcmp
  rw [integral_const_mul,integral_add (hAi.const_mul (a^4)) (hZi.const_mul (b^4)),
    integral_const_mul,integral_const_mul] at hcmp
  have hAmass := primary_frame_band_profile_mass (m := m) hn hK e he t (M+4) (N+4)
    (by norm_num : 1≤4) hscaleA hdim hretain hσ (0:Ambient (J+1)) (by simp)
  have hfast : Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2)≤Δ := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hAfin : (∫ ξ,A ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      w*primaryPowerMassConstant t (M+4) (N+4) 4*Δ := hAmass.trans
    (mul_le_mul_of_nonneg_left hfast (mul_nonneg
      (radialWeylDensity_pos (by omega)).le (primaryPowerMassConstant_nonneg _ _ _ _)))
  have hZfin : (∫ ξ,Z ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      w*primaryFullDirectionalMassConstant t M N 4*Δ := by
    apply hZmass.2.trans
    have hv4 : ‖v‖^4≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 4
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv4
        (radialWeylDensity_pos (by omega : 0<n+((J+1)+K))).le)
      (primaryFullDirectionalMassConstant_nonneg t M N 4))
        (Real.exp_pos (-(J:ℝ)/8-(m:ℝ)^2/4)).le
    simpa only [mul_one] using hh
  refine ⟨hFi,hcmp.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hAfin (by positivity : 0≤a^4))
    (mul_le_mul_of_nonneg_left hZfin (by positivity : 0≤b^4)))
      (by positivity : 0≤8*C^4)).trans_eq ?_)⟩
  dsimp only [w,Δ,a,b,C,primaryMomentumFourthMassConstant,PrimaryProfileData.boundConstant]
  ring

set_option maxHeartbeats 750000 in
/-- The bound is for the derivative of the matrix curve.
Differentiability is proved almost everywhere before using deriv. -/
theorem actual_primary_matrix_derivative_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(D.B ξ).val)^M*(1+|‖ξ‖^2-D.E|)^N*
        ‖deriv (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v)) 0‖^4
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryMomentumFourthMassConstant J m ρ t l γ M N*
        Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  have hh := actual_primary_corrected_momentum_fourth_mass hn hK e he t M N hscale
    hdim hretain hρ hρ' hσ hl γ hz v hv
  have heq : (fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(D.B ξ).val)^M*(1+|‖ξ‖^2-D.E|)^N*
        ‖deriv (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v)) 0‖^4) =ᵐ[
          angularFrequencyMeasure (n+((J+1)+K))]
      (fun ξ => (1+(D.B ξ).val)^M*(1+|‖ξ‖^2-D.E|)^N*
        ‖D.correctedMomentumMatrix l γ z ξ v‖^4) := by
    filter_upwards [actual_primary_corrected_matrix_momentum_ae hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ hl γ hz v] with ξ hξ
    rw [hξ.2]
  exact ⟨hh.1.congr heq.symm,(integral_congr_ae heq).trans_le hh.2⟩

end HighDimPolya

end
end
