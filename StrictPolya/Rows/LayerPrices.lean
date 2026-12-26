/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.MissBounds
public import StrictPolya.Rows.FieldBand
public import StrictPolya.Rows.ResidualFilter
public import StrictPolya.Rows.Unitary
import Mathlib.Tactic

/-! # Outgoing densities and one-dimensional layer estimates -/

/-! ## Ordinary density bounds at the two transitions -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

variable {r p q f g : ℝ → ℝ} {a b c e h m t x : ℝ}
variable {d j : ℕ}

def ordinaryLow (j : ℕ) : ℝ := if j < 50 then 0.2941 else 0.57

def ordinaryHigh (j : ℕ) : ℝ := if j < 50 then 0.0041 else 0.03

theorem ordinaryLow_pos (j : ℕ) : 0 < ordinaryLow j := by
  unfold ordinaryLow
  split <;> norm_num

theorem ordinaryHigh_pos (j : ℕ) : 0 < ordinaryHigh j := by
  unfold ordinaryHigh
  split <;> norm_num

theorem shiftedGauss_low_first (he : |e| ≤ 0.00025) (hx : 0.8135 ≤ x) :
    shiftedGauss 0.72 e x ≤ 0.2941 := by
  refine (shiftedGauss_first_le he (by norm_num) hx).trans ?_
  have h := (abs_le.mp (gaussian_local_0_83 (s:=-0.01675) (by norm_num)).1).2
  rw [show (0.8135:ℝ)-0.00025 = 0.83 + -0.01675 by norm_num]
  linarith only [h]

theorem shiftedGauss_high_first (he : |e| ≤ 0.00025) (hx : 2.29325 ≤ x) :
    shiftedGauss 0.72 e x ≤ 0.0041 := by
  refine (shiftedGauss_first_le he (by norm_num) hx).trans ?_
  have h := (abs_le.mp (gaussian_local_2_31 (s:=-0.017) (by norm_num)).1).2
  rw [show (2.29325:ℝ)-0.00025 = 2.31 + -0.017 by norm_num]
  linarith only [h]

theorem shiftedGauss_upper_cross (he : |e| ≤ 0.00025) (hx : 0.90525 ≤ x) :
    shiftedGauss 0.72 e x ≤ 0.2546 := by
  refine (shiftedGauss_first_le he (by norm_num) hx).trans ?_
  have h := (abs_le.mp (gaussian_local_0_92 (s:=-0.015) (by norm_num)).1).2
  rw [show (0.90525:ℝ)-0.00025 = 0.92 + -0.015 by norm_num]
  linarith only [h]

theorem gaussDensity_small (x : ℝ) : gaussDensity x ≤ 0.57 := by
  rw [gaussDensity,div_le_iff₀ (sqrt_pos_of_pos pi_pos)]
  exact (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))).trans
    (by linarith only [sqrt_pi_bounds.1])

theorem gaussDensity_large (hx : 1.84 ≤ x) : gaussDensity x ≤ 0.03 := by
  apply (gaussDensity_antitone (show (1.84:ℝ) ∈ Ici 0 by norm_num)
    (show x ∈ Ici 0 from le_trans (by norm_num) hx) hx).trans
  rw [gaussDensity,div_le_iff₀ (sqrt_pos_of_pos pi_pos)]
  have he : exp (-1.84^2) ≤ 0.04 :=
    (exp_bounds_scaled (n:=4) (l:=0) (by decide) (by norm_num) (by norm_num [expSeries])
      (by norm_num [expSeries]) (by norm_num [expSeries])).2
  linarith only [he,sqrt_pi_bounds.1]

theorem shiftedGauss_ceiling (t e x : ℝ) (h : ∀ z ∈ Icc (-1:ℝ) 1, gaussDensity (x+e+t*z) ≤ m) :
    shiftedGauss t e x ≤ m := by
  calc
    _ ≤ ∫ z in Icc (-1:ℝ) 1, shiftDensity z * m := by
      exact setIntegral_mono_on (shiftAverage_integrable gaussDensity_continuous t (x+e))
        (Integrable.mul_const shiftDensity_integrable.integrableOn _) measurableSet_Icc
        (fun z hz => mul_le_mul_of_nonneg_left (h z hz) (shiftDensity_nonneg z))
    _ = _ := by rw [integral_mul_const,shiftDensity_integral_Icc,one_mul]

theorem ordinaryLow_bound (d j : ℕ) (he : |e| ≤ 0.00025)
    (hx : lowerEdge j-0.0165 ≤ x) :
    shiftedGauss (shiftWidth d j) e x ≤ ordinaryLow j := by
  by_cases hj : j < 50
  · rw [shiftWidth,ite_eq_left hj,ordinaryLow,ite_eq_left hj]
    rw [lowerEdge,ite_eq_left hj] at hx
    exact shiftedGauss_low_first he (by linarith only [hx])
  · rw [ordinaryLow,ite_eq_right hj]
    exact shiftedGauss_ceiling _ _ _ (fun _ _ => gaussDensity_small _)

theorem ordinaryHigh_bound (hd : 100000000 ≤ d) (j : ℕ) (he : |e| ≤ 0.00025)
    (hx : 2.29325 ≤ x) :
    shiftedGauss (shiftWidth d j) e x ≤ ordinaryHigh j := by
  by_cases hj : j < 50
  · rw [shiftWidth,ite_eq_left hj,ordinaryHigh,ite_eq_left hj]
    exact shiftedGauss_high_first he hx
  · rw [ordinaryHigh,ite_eq_right hj]
    refine shiftedGauss_ceiling _ _ _ fun z hz => gaussDensity_large ?_
    have h₁ := (shiftWidth_le_cap d j).trans (shiftCap_later hd (not_lt.mp hj))
    have h₂ := mul_le_mul_of_nonneg_left hz.1 (shiftWidth_pos d j).le
    linarith only [hx,(abs_le.mp he).1,h₁,h₂]

end StrictPolya.Rows
end
end

/-! ## Exact deductions from one transition of an angular factor -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

variable {r p q f g : ℝ → ℝ} {a b c e h m t x : ℝ}

def discount (a m : ℝ) (f : ℝ → ℝ) :=
  (Icc a (a+0.09)).indicator (fun x => m*(1-f (x-a)))

theorem discount_integrable (a m : ℝ) (hf : Continuous f) : Integrable (discount a m f) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    ((show Continuous (fun x => m*(1-f (x-a))) by fun_prop).integrableOn_Icc)

theorem discount_integral (a m : ℝ) (hf : Continuous f) :
    (∫ x, discount a m f x) = m*(0.09-∫ x in (0:ℝ)..0.09, f x) := by
  rw [discount,integral_indicator measurableSet_Icc,integral_const_mul,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x => f (x-a)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_comp_sub_right f,
    add_sub_cancel_left,sub_self,smul_eq_mul,mul_one]

theorem discount_even (ha : 0 < a) (m : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    discount a m f x + discount a m f (-x) = discount a m f |x| := by
  have hz : ∀ y, y ≤ 0 → discount a m f y = 0 := by
    intro y hy
    rw [discount,indicator_of_notMem (show y ∉ Icc a (a+0.09) from fun h =>
      ha.not_ge (h.1.trans hy))]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,hz _ (neg_nonpos.mpr h),add_zero]
  · rw [abs_of_nonpos h,hz _ h,zero_add]

theorem ramp_discount : 0.09*0.363 ≤ 0.09-0.09*(2/π) := by
  have h : 2/π ≤ 0.637 := (div_le_iff₀ pi_pos).mpr (by linarith only [pi_gt_d4])
  linarith only [h]

theorem AxisCost.of_difference (hr : Measurable r) (hrn : ∀ x, 0 ≤ r x)
    (hg : Measurable g) (hgn : ∀ x, 0 ≤ g x)
    (hp : Integrable p) (hq : Integrable q) (h : ∀ x, r x * g x + q x ≤ p x)
    (hb : (∫ x, p x) ≤ b) (hc : c ≤ ∫ x, q x) :
    AxisCost r g (b-c) := by
  have hle : ∀ x, r x * g x ≤ p x - q x := fun x => le_sub_iff_add_le.mpr (h x)
  have hi := (hp.sub hq).mono_nonneg (hr.mul hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => mul_nonneg (hrn x) (hgn x))
    (Filter.Eventually.of_forall hle)
  refine ⟨hi,(integral_mono hi (hp.sub hq) hle).trans ?_⟩
  rw [integral_sub' hp hq]
  exact sub_le_sub hb hc

end StrictPolya.Rows
end
end

/-! ## Discounting a one-sided or two-sided transition -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

variable {r p q f g : ℝ → ℝ} {a b c e h m t x : ℝ}

theorem discount_point (hr : 0 ≤ r x) (hf : f (t-a) ≤ 1) (hg : r x * g x ≤ p x)
    (h : t ∈ Icc a (a+0.09) → g x ≤ f (t-a) ∧ r x ≤ p x ∧ m ≤ p x)
    (hn : 0 ≤ f (t-a)) :
    r x * g x + discount a m f t ≤ p x := by
  by_cases ht : t ∈ Icc a (a+0.09)
  · obtain ⟨h₁,h₂,h₃⟩ := h ht
    rw [discount,indicator_of_mem ht]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left h₁ hr |>.trans (mul_le_mul_of_nonneg_right h₂ hn))
      (mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hf))).trans_eq (by ring)
  · rw [discount,indicator_of_notMem ht,add_zero]
    exact hg

theorem AxisCost.discount_one (hr : Measurable r) (hrn : ∀ x, 0 ≤ r x)
    (hg : Measurable g) (hgn : ∀ x, 0 ≤ g x)
    (hp : Integrable p) (hb : (∫ x, p x) ≤ b) (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1)
    (hm : 0 ≤ m) (hc : c ≤ 0.09-∫ x in (0:ℝ)..0.09, f x)
    (hle : ∀ x, r x * g x ≤ p x)
    (h : ∀ x ∈ Icc a (a+0.09), g x ≤ f (x-a) ∧ r x ≤ p x ∧ m ≤ p x) :
    AxisCost r g (b-m*c) := by
  refine of_difference hr hrn hg hgn hp (discount_integrable a m hf)
    (fun x => discount_point (hrn x) (hu _) (hle x) (h x) (hn _)) hb ?_
  rw [discount_integral _ _ hf]
  exact mul_le_mul_of_nonneg_left hc hm

theorem AxisCost.discount_both (hr : Measurable r) (hrn : ∀ x, 0 ≤ r x)
    (hg : Measurable g) (hgn : ∀ x, 0 ≤ g x)
    (hp : Integrable p) (hb : (∫ x, p x) ≤ b) (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) (ha : 0 < a)
    (hm : 0 ≤ m) (hc : c ≤ 0.09-∫ x in (0:ℝ)..0.09, f x)
    (hle : ∀ x, r x * g x ≤ p x)
    (h : ∀ x, |x| ∈ Icc a (a+0.09) → g x ≤ f (|x|-a) ∧ r x ≤ p x ∧ m ≤ p x) :
    AxisCost r g (b-2*m*c) := by
  have hi := discount_integrable a m hf
  refine of_difference hr hrn hg hgn hp (hi.add hi.comp_neg) ?_ hb ?_
  · intro x
    rw [Pi.add_apply,discount_even ha]
    exact discount_point (hrn x) (hu _) (hle x) (h x) (hn _)
  · rw [integral_add' hi hi.comp_neg,integral_neg_eq_self,discount_integral _ _ hf]
    rw [mul_assoc,two_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hc hm) (mul_le_mul_of_nonneg_left hc hm)

end StrictPolya.Rows
end
end

/-! ## An explicit upper envelope for the first-group row density -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

variable {r p q f g : ℝ → ℝ} {a b c e h m t x : ℝ}

def firstExponential (x : ℝ) := 4*exp (-2.71*(x-0.83))

def firstEnvelope :=
  (Icc (0.83:ℝ) 1.2).indicator firstExponential +
  (Icc (1.2:ℝ) 2.4).indicator (axisDensity 0.72)

theorem firstExponential_pos (x : ℝ) : 0 < firstExponential x := by
  unfold firstExponential
  positivity

theorem firstExponential_continuous : Continuous firstExponential := by
  unfold firstExponential
  fun_prop

theorem ownWeight_first_le (hx : 0.83 ≤ x) : ownWeight 0.72 0.83 x ≤ firstExponential x := by
  by_cases hx' : x ≤ 2.4
  · rw [ownWeight,indicator_of_mem (show x ∈ Icc (0.83:ℝ) 2.4 from ⟨hx,hx'⟩)]
    rw [widthRatio,div_self (by norm_num : (0.72:ℝ) ≠ 0),div_one]
    exact first_data.axisDensity_decay_le (x:=x) le_rfl ⟨hx,hx'⟩ (axisDensity_first first_data)
  · rw [ownWeight,indicator_of_notMem (show x ∉ Icc (0.83:ℝ) 2.4 from fun h => hx' h.2)]
    exact (firstExponential_pos _).le

theorem firstEnvelope_left (hx : x ∈ Icc (0.83:ℝ) 1.2) :
    firstExponential x ≤ firstEnvelope x := by
  rw [firstEnvelope,Pi.add_apply,indicator_of_mem hx]
  exact le_add_of_nonneg_right (indicator_nonneg (s:=Icc (1.2:ℝ) 2.4) (fun _ h =>
    first_data.axisDensity_nonneg ⟨by linarith only [h.1],h.2⟩) x)

theorem firstEnvelope_le (x : ℝ) : ownWeight 0.72 0.83 x ≤ firstEnvelope x := by
  by_cases hx : x ∈ Icc (0.83:ℝ) 2.4
  · rcases le_total x 1.2 with h|h
    · exact (ownWeight_first_le hx.1).trans (firstEnvelope_left ⟨hx.1,h⟩)
    · rw [ownWeight,indicator_of_mem hx,firstEnvelope,Pi.add_apply,
        indicator_of_mem (show x ∈ Icc (1.2:ℝ) 2.4 from ⟨h,hx.2⟩)]
      rw [widthRatio,div_self (by norm_num : (0.72:ℝ) ≠ 0),div_one]
      exact le_add_of_nonneg_left (indicator_nonneg
        (s:=Icc (0.83:ℝ) 1.2) (fun _ _ => (firstExponential_pos _).le) _)
  · have h₁ : x ∉ Icc (0.83:ℝ) 1.2 := fun h => hx ⟨h.1,h.2.trans (by norm_num)⟩
    have h₂ : x ∉ Icc (1.2:ℝ) 2.4 := fun h => hx ⟨(by norm_num : (0.83:ℝ) ≤ 1.2).trans h.1,h.2⟩
    rw [ownWeight,indicator_of_notMem hx,firstEnvelope,Pi.add_apply,
      indicator_of_notMem h₁,indicator_of_notMem h₂,add_zero]

theorem firstEnvelope_rise (hx : x ∈ Icc (0.830001:ℝ) (0.830001+0.09)) :
    3.13 ≤ firstEnvelope x := by
  have h : 0.7825 ≤ exp (-2.71*(0.920001-0.83)) :=
    (exp_bounds (u:=1) (by norm_num) (by norm_num [expSeries]) (by norm_num [expSeries])).1
  refine le_trans ?_ (firstEnvelope_left (x:=x)
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)
  have h' : exp (-2.71*(0.920001-0.83)) ≤ exp (-2.71*(x-0.83)) :=
    exp_le_exp.mpr (by linarith only [hx.2])
  unfold firstExponential
  linarith only [h,h']

end StrictPolya.Rows
end
end

/-! ## Weighted density bounds at the two transitions -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

variable {r p q f g : ℝ → ℝ} {a b c e h m t x : ℝ}
variable {d j : ℕ}

def weightedLow (d j : ℕ) : ℝ :=
  if j < 50 then 4 else 7.1 / widthRatio (shiftWidth d j)

def weightedHigh (d j : ℕ) : ℝ :=
  if j < 50 then 0.027 else 0.07 / widthRatio (shiftWidth d j)

theorem weightedLow_pos (d j : ℕ) : 0 < weightedLow d j := by
  have ht := shiftWidth_pos d j
  unfold weightedLow widthRatio
  split <;> positivity

theorem weightedHigh_pos (d j : ℕ) : 0 < weightedHigh d j := by
  have ht := shiftWidth_pos d j
  unfold weightedHigh widthRatio
  split <;> positivity

theorem ownWeight_high_first (hx : 2.293 ≤ x) : ownWeight 0.72 0.83 x ≤ 0.027 := by
  by_cases h : x ≤ 2.4
  · have h' : x ∈ Icc (0.83:ℝ) 2.4 := ⟨by linarith only [hx],h⟩
    rw [ownWeight,indicator_of_mem h',widthRatio,div_self (by norm_num : (0.72:ℝ) ≠ 0),div_one]
    exact (first_data.axisDensity_decay_le (by norm_num) ⟨hx,h⟩
      (axisDensity_first_last first_data)).trans
      (mul_le_of_le_one_right (by norm_num)
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hx))))
  · rw [ownWeight,indicator_of_notMem (show x ∉ Icc (0.83:ℝ) 2.4 from fun h' => h h'.2)]
    norm_num

theorem ownWeight_upper_cross (hx : 0.92 ≤ x) : ownWeight 0.72 0.83 x ≤ 3.14 := by
  apply (ownWeight_first_le (show 0.83 ≤ x by linarith only [hx])).trans
  unfold firstExponential
  have he : exp (-2.71*(0.92-0.83)) ≤ 0.785 :=
    (exp_bounds (l:=0) (by norm_num) (by norm_num [expSeries]) (by norm_num [expSeries])).2
  have h := (exp_le_exp.mpr (show -2.71*(x-0.83) ≤ -2.71*(0.92-0.83) by
    linarith only [hx])).trans he
  linarith only [h]

theorem weightedLow_bound (d : ℕ) (hj : j < 1500) (x : ℝ) :
    ownWeight (shiftWidth d j) (lowerEdge j) x ≤ weightedLow d j := by
  have h := headData_of_index d hj
  by_cases h' : j < 50
  · rw [shiftWidth,ite_eq_left h',lowerEdge,ite_eq_left h',weightedLow,ite_eq_left h']
    exact ownWeight_first_bound x
  · simp only [groupWidth,lowerEdge,weightedLow,h',ite_false] at h ⊢
    exact ownWeight_bound h (axisDensity_second h) x

theorem weightedHigh_bound (d : ℕ) (hj : j < 1500) (hx : 2.293 ≤ x) :
    ownWeight (shiftWidth d j) (lowerEdge j) x ≤ weightedHigh d j := by
  have h := headData_of_index d hj
  by_cases h' : j < 50
  · rw [shiftWidth,ite_eq_left h',lowerEdge,ite_eq_left h',weightedHigh,ite_eq_left h']
    exact ownWeight_high_first hx
  · simp only [groupWidth,lowerEdge,weightedHigh,h',ite_false] at h ⊢
    unfold ownWeight
    by_cases hu : x ∈ Icc (0.58:ℝ) 2.4
    · rw [indicator_of_mem hu]
      exact div_le_div_of_nonneg_right (axisDensity_second_tail h ⟨hx,hu.2⟩).le h.widthRatio_pos.le
    · rw [indicator_of_notMem hu]
      exact div_nonneg (by norm_num) h.widthRatio_pos.le

end StrictPolya.Rows
end
end

/-! ## One-dimensional charges in the outgoing products -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}

def innerLeft (j : ℕ) : ℝ := if j < 50 then 0.786 else 0.70
def innerRight (j : ℕ) : ℝ := if j < 50 then 0.7774 else 0.70
def innerRate (j : ℕ) : ℝ := if j < 50 then 0.782 else 0.70
def bridgeRate (j : ℕ) : ℝ := if j < 50 then 0.772 else 0.70
def endLeft (j : ℕ) : ℝ := if j < 50 then 0.1248 else 0.50
def endRight (d j : ℕ) : ℝ := if j < 50 then 1.298 else 2.69 / widthRatio (shiftWidth d j)
def stepRatio : ℝ := √(1 / 0.94)
def endRate (j : ℕ) : ℝ := if j < 50 then 0.403 else 1.47 * stepRatio^(j-50)
def midRate (j : ℕ) : ℝ := if j < 50 then 0.068 else 0.164 * stepRatio^(j-50)
def midLeft (d j : ℕ) := (weightedLow d j+weightedHigh d j)*0.0615
def midRight (j : ℕ) := (ordinaryLow j+ordinaryHigh j)*0.0615

theorem stepRatio_pos : 0 < stepRatio := by unfold stepRatio; positivity

theorem stepRatio_ge_one : 1 ≤ stepRatio := one_le_sqrt.mpr (by norm_num)

theorem stepRatio_sq : stepRatio^2 = 1/0.94 := sq_sqrt (by norm_num)

theorem innerLeft_pos (j : ℕ) : 0 < innerLeft j := by unfold innerLeft; split <;> norm_num
theorem innerRight_pos (j : ℕ) : 0 < innerRight j := by unfold innerRight; split <;> norm_num
theorem innerRate_pos (j : ℕ) : 0 < innerRate j := by unfold innerRate; split <;> norm_num
theorem bridgeRate_pos (j : ℕ) : 0 < bridgeRate j := by unfold bridgeRate; split <;> norm_num
theorem endLeft_pos (j : ℕ) : 0 < endLeft j := by unfold endLeft; split <;> norm_num

theorem endRight_pos (d j : ℕ) : 0 < endRight d j := by
  have ht := shiftWidth_pos d j
  unfold endRight widthRatio
  split <;> positivity

theorem endRate_pos (j : ℕ) : 0 < endRate j := by
  have := stepRatio_pos
  unfold endRate
  split <;> positivity

theorem midRate_pos (j : ℕ) : 0 < midRate j := by
  have := stepRatio_pos
  unfold midRate
  split <;> positivity

theorem midLeft_pos (d j : ℕ) : 0 < midLeft d j :=
  mul_pos (add_pos (weightedLow_pos _ _) (weightedHigh_pos _ _)) (by norm_num)

theorem midRight_pos (j : ℕ) : 0 < midRight j :=
  mul_pos (add_pos (ordinaryLow_pos _) (ordinaryHigh_pos _)) (by norm_num)

theorem innerRate_sq (j : ℕ) : innerLeft j * innerRight j ≤ innerRate j ^ 2 := by
  unfold innerLeft innerRight innerRate
  split <;> norm_num

theorem widthRatio_upper (d : ℕ) {j : ℕ} (hj : 50 ≤ j) (hj' : j < 1500) :
    1 / widthRatio (shiftWidth d j) ≤ 1.6 * (stepRatio^(j-50))^2 := by
  rw [widthRatio,shiftWidth,ite_eq_right (not_lt.mpr hj),ite_eq_left hj',
    pow_right_comm,stepRatio_sq,div_pow,one_pow]
  exact (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))).trans_eq (by
      have ht : 0 < (0.94:ℝ)^(j-50) := by positivity
      field_simp
      ring)

theorem endRate_sq (d : ℕ) (j : HeadIndex) :
    endLeft j * endRight d j ≤ endRate j ^ 2 := by
  by_cases hj : j.val < 50
  · norm_num [endLeft,endRight,endRate,hj]
  · simp only [endLeft,endRight,endRate,hj,ite_false,mul_pow]
    have h := widthRatio_upper d (not_lt.mp hj) j.isLt
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [h,sq_nonneg (stepRatio^(j.val-50))]

theorem midRate_sq (d : ℕ) (j : HeadIndex) :
    midLeft d j * midRight j ≤ midRate j ^ 2 := by
  unfold midLeft midRight weightedLow weightedHigh ordinaryLow ordinaryHigh midRate
  by_cases hj : j.val < 50
  · norm_num [hj]
  · simp only [hj,ite_false,mul_pow]
    have h := widthRatio_upper d (not_lt.mp hj) j.isLt
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [h,sq_nonneg (stepRatio^(j.val-50))]

end StrictPolya.Rows
end
end

/-! ## One-coordinate profiles for the outgoing layers -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

variable {r p q f g : ℝ → ℝ} {a b c e h m t x : ℝ}

def localBump (c x : ℝ) := min (x-(c+0.000001)) (2.399999-x)

def outSin (c h x : ℝ) := sin (ramp (localBump c x+h))

def outCos (c h x : ℝ) := cos (ramp (localBump c x-h))

def outBoth (c h x : ℝ) := outCos c h |x|

def midSin (c x : ℝ) := if localBump c x ≤ 0.1065 then outSin c 0 x else 0

def midCos (c x : ℝ) := if -0.0165 ≤ localBump c x then outCos c 0 x else 0

theorem localBump_continuous (c : ℝ) : Continuous (localBump c) := by
  unfold localBump
  fun_prop

theorem outSin_continuous (c h : ℝ) : Continuous (outSin c h) :=
  continuous_sin.comp (ramp_continuous.comp ((localBump_continuous _).add continuous_const))

theorem outCos_continuous (c h : ℝ) : Continuous (outCos c h) :=
  continuous_cos.comp (ramp_continuous.comp ((localBump_continuous _).sub continuous_const))

theorem outBoth_continuous (c h : ℝ) : Continuous (outBoth c h) :=
  (outCos_continuous _ _).comp continuous_abs

theorem midSin_measurable (c : ℝ) : Measurable (midSin c) :=
  Measurable.ite (measurableSet_le (localBump_continuous _).measurable measurable_const)
    (outSin_continuous _ _).measurable measurable_const

theorem midCos_measurable (c : ℝ) : Measurable (midCos c) :=
  Measurable.ite (measurableSet_le measurable_const (localBump_continuous _).measurable)
    (outCos_continuous _ _).measurable measurable_const

theorem outSin_nonneg (c h x : ℝ) : 0 ≤ outSin c h x := ramp_sin_nonneg _

theorem outBoth_nonneg (c h x : ℝ) : 0 ≤ outBoth c h x := ramp_cos_nonneg _

theorem outSin_low (c h x : ℝ) :
    outSin c h x ≤ sin (ramp (x-(c+0.000001-h))) := by
  apply ramp_sine_mono
  unfold localBump
  linarith only [min_le_left (x-(c+0.000001)) (2.399999-x)]

theorem outSin_zero (hx : x ≤ c+0.000001-h) : outSin c h x = 0 := by
  apply le_antisymm _ (outSin_nonneg _ _ _)
  exact (outSin_low c h x).trans_eq (by rw [ramp_zero (sub_nonpos.mpr hx),sin_zero])

theorem outCos_one (hh : 0 ≤ h) (hc : 0 ≤ c) (hx : x ≤ 0) : outCos c h x = 1 := by
  rw [outCos,ramp_zero,cos_zero]
  exact sub_nonpos.mpr ((min_le_left _ _).trans (by linarith only [hh,hc,hx]))

theorem outCos_product (hh : 0 ≤ h) (hc : 0 ≤ c) (x : ℝ) :
    outCos c h x * outCos c h (-x) = outBoth c h x := by
  unfold outBoth
  rcases le_total 0 x with h'|h'
  · rw [outCos_one hh hc (neg_nonpos.mpr h'),mul_one,abs_of_nonneg h']
  · rw [outCos_one hh hc h',one_mul,abs_of_nonpos h']

theorem outCos_low (hc : c ≤ 0.83) (hh : h ≤ 0.0165)
    (hx : x ≤ c+0.000001+h+0.09) :
    outCos c h x = cos (ramp (x-(c+0.000001+h))) := by
  rw [outCos,localBump,min_eq_left (by linarith only [hc,hh,hx]),←sub_add_eq_sub_sub]

theorem outBoth_zero {j : ℕ} (hx : x ∉ enlargedMiss j h) : outBoth (lowerEdge j) h x = 0 := by
  have h' : |x| ∈ Icc (missEdge j + h) (2.309998-h) := not_not.mp hx
  rw [outBoth,outCos,ramp_full,cos_pi_div_two]
  rw [le_sub_iff_add_le,localBump,le_min_iff]
  unfold missEdge at h'
  exact ⟨by linarith only [h'.1],by linarith only [h'.2]⟩

end StrictPolya.Rows
end
end

/-! ## The intermediate output is confined to two narrow strips -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

variable {r p q f g : ℝ → ℝ} {a b c e h m t x : ℝ}

def sinStrip (a : ℝ) :=
  (Icc a (a+0.09+0.0165)).indicator (fun x => sin (ramp (x-a))^2)

def cosStrip (a : ℝ) :=
  (Icc (a-0.0165) (a+0.09)).indicator (fun x => cos (ramp (x-a))^2)

theorem sinStrip_nonneg (a x : ℝ) : 0 ≤ sinStrip a x :=
  indicator_nonneg (fun _ _ => sq_nonneg _) x

theorem cosStrip_nonneg (a x : ℝ) : 0 ≤ cosStrip a x :=
  indicator_nonneg (fun _ _ => sq_nonneg _) x

theorem sinStrip_le (h : x-a ≤ 0.1065) : sin (ramp (x-a))^2 ≤ sinStrip a x := by
  rcases le_total a x with ha|ha
  · rw [sinStrip,indicator_of_mem (show x ∈ Icc a (a+0.09+0.0165) from
      ⟨ha,by linarith only [h]⟩)]
  · rw [ramp_zero (sub_nonpos.mpr ha),sin_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sinStrip_nonneg _ _

theorem cosStrip_le (h : -0.0165 ≤ x-a) : cos (ramp (x-a))^2 ≤ cosStrip a x := by
  rcases le_total x (a+0.09) with ha|ha
  · rw [cosStrip,indicator_of_mem (show x ∈ Icc (a-0.0165) (a+0.09) from
      ⟨by linarith only [h],ha⟩)]
  · rw [ramp_full (by linarith only [ha]),cos_pi_div_two,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact cosStrip_nonneg _ _

theorem midSin_bound (c x : ℝ) :
    midSin c x ^ 2 ≤ sinStrip (c+0.000001) x + cosStrip 2.309999 x := by
  unfold midSin
  split
  next h =>
    rw [outSin,add_zero]
    unfold localBump at h ⊢
    rcases le_total (x-(c+0.000001)) (2.399999-x) with he|he
    · rw [min_eq_left he] at h ⊢
      exact (sinStrip_le h).trans (le_add_of_nonneg_right (cosStrip_nonneg _ _))
    · rw [min_eq_right he] at h ⊢
      rw [show 2.399999-x = 0.09-(x-2.309999) by ring,ramp_flip,sin_pi_div_two_sub]
      exact (cosStrip_le (by linarith only [h])).trans
        (le_add_of_nonneg_left (sinStrip_nonneg _ _))
  · rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact add_nonneg (sinStrip_nonneg _ _) (cosStrip_nonneg _ _)

theorem midCos_bound (c x : ℝ) :
    midCos c x ^ 2 ≤ cosStrip (c+0.000001) x + sinStrip 2.309999 x := by
  unfold midCos
  split
  next h =>
    rw [outCos,sub_zero]
    unfold localBump at h ⊢
    rcases le_total (x-(c+0.000001)) (2.399999-x) with he|he
    · rw [min_eq_left he] at h ⊢
      exact (cosStrip_le h).trans (le_add_of_nonneg_right (sinStrip_nonneg _ _))
    · rw [min_eq_right he] at h ⊢
      rw [show 2.399999-x = 0.09-(x-2.309999) by ring,ramp_flip,cos_pi_div_two_sub]
      exact (sinStrip_le (by linarith only [h])).trans
        (le_add_of_nonneg_left (cosStrip_nonneg _ _))
  · rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact add_nonneg (cosStrip_nonneg _ _) (sinStrip_nonneg _ _)

end StrictPolya.Rows
end
end

/-! ## Weighted and ordinary costs at the intermediate output -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

variable {r p q f g : ℝ → ℝ} {a b c e h m t x : ℝ}
variable {d j : ℕ}

theorem midSin_cost (d : ℕ) (hj : j < 1500) :
    AxisCost (ownWeight (shiftWidth d j) (lowerEdge j)) (fun x => midSin (lowerEdge j) x ^ 2)
      ((weightedLow d j + weightedHigh d j)*0.0615) := by
  have hm := ownWeight_measurable (headData_of_index d hj)
  have hn := ownWeight_nonneg (headData_of_index d hj)
  have h₁ := AxisCost.ramp_sin (a:=lowerEdge j+0.000001) hm hn
    (by norm_num : (0:ℝ) ≤ 0.0165) (fun x _ => weightedLow_bound d hj x)
  have h₂ := AxisCost.ramp_cos (a:=2.309999) hm hn (by norm_num : (0:ℝ) ≤ 0.0165)
    (fun x hx => weightedHigh_bound d hj (x:=x) (by linarith only [hx.1]))
  refine ((h₁.add h₂).dominated hm ((midSin_measurable _).pow_const 2)
    (fun x => mul_nonneg (hn x) (sq_nonneg _))
    (fun x => mul_le_mul_of_nonneg_left (midSin_bound _ x) (hn x))).mono ?_
  exact le_of_eq (by ring)

theorem midCos_cost (hd : 100000000 ≤ d) (j : ℕ) (he : |e| ≤ 0.00025) :
    AxisCost (shiftedGauss (shiftWidth d j) e) (fun x => midCos (lowerEdge j) x ^ 2)
      ((ordinaryLow j + ordinaryHigh j)*0.0615) := by
  have hm := shiftedGauss_measurable (shiftWidth d j) e
  have hn := shiftedGauss_nonneg (shiftWidth d j) e
  have h₁ := AxisCost.ramp_cos (a:=lowerEdge j+0.000001) hm hn
    (by norm_num : (0:ℝ) ≤ 0.0165)
    (fun x hx => ordinaryLow_bound d j he (x:=x) (by linarith only [hx.1]))
  have h₂ := AxisCost.ramp_sin (a:=2.309999) hm hn (by norm_num : (0:ℝ) ≤ 0.0165)
    (fun x hx => ordinaryHigh_bound hd j he (x:=x) (by linarith only [hx.1]))
  refine ((h₁.add h₂).dominated hm ((midCos_measurable _).pow_const 2)
    (fun x => mul_nonneg (hn x) (sq_nonneg _))
    (fun x => mul_le_mul_of_nonneg_left (midCos_bound _ x) (hn x))).mono ?_
  exact le_of_eq (by ring)

end StrictPolya.Rows
end
end
