/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.CrossingBound
public import StrictPolya.Rows.FieldBand
public import StrictPolya.Rows.GatePairs
public import StrictPolya.Rows.LayerPrices
public import StrictPolya.Rows.TrigCost
import Mathlib.Tactic

/-! # Gaussian bounds on the outgoing axes and transition strips -/

/-! ## Concrete Gaussian constants for the transferred angular profiles -/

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
variable {j : ℕ}

theorem shiftedGauss_abs_lower (he : |e| ≤ 0.00025) (ha : 0.72 ≤ |x|-0.00025)
    (hx : |x| ≤ a) : avgDensity (a+0.00025) ≤ shiftedGauss 0.72 e x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at ha hx
    exact shiftedGauss_first_ge he ha hx
  · rw [abs_of_nonpos h] at ha hx
    have hm := shiftedGauss_first_ge (e:=-e) (by rwa [abs_neg]) ha hx
    rwa [shiftedGauss_neg,neg_neg] at hm

theorem outgoing_rise_left :
    0.240 ≤ avgDensity (0.830001+0.0165+0.09+0.00025) := by
  have h := (abs_le.mp (gaussian_local_0_92 (s:=0.016751) (by norm_num)).1).1
  rw [show (0.830001:ℝ)+0.0165+0.09+0.00025 = 0.92 + 0.016751 by norm_num]
  linarith only [h]

theorem outgoing_rise_right :
    0.247 ≤ avgDensity (0.830001+0+0.09+0.00025) := by
  have h := (abs_le.mp (gaussian_local_0_92 (s:=0.000251) (by norm_num)).1).1
  rw [show (0.830001:ℝ)+0+0.09+0.00025 = 0.92 + 0.000251 by norm_num]
  linarith only [h]

theorem outgoing_rise_last :
    0.254 ≤ avgDensity (0.830001-0.0165+0.09+0.00025) := by
  have h := (abs_le.mp (gaussian_local_0_92 (s:=-0.016249) (by norm_num)).1).1
  rw [show (0.830001:ℝ)-0.0165+0.09+0.00025 = 0.92 + -0.016249 by norm_num]
  linarith only [h]

theorem outgoing_first_left (hj : j < 50) (he : |e| ≤ 0.00025) :
    (∫ x in enlargedMiss j 0.0165, shiftedGauss 0.72 e x) ≤ 0.80157 := by
  rw [shiftedGauss_setIntegral,enlargedMiss,
    show missEdge j = 0.920002 by norm_num [missEdge,lowerEdge,hj]]
  exact (averaged_miss_le (by norm_num) (by norm_num) he).trans
    ((first_miss_polynomial (by norm_num) (by norm_num)).trans (by norm_num))

theorem outgoing_first_right (hj : j < 50) (he : |e| ≤ 0.00025) :
    (∫ x in enlargedMiss j 0, shiftedGauss 0.72 e x) ≤ 0.7934 := by
  rw [shiftedGauss_setIntegral,enlargedMiss,
    show missEdge j = 0.920002 by norm_num [missEdge,lowerEdge,hj]]
  exact (averaged_miss_le (by norm_num) (by norm_num) he).trans
    ((first_miss_polynomial (by norm_num) (by norm_num)).trans (by norm_num))

theorem outgoing_first_last (he : |e| ≤ 0.00025) :
    (∫ x in Ici (0.830001-0.0165:ℝ), shiftedGauss 0.72 e x) ≤ 0.13305 := by
  rw [integral_Ici_eq_integral_Ioi,shiftedGauss_setIntegral]
  refine (residual_probability_bounds (by norm_num) he).2.2.1.trans ?_
  have h := (abs_le.mp (gaussian_local_0_83 (s:=-0.016749) (by norm_num)).2).1
  rw [avgTail,show (0.830001:ℝ)-0.0165-0.00025 = 0.83 + -0.016749 by norm_num]
  norm_num at h
  linarith only [h]

end StrictPolya.Rows
end
end

/-! ## First-group cosine estimates with both signs combined -/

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
variable {j n : ℕ}

theorem outBoth_le_indicator (j : ℕ) (h x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    outBoth (lowerEdge j) h x ^ n ≤ (enlargedMiss j h).indicator (fun _ => (1:ℝ)) x := by
  by_cases hx : x ∈ enlargedMiss j h
  · rw [indicator_of_mem hx]
    exact pow_le_one₀ (outBoth_nonneg _ _ _) (cos_le_one _)
  · rw [outBoth_zero hx,zero_pow hn,indicator_of_notMem hx]

theorem outBoth_first_bound (hj : j < 50) (he : |e| ≤ 0.00025)
    (hh : 0 ≤ h) (hh' : h ≤ 0.0165) (hn : n ≠ 0) (hm : 0 ≤ m)
    (hD : m ≤ avgDensity (0.830001+h+0.09+0.00025))
    (hb : (∫ x in enlargedMiss j h, shiftedGauss 0.72 e x) ≤ b)
    (hc : c ≤ 0.09-∫ x in (0:ℝ)..0.09, cos (ramp x)^n) :
    AxisCost (shiftedGauss 0.72 e) (fun x => outBoth 0.83 h x ^ n) (b-2*m*c) := by
  have hm' := measurableSet_enlargedMiss j h
  have hp := (shiftedGauss_integrable 0.72 e).indicator hm'
  refine AxisCost.discount_both (f:=fun x => cos (ramp x)^n) (a:=0.830001+h)
    (shiftedGauss_measurable _ _) (shiftedGauss_nonneg _ _)
    ((outBoth_continuous _ _).measurable.pow_const _) (fun _ => pow_nonneg (outBoth_nonneg _ _ _) _)
    hp ((integral_indicator hm').trans_le hb)
    ((continuous_cos.comp ramp_continuous).pow n) (fun _ => pow_nonneg (ramp_cos_nonneg _) _)
    (fun _ => pow_le_one₀ (ramp_cos_nonneg _) (cos_le_one _))
    (by linarith only [hh]) hm hc ?_ ?_
  · intro x
    have he' := outBoth_le_indicator j h x hn
    rw [lowerEdge,ite_eq_left hj] at he'
    have hs := mul_le_mul_of_nonneg_left he' (shiftedGauss_nonneg 0.72 e x)
    rwa [← indicator_mul_right,show (fun y => shiftedGauss 0.72 e y * 1) = shiftedGauss 0.72 e
      by ext y; rw [mul_one]] at hs
  · intro x hx
    have hx' : x ∈ enlargedMiss j h := by
      intro h'
      have hz := h'.1
      rw [missEdge,lowerEdge,ite_eq_left hj] at hz
      linarith only [hx.2,hz]
    rw [indicator_of_mem hx',outBoth,outCos_low (by norm_num) hh'
      (by linarith only [hx.2]),show (0.83:ℝ)+0.000001 = 0.830001 by norm_num]
    exact ⟨le_rfl,le_rfl,hD.trans (shiftedGauss_abs_lower he
      (by linarith only [hx.1,hh]) hx.2)⟩

theorem outBoth_left (hj : j < 50) (he : |e| ≤ 0.00025) :
    AxisCost (shiftedGauss 0.72 e) (outBoth 0.83 0.0165) 0.786 := by
  have hc := outBoth_first_bound hj he (by norm_num) (by norm_num)
    (show (1:ℕ) ≠ 0 by decide) (by norm_num) outgoing_rise_left (outgoing_first_left hj he)
    (c:=0.09*0.363) (by simp only [pow_one,ramp_cos_integral]; exact ramp_discount)
  simp only [pow_one] at hc
  exact hc.mono (by norm_num)

theorem outBoth_right (hj : j < 50) (he : |e| ≤ 0.00025) :
    AxisCost (shiftedGauss 0.72 e) (outBoth 0.83 0) 0.7774 := by
  have hc := outBoth_first_bound hj he le_rfl (by norm_num)
    (show (1:ℕ) ≠ 0 by decide) (by norm_num) outgoing_rise_right (outgoing_first_right hj he)
    (c:=0.09*0.363) (by simp only [pow_one,ramp_cos_integral]; exact ramp_discount)
  simp only [pow_one] at hc
  exact hc.mono (by norm_num)

theorem outBoth_middle (hj : j < 50) (he : |e| ≤ 0.00025) :
    AxisCost (shiftedGauss 0.72 e) (fun x => outBoth 0.83 0 x ^ 2) 0.772 :=
  (outBoth_first_bound hj he le_rfl (by norm_num) (show (2:ℕ) ≠ 0 by decide)
    (by norm_num) outgoing_rise_right (outgoing_first_right hj he)
    (c:=0.045) (by rw [ramp_sq_integrals.1]; norm_num)).mono (by norm_num)

end StrictPolya.Rows
end
end

/-! ## Ordinary-price estimates for the outgoing sine and the second group -/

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
variable {d j n : ℕ}

theorem outSin_ordinary_first (he : |e| ≤ 0.00025) :
    AxisCost (shiftedGauss 0.72 e) (outSin 0.83 0.0165) 0.1248 := by
  let a : ℝ := 0.830001-0.0165
  have hp := (shiftedGauss_integrable 0.72 e).indicator (measurableSet_Ici (a:=a))
  have hb : (∫ x, (Ici a).indicator (shiftedGauss 0.72 e) x) ≤ 0.13305 := by
    rw [integral_indicator measurableSet_Ici]
    exact outgoing_first_last he
  refine (AxisCost.discount_one (a:=a) (m:=0.254) (c:=0.09*0.363)
    (f:=fun x => sin (ramp x)) (shiftedGauss_measurable _ _) (shiftedGauss_nonneg _ _)
    (outSin_continuous _ _).measurable (outSin_nonneg _ _) hp hb
    (continuous_sin.comp ramp_continuous) ramp_sin_nonneg (fun _ => sin_le_one _)
    (by norm_num) (by rw [ramp_sin_integral]; exact ramp_discount) ?_ ?_).mono (by norm_num)
  · intro x
    by_cases hx : x ∈ Ici a
    · rw [indicator_of_mem hx]
      exact mul_le_of_le_one_right (shiftedGauss_nonneg _ _ _) (sin_le_one _)
    · have h : x ≤ 0.83+0.000001-0.0165 := by
        have h' : x < a := not_le.mp hx
        unfold a at h'
        linarith only [h']
      rw [indicator_of_notMem hx,outSin_zero h,mul_zero]
  · intro x hx
    rw [indicator_of_mem (show x ∈ Ici a from hx.1)]
    refine ⟨?_,le_rfl,outgoing_rise_last.trans (shiftedGauss_first_ge he ?_ hx.2)⟩
    · unfold a
      rw [show (0.830001:ℝ) = 0.83 + 0.000001 by norm_num]
      exact outSin_low _ _ _
    · unfold a at hx
      linarith only [hx.1]

theorem shiftedGauss_reflect (t e x : ℝ) :
    shiftedGauss t e (-2*e-x) = shiftedGauss t e x := by
  rw [show -2*e-x = -(x+2*e) by ring,shiftedGauss_neg,shiftedGauss,shiftedGauss,
    show x+2*e + -e = x+e by ring]

theorem outSin_ordinary (hc : 0.58 ≤ c) (t : ℝ) (he : |e| ≤ 0.00025) :
    AxisCost (shiftedGauss t e) (outSin c 0.0165) 0.5 := by
  let p (x : ℝ) := shiftedGauss t e x * outSin c 0.0165 x
  have hp : Integrable p := (shiftedGauss_integrable t e).mul_bdd (c:=1)
    (outSin_continuous _ _).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs];exact abs_sin_le_one _)
  refine ⟨hp,?_⟩
  have h (x : ℝ) : p x + p (-2*e-x) ≤ shiftedGauss t e x := by
    unfold p
    rw [shiftedGauss_reflect,← mul_add]
    apply mul_le_of_le_one_right (shiftedGauss_nonneg _ _ _)
    rcases le_total x (c+0.000001-0.0165) with hx|hx
    · rw [outSin_zero hx,zero_add]
      exact sin_le_one _
    · rw [outSin_zero (show -2*e-x ≤ c+0.000001-0.0165 by
        linarith only [hx,hc,(abs_le.mp he).1]),add_zero]
      exact sin_le_one _
  have hi := integral_mono (hp.add (hp.comp_sub_left (-2*e))) (shiftedGauss_integrable t e) h
  rw [integral_add' hp (hp.comp_sub_left (-2*e)),integral_sub_left_eq_self,
    shiftedGauss_integral] at hi
  change (∫ x, p x) ≤ 0.5
  linarith only [hi]

theorem outBoth_second (hd : 100000000 ≤ d) (hj : 50 ≤ j) (he : |e| ≤ 0.00025)
    (hh : 0 ≤ h) (hh' : h ≤ 0.0165) (hn : n ≠ 0) :
    AxisCost (shiftedGauss (shiftWidth d j) e) (fun x => outBoth (lowerEdge j) h x ^ n) 0.70 := by
  have ht : |shiftWidth d j| ≤ 0.4504 := by
    rw [abs_of_pos (shiftWidth_pos _ _)]
    exact (shiftWidth_le_cap _ _).trans (shiftCap_later hd hj)
  have hm : (∫ x in enlargedMiss j h, shiftedGauss (shiftWidth d j) e x) ≤ 0.70 := by
    rw [shiftedGauss_setIntegral]
    exact averaged_miss_second hj hh (hh'.trans (by norm_num)) ht he
  exact (AxisCost.restricted (measurableSet_enlargedMiss _ _)
    (shiftedGauss_integrable _ _).integrableOn hm).dominated (shiftedGauss_measurable _ _)
    ((outBoth_continuous _ _).measurable.pow_const n)
    (fun _ => mul_nonneg (shiftedGauss_nonneg _ _ _) (pow_nonneg (outBoth_nonneg _ _ _) _))
    (fun x => mul_le_mul_of_nonneg_left (outBoth_le_indicator _ _ x hn)
      (shiftedGauss_nonneg _ _ _))

end StrictPolya.Rows
end
end

/-! ## The weighted outgoing sine at the last axis -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open Real Set

variable {r p q f g : ℝ → ℝ} {a b c e h m t x : ℝ}

theorem firstEnvelope_tail :
    (∫ x in Icc (1.2:ℝ) 2.4, axisDensity 0.72 x) ≤
      1.39*((1-0.3382)/2.71)+0.386*((1-0.1528)/2.71)+0.027*((1-0.7482)/2.71) := by
  have h := first_data
  have h₂ := h.axisDensity_step (r:=1.6) (by norm_num) (by norm_num) (by norm_num)
    (axisDensity_first_mid h) (e:=0.3382)
    (exp_bounds_scaled (n:=2) (u:=1) (by decide) (by norm_num)
      (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).1
  have h₃ := h.axisDensity_step (r:=2.293) (by norm_num) (by norm_num) (by norm_num)
    (axisDensity_first_far h) (e:=0.1528)
    (exp_bounds_scaled (n:=2) (u:=1) (by decide) (by norm_num)
      (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).1
  have h₄ := h.axisDensity_step (r:=2.4) (by norm_num) (by norm_num) (by norm_num)
    (axisDensity_first_last h) (e:=0.7482)
    (exp_bounds (u:=1) (by norm_num)
      (by norm_num [expSeries]) (by norm_num [expSeries])).1
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1.2:ℝ) ≤ 2.4),
    ← intervalIntegral.integral_add_adjacent_intervals
      (h.axisDensity_int (r:=2.293) (by norm_num) (by norm_num) (by norm_num))
      (h.axisDensity_int (by norm_num) (by norm_num) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (h.axisDensity_int (r:=1.6) (by norm_num) (by norm_num) (by norm_num))
      (h.axisDensity_int (by norm_num) (by norm_num) (by norm_num))]
  exact add_le_add (add_le_add h₂ h₃) h₄

theorem firstEnvelope_mass : Integrable firstEnvelope ∧ (∫ x, firstEnvelope x) ≤ 1.40 := by
  have h₁ := (integrable_indicator_iff (measurableSet_Icc (a:=(0.83:ℝ)) (b:=1.2))).mpr
    (firstExponential_continuous.integrableOn_Icc (μ:=volume))
  have h₂ := (integrable_indicator_iff (measurableSet_Icc (a:=(1.2:ℝ)) (b:=2.4))).mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (1.2:ℝ) ≤ 2.4)).mp
      (first_data.axisDensity_int (by norm_num) (by norm_num) le_rfl))
  refine ⟨h₁.add h₂,?_⟩
  rw [firstEnvelope,integral_add' h₁ h₂,integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0.83:ℝ) ≤ 1.2)]
  unfold firstExponential
  rw [intervalIntegral.integral_const_mul,exp_decay_integral (by norm_num : (0:ℝ) < 2.71)]
  have he : 0.3668 ≤ exp (-2.71*(1.2-0.83)) :=
    (exp_bounds_scaled (n:=2) (u:=1) (by decide) (by norm_num)
      (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).1
  have h' : 4 * ((1-exp (-2.71*(1.2-0.83)))/2.71) ≤
      4*((1-0.3668)/2.71) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_sub_left he _) (by norm_num)) (by norm_num)
  exact (add_le_add h' firstEnvelope_tail).trans (by norm_num)

theorem outSin_weighted_first :
    AxisCost (ownWeight 0.72 0.83) (outSin 0.83 0) 1.298 := by
  refine (AxisCost.discount_one (a:=0.830001) (m:=3.13) (c:=0.09*0.363)
    (f:=fun x => sin (ramp x)) (ownWeight_measurable first_data) (ownWeight_nonneg first_data)
    (outSin_continuous _ _).measurable (outSin_nonneg _ _) firstEnvelope_mass.1 firstEnvelope_mass.2
    (continuous_sin.comp ramp_continuous) ramp_sin_nonneg (fun _ => sin_le_one _)
    (by norm_num) (by rw [ramp_sin_integral]; exact ramp_discount) ?_ ?_).mono (by norm_num)
  · exact fun x => (mul_le_of_le_one_right (ownWeight_nonneg first_data x)
      (sin_le_one _)).trans (firstEnvelope_le x)
  · intro x hx
    refine ⟨?_,firstEnvelope_le x,firstEnvelope_rise hx⟩
    rw [show (0.830001:ℝ) = 0.83+0.000001-0 by norm_num]
    exact outSin_low _ _ _

end StrictPolya.Rows
end
end

/-! ## Outgoing prices in signed and absolute coordinates -/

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
variable {k : HeadIndex} {e : ℝ}

theorem inner_left_cost (hd : 100000000 ≤ d) (k : HeadIndex) (he : |e| ≤ 0.00025) :
    AxisCost (shiftedGauss (shiftWidth d k) e) (outBoth (lowerEdge k) 0.0165) (innerLeft k) := by
  by_cases hk : k.val < 50
  · rw [shiftWidth,ite_eq_left hk,lowerEdge,ite_eq_left hk,innerLeft,ite_eq_left hk]
    exact outBoth_left hk he
  · rw [innerLeft,ite_eq_right hk]
    simpa only [pow_one] using outBoth_second hd (not_lt.mp hk) he
      (by norm_num : (0:ℝ) ≤ 0.0165) le_rfl (by decide : (1:ℕ) ≠ 0)

theorem inner_right_cost (hd : 100000000 ≤ d) (k : HeadIndex) (he : |e| ≤ 0.00025) :
    AxisCost (shiftedGauss (shiftWidth d k) e) (outBoth (lowerEdge k) 0) (innerRight k) := by
  by_cases hk : k.val < 50
  · rw [shiftWidth,ite_eq_left hk,lowerEdge,ite_eq_left hk,innerRight,ite_eq_left hk]
    exact outBoth_right hk he
  · rw [innerRight,ite_eq_right hk]
    simpa only [pow_one] using outBoth_second hd (not_lt.mp hk) he le_rfl
      (by norm_num) (by decide : (1:ℕ) ≠ 0)

theorem bridge_cost (hd : 100000000 ≤ d) (k : HeadIndex) (he : |e| ≤ 0.00025) :
    AxisCost (shiftedGauss (shiftWidth d k) e)
      (fun x => outBoth (lowerEdge k) 0 x ^ 2) (bridgeRate k) := by
  by_cases hk : k.val < 50
  · rw [shiftWidth,ite_eq_left hk,lowerEdge,ite_eq_left hk,bridgeRate,ite_eq_left hk]
    exact outBoth_middle hk he
  · rw [bridgeRate,ite_eq_right hk]
    exact outBoth_second hd (not_lt.mp hk) he le_rfl (by norm_num) (by decide)

theorem end_left_cost (d j : ℕ) (he : |e| ≤ 0.00025) :
    AxisCost (shiftedGauss (shiftWidth d j) e) (outSin (lowerEdge j) 0.0165) (endLeft j) := by
  by_cases hj : j < 50
  · rw [shiftWidth,ite_eq_left hj,lowerEdge,ite_eq_left hj,endLeft,ite_eq_left hj]
    exact outSin_ordinary_first he
  · rw [endLeft,ite_eq_right hj]
    exact (outSin_ordinary (lowerEdge_bounds _).1 _ he).mono (by norm_num)

theorem end_right_cost (d : ℕ) (k : HeadIndex) :
    AxisCost (ownWeight (shiftWidth d k) (lowerEdge k))
      (outSin (lowerEdge k) 0) (endRight d k) := by
  by_cases hk : k.val < 50
  · rw [shiftWidth,ite_eq_left hk,lowerEdge,ite_eq_left hk,endRight,ite_eq_left hk]
    exact outSin_weighted_first
  · rw [endRight,ite_eq_right hk]
    have h := ownWeight_cost d k.isLt
    rw [ownMass,ite_eq_right hk] at h
    have h₀ := headData_of_index d k.isLt
    exact h.dominated (ownWeight_measurable h₀) (outSin_continuous _ _).measurable
      (fun _ => mul_nonneg (ownWeight_nonneg h₀ _) (outSin_nonneg _ _ _))
      (fun x => mul_le_mul_of_nonneg_left (sin_le_one _) (ownWeight_nonneg h₀ x))

theorem effective_cost {F : ℝ → ℝ} {x : ℝ} (hki : k ≠ ownIndex hd hi)
    (hm : Measurable F) (hn : ∀ t, 0 ≤ F t)
    (h : AxisCost (shiftedGauss (shiftWidth d k) (δ k)) F x) :
    AxisCost (effective hd hi δ k) F x :=
  h.smaller (effective_measurable hd hi δ k) (effective_nonneg hd hi δ k)
    (effective_other hd hi δ hki) hm hn

end StrictPolya.Rows
end
end

/-! ## Placing a signed one-coordinate test into a tensor estimate -/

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
variable {p : Ambient d → ℝ} {F : ℝ → ℝ} {c : ℝ}

theorem TensorCost.own_signed (hd : 100000000 ≤ d) (hi : head (some i))
    (hp : Measurable p) (hn : ∀ ξ, 0 ≤ p ξ) (hm : Measurable F) (hf : ∀ x, 0 ≤ F x)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ F (signedCoord i ξ))
    (hc : AxisCost (ownWeight (shiftWidth d (axis i)) (lowerEdge (axis i))) F c) :
    TensorCost hd hi {ownIndex hd hi} p c := by
  refine single (F:=fun x => F (Rows.sign i*x)) hp hn
    (hm.comp (measurable_const.mul measurable_id)) (fun _ => hf _) hle ?_
  intro δ _
  rw [effective_own]
  exact hc.signed (sign_abs i)

theorem TensorCost.other_signed (hj : head (some j)) (hne : axis j ≠ axis i)
    (hp : Measurable p) (hn : ∀ ξ, 0 ≤ p ξ) (hm : Measurable F) (hf : ∀ x, 0 ≤ F x)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ F (signedCoord j ξ))
    (hc : ∀ e : ℝ, |e| ≤ 0.00025 → AxisCost (shiftedGauss (shiftWidth d (axis j)) e) F c) :
    TensorCost hd hi {ownIndex hd hj} p c := by
  have hki : ownIndex hd hj ≠ ownIndex hd hi := fun h => hne
    (congrArg (headEmbed hd) h)
  have hm' : Measurable (fun x => F (Rows.sign j*x)) := hm.comp (measurable_const.mul measurable_id)
  refine single hp hn hm' (fun _ => hf _) hle ?_
  intro δ hδ
  have he : |Rows.sign j * δ (ownIndex hd hj)| ≤ 0.00025 := by
    rw [abs_mul,sign_abs,one_mul]
    exact hδ _
  exact effective_cost hki hm' (fun _ => hf _) ((hc _ he).shifted_signed (sign_abs j))

theorem TensorCost.after (hi : head (some i)) (hb : ownIndex hd hi ≤ b) :
    TensorCost hd hi (Finset.Ioi b) (fun _ => 1) 1 := by
  apply (TensorCost.base hd hi _).mono
  exact le_of_eq (Finset.prod_eq_one (fun _ hk => axisBase_after d (hb.trans_lt (Finset.mem_Ioi.mp hk))))

end StrictPolya.Rows
end
end

/-! ## From flat interval costs to a signed transition strip -/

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
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}

def offset (j : Fin (4*d)) (e : ℝ) (ξ : Ambient d) := signedCoord j ξ - e

theorem offset_continuous (j : Fin (4*d)) (e : ℝ) : Continuous (offset j e) :=
  (signedCoord_continuous j).sub continuous_const

theorem offset_diff (j : Fin (4*d)) (e : ℝ) (ξ η : Ambient d) :
    offset j e ξ-offset j e η = signedCoord j (ξ-η) := by
  rw [offset,offset,sub_sub_sub_cancel_right,signedCoord_sub]

def stripTest (j : Fin (4*d)) (e : ℝ) (A : Set ℝ) (p : ℝ → ℝ) :=
  ((offset j e) ⁻¹' A).indicator (p ∘ offset j e)

theorem stripTest_measurable (j : Fin (4*d)) (e : ℝ) (ha : MeasurableSet A) (hp : Measurable p) :
    Measurable (stripTest j e A p) :=
  (hp.comp (offset_continuous j e).measurable).indicator
    (ha.preimage (offset_continuous j e).measurable)

theorem stripTest_nonneg (j : Fin (4*d)) (e : ℝ) (A : Set ℝ) (hp : ∀ x, 0 ≤ p x)
    (ξ : Ambient d) : 0 ≤ stripTest j e A p ξ :=
  indicator_nonneg (fun _ _ => hp _) ξ

def StripCost (hd : 100000000 ≤ d) (hj : head (some j)) (hi : head (some i))
    (e : ℝ) (A S : Set ℝ) (m : ℝ) : Prop :=
  ∀ {p c}, FlatCost S p c →
    TensorCost hd hi {ownIndex hd hj} (stripTest j e A p) (m*c)

theorem stripTest_le (hp : ∀ x, 0 ≤ p x) {ξ : Ambient d}
    (h : offset j e ξ ∈ A → offset j e ξ ∈ Icc u v) :
    stripTest j e A p ξ ≤
      (Icc (u+e) (v+e)).indicator (fun x => p (x-e)) (signedCoord j ξ) := by
  have hu : offset j e ξ ∈ Icc u v ↔ signedCoord j ξ ∈ Icc (u+e) (v+e) := by
    rw [offset,mem_Icc,mem_Icc,le_sub_iff_add_le,sub_le_iff_le_add]
  unfold stripTest
  by_cases hx : ξ ∈ (offset j e) ⁻¹' A
  · rw [indicator_of_mem hx,indicator_of_mem (hu.mp (h hx))]
    exact le_rfl
  · rw [indicator_of_notMem hx]
    exact indicator_nonneg (fun _ _ => hp _) _

theorem FlatCost.translated {ρ : ℝ → ℝ} (hp : FlatCost (Icc u v) p c) (huv : u ≤ v)
    (hr : Measurable ρ) (hrn : ∀ x, 0 ≤ ρ x) (hm : 0 ≤ m)
    (hρ : ∀ x ∈ Icc (u+e) (v+e), ρ x ≤ m) :
    AxisCost ρ ((Icc (u+e) (v+e)).indicator (fun x => p (x-e))) (m*c) := by
  have h := hp.shift huv e
  exact AxisCost.of_density measurableSet_Icc hr hrn hρ h.int (fun x _ => h.nonneg x)
    (mul_le_mul_of_nonneg_left h.le hm)

theorem StripCost.own (hd : 100000000 ≤ d) (hj : head (some j))
    (ha : MeasurableSet A) (huv : u ≤ v) (hm : 0 ≤ m)
    (hs : ∀ ξ ∈ support (some j), offset j e ξ ∈ A → offset j e ξ ∈ Icc u v)
    (hρ : ∀ x ∈ Icc (u+e) (v+e),
      ownWeight (shiftWidth d (axis j)) (lowerEdge (axis j)) x ≤ m) :
    StripCost hd hj hj e A (Icc u v) m := by
  intro p c hp
  have h := headData_of_index d (head_axis hd hj)
  exact TensorCost.own_signed hd hj (stripTest_measurable _ _ ha hp.meas)
    (stripTest_nonneg _ _ _ hp.nonneg)
    ((hp.meas.comp (measurable_id.sub_const e)).indicator measurableSet_Icc)
    (indicator_nonneg (fun _ _ => hp.nonneg _))
    (fun ξ hξ => stripTest_le hp.nonneg (hs ξ hξ))
    (hp.translated huv (ownWeight_measurable h) (ownWeight_nonneg h) hm hρ)

theorem StripCost.ordinary (hj : head (some j)) (hne : axis j ≠ axis i)
    (ha : MeasurableSet A) (huv : u ≤ v) (hm : 0 ≤ m)
    (hs : ∀ ξ ∈ support (some i), offset j e ξ ∈ A → offset j e ξ ∈ Icc u v)
    (hρ : ∀ b : ℝ, |b| ≤ 0.00025 → ∀ x ∈ Icc (u+e) (v+e),
      shiftedGauss (shiftWidth d (axis j)) b x ≤ m) :
    StripCost hd hj hi e A (Icc u v) m := by
  intro p c hp
  exact TensorCost.other_signed hj hne (stripTest_measurable _ _ ha hp.meas)
    (stripTest_nonneg _ _ _ hp.nonneg)
    ((hp.meas.comp (measurable_id.sub_const e)).indicator measurableSet_Icc)
    (indicator_nonneg (fun _ _ => hp.nonneg _))
    (fun ξ hξ => stripTest_le hp.nonneg (hs ξ hξ))
    (fun _ hb => hp.translated huv (shiftedGauss_measurable _ _) (shiftedGauss_nonneg _ _)
      hm (hρ _ hb))

end StrictPolya.Rows
end
end
