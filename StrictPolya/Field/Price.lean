/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Channel.Comparison
public import StrictPolya.Field.Mean
public import StrictPolya.Frames.Invariant
public import StrictPolya.Random.Correction
public import StrictPolya.Rows.BaseKernel
public import StrictPolya.Rows.Shares
public import StrictPolya.Times
import Mathlib.Tactic

/-! # Integrating the correction cost -/

/-! ## Two polynomial bounds for the distinguished input multiplier -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}

def Q (t : ℝ) := 72 + 24*t + 0.154*t^2

theorem first_ratio {y D : ℝ} (hD : 0 ≤ D) :
    (y+4) / (1+max (3*y/4-D) 0) ≤ 4*D/3+4 := by
  rw [div_le_iff₀ (by positivity)]
  by_cases h : 3*y/4 ≤ D
  · rw [max_eq_right (by linarith : 3*y/4-D ≤ 0)]
    linarith
  · rw [max_eq_left (by linarith : 0 ≤ 3*y/4-D)]
    nlinarith [mul_nonneg hD (by linarith : 0 ≤ 3*y/4-D)]

theorem second_ratio (y D : ℝ) :
    (y+4) * max (D-12-3*y/4) 0 ≤ D^2/3 := by
  rcases max_choice (D-12-3*y/4) 0 with h | h <;> rw [h]
  · have : 0 ≤ D-12-3*y/4 := h ▸ le_max_right _ _
    nlinarith [sq_nonneg (D - 3*(y+4)/2),sq_nonneg D]
  · rw [mul_zero]
    positivity

theorem polynomial {y D s : ℝ} (hy : 0 ≤ y) (hD : 0 ≤ D) (hs : s ≤ D-3*y/4) :
    (y+4) * lambdaBound s ≤ Q (D+2) := by
  refine (mul_le_mul_of_nonneg_left
    ((lambdaBound_le_main s).trans (lambdaMain_monotone hs)) (by positivity : 0 ≤ y+4)).trans ?_
  rw [lambdaMain,mul_add,mul_div_assoc',show -(D-3*y/4)-2=3*y/4-(D+2) by ring,
    show D-3*y/4-10=D+2-12-3*y/4 by ring,Q]
  have ha := first_ratio (y:=y) (show 0 ≤ D+2 by positivity)
  have hb := second_ratio y (D+2)
  rw [mul_comm (y+4) 18,mul_div_assoc]
  linarith only [ha,hb,sq_nonneg (D+2)]

theorem main_affine (s : ℝ) :
    lambdaMain s ≤ max 18 (0.46*(s+30)) := by
  have ha : 18/(1+max (-s-2) 0) ≤ 18 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [le_max_right (-s-2) (0:ℝ)]
  rw [lambdaMain]
  rcases max_choice (s-10) 0 with h|h <;> rw [h]
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem tail_polynomial {y D s : ℝ} (hy : 512 < y) (hs : s ≤ D-3*y/4) :
    (y+4) * lambdaBound s ≤ 10 + 0.17*D^2 := by
  have hy' : 0 ≤ y+4 := by linarith
  by_cases h : D ≤ y/2
  · have hm : s ≤ -2.4 := by linarith
    refine (mul_le_mul_of_nonneg_left (lambdaBound_le_tail hm) hy').trans
      (le_trans (b := 10) ?_ (by nlinarith [sq_nonneg D]))
    rw [lambdaTail,← mul_div_assoc,div_le_iff₀ (lambdaTail_denom hm)]
    linarith
  refine (mul_le_mul_of_nonneg_left
    (((lambdaBound_le_main s).trans (lambdaMain_monotone hs)).trans (main_affine _)) hy').trans ?_
  rw [mul_max_of_nonneg _ _ hy']
  refine max_le ?_ ?_
  · nlinarith [mul_nonneg (by linarith : 0 ≤ D-y/2) (by linarith : 0 ≤ D+y/2),
      mul_self_nonneg (y-512)]
  have ht : 0 < 4*(3*y/4-30) := by linarith
  apply le_of_mul_le_mul_left _ ht
  have ha : 4*(3*y/4-30)*(D-3*y/4+30) ≤ D^2 := by
    nlinarith [sq_nonneg (D-2*(3*y/4-30))]
  linarith only [mul_le_mul_of_nonneg_left ha hy',ht,
    mul_le_mul_of_nonneg_right
      (show 0.46*(y+4) ≤ 0.17*(4*(3*y/4-30)) by linarith) (sq_nonneg D)]

theorem heat_quotient (y : ℝ) : y ≤ (y+4)*(1-exp (-y/4)) := by
  have h := Real.add_one_le_exp (y/4)
  rw [neg_div,Real.exp_neg]
  have hk := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (Real.exp_pos (y/4)).le)
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hk
  linarith only [hk]

end Field
end StrictPolya
end
end

/-! ## Heat-loss comparison for small and large displacements -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}

def H (y : ℝ) := 1 - exp (-y/4)
def I (d : ℕ) (y : ℝ) := exp (-shortTime d*y) - exp (-y/4)

theorem H_pos {y : ℝ} (hy : 0 ≤ y) : 0 ≤ H y :=
  sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))

theorem I_pos (hd : 100000000 ≤ d) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ I d y :=
  sub_nonneg.mpr (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right (shortTime_lt hd).le hy, hy]))

theorem H_le_I (hd : 100000000 ≤ d) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 512) :
    H y ≤ 1.15 * I d y := by
  have hl : y ≤ 516 * H y := (heat_quotient y).trans
    (mul_le_mul_of_nonneg_right (show y+4 ≤ 516 by linarith) (H_pos hy))
  have ha := mul_le_mul_of_nonneg_right (shortTime_lt hd).le hy
  unfold H at hl ⊢
  unfold I
  linarith only [hl,hy,ha,Real.add_one_le_exp (-shortTime d*y)]

theorem Q_majorant {z : ℝ} (hz : 0 ≤ z) : Q (z+2) ≤ 269 + 1.18*z^2 := by
  unfold Q
  linarith only [hz,sq_nonneg (z-12)]

def intercept (d : ℕ) (y : ℝ) := 10 * H y + 309.35 * I d y
def slope (d : ℕ) (y : ℝ) := 0.17 * H y + 1.357 * I d y
def level (d : ℕ) (y : ℝ) := 35 * H y + 505 * I d y

theorem intercept_pos (hd : 100000000 ≤ d) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ intercept d y := by
  unfold intercept; have := H_pos hy; have := I_pos hd hy; positivity

theorem slope_pos (hd : 100000000 ≤ d) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ slope d y := by
  unfold slope; have := H_pos hy; have := I_pos hd hy; positivity

theorem joint_price (hd : 100000000 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
    intercept d y + 12^2 * slope d y ≤ level d y := by
  unfold intercept slope level
  linarith only [H_pos hy,I_pos hd hy]

theorem point_price (hd : 100000000 ≤ d) {y D s : ℝ} (hy : 0 ≤ y) (hD : 0 ≤ D)
    (hs : s ≤ D-3*y/4) : y * lambdaBound s ≤ intercept d y + slope d y * D^2 := by
  refine (mul_le_mul_of_nonneg_right (heat_quotient y) (lambdaBound_nonneg s)).trans ?_
  rw [mul_right_comm]
  change _ * H y ≤ _
  unfold intercept slope
  rcases le_or_gt y 512 with h|h
  · refine (mul_le_mul_of_nonneg_right ((polynomial hy hD hs).trans (Q_majorant hD))
      (H_pos hy)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (H_le_I hd hy h)
      (by positivity : 0 ≤ 269 + 1.18*D^2),H_pos hy,mul_nonneg (H_pos hy) (sq_nonneg D)]
  · refine (mul_le_mul_of_nonneg_right (tail_polynomial h hs) (H_pos hy)).trans ?_
    linarith only [I_pos hd hy,mul_nonneg (I_pos hd hy) (sq_nonneg D)]

end Field
end StrictPolya
end
end

/-! ## Averaging the input symbol times the squared directional displacement -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}
variable (hd : 100000000 ≤ d) (j i : Step)

open Frames

def response (v : Ambient d) (p : Pair d) :=
  rowLambda hd (z p.1) i (p.2-v) * v (axis (step hd j))^2

theorem response_pos (v : Ambient d) (p : Pair d) : 0 ≤ response hd j i v p :=
  mul_nonneg (rowLambda_nonneg _ _ _) (sq_nonneg _)

theorem response_meas : Measurable (Function.uncurry (response hd j i)) :=
  ((rowLambda_measurable hd i).comp
    ((z_cont.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_snd).sub measurable_fst))).mul
    (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) _).measurable.comp measurable_fst).pow_const _)

theorem price_tilt {a : ℝ} (ha : 0 ≤ a) {ν : Ambient d} (hn : ‖ν‖ = 1) (p : Pair d)
    (hp : p.2 ∈ support (row hd i)) :
    response hd j i (a • ν) p ≤ (d:ℝ)⁻¹ *
      (intercept d (a^2) * tilt hd j ν +
        slope d (a^2) * (tilt hd j ν * D hd i p ν ^ 2)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h := point_price hd (sq_nonneg a) (D_nonneg hd i p ν) (displaced hd i p hn ha hp)
  refine le_trans (b := a^2 * rowLambda hd (z p.1) i (p.2-a • ν) * ν (axis (step hd j))^2)
    (le_of_eq ?_) ?_
  · simp only [response,PiLp.smul_apply,smul_eq_mul]; ring
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
  unfold tilt
  exact le_of_eq (by field_simp)

theorem price_one {a : ℝ} (ha : 0 ≤ a) {v : Ambient d} (hv : ‖v‖ = 1)
    (p : Pair d) (hp : p.2 ∈ support (row hd i)) (hf : fieldEntry hd j i p.2 ≠ 0) :
    Expected (Frames.law d) (fun U => response hd j i (dir (a • v) U) p)
      ((d:ℝ)⁻¹ * (intercept d (a^2) + slope d (a^2) * cost hd i p)) := by
  have h := (((tilt_mass hd j hv).scale (intercept_pos hd (sq_nonneg a))).add
    ((tilt_D hd i p hv hp hf).scale (slope_pos hd (sq_nonneg a)))).scale
      (by positivity : 0 ≤ (d:ℝ)⁻¹)
  rw [mul_one] at h
  apply h.mono
  intro U
  rw [show dir (a • v) U = a • dir v U from map_smul (iso U).symm _ _]
  exact price_tilt hd j i ha ((dir_norm v U).trans hv) p hp

theorem averaged_price {a : ℝ} :
    Expected (measure hd j i)
      (fun p => (d:ℝ)⁻¹ * (intercept d (a^2) + slope d (a^2) * cost hd i p))
      (oneFieldBudget j i / d * level d (a^2)) := by
  have h := (((one_cost hd j i).scale (intercept_pos hd (sq_nonneg a))).add
    ((cost_avg hd i j).scale (slope_pos hd (sq_nonneg a)))).scale
      (by positivity : 0 ≤ (d:ℝ)⁻¹)
  simp only [mul_one] at h
  apply h.le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (joint_price hd (sq_nonneg a))
    (div_nonneg (oneBudget_nonneg _ _) (Nat.cast_nonneg _)))
  ring

end Field
end StrictPolya
end
end

/-! ## Absolute integrability of the single-field response integrals -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}
variable (hd : 100000000 ≤ d) (j i : Step)

def cap (d : ℕ) := 2*(lambdaBound ((d:ℝ)/2) + 10) * ((d:ℝ)+67) +
  2*lambdaBound ((d:ℝ)/2)*d

theorem cap_pos (d : ℕ) : 0 ≤ cap d := by
  have := lambdaBound_nonneg ((d:ℝ)/2)
  unfold cap; positivity

theorem response_bound (v : Ambient d) (p : Pair d)
    (hp : p.2 ∈ support (row hd i)) :
    response hd j i v p ≤ cap d := by
  have he : 0 < (system d).output p.2 (row hd i)^2 * taper p.2 := hp
  have ht := support_radius hd p.2 ((taper_pos_iff p.2).mp
    (pos_of_mul_pos_right he (sq_nonneg _))).le
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [mul_pow,sq_sqrt (by positivity)] at hs
  have hj : |v (axis (step hd j))| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact v.norm_apply_le _
  have h₁ : v (axis (step hd j)) ^ 2 ≤
      2 * jetWeight (p.2-v) ^ 2 + 2 * d := by
    rw [← sq_abs,jetWeight_sq]
    apply (pow_le_pow_left₀ (abs_nonneg _) hj 2).trans
    have hn : ‖v‖ ≤ ‖p.2‖+‖p.2-v‖ := by
      exact norm_le_norm_add_norm_sub p.2 v
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2,hs,
      sq_nonneg (‖p.2‖-‖p.2-v‖),Nat.cast_nonneg (α:=ℝ) d]
  have h := maxGap_le_energy (axis (step hd i)) (z p.1) (p.2-v)
  have hb := lambda_weight_bound (Nat.cast_nonneg d) (sq_nonneg (jetWeight (p.2-v))) h
    (maxGap_weight hd (hz p.1) _ _)
  apply (mul_le_mul_of_nonneg_left h₁ (rowLambda_nonneg hd i _)).trans
  unfold cap rowLambda
  linarith only [hb,mul_le_mul_of_nonneg_right (lambdaBound_monotone h) (Nat.cast_nonneg d)]

theorem scaled_bound (v : Ambient d) (p : Pair d) :
    density hd j i p * response hd j i v p ≤ density hd j i p * cap d := by
  by_cases h : p.2 ∈ support (row hd i)
  · exact mul_le_mul_of_nonneg_left (response_bound hd j i v p h) (density_nonneg _ _ _ _)
  simp [density,sampleWeight,w_apply,h]

theorem density_integrable :
    Integrable (density hd j i) ((law d).prod (angularFrequencyMeasure d)) := by
  refine ⟨(density_meas hd j i).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (density_nonneg hd j i))]
  have h := IsFiniteMeasure.measure_univ_lt_top (μ:=measure hd j i)
  rwa [measure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h

theorem density_int (ω : Sample d) :
    Integrable (fun ξ => density hd j i (ω,ξ)) (angularFrequencyMeasure d) := by
  have hm : Measurable (fun ξ => density hd j i (ω,ξ)) := (density_meas hd j i).comp ((measurable_const (a:=ω)).prodMk measurable_id)
  apply ((sampleMeasure_integrable hd (row hd i) ω).mul_const (turnRate^2)).mono'
    hm.aestronglyMeasurable
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (density_nonneg _ _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (sampleWeight_nonneg hd (row hd i) ω ξ)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (fieldEntry_bound hd j i ξ) 2

end Field
end StrictPolya
end
end

/-! ## Per-entry frame average and the two heat contents -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}
variable (hd : 100000000 ≤ d) (j i : Step)

open Frames
open NormedSpace (norm_normalize_eq_one_iff norm_smul_normalize)

def integrated (v : Ambient d) := ∫ p, response hd j i v p ∂measure hd j i

theorem integrated_meas : Measurable (integrated hd j i) :=
  (response_meas hd j i).stronglyMeasurable.integral_prod_right'.measurable

theorem integrated_pos (v : Ambient d) : 0 ≤ integrated hd j i v :=
  integral_nonneg (response_pos hd j i v)

theorem integrated_expected (v : Ambient d) :
    Expected (Frames.law d) (fun U => integrated hd j i (dir v U))
      (oneFieldBudget j i / d * level d (‖v‖^2)) := by
  by_cases hv : v = 0
  · subst v
    simp only [integrated,dir,map_zero,response,PiLp.zero_apply,zero_pow (by decide : 2 ≠ 0),
      mul_zero,integral_zero,norm_zero,level,H,I,neg_zero,zero_div,exp_zero,sub_self,add_zero]
    exact Expected.zero
  let F := fun U p => response hd j i (dir v U) p
  have hq : Measurable (fun p : Frame d × Pair d => (dir v p.1,p.2)) :=
    ((dir_cont v).measurable.comp measurable_fst).prodMk measurable_snd
  have hm : Measurable (Function.uncurry F) := by
    change Measurable (fun p : Frame d × Pair d => response hd j i (dir v p.1) p.2)
    simpa only [Function.uncurry,Function.comp_def] using (response_meas hd j i).comp hq
  obtain ⟨g,hg,hle,hs⟩ := averaged_price hd j i (a:=‖v‖)
  unfold integrated
  refine (Expected.integrate (μ:=Frames.law d) (ν:=measure hd j i) (F:=F) (c:=g) hm.aestronglyMeasurable
    (fun U p => response_pos hd j i (dir v U) p) hg ?_).le hle
  filter_upwards [ae_support hd j i,hs] with p hp h
  have ha := price_one hd j i (v:=NormedSpace.normalize v) (norm_nonneg v) (norm_normalize_eq_one_iff.mpr hv) p hp.1 hp.2
  rw [norm_smul_normalize] at ha
  exact ha.le h

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
include hs hf hd

theorem level_integrable :
    Integrable (fun v => ‖domainFourierIndicator Ω v‖^2 * level d (‖v‖^2))
      (angularFrequencyMeasure d) := by
  have h₀ := integrable_heatLoss hs hf (show (0:ℝ) ≤ 1/4 by norm_num)
  have h₁ := integrable_heatLoss hs hf (shortTime_pos hd).le
  apply ((h₀.const_mul (35:ℝ)).add ((h₀.sub h₁).const_mul (505:ℝ))).congr
  filter_upwards with v
  simp only [Pi.add_apply,Pi.sub_apply,level,H,I,show ∀ x : ℝ, -(1/4)*x= -x/4 by intro x; ring]
  ring

def allowance (Ω : Set (Ambient d)) := 35*heatLoss Ω (1/4) + 505*upperLoss Ω

theorem level_integral :
    phaseDensity d * (∫ v, ‖domainFourierIndicator Ω v‖^2 * level d (‖v‖^2)
      ∂angularFrequencyMeasure d) = allowance Ω := by
  have h₀ := integrable_heatLoss hs hf (show (0:ℝ) ≤ 1/4 by norm_num)
  have h₁ := integrable_heatLoss hs hf (shortTime_pos hd).le
  have h (v : Ambient d) : ‖domainFourierIndicator Ω v‖^2 * level d (‖v‖^2) =
      35 * (‖domainFourierIndicator Ω v‖^2 * (1-exp (-(1/4)*‖v‖^2))) +
      505 * (‖domainFourierIndicator Ω v‖^2 * (1-exp (-(1/4)*‖v‖^2)) -
        ‖domainFourierIndicator Ω v‖^2 * (1-exp (-shortTime d*‖v‖^2))) := by
    rw [level,H,I,show -(1/4)*‖v‖^2= -(‖v‖^2)/4 by ring]
    ring
  simp_rw [h]
  erw [integral_add (h₀.const_mul _) ((h₀.sub h₁).const_mul _),
    integral_const_mul,integral_const_mul,integral_sub h₀ h₁]
  unfold allowance upperLoss heatLoss
  ring

end Field
end StrictPolya
end
end

/-! ## The sample integral for one signed term -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}
variable (hd : 100000000 ≤ d) (j i : Step)

def raw (v : Ambient d) (p : Pair d) := density hd j i p * response hd j i v p

theorem raw_pos (v : Ambient d) (p : Pair d) : 0 ≤ raw hd j i v p :=
  mul_nonneg (density_nonneg hd j i p) (response_pos hd j i v p)

theorem raw_meas : Measurable (Function.uncurry (raw hd j i)) := by
  change Measurable (fun x : Ambient d × Pair d =>
    density hd j i x.2 * response hd j i x.1 x.2)
  exact ((density_meas hd j i).comp measurable_snd).mul (response_meas hd j i)

theorem raw_int (v : Ambient d) :
    Integrable (raw hd j i v) ((law d).prod (angularFrequencyMeasure d)) := by
  have hm : Measurable (raw hd j i v) := by
    have h : Measurable (fun p : Pair d => (v,p)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def,Function.uncurry] using (raw_meas hd j i).comp h
  apply ((density_integrable hd j i).mul_const (cap d)).mono' hm.aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (raw_pos hd j i v p)]
  exact scaled_bound hd j i _ _

theorem raw_fixed (v : Ambient d) (ω : Sample d) :
    Integrable (fun ξ => raw hd j i v (ω,ξ)) (angularFrequencyMeasure d) := by
  have hm : Measurable (fun ξ => raw hd j i v (ω,ξ)) :=
    by
      have h : Measurable (fun ξ : Ambient d => (v,ω,ξ)) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_id)
      simpa only [Function.comp_def,Function.uncurry] using (raw_meas hd j i).comp h
  apply ((density_int hd j i ω).mul_const (cap d)).mono' hm.aestronglyMeasurable
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (raw_pos hd j i v _)]
  exact scaled_bound hd j i _ _

def fixed (ω : Sample d) (v : Ambient d) :=
  ∫ ξ, raw hd j i v (ω,ξ) ∂angularFrequencyMeasure d

theorem fixed_meas : Measurable (Function.uncurry (fixed hd j i)) := by
  have hm : Measurable (fun p : (Sample d × Ambient d) × Ambient d => (p.1.2,p.1.1,p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have he : Measurable (fun p : (Sample d × Ambient d) × Ambient d =>
      raw hd j i p.1.2 (p.1.1,p.2)) := by
    simpa only [Function.comp_def,Function.uncurry] using (raw_meas hd j i).comp hm
  exact he.stronglyMeasurable.integral_prod_right'.measurable

theorem fixed_bound (ω : Sample d) (v : Ambient d) :
    ‖fixed hd j i ω v‖ ≤ ∫ ξ, density hd j i (ω,ξ) * cap d ∂angularFrequencyMeasure d := by
  rw [fixed,Real.norm_of_nonneg (integral_nonneg (fun ξ => raw_pos hd j i v (ω,ξ)))]
  exact integral_mono (raw_fixed hd j i v ω) ((density_int hd j i ω).mul_const _)
    fun _ => scaled_bound hd j i _ _

theorem integrated_eq (v : Ambient d) :
    integrated hd j i v = ∫ ω, fixed hd j i ω v ∂law d := by
  rw [integrated,measure,integral_withDensity_eq_integral_toReal_smul
    (density_meas hd j i).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (density_nonneg _ _ _ _),smul_eq_mul]
  exact integral_prod _ (raw_int hd j i v)

end Field
end StrictPolya
end
end

/-! ## Exchange of shift and displacement integrations -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}
variable (hd : 100000000 ≤ d) (j i : Step)

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)

def outer (Ω : Set (Ambient d)) (ω : Sample d) (v : Ambient d) :=
  ‖domainFourierIndicator Ω v‖^2 * fixed hd j i ω v

def sampled (Ω : Set (Ambient d)) (ω : Sample d) :=
  ∫ v, outer hd j i Ω ω v ∂angularFrequencyMeasure d

def charge (Ω : Set (Ambient d)) :=
  ∫ v, ‖domainFourierIndicator Ω v‖^2 * integrated hd j i v ∂angularFrequencyMeasure d

include hs hf

theorem outer_meas : Measurable (Function.uncurry (outer hd j i Ω)) := by
  have h := ((domainFourierIndicator_continuous hs hf).norm.pow 2).measurable
  exact (h.comp measurable_snd).mul (fixed_meas hd j i)

omit hs hf in
theorem outer_bound (ω : Sample d) (v : Ambient d) :
    ‖outer hd j i Ω ω v‖ ≤ (∫ ξ, density hd j i (ω,ξ) * cap d ∂angularFrequencyMeasure d) *
      ‖domainFourierIndicator Ω v‖^2 := by
  rw [outer,norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (fixed_bound hd j i ω v) (sq_nonneg _)

theorem outer_integrable :
    Integrable (Function.uncurry (outer hd j i Ω))
      ((law d).prod (angularFrequencyMeasure d)) := by
  have h := ((density_integrable hd j i).mul_const (cap d)).integral_prod_left
  exact (h.mul_prod (integrable_domainFourierIndicator_sq hs hf)).mono'
    (outer_meas hd j i hs hf).aestronglyMeasurable
    (ae_of_all _ fun p => outer_bound hd j i p.1 p.2)

theorem outer_fixed (ω : Sample d) :
    Integrable (outer hd j i Ω ω) (angularFrequencyMeasure d) := by
  have hm : Measurable (outer hd j i Ω ω) := by
    have h : Measurable (fun v : Ambient d => (ω,v)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def,Function.uncurry] using (outer_meas hd j i hs hf).comp h
  exact ((integrable_domainFourierIndicator_sq hs hf).const_mul _).mono'
    hm.aestronglyMeasurable (ae_of_all _ (outer_bound hd j i ω))

theorem sampled_integrable : Integrable (sampled hd j i Ω) (law d) :=
  (outer_integrable hd j i hs hf).integral_prod_left

theorem sampled_integral : (∫ ω, sampled hd j i Ω ω ∂law d) = charge hd j i Ω := by
  unfold sampled charge
  rw [integral_integral_swap (outer_integrable hd j i hs hf)]
  simp only [outer,integral_const_mul,integrated_eq]

end Field
end StrictPolya
end
end

/-! ## The correction trace as an integral of the averaged responses -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}
variable (hd : 100000000 ≤ d) (j i : Step)

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)

theorem fixed_sum (ω : Sample d) (v : Ambient d) :
    (∫ ξ, w hd (row hd i) ω ξ * rowMajorant ξ * rowLambda hd (z ω) i (ξ-v) *
      fieldMoment hd i ξ v ∂angularFrequencyMeasure d) =
    phaseDensity d * ∑ j, fixed hd j i ω v := by
  have hv := phaseDensity_pos (d:=d) (by omega)
  unfold fixed
  rw [← integral_finsetSum _ (f:=fun j ξ => raw hd j i v (ω,ξ))
    (fun j _ => raw_fixed hd j i v ω),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [fieldMoment,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold raw density sampleWeight response
  field_simp

include hs hf
theorem one_trace (ω : Sample d) :
    (tr ((w hd (row hd i) ω).op * subcost hs hd i ω)).re =
      1 / inputShare i * (phaseDensity d * ∑ j, sampled hd j i Ω ω) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  rw [subcost,inputCost,field_trace hs hd (hz ω) i _ (w_nonneg hd (row hd i) ω)]
  unfold sampled
  rw [← integral_finsetSum _ (f:=fun j => outer hd j i Ω ω)
    (fun j _ => outer_fixed hd j i hs hf ω),← integral_const_mul (phaseDensity d)]
  refine congrArg (fun x => (1:ℝ) / inputShare i * x) ?_
  apply integral_congr_ae
  filter_upwards with v
  rw [fixed_sum]
  unfold outer
  rw [← Finset.mul_sum,mul_left_comm]

def total (Ω : Set (Ambient d)) := ∑ i, 1 / inputShare i * (phaseDensity d * ∑ j, charge hd j i Ω)

theorem trace_total :
    (∫ ω, expenditure hd (correction hs hd) ω ∂law d) = total hd Ω := by
  have hm (i : Step) : Integrable (fun ω => ∑ j, sampled hd j i Ω ω) (law d) :=
    integrable_finsetSum _ (fun j _ => sampled_integrable hd j i hs hf)
  simp_rw [correction_expenditure,one_trace hd _ hs hf]
  rw [integral_finsetSum _ (fun i _ => ((hm i).const_mul _).const_mul _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun j _ => sampled_integrable hd j i hs hf)]
  simp_rw [sampled_integral hd _ _ hs hf]

end Field
end StrictPolya
end
end

/-! ## The expected price of the derivative correction -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}
variable (hd : 100000000 ≤ d) (j i : Step)

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)

open Frames
include hs hf

theorem charge_price :
    Expected (Frames.law d) (fun U => phaseDensity d * charge hd j i (domain U Ω))
      (oneFieldBudget j i / d * allowance Ω) := by
  let F (U : Frame d) (v : Ambient d) :=
    ‖domainFourierIndicator Ω v‖^2 * integrated hd j i (dir v U)
  have hm : Measurable (Function.uncurry F) := by
    have h : Measurable (fun p : Frame d × Ambient d =>
        ‖domainFourierIndicator Ω p.2‖^2 * integrated hd j i ((iso p.1).symm p.2)) :=
      (((domainFourierIndicator_continuous hs hf).norm.pow 2).measurable.comp measurable_snd).mul
        ((integrated_meas hd j i).comp iso_symm_cont.measurable)
    exact h
  let c := fun v => oneFieldBudget j i / (d:ℝ) * (‖domainFourierIndicator Ω v‖^2 * level d (‖v‖^2))
  have hc : Integrable c (angularFrequencyMeasure d) :=
    (level_integrable (hd:=hd) hs hf).const_mul _
  have h := Expected.integrate (μ:=Frames.law d) (F:=F) hm.aestronglyMeasurable
    (fun U v => mul_nonneg (sq_nonneg _) (integrated_pos hd j i _)) hc
    (ae_of_all _ fun v => by
      unfold c
      rw [mul_left_comm]
      exact (integrated_expected hd j i v).scale (sq_nonneg _))
  unfold charge
  simp_rw [transfer]
  have hh := h.scale (phaseDensity_nonneg d)
  unfold c at hh
  rw [integral_const_mul,mul_left_comm (phaseDensity d),level_integral (hd:=hd) hs hf] at hh
  exact hh

theorem row_price :
    Expected (Frames.law d) (fun U => 1 / inputShare i *
      (phaseDensity d * ∑ j, charge hd j i (domain U Ω)))
      (fieldBudget (i.val/2) / inputShare i * (allowance Ω / d)) := by
  have h := Expected.sum (μ:=Frames.law d) Finset.univ
    (fun j U => phaseDensity d * charge hd j i (domain U Ω))
    (fun j => oneFieldBudget j i / d * allowance Ω) (fun j _ => charge_price hd j i hs hf)
  simp_rw [← Finset.mul_sum] at h
  rw [← Finset.sum_mul,← Finset.sum_div,sum_oneFieldBudget] at h
  exact (h.scale (one_div_pos.mpr (inputShare_pos i)).le).le (le_of_eq (by ring))

theorem total_price :
    Expected (Frames.law d) (fun U => total hd (domain U Ω))
      (0.013*heatLoss Ω (1/4) + 0.176*upperLoss Ω) := by
  have h := Expected.sum (μ:=Frames.law d) Finset.univ
    (fun i U => 1 / inputShare i * (phaseDensity d * ∑ j, charge hd j i (domain U Ω)))
    (fun i => fieldBudget (i.val/2) / inputShare i * (allowance Ω / d))
    (fun i _ => row_price hd i hs hf)
  rw [← Finset.sum_mul] at h
  have h₀ := heatLoss_nonneg Ω (show (0:ℝ) ≤ 1/4 by norm_num)
  have h₁ := upperLoss_nonneg hd hs hf
  have ha : 0 ≤ allowance Ω := by unfold allowance; positivity
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  apply h.le
  apply (mul_le_mul_of_nonneg_right sum_field_shares
    (div_nonneg ha (Nat.cast_nonneg _))).trans
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < (d:ℝ))]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left hd' h₀,mul_le_mul_of_nonneg_left hd' h₁,h₀,h₁]

theorem price :
    Expected (Frames.law d) (fun U =>
      ∫ ω, expenditure hd (correction (Channel.measurable hs U) hd) ω ∂Random.law d)
      (0.013*heatLoss Ω (1/4) + 0.176*upperLoss Ω) := by
  apply (total_price hd hs hf).mono
  intro U
  have hfin := Channel.finite_domain hs hf U
  have hv : volume (domain U Ω) < ⊤ := by
    rw [← Measure.restrict_apply_univ]
    exact hfin.measure_univ_lt_top
  exact (trace_total hd (Channel.measurable hs U) hv).le

end Field
end StrictPolya
end
end
