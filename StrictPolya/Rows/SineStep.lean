/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.CosineStep
public import StrictPolya.Rows.FieldBand
public import StrictPolya.Rows.GatePairs
public import StrictPolya.Rows.LayerPrices
public import StrictPolya.Rows.PatchDensity
public import StrictPolya.Rows.RampBounds
public import StrictPolya.Rows.StepPrice
public import StrictPolya.Rows.TrigCost
import Mathlib.Tactic

/-! # The sine estimate on each varying axis -/

/-! ## A single cosine integral for the cubic sine remainder -/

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

def sineRemainder (x : ℝ) := ∫ u in (0:ℝ)..1, (1-u^2)/2 * cos (u*x)

theorem sineRemainder_eq (x : ℝ) : sin x - x*cos x = x^3 * sineRemainder x := by
  rw [sineRemainder,← intervalIntegral.integral_const_mul]
  have h (a : ℝ) : HasDerivAt
      (fun t => ((1-t^2)/2*x^2+1)*sin (t*x)-t*x*cos (t*x))
      (x^3*((1-a^2)/2*cos (a*x))) a := by
    have ht := (hasDerivAt_id' a).mul_const x
    have hy := (((((hasDerivAt_id' a).pow 2).const_sub 1).div_const 2).mul_const (x^2)).add_const 1
    convert! (hy.mul ht.sin).sub (ht.mul ht.cos) using 1
    norm_num [Pi.pow_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => h a)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

theorem sineRemainder_separated :
    Separated (fun x y => (sineRemainder (x-y) : ℂ)) (fun _ => 1/3) (fun _ => 1/3) := by
  have hw : ∀ u ∈ Ioc (0:ℝ) 1, 0 ≤ (1-u^2)/2 :=
    fun _ hu => div_nonneg (sub_nonneg.mpr (pow_le_one₀ hu.1.le hu.2)) (by norm_num)
  have h := cosineAverage_separated (w:=fun u => (1-u^2)/2) (by fun_prop) hw 0
  have he : (∫ u in (0:ℝ)..1, (1-u^2)/2) = 1/3 := by
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub intervalIntegrable_const
      (g:=fun u : ℝ => u^2) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const,integral_pow]
    norm_num
  simpa only [he,add_zero,sineRemainder] using h

end StrictPolya.Rows
end
end

/-! ## Algebra of the two longer sine crossings after filtering -/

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

variable {thin : Bool} {P Q : Ambient d → ℝ}

def crossingDelta (s : ℝ) := sinc (turnRate*s)-cos (turnRate*s)

theorem crossingDelta_continuous : Continuous crossingDelta :=
  (continuous_sinc.comp (continuous_const.mul continuous_id')).sub
    (continuous_cos.comp (continuous_const.mul continuous_id'))

theorem crossingDelta_bound (hs : x ∈ Icc (0:ℝ) 0.01475) :
    |crossingDelta x| ≤ 0.0221 := by
  have ha := mul_nonneg turnRate_pos.le hs.1
  have hb := mul_le_mul turnRate_lt.le hs.2 hs.1 (by norm_num)
  have hp : |turnRate*x| ≤ π := by
    rw [abs_of_nonneg ha]
    linarith only [hb,pi_gt_three]
  rw [crossingDelta,abs_of_nonneg (sub_nonneg.mpr (cos_le_sinc hp))]
  exact (sinc_sub_cos_upper _).trans
    ((div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hb 2) (by norm_num)).trans (by norm_num))

theorem crossingDelta_gated {s : Ambient d → ℝ} (hs : Measurable s) (hp : UnitFactor P) :
    Measurable (fun ξ => P ξ * crossingDelta (s ξ)) :=
  hp.1.mul (crossingDelta_continuous.measurable.comp hs)

theorem crossingDelta_gated_le (hs : x ∈ Icc (0:ℝ) 0.01475) (hp : UnitFactor P)
    (ξ : Ambient d) : |P ξ * crossingDelta x| ≤ 0.0221 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hp.2 ξ)).trans (crossingDelta_bound hs)

theorem crossing_sinc {s : Ambient d → ℝ} (hs : Continuous s) :
    UnitFactor (fun ξ => sinc (turnRate*s ξ)) :=
  ⟨(continuous_sinc.comp (continuous_const.mul hs)).measurable,fun _ => abs_sinc_le_one _⟩

theorem crossing_cos {s : Ambient d → ℝ} (hs : Continuous s) :
    UnitFactor (fun ξ => cos (turnRate*s ξ)) :=
  ⟨(continuous_cos.comp (continuous_const.mul hs)).measurable,fun _ => abs_cos_le_one _⟩

theorem longFiltered_formula {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (he : x-y = s+t) (a u v : ℝ) :
    pulse x y *
      (((1-a)*u*Laplace.crossing 0 s t*sinc (turnRate*s) +
        1*Laplace.crossing 0 s t*(a*crossingDelta s)) -
        a*v*Laplace.reverseRatio s t*cos (turnRate*s)) =
      longSine s t a u v * triangleFilter shortRadius (x-y) := by
  rw [longSine,pulse,he,crossingDelta]
  have h₁ := Zone.crossing_mul hs ht
  have h₂ := Zone.reverse_mul hs ht
  linear_combination
    (turnRate * triangleFilter shortRadius (s+t) *
      ((1-a)*u*sinc (turnRate*s)+a*(sinc (turnRate*s)-cos (turnRate*s)))) * h₁ -
    (turnRate * triangleFilter shortRadius (s+t) * a*v*cos (turnRate*s)) * h₂

end StrictPolya.Rows
end
end

/-! ## Long crossing prices with the gate prefactors in both orders -/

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

variable {thin : Bool} {P Q : Ambient d → ℝ}

def longPrice (r : ℝ) (n : ℕ) :=
  kr * (0.64*0.01475*r * (failRate n + clearRate n + 0.0221 * 0.7935^n))

theorem PatchDensity.sine_long_low (h : PatchDensity hd hj hi hl e .lowLong false r)
    (hji : ownIndex hd hj ≤ ownIndex hd hi) (hjl : ownIndex hd hj ≤ ownIndex hd hl)
    (hj' : (axis j).val < 50) :
    FilteredPatch hd hj hi hl e .lowLong
      (sinePatch j e .lowLong true (gate (axis j)) (gate (axis j)))
      (longPrice r (axis j)) := by
  have hf := LocalPair.failed hji hjl hj'
  have hg := LocalPair.first hji hjl hj'
  have hc := LocalPair.cleared hji hjl hj'
  have ha := Zone.ratio_flat false (z:=.lowLong) (by simp [Zone.flat])
  have hp : 0 < Zone.lowLong.linearCharge false := by norm_num [Zone.linearCharge,Zone.lineCost]
  have hs : Continuous (offset j e) := offset_continuous _ _
  have ht := UnitFactor.gateValue (axis j)
  have h₁ := (h.rect hf ha hp).on_left (crossing_sinc hs)
  have h₂ := (h.rect hg ha hp).weight_left (crossingDelta_gated hs.measurable ht)
    (by norm_num : (0:ℝ) < 0.0221)
    (fun ξ hh => crossingDelta_gated_le (x:=(offset j e ξ))
      hh ht ξ)
  have h₃ := (h.rect hc Zone.complement_low (by norm_num)).on_left (crossing_cos hs)
  refine ((((h₁.add h₂).sub h₃).once).mono (le_of_eq ?_)).congr ?_
  · rw [longPrice]
    change kr*(failRate (axis j)*(r*(0.64*0.01475)) +
      0.0221*(0.7935^(axis j).val*(r*(0.64*0.01475))) +
      clearRate (axis j)*(r*(0.64*0.01475))) = _
    ring
  · intro ξ η hh
    exact longFiltered_formula (x:=offset j e ξ) (y:=offset j e η)
      hh.1.1 (neg_pos.mpr hh.2.2) (sub_eq_add_neg _ _) _ _ _

theorem PatchDensity.sine_long_high (h : PatchDensity hd hj hi hl e .highLong false r)
    (hji : ownIndex hd hj ≤ ownIndex hd hi) (hjl : ownIndex hd hj ≤ ownIndex hd hl)
    (hj' : (axis j).val < 50) :
    FilteredPatch hd hj hi hl e .highLong
      (sinePatch j e .highLong true (gate (axis j)) (gate (axis j)))
      (longPrice r (axis j)) := by
  have hf := LocalPair.failed hjl hji hj'
  have hg := LocalPair.first hji hjl hj'
  have hc := LocalPair.cleared hjl hji hj'
  have ha := Zone.ratio_flat false (z:=.highLong) (by simp [Zone.flat])
  have hp : 0 < Zone.highLong.linearCharge false := by norm_num [Zone.linearCharge,Zone.lineCost]
  have hs : Continuous (fun ξ => 0.09-offset j e ξ) := continuous_const.sub (offset_continuous _ _)
  have ht := UnitFactor.gateValue (axis j)
  have h₁ := (h.rect hf.flip ha hp).on_right (crossing_sinc hs)
  have h₂ := (h.rect hg ha hp).weight_right (crossingDelta_gated hs.measurable ht)
    (by norm_num : (0:ℝ) < 0.0221)
    (fun ξ hh => crossingDelta_gated_le (x:=(0.09-offset j e ξ))
      ⟨sub_nonneg.mpr hh.2,by linarith only [hh.1]⟩ ht ξ)
  have h₃ := (h.rect hc.flip Zone.complement_high (by norm_num)).on_right (crossing_cos hs)
  refine ((((h₁.add h₂).sub h₃).once).mono (le_of_eq ?_)).congr ?_
  · rw [longPrice]
    change kr*(failRate (axis j)*(r*(0.64*0.01475)) +
      0.0221*(0.7935^(axis j).val*(r*(0.64*0.01475))) +
      clearRate (axis j)*(r*(0.64*0.01475))) = _
    ring
  · intro ξ η hh
    exact longFiltered_formula (x:=offset j e ξ) (y:=offset j e η)
      (sub_nonneg.mpr hh.2.2) (sub_pos.mpr hh.1.1) (by ring) _ _ _

end StrictPolya.Rows
end
end

/-! ## Variable density envelopes on the lower first-group square -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

def squareInterval : Set ℝ := Icc (0+0.830001) (0.09+0.830001)

def squareWeighted (x : ℝ) := 4*exp (-2.71*(x-0.830001))

def squareOrdinary (x : ℝ) := avgDensity (x-0.00025)

theorem squareWeighted_cont : Continuous squareWeighted := by unfold squareWeighted; fun_prop

theorem squareOrdinary_cont : Continuous squareOrdinary := by
  have h : Continuous avgDensity := by
    rw [← avgGaussDeriv_zero]
    exact continuous_iff_continuousAt.mpr fun x => (avgGaussDeriv_deriv 0 x).continuousAt
  exact h.comp (continuous_id'.sub continuous_const)

theorem squareWeighted_nonneg (x : ℝ) : 0 ≤ squareWeighted x := by
  unfold squareWeighted
  positivity

theorem squareOrdinary_nonneg (x : ℝ) : 0 ≤ squareOrdinary x :=
  shiftedGauss_nonneg 0.72 (-0.00025) x

theorem squareWeighted_bound (x : ℝ) (hx : x ∈ squareInterval) :
    ownWeight 0.72 0.83 x ≤ squareWeighted x := by
  have ht : 0+0.830001 ≤ x := hx.1
  refine (ownWeight_first_le (by linarith only [ht])).trans ?_
  unfold firstExponential squareWeighted
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

theorem squareOrdinary_bound {e : ℝ} (he : |e| ≤ 0.00025)
    (x : ℝ) (hx : x ∈ squareInterval) : shiftedGauss 0.72 e x ≤ squareOrdinary x := by
  have ht : 0+0.830001 ≤ x := hx.1
  exact shiftedGauss_first_le he (by linarith only [ht]) (le_refl x)

theorem squareWeighted_integral : (∫ x in squareInterval, squareWeighted x) ≤ 0.3196 := by
  rw [squareInterval,zero_add,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  unfold squareWeighted
  rw [intervalIntegral.integral_const_mul,exp_decay_integral (by norm_num : (0:ℝ) < 2.71),
    add_sub_cancel_right]
  have he : 0.7835 ≤ exp (-2.71*0.09) :=
    (exp_bounds (u:=1) (by norm_num) (by norm_num [expSeries]) (by norm_num [expSeries])).1
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (sub_le_sub_left he 1) (by norm_num : (0:ℝ) ≤ 2.71)) (by norm_num : (0:ℝ) ≤ 4)).trans
    (by norm_num)

theorem squareOrdinary_integral : (∫ x in squareInterval, squareOrdinary x) ≤ 0.02409 := by
  have hd (x : ℝ) : HasDerivAt (fun t => avgErf (t-0.00025)/2) (squareOrdinary x) x := by
    have h := ((avgErf_deriv _).comp x ((hasDerivAt_id' x).sub_const 0.00025)).div_const 2
    simpa only [squareOrdinary,Function.comp_apply,mul_one,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using h
  rw [squareInterval,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (squareOrdinary_cont.intervalIntegrable _ _)]
  have h₁ := (abs_le.mp (gaussian_local_0_83 (s:=-0.000249) (by norm_num)).2).1
  have h₂ := (abs_le.mp (gaussian_local_0_92 (s:=-0.000249) (by norm_num)).2).2
  rw [show (0:ℝ)+0.830001-0.00025 = 0.83 + -0.000249 by norm_num,
    show (0.09:ℝ)+0.830001-0.00025 = 0.92 + -0.000249 by norm_num]
  norm_num at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end StrictPolya.Rows
end
end

/-! ## Joint square mass of the two sine correction products -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

variable {ρ F : ℝ → ℝ}

def rampCos (x : ℝ) := cos (ramp x)
def rampSin (x : ℝ) := sin (ramp x)

theorem rampCos_cont : Continuous rampCos := continuous_cos.comp ramp_continuous
theorem rampSin_cont : Continuous rampSin := continuous_sin.comp ramp_continuous

/-- The small positive margin permits rescaling a factor even if its integral vanishes. -/
def squareMass (ρ F : ℝ → ℝ) :=
  (∫ x in squareInterval, ρ x * F (x-0.830001)^2) + 0.000001

def squareRate (F : ℝ → ℝ) :=
  √(squareMass squareWeighted F * squareMass squareOrdinary F)

theorem squareMass_pos (hρ : ∀ x, 0 ≤ ρ x) (F : ℝ → ℝ) : 0 < squareMass ρ F :=
  add_pos_of_nonneg_of_pos (integral_nonneg fun x => mul_nonneg (hρ x) (sq_nonneg _))
    (by norm_num)

theorem squareRate_pos (F : ℝ → ℝ) : 0 < squareRate F :=
  sqrt_pos.mpr (mul_pos (squareMass_pos squareWeighted_nonneg F)
    (squareMass_pos squareOrdinary_nonneg F))

theorem squareMass_int (hρ : Continuous ρ) (hF : Continuous F) :
    IntegrableOn (fun x => ρ x * F (x-0.830001)^2) squareInterval :=
  (hρ.mul ((hF.comp (continuous_id'.sub continuous_const)).pow 2)).integrableOn_Icc

theorem squareMass_pair (hρ : Continuous ρ) :
    squareMass ρ rampCos + squareMass ρ rampSin =
      (∫ x in squareInterval, ρ x) + 0.000002 := by
  unfold squareMass
  rw [add_add_add_comm,← integral_add (squareMass_int hρ rampCos_cont)
    (squareMass_int hρ rampSin_cont)]
  simp only [← mul_add,rampCos,rampSin,cos_sq_add_sin_sq,mul_one]
  ring

theorem squareMass_one (ρ : ℝ → ℝ) :
    squareMass ρ (fun _ => 1) = (∫ x in squareInterval, ρ x) + 0.000001 := by
  simp [squareMass]

theorem squareRate_one : squareRate (fun _ => 1) ≤ 0.0879 := by
  rw [squareRate,sqrt_le_iff]
  have hw : squareMass squareWeighted (fun _ => 1) ≤ 0.3197 := by
    rw [squareMass_one]
    linarith only [squareWeighted_integral]
  have ho : squareMass squareOrdinary (fun _ => 1) ≤ 0.0241 := by
    rw [squareMass_one]
    linarith only [squareOrdinary_integral]
  exact ⟨by norm_num,(mul_le_mul hw ho (squareMass_pos squareOrdinary_nonneg _).le
    (by norm_num)).trans (by norm_num)⟩

theorem sqrt_pair_cs {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √(a*c) + √(b*d) ≤ √((a+b)*(c+d)) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun t : Bool => if t then √a else √b) (fun t => if t then √c else √d)
  rw [sqrt_mul ha,sqrt_mul hb,sqrt_mul (add_nonneg ha hb)]
  simpa only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,sq_sqrt hd] using h

theorem squareRate_pair : squareRate rampCos + squareRate rampSin ≤ 0.0879 := by
  refine (sqrt_pair_cs (squareMass_pos squareWeighted_nonneg _).le
    (squareMass_pos squareWeighted_nonneg _).le (squareMass_pos squareOrdinary_nonneg _).le
    (squareMass_pos squareOrdinary_nonneg _).le).trans ?_
  rw [sqrt_le_iff]
  have hw : squareMass squareWeighted rampCos + squareMass squareWeighted rampSin ≤ 0.3197 := by
    rw [squareMass_pair squareWeighted_cont]
    linarith only [squareWeighted_integral]
  have ho : squareMass squareOrdinary rampCos + squareMass squareOrdinary rampSin ≤ 0.0241 := by
    rw [squareMass_pair squareOrdinary_cont]
    linarith only [squareOrdinary_integral]
  exact ⟨by norm_num,(mul_le_mul hw ho (add_nonneg (squareMass_pos squareOrdinary_nonneg _).le
    (squareMass_pos squareOrdinary_nonneg _).le) (by norm_num)).trans (by norm_num)⟩

end StrictPolya.Rows
end
end

/-! ## Weighted tensor factor on the first lower transition square -/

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

variable {thin : Bool} {P Q : Ambient d → ℝ}
variable {ρ σ : ℝ → ℝ}

def squareTest (p : ℝ → ℝ) := squareInterval.indicator (fun x => p (x-0.830001)^2)

theorem squareTest_measurable (hp : Continuous p) : Measurable (squareTest p) :=
  (((hp.comp (continuous_id'.sub continuous_const)).pow 2).measurable).indicator measurableSet_Icc

theorem squareTest_nonneg (p : ℝ → ℝ) (x : ℝ) : 0 ≤ squareTest p x :=
  indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem axis_square (hρ : Continuous ρ) (hσ : Measurable σ) (hn : ∀ x, 0 ≤ σ x)
    (hb : ∀ x ∈ squareInterval, σ x ≤ ρ x) (hp : Continuous p) :
    AxisCost σ (squareTest p) (squareMass ρ p) := by
  have h : AxisCost ρ (squareTest p) (squareMass ρ p) := by
    have he (x : ℝ) : ρ x * squareTest p x =
        squareInterval.indicator (fun x => ρ x * p (x-0.830001)^2) x := by
      unfold squareTest indicator
      split <;> simp
    have hm : MeasurableSet squareInterval := measurableSet_Icc
    unfold AxisCost
    simp_rw [he]
    exact ⟨(integrable_indicator_iff hm).mpr (squareMass_int hρ hp),
      (integral_indicator hm).trans_le (le_add_of_nonneg_right (by norm_num))⟩
  refine h.dominated hσ (squareTest_measurable hp)
    (fun x => mul_nonneg (hn x) (squareTest_nonneg p x)) ?_
  intro x
  by_cases hx : x ∈ squareInterval
  · exact mul_le_mul_of_nonneg_right (hb x hx) (squareTest_nonneg p x)
  · simp [squareTest,hx]

theorem TensorCost.square_own (hd : 100000000 ≤ d) (hi : head (some i))
    (hi' : (axis i).val < 50) (hp : Continuous p) :
    TensorCost hd hi {ownIndex hd hi}
      (stripTest i (lowStart i) Zone.square.left (fun x => p x^2)) (squareMass squareWeighted p) := by
  rw [show lowStart i = 0.830001 by norm_num [lowStart,lowerEdge,hi']]
  refine own_signed hd hi (stripTest_measurable _ _ Zone.square.left_measurable
    (hp.pow 2).measurable) (stripTest_nonneg _ _ _ (fun _ => sq_nonneg _))
    (squareTest_measurable hp) (squareTest_nonneg _)
    (fun ξ _ => stripTest_le (fun x => sq_nonneg (p x)) (fun hx => hx)) ?_
  rw [shiftWidth,ite_eq_left hi',lowerEdge,ite_eq_left hi']
  exact axis_square squareWeighted_cont (ownWeight_measurable first_data)
    (ownWeight_nonneg first_data) squareWeighted_bound hp

theorem TensorCost.square_other (hi : head (some i)) (hil : axis i < axis l)
    (hi' : (axis i).val < 50) (hp : Continuous p) :
    TensorCost hd hl {ownIndex hd hi}
      (stripTest i (lowStart i) Zone.square.right (fun x => p x^2)) (squareMass squareOrdinary p) := by
  rw [show lowStart i = 0.830001 by norm_num [lowStart,lowerEdge,hi']]
  refine other_signed hi hil.ne (stripTest_measurable _ _ Zone.square.right_measurable
    (hp.pow 2).measurable) (stripTest_nonneg _ _ _ (fun _ => sq_nonneg _))
    (squareTest_measurable hp) (squareTest_nonneg _)
    (fun ξ _ => stripTest_le (fun x => sq_nonneg (p x)) (fun hx => hx)) ?_
  rw [shiftWidth,ite_eq_left hi']
  exact fun _ he => axis_square squareOrdinary_cont (shiftedGauss_measurable _ _)
    (shiftedGauss_nonneg _ _) (squareOrdinary_bound he) hp

theorem PatchCost.square (hil : axis i < axis l) (hi' : (axis i).val < 50)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hi)) K c) (hp : Continuous p) :
    PatchCost hd hi hi hl (lowStart i) .square
      (fun ξ η => K ξ η * (p (offset i (lowStart i) ξ) * p (offset i (lowStart i) η)))
      (c*squareRate p) := by
  have hs := (Separated.scalar hp.measurable hp.measurable).patch i (lowStart i) .square
  refine of_tensor g (TensorPair.of hs (TensorCost.square_own hd hi hi' hp)
    (TensorCost.square_other hi hil hi' hp)
    (squareMass_pos squareWeighted_nonneg _) (squareMass_pos squareOrdinary_nonneg _)
    (squareRate_pos _) ?_)
  exact (sq_sqrt (mul_nonneg (squareMass_pos squareWeighted_nonneg _).le
    (squareMass_pos squareOrdinary_nonneg _).le)).ge

end StrictPolya.Rows
end
end

/-! ## The cubic and joint order-one terms of the first-group sine square -/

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

variable {thin : Bool} {P Q : Ambient d → ℝ}

def sineSquarePrice (n : ℕ) :=
  kr^3 * (1/3*(0.7935^n*0.0879)) + kr*(failRate n*0.0879)

theorem sine_square (hd : 100000000 ≤ d) (hi : head (some i)) (hl : head (some l))
    (hil : axis i < axis l) (hi' : (axis i).val < 50) :
    FilteredPatch hd hi hi hl (lowStart i) .square
      (sinePatch i (lowStart i) .square true (gate (axis i)) (gate (axis i)))
      (sineSquarePrice (axis i)) := by
  have h₀ : ownIndex hd hi ≤ ownIndex hd hi := le_rfl
  have h₁ : ownIndex hd hi ≤ ownIndex hd hl := hil.le
  have hg := LocalPair.first h₀ h₁ hi'
  have hc := LocalPair.failed h₀ h₁ hi'
  have hs := (LocalPair.failed h₁ h₀ hi').flip
  have hfull := (PatchCost.square hil hi' hg (continuous_const (y:=(1:ℝ)))).mono
    (mul_le_mul_of_nonneg_left squareRate_one hg.nonneg)
  have hcos := PatchCost.square hil hi' hc rampCos_cont
  have hsin := PatchCost.square hil hi' hs rampSin_cont
  have hsum := (hcos.add hsin).mono (show failRate (axis i)*squareRate rampCos +
      failRate (axis i)*squareRate rampSin ≤ failRate (axis i)*0.0879 by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left squareRate_pair (failRate_nonneg _))
  have hp := offset_phase i (lowStart i)
  have hcurv := hfull.times (L := fun ξ η => sineRemainder (ramp (offset i (lowStart i) ξ)-
      ramp (offset i (lowStart i) η))) (y:=1/3)
    (sineRemainder_separated.comp hp hp) (by norm_num)
  refine ((hcurv.filter (by decide : 1 ≤ 3)).add hsum.once).congr ?_
  intro ξ η hh
  have he : headEmbed hd (ownIndex hd hi) = axis i := rfl
  simp only [sinePatch,Zone.sinePart,ite_true,sineRemainder_eq,pulse,
    phase_eq _ _ hh.1 hh.2,rampSin,rampCos,he]
  ring

end StrictPolya.Rows
end
end

/-! ## The corrected lower sine transition and its first-group cost -/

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

variable {thin : Bool} {P Q : Ambient d → ℝ}

def firstSinePrice (n : ℕ) : Zone → ℝ
  | .square => sineSquarePrice n
  | .lowLong => longPrice 1.085 n
  | .highLong => longPrice 0.895 n
  | z => kr * 0.7935^n * 1.085 * z.collarCharge

theorem firstSinePrice_sum (n : ℕ) :
    ∑ z, firstSinePrice n z ≤ sineSquarePrice n + longPrice 1.085 n +
      longPrice 0.895 n + kr * 0.7935^n * 1.085 * 0.000870 := by
  rw [Zone.sum_all]
  simp only [firstSinePrice]
  have := kr_pos
  have h := mul_le_mul_of_nonneg_left Zone.collarCharge_sum
    (show 0 ≤ kr * 0.7935^n * 1.085 by positivity)
  linarith only [h]

theorem first_sine (hd : 100000000 ≤ d) (hi : head (some i)) (hl : head (some l))
    (hil : axis i < axis l) (hi' : (axis i).val < 50) :
    StepPrice hd hi hi hl (sineLayer i (lowStart i) true (gate (axis i)) (gate (axis i)))
      (sineSquarePrice (axis i) + longPrice 1.085 (axis i) + longPrice 0.895 (axis i) +
        kr * 0.7935^(axis i).val * 1.085 * 0.000870) := by
  refine StepPrice.mono (collect_sine (price:=firstSinePrice (axis i)) ?_)
    (firstSinePrice_sum _)
  have h₀ : ownIndex hd hi ≤ ownIndex hd hi := le_rfl
  have h₁ : ownIndex hd hi ≤ ownIndex hd hl := hil.le
  have h (z : Zone) := (PatchDensity.sine_low hd hi hl hil z).mono (sineLowDensity_first d hi')
  have g := LocalPair.first h₀ h₁ hi'
  have hp := UnitFactor.gateValue (axis i)
  intro z
  cases z with
  | square => exact sine_square hd hi hl hil hi'
  | lowLong => exact (h .lowLong).sine_long_low h₀ h₁ hi'
  | highLong => exact (PatchDensity.sine_peak hd hi hl hil hi').sine_long_high h₀ h₁ hi'
  | lowShort => exact (h .lowShort).sine_collar g hp hp (by decide) (by decide) (by decide)
  | highShort => exact (h .highShort).sine_collar g hp hp (by decide) (by decide) (by decide)
  | flatLow => exact (h .flatLow).sine_collar g hp hp (by decide) (by decide) (by decide)
  | flatHigh => exact (h .flatHigh).sine_collar g hp hp (by decide) (by decide) (by decide)

end StrictPolya.Rows
end
end

/-! ## Conversion of the sine costs to the uniform scalar envelopes -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real

theorem longPrice_upper (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    longPrice r n ≤ 0.24784 *
      (0.64*0.01475*r * (failRate n + clearRate n + 0.0221 * 0.7935^n)) := by
  have := failRate_nonneg n
  have := clearRate_pos n
  exact kr_mul (by positivity)

theorem sine_price_first {n l : ℕ} (hl : l < 50) :
    sineSquarePrice n + longPrice 1.085 n + longPrice 0.895 n +
      kr * 0.7935^n * 1.085 * 0.000870 +
      kr * (0.7935^n * (0.0106 * (0.09+0.01937))) ≤ sineStep n l := by
  have := failRate_nonneg n
  rw [sineStep,ite_eq_left hl,sinePrefix,sineSquarePrice,
    mul_assoc kr (0.7935^n),mul_assoc kr]
  refine (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (kr_cube_mul ?_) (kr_mul ?_)) (longPrice_upper _ ?_))
      (longPrice_upper _ ?_)) (kr_mul ?_)) (kr_mul ?_)).trans (le_of_eq ?_)
    <;> first | positivity | ring

theorem sine_price_mixed {n l : ℕ} (hl : ¬ l < 50) :
    kr * preMissProb n * 1.085 * (2*(0.09+0.01937)+0.000870) +
      kr * (preMissProb n * (0.0106 * (0.09+0.01937))) ≤ sineStep n l := by
  have hn := prefixPrice_nonneg n
  have h := mul_le_mul_of_nonneg_right
    (one_le_pow₀ stepRatio_ge_one (n:=l-50)) hn
  rw [sineStep,ite_eq_right hl,mul_assoc kr (preMissProb n),mul_assoc kr]
  refine (add_le_add (kr_mul ?_) (kr_mul ?_)).trans ?_ <;> first | positivity | linarith only [hn,h]

theorem sine_low_late (d : ℕ) {n : ℕ} (hn : ¬ n < 50) (hn' : n < 1500) :
    sineLowDensity d n ≤ 2.55 * stepRatio^(n-50) := by
  have h := widthRatio_upper d (not_lt.mp hn) hn'
  have hs := stepRatio_pos
  rw [sineLowDensity,weightedLow,ite_eq_right hn,ordinaryLow,ite_eq_right hn,sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_eq_mul_one_div]
  linarith only [h,sq_nonneg (stepRatio^(n-50))]

theorem sine_high_late (d : ℕ) {n : ℕ} (hn : ¬ n < 50) (hn' : n < 1500) :
    sineHighDensity d n ≤ 0.06 * stepRatio^(n-50) := by
  have h := widthRatio_upper d (not_lt.mp hn) hn'
  have hs := stepRatio_pos
  rw [sineHighDensity,weightedHigh,ite_eq_right hn,ordinaryHigh,ite_eq_right hn,sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_eq_mul_one_div]
  linarith only [h,sq_nonneg (stepRatio^(n-50))]

theorem sine_price_late {n l : ℕ} (hn : ¬ n < 50) (hnl : n < l) :
    kr * (preMissProb n * ((2.55 * stepRatio^(n-50)) * (0.09+0.01937))) +
      kr * (preMissProb n * ((0.06 * stepRatio^(n-50)) * (0.09+0.01937))) ≤ sineStep n l := by
  have hp := prefixPrice_nonneg n
  have hs := stepRatio_pos
  have he := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ stepRatio_ge_one (Nat.sub_le_sub_right hnl.le 50)) hp
  have h₀ := mul_nonneg (pow_nonneg hs.le (n-50)) hp
  rw [sineStep,ite_eq_right (show ¬ l < 50 by omega)]
  refine (add_le_add (kr_mul ?_) (kr_mul ?_)).trans ?_ <;> first | positivity | linarith only [he,h₀]

end StrictPolya.Rows
end
end

/-! ## All orders of the short sine symbol with the two output rows -/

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

variable {thin : Bool} {P Q : Ambient d → ℝ}

theorem shortSine_layers (i l : Fin (4*d)) :
    shortSine i l = fun ξ η =>
      sineLayer i (lowStart i) (decide (l.val < 100)) (headGate i i) (headGate i l) ξ η -
      sineLayer i 2.309999 false (fun _ => 0) (fun _ => 0) ξ η := rfl

theorem StepPrice.sine (hd : 100000000 ≤ d) (hi : head (some i)) (hl : head (some l))
    (hil : axis i < axis l) :
    StepPrice hd hi hi hl (shortSine i l) (sineStep (axis i) (axis l)) := by
  have h₀ : ownIndex hd hi ≤ ownIndex hd hi := le_rfl
  have h₁ : ownIndex hd hi ≤ ownIndex hd hl := hil.le
  have hlow := PatchDensity.sine_low hd hi hl hil
  have hhigh := PatchDensity.sine_high hd hi hl hil
  rw [shortSine_layers]
  by_cases hl' : (axis l).val < 50
  · have hi' : (axis i).val < 50 := Nat.lt_trans hil hl'
    have g := LocalPair.first h₀ h₁ hi'
    have hw := first_sine hd hi hl hil hi'
    have hu := plain_sine (fun z => (hhigh z).mono (sineHighDensity_first d hi'))
      g Zone.upperSine_balanced
    rw [decide_eq_true ((axis_first_iff hd hl).mp hl'),headGate_first hd hi hi',
      headGate_first hd hl hl']
    exact (hw.sub hu).mono (sine_price_first hl')
  have g := LocalPair.prior h₀ h₁
  rw [decide_eq_false (mt (axis_first_iff hd hl).mpr hl'),headGate_late hd hl hl']
  by_cases hi' : (axis i).val < 50
  · have hw := mixed_sine (fun z => (hlow z).mono (sineLowDensity_first d hi'))
      g (UnitFactor.headValue i i)
    have hu := plain_sine (fun z => (hhigh z).mono (sineHighDensity_first d hi'))
      g Zone.upperSine_balanced
    exact (hw.sub hu).mono (sine_price_mixed hl')
  rw [headGate_late hd hi hi']
  have hw := plain_sine (fun z => (hlow z).mono (sine_low_late d hi' (head_axis hd hi)))
    g Zone.lowerSine_balanced
  have hu := plain_sine (fun z => (hhigh z).mono (sine_high_late d hi' (head_axis hd hi)))
    g Zone.upperSine_balanced
  exact (hw.sub hu).mono (sine_price_late hi' hil)

end StrictPolya.Rows
end
end
