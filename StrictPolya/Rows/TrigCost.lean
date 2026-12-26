/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import StrictPolya.Rows.FourierSeparated
public import StrictPolya.Rows.Unitary
public import StrictPolya.Times
import Mathlib.Tactic

/-! # Sinc and first and second cosine divided differences -/

/-! ## Laplace moments and measurable real separated kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real

theorem Separated.real_integral {X Y T : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace T] {μ : Measure T} [SFinite μ] [SecondCountableTopology (Lp ℂ 2 μ)]
    {a : X → T → ℝ} {b : Y → T → ℝ}
    (ha : ∀ x, Integrable (fun u => a x u ^ 2) μ)
    (hb : ∀ y, Integrable (fun u => b y u ^ 2) μ)
    (hma : Measurable (Function.uncurry a)) (hmb : Measurable (Function.uncurry b)) :
    Separated (fun x y => ((∫ u, a x u * b y u ∂μ : ℝ) : ℂ))
      (fun x => ∫ u, a x u ^ 2 ∂μ) (fun y => ∫ u, b y u ^ 2 ∂μ) := by
  have h₁ (x : X) : MemLp (fun u => (a x u : ℂ)) 2 μ := by
    have hm : Measurable (a x) := hma.comp (measurable_const.prodMk measurable_id)
    apply (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable).mpr
    simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs] using ha x
  have h₂ (y : Y) : MemLp (fun u => (b y u : ℂ)) 2 μ := by
    have hm : Measurable (b y) := hmb.comp (measurable_const.prodMk measurable_id)
    apply (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable).mpr
    simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hb y
  have h := Separated.integral_measurable (μ := μ)
    (a := fun x u => (a x u : ℂ)) (b := fun y u => (b y u : ℂ)) h₁ h₂
    (Complex.continuous_ofReal.measurable.comp hma) (Complex.continuous_ofReal.measurable.comp hmb)
  simpa only [Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] using h

namespace Laplace

variable {r : ℝ}

theorem moment (n : ℕ) (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), t^n * exp (-(r*t))) = (n.factorial:ℝ)/r^(n+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by positivity : (0:ℝ) < (n:ℝ)+1) hr
  rw [add_sub_cancel_right,Gamma_nat_eq_factorial,← Nat.cast_add_one]
    at h
  simpa only [Real.rpow_natCast,one_div,inv_pow,div_eq_mul_inv,mul_comm,mul_one,one_mul] using h

theorem integrable_moment (n : ℕ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t^n * exp (-(r*t))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [moment n hr]
  positivity

theorem exp_integral (hr : 0 < r) :
    ∫ t in Ioi (0:ℝ), exp (-(r*t)) = 1/r := by
  simpa only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,Nat.zero_add,pow_one] using moment 0 hr

theorem exp_integrable (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => exp (-(r*t))) (Ioi 0) := by
  simpa only [pow_zero,one_mul] using integrable_moment 0 hr

end Laplace


end StrictPolya.Rows
end
end

/-! ## Weighted Laplace separation of the crossing ratios -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real
namespace Laplace

variable {w : ℝ → ℝ} {s t u : ℝ} {n : ℕ}

def left (n : ℕ) (w : ℝ → ℝ) (s u : ℝ) :=
  if 0 < s then s^(n+1) * exp (-(s*u)) * √(u^n * w u) else 0

def right (n : ℕ) (w : ℝ → ℝ) (t u : ℝ) :=
  if 0 < t then exp (-(t*u)) * √(u^n / w u) else 0

def crossing (n : ℕ) (s t : ℝ) :=
  if 0 < s ∧ 0 < t then (s/(s+t))^(n+1) else 0

def energy (f : ℝ → ℝ → ℝ) (s : ℝ) := ∫ u in Ioi (0:ℝ), f s u ^ 2

theorem energy_nonneg (f : ℝ → ℝ → ℝ) (s : ℝ) : 0 ≤ energy f s :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem energy_measurable {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (energy f) :=
  StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
    (f := fun s u => f s u ^ 2) (hf.pow_const 2).stronglyMeasurable)

theorem left_measurable (n : ℕ) (hw : Measurable w) :
    Measurable (Function.uncurry (left n w)) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (((measurable_fst.pow_const _).mul (measurable_fst.mul measurable_snd).neg.exp).mul
      ((measurable_snd.pow_const _).mul (hw.comp measurable_snd)).sqrt)
    measurable_const

theorem right_measurable (n : ℕ) (hw : Measurable w) :
    Measurable (Function.uncurry (right n w)) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((measurable_fst.mul measurable_snd).neg.exp.mul
      ((measurable_snd.pow_const _).div (hw.comp measurable_snd)).sqrt)
    measurable_const

theorem left_sq (hs : 0 < s) (hu : 0 < u) (hw : 0 < w u) :
    left n w s u ^ 2 = (s^(n+1))^2 * exp (-(2*s*u)) * (u^n * w u) := by
  rw [left,ite_eq_left hs,mul_pow,mul_pow,sq_sqrt (by positivity),
    sq (exp _),← exp_add,show -(s*u) + -(s*u) = -(2*s*u) by ring]

theorem right_sq (ht : 0 < t) (hu : 0 < u) (hw : 0 < w u) :
    right n w t u ^ 2 = exp (-(2*t*u)) * (u^n / w u) := by
  rw [right,ite_eq_left ht,mul_pow,sq_sqrt (by positivity),
    sq (exp _),← exp_add,show -(t*u) + -(t*u) = -(2*t*u) by ring]

theorem left_right (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hw : 0 < w u) :
    left n w s u * right n w t u =
      s^(n+1) * (u^n * exp (-((s+t)*u))) := by
  have h : √(u^n * w u) * √(u^n / w u) = u^n := by
    rw [← sqrt_mul (by positivity),show u^n * w u * (u^n / w u) = (u^n)^2 by
      field_simp, sqrt_sq (by positivity)]
  rw [left,right,ite_eq_left hs,ite_eq_left ht,add_mul,neg_add,exp_add]
  conv_rhs => rw [← h]
  ring

theorem crossing_integral (hn : n = 0 ∨ n = 1) (hw : ∀ u, 0 < u → 0 < w u)
    (s t : ℝ) :
    ∫ u in Ioi (0:ℝ), left n w s u * right n w t u = crossing n s t := by
  by_cases hs : 0 < s
  · by_cases ht : 0 < t
    · rw [crossing,ite_eq_left ⟨hs,ht⟩]
      have h : (n.factorial:ℝ) = 1 := by rcases hn with rfl|rfl <;> norm_num
      have he := setIntegral_congr_fun (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi
        (f := fun u => left n w s u * right n w t u)
        (g := fun u => s^(n+1) * (u^n * exp (-((s+t)*u))))
        (fun u hu => left_right hs ht hu (hw u hu))
      rw [he,integral_const_mul,moment n (add_pos hs ht),h,div_pow,mul_one_div]
    · simp only [right,ht,ite_false,mul_zero,integral_zero,crossing,and_false]
  · simp only [left,hs,ite_false,zero_mul,integral_zero,crossing,false_and]

theorem separated (hn : n = 0 ∨ n = 1) (hm : Measurable w) (hw : ∀ u, 0 < u → 0 < w u)
    (hl : ∀ s, IntegrableOn (fun u => left n w s u ^ 2) (Ioi 0))
    (hr : ∀ t, IntegrableOn (fun u => right n w t u ^ 2) (Ioi 0)) :
    Separated (fun s t => (crossing n s t : ℂ))
      (energy (left n w)) (energy (right n w)) := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  apply (Separated.real_integral (μ := volume.restrict (Ioi (0:ℝ)))
    (a := left n w) (b := right n w) hl hr (left_measurable n hm)
    (right_measurable n hm)).congr
  intro s t
  rw [crossing_integral hn hw]

end Laplace


end StrictPolya.Rows
end
end

/-! ## Rational moments on a half-line -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real
namespace Laplace

variable {a : ℝ}

theorem translate_tail (a : ℝ) (f : ℝ → ℝ) :
    (∫ u in Ioi (0:ℝ), f (u+a)) = ∫ v in Ioi a, f v := by
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi a).indicator f) a]
  apply integral_congr_ae
  filter_upwards with u
  by_cases h : 0 < u
  · rw [indicator_of_mem (show u ∈ Ioi 0 from h),indicator_of_mem
      (show u+a ∈ Ioi a from by simpa using h)]
  · rw [indicator_of_notMem (show u ∉ Ioi 0 from h),indicator_of_notMem
      (show u+a ∉ Ioi a from by simpa using h)]

theorem cauchy_moment (ha : 0 < a) (n : ℕ) :
    (∫ u in Ioi (0:ℝ), (a/(u+a))^(n+2)) = a/((n:ℝ)+1) := by
  let b : ℝ := -((n:ℝ)+2)
  have hb : b < -1 := by unfold b; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have he : ∀ u ∈ Ioi (0:ℝ), (a/(u+a))^(n+2) = a^(n+2) * (u+a)^b := by
    intro u hu
    have hp : 0 < u := hu
    rw [div_pow,div_eq_mul_inv]
    unfold b
    rw [rpow_neg (by positivity),show (n:ℝ)+2 = ↑(n+2:ℕ) by push_cast; rfl,rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,
    translate_tail a (fun v => v^b),integral_Ioi_rpow_of_lt hb ha]
  rw [show b+1 = -((n:ℝ)+1) by unfold b; ring,rpow_neg ha.le,
    ← Nat.cast_add_one,rpow_natCast]
  have h : (0:ℝ) < ↑(n+1:ℕ) := by positivity
  rw [show n+2 = n+1+1 from rfl,pow_succ]
  field_simp

theorem cauchy_integrable (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun u : ℝ => (a/(u+a))^(n+2)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [cauchy_moment ha]
  positivity

theorem inv_sq_integral :
    (∫ u in Ioi (0:ℝ), (1/(u+1))^2) = 1 := by
  simpa using cauchy_moment (a := 1) zero_lt_one 0

theorem inv_sq_integrable :
    IntegrableOn (fun u : ℝ => (1/(u+1))^2) (Ioi 0) :=
  cauchy_integrable zero_lt_one 0

end Laplace


end StrictPolya.Rows
end
end

/-! ## Fubini bounds from a pointwise majorant of nonnegative slices -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real
namespace Laplace

variable {s v : Set ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}

theorem slice_bound (hs : MeasurableSet s) (hv : MeasurableSet v)
    (hf : Measurable (Function.uncurry f)) (hn : ∀ t ∈ s, ∀ u ∈ v, 0 ≤ f t u)
    (hi : ∀ u ∈ v, IntegrableOn (fun t => f t u) s) (hg : IntegrableOn g v)
    (h : ∀ u ∈ v, ∫ t in s, f t u ≤ g u) :
    IntegrableOn (fun t => ∫ u in v, f t u) s ∧
      (∫ t in s, ∫ u in v, f t u) ≤ ∫ u in v, g u := by
  let μ : Measure ℝ := volume.restrict s
  let ν : Measure ℝ := volume.restrict v
  have hm : Measurable (fun u => ∫ t in s, ‖f t u‖) :=
    (StronglyMeasurable.integral_prod_right (f := fun u t => ‖f t u‖)
      ((hf.comp measurable_swap).norm.stronglyMeasurable)).measurable
  have hprod : Integrable (Function.uncurry f) (μ.prod ν) := by
    apply (integrable_prod_iff' hf.aestronglyMeasurable).mpr
    constructor
    · exact (ae_restrict_mem hv).mono hi
    apply Integrable.mono' hg hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hv] with u hu
    have he : (∫ t in s, ‖f t u‖) = ∫ t in s, f t u := by
      apply setIntegral_congr_fun hs
      exact fun t ht => (norm_of_nonneg (hn t ht u hu))
    rw [he,norm_of_nonneg (setIntegral_nonneg hs (fun t ht => hn t ht u hu))]
    exact h u hu
  refine ⟨hprod.integral_prod_left,?_⟩
  rw [integral_integral_swap hprod]
  exact setIntegral_mono_on hprod.integral_prod_right hg hv h

theorem energy_bound (hs : MeasurableSet s) (hf : Measurable (Function.uncurry f))
    (hi : ∀ u > 0, IntegrableOn (fun t => f t u ^ 2) s)
    (hg : IntegrableOn g (Ioi 0))
    (h : ∀ u > 0, ∫ t in s, f t u ^ 2 ≤ g u) :
    IntegrableOn (energy f) s ∧
      (∫ t in s, energy f t) ≤ ∫ u in Ioi 0, g u :=
  slice_bound (f := fun t u => f t u ^ 2) hs measurableSet_Ioi
    (hf.pow_const 2) (fun _ _ _ _ => sq_nonneg _) hi hg h

end Laplace


end StrictPolya.Rows
end
end

/-! ## A linear weight in the Laplace representation -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real
namespace Laplace

variable {w : ℝ → ℝ} {a s t : ℝ} {n : ℕ}

theorem left_energy_zero (n : ℕ) (w : ℝ → ℝ) (hs : ¬0 < s) :
    energy (left n w) s = 0 := by simp [energy,left,hs]

theorem right_energy_zero (n : ℕ) (w : ℝ → ℝ) (ht : ¬0 < t) :
    energy (right n w) t = 0 := by simp [energy,right,ht]

theorem left_integrable_of_energy (he : ∀ s > 0, 0 < energy (left n w) s) (s : ℝ) :
    IntegrableOn (fun u => left n w s u ^ 2) (Ioi 0) := by
  by_cases hs : 0 < s
  · exact Integrable.of_integral_ne_zero (he _ hs).ne'
  · simp only [left,hs,ite_false,zero_pow (show 2 ≠ (0:ℕ) by decide)]
    exact integrable_zero _ _ _

theorem right_integrable (hm : Measurable w) (hw : ∀ u, 0 < u → 1 ≤ w u) (n : ℕ) (t : ℝ) :
    IntegrableOn (fun u => right n w t u ^ 2) (Ioi 0) := by
  by_cases ht : 0 < t
  · have hh : Measurable (right n w t) :=
      (right_measurable n hm).comp (measurable_const.prodMk measurable_id)
    apply Integrable.mono' (integrable_moment n (show 0 < 2*t by positivity))
      (hh.pow_const 2).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu
    have hu' : 0 < u := hu
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),right_sq ht hu'
      (zero_lt_one.trans_le (hw u hu')),mul_comm]
    exact mul_le_mul_of_nonneg_right (div_le_self (pow_nonneg hu'.le _) (hw u hu'))
      (exp_pos _).le
  · simp only [right,ht,ite_false,zero_pow (show 2 ≠ (0:ℕ) by decide)]
    exact integrable_zero _ _ _

def linear (a u : ℝ) := u+a

theorem linear_measurable (a : ℝ) : Measurable (linear a) := measurable_id.add_const _

theorem linear_ge_one (ha : 1 ≤ a) (u : ℝ) (hu : 0 < u) : 1 ≤ linear a u :=
  ha.trans (le_add_of_nonneg_left hu.le)

theorem linear_pos (ha : 0 < a) (u : ℝ) (hu : 0 < u) : 0 < linear a u := add_pos hu ha

theorem left_linear (ha : 0 < a) (hs : 0 < s) :
    energy (left 0 (linear a)) s = 1/4 + a*s/2 := by
  let r := 2*s
  have hr : 0 < r := by unfold r; positivity
  have he : ∀ u ∈ Ioi (0:ℝ), left 0 (linear a) s u ^ 2 =
      s^2 * (u^1 * exp (-(r*u)) + a*exp (-(r*u))) := by
    intro u hu
    rw [left_sq hs hu (linear_pos ha u hu)]
    unfold linear r
    ring
  rw [energy,setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,
    integral_add (integrable_moment 1 hr) (Integrable.const_mul (exp_integrable hr) a),
    integral_const_mul,moment _ hr,exp_integral hr]
  unfold r
  norm_num
  field_simp
  ring

theorem separated_linear (ha : 1 ≤ a) :
    Separated (fun s t => (crossing 0 s t : ℂ))
      (energy (left 0 (linear a))) (energy (right 0 (linear a))) := by
  have hp := zero_lt_one.trans_le ha
  refine separated (Or.inl rfl) (linear_measurable _) (linear_pos hp)
    (left_integrable_of_energy ?_) (right_integrable (linear_measurable _) (linear_ge_one ha) _)
  intro s hs
  rw [left_linear hp hs]
  positivity

end Laplace


end StrictPolya.Rows
end
end

/-! ## Isolating the integrable singularity of the low-side energy -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set
namespace Laplace

variable {u t : ℝ}

/-- The unbounded part of the energy has a fixed one-dimensional integral. -/
def spikeIntegrand (t u : ℝ) := exp (-(2*u*t)) * u * (1/(u+1))^2

def spike := (Ioi (0:ℝ)).indicator (fun t => ∫ u in Ioi (0:ℝ), spikeIntegrand t u)

theorem spikeIntegrand_measurable : Measurable (Function.uncurry spikeIntegrand) := by
  unfold spikeIntegrand Function.uncurry
  fun_prop

theorem spike_measurable : Measurable spike :=
  (spikeIntegrand_measurable.stronglyMeasurable.integral_prod_right.measurable).indicator
    measurableSet_Ioi

theorem spike_nonneg (t : ℝ) : 0 ≤ spike t := by
  apply indicator_nonneg (fun t _ => ?_)
  refine setIntegral_nonneg measurableSet_Ioi (fun u hu => ?_)
  have hu' : 0 < u := hu
  unfold spikeIntegrand
  positivity

theorem spikeIntegrand_left (hu : 0 < u) :
    IntegrableOn (fun t => spikeIntegrand t u) (Ioi 0) :=
  (Integrable.mul_const (exp_integrable (show 0 < 2*u by positivity)) u).mul_const _

theorem spikeIntegrand_integral (hu : 0 < u) :
    ∫ t in Ioi (0:ℝ), spikeIntegrand t u = 1/2 * (1/(u+1))^2 := by
  unfold spikeIntegrand
  rw [integral_mul_const,integral_mul_const,exp_integral (show 0 < 2*u by positivity)]
  field_simp

theorem spike_slice :
    IntegrableOn (fun t => ∫ u in Ioi (0:ℝ), spikeIntegrand t u) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), ∫ u in Ioi (0:ℝ), spikeIntegrand t u) ≤ 1/2 := by
  have h := slice_bound (s := Ioi 0) (v := Ioi 0) measurableSet_Ioi measurableSet_Ioi
    spikeIntegrand_measurable (fun t _ u hu => by
      have hp : 0 < u := hu
      unfold spikeIntegrand
      positivity) (fun _ hu => spikeIntegrand_left hu)
    (Integrable.const_mul inv_sq_integrable (1/2)) (fun _ hu => (spikeIntegrand_integral hu).le)
  rw [integral_const_mul,inv_sq_integral,mul_one] at h
  exact h

theorem spike_integrable : Integrable spike :=
  spike_slice.1.integrable_indicator measurableSet_Ioi

theorem spike_integral : (∫ t, spike t) ≤ 1/2 := by
  rw [spike,integral_indicator measurableSet_Ioi]
  exact spike_slice.2

theorem spikeIntegrand_right (ht : 0 < t) :
    IntegrableOn (fun u => spikeIntegrand t u) (Ioi 0) := by
  have hm : Measurable (spikeIntegrand t) :=
    by unfold spikeIntegrand; fun_prop
  apply Integrable.mono' (integrable_moment 1 (show 0 < 2*t by positivity))
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  have hp : 0 < u := hu
  rw [spikeIntegrand,norm_of_nonneg (by positivity),pow_one,show 2*u*t = 2*t*u by ring,
    mul_comm (exp _)]
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) (one_div_le_one_div_of_le zero_lt_one
      (le_add_of_nonneg_left hp.le) |>.trans (by norm_num)))

theorem right_linear_bound (t : ℝ) :
    energy (right 0 (linear 1)) t ≤ 1 + spike t := by
  by_cases ht : 0 < t
  · rw [energy,spike,indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht)]
    conv_rhs => lhs; rw [← inv_sq_integral]
    rw [← integral_add inv_sq_integrable (spikeIntegrand_right ht)]
    refine setIntegral_mono_on (right_integrable (linear_measurable 1)
      (linear_ge_one le_rfl) 0 t) (Integrable.add inv_sq_integrable
      (spikeIntegrand_right ht)) measurableSet_Ioi ?_
    intro u hu
    have hp : 0 < u := hu
    rw [right_sq ht hp (linear_pos zero_lt_one _ hp),spikeIntegrand,
      show 2*u*t = 2*t*u by ring,linear,pow_zero]
    have he : exp (-(2*t*u)) ≤ 1 := exp_le_one_iff.mpr (by have := mul_pos ht hp; nlinarith)
    field_simp
    linarith only [he]
  · rw [right_energy_zero _ _ ht]
    exact add_nonneg zero_le_one (spike_nonneg _)

end Laplace


end StrictPolya.Rows
end
end

/-! ## Integral angular factors of orders one, two and three -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real

theorem sin_sinc (x : ℝ) : sin x = x * sinc x := by
  by_cases h : x = 0
  · simp [h]
  rw [sinc_of_ne_zero h,mul_div_cancel₀ _ h]

theorem sin_phase_integral (x : ℝ) :
    sin x = x * ∫ a in (0:ℝ)..1, cos (a*x) := by
  rw [← intervalIntegral.integral_const_mul]
  have h (a : ℝ) : HasDerivAt (fun t => sin (t*x)) (x * cos (a*x)) a := by
    convert! ((hasDerivAt_id' a).mul_const x).sin using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => h a)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

theorem sinc_phase_integral (x : ℝ) :
    sinc x = ∫ a in (0:ℝ)..1, cos (a*x) := by
  by_cases h : x = 0
  · simp [h]
  exact mul_left_cancel₀ h ((sin_sinc x).symm.trans (sin_phase_integral x))

theorem cosine_phase_integral (x : ℝ) :
    cos x - 1 = -(x^2) * ∫ a in (0:ℝ)..1, (1-a) * cos (a*x) := by
  rw [← intervalIntegral.integral_const_mul]
  have h (a : ℝ) : HasDerivAt (fun t => cos (t*x) + (t-1)*x*sin (t*x))
      (-(x^2) * ((1-a)*cos (a*x))) a := by
    have ht := (hasDerivAt_id' a).mul_const x
    convert! ht.cos.add ((((hasDerivAt_id' a).sub_const 1).mul_const x).mul ht.sin) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => h a)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

theorem cubic_phase_integral (x : ℝ) :
    sin x - x*cos x = x^3 * ∫ a in (0:ℝ)..1, a^2 * sinc (a*x) := by
  rw [← intervalIntegral.integral_const_mul]
  have h (a : ℝ) : HasDerivAt (fun t => sin (t*x) - t*x*cos (t*x))
      (x^3 * (a^2 * sinc (a*x))) a := by
    have ht := (hasDerivAt_id' a).mul_const x
    convert! ht.sin.sub (ht.mul ht.cos) using 1
    rw [sin_sinc]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => h a)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

theorem sinc_sub_cos_upper (x : ℝ) : sinc x - cos x ≤ x^2/3 := by
  by_cases h : x = 0
  · simp [h]
  have he : sinc x - cos x = x^2 * ∫ a in (0:ℝ)..1, a^2 * sinc (a*x) := by
    apply mul_left_cancel₀ h
    rw [mul_sub,← sin_sinc,← mul_assoc,← pow_succ',← cubic_phase_integral]
  rw [he,show x^2/3 = x^2*(1/3) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hu : (∫ a in (0:ℝ)..1, a^2) = 1/3 := by
    rw [integral_pow]
    norm_num
  rw [← hu]
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  · exact fun a _ => mul_le_of_le_one_right (sq_nonneg _) (sinc_le_one _)

theorem interval_sq_cos :
    (∫ a in (0:ℝ)..0.09, cos (turnRate * a)^2) = 0.09/2 := by
  have h (a : ℝ) : HasDerivAt (fun t => t/2 + sin (2*turnRate*t)/(4*turnRate))
      (cos (turnRate*a)^2) a := by
    convert! ((hasDerivAt_id' a).div_const 2).add
      ((((hasDerivAt_id' a).const_mul (2*turnRate)).sin).div_const (4*turnRate)) using 1
    rw [mul_assoc,cos_two_mul]
    have hk := turnRate_pos
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => h a)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [show 2*turnRate*0.09 = π by unfold turnRate; ring,sin_pi]
  ring_nf
  simp

theorem interval_sq_sin :
    (∫ a in (0:ℝ)..0.09, sin (turnRate * a)^2) = 0.09/2 := by
  have he (a : ℝ) : sin (turnRate * a)^2 = 1 - cos (turnRate * a)^2 := by
    linarith only [sin_sq_add_cos_sq (turnRate*a)]
  simp_rw [he]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (by apply Continuous.intervalIntegrable; fun_prop),interval_sq_cos,
    intervalIntegral.integral_const]
  norm_num

end StrictPolya.Rows
end
end

/-! ## Cubic cancellation and cosine splitting on a transition square -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

theorem phase_eq (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 0.09) (hy : y ∈ Icc (0:ℝ) 0.09) :
    ramp x - ramp y = turnRate * (x-y) := by
  rw [ramp_middle hx,ramp_middle hy,mul_sub]

theorem sineLaw_square (x y a b : ℝ) (hx : x ∈ Icc (0:ℝ) 0.09) (hy : y ∈ Icc (0:ℝ) 0.09) :
    sineLaw x y a b =
      (turnRate*(x-y))^3 * (∫ t in (0:ℝ)..1, t^2 * sinc (t * (turnRate*(x-y)))) +
      turnRate*(x-y)*((1-a)*cos (ramp x)*cos (ramp y)+(1-b)*sin (ramp x)*sin (ramp y)) := by
  rw [sineLaw,← cubic_phase_integral,← phase_eq x y hx hy,cos_sub]
  ring

theorem cosineLaw_square (x y a b : ℝ) (hx : x ∈ Icc (0:ℝ) 0.09)
    (hy : y ∈ Icc (0:ℝ) 0.09) :
    cosineLaw x y a b =
      (turnRate*(x-y))^2 * (∫ t in (0:ℝ)..1, (a-(1-t)) * cos (t * (turnRate*(x-y)))) +
      turnRate*(x-y)*(a-b)*cos (ramp x)*sin (ramp y) := by
  let z := turnRate*(x-y)
  have he : z^2 * (∫ t in (0:ℝ)..1, (a-(1-t))*cos (t*z)) =
      (cos z - 1) + z*a*sin z := by
    simp_rw [sub_mul a]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,
      cosine_phase_integral z,sin_phase_integral z]
    ring
  rw [cosineLaw,he]
  unfold z
  rw [← phase_eq x y hx hy,sin_sub]
  ring

theorem square_coefficient_mass (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, (a - (1-t))^2) ≤ 1/3 := by
  have hd (x : ℝ) : HasDerivAt (fun t => (a-(1-t))^3/3) ((a-(1-x))^2) x := by
    convert! ((((hasDerivAt_id' x).const_sub 1).const_sub a).pow 3).div_const 3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  nlinarith only [mul_nonneg ha.1 (sub_nonneg.mpr ha.2)]

theorem square_coefficient_cost (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    Real.sqrt (∫ t in (0:ℝ)..1, (a - (1-t))^2) ≤ 0.578 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by norm_num,(square_coefficient_mass a ha).trans (by norm_num)⟩

end StrictPolya.Rows
end
end

/-! ## Disjoint transition rectangles and coverage at short displacement -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000


open Real Set

theorem shortRadius_pos : 0 < shortRadius := by norm_num [shortRadius]

/-- Both endpoints of the ramp are included in its square.
    An exterior point is assigned to exactly one open side. -/
inductive Zone
  | square
  | lowLong
  | highLong
  | lowShort
  | highShort
  | flatLow
  | flatHigh
  deriving DecidableEq, Fintype

namespace Zone

def left : Zone → Set ℝ
  | square => Icc 0 0.09
  | lowLong => Icc 0 0.01475
  | highLong => Ioc 0.09 0.10475
  | lowShort => Ico (-0.01475) 0
  | highShort => Icc 0.07525 0.09
  | flatLow => Ico (-0.000001) 0
  | flatHigh => Ioc 0.09 0.104751

def right : Zone → Set ℝ
  | square => Icc 0 0.09
  | lowLong => Ico (-0.01475) 0
  | highLong => Icc 0.07525 0.09
  | lowShort => Icc 0 0.01475
  | highShort => Ioc 0.09 0.10475
  | flatLow => Ico (-0.014751) 0
  | flatHigh => Ioc 0.09 0.090001

def Hit (z : Zone) (x y : ℝ) : Prop := x ∈ z.left ∧ y ∈ z.right

theorem left_measurable (z : Zone) : MeasurableSet z.left := by
  cases z <;> simp only [left] <;> measurability

theorem right_measurable (z : Zone) : MeasurableSet z.right := by
  cases z <;> simp only [right] <;> measurability

theorem hit_measurable (z : Zone) {X : Type*} [MeasurableSpace X] {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | z.Hit (f x) (g x)} :=
  ((left_measurable z).preimage hf).inter ((right_measurable z).preimage hg)

variable {z z' : Zone} {x y : ℝ}

theorem Hit.unique (h : z.Hit x y) (h' : z'.Hit x y) : z = z' := by
  cases z <;> cases z' <;> first | rfl | (
    simp only [Hit,left,right,mem_Icc,mem_Ico,mem_Ioc] at h h'
    linarith only [h,h'])

theorem Hit.range (h : z.Hit x y) :
    x ∈ Icc (-0.014751:ℝ) 0.104751 ∧ y ∈ Icc (-0.014751:ℝ) 0.104751 := by
  cases z <;> simp only [Hit,left,right,mem_Icc,mem_Ico,mem_Ioc] at h ⊢ <;>
    exact ⟨⟨by linarith only [h],by linarith only [h]⟩,
      ⟨by linarith only [h],by linarith only [h]⟩⟩

theorem Hit.dist (h : z.Hit x y) : |x-y| ≤ 0.09 := by
  cases z <;> simp only [Hit,left,right,mem_Icc,mem_Ico,mem_Ioc] at h <;>
    exact abs_le.mpr ⟨by linarith only [h],by linarith only [h]⟩

theorem covers (h : |x-y| ≤ 0.01475) :
    (∃ z : Zone, z.Hit x y) ∨ (x < 0 ∧ y < 0) ∨ (0.09 < x ∧ 0.09 < y) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rcases lt_or_ge x 0 with hx|hx
  · rcases lt_or_ge y 0 with hy|hy
    · exact .inr (.inl ⟨hx,hy⟩)
    · exact .inl ⟨lowShort,⟨by linarith,hx⟩,hy,by linarith⟩
  rcases lt_or_ge (0.09:ℝ) x with hx'|hx'
  · rcases lt_or_ge (0.09:ℝ) y with hy|hy
    · exact .inr (.inr ⟨hx',hy⟩)
    · exact .inl ⟨highLong,⟨hx',by linarith⟩,by linarith,hy⟩
  rcases lt_or_ge y 0 with hy|hy
  · exact .inl ⟨lowLong,⟨hx,by linarith⟩,by linarith,hy⟩
  rcases lt_or_ge (0.09:ℝ) y with hy'|hy'
  · exact .inl ⟨highShort,⟨by linarith,hx'⟩,hy',by linarith⟩
  · exact .inl ⟨square,⟨hx,hx'⟩,hy,hy'⟩

theorem sine_covers (a b : ℝ) (h : |x-y| ≤ 0.01475)
    (hx : a ≠ 0 → -0.000001 ≤ x) (hy : b ≠ 0 → y ≤ 0.090001) :
    (∃ z : Zone, z.Hit x y) ∨ sineLaw x y a b = 0 := by
  rcases covers h with hs|hs|hs
  · exact .inl hs
  · by_cases ha : a = 0
    · exact .inr (by simp [sineLaw,ramp_zero hs.1.le,ramp_zero hs.2.le,ha])
    · exact .inl ⟨flatLow,⟨hx ha,hs.1⟩,by linarith only [hx ha,(abs_le.mp h).2],hs.2⟩
  · by_cases hb : b = 0
    · exact .inr (by simp [sineLaw,ramp_full hs.1.le,ramp_full hs.2.le,hb])
    · exact .inl ⟨flatHigh,⟨hs.1,by linarith only [hy hb,(abs_le.mp h).2]⟩,hs.2,hy hb⟩

theorem cosine_covers (a b : ℝ) (h : |x-y| ≤ 0.01475) :
    (∃ z : Zone, z.Hit x y) ∨ cosineLaw x y a b = 0 := by
  rcases covers h with hs|hs|hs
  · exact .inl hs
  · exact .inr (by simp [cosineLaw,ramp_zero hs.1.le,ramp_zero hs.2.le])
  · exact .inr (by simp [cosineLaw,ramp_full hs.1.le,ramp_full hs.2.le])

end Zone

end StrictPolya.Rows
end
end

/-! ## Separated trigonometric integrals for the phase difference -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real

variable {w : ℝ → ℝ} {θ : ℝ}

/-- Two real coordinates of a weighted unit complex exponential. -/
def cosineVector (w : ℝ → ℝ) (θ x u : ℝ) := √(w u) * cos (u*x+θ)
def sineVector (w : ℝ → ℝ) (θ x u : ℝ) := √(w u) * sin (u*x+θ)

theorem cosineVector_cont (hw : Continuous w) (θ : ℝ) :
    Continuous (Function.uncurry (cosineVector w θ)) := by
  unfold cosineVector Function.uncurry
  fun_prop

theorem sineVector_cont (hw : Continuous w) (θ : ℝ) :
    Continuous (Function.uncurry (sineVector w θ)) := by
  unfold sineVector Function.uncurry
  fun_prop

theorem cosineVector_sq (hw : Continuous w) (θ x : ℝ) :
    IntegrableOn (fun u => cosineVector w θ x u ^ 2) (Ioc (0:ℝ) 1) := by
  apply Continuous.integrableOn_Ioc
  unfold cosineVector
  fun_prop

theorem sineVector_sq (hw : Continuous w) (θ x : ℝ) :
    IntegrableOn (fun u => sineVector w θ x u ^ 2) (Ioc (0:ℝ) 1) := by
  apply Continuous.integrableOn_Ioc
  unfold sineVector
  fun_prop

theorem cosineVector_energy (hw : Continuous w) (hn : ∀ u ∈ Ioc (0:ℝ) 1, 0 ≤ w u)
    (θ x : ℝ) :
    (∫ u in Ioc (0:ℝ) 1, cosineVector w θ x u ^ 2) +
    (∫ u in Ioc (0:ℝ) 1, sineVector w θ x u ^ 2) = ∫ u in (0:ℝ)..1, w u := by
  rw [← integral_add (cosineVector_sq hw _ _) (sineVector_sq hw _ _),
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
  rw [cosineVector,sineVector,mul_pow,mul_pow,sq_sqrt (hn u hu),← mul_add,
    cos_sq_add_sin_sq,mul_one]

theorem cosineVector_inner (hw : Continuous w) (hn : ∀ u ∈ Ioc (0:ℝ) 1, 0 ≤ w u)
    (θ x y : ℝ) :
    (∫ u in Ioc (0:ℝ) 1, cosineVector w θ x u * cosineVector w 0 y u) +
      (∫ u in Ioc (0:ℝ) 1, sineVector w θ x u * sineVector w 0 y u) =
        ∫ u in (0:ℝ)..1, w u * cos (u*(x-y)+θ) := by
  have hc : IntegrableOn (fun u => cosineVector w θ x u * cosineVector w 0 y u) (Ioc 0 1) := by
    apply Continuous.integrableOn_Ioc
    unfold cosineVector
    fun_prop
  have hs : IntegrableOn (fun u => sineVector w θ x u * sineVector w 0 y u) (Ioc 0 1) := by
    apply Continuous.integrableOn_Ioc
    unfold sineVector
    fun_prop
  rw [← integral_add hc hs,intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
  rw [show u*(x-y)+θ = (u*x+θ)-(u*y+0) by ring,cos_sub]
  unfold cosineVector sineVector
  rw [mul_mul_mul_comm,mul_mul_mul_comm (√(w u)) (sin _),mul_self_sqrt (hn u hu),mul_add]

theorem cosineAverage_separated (hw : Continuous w) (hn : ∀ u ∈ Ioc (0:ℝ) 1, 0 ≤ w u)
    (θ : ℝ) :
    Separated (fun x y : ℝ => ((∫ u in (0:ℝ)..1, w u * cos (u*(x-y)+θ) : ℝ) : ℂ))
      (fun _ => ∫ u in (0:ℝ)..1, w u) (fun _ => ∫ u in (0:ℝ)..1, w u) := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have hc := Separated.real_integral (μ := volume.restrict (Ioc (0:ℝ) 1))
    (a := cosineVector w θ) (b := cosineVector w 0) (cosineVector_sq hw θ)
    (cosineVector_sq hw 0) (cosineVector_cont hw θ).measurable
    (cosineVector_cont hw 0).measurable
  have hs := Separated.real_integral (μ := volume.restrict (Ioc (0:ℝ) 1))
    (a := sineVector w θ) (b := sineVector w 0) (sineVector_sq hw θ)
    (sineVector_sq hw 0) (sineVector_cont hw θ).measurable
    (sineVector_cont hw 0).measurable
  apply ((hc.add hs).mono (fun x => (cosineVector_energy hw hn θ x).le)
    (fun y => (cosineVector_energy hw hn 0 y).le)).congr
  intro x y
  rw [← Complex.ofReal_add,cosineVector_inner hw hn]


end StrictPolya.Rows
end
end

/-! ## Trig Cost -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real

def cosSlope (x : ℝ) := ∫ a in (0:ℝ)..1, cos (a*x+π/2)

def cosCurvature (x : ℝ) := -(∫ a in (0:ℝ)..1, (1-a)*cos (a*x))

theorem cosSlope_eq (x : ℝ) : cos x - 1 = x*cosSlope x := by
  rw [cosSlope,← intervalIntegral.integral_const_mul]
  have h (a : ℝ) : HasDerivAt (fun t => cos (t*x)) (x*cos (a*x+π/2)) a := by
    convert! ((hasDerivAt_id' a).mul_const x).cos using 1
    rw [cos_add_pi_div_two,mul_comm,one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => h a)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

theorem cosCurvature_eq (x : ℝ) : cos x - 1 = x^2*cosCurvature x := by
  rw [cosine_phase_integral,cosCurvature,neg_mul,mul_neg]

theorem cosSlope_separated :
    Separated (fun x y => (cosSlope (x-y) : ℂ)) (fun _ => 1) (fun _ => 1) := by
  have h := cosineAverage_separated (w := fun _ => 1) continuous_const
    (fun _ _ => zero_le_one) (π/2)
  simpa [cosSlope] using h

theorem sinc_separated :
    Separated (fun x y => (sinc (x-y) : ℂ)) (fun _ => 1) (fun _ => 1) := by
  have h := cosineAverage_separated (w := fun _ => 1) continuous_const
    (fun _ _ => zero_le_one) 0
  simpa [sinc_phase_integral] using h

theorem cosCurvature_separated :
    Separated (fun x y => (cosCurvature (x-y) : ℂ)) (fun _ => 1/2) (fun _ => 1/2) := by
  have h := cosineAverage_separated (w := fun u => 1-u)
    (continuous_const.sub continuous_id) (fun _ hu => sub_nonneg.mpr hu.2) 0
  have he : (∫ u in (0:ℝ)..1, 1-u) = 1/2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (g := fun x : ℝ => x)
      (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const,integral_id]
    norm_num
  simpa only [he,add_zero,cosCurvature,Complex.ofReal_neg] using h.neg


end StrictPolya.Rows
end
end
