/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Refinement.Strips
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import StrictPolya.Geometry.AxisMass
public import StrictPolya.Geometry.EllipseIntegrals
import Mathlib.Tactic

/-! # Explicit miss probabilities for three collar widths -/

/-! ## Fourier representation of the one-dimensional Gaussian -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 600000


@[simp] theorem gaussDensity_neg (x : ℝ) : gaussDensity (-x) = gaussDensity x := by
  simp [gaussDensity]

theorem gaussian_integrable : Integrable (fun x : ℝ => exp (-x^2)) := by
  simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)

theorem gaussDensity_integrable : Integrable gaussDensity :=
  gaussian_integrable.div_const _

theorem gaussian_integral : (∫ x : ℝ, exp (-x^2)) = √π := by
  simpa using integral_gaussian 1

theorem gaussDensity_integral : (∫ x, gaussDensity x) = 1 := by
  unfold gaussDensity
  rw [integral_div,gaussian_integral,div_self (by positivity)]

theorem gaussDensity_half : (∫ x in Ioi (0:ℝ), gaussDensity x) = 1/2 := by
  have he : (∫ x in Ioi (0:ℝ), exp (-x^2)) = √π/2 := by
    simpa using integral_gaussian_Ioi 1
  unfold gaussDensity
  rw [integral_div,he]
  field_simp

theorem gaussian_abs_moment_integrable (n : ℕ) :
    Integrable (fun t : ℝ => |t|^n * exp (-t^2)) := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
    (show -1 < (n:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) n])
  simpa only [neg_one_mul, rpow_natCast, Pi.abs_apply, abs_mul, abs_pow,
    abs_of_pos (exp_pos _)] using hi.abs

theorem gaussian_abs_moment (n : ℕ) :
    (∫ t : ℝ, |t|^n * exp (-t^2)) = Gamma (((n:ℝ)+1)/2) := by
  have h : (∫ t in Ioi (0:ℝ), t^n * exp (-t^2)) = 1/2 * Gamma (((n:ℝ)+1)/2) := by
    simpa only [rpow_natCast, rpow_two] using
      integral_rpow_mul_exp_neg_rpow (by norm_num : (0:ℝ)<2)
        (show -1 < (n:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have he := integral_comp_abs (f:=fun t : ℝ => t^n * exp (-t^2))
  simp only [sq_abs,h] at he
  linarith only [he]

private theorem gaussian_fourier_complex (x : ℝ) :
    (∫ t : ℝ, Complex.exp (↑(2*x*t:ℝ) * Complex.I) * ↑(exp (-t^2))) =
      ↑(√π * exp (-x^2)) := by
  have h := fourierIntegral_gaussian (b:=1) (by norm_num) (↑(2*x:ℝ))
  have he (t : ℝ) : Complex.exp (↑(2*x*t:ℝ) * Complex.I) * ↑(exp (-t^2)) =
      Complex.exp (Complex.I * ↑(2*x:ℝ) * ↑t) * Complex.exp (-1 * (t:ℂ)^2) := by
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  simp_rw [he]
  rw [h,Complex.ofReal_mul (√π),Complex.ofReal_exp,sqrt_eq_rpow,Complex.ofReal_cpow pi_pos.le]
  push_cast
  ring_nf

theorem gaussian_cos_integral (x : ℝ) :
    (∫ t : ℝ, cos (2*x*t) * exp (-t^2)) = √π * exp (-x^2) := by
  let f := fun t : ℝ => Complex.exp (↑(2*x*t:ℝ) * Complex.I) * ↑(exp (-t^2))
  have hi : Integrable f := by
    refine gaussian_integrable.mono' (by unfold f; fun_prop) ?_
    filter_upwards with t
    simp only [f,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (exp_pos _),one_mul,le_refl]
  have h := integral_re hi
  change (∫ t, (f t).re) = (∫ t, f t).re at h
  simp only [f,gaussian_fourier_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re,mul_zero,sub_zero] at h
  exact h

theorem gaussDensity_cos (x : ℝ) :
    gaussDensity x = (∫ t : ℝ, cos (2*x*t) * exp (-t^2)) / π := by
  rw [gaussian_cos_integral,gaussDensity]
  field_simp
  rw [sq_sqrt pi_pos.le]


end StrictPolya
end
end

/-! ## Derivative norm bounds and Hermite recurrence for the Gaussian -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped Topology
set_option maxHeartbeats 550000

def oscillatoryGaussian (n : ℕ) (x t : ℝ) : ℝ :=
  cos (2*x*t + n*(π/2)) * (2*t)^n * exp (-t^2)

/-- Derivatives of the centered Gaussian, expressed as real Fourier integrals. -/
def gaussDeriv (n : ℕ) (x : ℝ) := (∫ t, oscillatoryGaussian n x t) / π

private theorem oscillatoryGaussian_bound (n : ℕ) (x t : ℝ) :
    ‖oscillatoryGaussian n x t‖ ≤ 2^n * (|t|^n * exp (-t^2)) := by
  rw [oscillatoryGaussian,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (exp_pos _)]
  calc
    _ ≤ (1 * (2*|t|)^n) * exp (-t^2) := by
      gcongr
      exact abs_cos_le_one _
    _ = _ := by rw [mul_pow];ring

private theorem oscillatoryGaussian_integrable (n : ℕ) (x : ℝ) :
    Integrable (oscillatoryGaussian n x) := by
  apply ((gaussian_abs_moment_integrable n).const_mul (2^n:ℝ)).mono'
  · unfold oscillatoryGaussian;fun_prop
  · exact Filter.Eventually.of_forall (oscillatoryGaussian_bound n x)

private theorem oscillatoryGaussian_deriv (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => oscillatoryGaussian n y t) (oscillatoryGaussian (n+1) x t) x := by
  have h := ((((hasDerivAt_id' x).const_mul 2).mul_const t).add_const (n*(π/2))).cos
  have h' := (h.mul_const ((2*t)^n)).mul_const (exp (-t^2))
  apply h'.congr_deriv
  rw [oscillatoryGaussian,Nat.cast_add,Nat.cast_one,add_mul (n:ℝ),one_mul,
    ← add_assoc,cos_add_pi_div_two,pow_succ]
  ring

theorem gaussDeriv_zero : gaussDeriv 0 = gaussDensity := by
  funext x
  rw [gaussDensity_cos]
  simp only [gaussDeriv,oscillatoryGaussian,Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one]

theorem gaussDeriv_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (gaussDeriv n) (gaussDeriv (n+1) x) x := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := oscillatoryGaussian n) (F' := oscillatoryGaussian (n+1))
    (x₀:=x) (s:=univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (oscillatoryGaussian_integrable n y).aestronglyMeasurable)
    (oscillatoryGaussian_integrable n x) (oscillatoryGaussian_integrable (n+1) x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t y _ => oscillatoryGaussian_bound (n+1) y t)
    ((gaussian_abs_moment_integrable (n+1)).const_mul (2^(n+1):ℝ))
    (Filter.Eventually.of_forall fun t y _ => oscillatoryGaussian_deriv n y t)
  exact h.2.div_const π

theorem gaussDeriv_continuous (n : ℕ) : Continuous (gaussDeriv n) :=
  continuous_iff_continuousAt.mpr fun x => (gaussDeriv_deriv n x).continuousAt

theorem gaussDeriv_bound (n : ℕ) (x : ℝ) :
    |gaussDeriv n x| ≤ 2^n * Gamma (((n:ℝ)+1)/2)/π := by
  rw [gaussDeriv,abs_div,abs_of_pos pi_pos,← gaussian_abs_moment]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  rw [← integral_const_mul,← Real.norm_eq_abs]
  exact le_trans (norm_integral_le_integral_norm _)
    (integral_mono (oscillatoryGaussian_integrable n x).norm
      ((gaussian_abs_moment_integrable n).const_mul _)
      (oscillatoryGaussian_bound n x))

theorem gaussDeriv_one (x : ℝ) :
    gaussDeriv 1 x = -2*x*gaussDensity x := by
  have h := gaussDeriv_deriv 0 x
  rw [gaussDeriv_zero] at h
  exact h.unique (gaussDensity_deriv x)

theorem gaussDeriv_recurrence (n : ℕ) (x : ℝ) :
    gaussDeriv (n+2) x =
      -2*x*gaussDeriv (n+1) x - 2*((n:ℝ)+1)*gaussDeriv n x := by
  induction n generalizing x with
  | zero =>
    have h := gaussDeriv_deriv 1 x
    rw [funext gaussDeriv_one] at h
    have hd := gaussDeriv_deriv 0 x
    rw [gaussDeriv_zero] at hd
    rw [h.unique (((hasDerivAt_id' x).const_mul (-2)).mul hd),gaussDeriv_zero]
    push_cast
    ring
  | succ n ih =>
    have h := gaussDeriv_deriv (n+2) x
    rw [funext ih] at h
    have hd := (((hasDerivAt_id' x).const_mul (-2)).mul (gaussDeriv_deriv (n+1) x)).sub
      ((gaussDeriv_deriv n x).const_mul (2*((n:ℝ)+1)))
    rw [h.unique hd,Nat.cast_succ]
    ring


end StrictPolya
end
end

/-! ## Differentiating the compactly averaged Gaussian -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped Topology
set_option maxHeartbeats 600000


theorem gaussErf_deriv (x : ℝ) : HasDerivAt gaussErf (2*gaussDensity x) x :=
  (intervalIntegral.integral_hasDerivAt_right
    (gaussDensity_continuous.intervalIntegrable 0 x)
    (gaussDensity_continuous.stronglyMeasurableAtFilter volume _)
    gaussDensity_continuous.continuousAt).const_mul 2

theorem gaussErf_continuous : Continuous gaussErf :=
  continuous_iff_continuousAt.mpr fun x => (gaussErf_deriv x).continuousAt

@[simp] theorem gaussErf_zero : gaussErf 0 = 0 := by simp [gaussErf]

@[simp] theorem gaussErf_neg (x : ℝ) : gaussErf (-x) = -gaussErf x := by
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=x) gaussDensity
  simp only [gaussDensity_neg,neg_zero] at h
  rw [gaussErf, gaussErf,intervalIntegral.integral_symm,← h,mul_neg]

theorem gaussErf_strictMono : StrictMono gaussErf := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(gaussErf_deriv x).deriv]
  exact mul_pos (by norm_num) (gaussDensity_pos x)

/-- Successive derivatives of the error function. -/
def erfDeriv : ℕ → ℝ → ℝ
  | 0 => gaussErf
  | n+1 => fun x => 2 * gaussDeriv n x

theorem erfDeriv_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (erfDeriv n) (erfDeriv (n+1) x) x := by
  cases n with
  | zero => simpa [erfDeriv,gaussDeriv_zero] using gaussErf_deriv x
  | succ n => exact (gaussDeriv_deriv n x).const_mul 2

variable {f g : ℝ → ℝ} {M : ℝ}

theorem shiftAverage_integrable (hf : Continuous f) (t x : ℝ) :
    IntegrableOn (fun z => shiftDensity z * f (x+t*z)) (Icc (-1:ℝ) 1) := by
  have := shiftDensity_continuous
  apply ContinuousOn.integrableOn_Icc
  fun_prop

theorem shiftAverage_const_mul (t x C : ℝ) (f : ℝ → ℝ) :
    shiftAverage t (fun y => C * f y) x = C * shiftAverage t f x := by
  unfold shiftAverage
  simp_rw [mul_left_comm (shiftDensity _) C]
  rw [integral_const_mul]

theorem shiftAverage_abs_le (hf : Continuous f) (hb : ∀ y, |f y| ≤ M) (t x : ℝ) :
    |shiftAverage t f x| ≤ M := by
  apply le_trans abs_integral_le_integral_abs
  calc
    _ ≤ ∫ z in Icc (-1:ℝ) 1, shiftDensity z * M := by
      refine integral_mono (shiftAverage_integrable hf t x).abs
        (shiftDensity_integrable.integrableOn.mul_const _) ?_
      intro z
      dsimp only
      rw [abs_mul,abs_of_nonneg (shiftDensity_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hb _) (shiftDensity_nonneg _)
    _ = _ := by rw [integral_mul_const,shiftDensity_integral_Icc,one_mul]

theorem shiftAverage_deriv (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (hb : ∀ y, |g y| ≤ M) (t x : ℝ) :
    HasDerivAt (shiftAverage t f) (shiftAverage t g x) x := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x z => shiftDensity z * f (x+t*z))
    (F' := fun x z => shiftDensity z * g (x+t*z))
    (x₀:=x) (s:=univ) (μ:=volume.restrict (Icc (-1:ℝ) 1)) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (shiftAverage_integrable hf t y).aestronglyMeasurable)
    (shiftAverage_integrable hf t x) (shiftAverage_integrable hg t x).aestronglyMeasurable
    ?_ (shiftDensity_integrable.integrableOn.mul_const M) ?_).2
  · filter_upwards with z y _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (shiftDensity_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hb _) (shiftDensity_nonneg _)
  · filter_upwards with z y _
    have h := (hd (y+t*z)).comp y ((hasDerivAt_id' y).add_const (t*z))
    rw [mul_one] at h
    exact h.const_mul _

def avgGaussDeriv (n : ℕ) := shiftAverage 0.72 (gaussDeriv n)

theorem avgGaussDeriv_zero : avgGaussDeriv 0 = avgDensity := by
  rw [avgGaussDeriv,gaussDeriv_zero];rfl

theorem avgGaussDeriv_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (avgGaussDeriv n) (avgGaussDeriv (n+1) x) x :=
  shiftAverage_deriv (gaussDeriv_deriv n) (gaussDeriv_continuous (n+1))
    (gaussDeriv_bound (n+1)) _ _

theorem avgGaussDeriv_bound (n : ℕ) (x : ℝ) :
    |avgGaussDeriv n x| ≤ 2^n * Gamma (((n:ℝ)+1)/2)/π :=
  shiftAverage_abs_le (gaussDeriv_continuous n) (gaussDeriv_bound n) _ _

theorem avgErf_deriv (x : ℝ) : HasDerivAt avgErf (2*avgDensity x) x := by
  have hc := gaussDensity_continuous
  have hb (y : ℝ) : |2*gaussDensity y| ≤ 2/√π := by
    rw [abs_of_pos (mul_pos (by norm_num) (gaussDensity_pos _)),gaussDensity,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))) (by positivity)
  have hd := shiftAverage_deriv gaussErf_deriv (by fun_prop) hb 0.72 x
  rw [shiftAverage_const_mul] at hd
  exact hd

def avgErfDeriv : ℕ → ℝ → ℝ
  | 0 => avgErf
  | n+1 => fun x => 2 * avgGaussDeriv n x

theorem avgErfDeriv_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (avgErfDeriv n) (avgErfDeriv (n+1) x) x := by
  cases n with
  | zero => simpa [avgErfDeriv,avgGaussDeriv_zero] using avgErf_deriv x
  | succ n => exact (avgGaussDeriv_deriv n x).const_mul 2


end StrictPolya
end
end

/-! ## Hermite-polynomial expressions and errors for the averaged densities -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 600000


private theorem gamma_four : Gamma 4 = 6 := by
  rw [show (4:ℝ)=3+1 by norm_num,Gamma_add_one (by norm_num),
    show (3:ℝ)=2+1 by norm_num,Gamma_add_one (by norm_num),
    show (2:ℝ)=1+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one]
  norm_num

private theorem gamma_half_nine : Gamma (9/2) = 105/16*√π := by
  rw [show (9:ℝ)/2=7/2+1 by norm_num,Gamma_add_one (by norm_num),
    show (7:ℝ)/2=5/2+1 by norm_num,Gamma_add_one (by norm_num),
    show (5:ℝ)/2=3/2+1 by norm_num,Gamma_add_one (by norm_num),
    show (3:ℝ)/2=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
  ring

theorem gaussDeriv_bound_seven (x : ℝ) : |gaussDeriv 7 x| ≤ 245 := by
  apply (gaussDeriv_bound 7 x).trans
  rw [show ((7:ℕ)+1:ℝ)/2=4 by norm_num,gamma_four,div_le_iff₀ pi_pos]
  linarith only [pi_gt_d20]

theorem gaussDeriv_bound_eight (x : ℝ) : |gaussDeriv 8 x| ≤ 948 := by
  apply (gaussDeriv_bound 8 x).trans
  rw [show ((8:ℕ)+1:ℝ)/2=9/2 by norm_num,gamma_half_nine,div_le_iff₀ pi_pos]
  linarith only [pi_gt_d20,sqrt_pi_bounds.2]

theorem gaussDeriv_bound_nine (x : ℝ) : |gaussDeriv 9 x| ≤ 3912 := by
  apply (gaussDeriv_bound 9 x).trans
  rw [show ((9:ℕ)+1:ℝ)/2=4+1 by norm_num,Gamma_add_one (by norm_num),
    gamma_four,div_le_iff₀ pi_pos]
  linarith only [pi_gt_d20]

theorem gaussDeriv_bound_ten (x : ℝ) : |gaussDeriv 10 x| ≤ 17062 := by
  apply (gaussDeriv_bound 10 x).trans
  rw [show ((10:ℕ)+1:ℝ)/2=9/2+1 by norm_num,Gamma_add_one (by norm_num),
    gamma_half_nine,div_le_iff₀ pi_pos]
  linarith only [pi_gt_d20,sqrt_pi_bounds.2]

theorem avgGaussDeriv_bound_three (x : ℝ) : |avgGaussDeriv 3 x| ≤ 8/π := by
  apply (avgGaussDeriv_bound 3 x).trans
  rw [show ((3:ℕ)+1:ℝ)/2=1+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one]
  norm_num

/-- Hermite factors for the variance-one-half Gaussian. -/
def gaussianPolynomial (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -2*a
  | n+2 => -2*a*gaussianPolynomial a (n+1) - 2*((n:ℝ)+1)*gaussianPolynomial a n

theorem gaussDeriv_polynomial (n : ℕ) (x : ℝ) :
    gaussDeriv n x = gaussianPolynomial x n * gaussDensity x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [gaussDeriv_zero,gaussianPolynomial]
  | one => exact gaussDeriv_one x
  | more n ih ih' =>
    rw [gaussDeriv_recurrence,ih,ih',gaussianPolynomial]
    ring

def gaussianTaylorCoeff (n : ℕ) (a : ℝ) :=
  gaussianPolynomial a n + 0.72^2*gaussianPolynomial a (n+2)/30 +
    0.72^4*gaussianPolynomial a (n+4)/2040 + 0.72^6*gaussianPolynomial a (n+6)/232560

def erfTaylorCoeff (a : ℝ) :=
  2*(0.72^2*gaussianPolynomial a 1/30 +
    0.72^4*gaussianPolynomial a 3/2040 + 0.72^6*gaussianPolynomial a 5/232560)

theorem avgErf_approx (a : ℝ) :
    |avgErf a - (gaussErf a + erfTaylorCoeff a * gaussDensity a)| ≤ 0.000001 := by
  have hb (x : ℝ) : |erfDeriv 8 x| ≤ 490 := by
    rw [show erfDeriv 8 x = 2*gaussDeriv 7 x by rfl, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [gaussDeriv_bound_seven x]
  have ht := shiftAverage_taylor erfDeriv_deriv 0.72 a hb
  have he : averagedTaylor erfDeriv 0.72 a = gaussErf a + erfTaylorCoeff a * gaussDensity a := by
    simp only [averagedTaylor,erfDeriv,erfTaylorCoeff,gaussDeriv_polynomial]
    ring
  rw [he] at ht
  exact ht.trans (by norm_num)

theorem avgGaussDeriv_approx (n : ℕ) (a : ℝ) {M : ℝ} (hb : ∀ x, |gaussDeriv (n+8) x| ≤ M) :
    |avgGaussDeriv n a - gaussianTaylorCoeff n a * gaussDensity a| ≤ M*0.72^8/39070080 := by
  let F := fun k => gaussDeriv (n+k)
  have hd (k : ℕ) (x : ℝ) : HasDerivAt (F k) (F (k+1) x) x := gaussDeriv_deriv _ x
  have ht := shiftAverage_taylor hd 0.72 a hb
  have he : averagedTaylor F 0.72 a = gaussianTaylorCoeff n a * gaussDensity a := by
    simp only [averagedTaylor,F,gaussianTaylorCoeff,gaussDeriv_polynomial,Nat.add_zero]
    ring
  rw [he] at ht
  exact ht


end StrictPolya
end
end

/-! ## Rational enclosures for the error function -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 800000


def expNegSquareSeries (n : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range n, (-x^2)^k / k.factorial

def erfSeries (n : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range n, (-1:ℝ)^k / k.factorial * (x^(2*k+1)/(2*k+1))

theorem expNegSquareSeries_integral (n : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..x, expNegSquareSeries n t) = erfSeries n x := by
  let f := fun (k : ℕ) (t : ℝ) => (-1:ℝ)^k / k.factorial * t^(2*k)
  have he (t : ℝ) : expNegSquareSeries n t = ∑ k ∈ Finset.range n, f k t := by
    unfold expNegSquareSeries f
    apply Finset.sum_congr rfl
    intro k hk
    rw [neg_eq_neg_one_mul (t^2),mul_pow,pow_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (show Continuous (f k) by unfold f;fun_prop).intervalIntegrable _ _),erfSeries]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (∫ t in (0:ℝ)..x, f k t) = _ from intervalIntegral.integral_const_mul
    ((-1:ℝ)^k / k.factorial) (fun t : ℝ => t^(2*k)), integral_pow]
  simp

theorem expNegSquareSeries_bound {n : ℕ} {x : ℝ} (hx : x^2/(n+1:ℕ) ≤ 1/2) :
    |exp (-x^2) - expNegSquareSeries n x| ≤ (x^2)^n / n.factorial * 2 := by
  have h := Complex.exp_bound' (x := ↑(-x^2:ℝ)) (n:=n)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg x)] at h
  rw [← Real.norm_eq_abs,← Complex.norm_real,expNegSquareSeries]
  push_cast
  simpa only [Complex.ofReal_neg,Complex.ofReal_pow] using h hx

theorem gaussErf_integral (x : ℝ) :
    gaussErf x = 2 * (∫ t in (0:ℝ)..x, exp (-t^2)) / √π := by
  rw [gaussErf]
  unfold gaussDensity
  rw [intervalIntegral.integral_div,mul_div_assoc]

theorem erfSeries_bound {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hn : x^2/(n+1:ℕ) ≤ 1/2) :
    |(∫ t in (0:ℝ)..x, exp (-t^2)) - erfSeries n x| ≤
      x * ((x^2)^n / n.factorial * 2) := by
  have hc : Continuous (expNegSquareSeries n) := by
    unfold expNegSquareSeries
    exact continuous_finsetSum _ (fun _ _ => by fun_prop)
  have hg : Continuous (fun t : ℝ => exp (-t^2)) := by fun_prop
  rw [← expNegSquareSeries_integral,← intervalIntegral.integral_sub
    (hg.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs hx).trans ?_
  calc
    _ ≤ ∫ _ in (0:ℝ)..x, (x^2)^n / n.factorial * 2 := by
      apply intervalIntegral.integral_mono_on hx
        ((hg.sub hc).abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      intro t ht
      have h2 := pow_le_pow_left₀ ht.1 ht.2 2
      have ht' : t^2/(n+1:ℕ) ≤ 1/2 :=
        (div_le_div_of_nonneg_right h2 (by positivity)).trans hn
      refine (expNegSquareSeries_bound ht').trans ?_
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sq_nonneg t) h2 _) (by positivity)) (by norm_num)
    _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem gaussErf_bounds {n : ℕ} {x l u : ℝ} (hx : 0 ≤ x) (hn : x^2/(n+1:ℕ) ≤ 1/2)
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (h1 : l * 1.7724538509056 ≤ 2 * (erfSeries n x - x*((x^2)^n / n.factorial * 2)))
    (h2 : 2 * (erfSeries n x + x*((x^2)^n / n.factorial * 2)) ≤ u * 1.7724538509055) :
    l ≤ gaussErf x ∧ gaussErf x ≤ u := by
  obtain ⟨h3,h4⟩ := abs_le.mp (erfSeries_bound hx hn)
  rw [gaussErf_integral,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith only [h1,h3,mul_le_mul_of_nonneg_left sqrt_pi_bounds.2 hl]
  · linarith only [h2,h4,mul_le_mul_of_nonneg_left sqrt_pi_bounds.1 hu]


end StrictPolya
end
end

/-! ## Certified values of the Gaussian and error function -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000


theorem gaussErf_0_109 :
    0.12250795 ≤ gaussErf 0.109 ∧ gaussErf 0.109 ≤ 0.12250798 := by
  apply gaussErf_bounds (n:=10) <;> norm_num [erfSeries,Finset.sum_range_succ,Nat.factorial]

theorem gaussErf_0_671 :
    0.65734748 ≤ gaussErf 0.671 ∧ gaussErf 0.671 ≤ 0.65734751 := by
  apply gaussErf_bounds (n:=12) <;> norm_num [erfSeries,Finset.sum_range_succ,Nat.factorial]

theorem gaussErf_0_688 :
    0.66943621 ≤ gaussErf 0.688 ∧ gaussErf 0.688 ≤ 0.66943624 := by
  apply gaussErf_bounds (n:=12) <;> norm_num [erfSeries,Finset.sum_range_succ,Nat.factorial]

theorem gaussErf_0_83 :
    0.75952374 ≤ gaussErf 0.83 ∧ gaussErf 0.83 ≤ 0.75952377 := by
  apply gaussErf_bounds (n:=14) <;> norm_num [erfSeries,Finset.sum_range_succ,Nat.factorial]

theorem gaussErf_0_92 :
    0.80676771 ≤ gaussErf 0.92 ∧ gaussErf 0.92 ≤ 0.80676774 := by
  apply gaussErf_bounds (n:=14) <;> norm_num [erfSeries,Finset.sum_range_succ,Nat.factorial]

theorem gaussErf_1_8 :
    0.98909049 ≤ gaussErf 1.8 ∧ gaussErf 1.8 ≤ 0.98909052 := by
  apply gaussErf_bounds (n:=24) <;> norm_num [erfSeries,Finset.sum_range_succ,Nat.factorial]

theorem gaussErf_1_84 :
    0.99073593 ≤ gaussErf 1.84 ∧ gaussErf 1.84 ≤ 0.99073596 := by
  apply gaussErf_bounds (n:=24) <;> norm_num [erfSeries,Finset.sum_range_succ,Nat.factorial]

theorem gaussErf_1_85 :
    0.99111102 ≤ gaussErf 1.85 ∧ gaussErf 1.85 ≤ 0.99111105 := by
  apply gaussErf_bounds (n:=24) <;> norm_num [erfSeries,Finset.sum_range_succ,Nat.factorial]

theorem gaussErf_2_31 :
    0.99891241 ≤ gaussErf 2.31 ∧ gaussErf 2.31 ≤ 0.99891244 := by
  apply gaussErf_bounds (n:=32) <;> norm_num [erfSeries,Finset.sum_range_succ,Nat.factorial]

private theorem density_numeric {x l u l' u' : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u)
    (he : l' ≤ exp (-x^2) ∧ exp (-x^2) ≤ u') (h1 : l * 1.7724538509056 ≤ l')
    (h2 : u' ≤ u * 1.7724538509055) :
    l ≤ gaussDensity x ∧ gaussDensity x ≤ u := by
  rw [gaussDensity,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨(mul_le_mul_of_nonneg_left sqrt_pi_bounds.2 hl).trans (h1.trans he.1),
    he.2.trans (h2.trans (mul_le_mul_of_nonneg_left sqrt_pi_bounds.1 hu))⟩

theorem gaussDensity_0_83 :
    0.283295446 ≤ gaussDensity 0.83 ∧ gaussDensity 0.83 ≤ 0.283295449 := by
  apply density_numeric (l':=0.5021281062) (u':=0.5021281065)
    (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)
  apply exp_bounds_scaled (n:=1) <;> norm_num [expSeries]

theorem gaussDensity_0_92 :
    0.24201273 ≤ gaussDensity 0.92 ∧ gaussDensity 0.92 ≤ 0.242012733 := by
  apply density_numeric (l':=0.4289563985) (u':=0.4289563988)
    (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)
  apply exp_bounds_scaled (n:=1) <;> norm_num [expSeries]

theorem gaussDensity_2_31 :
    0.002716352 ≤ gaussDensity 2.31 ∧ gaussDensity 2.31 ≤ 0.002716355 := by
  apply density_numeric (l':=0.004814611) (u':=0.0048146113)
    (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)
  apply exp_bounds_scaled (n:=6) <;> norm_num [expSeries]


end StrictPolya
end
end

/-! ## Certified derivative bounds at the three Gaussian anchors -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 850000


structure GaussianAnchor (a B D D₁ E : ℝ) : Prop where
  erf_bound : |avgErf a - B| ≤ 0.000004
  density_bound : |avgDensity a - D| ≤ 0.000004
  first_bound : |avgGaussDeriv 1 a - D₁| ≤ 0.00002
  second_bound : |avgGaussDeriv 2 a| ≤ E

theorem gaussian_anchor_0_83 :
    GaussianAnchor 0.83 0.743666 0.28652 (-0.44468) 0.155 := by
  have he := gaussErf_0_83
  have hg := gaussDensity_0_83
  constructor
  · obtain ⟨h1,h2⟩ := abs_le.mp (avgErf_approx 0.83)
    norm_num [erfTaylorCoeff,gaussianPolynomial] at h1 h2
    rw [abs_le]
    constructor <;> linarith only [he.1,he.2,hg.1,hg.2,h1,h2]
  · obtain ⟨h1,h2⟩ := abs_le.mp (avgGaussDeriv_approx 0 0.83 gaussDeriv_bound_eight)
    norm_num [gaussianTaylorCoeff,gaussianPolynomial] at h1 h2
    rw [abs_le,← avgGaussDeriv_zero]
    constructor <;> linarith only [hg.1,hg.2,h1,h2]
  · obtain ⟨h1,h2⟩ := abs_le.mp (avgGaussDeriv_approx 1 0.83 gaussDeriv_bound_nine)
    norm_num [gaussianTaylorCoeff,gaussianPolynomial] at h1 h2
    rw [abs_le]
    constructor <;> linarith only [hg.1,hg.2,h1,h2]
  · obtain ⟨h1,h2⟩ := abs_le.mp (avgGaussDeriv_approx 2 0.83 gaussDeriv_bound_ten)
    norm_num [gaussianTaylorCoeff,gaussianPolynomial] at h1 h2
    rw [abs_le]
    constructor <;> linarith only [hg.1,hg.2,h1,h2]

theorem gaussian_anchor_0_92 :
    GaussianAnchor 0.92 0.791683 0.247287 (-0.42544) 0.27 := by
  have he := gaussErf_0_92
  have hg := gaussDensity_0_92
  constructor
  · obtain ⟨h1,h2⟩ := abs_le.mp (avgErf_approx 0.92)
    norm_num [erfTaylorCoeff,gaussianPolynomial] at h1 h2
    rw [abs_le]
    constructor <;> linarith only [he.1,he.2,hg.1,hg.2,h1,h2]
  · obtain ⟨h1,h2⟩ := abs_le.mp (avgGaussDeriv_approx 0 0.92 gaussDeriv_bound_eight)
    norm_num [gaussianTaylorCoeff,gaussianPolynomial] at h1 h2
    rw [abs_le,← avgGaussDeriv_zero]
    constructor <;> linarith only [hg.1,hg.2,h1,h2]
  · obtain ⟨h1,h2⟩ := abs_le.mp (avgGaussDeriv_approx 1 0.92 gaussDeriv_bound_nine)
    norm_num [gaussianTaylorCoeff,gaussianPolynomial] at h1 h2
    rw [abs_le]
    constructor <;> linarith only [hg.1,hg.2,h1,h2]
  · obtain ⟨h1,h2⟩ := abs_le.mp (avgGaussDeriv_approx 2 0.92 gaussDeriv_bound_ten)
    norm_num [gaussianTaylorCoeff,gaussianPolynomial] at h1 h2
    rw [abs_le]
    constructor <;> linarith only [hg.1,hg.2,h1,h2]

theorem gaussian_anchor_2_31 :
    GaussianAnchor 2.31 0.998427 0.0037 (-0.01601) 0.063 := by
  have he := gaussErf_2_31
  have hg := gaussDensity_2_31
  constructor
  · obtain ⟨h1,h2⟩ := abs_le.mp (avgErf_approx 2.31)
    norm_num [erfTaylorCoeff,gaussianPolynomial] at h1 h2
    rw [abs_le]
    constructor <;> linarith only [he.1,he.2,hg.1,hg.2,h1,h2]
  · obtain ⟨h1,h2⟩ := abs_le.mp (avgGaussDeriv_approx 0 2.31 gaussDeriv_bound_eight)
    norm_num [gaussianTaylorCoeff,gaussianPolynomial] at h1 h2
    rw [abs_le,← avgGaussDeriv_zero]
    constructor <;> linarith only [hg.1,hg.2,h1,h2]
  · obtain ⟨h1,h2⟩ := abs_le.mp (avgGaussDeriv_approx 1 2.31 gaussDeriv_bound_nine)
    norm_num [gaussianTaylorCoeff,gaussianPolynomial] at h1 h2
    rw [abs_le]
    constructor <;> linarith only [hg.1,hg.2,h1,h2]
  · obtain ⟨h1,h2⟩ := abs_le.mp (avgGaussDeriv_approx 2 2.31 gaussDeriv_bound_ten)
    norm_num [gaussianTaylorCoeff,gaussianPolynomial] at h1 h2
    rw [abs_le]
    constructor <;> linarith only [hg.1,hg.2,h1,h2]


end StrictPolya
end
end

/-! ## Local quadratic and cubic remainder estimates -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 700000


variable {a B D D₁ E s b L : ℝ}

theorem avgGaussDeriv_second_lipschitz (a y : ℝ) :
    |avgGaussDeriv 2 y - avgGaussDeriv 2 a| ≤ 2.547 * |y-a| := by
  have hd (k : ℕ) (t : ℝ) :
      HasDerivAt (avgGaussDeriv (2+k)) (avgGaussDeriv (2+(k+1)) t) t :=
    avgGaussDeriv_deriv _ _
  have ht := sequence_taylor (F:=fun k => avgGaussDeriv (2+k)) hd 0 a y
    (M:=8/π) (fun t _ => avgGaussDeriv_bound_three t)
  norm_num at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_d20])) (abs_nonneg _))

theorem GaussianAnchor.second_local (h : GaussianAnchor a B D D₁ E)
    (hs : |s| ≤ b) (he : E + 2.547*b ≤ L)
    (y : ℝ) (hy : y ∈ uIcc a (a+s)) : |avgGaussDeriv 2 y| ≤ L := by
  have h1 := abs_sub_left_of_mem_uIcc hy
  rw [add_sub_cancel_left] at h1
  obtain ⟨h2,h3⟩ := abs_le.mp (avgGaussDeriv_second_lipschitz a y)
  obtain ⟨h4,h5⟩ := abs_le.mp h.second_bound
  rw [abs_le]
  constructor <;> linarith

theorem GaussianAnchor.local_bound (h : GaussianAnchor a B D D₁ E)
    (hs : |s| ≤ b) (hb : b ≤ 0.036) (he : E + 2.547*b ≤ L) :
    |avgDensity (a+s) - D - D₁*s| ≤ 0.000005 + L*s^2/2 ∧
    |avgErf (a+s) - B - 2*D*s - D₁*s^2| ≤ 0.000005 + L*|s|^3/3 := by
  have hl : |s| ≤ 0.036 := hs.trans hb
  have h1 : |(avgGaussDeriv 1 a-D₁)*s| ≤ 0.00002*0.036 := by
    rw [abs_mul]
    exact mul_le_mul h.first_bound hl (abs_nonneg _) (by norm_num)
  have h2 : |(avgDensity a-D)*s| ≤ 0.000004*0.036 := by
    rw [abs_mul]
    exact mul_le_mul h.density_bound hl (abs_nonneg _) (by norm_num)
  have h3 : |(avgGaussDeriv 1 a-D₁)*s^2| ≤ 0.00002*0.036^2 := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul h.first_bound (pow_le_pow_left₀ (abs_nonneg _) hl _) (by positivity)
      (by norm_num)
  constructor
  · have ht := sequence_taylor avgGaussDeriv_deriv 1 a (a+s) (h.second_local hs he)
    norm_num [Finset.sum_range_succ,Nat.factorial,avgGaussDeriv_zero] at ht
    rw [abs_le] at ht h1 ⊢
    obtain ⟨h4,h5⟩ := abs_le.mp h.density_bound
    constructor <;> linarith only [ht.1,ht.2,h1.1,h1.2,h4,h5]
  · have hm (y : ℝ) (hy : y ∈ uIcc a (a+s)) : |avgErfDeriv 3 y| ≤ 2*L := by
      rw [show avgErfDeriv 3 y = 2*avgGaussDeriv 2 y by rfl,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (h.second_local hs he _ hy) (by norm_num)
    have ht := sequence_taylor avgErfDeriv_deriv 2 a (a+s) hm
    norm_num [Finset.sum_range_succ,Nat.factorial,avgErfDeriv,avgGaussDeriv_zero] at ht
    rw [abs_le] at ht h2 h3 ⊢
    obtain ⟨h4,h5⟩ := abs_le.mp h.erf_bound
    constructor <;> linarith only [ht.1,ht.2,h2.1,h2.2,h3.1,h3.2,h4,h5]

theorem gaussian_local_0_83 {s : ℝ} (hs : |s| ≤ 0.036) :
    |avgDensity (0.83+s) - 0.28652 - (-0.44468)*s| ≤ 0.000005 + 0.25*s^2/2 ∧
    |avgErf (0.83+s) - 0.743666 - 2*0.28652*s - (-0.44468)*s^2| ≤
      0.000005 + 0.25*|s|^3/3 :=
  gaussian_anchor_0_83.local_bound hs (by norm_num) (by norm_num)

theorem gaussian_local_0_92 {s : ℝ} (hs : |s| ≤ 0.017) :
    |avgDensity (0.92+s) - 0.247287 - (-0.42544)*s| ≤ 0.000005 + 0.32*s^2/2 ∧
    |avgErf (0.92+s) - 0.791683 - 2*0.247287*s - (-0.42544)*s^2| ≤
      0.000005 + 0.32*|s|^3/3 :=
  gaussian_anchor_0_92.local_bound hs (by norm_num) (by norm_num)

theorem gaussian_local_2_31 {s : ℝ} (hs : |s| ≤ 0.017) :
    |avgDensity (2.31+s) - 0.0037 - (-0.01601)*s| ≤ 0.000005 + 0.11*s^2/2 ∧
    |avgErf (2.31+s) - 0.998427 - 2*0.0037*s - (-0.01601)*s^2| ≤
      0.000005 + 0.11*|s|^3/3 :=
  gaussian_anchor_2_31.local_bound hs (by norm_num) (by norm_num)


end StrictPolya
end
end

/-! ## Translated one-dimensional Gaussian probabilities -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 650000


theorem setIntegral_add_right {G E : Type*} [MeasurableSpace G] [AddGroup G]
    [MeasurableAdd G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure G} [μ.IsAddRightInvariant] (f : G → E) (a : G)
    {s : Set G} (hs : MeasurableSet s) :
    (∫ x in (fun x => x+a) ⁻¹' s, f (x+a) ∂μ) = ∫ x in s, f x ∂μ := by
  have hm : Measurable (fun x : G => x+a) := measurable_id.add_const _
  rw [← integral_indicator (hm hs), ← integral_indicator hs,
    ← integral_add_right_eq_self (s.indicator f) a]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    indicator_comp_right (g:=f) (fun x => x+a))

theorem gaussDensity_left (x : ℝ) :
    (∫ t in Iic x, gaussDensity t) = (1+gaussErf x)/2 := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b:=0) gaussDensity_integrable.integrableOn
    gaussDensity_integrable.integrableOn
  rw [gaussDensity_integral,gaussDensity_half] at h1
  have h2 := intervalIntegral.integral_Iic_sub_Iic (a:=0) (b:=x)
    gaussDensity_integrable.integrableOn gaussDensity_integrable.integrableOn
  rw [gaussErf]
  linarith only [h1,h2]

theorem gaussDensity_right (x : ℝ) :
    (∫ t in Ioi x, gaussDensity t) = (1-gaussErf x)/2 := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b:=x) gaussDensity_integrable.integrableOn
    gaussDensity_integrable.integrableOn
  rw [gaussDensity_integral,gaussDensity_left] at h1
  linarith only [h1]

theorem gaussErf_range (x : ℝ) : gaussErf x ∈ Icc (-1:ℝ) 1 := by
  have h1 : 0 ≤ ∫ t in Iic x, gaussDensity t := integral_nonneg fun _ => (gaussDensity_pos _).le
  have h2 : 0 ≤ ∫ t in Ioi x, gaussDensity t := integral_nonneg fun _ => (gaussDensity_pos _).le
  rw [gaussDensity_left] at h1
  rw [gaussDensity_right] at h2
  constructor <;> linarith

theorem gaussDensity_add_right (x a : ℝ) :
    (∫ t in Ioi x, gaussDensity (t+a)) = (1-gaussErf (x+a))/2 := by
  have h := setIntegral_add_right (μ:=volume) gaussDensity a (measurableSet_Ioi (a:=x+a))
  rwa [preimage_add_const_Ioi,add_sub_cancel_right,gaussDensity_right] at h

theorem gaussDensity_add_left (x a : ℝ) :
    (∫ t in Iic x, gaussDensity (t+a)) = (1+gaussErf (x+a))/2 := by
  have h := setIntegral_add_right (μ:=volume) gaussDensity a (measurableSet_Iic (a:=x+a))
  rwa [preimage_add_const_Iic,add_sub_cancel_right,gaussDensity_left] at h

theorem gaussDensity_add_interval {x y : ℝ} (hxy : x ≤ y) (a : ℝ) :
    (∫ t in Icc x y, gaussDensity (t+a)) = (gaussErf (y+a) - gaussErf (x+a))/2 := by
  have hi := gaussDensity_integrable.comp_add_right a
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hxy,
    ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
    gaussDensity_add_left,gaussDensity_add_left]
  ring

theorem gaussDensity_centered {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (∫ t in Icc (-x) x, gaussDensity (t+a)) = (gaussErf (x+a)+gaussErf (x-a))/2 := by
  rw [gaussDensity_add_interval (neg_le_self hx),show -x+a=-(x-a) by ring,gaussErf_neg,
    sub_neg_eq_add]

theorem gaussDensity_interval {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Icc (-x) x, gaussDensity t) = gaussErf x := by
  have h := gaussDensity_centered hx 0
  simp only [add_zero,sub_zero] at h
  linarith

theorem gaussDensity_anti_sq {x y : ℝ} (hxy : x^2 ≤ y^2) :
    gaussDensity y ≤ gaussDensity x :=
  div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hxy)) (by positivity)

theorem gaussDensity_antitone : AntitoneOn gaussDensity (Ici 0) :=
  fun _ hx _ _ hxy => gaussDensity_anti_sq (pow_le_pow_left₀ hx hxy _)

theorem gaussDensity_centered_le {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (∫ t in Icc (-x) x, gaussDensity (t+a)) ≤ gaussErf x := by
  have h (y : ℝ) (hy : 0 ≤ y) : gaussErf (x+y)+gaussErf (x-y) ≤ 2*gaussErf x := by
    have hm : AntitoneOn (fun t => gaussErf (x+t)+gaussErf (x-t)) (Icc 0 y) := by
      have := gaussErf_continuous
      apply dec_Icc_of_deriv (g:=fun t => 2*gaussDensity (x+t)-2*gaussDensity (x-t)) (by fun_prop)
      · intro t ht
        have hp := (gaussErf_deriv (x+t)).comp t ((hasDerivAt_id' t).const_add x)
        have hn := (gaussErf_deriv (x-t)).comp t ((hasDerivAt_id' t).const_sub x)
        exact (hp.add hn).congr_deriv (by ring)
      · intro t ht
        have h1 : (x-t)^2 ≤ (x+t)^2 := by nlinarith [mul_nonneg hx ht.1.le]
        linarith only [gaussDensity_anti_sq h1]
    have h1 := hm (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
    simp only [add_zero,sub_zero] at h1
    linarith
  rw [gaussDensity_centered hx]
  rcases le_total 0 a with ha|ha
  · linarith [h a ha]
  · have h' := h (-a) (neg_nonneg.mpr ha)
    rw [sub_neg_eq_add,← sub_eq_add_neg] at h'
    linarith


end StrictPolya
end
end

/-! ## Central intervals and one-sided tails after the residual shift -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 650000


theorem shiftAverage_neg_width (t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    shiftAverage (-t) f x = shiftAverage t f x := by
  unfold shiftAverage
  rw [← integral_symm_neg (fun z => shiftDensity z * f (x+t*z))]
  simp only [shiftDensity_neg,mul_neg,neg_mul]

theorem shiftAverage_mono {f : ℝ → ℝ} (hf : Continuous f) (hm : Monotone f) (t : ℝ) :
    Monotone (shiftAverage t f) := by
  intro x y hxy
  apply setIntegral_mono_on (shiftAverage_integrable hf t x) (shiftAverage_integrable hf t y)
    measurableSet_Icc
  exact fun z _ => mul_le_mul_of_nonneg_left (hm (add_le_add_left hxy _)) (shiftDensity_nonneg _)

theorem avgErf_mono : Monotone avgErf :=
  shiftAverage_mono gaussErf_continuous gaussErf_strictMono.monotone _

theorem avgDensity_antitone : AntitoneOn avgDensity (Ici 0.72) := by
  intro x hx y hy hxy
  apply setIntegral_mono_on (shiftAverage_integrable gaussDensity_continuous 0.72 y)
    (shiftAverage_integrable gaussDensity_continuous 0.72 x) measurableSet_Icc
  intro z hz
  have h1 : 0.72 ≤ x := hx
  have h2 : 0 ≤ x+0.72*z := by linarith [hz.1]
  exact mul_le_mul_of_nonneg_left
    (gaussDensity_antitone h2 (show 0 ≤ y+0.72*z by linarith) (by linarith))
      (shiftDensity_nonneg _)

theorem avgErf_zero : avgErf 0 = 0 := by
  have h := integral_symm_neg (fun z => shiftDensity z * gaussErf (0+0.72*z))
  simp only [shiftDensity_neg,mul_neg,zero_add,gaussErf_neg,integral_neg] at h
  unfold avgErf shiftAverage
  simp only [zero_add]
  linarith only [h]

/-- Probability of a Borel event for a Gaussian translated by a compact main
displacement and a fixed residual. -/
def averagedProbability (t e : ℝ) (s : Set ℝ) :=
  ∫ z in Icc (-1:ℝ) 1, shiftDensity z * (∫ y in s, gaussDensity (y+(t*z+e)))

variable {t e x : ℝ}

theorem averagedProbability_centered (hx : 0 ≤ x) (t e : ℝ) :
    averagedProbability t e (Icc (-x) x) =
      (shiftAverage t gaussErf (x+e) + shiftAverage t gaussErf (x-e))/2 := by
  unfold averagedProbability
  simp_rw [gaussDensity_centered hx]
  have he (z : ℝ) : shiftDensity z *
      ((gaussErf (x+(t*z+e)) + gaussErf (x-(t*z+e)))/2) =
      (shiftDensity z * gaussErf (x+e+t*z) + shiftDensity z * gaussErf (x-e+(-t)*z))/2 := by
    rw [show x+(t*z+e)=x+e+t*z by ring,show x-(t*z+e)=x-e+(-t)*z by ring]
    ring
  simp_rw [he]
  rw [integral_div,integral_add
    (shiftAverage_integrable gaussErf_continuous t (x+e))
    (shiftAverage_integrable gaussErf_continuous (-t) (x-e)),
    ← shiftAverage_neg_width t gaussErf (x-e)]
  rfl

theorem averagedProbability_right (x t e : ℝ) :
    averagedProbability t e (Ioi x) = (1 - shiftAverage t gaussErf (x+e))/2 := by
  unfold averagedProbability
  simp_rw [gaussDensity_add_right]
  have he (z : ℝ) : shiftDensity z * ((1-gaussErf (x+(t*z+e)))/2) =
      (shiftDensity z - shiftDensity z * gaussErf (x+e+t*z))/2 := by
    rw [show x+(t*z+e)=x+e+t*z by ring];ring
  simp_rw [he]
  rw [integral_div,integral_sub shiftDensity_integrable.integrableOn
    (shiftAverage_integrable gaussErf_continuous t (x+e)),shiftDensity_integral_Icc]
  rfl

theorem averagedProbability_left (x t e : ℝ) :
    averagedProbability t e (Iic (-x)) = (1 - shiftAverage t gaussErf (x-e))/2 := by
  unfold averagedProbability
  simp_rw [gaussDensity_add_left]
  have he (z : ℝ) : shiftDensity z * ((1+gaussErf (-x+(t*z+e)))/2) =
      (shiftDensity z - shiftDensity z * gaussErf (x-e+(-t)*z))/2 := by
    rw [show -x+(t*z+e)=-(x-e+(-t)*z) by ring,gaussErf_neg];ring
  simp_rw [he]
  rw [integral_div,integral_sub shiftDensity_integrable.integrableOn
    (shiftAverage_integrable gaussErf_continuous (-t) (x-e)),shiftDensity_integral_Icc,
    ← shiftAverage_neg_width t gaussErf (x-e)]
  rfl

theorem residual_probability_bounds (hx : 0 ≤ x) (he : |e| ≤ 0.00025) :
    avgErf (x-0.00025) ≤ averagedProbability 0.72 e (Icc (-x) x) ∧
    averagedProbability 0.72 e (Icc (-x) x) ≤ avgErf (x+0.00025) ∧
    averagedProbability 0.72 e (Ioi x) ≤ avgTail x ∧
    averagedProbability 0.72 e (Iic (-x)) ≤ avgTail x := by
  rw [averagedProbability_centered hx,averagedProbability_right,averagedProbability_left,avgTail]
  change _ ≤ (avgErf (x+e) + avgErf (x-e))/2 ∧
    (avgErf (x+e) + avgErf (x-e))/2 ≤ _ ∧
    (1-avgErf (x+e))/2 ≤ _ ∧ (1-avgErf (x-e))/2 ≤ _
  obtain ⟨h1,h2⟩ := abs_le.mp he
  have p1 := avgErf_mono (show x-0.00025 ≤ x+e by linarith)
  have p2 := avgErf_mono (show x-0.00025 ≤ x-e by linarith)
  have p3 := avgErf_mono (show x+e ≤ x+0.00025 by linarith)
  have p4 := avgErf_mono (show x-e ≤ x+0.00025 by linarith)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [p1,p2,p3,p4]


end StrictPolya
end
end

/-! ## Gaussian misses with deterministic and random displacements -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
set_option maxHeartbeats 650000

/-- Coordinates outside the unsigned target band. -/
def missRegion (L U : ℝ) := {x : ℝ | |x| ∉ Icc L U}

/-- A miss enlarged by a fixed amount at both ends. -/
def enlargedMiss (j : ℕ) (δ : ℝ) := missRegion (missEdge j + δ) (2.309998-δ)

theorem measurableSet_missRegion (L U : ℝ) : MeasurableSet (missRegion L U) :=
  (measurable_abs measurableSet_Icc).compl

theorem measurableSet_enlargedMiss (j : ℕ) (δ : ℝ) : MeasurableSet (enlargedMiss j δ) :=
  measurableSet_missRegion _ _

theorem enlargedMiss_zero (j : ℕ) : enlargedMiss j 0 = {x : ℝ | axisMiss j x} := by
  simp [enlargedMiss,missRegion,axisMiss]

theorem enlargedMiss_mono (j : ℕ) : Monotone (enlargedMiss j) := by
  intro e d hed x hx h
  exact hx (Icc_subset_Icc (add_le_add_right hed _) (sub_le_sub_left hed _) h)

theorem integral_missRegion_le {f : ℝ → ℝ} (hf : Integrable f) (hp : ∀ x, 0 ≤ f x)
    (L U : ℝ) :
    (∫ x in missRegion L U, f x) ≤ (∫ x in Icc (-L) L, f x) +
      (∫ x in Ioi U, f x) + (∫ x in Iic (-U), f x) := by
  let S := Icc (-L) L ∪ Ioi U
  have hsub : missRegion L U ⊆ S ∪ Iic (-U) := by
    intro x hx
    by_contra hh
    apply hx
    refine ⟨le_of_not_gt (fun h => hh (.inl (.inl (abs_le.mp h.le)))), ?_⟩
    rw [abs_le]
    exact ⟨le_of_not_gt (fun h => hh (.inr h.le)),le_of_not_gt (fun h => hh (.inl (.inr h)))⟩
  refine le_trans (setIntegral_mono_set (s:=missRegion L U) (t:=S ∪ Iic (-U)) hf.integrableOn
    (Filter.Eventually.of_forall hp) (Filter.Eventually.of_forall hsub)) ?_
  refine (setIntegral_union_le_of_nonneg hf hp
    (measurableSet_Icc.union measurableSet_Ioi) measurableSet_Iic).trans ?_
  exact add_le_add (setIntegral_union_le_of_nonneg hf hp measurableSet_Icc measurableSet_Ioi) le_rfl

variable {t e L U : ℝ}

theorem translated_miss_le (hl : 0 ≤ L) (U e : ℝ) :
    (∫ y in missRegion L U, gaussDensity (y+e)) ≤ gaussErf L + 1 - gaussErf (U-|e|) := by
  have hm := integral_missRegion_le (gaussDensity_integrable.comp_add_right e)
    (fun _ => (gaussDensity_pos _).le) L U
  rw [gaussDensity_add_left,gaussDensity_add_right,show -U+e=-(U-e) by ring,gaussErf_neg] at hm
  have h1 := gaussErf_strictMono.monotone (show U-|e| ≤ U+e by linarith [neg_le_abs e])
  have h2 := gaussErf_strictMono.monotone (show U-|e| ≤ U-e by linarith [le_abs_self e])
  linarith only [hm,h1,h2,gaussDensity_centered_le hl e]

theorem translated_probability_le_one (a : ℝ) (s : Set ℝ) :
    (∫ y in s, gaussDensity (y+a)) ≤ 1 := by
  have h := setIntegral_le_integral (s:=s) (gaussDensity_integrable.comp_add_right a)
    (Filter.Eventually.of_forall fun _ => (gaussDensity_pos _).le)
  rwa [integral_add_right_eq_self (μ:=volume),gaussDensity_integral] at h

theorem averagedProbability_integrable (t e : ℝ) (s : Set ℝ) :
    IntegrableOn (fun z => shiftDensity z * (∫ y in s, gaussDensity (y+(t*z+e))))
      (Icc (-1:ℝ) 1) := by
  have hm : StronglyMeasurable (fun z => ∫ y in s, gaussDensity (y+(t*z+e))) := by
    apply StronglyMeasurable.integral_prod_right
    have hc := gaussDensity_continuous
    apply Continuous.stronglyMeasurable
    unfold Function.uncurry
    fun_prop
  apply shiftDensity_integrable.integrableOn.mono'
    (shiftDensity_continuous.stronglyMeasurable.mul hm).aestronglyMeasurable
  filter_upwards with z
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (shiftDensity_nonneg _),
    abs_of_nonneg (integral_nonneg fun _ => (gaussDensity_pos _).le)]
  exact mul_le_of_le_one_right (shiftDensity_nonneg z) (translated_probability_le_one _ _)

theorem averagedProbability_mono (t e : ℝ) : Monotone (averagedProbability t e) := by
  intro A B hAB
  apply setIntegral_mono_on (averagedProbability_integrable _ _ _)
    (averagedProbability_integrable _ _ _) measurableSet_Icc
  intro z hz
  apply mul_le_mul_of_nonneg_left _ (shiftDensity_nonneg _)
  exact setIntegral_mono_set (gaussDensity_integrable.comp_add_right _).integrableOn
    (Filter.Eventually.of_forall fun _ => (gaussDensity_pos _).le)
    (Filter.Eventually.of_forall hAB)

theorem averaged_miss_le (hl : 0 ≤ L) (hu : 0 ≤ U) (he : |e| ≤ 0.00025) :
    averagedProbability 0.72 e (missRegion L U) ≤ avgErf (L+0.00025) + 2*avgTail U := by
  have h1 := (residual_probability_bounds hl he).2.1
  obtain ⟨h2,h3⟩ := (residual_probability_bounds hu he).2.2
  refine le_trans (b := averagedProbability 0.72 e (Icc (-L) L) +
    averagedProbability 0.72 e (Ioi U) + averagedProbability 0.72 e (Iic (-U))) ?_
    (by linarith only [h1,h2,h3])
  have ha := averagedProbability_integrable 0.72 e (Icc (-L) L)
  have hb := averagedProbability_integrable 0.72 e (Ioi U)
  have hc := averagedProbability_integrable 0.72 e (Iic (-U))
  unfold averagedProbability
  rw [← integral_add ha hb, ← integral_add]
  · apply setIntegral_mono_on (averagedProbability_integrable _ _ _) _ measurableSet_Icc
    · intro z hz
      simp only [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (integral_missRegion_le (gaussDensity_integrable.comp_add_right _)
          (fun _ => (gaussDensity_pos _).le) L U) (shiftDensity_nonneg _)
    · exact (ha.add hb).add hc
  · exact ha.add hb
  · exact hc


end StrictPolya
end
end

/-! ## Miss Bounds -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 550000

variable {t e δ : ℝ} {j d : ℕ}

theorem first_miss_polynomial (hd : 0 ≤ δ) (hd' : δ ≤ 0.0165) :
    let s := 0.000252 + δ
    avgErf (0.920002+δ+0.00025) + 2*avgTail (2.309998-δ) ≤
      0.791683 + 2*0.247287*s - 0.42544*s^2 + 0.000005 + 0.32*s^3/3 +
        1 - 0.998427 + 2*0.0037*s + 0.01601*s^2 + 0.000005 + 0.11*s^3/3 := by
  intro s
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hs' : |s| ≤ 0.017 := by rw [abs_of_nonneg hs]; dsimp [s]; linarith
  have h1 := (abs_le.mp (gaussian_local_0_92 hs').2).2
  have h2 := (abs_le.mp (gaussian_local_2_31 (s:=-s) (by rw [abs_neg];exact hs')).2).1
  rw [abs_of_nonneg hs] at h1
  rw [abs_neg,abs_of_nonneg hs] at h2
  rw [avgTail,show 0.920002+δ+0.00025=0.92+s by dsimp [s];ring,
    show 2.309998-δ-0.00025=2.31+(-s) by dsimp [s];ring]
  linarith only [h1,h2]

theorem first_miss_initial :
    avgErf (0.920002+0+0.00025) + 2*avgTail (2.309998-0) < 0.7935 := by
  have h := first_miss_polynomial (δ:=0) (by norm_num) (by norm_num)
  exact lt_of_le_of_lt h (by norm_num)

theorem first_miss_half :
    avgErf (0.920002+0.0085+0.00025) + 2*avgTail (2.309998-0.0085) < 0.8 := by
  have h := first_miss_polynomial (δ:=0.0085) (by norm_num) (by norm_num)
  exact lt_of_le_of_lt h (by norm_num)

theorem first_miss_full :
    avgErf (0.920002+0.0165+0.00025) + 2*avgTail (2.309998-0.0165) < 0.805 := by
  have h := first_miss_polynomial (δ:=0.0165) (by norm_num) (by norm_num)
  exact lt_of_le_of_lt h (by norm_num)

theorem first_density_pair :
    avgDensity (0.830001-0.0085-0.00025) + avgDensity (2.309999-0.0085-0.00025) < 0.295 := by
  have h1 := (abs_le.mp (gaussian_local_0_83 (s:=-0.008749) (by norm_num)).1).2
  have h2 := (abs_le.mp (gaussian_local_2_31 (s:=-0.008751) (by norm_num)).1).2
  rw [show (0.830001:ℝ)-0.0085-0.00025 = 0.83+(-0.008749) by norm_num,
    show (2.309999:ℝ)-0.0085-0.00025 = 2.31+(-0.008751) by norm_num]
  linarith only [h1,h2]

theorem translated_miss_second (hj : 50 ≤ j) (hd : 0 ≤ δ) (hd' : δ ≤ 0.017)
    (he : |e| ≤ 0.451) :
    (∫ x in enlargedMiss j δ, gaussDensity (x+e)) ≤ 0.70 := by
  have hl : missEdge j = 0.670002 := by
    norm_num [missEdge,lowerEdge,not_lt.mpr hj]
  refine (translated_miss_le (show 0 ≤ missEdge j+δ by linarith) (2.309998-δ) e).trans ?_
  have h1 := gaussErf_strictMono.monotone (show missEdge j + δ ≤ 0.688 by linarith)
  have h2 := gaussErf_strictMono.monotone (show 1.84 ≤ 2.309998-δ-|e| by linarith)
  linarith only [h1,h2,gaussErf_0_688.2,gaussErf_1_84.1]

theorem averaged_miss_second (hj : 50 ≤ j) (hd : 0 ≤ δ) (hd' : δ ≤ 0.017)
    (ht : |t| ≤ 0.4504) (he : |e| ≤ 0.00025) :
    averagedProbability t e (enlargedMiss j δ) ≤ 0.70 := by
  calc
    _ ≤ ∫ z in Icc (-1 : ℝ) 1, shiftDensity z * 0.70 := by
      apply setIntegral_mono_on (averagedProbability_integrable _ _ _)
        ((shiftDensity_integrable.integrableOn).mul_const _) measurableSet_Icc
      intro z hz
      have h1 : |t*z+e| ≤ 0.451 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        linarith [mul_le_of_le_one_right (abs_nonneg t) (abs_le.mpr hz)]
      exact mul_le_mul_of_nonneg_left (translated_miss_second hj hd hd' h1)
        (shiftDensity_nonneg z)
    _ = _ := by rw [integral_mul_const,shiftDensity_integral_Icc,one_mul]

theorem averaged_miss_initial (hd : 100000000 ≤ d) (j : ℕ) (he : |e| ≤ 0.00025) :
    averagedProbability (shiftWidth d j) e (enlargedMiss j 0) ≤ missProb j := by
  by_cases hj : j < 50
  · rw [shiftWidth,ite_eq_left hj,missProb,ite_eq_left hj,enlargedMiss,
      show missEdge j = 0.920002 by norm_num [missEdge,lowerEdge,hj]]
    exact (averaged_miss_le (by norm_num) (by norm_num) he).trans first_miss_initial.le
  · rw [missProb,ite_eq_right hj]
    apply averaged_miss_second (not_lt.mp hj) le_rfl (by norm_num) _ he
    rw [abs_of_pos (shiftWidth_pos _ _)]
    exact (shiftWidth_le_cap d j).trans (shiftCap_later hd (not_lt.mp hj))

theorem averaged_miss_enlarged (hd : 100000000 ≤ d) (j : ℕ) (he : |e| ≤ 0.00025)
    (hδ : δ ≤ 0.0165) :
    averagedProbability (shiftWidth d j) e (enlargedMiss j δ) < 0.805 := by
  refine lt_of_le_of_lt (averagedProbability_mono _ _ (enlargedMiss_mono j hδ)) ?_
  by_cases hj : j < 50
  · rw [shiftWidth,ite_eq_left hj,enlargedMiss,
      show missEdge j = 0.920002 by norm_num [missEdge,lowerEdge,hj]]
    exact lt_of_le_of_lt (averaged_miss_le (by norm_num) (by norm_num) he) first_miss_full
  · have ht : |shiftWidth d j| ≤ 0.4504 := by
      rw [abs_of_pos (shiftWidth_pos _ _)]
      exact (shiftWidth_le_cap d j).trans (shiftCap_later hd (not_lt.mp hj))
    exact lt_of_le_of_lt (averaged_miss_second (not_lt.mp hj) (by norm_num)
      (by norm_num) ht he) (by norm_num)


end StrictPolya
end
end
