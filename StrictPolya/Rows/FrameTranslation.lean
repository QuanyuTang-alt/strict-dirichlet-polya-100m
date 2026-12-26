/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import StrictPolya.Frames.Cosine
public import StrictPolya.Frames.Invariant
public import StrictPolya.Heat
public import StrictPolya.Rows.FourierSeparated
import Mathlib.Tactic

/-! # Mean translation loss and heat loss over orthogonal frames -/

/-! ## The periodic triangle wave and its first-order pieces -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open AddCircle Complex Set

namespace Triangle

local instance period_pos : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

def piece (x : ℝ) : ℝ := 1 - |x-1|

theorem piece_left {x : ℝ} (hx : x ≤ 1) : piece x = x := by
  rw [piece,abs_of_nonpos (sub_nonpos.mpr hx)]
  ring

theorem piece_right {x : ℝ} (hx : 1 ≤ x) : piece x = 2-x := by
  rw [piece,abs_of_nonneg (sub_nonneg.mpr hx)]
  ring

theorem piece_ends : piece (-1) = piece (-1+4) := by norm_num [piece]

def wave : C(AddCircle (4:ℝ),ℝ) where
  toFun := liftIco (4:ℝ) (-1) piece
  continuous_toFun := liftIco_continuous piece_ends
    (by apply Continuous.continuousOn; unfold piece; fun_prop)

theorem wave_interval {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 3) :
    wave (x : AddCircle (4:ℝ)) = piece x := by
  change liftIco (4:ℝ) (-1) piece _ = _
  rcases hx.2.eq_or_lt with he|h
  · subst x
    rw [show (3:ℝ) = -1+4 by norm_num,AddCircle.coe_add,AddCircle.coe_period,add_zero,
      liftIco_coe_apply (show (-1:ℝ) ∈ Ico (-1:ℝ) (-1+4) from ⟨le_rfl,by norm_num⟩)]
    exact piece_ends
  · exact liftIco_coe_apply ⟨hx.1,by linarith only [h]⟩

theorem wave_center {x : ℝ} (hx : |x| ≤ 1) : wave (x : AddCircle (4:ℝ)) = x := by
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  rw [wave_interval ⟨ha,hb.trans (by norm_num)⟩,piece_left hb]

theorem wave_bounded (x : AddCircle (4:ℝ)) : |wave x| ≤ 1 := by
  obtain ⟨y,hy,he⟩ := by simpa only [mem_image] using
    (AddCircle.coe_image_Ico_eq (4:ℝ) (-1)) ▸ mem_univ x
  subst x
  rw [wave_interval (show y ∈ Icc (-1:ℝ) 3 from ⟨hy.1,by linarith only [hy.2]⟩)]
  rcases le_total y 1 with h|h
  · rw [piece_left h]
    exact abs_le.mpr ⟨hy.1,h⟩
  · rw [piece_right h]
    exact abs_le.mpr ⟨by linarith only [hy.2],by linarith only [h]⟩

def complexWave : C(AddCircle (4:ℝ),ℂ) where
  toFun x := I * wave x
  continuous_toFun := by fun_prop

def frequency (n : ℤ) : ℝ := ((2:ℝ)*n+1)*Real.pi/2

def coefficient (n : ℤ) : ℝ := 4 * (-1:ℝ)^n / (Real.pi^2 * (2*(n:ℝ)+1)^2)

def rate (k : ℤ) : ℂ := -2 * Real.pi * I * k / 4

def character (k : ℤ) (x : ℝ) : ℂ := AddCircle.fourier (-k) (x : AddCircle (4:ℝ))

theorem hasDerivAt_character (k : ℤ) (x : ℝ) :
    HasDerivAt (character k) (rate k * character k x) x := by
  unfold character rate
  simpa only [Complex.ofReal_ofNat] using AddCircle.hasDerivAt_fourier_neg 4 k x

theorem continuous_character (k : ℤ) : Continuous (character k) :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_character k x).continuousAt)

theorem character_period (k : ℤ) : character k 3 = character k (-1) := by
  rw [character,character,show (3:ℝ) = -1+4 by norm_num,AddCircle.coe_add,
    AddCircle.coe_period,add_zero]

end Triangle

/-- Period four times the radius, equal to the displacement on the central interval. -/
def tri (r x : ℝ) : ℝ := r * Triangle.wave ((x/r : ℝ) : AddCircle (4:ℝ))

theorem tri_center {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ r) : tri r x = x := by
  rw [tri,Triangle.wave_center,mul_div_cancel₀ _ hr.ne']
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
  exact hx

theorem tri_bounded {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : |tri r x| ≤ r := by
  rw [tri,abs_mul,abs_of_nonneg hr]
  exact mul_le_of_le_one_right hr (Triangle.wave_bounded _)

end StrictPolya.Rows
end
end

/-! ## Fourier integration on the two affine pieces -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Complex Set
namespace Triangle

local instance periodPositive : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩

def integralPiece (k : ℤ) (p q a b : ℝ) : ℂ :=
  ∫ x in a..b, character k x * (I * (p * (x:ℂ) + q))

theorem integralPiece_eval (k : ℤ) (p q a b : ℝ) :
    (rate k)^2 * integralPiece k p q a b =
      character k b * I * (rate k * (p * (b:ℂ) + q) - p) -
      character k a * I * (rate k * (p * (a:ℂ) + q) - p) := by
  let F := fun x : ℝ => character k x * I * (rate k * (p * (x:ℂ) + q) - p)
  have hd (x : ℝ) : HasDerivAt F (rate k ^ 2 * (character k x * (I * (p*(x:ℂ)+q)))) x := by
    have hx : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by simpa using (hasDerivAt_id' x).ofReal_comp
    have ha := (((hx.const_mul (p:ℂ)).add_const (q:ℂ)).const_mul (rate k)).sub_const (p:ℂ)
    convert! ((hasDerivAt_character k x).mul_const I).mul ha using 1
    ring
  rw [integralPiece,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (by have := continuous_character k; apply Continuous.intervalIntegrable; fun_prop)]

theorem fourierCoeff_split (k : ℤ) :
    AddCircle.fourierCoeff complexWave k =
      (1/4:ℂ) * (integralPiece k 1 0 (-1) 1 + integralPiece k (-1) 2 1 3) := by
  let f := fun x : ℝ => character k x * complexWave (x : AddCircle (4:ℝ))
  have hf : Continuous f := by have := continuous_character k; unfold f; fun_prop
  have h₁ : (∫ x in (-1:ℝ)..1, f x) = integralPiece k 1 0 (-1) 1 := by
    refine intervalIntegral.integral_congr ?_
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    change character k x * (I * wave (x : AddCircle (4:ℝ))) = _
    rw [wave_center (abs_le.mpr hx)]
    norm_num
  have h₂ : (∫ x in (1:ℝ)..3, f x) = integralPiece k (-1) 2 1 3 := by
    refine intervalIntegral.integral_congr ?_
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    change character k x * (I * wave (x : AddCircle (4:ℝ))) = _
    rw [wave_interval ⟨by linarith only [hx.1],hx.2⟩,piece_right hx.1]
    push_cast
    ring
  rw [← h₁,← h₂,intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-1),Complex.real_smul,
    show (-1:ℝ) + 4 = 3 by norm_num]
  push_cast
  rfl

theorem fourierCoeff_rate (k : ℤ) :
    rate k ^ 2 * AddCircle.fourierCoeff complexWave k =
      I/2 * (character k (-1) - character k 1) := by
  rw [fourierCoeff_split,mul_left_comm,mul_add,integralPiece_eval,integralPiece_eval,
    character_period]
  push_cast
  ring

theorem integralPiece_zero (p q a b : ℝ) :
    integralPiece 0 p q a b = I * ((p:ℂ) * ((b:ℂ)^2 - (a:ℂ)^2) / 2 + q * ((b:ℂ) - a)) := by
  let F := fun x : ℝ => I * ((p:ℂ) * (x:ℂ)^2 / 2 + q * (x:ℂ))
  have hd (x : ℝ) : HasDerivAt F (character 0 x * (I * (p * (x:ℂ)+q))) x := by
    have hx : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by simpa using (hasDerivAt_id' x).ofReal_comp
    convert! ((((hx.pow 2).const_mul (p:ℂ)).div_const 2).add (hx.const_mul (q:ℂ))).const_mul I
      using 1
    simp [character]
    ring
  rw [integralPiece,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by have := continuous_character 0; apply Continuous.intervalIntegrable; fun_prop)]
  unfold F
  ring

theorem fourierCoeff_zero : AddCircle.fourierCoeff complexWave 0 = 0 := by
  rw [fourierCoeff_split,integralPiece_zero,integralPiece_zero]
  push_cast
  ring

end Triangle

end StrictPolya.Rows
end
end

/-! ## Exact odd harmonics of the triangle wave -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Complex Set
namespace Triangle

attribute [local instance] period_pos

def oddIndex (n : ℤ) : ℤ := 2*n+1

theorem odd_injective : Function.Injective oddIndex := by
  intro a b h
  unfold oddIndex at h
  omega

theorem odd_ne_zero (n : ℤ) : oddIndex n ≠ 0 := by unfold oddIndex; omega

theorem odd_cast_real (n : ℤ) : 2*(n:ℝ)+1 ≠ 0 := by
  simpa [oddIndex] using (Int.cast_ne_zero (α := ℝ)).mpr (odd_ne_zero n)

theorem character_even (n : ℤ) : character (2*n) (-1) = character (2*n) 1 := by
  rw [character,character,AddCircle.fourier_coe_apply,AddCircle.fourier_coe_apply]
  push_cast
  rw [show (2:ℂ)*Real.pi*I*-(2*n)*-1/4 = n*((Real.pi:ℂ)*I) by ring,
    show (2:ℂ)*Real.pi*I*-(2*n)*1/4 = n*(-((Real.pi:ℂ)*I)) by ring,
    Complex.exp_intCast_mul,Complex.exp_intCast_mul,Complex.exp_pi_mul_I,Complex.exp_neg_pi_mul_I]

theorem character_odd_left (n : ℤ) : character (oddIndex n) (-1) = (-1:ℂ)^n * I := by
  rw [character,AddCircle.fourier_coe_apply,oddIndex]
  push_cast
  rw [show (2:ℂ)*Real.pi*I*-(2*n+1)*-1/4 =
    n*((Real.pi:ℂ)*I) + Real.pi / 2 * I by ring,
    Complex.exp_add,Complex.exp_intCast_mul,Complex.exp_pi_mul_I,Complex.exp_pi_div_two_mul_I]

theorem character_odd_right (n : ℤ) : character (oddIndex n) 1 = (-1:ℂ)^n * (-I) := by
  rw [character,AddCircle.fourier_coe_apply,oddIndex]
  push_cast
  rw [show (2:ℂ)*Real.pi*I*-(2*n+1)*1/4 =
    n*(-((Real.pi:ℂ)*I)) + -Real.pi / 2 * I by ring,
    Complex.exp_add,Complex.exp_intCast_mul,Complex.exp_neg_pi_mul_I,Complex.exp_neg_pi_div_two_mul_I]

theorem rate_squared (k : ℤ) :
    rate k ^ 2 = -((Real.pi:ℂ)^2 * (k:ℂ)^2)/4 := by
  rw [rate,div_pow,mul_pow,mul_pow,I_sq]
  ring

theorem rate_ne_zero {k : ℤ} (hk : k ≠ 0) : rate k ≠ 0 := by
  have hp : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn : (k:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  unfold rate
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) I_ne_zero) hn)
    (by norm_num)

theorem fourierCoeff_even (n : ℤ) : AddCircle.fourierCoeff complexWave (2*n) = 0 := by
  by_cases h : 2*n = 0
  · rw [h,fourierCoeff_zero]
  apply mul_left_cancel₀ (pow_ne_zero 2 (rate_ne_zero h))
  rw [fourierCoeff_rate,character_even,sub_self,mul_zero,mul_zero]

theorem fourierCoeff_odd (n : ℤ) :
    AddCircle.fourierCoeff complexWave (oddIndex n) = (coefficient n:ℂ) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (rate_ne_zero (odd_ne_zero n)))
  rw [fourierCoeff_rate,character_odd_left,character_odd_right,rate_squared]
  have hp : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn : 2*(n:ℂ)+1 ≠ 0 := by simpa [oddIndex] using
    (show (oddIndex n:ℂ) ≠ 0 from Int.cast_ne_zero.mpr (odd_ne_zero n))
  unfold coefficient oddIndex
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem fourierCoeff_outside (k : ℤ) (hk : k ∉ Set.range oddIndex) :
    AddCircle.fourierCoeff complexWave k = 0 := by
  rcases Int.even_or_odd k with ⟨n,rfl⟩|⟨n,rfl⟩
  · rw [← two_mul]
    exact fourierCoeff_even n
  · exact (hk ⟨n,rfl⟩).elim

end Triangle

end StrictPolya.Rows
end
end

/-! ## Absolute Fourier series and the first sum of coefficients -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Complex Set
namespace Triangle

attribute [local instance] period_pos

theorem abs_coefficient (n : ℤ) :
    |coefficient n| = (4 / Real.pi^2) * (1 / (oddIndex n:ℝ)^2) := by
  rw [coefficient,abs_div,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,
    abs_of_nonneg (show 0 ≤ (4:ℝ) by norm_num),abs_of_nonneg (by positivity),oddIndex]
  push_cast
  rw [div_mul_eq_div_div]
  ring

theorem sign_coefficient (n : ℤ) :
    (-1:ℝ)^n * coefficient n = |coefficient n| := by
  have h : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by
    rw [← mul_zpow]
    norm_num
  rw [abs_coefficient,coefficient,oddIndex]
  push_cast
  rw [← mul_div_assoc,mul_left_comm,h,div_mul_eq_div_div]
  ring

theorem summable_abs_coefficient : Summable (fun n => |coefficient n|) := by
  simp_rw [abs_coefficient]
  exact ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).comp_injective
    odd_injective).mul_left _

theorem coefficient_summable : Summable coefficient :=
  summable_abs_iff.mp summable_abs_coefficient

theorem fourierCoeff_summable : Summable (AddCircle.fourierCoeff complexWave) := by
  rw [← odd_injective.summable_iff fourierCoeff_outside]
  simp only [Function.comp_def,fourierCoeff_odd]
  exact Complex.summable_ofReal.mpr coefficient_summable

theorem fourier_odd (x : ℝ) (n : ℤ) :
    AddCircle.fourier (oddIndex n) (x : AddCircle (4:ℝ)) =
      exp ((frequency n:ℂ)*x*I) := by
  rw [AddCircle.fourier_coe_apply,frequency,oddIndex]
  push_cast
  congr 1
  ring

theorem hasSum_wave (x : ℝ) :
    HasSum (fun n : ℤ => (coefficient n:ℂ)*exp ((frequency n:ℂ)*x*I))
      (I * wave (x : AddCircle (4:ℝ))) := by
  let c := fun k => AddCircle.fourierCoeff complexWave k •
    AddCircle.fourier k (x : AddCircle (4:ℝ))
  have h : HasSum c (complexWave (x : AddCircle (4:ℝ))) :=
    AddCircle.hasSum_fourier_series_apply_of_summable fourierCoeff_summable _
  have he : ∀ k ∉ Set.range oddIndex, c k = 0 := by
    intro k hk
    unfold c
    rw [fourierCoeff_outside k hk,zero_smul]
  refine ((odd_injective.hasSum_iff he).mpr h).congr_fun ?_
  intro n
  simp only [Function.comp_apply,c,fourierCoeff_odd,fourier_odd,smul_eq_mul]

theorem hasSum_zero : HasSum coefficient 0 := by
  have h := hasSum_wave 0
  rw [wave_center (by norm_num)] at h
  apply Complex.hasSum_ofReal.mp
  simpa using h

theorem phase_one (n : ℤ) : exp ((frequency n:ℂ)*1*I) = (-1:ℂ)^n * I := by
  rw [← character_odd_left,character,AddCircle.fourier_coe_apply,frequency,oddIndex]
  push_cast
  congr 1
  ring

theorem hasSum_abs : HasSum (fun n : ℤ => |coefficient n|) 1 := by
  have h := (hasSum_wave 1).mul_right (-I)
  rw [wave_center (by norm_num),ofReal_one,mul_one,mul_neg,I_mul_I,neg_neg] at h
  apply Complex.hasSum_ofReal.mp
  rw [ofReal_one]
  refine h.congr_fun ?_
  intro n
  rw [phase_one,← sign_coefficient,ofReal_mul,ofReal_zpow,
    ofReal_neg,ofReal_one]
  ring_nf
  rw [I_sq]
  ring

end Triangle

end StrictPolya.Rows
end
end

/-! ## Alternating tails of the odd Fourier coefficients -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Complex Set
namespace Triangle

attribute [local instance] period_pos

def leftTail (n : ℤ) : ℝ := ∑' k : ℕ, coefficient (n - k)

theorem leftTail_summable (n : ℤ) : Summable (fun k : ℕ => coefficient (n-k)) :=
  coefficient_summable.comp_injective (i := fun k : ℕ => n-k) (by intro i j h; dsimp at h; omega)

theorem leftTail_step (n : ℤ) : leftTail n = coefficient n + leftTail (n-1) := by
  rw [leftTail,(leftTail_summable n).tsum_eq_zero_add,Nat.cast_zero,sub_zero,leftTail]
  congr 1
  exact tsum_congr fun k => congrArg coefficient (by omega)

theorem sign_step (n : ℤ) : (-1:ℝ)^(n-1) = -(-1:ℝ)^n := by
  rw [zpow_sub₀ (by norm_num : (-1:ℝ) ≠ 0)]
  simp [div_neg]

theorem sign_flip (n : ℤ) : (-1:ℝ)^(-n) = (-1:ℝ)^n := by
  rw [zpow_neg]
  apply inv_eq_of_mul_eq_one_left
  rw [← mul_zpow]
  norm_num

theorem sign_even_steps (n : ℤ) (k : ℕ) : (-1:ℝ)^(n-↑(2*k)) = (-1:ℝ)^n := by
  rw [zpow_sub₀ (by norm_num : (-1:ℝ) ≠ 0),Nat.cast_mul,Nat.cast_ofNat,zpow_mul,zpow_two]
  norm_num

theorem coefficient_flip (n : ℤ) : coefficient (-n-1) = -coefficient n := by
  rw [coefficient,coefficient,sign_step,sign_flip]
  push_cast
  rw [show (2:ℝ)*(-(n:ℝ)-1)+1 = -(2*(n:ℝ)+1) by ring,neg_sq]
  ring

theorem abs_coeff_step {n : ℤ} (hn : n < 0) :
    |coefficient (n-1)| ≤ |coefficient n| := by
  have h : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  rw [abs_coefficient,abs_coefficient]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply one_div_le_one_div_of_le (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr (odd_ne_zero n)))
  unfold oddIndex
  push_cast
  nlinarith only [h]

theorem leftTail_sign {n : ℤ} (hn : n < 0) : 0 ≤ (-1:ℝ)^n * leftTail n := by
  let f : ℕ → ℝ := fun k => (-1:ℝ)^n * coefficient (n-k)
  have hf : Summable f := (leftTail_summable n).mul_left _
  have he : Summable (fun k => f (2*k)) :=
    hf.comp_injective (i := fun k => 2*k) (by intro i j h; dsimp at h; omega)
  have ho : Summable (fun k => f (2*k+1)) :=
    hf.comp_injective (i := fun k => 2*k+1) (by intro i j h; dsimp at h; omega)
  have hp : HasSum f ((∑' k, f (2*k)) + ∑' k, f (2*k+1)) :=
    HasSum.even_add_odd he.hasSum ho.hasSum
  rw [leftTail,← tsum_mul_left]
  change 0 ≤ ∑' k, f k
  rw [hp.tsum_eq,← he.tsum_add ho]
  apply tsum_nonneg
  intro k
  let m := n - (↑(2*k) : ℤ)
  have hm : m < 0 := by unfold m; omega
  have h₁ : f (2*k) = |coefficient m| := by
    change (-1:ℝ)^n * coefficient m = _
    rw [← sign_coefficient,show (-1:ℝ)^m = (-1:ℝ)^n from sign_even_steps n k]
  have h₂ : f (2*k+1) = -|coefficient (m-1)| := by
    unfold f
    rw [show n-↑(2*k+1) = m-1 by unfold m; omega,← sign_coefficient,sign_step,
      show (-1:ℝ)^m = (-1:ℝ)^n from sign_even_steps n k]
    ring
  rw [h₁,h₂,← sub_eq_add_neg]
  exact sub_nonneg.mpr (abs_coeff_step hm)

end Triangle

end StrictPolya.Rows
end
end

/-! ## Half-mass identity for translation differences -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Complex Set
namespace Triangle

attribute [local instance] period_pos

/-- The cumulative coefficient. Reflection gives an alternating tail on either side. -/
def cumulative (n : ℤ) : ℝ := if n < 0 then leftTail n else leftTail (-n-2)

theorem cumulative_step (n : ℤ) :
    cumulative n - cumulative (n-1) = coefficient n := by
  rcases lt_trichotomy n 0 with h|h|h
  · rw [cumulative,cumulative,ite_eq_left h,ite_eq_left (by omega),leftTail_step]
    ring
  · subst n
    rw [cumulative,cumulative,ite_eq_right (lt_irrefl _),ite_eq_left (by norm_num)]
    rw [show (0:ℤ)-1 = -0-1 by norm_num,leftTail_step (-(0:ℤ)-1),coefficient_flip,
      show -(0:ℤ)-1-1 = -0-2 by norm_num]
    ring
  · rw [cumulative,cumulative,ite_eq_right (not_lt_of_gt h),ite_eq_right (by omega),
      show -(n-1)-2 = -n-1 by omega,leftTail_step (-n-1),coefficient_flip,
      show -n-1-1 = -n-2 by omega]
    ring

theorem cumulative_sign (n : ℤ) : (-1:ℝ)^n * cumulative n = |cumulative n| := by
  have hp : 0 ≤ (-1:ℝ)^n * cumulative n := by
    rw [cumulative]
    split
    · exact leftTail_sign ‹_›
    · have hh := leftTail_sign (n := -n-2) (by omega)
      rwa [show -n-2 = -n-1-1 by omega,sign_step,sign_step,neg_neg,sign_flip,
        show -n-1-1 = -n-2 by omega] at hh
  calc
    _ = |(-1:ℝ)^n * cumulative n| := (abs_of_nonneg hp).symm
    _ = _ := by simp [abs_mul,abs_zpow]

theorem abs_step (n : ℤ) : |coefficient n| = |cumulative n| + |cumulative (n-1)| := by
  rw [← sign_coefficient,← cumulative_step,← cumulative_sign,← cumulative_sign,sign_step]
  ring

theorem cumulative_abs_summable : Summable (fun n => |cumulative n|) := by
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) ?_ summable_abs_coefficient
  intro n
  rw [abs_step]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem cumulative_summable : Summable cumulative :=
  summable_abs_iff.mp cumulative_abs_summable

theorem hasSum_abs_cumulative : HasSum (fun n => |cumulative n|) (1/2) := by
  have hs := cumulative_abs_summable.hasSum
  have ht := ((Equiv.subRight (1:ℤ)).hasSum_iff).mpr hs
  have hu := (hs.add ht).congr_fun (g := fun n => |coefficient n|) (fun n => abs_step n)
  have he := hu.unique hasSum_abs
  rw [show (1:ℝ)/2 = ∑' n, |cumulative n| by linarith only [he]]
  exact hs

def shift (r : ℝ) (n : ℤ) : ℝ := frequency n / r
def amplitude (r : ℝ) (n : ℤ) : ℝ := r * coefficient n
def accumulated (r : ℝ) (n : ℤ) : ℝ := r * cumulative n

theorem shift_step (r : ℝ) (n : ℤ) :
    shift r (n+1) = shift r n + Real.pi/r := by
  unfold shift frequency
  push_cast
  ring

theorem amplitude_difference (r : ℝ) (n : ℤ) :
    amplitude r n = accumulated r n - accumulated r (n-1) := by
  rw [amplitude,accumulated,accumulated,← mul_sub,cumulative_step]

theorem hasSum_abs_amplitude {r : ℝ} (hr : 0 ≤ r) :
    HasSum (fun n => |amplitude r n|) r := by
  simpa only [amplitude,abs_mul,abs_of_nonneg hr,mul_one] using hasSum_abs.mul_left r

theorem hasSum_abs_accumulated {r : ℝ} (hr : 0 ≤ r) :
    HasSum (fun n => |accumulated r n|) (r/2) := by
  simpa only [accumulated,abs_mul,abs_of_nonneg hr,mul_one_div] using
    hasSum_abs_cumulative.mul_left r

theorem hasSum_tri (r x : ℝ) :
    HasSum (fun n => (amplitude r n:ℂ) * exp ((shift r n:ℂ) * x * I)) (I * tri r x) := by
  have h := (hasSum_wave (x/r)).mul_left (r:ℂ)
  rw [tri,ofReal_mul,mul_left_comm I]
  refine h.congr_fun ?_
  intro n
  have he : (shift r n:ℂ) * x * I = (frequency n:ℂ) * ((x/r:ℝ):ℂ) * I := by
    rw [shift,ofReal_div,ofReal_div]
    ring
  rw [he,amplitude,ofReal_mul,mul_assoc]

end Triangle

end StrictPolya.Rows
end
end

/-! ## Summation by parts for the triangle translation filter -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Complex

namespace Triangle

def oscillation (s x : ℝ) : ℂ := exp ((s:ℂ)*x*I)

theorem oscillation_add (s t x : ℝ) :
    oscillation (s+t) x = oscillation s x * oscillation t x := by
  rw [oscillation,oscillation,oscillation,ofReal_add,add_mul,add_mul,exp_add]

theorem oscillation_norm (s x : ℝ) : ‖oscillation s x‖ = 1 := by
  rw [oscillation,← ofReal_mul,norm_exp_ofReal_mul_I]

def difference (r x : ℝ) : ℂ := 1 - oscillation (Real.pi/r) x

theorem hasSum_accumulated (r x : ℝ) (hr : 0 ≤ r) :
    HasSum (fun n => (accumulated r n:ℂ)*oscillation (shift r n) x*difference r x)
      (I * tri r x) := by
  let u : ℤ → ℂ := fun n => (accumulated r n:ℂ)*oscillation (shift r n) x
  let v : ℤ → ℂ := fun n => (accumulated r n:ℂ)*oscillation (shift r (n+1)) x
  have hv : Summable v := by
    apply Summable.of_norm
    simp only [v,norm_mul,oscillation_norm,mul_one,norm_real,Real.norm_eq_abs]
    exact (hasSum_abs_accumulated hr).summable
  have he : HasSum (fun n => u n - v (n-1)) (I * tri r x) := by
    refine (hasSum_tri r x).congr_fun ?_
    intro n
    simp only [u,v,sub_add_cancel,amplitude_difference,ofReal_sub,sub_mul,oscillation]
  have hh : HasSum (fun n => u n) (I * tri r x + ∑' n, v n) := by
    refine (he.add (((Equiv.subRight (1:ℤ)).hasSum_iff).mpr hv.hasSum)).congr_fun ?_
    intro n
    rw [Function.comp_apply,Equiv.subRight_apply,sub_add_cancel]
  have ht := hh.sub hv.hasSum
  rw [add_sub_cancel_right] at ht
  refine ht.congr_fun ?_
  intro n
  rw [difference,mul_sub,mul_one]
  unfold u v
  rw [shift_step,oscillation_add,mul_assoc]

end Triangle

namespace FourierCost

variable {d : ℕ} {K : Ambient d → ℂ} {b r : ℝ}

open Triangle

theorem phase_sum {p u : ℤ → ℝ} {a : ℝ} (h : FourierCost K b) (e : Ambient d)
    (hp : HasSum (fun n => |p n|) a) :
    FourierCost (fun v => ∑' n, (p n:ℂ) * (oscillation (u n) ⟪e,v⟫_ℝ * K v)) (a*b) := by
  refine FourierCost.series (p := fun n => |p n| * b) (fun n => ?_) (hp.mul_right b)
  have hq := (h.translate (u n • e)).scale (p n)
  simp only [norm_real,Real.norm_eq_abs,real_inner_smul_left,ofReal_mul] at hq
  exact hq

theorem remove_I (h : FourierCost (fun v => I * K v) b) : FourierCost K b := by
  have hs := h.scale (-I)
  rw [norm_neg,norm_I,one_mul] at hs
  refine hs.congr ?_
  intro v
  rw [← mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]

theorem tri_mul (h : FourierCost K b) (hr : 0 ≤ r) (e : Ambient d) :
    FourierCost (fun v => (tri r ⟪e,v⟫_ℝ:ℂ) * K v) (r*b) := by
  apply remove_I
  refine (h.phase_sum (u := Triangle.shift r) e (hasSum_abs_amplitude hr)).congr ?_
  intro v
  rw [← mul_assoc,← (hasSum_tri r ⟪e,v⟫_ℝ).tsum_eq,← tsum_mul_right]
  exact tsum_congr fun n => (mul_assoc _ _ _).symm

theorem tri_difference (e : Ambient d) (hr : 0 ≤ r)
    (h : FourierCost (fun v => difference r ⟪e,v⟫_ℝ * K v) b) :
    FourierCost (fun v => (tri r ⟪e,v⟫_ℝ:ℂ) * K v) (r/2*b) := by
  apply remove_I
  refine (h.phase_sum (u := Triangle.shift r) e (hasSum_abs_accumulated hr)).congr ?_
  intro v
  rw [← mul_assoc,← (hasSum_accumulated r ⟪e,v⟫_ℝ hr).tsum_eq,← tsum_mul_right]
  exact tsum_congr fun n => by simp only [mul_assoc]

end FourierCost

end StrictPolya.Rows
end
end

/-! ## Translation differences of an indicator and Plancherel in angular frequency -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Complex Set

variable {d : ℕ} {Ω : Set (Ambient d)}

def spatialIndicator (Ω : Set (Ambient d)) : Ambient d → ℂ := Ω.indicator (fun _ => 1)

def translationDifference (Ω : Set (Ambient d)) (q x : Ambient d) : ℂ :=
  spatialIndicator Ω x - spatialIndicator Ω (x+q)

def translationLoss (Ω : Set (Ambient d)) (q : Ambient d) : ℝ :=
  ∫ x, ‖translationDifference Ω q x‖

theorem translationLoss_nonneg (Ω : Set (Ambient d)) (q : Ambient d) :
    0 ≤ translationLoss Ω q := integral_nonneg (fun _ => norm_nonneg _)

theorem spatialIndicator_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Integrable (spatialIndicator Ω) :=
  (integrable_indicator_iff hs).mpr (integrableOn_const hf.ne)

theorem translationDifference_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (q : Ambient d) : Integrable (translationDifference Ω q) :=
  (spatialIndicator_integrable hs hf).sub ((spatialIndicator_integrable hs hf).comp_add_right q)

theorem translationDifference_sq (Ω : Set (Ambient d)) (q x : Ambient d) :
    ‖translationDifference Ω q x‖^2 = ‖translationDifference Ω q x‖ := by
  by_cases h : x ∈ Ω <;> by_cases h' : x+q ∈ Ω <;>
    simp [translationDifference,spatialIndicator,h,h']

theorem angularFourier_translate (f : Ambient d → ℂ) (q v : Ambient d) :
    angularFourier (fun x => f (x+q)) v = exp (↑⟪q,v⟫_ℝ * I) * angularFourier f v := by
  rw [angularFourier,angularFourier,← integral_add_right_eq_self
    (fun x => exp (-(↑⟪x,v⟫_ℝ * I)) * f x) q,← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [← mul_assoc,← exp_add,inner_add_left,ofReal_add,
    show ↑⟪q,v⟫_ℝ * I + -((↑⟪x,v⟫_ℝ + ↑⟪q,v⟫_ℝ) * I) = -(↑⟪x,v⟫_ℝ * I) by ring]

theorem angularFourier_sub {f g : Ambient d → ℂ} (hf : Integrable f) (hg : Integrable g)
    (v : Ambient d) :
    angularFourier (fun x => f x - g x) v = angularFourier f v - angularFourier g v := by
  simp only [angularFourier,mul_sub]
  exact integral_sub (fourier_integrable hf v) (fourier_integrable hg v)

theorem translationDifference_fourier (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (q v : Ambient d) : angularFourier (translationDifference Ω q) v =
      (1-exp (↑⟪q,v⟫_ℝ * I)) * domainFourierIndicator Ω v := by
  have h := spatialIndicator_integrable hs hf
  unfold translationDifference
  rw [angularFourier_sub h (h.comp_add_right q),angularFourier_translate,sub_mul,one_mul,
    domainFourierIndicator_eq hs]
  rfl

theorem l1_l2_plancherel {f : Ambient d → ℂ} (hf : Integrable f)
    (hsq : Integrable (fun x => ‖f x‖^2)) :
    (∫ x, ‖f x‖^2) = ∫ v, ‖angularFourier f v‖^2 ∂angularFrequencyMeasure d := by
  have hp := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hsq
  have hv := hp.coeFn_toLp
  have hw := angularFourierL2_coeFn_of_integrable (hp.toLp f) hf hv
  calc
    _ = ∫ x, ‖(hp.toLp f) x‖^2 := by
      apply integral_congr_ae
      filter_upwards [hv] with x h
      rw [h]
    _ = ‖angularFourierL2 d (hp.toLp f)‖^2 := by
      rw [LinearIsometry.norm_map,sq_norm_L2_eq_integral]
    _ = _ := by
      rw [sq_norm_L2_eq_integral]
      apply integral_congr_ae
      filter_upwards [hw] with x h
      rw [h]

theorem phase_difference_sq (x : ℝ) :
    ‖1-exp ((x:ℂ) * I)‖^2 = 2 * (1 - Real.cos x) := by
  rw [Complex.sq_norm,normSq_sub,normSq_one,← Complex.sq_norm,norm_exp_ofReal_mul_I,one_mul,
    Complex.conj_re,exp_ofReal_mul_I_re]
  ring

theorem translationLoss_fourier (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (q : Ambient d) :
    translationLoss Ω q = 2 * ∫ v, ‖domainFourierIndicator Ω v‖^2 *
      (1-Real.cos ⟪q,v⟫_ℝ) ∂angularFrequencyMeasure d := by
  have hi := translationDifference_integrable hs hf q
  have hi' : Integrable (fun x => ‖translationDifference Ω q x‖^2) := by
    simp_rw [translationDifference_sq]
    exact hi.norm
  have h := l1_l2_plancherel hi hi'
  simp_rw [translationDifference_sq,translationDifference_fourier hs hf,norm_mul,mul_pow,
    phase_difference_sq] at h
  rw [translationLoss,h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  ring

end StrictPolya.Rows
end
end

/-! ## Triangle-filtered displacements as Fourier transforms of L¹ functions -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Complex

variable {d : ℕ} {Ω : Set (Ambient d)} {r : ℝ}

/-- The continuous triangle multiplier, defined to equal one at the origin. -/
def triangleFilter (r x : ℝ) : ℝ := if x = 0 then 1 else tri r x / x

theorem triangleFilter_one (hr : 0 < r) {x : ℝ} (hx : |x| ≤ r) :
    triangleFilter r x = 1 := by
  rw [triangleFilter,tri_center hr hx]
  split
  · rfl
  · exact div_self ‹_›

theorem triangleFilter_mul (hr : 0 < r) (x : ℝ) : x * triangleFilter r x = tri r x := by
  rw [triangleFilter]
  split
  · rename_i h
    rw [h,tri_center hr (by simp [hr.le]),zero_mul]
  · exact mul_div_cancel₀ _ ‹_›

theorem triangleFilter_bound (hr : 0 < r) (x : ℝ) : |triangleFilter r x| ≤ 1 := by
  by_cases h : |x| ≤ r
  · rw [triangleFilter_one hr h,abs_one]
  have ha : r < |x| := lt_of_not_ge h
  have hp := hr.trans ha
  rw [triangleFilter,ite_eq_right (abs_pos.mp hp),abs_div,div_le_iff₀ hp,one_mul]
  exact (tri_bounded hr.le x).trans ha.le

theorem tri_continuous (r : ℝ) : Continuous (tri r) := by
  unfold tri
  fun_prop

theorem triangleFilter_measurable (r : ℝ) : Measurable (triangleFilter r) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    ((tri_continuous r).measurable.div measurable_id)

def filtered (Ω : Set (Ambient d)) (e : Ambient d) (r : ℝ) (k : ℕ) (v : Ambient d) : ℂ :=
  (tri r ⟪e,v⟫_ℝ:ℂ)^k * domainFourierIndicator Ω v

theorem filtered_equation (Ω : Set (Ambient d)) (e : Ambient d) (hr : 0 < r)
    (k : ℕ) (v : Ambient d) :
    filtered Ω e r k v =
      ((⟪e,v⟫_ℝ * triangleFilter r ⟪e,v⟫_ℝ : ℝ):ℂ)^k * domainFourierIndicator Ω v := by
  rw [filtered,triangleFilter_mul hr]

theorem translated_fourier_cost (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (q : Ambient d) :
    FourierCost (fun v => (1-exp (↑⟪q,v⟫_ℝ * I)) * domainFourierIndicator Ω v)
      (translationLoss Ω q) :=
  ⟨translationDifference Ω q,translationDifference_integrable hs hf q,
    translationDifference_fourier hs hf q,le_rfl⟩

theorem filtered_first (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hr : 0 < r)
    (e : Ambient d) :
    FourierCost (filtered Ω e r 1) (r/2 * translationLoss Ω ((Real.pi/r) • e)) := by
  have h := translated_fourier_cost hs hf ((Real.pi/r) • e)
  simp only [real_inner_smul_left,ofReal_mul] at h
  have hh := FourierCost.tri_difference (K := domainFourierIndicator Ω) e hr.le h
  exact hh.congr fun v => by rw [filtered,pow_one]

theorem filtered_cost (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hr : 0 < r)
    (e : Ambient d) (k : ℕ) (hk : 1 ≤ k) :
    FourierCost (filtered Ω e r k) (r^k/2 * translationLoss Ω ((Real.pi/r) • e)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one]
    exact filtered_first hs hf hr e
  | succ k _ ih =>
    have h := (ih.tri_mul hr.le e).congr (L := filtered Ω e r (k+1)) (fun v => by
      rw [filtered,filtered,pow_succ',mul_assoc])
    apply h.mono
    rw [pow_succ']
    exact le_of_eq (by ring)

end StrictPolya.Rows
end
end

/-! ## Frame Translation -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Frames Real

variable {d : ℕ} {Ω : Set (Ambient d)}

def displacementCost (Ω : Set (Ambient d)) (q : Ambient d) (U : Frame d) : ℝ :=
  translationLoss (domain U Ω) q

def displacementIntegrand (Ω : Set (Ambient d)) (q : Ambient d)
    (U : Frame d) (v : Ambient d) : ℝ :=
  ‖domainFourierIndicator Ω v‖^2 * (1 - cos ⟪iso U q,v⟫_ℝ)

theorem displacementCost_eq (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (q : Ambient d) (U : Frame d) :
    displacementCost Ω q U =
      2 * ∫ v, displacementIntegrand Ω q U v ∂angularFrequencyMeasure d := by
  rw [displacementCost,translationLoss_fourier (hs.preimage (iso U).continuous.measurable)
    (finite_domain U hs hf),transfer U Ω (fun v => 1 - cos ⟪q,v⟫_ℝ)]
  simp only [displacementIntegrand,LinearIsometryEquiv.inner_map_eq_flip]

theorem displacementIntegrand_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (q : Ambient d) :
    Integrable (fun p : Frame d × Ambient d => displacementIntegrand Ω q p.1 p.2)
      ((law d).prod (angularFrequencyMeasure d)) := by
  have h := ((integrable_domainFourierIndicator_sq hs hf).comp_snd (law d)).mul_const 2
  apply h.mono'
  · have h₁ : Continuous (fun U : Frame d => iso U q) :=
      iso_cont.comp (continuous_id'.prodMk continuous_const)
    have h₂ := domainFourierIndicator_continuous hs hf
    unfold displacementIntegrand
    apply Continuous.aestronglyMeasurable
    fun_prop
  filter_upwards with p
  change ‖‖domainFourierIndicator Ω p.2‖^2 * (1-cos ⟪iso p.1 q,p.2⟫_ℝ)‖ ≤
    ‖domainFourierIndicator Ω p.2‖^2 * 2
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  exact mul_le_mul_of_nonneg_left (by linarith only [neg_one_le_cos ⟪iso p.1 q,p.2⟫_ℝ])
    (sq_nonneg _)

theorem displacementCost_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (q : Ambient d) : Integrable (displacementCost Ω q) (law d) := by
  have h := (displacementIntegrand_integrable hs hf q).integral_prod_left.const_mul (2:ℝ)
  exact h.congr (Filter.Eventually.of_forall fun U => (displacementCost_eq hs hf q U).symm)

theorem displacementCost_mean (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (q : Ambient d) :
    (∫ U, displacementCost Ω q U ∂law d) = 2 * ∫ v,
      ‖domainFourierIndicator Ω v‖^2 * (∫ U, 1 - cos ⟪iso U q,v⟫_ℝ ∂law d)
      ∂angularFrequencyMeasure d := by
  simp_rw [displacementCost_eq hs hf]
  rw [integral_const_mul,integral_integral_swap (f := displacementIntegrand Ω q)
    (displacementIntegrand_integrable hs hf q)]
  simp only [displacementIntegrand,integral_const_mul]

theorem displacementCost_short (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) {e : Ambient d} (he : ‖e‖ = 1) :
    phaseDensity d * (∫ U, displacementCost Ω ((π/shortRadius) • e) U ∂law d) ≤
      2 * 1.000001 * heatLoss Ω (shortTime d) := by
  rw [displacementCost_mean hs hf,heatLoss]
  have hi := integrable_heatLoss hs hf (shortTime_pos hd).le
  have hle : (∫ v, ‖domainFourierIndicator Ω v‖^2 *
      (∫ U, 1 - cos ⟪iso U ((π/shortRadius) • e),v⟫_ℝ ∂law d) ∂angularFrequencyMeasure d) ≤
      1.000001 * ∫ v, ‖domainFourierIndicator Ω v‖^2 * (1 - exp (-shortTime d * ‖v‖^2))
        ∂angularFrequencyMeasure d := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hi.const_mul (1.000001:ℝ)) ?_
    · filter_upwards with v
      exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sub_nonneg.mpr (cos_le_one _))
    · filter_upwards with v
      simp only [map_smul]
      rw [mul_left_comm (1.000001:ℝ)]
      exact mul_le_mul_of_nonneg_left (mean_short hd he v) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2)) (phaseDensity_nonneg d)).trans_eq
      (by ring)

end StrictPolya.Rows
end
end
