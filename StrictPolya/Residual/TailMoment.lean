/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Residual.PlanarTests
public import StrictPolya.Rows.ResidualCommon
import Mathlib.Tactic

/-! # Gaussian excess moments by an exponential upper density -/

/-! ## Exact integral for the probability of six paired failures -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set
variable {x y u v a b c : ℝ}


def tailKernel (c : ℝ) (k : ℕ) (u : ℝ) := exp (-u) * (1-exp (-(c*u)))^k

def tailFactor (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => ((k+1:ℕ)*c)/(1+(k+1:ℕ)*c)*tailFactor c k

theorem tailFactor_pos (hc : 0 < c) (k : ℕ) : 0 < tailFactor c k := by
  induction k with
  | zero => simp [tailFactor]
  | succ k ih => rw [tailFactor];positivity

theorem tailKernel_nonneg (hc : 0 < c) (k : ℕ) (hu : 0 ≤ u) : 0 ≤ tailKernel c k u := by
  have h := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le hu)))
  unfold tailKernel
  positivity

theorem tailKernel_le (hc : 0 < c) (k : ℕ) (hu : 0 ≤ u) : tailKernel c k u ≤ exp (-u) := by
  apply mul_le_of_le_one_right (exp_pos _).le
  exact pow_le_one₀ (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hc.le hu)))) (sub_le_self _ (exp_pos _).le)

theorem tailKernel_int (hc : 0 < c) (k : ℕ) : IntegrableOn (tailKernel c k) (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono'
    (Continuous.aestronglyMeasurable (by unfold tailKernel;fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (tailKernel_nonneg hc k (le_of_lt hu))]
  exact tailKernel_le hc k (le_of_lt hu)

theorem tailKernel_integral (hc : 0 < c) (k : ℕ) :
    (∫ u in Ioi 0, tailKernel c k u) = tailFactor c k := by
  induction k with
  | zero => simp only [tailKernel,tailFactor,pow_zero,mul_one,integral_exp_neg_Ioi_zero]
  | succ k ih =>
    let a := (k+1:ℕ)*c
    have hd (x : ℝ) : HasDerivAt (tailKernel c (k+1))
        (a*tailKernel c k x - (1+a)*tailKernel c (k+1) x) x := by
      have h₁ := (hasDerivAt_id' x).neg.exp
      have h₂ := ((((hasDerivAt_id' x).const_mul c).neg.exp).const_sub 1).pow (k+1)
      apply (h₁.mul h₂).congr_deriv
      simp only [tailKernel,Pi.neg_apply,Pi.pow_apply,a,Nat.add_sub_cancel]
      ring
    have hl : Tendsto (tailKernel c (k+1)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_exp_neg_atTop_nhds_zero
      · exact (eventually_ge_atTop 0).mono fun _ h => tailKernel_nonneg hc _ h
      · exact (eventually_ge_atTop 0).mono fun _ h => tailKernel_le hc _ h
    have h₁ := (tailKernel_int hc k).const_mul a
    have h₂ := (tailKernel_int hc (k+1)).const_mul (1+a)
    have h := integral_Ioi_of_hasDerivAt_of_tendsto
      (show ContinuousWithinAt (tailKernel c (k+1)) (Ici 0) 0 from
        (hd 0).continuousAt.continuousWithinAt)
      (fun x _ => hd x) (h₁.sub h₂) hl
    have hz : tailKernel c (k+1) 0 = 0 := by simp [tailKernel]
    rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul, ih, hz,sub_zero] at h
    rw [tailFactor]
    change _ = a/(1+a)*_
    have ha : 0 < a := by unfold a; positivity
    rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
    linarith only [h]

theorem radial_tail (hc : 0 < c) (k : ℕ) :
    (∫ x, |x| * tailKernel c k (x^2)) = tailFactor c k := by
  have h := integral_comp_rpow_Ioi (tailKernel c k) (show (2:ℝ) ≠ 0 by norm_num)
  rw [tailKernel_integral hc] at h
  have h' := integral_comp_abs (f:=fun x => x * tailKernel c k (x^2))
  simp only [sq_abs] at h'
  rw [h',← h]
  norm_num [smul_eq_mul,←integral_const_mul, mul_assoc]

end StrictPolya.Residual
end
end

/-! ## A summable bound on the total cost of failed scales -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set
variable {x y u v a b c : ℝ}


def allMass (n : ℕ) : ℝ := ∫ x, gaussDensity x * failBound n x

theorem allMass_nonneg (n : ℕ) : 0 ≤ allMass n :=
  integral_nonneg fun x => mul_nonneg (gaussDensity_pos x).le (failBound_nonneg n x)

theorem failBound_le (n : ℕ) (x : ℝ) : failBound n x ≤ 1 := by
  cases n with
  | zero => simp [failBound]
  | succ n =>
    have hc := exponent_pos n
    rw [failBound]
    apply pow_le_one₀ _ (sub_le_self _ (exp_pos _).le)
    exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem failDensity_int (n : ℕ) :
    Integrable (fun x => gaussDensity x * failBound n x) := by
  apply gaussDensity_integrable.mono'
    ((gaussDensity_continuous.mul (failBound_cont n)).aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gaussDensity_pos x).le
    (failBound_nonneg n x))]
  exact mul_le_of_le_one_right (gaussDensity_pos x).le (failBound_le _ _)

theorem failBound_small (n : ℕ) (hx : x^2 ≤ 1/2) :
    failBound (n+1) x ≤ (exponent n/2)^6 := by
  have hc := exponent_pos n
  rw [failBound,max_eq_left hx]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity))))
  linarith only [add_one_le_exp (-(exponent n*(1/2)))]

theorem density_split (n : ℕ) (x : ℝ) :
    gaussDensity x * failBound (n+1) x ≤
      gaussDensity x * (exponent n/2)^6 + 0.8*(|x| * tailKernel (exponent n) 6 (x^2)) := by
  have hc := exponent_pos n
  rcases le_total (x^2) (1/2) with hx|hx
  · exact (mul_le_mul_of_nonneg_left (failBound_small n hx) (gaussDensity_pos x).le).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _)
        (tailKernel_nonneg hc _ (sq_nonneg _)))))
  refine le_add_of_nonneg_of_le (mul_nonneg (gaussDensity_pos x).le (by positivity)) ?_
  have h : 1 ≤ 0.8 * |x| * √π := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_abs,sq_sqrt pi_pos.le]
    nlinarith only [mul_le_mul hx pi_gt_d2.le (by norm_num) (sq_nonneg _)]
  rw [failBound,max_eq_right hx,gaussDensity,tailKernel]
  rw [← mul_assoc,← mul_assoc]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (exp_pos (-x^2)).le]

theorem allMass_succ (n : ℕ) :
    allMass (n+1) ≤ (exponent n/2)^6 + 0.8*tailFactor (exponent n) 6 := by
  have hc := exponent_pos n
  have hi : Integrable (fun x => |x| * tailKernel (exponent n) 6 (x^2)) := by
    by_contra h
    have h' := radial_tail hc 6
    rw [integral_undef h] at h'
    exact (tailFactor_pos hc _).ne h'
  have hg := gaussDensity_integrable.mul_const ((exponent n/2)^6)
  apply (integral_mono (failDensity_int (n+1)) (hg.add (hi.const_mul 0.8))
    (density_split n)).trans_eq
  simp only [Pi.add_apply]
  rw [integral_add hg (hi.const_mul _),integral_mul_const,gaussDensity_integral,one_mul,
    integral_const_mul,radial_tail hc]

theorem tailFactor_le (hc : 0 < c) (k : ℕ) :
    tailFactor c k ≤ k.factorial*c^k := by
  induction k with
  | zero => simp [tailFactor]
  | succ k ih =>
    rw [tailFactor,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    calc
      _ ≤ ((k+1:ℕ)*c)*(k.factorial*c^k) :=
        mul_le_mul (div_le_self (by positivity) (by simp; positivity)) ih
          (tailFactor_pos hc _).le (by positivity)
      _ = _ := by ring

end StrictPolya.Residual
end
end

/-! ## Uniform density bounds inside a transition or collar -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set
variable {x y u v a b c : ℝ}


theorem tailKernel_max {m : ℕ} (hm : 0 < m) (hu : 0 ≤ u) :
    tailKernel (1/m) 6 u ≤ ((m:ℝ)/(m+6))^m * (6/(m+6:ℝ))^6 := by
  let y := exp (-(1/(m:ℝ)*u))
  have hy : 0 ≤ y := (exp_pos _).le
  have hy' : y ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h (x : ℝ) : x ≤ exp (x-1) := by linarith only [add_one_le_exp (x-1)]
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let p : ℝ := m/(m+6:ℝ)
  let q : ℝ := 6/(m+6:ℝ)
  have hp : 0 < p := by unfold p;positivity
  have hq : 0 < q := by unfold q; positivity
  have he : exp (-u) = y^m := by
    unfold y
    rw [← exp_natCast_mul];congr 1;field_simp
  rw [tailKernel,he]
  change y^m*(1-y)^6 ≤ p^m*q^6
  apply (div_le_one (by positivity)).mp
  rw [mul_div_mul_comm,← div_pow,← div_pow]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (h (y/p)) m)
    (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hy') hq.le) (h ((1-y)/q)) 6)
    (by positivity) (by positivity)) ?_
  rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add,exp_le_one_iff]
  unfold p q
  norm_num
  field_simp
  nlinarith

theorem tailKernel_simple (hc : 0 < c) (hu : 0 ≤ u) :
    tailKernel c 6 u ≤ (2.21*c)^6 := by
  have he : exp (-u) = exp (-(u/6))^6 := by
    rw [← exp_natCast_mul];congr 1;norm_num;ring
  rw [tailKernel,he,← mul_pow]
  have h : 0 ≤ 1-exp (-(c*u)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  apply pow_le_pow_left₀ (mul_nonneg (exp_pos _).le h)
  have h₁ : u ≤ 2.21 * exp (u/6) := by
    apply le_of_mul_le_mul_right _ (exp_pos (-1))
    rw [mul_assoc,← exp_add]
    have hh : exp (-1) ≤ 2.21/6 := by
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith only [exp_one_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left hh hu,add_one_le_exp (u/6 + -1)]
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  nlinarith only [add_one_le_exp (-(c*u)),mul_le_mul_of_nonneg_right h₁ hc.le]

def edgeFactor : ℕ → ℝ
  | 0 => 1/4096
  | 1 => 0.000000161
  | n+2 => (2.21*exponent (n+2))^6

theorem edgeFactor_pos (n : ℕ) : 0 < edgeFactor n := by
  match n with
  | 0 => norm_num [edgeFactor]
  | 1 => norm_num [edgeFactor]
  | n+2 => rw [edgeFactor];have := exponent_pos (n+2); positivity

theorem tailKernel_le_edge (n : ℕ) (hu : 0 ≤ u) :
    tailKernel (exponent n) 6 u ≤ edgeFactor n := by
  match n with
  | 0 =>
    simpa only [exponent,Nat.cast_ofNat] using
      (tailKernel_max (m:=6) (by decide) hu).trans
        (show _ ≤ edgeFactor 0 by norm_num [edgeFactor])
  | 1 =>
    have h := tailKernel_max (m:=27) (by decide) hu
    norm_num [exponent,dyadic,edgeFactor] at h ⊢
    exact h.trans (by norm_num)
  | n+2 => exact tailKernel_simple (exponent_pos _) hu

theorem small_le_edge (n : ℕ) : (exponent n/2)^6 ≤ edgeFactor n := by
  match n with
  | 0 | 1 => norm_num [exponent,dyadic,edgeFactor]
  | n+2 =>
    have h := exponent_pos (n+2)
    rw [edgeFactor]
    gcongr
    linarith

theorem density_cap : 1/√π ≤ 0.565 := by
  apply (div_le_iff₀ (by positivity)).mpr
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  rw [mul_pow,sq_sqrt pi_pos.le]
  linarith [pi_gt_d2]

theorem density_edge_succ (n : ℕ) (x : ℝ) :
    gaussDensity x * failBound (n+1) x ≤ 0.565 * edgeFactor n := by
  rw [gaussDensity,div_eq_mul_one_div,mul_comm (exp _),mul_assoc]
  refine mul_le_mul density_cap ?_
    (mul_nonneg (exp_pos _).le (failBound_nonneg _ _)) (by norm_num)
  rcases le_total (x^2) (1/2) with hx|hx
  · exact (mul_le_of_le_one_left (failBound_nonneg _ _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (sq_nonneg _)))).trans ((failBound_small n hx).trans (small_le_edge _))
  rw [failBound,max_eq_right hx]
  exact tailKernel_le_edge n (sq_nonneg _)

end StrictPolya.Residual
end
end

/-! ## Scale sums for unrestricted and transition-restricted midpoint averages -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set
variable {x y u v a b c : ℝ}


def earlyBound : ℕ → ℝ
  | 0 => 0.565
  | n+1 => 0.565 * edgeFactor n

def lateBound : ℕ → ℝ
  | 0 => 0.070
  | n+1 => 0.565 * edgeFactor n

def edgeMass (n : ℕ) := 2*(earlyBound n + lateBound n)

theorem density_early (n : ℕ) (x : ℝ) :
    gaussDensity x * failBound n x ≤ earlyBound n := by
  cases n with
  | zero =>
    rw [earlyBound,failBound,mul_one,gaussDensity]
    exact (div_le_div_of_nonneg_right
      (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))) (by positivity)).trans density_cap
  | succ n => exact density_edge_succ n x

theorem density_late (n : ℕ) (hx : 1.45 ≤ |x|) :
    gaussDensity x * failBound n x ≤ lateBound n := by
  cases n with
  | zero =>
    rw [lateBound,failBound,mul_one,gaussDensity,div_eq_mul_one_div]
    have h : exp (-x^2) ≤ 0.1238 := by
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      have hs := pow_le_pow_left₀ (by norm_num) hx 2
      rw [sq_abs] at hs
      have he : exp (1:ℝ) * exp 1 * exp 0.1025 ≤ exp (x^2) := by
        rw [← exp_add,← exp_add,exp_le_exp];linarith
      have hl : 2.71828^2 * 1.1025 ≤ exp (x^2) := by
        refine le_trans ?_ he
        rw [sq]
        gcongr <;> linarith [exp_one_gt_d9,add_one_le_exp 0.1025]
      linarith
    exact (mul_le_mul h density_cap (by positivity) (by norm_num)).trans (by norm_num)
  | succ n => exact density_edge_succ n x

theorem earlyBound_nonneg (n : ℕ) : 0 ≤ earlyBound n :=
  le_trans (mul_nonneg (gaussDensity_pos 0).le (failBound_nonneg n 0)) (density_early n 0)

theorem lateBound_nonneg (n : ℕ) : 0 ≤ lateBound n :=
  le_trans (mul_nonneg (gaussDensity_pos 2).le (failBound_nonneg n 2))
    (density_late n (by norm_num))

theorem edgeMass_nonneg (n : ℕ) : 0 ≤ edgeMass n :=
  mul_nonneg (by norm_num) (add_nonneg (earlyBound_nonneg _) (lateBound_nonneg _))

def scaleCost (n : ℕ) := (2:ℝ)^(9*n)

theorem scaleCost_pos (n : ℕ) : 0 < scaleCost n := by unfold scaleCost; positivity

private theorem scales_total {f : ℕ → ℝ} {A B C T : ℝ} (hf : ∀ n, 0 ≤ f n)
    (h₀ : f 0 ≤ A) (h₁ : scaleCost 1 * f 1 ≤ B) (h₂ : scaleCost 2 * f 2 ≤ C)
    (h₃ : ∀ n, scaleCost (n+3) * f (n+3) ≤ T * (1/8)^n)
    (h : A+B+C+T*(1-1/8)⁻¹ ≤ 1.7) :
    (∑' n, ENNReal.ofReal (scaleCost n) * ENNReal.ofReal (f n)) ≤ ENNReal.ofReal 1.7 := by
  let g (n : ℕ) := scaleCost n * f n
  have hg (n) : 0 ≤ g n := mul_nonneg (scaleCost_pos n).le (hf _)
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num)).mul_left T
  have hs' : Summable (fun n => g (n+3)) := Summable.of_nonneg_of_le
    (fun n => hg _) h₃ hs
  have ht := (summable_nat_add_iff 3).mp hs'
  simp_rw [← ENNReal.ofReal_mul (scaleCost_pos _).le]
  change (∑' n, ENNReal.ofReal (g n)) ≤ _
  rw [← ENNReal.ofReal_tsum_of_nonneg hg ht,← ht.sum_add_tsum_nat_add 3]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (add_le_add (b:=A+B+C) ?_ (hs'.tsum_le_tsum h₃ hs)) ?_
  · simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    exact add_le_add (add_le_add (by simpa [g,scaleCost] using h₀) h₁) h₂
  · rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    exact h


private theorem scales_geometric (n : ℕ) :
    scaleCost (n+3) * exponent (n+2)^6 = (2^27*(1/108)^6)*(1/8)^n := by
  induction n with
  | zero => norm_num [scaleCost,exponent,dyadic]
  | succ n ih =>
    have h₁ : scaleCost (n+1+3) = scaleCost (n+3)*2^9 := by
      unfold scaleCost
      rw [show 9*(n+1+3) = 9*(n+3)+9 by omega,pow_add]
    have h₂ : exponent (n+1+2) = exponent (n+2)/4 := by
      rw [exponent,exponent,dyadic,dyadic,pow_succ (1/2:ℝ) (n+1)]
      ring
    rw [h₁,h₂,pow_succ _ n,← mul_assoc,← ih]
    ring

theorem scales_all :
    (∑' n, ENNReal.ofReal (scaleCost n) * ENNReal.ofReal (allMass n)) ≤
      ENNReal.ofReal 1.7 := by
  apply scales_total (A:=1) (B:=0.444) (C:=0.190) (T:=0.049) allMass_nonneg
  · simp [allMass,failBound,gaussDensity_integral]
  · exact (mul_le_mul_of_nonneg_left (allMass_succ 0) (scaleCost_pos 1).le).trans
      (by norm_num [tailFactor,exponent,dyadic,scaleCost])
  · exact (mul_le_mul_of_nonneg_left (allMass_succ 1) (scaleCost_pos 2).le).trans
      (by norm_num [tailFactor,exponent,dyadic,scaleCost])
  · intro n
    have h : allMass (n+3) ≤ 576.015625 * exponent (n+2)^6 := by
      apply (allMass_succ (n+2)).trans
      have ht := tailFactor_le (exponent_pos (n+2)) 6
      norm_num [Nat.factorial] at ht
      linarith only [ht]
    refine (mul_le_mul_of_nonneg_left h (scaleCost_pos _).le).trans ?_
    rw [mul_left_comm,scales_geometric,← mul_assoc]
    gcongr
    norm_num
  · norm_num

theorem scales_edge :
    (∑' n, ENNReal.ofReal (scaleCost n) * ENNReal.ofReal (edgeMass n)) ≤
      ENNReal.ofReal 1.7 := by
  apply scales_total (A:=1.27) (B:=0.283) (C:=0.096) (T:=0.023) edgeMass_nonneg
  · norm_num [edgeMass,earlyBound,lateBound]
  · norm_num [edgeMass,earlyBound,lateBound,edgeFactor,scaleCost]
  · norm_num [edgeMass,earlyBound,lateBound,edgeFactor,scaleCost]
  · intro n
    have h : edgeMass (n+3) = (2.26*2.21^6)*exponent (n+2)^6 := by
      rw [edgeMass,earlyBound,lateBound,edgeFactor]
      ring
    rw [h,mul_left_comm,scales_geometric,← mul_assoc]
    gcongr
    norm_num
  · norm_num

end StrictPolya.Residual
end
end

/-! ## Normalized real Gaussian law and its reweighting by determinant failures -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set
variable {x y u v a b c : ℝ}


def gaussLaw : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (gaussDensity x)

theorem gaussLaw_apply (s : Set ℝ) :
    gaussLaw s = ENNReal.ofReal (∫ x in s, gaussDensity x) := by
  rw [gaussLaw,withDensity_apply',ofReal_integral_eq_lintegral_ofReal
    gaussDensity_integrable.integrableOn (Eventually.of_forall fun x => (gaussDensity_pos x).le)]

instance gaussLaw_prob : IsProbabilityMeasure gaussLaw where
  measure_univ := by rw [gaussLaw_apply,Measure.restrict_univ,gaussDensity_integral,
    ENNReal.ofReal_one]

theorem gaussLaw_fail (n : ℕ) (v x : ℝ) :
    gaussLaw (failureSet n v x) ≤ ENNReal.ofReal (failRoot n x) := by
  rw [gaussLaw_apply]
  exact ENNReal.ofReal_le_ofReal (failureSet_mass _ _ _)

def failureLaw (n : ℕ) := gaussLaw.withDensity fun x => ENNReal.ofReal (failBound n x)

theorem failureLaw_apply (n : ℕ) (s : Set ℝ) :
    failureLaw n s = ∫⁻ x in s, ENNReal.ofReal (gaussDensity x * failBound n x) := by
  rw [failureLaw,gaussLaw,← withDensity_mul _
    gaussDensity_continuous.measurable.ennreal_ofReal
    (failBound_cont n).measurable.ennreal_ofReal,withDensity_apply']
  simp_rw [Pi.mul_apply,ENNReal.ofReal_mul (gaussDensity_pos _).le]

theorem failureLaw_univ (n : ℕ) : failureLaw n univ = ENNReal.ofReal (allMass n) := by
  rw [failureLaw_apply,Measure.restrict_univ,allMass,ofReal_integral_eq_lintegral_ofReal
    (failDensity_int n) (Eventually.of_forall fun x =>
      mul_nonneg (gaussDensity_pos x).le (failBound_nonneg n x))]

theorem weighted_gauss (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (failBound n x) ∂gaussLaw) = ENNReal.ofReal (allMass n) := by
  rw [← failureLaw_univ,failureLaw,withDensity_apply',Measure.restrict_univ]

def absRange (z a h : ℝ) : Set ℝ := {x : ℝ | |x-z| ∈ Icc a (a+h)}

theorem absRange_volume (z a h : ℝ) (hh : 0 ≤ h) :
    volume (absRange z a h) ≤ ENNReal.ofReal (2*h) := by
  have hs : absRange z a h ⊆ Icc (a+z) (a+z+h) ∪ Icc (z-a-h) (z-a) := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := hx
    rcases le_total z x with hz|hz
    · rw [abs_of_nonneg (sub_nonneg.mpr hz)] at h₁ h₂
      exact Or.inl ⟨by linarith,by linarith⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hz)] at h₁ h₂
    exact Or.inr ⟨by linarith,by linarith⟩
  apply (measure_mono hs).trans
  refine (measure_union_le _ _).trans_eq ?_
  rw [Real.volume_Icc,Real.volume_Icc,add_sub_cancel_left,sub_sub_cancel,
    ← ENNReal.ofReal_add hh hh,two_mul]

def edgeBound (n : ℕ) (u : Bool) := if u then lateBound n else earlyBound n

theorem edgeBound_nonneg (n : ℕ) (u : Bool) : 0 ≤ edgeBound n u := by
  cases u
  · exact earlyBound_nonneg n
  · exact lateBound_nonneg n

theorem range_mass (n : ℕ) (u : Bool) {z a h : ℝ} (hz : |z| ≤ 0.8)
    (hh : 0 ≤ h) (ha : u = true → 2.25 ≤ a) :
    failureLaw n (absRange z a h) ≤ ENNReal.ofReal (2*h*edgeBound n u) := by
  rw [failureLaw_apply]
  refine le_trans (lintegral_mono_ae (g:=fun _ => ENNReal.ofReal (edgeBound n u)) ?_) ?_
  · filter_upwards [ae_restrict_mem (show MeasurableSet (absRange z a h) from
      measurableSet_Icc.preimage (show Measurable (fun x : ℝ => |x-z|) by fun_prop))] with x hx
    apply ENNReal.ofReal_le_ofReal
    cases u
    · exact density_early n x
    · exact density_late n (by linarith only [hx.1,ha rfl,hz,abs_sub x z])
  · rw [setLIntegral_const,ENNReal.ofReal_mul (by positivity),mul_comm]
    exact mul_le_mul_left (absRange_volume z a h hh) _

end StrictPolya.Residual
end
end

/-! ## Costs of active transitions and omitted collars -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}

variable {z q : ℝ}

theorem active_mass (n j : ℕ) (hz : |z| ≤ 0.8) :
    failureLaw n {x | activeMid j (x-z)} ≤ ENNReal.ofReal (0.1184*edgeMass n) := by
  let s (u : Bool) := absRange z (rampStart j u-shortRadius) 0.1184
  have hs : {x | activeMid j (x-z)} = ⋃ u, s u := by
    simp only [activeMid,ofPred_exists,s,absRange]
    congr 1
    ext u
    rw [show rampStart j u-shortRadius+0.1184 = rampStart j u+0.09+shortRadius by
      unfold shortRadius; ring]
  rw [hs]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_sum fun u _ =>
    range_mass n u hz (by norm_num : (0:ℝ) ≤ 0.1184)
      (a:=rampStart j u-shortRadius) (by rintro rfl; norm_num [rampStart,shortRadius])).trans_eq ?_
  rw [Fintype.sum_bool,← ENNReal.ofReal_add
    (mul_nonneg (by norm_num) (edgeBound_nonneg n true))
    (mul_nonneg (by norm_num) (edgeBound_nonneg n false))]
  congr 1
  simp only [edgeMass,edgeBound,ite_true,Bool.false_eq_true,ite_false]
  ring

private theorem strip_high (j : ℕ) (e : Bool) (b : Fin 3)
    (hq : 0 ≤ q) (hq' : q ≤ 0.0165) : 2.25 ≤ stripStart j true e b q := by
  unfold stripStart rampStart
  simp only [ite_true]
  have h : max 0 (q-0.01475) ≤ 0.0165 := max_le (by norm_num) (by linarith)
  split_ifs <;> linarith

private theorem sum_constant_le {ι : Type} [Fintype ι] {f : ι → ℝ≥0∞} {a : ℝ}
    (h : ∀ i, f i ≤ ENNReal.ofReal a) :
    (∑ i, f i) ≤ ENNReal.ofReal (Fintype.card ι * a) := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,← ENNReal.ofReal_nsmul,nsmul_eq_mul]

theorem strip_mass (n j : ℕ) (hz : |z| ≤ 0.8) (hq : 0 ≤ q) (hq' : q ≤ 0.0165) :
    failureLaw n {x | omittedMid j (x-z) q} ≤
      ENNReal.ofReal (6*max 0 (q-0.01475)*edgeMass n) := by
  let s (u : Bool) (p : Bool × Fin 3) :=
    absRange z (stripStart j u p.1 p.2 q) (max 0 (q-0.01475))
  have hs : {x | omittedMid j (x-z) q} ⊆ ⋃ u, ⋃ p, s u p := by
    rintro x ⟨_,u,e,b,h⟩
    exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨(e,b),h⟩⟩
  have hu (u : Bool) : failureLaw n (⋃ p, s u p) ≤
      ENNReal.ofReal (6 * (2 * max 0 (q-0.01475) * edgeBound n u)) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    have h := sum_constant_le (ι:=Bool × Fin 3) (fun p =>
      range_mass n u hz (le_max_left 0 (q-0.01475))
        (a:=stripStart j u p.1 p.2 q) (by rintro rfl;exact strip_high j p.1 p.2 hq hq'))
    simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_ofNat,
      Nat.cast_mul,show (2:ℝ)*3=6 by norm_num] using h
  refine (measure_mono hs).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun u _ => hu u).trans_eq ?_))
  have hp (u : Bool) : 0 ≤ 6 * (2 * max 0 (q-0.01475) * edgeBound n u) := by
    have := edgeBound_nonneg n u
    positivity
  rw [Fintype.sum_bool,← ENNReal.ofReal_add (hp true) (hp false)]
  congr 1
  simp only [edgeMass,edgeBound,ite_true,Bool.false_eq_true,ite_false]
  ring

end StrictPolya.Residual
end
end

/-! ## Averaged transition and strip errors for a single displaced axis -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}

def localPrice (q : ℝ) :=
  (0.1184 * 18 * turnRate^2) * (max 0 (q-shortRadius))^2 +
    (6 * 2.2 * (turnRate*0.0165)^2) * max 0 (q-0.01475)

theorem localPrice_nonneg (q : ℝ) : 0 ≤ localPrice q := by unfold localPrice; positivity

theorem localPrice_mono : Monotone localPrice := by
  intro x y h
  unfold localPrice
  gcongr

theorem localPrice_cont : Continuous localPrice := by unfold localPrice;fun_prop

def localTest (j : ℕ) (z q x : ℝ) :=
  if q ≤ 0.0165 then ENNReal.ofReal (localError j (x-z) q) else 0

@[fun_prop] theorem localTest_meas {α : Type*} [MeasurableSpace α] (j : ℕ)
    {z q x : α → ℝ} (hz : Measurable z) (hq : Measurable q) (hx : Measurable x) :
    Measurable fun a => localTest j (z a) (q a) (x a) :=
  Measurable.ite (measurableSet_le hq measurable_const)
    ((localError_measurable j).comp ((hx.sub hz).prodMk hq)).ennreal_ofReal measurable_const

theorem localTest_mean (n j : ℕ) {z q : ℝ} (hz : |z| ≤ 0.8) (hq : 0 ≤ q) :
    (∫⁻ x, ENNReal.ofReal (failBound n x) * localTest j z q x ∂gaussLaw) ≤
      ENNReal.ofReal (edgeMass n) * ENNReal.ofReal (localPrice q) := by
  have hm := localTest_meas j (measurable_const (a:=z)) (measurable_const (a:=q))
    (measurable_id (α:=ℝ))
  have he : (∫⁻ x, localTest j z q x ∂failureLaw n) =
      ∫⁻ x, ENNReal.ofReal (failBound n x) * localTest j z q x ∂gaussLaw :=
    lintegral_withDensity_eq_lintegral_mul _ (failBound_cont n).measurable.ennreal_ofReal hm
  rw [← he]
  by_cases hq' : q ≤ 0.0165
  · let A := 18*turnRate^2*(max 0 (q-shortRadius))^2
    let B := 2.2*(turnRate*0.0165)^2
    let S := {x | activeMid j (x-z)}
    let T := {x | omittedMid j (x-z) q}
    have hS : MeasurableSet S := (activeMid_measurable j).preimage
      (show Measurable (fun x : ℝ => x-z) by fun_prop)
    have hT : MeasurableSet T := (omittedMid_measurable j).preimage
      (show Measurable (fun x : ℝ => (x-z,q)) by fun_prop)
    have hA : 0 ≤ A := by unfold A; positivity
    have hB : 0 ≤ B := by unfold B; positivity
    have h (x : ℝ) : localTest j z q x =
        S.indicator (fun _ => ENNReal.ofReal A) x +
        T.indicator (fun _ => ENNReal.ofReal B) x := by
      simp only [localTest,ite_eq_left hq',localError,S,T,Set.indicator,mem_ofPred_eq,A,B]
      split_ifs <;> simp [ENNReal.ofReal_add hA hB,A,B]
    simp_rw [h]
    rw [lintegral_add_left (measurable_const.indicator hS),lintegral_indicator_const hS,
      lintegral_indicator_const hT]
    refine (add_le_add (mul_le_mul_right (active_mass n j hz) _)
      (mul_le_mul_right (strip_mass n j hz hq hq') _)).trans_eq ?_
    have hE := edgeMass_nonneg n
    rw [← ENNReal.ofReal_mul hA,← ENNReal.ofReal_mul hB,← ENNReal.ofReal_add
      (by positivity) (by positivity),← ENNReal.ofReal_mul hE]
    unfold A B localPrice
    congr 1
    ring
  simp [localTest,hq']

end StrictPolya.Residual
end
end

/-! ## Uniform exponential compensation for Gaussian tails -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set Rows
open scoped Classical
variable {x L B P s : ℝ} {j : ℕ}


def heatDrop (L : ℝ) := 1-exp (-(L^2/4))
def heatRatio (L : ℝ) := exp (-(L^2/4))/heatDrop L
def balance (L B : ℝ) := L^2/(2*B)

theorem heatDrop_pos (hL : 0 < L) : 0 < heatDrop L :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))

theorem heatRatio_pos (hL : 0 < L) : 0 < heatRatio L :=
  div_pos (exp_pos _) (heatDrop_pos hL)

theorem balance_pos (hL : 0 < L) (hB : 0 < B) : 0 < balance L B := by
  unfold balance; positivity

theorem inverse_drop (hL : 0 < L) :
    (heatDrop L)⁻¹ ≤ 1+4/L^2 := by
  rw [inv_le_iff_one_le_mul₀ (heatDrop_pos hL),heatDrop,exp_neg]
  have he := add_one_le_exp (L^2/4)
  field_simp
  linarith only [he]

private theorem cosh_quadratic (x : ℝ) : x^2 ≤ 2*cosh x - 2 := by
  have hs (y : ℝ) (hy : 0 ≤ y) : y ≤ sinh y := by
    have h : MonotoneOn (fun a => sinh a - a) (Icc 0 y) :=
      inc_Icc_of_deriv (by fun_prop) (fun a _ =>
        (hasDerivAt_sinh a).sub (hasDerivAt_id' a)) (fun a _ => sub_nonneg.mpr (one_le_cosh _))
    simpa using h (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
  have h : (x/2)^2 ≤ sinh (x/2)^2 := by
    rcases le_total 0 (x/2) with h|h
    · exact pow_le_pow_left₀ h (hs _ h) 2
    simpa using pow_le_pow_left₀ (neg_nonneg.mpr h) (hs _ (neg_nonneg.mpr h)) 2
  rw [show cosh x = cosh (2*(x/2)) by congr 1;ring,cosh_two_mul,cosh_sq]
  linarith

private theorem compensation (hL : 0 < L) (hB : 100 ≤ B) {a : ℝ} (ha : |a| ≤ 3) :
    exp (-(L^2/4))*exp (-((B/L)^2))*exp (a*log (balance L B)) ≤ 1.055*exp (-B) := by
  have hB₀ : 0 < B := by linarith
  have ht := balance_pos hL hB₀
  let t := balance L B
  have hlog := cosh_quadratic (log t)
  rw [cosh_eq,exp_neg,exp_log ht] at hlog
  have hid : L^2/4 + (B/L)^2 = B + B/2*(t+t⁻¹-2) := by
    unfold t balance
    field_simp
    ring
  have h₁ : 50*(log t)^2 ≤ B/2*(t+t⁻¹-2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hlog hB₀.le,
      mul_le_mul_of_nonneg_right hB (sq_nonneg (log t))]
  have h₂ : a * log t ≤ 3 * |log t| :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _)))
  have h₃ : -(L^2/4) + -((B/L)^2) + a*log t ≤ 0.05 + -B := by
    nlinarith only [h₁,h₂,hid,sq_nonneg (|log t|-0.03),sq_abs (log t)]
  rw [← exp_add,← exp_add]
  refine (exp_le_exp.mpr h₃).trans ?_
  rw [exp_add]
  exact mul_le_mul_of_nonneg_right
    ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
      (by norm_num)) (exp_pos _).le

theorem ratio_balance (hL : 0 < L) (hB : 100 ≤ B) (hj : j ≤ 3) :
    heatRatio L * exp (-((B/L)^2)) * balance L B ^ j ≤ 1.08*exp (-B) := by
  have hB₀ : 0 < B := by linarith
  have ht := balance_pos hL hB₀
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  have hj₀ : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have h₁ := compensation hL hB (a:=(j:ℝ)) (by rw [abs_of_nonneg hj₀];exact hj')
  have h₂ := compensation hL hB (a:=(j:ℝ)-1) (by rw [abs_le];constructor <;> linarith)
  rw [exp_natCast_mul,exp_log ht] at h₁
  rw [sub_mul,one_mul,exp_sub,exp_natCast_mul,exp_log ht] at h₂
  let A := exp (-(L^2/4))*exp (-((B/L)^2))*balance L B ^ j
  have h₃ : 4/L^2*A ≤ 0.02*(1.055*exp (-B)) := by
    calc
      _ = (2/B)*(exp (-(L^2/4))*exp (-((B/L)^2))*
          (balance L B ^ j/balance L B)) := by
        unfold A
        field_simp
        unfold balance
        field_simp
        norm_num
      _ ≤ _ := mul_le_mul ((div_le_iff₀ hB₀).mpr (by linarith)) h₂ (by positivity) (by norm_num)
  rw [heatRatio,div_eq_mul_inv,mul_comm (exp _) _,mul_assoc,mul_assoc]
  change (heatDrop L)⁻¹ * _ ≤ _
  rw [← mul_assoc (exp _) (exp _) _]
  refine (mul_le_mul_of_nonneg_right (inverse_drop hL) (by positivity)).trans ?_
  have hA : A ≤ 1.055*exp (-B) := h₁
  change (1+4/L^2)*A ≤ _
  nlinarith only [hA,h₃,exp_pos (-B)]

end StrictPolya.Residual
end
end

/-! ## One- and two-coordinate Gaussian tail factors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set Rows
open scoped Classical
variable {x L B P s : ℝ} {j : ℕ}


def mills (L B : ℝ) := exp (-((B/L)^2)) * (L/B/√π)

theorem mills_pos (hL : 0 < L) (hB : 0 < B) : 0 < mills L B := by
  unfold mills; positivity

private theorem mills_linear (hL : 0 < L) (hB : 100 ≤ B) :
    L/B/√π ≤ 0.04*(1+balance L B) := by
  have hB₀ : 0 < B := by linarith
  have ht := balance_pos hL hB₀
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,div_pow,sq_sqrt pi_pos.le]
  calc
    _ = (2/B/π)*balance L B := by unfold balance;field_simp
    _ ≤ 0.0064 * balance L B := by
      apply mul_le_mul_of_nonneg_right _ ht.le
      rw [div_le_iff₀ pi_pos,div_le_iff₀ hB₀]
      nlinarith only [mul_le_mul pi_gt_d2.le hB (by norm_num) pi_pos.le]
    _ ≤ _ := by nlinarith only [sq_nonneg (balance L B-1)]

theorem mills_one (hL : 0 < L) (hB : 100 ≤ B) (hj : j ≤ 2) :
    heatRatio L * mills L B * balance L B ^ j ≤ 0.09*exp (-B) := by
  have ht := balance_pos hL (show 0 < B by linarith)
  have h := heatRatio_pos hL
  unfold mills
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mills_linear hL hB) (exp_pos _).le) h.le) (by positivity)) ?_
  have h₁ := ratio_balance hL hB (j:=j) (by omega)
  have h₂ := ratio_balance hL hB (j:=j+1) (by omega)
  rw [pow_succ _ j] at h₂
  linarith only [h₁,h₂,exp_pos (-B)]

theorem mills_zero (hL : 0 < L) (hB : 100 ≤ B) :
    heatRatio L * mills L B ≤ 0.09*exp (-B) := by
  simpa only [pow_zero,mul_one] using mills_one hL hB (j:=0) (by decide)

theorem double_ge (hB : 100 ≤ B) : 100 ≤ √2*B := by
  have h : (1:ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  exact hB.trans (le_mul_of_one_le_left (by linarith) h)

theorem mills_pair_eq (hL : 0 < L) (hB : 0 < B) :
    mills L B ^ 2 = exp (-((√2*B/L)^2)) * (4/(√2*B)/π) * balance L (√2*B) := by
  unfold mills balance
  rw [mul_pow,← exp_natCast_mul,div_pow (√2*B),mul_pow (√2),sq_sqrt (by norm_num),
    div_pow (L/B),sq_sqrt pi_pos.le,div_pow]
  rw [show (↑(2:ℕ):ℝ) * -(B^2/L^2) = -(2*B^2/L^2) by norm_num; ring]
  rw [div_pow]
  field_simp
  ring_nf
  rw [sq_sqrt (by norm_num)]
  norm_num

theorem mills_pair (hL : 0 < L) (hB : 100 ≤ B) (hj : j ≤ 2) :
    heatRatio L * mills L B ^ 2 * balance L (√2*B) ^ j ≤ 0.015*exp (-(√2*B)) := by
  have hB₀ : 0 < B := by linarith
  have h := double_ge hB
  have ht := balance_pos hL (show 0 < √2*B by linarith)
  have h₁ : 4/(√2*B)/π ≤ (0.013:ℝ) := by
    rw [div_le_iff₀ pi_pos,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul pi_gt_d2.le h (by norm_num) pi_pos.le]
  have h₂ := ratio_balance hL h (j:=j+1) (by omega)
  rw [mills_pair_eq hL hB₀]
  rw [pow_succ _ j] at h₂
  have hh := heatRatio_pos hL
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by norm_num)
  linarith only [h₃,exp_pos (-(√2*B))]

end StrictPolya.Residual
end
end

/-! ## Tail Moment -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set Rows
open scoped Classical
variable {x L B P s : ℝ} {j : ℕ}


def tailMoment (j : ℕ) (s q : ℝ) := if s ≤ |q| then (|q|-s)^j else 0

theorem tailMoment_nonneg (j : ℕ) (s q : ℝ) : 0 ≤ tailMoment j s q := by
  unfold tailMoment
  split
  · exact pow_nonneg (sub_nonneg.mpr ‹_›) j
  · exact le_rfl

theorem tailMoment_meas (j : ℕ) (s : ℝ) : Measurable (tailMoment j s) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id.abs)
    (by fun_prop) measurable_const

theorem tailMoment_eq {j : ℕ} (hj : 0 < j) (s q : ℝ) :
    tailMoment j s q = (max 0 (|q|-s))^j := by
  unfold tailMoment
  split
  · rw [max_eq_right (sub_nonneg.mpr ‹_›)]
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge ‹_›)),zero_pow hj.ne']

private def tangentDensity (j : ℕ) (a t : ℝ) :=
  (Ici a).indicator (fun x => exp (-a^2)/√π * t^j * ((x-a)^j * exp (-(2*a*(x-a)))))

private theorem exp_moment {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (∫ x in Ioi a, (x-a)^j * exp (-(2*a*(x-a)))) =
      (1/(2*a))^(j+1)*j.factorial := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a:=(j:ℝ)+1) (r:=2*a)
    (by positivity) (by positivity)
  rw [add_sub_cancel_right,Gamma_nat_eq_factorial,← Nat.cast_succ] at h
  simp_rw [Real.rpow_natCast] at h
  have he := setIntegral_add_right (μ:=volume)
    (fun x => x^j * exp (-(2*a*x))) (-a) (measurableSet_Ioi (a:=0))
  rw [preimage_add_const_Ioi,zero_sub,neg_neg] at he
  simpa only [sub_eq_add_neg] using he.trans h

private theorem tangent_integral {a t : ℝ} (ha : 0 < a) (j : ℕ) :
    (∫ x, tangentDensity j a t |x|) =
      exp (-a^2)*(1/a/√π) * j.factorial * (t/(2*a))^j := by
  rw [integral_comp_abs (f:=tangentDensity j a t),tangentDensity,
    setIntegral_indicator measurableSet_Ici,
    inter_eq_self_of_subset_right (show Ici a ⊆ Ioi 0 from fun _ h => ha.trans_le h),
    integral_Ici_eq_integral_Ioi,integral_const_mul,exp_moment ha,pow_succ,div_pow,one_pow,div_pow]
  field_simp
  ring

private theorem tangent_le {a t : ℝ} (_ha : 0 < a) (ht : 0 < t) (j : ℕ) (x : ℝ) :
    gaussDensity x * tailMoment j (a*t) (t*x) ≤ tangentDensity j a t |x| := by
  unfold tangentDensity tailMoment
  rw [abs_mul,abs_of_pos ht,mul_comm a t]
  simp only [mul_le_mul_iff_right₀ ht]
  by_cases hx : a ≤ |x|
  · rw [ite_eq_left hx,Set.indicator_of_mem (show |x| ∈ Ici a from hx),← mul_sub,mul_pow]
    have he : exp (-x^2) ≤ exp (-a^2)*exp (-(2*a*(|x|-a))) := by
      rw [← exp_add,exp_le_exp]
      nlinarith only [sq_nonneg (|x|-a),sq_abs x]
    rw [gaussDensity]
    refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he
      (sqrt_nonneg _)) (mul_nonneg (pow_nonneg ht.le _) (pow_nonneg
        (sub_nonneg.mpr hx) _))) ?_
    exact le_of_eq (by ring)
  rw [ite_eq_right hx,Set.indicator_of_notMem (show |x| ∉ Ici a from hx),mul_zero]

theorem gauss_tail {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (j : ℕ) :
    (∫⁻ x, ENNReal.ofReal (tailMoment j (a*t) (t*x)) ∂gaussLaw) ≤
      ENNReal.ofReal (exp (-a^2)*(1/a/√π) * j.factorial * (t/(2*a))^j) := by
  have hm : Measurable (fun x => ENNReal.ofReal (tailMoment j (a*t) (t*x))) :=
    ((tailMoment_meas _ _).comp (measurable_const.mul measurable_id)).ennreal_ofReal
  have he := tangent_integral (t:=t) ha j
  have hi : Integrable (fun x => tangentDensity j a t |x|) := by
    by_contra h
    rw [integral_undef h] at he
    exact (show 0 < exp (-a^2)*(1/a/√π) * j.factorial * (t/(2*a))^j by positivity).ne he
  have hn (x : ℝ) : 0 ≤ tangentDensity j a t |x| :=
    (mul_nonneg (gaussDensity_pos x).le (tailMoment_nonneg _ _ _)).trans (tangent_le ha ht j x)
  rw [← he,ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),gaussLaw,
    lintegral_withDensity_eq_lintegral_mul _ gaussDensity_continuous.measurable.ennreal_ofReal hm]
  refine lintegral_mono fun x => ?_
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (gaussDensity_pos x).le]
  exact ENNReal.ofReal_le_ofReal (tangent_le ha ht j x)

end StrictPolya.Residual
end
end
