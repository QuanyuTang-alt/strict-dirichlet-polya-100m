/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Residual.Midpoint
public import StrictPolya.Residual.PrefixCost
public import StrictPolya.Residual.TailMoment
public import StrictPolya.Rows.FieldBand
import Mathlib.Tactic

/-! # The combined Gaussian angular bound -/

/-! ## Geometric decay after discarding the determinant coordinates -/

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
open StrictPolya.Random (Sample realized law Main mainLaw Triples)
variable {hd : 100000000 ≤ d}

attribute [local irreducible] necessary missCost prior heads partners tested


def lead := (14:ℝ)/15
def continuation := (5:ℝ)/6

theorem lead_pos : 0 < lead := by norm_num [lead]
theorem continuation_pos : 0 < continuation := by norm_num [continuation]

theorem weight_sq_lower (k : Key) : (0.93^2)^k.val ≤ weight k ^ 2 := by
  rw [← pow_mul,mul_comm (2:ℕ),pow_mul]
  exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) _

theorem weight_sq_floor (k : Key) : (1/1500)^2 ≤ weight k ^ 2 :=
  pow_le_pow_left₀ (by norm_num) (le_max_right _ _) 2

theorem rate_floor (k : Key) (m : ℕ) :
    rate k m ≤ 1500^2 * (0.805:ℝ)^(prior k m).card := by
  rw [rate]
  refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) (weight_sq_floor k)).trans_eq ?_
  ring

theorem rate_all (k : Key) : rate k 0 ≤ 1500^2 := by
  exact (rate_floor k 0).trans (mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num)))

theorem rate_late (k : Key) : rate k 70 ≤ 1500^2*0.000006 := by
  refine (rate_floor k 70).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have h : 57 ≤ (prior k 70).card := by have := prior_card k (m:=70) (by decide);omega
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans (by norm_num)

private theorem large_power {m : ℕ} (hm : 140 ≤ m) :
    1500^2 * (0.805:ℝ)^m ≤ lead^m * 0.805^13 := by
  have h : 1500^2 * (0.8625:ℝ)^m ≤ 0.805^13 := by
    have h₀ : (0.8625:ℝ)^140 ≤ (1/4)^14 := by
      rw [show 140 = 10*14 by rfl,pow_mul]
      gcongr
      norm_num
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one (by norm_num)
      (by norm_num) hm).trans h₀) (by norm_num)).trans (by norm_num)
  have he : (0.805:ℝ)^m = lead^m * 0.8625^m := by rw [← mul_pow];norm_num [lead]
  rw [he,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (pow_pos lead_pos _).le

theorem rate_initial (k : Key) : rate k k ≤ lead^k.val := by
  by_cases hk : k.val < 1488
  · rw [rate,prior_first k hk,heads_card k.isLt.le,div_le_iff₀ (pow_pos (weight_pos _) _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_sq_lower k) (pow_pos lead_pos _).le)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [lead]) _
  have h := prior_card k k.isLt.le
  refine (rate_floor _ _).trans ?_
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 0.805^13)
  rw [mul_assoc,← pow_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    (by norm_num)).trans (large_power (by omega))

theorem rate_step (k : Key) (a : ℕ) (ha : k.val+14+a ≤ 1500) :
    rate k (k.val+14+a) ≤ lead^k.val * continuation^(a+1) := by
  let m := k.val+14+a
  have h : k.val+(a+1) ≤ (prior k m).card := by have := prior_card k ha;unfold m;omega
  rw [rate,div_le_iff₀ (pow_pos (weight_pos _) _),mul_right_comm]
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans ?_
  rw [pow_add]
  apply mul_le_mul _ _ (by positivity) (mul_nonneg (pow_pos lead_pos _).le (sq_nonneg _))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_sq_lower k) (pow_pos lead_pos _).le)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [lead]) _
  exact pow_le_pow_left₀ (by norm_num) (by norm_num [continuation]) _

end StrictPolya.Residual
end
end

/-! ## Two geometric moment sums by finite telescoping -/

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
open StrictPolya.Random (Sample realized law Main mainLaw Triples)
variable {hd : 100000000 ≤ d}

attribute [local irreducible] necessary missCost prior heads partners tested
attribute [local irreducible] scaleSum
attribute [local irreducible] remaining magnitude


/-- Upper bound on the scaled conditional square of an unselected component
at the threshold for a nonlocal single displacement. -/
def singleSquare := (0.00000234:ℝ)

def prefixMean (m : ℕ) :=
  coefficient m * (4*shortRadius^2 + (m:ℝ)*singleSquare)

def addedMean (m : ℕ) := 8*turnRate^2 * (4*shortRadius^2 + (m:ℝ)*singleSquare) +
    coefficient (m+1)*singleSquare

theorem singleSquare_pos : 0 < singleSquare := by norm_num [singleSquare]

theorem prefixMean_nonneg (m : ℕ) : 0 ≤ prefixMean m := by
  have := singleSquare_pos
  exact mul_nonneg (coefficient_nonneg m) (by positivity)

theorem addedMean_nonneg (m : ℕ) : 0 ≤ addedMean m := by
  have := singleSquare_pos
  exact add_nonneg (by positivity) (mul_nonneg (coefficient_nonneg _) singleSquare_pos.le)

private def further (m : ℕ) :=
  5*turnRate^2*(8*(4*shortRadius^2) + (130+8*(2*(m:ℝ)+11))*singleSquare)

private def initial (k : ℕ) :=
  15*turnRate^2*((130+8*((k:ℝ)+33))*(4*shortRadius^2) +
    (130*((k:ℝ)+33)+8*(((k:ℝ)+33)^2+240))*singleSquare)

private theorem further_step (m : ℕ) :
    continuation * (addedMean m + further (m+1)) = further m := by
  unfold continuation addedMean further coefficient
  push_cast
  ring

private theorem initial_step (k : ℕ) :
    prefixMean (k+14) + further (k+14) + lead * initial (k+1) = initial k := by
  unfold prefixMean further lead initial coefficient
  push_cast
  ring

theorem geometric_bound {a f : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : ∀ n, f n + a (n+1) ≤ a n) (m : ℕ) :
    ∑ j ∈ Finset.range m, f j ≤ a 0 := by
  have hs : ∑ j ∈ Finset.range m, f j ≤ ∑ j ∈ Finset.range m, (a j - a (j+1)) :=
    Finset.sum_le_sum fun j _ => le_sub_iff_add_le.mpr (h j)
  rw [show (∑ j ∈ Finset.range m, (a j - a (j+1))) = a 0 - a m by
    rw [← neg_sub,← Finset.sum_range_sub,← Finset.sum_neg_distrib]
    simp only [neg_sub]] at hs
  exact hs.trans (sub_le_self _ (ha _))

theorem lead_sum : ∑ k : Key, lead^k.val ≤ 15 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => lead^k)]
  have h := geometric_bound (a:=fun k => 15*lead^k) (f:=fun k => lead^k)
    (fun _ => mul_nonneg (by norm_num) (pow_pos lead_pos _).le)
    (fun k => by rw [pow_succ];unfold lead;exact le_of_eq (by ring)) 1500
  simpa using h

def singleMean (k : Key) := rate k k * prefixMean (k.val+14) +
    ∑ a ∈ Finset.range (1500-(k.val+14)), rate k (k.val+14+a) * addedMean (k.val+14+a)

private theorem singleMean_le (k : Key) :
    singleMean k ≤ lead^k.val * (prefixMean (k.val+14) + further (k.val+14)) := by
  let m := k.val+14
  have hh : (∑ a ∈ Finset.range (1500-m), continuation^(a+1) * addedMean (m+a)) ≤
      further m := by
    have hp := singleSquare_pos
    have h := geometric_bound (a:=fun a => continuation^a * further (m+a))
      (f:=fun a => continuation^(a+1)*addedMean (m+a))
      (fun a => mul_nonneg (pow_pos continuation_pos _).le (by unfold further; positivity))
      (fun a => by
        rw [← mul_add,← Nat.add_assoc,pow_succ, mul_assoc, further_step]) (1500-m)
    simpa only [pow_zero,one_mul,Nat.add_zero] using h
  rw [singleMean,mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (rate_initial k) (prefixMean_nonneg _)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (pow_pos lead_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (rate_step k a (by have := Finset.mem_range.mp ha;omega)) (addedMean_nonneg _)

theorem singleMean_total :
    (∑ k : Key, singleMean k) ≤
      15*turnRate^2*((130+8*33)*(4*shortRadius^2) + (130*33+8*1329)*singleSquare) := by
  refine (Finset.sum_le_sum fun k _ => singleMean_le k).trans ?_
  let f (k : ℕ) := lead^k*(prefixMean (k+14)+further (k+14))
  have hp := singleSquare_pos
  have h := geometric_bound (a:=fun k => lead^k * initial k) (f:=f)
    (fun k => mul_nonneg (pow_pos lead_pos _).le (by unfold initial;positivity))
    (fun k => by unfold f; rw [pow_succ,mul_assoc,← mul_add,initial_step]) 1500
  rw [← Fin.sum_univ_eq_sum_range f] at h
  refine h.trans_eq ?_
  rw [pow_zero,one_mul,initial]
  norm_num

end StrictPolya.Residual
end
end

/-! ## Numerical thresholds in the high-dimensional tail estimates -/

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


def barrier (P : ℝ) := shortRadius * P

theorem barrier_lower (hP : 7071 ≤ P) : 100.4 ≤ barrier P := by
  unfold barrier shortRadius
  linarith

theorem barrier_min (hP : 7071 ≤ P) : 100 ≤ barrier P :=
  le_trans (by norm_num) (barrier_lower hP)

theorem turnRate_upper : turnRate ≤ 17.46 := by
  rw [turnRate,div_le_iff₀ (by norm_num)];linarith [pi_lt_d4]

private theorem exp_decimal {x y r : ℝ} (m : ℕ) (hr : 0 ≤ r) (hx : (m:ℝ)+r ≤ x)
    (hy : 0 ≤ y) (h : 1 ≤ y * (2.71828^m*(1+r/32)^32)) : exp (-x) ≤ y := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hy)
  refine le_trans ?_ (exp_le_exp.mpr hx)
  rw [exp_add,show exp (m:ℝ) = exp 1 ^ m by rw [← exp_natCast_mul,mul_one]]
  have ht := one_add_div_pow_le_exp (m:=32) (x:=r) (by norm_num;linarith)
  rw [Nat.cast_ofNat] at ht
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
    ht (by positivity) (by positivity)

theorem barrier_exp (hP : 7071 ≤ P) :
    exp (-(barrier P)) ≤ 2.6*10^(-44:ℤ) := by
  exact exp_decimal 100 (r:=0.4) (by norm_num)
    (by norm_num;linarith [barrier_lower hP]) (by norm_num) (by norm_num)

theorem strip_exp (hP : 7071 ≤ P) :
    exp (-(0.01475*P)) ≤ 0.021*exp (-(barrier P)) := by
  rw [show -(0.01475*P) = -(0.01475*P-barrier P) + -(barrier P) by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (exp_decimal 3 (r:=0.88) (by norm_num)
    (by unfold barrier shortRadius;norm_num;linarith) (by norm_num) (by norm_num)) (exp_pos _).le

theorem single_exp (hP : 7071 ≤ P) :
    exp (-(0.0165*P)) ≤ 0.000000087*exp (-(barrier P)) := by
  rw [show -(0.0165*P) = -(0.0165*P-barrier P) + -(barrier P) by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (exp_decimal 16 (r:=0.26) (by norm_num)
    (by unfold barrier shortRadius;norm_num;linarith) (by norm_num) (by norm_num)) (exp_pos _).le

theorem pair_exp (hP : 7071 ≤ P) :
    exp (-(√2*barrier P)) ≤ 10^(-18:ℤ)*exp (-(barrier P)) := by
  rw [show -(√2*barrier P) = -(√2*barrier P-barrier P) + -(barrier P) by ring,exp_add]
  have h : 1.414 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  refine mul_le_mul_of_nonneg_right (exp_decimal 41 (r:=0.5) (by norm_num) ?_
    (by norm_num) (by norm_num)) (exp_pos _).le
  norm_num
  nlinarith only [h,barrier_lower hP]

theorem singleSquare_bound (hP : 7071 ≤ P) : 0.0165/P ≤ singleSquare := by
  rw [div_le_iff₀ (by linarith : 0 < P),singleSquare]
  linarith

def pairSquare := (0.00000285:ℝ)
theorem pairSquare_pos : 0 < pairSquare := by norm_num [pairSquare]

theorem pairSquare_bound (hP : 7071 ≤ P) : √2*shortRadius/P ≤ pairSquare := by
  rw [div_le_iff₀ (by linarith : 0 < P),pairSquare,shortRadius]
  have h : √2 ≤ 1.415 := sqrt_le_iff.mpr (by norm_num)
  linarith

theorem inverse_scale (hP : 7071 ≤ P) : 1/P ≤ 0.0001415 := by
  rw [div_le_iff₀ (by linarith : 0 < P)];linarith

end StrictPolya.Residual
end
end

/-! ## Positive linearity of the heat-weighted Gaussian average -/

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

variable {k i : Key} {A C D t : ℝ} {f g : Coordinates → ℝ}
attribute [local irreducible] prior heads partners tested necessary missCost scaleSum remaining magnitude


def scaled (t : ℝ) (z : Coordinates) : Coordinates := fun j => t*z j

theorem scaled_meas (t : ℝ) : Measurable (scaled t) :=
  Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)

/-- An upper bound including the heat factor and the scale of a frame coordinate. -/
structure GaussianBound (L P : ℝ) (f : Coordinates → ℝ) (C : ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ v, 0 ≤ f v
  pos : 0 ≤ C
  mean : ENNReal.ofReal (heatRatio L) *
    (∫⁻ z, ENNReal.ofReal (f (scaled (L/P) z)) ∂gaussianProduct) ≤ ENNReal.ofReal C

namespace GaussianBound

theorem scaled_measurable (h : GaussianBound L P f A) :
    Measurable (fun z => ENNReal.ofReal (f (scaled (L/P) z))) :=
  (h.meas.comp (scaled_meas _)).ennreal_ofReal

theorem direct (hL : 0 < L) (hm : Measurable f) (hn : ∀ v, 0 ≤ f v)
    (hA : 0 ≤ A) (hi : (∫⁻ z, ENNReal.ofReal (f (scaled (L/P) z)) ∂gaussianProduct) ≤
      ENNReal.ofReal A) (hC : heatRatio L * A ≤ C) : GaussianBound L P f C := by
  have hR := heatRatio_pos hL
  refine ⟨hm,hn,(mul_nonneg hR.le hA).trans hC,?_⟩
  refine le_trans (mul_le_mul_right hi _) ?_
  rw [← ENNReal.ofReal_mul hR.le]
  exact ENNReal.ofReal_le_ofReal hC

theorem le (h : GaussianBound L P f A) (hle : A ≤ C) : GaussianBound L P f C :=
  ⟨h.meas,h.nonneg,h.pos.trans hle,h.mean.trans (ENNReal.ofReal_le_ofReal hle)⟩

theorem congr (h : GaussianBound L P f A) (he : ∀ v, f v = g v) : GaussianBound L P g A :=
  funext he ▸ h

theorem add (hf : GaussianBound L P f A) (hg : GaussianBound L P g B) :
    GaussianBound L P (fun v => f v + g v) (A+B) := by
  refine ⟨hf.meas.add hg.meas,fun _ => add_nonneg (hf.nonneg _) (hg.nonneg _),
    add_nonneg hf.pos hg.pos,?_⟩
  simp_rw [ENNReal.ofReal_add (hf.nonneg _) (hg.nonneg _)]
  rw [lintegral_add_left hf.scaled_measurable,mul_add,ENNReal.ofReal_add hf.pos hg.pos]
  exact add_le_add hf.mean hg.mean

theorem mul_const (h : GaussianBound L P f A) (hB : 0 ≤ B) :
    GaussianBound L P (fun v => f v * B) (A*B) := by
  refine ⟨h.meas.mul_const B,fun _ => mul_nonneg (h.nonneg _) hB,mul_nonneg h.pos hB,?_⟩
  simp_rw [ENNReal.ofReal_mul (h.nonneg _)]
  rw [lintegral_mul_const _ h.scaled_measurable,← mul_assoc,ENNReal.ofReal_mul h.pos]
  exact mul_le_mul_left h.mean _

theorem const_mul (h : GaussianBound L P f A) (hB : 0 ≤ B) :
    GaussianBound L P (fun v => B * f v) (B*A) := by
  rw [mul_comm B]
  exact (h.mul_const hB).congr fun v => mul_comm _ _

theorem sum {ι : Type} {s : Finset ι} {f : ι → Coordinates → ℝ} {C : ι → ℝ}
    (h : ∀ i ∈ s, GaussianBound L P (f i) (C i)) :
    GaussianBound L P (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨measurable_const,fun _ => le_rfl,le_rfl,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self i s)).add
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end GaussianBound

end StrictPolya.Residual
end
end

/-! ## Separating one free Gaussian coordinate -/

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

variable {k i : Key} {A C D t : ℝ} {f g : Coordinates → ℝ}
attribute [local irreducible] prior heads partners tested necessary missCost scaleSum remaining magnitude


def FreeAt (f : Coordinates → ℝ) (j : Key) :=
  ∀ (v : Coordinates) (x : ℝ), f (Function.update v j x) = f v

theorem scaled_update (t : ℝ) (j : Key) (z : Coordinates) (x : ℝ) :
    scaled t (Function.update z j x) = Function.update (scaled t z) j (t*x) := by
  ext k
  by_cases h : k = j
  · subst k; simp [scaled]
  simp [scaled,Function.update_of_ne h]

theorem gaussian_single (k : Key) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g (z k) ∂gaussianProduct) = ∫⁻ x, g x ∂gaussLaw :=
  (measurePreserving_eval (fun _ : Key => gaussLaw) k).lintegral_comp hg

theorem gaussian_free (k : Key) {f : Coordinates → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ z x, f (Function.update z k x) = f z) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, f z * g (z k) ∂gaussianProduct) =
      (∫⁻ z, f z ∂gaussianProduct) * (∫⁻ x, g x ∂gaussLaw) := by
  have hm : Measurable (fun z => f z * g (z k)) := hf.mul (hg.comp (measurable_pi_apply k))
  rw [gaussian_update k hm]
  simp_rw [h,Function.update_self,lintegral_mul_const _ hf]
  exact lintegral_const_mul _ hg

theorem gauss_square (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal ((t*x)^2) ∂gaussLaw) = ENNReal.ofReal (t^2/2) := by
  have hm : Measurable (fun x => ENNReal.ofReal ((t*x)^2)) := by fun_prop
  have he (x : ℝ) :
      ENNReal.ofReal (gaussDensity x) * ENNReal.ofReal ((t*x)^2) =
      ENNReal.ofReal (t^2) * ENNReal.ofReal (gaussDensity x*x^2) := by
    rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_mul (gaussDensity_pos _).le,
      mul_left_comm]
  rw [gaussLaw,lintegral_withDensity_eq_lintegral_mul _
    gaussDensity_continuous.measurable.ennreal_ofReal hm]
  simp_rw [Pi.mul_apply,he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← ofReal_integral_eq_lintegral_ofReal
    gaussDensity_second_integrable (Eventually.of_forall fun x =>
      mul_nonneg (gaussDensity_pos x).le (sq_nonneg x)),gaussDensity_second,
    ← ENNReal.ofReal_mul (sq_nonneg _),mul_one_div]

theorem GaussianBound.square (h : GaussianBound L P f A) (hi : FreeAt f i) :
    GaussianBound L P (fun v => f v * (v i)^2) (A*((L/P)^2/2)) := by
  refine ⟨h.meas.mul ((measurable_pi_apply i).pow_const 2),
    fun v => mul_nonneg (h.nonneg v) (sq_nonneg _),mul_nonneg h.pos (by positivity),?_⟩
  have hu (z : Coordinates) (x : ℝ) :
      ENNReal.ofReal (f (scaled (L/P) (Function.update z i x))) =
        ENNReal.ofReal (f (scaled (L/P) z)) := by rw [scaled_update,hi]
  have he := gaussian_free i h.scaled_measurable hu
    (g:=fun x => ENNReal.ofReal ((L/P*x)^2)) (by fun_prop)
  simp_rw [ENNReal.ofReal_mul (h.nonneg _)]
  rw [gauss_square] at he
  refine le_trans (mul_le_mul_right he.le _) ?_
  rw [← mul_assoc,ENNReal.ofReal_mul h.pos]
  exact mul_le_mul_left h.mean _

theorem GaussianBound.magnitude_mul (h : GaussianBound L P f A) (s : Finset Key)
    (hs : ∀ i ∈ s, FreeAt f i) :
    GaussianBound L P (fun v => f v * magnitude s v) (A*(s.card*((L/P)^2/2))) := by
  have hh := GaussianBound.sum (s:=s) (f:=fun i v => f v*(v i)^2)
    (C:=fun _ => A*((L/P)^2/2)) fun i hi => h.square (hs i hi)
  rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm] at hh
  exact hh.congr fun v => by rw [magnitude,Finset.mul_sum]

end StrictPolya.Residual
end
end

/-! ## One-component excess moments in a random Gaussian coordinate -/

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

variable {k i : Key} {A C D t : ℝ} {f g : Coordinates → ℝ}
attribute [local irreducible] prior heads partners tested necessary missCost scaleSum remaining magnitude


theorem scaled_excess (j : ℕ) (hL : 0 < L) (hP : 0 < P) (hs : 0 < s) :
    (∫⁻ x, ENNReal.ofReal (tailMoment j s (L/P*x)) ∂gaussLaw) ≤
      ENNReal.ofReal (mills L (s*P) * j.factorial * (balance L (s*P)/P)^j) := by
  have h := gauss_tail (a:=s*P/L) (t:=L/P) (by positivity) (by positivity) j
  rw [show s*P/L*(L/P) = s by field_simp,
    show L/P/(2*(s*P/L)) = balance L (s*P)/P by unfold balance;field_simp,
    one_div,inv_div] at h
  exact h

theorem large_tail (hL : 0 < L) (hP : 0 < P) (hs : 0 < s) :
    (∫⁻ x, ENNReal.ofReal (if s ≤ |L/P*x| then (1:ℝ) else 0) ∂gaussLaw) ≤
      ENNReal.ofReal (mills L (s*P)) := by
  simpa only [tailMoment,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one] using
    scaled_excess 0 hL hP hs

theorem excess_bound (k : Key) (hL : 0 < L) (hP : 0 < P) (hs : 0 < s)
    (hB : 100 ≤ s*P) (hj : 0 < j) (hj' : j ≤ 2) :
    GaussianBound L P (fun v => (max 0 (|v k|-s))^j)
      (0.09*exp (-(s*P))*j.factorial*(1/P)^j) := by
  have hm : Measurable (fun v : Coordinates => tailMoment j s (v k)) :=
    (tailMoment_meas j s).comp (measurable_pi_apply k)
  have hm' : Measurable (fun x => ENNReal.ofReal (tailMoment j s (L/P*x))) :=
    ((tailMoment_meas j s).comp (measurable_const.mul measurable_id)).ennreal_ofReal
  have hp := mills_pos hL (mul_pos hs hP)
  have ht := balance_pos hL (mul_pos hs hP)
  have h : GaussianBound L P (fun v => tailMoment j s (v k))
      (0.09 * exp (-(s*P)) * j.factorial * (1/P)^j) := by
    refine GaussianBound.direct (A:=mills L (s*P) * j.factorial * (balance L (s*P)/P)^j)
      hL hm (fun _ => tailMoment_nonneg _ _ _) (by positivity)
      ((gaussian_single k hm').trans_le (scaled_excess _ hL hP hs)) ?_
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mills_one hL hB hj') (Nat.cast_nonneg (α:=ℝ) j.factorial))
      (by positivity : 0 ≤ (1/P)^j)
    refine le_trans (le_of_eq ?_) hb
    rw [div_pow,div_pow,one_pow]
    ring
  exact h.congr fun v => tailMoment_eq hj _ _

theorem large_free {s : ℝ} (hi : i ≠ k) : FreeAt (exceeds k s) i := by
  intro v x
  simp only [exceeds,Function.update_of_ne hi.symm]

theorem large_bound (k : Key) (hL : 0 < L) (hP : 0 < P) (hs : 0 < s) :
    GaussianBound L P (exceeds k s) (heatRatio L * mills L (s*P)) := by
  have hm : Measurable (fun x => ENNReal.ofReal (if s ≤ |L/P*x| then (1:ℝ) else 0)) :=
    (Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      measurable_const measurable_const).ennreal_ofReal
  exact GaussianBound.direct hL (exceeds_meas _ _) (exceeds_nonneg _ _)
    (mills_pos hL (mul_pos hs hP)).le
    ((gaussian_single k hm).trans_le (large_tail hL hP hs)) le_rfl

end StrictPolya.Residual
end
end

/-! ## Independent selected components and unselected square moments -/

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

variable {k i : Key} {A C D t : ℝ} {f g : Coordinates → ℝ}
attribute [local irreducible] prior heads partners tested necessary missCost scaleSum remaining magnitude


theorem short_pos : 0 < shortRadius := by norm_num [shortRadius]

theorem double_free {j i k : Key} (h₁ : j ≠ k) (h₂ : j ≠ i) : FreeAt (doubleFlag k i) j := by
  intro z x
  rw [doubleFlag,doubleFlag,large_free h₁,large_free h₂]

theorem double_bound (hi : i ≠ k) (hL : 0 < L) (hP : 0 < P) :
    GaussianBound L P (doubleFlag k i) (heatRatio L * mills L (barrier P) ^ 2) := by
  let g (x : ℝ) := ENNReal.ofReal (if shortRadius ≤ |L/P*x| then (1:ℝ) else 0)
  have hg : Measurable g := (Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    measurable_const measurable_const).ennreal_ofReal
  have hk : Measurable (fun z : Coordinates => g (z k)) := hg.comp (measurable_pi_apply k)
  have hf (z : Coordinates) (x : ℝ) : g (Function.update z i x k) = g (z k) := by
    rw [Function.update_of_ne hi.symm]
  refine GaussianBound.direct hL (doubleFlag_meas _ _) (doubleFlag_nonneg _ _) (sq_nonneg _)
    ?_ le_rfl
  simp_rw [doubleFlag,ENNReal.ofReal_mul (exceeds_nonneg _ _ _)]
  change (∫⁻ z, g (z k) * g (z i) ∂gaussianProduct) ≤ _
  rw [gaussian_free i hk hf hg,gaussian_single k hg, sq,barrier,
    ENNReal.ofReal_mul (mills_pos hL (mul_pos short_pos hP)).le]
  exact mul_le_mul' (large_tail hL hP short_pos) (large_tail hL hP short_pos)

/-- Control of both the probability and the probability multiplied by the
balance parameter, needed upon adding an independent square. -/
structure Selected (L P s : ℝ) (f : Coordinates → ℝ) (A : ℝ) : Prop where
  basic : GaussianBound L P f A
  weighted : GaussianBound L P f (A / balance L (s*P))

theorem single_selected (k : Key) (hL : 0 < L) (hP : 7071 ≤ P) :
    Selected L P 0.0165 (exceeds k 0.0165) (0.09*exp (-(0.0165*P))) := by
  have h₀ : 0 < P := by linarith
  have hB : 100 ≤ 0.0165*P := by linarith
  have h := large_bound k hL h₀ (show 0 < (0.0165:ℝ) by norm_num)
  refine ⟨h.le (mills_zero hL hB), h.le ((le_div_iff₀
    (balance_pos hL (by linarith))).mpr ?_)⟩
  simpa only [pow_one] using mills_one hL hB (j:=1) (by decide)

theorem double_selected (hi : i ≠ k) (hL : 0 < L) (hP : 7071 ≤ P) :
    Selected L P (√2*shortRadius) (doubleFlag k i) (0.015*exp (-(√2*barrier P))) := by
  have h₀ : 0 < P := by linarith
  have hB := barrier_min hP
  have h := double_bound hi hL h₀
  refine ⟨h.le ?_,h.le ?_⟩
  · simpa only [pow_zero,mul_one] using mills_pair hL hB (j:=0) (by decide)
  · rw [mul_assoc (√2) shortRadius,← show barrier P = shortRadius*P from rfl]
    apply (le_div_iff₀ (balance_pos hL (by linarith [double_ge hB]))).mpr
    simpa only [pow_one] using mills_pair hL hB (j:=1) (by decide)

theorem Selected.squares (h : Selected L P s f A) (hL : 0 < L) (hP : 0 < P)
    (hs : 0 < s) {T : Finset Key} (hf : ∀ i ∈ T, FreeAt f i)
    {m : ℕ} (hm : T.card ≤ m) (hC : s/P ≤ C) :
    GaussianBound L P (fun v => f v * magnitude T v) (A*(m*C)) := by
  refine (h.weighted.magnitude_mul T hf).le ?_
  calc
    _ = A * ((T.card : ℝ)*(s/P)) := by unfold balance;field_simp
    _ ≤ _ := by have := h.basic.pos;gcongr

end StrictPolya.Residual
end
end

/-! ## The common prefix bound after averaging the remaining coordinates -/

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

variable {k i : Key} {A C D t : ℝ} {f g : Coordinates → ℝ}
attribute [local irreducible] prior heads partners tested necessary missCost scaleSum remaining magnitude


theorem Selected.prefix_mean (h : Selected L P s f A) (hL : 0 < L) (hP : 0 < P)
    (hs : 0 < s) {T : Finset Key} (hf : ∀ i ∈ T, FreeAt f i)
    {m : ℕ} (hm : T.card ≤ m) (hC : s/P ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    GaussianBound L P (fun v => f v * (B*(magnitude T v+D))) (A*(B*(D+m*C))) := by
  have hh := ((h.squares hL hP hs hf hm hC).add (h.basic.mul_const hD)).const_mul hB
  refine (hh.congr (g:=fun v => f v * (B*(magnitude T v+D))) (fun v => by ring)).le ?_
  exact le_of_eq (by ring)

theorem single_prefix_mean (k : Key) (m : ℕ) (hL : 0 < L) (hP : 7071 ≤ P) :
    GaussianBound L P (fun v => exceeds k 0.0165 v * prefixCost k m v)
      ((0.09*exp (-(0.0165*P))) * prefixMean m) :=
  (single_selected k hL hP).prefix_mean hL (by linarith) (by norm_num)
    (fun _ hi => large_free (remaining_ne hi)) (remaining_card {k} m)
    (singleSquare_bound hP) (coefficient_nonneg m) (by positivity)

theorem single_added_mean (k : Key) {m : ℕ} (hm : m < 1500) (hL : 0 < L) (hP : 7071 ≤ P) :
    GaussianBound L P (fun v => exceeds k 0.0165 v * addedCost k m v)
      ((0.09*exp (-(0.0165*P))) * addedMean m) := by
  have h := single_selected k hL hP
  have h₁ := h.prefix_mean hL (by linarith) (by norm_num)
    (fun _ hi => large_free (remaining_ne hi)) (remaining_card {k} m)
    (singleSquare_bound hP) (B:=8*turnRate^2) (D:=4*shortRadius^2)
    (by positivity) (by positivity)
  have h₂ := h.squares hL (by linarith) (by norm_num)
    (fun i hi => large_free (remaining_ne (added_subset k m hi)))
    (added_card k hm) (singleSquare_bound hP)
  have h₃ := h₁.add (h₂.const_mul (coefficient_nonneg (m+1)))
  refine (h₃.congr (g:=fun v => exceeds k 0.0165 v * addedCost k m v) ?_).le ?_
  · intro v
    unfold addedCost
    ring
  · rw [addedMean,Nat.cast_one]
    exact le_of_eq (by ring)

def pairMean (m : ℕ) := coefficient m * (8*shortRadius^2 + (m:ℝ)*pairSquare)

theorem pairMean_nonneg (m : ℕ) : 0 ≤ pairMean m := by
  have := pairSquare_pos
  exact mul_nonneg (coefficient_nonneg m) (by positivity)

theorem remaining_pair_free {m : ℕ} {j : Key} (hj : j ∈ remaining {k,i} m) :
    FreeAt (doubleFlag k i) j := by
  unfold remaining at hj
  have h := (Finset.mem_sdiff.mp hj).2
  rw [Finset.mem_insert,Finset.mem_singleton,not_or] at h
  exact double_free h.1 h.2

theorem pair_prefix_mean (h : i ≠ k) (m : ℕ) (hL : 0 < L) (hP : 7071 ≤ P) :
    GaussianBound L P (fun v => doubleFlag k i v * pairPrefix k i m v)
      ((0.015*exp (-(√2*barrier P))) * pairMean m) :=
  (double_selected h hL hP).prefix_mean hL (by linarith)
    (mul_pos (by positivity) short_pos) (fun _ hi => remaining_pair_free hi)
    (remaining_card {k,i} m) (pairSquare_bound hP) (coefficient_nonneg m) (by positivity)

end StrictPolya.Residual
end
end

/-! ## Adding angular costs after the common exponential factor -/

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

variable {k i : Key} {A C D t : ℝ} {f g : Coordinates → ℝ}
attribute [local irreducible] prior heads partners tested necessary missCost scaleSum remaining magnitude


def AngularBound (L P : ℝ) (E : AngularEstimate) (C : ℝ) :=
  GaussianBound L P (fun v => E.cost (L,v)) (C*exp (-(barrier P)))

namespace AngularBound

variable {E F : AngularEstimate}

theorem le (h : AngularBound L P E A) (hle : A ≤ B) : AngularBound L P E B :=
  GaussianBound.le h (mul_le_mul_of_nonneg_right hle (exp_pos _).le)

theorem add (h : AngularBound L P E A) (h' : AngularBound L P F B) :
    AngularBound L P (E.add F) (A+B) := by
  rw [AngularBound,add_mul]
  exact GaussianBound.add h h'

theorem sum {ι : Type} {s : Finset ι} {F : ι → AngularEstimate} {A : ι → ℝ}
    (h : ∀ i ∈ s, AngularBound L P (F i) (A i)) :
    AngularBound L P (AngularEstimate.sum s F) (∑ i ∈ s, A i) := by
  rw [AngularBound,Finset.sum_mul]
  exact GaussianBound.sum (f:=fun i v => (F i).cost (L,v)) h

theorem singleton {u : Bool} {m : ℕ} {k : Key} (h :
    GaussianBound L P (payoutPrice u k) (A*exp (-(barrier P)))) :
    AngularBound L P (AngularEstimate.basic u k m) (1.7*rate k m*A) := by
  rw [AngularBound,mul_assoc]
  exact h.const_mul (mul_nonneg (by norm_num) (rate_pos _ _).le)

theorem multiple {f : AngularPoint → ℝ} {a b c} (k : Key) (m : ℕ)
    (h : GaussianBound L P (fun v => f (L,v)) (A*exp (-(barrier P)))) :
    AngularBound L P ((AngularEstimate.basic false k m).weighted f a b c)
      (1.7*rate k m*A) := by
  have he (v : Coordinates) : scaleBudget false k m v = 1.7*rate k m := by
    simp [scaleBudget,payoutPrice]
  rw [AngularBound,mul_assoc]
  refine (h.const_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.7) (rate_pos k m).le)).congr ?_
  intro v
  change _ = scaleBudget false k m v * f (L,v)
  rw [he]

end AngularBound

theorem localPrice_bound (k : Key) (hL : 0 < L) (hP : 7071 ≤ P) :
    GaussianBound L P (fun v => localPrice |v k|)
      (0.00000264*exp (-(barrier P))) := by
  have h₀ : 0 < P := by linarith
  have h₁ := (excess_bound k hL h₀ short_pos (barrier_min hP)
    (j:=2) (by decide) (by decide)).const_mul
      (show 0 ≤ 0.1184*18*turnRate^2 by positivity)
  have h₂ := (excess_bound k hL h₀ (s:=0.01475) (by norm_num) (by linarith)
    (j:=1) (by decide) (by decide)).const_mul
      (show 0 ≤ 6*2.2*(turnRate*0.0165)^2 by positivity)
  refine ((h₁.add h₂).congr (g:=fun v => localPrice |v k|) ?_).le ?_
  · intro v
    rw [localPrice,pow_one]
  have hp := turnRate_pos
  have ht := turnRate_upper
  have hu := inverse_scale hP
  have hs := strip_exp hP
  have he : shortRadius*P = barrier P := rfl
  rw [he]
  calc
    _ ≤ 0.1184 * 18 * 17.46^2 * (0.09*exp (-(barrier P))*(Nat.factorial 2:ℝ)*0.0001415^2) +
      6*2.2*(17.46*0.0165)^2 * (0.09*(0.021*exp (-(barrier P)))*(Nat.factorial 1:ℝ)*
        0.0001415^1) := by gcongr
    _ ≤ _ := by
      norm_num [Nat.factorial]
      linarith only [exp_pos (-(barrier P))]

theorem localBand_bound (k : Key) (hL : 0 < L) (hP : 7071 ≤ P) :
    AngularBound L P (localBand k) (1.7*lead^k.val*0.00000264) := by
  have h : AngularBound L P (localBand k) (1.7*rate k k*0.00000264) :=
    AngularBound.singleton (u:=true) (k:=k) (m:=k) (A:=0.00000264) (localPrice_bound k hL hP)
  exact h.le (by have := rate_initial k;gcongr)

end StrictPolya.Residual
end
end

/-! ## Angular cost of displacements at least twice the short radius -/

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

variable {k i : Key} {A C D t : ℝ} {f g : Coordinates → ℝ}
attribute [local irreducible] prior heads partners tested necessary missCost scaleSum remaining magnitude


theorem barrier_exp_linear (hP : 7071 ≤ P) :
    barrier P * exp (-(barrier P)) ≤ 101 * (2.6*10^(-44:ℤ)) := by
  have h : barrier 7071 ≤ barrier P :=
    mul_le_mul_of_nonneg_left hP short_pos.le
  have ht : barrier 7071 ≤ 101 := by norm_num [barrier,shortRadius]
  have hh : barrier P ≤ 101*exp (barrier P-barrier 7071) := by
    linarith [add_one_le_exp (barrier P-barrier 7071)]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [mul_assoc,← exp_add,show barrier P-barrier 7071 + -barrier P = -(barrier 7071) by ring]
  exact mul_le_mul_of_nonneg_left (barrier_exp le_rfl) (by norm_num)

theorem outer_numeric (hP : 7071 ≤ P) :
    0.09 * exp (-(barrier P)) * outerPrice 0 +
      8*turnRate^2*4*(barrier P * exp (-(barrier P)))*0.09 ≤ 10^(-33:ℤ) := by
  have hk := pow_le_pow_left₀ turnRate_pos.le turnRate_upper 2
  have h₁ := barrier_exp hP
  have h₂ := mul_le_mul hk (barrier_exp_linear hP)
    (mul_nonneg (le_trans (by norm_num) (barrier_min hP)) (exp_pos _).le) (by norm_num)
  unfold outerPrice
  norm_num at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem outer_tail (hL : 0 < L) (hP : 7071 ≤ P) :
    heatRatio L * mills L (2*shortRadius*P) * outerPrice L ≤
      10^(-33:ℤ) * exp (-(barrier P)) := by
  have he : 2*shortRadius*P = 2*barrier P := by rw [barrier,mul_assoc]
  have hB : 100 ≤ 2*barrier P := by linarith [barrier_min hP]
  have h₀ := mills_zero hL hB
  have h₁ := mills_one hL hB (j:=1) (by decide)
  have h₂ : exp (-(2*barrier P)) = exp (-(barrier P)) * exp (-(barrier P)) := by
    rw [← exp_add];congr 1; ring
  rw [pow_one,h₂] at h₁
  rw [h₂] at h₀
  have hB₀ : 0 < barrier P := by linarith
  have h₃ := mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ 8*turnRate^2*(4*barrier P))
  have ht : balance L (2*barrier P) * (4*barrier P) = L^2 := by
    unfold balance;field_simp;norm_num
  have h₄ := mul_le_mul_of_nonneg_right h₀ (by norm_num : (0:ℝ) ≤ 2*20000^2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (outer_numeric hP) (exp_pos _).le)
  rw [he,outerPrice,outerPrice]
  linarith only [h₃,h₄,congrArg (fun t => heatRatio L*mills L (2*barrier P)*8*turnRate^2*t) ht]

theorem outerBand_bound (k : Key) (hL : 0 < L) (hP : 7071 ≤ P) :
    AngularBound L P (outerBand k) (10^(-25:ℤ)) := by
  refine AngularBound.le (A:=1.7*rate k 0*10^(-33:ℤ)) ?_ ?_
  · unfold outerBand
    apply AngularBound.multiple
    exact ((large_bound k hL (by linarith) (mul_pos (by norm_num) short_pos)).mul_const
      (outerPrice_nonneg L)).le (outer_tail hL hP)
  · norm_num
    linarith only [rate_all k]

end StrictPolya.Residual
end
end

/-! ## The two-component bound through the short and full prefixes -/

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

variable {k i : Key} {A C D t : ℝ} {f g : Coordinates → ℝ}
attribute [local irreducible] prior heads partners tested necessary missCost scaleSum remaining magnitude


def doublePrice (m : ℕ) := 0.015 * 10^(-18:ℤ) * pairMean m

theorem doublePrice_nonneg (m : ℕ) : 0 ≤ doublePrice m :=
  mul_nonneg (by positivity) (pairMean_nonneg m)

theorem doubleBand_bound (hi : i ≠ k) (m j : ℕ) (hL : 0 < L) (hP : 7071 ≤ P) :
    AngularBound L P (doubleBand k i m j) (1.7*rate k m*doublePrice j) := by
  unfold doubleBand
  apply AngularBound.multiple
  refine (pair_prefix_mean hi j hL hP).le ?_
  have hh := mul_le_mul_of_nonneg_right (pair_exp hP) (pairMean_nonneg j)
  unfold doublePrice
  norm_num at hh ⊢
  linarith only [hh]

def earlyPrice (k : Key) := (earlier k).card*(1.7*1500^2*doublePrice 70)
def latePrice := 1500*(1.7*(1500^2*0.000006)*doublePrice 1500)

theorem multiEarly_bound (k : Key) (hL : 0 < L) (hP : 7071 ≤ P) :
    AngularBound L P (multiEarly k) (earlyPrice k) := by
  have h (i : Key) (hi : i ∈ earlier k) :=
    doubleBand_bound (earlier_ne hi) 0 70 hL hP
  refine (AngularBound.sum (F:=fun i => doubleBand k i 0 70)
    (A:=fun _ => 1.7*rate k 0*doublePrice 70) h).le ?_
  rw [Finset.sum_const,nsmul_eq_mul,earlyPrice]
  have := doublePrice_nonneg 70
  have := rate_all k
  gcongr

theorem multiLate_bound (k : Key) (hL : 0 < L) (hP : 7071 ≤ P) :
    AngularBound L P (multiLate k) latePrice := by
  have h (i : Key) (hi : i ∈ remaining {k} 1500) :=
    doubleBand_bound (remaining_ne hi) 70 1500 hL hP
  refine (AngularBound.sum (F:=fun i => doubleBand k i 70 1500)
    (A:=fun _ => 1.7*rate k 70*doublePrice 1500) h).le ?_
  rw [Finset.sum_const,nsmul_eq_mul,latePrice]
  have := doublePrice_nonneg 1500
  have := rate_late k
  have := rate_pos k 70
  have hc : ((remaining {k} 1500).card:ℝ) ≤ 1500 := by
    exact_mod_cast (remaining_card {k} 1500)
  gcongr

theorem earlier_sum : (∑ k : Key, ((earlier k).card : ℝ)) ≤ 2*70*1500 := by
  have h (k : Key) : ((earlier k).card:ℝ) ≤ (if k.val < 70 then 1500 else 0)+70 := by
    unfold earlier
    split
    · exact le_trans (Nat.cast_le.mpr (remaining_card {k} 1500)) (by norm_num)
    · exact le_trans (Nat.cast_le.mpr (remaining_card {k} 70)) (by norm_num)
  refine (Finset.sum_le_sum fun k _ => h k).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Finset.card_fin,← heads,heads_card (by decide)]
  norm_num

theorem multiple_total :
    (∑ k : Key, (earlyPrice k + latePrice)) ≤ 0.000005 := by
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold earlyPrice
  rw [← Finset.sum_mul]
  have hp := doublePrice_nonneg 70
  refine (add_le_add_left (mul_le_mul_of_nonneg_right earlier_sum (by positivity)) _).trans ?_
  unfold latePrice doublePrice pairMean coefficient shortRadius pairSquare
  have h := pow_le_pow_left₀ turnRate_pos.le turnRate_upper 2
  norm_num
  linarith only [h]

end StrictPolya.Residual
end
end

/-! ## Summing the filtered and nonlocal single-component estimates -/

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

variable {k i : Key} {A C D t : ℝ} {f g : Coordinates → ℝ}
attribute [local irreducible] prior heads partners tested necessary missCost scaleSum remaining magnitude


theorem singleBase_bound (k : Key) (hL : 0 < L) (hP : 7071 ≤ P) :
    AngularBound L P (singleBase k)
      (1.7 * rate k k * (0.09*0.000000087*prefixMean (k.val+14))) := by
  unfold singleBase
  apply AngularBound.multiple
  refine (single_prefix_mean k (k.val+14) hL hP).le ?_
  have hp := prefixMean_nonneg (k.val+14)
  have h := mul_le_mul_of_nonneg_right (single_exp hP) hp
  linarith only [h]

theorem singleStep_bound (k : Key) {m : ℕ} (hm : m < 1500) (hL : 0 < L) (hP : 7071 ≤ P) :
    AngularBound L P (singleStep k m) (1.7 * rate k m * (0.09*0.000000087*addedMean m)) := by
  unfold singleStep
  apply AngularBound.multiple
  refine (single_added_mean k hm hL hP).le ?_
  have h := mul_le_mul_of_nonneg_right (single_exp hP) (addedMean_nonneg m)
  linarith only [h]

theorem singleBand_bound (k : Key) (hL : 0 < L) (hP : 7071 ≤ P) :
    AngularBound L P (singleBand k) (1.7*0.09*0.000000087*singleMean k) := by
  let A (a : ℕ) := 1.7*rate k (k.val+14+a) * (0.09*0.000000087*addedMean (k.val+14+a))
  have h (a : ℕ) (ha : a ∈ Finset.range (1500-(k.val+14))) :
      AngularBound L P (singleStep k (k.val+14+a)) (A a) :=
    singleStep_bound k (by have := Finset.mem_range.mp ha;omega) hL hP
  refine ((singleBase_bound k hL hP).add (AngularBound.sum
    (F:=fun a => singleStep k (k.val+14+a)) (A:=A) h)).le (le_of_eq ?_)
  rw [singleMean,mul_add,Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun a _ => by unfold A; ring

theorem localBand_total :
    (∑ k : Key, 1.7*lead^k.val*0.00000264) ≤ 0.000068 := by
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lead_sum
    (by norm_num : (0:ℝ) ≤ 1.7)) (by norm_num)).trans (by norm_num)

theorem singleBand_total :
    (∑ k : Key, 1.7*0.09*0.000000087*singleMean k) ≤ 0.000022 := by
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left singleMean_total (by norm_num)).trans ?_
  have hp := turnRate_pos
  have h := pow_le_pow_left₀ hp.le turnRate_upper 2
  unfold singleSquare shortRadius
  linarith only [h]

end StrictPolya.Residual
end
end

/-! ## Gaussian Total -/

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

variable {k i : Key} {A C D t : ℝ} {f g : Coordinates → ℝ}
attribute [local irreducible] prior heads partners tested necessary missCost scaleSum remaining magnitude


def costCeiling (k : Key) :=
  (1.7 * lead^k.val * 0.00000264 + 1.7*0.09*0.000000087 * singleMean k) +
  (earlyPrice k + latePrice) + 10^(-25:ℤ)

theorem angular_bound (k : Key) (hL : 0 < L) (hP : 7071 ≤ P) :
    AngularBound L P (angularEstimate k) (costCeiling k) :=
  (((localBand_bound k hL hP).add (singleBand_bound k hL hP)).add
    ((multiEarly_bound k hL hP).add (multiLate_bound k hL hP))).add (outerBand_bound k hL hP)

theorem costCeiling_total : (∑ k, costCeiling k) ≤ 0.0001 := by
  unfold costCeiling
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    Finset.sum_add_distrib,Finset.sum_add_distrib]
  refine (add_le_add_left (add_le_add (add_le_add localBand_total singleBand_total)
    multiple_total) _).trans ?_
  norm_num

theorem AngularBound.mean {E : AngularEstimate} (h : AngularBound L P E A) :
    ENNReal.ofReal (heatRatio L) *
      (∫⁻ z, ENNReal.ofReal (E.cost (L,scaled (L/P) z)) ∂gaussianProduct) ≤
      ENNReal.ofReal (A * exp (-(barrier P))) := by
  rw [AngularBound] at h
  exact h.mean

theorem gaussian_total (hL : 0 < L) (hP : 7071 ≤ P) :
    ENNReal.ofReal (heatRatio L) *
      (∫⁻ z, ENNReal.ofReal (totalEstimate.cost (L,scaled (L/P) z)) ∂gaussianProduct) ≤
      ENNReal.ofReal (0.0001 * exp (-(barrier P))) := by
  have h : AngularBound L P totalEstimate 0.0001 :=
    (AngularBound.sum (s:=Finset.univ) (F:=angularEstimate) (A:=costCeiling)
      (fun k _ => angular_bound k hL hP)).le costCeiling_total
  exact h.mean

end StrictPolya.Residual
end
end
