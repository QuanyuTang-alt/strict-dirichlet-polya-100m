/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Operators.Fourier
public import StrictPolya.Geometry.Defs
public import StrictPolya.Geometry.Levels
import Mathlib.Tactic

/-! # Level sets and tangent bounds of the shifted multiplier -/

/-! ## Pointwise and summed bounds for the random shifts -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Finset
set_option maxHeartbeats 750000

variable {d j : ℕ}

lemma shiftWidth_pos (d j : ℕ) : 0 < shiftWidth d j := by
  unfold shiftWidth
  split_ifs <;> positivity

lemma shiftWidth_le_cap (d j : ℕ) : shiftWidth d j ≤ shiftCap d j := by
  unfold shiftCap
  apply le_add_of_nonneg_right
  split <;> norm_num

lemma shiftCap_pos (d j : ℕ) : 0 < shiftCap d j :=
  (shiftWidth_pos d j).trans_le (shiftWidth_le_cap d j)

lemma shiftCap_first (d : ℕ) (hj : j < 50) : shiftCap d j = 0.72025 := by
  have h : j < 1500 := by omega
  norm_num [shiftCap,shiftWidth,hj,h]

lemma shiftCap_later (hd : 100000000 ≤ d) (hj : 50 ≤ j) : shiftCap d j ≤ 0.4504 := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hpow : (0.94:ℝ)^(j-50) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 0.45)
  rw [shiftCap, shiftWidth, ite_eq_right (not_lt_of_ge hj)]
  split_ifs
  · exact (add_le_add_left (max_le hq (by norm_num)) _).trans (by norm_num)
  · have hinv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 100000000^2)
      (pow_le_pow_left₀ (by norm_num) hd' 2)
    rw [add_zero]
    exact (add_le_add hq hinv).trans (by norm_num)

lemma shiftCap_le (hd : 100000000 ≤ d) (j : ℕ) : shiftCap d j ≤ 0.7204 := by
  rcases lt_or_ge j 50 with h | h
  · rw [shiftCap_first d h]
    norm_num
  · exact (shiftCap_later hd h).trans (by norm_num)

lemma frequencyShift_apply (z u : Ambient d) (i : Fin d) :
    frequencyShift z u i =
      shiftWidth d i * z i + if i.val < 1500 then 0.0005 * (u i - 1/2) else 0 := rfl

lemma frequencyShift_bound {z u : Ambient d} (hz : ∀ j : Fin d, |z j| ≤ 1)
    (hu : ∀ j : Fin d, j.val < 1500 → u j ∈ Icc (0:ℝ) 1) (i : Fin d) :
    |frequencyShift z u i| ≤ shiftCap d i := by
  rw [frequencyShift_apply, shiftCap]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul, abs_of_pos (shiftWidth_pos _ _)]
    exact mul_le_of_le_one_right (shiftWidth_pos _ _).le (hz _)
  split
  · rename_i h
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.0005)]
    have hu' : |u i - 1 / 2| ≤ 1 / 2 := abs_le.mpr
      ⟨by linarith only [(hu i h).1], by linarith only [(hu i h).2]⟩
    exact (mul_le_mul_of_nonneg_left hu' (by norm_num : (0:ℝ) ≤ 0.0005)).trans (by norm_num)
  · simp

lemma geometric_partial_le {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ 1/(1-r) := by
  rw [geom_sum_eq h1.ne, show (r^n-1)/(r-1) = (1-r^n)/(1-r) by
    rw [← neg_div_neg_eq]; simp]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr _)) (sub_pos.mpr h1).le

private def headAllowance (j : ℕ) : ℝ := if j < 1500 then 0.0005 else 0

private lemma headAllowance_sum (n : ℕ) :
    ∑ i ∈ Finset.range n, headAllowance i ≤ 0.75 := by
  have hs : {i ∈ Finset.range n | i < 1500} ⊆ Finset.range 1500 := by
    intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  unfold headAllowance
  rw [← sum_filter]
  apply (sum_le_sum_of_subset_of_nonneg (f := fun _ => (0.0005:ℝ)) hs
    (fun _ _ _ => by norm_num)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  norm_num

private lemma shiftCap_tail_pointwise (d i : ℕ) :
    shiftCap d (50+i) ≤ 0.45 * (0.94 : ℝ)^i + headAllowance i + 1 / (d:ℝ)^2 := by
  rw [shiftCap, shiftWidth, ite_eq_right (show ¬50+i < 50 by omega), Nat.add_sub_cancel_left]
  by_cases h : 50+i < 1500
  · rw [ite_eq_left h, ite_eq_left h,headAllowance,ite_eq_left (by omega : i < 1500)]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← max_add_add_right]
    apply max_le
    · exact add_le_add_right (by norm_num) _
    · exact le_add_of_nonneg_of_le (by positivity) (by norm_num)
  · rw [ite_eq_right h, ite_eq_right h, add_zero]
    have hh : 0 ≤ headAllowance i := by unfold headAllowance; split <;> norm_num
    exact add_le_add_left (le_add_of_nonneg_right hh) _

private lemma shiftCap_tail_sq_pointwise (hd : 100000000 ≤ d) (i : ℕ) :
    shiftCap d (50+i)^2 ≤ 0.45^2 * ((0.94 : ℝ)^2)^i + headAllowance i + 1 / (d:ℝ)^2 := by
  let q := shiftCap d (50+i)
  let b := 0.45 * (0.94 : ℝ)^i
  let r := headAllowance i + 1 / (d:ℝ)^2
  have hq : q ≤ 0.4504 := shiftCap_later hd (by omega)
  have hb : b ≤ 0.45 :=
    mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hq0 : 0 < q := shiftCap_pos _ _
  have hb0 : 0 < b := by unfold b; positivity
  have hr : 0 ≤ r := by unfold r headAllowance; split <;> positivity
  have h : q - b ≤ r := by
    unfold q b r
    linarith only [shiftCap_tail_pointwise d i]
  have hsum : q + b ≤ 1 := (add_le_add hq hb).trans (by norm_num)
  have hmul := mul_le_mul h hsum (add_pos hq0 hb0).le hr
  rw [← pow_mul, Nat.mul_comm 2 i, pow_mul, ← mul_pow, add_assoc]
  change q^2 ≤ b^2 + r
  linarith only [hmul]


private theorem shiftCap_sum_aux (hd : 100000000 ≤ d)
    (f : ℕ → ℝ) (b A R : ℝ) (hA : 0 ≤ A) (hR : 0 ≤ R) (hR' : R < 1)
    (hhead : ∀ i < 50, f i = b)
    (htail : ∀ i, f (50+i) ≤ A * R^i + headAllowance i + 1 / (d:ℝ)^2) :
    ∑ i : Fin d, f i ≤ 50 * b + (A * (1/(1-R)) + 0.75 + 1 / 100000000) := by
  let n := d - 50
  have hrange : Finset.range d = Finset.range (50 + n) := by unfold n; congr; omega
  rw [Fin.sum_univ_eq_sum_range f d, hrange, sum_range_add]
  apply add_le_add
  · have h : ∑ i ∈ Finset.range 50, f i = ∑ _i ∈ Finset.range 50, b :=
      sum_congr rfl fun i hi => hhead _ (mem_range.mp hi)
    rw [h, sum_const, card_range, nsmul_eq_mul]
    norm_num
  · apply (sum_le_sum (s := Finset.range n) fun i _ => htail i).trans
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (geometric_partial_le hR hR' n) hA)
      (headAllowance_sum n)) ?_
    have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0:ℝ) < d := by linarith only [hd']
    have hn : (n:ℝ) ≤ d := by exact_mod_cast (by unfold n; omega : n ≤ d)
    calc (n:ℝ) * (1 / (d:ℝ)^2)
      _ ≤ (d:ℝ) * (1 / (d:ℝ)^2) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = 1 / (d:ℝ) := by field_simp
      _ ≤ 1 / 100000000 := one_div_le_one_div_of_le (by norm_num) hd'

theorem shiftCap_sum (hd : 100000000 ≤ d) :
    ∑ i : Fin d, shiftCap d i < 45 :=
  (shiftCap_sum_aux hd (shiftCap d) 0.72025 0.45 0.94
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ h => shiftCap_first d h) (shiftCap_tail_pointwise d)).trans_lt (by norm_num)

theorem shiftCap_sq_sum (hd : 100000000 ≤ d) :
    ∑ i : Fin d, shiftCap d i ^ 2 < 29 :=
  (shiftCap_sum_aux hd (fun i => shiftCap d i ^ 2) (0.72025^2) (0.45^2) (0.94^2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ h => by rw [shiftCap_first d h]) (shiftCap_tail_sq_pointwise hd)).trans_lt (by norm_num)

theorem shiftCap_tail (hd : 100000000 ≤ d) (hj : earlyLength d ≤ j) :
    shiftCap d j ≤ 2 / (d:ℝ)^2 := by
  have hJ := (earlyLength_bounds hd).1
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith only [hd']
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.94) (by norm_num) hj
  have hh : (0.94:ℝ)^(j-50) ≤ 100 * (0.94:ℝ)^j := by
    have hb : (1:ℝ) ≤ 100 * (0.94:ℝ)^50 := by norm_num
    have he := mul_le_mul_of_nonneg_right hb
      (by positivity : 0 ≤ (0.94:ℝ)^(j-50))
    rw [one_mul, mul_assoc, ← pow_add, show 50+(j-50) = j by omega] at he
    exact he
  have he : 45 / (d:ℝ)^18 ≤ 1 / (d:ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show (d:ℝ)^18 = (d:ℝ)^16*(d:ℝ)^2 by ring]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hd' 16))
  have h : 0.45 * (0.94:ℝ)^(j-50) ≤ 1 / (d:ℝ)^2 := by
    apply le_trans _ he
    have h0 := hh.trans (mul_le_mul_of_nonneg_left (hpow.trans (shift_decay_bound hd)) (by norm_num))
    exact (mul_le_mul_of_nonneg_left h0 (by norm_num : (0:ℝ) ≤ 0.45)).trans_eq (by norm_num; ring)
  rw [shiftCap,shiftWidth,ite_eq_right (by omega : ¬j < 50),
    ite_eq_right (by omega : ¬j < 1500), ite_eq_right (by omega : ¬j < 1500), add_zero]
  exact (add_le_add_left h _).trans_eq (by ring)


end StrictPolya
end
end

/-! ## Uniform support and radius bounds -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Finset
set_option maxHeartbeats 700000

variable {d : ℕ} {ρ : Ambient d}

theorem radialGap_continuous (d : ℕ) : Continuous (radialGap (d := d)) := by
  unfold radialGap
  fun_prop

theorem shiftEnvelope_continuous (d : ℕ) : Continuous (shiftEnvelope (d := d)) := by
  unfold shiftEnvelope
  exact continuous_const.mul (continuous_finsetSum (f := fun j : Fin d => fun ξ : Ambient d =>
    shiftCap d j * |ξ j|) univ fun j _ => continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).abs)

theorem shiftEnvelope_nonneg (ξ : Ambient d) : 0 ≤ shiftEnvelope ξ := by
  unfold shiftEnvelope
  exact mul_nonneg (by norm_num) (sum_nonneg (fun i _ =>
    mul_nonneg (shiftCap_pos d i).le (abs_nonneg _)))

theorem shiftEnvelope_le (hd : 100000000 ≤ d) (ξ : Ambient d) :
    shiftEnvelope ξ ≤ 2 * √29 * ‖ξ‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun j : Fin d => shiftCap d j) (fun j : Fin d => |ξ j|)
  simp only [sq_abs, ← EuclideanSpace.real_norm_sq_eq, sqrt_sq (norm_nonneg _)] at h
  exact (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (shiftCap_sq_sum hd).le)
      (norm_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_assoc _ _ _).symm

theorem shift_sq_lt (hd : 100000000 ≤ d) (hρ : ∀ j : Fin d, |ρ j| ≤ shiftCap d j) :
    ‖ρ‖^2 < 29 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact lt_of_le_of_lt (sum_le_sum (fun i _ => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hρ i) 2)) (shiftCap_sq_sum hd)

theorem radialGap_add_le (hρ : ∀ j : Fin d, |ρ j| ≤ shiftCap d j) (ξ : Ambient d) :
    radialGap (ξ+ρ) ≤ radialGap ξ + shiftEnvelope ξ := by
  have h (j : Fin d) : (ξ j)^2 - (ξ j + ρ j)^2 ≤ 2 * (shiftCap d j * |ξ j|) := by
    have hl := (neg_le_abs (ρ j * ξ j)).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hρ j) (abs_nonneg _)))
    nlinarith only [hl, sq_nonneg (ρ j)]
  have hs := sum_le_sum (s := univ) fun j _ => h j
  rw [sum_sub_distrib, ← mul_sum] at hs
  simp only [radialGap, shiftEnvelope, EuclideanSpace.real_norm_sq_eq, PiLp.add_apply]
  linarith only [hs]

theorem support_radius (hd : 100000000 ≤ d) (ξ : Ambient d)
    (hs : -9.69 ≤ radialGap ξ + shiftEnvelope ξ) : ‖ξ‖ ≤ 0.708 * √(d:ℝ) := by
  have h1 : (10000:ℝ) ≤ √(d:ℝ) :=
    (le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact hd)
  have hZ := (shiftEnvelope_le hd ξ).trans (mul_le_mul_of_nonneg_right
    (by nlinarith only [sq_sqrt (show (0:ℝ) ≤ 29 by norm_num),
      sqrt_nonneg (29:ℝ)] : 2 * √29 ≤ 11) (norm_nonneg _))
  by_contra! h
  have hu := pow_le_pow_left₀ (by positivity) h.le 2
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)] at hu
  have hx : 7080 ≤ ‖ξ‖ := by norm_num at h; linarith only [h,h1]
  have hl := mul_le_mul_of_nonneg_right hx (norm_nonneg ξ)
  unfold radialGap at hs
  norm_num at hs hu
  linarith only [hs,hZ,hu,hl,hx]

theorem shiftEnvelope_tail (hd : 100000000 ≤ d) (ξ : Ambient d)
    (hξ : ‖ξ‖ ≤ 0.708 * √(d:ℝ)) :
    2 * (∑ i : Fin d with earlyLength d ≤ i.val, shiftCap d i * |ξ i|) < 0.0001 := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith only [hd']
  have h1 : ∑ i : Fin d, |ξ i| ≤ √(d:ℝ) * ‖ξ‖ := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin d => (1:ℝ)) (fun j => |ξ j|)
    simpa only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      sq_abs, ← EuclideanSpace.real_norm_sq_eq,sqrt_sq (norm_nonneg _)] using h
  have h2 : (∑ i : Fin d with earlyLength d ≤ i.val, shiftCap d i * |ξ i|) ≤
      2/(d:ℝ)^2 * ∑ i : Fin d, |ξ i| := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i : Fin d => earlyLength d ≤ i.val) univ)
      (fun _ _ _ => by positivity))
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (shiftCap_tail hd (mem_filter.mp hi).2) (abs_nonneg _)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left hξ (sqrt_nonneg _))
  rw [mul_left_comm, ← sq, sq_sqrt (Nat.cast_nonneg _)] at h3
  apply (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
    (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_lt
  norm_num
  field_simp
  linarith only [hd']

theorem taper_bounds (ξ : Ambient d) : 0 ≤ taper ξ ∧ taper ξ ≤ 1 := clipUnit_bounds _

theorem centerTaper_bounds (ξ : Ambient d) :
    0 ≤ centerTaper ξ ∧ centerTaper ξ ≤ 1 := clipUnit_bounds _

theorem taper_continuous (d : ℕ) : Continuous (taper (d := d)) :=
  clipUnit_continuous.comp (((radialGap_continuous d).add (shiftEnvelope_continuous d) |>.add
    continuous_const).div_const _)

theorem centerTaper_continuous (d : ℕ) : Continuous (centerTaper (d := d)) := by
  unfold centerTaper
  exact clipUnit_continuous.comp (by fun_prop)

theorem taper_eq_one {ξ : Ambient d} (hs : -3.8 ≤ radialGap ξ + shiftEnvelope ξ) :
    taper ξ = 1 := by
  apply clipUnit_one
  apply (le_div_iff₀ (by norm_num)).mpr
  norm_num at hs ⊢
  linarith only [hs]

theorem taper_pos_iff (ξ : Ambient d) :
    0 < taper ξ ↔ -9.69 < radialGap ξ + shiftEnvelope ξ := by
  rw [taper,clipUnit_pos,div_pos_iff_of_pos_right (by norm_num)]
  constructor <;> intro h <;> linarith only [h]

theorem centerTaper_eq_one {ξ : Ambient d} (hs : ‖ξ‖^2 / (d:ℝ) ≤ 0.493) :
    centerTaper ξ = 1 := by
  apply clipUnit_one
  apply (le_div_iff₀ (by norm_num)).mpr
  norm_num at hs ⊢
  linarith only [hs]

theorem centerTaper_pos_radialGap (hd : 100000000 ≤ d)
    (hρ : ∀ j : Fin d, |ρ j| ≤ shiftCap d j) {ξ : Ambient d} (hc : 0 < centerTaper ξ) :
    0.004 * d ≤ radialGap (ξ + ρ) := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith only [hd']
  rw [centerTaper,clipUnit_pos,div_pos_iff_of_pos_right (by norm_num),
    sub_pos,div_lt_iff₀ hd0] at hc
  have hr := shift_sq_lt hd hρ
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ξ ρ) 2
  have hs := sq_nonneg (‖ξ‖ - 1000 * ‖ρ‖)
  unfold radialGap
  norm_num at hc ⊢
  linarith only [hc,hr,ht,hs,hd']

end StrictPolya
end
end

/-! ## Regularity and support of the tapered multipliers -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
open scoped ENNReal
set_option maxHeartbeats 700000

variable {d : ℕ} {ρ : Ambient d} {z₀ : ℝ}

theorem rowMultiplier_nonneg (ρ : Ambient d) (z₀ : ℝ) (ξ : Ambient d) :
    0 ≤ rowMultiplier ρ z₀ ξ :=
  mul_nonneg (taper_bounds ξ).1 (levelProfile_pos _).le

theorem rowMajorant_nonneg (ξ : Ambient d) : 0 ≤ rowMajorant ξ := by
  unfold rowMajorant
  split
  · exact mul_nonneg (by norm_num) (levelProfile_pos _).le
  · exact le_rfl

theorem rowMultiplier_pos_iff (ρ : Ambient d) (z₀ : ℝ) (ξ : Ambient d) :
    0 < rowMultiplier ρ z₀ ξ ↔ 0 < taper ξ := by
  rw [rowMultiplier, mul_pos_iff_of_pos_right (levelProfile_pos _)]

theorem rowMajorant_pos_iff (ξ : Ambient d) :
    0 < rowMajorant ξ ↔ -9.69 ≤ radialGap ξ + shiftEnvelope ξ := by
  unfold rowMajorant
  split
  · exact iff_of_true (mul_pos (by norm_num) (levelProfile_pos _)) ‹_›
  · exact iff_of_false (lt_irrefl _) ‹_›

theorem rowMultiplier_continuous (ρ : Ambient d) (z₀ : ℝ) :
    Continuous (rowMultiplier ρ z₀) :=
  (taper_continuous d).mul (continuous_levelProfile.comp
    (((radialGap_continuous d).comp (continuous_id.add continuous_const)).sub
      (continuous_const.mul (centerTaper_continuous d))))

theorem rowMajorant_measurable (d : ℕ) : Measurable (rowMajorant (d := d)) := by
  have hm := ((radialGap_continuous d).add (shiftEnvelope_continuous d)).measurable
  exact Measurable.ite (measurableSet_le measurable_const hm)
    (measurable_const.mul (continuous_levelProfile.measurable.comp hm)) measurable_const

theorem rowMultiplier_support (hd : 100000000 ≤ d) (ρ : Ambient d) (z₀ : ℝ) :
    Function.support (rowMultiplier ρ z₀) ⊆ Metric.closedBall 0 (0.708 * √(d:ℝ)) := by
  intro ξ hξ
  rw [Metric.mem_closedBall,dist_zero_right]
  have h := (rowMultiplier_nonneg ρ z₀ ξ).lt_of_ne (Ne.symm hξ)
  rw [rowMultiplier_pos_iff, taper_pos_iff] at h
  exact support_radius hd ξ h.le

theorem rowMajorant_support (hd : 100000000 ≤ d) :
    Function.support (rowMajorant (d := d)) ⊆ Metric.closedBall 0 (0.708 * √(d:ℝ)) := by
  intro ξ hξ
  rw [Metric.mem_closedBall,dist_zero_right]
  have h := (rowMajorant_nonneg ξ).lt_of_ne (Ne.symm hξ)
  exact support_radius hd ξ ((rowMajorant_pos_iff ξ).mp h)

theorem rowMultiplier_hasCompactSupport (hd : 100000000 ≤ d) (ρ : Ambient d) (z₀ : ℝ) :
    HasCompactSupport (rowMultiplier ρ z₀) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (rowMultiplier_support hd ρ z₀)

theorem rowMultiplier_bounded (hd : 100000000 ≤ d) (ρ : Ambient d) (z₀ : ℝ) :
    ∃ C : ℝ, ∀ ξ : Ambient d, |rowMultiplier ρ z₀ ξ| ≤ C := by
  simpa only [Real.norm_eq_abs] using
    (rowMultiplier_hasCompactSupport hd ρ z₀).exists_bound_of_continuous
      (rowMultiplier_continuous ρ z₀)

theorem rowMultiplier_integrable (hd : 100000000 ≤ d) (ρ : Ambient d) (z₀ : ℝ) :
    Integrable (rowMultiplier ρ z₀) (angularFrequencyMeasure d) :=
  ((rowMultiplier_continuous ρ z₀).integrable_of_hasCompactSupport (μ := volume)
    (rowMultiplier_hasCompactSupport hd ρ z₀)).smul_measure ENNReal.ofReal_ne_top

theorem rowMajorant_bounded (hd : 100000000 ≤ d) :
    ∃ C : ℝ, ∀ ξ : Ambient d, |rowMajorant ξ| ≤ C := by
  let B := (d:ℝ)/2 + 2 * √29 * (0.708 * √(d:ℝ))
  refine ⟨3 * levelProfile B, fun ξ => ?_⟩
  rw [abs_of_nonneg (rowMajorant_nonneg _)]
  unfold rowMajorant
  split
  · rename_i hs
    have hZ := (shiftEnvelope_le hd ξ).trans
      (mul_le_mul_of_nonneg_left (support_radius hd ξ hs) (by positivity))
    exact mul_le_mul_of_nonneg_left (strictMono_levelProfile.monotone
      (add_le_add (sub_le_self _ (sq_nonneg _)) hZ)) (by norm_num)
  · exact mul_nonneg (by norm_num) (levelProfile_pos _).le

theorem rowMajorant_integrable (hd : 100000000 ≤ d) :
    Integrable rowMajorant (angularFrequencyMeasure d) := by
  obtain ⟨C,hC⟩ := rowMajorant_bounded hd
  unfold angularFrequencyMeasure
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  rw [← integrableOn_iff_integrable_of_support_subset (rowMajorant_support hd)]
  exact IntegrableOn.of_bound (isCompact_closedBall _ _).measure_lt_top
    (rowMajorant_measurable d).aestronglyMeasurable C
      (ae_of_all _ fun ξ => (Real.norm_eq_abs _).trans_le (hC ξ))

theorem rowMultiplier_le_profile (hz : |z₀| ≤ 1) (ξ : Ambient d) :
    rowMultiplier ρ z₀ ξ ≤ levelProfile (radialGap (ξ+ρ)) := by
  have h0 : 0 ≤ 1 + z₀ := by linarith only [(abs_le.mp hz).1]
  exact (mul_le_of_le_one_left (levelProfile_pos _).le (taper_bounds ξ).2).trans
    (strictMono_levelProfile.monotone (sub_le_self _
      (mul_nonneg (mul_nonneg (by norm_num) h0) (centerTaper_bounds ξ).1)))

theorem rowMultiplier_le_majorant (hρ : ∀ j : Fin d, |ρ j| ≤ shiftCap d j)
    (hz : |z₀| ≤ 1) (ξ : Ambient d) :
    rowMultiplier ρ z₀ ξ ≤ rowMajorant ξ / 3 := by
  unfold rowMajorant
  split
  · rw [mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact (rowMultiplier_le_profile hz ξ).trans
      (strictMono_levelProfile.monotone (radialGap_add_le hρ ξ))
  · rename_i hs
    have h : ¬0 < rowMultiplier ρ z₀ ξ := by
      rw [rowMultiplier_pos_iff, taper_pos_iff]
      exact fun h => hs h.le
    rwa [zero_div, ← not_lt]

end StrictPolya
end
end

/-! ## Multiplier -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 700000

variable {d : ℕ} {ρ : Ambient d} {z₀ l : ℝ}

theorem rowMultiplier_eq_levelProfile (hd : 100000000 ≤ d)
    (hρ : ∀ j : Fin d, |ρ j| ≤ shiftCap d j) (_hz : |z₀| ≤ 1)
    (ξ : Ambient d) (h : |radialGap (ξ+ρ)| ≤ 3.8) :
    rowMultiplier ρ z₀ ξ = levelProfile (radialGap (ξ+ρ)) := by
  have hs := (abs_le.mp h).1.trans (radialGap_add_le hρ ξ)
  have hc : centerTaper ξ = 0 := by
    by_contra hn
    have h0 := (centerTaper_bounds ξ).1.lt_of_ne (Ne.symm hn)
    have hu := (centerTaper_pos_radialGap hd hρ h0).trans (abs_le.mp h).2
    have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
    norm_num at hu
    linarith only [hd',hu]
  rw [rowMultiplier,taper_eq_one hs,hc,mul_zero,sub_zero,one_mul]

private theorem profile_large_gap {s : ℝ} (hs : 3.8 ≤ s) :
    1 + 0.4523 * s < levelProfile (s - 0.2) := by
  have hs' : 0 ≤ s - 0.2 := by norm_num at hs ⊢; linarith only [hs]
  apply lt_of_lt_of_le _ (levelProfile_lower hs')
  apply lt_of_lt_of_le _ (quadratic_le_exp_of_nonneg (mul_nonneg (by norm_num) hs'))
  norm_num at hs ⊢
  nlinarith only [hs,sq_nonneg (s - 19/5)]

theorem rowMultiplier_tangent_strict (hd : 100000000 ≤ d)
    (hρ : ∀ j : Fin d, |ρ j| ≤ shiftCap d j) (hz : |z₀| ≤ 1)
    (ξ : Ambient d) (h : radialGap (ξ+ρ) ≠ 0) :
    1 + 0.4523 * radialGap (ξ+ρ) < rowMultiplier ρ z₀ ξ := by
  rcases lt_or_ge (radialGap (ξ+ρ)) (-3.8) with hl|hl
  · apply lt_of_lt_of_le _ (rowMultiplier_nonneg _ _ _)
    norm_num at hl ⊢
    linarith only [hl]
  rcases le_or_gt (radialGap (ξ+ρ)) 3.8 with hu|hu
  · rw [rowMultiplier_eq_levelProfile hd hρ hz ξ (abs_le.mpr ⟨hl,hu⟩)]
    exact levelProfile_tangent_strict h
  rw [rowMultiplier,taper_eq_one (hl.trans (radialGap_add_le hρ ξ)), one_mul]
  apply (profile_large_gap hu.le).trans_le
  apply strictMono_levelProfile.monotone
  apply sub_le_sub_left
  have hz' : 1 + z₀ ≤ 2 := by linarith only [(abs_le.mp hz).2]
  have hmul := mul_le_mul hz' (centerTaper_bounds ξ).2 (centerTaper_bounds ξ).1 (by norm_num)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hmul (by norm_num : (0:ℝ) ≤ 0.1)).trans (by norm_num)

theorem rowMultiplier_tangent (hd : 100000000 ≤ d)
    (hρ : ∀ j : Fin d, |ρ j| ≤ shiftCap d j) (hz : |z₀| ≤ 1) (ξ : Ambient d) :
    1 + 0.4523 * radialGap (ξ+ρ) ≤ rowMultiplier ρ z₀ ξ := by
  rcases eq_or_ne (radialGap (ξ+ρ)) 0 with h | h
  · rw [rowMultiplier_eq_levelProfile hd hρ hz ξ (by rw [h]; norm_num), h]
    simp
  · exact (rowMultiplier_tangent_strict hd hρ hz ξ h).le

theorem rowMultiplier_inv_tangent (_hd : 100000000 ≤ d)
    (_hρ : ∀ j : Fin d, |ρ j| ≤ shiftCap d j) (hz : |z₀| ≤ 1) (ξ : Ambient d) :
    rowMultiplier ρ z₀ ξ * (1 - 0.4523 * radialGap (ξ+ρ)) ≤ 1 := by
  apply (mul_le_mul_of_nonneg_left (inv_levelProfile_tangent _) (rowMultiplier_nonneg _ _ _)).trans
  rw [← div_eq_mul_inv]
  exact (div_le_one (levelProfile_pos _)).mpr (rowMultiplier_le_profile hz ξ)

theorem levelProfile_le_rowMultiplier_iff (hd : 100000000 ≤ d)
    (hρ : ∀ j : Fin d, |ρ j| ≤ shiftCap d j) (hz : |z₀| ≤ 1)
    (hl : |l| ≤ 0.0022) (ξ : Ambient d) :
    levelProfile l ≤ rowMultiplier ρ z₀ ξ ↔ l ≤ radialGap (ξ+ρ) := by
  constructor
  · exact fun h => strictMono_levelProfile.le_iff_le.mp (h.trans (rowMultiplier_le_profile hz ξ))
  intro h
  rcases le_or_gt (radialGap (ξ+ρ)) 3.8 with hu|hu
  · have h0 := (abs_le.mp hl).1
    have hb : |radialGap (ξ+ρ)| ≤ 3.8 :=
      abs_le.mpr ⟨(le_trans (by norm_num) h0).trans h, hu⟩
    rw [rowMultiplier_eq_levelProfile hd hρ hz ξ hb]
    exact strictMono_levelProfile.monotone h
  · apply (levelProfile_window_bounds hl).2.le.trans
    apply le_trans _ (rowMultiplier_tangent hd hρ hz ξ)
    norm_num at hu ⊢
    linarith only [hu]

theorem rowMultiplier_sandwich (_hd : 100000000 ≤ d)
    (_hρ : ∀ j : Fin d, |ρ j| ≤ shiftCap d j) (hz : |z₀| ≤ 1)
    (hl : |l| ≤ 0.0022) (ξ : Ambient d) :
    rowMultiplier ρ z₀ ξ / levelProfile l ≤
      1 - 11 / 5 * levelSlope l + (11 / 5 * levelSlope l) *
        (pressureSymbol (ξ + ρ) / Real.exp (l / (11 / 5))) := by
  have hh := (levelProfile_sandwich (radialGap (ξ+ρ)) hl).2.2
  rw [sub_div,exp_sub] at hh
  exact (div_le_div_of_nonneg_right (rowMultiplier_le_profile hz ξ)
    (levelProfile_pos l).le).trans hh

end StrictPolya
end
end
