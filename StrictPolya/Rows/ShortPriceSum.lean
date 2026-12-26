/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.ChannelRates
public import StrictPolya.Rows.ModulationBound
import Mathlib.Tactic

/-! # Geometric sums for the short displacement bounds -/

/-! ## Path estimates for axes after the first fifty -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace ShortSum

theorem path_nonneg {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) (i l : ℕ) :
    0 ≤ pathRate p i l :=
  prod_nonneg fun _ _ => (hp _).le

theorem traverse {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) (he : ∀ k, p k ≤ missProb k)
    {i l : ℕ} (hil : i < l) :
    preMissProb i * pathRate p i l ≤ preMissProb l / 0.70 := by
  have hm : 0.70 ≤ missProb i := by unfold missProb; split <;> norm_num
  have hset : Finset.Ioo i l = Finset.Ico (i+1) l := by
    ext k
    simp only [mem_Ioo,mem_Ico]
    omega
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 0.70)).mpr
  rw [mul_right_comm]
  calc
    _ ≤ (preMissProb i * missProb i) * (∏ k ∈ Finset.Ioo i l, missProb k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm (prefixPrice_nonneg _))
        (prod_le_prod₀ (fun k _ => (hp k).le) (fun k _ => he k))
        (path_nonneg hp i l) (mul_nonneg (prefixPrice_nonneg _) (missProb_pos _).le)
    _ = _ := by
      rw [hset,preMissProb,← Finset.prod_range_succ,prod_range_mul_prod_Ico _ hil]
      rfl

lemma inner_le (k : ℕ) : innerRate k ≤ missProb k := by
  unfold innerRate missProb
  split <;> norm_num

lemma bridge_le (k : ℕ) : bridgeRate k ≤ missProb k := by
  unfold bridgeRate missProb
  split <;> norm_num

theorem twice {j i l : ℕ} (hji : j < i) (hil : i < l) :
    preMissProb j * pathRate bridgeRate j i * pathRate innerRate i l ≤
      preMissProb l / 0.70^2 := by
  apply (mul_le_mul_of_nonneg_right (traverse bridgeRate_pos bridge_le hji)
    (path_nonneg innerRate_pos i l)).trans
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (traverse innerRate_pos inner_le hil)
    (by norm_num : (0:ℝ) ≤ 0.70)).trans_eq (by ring)

theorem last_decay (n : ℕ) :
    preMissProb (50+n) * (stepRatio ^ n * stepRatio ^ n) ≤ 0.0000096 * 0.745^n := by
  rw [preMiss_later,← sq,pow_right_comm,stepRatio_sq,mul_assoc,← mul_pow]
  exact mul_le_mul (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by norm_num)

theorem middle {i n : ℕ} (hi : i < 50 + n) : midRate i ≤ 0.164 * stepRatio^n := by
  unfold midRate
  have hp : stepRatio^(i-50) ≤ stepRatio^n := pow_le_pow_right₀ stepRatio_ge_one (by omega)
  split
  · have h := one_le_pow₀ stepRatio_ge_one (n:=n)
    linarith
  · exact mul_le_mul_of_nonneg_left hp (by norm_num)

end ShortSum
end StrictPolya.Rows
end
end

/-! ## Bounds for the full contribution at a fixed final axis -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace ShortSum

def sineCost : ℝ := 0.24784 * 0.30 * 1.47 * 0.0000096 / 0.70
def cosineCost : ℝ := 0.24784^2 * 0.14 * 0.164 * 1.47 * 0.0000096 / 0.70^2

lemma end_late (n : ℕ) : endRate (50+n) = 1.47 * stepRatio^n := by
  rw [endRate,ite_eq_right (by omega : ¬50+n < 50),Nat.add_sub_cancel_left]

theorem sine_late {i n : ℕ} (hi : i < 50+n) :
    sineStep i (50+n) * sineRate i (50+n) ≤ sineCost * 0.745^n := by
  rw [sineStep,ite_eq_right (by omega : ¬50+n < 50),Nat.add_sub_cancel_left,
    sineRate,end_late]
  have := stepRatio_pos
  calc
    _ = (preMissProb i * pathRate innerRate i (50+n)) *
          (0.24784 * 0.30 * 1.47 * (stepRatio^n * stepRatio^n)) := by ring
    _ ≤ (preMissProb (50+n) / 0.70) *
          (0.24784 * 0.30 * 1.47 * (stepRatio^n * stepRatio^n)) :=
      mul_le_mul_of_nonneg_right (traverse innerRate_pos inner_le hi) (by positivity)
    _ = 0.24784 * 0.30 * 1.47 / 0.70 *
          (preMissProb (50+n) * (stepRatio^n * stepRatio^n)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (last_decay n) (by positivity :
      (0:ℝ) ≤ 0.24784 * 0.30 * 1.47 / 0.70)).trans_eq (by unfold sineCost; ring)

theorem cosine_late {j i n : ℕ} (hj : j < i) (hi : i < 50+n) :
    cosineStep j (50+n) * cosineRate j i (50+n) ≤ cosineCost * 0.745^n := by
  rw [cosineStep,ite_eq_right (by omega : ¬50+n < 50),cosineRate,sineRate,end_late]
  have := stepRatio_pos
  have hm := mul_le_mul (middle hi) (le_refl (stepRatio^n)) (by positivity) (by positivity)
  calc
    _ = (preMissProb j * pathRate bridgeRate j i * pathRate innerRate i (50+n)) *
          (0.24784^2 * 0.14 * 1.47 * (midRate i * stepRatio^n)) := by ring
    _ ≤ (preMissProb (50+n) / 0.70^2) *
          (0.24784^2 * 0.14 * 1.47 * (0.164 * stepRatio^n * stepRatio^n)) :=
      mul_le_mul (twice hj hi) (mul_le_mul_of_nonneg_left hm (by norm_num))
        (by have := midRate_pos i; positivity)
        (div_nonneg (prefixPrice_nonneg _) (by positivity))
    _ = (0.24784^2 * 0.14 * 0.164 * 1.47 / 0.70^2) *
          (preMissProb (50+n) * (stepRatio^n * stepRatio^n)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (last_decay n) (by positivity :
      (0:ℝ) ≤ 0.24784^2 * 0.14 * 0.164 * 1.47 / 0.70^2)).trans_eq (by unfold cosineCost; ring)

theorem entry_late {i n : ℕ} (hi : i < 50+n) :
    shortPrice i (50+n) ≤ sineCost * 0.745^n +
      (2 * (i:ℝ)) * (cosineCost * 0.745^n) := by
  rw [shortPrice,ite_eq_left hi,mul_assoc 2]
  refine add_le_add (sine_late hi) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact (sum_le_sum (s:=range i) (fun j hj =>
    cosine_late (mem_range.mp hj) hi)).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

private lemma number_of_pairs (l : ℕ) :
    (∑ i ∈ range l, (2:ℝ) * i) ≤ (l:ℝ)^2 := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih]

def columnBudget (n : ℕ) :=
  ((50:ℝ)+n)* (sineCost*0.745^n) + ((50:ℝ)+n)^2 * (cosineCost*0.745^n)

theorem column_late {m n : ℕ} (h : 50+n ≤ m) :
    (∑ i ∈ range m, shortPrice i (50+n)) ≤ columnBudget n := by
  have he : (∑ i ∈ range (50+n), shortPrice i (50+n)) =
      ∑ i ∈ range m, shortPrice i (50+n) := by
    refine sum_subset (range_mono h) ?_
    intro i _ hi
    exact ite_eq_right (show ¬ i < 50+n from fun h => hi (mem_range.mpr h))
  rw [← he]
  refine (sum_le_sum (fun i hi => entry_late (mem_range.mp hi))).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.sum_mul]
  unfold columnBudget
  have h₂ := number_of_pairs (50+n)
  push_cast at h₂ ⊢
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h₂ (by unfold cosineCost; positivity))

end ShortSum
end StrictPolya.Rows
end
end

/-! ## Geometric sums for the first fifty varying axes -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace ShortSum

private theorem geometric_gap {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 0.7935) (n : ℕ) :
    ∑ j ∈ range n, ((0.7935:ℝ)^j - q^j) ≤
      (1-0.7935)⁻¹ - (1-q)⁻¹ := by
  have h := (hasSum_geometric_of_lt_one (r:= (0.7935:ℝ)) (by norm_num) (by norm_num)).sub
    (hasSum_geometric_of_lt_one hq (hq'.trans_lt (by norm_num)))
  exact (h.summable.sum_le_tsum _ (fun j _ =>
    sub_nonneg.mpr (pow_le_pow_left₀ hq hq' j))).trans_eq h.tsum_eq

/-- A single Cauchy–Schwarz estimate retains the small difference of two
geometric progressions at each endpoint. -/
theorem failed (n : ℕ) : ∑ j ∈ range n, failRate j ≤ 1.167 := by
  have hp {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 0.7935) (j : ℕ) :
      0 ≤ (0.7935:ℝ)^j - q^j :=
    sub_nonneg.mpr (pow_le_pow_left₀ hq hq' j)
  have h₁ := hp (q:=0.7327) (by norm_num) (by norm_num)
  have h₂ := hp (q:=0.72285) (by norm_num) (by norm_num)
  simp_rw [failRate,Real.sqrt_mul (h₁ _)]
  exact (sum_sqrt_product h₁ h₂
    (geometric_gap (by norm_num) (by norm_num) n)
    (geometric_gap (by norm_num) (by norm_num) n)).trans (by rw [Real.sqrt_le_iff];norm_num)

theorem cleared (n : ℕ) : ∑ j ∈ range n, clearRate j ≤ 3.834 := by
  have hp (j : ℕ) : 0 ≤ (0.7343:ℝ)^j := by positivity
  simp_rw [clearRate,Real.sqrt_mul (hp _)]
  exact (sum_sqrt_product (f:=fun j => (0.7343:ℝ)^j) (g:=fun j => (0.7439:ℝ)^j)
    (fun _ => by positivity) (fun _ => by positivity)
    (geom_series (by norm_num) (by norm_num) n)
    (geom_series (by norm_num) (by norm_num) n)).trans (by rw [Real.sqrt_le_iff];norm_num)

theorem mismatched (n : ℕ) :
    (∑ j ∈ range n, mismatchRate j) ≤ 2 * bandRate / (1-0.7935)^2 := by
  cases n with
  | zero => norm_num [bandRate]
  | succ n =>
    have he (j : ℕ) : mismatchRate (j+1) =
        (2 * bandRate) * (((j:ℝ)+1) * 0.7935^j) := by
      unfold mismatchRate
      rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      ring
    rw [sum_range_succ',show mismatchRate 0 = 0 by norm_num [mismatchRate],add_zero]
    simp_rw [he]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left
      (geom_series_weighted (p:=0.7935) (by norm_num) (by norm_num) n)
      (by norm_num [bandRate] : 0 ≤ 2*bandRate)).trans (by norm_num [bandRate])

theorem sine_prefix (n : ℕ) : (∑ j ∈ range n, sinePrefix j) ≤ 0.2171 := by
  have hp := geom_series (p:=0.7935) (by norm_num) (by norm_num) n
  simp only [sinePrefix,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    ← Finset.sum_div]
  linarith only [hp,failed n,cleared n]

theorem cosine_prefix (n : ℕ) : (∑ j ∈ range n, cosinePrefix j) ≤ 0.139 := by
  have hp := geom_series (p:=0.7935) (by norm_num) (by norm_num) n
  have hm := mismatched n
  unfold bandRate at hm
  simp only [cosinePrefix,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    ← Finset.sum_div]
  norm_num at hp hm ⊢
  linarith only [hp,hm]

end ShortSum
end StrictPolya.Rows
end
end

/-! ## Summing the outgoing axes in the first group -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace ShortSum

/-- A path through the first group has one factor per intervening axis. -/
def decay (q : ℝ) (j i : ℕ) : ℝ := if j < i then q^(i-j-1) else 0

theorem decay_nonneg {q : ℝ} (hq : 0 ≤ q) (j i : ℕ) : 0 ≤ decay q j i := by
  unfold decay
  split
  · exact pow_nonneg hq _
  · exact le_rfl

theorem decay_sum {q : ℝ} (hp : 0 ≤ q) (hq : q < 1) (j n : ℕ) :
    (∑ i ∈ range n, decay q j i) ≤ (1-q)⁻¹ := by
  let s := (range n).filter (fun i => j < i)
  let f := fun i : ℕ => i-j-1
  have hi : Set.InjOn f (s : Set ℕ) := by
    intro i hi k hk he
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hk).2
    unfold f at he
    omega
  have he : (∑ i ∈ range n, decay q j i) = ∑ l ∈ s.image f, q ^ l := by
    rw [sum_image hi]
    simp only [s,f,Finset.sum_filter,decay]
  rw [he]
  have h := hasSum_geometric_of_lt_one hp hq
  exact (h.summable.sum_le_tsum _ (fun i _ => pow_nonneg hp _)).trans_eq h.tsum_eq

lemma early_path {p : ℕ → ℝ} {q : ℝ} (hp : ∀ i : ℕ, i < 50 → p i = q)
    {j i : ℕ} (hji : j < i) (hi : i < 50) : pathRate p j i = decay q j i := by
  have he : (∏ k ∈ Finset.Ioo j i, p k) = ∏ _ ∈ Finset.Ioo j i, q :=
    Finset.prod_congr rfl fun k hk => hp k ((mem_Ioo.mp hk).2.trans hi)
  rw [pathRate,he,prod_const,Nat.card_Ioo,decay,ite_eq_left hji]

def firstFactor (n i : ℕ) : ℝ :=
  0.24784*sinePrefix i + 2 *
    ∑ j ∈ range n, 0.24784^2*cosinePrefix j * (decay 0.772 j i * 0.068)

theorem firstFactor_nonneg (n i : ℕ) : 0 ≤ firstFactor n i :=
  add_nonneg (mul_nonneg (by norm_num) (sinePrefix_nonneg _))
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (by norm_num) (cosinePrefix_nonneg _))
        (mul_nonneg (decay_nonneg (by norm_num) _ _) (by norm_num))))

theorem first_eq {n i l : ℕ} (hi : i < n) (hl : l < 50) :
    shortPrice i l = firstFactor n i * (decay 0.782 i l * 0.403) := by
  by_cases hil : i < l
  · have hi' := hil.trans hl
    have hsin : sineRate i l = decay 0.782 i l * 0.403 := by
      rw [sineRate,early_path (p:=innerRate) (q:=0.782) (fun k hk => ite_eq_left hk) hil hl,
        endRate,ite_eq_left hl]
    have hcos (j : ℕ) (hj : j < i) :
        cosineRate j i l = decay 0.772 j i * 0.068 * (decay 0.782 i l * 0.403) := by
      rw [cosineRate,early_path (p:=bridgeRate) (q:=0.772) (fun k hk => ite_eq_left hk) hj hi',
        midRate,ite_eq_left hi',hsin]
    have hsum : (∑ j ∈ range i, cosineStep j l * cosineRate j i l) =
        (∑ j ∈ range n, 0.24784^2*cosinePrefix j * (decay 0.772 j i * 0.068)) *
          (decay 0.782 i l * 0.403) := by
      rw [Finset.sum_mul]
      refine Eq.trans ?_ (sum_subset (range_mono hi.le) ?_)
      · refine sum_congr rfl fun j hj => ?_
        rw [cosineStep,ite_eq_left hl,hcos j (mem_range.mp hj),← mul_assoc]
      · intro j _ hj
        simp [decay,show ¬j < i from fun h => hj (mem_range.mpr h)]
    rw [shortPrice,ite_eq_left hil,sineStep,ite_eq_left hl,hsin,hsum,firstFactor,add_mul,
      mul_assoc 2]
  · simp [shortPrice,decay,hil]

theorem first_factor_sum (n : ℕ) :
    (∑ i ∈ range n, firstFactor n i) ≤ 0.24784 * 0.2171 +
      2 * (0.24784^2 * 0.139 * ((1-0.772)⁻¹ * 0.068)) := by
  unfold firstFactor
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left (sine_prefix n) (by norm_num))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    _ ≤ ∑ j ∈ range n, 0.24784^2 * cosinePrefix j * ((1-0.772)⁻¹ * 0.068) := by
      refine sum_le_sum fun j _ => ?_
      rw [← Finset.mul_sum,← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (decay_sum (by norm_num) (by norm_num) _ _) (by norm_num))
        (mul_nonneg (by norm_num) (cosinePrefix_nonneg _))
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (cosine_prefix n) (by norm_num)) (by norm_num)

/-- Sum over the first group, retaining all eight sign and orientation choices. -/
theorem first_group (n : ℕ) :
    8 * (∑ l ∈ range 50, ∑ i ∈ range n, shortPrice i l) ≤ 0.872 := by
  rw [Finset.sum_comm]
  have hs : (∑ i ∈ range n, ∑ l ∈ range 50, shortPrice i l) ≤
      ∑ i ∈ range n, firstFactor n i * ((1-0.782)⁻¹ * 0.403) := by
    refine sum_le_sum fun i hi => ?_
    have he : (∑ l ∈ range 50, shortPrice i l) =
        ∑ l ∈ range 50, firstFactor n i * (decay 0.782 i l * 0.403) :=
      sum_congr rfl fun _ hl => first_eq (mem_range.mp hi) (mem_range.mp hl)
    rw [he,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (decay_sum (by norm_num) (by norm_num) _ _) (by norm_num)) (firstFactor_nonneg _ _)
  rw [← Finset.sum_mul] at hs
  have h := hs.trans (mul_le_mul_of_nonneg_right (first_factor_sum n) (by norm_num))
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans (by norm_num)

end ShortSum
end StrictPolya.Rows
end
end

/-! ## Total cost of the short displacement operator -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace ShortSum

/-- The second-group sum uses the first three moments of the geometric series. -/
theorem late_budget (m : ℕ) :
    8 * (∑ n ∈ range m, columnBudget n) ≤ 0.0061 := by
  have hq : ‖(0.745:ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have h₀ := geom_series (p:=0.745) (by norm_num) (by norm_num) m
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one hq
  have h₂ := hasSum_sq_mul_geometric_of_norm_lt_one hq
  have ha := (h₁.summable.sum_le_tsum (range m) (fun n _ => by positivity)).trans_eq h₁.tsum_eq
  have hb := (h₂.summable.sum_le_tsum (range m) (fun n _ => by positivity)).trans_eq h₂.tsum_eq
  have he (n : ℕ) : columnBudget n =
      (50*sineCost+2500*cosineCost) * 0.745^n +
      (sineCost+100*cosineCost) * ((n:ℝ)*0.745^n) +
      cosineCost * ((n:ℝ)^2 * 0.745^n) := by
    unfold columnBudget
    ring
  simp only [he,sum_add_distrib,← Finset.mul_sum]
  norm_num [sineCost,cosineCost] at h₀ ha hb ⊢
  linarith only [h₀,ha,hb]

theorem second_group (m : ℕ) :
    8 * (∑ n ∈ range m, ∑ i ∈ range (50+m), shortPrice i (50+n)) ≤ 0.0061 := by
  apply le_trans _ (late_budget m)
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
  intro n hn
  exact column_late (Nat.add_le_add_left (mem_range.mp hn).le _)

end ShortSum

/-- Sum of the ordered block costs before multiplication by the heat loss. -/
theorem shortPrice_sum :
    8 * (∑ i ∈ range 1500, ∑ l ∈ range 1500, shortPrice i l) ≤ 0.872 + 0.0061 := by
  rw [sum_comm,show 1500 = 50 + 1450 from rfl,sum_range_add,mul_add]
  exact add_le_add (ShortSum.first_group _) (ShortSum.second_group _)

end StrictPolya.Rows
end
end

/-! ## Summing both orientations of the ordered short blocks -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000

open StrictPolya.Random

variable {d : ℕ} {Ω : Set (Ambient d)} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}

def orientedCost (i l : Index (4*d)) :=
  signedPrice d (fun a => signedPrice d (shortPrice a) l) i

def shortCost (i l : Index (4*d)) := orientedCost i l + orientedCost l i

theorem orientedCost_nonneg (u v : Index (4*d)) : 0 ≤ orientedCost u v := by
  cases u <;> cases v <;> simp only [orientedCost,signedPrice]
  all_goals first | exact le_rfl | (split_ifs <;> first | exact le_rfl | exact shortPrice_nonneg _ _)

theorem shortCost_nonneg (u v : Index (4*d)) : 0 ≤ shortCost u v :=
  add_nonneg (orientedCost_nonneg _ _) (orientedCost_nonneg _ _)

theorem shortCost_comm (u v : Index (4*d)) : shortCost v u = shortCost u v := add_comm _ _

theorem shortCost_le (hi : head (some i)) (hl : head (some l)) :
    shortPrice (axis i) (axis l) ≤ shortCost (some i) (some l) := by
  have he : orientedCost (some i) (some l) = shortPrice (axis i) (axis l) := by
    rw [orientedCost,signedPrice_head hi,signedPrice_head hl]
  exact he.symm.le.trans (le_add_of_nonneg_right (orientedCost_nonneg _ _))

lemma orientedCost_sum (hd : 100000000 ≤ d) :
    (∑ u : Index (4*d), ∑ v, orientedCost u v) =
      4 * ∑ i ∈ Finset.range 1500, ∑ l ∈ Finset.range 1500, shortPrice i l := by
  rw [Finset.sum_comm]
  simp_rw [orientedCost,sum_signedPrice hd,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_signedPrice hd,← Finset.mul_sum]
  ring

theorem shortCost_sum (hd : 100000000 ≤ d) :
    (∑ u : Index (4*d), ∑ v, shortCost u v) ≤ 0.872 + 0.0061 := by
  simp only [shortCost,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun u v => orientedCost v u),orientedCost_sum hd]
  linarith only [shortPrice_sum]

end StrictPolya.Rows
end
end
