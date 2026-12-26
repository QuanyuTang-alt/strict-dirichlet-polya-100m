/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.FixedGradient
public import StrictPolya.Rows.FieldBand
public import StrictPolya.Rows.RampBounds
import Mathlib.Tactic

/-! # Uniform marginal estimates outside the head window -/

/-! ## Individual current and preceding terms of the field mass -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Multipliers

variable {d : ℕ} {u : Index (4*d)} {hd : 100000000 ≤ d}

theorem Mass.sum {α : Type*} {p : α → Ambient d → ℝ} {b : α → ℝ}
    (s : Finset α) (h : ∀ j ∈ s, Mass hd u (p j) (b j)) :
    Mass hd u (fun ξ => ∑ j ∈ s, p j ξ) (∑ j ∈ s, b j) := by
  have hi := fun j hj => (h j hj).1
  exact ⟨integrable_finsetSum s hi,(integral_finsetSum s hi).trans_le
    (Finset.sum_le_sum fun j hj => (h j hj).2)⟩

theorem Mass.zero (hd : 100000000 ≤ d) (u : Index (4*d)) :
    Mass hd u (fun _ => 0) 0 := ⟨integrable_zero _ _ _, by simp⟩

def currentBudget (n : ℕ) := 0.7343 ^ n * (turnRate^2 * (4.04 * 0.045001))
def earlierBudget (m n : ℕ) :=
  if m < n then 0.7343 ^ m * (turnRate^2 * (0.287 * 0.045001)) * 0.7935 ^ (n-m-1) * 1.40
  else 0

def oneFieldBudget (j i : Step) :=
  (if j = i then currentBudget (i.val/2) else 0) + earlierBudget (j.val/2) (i.val/2)

theorem field_gate_pos (hd : 100000000 ≤ d) (j i : Step) (ξ : Ambient d)
    (h : fieldEntry hd j i ξ ^ 2 ≠ 0) : 0 < gate (axis (step hd j)) ξ :=
  (fieldEntry_active hd ((pow_ne_zero_iff (by decide : 2 ≠ 0)).mp h)).1

theorem current_mass (hd : 100000000 ≤ d) (i : Step) :
    Mass hd (row hd i) (fun ξ => fieldEntry hd i i ξ ^ 2)
      (currentBudget (i.val/2)) := by
  let σ := Rows.sign (step hd i)
  let f (x : ℝ) := turnRate^2 * currentBand (σ*x)
  have hf : Measurable f := measurable_const.mul
    (currentBand_measurable.comp (measurable_const.mul measurable_id))
  refine Mass.gated_current hd i ((fieldEntry_measurable hd i i).pow_const _)
    (fun _ => sq_nonneg _) hf (fun x => mul_nonneg (sq_nonneg _) (currentBand_nonneg _))
    (field_gate_pos hd i i) (field_current_bound hd i) ?_
  rw [ownDensity_step]
  exact (currentBand_cost.signed (sign_abs (step hd i))).scale (sq_nonneg turnRate)

theorem earlier_mass (hd : 100000000 ≤ d) {j i : Step} (hji : stepHead j < stepHead i) :
    Mass hd (row hd i) (fun ξ => fieldEntry hd j i ξ ^ 2)
      (earlierBudget (j.val/2) (i.val/2)) := by
  rw [earlierBudget,ite_eq_left (show j.val/2 < i.val/2 from hji)]
  let σ := Rows.sign (step hd j)
  let f (x : ℝ) := turnRate^2 * earlierBand (σ*x)
  have hf : Measurable f := measurable_const.mul
    (earlierBand_measurable.comp (measurable_const.mul measurable_id))
  refine Mass.gated_earlier hd hji ((fieldEntry_measurable hd j i).pow_const _)
    (fun _ => sq_nonneg _) hf (fun x => mul_nonneg (sq_nonneg _) (earlierBand_nonneg _))
    (field_gate_pos hd j i) (field_earlier_bound hd hji) ?_
  intro e he
  have hσ : |σ| = 1 := sign_abs _
  have hσe : |σ*e| ≤ 0.00025 := by rw [abs_mul,hσ,one_mul]; exact he
  exact ((earlierBand_cost hσe).shifted_signed hσ).scale (sq_nonneg turnRate)

theorem field_order (hd : 100000000 ≤ d) {j i : Step} {ξ : Ambient d}
    (h : fieldEntry hd j i ξ ≠ 0) : stepHead j < stepHead i ∨ j = i := by
  have ho := fieldEntry_order hd h
  rw [Fin.lt_def,step_axis,step_axis] at ho
  exact ho

theorem field_entry_mass (hd : 100000000 ≤ d) (j i : Step) :
    Mass hd (row hd i) (fun ξ => fieldEntry hd j i ξ ^ 2) (oneFieldBudget j i) := by
  by_cases h : j = i
  · subst j
    simp only [oneFieldBudget,ite_true,earlierBudget,lt_self_iff_false,ite_false,add_zero]
    exact current_mass hd i
  rw [oneFieldBudget,ite_eq_right h,zero_add]
  by_cases h' : stepHead j < stepHead i
  · exact earlier_mass hd h'
  have hz (ξ : Ambient d) : fieldEntry hd j i ξ = 0 :=
    by_contra fun hn => (field_order hd hn).elim h' h
  rw [earlierBudget,ite_eq_right (show ¬j.val/2 < i.val/2 from h')]
  simp only [hz,zero_pow (by decide : 2 ≠ 0)]
  exact Mass.zero _ _


end StrictPolya.Rows
end
end

/-! ## Mass of the active output fields and reciprocal input shares -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ}

def fieldPower (hd : 100000000 ≤ d) (i : Step) (ξ : Ambient d) :=
  ∑ j, fieldEntry hd j i ξ ^ 2

def fieldBudget (n : ℕ) : ℝ := turnRate^2 * 0.045001 *
  (4.04 * 0.7343^n + 2*0.287*1.40 *
    ∑ j ∈ Finset.range n, 0.7343^j * 0.7935^(n-j-1))

theorem fieldBudget_pos (n : ℕ) : 0 < fieldBudget n := by
  have := turnRate_pos
  unfold fieldBudget
  positivity

theorem fieldPower_nonneg (hd : 100000000 ≤ d) (i : Step) (ξ : Ambient d) :
    0 ≤ fieldPower hd i ξ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem fieldPower_measurable (hd : 100000000 ≤ d) (i : Step) :
    Measurable (fieldPower hd i) := by
  unfold fieldPower
  apply Finset.measurable_sum
  exact fun j _ => (fieldEntry_measurable hd j i).pow_const 2

theorem sum_earlierBudget {n : ℕ} (hn : n ≤ 50) :
    (∑ j ∈ Finset.range 50, earlierBudget j n) =
      turnRate^2 * (0.287*0.045001) * 1.40 *
        ∑ j ∈ Finset.range n, 0.7343^j * 0.7935^(n-j-1) := by
  rw [← Finset.sum_range_add_sum_Ico _ hn]
  have hz : ∑ j ∈ Finset.Ico n 50, earlierBudget j n = 0 :=
    Finset.sum_eq_zero fun j hj => ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hj).1)
  rw [hz,add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [earlierBudget,ite_eq_left (Finset.mem_range.mp hj)]
  ring

theorem sum_oneFieldBudget (i : Step) :
    (∑ j, oneFieldBudget j i) = fieldBudget (i.val/2) := by
  unfold oneFieldBudget
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq' _ _ (fun _ => currentBudget (i.val/2)),
    ite_eq_left (Finset.mem_univ _),sum_steps (fun m => earlierBudget m (i.val/2)),
    sum_earlierBudget (show i.val/2 ≤ 50 from (stepHead_lt i).le)]
  unfold fieldBudget currentBudget
  ring

theorem field_mass (hd : 100000000 ≤ d) (i : Step) :
    Mass hd (row hd i) (fieldPower hd i) (fieldBudget (i.val/2)) := by
  rw [← sum_oneFieldBudget]
  exact Mass.sum (p := fun j ξ => fieldEntry hd j i ξ ^ 2) Finset.univ
    (fun j _ => field_entry_mass hd j i)

theorem fieldBudget_closed (n : ℕ) :
    fieldBudget n = turnRate^2 * 0.045001 *
      (4.04 * 0.7343^n + (2*0.287*1.40/(0.7343-0.7935)) * (0.7343^n - 0.7935^n)) := by
  have h := geom_sum₂_mul (0.7343:ℝ) 0.7935 n
  have he : (∑ j ∈ Finset.range n, (0.7343:ℝ)^j * 0.7935^(n-j-1)) =
      (0.7343^n - 0.7935^n)/(0.7343 - 0.7935) := by
    rw [eq_div_iff (by norm_num)]
    simp_rw [Nat.sub_right_comm n _ 1]
    exact h
  rw [fieldBudget,he]
  ring

def budgetSeries (t : ℝ) := turnRate^2 * 0.045001 *
  (4.04 * (1 - 0.7343 * t)⁻¹ +
    (2*0.287*1.40/(0.7343-0.7935)) * ((1-0.7343*t)⁻¹ - (1-0.7935*t)⁻¹))

theorem fieldBudget_hasSum {t : ℝ} (ht : 0 ≤ t) (ht' : 0.7935*t < 1) :
    HasSum (fun n => fieldBudget n * t^n) (budgetSeries t) := by
  have h₁ := hasSum_geometric_of_lt_one (r := 0.7343*t) (by positivity)
    (by linarith only [ht,ht'])
  have h₂ := hasSum_geometric_of_lt_one (r := 0.7935*t) (by positivity) ht'
  have he : (fun n => fieldBudget n * t^n) =
      (fun n => turnRate^2 * 0.045001 *
      (4.04 * (0.7343*t)^n +
        (2*0.287*1.40/(0.7343-0.7935)) * ((0.7343*t)^n - (0.7935*t)^n))) := by
    funext n
    rw [fieldBudget_closed,mul_pow,mul_pow]
    ring
  rw [he]
  exact ((h₁.mul_left _).add ((h₁.sub h₂).mul_left _)).mul_left _

theorem fieldBudget_sum {t : ℝ} (ht : 0 ≤ t) (ht' : 0.7935*t < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, fieldBudget k * t^k ≤ budgetSeries t := by
  have h := fieldBudget_hasSum ht ht'
  exact (h.summable.sum_le_tsum _
    (fun k _ => mul_nonneg (fieldBudget_pos k).le (pow_nonneg ht _))).trans_eq h.tsum_eq

theorem fieldBudget_first (n : ℕ) : ∑ k ∈ Finset.range n, fieldBudget k ≤ 410 := by
  have h := fieldBudget_sum (t := 1) (by norm_num) (by norm_num) n
  simp only [one_pow,mul_one] at h
  apply h.trans
  unfold budgetSeries
  have hK := pow_le_pow_left₀ turnRate_pos.le turnRate_lt.le 2
  linarith only [hK]

theorem fieldBudget_weighted (n : ℕ) :
    ∑ k ∈ Finset.range n, fieldBudget k * (1/0.9)^k ≤ 863 := by
  apply (fieldBudget_sum (t:=1/0.9) (by norm_num) (by norm_num) n).trans
  unfold budgetSeries
  have hK := pow_le_pow_left₀ turnRate_pos.le turnRate_lt.le 2
  linarith only [hK]

theorem sum_field_shares :
    (∑ i : Step, fieldBudget (i.val/2) / inputShare i) ≤ 34600 := by
  calc
    _ ≤ ∑ i : Step, 20 * (fieldBudget (i.val/2) * (1/0.9)^(i.val/2)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [div_eq_mul_inv,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (inputShare_reciprocal i) (fieldBudget_pos _).le
    _ ≤ _ := by
      rw [← Finset.mul_sum,sum_steps (fun n => fieldBudget n * (1/0.9)^n)]
      linarith only [fieldBudget_weighted 50]


end StrictPolya.Rows
end
end

/-! ## Finite sums and first moments of geometric majorants -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real
variable {p a b : ℝ}

theorem geom_series (hp : 0 ≤ p) (hp' : p < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, p^j ≤ (1-p)⁻¹ := by
  have h := hasSum_geometric_of_lt_one hp hp'
  exact (h.summable.sum_le_tsum _ (fun j _ => pow_nonneg hp _)).trans_eq h.tsum_eq

theorem geom_series_weighted (hp : 0 ≤ p) (hp' : p < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j:ℝ)+1) * p^j ≤ 1/(1-p)^2 := by
  have h₁ := hasSum_geometric_of_lt_one hp hp'
  have h₂ := hasSum_coe_mul_geometric_of_norm_lt_one (r := p)
    (by rwa [Real.norm_eq_abs,abs_of_nonneg hp])
  simp_rw [add_mul,one_mul]
  rw [Finset.sum_add_distrib]
  have h₂' := (h₂.summable.sum_le_tsum (Finset.range n)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp j))).trans_eq h₂.tsum_eq
  apply (add_le_add h₂' (geom_series hp hp' n)).trans
  have hne : 1 - p ≠ 0 := sub_ne_zero.mpr hp'.ne'
  apply le_of_eq
  field_simp
  ring

theorem geom_series_affine (hp : 0 ≤ p) (hp' : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    ∑ j ∈ Finset.range n, (a*((j:ℝ)+1)+b) * p^j ≤ a * (1/(1-p)^2) + b * (1-p)⁻¹ := by
  simp_rw [add_mul,mul_assoc]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (geom_series_weighted hp hp' n) ha)
    (mul_le_mul_of_nonneg_left (geom_series hp hp' n) hb)

theorem geom_first_sum {f : ℕ → ℝ} (hp : 0 ≤ p) (hp' : p < 1) (ha : 0 ≤ a) (n : ℕ)
    (h : ∀ j < n, f j ≤ a * p^j) : ∑ j ∈ Finset.range n, f j ≤ a * (1-p)⁻¹ := by
  refine (Finset.sum_le_sum (fun j hj => h j (Finset.mem_range.mp hj))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (geom_series hp hp' n) ha

theorem geom_indexed_sum {f : ℕ → ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ)
    (h : ∀ j < n, f j ≤ a * p^j) :
    ∑ j ∈ Finset.range n, (((j:ℝ)+1)+b)*f j ≤ a * (1/(1-p)^2 + b * (1-p)⁻¹) := by
  have hh (j : ℕ) (hj : j < n) :
      (((j:ℝ)+1)+b)*f j ≤ a * ((1*((j:ℝ)+1)+b)*p^j) := by
    rw [one_mul,mul_left_comm a]
    exact mul_le_mul_of_nonneg_left (h j hj) (by positivity)
  refine (Finset.sum_le_sum (fun j hj => hh j (Finset.mem_range.mp hj))).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ ha
  simpa only [one_mul] using geom_series_affine hp hp' zero_le_one hb n

theorem sum_sqrt_product {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    {A B : ℝ} (ha : ∑ i ∈ s, f i ≤ A) (hb : ∑ i ∈ s, g i ≤ B) :
    ∑ i ∈ s, √(f i) * √(g i) ≤ √(A * B) := by
  have hh := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => √(f i)) (fun i => √(g i))
  simp_rw [Real.sq_sqrt (hf _),Real.sq_sqrt (hg _)] at hh
  have h₀ := Finset.sum_nonneg (s:=s) (fun i _ => hf i)
  rw [Real.sqrt_mul (h₀.trans ha)]
  exact hh.trans (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))


end StrictPolya.Rows
end
end

/-! ## Geometric estimates for the unsigned row weights -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real

def rootMass (d j : ℕ) := √(baseMass d j)
theorem rootMass_pos (d j : ℕ) : 0 < rootMass d j := sqrt_pos.mpr (baseMass_pos _ _)
theorem rootMass_sq (d j : ℕ) : rootMass d j ^ 2 = baseMass d j := sq_sqrt (baseMass_pos _ _).le

theorem preMiss_first {j : ℕ} (hj : j ≤ 50) : preMissProb j = 0.7935 ^ j := by
  unfold preMissProb
  calc
    _ = ∏ _ ∈ Finset.range j, (0.7935:ℝ) := by
      exact Finset.prod_congr rfl fun k hk =>
        ite_eq_left (lt_of_lt_of_le (Finset.mem_range.mp hk) hj)
    _ = _ := by rw [Finset.prod_const,Finset.card_range]

theorem baseMass_first (d : ℕ) {j : ℕ} (hj : j < 50) :
    baseMass d j = 0.7935^j * 1.40 := by
  rw [baseMass,preMiss_first hj.le,ownMass,ite_eq_left hj]

theorem preMiss_later (n : ℕ) :
    preMissProb (50+n) = 0.7935^50 * 0.70^n := by
  rw [preMissProb,Finset.prod_range_add,← preMiss_first (le_refl 50)]
  have h (j : ℕ) : missProb (50+j) = 0.70 := ite_eq_right (by omega)
  simp_rw [h]
  rw [Finset.prod_const,Finset.card_range]
  rfl

theorem widthRatio_later (d n : ℕ) :
    (0.94:ℝ)^n / 1.6 ≤ widthRatio (shiftWidth d (50+n)) := by
  rw [widthRatio,shiftWidth,ite_eq_right (by omega : ¬50+n < 50),Nat.add_sub_cancel_left]
  apply le_trans (b := 0.45 * 0.94^n / 0.72)
  · exact le_of_eq (by ring)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  split
  · exact le_max_left _ _
  · exact le_add_of_nonneg_right (by positivity)

theorem baseMass_later (d n : ℕ) :
    baseMass d (50+n) ≤ 0.0064^2 * (0.864^2)^n := by
  rw [baseMass,preMiss_later,ownMass,ite_eq_right (by omega : ¬50+n < 50)]
  have hw := widthRatio_later d n
  calc
    _ ≤ (0.7935^50 * 0.70^n * (2.69/(0.94^n/1.6)):ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hw) (by positivity)
    _ = ((0.7935^50 * 2.69 * 1.6) * (0.70/0.94)^n:ℝ) := by rw [div_pow]; ring
    _ ≤ _ := by
      exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (by positivity) (by positivity)

theorem rootMass_first (d : ℕ) {j : ℕ} (hj : j < 50) :
    rootMass d j ≤ 1.184 * 0.891^j := by
  rw [rootMass,baseMass_first d hj,sqrt_le_iff,mul_pow,mul_comm (0.7935^j : ℝ),pow_right_comm]
  exact ⟨by positivity,mul_le_mul (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)⟩

theorem rootMass_later (d n : ℕ) :
    rootMass d (50+n) ≤ 0.0064 * 0.864^n := by
  rw [rootMass,sqrt_le_iff,mul_pow,pow_right_comm]
  exact ⟨by positivity,baseMass_later d n⟩

theorem rootMass_sum (d : ℕ) : ∑ j ∈ Finset.range 1500, rootMass d j ≤ 11 := by
  rw [show 1500 = 50 + 1450 from rfl,Finset.sum_range_add]
  have h₁ := geom_first_sum (p:=0.891) (a:=1.184) (by norm_num) (by norm_num) (by norm_num)
    50 (fun _ hj => rootMass_first d hj)
  have h₂ := geom_first_sum (p:=0.864) (a:=0.0064) (f:=fun j => rootMass d (50+j))
    (by norm_num) (by norm_num) (by norm_num) 1450 (fun _ _ => rootMass_later d _)
  exact (add_le_add h₁ h₂).trans (by norm_num)

theorem rootMass_weighted (d : ℕ) :
    ∑ j ∈ Finset.range 1500, ((j:ℝ)+1)*rootMass d j ≤ 105 := by
  rw [show 1500 = 50 + 1450 from rfl,Finset.sum_range_add]
  have h₁ := geom_indexed_sum (p:=0.891) (a:=1.184) (b:=0)
    (by norm_num) (by norm_num) (by norm_num) le_rfl 50 (fun _ hj => rootMass_first d hj)
  have h₂ := geom_indexed_sum (p:=0.864) (a:=0.0064) (b:=50)
    (f:=fun j => rootMass d (50+j))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1450 (fun _ _ => rootMass_later d _)
  simp only [add_zero] at h₁
  have he (j : ℕ) : ((50+j:ℕ):ℝ) + 1 = (j:ℝ)+1+50 := by push_cast; ring
  simp_rw [he]
  exact (add_le_add h₁ h₂).trans (by norm_num)

theorem baseMass_sum (d : ℕ) : ∑ j ∈ Finset.range 1500, baseMass d j ≤ 7 := by
  rw [show 1500 = 50 + 1450 from rfl,Finset.sum_range_add]
  have h₁ := geom_first_sum (p:=0.7935) (a:=1.40) (f:=baseMass d)
    (by norm_num) (by norm_num) (by norm_num) 50 (fun j hj => by
      rw [baseMass_first d hj,mul_comm])
  have h₂ := geom_first_sum (p:=0.864^2) (a:=0.0064^2) (f:=fun j => baseMass d (50+j))
    (by norm_num) (by norm_num) (by norm_num) 1450 (fun _ _ => baseMass_later d _)
  exact (add_le_add h₁ h₂).trans (by norm_num)


end StrictPolya.Rows
end
end

/-! ## Second moment after averaging the principal displacement -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

def gaussMoment (t e z x : ℝ) := gaussSample t e z x * x^2

theorem gaussMoment_integral (t e z : ℝ) :
    ∫ x, gaussMoment t e z x = shiftDensity z * (1/2 + (t*z+e)^2) := by
  unfold gaussMoment gaussSample
  simp_rw [mul_assoc]
  rw [integral_const_mul,gaussDensity_translated]

theorem gaussMoment_integrable (t e : ℝ) :
    Integrable (Function.uncurry (gaussMoment t e))
      ((volume.restrict (Icc (-1:ℝ) 1)).prod volume) := by
  have hm : Continuous (Function.uncurry (gaussMoment t e)) :=
    (gaussSample_continuous t e).mul (continuous_snd.pow 2)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards with z
    simp only [Function.uncurry_def,gaussMoment,gaussSample,mul_assoc]
    exact (gaussDensity_translated_integrable (t*z+e)).const_mul _
  have he (z x : ℝ) : ‖Function.uncurry (gaussMoment t e) (z,x)‖ = gaussMoment t e z x :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (mul_nonneg
      (mul_nonneg (shiftDensity_nonneg _) (gaussDensity_pos _).le) (sq_nonneg _)))
  simp_rw [he,gaussMoment_integral]
  have hc : Continuous (fun z => shiftDensity z * (1/2 + (t*z+e)^2)) :=
    shiftDensity_continuous.mul (continuous_const.add
      (((continuous_const.mul continuous_id).add continuous_const).pow 2))
  exact hc.integrableOn_Icc

theorem shiftedGauss_sq_eq (t e x : ℝ) : shiftedGauss t e x * x^2 =
    ∫ z in Icc (-1:ℝ) 1, gaussMoment t e z x := by
  rw [shiftedGauss_eq,← integral_mul_const]
  rfl

theorem shiftedGauss_second_integrable (t e : ℝ) :
    Integrable (fun x => shiftedGauss t e x * x^2) := by
  simp_rw [shiftedGauss_sq_eq]
  exact (gaussMoment_integrable t e).integral_prod_right

theorem shiftedGauss_second (t e : ℝ) :
    ∫ x, shiftedGauss t e x * x^2 = 1/2 + t^2/15 + e^2 := by
  simp_rw [shiftedGauss_sq_eq]
  rw [← integral_integral_swap (gaussMoment_integrable t e)]
  simp_rw [gaussMoment_integral]
  exact shifted_second t e

theorem shiftedGauss_sq_cost {t e : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 0.72) (he : |e| ≤ 0.00025) :
    AxisCost (shiftedGauss t e) (fun x => x^2) (0.68*0.7935) := by
  refine ⟨shiftedGauss_second_integrable _ _,?_⟩
  rw [shiftedGauss_second]
  linarith only [pow_le_pow_left₀ ht ht' 2,pow_le_pow_left₀ (abs_nonneg _) he 2,
    sq_abs e]


end StrictPolya.Rows
end
end

/-! ## Second moments on the first coordinates of each output -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set Multipliers

variable {d : ℕ} {l : Fin (4*d)} {c : ℝ}

theorem Mass.of_axis (hd : 100000000 ≤ d) (hl : head (some l))
    (j : HeadIndex) {p : Ambient d → ℝ} {f : ℝ → ℝ}
    (hp : Measurable p) (hpn : ∀ ξ, 0 ≤ p ξ)
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hle : ∀ ξ ∈ support (some l), p ξ ≤ f (ξ (headEmbed hd j)))
    (h : ∀ δ : HeadIndex → ℝ, (∀ k, |δ k| ≤ 0.00025) →
      AxisCost (effective hd hl δ j) f (c * axisBase d (ownIndex hd hl) j)) :
    Mass hd (some l) p (c * baseMass d (axis l)) := by
  let F := Function.update (fun _ : HeadIndex => fun _ : ℝ => (1:ℝ)) j f
  let b (k : HeadIndex) := atAxis j c k * axisBase d (ownIndex hd hl) k
  refine Mass.of_product hd hl (f := F) (b := b) hp hpn ?_ ?_ ?_ ?_ ?_
  · intro k
    by_cases hk : k = j
    · rw [hk,show F j = f from Function.update_self _ _ _]
      exact hf
    · unfold F
      rw [Function.update_of_ne hk]
      exact measurable_const
  · intro k x
    by_cases hk : k = j
    · rw [hk,show F j = f from Function.update_self _ _ _]
      exact hfn x
    · unfold F
      rw [Function.update_of_ne hk]
      exact zero_le_one
  · intro ξ hξ
    unfold productTest F
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _),Function.update_self]
    · exact hle ξ hξ
    · intro k _ hk
      rw [Function.update_of_ne hk]
  · intro δ hδ k
    unfold F b atAxis
    by_cases hk : k = j
    · rw [hk,Function.update_self,ite_eq_left rfl]
      exact h δ hδ
    · rw [Function.update_of_ne hk,ite_eq_right hk,one_mul]
      exact axisCost_base hd hl hδ k
  · unfold b
    rw [Finset.prod_mul_distrib,prod_atAxis,product_axisBase,ownIndex_val]

theorem own_axis_bound (hd : 100000000 ≤ d) (hl : head (some l))
    {ξ : Ambient d} (hξ : ξ ∈ support (some l)) : |ξ (axis l)| ≤ 2.4 := by
  have hx := ownDensity_mem hd hl hξ
  rw [← abs_signedCoord l,abs_of_nonneg]
  · exact hx.2
  · exact le_trans (by norm_num) ((lowerEdge_bounds _).1.trans hx.1)

theorem axis_moment (hd : 100000000 ≤ d) (hl : head (some l))
    {j : HeadIndex} (hj : j.val < 50) :
    Mass hd (some l) (fun ξ => ξ (headEmbed hd j) ^ 2)
      ((0.68 + (if j = ownIndex hd hl then (2.4:ℝ)^2 else 0)) * baseMass d (axis l)) := by
  have hm := ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) (headEmbed hd j)).pow 2).measurable
  by_cases he : j = ownIndex hd hl
  · rw [ite_eq_left he]
    refine ((head_mass hd hl).scale
      (by norm_num : (0:ℝ) ≤ 0.68 + 2.4^2)).dominated hm (fun _ => sq_nonneg _) ?_
    intro ξ hξ
    rw [mul_one,he,headEmbed_own,← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (own_axis_bound hd hl hξ) _).trans
      (le_add_of_nonneg_left (by norm_num))
  rw [ite_eq_right he,add_zero]
  refine Mass.of_axis hd hl j hm (fun _ => sq_nonneg _)
    (measurable_id.pow_const 2) (fun _ => sq_nonneg _) (fun _ _ => le_rfl) ?_
  intro δ hδ
  have ht := headData_of_index d j.isLt
  have h := (shiftedGauss_sq_cost ht.pos.le (ht.le.trans ht.T_le) (hδ j)).smaller
    (effective_measurable hd hl δ j) (effective_nonneg hd hl δ j)
    (effective_other hd hl δ he) (measurable_id.pow_const 2) (fun x => sq_nonneg x)
  apply h.mono
  rcases lt_or_gt_of_ne he with h|h
  · rw [axisBase_prior d h,missProb,ite_eq_left hj]
  · rw [axisBase_after d h]
    norm_num

def through (hd : 100000000 ≤ d) (i : Step) (ξ : Ambient d) :=
  ∑ j ∈ Finset.Iic (stepHead i), ξ (headEmbed hd j)^2

def momentBound (n : ℕ) : ℝ := 0.68 * (n+1) + 2.4^2

theorem momentBound_pos (n : ℕ) : 0 < momentBound n := by unfold momentBound; positivity

theorem through_mass (hd : 100000000 ≤ d) (hl : head (some l)) (i : Step) :
    Mass hd (some l) (through hd i) (momentBound (i.val/2) * baseMass d (axis l)) := by
  let b (j : HeadIndex) :=
    (0.68 + (if j = ownIndex hd hl then (2.4:ℝ)^2 else 0)) * baseMass d (axis l)
  refine (Mass.sum (p := fun j ξ => ξ (headEmbed hd j)^2) (b := b)
    (Finset.Iic (stepHead i)) (fun j hj => axis_moment hd hl
      (lt_of_le_of_lt (Fin.le_def.mp (Finset.mem_Iic.mp hj))
        (stepHead_lt i)))).mono ?_
  unfold b momentBound
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Fin.card_Iic,nsmul_eq_mul,
    Finset.sum_ite_eq' _ _ (fun _ => (2.4:ℝ)^2),Nat.cast_add,Nat.cast_one]
  apply mul_le_mul_of_nonneg_right _ (baseMass_pos _ _).le
  change (((i.val/2:ℕ):ℝ)+1)*0.68 + _ ≤ _
  split <;> ring_nf <;> linarith


end StrictPolya.Rows
end
end

/-! ## Summing field contributions with and without the opposite row weight -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real

def fieldMagnitude (n : ℕ) := (0.921 + √(momentBound n)) * √(fieldBudget n)

theorem fieldMagnitude_nonneg (n : ℕ) : 0 ≤ fieldMagnitude n := by
  unfold fieldMagnitude
  positivity

theorem sum_magnitude_pair {a b : ℕ → ℝ} {p c A : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hp : 0 ≤ p) (hp' : p < 1) (hc : 0 ≤ c)
    (h₁ : ∑ n ∈ Finset.range 50, a n ≤ A)
    (h₂ : ∀ n < 50, b n ≤ c * p ^ n) :
    (∑ n ∈ Finset.range 50, (0.921 + √(momentBound n)) * √(a n) * √(b n)) ≤
      0.921 * √(A * (c * (1-p)⁻¹)) +
        √(A * (c * (0.68 * (1/(1-p)^2) + 2.4^2 * (1-p)⁻¹))) := by
  have h₃ : ∑ n ∈ Finset.range 50, momentBound n * b n ≤
      c * (0.68 * (1/(1-p)^2) + 2.4^2 * (1-p)⁻¹) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (geom_series_affine hp hp' (by norm_num : (0:ℝ) ≤ 0.68) (sq_nonneg 2.4) 50) hc)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (h₂ n (Finset.mem_range.mp hn)) (momentBound_pos n).le
  have he (n : ℕ) : (0.921 + √(momentBound n)) * √(a n) * √(b n) =
      0.921 * (√(a n) * √(b n)) + √(a n) * √(momentBound n * b n) := by
    rw [sqrt_mul (momentBound_pos _).le]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (sum_sqrt_product ha hb h₁ (geom_first_sum hp hp' hc _ h₂)) (by norm_num))
    (sum_sqrt_product ha (fun i => mul_nonneg (momentBound_pos i).le (hb i)) h₁ h₃)

theorem fieldMagnitude_sum : ∑ n ∈ Finset.range 50, fieldMagnitude n ≤ 417 := by
  let a (n : ℕ) := fieldBudget n * (1/0.9)^n
  let b (n : ℕ) := (0.9:ℝ)^n
  have ha (n : ℕ) : 0 ≤ a n := mul_nonneg (fieldBudget_pos _).le (by positivity)
  have hb (n : ℕ) : 0 ≤ b n := by unfold b; positivity
  have he (n : ℕ) : fieldMagnitude n =
      (0.921 + √(momentBound n)) * √(a n) * √(b n) := by
    rw [mul_assoc,← sqrt_mul (ha n)]
    unfold a b
    rw [mul_assoc,← mul_pow,show (1:ℝ)/0.9 * 0.9 = 1 by norm_num,one_pow,mul_one]
    rfl
  simp_rw [he]
  apply (sum_magnitude_pair ha hb (p:=0.9) (c:=1)
    (by norm_num) (by norm_num) (by norm_num) (fieldBudget_weighted 50)
    (fun _ _ => (one_mul _).ge)).trans
  exact le_trans (b := (0.921:ℝ)*93 + 330)
    (add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr (by norm_num)) (by norm_num))
      (sqrt_le_iff.mpr (by norm_num))) (by norm_num)

theorem fieldMagnitude_diagonal (d : ℕ) :
    ∑ n ∈ Finset.range 50, fieldMagnitude n * rootMass d n ≤ 210 := by
  have hh (n : ℕ) (hn : n < 50) : baseMass d n ≤ 1.40 * 0.7935^n := by
    rw [baseMass_first d hn,mul_comm]
  unfold fieldMagnitude rootMass
  apply (sum_magnitude_pair (fun i => (fieldBudget_pos i).le)
    (fun i => (baseMass_pos d i).le) (by norm_num) (by norm_num) (by norm_num)
      (fieldBudget_first 50) hh).trans
  exact le_trans (b := (0.921:ℝ)*53 + 159)
    (add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr (by norm_num)) (by norm_num))
      (sqrt_le_iff.mpr (by norm_num))) (by norm_num)


end StrictPolya.Rows
end
end

/-! ## One vector component per unsigned axis -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Multipliers
variable {d : ℕ} (hd : 100000000 ≤ d)

def combined (i : Step) (j : HeadIndex) (ξ : Ambient d) : ℝ :=
  ∑ k : Step, if stepHead k = j then Rows.sign (step hd k) * fieldEntry hd k i ξ else 0

theorem combined_measurable (i : Step) (j : HeadIndex) : Measurable (combined hd i j) := by
  unfold combined
  apply Finset.measurable_sum
  intro k _
  by_cases he : stepHead k = j
  · simp only [he,ite_true]
    exact measurable_const.mul (fieldEntry_measurable hd k i)
  · simp only [he,ite_false]
    exact measurable_const

theorem combined_active {k i : Step} {ξ : Ambient d} (h : fieldEntry hd k i ξ ≠ 0)
    (j : HeadIndex) : combined hd i j ξ =
      if stepHead k = j then Rows.sign (step hd k) * fieldEntry hd k i ξ else 0 := by
  unfold combined
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  intro t _ ht
  have h₀ : fieldEntry hd t i ξ = 0 := by
    by_contra hn
    exact ht (fieldEntry_disjoint hd hn h)
  simp [h₀]

theorem combined_bound (i : Step) (j : HeadIndex) (ξ : Ambient d) :
    |combined hd i j ξ| ≤ turnRate := by
  by_cases h : ∃ k, fieldEntry hd k i ξ ≠ 0
  · obtain ⟨k,hk⟩ := h
    rw [combined_active hd hk]
    split
    · rw [abs_mul,sign_abs,one_mul]
      exact fieldEntry_bound hd k i ξ
    · rw [abs_zero]
      exact turnRate_pos.le
  · push Not at h
    simpa [combined,h] using turnRate_pos.le

theorem active_mem {k i : Step} {ξ : Ambient d} (h : fieldEntry hd k i ξ ≠ 0) :
    stepHead k ∈ Finset.Iic (stepHead i) := by
  rw [Finset.mem_Iic]
  rcases field_order hd h with h'|rfl
  · exact h'.le
  · exact le_rfl

theorem combined_sum_sq (i : Step) (ξ : Ambient d) :
    ∑ j ∈ Finset.Iic (stepHead i), combined hd i j ξ ^ 2 = fieldPower hd i ξ := by
  by_cases h : ∃ k, fieldEntry hd k i ξ ≠ 0
  · obtain ⟨k,hk⟩ := h
    rw [Finset.sum_eq_single_of_mem _ (active_mem hd hk),combined_active hd hk,
      ite_eq_left rfl,← sq_abs,abs_mul,sign_abs,one_mul,sq_abs,fieldPower,
      Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · intro t _ ht
      have h₀ : fieldEntry hd t i ξ = 0 := by
        by_contra hn
        exact ht (fieldEntry_disjoint hd hn hk)
      rw [h₀,zero_pow (by decide : 2 ≠ 0)]
    · intro j _ hj
      rw [combined_active hd hk,ite_eq_right (Ne.symm hj),zero_pow (by decide : 2 ≠ 0)]
  · push Not at h
    simp [combined,h,fieldPower]

theorem combined_action (i : Step) (ξ v : Ambient d) :
    ∑ j ∈ Finset.Iic (stepHead i), combined hd i j ξ * v (headEmbed hd j) =
      fieldAction hd (fields hd) i ξ v := by
  simp only [combined,Finset.sum_mul,fieldAction,fields_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : fieldEntry hd k i ξ = 0
  · simp [hk]
  rw [Finset.sum_eq_single_of_mem _ (active_mem hd hk),ite_eq_left rfl,stepHead_axis,signedCoord]
  · ring
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),zero_mul]

theorem fieldAction_bound (i : Step) (ξ : Ambient d) :
    (fieldAction hd (fields hd) i ξ ξ)^2 ≤ 0.921^2 * fieldPower hd i ξ := by
  rw [fieldAction_sq,fieldMoment,fieldPower,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : fieldEntry hd j i ξ = 0
  · simp [h]
  have hn : signedCoord (step hd j) ξ ≤ 0.921 := by
    by_contra! hh
    have h₁ : signedCoord (step hd j) ξ ∉ Icc 0.83 0.920001 :=
      fun hm => (show (0.920001:ℝ) < 0.921 by norm_num).not_ge (hh.le.trans hm.2)
    have h₂ : signedCoord (step hd j) ξ ∉ Icc 0.830001 0.920002 :=
      fun hm => (show (0.920002:ℝ) < 0.921 by norm_num).not_ge (hh.le.trans hm.2)
    simp [fieldEntry,lowerCos,lowerSin,h₁,h₂] at h
  rw [mul_comm _ (ξ _ ^ 2),← signedCoord_sq]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ((show (0:ℝ) ≤ 0.83 by norm_num).trans (fieldEntry_active hd h).2) hn _)
    (sq_nonneg _)

theorem fieldAction_sub (i : Step) (ξ v w : Ambient d) :
    fieldAction hd (fields hd) i ξ (v-w) =
      fieldAction hd (fields hd) i ξ v - fieldAction hd (fields hd) i ξ w := by
  simp only [fieldAction,signedCoord_sub,mul_sub,Finset.sum_sub_distrib]

theorem fieldAction_self_measurable (i : Step) :
    Measurable (fun ξ => fieldAction hd (fields hd) i ξ ξ) := by
  unfold fieldAction
  apply Finset.measurable_sum
  exact fun j _ => (fieldEntry_measurable hd j i).mul (signedCoord_measurable _)


end StrictPolya.Rows
end
end

/-! ## Uniform marginal bounds on each head row -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set Multipliers

variable {d : ℕ} {i : Fin (4*d)} {δ : HeadIndex → ℝ}

/-- Mass and two marginal estimates needed in the divided-difference bounds. -/
structure RowBound (hd : 100000000 ≤ d) (l : Index (4*d))
    (Z : Set (Ambient d)) (n : ℕ) (A : ℝ) : Prop where
  meas : MeasurableSet Z
  pos : 0 < A
  one : Mass hd l (Z.indicator fun _ => 1) A
  second : ∀ j : Fin d, j.val < n →
    Mass hd l (Z.indicator fun ξ => (ξ j)^2) (6*A)
  density : ∀ j : Fin d, j.val < n → ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
    Integrable f → Mass hd l (Z.indicator fun ξ => f (ξ j)) (3*A * ∫ x, f x)

structure AxisMarginal (r : ℝ → ℝ) (b : ℝ) : Prop where
  one : AxisCost r (fun _ => 1) b
  second : AxisCost r (fun x => x^2) (6*b)
  density : ∀ x, r x ≤ 3*b

theorem AxisMarginal.test {r : ℝ → ℝ} {b : ℝ} (h : AxisMarginal r b)
    (hr : Measurable r) (hn : ∀ x, 0 ≤ r x)
    {f : ℝ → ℝ} (hfn : ∀ x, 0 ≤ f x) (hfi : Integrable f) :
    AxisCost r f ((3 * ∫ x, f x)*b) := by
  have hc := AxisCost.of_density MeasurableSet.univ hr hn
    (m := 3*b) (fun x _ => h.density x) (integrableOn_univ.mpr hfi)
    (fun x _ => hfn x) (b := (3 * ∫ x, f x)*b) (by rw [setIntegral_univ]; exact le_of_eq (by ring))
  simpa only [indicator_univ] using hc

theorem ownDensity_eq_zero {x : ℝ} (hx : 2.4 < |x|) :
    ownDensity i x = 0 := by
  apply indicator_of_notMem
  intro h
  have h' : 0 ≤ Rows.sign i * x := by
    linarith only [(lowerEdge_bounds (axis i)).1, h.1]
  exact hx.not_ge (by simpa only [abs_mul,sign_abs,one_mul] using
    (show |Rows.sign i * x| ≤ 2.4 by rw [abs_of_nonneg h']; exact h.2))

theorem ownDensity_bound (hd : 100000000 ≤ d) (hi : head (some i)) (x : ℝ) :
    ownDensity i x ≤ 3*ownMass d (axis i) := by
  rw [← ownWeight_signed,ownMass]
  have h := headData_of_index d (head_axis hd hi)
  by_cases hj : (axis i).val < 50
  · simp only [lowerEdge,shiftWidth,hj,ite_true]
    exact (ownWeight_first_bound _).trans (by norm_num)
  · simp only [groupWidth,lowerEdge,hj,ite_false] at h ⊢
    rw [← mul_div_assoc]
    exact (ownWeight_bound h (axisDensity_second h) _).trans
      (div_le_div_of_nonneg_right (by norm_num) h.widthRatio_pos.le)

theorem axisBase_other {j a : HeadIndex} (hj : j ≠ a) (d : ℕ) :
    0.70 ≤ axisBase d a j := by
  rcases lt_or_gt_of_ne hj with h|h
  · rw [axisBase_prior d h,missProb]
    split <;> norm_num
  · rw [axisBase_after d h]
    norm_num

theorem effective_marginal (hd : 100000000 ≤ d) (hi : head (some i))
    (hδ : ∀ j, |δ j| ≤ 0.00025) (j : HeadIndex) :
    AxisMarginal (effective hd hi δ j) (axisBase d (ownIndex hd hi) j) := by
  refine ⟨axisCost_base hd hi hδ j,?_,?_⟩
  · by_cases hj : j = ownIndex hd hi
    · rw [hj,effective_own,axisBase_own,ownIndex_val]
      refine ((ownDensity_cost hd hi).scale (by norm_num : (0:ℝ) ≤ 6)).dominated
        (ownDensity_measurable hd hi) (measurable_id.pow_const 2)
        (fun x => mul_nonneg (ownDensity_nonneg hd hi _) (sq_nonneg _)) ?_
      intro x
      rcases le_or_gt |x| 2.4 with hx|hx
      · apply mul_le_mul_of_nonneg_left _ (ownDensity_nonneg hd hi _)
        nlinarith only [sq_abs x, pow_le_pow_left₀ (abs_nonneg _) hx 2]
      · rw [ownDensity_eq_zero hx, zero_mul, zero_mul]
    have ht := headData_of_index d j.isLt
    refine ((shiftedGauss_sq_cost ht.pos.le (ht.le.trans ht.T_le) (hδ j)).smaller
      (effective_measurable hd hi δ j) (effective_nonneg hd hi δ j)
      (effective_other hd hi δ hj) (measurable_id.pow_const 2) (fun x => sq_nonneg x)).mono ?_
    linarith only [axisBase_other hj d]
  · intro x
    by_cases hj : j = ownIndex hd hi
    · rw [hj,effective_own,axisBase_own,ownIndex_val]
      exact ownDensity_bound hd hi x
    apply (effective_other hd hi δ hj x).trans
    have h : ∀ y, |gaussDensity y| ≤ 0.565 := fun y => by
      rw [abs_of_pos (gaussDensity_pos y)]
      exact Early.gaussDensity_le_max y
    exact (le_abs_self _).trans ((shiftAverage_abs_le gaussDensity_continuous h _ _).trans
      (by linarith only [axisBase_other hj d]))


end StrictPolya.Rows
end
end

/-! ## Product tests for box-restricted row measures -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

variable {d : ℕ} {i : Fin (4*d)} {hd : 100000000 ≤ d}
  {B : HeadIndex → Set ℝ} {b : HeadIndex → ℝ} {Z : Set (Ambient d)}
  {A c : ℝ}

theorem AxisCost.on_set {r f : ℝ → ℝ} {s : Set ℝ} (h : AxisCost (s.indicator r) f c) :
    AxisCost r (s.indicator f) c := by
  unfold AxisCost at h ⊢
  simpa only [← indicator_mul_left, ← indicator_mul_right] using h

theorem Mass.of_box (hi : head (some i))
    (hZ : MeasurableSet Z) (hB : ∀ j, MeasurableSet (B j))
    (hsub : ∀ ξ ∈ Z, ∀ j, ξ (headEmbed hd j) ∈ B j)
    (h : ∀ δ : HeadIndex → ℝ, (∀ k, |δ k| ≤ 0.00025) → ∀ j,
      AxisMarginal ((B j).indicator (effective hd hi δ j)) (b j))
    (j : HeadIndex) {f : ℝ → ℝ} (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hc : ∀ δ : HeadIndex → ℝ, (∀ k, |δ k| ≤ 0.00025) →
      AxisCost ((B j).indicator (effective hd hi δ j)) f (c * b j)) :
    Mass hd (some i) (Z.indicator fun ξ => f (ξ (headEmbed hd j))) (c * ∏ k, b k) := by
  let F := fun k => (B k).indicator (fun x => atAxis j (f x) k)
  have hm : ∀ k, Measurable (F k) := by
    intro k
    apply Measurable.indicator _ (hB k)
    by_cases hk : k = j
    · simp only [atAxis,hk,ite_true]
      exact hf
    · simp only [atAxis,hk,ite_false]
      exact measurable_const
  have hn : ∀ k x, 0 ≤ F k x := by
    intro k
    refine indicator_nonneg (fun x _ => ?_)
    unfold atAxis
    split
    · exact hfn x
    · exact zero_le_one
  refine Mass.of_product hd hi (f := F) (b := fun k => atAxis j c k * b k)
    ((hf.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ)
      (headEmbed hd j)).measurable).indicator hZ)
    (indicator_nonneg (fun _ _ => hfn _)) hm hn ?_ ?_ ?_
  · intro ξ _
    by_cases hx : ξ ∈ Z
    · rw [indicator_of_mem hx,productTest,Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
      · simp only [F,headCoords_apply,indicator_of_mem (hsub ξ hx j),atAxis,ite_true,le_refl]
      · intro k _ hk
        simp only [F,headCoords_apply,indicator_of_mem (hsub ξ hx k),atAxis,hk,ite_false]
    · rw [indicator_of_notMem hx]
      exact productTest_nonneg hn _
  · intro δ hδ k
    apply AxisCost.on_set
    by_cases hk : k = j
    · simp only [atAxis,hk,ite_true]
      exact hc δ hδ
    · simp only [atAxis,hk,ite_false,one_mul]
      exact (h δ hδ k).one
  · rw [Finset.prod_mul_distrib,prod_atAxis]

theorem RowBound.of_marginals (hi : head (some i))
    (hZ : MeasurableSet Z) (hB : ∀ j, MeasurableSet (B j))
    (hsub : ∀ ξ ∈ Z, ∀ j, ξ (headEmbed hd j) ∈ B j)
    (h : ∀ δ : HeadIndex → ℝ, (∀ k, |δ k| ≤ 0.00025) → ∀ j,
      AxisMarginal ((B j).indicator (effective hd hi δ j)) (b j))
    (hp : 0 < A) (hA : ∏ k, b k = A) :
    RowBound hd (some i) Z 1500 A := by
  refine ⟨hZ,hp,?_,?_,?_⟩
  · have hh := Mass.of_box hi hZ hB hsub h 0 (f := fun _ => 1) measurable_const
      (fun _ => zero_le_one) (c := 1)
      (fun δ hδ => by rw [one_mul]; exact (h δ hδ 0).one)
    rwa [one_mul,hA] at hh
  · intro j hj
    rw [← hA]
    exact Mass.of_box hi hZ hB hsub h ⟨j.val,hj⟩ (f := fun x => x^2)
      (measurable_id.pow_const 2) (fun _ => sq_nonneg _) (fun δ hδ => (h δ hδ _).second)
  · intro j hj f hf hfn hfi
    rw [mul_right_comm,← hA]
    refine Mass.of_box hi hZ hB hsub h ⟨j.val,hj⟩ hf hfn ?_
    intro δ hδ
    exact (h δ hδ _).test ((effective_measurable hd hi _ _).indicator (hB _))
      (indicator_nonneg (fun _ _ => effective_nonneg hd hi _ _ _)) hfn hfi

theorem rowBound_head (hd : 100000000 ≤ d) (hi : head (some i)) :
    RowBound hd (some i) univ 1500 (baseMass d (axis i)) := by
  refine RowBound.of_marginals hi MeasurableSet.univ (B := fun _ => univ)
    (fun _ => MeasurableSet.univ) (fun _ _ _ => mem_univ _) (b := axisBase d (ownIndex hd hi))
    ?_ (baseMass_pos _ _) (product_axisBase d _)
  intro δ hδ j
  rw [indicator_univ]
  exact effective_marginal hd hi hδ j


end StrictPolya.Rows
end
end

/-! ## Marginal comparison by a pair of translated Gaussians -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

variable {r : ℝ → ℝ} {c b t : ℝ}

def pairDensity (c t x : ℝ) := c * (gaussDensity (x + -t) + gaussDensity (x + t))

theorem pairDensity_nonneg (hc : 0 ≤ c) (t x : ℝ) : 0 ≤ pairDensity c t x :=
  mul_nonneg hc (add_nonneg (gaussDensity_pos _).le (gaussDensity_pos _).le)

theorem pairDensity_integrable (c t : ℝ) : Integrable (pairDensity c t) :=
  ((gaussDensity_integrable.comp_add_right (-t)).add
    (gaussDensity_integrable.comp_add_right t)).const_mul c

theorem pairDensity_integral (c t : ℝ) : (∫ x, pairDensity c t x) = 2*c := by
  unfold pairDensity
  rw [integral_const_mul,integral_add (gaussDensity_integrable.comp_add_right (-t))
    (gaussDensity_integrable.comp_add_right t),integral_add_right_eq_self gaussDensity,
    integral_add_right_eq_self gaussDensity,gaussDensity_integral]
  ring

theorem pairDensity_second (c t : ℝ) :
    AxisCost (pairDensity c t) (fun x => x^2) (c*(1+2*t^2)) := by
  unfold AxisCost pairDensity
  simp_rw [mul_assoc,add_mul]
  have h₁ := gaussDensity_translated_integrable (-t)
  have h₂ := gaussDensity_translated_integrable t
  refine ⟨(h₁.add h₂).const_mul _,?_⟩
  rw [integral_const_mul,integral_add h₁ h₂,gaussDensity_translated,
      gaussDensity_translated]
  exact le_of_eq (by ring)

theorem pairDensity_bound (hc : 0 ≤ c) (t x : ℝ) : pairDensity c t x ≤ 2*c := by
  unfold pairDensity
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_right (by
    linarith only [Early.gaussDensity_le_max (x + -t),Early.gaussDensity_le_max (x+t)]) hc

theorem AxisMarginal.of_pair (hr : Measurable r) (hn : ∀ x, 0 ≤ r x) (hc : 0 ≤ c)
    (hle : ∀ x, r x ≤ pairDensity c t x)
    (h₁ : 2*c ≤ b) (h₂ : c*(1+2*t^2) ≤ 6*b) :
    AxisMarginal r b := by
  have ho : AxisCost (pairDensity c t) (fun _ => 1) b :=
    AxisCost.one (pairDensity_integrable _ _) ((pairDensity_integral _ _).trans_le h₁)
  refine ⟨ho.smaller hr hn hle measurable_const (fun _ => zero_le_one),
    ((pairDensity_second _ _).smaller hr hn hle (measurable_id.pow_const 2)
      (fun _ => sq_nonneg _)).mono h₂,?_⟩
  intro x
  exact ((hle x).trans (pairDensity_bound hc t x)).trans (by linarith only [hc,h₁])


end StrictPolya.Rows
end
end

/-! ## Suppression outside the first-coordinate window -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

variable {t x y e : ℝ}

theorem exp_tail : exp (-84) ≤ 1e-36 := by
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _),
    show (84 : ℝ) = (↑(84 : ℕ) * (1 : ℝ)) by norm_num,exp_natCast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (by linarith only [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 84) (by norm_num))
  norm_num

theorem gaussDensity_tail (h : y^2 + 84 ≤ x^2) :
    gaussDensity x ≤ 1e-36 * gaussDensity y := by
  unfold gaussDensity
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right exp_tail (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only [h]

theorem gaussDensity_pair {a : ℝ} (ha : |a| ≤ 0.72025) (hx : 9.95 < |x|) :
    gaussDensity (x+a) ≤ pairDensity 1e-36 9.2 x := by
  unfold pairDensity
  rcases lt_or_ge x 0 with hx'|hx'
  · rw [abs_of_neg hx'] at hx
    refine le_trans (gaussDensity_tail (y := x + 9.2) ?_)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (gaussDensity_pos _).le)
        (by norm_num))
    have h : (x+0.72025)^2 ≤ (x+a)^2 := by
      rw [← neg_sq (x+0.72025),← neg_sq (x+a)]
      exact pow_le_pow_left₀ (by linarith only [hx])
        (by linarith only [(abs_le.mp ha).2]) _
    linarith only [hx,h]
  · rw [abs_of_nonneg hx'] at hx
    refine le_trans (gaussDensity_tail (y := x + -9.2) ?_)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (gaussDensity_pos _).le)
        (by norm_num))
    have h : (x-0.72025)^2 ≤ (x+a)^2 :=
      pow_le_pow_left₀ (by linarith only [hx]) (by linarith only [(abs_le.mp ha).1]) _
    linarith only [hx,h]

theorem shiftedGauss_tail (ht : |t| ≤ 0.72) (he : |e| ≤ 0.00025)
    (hx : 9.95 < |x|) : shiftedGauss t e x ≤ pairDensity 1e-36 9.2 x := by
  have hm : Continuous (fun z => gaussSample t e z x) :=
    shiftDensity_continuous.mul (gaussDensity_continuous.comp (f := fun z => x + (t*z+e))
      (continuous_const.add ((continuous_const.mul continuous_id).add continuous_const)))
  rw [shiftedGauss_eq]
  apply le_trans (b := ∫ z in Icc (-1:ℝ) 1, shiftDensity z * pairDensity 1e-36 9.2 x)
  · refine setIntegral_mono_on hm.integrableOn_Icc
      (shiftDensity_integrable.integrableOn.mul_const _) measurableSet_Icc ?_
    intro z hz
    apply mul_le_mul_of_nonneg_left _ (shiftDensity_nonneg z)
    refine gaussDensity_pair ?_ hx
    exact (abs_add_le _ _).trans (by
      rw [abs_mul]
      exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hz)) he).trans
        (by linarith only [ht]))
  · rw [integral_mul_const,shiftDensity_integral_Icc,one_mul]


end StrictPolya.Rows
end
end

/-! ## Single-coordinate tails of the head row densities -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

variable {d : ℕ} {i : Fin (4*d)} {δ : HeadIndex → ℝ}

def outsideWindow : Set ℝ := {x | 9.95 < |x|}

theorem outsideWindow_measurable : MeasurableSet outsideWindow :=
  measurableSet_lt measurable_const measurable_id.abs

theorem outside_marginal (hd : 100000000 ≤ d) (hi : head (some i))
    (hδ : ∀ j, |δ j| ≤ 0.00025) (j : HeadIndex) :
    AxisMarginal (outsideWindow.indicator (effective hd hi δ j))
      (1e-33 * axisBase d (ownIndex hd hi) j) := by
  have hm := (effective_measurable hd hi δ j).indicator outsideWindow_measurable
  have hn : ∀ x, 0 ≤ outsideWindow.indicator (effective hd hi δ j) x :=
    indicator_nonneg (fun x _ => effective_nonneg hd hi _ _ x)
  by_cases hj : j = ownIndex hd hi
  · refine AxisMarginal.of_pair hm hn (t := 0) (by norm_num : (0:ℝ) ≤ 0) ?_ ?_ ?_
    · intro x
      refine le_trans (b := 0) ?_ (pairDensity_nonneg le_rfl _ _)
      by_cases hx : x ∈ outsideWindow
      · rw [indicator_of_mem hx,hj,effective_own,ownDensity_eq_zero
          (lt_trans (by norm_num) (show 9.95 < |x| from hx))]
      · rw [indicator_of_notMem hx]
    · linarith only [axisBase_pos d (ownIndex hd hi) j]
    · linarith only [axisBase_pos d (ownIndex hd hi) j]
  refine AxisMarginal.of_pair hm hn (t := 9.2) (by norm_num : (0:ℝ) ≤ 1e-36) ?_ ?_ ?_
  · intro x
    by_cases hx : x ∈ outsideWindow
    · rw [indicator_of_mem hx]
      have ht := headData_of_index d j.isLt
      exact (effective_other hd hi δ hj x).trans
        (shiftedGauss_tail ((abs_of_pos ht.pos).trans_le (ht.le.trans ht.T_le)) (hδ j) hx)
    · rw [indicator_of_notMem hx]
      exact pairDensity_nonneg (by norm_num) _ _
  · linarith only [axisBase_other hj d]
  · linarith only [axisBase_other hj d]

def singleTail (hd : 100000000 ≤ d) (k : HeadIndex) : Set (Ambient d) :=
  {ξ | ξ (headEmbed hd k) ∈ outsideWindow}

theorem singleTail_measurable (hd : 100000000 ≤ d) (k : HeadIndex) :
    MeasurableSet (singleTail hd k) :=
  outsideWindow_measurable.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) (headEmbed hd k)).measurable

theorem rowBound_singleTail (hd : 100000000 ≤ d) (hi : head (some i)) (k : HeadIndex) :
    RowBound hd (some i) (singleTail hd k) 1500 (1e-33 * baseMass d (axis i)) := by
  let B : HeadIndex → Set ℝ := fun j => if j = k then outsideWindow else univ
  let b := fun j => atAxis k 1e-33 j * axisBase d (ownIndex hd hi) j
  refine RowBound.of_marginals hi (singleTail_measurable hd k) (B := B) (b := b)
    ?_ ?_ ?_ (mul_pos (by norm_num) (baseMass_pos _ _)) ?_
  · intro j
    unfold B
    split
    · exact outsideWindow_measurable
    · exact MeasurableSet.univ
  · intro ξ hx j
    unfold B
    split
    next hj => rw [hj]; exact hx
    · exact mem_univ _
  · intro δ hδ j
    unfold B b atAxis
    by_cases hj : j = k
    · rw [ite_eq_left hj,ite_eq_left hj]
      exact outside_marginal hd hi hδ j
    · rw [ite_eq_right hj,ite_eq_right hj,indicator_univ,one_mul]
      exact effective_marginal hd hi hδ j
  · unfold b
    rw [Finset.prod_mul_distrib,prod_atAxis,product_axisBase,ownIndex_val]


end StrictPolya.Rows
end
end

/-! ## Tail Marginals -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

variable {d : ℕ} {i : Fin (4*d)} {l : Index (4*d)} {hd : 100000000 ≤ d}
    {A b : ℝ} {p : Ambient d → ℝ}

theorem exists_singleTail (hd : 100000000 ≤ d) {ξ : Ambient d}
    (hx : ξ ∈ (headWindow d)ᶜ) : ∃ j, ξ ∈ singleTail hd j := by
  change ¬(∀ j : Fin d, j.val < 1500 → |ξ j| ≤ 9.95) at hx
  push Not at hx
  obtain ⟨j,hj,h⟩ := hx
  exact ⟨⟨j.val,hj⟩,h⟩

theorem Mass.of_tails (hp : Measurable p) (hn : ∀ ξ, 0 ≤ p ξ) (hb : 0 ≤ b)
    (h : ∀ j : HeadIndex, Mass hd l ((singleTail hd j).indicator p) (1e-33*b)) :
    Mass hd l ((headWindow d)ᶜ.indicator p) (1e-29*b) := by
  have hs := Mass.sum (p := fun j => (singleTail hd j).indicator p) (b := fun _ => 1e-33*b)
    Finset.univ (fun j _ => h j)
  refine (hs.dominated (hp.indicator (headWindow_measurable d).compl)
    (indicator_nonneg (fun ξ _ => hn ξ)) ?_).mono ?_
  · intro ξ _
    have hp' : ∀ j ∈ (Finset.univ : Finset HeadIndex), 0 ≤ (singleTail hd j).indicator p ξ :=
      fun _ _ => indicator_nonneg (fun x _ => hn x) _
    by_cases hx : ξ ∈ (headWindow d)ᶜ
    · obtain ⟨k,hk⟩ := exists_singleTail hd hx
      rw [indicator_of_mem hx]
      exact (indicator_of_mem hk _).symm.trans_le
        (Finset.single_le_sum hp' (Finset.mem_univ k))
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg hp'
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [hb]

theorem rowBound_tail (hd : 100000000 ≤ d) (hi : head (some i)) :
    RowBound hd (some i) (headWindow d)ᶜ 1500 (1e-29 * baseMass d (axis i)) := by
  have hp := baseMass_pos d (axis i)
  refine ⟨(headWindow_measurable d).compl,mul_pos (by norm_num) hp,
    Mass.of_tails measurable_const (fun _ => zero_le_one) hp.le
      (fun k => (rowBound_singleTail hd hi k).one),?_,?_⟩
  · intro j hj
    rw [mul_left_comm]
    refine Mass.of_tails
      (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).pow 2).measurable)
      (fun _ => sq_nonneg _) (by positivity) ?_
    intro k
    rw [mul_left_comm]
    exact (rowBound_singleTail hd hi k).second _ hj
  · intro j hj f hf hfn hfi
    have h₀ : 0 ≤ ∫ x, f x := integral_nonneg (fun x => hfn x)
    rw [mul_left_comm, mul_assoc]
    refine Mass.of_tails (hf.comp
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable)
      (fun _ => hfn _) (by positivity) ?_
    intro k
    rw [← mul_assoc,mul_left_comm (1e-33:ℝ)]
    exact (rowBound_singleTail hd hi k).density _ hj _ hf hfn hfi


end StrictPolya.Rows
end
end
