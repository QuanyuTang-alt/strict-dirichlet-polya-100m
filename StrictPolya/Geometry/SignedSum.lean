/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.DiagonalBound
public import StrictPolya.Geometry.EarlyBounds
public import StrictPolya.Geometry.FrameTail
public import StrictPolya.Geometry.RowIntegral
public import StrictPolya.Rows.Fields
public import StrictPolya.Rows.HeadFields
public import StrictPolya.Rows.ModulationBound
public import StrictPolya.Rows.RampBounds
public import StrictPolya.Times
import Mathlib.Tactic

/-! # Signed coefficients and bounds on the angular components -/

/-! ## Coefficients for signed perturbations on the ellipse -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}

def eligible (j i : Step) : Prop := j = i ∨ j.val / 2 < i.val / 2

def pairs (i : Step) : Finset Step := Finset.univ.filter fun j => eligible j i

@[simp] theorem mem_pairs : j ∈ pairs i ↔ eligible j i := by simp [pairs]

def U (n : ℕ) : ℝ := 0.45 * 0.7935^n

def V (m n : ℕ) : ℝ :=
  0.045001 * 0.7343^m * (if m = n then 0.565 else 0.287 * U (n-m-1))

def charge (m n : ℕ) : ℝ :=
  turnRate^2 * (if m = n then 1 else 2) + (2*m*0.295)/(0.002*0.7343)

def G (m n : ℕ) : ℝ := V m n * charge m n

def tail : ℝ := 10^(-14:ℤ)

def wCost (i : Step) := 1.71 * U (i.val/2) + tail

def cCost (j i : Step) := 1.71 * V (j.val/2) (i.val/2) + tail

def gcCost (j i : Step) := 1.71 * G (j.val/2) (i.val/2) + 4*tail

def gwCost (i : Step) := 1.71 * turnRate^2 * U (i.val/2) + 4*tail

def entryCost (j i : Step) :=
  turnRate * √(wCost i * gcCost j i) + turnRate * √(cCost j i * gwCost i) +
    2 * turnRate^2 * cCost j i

theorem turnRate_le : turnRate ≤ 17.454 := by
  unfold turnRate
  norm_num; linarith [pi_lt_d4]

theorem turnRate_sq : turnRate^2 ≤ 305 :=
  (pow_le_pow_left₀ turnRate_pos.le turnRate_le 2).trans (by norm_num)

theorem U_nonneg (n : ℕ) : 0 ≤ U n := by unfold U; positivity

theorem U_le (n : ℕ) : U n ≤ 1 :=
  (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 0.45)
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 0.7935) (by norm_num) (n:=n))).trans (by norm_num)

theorem V_nonneg (m n : ℕ) : 0 ≤ V m n := by unfold V U; split <;> positivity

theorem V_le (m n : ℕ) : V m n ≤ 1 := by
  unfold V
  refine le_trans (mul_le_of_le_one_left ?_ ((mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (by norm_num))) ?_
  · unfold U; split <;> positivity
  · split
    · norm_num
    · exact (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 0.287)
        (U_le _)).trans (by norm_num)

theorem charge_nonneg (m n : ℕ) : 0 ≤ charge m n := by unfold charge; split <;> positivity

theorem charge_le (m n : ℕ) :
    charge m n ≤ (if m = n then 305 else 610) + 402*m := by
  unfold charge
  split <;> norm_num <;> linarith [turnRate_sq, Nat.cast_nonneg (α:=ℝ) m]

theorem G_nonneg (m n : ℕ) : 0 ≤ G m n := mul_nonneg (V_nonneg m n) (charge_nonneg m n)

theorem G_le {m : ℕ} (hm : m < 50) (n : ℕ) : G m n ≤ 21000 := by
  apply (mul_le_of_le_one_left (charge_nonneg m n) (V_le m n)).trans
  have h : (m:ℝ) ≤ 50 := by exact_mod_cast hm.le
  apply (charge_le m n).trans
  split <;> linarith

theorem tail_pos : 0 < tail := by unfold tail; positivity

theorem wCost_nonneg (i : Step) : 0 ≤ wCost i :=
  add_nonneg (mul_nonneg (by norm_num) (U_nonneg _)) tail_pos.le

theorem cCost_nonneg (j i : Step) : 0 ≤ cCost j i :=
  add_nonneg (mul_nonneg (by norm_num) (V_nonneg _ _)) tail_pos.le

theorem gcCost_nonneg (j i : Step) : 0 ≤ gcCost j i :=
  add_nonneg (mul_nonneg (by norm_num) (G_nonneg _ _)) (mul_nonneg (by norm_num) tail_pos.le)

theorem gwCost_nonneg (i : Step) : 0 ≤ gwCost i :=
  add_nonneg (mul_nonneg (by positivity) (U_nonneg _)) (mul_nonneg (by norm_num) tail_pos.le)

theorem entryCost_nonneg (j i : Step) : 0 ≤ entryCost j i := by
  have := turnRate_pos
  have := cCost_nonneg j i
  unfold entryCost
  positivity


end SignedPrice

end StrictPolya
end
end

/-! ## Rational majorants for the signed-row square roots -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}

theorem sqrt_perturb {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1.71) (hy' : y ≤ 1.71 * 21000) :
    √((x+tail)*(y+4*tail)) ≤ √(x*y) + 0.00002 := by
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have he := sq_sqrt (mul_nonneg hx hy)
  unfold tail
  norm_num at hx' hy' ⊢
  nlinarith only [he, hx', hy', sqrt_nonneg (x*y)]

theorem entryCost_le (j i : Step) :
    entryCost j i ≤ 0.001 + 1.71 *
      ((17.454 * √(charge (j.val/2) (i.val/2)) + 305) *
       √(U (i.val/2) * V (j.val/2) (i.val/2)) + 610 * V (j.val/2) (i.val/2)) := by
  let m := j.val/2
  let n := i.val/2
  have hm : m < 50 := by unfold m; omega
  have hu := U_nonneg n
  have hv := V_nonneg m n
  have hg := G_nonneg m n
  have hk := turnRate_pos
  have h₁ : √(wCost i * gcCost j i) ≤
      1.71 * √(U n * V m n) * √(charge m n) + 0.00002 := by
    refine le_trans (sqrt_perturb (x:=1.71*U n) (y:=1.71*G m n)
      (by positivity) (by positivity) (mul_le_of_le_one_right (by norm_num) (U_le n))
      (mul_le_mul_of_nonneg_left (G_le hm n) (by norm_num))) ?_
    rw [show 1.71 * U n * (1.71 * G m n) = (1.71:ℝ)^2 * (U n * V m n) * charge m n by
      unfold G; ring,sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_sq (by norm_num)]
  have h₂ : √(cCost j i * gwCost i) ≤
      1.71 * √(U n * V m n) * turnRate + 0.00002 := by
    refine le_trans (sqrt_perturb (x:=1.71*V m n) (y:=1.71*turnRate^2 * U n)
      (by positivity) (by positivity) (mul_le_of_le_one_right (by norm_num) (V_le m n))
      ((mul_le_of_le_one_right (by positivity) (U_le n)).trans
        (mul_le_mul_of_nonneg_left (turnRate_sq.trans (by norm_num)) (by norm_num)))) ?_
    rw [show 1.71 * V m n * (1.71 * turnRate^2 * U n) =
      (1.71:ℝ)^2 * (U n * V m n) * turnRate^2 by ring,
      sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_sq (by norm_num),sqrt_sq hk.le]
  unfold entryCost
  apply le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ hk.le)
    (mul_le_mul_of_nonneg_left h₂ hk.le)) (le_refl _))
  change _ + _ * (1.71 * V m n + tail) ≤
    0.001 + 1.71 * ((17.454 * √(charge m n) + 305) * √(U n * V m n) + 610 * V m n)
  calc
    _ = (0.00004 * turnRate + 2 * turnRate^2 * tail) +
      1.71 * ((turnRate * √(charge m n) + turnRate^2) *
        √(U n * V m n) + 2 * turnRate^2 * V m n) := by ring
    _ ≤ _ := by
      have h : 2*turnRate^2 ≤ 610 := by linarith [turnRate_sq]
      have ht : 0.00004 * turnRate + 2 * turnRate^2 * tail ≤ 0.001 := by
        unfold tail
        norm_num
        linarith [turnRate_le]
      gcongr
      · exact turnRate_le
      · exact turnRate_sq

theorem radial_weight {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a*b ≤ x^2) (n : ℕ) : a^n * b^n ≤ (x^n)^2 := by
  rw [← mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (mul_nonneg ha hb) h _

theorem diagonal_root (m : ℕ) : √(U m * V m m) ≤ 0.107 * 0.7634^m := by
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [U,V,ite_eq_left rfl,mul_pow]
  have h := radial_weight (a:=0.7935) (b:=0.7343) (x:=0.7634)
    (by norm_num) (by norm_num) (by norm_num) m
  rw [show 0.45 * 0.7935^m * (0.045001 * 0.7343^m * 0.565:ℝ) =
    (0.45*0.045001*0.565) * (0.7935^m * 0.7343^m) by ring]
  gcongr
  norm_num

theorem off_root (m k : ℕ) : √(U (m+k+1) * V m (m+k+1)) ≤
    0.04556 * 0.7634^m * 0.7935^k := by
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [U,V,ite_eq_right (by omega : ¬m = m+k+1),show m+k+1-m-1=k by omega,U,
    pow_succ,pow_add,mul_pow,mul_pow]
  have h := radial_weight (a:=0.7935) (b:=0.7343) (x:=0.7634)
    (by norm_num) (by norm_num) (by norm_num) m
  calc
    _ = (0.45*0.045001*0.287*0.45*0.7935:ℝ) * (0.7935^m * 0.7343^m) *
        (0.7935^k)^2 := by ring
    _ ≤ _ := by gcongr; norm_num


end SignedPrice

end StrictPolya
end
end

/-! ## Diagonal and earlier-step budgets for signed perturbations -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}

def diagonal (m : ℕ) : ℝ := (132 + 16.1*m) * 0.7634^m + 26.6 * 0.7343^m

def earlier (m : ℕ) : ℝ := (63.2 + 6.3*m) * 0.7634^m + 6.1 * 0.7343^m

def remaining (m n : ℕ) : ℝ := if m < n then earlier m * 0.7935^(n-m-1) else 0

theorem diagonal_nonneg (m : ℕ) : 0 ≤ diagonal m := by unfold diagonal; positivity

theorem earlier_nonneg (m : ℕ) : 0 ≤ earlier m := by unfold earlier; positivity

theorem remaining_nonneg (m n : ℕ) : 0 ≤ remaining m n := by unfold remaining earlier; split <;> positivity

theorem diagonal_charge (m : ℕ) :
    1.71 * (17.454 * √(charge m m) + 305) * 0.107 ≤ 132 + 16.1*m := by
  have h := charge_le m m
  rw [ite_eq_left rfl] at h
  have hs : 80*√(charge m m) ≤ 1905 + 402*m := by
    nlinarith only [h,sq_nonneg (√(charge m m)-40),sq_sqrt (charge_nonneg m m)]
  linarith only [hs, Nat.cast_nonneg (α:=ℝ) m]

theorem off_charge {m n : ℕ} (h : m < n) :
    1.71 * (17.454 * √(charge m n) + 305) * 0.04556 ≤ 63.2 + 6.3*m := by
  have hh := charge_le m n
  rw [ite_eq_right h.ne] at hh
  have hs : 88*√(charge m n) ≤ 2546 + 402*m := by
    nlinarith only [hh,sq_nonneg (√(charge m n)-44),sq_sqrt (charge_nonneg m n)]
  linarith only [hs, Nat.cast_nonneg (α:=ℝ) m]

theorem diagonal_estimate (m : ℕ) :
    1.71 * ((17.454 * √(charge m m) + 305) * √(U m * V m m) + 610 * V m m)
      ≤ diagonal m := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left (diagonal_root m) (by positivity)) _) (by norm_num))
  calc
    _ = 1.71 * (17.454 * √(charge m m) + 305) * 0.107 * 0.7634^m +
        (1.71 * 610 * 0.045001 * 0.565) * 0.7343^m := by rw [V,ite_eq_left rfl]; ring
    _ ≤ _ := by unfold diagonal; gcongr; exact diagonal_charge m; norm_num

theorem off_estimate {m n : ℕ} (h : m < n) :
    1.71 * ((17.454 * √(charge m n) + 305) * √(U n * V m n) + 610 * V m n)
      ≤ remaining m n := by
  have hr : √(U n * V m n) ≤ 0.04556 * 0.7634^m * 0.7935^(n-m-1) := by
    have h' := off_root m (n-m-1)
    rwa [show m+(n-m-1)+1 = n by omega] at h'
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hr (by positivity)) _) (by norm_num))
  calc
    _ = (1.71 * (17.454 * √(charge m n) + 305) * 0.04556 * 0.7634^m +
        (1.71 * 610 * 0.045001 * 0.287 * 0.45) * 0.7343^m) * 0.7935^(n-m-1) := by
      rw [V,ite_eq_right h.ne,U]; ring
    _ ≤ _ := by rw [remaining,ite_eq_left h,earlier]; gcongr; exact off_charge h; norm_num

theorem estimate_one (j i : Step) :
    (if eligible j i then entryCost j i else 0) ≤ 0.001 +
      (if j = i then diagonal (j.val/2) else 0) + remaining (j.val/2) (i.val/2) := by
  by_cases h : eligible j i
  · rw [ite_eq_left h]
    apply (entryCost_le j i).trans
    rcases h with h|h
    · subst i
      rw [ite_eq_left rfl,remaining,ite_eq_right (lt_irrefl _),add_zero]
      exact add_le_add_right (diagonal_estimate _) _
    · rw [ite_eq_right (show j ≠ i by rintro rfl; exact lt_irrefl _ h),add_zero]
      exact add_le_add_right (off_estimate h) _
  · rw [ite_eq_right h,ite_eq_right (show j ≠ i from fun e => h (Or.inl e)),add_zero]
    exact add_nonneg (by norm_num) (remaining_nonneg _ _)


end SignedPrice

end StrictPolya
end
end

/-! ## Geometric summation over signed rows and earlier steps -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}

private theorem affine_series {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∑ j ∈ Finset.range 50, ((a+b*j) * 0.7634^j + c*0.7343^j)) ≤
      a / (1-0.7634) + b*0.7634 / (1-0.7634)^2 + c/(1-0.7343) := by
  have hs := (((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 0.7634)
      (by norm_num)).mul_left a).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one (r := (0.7634:ℝ))
      (by norm_num)).mul_left b)).add ((hasSum_geometric_of_lt_one
      (by norm_num : (0:ℝ) ≤ 0.7343) (by norm_num)).mul_left c)
  calc
    _ = ∑ j ∈ Finset.range 50, (a * 0.7634^j + b * (j * 0.7634^j) + c * 0.7343^j) :=
      Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := (hs.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
      (hs.tsum_eq.trans (by ring))

theorem diagonal_sum : (∑ m ∈ Finset.range 50, diagonal m) ≤ 878 :=
  (affine_series (a:=132) (b:=16.1) (c:=26.6) (by norm_num) (by norm_num)
    (by norm_num)).trans (by norm_num)

theorem earlier_sum : (∑ m ∈ Finset.range 50, earlier m) ≤ 376 :=
  (affine_series (a:=63.2) (b:=6.3) (c:=6.1) (by norm_num) (by norm_num)
    (by norm_num)).trans (by norm_num)

theorem remaining_sum (m : ℕ) :
    (∑ n ∈ Finset.range 50, remaining m n) ≤ earlier m * (1-0.7935)⁻¹ := by
  unfold remaining
  rw [← Finset.sum_filter]
  have he : (Finset.range 50).filter (fun n => m < n) = Finset.Ico (m+1) 50 := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  rw [he,Finset.sum_Ico_eq_sum_range]
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 0.7935)
    (by norm_num)).mul_left (earlier m)
  refine (le_of_eq <| Finset.sum_congr rfl fun k _ => ?_).trans
    ((hs.summable.sum_le_tsum _ (fun _ _ =>
      mul_nonneg (earlier_nonneg _) (by positivity))).trans_eq hs.tsum_eq)
  rw [show m+1+k-m-1 = k by omega]

theorem signed_sum (f : ℕ → ℝ) :
    (∑ k : Step, f (k.val/2)) = 2 * ∑ m ∈ Finset.range 50, f m := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k/2))]
  exact sum_signed_range 50 f

theorem sum_remaining : (∑ j : Step, ∑ i : Step, remaining (j.val/2) (i.val/2)) ≤
    4 * (376*(1-0.7935)⁻¹) := by
  simp_rw [signed_sum (remaining _)]
  rw [signed_sum (fun m => 2 * ∑ n ∈ Finset.range 50, remaining m n), ← Finset.mul_sum]
  calc
    _ ≤ 2 * (2 * ∑ m ∈ Finset.range 50, earlier m * (1-0.7935)⁻¹) := by
      gcongr with m
      exact remaining_sum m
    _ ≤ _ := by
      rw [← Finset.sum_mul,← mul_assoc,show (2:ℝ)*2=4 by norm_num]
      gcongr
      exact earlier_sum

theorem estimate : (∑ i : Step, ∑ j ∈ pairs i, entryCost j i) ≤ 9150 := by
  simp_rw [pairs,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    estimate_one j i) ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Step, Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  rw [signed_sum diagonal]
  linarith only [sum_remaining,diagonal_sum]


end SignedPrice

end StrictPolya
end
end

/-! ## Quadratic prices for the four signed commutator kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}

open StrictPolya.Random
variable (hd : 100000000 ≤ d)

/-- Row weight coming from the central column of the rotation. -/
def w (i : Step) : Ambient d → ℝ := central (step hd i)

/-- Normalized coefficient of the commutator with a signed coordinate. -/
def c (j i : Step) (ξ : Ambient d) := fieldEntry hd j i ξ / turnRate

theorem c_scale (j i : Step) (ξ : Ambient d) : turnRate * c hd j i ξ = fieldEntry hd j i ξ := by
  rw [c,mul_div_cancel₀ _ turnRate_pos.ne']

def symbol (i : Step) (ω : Sample d) (θ : ℝ) (ξ : Ambient d) :=
  levelProfile (radialGap (ξ + Early.realShift hd (step hd i) θ ω))

def price (Ω : Set (Ambient d)) (i : Step) (ω : Sample d) (θ : ℝ)
    (a : Ambient d → Ambient d → ℝ) :=
  ∫ ξ, ∫ η, (if ξ ∈ support (row hd i) ∧ η ∈ support (row hd i) then
    symbol hd i ω θ ξ * symbol hd i ω θ η / (ellipseGap θ)^2 *
      ‖domainFourierIndicator Ω (ξ-η)‖^2 * a ξ η else 0)
      ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d

def wKernel (j i : Step) (ξ η : Ambient d) :=
  (ξ (axis (step hd j)) - η (axis (step hd j)))^2 * w hd i η ^ 2

def cKernel (j i : Step) (ξ η : Ambient d) :=
  (ξ (axis (step hd j)) - η (axis (step hd j)))^2 * c hd j i η ^ 2

def gcKernel (j i : Step) (ξ η : Ambient d) := (c hd j i ξ - c hd j i η)^2

def gwKernel (i : Step) (ξ η : Ambient d) := (w hd i ξ - w hd i η)^2

def common (Ω : Set (Ambient d)) (θ : ℝ) :=
  1.006 * 5.37 / (ellipseGap θ)^2 * (4.005/d) * upperLoss Ω

theorem common_nonneg (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (θ : ℝ) : 0 ≤ common Ω θ := by
  have := upperLoss_nonneg hd hs hf
  unfold common
  positivity

def mean (Ω : Set (Ambient d)) (i : Step) (θ : ℝ) (a : Ambient d → Ambient d → ℝ) :=
  ∫ ω, price hd Ω i ω θ a ∂Random.law d

def table (Ω : Set (Ambient d)) (i : Step) (θ : ℝ) (a : Ambient d → Ambient d → ℝ) (A : ℝ) :=
  Expected (Frames.law d) (fun U => mean hd (Frames.domain U Ω) i θ a) (common Ω θ * A)


end SignedPrice

end StrictPolya
end
end

/-! ## Exponential tail versus the high-frequency heat loss -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}

open DiagonalPrice

private theorem penalty_growth {D : ℝ} (hd : 100000000 ≤ D) :
    550 * D ≤ tail * exp (0.0059 * √D) := by
  have hd' : 0 ≤ D := by linarith
  have hs : 10000 ≤ √D := le_sqrt_of_sq_le (by linarith)
  have he : 550 * 100000000 ≤ tail * exp 59 := by
    have h : (2.718:ℝ)^59 ≤ exp 59 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
        (by linarith only [exp_one_gt_d9] : 2.718 ≤ exp 1) 59 |>.trans_eq
          (exp_natCast_mul 59 1).symm
    exact le_trans (by norm_num [tail]) (mul_le_mul_of_nonneg_left h tail_pos.le)
  let a := 0.00295 * (√D - 10000)
  have hu : √D / 10000 ≤ exp a :=
    le_trans (by unfold a; linarith) (add_one_le_exp _)
  calc
    _ = (550 * 100000000) * (√D / 10000)^2 := by rw [div_pow,sq_sqrt hd']; ring
    _ ≤ tail * exp 59 * (exp a)^2 :=
      mul_le_mul he (pow_le_pow_left₀ (by positivity) hu 2) (by positivity)
        (mul_nonneg tail_pos.le (exp_pos _).le)
    _ = _ := by
      rw [mul_assoc,← exp_natCast_mul,← exp_add]
      congr 2
      unfold a
      push_cast
      ring

private theorem penalty_bound {D x : ℝ} (hd : 100000000 ≤ D) (hx : 0 < x) :
    550 * exp ((1-0.495*D*0.012^2)/x - 0.124875*x) ≤ tail / D := by
  have hd' : 0 < D := by linarith
  have he : (1-0.495*D*0.012^2)/x - 0.124875*x ≤ -(0.0059*√D) := by
    rw [sub_le_iff_le_add,div_le_iff₀ hx]
    have h : 0 ≤ 0.124875*(x-(0.0059/(2*0.124875))*√D)^2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    norm_num at h ⊢
    linarith only [h,sq_sqrt hd'.le,hd]
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by norm_num)) ?_
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hd']
  exact penalty_growth hd

private theorem thermal_gain {x : ℝ} (hd : 100000000 ≤ d) (hx : 0 ≤ x) :
    x * exp (-x/4 + 0.124875*x) ≤
      4.005 * (exp (-shortTime d*x) - exp (-(1/4)*x)) := by
  have ha : 0 ≤ 0.124875*x := by positivity
  have hs := Real.self_le_sinh_iff.mpr ha
  rw [Real.sinh_eq] at hs
  have h := mul_le_mul_of_nonneg_right hs (exp_pos (-x/4 + 0.124875*x)).le
  rw [div_mul_eq_mul_div,sub_mul,← exp_add,← exp_add,
    show 0.124875*x + (-x/4 + 0.124875*x) = -(0.00025)*x by ring,
    show -(0.124875*x) + (-x/4 + 0.124875*x) = -(1/4)*x by ring] at h
  have he : exp (-(0.00025)*x) ≤ exp (-shortTime d * x) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (shortTime_lt hd).le) hx)
  linarith only [h,he,mul_nonneg hx (exp_pos (-x/4 + 0.124875*x)).le]

theorem penalty (hd : 100000000 ≤ d) {v : Ambient d} (hv : v ≠ 0) :
    550 * (DiagonalPrice.energy v * max 1 (‖v‖^2) * exp (-intensity v * 0.012^2)) ≤
      4.005/d * high v * SignedPrice.tail := by
  let x := ‖v‖^2
  have hx : 0 < x := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hmax : max 1 x ≤ x * exp (1/x) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (1/x)) hx.le
    rw [mul_add,mul_one,mul_one_div_cancel hx.ne'] at h
    exact max_le (by linarith) (by linarith)
  have hp := phaseDensity_nonneg d
  calc
    _ ≤ 550 * (DiagonalPrice.energy v * (x * exp (1/x)) * exp (-intensity v * 0.012^2)) := by
      have := energy_nonneg v
      gcongr
    _ = 550 * exp ((1-0.495*d*0.012^2)/x - 0.124875*x) *
        (phaseDensity d * (x * exp (-x/4 + 0.124875*x))) := by
      unfold DiagonalPrice.energy intensity x
      rw [show (1-0.495*d*0.012^2)/‖v‖^2 - 0.124875*‖v‖^2 =
         1/‖v‖^2 + (-(0.495*d/‖v‖^2)*0.012^2) + (-(0.124875*‖v‖^2)) by ring,
        exp_add (1/‖v‖^2 + _),exp_add (1/‖v‖^2),exp_add (-‖v‖^2/4),
        exp_neg (0.124875*‖v‖^2)]
      field_simp
    _ ≤ SignedPrice.tail / d * (phaseDensity d *
        (4.005 * (exp (-shortTime d * x) - exp (-(1/4)*x)))) :=
      mul_le_mul (penalty_bound (by exact_mod_cast hd) hx)
        (mul_le_mul_of_nonneg_left (thermal_gain hd hx.le) hp) (by positivity)
        (div_nonneg tail_pos.le (Nat.cast_nonneg _))
    _ = _ := by unfold high x; ring


end SignedPrice

end StrictPolya
end
end

/-! ## Spherical averaging on the complement of short coordinate displacements -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}

open DiagonalPrice

def Small (v : Ambient d) := ∀ l : Fin d, l.val < 50 → |v l| ≤ 0.012

def tailKernel (v : Ambient d) := if Small v then 0 else energy v * max 1 (‖v‖^2)

def embed (hd : 100000000 ≤ d) (k : Fin 50) : Fin d := ⟨k.val,by omega⟩

theorem embed_injective (hd : 100000000 ≤ d) : Function.Injective (embed hd) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val d) h)

theorem tail_nonneg (v : Ambient d) : 0 ≤ tailKernel v := by
  have := energy_nonneg v
  unfold tailKernel
  split <;> positivity

theorem large (hd : 100000000 ≤ d) (v : Ambient d) :
    Expected (Frames.law d) (fun U => tailKernel (Frames.dir v U))
      (4.005/d * high v * SignedPrice.tail) := by
  have hh := high_nonneg hd v
  have ht := tail_pos
  by_cases hv : v = 0
  · refine (Expected.of_const _).mono fun U => ?_
    have hs : Small (Frames.dir v U) := by
      intro l _
      simpa only [hv,Frames.dir,map_zero,PiLp.zero_apply,abs_zero] using
        (by norm_num : (0:ℝ) ≤ 0.012)
    rw [tailKernel,ite_eq_left hs]
    positivity
  let f (l : Fin 50) (U : Frames.Frame d) :=
    exp (intensity v * Frames.dir v U (embed hd l) ^ 2)
  let C := energy v * max 1 (‖v‖^2) * exp (-intensity v * 0.012^2)
  have hc : 0 ≤ C := by have := energy_nonneg v; unfold C; positivity
  have he := (Expected.sum Finset.univ f (fun _ => 11)
    (fun l _ => frame_moment hd hv (embed hd l))).scale hc
  refine (he.le ?_).mono ?_
  · unfold C
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    linarith only [penalty hd hv]
  intro U
  have hf (l) : 0 ≤ f l U := (exp_pos _).le
  rw [tailKernel]
  split
  · exact mul_nonneg hc (Finset.sum_nonneg fun l _ => hf l)
  next hs =>
    unfold Small at hs
    push Not at hs
    obtain ⟨l,hl,hu⟩ := hs
    let l' : Fin 50 := ⟨l.val,hl⟩
    have h₁ : exp (intensity v * 0.012^2) ≤ f l' U := by
      have he' : embed hd l' = l := Fin.ext rfl
      unfold f
      rw [he']
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by norm_num) hu.le 2).trans_eq (sq_abs _)) (intensity_nonneg _))
    have h₂ := h₁.trans (Finset.single_le_sum (f := fun l => f l U)
      (fun k _ => hf k) (Finset.mem_univ _))
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h₂ hc)
    unfold C energy
    rw [Frames.dir_norm, mul_assoc _ (exp _) (exp _),← exp_add,neg_mul,neg_add_cancel,exp_zero,mul_one]


end SignedPrice

end StrictPolya
end
end

/-! ## Projection to the first fifty coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}

abbrev P := Ambient 50

def ax (i : Step) : Fin 50 := ⟨i.val/2,by omega⟩

def orient (i : Step) : ℝ := if i.val % 2 = 0 then 1 else -1

def coord (i : Step) (x : P) : ℝ := orient i * x (ax i)

def proj (hd : 100000000 ≤ d) := retainCoords (embed hd)

def put (hd : 100000000 ≤ d) (x : P) : Ambient d :=
  ∑ l, EuclideanSpace.single (embed hd l) (x l)

theorem ax_val (i : Step) : (ax i).val = i.val/2 := rfl

theorem orient_abs (i : Step) : |orient i| = 1 := by unfold orient; split <;> norm_num

theorem coord_abs (i : Step) (x : P) : |coord i x| = |x (ax i)| := by
  rw [coord,abs_mul,orient_abs,one_mul]

theorem coord_cont (i : Step) : Continuous (coord i) :=
  continuous_const.mul (PiLp.continuous_apply 2 _ _)

theorem coord_sub (i : Step) (x y : P) : coord i (x-y) = coord i x - coord i y := by
  rw [coord,coord,coord,PiLp.sub_apply,mul_sub]

theorem proj_apply (hd : 100000000 ≤ d) (ξ : Ambient d) (l : Fin 50) :
    proj hd ξ l = ξ (embed hd l) := rfl

theorem embed_ax (hd : 100000000 ≤ d) (i : Step) : embed hd (ax i) = axis (step hd i) :=
  Fin.ext (step_axis hd i).symm

theorem coord_proj (hd : 100000000 ≤ d) (i : Step) (ξ : Ambient d) :
    coord i (proj hd ξ) = signedCoord (step hd i) ξ := by
  rw [coord,proj_apply,embed_ax]
  rfl

theorem proj_add (hd : 100000000 ≤ d) (ξ η : Ambient d) :
    proj hd (ξ+η) = proj hd ξ + proj hd η := rfl

theorem proj_sub (hd : 100000000 ≤ d) (ξ η : Ambient d) :
    proj hd (ξ-η) = proj hd ξ - proj hd η := rfl

theorem proj_smul (hd : 100000000 ≤ d) (t : ℝ) (ξ : Ambient d) :
    proj hd (t • ξ) = t • proj hd ξ := rfl

theorem proj_cont (hd : 100000000 ≤ d) : Continuous (proj hd) :=
  retainCoords_continuous _

theorem proj_inner (hd : 100000000 ≤ d) (ξ : Ambient d) (x : P) :
    ⟪proj hd ξ,x⟫_ℝ = ⟪ξ,put hd x⟫_ℝ := by
  simp [put,inner_sum,PiLp.inner_apply,RCLike.inner_apply,proj_apply]

theorem put_apply (hd : 100000000 ≤ d) (x : P) (l : Fin 50) :
    put hd x (embed hd l) = x l := by
  rw [← inner_coordinate_real,real_inner_comm,← proj_inner]
  simp [PiLp.inner_apply,RCLike.inner_apply,coordinate,EuclideanSpace.single,PiLp.single_apply,
    proj_apply,(embed_injective hd).eq_iff]

theorem proj_put (hd : 100000000 ≤ d) (x : P) : proj hd (put hd x) = x :=
  PiLp.ext fun l => put_apply hd x l

theorem put_norm (hd : 100000000 ≤ d) (x : P) : ‖put hd x‖ = ‖x‖ := by
  have he := proj_inner hd (put hd x) x
  rw [proj_put,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  exact le_antisymm (le_of_sq_le_sq he.ge (norm_nonneg _)) (le_of_sq_le_sq he.le (norm_nonneg _))

theorem proj_norm (hd : 100000000 ≤ d) (ξ : Ambient d) : ‖proj hd ξ‖ ≤ ‖ξ‖ := by
  by_cases h : proj hd ξ = 0
  · rw [h,norm_zero]
    exact norm_nonneg _
  have he := (le_abs_self _).trans (abs_real_inner_le_norm ξ (put hd (proj hd ξ)))
  rw [← proj_inner,put_norm,real_inner_self_eq_norm_sq,sq] at he
  exact le_of_mul_le_mul_right he (norm_pos_iff.mpr h)

set_option synthInstance.maxHeartbeats 120000 in
theorem put_cont (hd : 100000000 ≤ d) : Continuous (put hd) := by
  have he (x : P) (l : Fin 50) :
      EuclideanSpace.single (embed hd l) (x l) = x l • coordinate (embed hd l) := by
    ext k
    simp [coordinate,EuclideanSpace.single,PiLp.single_apply]
  unfold put
  simp_rw [he]
  exact continuous_finsetSum _ fun l _ =>
    (PiLp.continuous_apply 2 (fun _ : Fin 50 => ℝ) l).smul continuous_const

theorem step_lt {j i : Step} (h : ax j < ax i) : j < i := by
  rw [Fin.lt_def,ax_val,ax_val] at h
  change j.val < i.val
  omega

theorem eligible_iff : eligible j i ↔ j = i ∨ ax j < ax i := Iff.rfl

theorem step_first50 (hd : 100000000 ≤ d) (i : Step) : (axis (step hd i)).val < 50 := by
  rw [step_axis]
  omega


end SignedPrice

end StrictPolya
end
end

/-! ## Angular restrictions along short segments -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}

def allowed (i : Step) : Set P :=
  {x | 0.83 < coord i x ∧ ∀ l : Fin 50, l < ax i → axisMiss l (x l)}

theorem allowed_meas (i : Step) : MeasurableSet (allowed i) := by
  change MeasurableSet ({x | 0.83 < coord i x} ∩ {x | ∀ l : Fin 50, l < ax i → axisMiss l (x l)})
  apply MeasurableSet.inter (measurableSet_lt measurable_const (coord_cont i).measurable)
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => ?_
  exact (PiLp.continuous_apply 2 (fun _ : Fin 50 => ℝ) l).measurable
    (measurableSet_axisMiss l)

theorem allowed_proj (hd : 100000000 ≤ d) {ξ : Ambient d} (hx : ξ ∈ support (row hd i)) :
    proj hd ξ ∈ allowed i := by
  refine ⟨?_,fun l hl => ?_⟩
  · rw [coord_proj]
    have h := (support_signedCoord (step hd i) ξ hx).1
    rwa [lowerEdge,ite_eq_left (step_first50 hd i)] at h
  · exact firstList_miss (i:=step hd i) hx (step_first hd i) (embed hd l)
      (by rw [← embed_ax]; exact hl)

theorem axisMiss_iff {l : Fin 50} {x : ℝ} :
    axisMiss l x ↔ |x| < 0.920002 ∨ 2.309998 < |x| := by
  rw [axisMiss,missEdge,lowerEdge,ite_eq_left l.isLt,mem_Icc,
    show (0.83:ℝ)+0.090002=0.920002 by norm_num]
  exact not_and_or.trans (or_congr not_le not_le)

theorem axisMiss_segment {l : Fin 50} {x u t : ℝ}
    (hu : |u| ≤ 0.012) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : axisMiss l x) (hy : axisMiss l (x+u)) : axisMiss l (x+t*u) := by
  rw [axisMiss_iff] at hx hy ⊢
  have hd := (abs_abs_sub_abs_le (x+u) x).trans (by simpa only [add_sub_cancel_left] using hu)
  rcases hx with hx | hx
  · left
    have hy' : |x+u| < 0.920002 := hy.resolve_right (by linarith [(abs_le.mp hd).2])
    rw [show x+t*u=(1-t)*x+t*(x+u) by ring]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rcases ht.1.eq_or_lt with h|h
    · simpa only [← h,sub_zero,one_mul,zero_mul,add_zero] using hx
    · linarith only [mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr ht.2),
        mul_lt_mul_of_pos_left hy' h]
  · right
    rcases hy with hy|hy
    · linarith [(abs_le.mp hd).1]
    by_cases hx' : 0 ≤ x
    · rw [abs_of_nonneg hx'] at hx
      rw [abs_of_nonneg (by linarith [(abs_le.mp hu).1] : 0 ≤ x+u)] at hy
      apply lt_of_lt_of_le _ (le_abs_self _)
      rcases ht.1.eq_or_lt with h|h
      · simpa only [← h,zero_mul,add_zero] using hx
      linarith only [mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr ht.2),
        mul_lt_mul_of_pos_left hy h]
    · rw [abs_of_neg (lt_of_not_ge hx')] at hx
      rw [abs_of_neg (by linarith [(abs_le.mp hu).2] : x+u < 0)] at hy
      apply lt_of_lt_of_le _ (neg_le_abs _)
      rcases ht.1.eq_or_lt with h|h
      · simpa only [← h,zero_mul,add_zero] using hx
      linarith only [mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr ht.2),
        mul_lt_mul_of_pos_left hy h]

theorem allowed_segment {x u : P} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hu : ∀ l : Fin 50, |u l| ≤ 0.012)
    (hx : x ∈ allowed i) (hy : x+u ∈ allowed i) : x+t • u ∈ allowed i := by
  refine ⟨?_,fun l hl => axisMiss_segment (hu l) ht (hx.2 l hl) (hy.2 l hl)⟩
  have h₁ := hx.1
  have h₂ := hy.1
  rw [coord,PiLp.add_apply,mul_add] at h₂
  rw [coord] at h₁
  rw [coord,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,mul_add]
  rcases ht.1.eq_or_lt with h|h
  · simpa only [← h,zero_mul,mul_zero,add_zero] using h₁
  linarith only [mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr ht.2),
    mul_lt_mul_of_pos_left h₂ h]


end SignedPrice

end StrictPolya
end
end

/-! ## Rotation products expressed entirely on the retained coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}

def polar (x : ℝ) := ramp (min (x-0.830001) (2.399999-x))

def spin (i : Step) (x : P) := polar (coord i x)

def component (i : Step) (s : Finset Step) (x : P) :=
  sin (spin i x) * ∏ l ∈ s, cos (spin l x)

def rotation (i : Step) := component i (Finset.Iio i)

def later (j i : Step) := component i ((Finset.Iio i).filter fun l => ax j < ax l)

theorem spin_proj (hd : 100000000 ≤ d) (i : Step) (ξ : Ambient d) :
    spin i (proj hd ξ) = angle (step hd i) ξ := by
  rw [spin,polar,coord_proj,angle_bump (step_first hd i),bump,lowStart,
    lowerEdge,ite_eq_left (step_first50 hd i)]
  norm_num

theorem component_abs (i : Step) (s : Finset Step) (x : P) : |component i s x| ≤ 1 := by
  rw [component,abs_mul,Finset.abs_prod]
  apply le_trans (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (abs_sin_le_one _))
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)

theorem product_proj (hd : 100000000 ≤ d) (i : Step) (n : ℕ) (ξ : Ambient d) :
    (∏ l : Step with n ≤ l.val ∧ l < i, cos (spin l (proj hd ξ))) =
      (masks d).centralProduct ξ n i.val := by
  have he : Finset.univ.filter (fun l : Fin (4*d) => n ≤ l.val ∧ l.val < i.val) =
      (Finset.univ.filter (fun l : Step => n ≤ l.val ∧ l < i)).image (step hd) := by
    ext l
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨l.val,lt_trans h.2 i.isLt⟩,h,rfl⟩
    · rintro ⟨k,h,rfl⟩
      exact h
  rw [Masks.centralProduct,he,Finset.prod_image (step_injective hd).injOn]
  exact Finset.prod_congr rfl fun l _ => by rw [spin_proj]; rfl

theorem rotation_proj (hd : 100000000 ≤ d) (i : Step) (ξ : Ambient d) :
    rotation i (proj hd ξ) = w hd i ξ := by
  rw [rotation,component,w,central_eq,spin_proj]
  have he : Finset.Iio i = Finset.univ.filter (fun l : Step => 0 ≤ l.val ∧ l < i) := by
    ext; simp
  rw [he,product_proj]
  rfl

theorem later_proj (hd : 100000000 ≤ d) (h : ax j < ax i) {ξ : Ambient d}
    (hp : 0 ≤ coord j (proj hd ξ)) : later j i (proj hd ξ) = after hd j i ξ := by
  have hh := step_lt h
  have hs : (Finset.Iio i).filter (fun l => ax j < ax l) ⊆
      Finset.univ.filter (fun l : Step => j.val+1 ≤ l.val ∧ l < i) := by
    intro l hl
    rw [Finset.mem_filter,Finset.mem_Iio] at hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,step_lt hl.2,hl.1⟩
  have he (l : Step) (hl : l ∈ Finset.univ.filter (fun l : Step => j.val+1 ≤ l.val ∧ l < i))
      (hne : l ∉ (Finset.Iio i).filter (fun l => ax j < ax l)) :
      cos (spin l (proj hd ξ)) = 1 := by
    have h₁ := (Finset.mem_filter.mp hl).2
    have h₂ : ¬ax j < ax l := fun e => hne (Finset.mem_filter.mpr
      ⟨Finset.mem_Iio.mpr h₁.2,e⟩)
    have h₃ : axis (step hd l) = axis (step hd j) := by
      rw [← embed_ax,← embed_ax]
      congr 1
      rw [Fin.lt_def,ax_val,ax_val] at h₂
      exact Fin.ext (by rw [ax_val,ax_val]; omega)
    rw [coord_proj] at hp
    have h₄ := step_coord_opposite hd h₃ (by intro e; subst l; omega) ξ
    rw [spin_proj,angle,step_theta_zero hd (by linarith),cos_zero]
  rw [later,component,Finset.prod_subset hs he,product_proj,spin_proj]
  exact ((masks d).outgoing_product ξ (step hd i) hh).symm


end SignedPrice

end StrictPolya
end
end

/-! ## A sharp contraction for successive angular factors -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}

private theorem angle_contraction (m a b : ℝ) :
    (cos m * a - sin m * b)^2 ≤ a^2 + b^2 := by
  have h := sq_nonneg (sin m * a + cos m * b)
  calc
    _ ≤ (cos m * a - sin m * b)^2 + (sin m * a + cos m * b)^2 := le_add_of_nonneg_right h
    _ = (sin m ^ 2 + cos m ^ 2) * (a^2+b^2) := by ring
    _ = _ := by rw [sin_sq_add_cos_sq,one_mul]

theorem cosine_contraction (x y : ℝ) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    (cos x*u - cos y*v)^2 ≤ (u-v)^2 + (x-y)^2 := by
  let m := (x+y)/2
  let h := (x-y)/2
  have he : cos x*u - cos y*v =
      cos m * (cos h * (u-v)) - sin m * (sin h * (u+v)) := by
    calc
      _ = ((cos x + cos y)*(u-v) + (cos x - cos y)*(u+v))/2 := by ring
      _ = _ := by rw [cos_add_cos,cos_sub_cos]; unfold m h; ring
  rw [he]
  apply (angle_contraction _ _ _).trans
  apply add_le_add
  · rw [sq_le_sq,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  · rw [sq_le_sq,abs_mul]
    calc
      _ ≤ |h| * 2 := mul_le_mul abs_sin_le_abs
        ((abs_add_le u v).trans (by linarith)) (abs_nonneg _) (abs_nonneg _)
      _ = _ := by rw [show h = (x-y)/2 from rfl,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; ring

theorem component_change (i : Step) (s : Finset Step) (x y : P) :
    (component i s x - component i s y)^2 ≤ (spin i x - spin i y)^2 +
      ∑ l ∈ s, (spin l x - spin l y)^2 := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [component, Finset.prod_empty,Finset.sum_empty,mul_one,add_zero] using
      (sq_le_sq.mpr (abs_sin_sub_sin_le (spin i x) (spin i y)))
  | @insert l s hl ih =>
    have he (z : P) : component i (insert l s) z = cos (spin l z) * component i s z := by
      rw [component,Finset.prod_insert hl,component,mul_left_comm]
    rw [he,he,Finset.sum_insert hl]
    apply (cosine_contraction _ _ (component_abs _ _ _) (component_abs _ _ _)).trans
    linarith only [ih]

theorem polar_le (x y : ℝ) : |polar x - polar y| ≤ turnRate * |x-y| := by
  apply (ramp_lipschitz _ _).trans
  apply mul_le_mul_of_nonneg_left _ turnRate_pos.le
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_left,abs_sub_comm y x,max_self]

theorem polar_zero {x : ℝ} (hx : x ≤ 0.830001) : polar x = 0 :=
  ramp_zero ((min_le_left _ _).trans (by linarith))

theorem polar_max (x : ℝ) : polar x = polar (max x 0) := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h]
  rw [max_eq_right h,polar_zero (by linarith : x ≤ 0.830001),polar_zero (by norm_num : (0:ℝ) ≤ 0.830001)]

theorem polar_sq (x y : ℝ) :
    (polar x - polar y)^2 ≤ turnRate^2 * (max x 0 - max y 0)^2 := by
  rw [polar_max x,polar_max y,← mul_pow,sq_le_sq,abs_mul,abs_of_pos turnRate_pos]
  exact polar_le _ _

theorem polar_pair (x y : ℝ) :
    (polar x - polar y)^2 + (polar (-x) - polar (-y))^2 ≤ turnRate^2 * (x-y)^2 := by
  apply (add_le_add (polar_sq _ _) (polar_sq _ _)).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
  · rw [max_eq_right hx,max_eq_right hy,max_eq_left (neg_nonneg.mpr hx),max_eq_left (neg_nonneg.mpr hy)]
    exact le_of_eq (by ring)
  · rw [max_eq_right hx,max_eq_left hy,max_eq_left (neg_nonneg.mpr hx),max_eq_right (neg_nonpos.mpr hy)]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hx hy]
  · rw [max_eq_left hx,max_eq_right hy,max_eq_right (neg_nonpos.mpr hx),max_eq_left (neg_nonneg.mpr hy)]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hx hy]
  · rw [max_eq_left hx,max_eq_left hy,max_eq_right (neg_nonpos.mpr hx),max_eq_right (neg_nonpos.mpr hy)]
    exact le_of_eq (by ring)


end SignedPrice

end StrictPolya
end
end

/-! ## Dimension-independent Lipschitz estimates for angular components -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}

def rate : ℝ≥0 := ⟨turnRate,turnRate_pos.le⟩

theorem rate_val : (rate:ℝ) = turnRate := rfl

theorem coord_pos (l : Fin 50) (x : P) :
    coord (finProdFinEquiv (l,(0:Fin 2))) x = x l := by
  let a : Step := finProdFinEquiv (l,(0:Fin 2))
  have h : a.val = 0 + 2*l.val := finProdFinEquiv_apply_val _
  change coord a x = _
  rw [coord,orient,ite_eq_left (by omega),one_mul,show ax a = l by
    apply Fin.ext; rw [ax_val]; omega]

theorem coord_neg (l : Fin 50) (x : P) :
    coord (finProdFinEquiv (l,(1:Fin 2))) x = -x l := by
  let a : Step := finProdFinEquiv (l,(1:Fin 2))
  have h : a.val = 1 + 2*l.val := finProdFinEquiv_apply_val _
  change coord a x = _
  rw [coord,orient,ite_eq_right (by omega),neg_one_mul,show ax a = l by
    apply Fin.ext; rw [ax_val]; omega]

theorem spin_sum (x y : P) :
    ∑ j : Step, (spin j x - spin j y)^2 ≤ turnRate^2 * ‖x-y‖^2 := by
  rw [← (finProdFinEquiv (m:=50) (n:=2)).sum_comp
    (fun j => (spin j x - spin j y)^2), Fintype.sum_prod_type,EuclideanSpace.norm_sq_eq,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  rw [Fin.sum_univ_two,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  simp only [spin,coord_pos,coord_neg]
  exact polar_pair _ _

theorem component_lip (i : Step) {s : Finset Step} (hs : i ∉ s) :
    LipschitzWith rate (component i s) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [rate_val,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (mul_nonneg turnRate_pos.le (norm_nonneg _))
  rw [sq_abs,mul_pow]
  apply (component_change i s x y).trans
  rw [← Finset.sum_insert (f:=fun l => (spin l x-spin l y)^2) hs]
  exact (Finset.sum_le_univ_sum_of_nonneg (f:=fun l => (spin l x-spin l y)^2) fun _ => sq_nonneg _).trans (spin_sum x y)

theorem rotation_lip (i : Step) : LipschitzWith rate (rotation i) :=
  component_lip i (by simp)

theorem later_lip (j i : Step) : LipschitzWith rate (later j i) :=
  component_lip i (by simp)

theorem coord_lip (i : Step) : LipschitzWith 1 (coord i) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [Real.norm_eq_abs,← coord_sub,coord_abs,NNReal.coe_one,one_mul,← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

theorem mul_lip {K L : ℝ≥0} {f g : P → ℝ}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (hf' : ∀ x, |f x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1) :
    LipschitzWith (K+L) (fun x => f x * g x) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  have h₁ := lipschitzWith_iff_norm_sub_le.mp hf x y
  have h₂ := lipschitzWith_iff_norm_sub_le.mp hg x y
  rw [Real.norm_eq_abs] at h₁ h₂
  rw [Real.norm_eq_abs,show f x * g x - f y * g y =
    (f x-f y)*g x + f y*(g x-g y) by ring,NNReal.coe_add,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hg' x)).trans h₁)
    ((mul_le_of_le_one_left (abs_nonneg _) (hf' y)).trans h₂)


end SignedPrice

end StrictPolya
end
end
