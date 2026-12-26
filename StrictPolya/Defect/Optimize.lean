/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Level.Limit
public import StrictPolya.Translation.Price
import Mathlib.Tactic

/-! # Translation bounds for pairs of commutators -/

/-! ## Translation budgets for pairs of commutators

A positive linear upper bound with three free parameters, optimized
only after all the real sample integrations and row sums. -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Real Translation Frames
variable {d : ℕ} {Ω : Set (Ambient d)} {f : Frame d → ℝ} {C M D R : ℝ}

def due (Ω : Set (Ambient d)) (C a b t M D R : ℝ) :=
  C / 2 * (t * bill Ω a M D + t⁻¹ * bill Ω b R D)

def Budget (Ω : Set (Ambient d)) (f : Frame d → ℝ) (C M D R : ℝ) : Prop :=
  ∀ a b t : ℝ, 0 < a → 0 < b → 0 < t → Expected (law d) f (due Ω C a b t M D R)

theorem Budget.le (h : Budget Ω f C M D R) (hc : 0 ≤ C) {M' D' R'}
    (hm : M ≤ M') (hd : D ≤ D') (hr : R ≤ R') :
    Budget Ω f C M' D' R' := by
  intro a b t ha hb ht
  exact (h a b t ha hb ht).le (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (bill_mono Ω _ hm hd) ht.le)
    (mul_le_mul_of_nonneg_left (bill_mono Ω _ hr hd) (by positivity))) (by positivity))

theorem Budget.of_sq {X Y : Frame d → ℝ} (hc : 0 ≤ C)
    (hf : ∀ U, f U ≤ C * X U * Y U)
    (hx : ∀ a, 0 < a → Expected (law d) (fun U => (X U)^2) (bill Ω a M D))
    (hy : ∀ a, 0 < a → Expected (law d) (fun U => (Y U)^2) (bill Ω a R D)) :
    Budget Ω f C M D R := by
  intro a b t ha hb ht
  apply ((((hx a ha).scale ht.le).add ((hy b hb).scale (inv_nonneg.mpr ht.le))).scale
    (div_nonneg hc (by norm_num : (0:ℝ) ≤ 2))).mono
  intro U
  apply (hf U).trans
  rw [mul_assoc,div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  field_simp
  nlinarith [sq_nonneg (t * X U - Y U)]

theorem Budget.sum {ι : Type*} (s : Finset ι) {f : ι → Frame d → ℝ} {M D R : ι → ℝ}
    (h : ∀ i ∈ s, Budget Ω (f i) C (M i) (D i) (R i)) :
    Budget Ω (fun U => ∑ i ∈ s, f i U) C (∑ i ∈ s, M i) (∑ i ∈ s, D i) (∑ i ∈ s, R i) := by
  intro a b t ha hb ht
  have hh := Expected.sum s f (fun i => due Ω C a b t (M i) (D i) (R i))
    fun i hi => h i hi a b t ha hb ht
  simp only [due,← Finset.mul_sum,Finset.sum_add_distrib,bill_sum] at hh
  exact hh

theorem Budget.average {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [SecondCountableTopology Y] [T2Space Y] [BorelSpace Y] [CompactSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {q : Frame d → Y → ℝ} {M D R : Y → ℝ}
    (hq : ∀ U, Continuous (q U)) (hp : ∀ U y, 0 ≤ q U y)
    (hM : Integrable M μ) (hD : Integrable D μ) (hR : Integrable R μ)
    (h : ∀ y, Budget Ω (fun U => q U y) C (M y) (D y) (R y)) :
    Budget Ω (fun U => ∫ y, q U y ∂μ) C (∫ y, M y ∂μ) (∫ y, D y ∂μ) (∫ y, R y ∂μ) := by
  intro a b t ha hb ht
  have h₁ := (bill_int Ω a hM hD).const_mul t
  have h₂ := (bill_int Ω b hR hD).const_mul t⁻¹
  have hg := Expected.continuous_integral hp hq
    ((h₁.add h₂).const_mul (C/2)) (ae_of_all μ (fun y => h y a b t ha hb ht))
  simp only [Pi.add_apply] at hg
  rw [integral_const_mul,integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    bill_integral Ω a hM hD,bill_integral Ω b hR hD] at hg
  exact hg

end Defect
end StrictPolya
end
end

/-! ## Optimizing the two translation costs -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Real Translation Frames
variable {d : ℕ} {Ω : Set (Ambient d)} {f : Frame d → ℝ} {C M D R : ℝ}


theorem Budget.select (h : Budget Ω f C M D R) (hc : 0 ≤ C) {a b t u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hu : bill Ω a M D ≤ u) (hv : bill Ω b R D ≤ v) :
    Expected (law d) f (C/2 * (t*u + t⁻¹*v)) :=
  (h a b t ha hb ht).le (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hu ht.le) (mul_le_mul_of_nonneg_left hv (by positivity)))
      (by positivity))

theorem price_small {Δ D b : ℝ} (hΔ : 0 < Δ) (hdl : Δ ≤ 0.2)
    (hb : 2.001 * (23 * 0.09 + √(46*D)) ≤ b) :
    price (23 * Δ^3) D ≤ b * (Δ ^ (3/4:ℝ))^2 := by
  let q := Δ ^ (3/4:ℝ)
  have hq : 0 < q := by unfold q; positivity
  have he : Δ^3 = (q^2)^2 := by
    unfold q
    rw [sq (Δ ^ (3/4:ℝ)),← rpow_add hΔ,sq,← rpow_add hΔ,show (3/4:ℝ)+3/4+(3/4+3/4) = ↑(3:ℕ) by norm_num,
      rpow_natCast]
  have hq' : q^2 ≤ 0.09 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← he]
    exact (pow_le_pow_left₀ hΔ.le hdl 3).trans (by norm_num)
  rw [price,he,show 2*(23*(q^2)^2)*D = (q^2)^2 * (46*D) by ring,
    sqrt_mul (by positivity),sqrt_sq (by positivity)]
  change _ ≤ b * q^2
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity))
  nlinarith only [mul_le_mul_of_nonneg_right hq' (sq_nonneg q)]

variable {m A Δ : ℝ}

def block (Ω : Set (Ambient d)) (f : Frame d → ℝ) (C m A D Δ : ℝ) :=
  Budget Ω f C (m * phaseDensity d * A) (d * m * phaseDensity d * D)
    (m * phaseDensity d * (23*Δ^3))

theorem block.estimate (h : block Ω f C m A D Δ) (hd : 0 < d) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (hc : 0 ≤ C) (hm : 0 ≤ m) (hA : 0 < A) (hD : 0 < D)
    (hΔ : 0 < Δ) (hdl : Δ ≤ 0.2) {u v t L : ℝ} (ht : 0 < t)
    (hu : bill Ω (D/(2*A)) (m * phaseDensity d * A) (d * m * phaseDensity d * D) ≤
      m * heatLoss Ω (1/4) * u)
    (hv : 2.001 * (23 * 0.09 + √(46*D)) ≤ v) (hL : (t*u+t⁻¹*v)/2 ≤ L) :
    Expected (law d) f (C * (m * heatLoss Ω (1/4)) * L * Δ ^ (3/4:ℝ)) := by
  let q := Δ ^ (3/4:ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hh := heatLoss_nonneg Ω (by norm_num : (0:ℝ) ≤ 1/4)
  have hw := (bill_sqrt hd hs hf hm (by positivity : 0 < 23 * Δ^3) hD).trans
    (mul_le_mul_of_nonneg_left (price_small hΔ hdl hv) (mul_nonneg hm hh))
  apply (Budget.select h hc (by positivity) (by positivity) (mul_pos ht hq) hu hw).le
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hL (mul_nonneg hc (mul_nonneg hm hh))) hq.le)
  change C/2 * (t*q*_+(t*q)⁻¹*(m*heatLoss Ω (1/4)*(v*q^2))) ≤ _ * q
  apply le_of_eq
  field_simp


theorem block.first (h : block Ω f C m 6.7 12.5 Δ) (hd : 0 < d) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (hc : 0 ≤ C) (hm : 0 ≤ m)
    (hΔ : 0 < Δ) (hdl : Δ ≤ 0.2) :
    Expected (law d) f (C * (m * heatLoss Ω (1/4)) * 38 * Δ ^ (3/4:ℝ)) := by
  apply h.estimate hd hs hf hc hm (by norm_num) (by norm_num) hΔ hdl (v:=53)
    (by norm_num : (0:ℝ) < 1.4)
    (bill_two hd hs hf hm (by norm_num) (by norm_num) (by norm_num))
  · have hs : √(46*12.5) ≤ 24 := sqrt_le_iff.mpr (by norm_num)
    linarith
  · norm_num

theorem block.next (h : block Ω f C m 7.5 1400 Δ) (hd : 0 < d) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (hc : 0 ≤ C) (hm : 0 ≤ m)
    (hΔ : 0 < Δ) (hdl : Δ ≤ 0.2) :
    Expected (law d) f (C * (m * heatLoss Ω (1/4)) * 410 * Δ ^ (3/4:ℝ)) := by
  apply h.estimate hd hs hf hc hm (by norm_num) (by norm_num) hΔ hdl (u:=306) (v:=515)
    (by norm_num : (0:ℝ) < 1.3)
  · apply (bill_sqrt hd hs hf hm (by norm_num) (by norm_num)).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hm (heatLoss_nonneg Ω (by norm_num)))
    have hs : √(2*7.5*1400) ≤ 145 := sqrt_le_iff.mpr (by norm_num)
    unfold price
    linarith
  · have hs : √((46:ℝ)*1400) ≤ 254 := sqrt_le_iff.mpr (by norm_num)
    apply le_trans (b := 2.001 * (23 * 0.09 + 254)) _ (by norm_num)
    gcongr
  · norm_num

theorem Budget.common (hd : 0 < d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hc : 0 ≤ C) (hm : 0 ≤ m)
    (h : Budget Ω f C (m*phaseDensity d*1) (d*m*phaseDensity d*(5000000:ℝ)^2)
      (m*phaseDensity d*1)) :
    Expected (law d) f (C * (m*heatLoss Ω (1/4)) * 100000000) := by
  have hl := bill_sqrt hd hs hf hm (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) < 5000000^2)
  apply (h.select hc (by positivity) (by positivity) zero_lt_one hl hl).le
  have hp : price 1 (5000000^2) ≤ 100000000 := by
    have hs : √((2:ℝ)*1*5000000^2) ≤ 7100000 := sqrt_le_iff.mpr (by norm_num)
    unfold price
    apply le_trans (b := 2.001 * (1 + 7100000)) _ (by norm_num)
    gcongr
  apply le_trans _ (mul_le_mul_of_nonneg_left hp
    (mul_nonneg hc (mul_nonneg hm (heatLoss_nonneg Ω (by norm_num)))))
  simp only [inv_one,one_mul]
  exact le_of_eq (by ring)


end Defect
end StrictPolya
end
end
