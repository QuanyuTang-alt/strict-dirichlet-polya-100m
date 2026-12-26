/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Channel.LateSum
public import StrictPolya.Geometry.EarlyBounds
public import StrictPolya.Geometry.EllipseIntegrals
import Mathlib.Tactic

/-! # Averaging the separated count at the central level -/

/-! ## Feeding the individual early-row integral estimates into the contour bound -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames Defect Average
open StrictPolya.Random (Sample line)
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
  (i : Index (4*d)) {r y θ : ℝ}

theorem steps_some (k : Fin (4*d)) : (steps (some k)).card = k.val + 1 := by
  simp [steps,Fin.card_Iic]

theorem rotation_early (hk : firstList k = true) :
    rotation (some k) ≤ Early.rotationCost (axis k) := by
  rw [rotation,steps_some,Early.rotationCost,← turnRate,mul_right_comm 4]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [axes_per_list k hk]
  exact_mod_cast (by omega : 2 * (k.val+1) ≤ 4*(k.val/2+1))

theorem snapshot_early (hk : early (some k)) (out : Bool) (θ : ℝ) (ω : Sample d) :
    snapshot hd (some k) out θ ω = Early.scalar (line hd (some k) ω) out θ := by
  rw [snapshot,height_early hk,scalar_early]

theorem transformed_early (hk : early (some k)) (out : Bool) (θ : ℝ) (z : ℂ) (ω : Sample d) :
    transformed hd (some k) out θ z ω = Early.rescalar (line hd (some k) ω) out θ z := by
  rw [transformed,separation_early hk,snapshot_early hd hk]
  rfl

variable (hk : firstList k = true) (hj : (axis k).val < earlyLength d)
  (hr : r ∈ Level.small) (hy : y ∈ Level.band) (ht : θ ∈ Ioo (0:ℝ) π)

include hk hj hr hy ht hf in
theorem early_fee (ω : Sample d) (out : Bool) :
    let p := line hd (some k) ω
    Budget Ω (fun U => fee hd (some k) out (side (some k) out) (measurable hs U) r y θ ω)
      (baseCost (some k) θ) (total (Early.scalar p out θ))
      (∫ ξ, Early.gradDensity p out θ ξ ∂angularFrequencyMeasure d)
      (total (Early.rescalar p out θ (edge y r))) := by
  have he : early (some k) := ⟨hk,hj⟩
  have h := fee_budget hd hs hf (some k) out hr hy ht ω (rotation_early hk)
    (by rw [snapshot_early hd he];exact Early.regular hk hj ht _ _)
  rw [transformed_early hd he,snapshot_early hd he] at h
  exact h

end Channel
end StrictPolya
end
end

/-! ## Coupling the two sides before averaging over shifts -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames Defect Average
open StrictPolya.Random (Sample line)
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
  (i : Index (4*d)) {r y θ : ℝ}

variable (hk : firstList k = true) (hj : (axis k).val < earlyLength d)
  (hr : r ∈ Level.small) (hy : y ∈ Level.band) (ht : θ ∈ Ioo (0:ℝ) π)

include hk hj hr hy ht hf in
theorem early_sample (ω : Sample d) :
    let p := line hd (some k) ω
    Budget Ω (fun U => rowFee hd (measurable hs U) (some k) r y θ ω)
      (baseCost (some k) θ) (∑ out, total (Early.scalar p out θ))
      (∑ out, ∫ ξ, Early.gradDensity p out θ ξ ∂angularFrequencyMeasure d)
      (∑ out, total (Early.rescalar p out θ (edge y r))) := by
  let p := line hd (some k) ω
  have h := Budget.sum Finset.univ (C:=baseCost (some k) θ)
    (f:=fun out U => fee hd (some k) out (side (some k) out) (measurable hs U) r y θ ω)
    (M:=fun out => total (Early.scalar p out θ))
    (D:=fun out => ∫ ξ, Early.gradDensity p out θ ξ ∂angularFrequencyMeasure d)
    (R:=fun out => total (Early.rescalar p out θ (edge y r)))
    (Ω:=Ω) (fun out _ => early_fee hd hs hf hk hj hr hy ht ω out)
  simp_rw [row_eq hd hs]
  exact h

include hk hj hr hy ht hf in
theorem early_budget :
    Defect.block Ω (fun U => cost hd hs U (some k) r y θ) (baseCost (some k) θ)
      (Early.allowance (axis k)) (Early.massCap (axis k)) (Early.gradCap (axis k))
      (Early.gap k θ) := by
  have hm := Early.mass hd hk hj ht
  have hg := Early.grad hd hk hj ht
  have hz : 0.9988 ≤ (edge y r).re := Level.lower_edge hy hr.2
  have ha := Early.resolvent_mass hd hk hj ht hz (Defect.edge_upper y hr.1).le
  have h := Budget.average
    (q:=fun U => rowFee hd (measurable hs U) (some k) r y θ)
    (fun U => cost_cont hd hs hf _ U hr hy ht) (fun U ω => charge_pos hd hs _ U r y θ ω)
    hm.1 hg.1 ha.1 (Ω:=Ω) (C:=baseCost (some k) θ)
    (fun ω => early_sample hd hs hf hk hj hr hy ht ω)
  exact h.le (baseCost_nonneg _ _) (hm.2.trans_eq (by ring)) (hg.2.trans_eq (by ring))
    (ha.2.trans_eq (by ring))

end Channel
end StrictPolya
end
end

/-! ## Counting both signs in a block of early rows -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames Defect Average
open StrictPolya.Random (Sample line)
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
  (i : Index (4*d)) {r y θ : ℝ}

def number (i : Index (4*d)) := i.elim 0 (fun k => (axis k).val)

def position (a : ℕ) (i : Index (4*d)) :=
  (number i - a, i.elim 0 (fun k => k.val % 2))

@[simp] theorem number_some (k : Fin (4*d)) :
    number (some k) = (axis k).val := rfl

variable {s : Finset (Index (4*d))} {a : ℕ}
  (he : ∀ i ∈ s, early i) (hl : ∀ i ∈ s, a ≤ number i)

include he hl in
theorem position_inj : Set.InjOn (position (d:=d) a) ↑s := by
  rintro (_|k) h (_|l) h' hp
  · rfl
  · exact False.elim (he none h)
  · exact False.elim (he none h')
  · have hk := hl (some k) h
    have hl := hl (some l) h'
    have hk' := axes_per_list k (he _ h).1
    have hl' := axes_per_list l (he _ h').1
    change ((axis k).val - a, k.val % 2) = ((axis l).val - a, l.val % 2) at hp
    rw [Prod.mk.injEq] at hp
    rw [number_some] at hk hl
    exact congrArg some (Fin.ext (by omega))

include he in
theorem position_range (a : ℕ) :
    s.image (position a) ⊆ Finset.range d ×ˢ Finset.range 2 := by
  intro b hb
  obtain ⟨(_|k),hk,rfl⟩ := Finset.mem_image.mp hb
  · exact False.elim (he none hk)
  rw [Finset.mem_product,Finset.mem_range,Finset.mem_range]
  change (axis k).val - a < d ∧ k.val % 2 < 2
  omega

include he hl in
theorem signed_sum {f : Index (4*d) → ℝ} {g : ℕ → ℝ} {b : ℝ}
    (hp : ∀ j, 0 ≤ g j) (hb : HasSum g b)
    (hf : ∀ i ∈ s, f i ≤ g (number i - a)) : ∑ i ∈ s, f i ≤ 2*b := by
  let F := fun u : ℕ × ℕ => g u.1
  apply (Finset.sum_le_sum hf).trans
  change (∑ i ∈ s, F (position a i)) ≤ _
  rw [← Finset.sum_image (position_inj he hl)]
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (position_range he a)
    (fun j _ _ => hp _))
  rw [Finset.sum_product]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((hb.summable.sum_le_tsum _ (fun j _ => hp j)).trans_eq
    hb.tsum_eq) (by norm_num)

theorem preMiss_first {j : ℕ} (hj : j ≤ 50) : preMissProb j = 0.7935^j := by
  rw [preMissProb]
  calc
    _ = ∏ _ ∈ Finset.range j, (0.7935:ℝ) :=
      Finset.prod_congr rfl fun k hk => ite_eq_left ((Finset.mem_range.mp hk).trans_le hj)
    _ = _ := by rw [Finset.prod_const,Finset.card_range]

theorem preMiss_from {j : ℕ} (hj : 50 ≤ j) :
    preMissProb j = 0.7935^50 * 0.70^(j-50) := by
  have he : preMissProb j = preMissProb (50+(j-50)) := by rw [Nat.add_sub_of_le hj]
  rw [he,preMissProb,Finset.prod_range_add,← preMissProb,preMiss_first le_rfl]
  congr 1
  calc
    _ = ∏ _ ∈ Finset.range (j-50), (0.70:ℝ) :=
      Finset.prod_congr rfl fun k _ => ite_eq_right (by omega : ¬50+k < 50)
    _ = _ := by rw [Finset.prod_const,Finset.card_range]

end Channel
end StrictPolya
end
end

/-! ## Joint mass and gradient constants on the first fifty axes -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames Defect Average
open StrictPolya.Random (Sample line)
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
  (i : Index (4*d)) {r y θ : ℝ}


def firstMass : ℝ := 2*0.55/(1-0.7935)

theorem firstMass_pos : 0 < firstMass := by norm_num [firstMass]

theorem first_gap (hk : (axis k).val < 50) (θ : ℝ) :
    Early.gap k θ = ellipseGap θ := by
  norm_num [Early.gap,hk,shiftWidth,widthRatio]

def firstCost (θ : ℝ) := density (1/4) θ * (3 / (2*(ellipseGap θ)^4))

theorem first_cost (hk : early (some k)) (hm : (axis k).val < 50) (θ : ℝ) :
    baseCost (some k) θ = firstCost θ := by
  rw [baseCost,height_early hk,separation_early hk,first_gap hm]
  rfl

theorem firstCost_nonneg (θ : ℝ) : 0 ≤ firstCost θ :=
  mul_nonneg (density_nonneg _ _) (by positivity)

variable {s : Finset (Index (4*d))} (he : ∀ i ∈ s, early i) (h₁ : ∀ i ∈ s, number i < 50)

include he h₁ in
theorem first_mass :
    ∑ i ∈ s, Early.allowance (number i) ≤ firstMass := by
  have hh := (hasSum_geometric_of_lt_one (r:=(0.7935:ℝ)) (by norm_num) (by norm_num)).mul_left 0.55
  refine (signed_sum he (a:=0) (fun i _ => Nat.zero_le _) (fun j => by positivity) hh ?_).trans
    (le_of_eq (by unfold firstMass;ring))
  intro i hi
  rw [Early.allowance,preMiss_first (h₁ i hi).le,Nat.sub_zero]

include he h₁ in
theorem first_grad :
    ∑ i ∈ s, Early.allowance (number i) * Early.gradCap (number i) ≤ firstMass * 12.5 := by
  have hh := hasSum_geometric_of_lt_one (r:=(0.7935:ℝ)) (by norm_num) (by norm_num)
  have hd := hasSum_coe_mul_geometric_of_norm_lt_one (r:=(0.7935:ℝ)) (by norm_num)
  have ht := ((hh.mul_left 10.5).add (hd.mul_left 0.3)).mul_left 0.55
  refine (signed_sum he (a:=0) (fun i _ => Nat.zero_le _) (fun j => by positivity) ht ?_).trans
    (by norm_num [firstMass])
  intro i hi
  simp only [Early.allowance,Early.gradCap,preMiss_first (h₁ i hi).le,
    ite_eq_left (h₁ i hi),Nat.sub_zero]
  exact le_of_eq (by ring)

end Channel
end StrictPolya
end
end

/-! ## The common ellipse of the first block -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames Defect Average
open StrictPolya.Random (Sample line)
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
  (i : Index (4*d)) {r y θ : ℝ}

variable {s : Finset (Index (4*d))} (he : ∀ i ∈ s, early i) (h₁ : ∀ i ∈ s, number i < 50)
variable (hr : r ∈ Level.small) (hy : y ∈ Level.band) (ht : θ ∈ Ioo (0:ℝ) π)

include hf he h₁ hr hy ht in
theorem first_row (i : Index (4*d)) (hi : i ∈ s) :
    Defect.block Ω (fun U => cost hd hs U i r y θ) (firstCost θ) (Early.allowance (number i))
      6.7 (Early.gradCap (number i)) (ellipseGap θ) := by
  cases i with
  | none => exact False.elim (he _ hi)
  | some k =>
    have hk := he _ hi
    have hj : (axis k).val < 50 := h₁ _ hi
    have h := early_budget hd hs hf hk.1 hk.2 hr hy ht
    rw [first_cost hk hj,first_gap hj,Early.massCap,ite_eq_left hj] at h
    exact h

include hf he h₁ hr hy ht in
theorem first_budget :
    Defect.block Ω (fun U => ∑ i ∈ s, cost hd hs U i r y θ)
      (firstCost θ) firstMass 6.7 12.5 (ellipseGap θ) := by
  let m := fun i : Index (4*d) => Early.allowance (number i)
  have hb := Budget.sum s (C:=firstCost θ) (Ω:=Ω)
    (f:=fun i U => cost hd hs U i r y θ)
    (M:=fun i => m i * phaseDensity d * 6.7)
    (D:=fun i => (d:ℝ) * m i * phaseDensity d * Early.gradCap (number i))
    (R:=fun i => m i * phaseDensity d * (23*(ellipseGap θ)^3))
    (first_row hd hs hf he h₁ hr hy ht)
  have hp := phaseDensity_nonneg d
  have hq := ellipseGap_pos ht
  apply hb.le (firstCost_nonneg _)
  · rw [← Finset.sum_mul,← Finset.sum_mul]
    gcongr
    exact first_mass he h₁
  · have h := mul_le_mul_of_nonneg_left (first_grad he h₁)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hp)
    rw [Finset.mul_sum] at h
    exact le_trans (Finset.sum_le_sum fun i _ => le_of_eq (show
      (d:ℝ) * m i * phaseDensity d * Early.gradCap (number i) =
        (d:ℝ) * phaseDensity d * (Early.allowance (number i) * Early.gradCap (number i))
      by unfold m;ring)) (h.trans_eq (by ring))
  · rw [← Finset.sum_mul,← Finset.sum_mul]
    gcongr
    exact first_mass he h₁

include hf he h₁ hr hy ht in
theorem first_price :
    Expected (law d) (fun U => ∑ i ∈ s, cost hd hs U i r y θ)
      (firstCost θ * (firstMass * heatLoss Ω (1/4)) * 38 * ellipseGap θ ^ (3/4:ℝ)) :=
  (first_budget hd hs hf he h₁ hr hy ht).first (by omega) hs hf (firstCost_nonneg _)
    firstMass_pos.le (ellipseGap_pos ht) (by linarith [ellipseGap_lt θ])

end Channel
end StrictPolya
end
end

/-! ## Accounting for the loss of angular separation beyond the first fifty axes -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames Defect Average
open StrictPolya.Random (Sample line)
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
  (i : Index (4*d)) {r y θ : ℝ}

def stretch (d j : ℕ) : ℝ := 3 / widthRatio (shiftWidth d j)

theorem stretch_pos (d j : ℕ) : 0 < stretch d j :=
  div_pos (by norm_num) (div_pos (shiftWidth_pos _ _) (by norm_num))

theorem stretch_le {j : ℕ} (hj : 50 ≤ j) :
    stretch d j ≤ 4.8 / 0.94^(j-50) := by
  have hw := shiftWidth_pos d j
  have hl : 0.45 * 0.94^(j-50) ≤ shiftWidth d j := by
    rw [shiftWidth,ite_eq_right (not_lt.mpr hj)]
    split
    · exact le_max_left ..
    · exact le_add_of_nonneg_right (by positivity)
  rw [stretch,widthRatio]
  field_simp
  linarith

theorem stretch_pow :
    (4.8:ℝ) ^ (13/4:ℝ) ≤ 170 := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 4 ≠ (0:ℕ)),
    ← Real.rpow_mul_natCast (by norm_num)]
  norm_num

theorem stretch_ratio :
    0.70 / (0.94:ℝ) ^ (13/4:ℝ) ≤ 0.9 := by
  have h : (0.94:ℝ)^4 ≤ (0.94:ℝ)^(13/4:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

def nextRate (d j : ℕ) := Early.allowance j * stretch d j ^ (13/4:ℝ)

theorem nextRate_le {j : ℕ} (hj : 50 ≤ j) :
    nextRate d j ≤ (0.55 * 0.0000095 * 170) * 0.9^(j-50) := by
  have hs := stretch_pos d j
  rw [nextRate,Early.allowance,preMiss_from hj]
  apply le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hs.le (stretch_le hj) (by norm_num : (0:ℝ) ≤ 13/4)) (by positivity))
  rw [Real.div_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul (by norm_num),
    mul_comm (↑(j-50):ℝ),Real.rpow_mul_natCast (by norm_num)]
  calc
    _ = (0.55 * 0.7935^50 * (4.8:ℝ)^(13/4:ℝ)) *
        (0.70 / (0.94:ℝ) ^ (13/4:ℝ))^(j-50) := by rw [div_pow];ring
    _ ≤ _ := by
      have hp : (0.7935:ℝ)^50 ≤ 0.0000095 := by norm_num
      gcongr
      · exact stretch_pow
      · exact stretch_ratio

def nextMass : ℝ := 2 * 0.55 * 0.01615

variable {s : Finset (Index (4*d))} (he : ∀ i ∈ s, early i) (h₂ : ∀ i ∈ s, 50 ≤ number i)

include he h₂ in
theorem next_mass : ∑ i ∈ s, nextRate d (number i) ≤ nextMass := by
  have hh := (hasSum_geometric_of_lt_one (r:=(0.9:ℝ)) (by norm_num) (by norm_num)).mul_left
    (0.55 * 0.0000095 * 170)
  refine (signed_sum he h₂ (fun j => by positivity) hh (fun i hi => nextRate_le (h₂ i hi))).trans ?_
  norm_num [nextMass]

end Channel
end StrictPolya
end
end

/-! ## Comparison with a single integrable angular weight -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames Defect Average
open StrictPolya.Random (Sample line)
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
  (i : Index (4*d)) {r y θ : ℝ}

def angularPrice (θ : ℝ) :=
  (3/(2*π)) * (ellipseKernel θ / ellipseGap θ ^ (13/4:ℝ))

theorem angularPrice_pos (ht : θ ∈ Ioo (0:ℝ) π) : 0 ≤ angularPrice θ :=
  mul_nonneg (by positivity) (ellipseIntegrand_nonneg _ (Ioo_subset_Icc_self ht))

theorem angularPrice_int : IntegrableOn angularPrice Level.Angles :=
  ellipseIntegrable_fractional.const_mul _

theorem angularPrice_bound :
    0.55 * (∫ θ in Level.Angles, angularPrice θ) ≤ 3/2*1550 := by
  unfold angularPrice
  rw [integral_const_mul]
  have hh := ellipseIntegral_fractional.le
  unfold ellipseIntegral at hh
  exact le_trans (le_of_eq (by unfold Level.Angles;ring))
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3/2))

theorem price_identity {w : ℝ} (hw : 0 < w) (ht : θ ∈ Ioo (0:ℝ) π) :
    density (1/4) θ * (3/(2*(ellipseGap θ / w)^4)) * (ellipseGap θ / w)^(3/4:ℝ) =
      angularPrice θ * w^(13/4:ℝ) := by
  have hg := ellipseGap_pos ht
  have he : (ellipseGap θ / w)^(13/4:ℝ) =
      (ellipseGap θ / w)^4 / (ellipseGap θ / w)^(3/4:ℝ) := by
    rw [show 13/4 = ((4:ℕ):ℝ) - 3/4 by norm_num,Real.rpow_sub (by positivity),
      Real.rpow_natCast]
  rw [density,← ellipseKernel]
  calc
    _ = (3/(2*π)) * (ellipseKernel θ / (ellipseGap θ / w)^(13/4:ℝ)) := by rw [he,div_div_eq_mul_div];ring
    _ = _ := by rw [Real.div_rpow hg.le hw.le,angularPrice,div_div_eq_mul_div];ring

theorem first_identity (ht : θ ∈ Ioo (0:ℝ) π) :
    firstCost θ * ellipseGap θ ^ (3/4:ℝ) = angularPrice θ := by
  simpa only [firstCost,div_one,Real.one_rpow,mul_one] using price_identity zero_lt_one ht

theorem next_identity (hk : early (some k)) (hj : 50 ≤ (axis k).val)
    (ht : θ ∈ Ioo (0:ℝ) π) :
    baseCost (some k) θ * Early.gap k θ ^ (3/4:ℝ) =
      angularPrice θ * stretch d (axis k) ^ (13/4:ℝ) := by
  have he : Early.gap k θ = ellipseGap θ / stretch d (axis k) := by
    rw [Early.gap,ite_eq_right (not_lt.mpr hj),stretch,div_div_eq_mul_div]
  rw [baseCost,height_early hk,separation_early hk,he]
  exact price_identity (stretch_pos ..) ht

end Channel
end StrictPolya
end
end

/-! ## Cost of all early rows at a common angle -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames Defect Average
open StrictPolya.Random (Sample line)
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
  (i : Index (4*d)) {r y θ : ℝ}

variable {s : Finset (Index (4*d))} (he : ∀ i ∈ s, early i) (h₂ : ∀ i ∈ s, 50 ≤ number i)
variable (hr : r ∈ Level.small) (hy : y ∈ Level.band) (ht : θ ∈ Ioo (0:ℝ) π)

include hf hr hy ht in
theorem next_row (hk : early (some k)) (hj : 50 ≤ (axis k).val) :
    Expected (law d) (fun U => cost hd hs U (some k) r y θ)
      (angularPrice θ * (nextRate d (axis k) * heatLoss Ω (1/4)) * 410) := by
  have hb := early_budget hd hs hf hk.1 hk.2 hr hy ht
  rw [Early.massCap,Early.gradCap,ite_eq_right (not_lt.mpr hj),ite_eq_right (not_lt.mpr hj)] at hb
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ 0.55) (Early.preMissProb_nonneg (axis k))
  have hd' := Early.gap_lt hd k (Ioo_subset_Icc_self ht)
  apply (hb.next (by omega) hs hf (baseCost_nonneg _ _) hm (Early.gap_pos hd k ht)
    (by linarith only [hd'])).le
  unfold nextRate
  apply le_of_eq
  linear_combination (Early.allowance (axis k) * heatLoss Ω (1/4) * 410) * next_identity hk hj ht

include hf he h₂ hr hy ht in
theorem next_price :
    Expected (law d) (fun U => ∑ i ∈ s, cost hd hs U i r y θ)
      (angularPrice θ * (nextMass * heatLoss Ω (1/4)) * 410) := by
  apply (Expected.sum s (fun i U => cost hd hs U i r y θ)
    (fun i => angularPrice θ * (nextRate d (number i) * heatLoss Ω (1/4)) * 410)
    (μ:=law d) (by
      rintro (_|k) hi
      · exact False.elim (he _ hi)
      exact next_row hd hs hf hr hy ht (he _ hi) (h₂ _ hi))).le
  rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul]
  have hp := angularPrice_pos ht
  have hh := heatLoss_nonneg Ω (by norm_num : (0:ℝ) ≤ 1/4)
  gcongr
  exact next_mass he h₂

def earlyConstant := firstMass * 38 + nextMass * 410

include hf he hr hy ht in
theorem early_price :
    Expected (law d) (fun U => ∑ i ∈ s, cost hd hs U i r y θ)
      (angularPrice θ * (earlyConstant * heatLoss Ω (1/4))) := by
  let p := fun i : Index (4*d) => number i < 50
  have ha := first_price hd hs hf (s:=s.filter p)
    (fun i hi => he i (Finset.mem_filter.mp hi).1)
    (fun _ hi => (Finset.mem_filter.mp hi).2) hr hy ht
  have hb := next_price hd hs hf (s:=s.filter (fun i => ¬ p i))
    (fun i hi => he i (Finset.mem_filter.mp hi).1)
    (fun _ hi => le_of_not_gt (Finset.mem_filter.mp hi).2) hr hy ht
  apply ((ha.add hb).mono (g:=fun U => ∑ i ∈ s, cost hd hs U i r y θ)
    (fun U => (Finset.sum_filter_add_sum_filter_not s p _).symm.le)).le
  unfold earlyConstant
  apply le_of_eq
  linear_combination firstMass * heatLoss Ω (1/4) * 38 * first_identity ht

end Channel
end StrictPolya
end
end

/-! ## The separated-count comparison, including eigenvalues at the threshold -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Real Translation
variable {i : Index (4*d)} {k : Fin (4*d)} {ξ η : Ambient d}

open Frames Defect Average
open StrictPolya.Random (Sample line)
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
  (i : Index (4*d)) {r y θ : ℝ}


theorem early_constant :
    Level.radius^2/12 * ((∫ θ in Level.Angles, angularPrice θ) * earlyConstant) ≤
      15000 * levelWidth^2 := by
  have hc : 0 ≤ earlyConstant := by norm_num [earlyConstant,firstMass,nextMass]
  have hh := angularPrice_bound
  apply le_trans (b:=Level.radius^2/12 * ((3/2*1550/0.55) * earlyConstant))
  · gcongr
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · norm_num [earlyConstant,firstMass,nextMass,Level.radius,levelWidth]

include hf in
theorem early_sum (s : Finset (Index (4*d))) (he : ∀ i ∈ s, early i) :
    Expected (law d) (fun U => |∑ i ∈ s, dev hd hs U i|)
      (15000 * levelWidth^2 * heatLoss Ω (1/4)) := by
  apply (grouping hd hs hf s
    (c:=fun θ => angularPrice θ * (earlyConstant * heatLoss Ω (1/4)))
    (Integrable.mul_const angularPrice_int _)
    (fun _ hr _ hy _ ht => early_price hd hs hf he hr hy ht)).le
  rw [integral_mul_const,← mul_assoc _ earlyConstant,← mul_assoc]
  exact mul_le_mul_of_nonneg_right early_constant (heatLoss_nonneg _ (by norm_num))

include hf in
/-- Averaging in the level at fixed real-shift distribution costs at most
`0.049 H`. The two averages inside the deviation include equality. -/
theorem comparison :
    Expected (law d)
      (fun U => |Level.deviation (averageCount hd (measurable hs U))|)
      (0.049 * heatLoss Ω (1/4)) := by
  have h₁ := early_sum hd hs hf (Finset.univ.filter early) fun _ hi => (Finset.mem_filter.mp hi).2
  have h₂ := late_sum hd hs hf (Finset.univ.filter (fun i => ¬early i))
    fun _ hi => (Finset.mem_filter.mp hi).2
  apply ((h₁.add h₂).le ?_).mono
  · intro U
    have := finite_domain hs hf U
    rw [deviation_eq]
    apply le_trans _ (abs_add_le _ _)
    unfold dev
    rw [Finset.sum_filter_add_sum_filter_not]
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [levelWidth]) (heatLoss_nonneg _ (by norm_num))

end Channel
end StrictPolya
end
end
