/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.FrameTail
public import StrictPolya.Geometry.PairDomination
public import StrictPolya.Geometry.PriorProduct
public import StrictPolya.Geometry.RowIntegral
import Mathlib.Tactic

/-! # The averaged cost of passing to the diagonal -/

/-! ## Geometric suppression outside the first 1500 unsigned axes -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

def tailStep (n : ℕ) : ℝ := if 3000 ≤ n then 2 * 0.92^n else 0

def outside (i : Index (4*d)) : ℝ := 1 / (d:ℝ)^53 + i.elim 0 (fun k => tailStep k.val)

theorem outside_pos (hd : 100000000 ≤ d) (i : Index (4*d)) : 0 < outside i := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  cases i with
  | none => simp only [outside,Option.elim_none]; positivity
  | some k =>
    simp only [outside,Option.elim_some,tailStep]
    split <;> positivity

private theorem outside_late (i : Index (4*d)) : 1 / (d:ℝ)^53 ≤ outside i := by
  apply le_add_of_nonneg_right
  cases i with
  | none => exact le_rfl
  | some k =>
    change 0 ≤ tailStep k.val
    unfold tailStep
    split <;> positivity

private theorem outside_step (hi : ¬head (some k)) :
    0.70^(k.val/2) ≤ (outside (some k))^2 := by
  have hn : 3000 ≤ k.val := Nat.le_of_not_gt hi
  have h₀ : 0.70^(k.val/2) ≤ ((0.92:ℝ)^(2 * (k.val/2)))^2 := by
    rw [← pow_mul,show 2 * (k.val/2) * 2 = 4 * (k.val/2) by omega,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₁ : (0.92:ℝ)^(2 * (k.val/2)) ≤ 2 * 0.92^k.val := by
    have h₂ := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤0.92) (by norm_num)
      (by omega : k.val ≤ 2 * (k.val/2) + 1)
    rw [pow_succ] at h₂
    linarith only [h₂,show 0 ≤ (0.92:ℝ)^k.val by positivity]
  refine h₀.trans (pow_le_pow_left₀ (by positivity) (h₁.trans ?_) _)
  change _ ≤ 1 / (d:ℝ)^53 + tailStep k.val
  rw [tailStep,ite_eq_left hn]
  exact le_add_of_nonneg_left (by positivity)

theorem outside_miss (hd : 100000000 ≤ d) (hi : ¬head i) :
    ∃ n : ℕ, n ≤ earlyLength d ∧ (0.70:ℝ)^n ≤ (outside i)^2 ∧
      ∀ ξ ∈ support i, ∀ j : Fin d, j.val < n → axisMiss j (ξ j) := by
  have ht (l : Index (4*d)) : (0.70:ℝ)^earlyLength d ≤ (outside l)^2 := by
    have hu := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 / (d:ℝ)^53 by positivity) (outside_late l) 2
    rw [div_pow,one_pow,← pow_mul] at hu
    exact (miss_decay_bound hd).trans hu
  cases i with
  | none => exact ⟨_,le_rfl,ht _,fun _ h j _ => central_miss h j⟩
  | some k =>
    by_cases hk : k.val/2 ≤ earlyLength d
    · exact ⟨_,hk,outside_step hi,fun ξ h j hj =>
        earlier_miss (output_positive k ξ h).1 j (by omega)⟩
    exact ⟨_,le_rfl,ht _,fun ξ h j hj => earlier_miss (output_positive k ξ h).1 j (by omega)⟩

private theorem tailStep_sum (n : ℕ) : (∑ k : Fin n, tailStep k.val) ≤ 1/10^100 := by
  rw [Fin.sum_univ_eq_sum_range]
  unfold tailStep
  rw [← Finset.sum_filter,← Finset.mul_sum,
    show (Finset.range n).filter (fun k => 3000 ≤ k) = Finset.Ico 3000 n by
      ext k
      simp [and_comm]]
  refine (mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num)
    (by norm_num)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [show 3000 = 100*30 by norm_num,pow_mul]
  have hs : (0.92:ℝ)^100 ≤ 1/4000 := by norm_num
  exact le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs _) (by norm_num))
    (by norm_num)) (by norm_num)

theorem outside_sum (hd : 100000000 ≤ d) :
    (∑ i : Index (4*d), outside i) ≤ 1/10^99 := by
  have hd' : 100000000 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have ht : (4 * (d:ℝ) + 1) * (1 / (d:ℝ)^53) ≤ 1/10^100 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),pow_succ]
    have hb := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hd' 52) hp.le
    linarith only [hb,hd']
  rw [show (∑ i : Index (4*d), outside i) =
      (4 * (d:ℝ) + 1) * (1 / (d:ℝ)^53) + ∑ k : Fin (4*d), tailStep k.val by
    simp only [outside,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Index,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,Fintype.sum_option,
      Option.elim_none,Option.elim_some,zero_add]
    push_cast
    rfl]
  linarith only [ht,tailStep_sum (4*d)]


end DiagonalPrice

end StrictPolya
end
end

/-! ## Integrated diagonal estimate off the head -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

theorem nonhead_core (hd : 100000000 ≤ d) (hi : ¬head i) (v : Ambient d) :
    core i (maskOn (support_measurableSet i)) 1 v ≤
      phaseDensity d * 10^50 * outside i * (5000 * min 1 (‖v‖^2)) := by
  let μ := angularFrequencyMeasure d
  let P := phaseDensity d * 10^50
  let r := outside i
  let K := 5000 * min 1 (‖v‖^2)
  let A := (support i).indicator (fun ξ => rowMajorant ξ ^ 2)
  let B (ξ : Ambient d) := rowMajorant (ξ-v) ^ 2
  let f := density i (maskOn (support_measurableSet i)) 1 v
  have hp : 0 ≤ P := mul_nonneg (phaseDensity_nonneg d) (by positivity)
  have hr : 0 < r := outside_pos hd i
  have hk : 0 ≤ K := by unfold K; positivity
  have h₂ := rowMajorant_pow_integrable hd (Or.inr (rfl : 2 = 2))
  have ia : Integrable A μ := h₂.indicator (support_measurableSet _)
  have ib : Integrable B μ := h₂.comp_sub_right _
  have ig : Integrable f μ := density_integrable hd _ _ _ _
  obtain ⟨n,hn,hp',hs⟩ := outside_miss hd hi
  have ha : (∫ ξ, A ξ ∂μ) ≤ P * r^2 := by
    rw [show (∫ ξ, A ξ ∂μ) = ∫ ξ in support i, rowMajorant ξ ^ 2 ∂μ from
      integral_indicator (support_measurableSet i)]
    exact (rowMajorant_misses hd (.inr rfl) hn hs).trans (mul_le_mul_of_nonneg_left hp' hp)
  have hb : (∫ ξ, B ξ ∂μ) ≤ P := by
    rw [show (∫ ξ, B ξ ∂μ) = ∫ ξ, rowMajorant ξ ^ 2 ∂μ from
      integral_sub_right_eq_self (fun ξ => rowMajorant ξ ^ 2) v]
    exact rowMajorant_integral hd (.inr rfl)
  have hm (ξ : Ambient d) : 2*r * f ξ ≤ (A ξ + r^2 * B ξ) * K := by
    dsimp only [f,density,A,B]
    rw [maskOn_val,RealSymbol.one_apply,mul_one]
    by_cases hξ : ξ ∈ support i
    · rw [ite_eq_left hξ,one_mul,indicator_of_mem hξ,← mul_assoc]
      exact mul_le_mul (by linarith only [sq_nonneg (rowMajorant ξ - r * rowMajorant (ξ-v))])
        (variance_bound i ξ v) (variance_nonneg _ _ _) (by positivity)
    rw [ite_eq_right hξ,zero_mul,zero_mul,zero_mul,mul_zero,indicator_of_notMem hξ]
    positivity
  have he := integral_mono (ig.const_mul (2*r)) ((ia.add (ib.const_mul (r^2))).mul_const K) hm
  simp only [Pi.add_apply, integral_mul_const] at he
  rw [integral_add ia (ib.const_mul _),integral_const_mul,integral_const_mul] at he
  change (∫ ξ, f ξ ∂μ) ≤ P * r * K
  apply le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
  exact he.trans ((mul_le_mul_of_nonneg_right (add_le_add ha
    (mul_le_mul_of_nonneg_left hb (sq_nonneg _))) hk).trans_eq (by ring))

theorem nonhead_charge (hd : 100000000 ≤ d) (hi : ¬head i) (v : Ambient d) :
    charge hd i v ≤ (10^61 * outside i) * low v := by
  rw [charge,ite_eq_right hi]
  have hk : 0 ≤ 3/levelWidth^2 := by norm_num [levelWidth]
  have hn : 0 ≤ outside i := (outside_pos hd i).le
  refine (mul_le_mul_of_nonneg_right (nonhead_core hd hi v) hk).trans ?_
  calc
    _ = (10^50*outside i*5000*(3/levelWidth^2)) * (phaseDensity d * min 1 (‖v‖^2)) := by ring
    _ ≤ (10^50*outside i*5000*(3/levelWidth^2)) * (5*low v) :=
      mul_le_mul_of_nonneg_left (compare_low v) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num [levelWidth]; linarith only [hn]) (low_nonneg v)

theorem nonhead_cost (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hi : ¬head i) :
    Expected (Frames.law d) (fun U => cost hd (Frames.domain U Ω) i)
      ((10^61 * outside i) * heatLoss Ω (1/4)) := by
  rw [← zero_add ((10^61 * outside i) * heatLoss Ω (1/4)),
    ← zero_mul (upperLoss Ω)]
  apply cost_bound hd hs hf
  intro v
  rw [zero_mul,zero_add]
  refine (Expected.of_const _).mono fun U => ?_
  exact (nonhead_charge hd hi _).trans_eq (by simp only [low,Frames.dir_norm])


end DiagonalPrice

end StrictPolya
end
end

/-! ## The first-endpoint tests on the retained signed prefixTest -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

open Early (retain retain_injective retain_le retain_surj)
variable {l : Fin (4*d)} {ξ v : Ambient d}

def last (k : Fin (4*d)) := Fin.last (axis k).val

theorem retain_last (k : Fin (4*d)) : retain k (last k) = axis k := rfl

theorem prod_except (k : Fin (4*d)) (f : Fin d → ℝ) :
    (∏ j ∈ Finset.univ.erase (last k), f (retain k j)) = ∏ j ∈ Finset.Iio (axis k), f j := by
  refine Finset.prod_bij (fun j _ => retain k j) ?_
    (fun _ _ _ _ h => retain_injective k h) ?_ (fun _ _ => rfl)
  · intro j hj
    refine Finset.mem_Iio.mpr (lt_of_le_of_ne (retain_le k j) ?_)
    exact fun he => (Finset.mem_erase.mp hj).1 (retain_injective k (he.trans (retain_last k).symm))
  intro j hj
  have hj' := Finset.mem_Iio.mp hj
  obtain ⟨m,hm⟩ := retain_surj k j hj'.le
  refine ⟨m,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,hm⟩
  rintro rfl
  exact hj'.ne (hm.symm.trans (retain_last _))

def ownPart (k : Fin (4*d)) (F : Test) : ℝ → ℝ :=
  (Icc (lowerEdge (axis k)) 2.4).indicator F.val

def priorPart (l : Fin (4*d)) (v : Ambient d) (j : Fin d) (x : ℝ) :=
  priorTest l v j (x-v j/2)

def prefixTest (k l : Fin (4*d)) (v : Ambient d) (F : Test)
    (z : Ambient ((axis k).val+1)) :=
  ownPart k F (Rows.sign k * z (last k)) *
    ∏ j ∈ Finset.univ.erase (last k), priorPart l v (retain k j) (z j)

theorem prefix_valid (k l : Fin (4*d)) (v : Ambient d) (F : Test) :
    AxisTest (last k) (Rows.sign k) (lowerEdge (axis k)) (prefixTest k l v F) := by
  have hm (j : Fin ((axis k).val+1)) : Measurable (fun z : Ambient ((axis k).val+1) => z j) :=
    (PiLp.continuous_apply 2 (fun _ => ℝ) _).measurable
  refine ⟨sign_abs _,?_,?_,?_⟩
  · exact ((F.meas.indicator measurableSet_Icc).comp
      (measurable_const.mul (hm _))).mul (Finset.measurable_prod _
      (f := fun j (z : Ambient ((axis k).val+1)) => priorPart l v (retain k j) (z j)) fun j _ =>
        (Test.meas _).comp ((hm j).sub_const _))
  · intro z
    have ho (x) : ownPart k F x ∈ Icc (0:ℝ) 1 := by
      unfold ownPart indicator
      split
      · exact F.bounds _
      simp
    refine ⟨mul_nonneg (ho _).1 (Finset.prod_nonneg fun _ _ => Test.nonneg _ _),?_⟩
    exact (mul_le_of_le_one_right (ho _).1
      (Finset.prod_le_one₀ (fun _ _ => Test.nonneg _ _) (fun _ _ => Test.le_one _ _))).trans (ho _).2
  intro z hz
  exact mem_of_indicator_ne_zero (left_ne_zero_of_mul hz)

theorem prefix_eq (hk : firstList k = true) (hx : ξ ∈ support (some k))
    (l : Fin (4*d)) (v : Ambient d) (F : Test) :
    prefixTest k l v F (retainCoords (retain k) ξ) =
      F (signedCoord k ξ) * ∏ j ∈ Finset.Iio (axis k), priorPart l v j (ξ j) := by
  have h := support_signedCoord k ξ hx
  have h' : Rows.sign k * ξ (axis k) ∈ Icc (lowerEdge (axis k)) 2.4 :=
    ⟨h.1.le,(h.2 hk).le⟩
  rw [prefixTest,ownPart,retainCoords_apply,retain_last,indicator_of_mem h']
  exact congrArg (F (signedCoord k ξ) * ·) (prod_except k (fun j => priorPart l v j (ξ j)))

theorem priorPart_miss (hd : 100000000 ≤ d) (hi : head (some k))
    (hx : ξ ∈ support (some k)) (hv : Small v) {j : Fin d}
    (hj : j ∈ Finset.Iio (axis k)) (he : j ≠ axis l) : priorPart l v j (ξ j) = 1 := by
  have hj' := Finset.mem_Iio.mp hj
  rw [priorPart,priorTest,ite_eq_right he]
  exact Test.misses_value (firstList_miss hx (head_first hd hi) j hj')
    (hv j (lt_trans (show j.val < (axis k).val from hj') (head_axis hd hi)))

theorem prefix_current (hd : 100000000 ≤ d) (hi : head (some k))
    (hx : ξ ∈ support (some k)) (hv : Small v) :
    prefixTest k k v (Test.own (axis k) (signedCoord k v)) (retainCoords (retain k) ξ) =
      transition (axis k) (signedCoord k v) (signedCoord k ξ) := by
  rw [prefix_eq (head_first hd hi) hx,
    Finset.prod_eq_one (fun j hj => priorPart_miss hd hi hx hv hj (Finset.mem_Iio.mp hj).ne),
    mul_one]
  rfl

theorem prefix_prior (hd : 100000000 ≤ d) (hi : head (some k))
    (hx : ξ ∈ support (some k)) (hv : Small v) (hl : axis l < axis k) :
    prefixTest k l v Test.full (retainCoords (retain k) ξ) =
      transition (axis l) (signedCoord l v) (signedCoord l ξ) := by
  rw [prefix_eq (head_first hd hi) hx,Finset.prod_eq_single_of_mem _ (Finset.mem_Iio.mpr hl)
    (fun _ hj h => priorPart_miss hd hi hx hv hj h),priorPart,priorTest,ite_eq_left rfl]
  change 1 * transition _ _ (Rows.sign l * (ξ (axis l)-v (axis l)/2)+signedCoord l v/2) = _
  simp only [one_mul,signedCoord]
  congr 1
  ring


end DiagonalPrice

end StrictPolya
end
end

/-! ## Separating the current axis from the earlier Gaussian coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

open Early (retain retain_injective)
variable {l : Fin (4*d)} {ξ v : Ambient d}

def ownPrice (k : Fin (4*d)) (F : Test) :=
  ∫ x in Icc (lowerEdge (axis k)) 2.4,
    F x * pairDensity (shiftWidth d (axis k)) (groupWidth (axis k)) x

def endpointProduct (k : Fin (4*d)) (ρ v ξ : Ambient d) :=
  headProfileMass ρ (axis k) (Rows.sign k) (shiftWidth d (axis k)) ξ *
    endpointProfile ρ v (axis k) (Rows.sign k) (shiftWidth d (axis k)) ξ

def prefixDensity (k l : Fin (4*d)) (F : Test) (ρ v ξ : Ambient d) :=
  prefixTest k l v F (retainCoords (retain k) ξ) * endpointProduct k ρ v ξ

theorem ownPrice_nonneg (hd : 100000000 ≤ d) (hi : head (some k)) (F : Test) :
    0 ≤ ownPrice k F :=
  setIntegral_nonneg measurableSet_Icc (fun x hx => mul_nonneg (F.nonneg x)
    ((headData_of_index d (head_axis hd hi)).pairDensity_nonneg hx.1))

theorem ownPrice_full (hd : 100000000 ≤ d) (hi : head (some k)) :
    ownPrice k Test.full ≤ through d (axis k) := by
  simp only [ownPrice,Test.full,one_mul]
  exact (headData_of_index d (head_axis hd hi)).pairDensity_mass

theorem ownPrice_own (hd : 100000000 ≤ d) (hi : head (some k)) (hv : Small v) :
    ownPrice k (Test.own (axis k) (signedCoord k v)) ≤ 0.09 * direct d (axis k) :=
  transition_mass d (head_axis hd hi) (by rw [signed_abs]; exact hv _ (head_axis hd hi))

theorem prefix_integral (k l : Fin (4*d)) (F : Test) (ρ v : Ambient d) :
    (∫ z, prefixTest k l v F z *
      (pairDensity (shiftWidth d (axis k)) (groupWidth (axis k)) (Rows.sign k*z (last k)) *
      otherGauss (last k) (retainCoords (retain k) (ρ-(1/2:ℝ) • v)) z)) =
      ownPrice k F * priorProduct k l v ρ := by
  let q (x : ℝ) := ownPart k F x * pairDensity (shiftWidth d (axis k)) (groupWidth (axis k)) x
  let r (j : Fin d) (x : ℝ) := priorPart l v j x * gaussDensity (x+(ρ j-v j/2))
  let f (j : Fin ((axis k).val+1)) (x : ℝ) :=
    if j = last k then q (Rows.sign k*x) else r (retain k j) x
  have hq : (∫ x, q x) = ownPrice k F := by
    unfold q ownPart ownPrice
    simp only [← indicator_mul_left _ _
      (pairDensity (shiftWidth d (axis k)) (groupWidth (axis k))),integral_indicator measurableSet_Icc]
  have he (z : Ambient ((axis k).val+1)) :
      prefixTest k l v F z *
        (pairDensity (shiftWidth d (axis k)) (groupWidth (axis k)) (Rows.sign k*z (last k)) *
        otherGauss (last k) (retainCoords (retain k) (ρ-(1/2:ℝ) • v)) z) =
      ∏ j, f j (z j) := by
    rw [← Finset.mul_prod_erase _ (fun j => f j (z j)) (Finset.mem_univ (last k)),
      prefixTest,mul_mul_mul_comm]
    congr 1
    · simp only [f,ite_eq_left rfl,q]
    rw [otherGauss,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [retainCoords_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
      show (1/2:ℝ) * v (retain k j) = v (retain k j) / 2 by ring]
    simp only [f,ite_eq_right (Finset.mem_erase.mp hj).1,r]
  simp_rw [he]
  rw [ambient_integral_prod f,← Finset.mul_prod_erase _ (fun j => ∫ x, f j x)
    (Finset.mem_univ (last k))]
  congr 1
  · simp only [f,ite_eq_left rfl,integral_sign (sign_abs k) q,hq]
  rw [priorProduct,← prod_except k (fun j => (priorTest l v j).gauss (ρ j))]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [f,ite_eq_right (Finset.mem_erase.mp hj).1,r,priorPart]
  exact Test.gauss_center _ _ _

theorem prefixDensity_nonneg (hd : 100000000 ≤ d) (hi : head (some k))
    (l : Fin (4*d)) (F : Test) (p : Line (some k)) (v ξ : Ambient d) :
    0 ≤ prefixDensity k l F p.ρ v ξ := by
  have hw := prefix_valid k l v F
  by_cases hz : prefixTest k l v F (retainCoords (retain k) ξ) = 0
  · simp only [prefixDensity,hz,zero_mul,le_refl]
  have hx := hw.support _ hz
  rw [retainCoords_apply,retain_last] at hx
  exact mul_nonneg (hw.bounds _).1 (mul_nonneg
    ((headData_of_index d (head_axis hd hi)).headProfileMass_nonneg p.residual_le.1 hx)
    (levelProfile_pos _).le)

theorem prefix_cap (hd : 100000000 ≤ d) (hi : head (some k))
    (l : Fin (4*d)) (F : Test) (p : Line (some k)) (hv : Small v) :
    IntegralCap (angularFrequencyMeasure d) (prefixDensity k l F p.ρ v)
      (phaseDensity d * exp (-‖v‖^2/4) * (ownPrice k F * priorProduct k l v p.ρ)) := by
  have hj := head_axis hd hi
  have h := headData_of_index d hj
  have hu : Rows.sign k * v (axis k) ≤ 0.017 := by
    exact (le_abs_self _).trans ((signed_abs k v).le.trans (hv _ hj))
  have hm := (prefix_valid k l v F).pair_domination h hd hj (retain k)
    (retain_injective k) p.ρ v p.residual_le.1 hu
  refine ⟨hm.1,ae_of_all _ (prefixDensity_nonneg hd hi l F p v),?_⟩
  rw [← prefix_integral]
  exact hm.2


end DiagonalPrice

end StrictPolya
end
end

/-! ## Active preceding steps and the pointwise displacement majorant -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

variable {l : Fin (4*d)} {ξ v : Ambient d}

def preceding (k : Fin (4*d)) :=
  Finset.univ.filter (fun l : Fin (4*d) => l < k ∧ axis l < axis k)

def steps (k : Fin (4*d)) := insert k (preceding k)

theorem preceding_iff : l ∈ preceding k ↔ l < k ∧ axis l < axis k := by simp [preceding]

theorem preceding_card (hk : firstList k = true) :
    (preceding k).card ≤ 2*(axis k).val := by
  refine le_trans ?_ (Finset.card_range (2*(axis k).val)).le
  apply Finset.card_le_card_of_injOn Fin.val
  · intro j hj
    obtain ⟨hj',ha⟩ := preceding_iff.mp hj
    change (axis j).val < (axis k).val at ha
    rw [axes_per_list _ (firstList_mono hk hj'.le)] at ha
    exact Finset.mem_range.mpr (by omega)
  exact fun _ _ _ _ h => Fin.ext h

theorem steps_iff : l ∈ steps k ↔ l = k ∨ (l < k ∧ axis l < axis k) :=
  Finset.mem_insert.trans (or_congr Iff.rfl preceding_iff)

theorem variance_steps (hd : 100000000 ≤ d) (hi : head (some k))
    (hx : ξ ∈ support (some k)) (hv : Small v) :
    variance (some k) ξ (ξ-v) ≤ ∑ l ∈ steps k, increment l ξ (ξ-v) := by
  rw [steps,Finset.sum_insert (by simp [preceding])]
  refine (variance_prefix k ξ (ξ-v)).trans (add_le_add le_rfl (le_of_eq (Eq.symm ?_)))
  refine Finset.sum_subset ?_ ?_
  · exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(preceding_iff.mp hj).1⟩
  intro j hj hne
  have hl := (Finset.mem_filter.mp hj).2
  have he : axis j = axis k := (earlier_axis (head_first hd hi) hl).eq_or_lt.resolve_right
    (fun h => hne (preceding_iff.mpr ⟨hl,h⟩))
  exact increment_opposite hd hi hl he hx hv

def factor (k l : Fin (4*d)) (v : Ambient d) : Test :=
  if l = k then Test.own (axis k) (signedCoord k v) else Test.full

def stepMass (k l : Fin (4*d)) : ℝ :=
  if l = k then 0.09 * direct d (axis k) else through d (axis k)

theorem stepMass_pos (k l : Fin (4*d)) : 0 < stepMass k l := by
  unfold stepMass
  split
  · exact mul_pos (by norm_num) (direct_pos _ _)
  exact through_pos _ _

theorem stepMass_bound (hd : 100000000 ≤ d) (hi : head (some k)) (hv : Small v)
    (l : Fin (4*d)) : ownPrice k (factor k l v) ≤ stepMass k l := by
  unfold factor stepMass
  split
  · exact ownPrice_own hd hi hv
  exact ownPrice_full hd hi

theorem prefix_value (hd : 100000000 ≤ d) (hi : head (some k))
    (hx : ξ ∈ support (some k)) (hv : Small v) (hl : l ∈ steps k) :
    prefixTest k l v (factor k l v) (retainCoords (Early.retain k) ξ) =
      transition (axis l) (signedCoord l v) (signedCoord l ξ) := by
  unfold factor
  rcases steps_iff.mp hl with rfl | h
  · rw [ite_eq_left rfl]
    exact prefix_current hd hi hx hv
  rw [ite_eq_right h.1.ne]
  exact prefix_prior hd hi hx hv h.2

def activePair (hd : 100000000 ≤ d) (k : Fin (4*d)) (ω : Random.Sample d)
    (v ξ : Ambient d) :=
  Random.w hd (some k) ω ξ * rowMajorant ξ * rowMajorant (ξ-v) * Random.U hd (some k) ω (ξ-v)

theorem activePair_nonneg (hd : 100000000 ≤ d) (k : Fin (4*d)) (ω : Random.Sample d)
    (v ξ : Ambient d) : 0 ≤ activePair hd k ω v ξ :=
  mul_nonneg (mul_nonneg (mul_nonneg (Random.w_nonneg _ _ _ _) (rowMajorant_nonneg _))
    (rowMajorant_nonneg _)) (Random.U_bounds _ _ _ _).1

theorem activePair_le (hd : 100000000 ≤ d) (hi : head (some k))
    (hx : ξ ∈ support (some k)) (hv : Small v) (ω : Random.Sample d) :
    activePair hd k ω v ξ ≤ endpointProduct k (Random.line hd (some k) ω).ρ v ξ := by
  let p := Random.line hd (some k) ω
  have h := headData_of_index d (head_axis hd hi)
  have hu : Rows.sign k * v (axis k) ≤ 0.017 :=
    (le_abs_self _).trans ((signed_abs k v).le.trans (hv _ (head_axis hd hi)))
  have hs := h.endpoint_sup (sign_abs k) p.ρ v ξ (axis k) p.residual_le.1
    (support_signedCoord k ξ hx).1.le hu
  rw [activePair,mul_assoc _ (rowMajorant _),endpointProduct,← headWeight_eq hd hi ω hx]
  exact mul_le_mul_of_nonneg_left
    ((Random.U_le_maxProfile hd (some k) ω (ξ-v)).trans_eq hs)
    (mul_nonneg (Random.w_nonneg _ _ _ _) (rowMajorant_nonneg _))

def piece (k l : Fin (4*d)) (ρ v ξ : Ambient d) :=
  turnRate^2 * v (axis l)^2 * prefixDensity k l (factor k l v) ρ v ξ

theorem density_steps (hd : 100000000 ≤ d) (hi : head (some k))
    (hv : Small v) (ω : Random.Sample d) (ξ : Ambient d) :
    density (some k) (Random.w hd (some k) ω) (Random.U hd (some k) ω) v ξ ≤
      ∑ l ∈ steps k, piece k l (Random.line hd (some k) ω).ρ v ξ := by
  by_cases hx : ξ ∈ support (some k)
  case neg =>
    simp only [density,Random.w_apply,dite_eq_right hx,zero_mul]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
      (prefixDensity_nonneg hd hi _ _ _ _ _)
  change activePair hd k ω v ξ * variance (some k) ξ (ξ-v) ≤ _
  refine (mul_le_mul_of_nonneg_left (variance_steps hd hi hx hv)
    (activePair_nonneg _ _ _ _ _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl' : l ≤ k := (steps_iff.mp hl).elim (fun e => e.le) fun h => h.1.le
  rw [piece,prefixDensity,prefix_value hd hi hx hv hl]
  have hh := transition_increment (firstList_mono (head_first hd hi) hl') ξ v
  refine (mul_le_mul (activePair_le hd hi hx hv ω) hh (sq_nonneg _)
    ((activePair_nonneg _ _ _ _ _).trans (activePair_le hd hi hx hv ω))).trans_eq ?_
  ring


end DiagonalPrice

end StrictPolya
end
end

/-! ## The small-displacement estimate after averaging the signed shifts -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

variable {v : Ambient d}

def energy (v : Ambient d) := phaseDensity d * exp (-‖v‖^2/4)

def stepFactor (k l : Fin (4*d)) (v : Ambient d) :=
  turnRate^2 * v (axis l)^2 * (energy v * stepMass k l)

def stepBudget (k l : Fin (4*d)) :=
  stepMass k l * ∏ j ∈ Finset.Iio (axis k), priorBudget k l j

theorem energy_nonneg (v : Ambient d) : 0 ≤ energy v :=
  mul_nonneg (phaseDensity_nonneg _) (exp_pos _).le

theorem stepFactor_nonneg (k l : Fin (4*d)) (v : Ambient d) : 0 ≤ stepFactor k l v :=
  mul_nonneg (by positivity) (mul_nonneg (energy_nonneg v) (stepMass_pos _ _).le)

theorem stepBudget_nonneg (k l : Fin (4*d)) : 0 ≤ stepBudget k l := by
  refine mul_nonneg (stepMass_pos _ _).le (Finset.prod_nonneg fun j _ => ?_)
  unfold priorBudget
  split
  · exact mul_nonneg (by norm_num) (varying_pos _).le
  norm_num

theorem piece_cap (hd : 100000000 ≤ d) (hi : head (some k)) (hv : Small v)
    (l : Fin (4*d)) (p : Line (some k)) :
    IntegralCap (angularFrequencyMeasure d) (piece k l p.ρ v)
      (stepFactor k l v * priorProduct k l v p.ρ) := by
  let r := turnRate^2 * v (axis l)^2
  have hr : 0 ≤ r := by unfold r; positivity
  refine ((prefix_cap hd hi l (factor k l v) p hv).const_mul hr).mono ?_
  change r * (energy v * (ownPrice _ _ * _)) ≤ _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (stepMass_bound hd hi hv l) (prior_nonneg _ _ _ _))
    (energy_nonneg v)) hr).trans_eq (by unfold stepFactor r; ring)

theorem sampled_small (hd : 100000000 ≤ d) (hi : head (some k))
    (hv : Small v) (ω : Random.Sample d) :
    sampled hd (some k) ω v ≤
      ∑ l ∈ steps k, stepFactor k l v * priorProduct k l v (Random.line hd (some k) ω).ρ := by
  have hm := IntegralCap.sum (steps k)
    (b := fun l => stepFactor k l v * priorProduct k l v (Random.line hd (some k) ω).ρ)
    (f := fun l => piece k l (Random.line hd (some k) ω).ρ v)
    (fun l _ => piece_cap hd hi hv l (Random.line hd (some k) ω))
  exact (integral_mono (density_integrable hd _ _ _ _) hm.integrable
    (density_steps hd hi hv ω)).trans hm.le

theorem expectation_small (hd : 100000000 ≤ d) (hi : head (some k))
    (hv : Small v) :
    expectation hd (some k) v ≤
      ∑ l ∈ steps k, turnRate^2 * v (axis l)^2 * (energy v * stepBudget k l) := by
  have hm := IntegralCap.sum (steps k)
    (b := fun l => stepFactor k l v * ∏ j ∈ Finset.Iio (axis k), priorBudget k l j)
    (f := fun l ω => stepFactor k l v * priorProduct k l v (Random.line hd (some k) ω).ρ)
    (fun l _ => (prior_cap hd hi l hv).const_mul (stepFactor_nonneg _ _ _))
  refine (integral_mono (sampled_integrable hd (some k) v) hm.integrable
    (sampled_small hd hi hv)).trans (hm.le.trans_eq ?_)
  exact Finset.sum_congr rfl fun l _ => by unfold stepBudget stepFactor; ring

theorem small_charge (hd : 100000000 ≤ d) (hi : head (some k)) (v : Ambient d) :
    charge hd (some k) v ≤
      (∑ l ∈ steps k, (2.78/levelWidth * turnRate^2 * energy v * stepBudget k l) * v (axis l)^2) +
        tailCharge hd (some k) v := by
  rw [tailCharge]
  split
  next hv =>
    rw [add_zero,charge,ite_eq_left hi]
    refine (mul_le_mul_of_nonneg_right (expectation_small hd hi hv)
      (by norm_num [levelWidth] : 0 ≤ 2.78 / levelWidth)).trans_eq ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  apply le_add_of_nonneg_left
  refine Finset.sum_nonneg fun l _ => ?_
  have := stepBudget_nonneg k l
  have := energy_nonneg v
  unfold levelWidth
  positivity


end DiagonalPrice

end StrictPolya
end
end

/-! ## Averaging the signed-coordinate prices over orthogonal frames -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

def bracket (d j : ℕ) :=
  direct d j * 0.8^j + 2*j * (through d j * varying j * 0.8^(j-1))

def headFactor (d : ℕ) := 2.78 / levelWidth * turnRate^2 * (4.005/d) * 0.09

theorem bracket_nonneg (d j : ℕ) : 0 ≤ bracket d j := by
  have := direct_pos d j
  have := through_pos d j
  have := varying_pos j
  unfold bracket
  positivity

theorem headFactor_nonneg (d : ℕ) : 0 ≤ headFactor d := by
  unfold headFactor levelWidth
  positivity

theorem stepBudget_sum (hk : firstList k = true) :
    (∑ l ∈ steps k, stepBudget k l) ≤ 0.09 * bracket d (axis k) := by
  let j := (axis k).val
  let C := through d j * (0.09 * varying j * 0.8^(j-1))
  have hc : 0 ≤ C := by
    have := through_pos d j
    have := varying_pos j
    unfold C
    positivity
  have he : (∑ l ∈ preceding k, stepBudget k l) = ∑ _l ∈ preceding k, C := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [stepBudget,stepMass,ite_eq_right (preceding_iff.mp hl).1.ne,
      prior_earlier (preceding_iff.mp hl).2]
  have hh : ((preceding k).card:ℝ) ≤ 2*j := by exact_mod_cast preceding_card hk
  rw [steps,Finset.sum_insert (by simp [preceding]),he,Finset.sum_const,nsmul_eq_mul,
    stepBudget,prior_current,stepMass,ite_eq_left rfl]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hc)).trans_eq
    (by unfold bracket C j; ring)

theorem step_average (k l : Fin (4*d)) (v : Ambient d) :
    Expected (Frames.law d) (fun U =>
      (2.78/levelWidth * turnRate^2 * energy (Frames.dir v U) * stepBudget k l) *
        Frames.dir v U (axis l)^2)
      ((2.78/levelWidth * turnRate^2 * energy v * stepBudget k l) * (‖v‖^2 / d)) := by
  have he : Expected (Frames.law d) (fun U => Frames.dir v U (axis l)^2) (‖v‖^2/d) :=
    Expected.of_integral (Frames.int_cont ((Frames.coord_cont v (axis l)).pow 2))
      (Frames.frame_second _ _).le
  have he' (U : Frames.Frame d) : energy (Frames.dir v U) = energy v := by
    simp only [energy,Frames.dir_norm]
  simp_rw [he']
  have := stepBudget_nonneg k l
  have := energy_nonneg v
  exact he.scale (by unfold levelWidth; positivity)

theorem average_sum (hd : 100000000 ≤ d) (hi : head (some k)) (v : Ambient d) :
    (∑ l ∈ steps k, (2.78/levelWidth * turnRate^2 * energy v * stepBudget k l) *
      (‖v‖^2/d)) ≤ headFactor d * bracket d (axis k) * high v := by
  have he := compare_high hd v
  have hu := stepBudget_sum (head_first hd hi)
  have hv := high_nonneg hd v
  have hp := energy_nonneg v
  have hl : 0 < levelWidth := by norm_num [levelWidth]
  calc
    _ = (2.78/levelWidth * turnRate^2 / d) * (phaseDensity d * (‖v‖^2 * exp (-‖v‖^2/4))) *
        (∑ l ∈ steps k, stepBudget k l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by unfold energy; ring
    _ ≤ (2.78/levelWidth * turnRate^2 / d) * (4.005 * high v) *
        (0.09 * bracket d (axis k)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hu
        (Finset.sum_nonneg fun _ _ => stepBudget_nonneg _ _) (by positivity)
    _ = _ := by unfold headFactor; ring

theorem head_cost (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hi : head (some k)) :
    Expected (Frames.law d) (fun U => cost hd (Frames.domain U Ω) (some k))
      (headFactor d * bracket d (axis k) * upperLoss Ω + (1/10^24) * heatLoss Ω (1/4)) := by
  apply cost_bound hd hs hf
  intro v
  have h := Expected.sum (steps k) _ _ (fun l _ => step_average k l v)
  exact ((h.le (average_sum hd hi v)).add (large hd hi v)).mono fun U =>
    small_charge hd hi (Frames.dir v U)


end DiagonalPrice

end StrictPolya
end
end

/-! ## Summation of the two groups of current-axis coefficients -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

private theorem arithmetic_geometric {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hp' : p < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, (a+b*j) * p^j) ≤ a / (1-p) + b*p / (1-p)^2 := by
  have hs := ((hasSum_geometric_of_lt_one hp hp').mul_left a).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one (r := p)
      (by rwa [Real.norm_of_nonneg hp])).mul_left b)
  calc
    _ = ∑ j ∈ Finset.range n, (a * p^j + b * (j * p^j)) :=
      Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := (hs.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
      (hs.tsum_eq.trans (by ring))

theorem bracket_eq (d j : ℕ) :
    bracket d j = (direct d j + 2 * j * through d j * varying j / 0.8) * 0.8^j := by
  cases j with
  | zero => simp [bracket]
  | succ n =>
    rw [bracket,Nat.succ_sub_one,pow_succ]
    ring

theorem bracket_first (d : ℕ) {j : ℕ} (hj : j < 50) :
    bracket d j = (9.2+2.925*j)*0.8^j := by
  rw [bracket_eq]
  norm_num [direct,through,varying,groupWidth,shiftWidth,widthRatio,pairWindowLimit,pairMassLimit,hj]
  ring

theorem bracket_second (d : ℕ) (n : ℕ) (hn : 50+n < 1500) :
    bracket d (50+n) ≤
      ((1.6*0.8^50*433.2)+(1.6*0.8^50*8.4)*n)*(0.8/0.94)^n := by
  have hh : ¬(50+n < 50) := by omega
  have hu : widthRatio (shiftWidth d (50+n)) ≥ (0.94:ℝ)^n / 1.6 := by
    rw [widthRatio,shiftWidth,ite_eq_right hh,ite_eq_left hn,Nat.add_sub_cancel_left]
    have hm := le_max_left ((0.45:ℝ)*0.94^n) 0.00025
    refine le_trans ?_ (div_le_div_of_nonneg_right hm (by norm_num))
    norm_num; linarith
  have hq : 0 < (0.94:ℝ)^n / 1.6 := by positivity
  have h₁ : direct d (50+n) ≤ 13.2 / (0.94^n / 1.6) := by
    rw [direct,groupWidth,ite_eq_right hh,pairWindowLimit,
      ite_eq_right (by norm_num : ¬(0.45:ℝ) = 0.72)]
    exact div_le_div_of_nonneg_left (by norm_num) hq hu
  have h₂ : through d (50+n) ≤ 5.6 / (0.94^n / 1.6) := by
    rw [through,groupWidth,ite_eq_right hh,pairMassLimit,
      ite_eq_right (by norm_num : ¬(0.45:ℝ) = 0.72)]
    exact div_le_div_of_nonneg_left (by norm_num) hq hu
  rw [bracket_eq,varying,ite_eq_right hh]
  calc
    _ ≤ (13.2 / (0.94^n / 1.6) +
      2 * ((50+n:ℕ):ℝ) * (5.6 / (0.94^n / 1.6)) * 0.60 / 0.8) * 0.8^(50+n) := by gcongr
    _ = _ := by rw [pow_add,div_pow]; push_cast; ring

theorem bracket_sum (d : ℕ) : (∑ j ∈ Finset.range 1500, bracket d j) ≤ 104.6 := by
  have h₁ : (∑ j ∈ Finset.range 50, bracket d j) ≤ 104.5 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj =>
      bracket_first d (Finset.mem_range.mp hj))) ?_
    exact (arithmetic_geometric (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) _).trans (by norm_num)
  have h₂ : (∑ j ∈ Finset.range 1450, bracket d (50+j)) ≤ 0.1 := by
    refine le_trans (Finset.sum_le_sum fun j hj =>
      bracket_second d j (by have := Finset.mem_range.mp hj; omega)) ?_
    exact (arithmetic_geometric (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) _).trans (by norm_num)
  rw [show 1500 = 50+1450 by rfl,Finset.sum_range_add]
  linarith

theorem head_coefficient (hd : 100000000 ≤ d) :
    headFactor d * (2 * 104.6) ≤ 64000 / ((d:ℝ) * levelWidth) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [headFactor]
  have hl : 0 < levelWidth := by norm_num [levelWidth]
  field_simp
  nlinarith only [pow_le_pow_left₀ turnRate_pos.le turnRate_lt.le 2]


end DiagonalPrice

end StrictPolya
end
end

/-! ## Diagonal Bound -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

def front (i : Index (4*d)) (C : ℕ → ℝ) :=
  i.elim 0 (fun k => if k.val < 3000 then C (k.val / 2) else 0)

private theorem sum_twice (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (2*n), f (k/2)) = 2 * ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      ih,Finset.sum_range_succ,show (2*n+1)/2 = n by omega,show 2*n/2 = n by omega]
    ring

theorem front_sum (hd : 100000000 ≤ d) (C : ℕ → ℝ) :
    (∑ i : Index (4*d), front i C) = 2 * ∑ j ∈ Finset.range 1500, C j := by
  rw [Fintype.sum_option]
  change 0 + (∑ k : Fin (4*d), if k.val < 3000 then C (k.val/2) else 0) = _
  rw [zero_add,Fin.sum_univ_eq_sum_range (fun n => if n < 3000 then C (n/2) else 0),
    ← Finset.sum_filter,show (Finset.range (4*d)).filter (fun n => n < 3000) =
      Finset.range 3000 by ext n; simp only [Finset.mem_range,Finset.mem_filter]; omega]
  exact sum_twice C 1500

def allowance (Ω : Set (Ambient d)) (i : Index (4*d)) :=
  front i (fun j => headFactor d * bracket d j * upperLoss Ω +
    (1/10^24) * heatLoss Ω (1/4)) + (10^61 * outside i) * heatLoss Ω (1/4)

theorem cost_allowance (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i : Index (4*d)) :
    Expected (Frames.law d) (fun U => cost hd (Frames.domain U Ω) i) (allowance Ω i) := by
  by_cases hi : head i
  · cases i with
    | none => exact False.elim hi
    | some k =>
      have he := axes_per_list k (head_first hd hi)
      rw [allowance,front,Option.elim_some,ite_eq_left (show k.val < 3000 from hi),← he]
      exact (head_cost hd hs hf hi).le (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (by norm_num) (outside_pos hd _).le) (heatLoss_nonneg _ (by norm_num))))
  have h₀ (C : ℕ → ℝ) : front i C = 0 := by
    cases i with
    | none => rfl
    | some k => exact ite_eq_right hi
  rw [allowance,h₀,zero_add]
  exact nonhead_cost hd hs hf hi

theorem allowance_sum (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    (∑ i : Index (4*d), allowance Ω i) ≤
      64000/((d:ℝ)*levelWidth)*upperLoss Ω + 10^(-12:ℤ)*heatLoss Ω (1/4) := by
  have hA := upperLoss_nonneg hd hs hf
  have hB := heatLoss_nonneg Ω (by norm_num : (0:ℝ) ≤ 1/4)
  have h₁ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (bracket_sum d) (by norm_num : (0:ℝ)≤2)) (headFactor_nonneg d)).trans
      (head_coefficient hd)
  have h₂ : 2 * (1500 * (1 / 10^24)) + 10^61 * (∑ i : Index (4*d), outside i) ≤
      (10:ℝ)^(-12:ℤ) := by
    have ho := outside_sum hd
    norm_num at ho ⊢
    linarith only [ho]
  unfold allowance
  rw [Finset.sum_add_distrib,front_sum hd,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.sum_mul,← Finset.mul_sum]
  push_cast
  exact (le_of_eq (by ring)).trans (add_le_add
    (mul_le_mul_of_nonneg_right h₁ hA) (mul_le_mul_of_nonneg_right h₂ hB))

/-- The total diagonal price includes both orientations of each head axis and all late rows. -/
theorem bound (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Expected (Frames.law d) (fun U => ∑ i, cost hd (Frames.domain U Ω) i)
      (64000/((d:ℝ)*levelWidth)*upperLoss Ω + 10^(-12:ℤ)*heatLoss Ω (1/4)) :=
  (Expected.sum Finset.univ (fun i U => cost hd (Frames.domain U Ω) i)
    (allowance Ω) (fun i _ => cost_allowance hd hs hf i)).le (allowance_sum hd hs hf)


end DiagonalPrice

end StrictPolya
end
end
