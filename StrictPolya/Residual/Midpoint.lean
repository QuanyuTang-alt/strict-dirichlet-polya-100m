/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Residual.IndexEstimate
public import StrictPolya.Residual.PrefixCost
public import StrictPolya.Rows.ResidualCommon
public import StrictPolya.Rows.ResidualFilter
import Mathlib.Tactic

/-! # Bounding the assigned residual mass -/

/-! ## Angular estimates for a single long component -/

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


open AngularEstimate

def localBand (k : Key) := basic true k k

def singleBase (k : Key) :=
  (basic false k k).weighted
    (fun p => exceeds k 0.0165 p.2 * prefixCost k (k.val+14) p.2)
    (((exceeds_meas k _).comp measurable_snd).mul
      ((prefixCost_meas k _).comp measurable_snd))
    (fun _ => mul_nonneg (exceeds_nonneg _ _ _) (prefixCost_nonneg _ _ _))
    (fun _ _ _ h => mul_le_mul (exceeds_mono _ _ h) (prefixCost_mono _ _ h)
      (prefixCost_nonneg _ _ _) (exceeds_nonneg _ _ _))

def singleStep (k : Key) (m : ℕ) :=
  (basic false k m).weighted
    (fun p => exceeds k 0.0165 p.2 * addedCost k m p.2)
    (((exceeds_meas k _).comp measurable_snd).mul
      ((addedCost_meas k _).comp measurable_snd))
    (fun _ => mul_nonneg (exceeds_nonneg _ _ _) (addedCost_nonneg _ _ _))
    (fun _ _ _ h => mul_le_mul (exceeds_mono _ _ h) (addedCost_mono _ _ h)
      (addedCost_nonneg _ _ _) (exceeds_nonneg _ _ _))

def singleBand (k : Key) :=
  (singleBase k).add (AngularEstimate.sum (Finset.range (1500-(k.val+14)))
    fun a => singleStep k (k.val+14+a))

def outerPrice (x : ℝ) := 2*20000^2 + 8*turnRate^2*x^2

theorem outerPrice_nonneg (x : ℝ) : 0 ≤ outerPrice x := by unfold outerPrice; positivity

def outerBand (k : Key) :=
  (basic false k 0).weighted
    (fun p => exceeds k (2*shortRadius) p.2 * outerPrice p.1)
    (((exceeds_meas k _).comp measurable_snd).mul (by unfold outerPrice; fun_prop))
    (fun _ => mul_nonneg (exceeds_nonneg _ _ _) (outerPrice_nonneg _))
    (fun _ _ _ h => mul_le_mul_of_nonneg_right (exceeds_mono _ _ h) (outerPrice_nonneg _))

theorem base_ge {n : ℕ} {v ρ z : Coordinates} {k : Key} {m : ℕ}
    (h : necessary n k m v ρ z = 1) : ENNReal.ofReal (charge n k) ≤ scaleSum false k m v ρ z :=
  by simpa only [payout,Bool.false_eq_true,ite_false,mul_one] using scaleSum_ge false h

theorem singleBase_ge {n : ℕ} {v ρ z : Coordinates} {k : Key} (x : ℝ)
    (h : necessary n k k v ρ z = 1) (hk : 0.0165 ≤ |v k|) :
    ENNReal.ofReal (charge n k) * ENNReal.ofReal (prefixCost k (k.val+14) v) ≤
      (singleBase k).value (x,v) ρ z := by
  simp only [singleBase,weighted,basic,exceeds,ite_eq_left hk,one_mul]
  exact mul_le_mul_left (base_ge h) _

theorem singleStep_ge {n m : ℕ} {v ρ z : Coordinates} {k : Key} (x : ℝ)
    (h : necessary n k m v ρ z = 1) (hk : 0.0165 ≤ |v k|) :
    ENNReal.ofReal (charge n k) * ENNReal.ofReal (addedCost k m v) ≤
      (singleStep k m).value (x,v) ρ z := by
  simp only [singleStep,weighted,basic,exceeds,ite_eq_left hk,one_mul]
  exact mul_le_mul_left (base_ge h) _

theorem outerBand_ge {n : ℕ} {v ρ z : Coordinates} {k : Key} (x : ℝ)
    (h : necessary n k 0 v ρ z = 1) (hk : 2*shortRadius ≤ |v k|) :
    ENNReal.ofReal (charge n k) * ENNReal.ofReal (outerPrice x) ≤ (outerBand k).value (x,v) ρ z := by
  simp only [outerBand,weighted,basic,exceeds,ite_eq_left hk,one_mul]
  exact mul_le_mul_left (base_ge h) _


theorem singleBand_ge {n l : ℕ} {v ρ z : Coordinates} {k : Key} (x : ℝ)
    (h : ∀ m < l, necessary n k m v ρ z = 1) (hl : k.val < l) (hl' : l ≤ 1500)
    (hk : 0.0165 ≤ |v k|) :
    ENNReal.ofReal (charge n k) * ENNReal.ofReal (prefixCost k l v) ≤
      (singleBand k).value (x,v) ρ z := by
  let m := k.val+14
  have h₀ := singleBase_ge x (h k hl) hk
  have he : (singleBand k).value (x,v) ρ z = (singleBase k).value (x,v) ρ z +
      ∑ a ∈ Finset.range (1500-m), (singleStep k (m+a)).value (x,v) ρ z := rfl
  rw [he]
  by_cases hd : l ≤ m
  · exact (mul_le_mul_right (ENNReal.ofReal_le_ofReal (prefixCost_index k v hd)) _).trans
      (h₀.trans (le_add_right le_rfl))
  have ht := prefixCost_sum k m (l-m) v
  rw [Nat.add_sub_of_le (le_of_not_ge hd)] at ht
  rw [ht,ENNReal.ofReal_add (prefixCost_nonneg _ _ _)
    (Finset.sum_nonneg (fun _ _ => addedCost_nonneg _ _ _)),mul_add,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => addedCost_nonneg _ _ _),Finset.mul_sum]
  refine add_le_add h₀ ?_
  refine (Finset.sum_le_sum (g:=fun a => (singleStep k (m+a)).value (x,v) ρ z)
    (fun a ha => singleStep_ge x (h _ (by have := Finset.mem_range.mp ha; omega)) hk)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun _ _ _ => bot_le

end StrictPolya.Residual
end
end

/-! ## Angular estimates when two displaced components are large -/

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


open AngularEstimate

def pairPrefix (k i : Key) (m : ℕ) (v : Coordinates) :=
  coefficient m * (magnitude (remaining {k,i} m) v + 8*shortRadius^2)

theorem pairPrefix_nonneg (k i : Key) (m : ℕ) (v : Coordinates) :
    0 ≤ pairPrefix k i m v :=
  mul_nonneg (coefficient_nonneg _) (add_nonneg (magnitude_nonneg _ _) (by positivity))

theorem pairPrefix_meas (k i : Key) (m : ℕ) : Measurable (pairPrefix k i m) :=
  measurable_const.mul ((magnitude_meas (remaining {k,i} m)).add_const _)

theorem pairPrefix_mono (k i : Key) (m : ℕ) {v w : Coordinates}
    (h : ∀ j, |v j| ≤ |w j|) : pairPrefix k i m v ≤ pairPrefix k i m w :=
  mul_le_mul_of_nonneg_left (add_le_add_left (magnitude_mono _ h) _) (coefficient_nonneg _)

def doubleFlag (k i : Key) (v : Coordinates) :=
  exceeds k shortRadius v * exceeds i shortRadius v

theorem doubleFlag_nonneg (k i : Key) (v : Coordinates) :
    0 ≤ doubleFlag k i v := mul_nonneg (exceeds_nonneg _ _ _) (exceeds_nonneg _ _ _)

theorem doubleFlag_meas (k i : Key) : Measurable (doubleFlag k i) :=
  (exceeds_meas k shortRadius).mul (exceeds_meas i shortRadius)

theorem doubleFlag_mono (k i : Key) {v w : Coordinates} (h : ∀ j, |v j| ≤ |w j|) :
    doubleFlag k i v ≤ doubleFlag k i w :=
  mul_le_mul (exceeds_mono _ _ h) (exceeds_mono _ _ h)
    (exceeds_nonneg _ _ _) (exceeds_nonneg _ _ _)

def doubleBand (k i : Key) (m j : ℕ) :=
  (basic false k m).weighted
    (fun p => doubleFlag k i p.2 * pairPrefix k i j p.2)
    (((doubleFlag_meas k i).comp measurable_snd).mul
      ((pairPrefix_meas k i j).comp measurable_snd))
    (fun _ => mul_nonneg (doubleFlag_nonneg _ _ _) (pairPrefix_nonneg _ _ _ _))
    (fun _ _ _ h => mul_le_mul (doubleFlag_mono _ _ h) (pairPrefix_mono _ _ _ h)
      (pairPrefix_nonneg _ _ _ _) (doubleFlag_nonneg _ _ _))

theorem doubleBand_ge {n m : ℕ} {v ρ z : Coordinates} {k i : Key} (x : ℝ) (j : ℕ)
    (h : necessary n k m v ρ z = 1) (hk : shortRadius ≤ |v k|) (hi : shortRadius ≤ |v i|) :
    ENNReal.ofReal (charge n k) * ENNReal.ofReal (pairPrefix k i j v) ≤
      (doubleBand k i m j).value (x,v) ρ z := by
  simp only [doubleBand,weighted,basic,doubleFlag,exceeds,ite_eq_left hk,ite_eq_left hi,one_mul]
  exact mul_le_mul_left (base_ge h) _

def earlier (k : Key) := if k.val < 70 then remaining {k} 1500 else remaining {k} 70

def multiEarly (k : Key) := AngularEstimate.sum (earlier k) fun i => doubleBand k i 0 70

def multiLate (k : Key) := AngularEstimate.sum (remaining {k} 1500) fun i => doubleBand k i 70 1500

theorem mem_earlier {k i : Key} (hi : i ≠ k) (h : k.val < 70 ∨ i.val < 70) :
    i ∈ earlier k := by
  have hi' : i ∉ ({k} : Finset Key) := by simpa using hi
  unfold earlier remaining
  split
  · exact Finset.mem_sdiff.mpr ⟨mem_heads.mpr i.isLt,hi'⟩
  · exact Finset.mem_sdiff.mpr ⟨mem_heads.mpr (h.resolve_left ‹_›),hi'⟩

theorem earlier_ne {k i : Key} (hi : i ∈ earlier k) : i ≠ k := by
  unfold earlier at hi
  split at hi <;> exact remaining_ne hi

theorem late_ne {k i : Key} (hi : i ≠ k) : i ∈ remaining {k} 1500 := by
  unfold remaining
  exact Finset.mem_sdiff.mpr ⟨mem_heads.mpr i.isLt,by simpa using hi⟩

end StrictPolya.Residual
end
end

/-! ## The last prefix reached by a nonzero coefficient -/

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


variable {ξ η : Ambient d}

/-- Rank of an axis in the ordered head, with zero reserved for the central row. -/
def rowRank : Index (4*d) → ℕ
  | none => 0
  | some i => (axis i).val+1

def lastRank (p : Pair d) := max (rowRank p.1) (rowRank p.2)

def supported (hd : 100000000 ≤ d) (ξ η : Ambient d) :=
  Finset.univ.filter (fun p : Pair d => residualCoefficient hd p.1 p.2 ξ η ≠ 0)

@[simp] theorem mem_supported {p : Pair d} :
    p ∈ supported hd ξ η ↔ residualCoefficient hd p.1 p.2 ξ η ≠ 0 := by simp [supported]

theorem supported_mass (hd : 100000000 ≤ d) (ξ η : Ambient d) :
    residualMass hd ξ η (supported hd ξ η) = residualMass hd ξ η Finset.univ := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  have he : residualCoefficient hd p.1 p.2 ξ η = 0 := by_contra fun hn => hp (mem_supported.mpr hn)
  rw [he];norm_num

theorem rank_prefix {i : Index (4*d)} {m : ℕ} (h : rowRank i ≤ m) : Prefix m i := by
  cases i
  · exact trivial
  · exact fun _ => h

theorem rank_bound {p : Pair d} (h : p ∈ supported hd ξ η) : lastRank p ≤ 1500 := by
  obtain ⟨hi,hl,_⟩ := residual_nonzero (mem_supported.mp h)
  obtain ⟨i,l⟩ := p
  cases i with
  | none => exact hi.2.elim
  | some i =>
    cases l with
    | none => exact hl.2.elim
    | some l => exact max_le (head_axis hd hi.2) (head_axis hd hl.2)

theorem rank_early {p : Pair d} (h : p ∈ supported hd ξ η) :
    ∃ j : Key, j.val < lastRank p ∧ shortRadius < |coordinates hd (ξ-η) j| := by
  obtain ⟨i,l⟩ := p
  have hc := mem_supported.mp h
  obtain ⟨hi,hl,hne⟩ := residual_nonzero hc
  cases i with
  | none => exact hi.2.elim
  | some i =>
    cases l with
    | none => exact hl.2.elim
    | some l =>
      rcases lt_or_gt_of_ne (show i ≠ l from fun he => hne (congrArg some he)) with hil|hil
      · obtain ⟨j,hj,hj'⟩ := residual_prefix_nonzero hc hil
        have hj'' := Nat.lt_of_le_of_lt hj (head_axis hd hl.2)
        exact ⟨⟨j.val,hj''⟩,Nat.lt_of_le_of_lt hj (lt_of_lt_of_le (Nat.lt_succ_self _)
          (le_max_right _ _)),hj'⟩
      have hc' : residualCoefficient hd (some l) (some i) η ξ ≠ 0 := by
        rw [residualCoefficient_swap];exact hc
      obtain ⟨j,hj,hj'⟩ := residual_prefix_nonzero hc' hil
      have hj'' := Nat.lt_of_le_of_lt hj (head_axis hd hi.2)
      rw [abs_sub_comm] at hj'
      exact ⟨⟨j.val,hj''⟩,Nat.lt_of_le_of_lt hj (lt_of_lt_of_le (Nat.lt_succ_self _)
        (le_max_left _ _)),hj'⟩

theorem rank_misses {p : Pair d} (h : p ∈ supported hd ξ η)
    (hv : ∀ j : Fin d, j.val < 1500 → |ξ j-η j| < 2*shortRadius)
    {m : ℕ} (hm : m < lastRank p) :
    ∀ j ∈ heads m, missMid j ((ξ (key hd j)+η (key hd j))/2) := by
  intro j hj
  have hj' := mem_heads.mp hj
  have hc := mem_supported.mp h
  rcases lt_max_iff.mp hm with hi|hi
  · cases he : p.1 with
    | none => rw [he,rowRank] at hi;omega
    | some i =>
      rw [he,rowRank] at hi
      rw [he] at hc
      exact residual_miss_left hc hv (key hd j) (show j.val < (axis i).val by omega)
  · cases he : p.2 with
    | none => rw [he,rowRank] at hi;omega
    | some l =>
      rw [he,rowRank] at hi
      rw [he] at hc
      exact residual_miss hc hv (key hd j) (show j.val < (axis l).val by omega)

end StrictPolya.Residual
end
end

/-! ## A common angular estimate through every feasible prefix -/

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


variable {ξ η : Ambient d}

theorem coordinate_squares (hd : 100000000 ≤ d) (ξ η : Ambient d)
    (m : ℕ) (hm : m ≤ 1500) :
    magnitude (heads m) (coordinates hd (ξ-η)) =
      ∑ j : Fin d with j.val < m, (ξ j - η j)^2 := by
  unfold magnitude
  apply Finset.sum_bij (fun i _ => key hd i)
  · exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_heads.mp hi⟩
  · exact fun i _ j _ he => key_injective hd he
  · intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.val,h.trans_le hm⟩,mem_heads.mpr h,rfl⟩
  · intro i _
    rfl

structure Reached (hd : 100000000 ≤ d) (ξ η : Ambient d) (l : ℕ) : Prop where
  bound : l ≤ 1500
  early : ∃ i : Key, i.val < l ∧ shortRadius < |coordinates hd (ξ-η) i|
  misses : ∀ m < l, ∀ j ∈ heads m, missMid j ((ξ (key hd j)+η (key hd j))/2)
  cost : ∀ m, l ≤ m → m ≤ 1500 → residualMass hd ξ η Finset.univ ≤
    coefficient m * magnitude (heads m) (coordinates hd (ξ-η))

theorem exists_reached (hd : 100000000 ≤ d) (ξ η : Ambient d)
    (hv : ∀ j : Fin d, j.val < 1500 → |ξ j-η j| < 2*shortRadius)
    (hn : residualMass hd ξ η Finset.univ ≠ 0) :
    ∃ l, Reached hd ξ η l := by
  have hs : (supported hd ξ η).Nonempty := by
    apply Finset.nonempty_of_ne_empty
    intro he
    rw [← supported_mass,he] at hn
    exact hn (Finset.sum_empty)
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image (supported hd ξ η) lastRank hs
  refine ⟨lastRank p,rank_bound hp,rank_early hp,fun _ hm => rank_misses hp hv hm,?_⟩
  intro m hm hm'
  rw [← supported_mass,coordinate_squares _ _ _ _ hm']
  have h (q) (hq : q ∈ supported hd ξ η) : Prefix m q.1 ∧ Prefix m q.2 :=
    let ht := max_le_iff.mp ((hmax q hq).trans hm)
    ⟨rank_prefix ht.1,rank_prefix ht.2⟩
  exact (residual_common hd ξ η m hm' hv _ h).trans
    (mul_le_mul_of_nonneg_right (coefficient_bound _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

variable {l : ℕ} {k i : Key}

theorem Reached.single (h : Reached hd ξ η l)
    (hv : ∀ j, |coordinates hd (ξ-η) j| < 2*shortRadius) (k : Key) :
    residualMass hd ξ η Finset.univ ≤ prefixCost k l (coordinates hd (ξ-η)) := by
  refine (h.cost l le_rfl h.bound).trans
    (mul_le_mul_of_nonneg_left ?_ (coefficient_nonneg _))
  have ht := magnitude_separated {k} l hv
  rwa [Finset.card_singleton,Nat.cast_one,one_mul] at ht

theorem Reached.pair (h : Reached hd ξ η l)
    (hv : ∀ j, |coordinates hd (ξ-η) j| < 2*shortRadius) (hne : i ≠ k)
    {m : ℕ} (hl : l ≤ m) (hm : m ≤ 1500) :
    residualMass hd ξ η Finset.univ ≤ pairPrefix k i m (coordinates hd (ξ-η)) := by
  refine (h.cost m hl hm).trans (mul_le_mul_of_nonneg_left ?_ (coefficient_nonneg _))
  have ht := magnitude_separated {k,i} m hv
  rwa [Finset.card_pair hne.symm,Nat.cast_ofNat,show 2*(4*shortRadius^2) = 8*shortRadius^2
    by ring] at ht

end StrictPolya.Residual
end
end

/-! ## Near and far contributions of a unique long component -/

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

open AngularEstimate
variable {ξ η : Ambient d} {I : Board} {ω : Sample d} {l : ℕ}


def angularPoint (hd : 100000000 ≤ d) (v : Ambient d) : AngularPoint := (‖v‖,coordinates hd v)

def midCoords (hd : 100000000 ≤ d) (ξ η : Ambient d) (ω : Sample d) :=
  coordinates hd (midShift ξ η (realized hd ω).ρ)

def expense (E : AngularEstimate) (hd : 100000000 ≤ d) (ξ η : Ambient d) (ω : Sample d) :=
  E.value (angularPoint hd (ξ-η)) (offsets hd ω) (midCoords hd ξ η ω)

def liability (hd : 100000000 ≤ d) (ξ η : Ambient d) (n : ℕ) (k : Key) :=
  ENNReal.ofReal (charge n k) * ENNReal.ofReal (residualMass hd ξ η Finset.univ)

theorem midCoords_sub (hd : 100000000 ≤ d) (ξ η : Ambient d) (ω : Sample d) (k : Key) :
    midCoords hd ξ η ω k - offsets hd ω k = (ξ (key hd k)+η (key hd k))/2 := by
  simp only [midCoords,coordinates,midShift,offsets,PiLp.add_apply,PiLp.smul_apply,
    smul_eq_mul,add_sub_cancel_right,one_div,inv_mul_eq_div]

theorem necessary_zero (h : I.award hd n ω ξ η) :
    necessary n I.1 0 (coordinates hd (ξ-η)) (offsets hd ω) (midCoords hd ξ η ω) = 1 :=
  necessary_one h fun j hj => False.elim (Nat.not_lt_zero j.val (mem_heads.mp hj))

theorem Reached.necessary_of_lt (h : Reached hd ξ η l) (hI : I.award hd n ω ξ η)
    (m : ℕ) (hm : m < l) :
    necessary n I.1 m (coordinates hd (ξ-η)) (offsets hd ω) (midCoords hd ξ η ω) = 1 :=
  necessary_one hI (h.misses m hm)

theorem outer_expense (h : I.award hd n ω ξ η)
    (hk : 2*shortRadius ≤ |coordinates hd (ξ-η) I.1|) :
    liability hd ξ η n I.1 ≤ expense (outerBand I.1) hd ξ η ω := by
  refine le_trans ?_ (outerBand_ge ‖ξ-η‖ (necessary_zero h) hk)
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (residual_outer hd ξ η _)) _

theorem local_expense (h : I.award hd n ω ξ η) (hr : Reached hd ξ η l)
    (hl : I.1.val < l) (hk : |coordinates hd (ξ-η) I.1| ≤ 0.0165)
    (hu : ∀ j, j ≠ I.1 → |coordinates hd (ξ-η) j| ≤ shortRadius) :
    liability hd ξ η n I.1 ≤ expense (localBand I.1) hd ξ η ω := by
  have hu' (j : Fin d) (hj : j.val < 1500) (hj' : j ≠ key hd I.1) :
      |ξ j-η j| ≤ shortRadius := hu ⟨j.val,hj⟩ fun he => hj' (congrArg (key hd) he)
  refine le_trans ?_ (scaleSum_ge true (hr.necessary_of_lt h I.1 hl))
  simp only [payout,ite_true,localTest,angularPoint,ite_eq_left hk,midCoords_sub]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (residual_filter hd ξ η (key hd I.1) I.1.isLt hk hu' _)) _

theorem unique_expense (h : I.award hd n ω ξ η) (hr : Reached hd ξ η l)
    (hv : ∀ j, |coordinates hd (ξ-η) j| < 2*shortRadius)
    (hu : ∀ j, j ≠ I.1 → |coordinates hd (ξ-η) j| ≤ shortRadius) :
    liability hd ξ η n I.1 ≤ expense ((localBand I.1).add (singleBand I.1)) hd ξ η ω := by
  obtain ⟨j,hj,hj'⟩ := hr.early
  have he : j = I.1 := by_contra fun hn => hj'.not_ge (hu j hn)
  subst j
  change _ ≤ expense (localBand I.1) hd ξ η ω + expense (singleBand I.1) hd ξ η ω
  rcases le_total |coordinates hd (ξ-η) I.1| 0.0165 with hk|hk
  · exact le_add_right (local_expense h hr hj hk hu)
  refine le_add_left (le_trans ?_ (singleBand_ge ‖ξ-η‖ (hr.necessary_of_lt h) hj hr.bound hk))
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hr.single hv I.1)) _

end StrictPolya.Residual
end
end

/-! ## An unconditional midpoint majorant for the assigned residual mass -/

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

open AngularEstimate
variable {ξ η : Ambient d} {I : Board} {ω : Sample d} {l : ℕ}


theorem multiple_expense (h : I.award hd n ω ξ η) (hr : Reached hd ξ η l)
    (hv : ∀ j, |coordinates hd (ξ-η) j| < 2*shortRadius)
    (hu : ∃ j, j ≠ I.1 ∧ shortRadius < |coordinates hd (ξ-η) j|) :
    liability hd ξ η n I.1 ≤ expense ((multiEarly I.1).add (multiLate I.1)) hd ξ η ω := by
  have hk : shortRadius ≤ |coordinates hd (ξ-η) I.1| := h.1.1.1.le
  change _ ≤ expense (multiEarly I.1) hd ξ η ω + expense (multiLate I.1) hd ξ η ω
  rcases le_or_gt l 70 with hl|hl
  · have hi : ∃ i ∈ earlier I.1, shortRadius ≤ |coordinates hd (ξ-η) i| := by
      obtain ⟨i,hi,hi'⟩ := hu
      by_cases h' : I.1.val < 70
      · exact ⟨i,mem_earlier hi (.inl h'),hi'.le⟩
      obtain ⟨j,hj,hj'⟩ := hr.early
      have hl' := hj.trans_le hl
      exact ⟨j,mem_earlier (fun he => h' (he ▸ hl')) (.inr hl'),hj'.le⟩
    obtain ⟨i,hi,ht⟩ := hi
    refine le_add_right ?_
    refine le_trans ?_ (value_le_sum hi (fun i => doubleBand I.1 i 0 70) _ _ _)
    refine le_trans ?_ (doubleBand_ge ‖ξ-η‖ 70 (necessary_zero h) hk ht)
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (hr.pair hv (earlier_ne hi) hl (by decide))) _
  · obtain ⟨i,hi,hi'⟩ := hu
    refine le_add_left ?_
    refine le_trans ?_ (value_le_sum (late_ne hi) (fun i => doubleBand I.1 i 70 1500) _ _ _)
    refine le_trans ?_ (doubleBand_ge ‖ξ-η‖ 1500 (hr.necessary_of_lt h _ hl) hk hi'.le)
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hr.pair hv hi hr.bound le_rfl)) _

def angularEstimate (k : Key) :=
  (((localBand k).add (singleBand k)).add ((multiEarly k).add (multiLate k))).add
    (outerBand k)

def totalEstimate := AngularEstimate.sum Finset.univ angularEstimate

theorem liability_le_angular (h : I.award hd n ω ξ η) :
    liability hd ξ η n I.1 ≤ expense (angularEstimate I.1) hd ξ η ω := by
  by_cases hn : residualMass hd ξ η Finset.univ = 0
  · rw [liability,hn,ENNReal.ofReal_zero,mul_zero]
    exact bot_le
  let k := I.1
  change _ ≤ (expense ((localBand k).add (singleBand k)) hd ξ η ω +
    expense ((multiEarly k).add (multiLate k)) hd ξ η ω) + expense (outerBand k) hd ξ η ω
  rcases lt_or_ge |coordinates hd (ξ-η) I.1| (2*shortRadius) with hk|hk
  · have hv (j : Key) : |coordinates hd (ξ-η) j| < 2*shortRadius := (h.1.1.2 j).trans_lt hk
    obtain ⟨l,hl⟩ := exists_reached hd ξ η (fun j hj => hv ⟨j.val,hj⟩) hn
    refine le_add_right ?_
    by_cases hu : ∀ j, j ≠ I.1 → |coordinates hd (ξ-η) j| ≤ shortRadius
    · exact le_add_right (unique_expense h hl hv hu)
    · push Not at hu
      exact le_add_left (multiple_expense h hl hv hu)
  · exact le_add_left (outer_expense h hk)

theorem liability_le_total (hd : 100000000 ≤ d) (ω : Sample d) (ξ η : Ambient d) :
    multiplier hd ω (ξ,η) * ENNReal.ofReal (residualMass hd ξ η Finset.univ) ≤
      expense totalEstimate hd ξ η ω := by
  by_cases h : ∃ n I, Board.award I hd n ω ξ η
  · obtain ⟨n,I,h⟩ := h
    rw [multiplier_eq (p:=(ξ,η)) h]
    exact (liability_le_angular h).trans
      (value_le_sum (Finset.mem_univ I.1) angularEstimate _ _ _)
  have he : multiplier hd ω (ξ,η) = 0 := tsum_eq_zero_iff.mpr fun n => tsum_eq_zero_iff.mpr
    fun I => ite_eq_right (fun ht => h ⟨n,I,ht⟩)
  rw [he,zero_mul]
  exact bot_le

end StrictPolya.Residual
end
end
