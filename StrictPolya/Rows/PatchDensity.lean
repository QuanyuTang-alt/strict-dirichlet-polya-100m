/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.CrossingBound
public import StrictPolya.Rows.GatePairs
public import StrictPolya.Rows.StripCost
import Mathlib.Tactic

/-! # Transition rectangles and their angular factors -/

/-! ## Separated estimates on each angular rectangle -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}

def patch (j : Fin (4*d)) (e : ℝ) (z : Zone) (K : Ambient d → Ambient d → ℝ)
    (ξ η : Ambient d) : ℝ := if z.Hit (offset j e ξ) (offset j e η) then K ξ η else 0

def PatchCost (hd : 100000000 ≤ d) (hj : head (some j)) (hi : head (some i))
    (hl : head (some l)) (e : ℝ) (z : Zone) (K : Ambient d → Ambient d → ℝ) (c : ℝ) :=
  LocalPair hd hi hl (Finset.Iic (ownIndex hd hj)) (patch j e z K) c

theorem Separated.patch (j : Fin (4*d)) (e : ℝ) (z : Zone)
    (h : Separated (fun x y => (F x y : ℂ)) p q) :
    Separated (fun ξ η => (patch j e z (fun ξ η => F (offset j e ξ) (offset j e η)) ξ η : ℂ))
      (stripTest j e z.left p) (stripTest j e z.right q) := by
  have hm := (offset_continuous j e).measurable
  refine ((h.comp hm hm).restrict (z.left_measurable.preimage hm)
    (z.right_measurable.preimage hm)).congr ?_
  intro ξ η
  simp only [Rows.patch,Zone.Hit,mem_preimage]
  split <;> simp

theorem TensorPair.patch (h : RectCost S T F c)
    (hp : StripCost hd hj hi e z.left S m)
    (hq : StripCost hd hj hl e z.right T n)
    (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hc : 0 < c) (hle : m*n ≤ r^2) :
    TensorPair hd hi hl {ownIndex hd hj}
      (Rows.patch j e z (fun ξ η => F (offset j e ξ) (offset j e η))) (r*c) := by
  obtain ⟨p,q,h,hp',hq'⟩ := h
  refine of (h.patch j e z) (hp hp') (hq hq') (mul_pos hm hc) (mul_pos hn hc) (mul_pos hr hc) ?_
  rw [mul_mul_mul_comm m c n c,←sq c,mul_pow]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

namespace PatchCost

theorem of_tensor (h : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) K x)
    (g : TensorPair hd hi hl {ownIndex hd hj} (patch j e z L) y) :
    PatchCost hd hj hi hl e z (fun ξ η => K ξ η * L ξ η) (x*y) := by
  have hh := h.mul g (by simp)
  rw [Finset.union_singleton,Finset.insert_Iio] at hh
  exact hh.congr (fun ξ η => by unfold patch; split <;> simp)

theorem of_rect (h : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) K x)
    (g : RectCost S T F c) (hp : StripCost hd hj hi e z.left S m)
    (hq : StripCost hd hj hl e z.right T n)
    (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hc : 0 < c) (hle : m*n ≤ r^2) :
    PatchCost hd hj hi hl e z (fun ξ η => K ξ η * F (offset j e ξ) (offset j e η)) (x*(r*c)) :=
  of_tensor h (TensorPair.patch g hp hq hm hn hr hc hle)

theorem mono (h : PatchCost hd hj hi hl e z K x) (hle : x ≤ y) :
    PatchCost hd hj hi hl e z K y := LocalPair.mono h hle

theorem congr (h : PatchCost hd hj hi hl e z K x)
    (he : ∀ ξ η, z.Hit (offset j e ξ) (offset j e η) → K ξ η = L ξ η) :
    PatchCost hd hj hi hl e z L x := by
  refine LocalPair.congr h ?_
  intro ξ η
  unfold patch
  split
  next h' => exact he _ _ h'
  · rfl

theorem add (h : PatchCost hd hj hi hl e z K x) (g : PatchCost hd hj hi hl e z L y) :
    PatchCost hd hj hi hl e z (fun ξ η => K ξ η + L ξ η) (x+y) :=
  (LocalPair.add h g).congr (fun ξ η => by unfold patch; split <;> simp)

theorem sub (h : PatchCost hd hj hi hl e z K x) (g : PatchCost hd hj hi hl e z L y) :
    PatchCost hd hj hi hl e z (fun ξ η => K ξ η - L ξ η) (x+y) :=
  (LocalPair.sub h g).congr (fun ξ η => by unfold patch; split <;> simp)

theorem times (h : PatchCost hd hj hi hl e z K x)
    (g : Separated (fun ξ η => (L ξ η : ℂ)) (fun _ => y) (fun _ => y)) (hy : 0 ≤ y) :
    PatchCost hd hj hi hl e z (fun ξ η => K ξ η * L ξ η) (y*x) :=
  (LocalPair.times h g hy).congr (fun ξ η => by unfold patch; split <;> simp)

theorem times_unit (h : PatchCost hd hj hi hl e z K x)
    (g : Separated (fun ξ η => (L ξ η : ℂ)) (fun _ => 1) (fun _ => 1)) :
    PatchCost hd hj hi hl e z (fun ξ η => K ξ η * L ξ η) x :=
  (h.times g zero_le_one).mono (one_mul _).le

end PatchCost

end StrictPolya.Rows
end
end

/-! ## One-sided multipliers on the angular rectangles -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}
variable {P Q : Ambient d → ℝ}

theorem Separated.bounded_scalar {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hm : 0 < m) (hn : 0 < n) (hp : ∀ x, |f x| ≤ m) (hq : ∀ y, |g y| ≤ n) :
    Separated (fun x y => ((f x * g y : ℝ) : ℂ)) (fun _ => m*n) (fun _ => m*n) := by
  refine (Separated.scalar hf hg).const_bound (a:=m^2) (b:=n^2)
    (fun x => ?_) (fun y => ?_) (by positivity) (by positivity) (mul_pow _ _ _).ge
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp x) 2
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hq y) 2

namespace PatchCost

theorem weights (h : PatchCost hd hj hi hl e z K c) (hp : Measurable P) (hq : Measurable Q)
    (hm : 0 < m) (hn : 0 < n)
    (hx : ∀ ξ, offset j e ξ ∈ z.left → |P ξ| ≤ m)
    (hy : ∀ η, offset j e η ∈ z.right → |Q η| ≤ n) :
    PatchCost hd hj hi hl e z (fun ξ η => K ξ η * (P ξ * Q η)) (m*n*c) := by
  let A := offset j e ⁻¹' z.left
  let B := offset j e ⁻¹' z.right
  have h₁ (ξ : Ambient d) : |A.indicator P ξ| ≤ m := by
    by_cases hξ : ξ ∈ A
    · rw [indicator_of_mem hξ]; exact hx ξ hξ
    · rw [indicator_of_notMem hξ,abs_zero]; exact hm.le
  have h₂ (η : Ambient d) : |B.indicator Q η| ≤ n := by
    by_cases hη : η ∈ B
    · rw [indicator_of_mem hη]; exact hy η hη
    · rw [indicator_of_notMem hη,abs_zero]; exact hn.le
  have ht := (offset_continuous j e).measurable
  have hs := Separated.bounded_scalar (hp.indicator (z.left_measurable.preimage ht))
    (hq.indicator (z.right_measurable.preimage ht)) hm hn h₁ h₂
  refine (h.times hs (mul_pos hm hn).le).congr ?_
  intro ξ η hz
  rw [indicator_of_mem (show ξ ∈ A from hz.1),indicator_of_mem (show η ∈ B from hz.2)]

theorem weight_left (h : PatchCost hd hj hi hl e z K c) (hp : Measurable P)
    (hm : 0 < m) (hx : ∀ ξ, offset j e ξ ∈ z.left → |P ξ| ≤ m) :
    PatchCost hd hj hi hl e z (fun ξ η => K ξ η * P ξ) (m*c) := by
  simpa only [mul_one] using h.weights hp (measurable_const (a:=(1:ℝ))) hm zero_lt_one hx
    (fun _ _ => abs_one.le)

theorem weight_right (h : PatchCost hd hj hi hl e z K c) (hq : Measurable Q)
    (hn : 0 < n) (hy : ∀ η, offset j e η ∈ z.right → |Q η| ≤ n) :
    PatchCost hd hj hi hl e z (fun ξ η => K ξ η * Q η) (n*c) := by
  simpa only [one_mul] using h.weights (measurable_const (a:=(1:ℝ))) hq zero_lt_one hn
    (fun _ _ => abs_one.le) hy

theorem neg (h : PatchCost hd hj hi hl e z K c) :
    PatchCost hd hj hi hl e z (fun ξ η => -K ξ η) c :=
  (LocalPair.neg h).congr (fun ξ η => by unfold patch; split <;> simp)

theorem zero : PatchCost hd hj hi hl e z (fun _ _ => 0) 0 :=
  LocalPair.zero.congr (fun ξ η => by unfold patch; split <;> rfl)

end PatchCost

end StrictPolya.Rows
end
end

/-! ## Narrowing only the exterior side of a crossing -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set
namespace Zone

def exterior (thin : Bool) : ℝ := if thin then 0.000001 else 0.01475

theorem exterior_pos (thin : Bool) : 0 < exterior thin := by cases thin <;> norm_num [exterior]

def xRange (thin : Bool) : Zone → ℝ × ℝ
  | square => (0,0.09)
  | lowLong => (0,0.01475)
  | highLong => (0.09,0.09+exterior thin)
  | lowShort => (-exterior thin,0)
  | highShort => (0.07525,0.09)
  | flatLow => (-0.000001,0)
  | flatHigh => (0.09,0.104751)

def yRange (thin : Bool) : Zone → ℝ × ℝ
  | square => (0,0.09)
  | lowLong => (-exterior thin,0)
  | highLong => (0.07525,0.09)
  | lowShort => (0,0.01475)
  | highShort => (0.09,0.09+exterior thin)
  | flatLow => (-0.014751,0)
  | flatHigh => (0.09,0.090001)

def xBox (z : Zone) (thin : Bool) := Icc (z.xRange thin).1 (z.xRange thin).2
def yBox (z : Zone) (thin : Bool) := Icc (z.yRange thin).1 (z.yRange thin).2

theorem xRange_bounds (z : Zone) (thin : Bool) :
    -0.014751 ≤ (z.xRange thin).1 ∧ (z.xRange thin).1 < (z.xRange thin).2 ∧
      (z.xRange thin).2 ≤ 0.104751 := by
  cases z <;> cases thin <;> norm_num [xRange,exterior]

theorem yRange_bounds (z : Zone) (thin : Bool) :
    -0.014751 ≤ (z.yRange thin).1 ∧ (z.yRange thin).1 < (z.yRange thin).2 ∧
      (z.yRange thin).2 ≤ 0.104751 := by
  cases z <;> cases thin <;> norm_num [yRange,exterior]

variable {z : Zone} {x : ℝ} {thin : Bool}

theorem xBox_of_mem (hx : x ∈ z.left)
    (hl : z = lowShort → thin = true → -0.000001 ≤ x)
    (hh : z = highLong → thin = true → x ≤ 0.090001) :
    x ∈ z.xBox thin := by
  cases z <;> cases thin <;>
    simp only [left,xBox,xRange,exterior,mem_Icc,mem_Ico,mem_Ioc,ite_true,ite_false,
      Bool.false_eq_true,forall_const,reduceCtorEq] at hx hl hh ⊢ <;> constructor <;> linarith only [hx,hl,hh]

theorem yBox_of_mem (hx : x ∈ z.right)
    (hl : z = lowLong → thin = true → -0.000001 ≤ x)
    (hh : z = highShort → thin = true → x ≤ 0.090001) :
    x ∈ z.yBox thin := by
  cases z <;> cases thin <;>
    simp only [right,yBox,yRange,exterior,mem_Icc,mem_Ico,mem_Ioc,ite_true,ite_false,
      Bool.false_eq_true,forall_const,reduceCtorEq] at hx hl hh ⊢ <;> constructor <;> linarith only [hx,hl,hh]

def lowerSineThin : Zone → Bool
  | lowShort | highShort => true
  | _ => false

def upperSineThin : Zone → Bool
  | lowLong | highLong => true
  | _ => false

def lowerCosineThin : Zone → Bool
  | highLong | highShort => true
  | _ => false

def upperCosineThin : Zone → Bool
  | lowLong | lowShort => true
  | _ => false

end Zone

end StrictPolya.Rows
end
end

/-! ## Using endpoint support to shorten the exterior collars -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}
variable {thin : Bool} {ξ : Ambient d}

theorem Zone.left_range (hx : x ∈ z.left) : x ∈ Icc (-0.014751:ℝ) 0.104751 := by
  have hb := z.xRange_bounds false
  have h := Zone.xBox_of_mem (thin:=false) hx (by simp) (by simp)
  exact ⟨hb.1.trans h.1,h.2.trans hb.2.2⟩

theorem Zone.right_range (hx : x ∈ z.right) : x ∈ Icc (-0.014751:ℝ) 0.104751 := by
  have hb := z.yRange_bounds false
  have h := Zone.yBox_of_mem (thin:=false) hx (by simp) (by simp)
  exact ⟨hb.1.trans h.1,h.2.trans hb.2.2⟩

theorem prior_collar_low (hd : 100000000 ≤ d) (hi : head (some i))
    (hji : axis j < axis i) (hξ : ξ ∈ support (some i))
    (hx : offset j (lowStart j) ξ ≤ 0.104751) : offset j (lowStart j) ξ ≤ 0.090001 := by
  have hm := firstList_miss hξ (head_first hd hi) _ hji
  unfold axisMiss at hm
  rw [← abs_signedCoord j ξ] at hm
  unfold offset lowStart at hx ⊢
  by_contra! h
  apply hm
  rw [abs_of_pos (show 0 < signedCoord j ξ by linarith only [h,(lowerEdge_bounds (axis j)).1])]
  unfold missEdge
  exact ⟨by linarith only [h],by linarith only [hx,(lowerEdge_bounds (axis j)).2]⟩

theorem prior_collar_high (hd : 100000000 ≤ d) (hi : head (some i))
    (hji : axis j < axis i) (hξ : ξ ∈ support (some i))
    (hx : -0.014751 ≤ offset j 2.309999 ξ) : -0.000001 ≤ offset j 2.309999 ξ := by
  have hm := firstList_miss hξ (head_first hd hi) _ hji
  unfold axisMiss at hm
  rw [← abs_signedCoord j ξ] at hm
  unfold offset at hx ⊢
  by_contra! h
  apply hm
  rw [abs_of_pos (show 0 < signedCoord j ξ by linarith only [hx])]
  unfold missEdge
  exact ⟨by linarith only [hx,(lowerEdge_bounds (axis j)).2],by linarith only [h]⟩

theorem StripCost.own_low (hd : 100000000 ≤ d) (hj : head (some j)) (z : Zone) :
    StripCost hd hj hj (lowStart j) z.left (z.xBox z.lowerSineThin)
      (weightedLow d (axis j)) := by
  refine own hd hj z.left_measurable (z.xRange_bounds _).2.1.le
    (weightedLow_pos _ _).le ?_ (fun _ _ => weightedLow_bound d (head_axis hd hj) _)
  intro ξ hξ hx
  refine Zone.xBox_of_mem hx ?_ (by rintro rfl; simp [Zone.lowerSineThin])
  intro _ _
  unfold offset lowStart
  linarith only [(support_signedCoord j ξ hξ).1]

theorem StripCost.own_high (hd : 100000000 ≤ d) (hj : head (some j)) (z : Zone) :
    StripCost hd hj hj 2.309999 z.left (z.xBox z.upperSineThin)
      (weightedHigh d (axis j)) := by
  refine own hd hj z.left_measurable (z.xRange_bounds _).2.1.le
    (weightedHigh_pos _ _).le ?_ ?_
  · intro ξ hξ hx
    refine Zone.xBox_of_mem hx (by rintro rfl; simp [Zone.upperSineThin]) ?_
    intro _ _
    unfold offset
    linarith only [(support_signedCoord j ξ hξ).2 (head_first hd hj)]
  · intro x hx
    exact weightedHigh_bound d (head_axis hd hj) (by
      linarith only [hx.1,(z.xRange_bounds z.upperSineThin).1])

theorem StripCost.left_low (hj : head (some j)) (hji : axis j < axis i) (z : Zone) :
    StripCost hd hj hi (lowStart j) z.left (z.xBox z.lowerCosineThin)
      (ordinaryLow (axis j)) := by
  refine ordinary hj hji.ne z.left_measurable (z.xRange_bounds _).2.1.le
    (ordinaryLow_pos _).le ?_ ?_
  · intro ξ hξ hx
    exact Zone.xBox_of_mem hx (by rintro rfl; simp [Zone.lowerCosineThin])
      (fun _ _ => prior_collar_low hd hi hji hξ (Zone.left_range hx).2)
  · intro b hb x hx
    apply ordinaryLow_bound d _ hb
    unfold lowStart at hx
    linarith only [hx.1,(z.xRange_bounds z.lowerCosineThin).1]

theorem StripCost.left_high (hj : head (some j)) (hji : axis j < axis i) (z : Zone) :
    StripCost hd hj hi 2.309999 z.left (z.xBox z.upperCosineThin)
      (ordinaryHigh (axis j)) := by
  refine ordinary hj hji.ne z.left_measurable (z.xRange_bounds _).2.1.le
    (ordinaryHigh_pos _).le ?_ ?_
  · intro ξ hξ hx
    exact Zone.xBox_of_mem hx
      (fun _ _ => prior_collar_high hd hi hji hξ (Zone.left_range hx).1)
      (by rintro rfl; simp [Zone.upperCosineThin])
  · intro b hb x hx
    exact ordinaryHigh_bound hd _ hb (by
      linarith only [hx.1,(z.xRange_bounds z.upperCosineThin).1])

theorem StripCost.right_low (hj : head (some j)) (hjl : axis j < axis l)
    (h : z = Zone.lowLong → thin = false) :
    StripCost hd hj hl (lowStart j) z.right (z.yBox thin) (ordinaryLow (axis j)) := by
  refine ordinary hj hjl.ne z.right_measurable (z.yRange_bounds _).2.1.le
    (ordinaryLow_pos _).le ?_ ?_
  · intro ξ hξ hx
    exact Zone.yBox_of_mem hx (fun he ht => by simp [h he] at ht)
      (fun _ _ => prior_collar_low hd hl hjl hξ (Zone.right_range hx).2)
  · intro b hb x hx
    apply ordinaryLow_bound d _ hb
    unfold lowStart at hx
    linarith only [hx.1,(z.yRange_bounds thin).1]

theorem StripCost.right_high (hj : head (some j)) (hjl : axis j < axis l)
    (h : z = Zone.highShort → thin = false) :
    StripCost hd hj hl 2.309999 z.right (z.yBox thin) (ordinaryHigh (axis j)) := by
  refine ordinary hj hjl.ne z.right_measurable (z.yRange_bounds _).2.1.le
    (ordinaryHigh_pos _).le ?_ ?_
  · intro ξ hξ hx
    exact Zone.yBox_of_mem hx
      (fun _ _ => prior_collar_high hd hl hjl hξ (Zone.right_range hx).1)
      (fun he ht => by simp [h he] at ht)
  · intro b hb x hx
    exact ordinaryHigh_bound hd _ hb (by linarith only [hx.1,(z.yRange_bounds thin).1])

end StrictPolya.Rows
end
end

/-! ## Geometric mean density factors on transition patches -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}
variable {thin : Bool}

def sineLowDensity (d j : ℕ) := √(weightedLow d j * ordinaryLow j)
def sineHighDensity (d j : ℕ) := √(weightedHigh d j * ordinaryHigh j)

theorem sineLowDensity_pos (d j : ℕ) : 0 < sineLowDensity d j :=
  sqrt_pos.mpr (mul_pos (weightedLow_pos _ _) (ordinaryLow_pos _))

theorem sineHighDensity_pos (d j : ℕ) : 0 < sineHighDensity d j :=
  sqrt_pos.mpr (mul_pos (weightedHigh_pos _ _) (ordinaryHigh_pos _))

theorem sineLowDensity_first (d : ℕ) {k : ℕ} (hk : k < 50) : sineLowDensity d k ≤ 1.085 := by
  rw [sineLowDensity,sqrt_le_iff]
  norm_num [weightedLow,ordinaryLow,hk]

theorem sineHighDensity_first (d : ℕ) {k : ℕ} (hk : k < 50) : sineHighDensity d k ≤ 0.0106 := by
  rw [sineHighDensity,sqrt_le_iff]
  norm_num [weightedHigh,ordinaryHigh,hk]

def PatchDensity (hd : 100000000 ≤ d) (hj : head (some j)) (hi : head (some i))
    (hl : head (some l)) (e : ℝ) (z : Zone) (thin : Bool) (r : ℝ) : Prop :=
  ∃ m n, StripCost hd hj hi e z.left (z.xBox thin) m ∧
    StripCost hd hj hl e z.right (z.yBox thin) n ∧ 0 < m ∧ 0 < n ∧ 0 < r ∧ m*n ≤ r^2

namespace PatchDensity

theorem pos (h : PatchDensity hd hj hi hl e z thin r) : 0 < r := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := h
  exact h

theorem mono (h : PatchDensity hd hj hi hl e z thin r) (hy : r ≤ y) :
    PatchDensity hd hj hi hl e z thin y := by
  obtain ⟨_,_,hp,hq,hm,hn,hr,hle⟩ := h
  exact ⟨_,_,hp,hq,hm,hn,hr.trans_le hy,hle.trans (pow_le_pow_left₀ hr.le hy 2)⟩

theorem rect (h : PatchDensity hd hj hi hl e z thin r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) K x)
    (p : RectCost (z.xBox thin) (z.yBox thin) F c) (hc : 0 < c) :
    PatchCost hd hj hi hl e z (fun ξ η => K ξ η * F (offset j e ξ) (offset j e η)) (x*(r*c)) := by
  obtain ⟨_,_,hp,hq,hm,hn,hr,hle⟩ := h
  exact PatchCost.of_rect g p hp hq hm hn hr hc hle

theorem sine_low (hd : 100000000 ≤ d) (hi : head (some i)) (hl : head (some l))
    (hil : axis i < axis l) (z : Zone) :
    PatchDensity hd hi hi hl (lowStart i) z z.lowerSineThin (sineLowDensity d (axis i)) :=
  ⟨_,_,StripCost.own_low hd hi z,StripCost.right_low hi hil (by rintro rfl; rfl),
    weightedLow_pos _ _,ordinaryLow_pos _,sineLowDensity_pos _ _,
    (sq_sqrt (mul_pos (weightedLow_pos _ _) (ordinaryLow_pos _)).le).ge⟩

theorem sine_high (hd : 100000000 ≤ d) (hi : head (some i)) (hl : head (some l))
    (hil : axis i < axis l) (z : Zone) :
    PatchDensity hd hi hi hl 2.309999 z z.upperSineThin (sineHighDensity d (axis i)) :=
  ⟨_,_,StripCost.own_high hd hi z,StripCost.right_high hi hil (by rintro rfl; rfl),
    weightedHigh_pos _ _,ordinaryHigh_pos _,sineHighDensity_pos _ _,
    (sq_sqrt (mul_pos (weightedHigh_pos _ _) (ordinaryHigh_pos _)).le).ge⟩

theorem cosine_low (hd : 100000000 ≤ d) (hj : head (some j)) (hi : head (some i))
    (hl : head (some l)) (hji : axis j < axis i) (hjl : axis j < axis l) (z : Zone) :
    PatchDensity hd hj hi hl (lowStart j) z z.lowerCosineThin (ordinaryLow (axis j)) :=
  ⟨_,_,StripCost.left_low hj hji z,StripCost.right_low hj hjl (by rintro rfl; rfl),
    ordinaryLow_pos _,ordinaryLow_pos _,ordinaryLow_pos _,(sq _).ge⟩

theorem cosine_high (hd : 100000000 ≤ d) (hj : head (some j)) (hi : head (some i))
    (hl : head (some l)) (hji : axis j < axis i) (hjl : axis j < axis l) (z : Zone) :
    PatchDensity hd hj hi hl 2.309999 z z.upperCosineThin (ordinaryHigh (axis j)) :=
  ⟨_,_,StripCost.left_high hj hji z,StripCost.right_high hj hjl (by rintro rfl; rfl),
    ordinaryHigh_pos _,ordinaryHigh_pos _,ordinaryHigh_pos _,(sq _).ge⟩

theorem sine_peak (hd : 100000000 ≤ d) (hi : head (some i)) (hl : head (some l))
    (hil : axis i < axis l) (hi' : (axis i).val < 50) :
    PatchDensity hd hi hi hl (lowStart i) Zone.highLong false 0.895 := by
  have hlow : lowStart i = 0.830001 := by norm_num [lowStart,lowerEdge,hi']
  refine ⟨3.14,0.2546,?_,?_,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · change StripCost hd hi hi _ _ (Icc 0.09 (0.09+0.01475)) _
    refine StripCost.own hd hi Zone.highLong.left_measurable (by norm_num)
      (by norm_num) ?_ ?_
    · intro ξ _ hx
      exact Zone.xBox_of_mem (thin:=false) hx (by simp) (by simp)
    · intro x hx
      rw [shiftWidth,ite_eq_left hi',lowerEdge,ite_eq_left hi']
      rw [hlow] at hx
      exact ownWeight_upper_cross (by linarith only [hx.1])
  · change StripCost hd hi hl _ _ (Icc 0.07525 0.09) _
    refine StripCost.ordinary hi hil.ne Zone.highLong.right_measurable (by norm_num)
      (by norm_num) (fun _ _ hx => hx) ?_
    intro b hb x hx
    rw [shiftWidth,ite_eq_left hi']
    rw [hlow] at hx
    exact shiftedGauss_upper_cross hb (by linarith only [hx.1])

end PatchDensity

end StrictPolya.Rows
end
end

/-! ## The divided angular increment on squares and crossings -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set Real Laplace

namespace Zone

def ratio : Zone → ℝ → ℝ → ℝ
  | square, _, _ => 1
  | lowLong, x, y => crossing 0 x (-y)
  | highLong, x, y => crossing 0 (0.09-y) (x-0.09)
  | lowShort, x, y => crossing 0 y (-x)
  | highShort, x, y => crossing 0 (0.09-x) (y-0.09)
  | flatLow, _, _ => 0
  | flatHigh, _, _ => 0

def complement : Zone → ℝ → ℝ → ℝ
  | lowLong, x, y => reverseRatio x (-y)
  | highLong, x, y => reverseRatio (0.09-y) (x-0.09)
  | _, _, _ => 0

variable {z : Zone} {x y : ℝ}

theorem crossing_eq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    crossing 0 s t = s/(s+t) := by
  rcases hs.eq_or_lt with h|h
  · subst s; simp [crossing]
  · rw [crossing,ite_eq_left ⟨h,ht⟩,pow_one]

theorem crossing_mul {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    (s+t) * crossing 0 s t = s := by
  rw [crossing_eq hs ht,mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos hs ht).ne']

theorem reverse_mul {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    (s+t) * reverseRatio s t = t := by
  rw [reverse_eq hs ht,mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos hs ht).ne']

theorem low_inside (hx : x ∈ Icc (0:ℝ) 0.01475) :
    ramp x = turnRate*x := ramp_middle ⟨hx.1,hx.2.trans (by norm_num)⟩

theorem high_inside (hx : x ∈ Icc (0.07525:ℝ) 0.09) :
    ramp x = π/2-turnRate*(0.09-x) := by
  have he : 0.09-x ∈ Icc (0:ℝ) 0.01475 :=
    ⟨sub_nonneg.mpr hx.2,by linarith only [hx.1]⟩
  rw [← low_inside he,ramp_flip,sub_sub_cancel]

theorem phase (h : z.Hit x y) :
    ramp x-ramp y = turnRate*(x-y)*z.ratio x y := by
  cases z with
  | square => rw [ratio,mul_one]; exact phase_eq x y h.1 h.2
  | lowLong =>
    rw [ratio,low_inside h.1,ramp_zero h.2.2.le,sub_zero,sub_eq_add_neg,mul_assoc,
      crossing_mul h.1.1 (neg_pos.mpr h.2.2)]
  | highLong =>
    rw [ratio,ramp_full h.1.1.le,high_inside h.2,sub_sub_cancel,
      show x-y = (0.09-y)+(x-0.09) by ring,mul_assoc,
      crossing_mul (sub_nonneg.mpr h.2.2) (sub_pos.mpr h.1.1)]
  | lowShort =>
    rw [ratio,ramp_zero h.1.2.le,low_inside h.2,zero_sub,
      show x-y = -(y + -x) by ring,mul_neg,neg_mul,mul_assoc,
      crossing_mul h.2.1 (neg_pos.mpr h.1.2)]
  | highShort =>
    rw [ratio,high_inside h.1,ramp_full h.2.1.le,sub_right_comm,sub_self,zero_sub,
      show x-y = -((0.09-x)+(y-0.09)) by ring,mul_neg,neg_mul,mul_assoc,
      crossing_mul (sub_nonneg.mpr h.1.2) (sub_pos.mpr h.2.1)]
  | flatLow => rw [ratio,ramp_zero h.1.2.le,ramp_zero h.2.2.le,sub_self,mul_zero]
  | flatHigh => rw [ratio,ramp_full h.1.1.le,ramp_full h.2.1.le,sub_self,mul_zero]

theorem ratio_sq (x y : ℝ) : (crossing 0 x y)^2 = crossing 1 x y := by
  unfold crossing
  split <;> norm_num

end Zone

end StrictPolya.Rows
end
end

/-! ## Flat costs of the angular ratios in each orientation -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set Real Laplace

namespace Zone

def lineCost (thin : Bool) : ℝ :=
  if thin then 1.58*√(0.01475*0.000001) else 0.64*0.01475

def squareCost (thin : Bool) : ℝ :=
  if thin then 1.96*√(0.01475*0.000001) else 0.50*0.01475

def linearCharge (thin : Bool) : Zone → ℝ
  | square => 0.09
  | flatLow | flatHigh => 0
  | _ => lineCost thin

def quadraticCharge (thin : Bool) : Zone → ℝ
  | square => 0.09
  | flatLow | flatHigh => 0
  | _ => squareCost thin

def flat : Zone → Prop
  | flatLow | flatHigh => True
  | _ => False

instance (z : Zone) : Decidable z.flat := Classical.propDecidable _

theorem lineCost_pos (thin : Bool) : 0 < lineCost thin := by
  cases thin <;> unfold lineCost <;> simp only [ite_true, Bool.false_eq_true,ite_false] <;> positivity

theorem squareCost_pos (thin : Bool) : 0 < squareCost thin := by
  cases thin <;> unfold squareCost <;> simp only [ite_true, Bool.false_eq_true,ite_false] <;> positivity

theorem linearCharge_pos {z : Zone} (h : ¬ z.flat) (thin : Bool) :
    0 < z.linearCharge thin := by
  cases z <;> first | exact lineCost_pos _ | exact False.elim (h trivial) | norm_num [linearCharge]

theorem quadraticCharge_pos {z : Zone} (h : ¬ z.flat) (thin : Bool) :
    0 < z.quadraticCharge thin := by
  cases z <;> first | exact squareCost_pos _ | exact False.elim (h trivial) | norm_num [quadraticCharge]

theorem lower_box {F : ℝ → ℝ → ℝ} {thin : Bool} {b : ℝ}
    (h : RectCost (Icc 0 0.01475) (Icc 0 (exterior thin)) F b) :
    RectCost (lowLong.xBox thin) (lowLong.yBox thin) (fun x y => F x (-y)) b := by
  have h' := (h.flip.reflect (exterior_pos _).le 0).flip
  simpa only [xBox,yBox,xRange,yRange,zero_sub] using h'

theorem upper_box {F : ℝ → ℝ → ℝ} {thin : Bool} {b : ℝ}
    (h : RectCost (Icc 0 0.01475) (Icc 0 (exterior thin)) F b) :
    RectCost (highLong.xBox thin) (highLong.yBox thin) (fun x y => F (0.09-y) (x-0.09)) b := by
  have h' := (h.reflect (by norm_num) 0.09).flip.shift (exterior_pos _).le 0.09
  rw [show (0.09:ℝ)-0.01475 = 0.07525 by norm_num,add_comm (exterior thin)] at h'
  exact h'

theorem full_square :
    RectCost (Icc 0 0.09) (Icc 0 0.09) (fun _ _ => 1) 0.09 := by
  have h := RectCost.one (by norm_num : (0:ℝ) < 0.09) (by norm_num : (0:ℝ) < 0.09)
  rw [sub_zero,←sq,sqrt_sq (by norm_num)] at h
  exact h

theorem ratio_flat (thin : Bool) {z : Zone} (hz : ¬ z.flat) :
    RectCost (z.xBox thin) (z.yBox thin) z.ratio (z.linearCharge thin) := by
  have h : RectCost (Icc 0 0.01475) (Icc 0 (exterior thin)) (crossing 0) (lineCost thin) := by
    cases thin
    · exact crossing_linear (by norm_num)
    · exact crossing_thin_linear (by norm_num) (exterior_pos _)
  cases z with
  | square => exact full_square
  | lowLong => exact lower_box h
  | highLong => exact upper_box h
  | lowShort => exact (lower_box h).flip
  | highShort => exact (upper_box h).flip
  | flatLow | flatHigh => exact False.elim (hz trivial)

theorem ratio_square_flat (thin : Bool) {z : Zone} (hz : ¬ z.flat) :
    RectCost (z.xBox thin) (z.yBox thin) (fun x y => z.ratio x y ^ 2)
      (z.quadraticCharge thin) := by
  have h : RectCost (Icc 0 0.01475) (Icc 0 (exterior thin)) (crossing 1) (squareCost thin) := by
    cases thin
    · exact crossing_quadratic (by norm_num)
    · exact crossing_thin_quadratic (by norm_num) (exterior_pos _)
  cases z with
  | square => exact full_square.congr (fun _ _ => (one_pow _).symm)
  | lowLong => exact (lower_box h).congr (fun _ _ => (ratio_sq _ _).symm)
  | highLong => exact (upper_box h).congr (fun _ _ => (ratio_sq _ _).symm)
  | lowShort => exact (lower_box h).flip.congr (fun _ _ => (ratio_sq _ _).symm)
  | highShort => exact (upper_box h).flip.congr (fun _ _ => (ratio_sq _ _).symm)
  | flatLow | flatHigh => exact False.elim (hz trivial)

theorem complement_low :
    RectCost (lowLong.xBox false) (lowLong.yBox false) lowLong.complement (0.64*0.01475) :=
  lower_box (thin:=false) (F:=reverseRatio) (reverse_cost (by norm_num : (0:ℝ) < 0.01475))

theorem complement_high :
    RectCost (highLong.xBox false) (highLong.yBox false) highLong.complement (0.64*0.01475) :=
  upper_box (thin:=false) (F:=reverseRatio) (reverse_cost (by norm_num : (0:ℝ) < 0.01475))

end Zone

end StrictPolya.Rows
end
end

/-! ## Numerical sums of the seven angular rectangle costs -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real
namespace Zone

theorem sum_all (f : Zone → ℝ) :
    ∑ z, f z = f square + (f lowLong + (f highLong + (f lowShort +
        (f highShort + (f flatLow + f flatHigh))))) := by
  have hu : Finset.univ = ({square,lowLong,highLong,lowShort,highShort,
      flatLow,flatHigh} : Finset Zone) := by decide
  rw [hu]
  simp

theorem short_root : √(0.01475*0.000001) ≤ 0.00012146 := by
  rw [sqrt_le_iff]
  norm_num

theorem collar_root : √(0.014751*0.000001) ≤ 0.00012146 := by
  rw [sqrt_le_iff]
  norm_num

theorem collar_sum :
    5.16*√(0.01475*0.000001) + 2*√(0.014751*0.000001) ≤ 0.000870 := by
  linarith only [short_root,collar_root]

theorem line_sum :
    2*lineCost true + 2*lineCost false ≤ 0.01937 := by
  unfold lineCost
  simp only [ite_true,Bool.false_eq_true,ite_false]
  linarith only [short_root]

theorem square_sum :
    2*squareCost true + 2*squareCost false ≤ 0.01937 := by
  unfold squareCost
  simp only [ite_true,Bool.false_eq_true,ite_false]
  linarith only [short_root]

theorem combined_sum :
    2*lineCost true + 2*lineCost false +
      (2*squareCost true + 2*squareCost false)/2 ≤ 1.40*0.01937 := by
  unfold lineCost squareCost
  simp only [ite_true,Bool.false_eq_true,ite_false]
  linarith only [short_root]

def Balanced (p : Zone → Bool) : Prop :=
  ∀ f : Bool → ℝ, f (p lowLong) + f (p highLong) +
    f (p lowShort) + f (p highShort) = 2*f true + 2*f false

theorem lowerSine_balanced : Balanced lowerSineThin := by
  intro f
  simp only [lowerSineThin]
  ring

theorem upperSine_balanced : Balanced upperSineThin := by
  intro f
  simp only [upperSineThin]
  ring

theorem lowerCosine_balanced : Balanced lowerCosineThin := by
  intro f
  simp only [lowerCosineThin]
  ring

theorem upperCosine_balanced : Balanced upperCosineThin := by
  intro f
  simp only [upperCosineThin]
  ring

variable {p : Zone → Bool}

theorem Balanced.linear (hp : Balanced p) :
    ∑ z : Zone, z.linearCharge (p z) ≤ 0.09+0.01937 := by
  rw [sum_all]
  simp only [linearCharge]
  linarith only [hp lineCost,line_sum]

theorem Balanced.quadratic (hp : Balanced p) :
    ∑ z : Zone, z.quadraticCharge (p z) ≤ 0.09+0.01937 := by
  rw [sum_all]
  simp only [quadraticCharge]
  linarith only [hp squareCost,square_sum]

end Zone

end StrictPolya.Rows
end
end
