/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import StrictPolya.Rows.FieldBand
public import StrictPolya.Rows.GatePairs
public import StrictPolya.Rows.LayerPrices
public import StrictPolya.Rows.MismatchCost
public import StrictPolya.Rows.SampleLaw
public import StrictPolya.Rows.StripCost
public import StrictPolya.Rows.TailMarginals
public import StrictPolya.Rows.TrigCost
public import StrictPolya.Rows.Unitary
import Mathlib.Tactic

/-! # Outgoing factors for sine and cosine entries -/

/-! ## The two signed mask rows attached to a head coordinate -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set
variable {d : ℕ} {j i : Fin (4*d)}

def headRow (hd : 100000000 ≤ d) (z : HeadIndex × Fin 2) : Fin (4*d) :=
  ⟨2*z.1.val + z.2.val, by
    have h₁ : z.1.val < 1500 := z.1.isLt
    have h₂ := z.2.isLt
    omega⟩

theorem headRow_injective (hd : 100000000 ≤ d) : Function.Injective (headRow hd) := by
  intro x y h
  have he : 2*x.1.val+x.2.val = 2*y.1.val+y.2.val := Fin.ext_iff.mp h
  have hx := x.2.isLt
  have hy := y.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem headRow_head (hd : 100000000 ≤ d) (z : HeadIndex × Fin 2) :
    head (some (headRow hd z)) := by
  change 2*z.1.val+z.2.val < 3000
  have h₁ : z.1.val < 1500 := z.1.isLt
  have h₂ := z.2.isLt
  omega

theorem headRow_axis (hd : 100000000 ≤ d) (z : HeadIndex × Fin 2) :
    axis (headRow hd z) = headEmbed hd z.1 := by
  apply Fin.ext
  rw [axes_per_list _ (head_first hd (headRow_head hd z))]
  change (2*z.1.val+z.2.val)/2 = z.1.val
  have h₂ := z.2.isLt
  omega

theorem headRow_plus (hd : 100000000 ≤ d) (a : HeadIndex) :
    Rows.sign (headRow hd (a,0)) = 1 := by
  apply ite_eq_left
  change (2*a.val+0)%2 = 0
  omega

theorem headRow_minus (hd : 100000000 ≤ d) (a : HeadIndex) :
    Rows.sign (headRow hd (a,1)) = -1 := by
  apply ite_eq_right
  change (2*a.val+1)%2 ≠ 0
  omega

theorem head_Iio {l : Fin (4*d)} (hl : head (some l)) (hjl : j < l) :
    head (some j) := show j.val < 3000 from lt_trans hjl hl

theorem ownIndex_lt_iff (hd : 100000000 ≤ d) (hj : head (some j)) (hi : head (some i)) :
    ownIndex hd hj < ownIndex hd hi ↔ axis j < axis i := Iff.rfl

theorem lt_of_axis_lt (hd : 100000000 ≤ d) (hi : head (some i)) (hj : head (some j))
    (h : axis j < axis i) : j < i := by
  rw [Fin.lt_def,axes_per_list j (head_first hd hj),axes_per_list i (head_first hd hi)] at h
  exact Fin.lt_def.mpr (by omega)

theorem headRow_between (hd : 100000000 ≤ d) (hj : head (some j)) (hi : head (some i)) :
    ((Finset.Ioo (ownIndex hd hj) (ownIndex hd hi) ×ˢ Finset.univ).image (headRow hd)) ⊆
      Finset.Ioo j i := by
  intro k hk
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ioo.mp (Finset.mem_product.mp hz).1
  exact Finset.mem_Ioo.mpr
    ⟨lt_of_axis_lt hd (headRow_head _ _) hj (by rw [headRow_axis]; exact h₁),
      lt_of_axis_lt hd hi (headRow_head _ _) (by rw [headRow_axis]; exact h₂)⟩

end StrictPolya.Rows
end
end

/-! ## A separated kernel for the minimum of two nonnegative functions -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

def layerVector {X : Type} (p : X → ℝ) (x : X) := (Ioc 0 (p x)).indicator (fun _ => (1:ℝ))

variable {X Y : Type} {p : X → ℝ} {q : Y → ℝ}

theorem layerVector_measurable [MeasurableSpace X] (hp : Measurable p) :
    Measurable (Function.uncurry (layerVector p)) :=
  Measurable.ite ((measurableSet_lt (measurable_const (a:=(0:ℝ))) measurable_snd).inter
    (measurableSet_le measurable_snd (hp.comp measurable_fst))) measurable_const measurable_const

theorem layerVector_mul (x : X) (y : Y) (u : ℝ) :
    layerVector p x u * layerVector q y u =
      (Ioc 0 (min (p x) (q y))).indicator (fun _ => (1:ℝ)) u := by
  simp only [layerVector,indicator,mem_Ioc,le_min_iff]
  split_ifs <;> simp_all only [mul_one,mul_zero,zero_ne_one,one_ne_zero] <;> tauto

theorem layerVector_sq (p : X → ℝ) (x : X) (u : ℝ) :
    layerVector p x u ^ 2 = layerVector p x u := by
  rw [sq,layerVector_mul,min_self]
  rfl

theorem layerVector_int (p : X → ℝ) (x : X) :
    Integrable (fun u => layerVector p x u ^ 2) := by
  simp_rw [layerVector_sq]
  exact (integrable_indicator_iff measurableSet_Ioc).mpr continuous_const.integrableOn_Ioc

theorem layerVector_integral (hp : ∀ x, 0 ≤ p x) (x : X) :
    (∫ u, layerVector p x u ^ 2) = p x := by
  simp_rw [layerVector_sq]
  rw [layerVector,integral_indicator_const 1 measurableSet_Ioc,Real.volume_real_Ioc,sub_zero,
    max_eq_left (hp x),smul_eq_mul,mul_one]

theorem Separated.layer [MeasurableSpace X] [MeasurableSpace Y] (hm : Measurable p) (hn : Measurable q) (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ y, 0 ≤ q y) :
    Separated (fun x y => ((min (p x) (q y) : ℝ) : ℂ)) p q := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have h := Separated.real_integral (a:=layerVector p) (b:=layerVector q)
    (layerVector_int _) (layerVector_int _) (layerVector_measurable hm) (layerVector_measurable hn)
  simp_rw [layerVector_integral hp,layerVector_integral hq] at h
  apply h.congr
  intro x y
  simp_rw [layerVector_mul]
  rw [integral_indicator_const 1 measurableSet_Ioc,Real.volume_real_Ioc,sub_zero,
    max_eq_left (le_min (hp x) (hq y)),smul_eq_mul,mul_one]

end StrictPolya.Rows
end
end

/-! ## Dropping the endpoint signs and pairing the intervening cosines -/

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

def rowCos (h : ℝ) (k : Fin (4*d)) (ξ : Ambient d) :=
  outCos (lowerEdge (axis k)) h (signedCoord k ξ)

def layerMiddle (h : ℝ) (j l : Fin (4*d)) (ξ : Ambient d) :=
  ∏ k ∈ Finset.Ioo j l, rowCos h k ξ

theorem rowCos_continuous (h : ℝ) (k : Fin (4*d)) : Continuous (rowCos h k) :=
  (outCos_continuous _ _).comp (signedCoord_continuous _)

theorem layerMiddle_continuous (h : ℝ) (j l : Fin (4*d)) : Continuous (layerMiddle h j l) :=
  continuous_finsetProd _ (fun k _ => rowCos_continuous h k)

theorem layerMiddle_nonneg (h : ℝ) (j l : Fin (4*d)) (ξ : Ambient d) :
    0 ≤ layerMiddle h j l ξ :=
  Finset.prod_nonneg fun _ _ => ramp_cos_nonneg _

theorem layerMiddle_zero (hl : firstList l = true) (j : Fin (4*d)) (ξ : Ambient d) :
    layerMiddle 0 j l ξ = middle j l ξ := by
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [angle_bump (firstList_mono hl (Finset.mem_Ioo.mp hk).2.le),rowCos,outCos,sub_zero]
  rfl

theorem rowCos_pair (hd : 100000000 ≤ d) (hh : 0 ≤ h) (a : HeadIndex) (ξ : Ambient d) :
    (∏ z : Fin 2, rowCos h (headRow hd (a,z)) ξ) =
      outBoth (lowerEdge a) h (headCoords hd ξ a) := by
  rw [Fin.prod_univ_two]
  unfold rowCos signedCoord
  rw [headRow_axis,headRow_axis,headRow_plus,headRow_minus,one_mul,neg_one_mul]
  exact outCos_product hh ((by norm_num : (0:ℝ) ≤ 0.58).trans (lowerEdge_bounds a).1) _

theorem layerMiddle_le (hd : 100000000 ≤ d) (hj : head (some j)) (hl : head (some l))
    (hh : 0 ≤ h) (ξ : Ambient d) :
    layerMiddle h j l ξ ≤ slots (Finset.Ioo (ownIndex hd hj) (ownIndex hd hl))
      (fun k => outBoth (lowerEdge k) h) (headCoords hd ξ) := by
  refine (Finset.prod_le_prod_of_subset_of_le_one₀ (f:=fun k => rowCos h k ξ)
    (headRow_between hd hj hl) (fun _ _ => ramp_cos_nonneg _) (fun _ _ _ => cos_le_one _)).trans_eq ?_
  rw [Finset.prod_image (headRow_injective hd).injOn,Finset.prod_product]
  exact Finset.prod_congr rfl (fun k _ => rowCos_pair hd hh k ξ)

theorem layerMiddle_sq_le (hd : 100000000 ≤ d) (hj : head (some j)) (hl : head (some l))
    (ξ : Ambient d) :
    middle j l ξ ^ 2 ≤ slots (Finset.Ioo (ownIndex hd hj) (ownIndex hd hl))
      (fun k x => outBoth (lowerEdge k) 0 x ^ 2) (headCoords hd ξ) := by
  rw [← layerMiddle_zero (head_first hd hl)]
  refine (pow_le_pow_left₀ (layerMiddle_nonneg _ _ _ _)
    (layerMiddle_le hd hj hl le_rfl ξ) 2).trans_eq ?_
  exact (Finset.prod_pow _ _ _).symm

end StrictPolya.Rows
end
end

/-! ## Separated kernels of the outgoing channel factors -/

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

def endLayer (l : Fin (4*d)) (ξ η : Ambient d) :=
  min (liftedSin l ξ) (sin (angle l η))

def innerLayer (j l : Fin (4*d)) (ξ η : Ambient d) :=
  ∏ k ∈ Finset.Ioo j l, min (liftedCos k ξ) (cos (angle k η))

theorem endLayer_separated (l : Fin (4*d)) :
    Separated (fun ξ η => (endLayer l ξ η : ℂ)) (liftedSin l)
      (fun η => sin (angle l η)) :=
  Separated.layer (liftedSin_continuous _).measurable
    (continuous_sin.comp (angle_continuous _)).measurable
    (fun _ => ramp_sin_nonneg _) (angle_sin_nonneg _)

theorem innerLayer_separated (j l : Fin (4*d)) :
    Separated (fun ξ η => (innerLayer j l ξ η : ℂ)) (layerMiddle 0.0165 j l)
      (middle j l) := by
  have hs (k : Fin (4*d)) : Separated
      (fun ξ η => ((min (liftedCos k ξ) (cos (angle k η)) : ℝ) : ℂ))
      (liftedCos k) (fun η => cos (angle k η)) :=
    Separated.layer (liftedCos_continuous _).measurable
      (continuous_cos.comp (angle_continuous _)).measurable
      (fun _ => ramp_cos_nonneg _) (angle_cos_nonneg _)
  refine (Separated.prod (F:=fun k ξ η =>
    ((min (liftedCos k ξ) (cos (angle k η)) : ℝ) : ℂ)) (P:=liftedCos)
    (Q:=fun k η => cos (angle k η)) (Finset.Ioo j l) (fun k _ => hs k)).congr ?_
  intro ξ η
  rw [innerLayer,Complex.ofReal_prod]

theorem sin_last_eq (hl : firstList l = true) (ξ : Ambient d) :
    sin (angle l ξ) = outSin (lowerEdge (axis l)) 0 (signedCoord l ξ) := by
  rw [angle_bump hl,outSin,add_zero]
  rfl

theorem cutSin_eq (hi : firstList i = true) (ξ : Ambient d) :
    cutSin i ξ = midSin (lowerEdge (axis i)) (signedCoord i ξ) := by
  rw [cutSin,sin_last_eq hi]
  rfl

theorem cutCos_eq (hi : firstList i = true) (ξ : Ambient d) :
    cutCos i ξ = midCos (lowerEdge (axis i)) (signedCoord i ξ) := by
  unfold cutCos midCos outCos
  rw [angle_bump hi,sub_zero]
  rfl

end StrictPolya.Rows
end
end

/-! ## The last and intermediate signed outputs -/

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

theorem TensorCost.last_left (hl : head (some l)) (hil : axis i < axis l) :
    TensorCost hd hi {ownIndex hd hl} (liftedSin l) (endLeft (axis l)) :=
  other_signed hl hil.ne' (liftedSin_continuous _).measurable (fun _ => ramp_sin_nonneg _)
    (outSin_continuous _ _).measurable (outSin_nonneg _ _) (fun _ _ => le_rfl)
    (fun _ he => end_left_cost _ _ he)

theorem TensorCost.last_right (hd : 100000000 ≤ d) (hl : head (some l)) :
    TensorCost hd hl {ownIndex hd hl} (fun η => sin (angle l η)) (endRight d (axis l)) :=
  own_signed hd hl (continuous_sin.comp (angle_continuous l)).measurable (angle_sin_nonneg _)
    (outSin_continuous _ _).measurable (outSin_nonneg _ _)
    (fun η _ => (sin_last_eq (head_first hd hl) η).le) (end_right_cost d (ownIndex hd hl))

theorem TensorPair.last (hi : head (some i)) (hl : head (some l)) (hil : axis i < axis l) :
    TensorPair hd hi hl {ownIndex hd hl} (endLayer l) (endRate (axis l)) :=
  of (endLayer_separated l) (TensorCost.last_left hl hil) (TensorCost.last_right hd hl)
    (endLeft_pos _) (endRight_pos _ _) (endRate_pos _) (endRate_sq d (ownIndex hd hl))

theorem TensorCost.mid_left (hd : 100000000 ≤ d) (hi : head (some i)) :
    TensorCost hd hi {ownIndex hd hi} (fun ξ => cutSin i ξ ^ 2) (midLeft d (axis i)) :=
  own_signed hd hi ((cutSin_measurable _).pow_const 2) (fun _ => sq_nonneg _)
    ((midSin_measurable _).pow_const 2) (fun _ => sq_nonneg _)
    (fun ξ _ => by rw [cutSin_eq (head_first hd hi)]) (midSin_cost d (head_axis hd hi))

theorem TensorCost.mid_right (hi : head (some i)) (hil : axis i < axis l) :
    TensorCost hd hl {ownIndex hd hi} (fun η => cutCos i η ^ 2) (midRight (axis i)) :=
  other_signed hi hil.ne ((cutCos_measurable _).pow_const 2) (fun _ => sq_nonneg _)
    ((midCos_measurable _).pow_const 2) (fun _ => sq_nonneg _)
    (fun η _ => by rw [cutCos_eq (head_first hd hi)]) (fun _ he => midCos_cost hd _ he)

theorem TensorPair.intermediate (hi : head (some i)) (hl : head (some l)) (hil : axis i < axis l) :
    TensorPair hd hi hl {ownIndex hd hi} (fun ξ η => cutSin i ξ * cutCos i η) (midRate (axis i)) :=
  of (Separated.scalar (cutSin_measurable _) (cutCos_measurable _))
    (TensorCost.mid_left hd hi) (TensorCost.mid_right hi hil)
    (midLeft_pos _ _) (midRight_pos _) (midRate_pos _) (midRate_sq d (ownIndex hd hi))

theorem TensorPair.after (hi : head (some i)) (hl : head (some l)) (hil : axis i ≤ axis l) :
    TensorPair hd hi hl (Finset.Ioi (ownIndex hd hl)) (fun _ _ => 1) 1 :=
  of (Separated.one.congr (fun _ _ => Complex.ofReal_one.symm))
    (TensorCost.after hi hil) (TensorCost.after hl le_rfl)
    zero_lt_one zero_lt_one zero_lt_one (by norm_num)

end StrictPolya.Rows
end
end

/-! ## Pricing the intervening cosine rectangles -/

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

theorem TensorCost.inner_left (hd : 100000000 ≤ d) (hi : head (some i))
    (hl : head (some l)) :
    TensorCost hd hi (Finset.Ioo (ownIndex hd hi) (ownIndex hd hl)) (layerMiddle 0.0165 i l)
      (∏ k ∈ Finset.Ioo (ownIndex hd hi) (ownIndex hd hl), innerLeft k) := by
  refine of_product (f:=fun k => outBoth (lowerEdge k) 0.0165) (B:=fun k => innerLeft k)
    (layerMiddle_continuous _ _ _).measurable (layerMiddle_nonneg _ _ _)
    (fun _ _ => (outBoth_continuous _ _).measurable) (fun _ _ => outBoth_nonneg _ _)
    (fun ξ _ => layerMiddle_le hd hi hl (by norm_num) ξ) ?_ le_rfl
  intro δ hδ k hk
  exact effective_cost (Finset.mem_Ioo.mp hk).1.ne'
    (outBoth_continuous _ _).measurable (outBoth_nonneg _ _) (inner_left_cost hd k (hδ k))

theorem TensorCost.inner_right (hd : 100000000 ≤ d) (hi : head (some i))
    (hl : head (some l)) :
    TensorCost hd hl (Finset.Ioo (ownIndex hd hi) (ownIndex hd hl)) (middle i l)
      (∏ k ∈ Finset.Ioo (ownIndex hd hi) (ownIndex hd hl), innerRight k) := by
  refine of_product (f:=fun k => outBoth (lowerEdge k) 0) (B:=fun k => innerRight k)
    (middle_continuous _ _).measurable (middle_nonneg _ _)
    (fun _ _ => (outBoth_continuous _ _).measurable) (fun _ _ => outBoth_nonneg _ _)
    (fun ξ _ => ?_) ?_ le_rfl
  · rw [← layerMiddle_zero (head_first hd hl)]
    exact layerMiddle_le hd hi hl le_rfl ξ
  · intro δ hδ k hk
    exact effective_cost (Finset.mem_Ioo.mp hk).2.ne
      (outBoth_continuous _ _).measurable (outBoth_nonneg _ _) (inner_right_cost hd k (hδ k))

theorem TensorPair.inner (hd : 100000000 ≤ d) (hi : head (some i)) (hl : head (some l)) :
    TensorPair hd hi hl (Finset.Ioo (ownIndex hd hi) (ownIndex hd hl)) (innerLayer i l)
      (∏ k ∈ Finset.Ioo (ownIndex hd hi) (ownIndex hd hl), innerRate k) := by
  refine of (innerLayer_separated _ _) (TensorCost.inner_left hd hi hl)
    (TensorCost.inner_right hd hi hl) (Finset.prod_pos fun _ _ => innerLeft_pos _)
    (Finset.prod_pos fun _ _ => innerRight_pos _) (Finset.prod_pos fun _ _ => innerRate_pos _) ?_
  rw [← Finset.prod_mul_distrib,← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (innerLeft_pos _).le (innerRight_pos _).le)
    (fun _ _ => innerRate_sq _)

theorem TensorCost.bridge (hd : 100000000 ≤ d) (hj : head (some j)) (hi : head (some i))
    (hl : head (some l)) (hil : axis i ≤ axis l) :
    TensorCost hd hl (Finset.Ioo (ownIndex hd hj) (ownIndex hd hi))
      (fun ξ => middle j i ξ ^ 2)
      (∏ k ∈ Finset.Ioo (ownIndex hd hj) (ownIndex hd hi), bridgeRate k) := by
  refine of_product (f:=fun k x => outBoth (lowerEdge k) 0 x ^ 2) (B:=fun k => bridgeRate k)
    ((middle_continuous _ _).measurable.pow_const 2) (fun _ => sq_nonneg _)
    (fun _ _ => (outBoth_continuous _ _).measurable.pow_const 2) (fun _ _ _ => sq_nonneg _)
    (fun ξ _ => layerMiddle_sq_le hd hj hi ξ) ?_ le_rfl
  intro δ hδ k hk
  have hkl : k < ownIndex hd hl := (Finset.mem_Ioo.mp hk).2.trans_le
    (show ownIndex hd hi ≤ ownIndex hd hl from hil)
  exact effective_cost hkl.ne ((outBoth_continuous _ _).measurable.pow_const 2)
    (fun _ => sq_nonneg _) (bridge_cost hd k (hδ k))

theorem TensorPair.bridge (hd : 100000000 ≤ d) (hj : head (some j)) (hi : head (some i))
    (hl : head (some l)) (hil : axis i ≤ axis l) :
    TensorPair hd hi hl (Finset.Ioo (ownIndex hd hj) (ownIndex hd hi))
      (fun ξ η => middle j i ξ * middle j i η)
      (∏ k ∈ Finset.Ioo (ownIndex hd hj) (ownIndex hd hi), bridgeRate k) := by
  have hp : 0 < ∏ k ∈ Finset.Ioo (ownIndex hd hj) (ownIndex hd hi), bridgeRate k :=
    Finset.prod_pos fun _ _ => bridgeRate_pos _
  exact of (Separated.scalar (middle_continuous _ _).measurable (middle_continuous _ _).measurable)
    (TensorCost.bridge hd hj hi hi le_rfl) (TensorCost.bridge hd hj hi hl hil)
    hp hp hp (sq _).ge

end StrictPolya.Rows
end
end

/-! ## Products and rates along each unsigned channel -/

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

def pathRate (p : ℕ → ℝ) (a b : ℕ) := ∏ k ∈ Finset.Ioo a b, p k

def sineRate (i l : ℕ) := pathRate innerRate i l * endRate l

def cosineRate (j i l : ℕ) := pathRate bridgeRate j i * midRate i * sineRate i l

theorem sineRate_pos (i l : ℕ) : 0 < sineRate i l :=
  mul_pos (Finset.prod_pos fun _ _ => innerRate_pos _) (endRate_pos _)

theorem cosineRate_pos (j i l : ℕ) : 0 < cosineRate j i l :=
  mul_pos (mul_pos (Finset.prod_pos fun _ _ => bridgeRate_pos _) (midRate_pos _)) (sineRate_pos _ _)

theorem pathRate_heads (p : ℕ → ℝ) (a b : HeadIndex) :
    (∏ k ∈ Finset.Ioo a b, p k) = pathRate p a b := by
  refine Finset.prod_bij (fun k _ => k.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    exact Finset.mem_Ioo.mpr (show a < k ∧ k < b from Finset.mem_Ioo.mp hk)
  · exact fun _ _ _ _ he => Fin.ext he
  · intro k hk
    have hh := Finset.mem_Ioo.mp hk
    exact ⟨⟨k,hh.2.trans b.isLt⟩,Finset.mem_Ioo.mpr hh,rfl⟩

theorem Ioc_join (hab : a ≤ b) : Finset.Ioc a b ∪ Finset.Ioi b = Finset.Ioi a := by
  ext k
  simp only [Finset.mem_union,Finset.mem_Ioc,Finset.mem_Ioi]
  exact ⟨fun h => h.elim And.left (hab.trans_lt ·),
    fun h => (le_or_gt k b).imp (fun h' => ⟨h,h'⟩) id⟩

theorem Ioc_apart (a b : HeadIndex) : Disjoint (Finset.Ioc a b) (Finset.Ioi b) :=
  Finset.disjoint_left.mpr fun _ hk hk' => (Finset.mem_Ioi.mp hk').not_ge (Finset.mem_Ioc.mp hk).2

variable {K L : Ambient d → Ambient d → ℝ} {x y : ℝ}

theorem TensorPair.complete (hab : a < b)
    (h : TensorPair hd hi hl (Finset.Ioo a b) K x)
    (g : TensorPair hd hi hl {b} L y) :
    TensorPair hd hi hl (Finset.Ioc a b) (fun ξ η => K ξ η * L ξ η) (x*y) := by
  have hh := h.mul g (by simp)
  rw [Finset.union_singleton,Finset.insert_right_Ioo hab] at hh
  exact hh

theorem TensorPair.join (hab : a ≤ b)
    (h : TensorPair hd hi hl (Finset.Ioc a b) K x)
    (g : TensorPair hd hi hl (Finset.Ioi b) L y) :
    TensorPair hd hi hl (Finset.Ioi a) (fun ξ η => K ξ η * L ξ η) (x*y) := by
  have hh := h.mul g (Ioc_apart _ _)
  rw [Ioc_join hab] at hh
  exact hh

theorem TensorPair.sine (hd : 100000000 ≤ d) (hi : head (some i)) (hl : head (some l))
    (hil : axis i < axis l) :
    TensorPair hd hi hl (Finset.Ioi (ownIndex hd hi)) (sineChannel i l)
      (sineRate (axis i) (axis l)) := by
  have hil' : ownIndex hd hi < ownIndex hd hl := hil
  have h := join hil'.le (complete hil' (inner hd hi hl) (last hi hl hil))
    (after hi hl hil.le)
  rw [pathRate_heads,mul_one] at h
  exact h.congr (fun _ _ => by rw [mul_one,mul_comm]; rfl)

theorem TensorPair.cosine (hd : 100000000 ≤ d) (hj : head (some j)) (hi : head (some i))
    (hl : head (some l)) (hji : axis j < axis i) (hil : axis i < axis l) :
    TensorPair hd hi hl (Finset.Ioi (ownIndex hd hj)) (cosineChannel j i l)
      (cosineRate (axis j) (axis i) (axis l)) := by
  have hji' : ownIndex hd hj < ownIndex hd hi := hji
  have h := join hji'.le (complete hji' (bridge hd hj hi hl hil.le) (intermediate hi hl hil))
    (sine hd hi hl hil)
  rw [pathRate_heads] at h
  exact h.congr (fun _ _ => by unfold cosineChannel; ring)

end StrictPolya.Rows
end
end

/-! ## Scalar envelopes for ordered block entries at short displacements -/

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

def sinePrefix (n : ℕ) : ℝ :=
  0.0879 * (0.7935^n * 0.24784^2/3 + failRate n) +
  0.64*0.01475*(1.085 + 0.895) * (failRate n + clearRate n + 0.0221 * 0.7935^n) +
  0.7935^n * (0.000870 * 1.085 + (0.09+0.01937) * 0.0106)

def cosinePrefix (n : ℕ) : ℝ :=
  0.7935^n * (0.2941 * (0.578*0.09 + 1.40*0.01937) + 0.0041*(0.09+0.01937)/2) +
  0.2941 * mismatchRate n * 0.09 / (2*0.24784)

def sineStep (j l : ℕ) : ℝ :=
  0.24784 * (if l < 50 then sinePrefix j else 0.30 * stepRatio^(l-50) * preMissProb j)

def cosineStep (j l : ℕ) : ℝ :=
  0.24784^2 * (if l < 50 then cosinePrefix j else 0.14 * preMissProb j)

def shortPrice (i l : ℕ) : ℝ :=
  if i < l then
    sineStep i l * sineRate i l +
      2 * ∑ j ∈ Finset.range i, cosineStep j l * cosineRate j i l
  else 0

end StrictPolya.Rows
end
end

/-! ## Nonnegative prices of individual short displacement terms -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

theorem prefixPrice_nonneg (j : ℕ) : 0 ≤ preMissProb j :=
  Finset.prod_nonneg fun _ _ => (missProb_pos _).le

theorem sinePrefix_nonneg (n : ℕ) : 0 ≤ sinePrefix n := by
  have := failRate_nonneg n
  have := clearRate_pos n
  unfold sinePrefix
  positivity

theorem cosinePrefix_nonneg (n : ℕ) : 0 ≤ cosinePrefix n := by
  have := mismatchRate_nonneg n
  unfold cosinePrefix
  positivity

theorem sineStep_nonneg (j l : ℕ) : 0 ≤ sineStep j l := by
  have := sinePrefix_nonneg j
  have := prefixPrice_nonneg j
  have := stepRatio_pos
  unfold sineStep
  split <;> positivity

theorem cosineStep_nonneg (j l : ℕ) : 0 ≤ cosineStep j l := by
  have := cosinePrefix_nonneg j
  have := prefixPrice_nonneg j
  unfold cosineStep
  split <;> positivity

theorem shortPrice_nonneg (i l : ℕ) : 0 ≤ shortPrice i l := by
  unfold shortPrice
  split
  · exact add_nonneg (mul_nonneg (sineStep_nonneg _ _) (sineRate_pos _ _).le)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (cosineStep_nonneg _ _) (cosineRate_pos _ _ _).le))
  · exact le_rfl

end StrictPolya.Rows
end
end
