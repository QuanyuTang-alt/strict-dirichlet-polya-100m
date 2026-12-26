/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.ChannelRates
public import StrictPolya.Rows.CosineStep
public import StrictPolya.Rows.RampBounds
public import StrictPolya.Rows.RetainedBound
public import StrictPolya.Rows.ShortOperator
public import StrictPolya.Rows.ShortPriceSum
public import StrictPolya.Rows.SineStep
public import StrictPolya.Rows.StepPrice
import Mathlib.Tactic

/-! # The short displacement estimate for the full operator -/

/-! ## The two signed coordinates of each earlier axis in an ordered short block -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000

open Frames StrictPolya.Random

variable {d : ℕ} {Ω : Set (Ambient d)} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}

/-- The two local estimates, before multiplication by the outgoing factors. -/
structure ShortSteps (hd : 100000000 ≤ d) : Prop where
  sine : ∀ {i l : Fin (4*d)} (hi : head (some i)) (hl : head (some l)),
    axis i < axis l → StepPrice hd hi hi hl (shortSine i l) (sineStep (axis i) (axis l))
  cosine : ∀ {j i l : Fin (4*d)} (hj : head (some j)) (hi : head (some i)) (hl : head (some l)),
    axis j < axis i → axis i < axis l →
    StepPrice hd hj hi hl (shortCosine j i l) (cosineStep (axis j) (axis l))

lemma signed_before (hd : 100000000 ≤ d) (hi : head (some i)) (f : ℕ → ℝ) :
    (∑ j with j < i ∧ axis j < axis i, f (axis j)) =
      2 * ∑ k ∈ Finset.range (axis i).val, f k := by
  have hi' := head_first hd hi
  have hs := axes_per_list i hi'
  rw [← sum_signed_filter (m:=4*d) (by omega),Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j < i
  · have hj := axes_per_list j (firstList_mono hi' hji.le)
    have he : axis j < axis i ↔ j.val < (axis i).val * 2 := by
      rw [Fin.lt_def,hj]
      omega
    simp only [hji,true_and,he,hj]
  · rw [ite_eq_right (fun h => hji h.1),ite_eq_right (by omega)]

theorem ShortSteps.ordered (h : ShortSteps hd) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hi : head (some i)) (hl : head (some l)) :
    ShortEstimate Ω hd (some i) (some l) (shortOrdered i l) (shortPrice (axis i) (axis l)) := by
  by_cases hil : axis i < axis l
  · have h₁ := h.sine hi hl hil (TensorPair.sine hd hi hl hil) hs hf
    let s := Finset.univ.filter (fun j => j < i ∧ axis j < axis i)
    let c := fun k : ℕ => cosineStep k (axis l) * cosineRate k (axis i) (axis l)
    have h₂ : ∀ j ∈ s, ShortEstimate Ω hd (some i) (some l)
        (fun ξ η => shortCosine j i l ξ η * cosineChannel j i l ξ η) (c (axis j)) := by
      intro j hj
      obtain ⟨hji,ha⟩ := (Finset.mem_filter.mp hj).2
      have hj' : head (some j) := Nat.lt_trans hji hi
      exact h.cosine hj' hi hl ha hil (TensorPair.cosine hd hj' hi hl ha hil) hs hf
    have hsum := ShortEstimate.sum (F:=fun j ξ η =>
      shortCosine j i l ξ η * cosineChannel j i l ξ η) (c:=fun j => c (axis j)) s h₂
    have he : (∑ j ∈ s, c (axis j)) = 2 * ∑ k ∈ Finset.range (axis i).val, c k :=
      signed_before hd hi c
    rw [he] at hsum
    rw [shortPrice,ite_eq_left (show (axis i).val < (axis l).val from hil)]
    exact (h₁.add hsum).congr (fun ξ η => (ite_eq_left hil).symm)
  · rw [shortPrice,ite_eq_right (show ¬(axis i).val < (axis l).val from hil)]
    exact ShortEstimate.zero.congr (fun ξ η => (ite_eq_right hil).symm)

end StrictPolya.Rows
end
end

/-! ## From ordered kernels to both orientations of a short block -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000

open Frames StrictPolya.Random

variable {d : ℕ} {Ω : Set (Ambient d)} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}

theorem short_priced (hd : 100000000 ≤ d) (Ω : Set (Ambient d))
    (hi : head (some i)) (hl : head (some l)) (hil : i < l) (ξ η : Ambient d) :
    pricedKernel hd (some i) (some l) (domainFourierIndicator Ω)
      (restrictKernel (headWindow d) (headWindow d)
        (fun x y => (shortOrdered i l x y : ℂ))) ξ η =
      shortKernel hd Ω (some i) (some l) ξ η := by
  by_cases hv : ξ ∈ support (some i) ∧ η ∈ support (some l)
  · have hh : ξ ∈ fullHeadSupport (some i) ∧ η ∈ fullHeadSupport (some l) :=
      ⟨⟨hv.1,hi⟩,⟨hv.2,hl⟩⟩
    rw [pricedKernel,restrictKernel,ite_eq_left hv,shortKernel,restrictKernel,restrictKernel]
    split
    · simp only [rowKernel,shortCoefficient,ite_eq_left hh,ite_eq_left hil,Complex.ofReal_mul]
      ring
    · rw [mul_zero,mul_zero]
  rw [pricedKernel,restrictKernel,ite_eq_right hv,shortKernel_off _ _ _ _ _ _
    (fun h => hv ⟨h.1.1,h.2.1⟩)]

def scaleCost (Ω : Set (Ambient d)) := 1.000001 * heatLoss Ω (shortTime d)

lemma scaleCost_nonneg (hd : 100000000 ≤ d) (Ω : Set (Ambient d)) : 0 ≤ scaleCost Ω :=
  mul_nonneg (by norm_num) (heatLoss_nonneg Ω (shortTime_pos hd).le)

theorem ShortSteps.ordered_kernel (h : ShortSteps hd) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (hi : head (some i)) (hl : head (some l)) (hil : i < l) :
    MeanKernel hd (some i) (some l)
      (fun U => shortKernel hd (domain U Ω) (some i) (some l))
      (shortCost (some i) (some l)*scaleCost Ω) := by
  have hh := (h.ordered hs hf hi hl).mono (shortCost_le hi hl)
  exact MeanKernel.congr hh (fun U => short_priced hd _ hi hl hil)

theorem MeanOrder.transpose {A : Frame d → Big d} {u v : Index (4*d)} {a : ℝ}
    (hA : ∀ U, IsSelfAdjoint (A U))
    (h : MeanOrder hd (fun U => place u v (pairedFiniteBlockEntry (A U) u v)) a) :
    MeanOrder hd (fun U => place v u (pairedFiniteBlockEntry (A U) v u)) a := by
  obtain ⟨g,hg,ho⟩ := h
  refine ⟨g,hg,fun U => ?_⟩
  have hh := (ho U).adj
  have he := pairedFiniteBlockEntry_adjoint (A U) v u
  rw [isSelfAdjoint_iff'.mp (hA U)] at he
  rw [place_adj] at hh
  exact (congrArg (fun B => OrderBound hd (place v u B) (g U)) he).mpr hh

theorem ShortSteps.block (h : ShortSteps hd) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (u v : Index (4*d)) (hne : u ≠ v) :
    MeanOrder hd (fun U => place u v
      (pairedFiniteBlockEntry (shortOperator (rotated_measurable hs U) hd) u v))
      (shortCost u v*scaleCost Ω) := by
  by_cases hh : head u ∧ head v
  · obtain ⟨hu,hv⟩ := hh
    cases u with
    | none => exact False.elim hu
    | some i =>
      cases v with
      | none => exact False.elim hv
      | some l =>
        have hil : i ≠ l := fun he => hne (congrArg some he)
        rcases hil.lt_or_gt with hh|hh
        · exact (h.ordered_kernel hs hf hu hv hh).apply
            (fun U => short_kernel _ (finite_domain U hs hf) hd _ _)
        · rw [shortCost_comm]
          apply MeanOrder.transpose (fun U => short_selfAdjoint _ (finite_domain U hs hf) hd)
          exact (h.ordered_kernel hs hf hv hu hh).apply
            (fun U => short_kernel _ (finite_domain U hs hf) hd _ _)
  · have hk : MeanKernel hd u v (fun U => shortKernel hd (domain U Ω) u v) 0 :=
      MeanKernel.zero.congr (fun U ξ η => (shortKernel_off _ _ _ _ _ _
        (fun h => hh ⟨h.1.2.2,h.2.2.2⟩)).symm)
    exact (hk.mono (mul_nonneg (shortCost_nonneg _ _) (scaleCost_nonneg hd _))).apply
      (fun U => short_kernel _ (finite_domain U hs hf) hd _ _)

/-- The positive majorants are independent of the row shifts. Summing them
costs at most 0.879 times the short heat loss after averaging over frames. -/
theorem ShortSteps.bound (h : ShortSteps hd) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    MeanOrder hd (fun U => shortOperator (rotated_measurable hs U) hd)
      (0.879 * heatLoss Ω (shortTime d)) := by
  have hc := scaleCost_nonneg hd Ω
  refine (MeanOrder.offDiagonal (hd:=hd)
    (A:=fun U => shortOperator (rotated_measurable hs U) hd)
    (c:=fun u v => shortCost u v * scaleCost Ω)
    (fun u => mul_nonneg (shortCost_nonneg u u) hc)
    (fun U u => short_diagonal _ (finite_domain U hs hf) hd u) (h.block hs hf)).mono ?_
  simp_rw [← Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right (shortCost_sum hd) hc).trans
  unfold scaleCost
  linarith only [heatLoss_nonneg Ω (shortTime_pos hd).le]

end StrictPolya.Rows
end
end

/-! ## Order bounds for the short and residual operators -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000

open Frames StrictPolya.Random

variable {d : ℕ} {Ω : Set (Ambient d)} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}

theorem short_bound (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) :
    MeanOrder hd (fun U => shortOperator (rotated_measurable hs U) hd)
      (0.879 * heatLoss Ω (shortTime d)) :=
  ShortSteps.bound ⟨StepPrice.sine hd,StepPrice.cosine hd⟩ hs hf

theorem residual_bound (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) :
    MeanOrder hd (fun U => retained (rotated_measurable hs U) hd -
      shortOperator (rotated_measurable hs U) hd) (80000 * heatLoss Ω (1/4)) := by
  apply ((retained_bound hs hf hd).sub (short_bound hs hf hd)).mono
  have ht : heatLoss Ω (shortTime d) ≤ heatLoss Ω (1/4) :=
    heatLoss_mono hs hf (shortTime_pos hd).le ((shortTime_lt hd).le.trans (by norm_num))
  linarith only [ht,heatLoss_nonneg Ω (by norm_num : (0:ℝ) ≤ 1/4)]

end StrictPolya.Rows
end
end
