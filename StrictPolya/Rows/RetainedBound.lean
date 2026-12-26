/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Frames.Integration
public import StrictPolya.Rows.CutPrice
public import StrictPolya.Rows.GradientMean
public import StrictPolya.Rows.HeadFields
public import StrictPolya.Rows.ModulationBound
public import StrictPolya.Rows.RampQuotient
public import StrictPolya.Rows.TrigCost
import Mathlib.Tactic

/-! # Positive diagonal bounds for retained blocks and their differences -/

/-! ## Framewise kernel and order estimates with integrable scalar bounds -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Frames

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)}
    {K L : Frame d → Kernel d} {a b : ℝ}

def MeanKernel (hd : 100000000 ≤ d) (i l : Index (4*d))
    (K : Frame d → Kernel d) (a : ℝ) : Prop :=
  ∃ g, Expected (Frames.law d) g a ∧ ∀ U, KernelBound hd i l (K U) (g U)

def MeanOrder (hd : 100000000 ≤ d) (A : Frame d → StrictPolya.Random.Big d) (a : ℝ) : Prop :=
  ∃ g, Expected (Frames.law d) g a ∧ ∀ U, OrderBound hd (A U) (g U)

namespace MeanKernel

theorem mono (h : MeanKernel hd i l K a) (hab : a ≤ b) : MeanKernel hd i l K b := by
  obtain ⟨g,hg,ho⟩ := h
  exact ⟨g,hg.le hab,ho⟩

theorem congr (h : MeanKernel hd i l K a)
    (he : ∀ U ξ η, K U ξ η = L U ξ η) : MeanKernel hd i l L a := by
  obtain ⟨g,hg,ho⟩ := h
  exact ⟨g,hg,fun U => (ho U).congr (he U)⟩

theorem zero : MeanKernel hd i l (fun _ _ _ => 0) 0 :=
  ⟨_,Expected.zero,fun _ => KernelBound.zero⟩

theorem add (h : MeanKernel hd i l K a) (k : MeanKernel hd i l L b) :
    MeanKernel hd i l (fun U ξ η => K U ξ η + L U ξ η) (a+b) := by
  obtain ⟨g,hg,ho⟩ := h
  obtain ⟨f,hf,hp⟩ := k
  exact ⟨_,hg.add hf,fun U => (ho U).add (hp U)⟩

theorem sub (h : MeanKernel hd i l K a) (k : MeanKernel hd i l L b) :
    MeanKernel hd i l (fun U ξ η => K U ξ η - L U ξ η) (a+b) := by
  obtain ⟨g,hg,ho⟩ := h
  obtain ⟨f,hf,hp⟩ := k
  exact ⟨_,hg.add hf,fun U => (ho U).sub (hp U)⟩

theorem sum {α : Type*} {F : α → Frame d → Kernel d} {c : α → ℝ}
    (s : Finset α) (h : ∀ j ∈ s, MeanKernel hd i l (F j) (c j)) :
    MeanKernel hd i l (fun U ξ η => ∑ j ∈ s, F j U ξ η) (∑ j ∈ s, c j) := by
  unfold MeanKernel at h
  choose! g hg ho using h
  exact ⟨_,Expected.sum s g c hg,fun U => KernelBound.sum (W := fun j => F j U)
    (p := fun j => g j U) s (fun j hj => ho j hj U)⟩

theorem apply {A : Frame d → ScalarOp d} (h : MeanKernel hd i l K a)
    (ha : ∀ U, HasKernel (A U) (K U)) : MeanOrder hd (fun U => place i l (A U)) a := by
  obtain ⟨g,hg,ho⟩ := h
  exact ⟨_,hg,fun U => (ho U).apply (ha U)⟩

theorem priced {P : Kernel d} {g : Frame d → Ambient d → ℂ} {m : Frame d → ℝ}
    (hp : SeparatedBound hd i l P b) (hb : 0 ≤ b)
    (hg : ∀ U, FourierCost (g U) (m U))
    (hm : Expected (Frames.law d) (fun U => phaseDensity d * m U) a) :
    MeanKernel hd i l (fun U => pricedKernel hd i l (g U) P) (a*b) := by
  rw [mul_comm]
  refine ⟨_,hm.scale hb,fun U => ?_⟩
  exact (hp.priced (hg U)).mono (le_of_eq (mul_comm _ _))

end MeanKernel

namespace MeanOrder

variable {A : Frame d → StrictPolya.Random.Big d}

theorem mono (h : MeanOrder hd A a) (hab : a ≤ b) : MeanOrder hd A b := by
  obtain ⟨g,hg,ho⟩ := h
  exact ⟨g,hg.le hab,ho⟩

theorem zero : MeanOrder hd (fun _ => 0) 0 := ⟨_,Expected.zero,fun _ => OrderBound.zero⟩

theorem entries {c : Index (4*d) → Index (4*d) → ℝ}
    (h : ∀ i l, MeanOrder hd (fun U => place i l (pairedFiniteBlockEntry (A U) i l)) (c i l)) :
    MeanOrder hd A (∑ i, ∑ l, c i l) := by
  unfold MeanOrder at h
  choose g hg ho using h
  refine ⟨_,Expected.sum Finset.univ (fun i U => ∑ l, g i l U) (fun i => ∑ l, c i l)
    (fun i _ => Expected.sum Finset.univ (g i) (c i) (fun l _ => hg i l)),?_⟩
  intro U
  exact OrderBound.of_entries (p := fun i l => g i l U) (fun i l => ho i l U)

theorem offDiagonal {c : Index (4*d) → Index (4*d) → ℝ} (hc : ∀ i, 0 ≤ c i i)
    (hdiag : ∀ U i, pairedFiniteBlockEntry (A U) i i = 0)
    (h : ∀ i l, i ≠ l →
      MeanOrder hd (fun U => place i l (pairedFiniteBlockEntry (A U) i l)) (c i l)) :
    MeanOrder hd A (∑ i, ∑ l, c i l) := by
  apply entries
  intro i l
  by_cases hil : i = l
  · subst l
    simp_rw [hdiag,place_zero]
    exact zero.mono (hc i)
  · exact h i l hil

end MeanOrder


end StrictPolya.Rows
end
end

/-! ## The cost of a real row coefficient with a common Fourier transform -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Frames Set

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)}
    {Ω Z T : Set (Ambient d)} {g : Set (Ambient d) → Ambient d → ℂ}
    {P Q : Ambient d → Ambient d → ℝ} {a b : ℝ}

def PairEstimate (Ω : Set (Ambient d)) (hd : 100000000 ≤ d) (i l : Index (4*d))
    (Z T : Set (Ambient d)) (g : Set (Ambient d) → Ambient d → ℂ)
    (P : Ambient d → Ambient d → ℝ) (a : ℝ) : Prop :=
  MeanKernel hd i l (fun U => pricedKernel hd i l (g (domain U Ω))
    (restrictKernel Z T (fun ξ η => (P ξ η:ℂ)))) (a * heatLoss Ω (1/4))

namespace PairEstimate

theorem mono (h : PairEstimate Ω hd i l Z T g P a) (hab : a ≤ b) :
    PairEstimate Ω hd i l Z T g P b :=
  MeanKernel.mono h (mul_le_mul_of_nonneg_right hab (heatLoss_nonneg _ (by norm_num)))

theorem congr (h : PairEstimate Ω hd i l Z T g P a) (he : ∀ ξ η, P ξ η = Q ξ η) :
    PairEstimate Ω hd i l Z T g Q a :=
  (show P = Q from funext fun ξ => funext (he ξ)) ▸ h

theorem add (h : PairEstimate Ω hd i l Z T g P a) (k : PairEstimate Ω hd i l Z T g Q b) :
    PairEstimate Ω hd i l Z T g (fun ξ η => P ξ η + Q ξ η) (a+b) := by
  unfold PairEstimate at *
  rw [add_mul]
  refine (h.add k).congr ?_
  intro U ξ η
  simp only [pricedKernel,restrictKernel,Complex.ofReal_add]
  split_ifs <;> ring

theorem sub (h : PairEstimate Ω hd i l Z T g P a) (k : PairEstimate Ω hd i l Z T g Q b) :
    PairEstimate Ω hd i l Z T g (fun ξ η => P ξ η - Q ξ η) (a+b) := by
  unfold PairEstimate at *
  rw [add_mul]
  refine (h.sub k).congr ?_
  intro U ξ η
  simp only [pricedKernel,restrictKernel,Complex.ofReal_sub]
  split_ifs <;> ring

theorem sum {α : Type*} {F : α → Ambient d → Ambient d → ℝ} {c : α → ℝ}
    (s : Finset α) (h : ∀ j ∈ s, PairEstimate Ω hd i l Z T g (F j) (c j)) :
    PairEstimate Ω hd i l Z T g (fun ξ η => ∑ j ∈ s, F j ξ η) (∑ j ∈ s, c j) := by
  unfold PairEstimate at *
  rw [Finset.sum_mul]
  refine (MeanKernel.sum s (F := fun j U => pricedKernel hd i l (g (domain U Ω))
    (restrictKernel Z T (fun ξ η => (F j ξ η:ℂ))))
    (c := fun j => c j * heatLoss Ω (1/4)) h).congr ?_
  intro U ξ η
  by_cases hs : ξ ∈ support i ∧ η ∈ support l
  · by_cases ht : ξ ∈ Z ∧ η ∈ T <;>
      simp only [pricedKernel,restrictKernel,hs,ht,true_and,ite_true,ite_false,
        Complex.ofReal_sum,Finset.mul_sum,mul_zero,Finset.sum_const_zero]
  · simp only [pricedKernel,restrictKernel,hs,ite_false,Finset.sum_const_zero]

theorem full (hr : PairEstimate Ω hd i l Z T roughTransform P a)
    (hs : PairEstimate Ω hd i l Z T smoothTransform P b) :
    PairEstimate Ω hd i l Z T domainFourierIndicator P (a+b) := by
  unfold PairEstimate at *
  rw [add_mul]
  refine (hr.add hs).congr ?_
  intro U ξ η
  simp only [pricedKernel,restrictKernel,← smooth_rough_eq]
  split_ifs <;> ring

theorem on_support (h : PairEstimate Ω hd i l Z T domainFourierIndicator P a)
    (hz : Z ⊆ support i) (ht : T ⊆ support l) :
    MeanKernel hd i l (fun U => restrictKernel Z T
      (rowKernel (domain U Ω) (majorant hd) P))
      (a * heatLoss Ω (1/4)) := by
  unfold PairEstimate at h
  refine h.congr ?_
  intro U ξ η
  simp only [pricedKernel,restrictKernel,rowKernel,Complex.ofReal_mul]
  by_cases hh : ξ ∈ Z ∧ η ∈ T
  · rw [ite_eq_left ⟨hz hh.1,ht hh.2⟩,ite_eq_left hh,ite_eq_left hh]
    ring
  rw [ite_eq_right hh,ite_eq_right hh,mul_zero,mul_zero]
  split <;> rfl

end PairEstimate


end StrictPolya.Rows
end
end

/-! ## Pricing the rough part and a directional derivative of the smooth part -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Frames Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)}
    {Ω Z T : Set (Ambient d)} {P : Ambient d → Ambient d → ℝ} {b : ℝ}

theorem rotated_measurable (hs : MeasurableSet Ω) (U : Frame d) :
    MeasurableSet (domain U Ω) :=
  hs.preimage (iso U).continuous.measurable

theorem PairEstimate.rough (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (h : SeparatedBound hd i l (restrictKernel Z T (fun ξ η => (P ξ η:ℂ))) b) (hb : 0 ≤ b) :
    PairEstimate Ω hd i l Z T roughTransform P (2*b) := by
  have hd₀ : 0 < d := by omega
  unfold PairEstimate
  rw [mul_right_comm]
  apply MeanKernel.priced h hb (m := fun _ => roughCost Ω)
  · intro U
    rw [← roughCost_frame U]
    exact roughTransform_cost hd₀ (rotated_measurable hs U) (finite_domain U hs hf)
  · rw [← roughCost_mul hd₀]
    exact Expected.of_const _

theorem PairEstimate.gradient (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (h : SeparatedBound hd i l (restrictKernel Z T (fun ξ η => (P ξ η:ℂ))) b)
    (hb : 0 ≤ b) {e : Ambient d} (he : ‖e‖ = 1) :
    PairEstimate Ω hd i l Z T smoothTransform
      (fun ξ η => ⟪e,ξ-η⟫_ℝ * P ξ η) (0.0007*b) := by
  have hd₀ : 0 < d := by omega
  have hgrad : Expected (law d) (fun U => phaseDensity d * gradientCost Ω e U)
      (0.0007*heatLoss Ω (1/4)) :=
    Expected.of_integral ((gradientCost_integrable hd₀ hs hf he).const_mul _) (by
      rw [integral_const_mul]
      exact gradientCost_bound hd hs hf he)
  have hg := MeanKernel.priced (g := fun U v => (⟪e,v⟫_ℝ:ℂ)*smoothTransform (domain U Ω) v)
    h hb (fun U => smoothTransform_derivative hd₀ (rotated_measurable hs U)
      (finite_domain U hs hf) e) hgrad
  unfold PairEstimate
  rw [mul_right_comm]
  refine hg.congr ?_
  intro U ξ η
  simp only [pricedKernel,restrictKernel,Complex.ofReal_mul]
  split_ifs <;> ring

theorem PairEstimate.signed (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (h : SeparatedBound hd i l (restrictKernel Z T (fun ξ η => (P ξ η:ℂ))) b)
    (hb : 0 ≤ b) (j : Fin (4*d)) :
    PairEstimate Ω hd i l Z T smoothTransform
      (fun ξ η => signedCoord j (ξ-η) * P ξ η) (0.0007*b) := by
  have he : ‖Rows.sign j • coordinate (axis j)‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,sign_abs,coord_norm,one_mul]
  exact (gradient hs hf h hb he).congr (fun ξ η => by
    rw [real_inner_smul_left,coord_inner,signedCoord])

theorem PairEstimate.coordinate (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (h : SeparatedBound hd i l (restrictKernel Z T (fun ξ η => (P ξ η:ℂ))) b)
    (hb : 0 ≤ b) (j : Fin d) :
    PairEstimate Ω hd i l Z T smoothTransform
      (fun ξ η => (ξ-η) j * P ξ η) (0.0007*b) :=
  (gradient hs hf h hb (coord_norm j)).congr (fun _ _ => by rw [coord_inner])


end StrictPolya.Rows
end
end

/-! ## One varying rotation in an ordered block -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)} {j : Fin (4*d)}
    {Z T : Set (Ambient d)} {A B : ℝ}

def afterStep (j : Fin (4*d)) (i : Index (4*d)) (ξ : Ambient d) :=
  (masks d).outgoing ξ (j.val+1) i

theorem afterStep_measurable (j : Fin (4*d)) (i : Index (4*d)) :
    Measurable (afterStep j i) := (masks d).outgoing_meas j.isLt i

theorem afterStep_bound (j : Fin (4*d)) (i : Index (4*d)) (ξ : Ambient d) :
    |afterStep j i ξ| ≤ 1 := (masks d).outgoing_bound ξ j.isLt i

theorem afterStep_self (j : Fin (4*d)) (ξ : Ambient d) : afterStep j (some j) ξ = 0 :=
  (masks d).outgoing_zero ξ j.isLt _ (Nat.lt_succ_self _)

def phaseIncrement (j : Fin (4*d)) (i l : Index (4*d)) (ξ η : Ambient d) :=
  let z := angle j ξ - angle j η
  if i = some j then sinc z * afterStep j l η
  else if l = some j then -(sinc z * afterStep j i ξ)
  else cosSlope z * (afterStep j i ξ * afterStep j l η)

def incrementFactor (j : Fin (4*d)) (i l : Index (4*d)) (ξ η : Ambient d) :=
  angleQuotient j ξ η * phaseIncrement j i l ξ η

theorem increment_eq (hil : i ≠ l) (j : Fin (4*d)) (ξ η : Ambient d) :
    (masks d).rotationIncrement ξ η j i l =
      signedCoord j (ξ-η) * incrementFactor j i l ξ η := by
  have he : ∀ ξ, (masks d).θ j ξ = angle j ξ := fun _ => rfl
  unfold Masks.rotationIncrement incrementFactor phaseIncrement
  dsimp only
  have hout (x r) : (masks d).outgoing x (j.val+1) r = afterStep j r x := rfl
  simp only [he,hout]
  by_cases hi : i = some j
  · have hl : l ≠ some j := fun h => hil (hi.trans h.symm)
    rw [ite_eq_left hi,ite_eq_right hl,ite_eq_left hi,hi,afterStep_self,sin_sinc]
    conv_rhs => rw [← mul_assoc,← angle_difference]
    ring
  by_cases hl : l = some j
  · rw [ite_eq_right hi,ite_eq_left hl,ite_eq_right hi,ite_eq_left hl,hl,afterStep_self,sin_sinc]
    conv_rhs => rw [← mul_assoc,← angle_difference]
    ring
  rw [ite_eq_right hi,ite_eq_right hl,ite_eq_right hi,ite_eq_right hl,cosSlope_eq]
  conv_rhs => rw [← mul_assoc,← angle_difference]
  ring

theorem phaseIncrement_separated (j : Fin (4*d)) (i l : Index (4*d)) :
    Separated (fun ξ η => (phaseIncrement j i l ξ η : ℂ)) (fun _ => 1) (fun _ => 1) := by
  have hm : Measurable (angle j) := (masks d).θ_meas j
  have hs := sinc_separated.comp hm hm
  have hc := cosSlope_separated.comp hm hm
  by_cases hi : i = some j
  · have hg := Separated.unit_scalar (a := fun _ : Ambient d => 1) measurable_const
      (afterStep_measurable j l) (fun _ => by norm_num) (afterStep_bound j l)
    refine ((hs.mul hg).mono (fun _ => (one_mul _).le) (fun _ => (one_mul _).le)).congr ?_
    intro ξ η
    simp only [phaseIncrement,hi,ite_true,one_mul,Complex.ofReal_mul]
  by_cases hl : l = some j
  · have hg := Separated.unit_scalar (b := fun _ : Ambient d => 1)
      (afterStep_measurable j i) measurable_const (afterStep_bound j i) (fun _ => by norm_num)
    refine ((hs.mul hg).neg.mono (fun _ => (one_mul _).le) (fun _ => (one_mul _).le)).congr ?_
    intro ξ η
    simp only [phaseIncrement,hi,hl,ite_false,ite_true,mul_one,Complex.ofReal_neg,
      Complex.ofReal_mul]
  have hg := Separated.unit_scalar (afterStep_measurable j i) (afterStep_measurable j l)
    (afterStep_bound j i) (afterStep_bound j l)
  refine ((hc.mul hg).mono (fun _ => (one_mul _).le) (fun _ => (one_mul _).le)).congr ?_
  intro ξ η
  simp only [phaseIncrement,hi,hl,ite_false,Complex.ofReal_mul]


end StrictPolya.Rows
end
end

/-! ## The rotations seen by both endpoints -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)} {j : Fin (4*d)}
    {Z T : Set (Ambient d)} {A B : ℝ}

def activeSteps (i l : Index (4*d)) : Finset (Fin (4*d)) :=
  Finset.univ.filter (fun j => j.val < stepCount i l)

theorem activeSteps_iff :
    j ∈ activeSteps i l ↔ j.val < rowSteps i ∧ j.val < rowSteps l := by
  simp only [activeSteps,Finset.mem_filter,Finset.mem_univ,true_and,stepCount,lt_min_iff]

theorem activeSteps_card (i l : Index (4*d)) :
    (activeSteps i l).card ≤ stepCount i l := by
  have h : MapsTo (Fin.val (n := 4*d)) (↑(activeSteps i l)) ↑(Finset.range (stepCount i l)) := by
    intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  exact (Finset.card_le_card_of_injOn Fin.val h Fin.val_injective.injOn).trans_eq
    (Finset.card_range _)

theorem active_axis_lt (hj : j.val < rowSteps i) : (axis j).val < axisLimit i := by
  by_cases hi : head i
  · rw [axisLimit,ite_eq_left hi]
    cases i with
    | none => exact False.elim hi
    | some k =>
      change j.val < k.val+1 at hj
      change k.val < 3000 at hi
      exact lt_of_le_of_lt (Nat.mod_le (j.val/2) d) (by omega)
  rw [axisLimit,ite_eq_right hi]
  exact (axis j).isLt

theorem afterStep_end (hj : rowSteps i ≤ j.val) (ξ : Ambient d) :
    i ≠ some j ∧ (masks d).outgoing ξ (j.val+1) i = 0 := by
  cases i with
  | none =>
    change 4*d ≤ j.val at hj
    exact (not_le.mpr j.isLt hj).elim
  | some k =>
    change k.val+1 ≤ j.val at hj
    exact ⟨fun h => (Fin.ne_of_val_ne (by omega : k.val ≠ j.val)) (Option.some.inj h),
      (masks d).outgoing_zero ξ j.isLt k (by omega)⟩

theorem increment_zero (hj : j ∉ activeSteps i l) (ξ η : Ambient d) :
    (masks d).rotationIncrement ξ η j i l = 0 := by
  rw [activeSteps_iff] at hj
  rcases le_or_gt (rowSteps i) j.val with h|h
  · have he := afterStep_end h ξ
    simp [Masks.rotationIncrement,he.1,he.2]
  · have he := afterStep_end (le_of_not_gt (fun hl => hj ⟨h,hl⟩)) η
    simp [Masks.rotationIncrement,he.1,he.2]

theorem active_rotation_sum (hil : i ≠ l) (ξ η : Ambient d) :
    ∑ j ∈ activeSteps i l, signedCoord j (ξ-η) * incrementFactor j i l ξ η =
      rotationProduct (system d) ξ η i l := by
  simp_rw [← increment_eq hil]
  rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => increment_zero hj ξ η),
    Masks.telescope,ite_eq_right hil,sub_zero]
  rfl

theorem increment_bound (hi : RowBound hd i Z (axisLimit i) (A^2))
    (hl : RowBound hd l T (axisLimit l) (B^2)) (hA : 0 < A) (hB : 0 < B)
    (hj : j ∈ activeSteps i l) :
    SeparatedBound hd i l (restrictKernel Z T (fun ξ η => (incrementFactor j i l ξ η : ℂ)))
      (28*turnRate*A*B) := by
  obtain ⟨hji,hjl⟩ := activeSteps_iff.mp hj
  refine ((angle_quotient_bound hi hl hA hB (active_axis_lt hji) (active_axis_lt hjl)).on_mul
    (phaseIncrement_separated j i l)).on_congr ?_
  intro ξ _ η _
  rw [incrementFactor,Complex.ofReal_mul]


end StrictPolya.Rows
end
end

/-! ## Rotation costs for the rough and smooth kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)}
    {Ω Z T : Set (Ambient d)} {A B b : ℝ} {K : Kernel d}

theorem Mass.restrict {p : Ambient d → ℝ} (h : Mass hd i p b) (hn : ∀ ξ, 0 ≤ p ξ)
    (hz : MeasurableSet Z) : Mass hd i (Z.indicator p) b := by
  have hi := h.1.indicator hz
  exact ⟨hi,(integral_mono hi h.1 (indicator_le_self' (fun x _ => hn x))).trans h.2⟩

theorem SeparatedBound.restrict (h : SeparatedBound hd i l K b)
    (hz : MeasurableSet Z) (ht : MeasurableSet T) :
    SeparatedBound hd i l (restrictKernel Z T K) b := by
  obtain ⟨p,q,hh,hp,hq⟩ := h
  exact ⟨_,_,hh.restrict hz ht,hp.restrict hh.left_nonneg hz,hq.restrict hh.right_nonneg ht⟩

theorem rotation_cost {m n : ℕ} (hi : RowBound hd i Z n (A^2))
    (hl : RowBound hd l T m (B^2)) (hA : 0 < A) (hB : 0 < B) :
    SeparatedBound hd i l (restrictKernel Z T
      (fun ξ η => (rotationProduct (system d) ξ η i l:ℂ))) (A*B) :=
  ((Separated.rotation (system d) i l).restrict hi.meas hl.meas).balanced hi.one hl.one hA hB

theorem rotation_smooth (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hil : i ≠ l)
    (hi : RowBound hd i Z (axisLimit i) (A^2)) (hl : RowBound hd l T (axisLimit l) (B^2))
    (hA : 0 < A) (hB : 0 < B) :
    PairEstimate Ω hd i l Z T smoothTransform (fun ξ η => rotationProduct (system d) ξ η i l)
      ((stepCount i l:ℝ)*(0.0007*(28*turnRate*A*B))) := by
  have hk := turnRate_pos
  have hu := PairEstimate.sum (Ω := Ω) (g := smoothTransform)
    (F := fun j ξ η => signedCoord j (ξ-η) * incrementFactor j i l ξ η)
    (c := fun _ => 0.0007*(28*turnRate*A*B)) (activeSteps i l) (fun j hj =>
      PairEstimate.signed hs hf (increment_bound hi hl hA hB hj) (by positivity) j)
  refine (hu.congr (active_rotation_sum hil)).mono ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (activeSteps_card i l)) (by positivity)


end StrictPolya.Rows
end
end

/-! ## Signed field coefficients with and without a displacement factor -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set

variable {d n m : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)}
    {Z T : Set (Ambient d)} {A B C : ℝ} {f g : Ambient d → ℝ} {j : Fin d}

theorem RowBound.bounded (h : RowBound hd i Z n (A^2))
    (hf : Measurable f) (hc : ∀ ξ, |f ξ| ≤ C) :
    Mass hd i (Z.indicator fun ξ => f ξ ^ 2) ((C*A)^2) := by
  rw [mul_pow]
  refine (h.one.scale (sq_nonneg C)).dominated ((hf.pow_const 2).indicator h.meas)
    (indicator_nonneg (fun _ _ => sq_nonneg _)) ?_
  intro ξ _
  rw [← indicator_const_mul]
  apply indicator_le_indicator
  rw [mul_one,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hc ξ) _

theorem RowBound.bounded_axis (h : RowBound hd i Z n (A^2))
    (hf : Measurable f) (hc : ∀ ξ, |f ξ| ≤ C) (hj : j.val < n) :
    Mass hd i (Z.indicator fun ξ => (f ξ * ξ j) ^ 2) ((3*C*A)^2) := by
  have hm := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable
  refine (((h.second j hj).scale (sq_nonneg C)).dominated
    (((hf.mul hm).pow_const 2).indicator h.meas)
    (indicator_nonneg (fun _ _ => sq_nonneg _)) ?_).mono ?_
  · intro ξ _
    rw [← indicator_const_mul]
    apply indicator_le_indicator
    rw [Pi.mul_apply,mul_pow,← sq_abs (f ξ)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc ξ) _) (sq_nonneg _)
  · rw [mul_pow,mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg C) (sq_nonneg A)]

theorem SeparatedBound.pair (hi : RowBound hd i Z n (A^2)) (hl : RowBound hd l T m (B^2))
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hf : Measurable f) (hfc : ∀ ξ, |f ξ| ≤ C) (hg : Measurable g) (hgc : ∀ η, |g η| ≤ 1) :
    SeparatedBound hd i l (restrictKernel Z T (fun ξ η => ((f ξ * g η : ℝ):ℂ))) (C*A*B) := by
  have h := ((Separated.scalar hf hg).restrict hi.meas hl.meas).balanced
    (hi.bounded hf hfc) (hl.bounded hg hgc) (mul_pos hC hA) (by positivity)
  rwa [one_mul] at h

theorem SeparatedBound.axis_diff (hi : RowBound hd i Z n (A^2))
    (hl : RowBound hd l T m (B^2)) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hf : Measurable f) (hfc : ∀ ξ, |f ξ| ≤ C)
    (hg : Measurable g) (hgc : ∀ η, |g η| ≤ 1) (hji : j.val < n) (hjl : j.val < m) :
    SeparatedBound hd i l (restrictKernel Z T
      (fun ξ η => (((ξ-η) j * (f ξ * g η) : ℝ):ℂ))) (6*C*A*B) := by
  have hm := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable
  have h₁ := ((Separated.scalar (hf.mul hm) hg).restrict hi.meas hl.meas).balanced
    (hi.bounded_axis hf hfc hji) (hl.bounded hg hgc) (by positivity) (by positivity)
  have h₂ := ((Separated.scalar hf (hg.mul hm)).restrict hi.meas hl.meas).balanced
    (hi.bounded hf hfc) (hl.bounded_axis hg hgc hjl) (by positivity) (by positivity)
  refine ((h₁.on_sub h₂).on_congr ?_).mono (le_of_eq (by ring))
  intro ξ _ η _
  simp only [Pi.mul_apply,PiLp.sub_apply,Complex.ofReal_mul,Complex.ofReal_sub]
  ring


end StrictPolya.Rows
end
end

/-! ## Field expansions along at most fifty unsigned coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)}
    {Z T : Set (Ambient d)} {A B b : ℝ} {P : Ambient d → Ambient d → ℝ}

theorem SeparatedBound.transpose
    (h : SeparatedBound hd i l (restrictKernel Z T (fun ξ η => (P ξ η:ℂ))) b) :
    SeparatedBound hd l i (restrictKernel T Z (fun η ξ => (P ξ η:ℂ))) b := by
  refine h.flip.congr ?_
  intro η ξ
  unfold restrictKernel
  simp only [apply_ite (starRingEnd ℂ),Complex.conj_ofReal,map_zero,and_comm]

def AxisExpansion (hd : 100000000 ≤ d) (i l : Index (4*d)) (Z T : Set (Ambient d))
    (P : Ambient d → Ambient d → ℝ) (A B : ℝ) : Prop :=
  ∃ (J : Finset HeadIndex) (F : HeadIndex → Ambient d → Ambient d → ℝ), J.card ≤ 50 ∧
    (∀ ξ η, P ξ η = ∑ j ∈ J, (ξ-η) (headEmbed hd j)*F j ξ η) ∧
    (∀ j ∈ J, SeparatedBound hd i l (restrictKernel Z T
      (fun ξ η => (F j ξ η:ℂ))) (turnRate*A*B)) ∧
    (∀ j ∈ J, SeparatedBound hd i l (restrictKernel Z T
      (fun ξ η => (((ξ-η) (headEmbed hd j)*F j ξ η:ℝ):ℂ))) (6*turnRate*A*B))

theorem AxisExpansion.transpose (h : AxisExpansion hd i l Z T P A B) :
    AxisExpansion hd l i T Z (fun η ξ => P ξ η) B A := by
  obtain ⟨J,F,hJ,hP,h₁,h₂⟩ := h
  refine ⟨J,fun j η ξ => -F j ξ η,hJ,?_,?_,?_⟩
  · intro η ξ
    dsimp only
    rw [hP]
    apply Finset.sum_congr rfl
    intro j _
    rw [PiLp.sub_apply,PiLp.sub_apply]
    ring
  · intro j hj
    rw [mul_right_comm]
    refine (h₁ j hj).transpose.neg.congr ?_
    intro η ξ
    unfold restrictKernel
    split <;> simp
  · intro j hj
    rw [mul_right_comm]
    refine (h₂ j hj).transpose.on_congr ?_
    intro η _ ξ _
    rw [PiLp.sub_apply,PiLp.sub_apply]
    congr 1
    ring

theorem headEmbed_below_limit (hd : 100000000 ≤ d)
    (i : Index (4*d)) (j : HeadIndex) :
    (headEmbed hd j).val < axisLimit i := by
  unfold axisLimit headEmbed
  split
  · exact j.isLt
  · exact lt_of_lt_of_le j.isLt (by omega)

theorem cross_expansion (hi : RowBound hd i Z (axisLimit i) (A^2))
    (hl : RowBound hd l T (axisLimit l) (B^2)) (hA : 0 < A) (hB : 0 < B) :
    AxisExpansion hd i l Z T (crossCoefficient hd i l) A B := by
  by_cases hr : i ∈ range (row hd)
  · obtain ⟨k,hk⟩ := hr
    let F := fun j ξ η => combined hd k j ξ * (system d).rotation η l none
    refine ⟨Finset.Iic (stepHead k),F,?_,?_,?_,?_⟩
    · rw [Fin.card_Iic]
      exact stepHead_lt k
    · intro ξ η
      rw [crossCoefficient,← hk,rowAction_row,← combined_action,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      unfold F
      ring
    · intro j _
      exact SeparatedBound.pair hi hl hA hB turnRate_pos (combined_measurable hd k j)
        (combined_bound hd k j) ((system d).rotation_measurable l none)
        (fun η => rotation_bound _ η _ _)
    · intro j _
      exact SeparatedBound.axis_diff hi hl hA hB turnRate_pos (combined_measurable hd k j)
        (combined_bound hd k j) ((system d).rotation_measurable l none)
        (fun η => rotation_bound _ η _ _) (headEmbed_below_limit hd i j)
        (headEmbed_below_limit hd l j)
  · refine ⟨∅,fun _ _ _ => 0,by simp,?_,by simp,by simp⟩
    intro ξ η
    rw [crossCoefficient,rowAction_other hd _ hr,zero_mul,Finset.sum_empty]


end StrictPolya.Rows
end
end

/-! ## Averaged costs of the two field corrections -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)}
    {Ω Z T : Set (Ambient d)} {A B : ℝ} {P : Ambient d → Ambient d → ℝ}

theorem AxisExpansion.bound (h : AxisExpansion hd i l Z T P A B)
    (hA : 0 < A) (hB : 0 < B) :
    SeparatedBound hd i l (restrictKernel Z T (fun ξ η => (P ξ η:ℂ))) (300*turnRate*A*B) := by
  obtain ⟨J,F,hJ,hP,_,hc⟩ := h
  have ht := turnRate_pos
  have hs := SeparatedBound.sum J (W := fun j =>
    restrictKernel Z T (fun ξ η => (((ξ-η) (headEmbed hd j)*F j ξ η:ℝ):ℂ)))
    (a := fun _ => 6*turnRate*A*B) hc
  refine (hs.congr ?_).mono ?_
  · intro ξ η
    by_cases hz : ξ ∈ Z ∧ η ∈ T
    · simp only [restrictKernel,hz,true_and,ite_true,hP,Complex.ofReal_sum]
    · simp only [restrictKernel,hz,ite_false,Finset.sum_const_zero]
  · rw [Finset.sum_const,nsmul_eq_mul]
    have h' : (J.card:ℝ) ≤ 50 := by exact_mod_cast hJ
    exact (mul_le_mul_of_nonneg_right h' (by positivity :
      0 ≤ 6 * turnRate * A * B)).trans_eq (by ring)

theorem AxisExpansion.smooth (h : AxisExpansion hd i l Z T P A B)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hA : 0 < A) (hB : 0 < B) :
    PairEstimate Ω hd i l Z T smoothTransform P (50*0.0007*turnRate*A*B) := by
  obtain ⟨J,F,hJ,hP,hc,_⟩ := h
  have ht := turnRate_pos
  have hu := PairEstimate.sum (Ω := Ω) (g := smoothTransform) J
    (F := fun j ξ η => (ξ-η) (headEmbed hd j)*F j ξ η)
    (c := fun _ => 0.0007*(turnRate*A*B)) (fun j hj =>
      PairEstimate.coordinate hs hf (hc j hj) (by positivity) (headEmbed hd j))
  refine (hu.congr (fun ξ η => (hP ξ η).symm)).mono ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have h' : (J.card:ℝ) ≤ 50 := by exact_mod_cast hJ
  exact (mul_le_mul_of_nonneg_right h' (by positivity :
    0 ≤ 0.0007*(turnRate*A*B))).trans_eq (by ring)

theorem corrected_smooth (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hil : i ≠ l)
    (hi : RowBound hd i Z (axisLimit i) (A^2)) (hl : RowBound hd l T (axisLimit l) (B^2))
    (hA : 0 < A) (hB : 0 < B) :
    PairEstimate Ω hd i l Z T smoothTransform (correctedCoefficient hd (fields hd) i l)
      (0.0007*turnRate*(28*(stepCount i l:ℝ)+100)*A*B) := by
  have h₀ := rotation_smooth hs hf hil hi hl hA hB
  have h₁ := (cross_expansion hi hl hA hB).smooth hs hf hA hB
  have h₂ := (cross_expansion hl hi hB hA).transpose.smooth hs hf hA hB
  exact (((h₀.sub h₁).sub h₂).congr (fun ξ η => (corrected_eq hd i l ξ η).symm)).mono
    (le_of_eq (by ring))

theorem corrected_rough_bound (hi : RowBound hd i Z (axisLimit i) (A^2))
    (hl : RowBound hd l T (axisLimit l) (B^2)) (hA : 0 < A) (hB : 0 < B) :
    SeparatedBound hd i l (restrictKernel Z T (fun ξ η =>
      (correctedCoefficient hd (fields hd) i l ξ η:ℂ))) ((1+600*turnRate)*A*B) := by
  have h₀ := rotation_cost hi hl hA hB
  have h₁ := (cross_expansion hi hl hA hB).bound hA hB
  have h₂ := (cross_expansion hl hi hB hA).transpose.bound hA hB
  refine (((h₀.on_sub h₁).on_sub h₂).on_congr ?_).mono (le_of_eq (by ring))
  intro ξ _ η _
  rw [corrected_eq,Complex.ofReal_sub,Complex.ofReal_sub]


end StrictPolya.Rows
end
end

/-! ## Costs for the two orientations of an omitted endpoint -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)}
    {Ω Z T : Set (Ambient d)} {A B : ℝ}

theorem turnRate_le_eighteen : turnRate ≤ 18 := by
  unfold turnRate
  rw [div_le_iff₀ (by norm_num)]
  linarith only [Real.pi_lt_d20]

theorem crude_price (hd : 100000000 ≤ d) (i l : Index (4*d)) :
    2*(1+600*turnRate)+0.0007*turnRate*(28*(stepCount i l:ℝ)+100) ≤
      1e5*(stepCount i l:ℝ) := by
  have hs : 1 ≤ (stepCount i l:ℝ) := by exact_mod_cast stepCount_pos hd i l
  nlinarith only [hs,turnRate_le_eighteen,
    mul_le_mul_of_nonneg_right turnRate_le_eighteen (Nat.cast_nonneg (α := ℝ) (stepCount i l))]

theorem crude_pair (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hil : i ≠ l)
    (hi : RowBound hd i Z (axisLimit i) (A^2)) (hl : RowBound hd l T (axisLimit l) (B^2))
    (hA : 0 < A) (hB : 0 < B) :
    PairEstimate Ω hd i l Z T domainFourierIndicator (correctedCoefficient hd (fields hd) i l)
      (1e5*(stepCount i l:ℝ)*A*B) := by
  have hk := turnRate_pos
  have h₁ := PairEstimate.rough hs hf (corrected_rough_bound hi hl hA hB) (by positivity)
  have h₂ := corrected_smooth hs hf hil hi hl hA hB
  exact (h₁.full h₂).mono (le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (crude_price hd i l) hA.le) hB.le))

def outsideSupport (i : Index (4*d)) := support i \ headSupport i

theorem outsideSupport_measurable (i : Index (4*d)) : MeasurableSet (outsideSupport i) :=
  (support_measurableSet i).diff (headSupport_measurable i)

theorem rowBound_support (hd : 100000000 ≤ d) (i : Index (4*d)) :
    RowBound hd i (support i) (axisLimit i) (blockRoot i ^ 2) :=
  (rowBound_all hd i).subset (support_measurableSet i) (subset_univ _)

theorem rowBound_headSupport (hd : 100000000 ≤ d) (i : Index (4*d)) :
    RowBound hd i (headSupport i) (axisLimit i) (blockRoot i ^ 2) :=
  (rowBound_all hd i).subset (headSupport_measurable i) (subset_univ _)

theorem rowBound_outside (hd : 100000000 ≤ d) (i : Index (4*d)) :
    RowBound hd i (outsideSupport i) (axisLimit i) (omittedRoot i ^ 2) :=
  (rowBound_omitted hd i).subset (outsideSupport_measurable i) (sdiff_subset_compl _ _)

theorem cut_left (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d)
    (hil : i ≠ l) :
    PairEstimate Ω hd i l (outsideSupport i) (support l) domainFourierIndicator
      (correctedCoefficient hd (fields hd) i l) (cutPrice i l) :=
  (crude_pair hs hf hil (rowBound_outside hd i) (rowBound_support hd l)
    (omittedRoot_pos hd _) (blockRoot_pos hd _)).mono (cutPrice_le hd _ _)

theorem cut_right (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d)
    (hil : i ≠ l) :
    PairEstimate Ω hd i l (headSupport i) (outsideSupport l) domainFourierIndicator
      (correctedCoefficient hd (fields hd) i l) (cutPrice l i) := by
  refine (crude_pair hs hf hil (rowBound_headSupport hd i) (rowBound_outside hd l)
    (blockRoot_pos hd _) (omittedRoot_pos hd _)).mono ?_
  rw [stepCount_comm,mul_right_comm]
  exact cutPrice_le hd l i


end StrictPolya.Rows
end
end

/-! ## The discarded perturbation has a positive diagonal bound of mean cost 0.00002 H -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Frames Set

variable {d : ℕ} {Ω : Set (Ambient d)} {i l : Index (4*d)}

theorem split_restriction (i l : Index (4*d)) (K : Kernel d) (ξ η : Ambient d) :
    restrictKernel (outsideSupport i) (support l) K ξ η +
      restrictKernel (headSupport i) (outsideSupport l) K ξ η =
    restrictKernel (support i) (support l) K ξ η -
      restrictKernel (headSupport i) (headSupport l) K ξ η := by
  by_cases hi : ξ ∈ support i
  · by_cases hl : η ∈ support l
    · by_cases h : ξ ∈ headSupport i <;> by_cases h' : η ∈ headSupport l <;>
        simp [restrictKernel,outsideSupport,h,h',hi,hl]
    · have h : η ∉ headSupport l := fun h => hl h.1
      simp [restrictKernel,outsideSupport,h,hl]
  · have h : ξ ∉ headSupport i := fun h => hi h.1
    simp [restrictKernel,outsideSupport,h,hi]

theorem discarded_entry_bound (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) (hil : i ≠ l) :
    MeanOrder hd (fun U => place i l
      (pairedFiniteBlockEntry (discarded (rotated_measurable hs U) hd) i l))
      ((cutPrice i l + cutPrice l i)*heatLoss Ω (1/4)) := by
  have h₁ := (cut_left hs hf hd hil).on_support sdiff_subset (Subset.refl _)
  have h₂ := (cut_right hs hf hd hil).on_support inter_subset_left sdiff_subset
  rw [add_mul]
  refine (h₁.add h₂).apply ?_
  intro U
  let : IsFiniteMeasure (volume.restrict (domain U Ω)) := ⟨by
    simpa using finite_domain U hs hf⟩
  refine (discarded_kernel (rotated_measurable hs U) hd i l hil).congr ?_
  intro ξ η
  exact (split_restriction i l _ ξ η).symm

theorem discarded_bound (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) :
    MeanOrder hd (fun U => discarded (rotated_measurable hs U) hd)
      (0.00002*heatLoss Ω (1/4)) := by
  have hh := heatLoss_nonneg Ω (by norm_num : (0:ℝ) ≤ 1/4)
  have h := MeanOrder.offDiagonal (hd := hd)
    (A := fun U => discarded (rotated_measurable hs U) hd)
    (c := fun i l => (cutPrice i l + cutPrice l i)*heatLoss Ω (1/4))
    (fun i => mul_nonneg (add_nonneg (cutPrice_nonneg hd _ _) (cutPrice_nonneg hd _ _)) hh)
    (fun U i => discarded_diagonal _ hd i)
    (fun _ _ hil => discarded_entry_bound hs hf hd hil)
  apply h.mono
  simp_rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (cutPrice_sum_both hd) hh


end StrictPolya.Rows
end
end

/-! ## Summing the prices of the retained ordered blocks -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ}

def retainedColumn (i : Index (4*d)) :=
  (2+0.0007*18*100)*headRoot i +
    (0.0007*18*28)*((rowSteps i:ℝ)*headRoot i) + 2*signedPrice d fieldPrice i

def retainedPrice (i l : Index (4*d)) :=
  retainedColumn i * headRoot l + (2*headRoot i)*signedPrice d fieldPrice l

theorem signedField_nonneg (i : Index (4*d)) : 0 ≤ signedPrice d fieldPrice i := by
  by_cases hi : head i
  · cases i with
    | none => exact False.elim hi
    | some i =>
      rw [signedPrice_head hi]
      exact fieldPrice_nonneg _
  · rw [signedPrice_off hi]

theorem signedField_sum (hd : 100000000 ≤ d) :
    (∑ i, signedPrice d fieldPrice i) ≤ 834 := by
  rw [sum_signedPrice hd]
  linarith only [fieldPrice_sum 1500]

theorem retainedColumn_nonneg (i : Index (4*d)) : 0 ≤ retainedColumn i := by
  have h := headRoot_nonneg i
  have h' := signedField_nonneg i
  unfold retainedColumn
  positivity

theorem retainedColumn_sum (hd : 100000000 ≤ d) :
    (∑ i : Index (4*d), retainedColumn i) ≤ 1900 := by
  unfold retainedColumn
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum]
  linarith only [headRoot_sum hd,headRoot_weighted hd,signedField_sum hd]

theorem retainedPrice_nonneg (i l : Index (4*d)) : 0 ≤ retainedPrice i l :=
  add_nonneg (mul_nonneg (retainedColumn_nonneg i) (headRoot_nonneg l))
    (mul_nonneg (mul_nonneg (by norm_num) (headRoot_nonneg i)) (signedField_nonneg l))

theorem retainedPrice_sum (hd : 100000000 ≤ d) :
    (∑ i : Index (4*d), ∑ l, retainedPrice i l) ≤ 79000 := by
  have hh : 0 ≤ ∑ i : Index (4*d), headRoot i :=
    Finset.sum_nonneg (fun _ _ => headRoot_nonneg _)
  have hf : 0 ≤ ∑ i, signedPrice d fieldPrice i :=
    Finset.sum_nonneg (fun _ _ => signedField_nonneg _)
  unfold retainedPrice
  simp_rw [Finset.sum_add_distrib]
  rw [← Finset.sum_mul_sum,← Finset.sum_mul_sum,← Finset.mul_sum]
  exact (add_le_add (mul_le_mul (retainedColumn_sum hd) (headRoot_sum hd) hh (by norm_num))
    (mul_le_mul (mul_le_mul_of_nonneg_left (headRoot_sum hd) (by norm_num : (0:ℝ) ≤ 2))
      (signedField_sum hd) hf (by norm_num))).trans (by norm_num)

theorem retainedPrice_le {i l : Fin (4*d)} (hi : head (some i)) (hl : head (some l)) :
    2 * blockPrice d (axis i) (axis l) +
      0.0007*turnRate*(28*(stepCount (some i) (some l):ℝ)+100)*
        blockRoot (some i)*blockRoot (some l) ≤ retainedPrice (some i) (some l) := by
  have h : (stepCount (some i) (some l):ℝ) ≤ rowSteps (some i) :=
    Nat.cast_le.mpr (min_le_left _ _)
  have ht : 0.0007*turnRate*(28*(stepCount (some i) (some l):ℝ)+100) ≤
      0.0007*18*(28*(rowSteps (some i):ℝ)+100) :=
    mul_le_mul (mul_le_mul_of_nonneg_left turnRate_le_eighteen (by norm_num))
      (by linarith only [h]) (by positivity) (by norm_num)
  unfold retainedPrice retainedColumn blockPrice
  simp only [blockRoot,hi,hl,ite_true,headRoot_eq hi,headRoot_eq hl,
    signedPrice_head hi,signedPrice_head hl]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ht (rootMass_pos d (axis i)).le) (rootMass_pos d (axis l)).le))
  exact le_of_eq (by ring)


end StrictPolya.Rows
end
end

/-! ## Retained Bound -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Frames Set

variable {d : ℕ} {Ω : Set (Ambient d)} {i l : Index (4*d)}

theorem retained_pair (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) (hil : i ≠ l) :
    MeanKernel hd i l (fun U => retainedKernel (Ω := domain U Ω) hd i l)
      (retainedPrice i l*heatLoss Ω (1/4)) := by
  by_cases hh : head i ∧ head l
  · obtain ⟨hi,hl⟩ := hh
    have hg := corrected_smooth hs hf hil (rowBound_headSupport hd i)
      (rowBound_headSupport hd l) (blockRoot_pos hd i) (blockRoot_pos hd l)
    cases i with
    | none => exact False.elim hi
    | some i =>
      cases l with
      | none => exact False.elim hl
      | some l =>
        have hr := PairEstimate.rough hs hf ((corrected_bound_head hd hi hl).restrict
          (headSupport_measurable (some i)) (headSupport_measurable (some l))) (blockPrice_nonneg _ _ _)
        exact ((hr.full hg).mono (retainedPrice_le hi hl)).on_support inter_subset_left
          inter_subset_left
  · refine (MeanKernel.zero.mono (mul_nonneg (retainedPrice_nonneg _ _)
      (heatLoss_nonneg _ (by norm_num)))).congr ?_
    intro U ξ η
    rw [retainedKernel,restrictKernel,ite_eq_right
      (fun h => hh ⟨h.1.2.2,h.2.2.2⟩)]

theorem retained_bound (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) :
    MeanOrder hd (fun U => retained (rotated_measurable hs U) hd)
      (79000*heatLoss Ω (1/4)) := by
  have hh := heatLoss_nonneg Ω (by norm_num : (0:ℝ) ≤ 1/4)
  refine (MeanOrder.offDiagonal (hd := hd)
    (A := fun U => retained (rotated_measurable hs U) hd)
    (c := fun i l => retainedPrice i l*heatLoss Ω (1/4))
    (fun _ => mul_nonneg (retainedPrice_nonneg _ _) hh)
    (fun _ i => retained_diagonal _ hd i) ?_).mono ?_
  · intro i l hil
    refine (retained_pair hs hf hd hil).apply ?_
    intro U
    let : IsFiniteMeasure (volume.restrict (domain U Ω)) := ⟨by
      simpa using finite_domain U hs hf⟩
    exact retained_kernel _ hd _ _ hil
  · simp_rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (retainedPrice_sum hd) hh

namespace MeanOrder

variable {hd : 100000000 ≤ d} {A B : Frame d → StrictPolya.Random.Big d} {a b : ℝ}

theorem sub (h : MeanOrder hd A a) (k : MeanOrder hd B b) :
    MeanOrder hd (fun U => A U - B U) (a+b) := by
  obtain ⟨f,hf,ha⟩ := h
  obtain ⟨g,hg,hb⟩ := k
  exact ⟨_,hf.add hg,fun U => (ha U).sub (hb U)⟩

theorem ae (h : MeanOrder hd A a) :
    ∃ g, Expected (law d) g a ∧ ∀ᵐ U ∂law d, OrderBound hd (A U) (g U) := by
  obtain ⟨g,hg,ho⟩ := h
  exact ⟨g,hg,ae_of_all _ ho⟩

end MeanOrder


end StrictPolya.Rows
end
end
