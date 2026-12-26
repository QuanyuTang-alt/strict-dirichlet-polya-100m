/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import StrictPolya.Rows.GatePairs
public import StrictPolya.Rows.RampBounds
public import StrictPolya.Rows.TrigCost
import Mathlib.Tactic

/-! # Mismatched gates and the directed layer sums -/

/-! ## Ordinary mass of a two-sided mismatch band -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}
variable {e : ℝ} {j : HeadIndex}

def bandWidth : ℝ := 0.0165

def bandRate : ℝ := 2*0.0165*0.3024

def bandTest (a : ℝ) := (Icc a (a+bandWidth)).indicator (fun _ => (1:ℝ))

def bandBoth (a x : ℝ) := bandTest a x + bandTest a (-x)

theorem bandTest_measurable (a : ℝ) : Measurable (bandTest a) :=
  measurable_const.indicator measurableSet_Icc

theorem bandTest_nonneg (a x : ℝ) : 0 ≤ bandTest a x :=
  indicator_nonneg (fun _ _ => zero_le_one) x

theorem bandBoth_measurable (a : ℝ) : Measurable (bandBoth a) :=
  (bandTest_measurable _).add ((bandTest_measurable _).comp measurable_id.neg)

theorem bandBoth_nonneg (a x : ℝ) : 0 ≤ bandBoth a x :=
  add_nonneg (bandTest_nonneg _ _) (bandTest_nonneg _ _)

theorem bandBoth_ge {x : ℝ} (hx : |x| ∈ Icc a (a+0.0165)) : 1 ≤ bandBoth a x := by
  have he : bandTest a |x| = 1 := indicator_of_mem hx _
  unfold bandBoth
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at he
    exact he.ge.trans (le_add_of_nonneg_right (bandTest_nonneg _ _))
  · rw [abs_of_nonpos h] at he
    exact he.ge.trans (le_add_of_nonneg_left (bandTest_nonneg _ _))

theorem shiftedGauss_band (he : |e| ≤ 0.00025) (ha : 0.795 ≤ a) :
    AxisCost (shiftedGauss 0.72 e) (bandTest a) (0.0165*0.3024) := by
  refine AxisCost.of_density (m:=0.3024) measurableSet_Icc (shiftedGauss_measurable _ _)
    (shiftedGauss_nonneg _ _) ?_ continuous_const.integrableOn_Icc (fun _ _ => zero_le_one) ?_
  · intro x hx
    apply (shiftedGauss_first_le he (by norm_num) (ha.trans hx.1)).trans
    have h := (abs_le.mp (gaussian_local_0_83 (s:=-0.03525) (by norm_num)).1).2
    rw [show (0.795:ℝ)-0.00025 = 0.83 + -0.03525 by norm_num]
    norm_num at h
    linarith only [h]
  · rw [setIntegral_const,Real.volume_real_Icc,add_sub_cancel_left]
    norm_num [bandWidth]

theorem effective_band (hji : j < ownIndex hd hi) (hj : j.val < 50)
    (ha : 0.795 ≤ a) (hδ : ∀ k, |δ k| ≤ 0.00025) :
    AxisCost (effective hd hi δ j) (bandBoth a) bandRate := by
  have h := shiftedGauss_band (hδ j) ha
  have h' := (shiftedGauss_band (e:=(-1)*δ j) (by simpa using hδ j) ha).shifted_signed
    (show |(-1:ℝ)| = 1 by norm_num)
  simp only [neg_one_mul] at h'
  apply ((h.add h').mono (show _ ≤ bandRate by norm_num [bandRate])).smaller
    (effective_measurable hd hi δ j) (effective_nonneg hd hi δ j)
    (effective_axis_first hd hi δ hji hj) (bandBoth_measurable a) (bandBoth_nonneg a)

end StrictPolya.Rows
end
end

/-! ## Separation at a fixed threshold of a gate mismatch -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}
variable {j k : Fin d} {u x : ℝ} {ξ : Ambient d}

def gateLevel (u : ℝ) := 0.8135 - 0.002*u

theorem gateLevel_range (hu : u ∈ Ico (0:ℝ) 1) : gateLevel u ∈ Icc (0.8115:ℝ) 0.8135 := by
  unfold gateLevel
  exact ⟨by linarith only [hu.2],by linarith only [hu.1]⟩

theorem lt_gateScalar (hu : u ∈ Ico (0:ℝ) 1) :
    u < gateScalar x ↔ x < gateLevel u := by
  rw [gateScalar,clipUnit,lt_min_iff,and_iff_right hu.2,lt_max_iff,
    or_iff_right (not_lt.mpr hu.1),lt_div_iff₀ (by norm_num),gateLevel]
  constructor <;> intro h <;> linarith only [h]

theorem gateScalar_le (hu : u ∈ Ico (0:ℝ) 1) :
    gateScalar x ≤ u ↔ gateLevel u ≤ x :=
  not_lt.symm.trans ((not_congr (lt_gateScalar hu)).trans not_lt)

theorem mismatchLeft_band (hk : k < j) (hu : u ∈ Ico (0:ℝ) 1) (ξ : Ambient d) :
    mismatchLeft j k ξ u ^ 2 ≤ bandBoth (gateLevel u-0.0165) (ξ k) := by
  unfold mismatchLeft
  split
  next h =>
    rw [one_pow]
    have h₁ := (gateScalar_le hu).mp h.1
    have h₂ := (lt_gateScalar hu).mp (h.2.trans_le (gate_le hk ξ))
    exact bandBoth_ge ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact bandBoth_nonneg _ _

theorem mismatchRight_band (k : Fin d) (hu : u ∈ Ico (0:ℝ) 1) (ξ : Ambient d) :
    mismatchRight k ξ u ^ 2 ≤ bandBoth (gateLevel u) (ξ k) := by
  unfold mismatchRight
  split
  next h =>
    rw [one_pow]
    have h₁ := (gateScalar_le hu).mp h.1
    have h₂ := (lt_gateScalar hu).mp h.2.2
    exact bandBoth_ge ⟨h₁,by linarith only [h₂]⟩
  · rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact bandBoth_nonneg _ _

theorem mismatchLeft_measurable (j k : Fin d) :
    Measurable (Function.uncurry (mismatchLeft j k)) := by
  have hx : Measurable (fun z : Ambient d × ℝ => |z.1 k|+0.0165) := ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k).abs.measurable.comp
    measurable_fst).add_const 0.0165
  exact Measurable.ite ((measurableSet_le (gateScalar_continuous.measurable.comp hx)
    measurable_snd).inter (measurableSet_lt measurable_snd
      ((gate_continuous j).measurable.comp measurable_fst))) measurable_const measurable_const

theorem mismatchRight_measurable (k : Fin d) :
    Measurable (Function.uncurry (mismatchRight k)) := by
  have hx : Measurable (fun z : Ambient d × ℝ => |z.1 k|) := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k).abs.measurable.comp
    measurable_fst
  exact Measurable.ite ((measurableSet_le (gateScalar_continuous.measurable.comp hx)
    measurable_snd).inter ((measurableSet_lt measurable_snd
      ((gate_continuous k).measurable.comp measurable_fst)).inter
        (measurableSet_lt measurable_snd (gateScalar_continuous.measurable.comp
          (hx.sub_const 0.0165))))) measurable_const measurable_const

end StrictPolya.Rows
end
end

/-! ## The cost of a fixed mismatch axis -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}
variable {k j : HeadIndex}

theorem TensorCost.band (hji : j ≤ ownIndex hd hi) (hj : j.val < 50) (hk : k < j)
    (ha : 0.795 ≤ a) (hm : Measurable p) (hp : ∀ ξ, 0 ≤ p ξ)
    (hle : ∀ ξ, p ξ ≤ bandBoth a (ξ (headEmbed hd k))) :
    TensorCost hd hi (Finset.Iio j) p (bandRate*0.7935^(j.val-1)) := by
  have hk' : k ∈ Finset.Iio j := Finset.mem_Iio.mpr hk
  have hu : TensorCost hd hi {k} p bandRate :=
    single hm hp (bandBoth_measurable a) (bandBoth_nonneg a) (fun ξ _ => hle ξ)
      (fun _ hδ => effective_band (hk.trans_le hji) ((Fin.lt_def.mp hk).trans hj) ha hδ)
  have hv := base hd hi ((Finset.Iio j).erase k)
  have he : (∏ m ∈ (Finset.Iio j).erase k, axisBase d (ownIndex hd hi) m) =
      0.7935^(j.val-1) := by
    calc
      _ = ∏ _m ∈ (Finset.Iio j).erase k, (0.7935:ℝ) := by
        apply Finset.prod_congr rfl
        intro m hm
        have hm' := Finset.mem_Iio.mp (Finset.mem_erase.mp hm).2
        rw [axisBase_prior d (hm'.trans_le hji),missProb,
          ite_eq_left ((Fin.lt_def.mp hm').trans hj)]
      _ = _ := by rw [Finset.prod_const,Finset.card_erase_of_mem hk',Fin.card_Iio]
  have hw := hu.mul hv (by simp)
  rw [he,Finset.singleton_union,Finset.insert_erase hk'] at hw
  simpa only [mul_one] using hw

end StrictPolya.Rows
end
end

/-! ## Charging the first failed coordinate in each mismatch direction -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}
variable {j k : HeadIndex}

theorem LocalPair.layer {P Q : Ambient d → ℝ → ℝ}
    (hm : Measurable (Function.uncurry P)) (hn : Measurable (Function.uncurry Q))
    (hp : ∀ ξ u, P ξ u ^ 2 ≤ 1) (hq : ∀ η u, Q η u ^ 2 ≤ 1)
    (h : ∀ u ∈ Ico (0:ℝ) 1, TensorCost hd hi s (fun ξ => P ξ u ^ 2) a)
    (g : ∀ u ∈ Ico (0:ℝ) 1, TensorCost hd hl s (fun η => Q η u ^ 2) a) :
    LocalPair hd hi hl s (fun ξ η => ∫ u in Icc (0:ℝ) 1, P ξ u * Q η u) a := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have hu {F : Ambient d → ℝ → ℝ} (hf : Measurable (Function.uncurry F))
      (hb : ∀ ξ u, F ξ u ^ 2 ≤ 1) (ξ : Ambient d) :
      IntegrableOn (fun u => F ξ u ^ 2) (Icc 0 1) := by
    have hf' : Measurable (F ξ) := hf.comp (measurable_const.prodMk measurable_id)
    exact Integrable.mono_nonneg (integrableOn_const (C:=(1:ℝ)))
      (hf'.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (hb ξ))
  refine ⟨_,_,Separated.real_integral (μ:=volume.restrict (Icc (0:ℝ) 1))
    (hu hm hp) (hu hn hq) hm hn,?_,?_⟩
  · exact LocalCost.average (P:=fun ξ u => P ξ u ^ 2) (hm.pow_const 2)
      (fun _ _ => sq_nonneg _) hp (fun _ ht => (h _ ht).localCost)
  · exact LocalCost.average (P:=fun η u => Q η u ^ 2) (hn.pow_const 2)
      (fun _ _ => sq_nonneg _) hq (fun _ ht => (g _ ht).localCost)

theorem LocalPair.mismatch_term (hji : j ≤ ownIndex hd hi) (hjl : j ≤ ownIndex hd hl)
    (hj : j.val < 50) (hk : k < j) :
    LocalPair hd hi hl (Finset.Iio j) (mismatchTerm (headEmbed hd j) (headEmbed hd k))
      (bandRate*0.7935^(j.val-1)) := by
  have hm := mismatchLeft_measurable (headEmbed hd j) (headEmbed hd k)
  have hn := mismatchRight_measurable (headEmbed hd k)
  have hp (ξ : Ambient d) (u : ℝ) :
      mismatchLeft (headEmbed hd j) (headEmbed hd k) ξ u ^ 2 ≤ 1 := by
    unfold mismatchLeft
    split <;> norm_num
  have hq (η : Ambient d) (u : ℝ) : mismatchRight (headEmbed hd k) η u ^ 2 ≤ 1 := by
    unfold mismatchRight
    split <;> norm_num
  refine (layer hm hn hp hq ?_ ?_).congr (fun ξ η => (mismatchTerm_integral _ _ ξ η).symm)
  · intro u hu
    exact TensorCost.band hji hj hk
      (a:=gateLevel u-0.0165) (by linarith only [(gateLevel_range hu).1])
      ((hm.comp (measurable_id.prodMk measurable_const)).pow_const 2)
      (fun _ => sq_nonneg _) (mismatchLeft_band hk hu)
  · intro u hu
    exact TensorCost.band hjl hj hk
      (a:=gateLevel u) (by linarith only [(gateLevel_range hu).1])
      ((hn.comp (measurable_id.prodMk measurable_const)).pow_const 2)
      (fun _ => sq_nonneg _) (mismatchRight_band _ hu)

end StrictPolya.Rows
end
end

/-! ## Summing the two directed layers in a gate mismatch -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}
variable {j : HeadIndex}

theorem mismatchUp_heads (hd : 100000000 ≤ d) (j : HeadIndex) (ξ η : Ambient d) :
    (∑ k ∈ Finset.Iio j, mismatchTerm (headEmbed hd j) (headEmbed hd k) ξ η) =
      mismatchUp (headEmbed hd j) ξ η := by
  refine Finset.sum_bij (fun k _ => headEmbed hd k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    exact Finset.mem_Iio.mpr (show k < j from Finset.mem_Iio.mp hk)
  · exact fun _ _ _ _ he => headEmbed_injective hd he
  · intro k hk
    have h : k.val < j.val := Fin.lt_def.mp (Finset.mem_Iio.mp hk)
    exact ⟨⟨k.val,h.trans j.isLt⟩,Finset.mem_Iio.mpr (Fin.lt_def.mpr h),rfl⟩

def mismatchRate (n : ℕ) : ℝ := 2*n*bandRate*0.7935^(n-1)

theorem mismatchRate_nonneg (n : ℕ) : 0 ≤ mismatchRate n := by
  unfold mismatchRate bandRate
  positivity

theorem LocalPair.mismatch_up (hji : j ≤ ownIndex hd hi) (hjl : j ≤ ownIndex hd hl)
    (hj : j.val < 50) :
    LocalPair hd hi hl (Finset.Iio j) (mismatchUp (headEmbed hd j))
      (j.val*(bandRate*0.7935^(j.val-1))) := by
  have h := sum (hd:=hd) (hi:=hi) (hl:=hl)
    (F:=fun k => mismatchTerm (headEmbed hd j) (headEmbed hd k))
    (B:=fun _ => bandRate*0.7935^(j.val-1)) (Finset.Iio j)
    (fun _ hk => mismatch_term hji hjl hj (Finset.mem_Iio.mp hk))
  rw [Finset.sum_const,Fin.card_Iio,nsmul_eq_mul] at h
  exact h.congr (mismatchUp_heads hd j)

theorem LocalPair.mismatch_cost (hji : j ≤ ownIndex hd hi) (hjl : j ≤ ownIndex hd hl)
    (hj : j.val < 50) :
    LocalPair hd hi hl (Finset.Iio j) (mismatch (headEmbed hd j)) (mismatchRate j.val) :=
  ((mismatch_up hji hjl hj).sub (mismatch_up hjl hji hj).flip).mono
    (by unfold mismatchRate; exact le_of_eq (by ring))

end StrictPolya.Rows
end
end
