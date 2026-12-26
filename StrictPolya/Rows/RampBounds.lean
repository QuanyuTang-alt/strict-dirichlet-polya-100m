/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.Fields
public import StrictPolya.Rows.FrameTranslation
public import StrictPolya.Rows.TrigCost
public import StrictPolya.Rows.Unitary
import Mathlib.Tactic

/-! # Lipschitz angular profiles and endpoint trigonometric contractions -/

/-! ## Successive minima and one-sided changes of the gates -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} {ξ η : Ambient d} {j k : Fin d} {a : ℝ}

theorem gateScalar_antitone : Antitone gateScalar := by
  intro x y h
  unfold gateScalar clipUnit
  exact min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub_left h _) (by norm_num)))

theorem le_gate_iff :
    a ≤ gate k ξ ↔ a ≤ 1 ∧ ∀ i < k, a ≤ gateScalar |ξ i| := by
  refine ⟨fun h => ⟨h.trans (gate_bounds _ _).2,fun i hi => h.trans (gate_le hi ξ)⟩,?_⟩
  rintro ⟨h₁,h⟩
  rw [gate,Finset.inf'_apply]
  apply Finset.le_inf'
  intro i _
  cases i with
  | none => exact h₁
  | some i =>
    rw [gateEntry]
    split
    · exact h i ‹_›
    · exact h₁

theorem gate_zero {d : ℕ} (ξ : Ambient (d+1)) : gate 0 ξ = 1 := by
  apply le_antisymm (gate_bounds _ _).2
  exact le_gate_iff.mpr ⟨le_rfl,by simp⟩

theorem gate_next {d : ℕ} (i : Fin d) (ξ : Ambient (d+1)) :
    gate i.succ ξ = min (gate i.castSucc ξ) (gateScalar |ξ i.castSucc|) := by
  apply le_antisymm
  · refine le_min (le_gate_iff.mpr ⟨(gate_bounds _ _).2,?_⟩) (gate_le Fin.castSucc_lt_succ ξ)
    intro j hj
    exact gate_le (hj.trans Fin.castSucc_lt_succ) ξ
  · refine le_gate_iff.mpr ⟨(min_le_left _ _).trans (gate_bounds _ _).2,?_⟩
    intro j hj
    rcases lt_or_eq_of_le (show j ≤ i.castSucc by simpa [Fin.lt_def,Fin.le_def] using hj) with h|rfl
    · exact (min_le_left _ _).trans (gate_le h ξ)
    · exact min_le_right _ _

theorem first_failure (k : Fin d) (η : Ambient d) (ha : a ≤ 1) :
    (∑ j ∈ Finset.Iio k, max 0 (min a (gate j η) - gateScalar |η j|)) =
      max 0 (a - gate k η) := by
  cases d with
  | zero => exact Fin.elim0 k
  | succ d =>
    induction k using Fin.induction with
    | zero =>
      have h : Finset.Iio (0 : Fin (d+1)) = ∅ := by ext; simp
      simp [h,gate_zero,sub_nonpos.mpr ha]
    | succ i ih =>
      have h : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
        ext j
        simp only [Finset.mem_Iio,Finset.mem_insert,Fin.lt_def,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
        omega
      rw [h,Finset.sum_insert (by simp),ih,gate_next]
      rcases le_total (gate i.castSucc η) (gateScalar |η i.castSucc|) with h|h
      · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans h)),zero_add]
      · rw [min_eq_right h]
        rcases le_total a (gate i.castSucc η) with ht|ht
        · rw [min_eq_left ht,max_eq_left (sub_nonpos.mpr ht),add_zero]
        · rw [min_eq_right ht,max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr ht),
            max_eq_right (sub_nonneg.mpr (h.trans ht))]
          ring

/-- The threshold cut removes a term when an earlier coordinate at the opposite endpoint
    cannot witness a failure of the gate. -/
def gateFailure (k : Fin d) (ξ : Ambient d) : ℝ :=
  if ∀ j < k, |ξ j| ≤ 0.795 then 0 else 1

def gateClear (k : Fin d) (ξ : Ambient d) : ℝ :=
  if ∀ j < k, |ξ j| ≤ 0.83 then 1 else 0

def GateClose (k : Fin d) (ξ η : Ambient d) : Prop :=
  ∀ j < k, |ξ j - η j| ≤ 0.0165

theorem GateClose.symm (h : GateClose k ξ η) : GateClose k η ξ := by
  intro j hj
  rw [abs_sub_comm]
  exact h j hj

theorem GateClose.failure (h : GateClose k ξ η) :
    (1-gate k ξ) * gateFailure k η = 1-gate k ξ := by
  unfold gateFailure
  split
  · rename_i he
    have ht : gate k ξ = 1 := gate_one (fun j hj => by
      linarith only [abs_sub_abs_le_abs_sub (ξ j) (η j),he j hj,h j hj])
    simp [ht]
  · ring

theorem GateClose.clear (h : GateClose k ξ η) :
    gate k ξ * gateClear k η = gate k ξ := by
  rcases (gate_bounds k ξ).1.eq_or_lt with ht|ht
  · simp [← ht]
  · have he : ∀ j < k, |η j| ≤ 0.83 := fun j hj => by
      linarith only [abs_sub_abs_le_abs_sub (η j) (ξ j),h.symm j hj,gate_pos.mp ht j hj]
    rw [gateClear,ite_eq_left he,mul_one]

end StrictPolya.Rows
end
end

/-! ## The signed gate mismatch and its exact range of heights -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} {ξ η : Ambient d} {j k : Fin d}

def mismatchLow (j : Fin d) (ξ η : Ambient d) : ℝ :=
  max (gateScalar (|ξ j|+0.0165)) (gateScalar |η j|)

def mismatchHigh (k j : Fin d) (ξ η : Ambient d) : ℝ :=
  min (min (gate k ξ) (gate j η)) (gateScalar (|η j|-0.0165))

def mismatchTerm (k j : Fin d) (ξ η : Ambient d) : ℝ :=
  max 0 (mismatchHigh k j ξ η - mismatchLow j ξ η)

def mismatchUp (k : Fin d) (ξ η : Ambient d) : ℝ :=
  ∑ j ∈ Finset.Iio k, mismatchTerm k j ξ η

def mismatch (k : Fin d) (ξ η : Ambient d) : ℝ :=
  mismatchUp k ξ η - mismatchUp k η ξ

theorem mismatchUp_nonneg (k : Fin d) (ξ η : Ambient d) : 0 ≤ mismatchUp k ξ η :=
  Finset.sum_nonneg (fun _ _ => le_max_left _ _)

theorem mismatchUp_le (k : Fin d) (ξ η : Ambient d) :
    mismatchUp k ξ η ≤ max 0 (gate k ξ - gate k η) := by
  rw [← first_failure k η (gate_bounds k ξ).2]
  apply Finset.sum_le_sum
  intro j _
  exact max_le_max le_rfl (sub_le_sub (min_le_left _ _) (le_max_right _ _))

theorem mismatch_bound (k : Fin d) (ξ η : Ambient d) : |mismatch k ξ η| ≤ 1 := by
  apply abs_sub_le_iff.mpr
  have h (x y : Ambient d) : mismatchUp k x y - mismatchUp k y x ≤ 1 := by
    apply (sub_le_self _ (mismatchUp_nonneg _ _ _)).trans
    apply (mismatchUp_le _ _ _).trans
    exact max_le zero_le_one ((sub_le_self _ (gate_bounds k y).1).trans (gate_bounds k x).2)
  exact ⟨h ξ η,h η ξ⟩

theorem GateClose.mismatchUp_eq (h : GateClose k ξ η) :
    mismatchUp k ξ η = max 0 (gate k ξ - gate k η) := by
  rw [← first_failure k η (gate_bounds k ξ).2]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_Iio.mp hj
  have h₁ : gateScalar (|ξ j|+0.0165) ≤ gateScalar |η j| := gateScalar_antitone (by
    linarith only [abs_sub_abs_le_abs_sub (η j) (ξ j),h.symm j hj'])
  have h₂ : gate k ξ ≤ gateScalar (|η j|-0.0165) := (gate_le hj' ξ).trans
    (gateScalar_antitone (by linarith only [abs_sub_abs_le_abs_sub (η j) (ξ j),h.symm j hj']))
  rw [mismatchTerm,mismatchHigh,mismatchLow,max_eq_right h₁,
    min_eq_left ((min_le_left _ _).trans h₂)]

theorem GateClose.mismatch_eq (h : GateClose k ξ η) :
    mismatch k ξ η = gate k ξ - gate k η := by
  rw [mismatch,h.mismatchUp_eq,h.symm.mismatchUp_eq]
  rcases le_total (gate k ξ) (gate k η) with he|he
  · rw [max_eq_left (sub_nonpos.mpr he),max_eq_right (sub_nonneg.mpr he)]
    ring
  · rw [max_eq_left (sub_nonpos.mpr he),max_eq_right (sub_nonneg.mpr he)]
    ring

theorem mismatch_continuous (k : Fin d) :
    Continuous (Function.uncurry (mismatch k)) := by
  have h (k : Fin d) : Continuous (gate k) := gate_continuous _
  have h' : Continuous gateScalar := gateScalar_continuous
  simp only [Function.uncurry_def,mismatch,mismatchUp,mismatchTerm,mismatchHigh,mismatchLow]
  fun_prop

open Set

def mismatchLeft (k j : Fin d) (ξ : Ambient d) (t : ℝ) : ℝ :=
  if gateScalar (|ξ j|+0.0165) ≤ t ∧ t < gate k ξ then 1 else 0

def mismatchRight (j : Fin d) (η : Ambient d) (t : ℝ) : ℝ :=
  if gateScalar |η j| ≤ t ∧ t < gate j η ∧ t < gateScalar (|η j|-0.0165) then 1 else 0

theorem mismatchTerm_integral (k j : Fin d) (ξ η : Ambient d) :
    mismatchTerm k j ξ η =
      ∫ t in Icc (0:ℝ) 1, mismatchLeft k j ξ t * mismatchRight j η t := by
  let s := Ico (mismatchLow j ξ η) (mismatchHigh k j ξ η)
  have hs : s ⊆ Icc (0:ℝ) 1 := by
    intro t ht
    exact ⟨((gateScalar_bounds _).1.trans (le_max_left _ _)).trans ht.1,
      ht.2.le.trans ((min_le_right _ _).trans (gateScalar_bounds _).2)⟩
  have he (t : ℝ) : mismatchLeft k j ξ t * mismatchRight j η t =
      s.indicator (1 : ℝ → ℝ) t := by
    simp only [mismatchLeft,mismatchRight,s,Set.indicator,Ico,mem_ofPred_eq,mismatchLow,
      mismatchHigh,max_le_iff,lt_min_iff,Pi.one_apply]
    split_ifs <;> simp_all only [one_mul,zero_mul,one_ne_zero,zero_ne_one] <;> tauto
  simp_rw [he]
  rw [integral_indicator_one measurableSet_Ico,Measure.real,Measure.restrict_apply measurableSet_Ico,
    inter_eq_self_of_subset_left hs,← Measure.real,Real.volume_real_Ico]
  exact max_comm _ _

end StrictPolya.Rows
end
end

/-! ## Angular pieces with their filter orders and transferred gates -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real

variable {d : ℕ} {k : Fin d} {ξ η : Ambient d} {x y : ℝ}

/-- The adjusted value before the order-one Fourier filter, at a longer crossing. -/
def longSine (s t a u v : ℝ) : ℝ :=
  turnRate*s*((1-a)*u*sinc (turnRate*s) + a*(sinc (turnRate*s)-cos (turnRate*s))) -
    turnRate*t*a*v*cos (turnRate*s)

theorem longSine_exact (s t a u v : ℝ) (hu : (1-a)*u = 1-a) (hv : a*v = a) :
    longSine s t a u v = sin (turnRate*s) - turnRate*(s+t)*a*cos (turnRate*s) := by
  rw [longSine,hu,mul_assoc (turnRate*t) a v,hv,sin_sinc]
  ring

theorem longSine_low (h : GateClose k ξ η) (hz : Zone.lowLong.Hit x y) :
    longSine x (-y) (gate k ξ) (gateFailure k η) (gateClear k η) =
      sineLaw x y (gate k ξ) (gate k η) := by
  have hx : x ∈ Set.Icc (0:ℝ) 0.09 := ⟨hz.1.1,hz.1.2.trans (by norm_num)⟩
  rw [longSine_exact _ _ _ _ _ h.failure h.clear,sineLaw,ramp_zero hz.2.2.le,ramp_middle hx,
    sin_zero,cos_zero,sub_zero]
  ring

theorem longSine_high (h : GateClose k ξ η) (hz : Zone.highLong.Hit x y) :
    longSine (0.09-y) (x-0.09) (gate k η) (gateFailure k ξ) (gateClear k ξ) =
      sineLaw x y (gate k ξ) (gate k η) := by
  have hy : 0.09-y ∈ Set.Icc (0:ℝ) 0.09 := ⟨sub_nonneg.mpr hz.2.2,
    sub_le_self _ (le_trans (by norm_num : (0:ℝ) ≤ 0.07525) hz.2.1)⟩
  rw [longSine_exact _ _ _ _ _ h.symm.failure h.symm.clear,sineLaw,ramp_full hz.1.1.le,
    cos_pi_div_two,sin_pi_div_two,← ramp_middle hy,ramp_flip,cos_pi_div_two_sub]
  ring

namespace Zone

/-- The parameter `both` indicates a lower transition with both outputs among the
    first fifty axes. In this case the gates are evaluated without indicators. -/
def sinePart (z : Zone) (both : Bool) (k : Fin d) (x y a b : ℝ) (ξ η : Ambient d) : ℝ :=
  let t := triangleFilter shortRadius (x-y)
  let p := turnRate*(x-y)
  if both then
    match z with
    | square =>
        (sin p - p*cos p) * t^3 + p *
          ((1-a)*gateFailure k η*cos (ramp x)*cos (ramp y) +
           (1-b)*gateFailure k ξ*sin (ramp x)*sin (ramp y)) * t
    | lowLong => longSine x (-y) a (gateFailure k η) (gateClear k η) * t
    | highLong => longSine (0.09-y) (x-0.09) b (gateFailure k ξ) (gateClear k ξ) * t
    | _ => sineLaw x y a b * t
  else sineLaw x y a b * t

def cosinePart (z : Zone) (both : Bool) (k : Fin d) (x y a b : ℝ) (ξ η : Ambient d) : ℝ :=
  let t := triangleFilter shortRadius (x-y)
  let p := turnRate*(x-y)
  match z with
  | square =>
      if both then
        ((cos p - 1) + p*a*sin p) * t^2 + p*mismatch k ξ η*cos (ramp x)*sin (ramp y)*t
      else
        (cos (ramp x-ramp y)-1) * t^2 +
          p*(a*sin (ramp x)*cos (ramp y) - b*cos (ramp x)*sin (ramp y))*t
  | _ => cosineLaw x y a b * t^2

theorem sinePart_exact (z : Zone) (both : Bool) (a b : ℝ)
    (hg : both = true → a = gate k ξ ∧ b = gate k η)
    (h : GateClose k ξ η) (hz : z.Hit x y) (hv : |x-y| ≤ shortRadius) :
    z.sinePart both k x y a b ξ η = sineLaw x y a b := by
  have ht := triangleFilter_one shortRadius_pos hv
  cases both with
  | false => simp [sinePart,ht]
  | true =>
    obtain ⟨rfl,rfl⟩ := hg rfl
    cases z <;> simp only [sinePart,ite_true,ht,one_pow,mul_one]
    · rw [h.failure,h.symm.failure,← phase_eq x y hz.1 hz.2,cos_sub,sineLaw,
        ← phase_eq x y hz.1 hz.2]
      ring
    · exact longSine_low h hz
    · exact longSine_high h hz

theorem cosinePart_exact (z : Zone) (both : Bool) (a b : ℝ)
    (hg : both = true → a = gate k ξ ∧ b = gate k η)
    (h : GateClose k ξ η) (hz : z.Hit x y) (hv : |x-y| ≤ shortRadius) :
    z.cosinePart both k x y a b ξ η = cosineLaw x y a b := by
  have ht := triangleFilter_one shortRadius_pos hv
  cases z <;> simp only [cosinePart,ht,one_pow,mul_one]
  split
  · obtain ⟨rfl,rfl⟩ := hg ‹_›
    rw [h.mismatch_eq,← phase_eq x y hz.1 hz.2,sin_sub,cosineLaw,← phase_eq x y hz.1 hz.2]
    ring
  · rfl

def collect (x y : ℝ) (f : Zone → ℝ) : ℝ :=
  ∑ z, if z.Hit x y then f z else 0

theorem collect_at {z : Zone} (h : z.Hit x y) (f : Zone → ℝ) :
    collect x y f = f z := by
  rw [collect,Finset.sum_eq_single z,ite_eq_left h]
  · intro b _ hb
    exact ite_eq_right (fun h' => hb (h'.unique h))
  · simp

theorem collect_zero (h : ¬ ∃ z : Zone, z.Hit x y) (f : Zone → ℝ) :
    collect x y f = 0 :=
  Finset.sum_eq_zero (fun z _ => ite_eq_right (fun h' => h ⟨z,h'⟩))

end Zone

def filteredSine (both : Bool) (k : Fin d) (x y a b : ℝ) (ξ η : Ambient d) : ℝ :=
  Zone.collect x y (fun z => z.sinePart both k x y a b ξ η)

def filteredCosine (both : Bool) (k : Fin d) (x y a b : ℝ) (ξ η : Ambient d) : ℝ :=
  Zone.collect x y (fun z => z.cosinePart both k x y a b ξ η)

theorem filteredSine_exact (both : Bool) (a b : ℝ)
    (hg : both = true → a = gate k ξ ∧ b = gate k η)
    (h : GateClose k ξ η) (hv : |x-y| ≤ shortRadius)
    (hx : a ≠ 0 → -0.000001 ≤ x) (hy : b ≠ 0 → y ≤ 0.090001) :
    filteredSine both k x y a b ξ η = sineLaw x y a b := by
  unfold filteredSine
  by_cases he : ∃ z : Zone, z.Hit x y
  · obtain ⟨z,hz⟩ := he
    rw [Zone.collect_at hz]
    exact z.sinePart_exact both a b hg h hz hv
  · rw [Zone.collect_zero he]
    exact ((Zone.sine_covers a b (hv.trans (by norm_num [shortRadius])) hx hy).resolve_left he).symm

theorem filteredCosine_exact (both : Bool) (a b : ℝ)
    (hg : both = true → a = gate k ξ ∧ b = gate k η)
    (h : GateClose k ξ η) (hv : |x-y| ≤ shortRadius) :
    filteredCosine both k x y a b ξ η = cosineLaw x y a b := by
  unfold filteredCosine
  by_cases he : ∃ z : Zone, z.Hit x y
  · obtain ⟨z,hz⟩ := he
    rw [Zone.collect_at hz]
    exact z.cosinePart_exact both a b hg h hz hv
  · rw [Zone.collect_zero he]
    exact ((Zone.cosine_covers a b (hv.trans (by norm_num [shortRadius]))).resolve_left he).symm

end StrictPolya.Rows
end
end

/-! ## Agreement of each short angular coefficient through the relevant prefix -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} {i j l : Fin (4*d)} {ξ η : Ambient d}

def Near (l : Fin (4*d)) (ξ η : Ambient d) : Prop :=
  ∀ k ≤ axis l, |ξ k - η k| ≤ 0.0165

def Short (l : Fin (4*d)) (ξ η : Ambient d) : Prop :=
  ∀ k ≤ axis l, |ξ k - η k| ≤ shortRadius

theorem Short.near (h : Short l ξ η) : Near l ξ η :=
  fun k hk => (h k hk).trans (by norm_num [shortRadius])

theorem Near.symm (h : Near l ξ η) : Near l η ξ := by
  intro k hk
  rw [abs_sub_comm]
  exact h k hk

theorem Short.symm (h : Short l ξ η) : Short l η ξ := by
  intro k hk
  rw [abs_sub_comm]
  exact h k hk

theorem axis_first_mono (hl : firstList l = true) (hil : i ≤ l) : axis i ≤ axis l := by
  rw [Fin.le_def,axes_per_list i (firstList_mono hl hil),axes_per_list l hl]
  exact Nat.div_le_div_right hil

theorem Near.narrow (h : Near l ξ η) (hl : firstList l = true) : Narrow l ξ η := by
  intro j hj
  rw [abs_signedCoord]
  exact h _ (axis_first_mono hl hj)

theorem Near.gateClose (h : Near l ξ η) (hl : firstList l = true) (hjl : j ≤ l) :
    GateClose (axis j) ξ η :=
  fun _ hk => h _ (hk.le.trans (axis_first_mono hl hjl))

theorem Short.coord (h : Short l ξ η) (hl : firstList l = true) (hjl : j ≤ l) :
    |signedCoord j ξ - signedCoord j η| ≤ shortRadius := by
  rw [← signedCoord_sub,abs_signedCoord]
  exact h _ (axis_first_mono hl hjl)

def shortSine (i l : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  filteredSine (decide (l.val < 100)) (axis i) (signedCoord i ξ-lowStart i)
    (signedCoord i η-lowStart i) (headGate i i ξ) (headGate i l η) ξ η -
  filteredSine false (axis i) (signedCoord i ξ-2.309999)
    (signedCoord i η-2.309999) 0 0 ξ η

def shortCosine (j i l : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  filteredCosine (decide (l.val < 100)) (axis j) (signedCoord j ξ-lowStart j)
    (signedCoord j η-lowStart j) (headGate j i ξ) (headGate j l η) ξ η +
  filteredCosine false (axis j) (signedCoord j ξ-2.309999)
    (signedCoord j η-2.309999) 0 0 ξ η

theorem missing_high (h : signedCoord j ξ ≤ 1.6) :
    ¬∃ z : Zone, z.Hit (signedCoord j ξ-2.309999) (signedCoord j η-2.309999) := by
  rintro ⟨z,hz⟩
  linarith only [hz.range.1.1,h]

theorem missing_low (h : 1.4 ≤ signedCoord j ξ) :
    ¬∃ z : Zone, z.Hit (signedCoord j ξ-lowStart j) (signedCoord j η-lowStart j) := by
  rintro ⟨z,hz⟩
  have ht := hz.range.1.2
  unfold lowStart at ht
  linarith only [ht,h,(lowerEdge_bounds (axis j)).2]

theorem shortSine_eq (hd : 100000000 ≤ d) (hil : i < l) (hl : firstList l = true)
    (hx : ξ ∈ support (some i)) (hy : η ∈ support (some l))
    (h : Near l ξ η) (hv : |signedCoord i ξ - signedCoord i η| ≤ shortRadius) :
    shortSine i l ξ η = sineEntry i l ξ η := by
  have hg := h.gateClose hl hil.le
  unfold shortSine
  rcases (h.narrow hl).split hil hy with ⟨hx',hy'⟩|⟨hx',hy'⟩
  · unfold missEdge at hy'
    rw [sine_low hd hil hx hy hx' (by linarith only [hy',(lowerEdge_bounds (axis i)).2])]
    have hz : filteredSine false (axis i) (signedCoord i ξ-2.309999)
        (signedCoord i η-2.309999) 0 0 ξ η = 0 := Zone.collect_zero (missing_high hx') _
    rw [hz,sub_zero]
    apply filteredSine_exact _ _ _ _ hg
    · simpa only [sub_sub_sub_cancel_right] using hv
    · intro _
      unfold lowStart
      linarith only [(support_signedCoord i ξ hx).1]
    · intro _
      unfold lowStart
      linarith only [hy']
    · intro he
      have ha := of_decide_eq_true he
      simp only [headGate,ite_eq_left ha,ite_eq_left (show i.val < 100 from Nat.lt_trans hil ha),and_self]
  · rw [sine_high (firstList_mono hl hil.le) hx' (by linarith only [hy'])]
    have hz : filteredSine (decide (l.val < 100)) (axis i) (signedCoord i ξ-lowStart i)
        (signedCoord i η-lowStart i) (headGate i i ξ) (headGate i l η) ξ η = 0 :=
      Zone.collect_zero (missing_low hx') _
    rw [hz,zero_sub]
    exact congrArg Neg.neg (filteredSine_exact false 0 0 (by simp) hg
      (by rwa [sub_sub_sub_cancel_right]) (by simp) (by simp))

theorem shortCosine_eq (hd : 100000000 ≤ d) (hji : j < i) (hil : i < l) (hl : firstList l = true)
    (hx : ξ ∈ support (some i)) (hy : η ∈ support (some l))
    (h : Near l ξ η) (hv : |signedCoord j ξ - signedCoord j η| ≤ shortRadius) :
    shortCosine j i l ξ η = cosineEntry j i l ξ η := by
  have hg := h.gateClose hl (hji.trans hil).le
  unfold shortCosine
  rcases (h.narrow hl).split (hji.trans hil) hy with ⟨hx',hy'⟩|⟨hx',hy'⟩
  · unfold missEdge at hy'
    rw [cosine_low hd hji hil hx hy hx' (by linarith only [hy',(lowerEdge_bounds (axis j)).2])]
    have hz : filteredCosine false (axis j) (signedCoord j ξ-2.309999)
        (signedCoord j η-2.309999) 0 0 ξ η = 0 := Zone.collect_zero (missing_high hx') _
    rw [hz,add_zero]
    refine filteredCosine_exact _ _ _ ?_ hg (by rwa [sub_sub_sub_cancel_right])
    intro he
    have ha := of_decide_eq_true he
    simp only [headGate,ite_eq_left ha,ite_eq_left (show i.val < 100 from Nat.lt_trans hil ha),and_self]
  · rw [cosine_high (firstList_mono hl (hji.trans hil).le) hx' (by linarith only [hy'])]
    have hz : filteredCosine (decide (l.val < 100)) (axis j) (signedCoord j ξ-lowStart j)
        (signedCoord j η-lowStart j) (headGate j i ξ) (headGate j l η) ξ η = 0 :=
      Zone.collect_zero (missing_low hx') _
    rw [hz,zero_add]
    exact filteredCosine_exact false 0 0 (by simp) hg (by rwa [sub_sub_sub_cancel_right])

end StrictPolya.Rows
end
end

/-! ## Ordered entries of the short operator and exact angular agreement -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} {i j l : Fin (4*d)} {ξ η : Ambient d}

theorem opposite_axis_coord (hi : firstList i = true) (hji : j < i)
    (ha : axis j = axis i) (ξ : Ambient d) :
    signedCoord j ξ = -signedCoord i ξ := by
  have ht := congrArg Fin.val ha
  rw [axes_per_list j (firstList_mono hi hji.le),axes_per_list i hi] at ht
  have hs : sign j = - sign i := by
    unfold sign
    split_ifs <;> norm_num <;> omega
  rw [signedCoord,signedCoord,hs,ha,neg_mul]

theorem cosineEntry_opposite (hd : 100000000 ≤ d) (hji : j < i)
    (hil : i < l) (hl : firstList l = true) (ha : axis j = axis i)
    (hx : ξ ∈ support (some i)) (hy : η ∈ support (some l)) (h : Narrow l ξ η) :
    cosineEntry j i l ξ η = 0 := by
  have hx' : signedCoord j ξ ≤ -0.58 := by
    rw [opposite_axis_coord (firstList_mono hl hil.le) hji ha]
    linarith only [(support_signedCoord i ξ hx).1,(lowerEdge_bounds (axis i)).1]
  have hy' : signedCoord j η ≤ -0.56 := by
    linarith only [hx',(abs_le.mp (h.coord (hji.trans hil).le)).1]
  have ha' : 0.58 ≤ lowStart j := by
    unfold lowStart
    linarith only [(lowerEdge_bounds (axis j)).1]
  rw [cosine_low hd hji hil hx hy (by linarith only [hx']) (by linarith only [hy']),
    cosineLaw,ramp_zero (by linarith only [ha',hx']),ramp_zero (by linarith only [ha',hy'])]
  simp

def shortOrdered (i l : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  if axis i < axis l then
    shortSine i l ξ η * sineChannel i l ξ η +
      ∑ j with j < i ∧ axis j < axis i, shortCosine j i l ξ η * cosineChannel j i l ξ η
  else 0

theorem shortOrdered_eq (hd : 100000000 ≤ d) (hil : i < l) (hl : firstList l = true)
    (hx : ξ ∈ support (some i)) (hy : η ∈ support (some l)) (h : Short l ξ η) :
    shortOrdered i l ξ η =
      correctedCoefficient hd (fields hd) (some i) (some l) ξ η := by
  have hv := h.near.narrow hl
  rw [shortOrdered,ite_eq_left (narrow_outputs hv hil hl hx hy),correctedCoefficient_ordered hd hil hv,
    shortSine_eq hd hil hl hx hy h.near (h.coord hl hil.le),sineChannel_eq hil hl hv]
  congr 1
  rw [Finset.sum_filter,Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hji : j < i
  · rw [ite_eq_left hji]
    rcases (axis_first_mono (firstList_mono hl hil.le) hji.le).lt_or_eq with ha|ha
    · rw [ite_eq_left (And.intro hji ha),shortCosine_eq hd hji hil hl hx hy h.near
        (h.coord hl (hji.trans hil).le),cosineChannel_eq hji hil hl hv]
    · rw [ite_eq_right (fun h' => h'.2.ne ha),cosineEntry_opposite hd hji hil hl ha hx hy hv,
        zero_mul]
  · rw [ite_eq_right hji,ite_eq_right (fun h' => hji h'.1)]

theorem rowAction_swap (hd : 100000000 ≤ d) (f : Field d)
    (u : Index (4*d)) (α ξ η : Ambient d) :
    rowAction hd f u α (η-ξ) = -rowAction hd f u α (ξ-η) := by
  simp only [rowAction,fieldAction,signedCoord_sub,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · simp

theorem correctedCoefficient_swap (hd : 100000000 ≤ d) (f : Field d)
    (u v : Index (4*d)) (ξ η : Ambient d) :
    correctedCoefficient hd f v u η ξ = correctedCoefficient hd f u v ξ η := by
  have he : rotationProduct (system d) η ξ v u = rotationProduct (system d) ξ η u v := by
    rw [rotationProduct_apply,rotationProduct_apply]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [correctedCoefficient,correctedCoefficient,he,rowAction_swap hd f v η ξ η,
    rowAction_swap hd f u ξ ξ η]
  ring

/-- Angular coefficient including both output supports, before the common window and symbol. -/
def shortCoefficient (u v : Index (4*d)) (ξ η : Ambient d) : ℝ :=
  if ξ ∈ fullHeadSupport u ∧ η ∈ fullHeadSupport v then
    match u,v with
    | some i,some l => if i < l then shortOrdered i l ξ η
        else if l < i then shortOrdered l i η ξ else 0
    | _,_ => 0
  else 0

theorem shortCoefficient_swap (u v : Index (4*d)) (ξ η : Ambient d) :
    shortCoefficient v u η ξ = shortCoefficient u v ξ η := by
  unfold shortCoefficient
  by_cases he : ξ ∈ fullHeadSupport u ∧ η ∈ fullHeadSupport v
  · rw [ite_eq_left he,ite_eq_left he.symm]
    cases u with
    | none => cases v <;> rfl
    | some i =>
      cases v with
      | none => rfl
      | some l =>
        rcases lt_trichotomy i l with h|h|h
        · simp [h,h.not_gt]
        · simp [h]
        · simp [h,h.not_gt]
  · rw [ite_eq_right he,ite_eq_right (fun h => he h.symm)]

@[simp] theorem shortCoefficient_same (u : Index (4*d)) (ξ η : Ambient d) :
    shortCoefficient u u ξ η = 0 := by
  cases u <;> simp [shortCoefficient]

theorem shortCoefficient_eq (hd : 100000000 ≤ d) (hil : i < l) (hl : head (some l))
    (hx : ξ ∈ support (some i)) (hy : η ∈ support (some l)) (h : Short l ξ η) :
    shortCoefficient (some i) (some l) ξ η =
      correctedCoefficient hd (fields hd) (some i) (some l) ξ η := by
  have hi : head (some i) := Nat.lt_trans hil hl
  simpa only [shortCoefficient,fullHeadSupport,Set.mem_ofPred_eq,hx,hy,hi,hl,and_self,
    ite_true,ite_eq_left hil] using shortOrdered_eq hd hil (head_first hd hl) hx hy h

end StrictPolya.Rows
end
end

/-! ## Short and residual kernels on the retained window -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ}

theorem domainFourierIndicator_conj (Ω : Set (Ambient d)) (ξ η : Ambient d) :
    conj (domainFourierIndicator Ω (η-ξ)) = domainFourierIndicator Ω (ξ-η) := by
  rw [domainFourierIndicator,domainFourierIndicator,← integral_conj,← neg_sub η ξ]
  simp only [planeWave_neg,starRingEnd_self_apply]

def shortKernel (hd : 100000000 ≤ d) (Ω : Set (Ambient d)) (i l : Index (4*d)) : Kernel d :=
  restrictKernel (headWindow d) (headWindow d)
    (rowKernel Ω (majorant hd) (shortCoefficient i l))

def retainedCoefficient (hd : 100000000 ≤ d) (i l : Index (4*d)) (ξ η : Ambient d) : ℝ :=
  if ξ ∈ fullHeadSupport i ∧ η ∈ fullHeadSupport l ∧ i ≠ l then
    correctedCoefficient hd (fields hd) i l ξ η
  else 0

def residualCoefficient (hd : 100000000 ≤ d) (i l : Index (4*d)) (ξ η : Ambient d) : ℝ :=
  retainedCoefficient hd i l ξ η - shortCoefficient i l ξ η

variable (hd : 100000000 ≤ d) (Ω : Set (Ambient d))

theorem shortKernel_on (i l : Index (4*d)) (ξ η : Ambient d)
    (hx : ξ ∈ headWindow d) (hy : η ∈ headWindow d) :
    shortKernel hd Ω i l ξ η = rowKernel Ω (majorant hd) (shortCoefficient i l) ξ η :=
  ite_eq_left ⟨hx,hy⟩

theorem shortKernel_off (i l : Index (4*d)) (ξ η : Ambient d)
    (h : ¬ (ξ ∈ headSupport i ∧ η ∈ headSupport l)) : shortKernel hd Ω i l ξ η = 0 := by
  unfold shortKernel restrictKernel
  split
  · rename_i hw
    have he : ¬ (ξ ∈ fullHeadSupport i ∧ η ∈ fullHeadSupport l) :=
      fun ht => h ⟨⟨ht.1.1,hw.1,ht.1.2⟩,⟨ht.2.1,hw.2,ht.2.2⟩⟩
    simp only [rowKernel,shortCoefficient,ite_eq_right he,mul_zero,zero_mul,Complex.ofReal_zero]
  · rfl

@[simp] theorem shortKernel_same (i : Index (4*d)) :
    shortKernel hd Ω i i = fun _ _ => 0 := by
  funext ξ η
  simp [shortKernel,restrictKernel,rowKernel]

theorem shortKernel_swap (i l : Index (4*d)) (ξ η : Ambient d) :
    conj (shortKernel hd Ω l i η ξ) = shortKernel hd Ω i l ξ η := by
  unfold shortKernel restrictKernel
  by_cases h : ξ ∈ headWindow d ∧ η ∈ headWindow d
  · rw [ite_eq_left h,ite_eq_left h.symm,rowKernel,rowKernel,map_mul,domainFourierIndicator_conj,
      Complex.conj_ofReal,shortCoefficient_swap]
    congr 2
    ring
  · rw [ite_eq_right h,ite_eq_right (fun h' => h h'.symm),map_zero]

theorem residualKernel_on (i l : Index (4*d)) (ξ η : Ambient d) (hil : i ≠ l)
    (hx : ξ ∈ headWindow d) (hy : η ∈ headWindow d) :
    retainedKernel hd (Ω := Ω) i l ξ η - shortKernel hd Ω i l ξ η =
      rowKernel Ω (majorant hd) (residualCoefficient hd i l) ξ η := by
  rw [shortKernel_on hd Ω i l ξ η hx hy]
  simp only [retainedKernel,restrictKernel,headSupport,Set.mem_inter_iff,Set.mem_ofPred_eq,hx,
    hy,true_and,rowKernel,residualCoefficient,retainedCoefficient,fullHeadSupport,eq_true hil,and_true]
  split <;> push_cast <;> ring

theorem residualCoefficient_swap (i l : Index (4*d)) (ξ η : Ambient d) :
    residualCoefficient hd l i η ξ = residualCoefficient hd i l ξ η := by
  rw [residualCoefficient,residualCoefficient,shortCoefficient_swap,retainedCoefficient,
    retainedCoefficient,correctedCoefficient_swap]
  have he : (η ∈ fullHeadSupport l ∧ ξ ∈ fullHeadSupport i ∧ l ≠ i) ↔
      (ξ ∈ fullHeadSupport i ∧ η ∈ fullHeadSupport l ∧ i ≠ l) := by
    rw [ne_comm (a := l)]
    tauto
  simp only [he]

theorem residualCoefficient_prefix {i l : Fin (4*d)} {ξ η : Ambient d}
    (hil : i < l) (h : Short l ξ η) : residualCoefficient hd (some i) (some l) ξ η = 0 := by
  by_cases he : ξ ∈ fullHeadSupport (some i) ∧ η ∈ fullHeadSupport (some l)
  · rw [residualCoefficient,retainedCoefficient,ite_eq_left ⟨he.1,he.2,by simp [hil.ne]⟩,
      shortCoefficient_eq hd hil he.2.2 he.1.1 he.2.1 h,sub_self]
  · have he' : ¬(ξ ∈ fullHeadSupport (some i) ∧ η ∈ fullHeadSupport (some l) ∧
        (some i : Index (4*d)) ≠ some l) := fun h' => he ⟨h'.1,h'.2.1⟩
    simp only [residualCoefficient,retainedCoefficient,shortCoefficient,ite_eq_right he,
      ite_eq_right he',sub_self]

theorem residualCoefficient_zero (i l : Index (4*d)) (ξ η : Ambient d)
    (h : ∀ j : Fin d, j.val < 1500 → |ξ j - η j| ≤ shortRadius) :
    residualCoefficient hd i l ξ η = 0 := by
  have h' {u : Fin (4*d)} (hu : head (some u)) : Short u ξ η :=
    fun _ hj => h _ (Nat.lt_of_le_of_lt hj (head_axis hd hu))
  by_cases he : ξ ∈ fullHeadSupport i ∧ η ∈ fullHeadSupport l
  · cases i with
    | none => exact False.elim he.1.2
    | some i =>
      cases l with
      | none => exact False.elim he.2.2
      | some l =>
        rcases lt_trichotomy i l with hil|rfl|hil
        · exact residualCoefficient_prefix hd hil (h' he.2.2)
        · simp [residualCoefficient,retainedCoefficient]
        · rw [residualCoefficient_swap]
          exact residualCoefficient_prefix hd hil (h' he.1.2).symm
  · have he' : ¬(ξ ∈ fullHeadSupport i ∧ η ∈ fullHeadSupport l ∧ i ≠ l) :=
      fun h' => he ⟨h'.1,h'.2.1⟩
    simp only [residualCoefficient,retainedCoefficient,shortCoefficient,ite_eq_right he,
      ite_eq_right he',sub_self]

theorem short_agrees (i l : Index (4*d)) (ξ η : Ambient d)
    (h : ∀ j : Fin d, j.val < 1500 → |ξ j - η j| ≤ shortRadius) (hil : i ≠ l) :
    shortKernel hd Ω i l ξ η = retainedKernel hd (Ω := Ω) i l ξ η := by
  by_cases he : ξ ∈ headSupport i ∧ η ∈ headSupport l
  · apply Eq.symm
    apply sub_eq_zero.mp
    rw [residualKernel_on hd Ω i l ξ η hil he.1.2.1 he.2.2.1,rowKernel,
      residualCoefficient_zero hd i l ξ η h,mul_zero,zero_mul,Complex.ofReal_zero,zero_mul]
  · rw [shortKernel_off hd Ω i l ξ η he,retainedKernel,restrictKernel,ite_eq_right he]

end StrictPolya.Rows
end
end

/-! ## Joint measurability of the short coefficients -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000


open Real

variable {d : ℕ}

theorem gateFailure_measurable (k : Fin d) : Measurable (gateFailure k) := by
  apply Measurable.ite _ measurable_const measurable_const
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (PiLp.continuous_apply 2 _ i).abs.measurable measurable_const

theorem gateClear_measurable (k : Fin d) : Measurable (gateClear k) := by
  apply Measurable.ite _ measurable_const measurable_const
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (PiLp.continuous_apply 2 _ i).abs.measurable measurable_const

theorem headGate_measurable (j i : Fin (4*d)) : Measurable (headGate j i) := by
  unfold headGate
  by_cases h : i.val < 100
  · simpa only [ite_eq_left h] using (gate_continuous (axis j)).measurable
  · simp only [ite_eq_right h]
    exact measurable_const

section
variable {x y a b : Ambient d → ℝ} (hx : Measurable x) (hy : Measurable y)
  (ha : Measurable a) (hb : Measurable b)

include hx hy ha hb in
theorem filteredSine_measurable (both : Bool) (k : Fin d) :
    Measurable (fun p : Ambient d × Ambient d =>
      filteredSine both k (x p.1) (y p.2) (a p.1) (b p.2) p.1 p.2) := by
  have hm := gateFailure_measurable k
  have hn := gateClear_measurable k
  have ht := triangleFilter_measurable shortRadius
  have hr := ramp_continuous.measurable
  simp only [filteredSine,Zone.collect]
  apply Finset.measurable_fun_sum
  intro z _
  apply Measurable.ite (z.hit_measurable (hx.comp measurable_fst) (hy.comp measurable_snd)) _
    measurable_const
  cases both
  · simp only [Zone.sinePart,Bool.false_eq_true,ite_false,sineLaw]
    fun_prop
  · cases z <;> simp only [Zone.sinePart,ite_true,sineLaw,longSine] <;> fun_prop

include hx hy ha hb in
theorem filteredCosine_measurable (both : Bool) (k : Fin d) :
    Measurable (fun p : Ambient d × Ambient d =>
      filteredCosine both k (x p.1) (y p.2) (a p.1) (b p.2) p.1 p.2) := by
  have hm : Measurable fun p : Ambient d × Ambient d => mismatch k p.1 p.2 :=
    (mismatch_continuous k).measurable
  have ht := triangleFilter_measurable shortRadius
  have hr := ramp_continuous.measurable
  simp only [filteredCosine,Zone.collect]
  apply Finset.measurable_fun_sum
  intro z _
  apply Measurable.ite (z.hit_measurable (hx.comp measurable_fst) (hy.comp measurable_snd)) _
    measurable_const
  cases z with
  | square =>
    cases both <;> simp [Zone.cosinePart] <;> fun_prop
  | _ => simp only [Zone.cosinePart,cosineLaw]; fun_prop

end

theorem shortSine_measurable (i l : Fin (4*d)) :
    Measurable (Function.uncurry (shortSine i l)) :=
  (filteredSine_measurable ((signedCoord_measurable i).sub_const _)
    ((signedCoord_measurable i).sub_const _) (headGate_measurable i i)
      (headGate_measurable i l) _ _).sub
    (filteredSine_measurable ((signedCoord_measurable i).sub_const _)
      ((signedCoord_measurable i).sub_const _) measurable_const measurable_const _ _)

theorem shortCosine_measurable (j i l : Fin (4*d)) :
    Measurable (Function.uncurry (shortCosine j i l)) :=
  (filteredCosine_measurable ((signedCoord_measurable j).sub_const _)
    ((signedCoord_measurable j).sub_const _) (headGate_measurable j i)
      (headGate_measurable j l) _ _).add
    (filteredCosine_measurable ((signedCoord_measurable j).sub_const _)
      ((signedCoord_measurable j).sub_const _) measurable_const measurable_const _ _)

theorem shortOrdered_measurable (i l : Fin (4*d)) :
    Measurable (Function.uncurry (shortOrdered i l)) := by
  by_cases h : axis i < axis l
  · simp only [Function.uncurry_def,shortOrdered,ite_eq_left h]
    refine ((shortSine_measurable i l).mul (sineChannel_continuous i l).measurable).add ?_
    exact Finset.measurable_fun_sum _ (fun j _ =>
      (shortCosine_measurable j i l).mul (cosineChannel_measurable j i l))
  · simp only [Function.uncurry_def,shortOrdered,ite_eq_right h]
    exact measurable_const

theorem shortCoefficient_measurable (u v : Index (4*d)) :
    Measurable (Function.uncurry (shortCoefficient u v)) := by
  simp only [Function.uncurry_def,shortCoefficient]
  apply Measurable.ite (((fullHeadSupport_measurable u).preimage measurable_fst).inter
    ((fullHeadSupport_measurable v).preimage measurable_snd)) _ measurable_const
  cases u with
  | none => cases v <;> exact measurable_const
  | some i =>
    cases v with
    | none => exact measurable_const
    | some l =>
      by_cases h : i < l
      · simp only [ite_eq_left h]
        exact shortOrdered_measurable i l
      · by_cases h' : l < i
        · simp only [ite_eq_right h,ite_eq_left h']
          have he := (shortOrdered_measurable l i).comp measurable_swap
          simp only [Function.comp_def,Function.uncurry_def,Prod.fst_swap,Prod.snd_swap] at he
          exact he
        · simp only [ite_eq_right h,ite_eq_right h']
          exact measurable_const

end StrictPolya.Rows
end
end

/-! ## Ramp Bounds -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

variable {x y a b : ℝ}

theorem ramp_lipschitz (x y : ℝ) :
    |ramp x - ramp y| ≤ turnRate * |x-y| := by
  have h : |clipUnit (x/0.09) - clipUnit (y/0.09)| ≤ |x-y|/0.09 := by
    have h₀ : 0 ≤ |x-y|/0.09 := by positivity
    unfold clipUnit
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    apply max_le (by simpa)
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    rw [sub_self,abs_zero,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.09)]
    exact max_le h₀ le_rfl
  rw [ramp,ramp,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < π/2)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ π/2)).trans_eq (by unfold turnRate; ring)

theorem angle_lipschitz {d : ℕ} {j : Fin (4*d)} (hj : firstList j = true)
    (ξ η : Ambient d) : |angle j ξ - angle j η| ≤ turnRate * |signedCoord j ξ - signedCoord j η| := by
  rw [angle_bump hj,angle_bump hj]
  exact (ramp_lipschitz _ _).trans (mul_le_mul_of_nonneg_left (bump_dist _ _ _) turnRate_pos.le)

theorem turnRate_width : turnRate * 0.09 = π/2 := by unfold turnRate; ring

theorem turnRate_lt : turnRate < 17.454 := by
  unfold turnRate
  rw [div_lt_iff₀ (by norm_num)]
  linarith only [pi_lt_d2,pi_lt_d4]

theorem sinc_nonneg (hx : |x| ≤ π) : 0 ≤ sinc x := by
  have h (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ π) : 0 ≤ sinc z := by
    by_cases h₀ : z = 0
    · simp [h₀]
    · rw [sinc_of_ne_zero h₀]
      exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hz hz') hz
  rcases le_total 0 x with ht|ht
  · exact h x ht ((le_abs_self x).trans hx)
  · rw [← sinc_neg]
    exact h (-x) (neg_nonneg.mpr ht) ((neg_le_abs x).trans hx)

theorem cos_le_sinc (hx : |x| ≤ π) : cos x ≤ sinc x := by
  by_cases h : x = 0
  · simp [h]
  have he : sinc x - cos x = x^2 * ∫ a in (0:ℝ)..1, a^2 * sinc (a*x) := by
    apply mul_left_cancel₀ h
    rw [mul_sub,← sin_sinc,← mul_assoc,← pow_succ',← cubic_phase_integral]
  apply sub_nonneg.mp
  rw [he]
  apply mul_nonneg (sq_nonneg _)
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  apply mul_nonneg (sq_nonneg _)
  apply sinc_nonneg
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hx

theorem abs_sinc_sub_cos_le (hx : |x| ≤ π/2) : |sinc x - cos x| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_sinc (hx.trans (by linarith only [pi_pos]))))]
  exact (sub_le_self _ (cos_nonneg_of_mem_Icc (abs_le.mp hx))).trans (sinc_le_one _)

theorem cos_sub_one_bound (x : ℝ) : |cos x - 1| ≤ x^2/2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one x))]
  linarith only [one_sub_sq_div_two_le_cos (x := x)]

theorem ramp_cosine_bound (x y : ℝ) :
    |cos (ramp x-ramp y) - 1| ≤ (turnRate*|x-y|)^2/2 := by
  apply (cos_sub_one_bound _).trans
  rw [← sq_abs (ramp x-ramp y)]
  gcongr
  exact ramp_lipschitz _ _

theorem ramp_sine_bound (x y : ℝ) :
    |sin (ramp x-ramp y)| ≤ turnRate*|x-y| :=
  abs_sin_le_abs.trans (ramp_lipschitz _ _)

theorem sine_weights (x y : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    a*cos (ramp x)*cos (ramp y) + b*sin (ramp x)*sin (ramp y) ∈ Icc (0:ℝ) 1 := by
  rw [mul_assoc,mul_assoc b]
  have hc := mul_nonneg (ramp_cos_nonneg x) (ramp_cos_nonneg y)
  have hs := mul_nonneg (ramp_sin_nonneg x) (ramp_sin_nonneg y)
  refine ⟨add_nonneg (mul_nonneg ha.1 hc) (mul_nonneg hb.1 hs),?_⟩
  exact (add_le_add (mul_le_of_le_one_left hc ha.2) (mul_le_of_le_one_left hs hb.2)).trans
    (by rw [← cos_sub]; exact cos_le_one _)

theorem cosine_weights (x y : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |a*sin (ramp x)*cos (ramp y) - b*cos (ramp x)*sin (ramp y)| ≤ 1 := by
  rw [mul_assoc,mul_assoc b]
  have h₁ := mul_nonneg (ramp_sin_nonneg x) (ramp_cos_nonneg y)
  have h₂ := mul_nonneg (ramp_cos_nonneg x) (ramp_sin_nonneg y)
  exact abs_sub_le_iff.mpr ⟨((sub_le_self _ (mul_nonneg hb.1 h₂)).trans
    (mul_le_of_le_one_left h₁ ha.2)).trans
      ((mul_le_of_le_one_right (ramp_sin_nonneg _) (cos_le_one _)).trans (sin_le_one _)),
    ((sub_le_self _ (mul_nonneg ha.1 h₁)).trans (mul_le_of_le_one_left h₂ hb.2)).trans
      ((mul_le_of_le_one_right (ramp_cos_nonneg _) (sin_le_one _)).trans (cos_le_one _))⟩

theorem sineLaw_bound (x y : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |sineLaw x y a b| ≤ turnRate * |x-y| := by
  have h := sine_weights x y ha hb
  have hdir {x y : ℝ} (hz : y ≤ x) : 0 ≤ sin (ramp x - ramp y) :=
    sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (ramp_mono hz))
      ((sub_le_self _ (ramp_bounds _).1).trans ((ramp_bounds _).2.trans (by linarith only [pi_pos])))
  have h₁ := ramp_sine_bound x y
  have h₂ : |turnRate*(x-y)*(a*cos (ramp x)*cos (ramp y) + b*sin (ramp x)*sin (ramp y))| ≤
      turnRate*|x-y| := by
    rw [abs_mul,abs_mul,abs_of_nonneg h.1,abs_of_pos turnRate_pos]
    exact mul_le_of_le_one_right (mul_nonneg turnRate_pos.le (abs_nonneg _)) h.2
  unfold sineLaw
  rcases le_total y x with hz|hz
  · have hp := mul_nonneg (mul_nonneg turnRate_pos.le (sub_nonneg.mpr hz)) h.1
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ hp).trans ((le_abs_self _).trans h₁),
       (sub_le_self _ (hdir hz)).trans ((le_abs_self _).trans h₂)⟩
  · have hp := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos turnRate_pos.le (sub_nonpos.mpr hz)) h.1
    have hn := hdir hz
    rw [← neg_sub (ramp x),sin_neg] at hn
    rw [abs_of_nonpos hp] at h₂
    rw [abs_of_nonpos (by linarith only [hn])] at h₁
    exact abs_sub_le_iff.mpr ⟨by linarith only [hn,h₂],by linarith only [hp,h₁]⟩

end StrictPolya.Rows
end
end
