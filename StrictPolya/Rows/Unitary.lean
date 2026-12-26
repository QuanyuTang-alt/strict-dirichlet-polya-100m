/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Multipliers.Cost
public import StrictPolya.Rows.FrameTranslation
public import StrictPolya.Rows.HeadFields
public import StrictPolya.Rows.Pointwise
import Mathlib.Tactic

/-! # Restriction to the first axes and unitary modulations -/

/-! ## Central column and gates on short displacements -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real

variable {d : ℕ} {ξ η : Ambient d} {i j l : Fin (4*d)}

/-- The coordinate restriction is imposed only through the last output row. -/
def Narrow (l : Fin (4*d)) (ξ η : Ambient d) : Prop :=
  ∀ j ≤ l, |signedCoord j (ξ-η)| ≤ 0.0165

theorem Narrow.symm (h : Narrow l ξ η) : Narrow l η ξ := by
  intro j hj
  rw [signedCoord_sub,abs_sub_comm,← signedCoord_sub]
  exact h j hj

theorem Narrow.mono (h : Narrow l ξ η) (hi : i ≤ l) : Narrow i ξ η :=
  fun j hj => h j (hj.trans hi)

/-- A field can be nonzero only at or after the corresponding step. -/
theorem headField_active (hd : 100000000 ≤ d) (h : headField j i ξ ≠ 0) :
    j ≤ i ∧ i.val < 100 ∧ 0 < gate (axis j) ξ ∧ 0.83 ≤ signedCoord j ξ := by
  have hji : j ≤ i := le_of_not_gt fun he => h (headField_earlier he _)
  have hi : i.val < 100 := lt_of_not_ge fun he => h (headField_large he _)
  let a : Step := ⟨j.val,Nat.lt_of_le_of_lt hji hi⟩
  let b : Step := ⟨i.val,hi⟩
  have ha : Active hd a ξ := fieldEntry_active hd (i := b) (by rw [← headField_step]; exact h)
  exact ⟨hji,hi,ha⟩

def Clear (j : Fin (4*d)) (ξ : Ambient d) : Prop :=
  ∀ i < j, angle i ξ = 0

theorem previous_bound (hd : 100000000 ≤ d) {j : Step} (h : Active hd j ξ)
    (i : Step) (hi : i < j) : signedCoord (step hd i) ξ ≤ 0.8135 := by
  have hle : axis (step hd i) ≤ axis (step hd j) := by
    rw [Fin.le_def,step_axis,step_axis]
    exact Nat.div_le_div_right hi.le
  rcases hle.eq_or_lt with he|hlt
  · rw [step_coord_opposite hd he hi.ne]
    linarith only [h.2]
  · have hp := gate_pos.mp h.1 _ hlt
    rw [← abs_signedCoord] at hp
    exact (le_abs_self _).trans hp.le

theorem clear_of_headField (hd : 100000000 ≤ d) (h : headField j i ξ ≠ 0)
    (hv : Narrow i ξ η) : Clear j ξ ∧ Clear j η := by
  rcases headField_active hd h with ⟨hji,hi,hg,hx⟩
  have hj : j.val < 100 := Nat.lt_of_le_of_lt hji hi
  let a : Step := ⟨j.val,hj⟩
  have ha : Active hd a ξ := ⟨hg,hx⟩
  have hp (k : Fin (4*d)) (hk : k < j) : signedCoord k ξ ≤ 0.8135 :=
    previous_bound hd ha ⟨k.val,Nat.lt_trans hk hj⟩ hk
  constructor
  · intro k hk
    exact step_theta_zero hd (i := ⟨k.val,Nat.lt_trans hk hj⟩) ((hp k hk).trans (by norm_num))
  · intro k hk
    have he := (abs_le.mp (hv k (hk.le.trans hji))).1
    rw [signedCoord_sub] at he
    apply step_theta_zero hd (i := ⟨k.val,Nat.lt_trans hk hj⟩)
    change signedCoord k η ≤ 0.83
    linarith only [hp k hk,he]

theorem Clear.earlier (h : Clear j ξ) (hi : i < j) : central i ξ = 0 := by
  rw [central_eq,h i hi,sin_zero,zero_mul]

theorem Clear.current (h : Clear j ξ) : central j ξ = sin (angle j ξ) := by
  have he : (masks d).centralProduct ξ 0 j.val = 1 := by
    refine Finset.prod_eq_one ?_
    intro k hk
    exact (congrArg cos (h k (Finset.mem_filter.mp hk).2.2)).trans cos_zero
  rw [central_eq,he,mul_one]

theorem Clear.later (h : Clear j ξ) (hi : j < i) :
    central i ξ = cos (angle j ξ) * channel j i ξ := by
  have he : (masks d).centralProduct ξ 0 i.val =
      cos (angle j ξ) * (masks d).centralProduct ξ (j.val+1) i.val := by
    let s := Finset.univ.filter (fun k : Fin (4*d) => j.val + 1 ≤ k.val ∧ k.val < i.val)
    have hj : j ∉ s := by simp [s]
    rw [Masks.centralProduct,Masks.centralProduct,angle,← Finset.prod_insert (f := fun k => cos ((masks d).θ k ξ)) hj]
    symm
    refine Finset.prod_subset ?_ ?_
    · intro k hk
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert] at hk ⊢
      omega
    · intro k hk hn
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert] at hk hn
      exact (congrArg cos (h k (by omega))).trans cos_zero
  rw [central_eq,channel_eq hi,he]
  ring

end StrictPolya.Rows
end
end

/-! ## Gated sine and cosine expansion of the corrected kernel -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real

variable {d : ℕ}

def entryChange (j i l : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  (masks d).rotationIncrement ξ η j (some i) (some l) -
    headField j i ξ * signedCoord j (ξ-η) * central l η +
    central i ξ * (headField j l η * signedCoord j (ξ-η))

def phaseStep (j : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  turnRate * signedCoord j (ξ-η)

def sineEntry (i l : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  sin (angle i ξ - angle i η) - phaseStep i ξ η *
    (headGate i i ξ * bandCos i ξ * cos (angle i η) +
      headGate i l η * sin (angle i ξ) * bandSin i η)

def cosineEntry (j i l : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  cos (angle j ξ - angle j η) - 1 + phaseStep j ξ η *
    (headGate j i ξ * bandSin j ξ * cos (angle j η) -
      headGate j l η * cos (angle j ξ) * bandSin j η)

variable (hd : 100000000 ≤ d) {ξ η : Ambient d} {i j l : Fin (4*d)}

theorem correctedCoefficient_sum (hil : i ≠ l) (ξ η : Ambient d) :
    correctedCoefficient hd (fields hd) (some i) (some l) ξ η =
      ∑ j, entryChange j i l ξ η := by
  rw [correctedCoefficient,rowAction_eq,rowAction_eq,Finset.sum_mul,Finset.mul_sum]
  unfold entryChange
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Masks.telescope,ite_eq_right
    (show some i ≠ some l from mt Option.some.inj hil),sub_zero]
  rfl

include hd in
theorem entryChange_sine (hil : i < l) (hv : Narrow l ξ η) :
    entryChange i i l ξ η = sineEntry i l ξ η * channel i l η := by
  have h₁ : headField i i ξ * signedCoord i (ξ-η) * central l η =
      headField i i ξ * signedCoord i (ξ-η) * (cos (angle i η) * channel i l η) := by
    by_cases h : headField i i ξ = 0
    · rw [h,zero_mul,zero_mul,zero_mul]
    · rw [(clear_of_headField hd h (hv.mono hil.le)).2.later hil]
  have h₂ : central i ξ * (headField i l η * signedCoord i (ξ-η)) =
      sin (angle i ξ) * (headField i l η * signedCoord i (ξ-η)) := by
    by_cases h : headField i l η = 0
    · rw [h,zero_mul,mul_zero,mul_zero]
    · rw [(clear_of_headField hd h hv.symm).2.current]
  rw [entryChange,Masks.rotationIncrement_ordered _ _ _ _ _ _ hil,h₁,h₂,
    headField_diagonal,headField_later hil,sineEntry,phaseStep,ite_eq_left (rfl : i = i),ite_eq_right (lt_irrefl i)]
  unfold channel angle
  ring

include hd in
theorem entryChange_cosine (hji : j < i) (hil : i < l) (hv : Narrow l ξ η) :
    entryChange j i l ξ η = cosineEntry j i l ξ η * (channel j i ξ * channel j l η) := by
  have hjl := hji.trans hil
  have h₁ : headField j i ξ * signedCoord j (ξ-η) * central l η =
      headField j i ξ * signedCoord j (ξ-η) * (cos (angle j η) * channel j l η) := by
    by_cases h : headField j i ξ = 0
    · rw [h,zero_mul,zero_mul,zero_mul]
    · rw [(clear_of_headField hd h (hv.mono hil.le)).2.later hjl]
  have h₂ : central i ξ * (headField j l η * signedCoord j (ξ-η)) =
      cos (angle j ξ) * channel j i ξ * (headField j l η * signedCoord j (ξ-η)) := by
    by_cases h : headField j l η = 0
    · rw [h,zero_mul,mul_zero,mul_zero]
    · rw [(clear_of_headField hd h hv.symm).2.later hji]
  rw [entryChange,Masks.rotationIncrement_ordered _ _ _ _ _ _ hil,h₁,h₂,
    headField_later hji,headField_later hjl,cosineEntry,phaseStep,ite_eq_right hji.ne',
    ite_eq_left hji]
  unfold channel angle
  ring

include hd in
theorem entryChange_zero (hij : i < j) (hil : i < l) (hv : Narrow l ξ η) :
    entryChange j i l ξ η = 0 := by
  rw [entryChange,Masks.rotationIncrement_ordered _ _ _ _ _ _ hil,ite_eq_right hij.ne,
    ite_eq_right hij.not_gt,headField_earlier hij]
  by_cases h : headField j l η = 0
  · simp [h]
  · simp [(clear_of_headField hd h hv.symm).2.earlier hij]

/-- Exact ordered-entry formula on every narrow displacement. The short exterior
    ramps are retained explicitly in the two band factors. -/
theorem correctedCoefficient_ordered (hil : i < l) (hv : Narrow l ξ η) :
    correctedCoefficient hd (fields hd) (some i) (some l) ξ η =
      sineEntry i l ξ η * channel i l η +
      ∑ j with j < i, cosineEntry j i l ξ η * (channel j i ξ * channel j l η) := by
  have he (j : Fin (4*d)) :
      entryChange j i l ξ η =
        (if i = j then sineEntry j l ξ η * channel j l η else 0) +
        if j < i then cosineEntry j i l ξ η * (channel j i ξ * channel j l η) else 0 := by
    rcases lt_trichotomy j i with h|h|h
    · simp [h,h.ne',entryChange_cosine hd h hil hv]
    · subst j
      simp [entryChange_sine hd hil hv]
    · simp [h.ne,h.not_gt,entryChange_zero hd h hil hv]
  rw [correctedCoefficient_sum hd hil.ne]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ i),
    Finset.sum_filter]

end StrictPolya.Rows
end
end

/-! ## Rising and falling transitions in a signed coordinate -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

def ramp (x : ℝ) : ℝ := π / 2 * clipUnit (x / 0.09)

theorem ramp_zero {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by
  rw [ramp,clipUnit_zero (div_nonpos_of_nonpos_of_nonneg hx (by norm_num)),mul_zero]

theorem ramp_full {x : ℝ} (hx : 0.09 ≤ x) : ramp x = π/2 := by
  rw [ramp,clipUnit_one ((le_div_iff₀ (by norm_num)).mpr ((one_mul _).le.trans hx)),mul_one]

theorem ramp_middle {x : ℝ} (hx : x ∈ Icc (0:ℝ) 0.09) : ramp x = turnRate * x := by
  rw [ramp,clipUnit,max_eq_right (div_nonneg hx.1 (by norm_num)),
    min_eq_right ((div_le_iff₀ (by norm_num)).mpr (hx.2.trans_eq (one_mul _).symm)),turnRate]
  ring

theorem ramp_flip (x : ℝ) : ramp (0.09 - x) = π/2 - ramp x := by
  rcases le_total x 0 with h|h
  · rw [ramp_zero h,ramp_full (by linarith only [h]),sub_zero]
  rcases le_total (0.09:ℝ) x with h'|h'
  · rw [ramp_full h',ramp_zero (by linarith only [h']),sub_self]
  rw [ramp_middle ⟨by linarith only [h'],by linarith only [h]⟩,ramp_middle ⟨h,h'⟩,turnRate]
  ring

variable {d : ℕ} {i j l : Fin (4*d)} {ξ η : Ambient d}

def lowStart (j : Fin (4*d)) : ℝ := lowerEdge (axis j) + 0.000001

theorem angle_low (h : signedCoord j ξ ≤ 1.6) :
    angle j ξ = ramp (signedCoord j ξ - lowStart j) := by
  change maskTheta _ _ _ = _
  rw [maskTheta,ramp,lowStart,← sub_sub,clipUnit_one
    (x := (2.399999 - signedCoord j ξ)/0.09)
    ((le_div_iff₀ (by norm_num)).mpr (by linarith only [h]))]
  simp [(clipUnit_bounds _).2]

theorem angle_high (hj : firstList j = true) (h : 1.4 ≤ signedCoord j ξ) :
    angle j ξ = π/2 - ramp (signedCoord j ξ - 2.309999) := by
  change maskTheta _ _ _ = _
  have he : 1 ≤ (signedCoord j ξ - lowerEdge (axis j) - 0.000001)/0.09 :=
    (le_div_iff₀ (by norm_num)).mpr (by linarith only [h,(lowerEdge_bounds (axis j)).2])
  rw [maskTheta,hj,ite_eq_left rfl,clipUnit_one he,min_eq_right (clipUnit_bounds _).2,
    ← ramp_flip,show (0.09:ℝ) - (signedCoord j ξ - 2.309999) =
      2.399999 - signedCoord j ξ by ring]
  rfl

theorem angle_below (h : signedCoord j ξ ≤ lowStart j) : angle j ξ = 0 := by
  rw [angle_low (h.trans (show lowStart j ≤ 1.6 from by
      unfold lowStart; linarith only [(lowerEdge_bounds (axis j)).2])),
    ramp_zero (sub_nonpos.mpr h)]

theorem angle_plateau (h : lowStart j + 0.09 ≤ signedCoord j ξ)
    (h' : signedCoord j ξ ≤ 1.6) : angle j ξ = π/2 := by
  rw [angle_low h',ramp_full (by linarith only [h])]

theorem lowStart_small (hd : 100000000 ≤ d) (hj : j.val < 100) :
    lowStart j = 0.830001 := by
  have ha : (axis j).val < 50 := step_axis_lt hd ⟨j.val,hj⟩
  rw [lowStart,lowerEdge,ite_eq_left ha]
  norm_num

theorem earlier_coord_miss (h : ξ ∈ support (some i)) (hji : j < i) :
    signedCoord j ξ < missEdge (axis j) ∨ 2.309998 < signedCoord j ξ := by
  by_contra! hn
  exact earlier_survives (output_positive i ξ h).1 j hji
    (maskG_zero hn.1 (fun _ => hn.2))

theorem lower_band_current (hd : 100000000 ≤ d)
    (h : ξ ∈ support (some j)) (h' : signedCoord j ξ ≤ 1.6) :
    headGate j j ξ * bandCos j ξ = headGate j j ξ * cos (angle j ξ) := by
  by_cases hj : j.val < 100
  · have he := lowStart_small hd hj
    have hl : 0.83 ≤ signedCoord j ξ := by
      unfold lowStart at he
      linarith only [he,(support_signedCoord j ξ h).1]
    rw [bandCos]
    split
    · rfl
    · rename_i hn
      have hh := lt_of_not_ge fun hh => hn ⟨hl,hh⟩
      rw [angle_plateau (by linarith only [hh,he]) h',cos_pi_div_two]
  · simp [headGate,hj]

theorem lower_band_later (hd : 100000000 ≤ d) (hji : j < i)
    (h : ξ ∈ support (some i)) (h' : signedCoord j ξ ≤ 1.6) :
    headGate j i ξ * bandSin j ξ = headGate j i ξ * sin (angle j ξ) := by
  by_cases hi : i.val < 100
  · have he := lowStart_small hd (j := j) (Nat.lt_trans hji hi)
    have hh : signedCoord j ξ ≤ 0.920002 := by
      have hm := (earlier_coord_miss h hji).resolve_right (by linarith only [h'])
      unfold lowStart at he
      unfold missEdge at hm
      linarith only [hm,he]
    rw [bandSin]
    split
    · rfl
    · rename_i hn
      have hl := lt_of_not_ge fun hl => hn ⟨hl,hh⟩
      rw [angle_below (by linarith only [hl,he]),sin_zero]
  · simp [headGate,hi]

theorem upper_band (h : 1.4 ≤ signedCoord j ξ) :
    bandCos j ξ = 0 ∧ bandSin j ξ = 0 := by
  constructor
  · exact ite_eq_right fun he => (show (0.920001:ℝ) < 1.4 by norm_num).not_ge (h.trans he.2)
  · exact ite_eq_right fun he => (show (0.920002:ℝ) < 1.4 by norm_num).not_ge (h.trans he.2)

end StrictPolya.Rows
end
end

/-! ## Transition laws after removing the band indicators -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real

/-- Relative coordinates are measured from the lower endpoint of the transition. -/
def sineLaw (x y a b : ℝ) : ℝ :=
  sin (ramp x - ramp y) - turnRate * (x-y) *
    (a * cos (ramp x) * cos (ramp y) + b * sin (ramp x) * sin (ramp y))

def cosineLaw (x y a b : ℝ) : ℝ :=
  cos (ramp x - ramp y) - 1 + turnRate * (x-y) *
    (a * sin (ramp x) * cos (ramp y) - b * cos (ramp x) * sin (ramp y))

variable {d : ℕ} {i j l : Fin (4*d)} {ξ η : Ambient d}

theorem sine_low (hd : 100000000 ≤ d) (hil : i < l)
    (hx : ξ ∈ support (some i)) (hy : η ∈ support (some l))
    (hx' : signedCoord i ξ ≤ 1.6) (hy' : signedCoord i η ≤ 1.6) :
    sineEntry i l ξ η = sineLaw (signedCoord i ξ - lowStart i)
      (signedCoord i η - lowStart i) (headGate i i ξ) (headGate i l η) := by
  rw [sineEntry,phaseStep,signedCoord_sub,lower_band_current hd hx hx',
    mul_right_comm (headGate i l η) (sin (angle i ξ)),lower_band_later hd hil hy hy',
    sineLaw,angle_low hx',angle_low hy']
  ring

theorem cosine_low (hd : 100000000 ≤ d) (hji : j < i) (hil : i < l)
    (hx : ξ ∈ support (some i)) (hy : η ∈ support (some l))
    (hx' : signedCoord j ξ ≤ 1.6) (hy' : signedCoord j η ≤ 1.6) :
    cosineEntry j i l ξ η = cosineLaw (signedCoord j ξ - lowStart j)
      (signedCoord j η - lowStart j) (headGate j i ξ) (headGate j l η) := by
  rw [cosineEntry,phaseStep,signedCoord_sub,lower_band_later hd hji hx hx',
    mul_right_comm (headGate j l η) (cos (angle j ξ)),lower_band_later hd (hji.trans hil) hy hy',
    cosineLaw,angle_low hx',angle_low hy']
  ring

theorem sine_high (hi : firstList i = true) (hx : 1.4 ≤ signedCoord i ξ)
    (hy : 1.4 ≤ signedCoord i η) :
    sineEntry i l ξ η = -sineLaw (signedCoord i ξ - 2.309999)
      (signedCoord i η - 2.309999) 0 0 := by
  rw [sineEntry,(upper_band hx).1,(upper_band hy).2,angle_high hi hx,angle_high hi hy,
    sub_sub_sub_cancel_left,← neg_sub (ramp _) (ramp _),sin_neg]
  simp [sineLaw]

theorem cosine_high (hj : firstList j = true) (hx : 1.4 ≤ signedCoord j ξ)
    (hy : 1.4 ≤ signedCoord j η) :
    cosineEntry j i l ξ η = cosineLaw (signedCoord j ξ - 2.309999)
      (signedCoord j η - 2.309999) 0 0 := by
  rw [cosineEntry,(upper_band hx).2,(upper_band hy).2,angle_high hj hx,angle_high hj hy,
    sub_sub_sub_cancel_left,← neg_sub (ramp _) (ramp _),cos_neg]
  simp [cosineLaw]

theorem firstList_mono (hl : firstList l = true) (hil : i ≤ l) :
    firstList i = true := by
  simp only [firstList,decide_eq_true_eq] at hl ⊢
  exact Nat.lt_of_le_of_lt hil hl

theorem Narrow.coord (hv : Narrow l ξ η) (hjl : j ≤ l) :
    |signedCoord j ξ - signedCoord j η| ≤ 0.0165 := by
  rw [← signedCoord_sub]
  exact hv _ hjl

/-- On the later row the middle plateau is unavailable. This also gives the
    short exterior on the side facing the plateau. -/
theorem Narrow.split (hv : Narrow l ξ η) (hjl : j < l) (hy : η ∈ support (some l)) :
    (signedCoord j ξ ≤ 1.6 ∧ signedCoord j η < missEdge (axis j)) ∨
    (1.4 ≤ signedCoord j ξ ∧ 2.309998 < signedCoord j η) := by
  have hs := abs_le.mp (hv.coord hjl.le)
  rcases earlier_coord_miss hy hjl with h|h
  · refine .inl ⟨?_,h⟩
    unfold missEdge at h
    linarith only [hs.2,h,(lowerEdge_bounds (axis j)).2]
  · exact .inr ⟨by linarith only [hs.1,h],h⟩

theorem narrow_outputs (hv : Narrow l ξ η) (hil : i < l) (hl : firstList l = true)
    (hx : ξ ∈ support (some i)) (hy : η ∈ support (some l)) : axis i < axis l := by
  have hi := firstList_mono hl hil.le
  have hai := axes_per_list i hi
  have hal := axes_per_list l hl
  have hle : axis i ≤ axis l := by rw [Fin.le_def,hai,hal]; exact Nat.div_le_div_right hil.le
  refine hle.lt_of_ne ?_
  intro he
  have hq := congrArg Fin.val he
  have hs : sign i = -sign l := by
    unfold sign
    split_ifs <;> norm_num <;> omega
  have hne : signedCoord i η = -signedCoord l η := by
    rw [signedCoord,signedCoord,hs,he,neg_mul]
  linarith only [(abs_le.mp (hv.coord hil.le)).2,hne,(support_signedCoord i ξ hx).1,
    (support_signedCoord l η hy).1,(lowerEdge_bounds (axis i)).1,(lowerEdge_bounds (axis l)).1]

end StrictPolya.Rows
end
end

/-! ## Envelopes of the outgoing trigonometric factors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real

theorem ramp_bounds (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ π/2 := by
  unfold ramp
  exact ⟨mul_nonneg (by positivity) (clipUnit_bounds _).1,
    mul_le_of_le_one_right (by positivity) (clipUnit_bounds _).2⟩

theorem ramp_mono : Monotone ramp := by
  intro x y h
  unfold ramp clipUnit
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl
    (max_le_max le_rfl (div_le_div_of_nonneg_right h (by norm_num)))) (by positivity)

theorem ramp_continuous : Continuous ramp :=
  continuous_const.mul (clipUnit_continuous.comp (continuous_id'.div_const _))

theorem ramp_sin_nonneg (x : ℝ) : 0 ≤ sin (ramp x) :=
  sin_nonneg_of_nonneg_of_le_pi (ramp_bounds _).1
    ((ramp_bounds _).2.trans (by linarith only [pi_pos]))

theorem ramp_cos_nonneg (x : ℝ) : 0 ≤ cos (ramp x) :=
  cos_nonneg_of_mem_Icc ⟨le_trans (by linarith only [pi_pos]) (ramp_bounds _).1,
    (ramp_bounds _).2⟩

variable {d : ℕ} {j i l : Fin (4*d)} {ξ η : Ambient d}

theorem signedCoord_continuous (j : Fin (4*d)) : Continuous (signedCoord j) :=
  continuous_const.mul (PiLp.continuous_apply 2 _ _)

theorem angle_continuous (j : Fin (4*d)) : Continuous (angle j) :=
  (maskTheta_continuous _ _).comp (signedCoord_continuous _)

theorem angle_bounds (j : Fin (4*d)) (ξ : Ambient d) : 0 ≤ angle j ξ ∧ angle j ξ ≤ π/2 :=
  maskTheta_bounds _ _ _

theorem angle_sin_nonneg (j : Fin (4*d)) (ξ : Ambient d) : 0 ≤ sin (angle j ξ) :=
  sin_nonneg_of_nonneg_of_le_pi (angle_bounds _ _).1
    ((angle_bounds _ _).2.trans (by linarith only [pi_pos]))

theorem angle_cos_nonneg (j : Fin (4*d)) (ξ : Ambient d) : 0 ≤ cos (angle j ξ) :=
  cos_nonneg_of_mem_Icc ⟨le_trans (by linarith only [pi_pos]) (angle_bounds _ _).1,
    (angle_bounds _ _).2⟩

/-- Signed distance to the nearer endpoint of the support of the angular profile. -/
def bump (j : Fin (4*d)) (ξ : Ambient d) : ℝ :=
  min (signedCoord j ξ - lowStart j) (2.399999 - signedCoord j ξ)

theorem bump_continuous (j : Fin (4*d)) : Continuous (bump j) :=
  ((signedCoord_continuous _).sub continuous_const).min
    (continuous_const.sub (signedCoord_continuous _))

theorem angle_bump (hj : firstList j = true) (ξ : Ambient d) :
    angle j ξ = ramp (bump j ξ) := by
  unfold bump
  rcases le_total (signedCoord j ξ - lowStart j) (2.399999 - signedCoord j ξ) with h|h
  · rw [min_eq_left h]
    rcases le_total (signedCoord j ξ) 1.6 with ht|ht
    · exact angle_low ht
    · unfold lowStart at h
      rw [angle_high hj (by linarith only [ht]),
        ramp_zero (by linarith only [h,(lowerEdge_bounds (axis j)).2]),sub_zero,
        ramp_full (by unfold lowStart; linarith only [ht,(lowerEdge_bounds (axis j)).2])]
  · rw [min_eq_right h,angle_high hj (by
      unfold lowStart at h; linarith only [h,(lowerEdge_bounds (axis j)).1]),← ramp_flip]
    congr 1
    ring

theorem bump_dist (j : Fin (4*d)) (ξ η : Ambient d) :
    |bump j ξ - bump j η| ≤ |signedCoord j ξ - signedCoord j η| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  · simp [abs_sub_comm]

def liftedSin (j : Fin (4*d)) (ξ : Ambient d) : ℝ :=
  sin (ramp (bump j ξ + 0.0165))

def liftedCos (j : Fin (4*d)) (ξ : Ambient d) : ℝ :=
  cos (ramp (bump j ξ - 0.0165))

theorem liftedSin_continuous (j : Fin (4*d)) : Continuous (liftedSin j) :=
  continuous_sin.comp (ramp_continuous.comp ((bump_continuous _).add continuous_const))

theorem liftedCos_continuous (j : Fin (4*d)) : Continuous (liftedCos j) :=
  continuous_cos.comp (ramp_continuous.comp ((bump_continuous _).sub continuous_const))

theorem le_liftedSin (hj : firstList j = true)
    (h : |signedCoord j ξ - signedCoord j η| ≤ 0.0165) :
    sin (angle j η) ≤ liftedSin j ξ := by
  rw [angle_bump hj]
  apply sin_le_sin_of_le_of_le_pi_div_two
    (le_trans (by linarith only [pi_pos]) (ramp_bounds _).1) (ramp_bounds _).2
  apply ramp_mono
  linarith only [(abs_le.mp ((bump_dist j ξ η).trans h)).1]

theorem le_liftedCos (hj : firstList j = true)
    (h : |signedCoord j ξ - signedCoord j η| ≤ 0.0165) :
    cos (angle j η) ≤ liftedCos j ξ := by
  rw [angle_bump hj]
  apply cos_le_cos_of_nonneg_of_le_pi (ramp_bounds _).1
    ((ramp_bounds _).2.trans (by linarith only [pi_pos]))
  apply ramp_mono
  linarith only [(abs_le.mp ((bump_dist j ξ η).trans h)).2]

end StrictPolya.Rows
end
end

/-! ## Transferred channels and intermediate windows -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real

variable {d : ℕ} {j i l : Fin (4*d)} {ξ η : Ambient d}

def middle (j i : Fin (4*d)) (ξ : Ambient d) : ℝ :=
  ∏ k ∈ Finset.Ioo j i, cos (angle k ξ)

theorem middle_continuous (j i : Fin (4*d)) : Continuous (middle j i) := by
  have h (k : Fin (4*d)) : Continuous (angle k) := angle_continuous _
  unfold middle
  fun_prop

theorem middle_nonneg (j i : Fin (4*d)) (ξ : Ambient d) : 0 ≤ middle j i ξ :=
  Finset.prod_nonneg (fun _ _ => angle_cos_nonneg _ _)

theorem channel_middle (hji : j < i) (ξ : Ambient d) :
    channel j i ξ = sin (angle i ξ) * middle j i ξ := by
  have h : (Finset.univ.filter fun k : Fin (4*d) =>
      j.val+1 ≤ k.val ∧ k.val < i.val) = Finset.Ioo j i := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,Finset.mem_Ioo,Fin.lt_def,true_and]
    omega
  rw [channel_eq hji,Masks.centralProduct,h]
  rfl

theorem channel_nonneg (j i : Fin (4*d)) (ξ : Ambient d) : 0 ≤ channel j i ξ := by
  rcases lt_or_ge j i with h|h
  · rw [channel_middle h]
    exact mul_nonneg (angle_sin_nonneg _ _) (middle_nonneg _ _ _)
  · rw [channel_zero h]

theorem middle_split (hji : j < i) (hil : i < l) (ξ : Ambient d) :
    middle j l ξ = cos (angle i ξ) * (middle j i ξ * middle i l ξ) := by
  have h : Finset.Ioo j l = insert i (Finset.Ioo j i ∪ Finset.Ioo i l) := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_Ioo,Finset.mem_union]
    grind
  have hd : Disjoint (Finset.Ioo j i) (Finset.Ioo i l) := by
    rw [Finset.disjoint_left]
    exact fun _ hx hy => (Finset.mem_Ioo.mp hx).2.not_ge (Finset.mem_Ioo.mp hy).1.le
  unfold middle
  rw [h,Finset.prod_insert (by simp),Finset.prod_union hd]

def sineChannel (j l : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  min (liftedSin l ξ) (sin (angle l η)) *
    ∏ k ∈ Finset.Ioo j l, min (liftedCos k ξ) (cos (angle k η))

theorem sineChannel_continuous (j l : Fin (4*d)) :
    Continuous (Function.uncurry (sineChannel j l)) := by
  have h (k : Fin (4*d)) := angle_continuous k
  have hs := liftedSin_continuous l
  have hc (k : Fin (4*d)) := liftedCos_continuous k
  simp only [Function.uncurry_def,sineChannel]
  fun_prop

theorem sineChannel_nonneg (j l : Fin (4*d)) (ξ η : Ambient d) : 0 ≤ sineChannel j l ξ η :=
  mul_nonneg (le_min (ramp_sin_nonneg _) (angle_sin_nonneg _ _))
    (Finset.prod_nonneg fun _ _ => le_min (ramp_cos_nonneg _) (angle_cos_nonneg _ _))

theorem sineChannel_le (hjl : j < l) (ξ η : Ambient d) :
    sineChannel j l ξ η ≤ channel j l η := by
  rw [channel_middle hjl]
  exact mul_le_mul (min_le_right _ _)
    (Finset.prod_le_prod₀ (fun _ _ => le_min (ramp_cos_nonneg _) (angle_cos_nonneg _ _))
      (fun _ _ => min_le_right _ _))
    (Finset.prod_nonneg fun _ _ => le_min (ramp_cos_nonneg _) (angle_cos_nonneg _ _))
    (angle_sin_nonneg _ _)

theorem sineChannel_eq (hjl : j < l) (hl : firstList l = true) (hv : Narrow l ξ η) :
    sineChannel j l ξ η = channel j l η := by
  rw [sineChannel,min_eq_right (le_liftedSin hl (hv.coord le_rfl)),channel_middle hjl]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have hkl := (Finset.mem_Ioo.mp hk).2.le
  exact min_eq_right (le_liftedCos (firstList_mono hl hkl) (hv.coord hkl))

def cutSin (i : Fin (4*d)) (ξ : Ambient d) : ℝ :=
  if bump i ξ ≤ 0.1065 then sin (angle i ξ) else 0

def cutCos (i : Fin (4*d)) (η : Ambient d) : ℝ :=
  if -0.0165 ≤ bump i η then cos (angle i η) else 0

theorem cutSin_measurable (i : Fin (4*d)) : Measurable (cutSin i) :=
  Measurable.ite (measurableSet_le (bump_continuous i).measurable measurable_const)
    (continuous_sin.comp (angle_continuous i)).measurable measurable_const

theorem cutCos_measurable (i : Fin (4*d)) : Measurable (cutCos i) :=
  Measurable.ite (measurableSet_le measurable_const (bump_continuous i).measurable)
    (continuous_cos.comp (angle_continuous i)).measurable measurable_const

theorem cut_product (hi : firstList i = true)
    (h : |signedCoord i ξ - signedCoord i η| ≤ 0.0165) :
    cutSin i ξ * cutCos i η = sin (angle i ξ) * cos (angle i η) := by
  have ht := abs_le.mp ((bump_dist i ξ η).trans h)
  unfold cutSin cutCos
  by_cases hξ : bump i ξ ≤ 0.1065
  · rw [ite_eq_left hξ]
    split
    · rfl
    · rename_i hη
      rw [angle_bump hi ξ,ramp_zero (by linarith only [ht.2,hη]),sin_zero,zero_mul,zero_mul]
  · rw [ite_eq_right hξ,zero_mul,angle_bump hi η,ramp_full (by linarith only [ht.2,hξ]),
      cos_pi_div_two,mul_zero]

def cosineChannel (j i l : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  cutSin i ξ * cutCos i η * middle j i ξ * middle j i η * sineChannel i l ξ η

theorem cosineChannel_measurable (j i l : Fin (4*d)) :
    Measurable (Function.uncurry (cosineChannel j i l)) :=
  (((((cutSin_measurable i).comp measurable_fst).mul
    ((cutCos_measurable i).comp measurable_snd)).mul
      ((middle_continuous j i).measurable.comp measurable_fst)).mul
      ((middle_continuous j i).measurable.comp measurable_snd)).mul
      (sineChannel_continuous i l).measurable

theorem cosineChannel_nonneg (j i l : Fin (4*d)) (ξ η : Ambient d) :
    0 ≤ cosineChannel j i l ξ η := by
  apply mul_nonneg _ (sineChannel_nonneg _ _ _ _)
  apply mul_nonneg _ (middle_nonneg _ _ _)
  apply mul_nonneg _ (middle_nonneg _ _ _)
  exact mul_nonneg (by unfold cutSin; split; exact angle_sin_nonneg _ _; exact le_rfl)
    (by unfold cutCos; split; exact angle_cos_nonneg _ _; exact le_rfl)

theorem cosineChannel_le (hji : j < i) (hil : i < l) (ξ η : Ambient d) :
    cosineChannel j i l ξ η ≤ channel j i ξ * channel j l η := by
  rw [channel_middle hji,channel_middle (hji.trans hil),middle_split hji hil]
  refine le_trans (b := sin (angle i ξ) * cos (angle i η) * middle j i ξ * middle j i η *
    channel i l η) ?_ (by rw [channel_middle hil]; exact le_of_eq (by ring))
  apply mul_le_mul _ (sineChannel_le hil _ _) (sineChannel_nonneg _ _ _ _)
    (mul_nonneg (mul_nonneg (mul_nonneg (angle_sin_nonneg _ _) (angle_cos_nonneg _ _))
      (middle_nonneg _ _ _)) (middle_nonneg _ _ _))
  apply mul_le_mul_of_nonneg_right _ (middle_nonneg _ _ _)
  apply mul_le_mul_of_nonneg_right _ (middle_nonneg _ _ _)
  have h := mul_nonneg (angle_sin_nonneg i ξ) (angle_cos_nonneg i η)
  unfold cutSin cutCos
  split_ifs <;> simp [h]

theorem cosineChannel_eq (hji : j < i) (hil : i < l) (hl : firstList l = true)
    (hv : Narrow l ξ η) :
    cosineChannel j i l ξ η = channel j i ξ * channel j l η := by
  rw [cosineChannel,cut_product (firstList_mono hl hil.le) (hv.coord hil.le),
    sineChannel_eq hil hl hv,channel_middle hji,channel_middle (hji.trans hil),
    channel_middle hil,middle_split hji hil]
  ring

end StrictPolya.Rows
end
end

/-! ## Support projections, the retained head and the discarded perturbation -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set

variable {d n : ℕ} {Ω : Set (Ambient d)}

def maskOn {s : Set (Ambient d)} (hs : MeasurableSet s) : RealSymbol d where
  val ξ := if ξ ∈ s then 1 else 0
  meas := Measurable.ite hs measurable_const measurable_const
  bound := ⟨1,fun _ => by split <;> norm_num⟩

@[simp] theorem maskOn_val {s : Set (Ambient d)} (hs : MeasurableSet s) (ξ : Ambient d) :
    maskOn hs ξ = if ξ ∈ s then 1 else 0 := rfl

def rowProjection {s : Index n → Set (Ambient d)} (hs : ∀ i, MeasurableSet (s i)) :
    Operator d n := pairedFiniteBlockDiagonal (fun i => (maskOn (hs i)).op)

@[simp] theorem adjoint_rowProjection {s : Index n → Set (Ambient d)}
    (hs : ∀ i, MeasurableSet (s i)) : adjoint (rowProjection hs) = rowProjection hs :=
  isSelfAdjoint_iff'.mp (pairedFiniteBlockDiagonal_isSelfAdjoint _
    (fun i => (maskOn (hs i)).selfAdjoint))

theorem rowProjection_mul {s t : Index n → Set (Ambient d)} (hs : ∀ i, MeasurableSet (s i))
    (ht : ∀ i, MeasurableSet (t i)) (h : ∀ i, s i ⊆ t i) :
    rowProjection hs * rowProjection ht = rowProjection hs := by
  have he (i : Index n) : maskOn (hs i) * maskOn (ht i) = maskOn (hs i) := by
    ext ξ
    by_cases hx : ξ ∈ s i
    · simp [hx,h i hx]
    · simp [hx]
  ext v i : 2
  simp only [rowProjection,mul_apply_eq_comp,pairedFiniteBlockDiagonal_apply]
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.mul_def,← RealSymbol.op_mul,he]

/-- The operator on the full row space that restricts every row to its active support. -/
def live (d : ℕ) : Operator d (4*d) := rowProjection (d := d) support_measurableSet

theorem live_eq (d : ℕ) : live d =
    pairedFiniteBlockDiagonal (fun i => (Multipliers.Line.mask i).op) := rfl

/-- Rows on the first 1500 unsigned axes, including both orientations. -/
def head : Index (4*d) → Prop
  | none => False
  | some i => i.val < 3000

def headWindow (d : ℕ) : Set (Ambient d) :=
  {ξ | ∀ j : Fin d, j.val < 1500 → |ξ j| ≤ 9.95}

theorem headWindow_measurable (d : ℕ) : MeasurableSet (headWindow d) := by
  simp only [headWindow,ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).abs.measurable
    measurable_const

def headSupport (i : Index (4*d)) : Set (Ambient d) :=
  support i ∩ (headWindow d ∩ {_ξ | head i})

theorem headSupport_measurable (i : Index (4*d)) : MeasurableSet (headSupport i) :=
  (support_measurableSet i).inter ((headWindow_measurable d).inter (by
    by_cases h : head i <;> simp [h]))

def headProjection (d : ℕ) : Operator d (4*d) := rowProjection (d := d) headSupport_measurable

@[simp] theorem adjoint_live (d : ℕ) : adjoint (live d) = live d :=
  adjoint_rowProjection _

@[simp] theorem adjoint_headProjection (d : ℕ) :
    adjoint (headProjection d) = headProjection d := adjoint_rowProjection _

@[simp] theorem headProjection_live (d : ℕ) :
    headProjection d * live d = headProjection d :=
  rowProjection_mul _ _ (fun _ _ h => h.1)

@[simp] theorem live_headProjection (d : ℕ) :
    live d * headProjection d = headProjection d := by
  have h := congrArg adjoint (headProjection_live d)
  rw [ContinuousLinearMap.mul_def,adjoint_comp,adjoint_live,adjoint_headProjection] at h
  exact h

theorem head_first (hd : 100000000 ≤ d) {i : Fin (4*d)} (h : head (some i)) :
    firstList i = true := by
  change i.val < 3000 at h
  exact decide_eq_true (show i.val < 2*d by omega)

theorem head_axis (hd : 100000000 ≤ d) {i : Fin (4*d)} (h : head (some i)) :
    (axis i).val < 1500 := by
  rw [axes_per_list i (head_first hd h)]
  change i.val < 3000 at h
  omega

theorem rootWeight_off_support (a : Shift d) {i : Index (4*d)} {ξ : Ambient d}
    (hx : ξ ∉ support i) : a.weights.rootWeight (system d) i ξ = 0 := by
  have ho := (system d).output_bounds ξ i
  rw [mem_support_iff] at hx
  by_cases he : (system d).output ξ i = 0
  · simp only [Weights.rootWeight,he,zero_mul]
  have ht : taper ξ = 0 := le_antisymm
    (le_of_not_gt fun h => hx ⟨ho.1.lt_of_ne (Ne.symm he),h⟩) (clipUnit_bounds _).1
  simp [Weights.rootWeight,rowMultiplier,ht]

@[simp] theorem T_live (a : Shift d) : a.weights.T (system d) * live d = a.weights.T (system d) := by
  have he (i : Index (4*d)) :
      a.weights.rootWeight (system d) i * maskOn (support_measurableSet i) =
      a.weights.rootWeight (system d) i := by
    ext ξ
    by_cases h : ξ ∈ support i
    · simp [h]
    · simp [h,rootWeight_off_support a h]
  ext v i : 2
  simp only [Weights.T,live,rowProjection,mul_apply_eq_comp,pairedFiniteBlockDiagonal_apply]
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.mul_def,← RealSymbol.op_mul,he]

@[simp] theorem live_T (a : Shift d) : live d * a.weights.T (system d) = a.weights.T (system d) := by
  have h := congrArg adjoint (T_live a)
  rw [ContinuousLinearMap.mul_def,adjoint_comp,adjoint_live,Weights.adjoint_T] at h
  exact h

variable (hs : MeasurableSet Ω) (hd : 100000000 ≤ d)

def retained : Operator d (4*d) :=
  headProjection d * derivativeOffDiag hs hd * headProjection d

def discarded : Operator d (4*d) :=
  live d * derivativeOffDiag hs hd * live d - retained hs hd

private theorem selfAdjoint_sub_op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →L[ℂ] H} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) :
    IsSelfAdjoint (A - B) := by
  rw [isSelfAdjoint_iff',map_sub,isSelfAdjoint_iff'.mp ha,isSelfAdjoint_iff'.mp hb]

theorem derivativeOffDiag_selfAdjoint : IsSelfAdjoint (derivativeOffDiag hs hd) := by
  have h : IsSelfAdjoint (derivativeBase hs hd) := corrected_selfAdjoint hs hd (fields hd)
  exact selfAdjoint_sub_op h (diagonal_selfAdjoint h)

theorem retained_selfAdjoint : IsSelfAdjoint (retained hs hd) :=
  (derivativeOffDiag_selfAdjoint hs hd).conjugate_self
    (isSelfAdjoint_iff'.mpr (adjoint_headProjection d))

theorem discarded_selfAdjoint : IsSelfAdjoint (discarded hs hd) := by
  have h : IsSelfAdjoint (live d * derivativeOffDiag hs hd * live d) :=
    (derivativeOffDiag_selfAdjoint hs hd).conjugate_self (isSelfAdjoint_iff'.mpr (adjoint_live d))
  exact selfAdjoint_sub_op h (retained_selfAdjoint hs hd)

theorem weighted_decomposition (a : Shift d) :
    a.weights.T (system d) * derivativeBase hs hd * a.weights.T (system d) =
    a.weights.T (system d) * (derivativeDiagonal hs hd + (discarded hs hd + retained hs hd)) *
      a.weights.T (system d) := by
  rw [derivativeBase_eq,discarded,sub_add_cancel,mul_add,mul_add,add_mul,add_mul,
    ← mul_assoc,← mul_assoc,T_live,mul_assoc _ (live d),live_T]

end StrictPolya.Rows
end
end

/-! ## Kernels of restricted head blocks -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

variable {d n : ℕ} {Ω : Set (Ambient d)}

theorem entry_blockDiagonal_left (b : Index n → ScalarOp d) (D : Operator d n) (i l : Index n) :
    pairedFiniteBlockEntry (pairedFiniteBlockDiagonal b * D) i l =
      b i * pairedFiniteBlockEntry D i l := rfl

theorem entry_blockDiagonal_right (D : Operator d n) (b : Index n → ScalarOp d) (i l : Index n) :
    pairedFiniteBlockEntry (D * pairedFiniteBlockDiagonal b) i l =
      pairedFiniteBlockEntry D i l * b l := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [pairedFiniteBlockEntry_apply,mul_apply_eq_comp]
  apply congrArg (fun x => D x i)
  apply PiLp.ext
  intro j
  simp only [pairedFiniteBlockDiagonal_apply,PiLp.single_apply]
  split
  · subst j; rfl
  · exact map_zero _

theorem entry_project {s t : Index n → Set (Ambient d)}
    (hs : ∀ i, MeasurableSet (s i)) (ht : ∀ i, MeasurableSet (t i))
    (D : Operator d n) (i l : Index n) :
    pairedFiniteBlockEntry (rowProjection hs * D * rowProjection ht) i l =
      (maskOn (hs i)).op * pairedFiniteBlockEntry D i l * (maskOn (ht l)).op := by
  rw [rowProjection,rowProjection,entry_blockDiagonal_right,entry_blockDiagonal_left]

def restrictKernel (s t : Set (Ambient d)) (k : Kernel d) : Kernel d :=
  fun ξ η => if ξ ∈ s ∧ η ∈ t then k ξ η else 0

theorem HasKernel.project {s t : Set (Ambient d)} {A : ScalarOp d} {k : Kernel d}
    (h : HasKernel A k) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    HasKernel ((maskOn hs).op * A * (maskOn ht).op) (restrictKernel s t k) := by
  apply HasKernel.congr ((h.mul_left (maskOn hs)).mul_right (maskOn ht))
  intro ξ η
  by_cases hξ : ξ ∈ s
  · by_cases hη : η ∈ t <;> simp [restrictKernel,hξ,hη]
  · simp [restrictKernel,hξ]

variable (hs : MeasurableSet Ω) (hd : 100000000 ≤ d)

theorem retained_diagonal (i : Index (4*d)) :
    pairedFiniteBlockEntry (retained hs hd) i i = 0 := by
  rw [retained,headProjection,entry_project,derivativeOffDiag,derivativeDiagonal,entry_offDiagonal,
    ite_eq_left rfl,mul_zero,zero_mul]

theorem discarded_diagonal (i : Index (4*d)) :
    pairedFiniteBlockEntry (discarded hs hd) i i = 0 := by
  rw [discarded,entry_sub,retained_diagonal,live,entry_project,derivativeOffDiag,derivativeDiagonal,
    entry_offDiagonal,ite_eq_left rfl,mul_zero,zero_mul,sub_zero]

variable [IsFiniteMeasure (volume.restrict Ω)]

def retainedKernel (i l : Index (4*d)) : Kernel d :=
  restrictKernel (headSupport i) (headSupport l)
    (rowKernel Ω (majorant hd) (correctedCoefficient hd (fields hd) i l))

theorem retained_kernel (i l : Index (4*d)) (hil : i ≠ l) :
    HasKernel (pairedFiniteBlockEntry (retained hs hd) i l)
      (retainedKernel (Ω := Ω) hd i l) := by
  rw [retained,headProjection,entry_project]
  exact (offDiagonal_kernel hs hd (fields hd) i l hil).project _ _

theorem discarded_kernel (i l : Index (4*d)) (hil : i ≠ l) :
    HasKernel (pairedFiniteBlockEntry (discarded hs hd) i l)
      (fun ξ η =>
        ((restrictKernel (support i) (support l)
          (rowKernel Ω (majorant hd) (correctedCoefficient hd (fields hd) i l))) ξ η) -
        retainedKernel (Ω := Ω) hd i l ξ η) := by
  rw [discarded,entry_sub,live,entry_project]
  exact ((offDiagonal_kernel hs hd (fields hd) i l hil).project _ _).sub
    (retained_kernel hs hd i l hil)

end StrictPolya.Rows
end
end

/-! ## Full head rows and plane-wave modulations -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Complex

variable {d : ℕ} {Ω : Set (Ambient d)}

def fullHeadSupport (i : Index (4*d)) : Set (Ambient d) := {ξ | ξ ∈ support i ∧ head i}

theorem fullHeadSupport_measurable (i : Index (4*d)) : MeasurableSet (fullHeadSupport i) := by
  by_cases h : head i
  · simpa [fullHeadSupport,h] using support_measurableSet i
  · simp [fullHeadSupport,h]

/-- The projection onto the head rows with their full, untruncated supports. -/
def fullHead (d : ℕ) : Operator d (4*d) := rowProjection (d := d) fullHeadSupport_measurable

@[simp] theorem adjoint_fullHead (d : ℕ) : adjoint (fullHead d) = fullHead d :=
  adjoint_rowProjection _

@[simp] theorem fullHead_idem (d : ℕ) : fullHead d * fullHead d = fullHead d :=
  rowProjection_mul _ _ (fun _ => Set.Subset.rfl)

@[simp] theorem headProjection_fullHead (d : ℕ) : headProjection d * fullHead d = headProjection d :=
  rowProjection_mul _ _ (fun _ _ h => ⟨h.1,h.2.2⟩)

@[simp] theorem fullHead_headProjection (d : ℕ) : fullHead d * headProjection d = headProjection d := by
  have h := congrArg adjoint (headProjection_fullHead d)
  rw [ContinuousLinearMap.mul_def,adjoint_comp,adjoint_fullHead,adjoint_headProjection] at h
  exact h

theorem planeWave_mem (q : Ambient d) :
    MemLp (planeWave q) ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound _ 1 (Filter.Eventually.of_forall fun ξ => (planeWave_norm q ξ).le)
  apply Continuous.aestronglyMeasurable
  unfold planeWave
  fun_prop

def modulate (q : Ambient d) : ScalarOp d :=
  boundedMultiplier _ ((planeWave_mem q).toLp _)

def modulation (q : Ambient d) : Operator d (4*d) :=
  pairedFiniteBlockDiagonal (fun _ => modulate q)

theorem modulate_coeFn (q : Ambient d) (u : Frequency d) :
    (modulate q u : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => planeWave q ξ * u ξ := by
  filter_upwards [boundedMultiplier_coeFn _ ((planeWave_mem q).toLp _) u,
    (planeWave_mem q).coeFn_toLp] with ξ h h'
  exact h.trans (congrArg (· * u ξ) h')

theorem planeWave_neg (q ξ : Ambient d) : planeWave (-q) ξ = conj (planeWave q ξ) := by
  rw [planeWave_conj,planeWave,inner_neg_right,ofReal_neg,neg_mul]

theorem planeWave_difference (q ξ η : Ambient d) :
    planeWave q ξ * conj (planeWave q η) = planeWave q (ξ-η) := by
  rw [planeWave_conj,planeWave,planeWave,inner_sub_left,ofReal_sub,sub_mul,
    sub_eq_add_neg,exp_add]

@[simp] theorem adjoint_modulate (q : Ambient d) : adjoint (modulate q) = modulate (-q) := by
  rw [modulate,boundedMultiplier_adjoint,modulate]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_star ((planeWave_mem q).toLp _),(planeWave_mem q).coeFn_toLp,
    (planeWave_mem (-q)).coeFn_toLp] with ξ h h₁ h₂
  rw [h,Pi.star_apply,h₁,h₂,Complex.star_def,planeWave_neg]

theorem modulate_add (p q : Ambient d) : modulate p * modulate q = modulate (p+q) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [modulate_coeFn p (modulate q v),modulate_coeFn q v,modulate_coeFn (p+q) v]
    with ξ h₁ h₂ h₃
  rw [mul_apply_eq_comp,h₁,h₂,h₃,← mul_assoc]
  simp only [planeWave,inner_add_right,ofReal_add,add_mul,exp_add]

@[simp] theorem modulate_zero : modulate (0 : Ambient d) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [modulate_coeFn 0 v] with ξ h
  simp [h,planeWave]

theorem modulate_commute (q : Ambient d) (b : RealSymbol d) :
    Commute (modulate q) b.op := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [modulate_coeFn q (b.op v),b.coeFn v,b.coeFn (modulate q v),
    modulate_coeFn q v] with ξ h₁ h₂ h₃ h₄
  rw [mul_apply_eq_comp,mul_apply_eq_comp,h₁,h₂,h₃,h₄,mul_left_comm]

@[simp] theorem adjoint_modulation (q : Ambient d) : adjoint (modulation q) = modulation (-q) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro u
  rw [adjoint_inner_left,PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [modulation,modulation,pairedFiniteBlockDiagonal_apply,pairedFiniteBlockDiagonal_apply,
    ← adjoint_modulate,adjoint_inner_left]

def modulationDifference (hs : MeasurableSet Ω) (hd : 100000000 ≤ d)
    (q : Ambient d) : Operator d (4*d) :=
  fullHead d * (modulation q * derivativeDiagonal hs hd * adjoint (modulation q) -
    derivativeDiagonal hs hd) * fullHead d

end StrictPolya.Rows
end
end

/-! ## Unitary diagonal modulations -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d n : ℕ}

theorem modulate_unitary (q : Ambient d) : modulate q ∈ unitary (ScalarOp d) := by
  constructor <;> simp [ContinuousLinearMap.star_eq_adjoint,modulate_add]

@[simp] theorem modulation_apply (q : Ambient d) (v : RowSpace d (4*d)) (i : Index (4*d)) :
    modulation q v i = modulate q (v i) := pairedFiniteBlockDiagonal_apply _ _ _

@[simp] theorem modulation_zero : modulation (0 : Ambient d) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  exact PiLp.ext (fun i => by simp)

theorem modulation_add (p q : Ambient d) : modulation p * modulation q = modulation (p+q) := by
  apply ContinuousLinearMap.ext
  intro v
  exact PiLp.ext (fun i => by
    rw [mul_apply_eq_comp,modulation_apply,modulation_apply,modulation_apply,← modulate_add,
      mul_apply_eq_comp])

theorem modulation_unitary (q : Ambient d) :
    modulation q ∈ unitary (Operator d (4*d)) := by
  constructor <;> simp [ContinuousLinearMap.star_eq_adjoint,modulation_add]

@[simp] theorem diagonal_blocks (b : Index n → ScalarOp d) :
    diagonal (pairedFiniteBlockDiagonal b) = pairedFiniteBlockDiagonal b := by
  unfold diagonal
  congr 1
  funext i
  apply ContinuousLinearMap.ext
  intro v
  simp [pairedFiniteBlockEntry_apply,pairedFiniteBlockDiagonal_apply]

@[simp] theorem modulation_diagonal (q : Ambient d) :
    diagonal (modulation q) = modulation q := diagonal_blocks _

theorem modulation_commute (q : Ambient d) (b : Index (4*d) → RealSymbol d) :
    Commute (modulation q) (pairedFiniteBlockDiagonal fun i => (b i).op) := by
  apply ContinuousLinearMap.ext
  intro v
  exact PiLp.ext (fun i => by
    rw [mul_apply_eq_comp,mul_apply_eq_comp,modulation_apply,pairedFiniteBlockDiagonal_apply,
      pairedFiniteBlockDiagonal_apply,modulation_apply]
    exact DFunLike.congr_fun (modulate_commute q (b i)).eq (v i))

end StrictPolya.Rows
end
end
