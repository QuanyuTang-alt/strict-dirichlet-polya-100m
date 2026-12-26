/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.AxisDomination
public import StrictPolya.Geometry.EllipseWeight
public import StrictPolya.Geometry.MissBounds
public import StrictPolya.Geometry.RadialTests
public import StrictPolya.Geometry.RowIntegral
import Mathlib.Tactic

/-! # Fixed shift integral of the scalar gradient and the rotation cost -/

/-! ## Retained coordinate boxes and their translated Gaussian probabilities -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

def retain (k : Fin (4*d)) : Fin ((axis k).val+1) → Fin d :=
  Fin.castLE (axis k).isLt

theorem retain_injective (k : Fin (4*d)) : Function.Injective (retain k) :=
  Fin.castLE_injective _

theorem retain_le (k : Fin (4*d)) (i : Fin ((axis k).val+1)) : retain k i ≤ axis k :=
  Nat.le_of_lt_succ i.isLt

theorem retain_surj (k : Fin (4*d)) (i : Fin d) (hi : i ≤ axis k) :
    ∃ j, retain k j = i :=
  ⟨⟨i.val,Nat.lt_succ_of_le hi⟩,rfl⟩

theorem prod_retain (k : Fin (4*d)) (f : Fin d → ℝ) :
    (∏ i, f (retain k i)) = ∏ i ∈ Finset.Iic (axis k), f i := by
  apply Finset.prod_bij (fun i _ => retain k i)
  · exact fun i _ => Finset.mem_Iic.mpr (retain_le k i)
  · exact fun _ _ _ _ h => retain_injective k h
  · intro i hi
    obtain ⟨j,rfl⟩ := retain_surj k i (Finset.mem_Iic.mp hi)
    exact ⟨j,Finset.mem_univ _,rfl⟩
  · exact fun _ _ => rfl

/-- Fill unretained coordinates with zero and undo the real shift on the prefix. -/
def unshift (k : Fin (4*d)) (a : Ambient d) (z : Ambient ((axis k).val+1)) : Ambient d :=
  WithLp.toLp 2 fun i => if h : i ≤ axis k then z ⟨i.val,Nat.lt_succ_of_le h⟩ - a i else 0

theorem unshift_continuous (k : Fin (4*d)) (a : Ambient d) : Continuous (unshift k a) := by
  suffices h : Continuous (fun (z : Ambient ((axis k).val+1)) (i : Fin d) =>
      if h : i ≤ axis k then z ⟨i.val,Nat.lt_succ_of_le h⟩ - a i else 0) from
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp h
  apply continuous_pi
  intro i
  by_cases h : i ≤ axis k
  · simp only [dite_eq_left h]
    fun_prop
  · simp only [dite_eq_right h]
    exact continuous_const

theorem unshift_retain (k : Fin (4*d)) (a : Ambient d) (ξ : Ambient d)
    (i : Fin d) (hi : i ≤ axis k) :
    unshift k a (retainCoords (retain k) (ξ+a)) i = ξ i := by
  simp only [unshift,WithLp.ofLp_toLp,dite_eq_left hi,retainCoords,retain,Fin.castLE_mk,
    PiLp.add_apply,Fin.eta,add_sub_cancel_right]

def prefixBox (k : Fin (4*d)) (A : Fin d → Set ℝ) : Set (Ambient d) :=
  {ξ | ∀ i : Fin d, i ≤ axis k → ξ i ∈ A i}

def shiftedSet (a : ℝ) (B : Set ℝ) := (fun x => x-a) ⁻¹' B

def shiftedBox (k : Fin (4*d)) (a : Ambient d) (A : Fin d → Set ℝ) :=
  coordinateBox (fun i => shiftedSet (a (retain k i)) (A (retain k i)))

theorem prefixBox_meas (k : Fin (4*d)) {A : Fin d → Set ℝ} (ha : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (prefixBox k A) := by
  simp only [prefixBox,ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (ha i).preimage (coord_lip i).continuous.measurable

theorem shiftedSet_meas (a : ℝ) {B : Set ℝ} (hb : MeasurableSet B) :
    MeasurableSet (shiftedSet a B) := hb.preimage (by fun_prop)

theorem shiftedBox_meas (k : Fin (4*d)) (a : Ambient d) {A : Fin d → Set ℝ}
    (ha : ∀ i, MeasurableSet (A i)) : MeasurableSet (shiftedBox k a A) :=
  measurableSet_coordinateBox fun _ => shiftedSet_meas _ (ha _)

theorem shiftedBox_mem {a ξ : Ambient d} {A : Fin d → Set ℝ} :
    retainCoords (retain k) (ξ+a) ∈ shiftedBox k a A ↔ ξ ∈ prefixBox k A := by
  constructor
  · intro h i hi
    obtain ⟨j,rfl⟩ := retain_surj k i hi
    have he := h j
    change (ξ (retain k j) + a (retain k j)) - a (retain k j) ∈ A (retain k j) at he
    rwa [add_sub_cancel_right] at he
  · intro h j
    change (ξ (retain k j) + a (retain k j)) - a (retain k j) ∈ A (retain k j)
    rw [add_sub_cancel_right]
    exact h _ (retain_le _ _)

theorem unshift_mem {a : Ambient d} {A : Fin d → Set ℝ} {z : Ambient ((axis k).val+1)}
    (h : z ∈ shiftedBox k a A) : unshift k a z ∈ prefixBox k A := by
  intro i hi
  change (if h : i ≤ axis k then z ⟨i.val,Nat.lt_succ_of_le h⟩ - a i else 0) ∈ A i
  rw [dite_eq_left hi]
  exact h ⟨i.val,Nat.lt_succ_of_le hi⟩

/-- Translated Gaussian probability on a single coordinate. -/
def gaussProb (a : ℝ) (B : Set ℝ) := ∫ x in B, gaussDensity (x+a)

theorem gaussProb_nonneg (a : ℝ) (B : Set ℝ) : 0 ≤ gaussProb a B :=
  integral_nonneg fun _ => (gaussDensity_pos _).le

theorem gaussProb_le_one (a : ℝ) (B : Set ℝ) : gaussProb a B ≤ 1 :=
  translated_probability_le_one a B

theorem gaussProb_eq (a : ℝ) {B : Set ℝ} (hb : MeasurableSet B) :
    ∫ x in shiftedSet a B, gaussDensity x = gaussProb a B := by
  simpa only [shiftedSet,sub_eq_add_neg,neg_add_cancel_right,add_neg_cancel_right,
    gaussProb] using! setIntegral_add_right (fun x => gaussDensity (x+a)) (-a) hb

def boxProb (k : Fin (4*d)) (a : Ambient d) (A : Fin d → Set ℝ) :=
  ∏ i ∈ Finset.Iic (axis k), gaussProb (a i) (A i)

theorem boxProb_nonneg (k : Fin (4*d)) (a : Ambient d) (A : Fin d → Set ℝ) :
    0 ≤ boxProb k a A := Finset.prod_nonneg fun _ _ => gaussProb_nonneg _ _

theorem boxProb_eq (k : Fin (4*d)) (a : Ambient d) {A : Fin d → Set ℝ}
    (ha : ∀ i, MeasurableSet (A i)) :
    (∫ z in shiftedBox k a A, ∏ i, gaussDensity (z i)) = boxProb k a A := by
  rw [shiftedBox,coordinateBox_integral (fun i => shiftedSet_meas _ (ha _))
    (fun _ => gaussDensity),boxProb,← prod_retain]
  exact Finset.prod_congr rfl fun _ _ => gaussProb_eq _ (ha _)

end Early

end StrictPolya
end
end

/-! ## Representation by the radial parameter and one extra linear functional -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

variable {A : Fin d → Set ℝ} {θ : ℝ}

/-- Restrictions on the retained coordinates that ensure the phase is in its strip. -/
structure AxisBox (k : Fin (4*d)) (A : Fin d → Set ℝ) : Prop where
  meas : ∀ i, MeasurableSet (A i)
  own : ∀ x ∈ A (axis k), Rows.sign k * x ∈ Icc (lowerEdge (axis k)) 2.4

def correction (a : Ambient d) (r : ℝ) := 2*r - ‖a‖^2 - 0.005*d

theorem center_shift (hd : 100000000 ≤ d) (a ξ : Ambient d) :
    clipUnit ((radialGap (ξ+a) + correction a ⟪ξ+a,a⟫_ℝ)/(0.002*d)) =
      centerTaper ξ := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [radialGap,correction,norm_add_sq_real,inner_add_left,real_inner_self_eq_norm_sq,
    centerTaper]
  congr 1
  field_simp
  ring

theorem lowered_eq (p : Line (some k)) (θ : ℝ) (ξ : Ambient d) :
    loweredRadius d (height k θ ^ 2) (centerScale p θ)
      (correction (p.shift (cos θ)) ⟪ξ+p.shift (cos θ),p.shift (cos θ)⟫_ℝ)
      (radialGap (ξ+p.shift (cos θ))) = (argument p θ ξ).re := by
  rw [loweredRadius,center_shift p.hd,argument_re,Line.lowered,Line.raw,centerScale]
  ring

def sectionArg (p : Line (some k)) (θ : ℝ) (s : ℝ)
    (z : Ambient ((axis k).val+1)) (r : ℝ) : ℂ :=
  horizontalArg (loweredRadius d (height k θ ^ 2) (centerScale p θ)
    (correction (p.shift (cos θ)) r) s)
      (phase p θ (unshift k (p.shift (cos θ)) z))

theorem sectionArg_cont (p : Line (some k)) (θ : ℝ) :
    Continuous (fun u : ℝ × Ambient ((axis k).val+1) × ℝ =>
      sectionArg p θ u.1 u.2.1 u.2.2) := by
  have hu := unshift_continuous k (p.shift (cos θ))
  have hp := (phase_lip p θ).continuous
  have hc := clipUnit_continuous
  unfold sectionArg horizontalArg loweredRadius correction
  fun_prop

theorem sectionArg_eq (p : Line (some k)) (θ : ℝ) (ξ : Ambient d) :
    sectionArg p θ (radialGap (ξ+p.shift (cos θ)))
      (retainCoords (retain k) (ξ+p.shift (cos θ)))
      ⟪ξ+p.shift (cos θ),p.shift (cos θ)⟫_ℝ = argument p θ ξ := by
  rw [sectionArg,lowered_eq,argument_re,phase,signedCoord,
    unshift_retain _ _ _ _ le_rfl,horizontalArg,argument]
  rfl

def evalTest (p : Line (some k)) (out : Bool) (θ : ℝ) (F : Test) (ξ : Ambient d) :=
  F (argument p θ ξ) (p.raw (cos θ) ξ) (angular k out ξ)

def sectionTest (p : Line (some k)) (out : Bool) (θ : ℝ) (F : Test) (s : ℝ)
    (z : Ambient ((axis k).val+1)) (r : ℝ) :=
  F (sectionArg p θ s z r) s (angular k out (unshift k (p.shift (cos θ)) z))

theorem sectionTest_eq (hk : firstList k = true)
    (p : Line (some k)) (out : Bool) (θ : ℝ) (F : Test) (ξ : Ambient d) :
    sectionTest p out θ F (radialGap (ξ+p.shift (cos θ)))
      (retainCoords (retain k) (ξ+p.shift (cos θ)))
      ⟪ξ+p.shift (cos θ),p.shift (cos θ)⟫_ℝ = evalTest p out θ F ξ := by
  rw [sectionTest,sectionArg_eq,angular_congr hk out (unshift_retain _ _ ξ)]
  rfl

theorem sectionTest_meas (hk : firstList k = true)
    (p : Line (some k)) (out : Bool) (θ : ℝ)
    {F : Test} {C : ℝ} (hF : RadialTest d (axis k) F C) :
    Measurable (fun u : ℝ × Ambient ((axis k).val+1) × ℝ =>
      sectionTest p out θ F u.1 u.2.1 u.2.2) := by
  have hu := unshift_continuous k (p.shift (cos θ))
  have ha := (angular_lip hk out).continuous
  have hh := hF.meas.comp ((sectionArg_cont p θ).measurable.prodMk
    (measurable_fst.prodMk ((ha.comp hu).measurable.comp (measurable_fst.comp measurable_snd))))
  exact hh

theorem sectionTest_cap (hθ : θ ∈ Ioo 0 π) (p : Line (some k)) (out : Bool)
    {F : Test} {C : ℝ} (hF : RadialTest d (axis k) F C)
    (hA : AxisBox k A) {z : Ambient ((axis k).val+1)}
    (hz : z ∈ shiftedBox k (p.shift (cos θ)) A) (r : ℝ) :
    IntegralCap volume (fun s => exp (-s) * sectionTest p out θ F s z r)
      (C/radialFactor (axis k)) := by
  have hi := unshift_mem hz
  have hx := hA.own _ (hi (axis k) le_rfl)
  have hp := phase_mem p (Ioo_subset_Icc_self hθ)
    (ξ:=unshift k (p.shift (cos θ)) z) hx
  exact hF.cap (height_sq_le p.hd k θ) (centerScale_mem p θ) hp
    (angular_bounds k out (unshift k (p.shift (cos θ)) z))
    (correction (p.shift (cos θ)) r)

end Early

end StrictPolya
end
end

/-! ## Localized d-dimensional Gaussian domination for early rows -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

variable {A : Fin d → Set ℝ} {θ : ℝ} {F : Test} {C : ℝ}

theorem loss_factor (hd : 100000000 ≤ d) {j : ℕ} (hj : j < earlyLength d) :
    exp (radialLoss d (j+1+1)) ≤ radialFactor j := by
  unfold radialFactor
  split
  · exact (exp_radialLoss_head hd (by omega)).le
  · exact (exp_radialLoss_early hd (by omega)).le

theorem evalTest_meas (hk : firstList k = true) (p : Line (some k)) (out : Bool) (θ : ℝ)
    (hF : RadialTest d (axis k) F C) :
    Measurable (evalTest p out θ F) :=
  hF.meas.comp ((argument_lip p θ).continuous.measurable.prodMk
    ((raw_lip p (cos θ)).continuous.measurable.prodMk
      (angular_lip hk out).continuous.measurable))

theorem evalTest_cap (hk : firstList k = true) (hj : (axis k).val < earlyLength d)
    (hθ : θ ∈ Ioo 0 π) (p : Line (some k)) (out : Bool)
    (hA : AxisBox k A) (hF : RadialTest d (axis k) F C) (hC : 0 ≤ C) :
    IntegralCap (angularFrequencyMeasure d)
      ((prefixBox k A).indicator (evalTest p out θ F))
      (phaseDensity d * boxProb k (p.shift (cos θ)) A * C) := by
  classical
  let a := p.shift (cos θ)
  let S := shiftedBox k a A
  have hS : MeasurableSet S := shiftedBox_meas k a hA.meas
  let g (s : ℝ) (z : Ambient ((axis k).val+1)) (r : ℝ) :=
    if z ∈ S then sectionTest p out θ F s z r else 0
  have gm : Measurable (fun u : ℝ × Ambient ((axis k).val+1) × ℝ => g u.1 u.2.1 u.2.2) :=
    Measurable.ite (hS.preimage (measurable_fst.comp measurable_snd))
      (sectionTest_meas hk p out θ hF) measurable_const
  have gp (s z r) : 0 ≤ g s z r := by
    unfold g
    split
    · exact hF.nonneg _ _ _
    · exact le_rfl
  have gi (z r) : Integrable (fun s => exp (-s) * g s z r) := by
    by_cases hz : z ∈ S
    · simp only [g,ite_eq_left hz]
      exact (sectionTest_cap hθ p out hF hA hz r).integrable
    · simp only [g,ite_eq_right hz,mul_zero]
      exact integrable_zero _ _ _
  let h (z : Ambient ((axis k).val+1)) :=
    (C/radialFactor (axis k)) * S.indicator (fun z => ∏ i, gaussDensity (z i)) z
  have hi : Integrable h := ((ambient_integrable_prod (f:=fun _ => gaussDensity)
    (fun _ => gaussDensity_integrable)).indicator hS).const_mul _
  have hle (z r) :
      (∫ s, exp (-s) * g s z r) * (∏ i, gaussDensity (z i)) ≤ h z := by
    by_cases hz : z ∈ S
    · simp only [g,ite_eq_left hz,h,indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_right (sectionTest_cap hθ p out hF hA hz r).le
        (Finset.prod_nonneg fun _ _ => (gaussDensity_pos _).le)
    · simp only [g,ite_eq_right hz,h,indicator_of_notMem hz,mul_zero,integral_zero,zero_mul,le_refl]
  have fm := (evalTest_meas hk p out θ hF).indicator (prefixBox_meas k hA.meas)
  have fp (ξ) : 0 ≤ (prefixBox k A).indicator (evalTest p out θ F) ξ :=
    indicator_nonneg (fun _ _ => hF.nonneg _ _ _) _
  have fle (ξ : Ambient d) :
      |(prefixBox k A).indicator (evalTest p out θ F) ξ| ≤
        g (radialGap (ξ+a)) (retainCoords (retain k) (ξ+a)) ⟪ξ+a,a⟫_ℝ := by
    rw [abs_of_nonneg (fp ξ)]
    simp only [g,S,shiftedBox_mem,a,sectionTest_eq hk,indicator,le_refl]
  have hn : (axis k).val+1+3 < d := by have := earlyLength_spare p.hd; omega
  obtain ⟨fi,hle'⟩ := angular_linear_translate hn (retain k) (retain_injective k)
    a a g gm gp gi hi hle fm fle
  refine ⟨fi,ae_of_all _ fp,hle'.trans ?_⟩
  unfold h
  rw [integral_const_mul,integral_indicator hS,boxProb_eq k a hA.meas]
  have hp := radialFactor_pos (axis k).val
  have hg := boxProb_nonneg k a A
  have hh := div_nonneg hC hp.le
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (loss_factor p.hd hj) (phaseDensity_nonneg d)) (mul_nonneg hh hg)) ?_
  unfold a
  exact le_of_eq (by field_simp)

end Early

end StrictPolya
end
end

/-! ## Coordinate support and collar rectangles for the incoming and outgoing symbols -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

variable {ξ : Ambient d} {out : Bool} {i : Fin d}

def rowBand (out : Bool) (j : ℕ) : Set ℝ :=
  if out then Icc (lowerEdge j) 2.4
  else Icc (lowerEdge j) (missEdge j) ∪ Icc 2.309998 2.4

def primaryBox (k : Fin (4*d)) (out : Bool) (i : Fin d) : Set ℝ :=
  if i = axis k then (fun x => Rows.sign k*x) ⁻¹' rowBand out (axis k)
  else {x | axisMiss i x}

def collarBox (k : Fin (4*d)) (out : Bool) (i j : Fin d) : Set ℝ :=
  if j = i then axisCollar k i else primaryBox k out j

theorem rowBand_meas (out : Bool) (j : ℕ) : MeasurableSet (rowBand out j) := by
  cases out
  · exact measurableSet_Icc.union measurableSet_Icc
  · exact measurableSet_Icc

theorem rowBand_range {j : ℕ} {x : ℝ} (h : x ∈ rowBand out j) :
    x ∈ Icc (lowerEdge j) 2.4 := by
  cases out
  · have hh := (lowerEdge_bounds j).2
    simp only [rowBand,Bool.false_eq_true,ite_false,mem_union,mem_Icc,missEdge] at h
    rcases h with h|h <;> constructor <;> linarith
  · exact h

theorem primaryBox_valid (k : Fin (4*d)) (out : Bool) : AxisBox k (primaryBox k out) where
  meas i := by
    unfold primaryBox
    split
    · exact (rowBand_meas _ _).preimage (by fun_prop)
    · exact measurableSet_axisMiss _
  own x h := by
    rw [primaryBox,ite_eq_left rfl,mem_preimage] at h
    exact rowBand_range h

theorem ownCollar_mem {x : ℝ} {j : ℕ} (hx : x ∈ ownCollar j) :
    x ∈ Icc (lowerEdge j) 2.4 := by
  have hp := (lowerEdge_bounds j).2
  simp only [ownCollar,priorCollar,entryCollar,mem_union,mem_Icc,missEdge] at hx
  rcases hx with (h|h)|(h|h) <;> constructor <;> linarith

theorem collarBox_valid (k : Fin (4*d)) (out : Bool) (i : Fin d) :
    AxisBox k (collarBox k out i) where
  meas j := by
    unfold collarBox
    split
    · exact axisCollar_measurable _ _
    · exact (primaryBox_valid k out).meas j
  own x h := by
    by_cases hi : axis k = i
    · subst i
      simp only [collarBox,axisCollar,lt_self_iff_false,ite_false] at h
      exact ownCollar_mem h
    · rw [collarBox,ite_eq_right hi] at h
      exact (primaryBox_valid k out).own _ h

theorem active_mem (hk : firstList k = true) (h : active k out ξ) :
    ξ ∈ prefixBox k (primaryBox k out) := by
  obtain ⟨hx,hm,hb⟩ := angular_constraints hk h.1
  intro i hi
  rcases hi.eq_or_lt with he|he
  · subst i
    rw [primaryBox,ite_eq_left rfl,mem_preimage]
    change signedCoord k ξ ∈ rowBand out (axis k)
    cases out
    · rcases hb rfl with h|h
      · exact Or.inl ⟨hx.1.le,h.le⟩
      · exact Or.inr ⟨h.le,hx.2.le⟩
    · exact Ioo_subset_Icc_self hx
  · rw [primaryBox,ite_eq_right he.ne]
    exact hm i he

theorem active_collar (hk : firstList k = true) (h : active k out ξ)
    (hc : ξ i ∈ axisCollar k i) : ξ ∈ prefixBox k (collarBox k out i) := by
  intro j hj
  by_cases he : j = i
  · subst j
    rw [collarBox,ite_eq_left rfl]
    exact hc
  · rw [collarBox,ite_eq_right he]
    exact active_mem hk h j hj

theorem active_collar_sum (hk : firstList k = true) (h : active k out ξ)
    (p : Line (some k)) (θ : ℝ) :
    (∑ i, collarCost p θ i ξ) ≤ ∑ i ∈ Finset.Iic (axis k),
      (prefixBox k (collarBox k out i)).indicator (profileCost p θ) ξ := by
  have he : (∑ i ∈ Finset.Iic (axis k), collarCost p θ i ξ) = ∑ i, collarCost p θ i ξ := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    exact indicator_of_notMem
      (fun hc => hi (Finset.mem_Iic.mpr (axisCollar_range (x:=ξ i) (k:=k) hc).1)) _
  rw [← he]
  apply Finset.sum_le_sum
  intro i _
  by_cases hc : ξ i ∈ axisCollar k i
  · rw [collarCost,indicator_of_mem hc,indicator_of_mem (active_collar hk h hc)]
  · rw [collarCost,indicator_of_notMem hc]
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _

end Early

end StrictPolya
end
end

/-! ## Collateral Gaussian bounds for short intervals and tails -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

variable {s t : Set ℝ} {σ : ℝ}

theorem gaussProb_mono (a : ℝ) (hst : s ⊆ t) : gaussProb a s ≤ gaussProb a t :=
  setIntegral_mono_set (gaussDensity_integrable.comp_add_right a).integrableOn
    (ae_of_all _ fun _ => (gaussDensity_pos _).le) (Eventually.of_forall hst)

theorem gaussProb_union (a : ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    gaussProb a (s ∪ t) ≤ gaussProb a s + gaussProb a t := by
  have hi := gaussDensity_integrable.comp_add_right a
  rw [gaussProb,gaussProb,gaussProb,← integral_indicator (hs.union ht),
    ← integral_indicator hs,← integral_indicator ht,← integral_add (hi.indicator hs) (hi.indicator ht)]
  apply integral_mono (hi.indicator (hs.union ht)) ((hi.indicator hs).add (hi.indicator ht))
  intro x
  simp only [Pi.add_apply,indicator]
  have hx : x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t := Iff.rfl
  split_ifs <;> first | tauto | linarith only [gaussDensity_pos (x+a)]

theorem gaussProb_neg (a : ℝ) (hs : MeasurableSet s) :
    gaussProb a ((fun x => -x) ⁻¹' s) = gaussProb (-a) s := by
  rw [gaussProb,gaussProb,← integral_indicator (hs.preimage measurable_neg),
    ← integral_indicator hs,← integral_neg_eq_self _ volume]
  apply integral_congr_ae
  filter_upwards with x
  have he : gaussDensity (-x+a) = gaussDensity (x+-a) := by
    rw [show -x+a = (-1)*(x+-a) by ring,gaussDensity_sign (by norm_num : |(-1:ℝ)| = 1)]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem (show -x ∈ (fun t => -t) ⁻¹' s by simpa using hx),
      indicator_of_mem hx,he]
  · rw [indicator_of_notMem (show -x ∉ (fun t => -t) ⁻¹' s by simpa using hx),
      indicator_of_notMem hx]

theorem gaussProb_sign (a : ℝ) (hσ : |σ| = 1) (hs : MeasurableSet s) :
    gaussProb a ((fun x => σ*x) ⁻¹' s) = gaussProb (σ*a) s := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
  · simp
  · simpa only [neg_one_mul] using gaussProb_neg a hs

theorem gaussDensity_le_max (x : ℝ) : gaussDensity x ≤ 0.565 := by
  rw [gaussDensity,div_le_iff₀ (by positivity)]
  have he := exp_le_one_iff.mpr (show -(x^2) ≤ 0 by exact neg_nonpos.mpr (sq_nonneg _))
  linarith only [he,sqrt_pi_bounds.1]

theorem gaussProb_interval (a : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    gaussProb a (Icc x y) ≤ 0.565*(y-x) := by
  have hc : IntegrableOn (fun _ : ℝ => (0.565:ℝ)) (Icc x y) :=
    integrableOn_const measure_Icc_lt_top.ne
  refine (setIntegral_mono_on (gaussDensity_integrable.comp_add_right a).integrableOn
    hc measurableSet_Icc (fun _ _ => gaussDensity_le_max _)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hxy),
    smul_eq_mul,mul_comm]

theorem gaussProb_tail {a x : ℝ} (h : 0.109 ≤ x+a) :
    gaussProb a (Ici x) ≤ 0.439 := by
  rw [gaussProb,integral_Ici_eq_integral_Ioi,gaussDensity_add_right]
  linarith only [gaussErf_0_109.1,gaussErf_strictMono.monotone h]

theorem priorCollar_prob (a : ℝ) (j : ℕ) :
    gaussProb a (priorCollar j) ≤ 0.565*2*0.000001 := by
  refine (gaussProb_union a measurableSet_Icc measurableSet_Icc).trans ?_
  rw [missEdge]
  exact (add_le_add (gaussProb_interval a (by linarith))
    (gaussProb_interval a (by norm_num))).trans (by linarith)

theorem ownCollar_prob (a : ℝ) (j : ℕ) :
    gaussProb a (ownCollar j) ≤ 0.565*4*0.000001 := by
  refine (gaussProb_union a (priorCollar_measurable j)
    (measurableSet_Icc.union measurableSet_Icc)).trans ?_
  refine (add_le_add (priorCollar_prob a j)
    (gaussProb_union a measurableSet_Icc measurableSet_Icc)).trans ?_
  refine (add_le_add le_rfl (add_le_add (gaussProb_interval a (by linarith))
    (gaussProb_interval a (by norm_num)))).trans ?_
  linarith

theorem axisCollar_prob (k : Fin (4*d)) (i : Fin d) (a : ℝ) :
    gaussProb a (axisCollar k i) ≤ 0.565*4*0.000001 := by
  unfold axisCollar
  split_ifs
  · have hm := priorCollar_measurable i.val
    have hs : (fun x : ℝ => |x|) ⁻¹' priorCollar i ⊆
        priorCollar i ∪ (fun x => -x) ⁻¹' priorCollar i := by
      intro x hx
      change |x| ∈ priorCollar i at hx
      rcases le_total 0 x with h|h
      · exact Or.inl (by rwa [abs_of_nonneg h] at hx)
      · rw [abs_of_nonpos h] at hx
        exact Or.inr hx
    refine ((gaussProb_mono a hs).trans (gaussProb_union a hm (hm.preimage measurable_neg))).trans ?_
    rw [gaussProb_neg a hm]
    linarith only [priorCollar_prob a i,priorCollar_prob (-a) i]
  · rw [gaussProb_sign a (sign_abs k) (ownCollar_measurable _)]
    exact ownCollar_prob _ _
  · norm_num [gaussProb]

end Early

end StrictPolya
end
end

/-! ## Mass estimates for arbitrary fixed real residual shifts -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


theorem IntegralCap.sum {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} {b : ι → ℝ} (h : ∀ i ∈ s, IntegralCap μ (f i) (b i)) :
    IntegralCap μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, b i) := by
  have hi (i) (hi : i ∈ s) := (h i hi).integrable
  refine ⟨integrable_finsetSum s hi,?_,?_⟩
  · have hp : ∀ᵐ x ∂μ, ∀ i ∈ (s : Set ι), 0 ≤ f i x :=
      (ae_ball_iff s.countable_toSet).mpr fun i hi => (h i hi).nonneg
    exact hp.mono fun _ hx => Finset.sum_nonneg hx
  · rw [integral_finsetSum s hi]
    exact Finset.sum_le_sum fun i hi => (h i hi).le

namespace Early
open Rows Multipliers Translation
variable {d : ℕ} {k : Fin (4*d)} {θ : ℝ} {z : ℂ}

theorem massCap_pos (j : ℕ) : 0 < massCap j := by
  unfold massCap
  split <;> norm_num

theorem radialCap_pos (j : ℕ) : 0 < radialCap j := by
  unfold radialCap derivCap
  split <;> norm_num

theorem profileCost_cap (hk : firstList k = true) (hj : (axis k).val < earlyLength d)
    (hθ : θ ∈ Ioo 0 π) (p : Line (some k)) (out : Bool) {A : Fin d → Set ℝ}
    (hA : AxisBox k A) :
    IntegralCap (angularFrequencyMeasure d) ((prefixBox k A).indicator (profileCost p θ))
      (phaseDensity d * boxProb k (p.shift (cos θ)) A * massCap (axis k)) :=
  evalTest_cap hk hj hθ p out hA (profileTest_bound p.hd (axis k)) (massCap_pos _).le

theorem radialCost_cap (hk : firstList k = true) (hj : (axis k).val < earlyLength d)
    (hθ : θ ∈ Ioo 0 π) (p : Line (some k)) (out : Bool) :
    IntegralCap (angularFrequencyMeasure d)
      ((prefixBox k (primaryBox k out)).indicator (radialCost p θ))
      (phaseDensity d * boxProb k (p.shift (cos θ)) (primaryBox k out) * radialCap (axis k)) :=
  evalTest_cap hk hj hθ p out (primaryBox_valid k out) (gradientTest_bound p.hd (axis k))
    (radialCap_pos _).le

theorem fixed_mass (hk : firstList k = true) (hj : (axis k).val < earlyLength d)
    (hθ : θ ∈ Ioo 0 π) (p : Line (some k)) (out : Bool) :
    IntegralCap (angularFrequencyMeasure d) (fun ξ => ‖scalar p out θ ξ‖^2)
      (phaseDensity d * boxProb k (p.shift (cos θ)) (primaryBox k out) * massCap (axis k)) := by
  have hh := profileCost_cap hk hj hθ p out (primaryBox_valid k out)
  apply hh.dominate ((scalar_lip hk hθ p out).continuous.measurable.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _)
  filter_upwards [hh.nonneg] with ξ hξ
  by_cases h : active k out ξ
  · rw [indicator_of_mem (active_mem hk h)]
    exact scalar_cost _ _ _ _
  · rw [scalar_inactive p θ h,norm_zero,zero_pow (by decide : 2 ≠ (0:ℕ))]
    exact hξ

theorem rescalar_meas (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (p : Line (some k)) (out : Bool) (z : ℂ) : Measurable (rescalar p out θ z) := by
  have hh := (scalar_lip hk hθ p out).continuous.measurable
  exact (measurable_const.mul hh).div (measurable_const.mul (measurable_const.sub hh))

theorem fixed_resolvent_mass (hk : firstList k = true) (hj : (axis k).val < earlyLength d)
    (hθ : θ ∈ Ioo 0 π) (p : Line (some k)) (out : Bool)
    (hzr : 0.9988 ≤ z.re) (hzi : 0 ≤ z.im) :
    IntegralCap (angularFrequencyMeasure d) (fun ξ => ‖rescalar p out θ z ξ‖^2)
      (phaseDensity d * boxProb k (p.shift (cos θ)) (primaryBox k out) * (23*gap k θ^3)) := by
  have hg := gap_pos p.hd k hθ
  have hh := evalTest_cap hk hj hθ p out (primaryBox_valid k out)
    (resolventTest_bound p.hd (axis k) z hg) (by positivity)
  apply hh.dominate ((rescalar_meas hk hθ p out z).norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _)
  filter_upwards [hh.nonneg] with ξ hξ
  by_cases h : active k out ξ
  · rw [indicator_of_mem (active_mem hk h),evalTest,resolventTest,argument_im]
    exact rescalar_cost hk hθ p hzr hzi h
  · rw [rescalar_inactive p θ z h,norm_zero,zero_pow (by decide : 2 ≠ (0:ℕ))]
    exact hξ

end Early

end StrictPolya
end
end

/-! ## Fixed Gradient -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 330000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

open Translation
variable {θ : ℝ}

def baseRate (d j : ℕ) := gradFactor d j * radialCap j + rotationCost j * massCap j

def collarRate (j : ℕ) := collarFactor * massCap j

def collarProb (k : Fin (4*d)) (a : Ambient d) (out : Bool) :=
  ∑ i ∈ Finset.Iic (axis k), boxProb k a (collarBox k out i)

theorem baseRate_nonneg (d j : ℕ) : 0 ≤ baseRate d j :=
  add_nonneg (mul_nonneg (by unfold gradFactor; positivity) (radialCap_pos _).le)
    (mul_nonneg (by unfold rotationCost; positivity) (massCap_pos _).le)

theorem collarRate_nonneg (j : ℕ) : 0 ≤ collarRate j :=
  mul_nonneg (by unfold collarFactor; positivity) (massCap_pos _).le

theorem collarProb_nonneg (k : Fin (4*d)) (a : Ambient d) (out : Bool) :
    0 ≤ collarProb k a out := Finset.sum_nonneg fun _ _ => boxProb_nonneg _ _ _

theorem gradDensity_meas (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (p : Line (some k)) (out : Bool) : Measurable (gradDensity p out θ) := by
  have hm : Measurable (gradMass (scalar p out θ)) :=
    Finset.measurable_sum _ (f:=fun i ξ => ‖partialD (scalar p out θ) i ξ‖^2)
      (fun i _ => (partialD_meas _ i).norm.pow_const _)
  exact hm.add (measurable_const.mul
    ((scalar_lip hk hθ p out).continuous.measurable.norm.pow_const 2))

theorem fixed_collars (hk : firstList k = true) (hj : (axis k).val < earlyLength d)
    (hθ : θ ∈ Ioo 0 π) (p : Line (some k)) (out : Bool) :
    IntegralCap (angularFrequencyMeasure d)
      (fun ξ => ∑ i ∈ Finset.Iic (axis k),
        (prefixBox k (collarBox k out i)).indicator (profileCost p θ) ξ)
      (phaseDensity d * collarProb k (p.shift (cos θ)) out * massCap (axis k)) := by
  rw [collarProb,Finset.mul_sum,Finset.sum_mul]
  exact IntegralCap.sum _ (f:=fun i =>
    (prefixBox k (collarBox k out i)).indicator (profileCost p θ))
    (fun i _ => profileCost_cap hk hj hθ p out (collarBox_valid k out i))

theorem fixed_grad (hk : firstList k = true) (hj : (axis k).val < earlyLength d)
    (hθ : θ ∈ Ioo 0 π) (p : Line (some k)) (out : Bool) :
    IntegralCap (angularFrequencyMeasure d) (gradDensity p out θ)
      (phaseDensity d * (baseRate d (axis k) * boxProb k (p.shift (cos θ)) (primaryBox k out)
        + collarRate (axis k) * collarProb k (p.shift (cos θ)) out)) := by
  have ha := (radialCost_cap hk hj hθ p out).const_mul
    (by unfold gradFactor; positivity : 0 ≤ gradFactor d (axis k))
  have hb := (profileCost_cap hk hj hθ p out (primaryBox_valid k out)).const_mul
    (by unfold rotationCost; positivity : 0 ≤ rotationCost (axis k))
  have hc := (fixed_collars hk hj hθ p out).const_mul
    (by unfold collarFactor; positivity : 0 ≤ collarFactor)
  have hh := (ha.add hb).add hc
  refine (hh.dominate (gradDensity_meas hk hθ p out).aestronglyMeasurable
    (ae_of_all _ (gradDensity_nonneg p out θ)) ?_).mono ?_
  · filter_upwards [gradDensity_ae hk hθ p out,hh.nonneg] with ξ hξ hp
    by_cases h : active k out ξ
    · rw [indicator_of_mem (active_mem hk h),indicator_of_mem (active_mem hk h)]
      exact (hξ.1 h).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (active_collar_sum hk h p θ) (by unfold collarFactor; positivity)))
    · rw [hξ.2 h]
      exact hp
  · unfold baseRate collarRate
    exact le_of_eq (by ring)

end Early

end StrictPolya
end
end
