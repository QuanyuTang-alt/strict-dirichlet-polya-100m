/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.RowIntegral
public import StrictPolya.Rows.ModulationBound
public import StrictPolya.Rows.TailMarginals
import Mathlib.Tactic

/-! # Charging the shorter list of rotations to the unrestricted endpoint -/

/-! ## Add a free coordinate to the early block of misses -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real

variable {d k : ℕ} {e : Fin k → Fin d} {q : ℝ}

theorem block_with_axis (hd : 100000000 ≤ d) (j : Fin d) :
    ∃ k, ∃ e : Fin k → Fin d, EarlyBlock e ∧ ∃ a, e a = j := by
  have hs := earlyLength_spare hd
  let b := Fin.castLE (show earlyLength d ≤ d by omega)
  have hb : EarlyBlock b := earlyBlock_castLE hd
  by_cases hj : j.val < earlyLength d
  · exact ⟨_,b,hb,hb.contains j hj⟩
  let e : Fin (earlyLength d + 1) → Fin d := Fin.cons j b
  refine ⟨_,e,⟨?_,le_rfl,?_⟩,0,Fin.cons_zero _ _⟩
  · have hne (i : Fin (earlyLength d)) : b i ≠ j := by
      intro h
      apply hj
      rw [← h]
      exact i.isLt
    intro x y
    induction x using Fin.cases <;> induction y using Fin.cases
    · exact fun _ => rfl
    · intro h
      simp only [e,Fin.cons_zero,Fin.cons_succ] at h
      exact (hne _ h.symm).elim
    · intro h
      simp only [e,Fin.cons_zero,Fin.cons_succ] at h
      exact (hne _ h).elim
    · intro h
      simp only [e,Fin.cons_succ] at h
      exact congrArg Fin.succ (hb.inj h)
  · intro i hi
    obtain ⟨a,ha⟩ := hb.contains i hi
    exact ⟨a.succ,(Fin.cons_succ _ _ a).trans ha⟩

theorem tilted_le_pair (hq : 0 ≤ q) (x : ℝ) :
    tiltedGaussian q x / tiltNormalizer q ≤ pairDensity 1 q x := by
  have hp := tiltNormalizer_pos hq
  rw [tiltedGaussian_shift,pairDensity,one_mul,div_le_iff₀ hp,mul_comm]
  refine mul_le_mul ?_ (tiltNormalizer_bounds hq).1 (exp_pos _).le
    (add_nonneg (gaussDensity_pos _).le (gaussDensity_pos _).le)
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (gaussDensity_pos _).le
  · rw [abs_of_nonpos h,← neg_add,gaussDensity_neg]
    exact le_add_of_nonneg_left (gaussDensity_pos _).le

theorem tilted_set_le_pair (hq : 0 ≤ q) (s : Set ℝ) :
    (∫ x in s, tiltedGaussian q x) / tiltNormalizer q ≤ ∫ x in s, pairDensity 1 q x := by
  rw [← integral_div]
  exact setIntegral_mono ((tiltedGaussian_integrable q).div_const _).integrableOn
    (pairDensity_integrable _ _).integrableOn (tilted_le_pair hq)

def freeAxis (e : Fin k → Fin d) (L : Finset (Fin k)) (a : Fin k) (s : Set ℝ)
    (i : Fin k) : Set ℝ := if i = a then s else coordinateMisses e L i

theorem freeAxis_measurable (e : Fin k → Fin d) (L : Finset (Fin k))
    (a : Fin k) {s : Set ℝ} (hs : MeasurableSet s) (i : Fin k) :
    MeasurableSet (freeAxis e L a s i) := by
  unfold freeAxis
  split
  · exact hs
  · exact measurableSet_coordinateMisses _ _ _

theorem freeAxis_mem {ξ : Ambient d} {a : Fin k} {s : Set ℝ} {L : Finset (Fin k)}
    (hx : ξ (e a) ∈ s) (hm : ∀ i ∈ L, axisMiss (e i) (ξ (e i))) :
    retainCoords e ξ ∈ coordinateBox (freeAxis e L a s) := by
  intro i
  rw [freeAxis]
  split
  next h => rw [h]; exact hx
  · exact (mem_coordinateMisses (e := e) (s := L) (z := retainCoords e ξ)).mpr hm i


end StrictPolya.Rows
end
end

/-! ## Gaussian measure of misses with one arbitrary coordinate -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real

variable {d k n : ℕ} {e : Fin k → Fin d}

theorem freeAxis_prob (hd : 100000000 ≤ d) (e : Fin k → Fin d)
    {L : Finset (Fin k)} (hL : ∀ i ∈ L, 50 ≤ (e i).val) {a : Fin k} (ha : a ∉ L)
    {s : Set ℝ} (hs : MeasurableSet s) :
    tiltedProbability e (coordinateBox (freeAxis e L a s)) ≤
      0.70^L.card * ∫ x in s, pairDensity 1 (shiftCap d (e a)) x := by
  let p := ∫ x in s, pairDensity 1 (shiftCap d (e a)) x
  let B : Fin k → ℝ := fun i => if i ∈ L then 0.70 else 1
  have hB : ∏ i, B i = 0.70^L.card := by
    unfold B
    rw [Finset.prod_ite_mem _ _ (fun _ => (0.70 : ℝ)),Finset.univ_inter,Finset.prod_const]
  rw [tiltedProbability_box e (freeAxis_measurable _ _ _ hs)]
  apply le_trans (b := ∏ i, B i * atAxis a p i)
  swap
  · rw [Finset.prod_mul_distrib,hB,prod_atAxis]
  refine Finset.prod_le_prod₀ (fun i _ => div_nonneg
    (integral_nonneg fun _ => (tiltedGaussian_pos _ _).le)
    (tiltNormalizer_pos (shiftCap_pos _ _).le).le) ?_
  intro i _
  have hq := shiftCap_pos d (e i)
  have ht := tiltNormalizer_pos hq.le
  by_cases hi : i = a
  · simp only [freeAxis,hi,ite_true,B,ha,ite_false,atAxis,one_mul]
    exact tilted_set_le_pair (shiftCap_pos _ _).le _
  by_cases hj : i ∈ L
  · simp only [freeAxis,hi,ite_false,B,coordinateMisses,hj,ite_true,atAxis,mul_one]
    exact (div_le_iff₀ ht).mpr ((tilted_miss_cap hd (hL i hj)).trans_eq (mul_comm _ _))
  · simp only [freeAxis,hi,ite_false,B,coordinateMisses,hj,atAxis,mul_one,
      setIntegral_univ,tiltedGaussian_integral]
    exact (div_self ht.ne').le

theorem freeAxis_list (hd : 100000000 ≤ d) (he : EarlyBlock e)
    (hn : n ≤ earlyLength d) (a : Fin k) :
    ∃ L : Finset (Fin k), a ∉ L ∧ n ≤ 50 + L.card + 1 ∧
      ∀ i ∈ L, 50 ≤ (e i).val ∧ (e i).val < n := by
  have hs := earlyLength_spare hd
  let r : Fin d := ⟨n,by omega⟩
  let l : Fin d := ⟨50,by omega⟩
  let B := Finset.Ico l r
  let S := B \ {e a}
  let L := S.preimage e he.inj.injOn
  have hL (i) : i ∈ L ↔ 50 ≤ (e i).val ∧ (e i).val < n ∧ e i ≠ e a := by
    rw [Finset.mem_preimage,Finset.mem_sdiff,Finset.mem_Ico,and_assoc,
      Finset.mem_singleton]
    rfl
  refine ⟨L,fun h => ((hL a).mp h).2.2 rfl,?_,fun i hi =>
    ⟨((hL i).mp hi).1,((hL i).mp hi).2.1⟩⟩
  have h₁ : L.card = S.card := by
    rw [Finset.card_preimage,Finset.filter_true_of_mem]
    intro i hi
    exact he.contains i (lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hi).1).2 hn)
  have h₂ : B.card = n - 50 := Fin.card_Ico l r
  have h₃ : B.card ≤ S.card + ({e a} : Finset _).card :=
    Finset.card_le_card_sdiff_add_card
  rw [Finset.card_singleton] at h₃
  omega


end StrictPolya.Rows
end
end

/-! ## Weighted majorant on a measurable free-coordinate test -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real

variable {d n : ℕ}

theorem freeAxis_price {m : ℕ} (hn : n ≤ 50 + m + 1) :
    10^50 * (0.70:ℝ)^50 * 0.70^m ≤ 10^51 * 0.70^n := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.70) (by norm_num) hn
  rw [pow_add,pow_add,pow_one] at h
  linarith only [h,pow_nonneg (by norm_num : (0:ℝ) ≤ 0.70) m]

theorem freeAxis_integral (hd : 100000000 ≤ d) (hn : n ≤ earlyLength d)
    {s : Set (Ambient d)} (hs : ∀ ξ ∈ s, ∀ i : Fin d, i.val < n → axisMiss i (ξ i))
    (j : Fin d) {t : Set ℝ} (ht : MeasurableSet t) (hx : ∀ ξ ∈ s, ξ j ∈ t) :
    (∫ ξ in s, rowMajorant ξ ∂angularFrequencyMeasure d) ≤
      phaseDensity d * (10^51 * 0.70^n) * ∫ x in t, pairDensity 1 (shiftCap d j) x := by
  obtain ⟨k,e,he,a,ha⟩ := block_with_axis hd j
  obtain ⟨L,hL,hcard,hmiss⟩ := freeAxis_list hd he hn a
  let C := coordinateBox (freeAxis e L a t)
  have hc : MeasurableSet C := measurableSet_coordinateBox (freeAxis_measurable _ _ _ ht)
  have hsub : s ⊆ retainCoords e ⁻¹' C := by
    intro ξ hξ
    apply freeAxis_mem
    · rw [ha]
      exact hx ξ hξ
    · intro i hi
      exact hs ξ hξ (e i) (hmiss i hi).2
  have hm := setIntegral_mono_set (s := s) (t := retainCoords e ⁻¹' C)
    (rowMajorant_integrable hd).integrableOn
    (ae_of_all _ fun ξ => rowMajorant_nonneg ξ)
    (ae_of_all _ fun _ => @hsub _)
  have hcoord := he.weighted_coordinate_law hd (m := 1) (Or.inl rfl) hc
  simp only [pow_one] at hcoord
  apply (hm.trans hcoord).trans
  have hprob := freeAxis_prob hd e (fun i hi => (hmiss i hi).1) hL ht
  rw [ha] at hprob
  have hv := phaseDensity_nonneg d
  have ht₁ := tilt_coefficient hd (m := 1) (Or.inl rfl)
  simp only [pow_one] at ht₁
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left ht₁ hv) hprob
    (tiltedProbability_nonneg _ _) (by positivity))
  have hg : 0 ≤ ∫ x in t, pairDensity 1 (shiftCap d j) x :=
    integral_nonneg (fun _ => pairDensity_nonneg zero_le_one _ _)
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (freeAxis_price hcard) hv) hg)


end StrictPolya.Rows
end
end

/-! ## Domination of the coordinate pushforward of a row measure -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real StrictPolya.Random

variable {d n : ℕ} {i : Index (4*d)} {hd : 100000000 ≤ d} {W c b : ℝ}

theorem pairDensity_measurable (c t : ℝ) : Measurable (pairDensity c t) :=
  measurable_const.mul ((gaussDensity_continuous.measurable.comp
    (measurable_id.add_const (-t))).add
    (gaussDensity_continuous.measurable.comp (measurable_id.add_const t)))

def axisPairMeasure (c t : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (pairDensity c t x))

theorem freeAxis_measure (hd : 100000000 ≤ d) (hn : n ≤ earlyLength d)
    (hs : ∀ ξ ∈ support i, ∀ l : Fin d, l.val < n → axisMiss l (ξ l))
    (hW : 0 ≤ W) (hw : ∀ ξ ∈ support i, wbar hd i ξ ≤ W)
    (j : Fin d) :
    (rowMeasure hd i).map (fun ξ => ξ j) ≤
      axisPairMeasure (W*(10^51*0.70^n)) (shiftCap d j) := by
  apply Measure.le_iff.mpr
  intro t ht
  have hm := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable
  rw [Measure.map_apply hm ht,← Measure.restrict_eq_self_of_ae_mem (rowMeasure_support hd i),
    Measure.restrict_apply (ht.preimage hm)]
  let s := (fun ξ : Ambient d => ξ j) ⁻¹' t ∩ support i
  have hsm : MeasurableSet s := (ht.preimage hm).inter (support_measurableSet i)
  have hv := phaseDensity_pos (d := d) (by omega)
  let q := shiftCap d j
  let r : ℝ := W*(10^51*0.70^n)
  have hr : 0 ≤ r := by unfold r; positivity
  have hg := freeAxis_integral hd hn (s := s) (fun ξ hξ => hs ξ hξ.2)
    j ht (fun _ hξ => hξ.1)
  rw [rowMeasure,axisPairMeasure,withDensity_apply _ hsm,withDensity_apply _ ht]
  simp_rw [ENNReal.coe_nnreal_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal (rowDensity_integrable hd i).integrableOn
    (ae_of_all _ fun ξ => (rowDensity hd i ξ).coe_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal (pairDensity_integrable r q).integrableOn
       (ae_of_all _ fun x => pairDensity_nonneg hr q x)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := (rowMajorant_integrable hd).const_mul W
  apply le_trans (setIntegral_mono_on (rowDensity_integrable hd i).integrableOn
    (h₁.div_const (phaseDensity d)).integrableOn hsm (fun ξ hξ => by
      rw [rowDensity_apply]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hw ξ hξ.2) (rowMajorant_nonneg _)) hv.le))
  rw [integral_div,integral_const_mul,div_le_iff₀ hv]
  have hp : ∀ x, pairDensity r q x = r * pairDensity 1 (shiftCap d j) x := by
    intro x
    unfold pairDensity q
    rw [one_mul]
  simp_rw [hp,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hg hW).trans_eq (by unfold r; ring)

theorem Mass.of_axisMeasure {j : Fin d} {t : ℝ} {f : ℝ → ℝ}
    (h : (rowMeasure hd i).map (fun ξ => ξ j) ≤ axisPairMeasure c t)
    (hc : 0 ≤ c) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hb : AxisCost (pairDensity c t) f b) :
    Mass hd i (fun ξ => f (ξ j)) b := by
  have hm := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable
  have hpos (x : ℝ) := mul_nonneg (pairDensity_nonneg hc t x) (hn x)
  apply Mass.of_lintegral (p := fun ξ => f (ξ j)) (hf.comp hm) (fun _ => hn _) ((integral_nonneg hpos).trans hb.2)
  rw [← lintegral_map hf.ennreal_ofReal hm]
  apply le_trans (lintegral_mono' h le_rfl)
  rw [axisPairMeasure,lintegral_withDensity_eq_lintegral_mul _
    (pairDensity_measurable _ _).ennreal_ofReal hf.ennreal_ofReal]
  simp_rw [Pi.mul_apply,← ENNReal.ofReal_mul (pairDensity_nonneg hc t _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hb.1 (ae_of_all _ hpos)]
  exact ENNReal.ofReal_le_ofReal hb.2


end StrictPolya.Rows
end
end

/-! ## Moments of a row with a prescribed set of earlier misses -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real StrictPolya.Random

variable {d n : ℕ} {i : Index (4*d)} {hd : 100000000 ≤ d} {A W c : ℝ}

theorem pairDensity_marginal (hd : 100000000 ≤ d) (j : Fin d)
    (hc : 0 ≤ c) (h : 2*c ≤ A) : AxisMarginal (pairDensity c (shiftCap d j)) A := by
  refine AxisMarginal.of_pair (pairDensity_measurable _ _)
    (pairDensity_nonneg hc _) hc (fun _ => le_rfl) h ?_
  have hq := pow_le_pow_left₀ (shiftCap_pos d j).le (shiftCap_le hd j) 2
  linarith only [mul_le_mul_of_nonneg_left hq hc,h,hc]

theorem RowBound.of_misses (hd : 100000000 ≤ d) (hn : n ≤ earlyLength d)
    (hs : ∀ ξ ∈ support i, ∀ l : Fin d, l.val < n → axisMiss l (ξ l))
    (hW : 0 ≤ W) (hw : ∀ ξ ∈ support i, wbar hd i ξ ≤ W)
    (hA : 0 < A) (h : 2*(W*(10^51*0.70^n)) ≤ A) :
    RowBound hd i univ d A := by
  have hv : 0 ≤ W*(10^51*0.70^n) := by positivity
  have h₁ := freeAxis_measure hd hn hs hW hw
  have h₂ := fun j => pairDensity_marginal hd j hv h
  refine ⟨MeasurableSet.univ,hA,?_,?_,?_⟩
  · rw [indicator_univ]
    let j : Fin d := ⟨0,by omega⟩
    exact Mass.of_axisMeasure (h₁ j) hv (f := fun _ => 1) measurable_const
      (fun _ => zero_le_one) (h₂ j).one
  · intro j _
    rw [indicator_univ]
    exact Mass.of_axisMeasure (h₁ j) hv (f := fun x => x^2) (measurable_id.pow_const 2)
      (fun _ => sq_nonneg _) (h₂ j).second
  · intro j _ f hf hfn hfi
    rw [indicator_univ,mul_right_comm]
    exact Mass.of_axisMeasure (h₁ j) hv hf hfn
      ((h₂ j).test (pairDensity_measurable _ _) (pairDensity_nonneg hv _) hfn hfi)


end StrictPolya.Rows
end
end

/-! ## Root-mass allowances for rows after the first three thousand -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real StrictPolya.Random Multipliers

variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)}

def rowSteps (i : Index (4*d)) := i.elim (4*d) (fun k => k.val+1)

theorem rowSteps_pos (hd : 100000000 ≤ d) (i : Index (4*d)) : 0 < rowSteps i := by
  cases i <;> simp only [rowSteps,Option.elim_none,Option.elim_some] <;> omega

theorem rowSteps_le (i : Index (4*d)) : rowSteps i ≤ 4*d := by
  cases i <;> simp only [rowSteps,Option.elim_none,Option.elim_some] <;> omega

def outsideStep (n : ℕ) : ℝ := if 3000 ≤ n then 2 * 0.93^n else 0

def outerPrice (i : Index (4*d)) : ℝ :=
  10^30 * (1/(d:ℝ)^50 + i.elim 0 (fun k => outsideStep k.val))

theorem outsideStep_nonneg (n : ℕ) : 0 ≤ outsideStep n := by
  unfold outsideStep
  split <;> positivity

theorem outerPrice_floor (i : Index (4*d)) :
    10^30 * (1/(d:ℝ)^50) ≤ outerPrice i := by
  unfold outerPrice
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_add_of_nonneg_right
  cases i
  · exact le_rfl
  · exact outsideStep_nonneg _

theorem outerPrice_pos (hd : 100000000 ≤ d) (i : Index (4*d)) : 0 < outerPrice i := by
  have hp : 0 < d := by omega
  exact lt_of_lt_of_le (by positivity) (outerPrice_floor i)

theorem outerPrice_step (hi : ¬head (some k)) :
    10^30 * 0.93^(2*(k.val/2)) ≤ outerPrice (some k) := by
  have hu := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.93) (by norm_num)
    (by omega : k.val ≤ 2*(k.val/2) + 1)
  rw [pow_succ] at hu
  rw [outerPrice,Option.elim_some,outsideStep,ite_eq_left (Nat.le_of_not_gt hi)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  linarith only [hu,show 0 ≤ (0.93:ℝ)^k.val by positivity]

theorem outerPrice_early (hi : ¬head (some k)) (hf : firstList k = true) :
    2*(earlyWeight (axis k)*(10^51*0.70^(axis k).val)) ≤ outerPrice (some k)^2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (outerPrice_step hi) 2)
  rw [earlyWeight,axes_per_list k hf,mul_pow,←pow_mul (0.93:ℝ),show 2*(k.val/2)*2 = 4*(k.val/2)
    by omega,pow_mul]
  have h : (0.70/0.94:ℝ)^(k.val/2) ≤ (0.93^4:ℝ)^(k.val/2) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [div_pow] at h
  apply le_trans (mul_le_mul (show (2:ℝ) ≤ 2 by norm_num)
    (show 10^5 / (0.94:ℝ)^(k.val/2) * (10^51 * 0.70^(k.val/2)) =
      10^56 * (0.70^(k.val/2) / 0.94^(k.val/2)) by ring).le
    (by positivity) (by norm_num))
  rw [← mul_assoc]
  exact mul_le_mul (by norm_num) h (by positivity) (by positivity)

theorem outerPrice_late (hd : 100000000 ≤ d) (i : Index (4*d)) :
    2*(lateWeight d*(10^51*0.70^(earlyLength d))) ≤ outerPrice i ^ 2 := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (outerPrice_floor i) 2)
  rw [lateWeight]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (miss_decay_bound hd) (by norm_num)) (by positivity))
    (by norm_num))
  rw [show 106 = 50*2 + (3+3) by norm_num,pow_add,pow_add,pow_mul]
  field_simp
  nlinarith only [one_le_pow₀ hd' (n := 3)]


end StrictPolya.Rows
end
end

/-! ## Complete outer-row marginal estimates -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real StrictPolya.Random Multipliers

variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)}

theorem wbar_of_constant (hd : 100000000 ≤ d) {C : ℝ}
    (h : ∀ ω ξ, cost hd i ω ξ = C) {ξ : Ambient d} (hx : ξ ∈ support i) :
    wbar hd i ξ = C := by
  rw [wbar_support,dite_eq_left hx,meanMap_apply]
  simp [h]

theorem rowBound_outer (hd : 100000000 ≤ d) (hi : ¬head i) :
    RowBound hd i univ d (outerPrice i ^ 2) := by
  have hw : 0 ≤ lateWeight d := by unfold lateWeight; positivity
  have hp := sq_pos_of_pos (outerPrice_pos hd i)
  cases i with
  | none =>
    refine RowBound.of_misses hd le_rfl (fun _ h j _ => central_miss h j) hw ?_ hp
      (outerPrice_late hd _)
    intro ξ hx
    exact (wbar_of_constant hd (fun _ _ => rfl) hx).le
  | some k =>
    cases hf : firstList k with
    | false =>
      refine RowBound.of_misses hd le_rfl (fun _ h j _ => secondList_miss h hf j) hw ?_ hp
        (outerPrice_late hd _)
      intro ξ hx
      apply le_of_eq
      refine wbar_of_constant hd ?_ hx
      intro ω x
      simp only [cost,Line.costMap,hf,reduceCtorEq,dite_false,ContinuousMap.const_apply]
    | true =>
      have hj : ¬(axis k).val < 1500 := by
        rw [axes_per_list k hf]
        change ¬k.val < 3000 at hi
        omega
      by_cases he : (axis k).val < earlyLength d
      · refine RowBound.of_misses hd he.le (fun _ h j hj => firstList_miss h hf j hj)
          (by unfold earlyWeight; positivity) ?_ hp (outerPrice_early hi hf)
        intro ξ hx
        apply le_of_eq
        refine wbar_of_constant hd ?_ hx
        intro ω x
        simp only [cost,Line.costMap,hf,hj,he,dite_true,dite_false,ite_true,
          ContinuousMap.const_apply]
      · refine RowBound.of_misses hd le_rfl
          (fun _ h j hj => firstList_miss h hf j (hj.trans_le (le_of_not_gt he))) hw ?_ hp
          (outerPrice_late hd _)
        intro ξ hx
        apply le_of_eq
        refine wbar_of_constant hd ?_ hx
        intro ω x
        simp only [cost,Line.costMap,hf,hj,he,dite_true,dite_false,ite_false,
          ContinuousMap.const_apply]


end StrictPolya.Rows
end
end

/-! ## Geometric sums over the omitted rows -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ}

theorem outsideStep_sum (n : ℕ) :
    (∑ i : Fin n, outsideStep i.val) ≤ 1e-90 := by
  rw [Fin.sum_univ_eq_sum_range]
  unfold outsideStep
  rw [← Finset.sum_filter,← Finset.mul_sum,
    show (Finset.range n).filter (fun k => 3000 ≤ k) = Finset.Ico 3000 n by
      ext k
      simp [and_comm]]
  refine (mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num)
    (by norm_num)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [show 3000 = 100*30 by norm_num,pow_mul]
  have hs : (0.93:ℝ)^100 ≤ 1/1250 := by norm_num
  exact le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs _) (by norm_num))
    (by norm_num)) (by norm_num)

theorem outsideStep_weighted (n : ℕ) :
    ∑ i : Fin n, ((i.val:ℝ)+1)*outsideStep i.val ≤ 500 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ((j:ℝ)+1)*outsideStep j)]
  have h := geom_indexed_sum (f := outsideStep) (p := 0.93) (a := 2)
    (b := 0) (by norm_num) (by norm_num) (by norm_num) le_rfl n (fun j _ => by
      unfold outsideStep
      split
      · exact le_rfl
      · positivity)
  simp only [add_zero] at h
  exact h.trans (by norm_num)

theorem floor_sum (hd : 100000000 ≤ d) :
    (4*(d:ℝ)+1)*(4*(d:ℝ))*(1/(d:ℝ)^50) ≤ 1e-100 := by
  have hd' : 100000000 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith only [hd']
  have h : (4*(d:ℝ)+1)*(4*(d:ℝ)) ≤ 20*(d:ℝ)^2 := by
    nlinarith only [hd']
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/(d:ℝ)^50)).trans
  rw [show 50 = 48+2 by norm_num,pow_add]
  have h₁ := pow_le_pow_left₀ (by norm_num) hd' 48
  field_simp
  linarith only [h₁]

theorem outerPrice_sum (hd : 100000000 ≤ d) :
    (∑ i : Index (4*d), outerPrice i) ≤ 1e-59 := by
  have hd' : 100000000 ≤ (d:ℝ) := by exact_mod_cast hd
  have hf : (4*(d:ℝ)+1)*(1/(d:ℝ)^50) ≤ 1e-100 := by
    refine le_trans ?_ (floor_sum hd)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (by linarith only [hd'])) (by positivity)
  unfold outerPrice
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_option,Fintype.card_fin,Fintype.sum_option]
  simp only [Option.elim_none,Option.elim_some,zero_add,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hf,outsideStep_sum (4*d)]

theorem outerPrice_weighted (hd : 100000000 ≤ d) :
    (∑ i : Index (4*d), (rowSteps i:ℝ)*outerPrice i) ≤ 1e33 := by
  have hf : ∑ i : Index (4*d), (rowSteps i:ℝ)*(1/(d:ℝ)^50) ≤ 1e-100 := by
    refine (Finset.sum_le_card_nsmul _ _ (4*(d:ℝ)*(1/(d:ℝ)^50)) (fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast rowSteps_le i) (by positivity))).trans ?_
    rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_option,Fintype.card_fin,← mul_assoc]
    push_cast
    exact floor_sum hd
  have hs : ∑ i : Index (4*d), (rowSteps i:ℝ)*i.elim 0 (fun k => outsideStep k.val) ≤ 500 := by
    rw [Fintype.sum_option]
    simpa only [rowSteps,Option.elim_none,Option.elim_some,mul_zero,zero_add,
      Nat.cast_add,Nat.cast_one] using outsideStep_weighted (4*d)
  unfold outerPrice
  simp_rw [mul_left_comm (↑(rowSteps _)) ((10:ℝ)^30),mul_add (rowSteps _ : ℝ)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  linarith only [hf,hs]


end StrictPolya.Rows
end
end

/-! ## A common allowance for retained and omitted endpoints -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

variable {d : ℕ} {i : Index (4*d)} {hd : 100000000 ≤ d} {n : ℕ}
    {Z Z' : Set (Ambient d)} {A B : ℝ}

theorem Mass.subset {f : Ambient d → ℝ} (h : Mass hd i (Z.indicator f) A)
    (hf : Measurable f) (hn : ∀ ξ, 0 ≤ f ξ) (hm : MeasurableSet Z') (hs : Z' ⊆ Z) :
    Mass hd i (Z'.indicator f) A := by
  refine h.dominated (hf.indicator hm) (indicator_nonneg (fun _ _ => hn _)) ?_
  intro ξ _
  by_cases hx : ξ ∈ Z'
  · rw [indicator_of_mem hx,indicator_of_mem (hs hx)]
  · rw [indicator_of_notMem hx]
    exact indicator_nonneg (fun _ _ => hn _) _

theorem RowBound.subset (h : RowBound hd i Z n A) (hm : MeasurableSet Z') (hs : Z' ⊆ Z) :
    RowBound hd i Z' n A := by
  refine ⟨hm,h.pos,h.one.subset measurable_const (fun _ => zero_le_one) hm hs,?_,?_⟩
  · intro j hj
    exact (h.second j hj).subset ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).pow
      2).measurable (fun _ => sq_nonneg _) hm hs
  · intro j hj f hf hn hi
    exact (h.density j hj f hf hn hi).subset (hf.comp
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable) (fun _ => hn _) hm hs

theorem RowBound.mono (h : RowBound hd i Z n A) (hle : A ≤ B) :
    RowBound hd i Z n B := by
  refine ⟨h.meas,h.pos.trans_le hle,h.one.mono hle,?_,?_⟩
  · intro j hj
    exact (h.second j hj).mono (mul_le_mul_of_nonneg_left hle (by norm_num))
  · intro j hj f hf hn hi
    exact (h.density j hj f hf hn hi).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by norm_num)) (integral_nonneg (fun x => hn x)))

def axisLimit (i : Index (4*d)) := if head i then 1500 else d

def headRoot (i : Index (4*d)) := signedPrice d (rootMass d) i

def blockRoot (i : Index (4*d)) := if head i then headRoot i else outerPrice i

def omittedRoot (i : Index (4*d)) :=
  if head i then 4e-15 * headRoot i else outerPrice i

theorem headRoot_eq {k : Fin (4*d)} (h : head (some k)) :
    headRoot (some k) = rootMass d (axis k) := signedPrice_head h _

theorem headRoot_pos (hi : head i) : 0 < headRoot i := by
  cases i with
  | none => exact (False.elim hi)
  | some k =>
    rw [headRoot_eq hi]
    exact rootMass_pos _ _

theorem headRoot_nonneg (i : Index (4*d)) : 0 ≤ headRoot i := by
  by_cases hi : head i
  · exact (headRoot_pos hi).le
  · rw [headRoot,signedPrice_off hi]

theorem blockRoot_pos (hd : 100000000 ≤ d) (i : Index (4*d)) : 0 < blockRoot i := by
  unfold blockRoot
  split
  next h => exact headRoot_pos h
  · exact outerPrice_pos hd i

theorem omittedRoot_pos (hd : 100000000 ≤ d) (i : Index (4*d)) : 0 < omittedRoot i := by
  unfold omittedRoot
  split
  next h => exact mul_pos (by norm_num) (headRoot_pos h)
  · exact outerPrice_pos hd i

theorem rowBound_all (hd : 100000000 ≤ d) (i : Index (4*d)) :
    RowBound hd i univ (axisLimit i) (blockRoot i ^ 2) := by
  by_cases hi : head i
  · cases i with
    | none => exact False.elim hi
    | some k =>
      rw [axisLimit,blockRoot,ite_eq_left hi,ite_eq_left hi,headRoot_eq hi,rootMass_sq]
      exact rowBound_head hd hi
  rw [axisLimit,blockRoot,ite_eq_right hi,ite_eq_right hi]
  exact rowBound_outer hd hi

theorem rowBound_omitted (hd : 100000000 ≤ d) (i : Index (4*d)) :
    RowBound hd i (headSupport i)ᶜ (axisLimit i) (omittedRoot i ^ 2) := by
  have hm := (headSupport_measurable i).compl
  by_cases hi : head i
  · cases i with
    | none => exact False.elim hi
    | some k =>
      rw [axisLimit,omittedRoot,ite_eq_left hi,ite_eq_left hi,headRoot_eq hi,
        mul_pow,rootMass_sq]
      have h := (rowBound_tail hd hi).mono (mul_le_mul_of_nonneg_right
        (by norm_num : (1e-29 : ℝ) ≤ (4e-15)^2) (baseMass_pos _ _).le)
      have he (ξ : Ambient d) (hx : ξ ∈ support (some k)) :
          ξ ∈ (headSupport (some k))ᶜ ↔ ξ ∈ (headWindow d)ᶜ := by
        simp only [headSupport,mem_compl_iff,mem_inter_iff,mem_ofPred_eq,hx,hi,
          true_and,and_true]
      have h' {p : Ambient d → ℝ} {b : ℝ} (hp : Measurable p) (hn : ∀ ξ, 0 ≤ p ξ)
          (g : Mass hd (some k) ((headWindow d)ᶜ.indicator p) b) :
          Mass hd (some k) ((headSupport (some k))ᶜ.indicator p) b := by
        refine g.dominated (hp.indicator hm) (indicator_nonneg (fun _ _ => hn _)) ?_
        intro ξ hx
        by_cases hx' : ξ ∈ (headSupport (some k))ᶜ
        · rw [indicator_of_mem hx',indicator_of_mem ((he ξ hx).mp hx')]
        · rw [indicator_of_notMem hx',indicator_of_notMem (mt (he ξ hx).mpr hx')]
      refine ⟨hm,h.pos,h' measurable_const (fun _ => zero_le_one) h.one,?_,?_⟩
      · intro j hj
        exact h' ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).pow 2).measurable
          (fun _ => sq_nonneg _) (h.second j hj)
      · intro j hj f hf hn hfi
        exact h' (hf.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable)
          (fun _ => hn _) (h.density j hj f hf hn hfi)
  rw [axisLimit,omittedRoot,ite_eq_right hi,ite_eq_right hi]
  exact (rowBound_outer hd hi).subset hm (subset_univ _)


end StrictPolya.Rows
end
end

/-! ## Summed costs of the full and omitted root allowances -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ}

theorem headRoot_sum (hd : 100000000 ≤ d) :
    (∑ i : Index (4*d), headRoot i) ≤ 22 := by
  unfold headRoot
  rw [sum_signedPrice hd]
  linarith only [rootMass_sum d]

theorem headRoot_weighted (hd : 100000000 ≤ d) :
    (∑ i : Index (4*d), (rowSteps i:ℝ) * headRoot i) ≤ 420 := by
  let b (n : ℕ) := ((n:ℝ) + 1)*rootMass d n
  have he (i : Index (4*d)) :
      (rowSteps i:ℝ)*headRoot i ≤ 2 * signedPrice d b i := by
    by_cases hi : head i
    · cases i with
      | none => exact False.elim hi
      | some k =>
        rw [headRoot_eq hi,signedPrice_head hi,rowSteps,Option.elim_some]
        unfold b
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (rootMass_pos _ _).le
        rw [axes_per_list k (head_first hd hi)]
        exact_mod_cast (by omega : k.val + 1 ≤ 2*(k.val/2+1))
    · rw [headRoot,signedPrice_off hi,signedPrice_off hi,mul_zero,mul_zero]
  refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
  rw [← Finset.mul_sum,sum_signedPrice hd]
  unfold b
  linarith only [rootMass_weighted d]

theorem omittedRoot_sum (hd : 100000000 ≤ d) :
    (∑ i : Index (4*d), omittedRoot i) ≤ 1e-13 := by
  have he (i : Index (4*d)) : omittedRoot i ≤ 4e-15 * headRoot i + outerPrice i := by
    unfold omittedRoot
    split
    · exact le_add_of_nonneg_right (outerPrice_pos hd _).le
    · exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (headRoot_nonneg _))
  refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [headRoot_sum hd,outerPrice_sum hd]

theorem blockRoot_weighted (hd : 100000000 ≤ d) :
    (∑ i : Index (4*d), (rowSteps i:ℝ)*blockRoot i) ≤ 2e33 := by
  have he (i : Index (4*d)) :
      (rowSteps i:ℝ)*blockRoot i ≤ (rowSteps i:ℝ)*headRoot i + (rowSteps i:ℝ)*outerPrice i := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold blockRoot
    split
    · exact le_add_of_nonneg_right (outerPrice_pos hd _).le
    · exact le_add_of_nonneg_left (headRoot_nonneg _)
  refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
  rw [Finset.sum_add_distrib]
  linarith only [headRoot_weighted hd,outerPrice_weighted hd]

theorem omittedRoot_le (i : Index (4*d)) :
    omittedRoot i ≤ blockRoot i := by
  unfold omittedRoot blockRoot
  split
  · exact mul_le_of_le_one_left (headRoot_nonneg _) (by norm_num)
  · exact le_rfl


end StrictPolya.Rows
end
end

/-! ## Cut Price -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ}

def stepCount (i l : Index (4*d)) := min (rowSteps i) (rowSteps l)

theorem stepCount_pos (hd : 100000000 ≤ d) (i l : Index (4*d)) : 0 < stepCount i l :=
  lt_min (rowSteps_pos hd i) (rowSteps_pos hd l)

theorem stepCount_comm (i l : Index (4*d)) :
    stepCount i l = stepCount l i := min_comm _ _

def cutPrice (i l : Index (4*d)) :=
  1e5 * (omittedRoot i * ((rowSteps l:ℝ)*headRoot l) +
    ((rowSteps i:ℝ)*blockRoot i) * outerPrice l)

theorem cutPrice_le (hd : 100000000 ≤ d) (i l : Index (4*d)) :
    1e5 * (stepCount i l:ℝ)*omittedRoot i*blockRoot l ≤ cutPrice i l := by
  have ho := (omittedRoot_pos hd i).le
  have hb := (blockRoot_pos hd i).le
  have hp := (outerPrice_pos hd l).le
  have hh := headRoot_nonneg l
  rw [cutPrice,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases hl : head l
  · rw [blockRoot,ite_eq_left hl,mul_left_comm]
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (min_le_right _ _)) hh) ho
  · rw [blockRoot,ite_eq_right hl,← mul_assoc]
    apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr (min_le_left _ _))
      (omittedRoot_le i) ho (Nat.cast_nonneg _)) hp

theorem cutPrice_nonneg (hd : 100000000 ≤ d) (i l : Index (4*d)) :
    0 ≤ cutPrice i l := by
  refine le_trans ?_ (cutPrice_le hd i l)
  have ho := omittedRoot_pos hd i
  have hb := blockRoot_pos hd l
  positivity

theorem cutPrice_sum (hd : 100000000 ≤ d) :
    (∑ i : Index (4*d), ∑ l, cutPrice i l) ≤ 0.00001 := by
  have hh : 0 ≤ ∑ l : Index (4*d), (rowSteps l:ℝ)*headRoot l :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (headRoot_nonneg _))
  have hp : 0 ≤ ∑ l : Index (4*d), outerPrice l :=
    Finset.sum_nonneg (fun _ _ => (outerPrice_pos hd _).le)
  unfold cutPrice
  simp_rw [← Finset.mul_sum,Finset.sum_add_distrib]
  rw [← Finset.sum_mul_sum,← Finset.sum_mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul (omittedRoot_sum hd) (headRoot_weighted hd) hh (by norm_num))
      (mul_le_mul (blockRoot_weighted hd) (outerPrice_sum hd) hp (by norm_num)))
    (by norm_num : (0:ℝ) ≤ 1e5)).trans (by norm_num)

theorem cutPrice_sum_both (hd : 100000000 ≤ d) :
    (∑ i : Index (4*d), ∑ l, (cutPrice i l + cutPrice l i)) ≤ 0.00002 := by
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i l => cutPrice l i)]
  exact (add_le_add (cutPrice_sum hd) (cutPrice_sum hd)).trans (by norm_num)


end StrictPolya.Rows
end
end
