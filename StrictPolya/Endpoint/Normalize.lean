/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Endpoint.Correction
public import StrictPolya.Endpoint.Exhaustion
import Mathlib.Tactic

/-! # Reduction to bounded open sets at energy d/2

Both reductions preserve a strict violation of the corrected Weyl bound.
No regularity or connectedness of an open set is needed. -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set Filter
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {d : ℕ} {Ω : Set (Space d)} {c E : ℝ}

theorem bounded_violation (hd : 0 < d) (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (he : 0 < E) (h : upperTerm Ω c E < (count Ω E : ℝ)) :
    ∃ Δ : Set (Space d), IsOpen Δ ∧ Bornology.IsBounded Δ ∧ Δ.Nonempty ∧ volume Δ < ⊤ ∧
      ∃ r : ℝ, 0 < r ∧ upperTerm Δ c r < (count Δ r : ℝ) := by
  have hcont := upperTerm_continuousAt hd ho.measurableSet hf c he
  have hev : ∀ᶠ r in 𝓝[>] E, upperTerm Ω c r < (count Ω E : ℝ) :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h)
  obtain ⟨r, hr, hlt⟩ := ((show ∀ᶠ r in 𝓝[>] E, E < r from self_mem_nhdsWithin).and hev).exists
  obtain ⟨m, hm⟩ := (count_truncation ho hf hr).exists
  let Δ := Ω ∩ Metric.ball 0 (m : ℝ)
  have hΔ : Δ ⊆ Ω := inter_subset_left
  have hv := (upperTerm_mono hd hΔ hf hc hc' (he.trans hr)).trans_lt hlt
  have hbad : upperTerm Δ c r < (count Δ r : ℝ) := hv.trans_le (Nat.cast_le.mpr hm)
  have hne : Δ.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, upperTerm_empty, count_empty, Nat.cast_zero] at hbad
    exact lt_irrefl _ hbad
  exact ⟨Δ, ho.inter Metric.isOpen_ball, Metric.isBounded_ball.subset inter_subset_right,
    hne, (measure_mono hΔ).trans_lt hf, r, he.trans hr, hbad⟩

/-- A violation at positive energy would persist on a bounded open set after
dilation to d/2. The count can only increase along the trial-space map. -/
theorem normalized_violation (hd : 0 < d) (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (he : 0 < E) (h : upperTerm Ω c E < (count Ω E : ℝ)) :
    ∃ Δ : Set (Space d), ∃ hΔ : IsOpen Δ, Bornology.IsBounded Δ ∧ Δ.Nonempty ∧
      ∃ hfΔ : volume Δ < ⊤,
        weylTerm Δ ((d : ℝ) / 2) - c * heatLoss Δ (1/4) <
          (realDirichletCount hΔ hfΔ ((d : ℝ) / 2) : ℝ) := by
  obtain ⟨U, hu, hb, hn, hfu, r, hr, hbad⟩ := bounded_violation hd ho hf hc hc' he h
  let b := Real.sqrt (((d : ℝ) / 2) / r)
  have hpos : 0 < b := by unfold b; positivity
  let A := AxisSimilarity.dilation d hpos
  let Δ := A.P ⁻¹' U
  have hΔ : IsOpen Δ := hu.preimage A.P.continuous
  have hu' : 0 < volume U := hu.measure_pos volume hn
  have hv : volume Δ = A.k * volume U := A.volume_preimage hu.measurableSet
  have hp : 0 < volume Δ := hv.symm ▸ ENNReal.mul_pos A.hk.ne' hu'.ne'
  have hfΔ : volume Δ < ⊤ := hv.symm ▸ ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr A.hfin) hfu
  have hh : b ^ 2 * r = (d : ℝ) / 2 := by
    rw [show b ^ 2 = ((d : ℝ)/2)/r from Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hr.ne']
  refine ⟨Δ, hΔ, A.P.antilipschitzWith.isBounded_preimage hb, nonempty_of_measure_ne_zero hp.ne',
    hfΔ, ?_⟩
  rw [← upperTerm_half hd hΔ.measurableSet hfΔ, ← hh, upperTerm_eq hp hfΔ]
  have hw : weylTerm Δ (b^2*r) = weylTerm U r :=
    AxisSimilarity.dilation_weyl hpos hu.measurableSet hr
  have ha : heatDeficit Δ (b^2*r) = heatDeficit U r :=
    AxisSimilarity.dilation_deficit hd hpos hu.measurableSet hr
  rw [hw, ha, ← upperTerm_eq hu' hfu]
  rw [count_eq hu hfu] at hbad
  exact hbad.trans_le (Nat.cast_le.mpr (A.count_le hu hfu hfΔ r))

/-- A single inclusive estimate at the energy where the Weyl term equals
j forces a strict lower bound on the j-th mode. -/
theorem strict_at_index (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hf : volume Ω < ⊤) (n : ℕ) (hc : 0 < c)
    (h : (count Ω (indexEnergy Ω n) : ℝ) ≤ upperTerm Ω c (indexEnergy Ω n)) :
    indexEnergy Ω n < eigenvalue Ω (n+1) := by
  have hp := ho.measure_pos volume hne
  have hdef := (heatDeficit_bounds hd ho.measurableSet hp hf (indexEnergy_pos n hp hf)).1
  rw [count_eq ho hf, upperTerm_eq hp hf, weylTerm_indexEnergy hd n hp hf] at h
  rw [eigenvalue_eq hd ho hne hf]
  by_contra! hn
  have hm : ((n+1 : ℕ) : ℝ) ≤ (realDirichletCount ho hf (indexEnergy Ω n) : ℝ) :=
    Nat.cast_le.mpr ((realDirichletCount_ge_iff hd ho hne hf _ _).mpr hn)
  exact (not_lt_of_ge (hm.trans h)) (mul_lt_of_lt_one_left (by positivity)
    (sub_lt_self _ (mul_pos hc hdef)))

end StrictPolya
end
end
