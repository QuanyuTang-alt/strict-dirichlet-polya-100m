/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Endpoint.Bounded
public import StrictPolya.Endpoint.Normalize
import Mathlib.Tactic

/-! # Scaling, exhaustion, and passage to a fixed eigenvalue index -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Closing
open Rows Frames
variable {d : ℕ} {Ω : Set (Ambient d)} (hd : 100000000 ≤ d)
variable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)

variable (ho : IsOpen Ω)
include hd hf ho

theorem global_bound {c E : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 0.013) (he : 0 < E)
    (hshort : ∀ {Δ : Set (Ambient d)} (hΔ : MeasurableSet Δ), volume Δ < ⊤ →
      MeanOrder hd (fun U => shortOperator (Channel.measurable hΔ U) hd)
        (0.879 * heatLoss Δ (shortTime d))) :
    (count Ω E : ℝ) ≤ upperTerm Ω c E := by
  by_contra! h
  obtain ⟨Δ,hΔ,hb,_,hfΔ,hv⟩ := normalized_violation (by omega : 0 < d) ho hf hc
    (hc'.trans (by norm_num)) he h
  have hx := bounded hd hfΔ hΔ hb (hshort hΔ.measurableSet hfΔ)
  exact (not_lt_of_ge (hx.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hc'
    (heatLoss_nonneg Δ (by norm_num))) _))) hv

theorem strict (hne : Ω.Nonempty) (j : ℕ) (hj : 1 ≤ j)
    (hcount : ∀ E : ℝ, 0 < E → (count Ω E : ℝ) ≤ upperTerm Ω (1/100) E) :
    4 * Real.pi ^ 2 * ((j : ℝ) / (omega d * vol Ω)) ^ (2 / (d : ℝ)) <
      eigenvalue Ω j := by
  cases j with
  | zero => omega
  | succ n =>
    have h := strict_at_index (by omega : 0 < d) ho hne hf n (by norm_num : (0:ℝ) < 1/100)
      (hcount _ (indexEnergy_pos n (ho.measure_pos volume hne) hf))
    rw [indexEnergy,mul_pow,show (2:ℝ)^2 = 4 by norm_num] at h
    exact h

end Closing
end StrictPolya
end
end
