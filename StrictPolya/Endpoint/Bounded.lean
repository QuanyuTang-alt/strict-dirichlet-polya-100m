/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Endpoint.Budget
public import StrictPolya.Frames.Invariant
public import StrictPolya.Residual.Restore
public import StrictPolya.Signed.Comparison
import Mathlib.Tactic

/-! # Counting at the normalized energy on a bounded open set -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 180000

namespace Closing
open Rows Frames
variable {d : ℕ} {Ω : Set (Ambient d)} (hd : 100000000 ≤ d)
variable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)

variable (ho : IsOpen Ω)
open StrictPolya.Random

def restored (ω : Sample d) :=
  N hd (Residual.correctedTrial hs hd) 1 ω - N hd (Residual.diagonalTrial hs hd) 1 ω

include hd hf ho

theorem deterministic (ω : Sample d) :
    (realDirichletCount ho hf ((d:ℝ)/2) : ℝ) - weylTerm Ω ((d:ℝ)/2) ≤
      Channel.counts hd ho.measurableSet 1 ω + Signed.changeAt hd ho.measurableSet ω +
        restored hd ho.measurableSet ω := by
  have h := deterministic_bound (hz ω) (hu ω) (realized hd ω) rfl ho hf
  apply h.trans_eq
  have he : Residual.correctedTrial ho.measurableSet hd ω =
      trialOperator ho.measurableSet hd (hz ω) := by
    rw [Residual.correctedTrial, Pi.add_apply]
    rfl
  simp only [Channel.counts,Signed.changeAt,restored,N,he,Residual.diagonalTrial]
  rw [show ∀ a b c e : ℝ, a+(b-c)+(e-b) = a+e-c by intros;ring]

theorem mean :
    (realDirichletCount ho hf ((d:ℝ)/2) : ℝ) - weylTerm Ω ((d:ℝ)/2) ≤
      Channel.averageCount hd ho.measurableSet 1 +
      (∫ ω, Signed.changeAt hd ho.measurableSet ω ∂Random.law d) +
      Residual.trialChange ho.measurableSet hd := by
  let := isFiniteMeasure_restrict.mpr hf.ne
  have ha := Channel.counts_int hd ho.measurableSet Level.mem_one
  have hb := Signed.change_int hd ho.measurableSet
  have hc : Integrable (restored hd ho.measurableSet) (Random.law d) :=
    Residual.trialChange_integrable ho.measurableSet hf hd
  have h := integral_mono (integrable_const _) ((ha.add hb).add hc) (deterministic hd hf ho)
  rw [integral_const,probReal_univ,one_smul,integral_add' (ha.add hb) hc,
    integral_add' ha hb] at h
  exact h

theorem rotated (U : Frame d) :
    (realDirichletCount ho hf ((d:ℝ)/2) : ℝ) - weylTerm Ω ((d:ℝ)/2) ≤
      Diagonal.separated hd ho.measurableSet U + Signed.changeMean hd ho.measurableSet U +
      Residual.trialChange (Channel.measurable ho.measurableSet U) hd := by
  have h := mean hd (finite_domain U ho.measurableSet hf) (open_domain U ho)
  rw [count_real U ho hf,weyl_preserved U ho.measurableSet] at h
  exact h

theorem bounded (hb : Bornology.IsBounded Ω)
    (hshort : MeanOrder hd (fun U => shortOperator (Channel.measurable ho.measurableSet U) hd)
      (0.879 * heatLoss Ω (shortTime d))) :
    (realDirichletCount ho hf ((d:ℝ)/2) : ℝ) ≤
      weylTerm Ω ((d:ℝ)/2) - 0.013 * heatLoss Ω (1/4) := by
  have h₁ := separated hd ho.measurableSet hf hb
  have h₂ := Signed.comparison hd ho.measurableSet hf
  have h₃ := Residual.restore ho.measurableSet hf hd hshort
  have h := ((((h₁.add h₂).add h₃).le (budget hd ho.measurableSet hf)).mono
    (g:=fun _ => (realDirichletCount ho hf ((d:ℝ)/2) : ℝ) - weylTerm Ω ((d:ℝ)/2))
    (rotated hd hf ho)).bound
  linarith only [h]

end Closing
end StrictPolya
end
end
