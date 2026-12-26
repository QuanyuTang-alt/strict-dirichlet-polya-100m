/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import StrictPolya.Heat

/-! # Displacement weights and the width of the level interval -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000


def shortRadius : ℝ := 0.0142

def shortTime (d : ℕ) : ℝ := Real.pi ^ 2 / (2 * (d:ℝ) * shortRadius ^ 2)

def levelWidth : ℝ := 0.0018

variable {d : ℕ} {Ω : Set (Ambient d)}

def upperLoss (Ω : Set (Ambient d)) : ℝ := heatLoss Ω (1/4) - heatLoss Ω (shortTime d)

theorem shortTime_pos (hd : 100000000 ≤ d) : 0 < shortTime d := by
  have hd' : 0 < d := by omega
  unfold shortTime shortRadius
  positivity

theorem shortTime_lt (hd : 100000000 ≤ d) : shortTime d < 0.00025 := by
  have hd' : 100000000 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  unfold shortTime shortRadius
  rw [div_lt_iff₀ (by positivity)]
  have hpi := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
  linarith

theorem upperLoss_nonneg (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    0 ≤ upperLoss Ω := sub_nonneg.mpr (heatLoss_mono hs hf (shortTime_pos hd).le
      ((shortTime_lt hd).le.trans (by norm_num)))

theorem upperLoss_add (Ω : Set (Ambient d)) : upperLoss Ω + heatLoss Ω (shortTime d) =
    heatLoss Ω (1/4) := sub_add_cancel _ _

theorem upperLoss_le (hd : 100000000 ≤ d) (Ω : Set (Ambient d)) :
    upperLoss Ω ≤ heatLoss Ω (1/4) := sub_le_self _ (heatLoss_nonneg Ω (shortTime_pos hd).le)

end StrictPolya
end
end
