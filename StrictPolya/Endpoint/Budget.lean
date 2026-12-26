/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Diagonal.Comparison
public import StrictPolya.Geometry.DiagonalBound
import Mathlib.Tactic

/-! # Combining the constants in the normalized counting estimate -/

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

def separation (Ω : Set (Ambient d)) :=
  0.049 * heatLoss Ω (1/4) + (Diagonal.pressureCost Ω +
    (64000 / ((d:ℝ)*levelWidth) * upperLoss Ω + 10^(-12:ℤ) * heatLoss Ω (1/4)))

def restoration (Ω : Set (Ambient d)) :=
  0.879 * heatLoss Ω (shortTime d) + 0.176 * upperLoss Ω +
    (0.00002 + 0.013 + 0.043) * heatLoss Ω (1/4)

include hd

theorem dimensional :
    65 / ((d:ℝ)*levelWidth^2) + 64000 / ((d:ℝ)*levelWidth) ≤ 0.557 := by
  have hn : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hh : 0 < levelWidth := by norm_num [levelWidth]
  have bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
      a / ((d:ℝ)*b) ≤ a / (100000000*b) :=
    div_le_div_of_nonneg_left ha (by positivity) (mul_le_mul_of_nonneg_right hn hb.le)
  refine (add_le_add (bound 65 _ (by norm_num) (pow_pos hh 2))
    (bound 64000 _ (by norm_num) hh)).trans ?_
  norm_num [levelWidth]

include hs hf

theorem separated (hb : Bornology.IsBounded Ω) :
    Expected (Frames.law d) (Diagonal.separated hd hs) (separation Ω) :=
  Diagonal.comparison hd hs hb hf (DiagonalPrice.bound hd hs hf)

theorem budget :
    separation Ω + 0.137 * upperLoss Ω + restoration Ω ≤ -0.013 * heatLoss Ω (1/4) := by
  have hi := upperLoss_nonneg hd hs hf
  have hm := mul_le_mul_of_nonneg_right (dimensional hd) hi
  have h := heatLoss_nonneg Ω (by norm_num : (0:ℝ) ≤ 1/4)
  have he : upperLoss Ω = heatLoss Ω (1/4) - heatLoss Ω (shortTime d) := rfl
  unfold separation Diagonal.pressureCost restoration
  norm_num
  linarith only [hm,hi,h,he]

end Closing
end StrictPolya
end
end
