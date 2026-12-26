/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Moments.Radial
import Mathlib.Tactic

/-! # Heat loss at the normalized energy

The factor in front of the Fourier integral is the angular volume of the
ball of squared radius d/2. The integral uses the unnormalized indicator.
-/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory
open scoped ENNReal

/-- Phase volume per unit spatial volume at energy d/2. -/
def phaseDensity (d : ℕ) : ℝ :=
  unitBallVolume d * ((d : ℝ) / 2) ^ ((d : ℝ) / 2) / (2 * Real.pi) ^ d

/-- Lost free heat content at time a, weighted by the normalized phase volume. -/
def heatLoss {d : ℕ} (Ω : Set (Ambient d)) (a : ℝ) : ℝ :=
  phaseDensity d * ∫ ξ, ‖domainFourierIndicator Ω ξ‖ ^ 2 *
    (1 - Real.exp (-a * ‖ξ‖ ^ 2)) ∂angularFrequencyMeasure d

variable {d : ℕ} {Ω : Set (Ambient d)} {a b : ℝ}

theorem phaseDensity_pos (hd : 0 < d) : 0 < phaseDensity d := by
  unfold phaseDensity
  have := unitBallVolume_pos d
  positivity

theorem phaseDensity_nonneg (d : ℕ) : 0 ≤ phaseDensity d := by
  unfold phaseDensity
  have := unitBallVolume_pos d
  positivity

theorem phaseDensity_mul_volume (Ω : Set (Ambient d)) :
    phaseDensity d * realVolume Ω = weylTerm Ω ((d : ℝ) / 2) := by
  unfold phaseDensity weylTerm
  ring

lemma integrable_heatLoss (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (ha : 0 ≤ a) :
    Integrable (fun ξ => ‖domainFourierIndicator Ω ξ‖ ^ 2 *
      (1 - Real.exp (-a * ‖ξ‖ ^ 2))) (angularFrequencyMeasure d) := by
  have hc := domainFourierIndicator_continuous hs hf
  refine (integrable_domainFourierIndicator_sq hs hf).mono' (by fun_prop) ?_
  apply Filter.Eventually.of_forall
  intro ξ
  have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ha) (sq_nonneg ‖ξ‖))
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h))]
  exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (Real.exp_pos _).le)

theorem heatLoss_nonneg (Ω : Set (Ambient d)) (ha : 0 ≤ a) : 0 ≤ heatLoss Ω a := by
  apply mul_nonneg (phaseDensity_nonneg _)
  apply integral_nonneg
  intro ξ
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _))))

theorem heatLoss_mono (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (ha : 0 ≤ a) (hab : a ≤ b) : heatLoss Ω a ≤ heatLoss Ω b := by
  apply mul_le_mul_of_nonneg_left _ (phaseDensity_nonneg _)
  refine integral_mono (integrable_heatLoss hs hf ha) (integrable_heatLoss hs hf (ha.trans hab)) ?_
  intro ξ
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hab) (sq_nonneg _))) _) (sq_nonneg _)

end StrictPolya
end
end
