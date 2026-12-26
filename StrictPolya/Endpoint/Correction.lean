/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Endpoint.Spectrum
public import StrictPolya.Heat
import Mathlib.Tactic

/-! # The corrected Weyl term

For a coefficient between zero and one, the corrected term is a positive
combination of volume and free heat content. It is therefore monotone in
the domain. This lets us use interior approximations without taking a
separate limit of the heat content along the exhaustion.
-/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set Filter
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {d : ℕ} {Ω Δ : Set (Space d)} {t E c : ℝ}

/-- Phase volume times the linear combination of volume and free heat content. -/
def upperTerm (Ω : Set (Space d)) (c E : ℝ) : ℝ :=
  omega d * E ^ ((d : ℝ) / 2) / (2 * Real.pi) ^ d *
    (vol Ω - c * (vol Ω - heatContent Ω ((d : ℝ) / (8 * E))))

theorem upperTerm_empty (d : ℕ) (c E : ℝ) : upperTerm (∅ : Set (Space d)) c E = 0 := by
  simp [upperTerm, vol, heatContent]

theorem upperTerm_eq (hp : 0 < volume Ω) (hf : volume Ω < ⊤) (c E : ℝ) :
    upperTerm Ω c E = (1 - c * heatDeficit Ω E) * weylTerm Ω E := by
  have hv := realVolume_pos hp hf
  change unitBallVolume d * E ^ ((d : ℝ) / 2) / (2 * Real.pi) ^ d *
    (realVolume Ω - c * (realVolume Ω - freeHeatContent Ω ((d : ℝ) / (8 * E)))) = _
  unfold heatDeficit weylTerm
  field_simp

theorem heatLoss_eq (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (ht : 0 < t) :
    heatLoss Ω t = phaseDensity d * (vol Ω - heatContent Ω t) := by
  have hi := integrable_domainFourierIndicator_sq hs hf
  have hcont := domainFourierIndicator_continuous hs hf
  have hgi : Integrable (fun ξ => Real.exp (-t * ‖ξ‖ ^ 2) *
      ‖domainFourierIndicator Ω ξ‖ ^ 2) (angularFrequencyMeasure d) := by
    apply hi.mono' (by fun_prop)
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _)))
  change _ = _ * (realVolume Ω - freeHeatContent Ω t)
  rw [freeHeatContent_eq_angular_integral Ω hf ht, ← integral_domainFourierIndicator_sq hs hf,
    ← integral_sub hi hgi]
  apply congrArg (phaseDensity d * ·)
  apply integral_congr_ae
  filter_upwards with ξ
  ring

theorem upperTerm_half (hd : 0 < d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (c : ℝ) :
    upperTerm Ω c ((d : ℝ) / 2) = weylTerm Ω ((d : ℝ) / 2) - c * heatLoss Ω (1 / 4) := by
  have h : (d : ℝ) / (8 * ((d : ℝ) / 2)) = 1 / 4 := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    field_simp
    ring
  rw [upperTerm, h, ← phaseDensity_mul_volume, heatLoss_eq hs hf (by norm_num)]
  change phaseDensity d * (vol Ω - c * (vol Ω - heatContent Ω (1 / 4))) =
    phaseDensity d * vol Ω - _
  ring

theorem heatContent_mono (h : Δ ⊆ Ω) (hf : volume Ω < ⊤) (ht : 0 < t) :
    heatContent Δ t ≤ heatContent Ω t := by
  let μ := (volume : Measure (Space d))
  let k (z : Space d × Space d) := freeHeatKernel d t (z.1 - z.2)
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa [μ] using hf⟩
  have hk : Integrable k ((μ.restrict Ω).prod (μ.restrict Ω)) := by
    apply Integrable.of_bound (by unfold k freeHeatKernel; fun_prop)
      ((4 * Real.pi * t) ^ (-(d : ℝ) / 2))
    filter_upwards with z
    rw [Real.norm_of_nonneg (freeHeatKernel_pos d ht _).le]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)))
  have hμ : μ.restrict Δ ≤ μ.restrict Ω := Measure.restrict_mono h le_rfl
  have hle := Measure.prod_mono hμ hμ
  have hk' := hk.mono_measure hle
  have : IsFiniteMeasure (μ.restrict Δ) := isFiniteMeasure_of_le _ hμ
  have hcomp := integral_mono_measure hle
    (Eventually.of_forall fun z => (freeHeatKernel_pos d ht (z.1-z.2)).le) hk
  rw [integral_prod k hk', integral_prod k hk] at hcomp
  exact hcomp

theorem upperTerm_mono (hd : 0 < d) (h : Δ ⊆ Ω) (hf : volume Ω < ⊤)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (he : 0 < E) : upperTerm Δ c E ≤ upperTerm Ω c E := by
  have hv : vol Δ ≤ vol Ω := ENNReal.toReal_mono hf.ne (measure_mono h)
  have ht := heatContent_mono h hf (heatTime_pos hd he)
  have hw : 0 < omega d := unitBallVolume_pos d
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hc'),
    mul_le_mul_of_nonneg_left ht hc]

theorem heatContent_continuousAt (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (ht : 0 < t) :
    ContinuousAt (heatContent Ω) t := by
  let F (s : ℝ) (ξ : Space d) := Real.exp (-s * ‖ξ‖ ^ 2) * ‖domainFourierIndicator Ω ξ‖ ^ 2
  have hc := domainFourierIndicator_continuous hs hf
  have h : ContinuousAt (fun s => ∫ ξ, F s ξ ∂angularFrequencyMeasure d) t := by
    apply continuousAt_of_dominated _ _ (integrable_domainFourierIndicator_sq hs hf)
    · filter_upwards with ξ
      unfold F
      fun_prop
    · filter_upwards with s
      unfold F
      fun_prop
    · filter_upwards [lt_mem_nhds ht] with s hs'
      filter_upwards with ξ
      unfold F
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs'.le) (sq_nonneg _)))
  apply h.congr
  filter_upwards [lt_mem_nhds ht] with s hs'
  exact (freeHeatContent_eq_angular_integral Ω hf hs').symm

theorem upperTerm_continuousAt (hd : 0 < d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (c : ℝ) (he : 0 < E) : ContinuousAt (upperTerm Ω c) E := by
  have hc : ContinuousAt (fun r : ℝ => (d : ℝ) / (8*r)) E :=
    by fun_prop (disch := positivity)
  have heat : ContinuousAt (fun r => heatContent Ω ((d : ℝ) / (8*r))) E :=
    (heatContent_continuousAt hs hf (heatTime_pos hd he)).comp (f := fun r : ℝ => (d : ℝ) / (8*r)) hc
  have hw : ContinuousAt (fun r : ℝ => omega d * r ^ ((d : ℝ) / 2) / (2 * Real.pi) ^ d) E := by
    fun_prop (disch := positivity)
  have hv : ContinuousAt (fun _ : ℝ => vol Ω) E := continuousAt_const
  have hcoef : ContinuousAt (fun _ : ℝ => c) E := continuousAt_const
  exact hw.mul (hv.sub (hcoef.mul (hv.sub heat)))

end StrictPolya
end
end
