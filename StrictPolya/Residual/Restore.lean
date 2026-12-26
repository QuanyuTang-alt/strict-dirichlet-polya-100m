/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Channel.Group
public import StrictPolya.Field.Price
public import StrictPolya.Frames.Cosine
public import StrictPolya.Geometry.FrameTail
public import StrictPolya.Geometry.RowIntegral
public import StrictPolya.Pressure.Overlap
public import StrictPolya.Residual.FrameBound
public import StrictPolya.Residual.GaussianTotal
public import StrictPolya.Residual.Kernel
public import StrictPolya.Residual.Midpoint
public import StrictPolya.Rows.ModulationBound
public import StrictPolya.Rows.RetainedBound
import Mathlib.Tactic

/-! # Integrating the residual estimate and restoring the trial operator -/

/-! ## Identification of the independent Gaussian product measure -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set Rows
open scoped Classical
variable {k d : ℕ} {hd : 100000000 ≤ d}
attribute [local irreducible] prior heads partners tested necessary missCost scaleSum remaining magnitude totalEstimate


def productDensity (z : Ambient k) := ∏ i, gaussDensity (z i)

theorem productDensity_pos (z : Ambient k) : 0 < productDensity z :=
  Finset.prod_pos fun _ _ => gaussDensity_pos _

theorem productDensity_int (k : ℕ) : Integrable (productDensity (k:=k)) :=
  ambient_integrable_prod (f:=fun _ => gaussDensity) (fun _ => gaussDensity_integrable)

theorem productDensity_apply {s : Set (Fin k → ℝ)} (hs : MeasurableSet s) :
    (Measure.pi (fun _ : Fin k => gaussLaw)) s =
      ENNReal.ofReal (∫ z in (fun z : Ambient k => z.ofLp) ⁻¹' s, productDensity z) := by
  let μ : Measure (Ambient k) := volume.withDensity (fun z => ENNReal.ofReal (productDensity z))
  let f : Ambient k → Fin k → ℝ := WithLp.ofLp
  have hf : Measurable f := (PiLp.volume_preserving_ofLp (Fin k)).measurable
  have he (t : Set (Fin k → ℝ)) (ht : MeasurableSet t) :
      μ.map f t = ENNReal.ofReal (∫ z in f ⁻¹' t, productDensity z) := by
    rw [Measure.map_apply hf ht,ofReal_integral_eq_lintegral_ofReal
      (productDensity_int k).integrableOn
      (Eventually.of_forall fun z => (productDensity_pos z).le)]
    exact withDensity_apply' _ _
  refine Eq.trans ?_ (he s hs)
  suffices Measure.pi (fun _ : Fin k => gaussLaw) = μ.map f by rw [this]
  apply Measure.pi_eq
  intro A hA
  have hm : MeasurableSet (univ.pi A) :=
    (measurableSet_pi (countable_univ : (univ : Set (Fin k)).Countable)).mpr
      (.inl fun i _ => hA i)
  have he' : f ⁻¹' univ.pi A = coordinateBox A := by
    ext z; simp [Set.mem_pi,f,coordinateBox]
  rw [he _ hm,he']
  unfold productDensity
  rw [coordinateBox_integral hA (fun _ => gaussDensity)]
  rw [ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg (fun x => (gaussDensity_pos x).le))]
  exact Finset.prod_congr rfl fun i _ => (gaussLaw_apply _).symm

theorem product_apply {s : Set Coordinates} (hs : MeasurableSet s) :
    gaussianProduct s = ENNReal.ofReal
      (∫ z in (fun z : Ambient 1500 => z.ofLp) ⁻¹' s, productDensity z) :=
  productDensity_apply hs

end StrictPolya.Residual
end
end

/-! ## A joint radial estimate valid for arbitrary nonnegative coordinate tests -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set Rows
open scoped Classical
variable {k d : ℕ} {hd : 100000000 ≤ d}
attribute [local irreducible] prior heads partners tested necessary missCost scaleSum remaining magnitude totalEstimate


structure RadialWindow (w : ℝ → ℝ) (A : ℝ) : Prop where
  meas : Measurable w
  nonneg : ∀ s, 0 ≤ w s
  integrable : Integrable (fun s => exp (-s)*w s)
  mass : (∫ s, exp (-s)*w s) ≤ A

namespace RadialWindow
variable {w : ℝ → ℝ} {A : ℝ}

theorem pos (h : RadialWindow w A) : 0 ≤ A :=
  (integral_nonneg fun _ => mul_nonneg (exp_pos _).le (h.nonneg _)).trans h.mass

private theorem coordinate_test (h : RadialWindow w A) (hkd : k+2 < d)
    (e : Fin k → Fin d) (he : Function.Injective e) {S : Set (Ambient k)}
    (hS : MeasurableSet S) :
    Integrable (fun ξ => w (radialGap ξ) *
      S.indicator (fun _ => (1:ℝ)) (retainCoords e ξ)) (angularFrequencyMeasure d) ∧
    (∫ ξ, w (radialGap ξ) * S.indicator (fun _ => (1:ℝ)) (retainCoords e ξ)
      ∂angularFrequencyMeasure d) ≤
      exp (radialLoss d k)*phaseDensity d*(A*∫ z in S, productDensity z) := by
  let g (s : ℝ) (z : Ambient k) := w s * S.indicator (fun _ => (1:ℝ)) z
  have gm : Measurable (Function.uncurry g) :=
    (h.meas.comp measurable_fst).mul ((measurable_const.indicator hS).comp measurable_snd)
  have gp (s z) : 0 ≤ g s z := mul_nonneg (h.nonneg _)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have gi (z) : Integrable (fun s => exp (-s)*g s z) := by
    simp only [g,← mul_assoc]
    exact h.integrable.mul_const _
  let F (z : Ambient k) := A * S.indicator productDensity z
  have hi : Integrable F := ((productDensity_int k).indicator hS).const_mul A
  have hle (z : Ambient k) : (∫ s, exp (-s)*g s z)*(∏ i, gaussDensity (z i)) ≤ F z := by
    by_cases hz : z ∈ S
    · simp only [g,F,indicator_of_mem hz,mul_one]
      exact mul_le_mul_of_nonneg_right h.mass (productDensity_pos z).le
    simp only [g,F,indicator_of_notMem hz,mul_zero,integral_zero,zero_mul,le_refl]
  have H := angular_cartesian_bound hkd e he g gm gp gi hi hle
  rw [show (∫ z, F z) = A * ∫ z in S, productDensity z by
    unfold F; rw [integral_const_mul,integral_indicator hS]] at H
  exact H

def measure (d : ℕ) (w : ℝ → ℝ) :=
  (angularFrequencyMeasure d).withDensity (fun ξ => ENNReal.ofReal (w (radialGap ξ)))

theorem map_le (h : RadialWindow w A) (hd : 100000000 ≤ d) :
    (measure d w).map (coordinates hd) ≤
      ENNReal.ofReal (1.006*phaseDensity d*A) • gaussianProduct := by
  rw [Measure.le_iff]
  intro s hs
  let S := (fun z : Ambient 1500 => z.ofLp) ⁻¹' s
  have hS : MeasurableSet S := (PiLp.volume_preserving_ofLp Key).measurable hs
  have hc := (coordinates_cont hd).measurable
  have hg := h.coordinate_test (d:=d) (by omega) (key hd) (key_injective hd) hS
  let t := (coordinates hd) ⁻¹' s
  let g (ξ : Ambient d) := w (radialGap ξ)*S.indicator (fun _ => (1:ℝ)) (retainCoords (key hd) ξ)
  have he (ξ : Ambient d) : g ξ = t.indicator (fun y => w (radialGap y)) ξ := by
    have hh : retainCoords (key hd) ξ ∈ S ↔ ξ ∈ t := Iff.rfl
    simp [g,indicator,hh]
  have hμ : measure d w t = ENNReal.ofReal (∫ ξ, g ξ ∂angularFrequencyMeasure d) := by
    rw [ofReal_integral_eq_lintegral_ofReal (show Integrable g _ from hg.1)
      (Eventually.of_forall fun ξ => by rw [he]; exact indicator_nonneg (fun _ _ => h.nonneg _) _),
      measure,withDensity_apply',← lintegral_indicator (hc hs)]
    refine lintegral_congr fun ξ => ?_
    rw [he]
    change t.indicator (fun y => ENNReal.ofReal (w (radialGap y))) ξ = _
    by_cases hx : ξ ∈ t
    · rw [indicator_of_mem hx,indicator_of_mem hx]
    rw [indicator_of_notMem hx,indicator_of_notMem hx,ENNReal.ofReal_zero]
  rw [Measure.map_apply hc hs,hμ,smul_apply,smul_eq_mul,product_apply hs,
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) (phaseDensity_nonneg _)) h.pos)]
  apply ENNReal.ofReal_le_ofReal
  refine hg.2.trans ?_
  rw [mul_assoc (1.006*phaseDensity d)]
  have ht : 0 ≤ ∫ z in S, productDensity z := integral_nonneg fun _ => (productDensity_pos _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (exp_radialLoss_head hd (by decide)).le (phaseDensity_nonneg d)) (mul_nonneg h.pos ht)

theorem lintegral_le (h : RadialWindow w A) (hd : 100000000 ≤ d) {f : Coordinates → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ ξ, ENNReal.ofReal (w (radialGap ξ))*f (coordinates hd ξ) ∂angularFrequencyMeasure d) ≤
      ENNReal.ofReal (1.006*phaseDensity d*A) * ∫⁻ z, f z ∂gaussianProduct := by
  have he := lintegral_mono' (h.map_le hd) (le_refl f)
  have hc := (coordinates_cont hd).measurable
  rw [lintegral_map hf hc,measure,lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun ξ : Ambient d => ENNReal.ofReal (w (radialGap ξ))) from
      (h.meas.comp (radialGap_continuous d).measurable).ennreal_ofReal)
    (show Measurable (fun ξ => f (coordinates hd ξ)) from hf.comp hc),
    lintegral_smul_measure,smul_eq_mul] at he
  exact he

end RadialWindow

end StrictPolya.Residual
end
end

/-! ## A thin spherical shell outside the energy sphere -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set Rows
open scoped Classical
variable {k d : ℕ} {hd : 100000000 ≤ d}
attribute [local irreducible] prior heads partners tested necessary missCost scaleSum remaining magnitude totalEstimate

open Frames
variable {v : Ambient d}


def rootScale (d : ℕ) := √((d:ℝ)/2)

theorem rootScale_lower (hd : 100000000 ≤ d) : 7071 ≤ rootScale d := by
  have h : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  apply le_sqrt_of_sq_le
  linarith

theorem rootScale_pos (hd : 100000000 ≤ d) : 0 < rootScale d :=
  lt_of_lt_of_le (by norm_num) (rootScale_lower hd)

def shellCut := (Icc (-0.001:ℝ) 0).indicator (fun _ => (1:ℝ))

theorem shellCut_meas : Measurable shellCut := measurable_const.indicator measurableSet_Icc

theorem shellCut_nonneg (s : ℝ) : 0 ≤ shellCut s :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem shell_window : RadialWindow shellCut (0.001*1.002) := by
  let S := Icc (-0.001:ℝ) 0
  let f (s : ℝ) := exp (-s)
  have hi : IntegrableOn f S := (show Continuous f by unfold f;fun_prop).integrableOn_Icc
  have he : (fun s => exp (-s)*shellCut s) = S.indicator f := by
    ext s
    simp only [shellCut,S,f,Set.indicator]
    split <;> simp
  refine ⟨shellCut_meas,shellCut_nonneg,?_,?_⟩
  · rw [he]
    exact hi.integrable_indicator measurableSet_Icc
  rw [he,integral_indicator measurableSet_Icc]
  calc
    _ ≤ ∫ _ in S, (1.002:ℝ) := by
      apply setIntegral_mono_on hi (integrableOn_const isCompact_Icc.measure_lt_top.ne)
        measurableSet_Icc
      intro s hs
      exact (exp_le_exp.mpr (show -s ≤ 0.001 from by linarith only [hs.1])).trans
        ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
    _ = _ := by unfold S;rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc];norm_num

theorem shell_mass (hd : 100000000 ≤ d) :
    ENNReal.ofReal (phaseDensity d * 0.001) ≤
      ∫⁻ ξ, ENNReal.ofReal (shellCut (radialGap ξ)) ∂angularFrequencyMeasure d := by
  have h := Frames.shell_lower (d:=d) (by omega) (show (0:ℝ) < 0.001 by norm_num)
  have hi : Integrable (fun ξ => shellCut (radialGap ξ)) (angularFrequencyMeasure d) := by
    by_contra hh
    change phaseDensity d * 0.001 ≤ ∫ ξ, shellCut (radialGap ξ) ∂angularFrequencyMeasure d at h
    rw [integral_undef hh] at h
    exact (mul_pos (phaseDensity_pos (d:=d) (by omega)) (by norm_num : (0:ℝ) < 0.001)).not_ge h
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun ξ => shellCut_nonneg (radialGap ξ))]
  exact ENNReal.ofReal_le_ofReal h

theorem shell_lower_radius (h : shellCut (radialGap v) ≠ 0) : rootScale d ≤ ‖v‖ := by
  have ht : radialGap v ∈ Icc (-0.001:ℝ) 0 := mem_of_indicator_ne_zero h
  apply (sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩)
  exact sub_nonpos.mp ht.2

theorem integral_orbit_eq {v w : Ambient d} (h : ‖v‖ = ‖w‖)
    {g : Ambient d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ U, g (dir v U) ∂law d) = ∫⁻ U, g (dir w U) ∂law d := by
  obtain ⟨U,rfl⟩ := transitive h
  have he := (left U).lintegral_comp
    (show Measurable (fun V => g (dir (iso U v) V)) from
      hg.comp (dir_cont _).measurable)
  simp only [dir_mul] at he
  simpa only [dir,LinearIsometryEquiv.symm_apply_apply] using he

theorem integral_orbit {g : Ambient d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ξ, ∫⁻ U, g (dir ξ U) ∂law d ∂angularFrequencyMeasure d) =
      ∫⁻ ξ, g ξ ∂angularFrequencyMeasure d := by
  have hm : Measurable (fun p : Frame d × Ambient d => g (dir p.2 p.1)) :=
    hg.comp iso_symm_cont.measurable
  have he (U : Frame d) : (∫⁻ ξ, g (dir ξ U) ∂angularFrequencyMeasure d) =
      ∫⁻ ξ, g ξ ∂angularFrequencyMeasure d :=
    ((iso U).symm.measurePreserving.smul_measure _).lintegral_comp hg
  rw [← lintegral_prod_symm _ hm.aemeasurable,lintegral_prod _ hm.aemeasurable]
  simp_rw [he]
  rw [lintegral_const,measure_univ,mul_one]

end StrictPolya.Residual
end
end

/-! ## Comparing increasing angular tests with 1500 independent Gaussian coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 95000

set_option backward.isDefEq.respectTransparency true
open Set Rows
open scoped Classical
variable {k d : ℕ} {hd : 100000000 ≤ d}
attribute [local irreducible] prior heads partners tested necessary missCost scaleSum remaining magnitude totalEstimate

open Frames
variable {v : Ambient d}


def Rising (f : Coordinates → ℝ≥0∞) :=
  ∀ v w : Coordinates, (∀ i, |v i| ≤ |w i|) → f v ≤ f w

private theorem shell_dilate (hd : 100000000 ≤ d) (hv : v ≠ 0) {ξ : Ambient d}
    (hξ : shellCut (radialGap ξ) ≠ 0) {f : Coordinates → ℝ≥0∞}
    (hf : Measurable f) (hr : Rising f) :
    (∫⁻ U, f (coordinates hd (dir v U)) ∂law d) ≤
      ∫⁻ U, f (scaled (‖v‖/rootScale d) (coordinates hd (dir ξ U))) ∂law d := by
  let t := ‖ξ‖/‖v‖
  have hv₀ := norm_pos_iff.mpr hv
  have hξ₀ := shell_lower_radius hξ
  have hP := rootScale_pos hd
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) hv₀.le
  have he : ‖t • v‖ = ‖ξ‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact div_mul_cancel₀ _ hv₀.ne'
  let g (u : Ambient d) := f (scaled (‖v‖/rootScale d) (coordinates hd u))
  have hg : Measurable g := hf.comp ((scaled_meas _).comp (coordinates_cont hd).measurable)
  change _ ≤ ∫⁻ U, g (dir ξ U) ∂law d
  rw [← integral_orbit_eq he hg]
  refine lintegral_mono fun U => hr _ _ (fun i => ?_)
  have h : 1 ≤ ‖v‖/rootScale d * t := by
    unfold t
    field_simp
    exact hξ₀
  simp only [scaled,coordinates,dir,map_smul,PiLp.smul_apply,smul_eq_mul,← mul_assoc,abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by rw [← abs_mul]; exact h.trans (le_abs_self _))

private theorem shell_compare (hd : 100000000 ≤ d) (hv : v ≠ 0) {f : Coordinates → ℝ≥0∞}
    (hf : Measurable f) (hr : Rising f) :
    ENNReal.ofReal (phaseDensity d*0.001) *
      (∫⁻ U, f (coordinates hd (dir v U)) ∂law d) ≤
      ∫⁻ ξ, ENNReal.ofReal (shellCut (radialGap ξ)) *
        f (scaled (‖v‖/rootScale d) (coordinates hd ξ)) ∂angularFrequencyMeasure d := by
  have hw : Measurable (fun ξ : Ambient d => ENNReal.ofReal (shellCut (radialGap ξ))) :=
    (shellCut_meas.comp (radialGap_continuous d).measurable).ennreal_ofReal
  have hm : Measurable (fun ξ => f (scaled (‖v‖/rootScale d) (coordinates hd ξ))) :=
    hf.comp ((scaled_meas _).comp (coordinates_cont hd).measurable)
  have hg : Measurable (fun ξ => ENNReal.ofReal (shellCut (radialGap ξ)) *
      f (scaled (‖v‖/rootScale d) (coordinates hd ξ))) := hw.mul hm
  refine le_trans (mul_le_mul_left (shell_mass hd) _) ?_
  rw [← lintegral_mul_const _ hw,← integral_orbit hg]
  refine lintegral_mono fun ξ => ?_
  have he (U : Frame d) : radialGap (dir ξ U) = radialGap ξ := by rw [radialGap,dir_norm,radialGap]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  by_cases h : shellCut (radialGap ξ) = 0
  · rw [h,ENNReal.ofReal_zero,zero_mul,zero_mul]
  exact mul_le_mul_right (shell_dilate hd hv h hf hr) _

theorem spherical_comparison (hd : 100000000 ≤ d) (hv : v ≠ 0)
    {f : Coordinates → ℝ≥0∞} (hf : Measurable f) (hr : Rising f) :
    (∫⁻ U, f (coordinates hd (dir v U)) ∂law d) ≤
      ENNReal.ofReal 1.01 * ∫⁻ z, f (scaled (‖v‖/rootScale d) z) ∂gaussianProduct := by
  have hφ := phaseDensity_pos (d:=d) (by omega)
  have h₀ : 0 < phaseDensity d*0.001 := by positivity
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr h₀).ne'
    ENNReal.ofReal_ne_top).mp
  have hm : Measurable (fun z => f (scaled (‖v‖/rootScale d) z)) := hf.comp (scaled_meas _)
  refine (shell_compare hd hv hf hr).trans ((shell_window.lintegral_le hd hm).trans ?_)
  rw [← mul_assoc (ENNReal.ofReal (phaseDensity d*0.001)),← ENNReal.ofReal_mul h₀.le]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith only [hφ])) _

private theorem spherical_of_gaussian (hd : 100000000 ≤ d) (hv : v ≠ 0) {E : AngularEstimate}
    (h : ENNReal.ofReal (heatRatio ‖v‖) *
      (∫⁻ z, ENNReal.ofReal (E.cost (‖v‖,scaled (‖v‖/rootScale d) z)) ∂gaussianProduct) ≤
      ENNReal.ofReal (0.0001 * exp (-(barrier (rootScale d))))) :
    ENNReal.ofReal (heatRatio ‖v‖) *
      (∫⁻ U, ENNReal.ofReal (E.cost (angularPoint hd (dir v U))) ∂law d) ≤
      ENNReal.ofReal (0.00011 * exp (-(barrier (rootScale d)))) := by
  let f (z : Coordinates) := ENNReal.ofReal (E.cost (‖v‖,z))
  have hf : Measurable f :=
    (E.cost_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hr : Rising f := fun a b h => ENNReal.ofReal_le_ofReal (E.mono _ a b h)
  have he (U : Frame d) : ENNReal.ofReal (E.cost (angularPoint hd (dir v U))) =
      f (coordinates hd (dir v U)) := by rw [angularPoint,dir_norm]
  simp_rw [he]
  refine (mul_le_mul_right (spherical_comparison hd hv hf hr) _).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_right h _).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1.01)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [exp_pos (-(barrier (rootScale d)))])

theorem spherical_total (hd : 100000000 ≤ d) (hv : v ≠ 0) :
    ENNReal.ofReal (heatRatio ‖v‖) *
      (∫⁻ U, ENNReal.ofReal (totalEstimate.cost (angularPoint hd (dir v U))) ∂law d) ≤
      ENNReal.ofReal (0.00011 * exp (-(barrier (rootScale d)))) :=
  spherical_of_gaussian hd hv (gaussian_total (norm_pos_iff.mpr hv) (rootScale_lower hd))

end StrictPolya.Residual
end
end

/-! ## Pointwise separation of the residual density into spatial, radial and angular factors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
variable {Ω : Set (Ambient d)}

variable {hd : 100000000 ≤ d}
open StrictPolya.Random (realized Sample law)


def spatialWeight (Ω : Set (Ambient d)) (v : Ambient d) :=
  ‖domainFourierIndicator Ω v‖^2

def midWeight (L s : ℝ) := levelProfile (s + -(L^2/4))^2

lemma midWeight_window (L : ℝ) : RadialWindow (midWeight L) (5.37 * exp (-(L^2/4))) := by
  refine ⟨(continuous_levelProfile.measurable.comp
    (measurable_id.add measurable_const)).pow_const 2,fun _ => sq_nonneg _,
    mixedProfile_integrable_translate (.inr rfl)
      (by norm_num : (0:ℝ)<0.938) (by norm_num : (0:ℝ)<0.062) _,?_⟩
  refine (profileIntegral_translate 2 0.938 0.062 (-(L^2/4))).trans_le ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right profileIntegral_standard_two.2.le (exp_pos _).le

lemma ratio_cost (ρ ξ : Ambient d) : rowMajorant ξ * ratio ρ ξ ≤ levelProfile (radialGap (ξ+ρ)) := by
  rcases eq_or_ne (rowMajorant ξ) 0 with h|h
  · rw [h,zero_mul]
    exact (levelProfile_pos _).le
  rw [ratio,mul_div_cancel₀ _ h]

lemma mid_cost (ρ ξ η : Ambient d) :
    (rowMajorant ξ * ratio ρ ξ) * (rowMajorant η * ratio ρ η) ≤
      midWeight ‖ξ-η‖ (radialGap (midShift ξ η ρ)) := by
  refine (mul_le_mul (ratio_cost ρ ξ) (ratio_cost ρ η)
    (mul_nonneg (rowMajorant_nonneg _) (ratio_nonneg _ _)) (levelProfile_pos _).le).trans ?_
  refine (DiagonalPrice.midpoint_profile _ _).trans_eq ?_
  have h := Pressure.midpoint_gap (η+ρ) (ξ-η)
  rw [show η+ρ+(ξ-η)=ξ+ρ by abel,
    show η+ρ+(1/2:ℝ) • (ξ-η) = midShift ξ η ρ by unfold midShift;module] at h
  rw [midWeight,h]
  congr 2
  ring


lemma actual_entry_cost (hd : 100000000 ≤ d) (Ω : Set (Ambient d))
    (ρ ξ η : Ambient d) (i j : Index (4*d)) :
    ‖residualField hd Ω i j ξ η‖^2 * ratio ρ ξ * ratio ρ η ≤
      spatialWeight Ω (ξ-η) * midWeight ‖ξ-η‖ (radialGap (midShift ξ η ρ)) *
        (residualCoefficient hd i j ξ η)^2 := by
  by_cases h : residualField hd Ω i j ξ η = 0
  · rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_mul]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hs := residual_location hd i j ξ η h
  have hij : i ≠ j := by
    rintro rfl
    simp [residualField] at h
  rw [residualField,ite_eq_right hij,
    residualKernel_on hd Ω i j ξ η hij hs.1.2.1 hs.2.1.2.1,rowKernel,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,mul_pow]
  simp only [RealSymbol.root,majorant,Real.sq_sqrt (rowMajorant_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mid_cost ρ ξ η) (show 0 ≤ spatialWeight Ω (ξ-η)
      from sq_nonneg _)) (sq_nonneg _))
  unfold spatialWeight
  exact le_of_eq (by ring)

lemma density_le (hd : 100000000 ≤ d) (Ω : Set (Ambient d))
    (ρ ξ η : Ambient d) :
    density (residualField hd Ω) ρ (ξ,η) ≤
      spatialWeight Ω (ξ-η) * midWeight ‖ξ-η‖ (radialGap (midShift ξ η ρ)) *
        residualMass hd ξ η Finset.univ := by
  simp only [density,residualMass,Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    actual_entry_cost hd Ω ρ ξ η i j


end StrictPolya.Residual
end
end

/-! ## Integrating the displacement and translated midpoint separately -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 85000

set_option backward.isDefEq.respectTransparency true
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
variable {Ω : Set (Ambient d)}

variable {hd : 100000000 ≤ d}
open StrictPolya.Random (realized Sample law)


lemma midShift_add (v η ρ : Ambient d) :
    midShift (v+η) η ρ = η + ((1/2:ℝ) • v + ρ) := by
  unfold midShift
  module

lemma midpoint_lintegral (ρ : Ambient d) {f : Ambient d → Ambient d → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ p, f (p.1-p.2) (midShift p.1 p.2 ρ) ∂pairMeasure d) =
      ∫⁻ v, ∫⁻ ξ, f v ξ ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  let g (p : Pairs d) := f (p.1-p.2) (midShift p.1 p.2 ρ)
  have hg : Measurable g := hf.comp ((measurable_fst.sub measurable_snd).prodMk
    (((continuous_const (y:=(1/2:ℝ))).smul (continuous_fst.add continuous_snd)).add (continuous_const (y:=ρ))).measurable)
  have h₁ (η : Ambient d) :
      (∫⁻ ξ, g (ξ,η) ∂angularFrequencyMeasure d) =
        ∫⁻ v, f v (η + ((1/2:ℝ) • v + ρ)) ∂angularFrequencyMeasure d := by
    rw [← (angular_add_right η).lintegral_comp_emb
      (MeasurableEquiv.addRight η).measurableEmbedding (fun ξ => g (ξ,η))]
    simp only [g,add_sub_cancel_right,midShift_add]
  have hm : Measurable (Function.uncurry (fun η v : Ambient d =>
      f v (η + ((1/2:ℝ) • v + ρ)))) :=
    hf.comp (measurable_snd.prodMk (continuous_fst.add
      (((continuous_const (y:=(1/2:ℝ))).smul continuous_snd).add (continuous_const (y:=ρ)))).measurable)
  refine (lintegral_prod_symm g hg.aemeasurable).trans ?_
  simp_rw [h₁]
  refine (lintegral_lintegral_swap hm.aemeasurable).trans ?_
  exact lintegral_congr fun v => (angular_add_right ((1/2:ℝ) • v + ρ)).lintegral_comp_emb
    (MeasurableEquiv.addRight ((1/2:ℝ) • v + ρ)).measurableEmbedding (f v)

lemma spatialWeight_meas (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Measurable (spatialWeight Ω) :=
  (domainFourierIndicator_continuous hs hf).norm.measurable.pow_const 2

lemma point_cont (hd : 100000000 ≤ d) : Continuous (angularPoint hd) :=
  continuous_norm.prodMk (coordinates_cont hd)

def centered (E : AngularEstimate) (hd : 100000000 ≤ d) (Ω : Set (Ambient d))
    (ω : Sample d) (v ξ : Ambient d) :=
  ENNReal.ofReal (spatialWeight Ω v) * (ENNReal.ofReal (midWeight ‖v‖ (radialGap ξ)) *
    E.value (angularPoint hd v) (offsets hd ω) (coordinates hd ξ))

lemma centered_meas (E : AngularEstimate) (hd : 100000000 ≤ d)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (ω : Sample d) :
    Measurable (Function.uncurry (centered E hd Ω ω)) := by
  have hg : Continuous (fun p : Pairs d => midWeight ‖p.1‖ (radialGap p.2)) :=
    (continuous_levelProfile.comp (((radialGap_continuous d).comp continuous_snd).add
      ((continuous_fst.norm.pow 2).div_const 4).neg)).pow 2
  exact ((spatialWeight_meas hs hf).comp measurable_fst).ennreal_ofReal.mul
    (hg.measurable.ennreal_ofReal.mul (E.value_meas
      ((point_cont hd).measurable.comp measurable_fst) measurable_const
      ((coordinates_cont hd).measurable.comp measurable_snd)))

end StrictPolya.Residual
end
end

/-! ## Removing the residual density by the angular liability estimate -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency true
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
variable {Ω : Set (Ambient d)}

variable {hd : 100000000 ≤ d}
open StrictPolya.Random (realized Sample law)

attribute [local irreducible] totalEstimate


lemma payment_le_point (hd : 100000000 ≤ d) (Ω : Set (Ambient d)) (ω : Sample d)
    (ξ η : Ambient d) :
    multiplier hd ω (ξ,η) *
      ENNReal.ofReal (density (residualField hd Ω) (realized hd ω).ρ (ξ,η)) ≤
      centered totalEstimate hd Ω ω (ξ-η) (midShift ξ η (realized hd ω).ρ) := by
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (density_le hd Ω _ ξ η)) _).trans ?_
  have h₁ : 0 ≤ spatialWeight Ω (ξ-η) := sq_nonneg _
  have h₂ : 0 ≤ midWeight ‖ξ-η‖ (radialGap (midShift ξ η (realized hd ω).ρ)) :=
    sq_nonneg _
  rw [ENNReal.ofReal_mul (mul_nonneg h₁ h₂),ENNReal.ofReal_mul h₁,mul_assoc
    (ENNReal.ofReal (spatialWeight Ω (ξ-η))),mul_left_comm,mul_left_comm (multiplier _ _ _)]
  exact mul_le_mul_right (mul_le_mul_right (liability_le_total hd ω ξ η) _) _

lemma payment_le (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) (ω : Sample d) :
    payment hd (residualField hd Ω) ω ≤
      ∫⁻ v, ∫⁻ ξ, centered totalEstimate hd Ω ω v ξ
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  rw [← midpoint_lintegral (realized hd ω).ρ (centered_meas totalEstimate hd hs hf ω)]
  exact lintegral_mono (fun p => payment_le_point hd Ω ω p.1 p.2)

def angularMean (E : AngularEstimate) (hd : 100000000 ≤ d) (v : Ambient d)
    (ω : Sample d) :=
  ∫⁻ z, E.value (angularPoint hd v) (offsets hd ω) z ∂gaussianProduct

lemma mean_le (E : AngularEstimate) (hd : 100000000 ≤ d) (v : Ambient d) :
    (∫⁻ ω, angularMean E hd v ω ∂law d) ≤ ENNReal.ofReal (E.cost (angularPoint hd v)) := by
  have h := E.mean hd (angularPoint hd v)
  rw [midLaw,lintegral_prod _ (E.point_meas hd _).aemeasurable] at h
  exact h

lemma centered_le (E : AngularEstimate) (hd : 100000000 ≤ d)
    (Ω : Set (Ambient d)) (ω : Sample d) (v : Ambient d) :
    (∫⁻ ξ, centered E hd Ω ω v ξ ∂angularFrequencyMeasure d) ≤
      ENNReal.ofReal (spatialWeight Ω v) *
        (ENNReal.ofReal (1.006 * phaseDensity d * (5.37 * exp (-(‖v‖^2/4)))) *
          angularMean E hd v ω) := by
  unfold centered
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_right
  exact (midWeight_window ‖v‖).lintegral_le hd
    (E.value_meas measurable_const measurable_const measurable_id)


def avgWeight (Ω : Set (Ambient d)) (v : Ambient d) :=
  ENNReal.ofReal (spatialWeight Ω v) *
    ENNReal.ofReal (1.006 * phaseDensity d * (5.37 * exp (-(‖v‖^2/4))))

lemma avgWeight_meas (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Measurable (avgWeight Ω) := by
  have hm : Continuous (fun v : Ambient d => 1.006 * phaseDensity d * (5.37 * exp (-(‖v‖^2/4)))) :=
    continuous_const.mul (continuous_const.mul (continuous_exp.comp ((continuous_norm.pow 2).div_const 4).neg))
  exact (spatialWeight_meas hs hf).ennreal_ofReal.mul hm.measurable.ennreal_ofReal

lemma angularMean_meas (E : AngularEstimate) (hd : 100000000 ≤ d) :
    Measurable (fun p : Sample d × Ambient d => angularMean E hd p.2 p.1) := by
  exact Measurable.lintegral_prod_right (f := fun (p : Sample d × Ambient d) z =>
    E.value (angularPoint hd p.2) (offsets hd p.1) z) (E.value_meas
    ((point_cont hd).measurable.comp measurable_fst.snd)
    ((offsets_cont hd).measurable.comp measurable_fst.fst) measurable_snd)

lemma centered_lintegral_le (E : AngularEstimate)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d) :
    (∫⁻ ω, ∫⁻ v, ∫⁻ ξ, centered E hd Ω ω v ξ ∂angularFrequencyMeasure d
      ∂angularFrequencyMeasure d ∂law d) ≤
      ∫⁻ v, avgWeight Ω v * ENNReal.ofReal (E.cost (angularPoint hd v))
        ∂angularFrequencyMeasure d := by
  let g (ω : Sample d) (v : Ambient d) := avgWeight Ω v * angularMean E hd v ω
  have hm : Measurable (Function.uncurry g) :=
    ((avgWeight_meas hs hf).comp measurable_snd).mul (angularMean_meas E hd)
  refine le_trans ?_ (le_trans (lintegral_lintegral_swap
    (μ := law d) (ν := angularFrequencyMeasure d) hm.aemeasurable).le ?_)
  · refine lintegral_mono (fun ω => lintegral_mono fun v => ?_)
    unfold g avgWeight
    rw [mul_assoc]
    exact centered_le E hd Ω ω v
  refine lintegral_mono fun v => ?_
  unfold g
  have ht : avgWeight Ω v ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ ht]
  exact mul_le_mul_right (mean_le E hd v) _

theorem expected_le (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d) :
    expected hd (residualField hd Ω) ≤
      ∫⁻ v, avgWeight Ω v * ENNReal.ofReal (totalEstimate.cost (angularPoint hd v))
        ∂angularFrequencyMeasure d :=
  (lintegral_mono (payment_le hs hf hd)).trans (centered_lintegral_le totalEstimate hs hf hd)

end StrictPolya.Residual
end
end

/-! ## Measurable transport of the angular costs back to the original domain -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency true
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Frames Cutoff
variable {Ω : Set (Ambient d)}

open StrictPolya.Random (Sample)
variable {hd : 100000000 ≤ d}

attribute [local irreducible] totalEstimate


def frameValue (E : AngularEstimate) (hd : 100000000 ≤ d) (U : Frame d) (v : Ambient d) :=
  ENNReal.ofReal (E.cost (angularPoint hd (dir v U)))

lemma frameValue_meas (E : AngularEstimate) (hd : 100000000 ≤ d) :
    Measurable (Function.uncurry (frameValue E hd)) :=
  (E.cost_meas.comp ((point_cont hd).measurable.comp iso_symm_cont.measurable)).ennreal_ofReal

def framePrice (E : AngularEstimate) (hd : 100000000 ≤ d) (Ω : Set (Ambient d))
    (U : Frame d) :=
  ENNReal.ofReal (1.26^2 * pairConstant) *
    ∫⁻ v, avgWeight Ω v * frameValue E hd U v ∂angularFrequencyMeasure d

lemma framePrice_meas (E : AngularEstimate) (hd : 100000000 ≤ d)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Measurable (framePrice E hd Ω) :=
  measurable_const.mul (Measurable.lintegral_prod_right (f := fun U v =>
    avgWeight Ω v * frameValue E hd U v)
    (((avgWeight_meas hs hf).comp measurable_snd).mul (frameValue_meas E hd)))

lemma framePrice_integral (E : AngularEstimate) (hd : 100000000 ≤ d)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    (∫⁻ U, framePrice E hd Ω U ∂law d) =
      ∫⁻ v, ENNReal.ofReal (1.26^2 * pairConstant) * avgWeight Ω v *
        (∫⁻ U, frameValue E hd U v ∂law d) ∂angularFrequencyMeasure d := by
  have hm : Measurable (Function.uncurry (fun U v => avgWeight Ω v * frameValue E hd U v)) :=
    ((avgWeight_meas hs hf).comp measurable_snd).mul (frameValue_meas E hd)
  unfold framePrice
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v => ?_
  have ht : avgWeight Ω v ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ ht,mul_assoc]

lemma framePrice_dominates (hd : 100000000 ≤ d)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (U : Frame d) :
    chargeIndex hd (residualField hd (domain U Ω)) ≤ framePrice totalEstimate hd Ω U := by
  unfold chargeIndex framePrice
  refine mul_le_mul_right ((expected_le (domain_measurable hs U) (finite_domain U hs hf) hd).trans
    (le_of_eq ?_)) _
  rw [← (angular_preserving U).lintegral_comp_emb
    (iso U).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun v => avgWeight Ω v * frameValue totalEstimate hd U v)]
  simp only [avgWeight,spatialWeight,Frames.fourier,LinearIsometryEquiv.norm_map,frameValue,dir,
    LinearIsometryEquiv.symm_apply_apply]

lemma displacement_ae_ne (hd : 100000000 ≤ d) :
    ∀ᵐ v ∂angularFrequencyMeasure d, v ≠ 0 := by
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have : Nontrivial (Ambient d) := inferInstance
  have h : volume ({(0:Ambient d)}) = 0 := measure_singleton _
  simp [ae_iff,angularFrequencyMeasure,h]

end StrictPolya.Residual
end
end

/-! ## Absorbing the high-dimensional angular tail into the heat loss -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency true
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Frames Cutoff
variable {Ω : Set (Ambient d)}

open StrictPolya.Random (Sample)
variable {hd : 100000000 ≤ d}

attribute [local irreducible] totalEstimate


def heatWeight (Ω : Set (Ambient d)) (v : Ambient d) :=
  phaseDensity d * (spatialWeight Ω v * heatDrop ‖v‖)

lemma heatWeight_nonneg (Ω : Set (Ambient d)) (v : Ambient d) :
    0 ≤ heatWeight Ω v :=
  mul_nonneg (phaseDensity_nonneg _) (mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖]))))

lemma heatWeight_integral (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    (∫⁻ v, ENNReal.ofReal (heatWeight Ω v) ∂angularFrequencyMeasure d) =
      ENNReal.ofReal (heatLoss Ω (1/4)) := by
  have h (v : Ambient d) : -(1/4:ℝ)*‖v‖^2 = -(‖v‖^2/4) := by ring
  have hi := (integrable_heatLoss hs hf (by norm_num : (0:ℝ) ≤ 1/4)).const_mul (phaseDensity d)
  simp_rw [h] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal (show Integrable (heatWeight Ω)
    (angularFrequencyMeasure d) from hi) (ae_of_all _ (heatWeight_nonneg Ω))]
  simp only [heatWeight,spatialWeight,heatDrop,heatLoss,h,integral_const_mul]

def angularFactor := 1.26^2 * pairConstant * 1.006 * 5.37

lemma angularFactor_pos : 0 < angularFactor := by
  norm_num [angularFactor,pairConstant]

lemma avgWeight_factor (Ω : Set (Ambient d)) {v : Ambient d} (hv : v ≠ 0) :
    ENNReal.ofReal (1.26^2 * pairConstant) * avgWeight Ω v =
      ENNReal.ofReal (angularFactor * heatWeight Ω v) * ENNReal.ofReal (heatRatio ‖v‖) := by
  have hp : 0 ≤ spatialWeight Ω v := sq_nonneg _
  have hh := heatDrop_pos (norm_pos_iff.mpr hv)
  rw [avgWeight,← ENNReal.ofReal_mul hp,
    ← ENNReal.ofReal_mul (by norm_num [pairConstant] : 0 ≤ (1.26:ℝ)^2 * pairConstant),
    ← ENNReal.ofReal_mul (mul_nonneg angularFactor_pos.le (heatWeight_nonneg Ω v))]
  congr 1
  unfold angularFactor heatWeight heatRatio
  field_simp

lemma angularFactor_bound (hd : 100000000 ≤ d) :
    angularFactor * (0.00011 * exp (-(barrier (rootScale d)))) ≤ 0.018 * slopeCost^2 := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (barrier_exp (rootScale_lower hd)) (by norm_num : (0:ℝ) ≤ 0.00011))
    angularFactor_pos.le).trans ?_
  norm_num [angularFactor,pairConstant,slopeCost]

lemma thermal_bound_point (Ω : Set (Ambient d)) (hd : 100000000 ≤ d)
    {v : Ambient d} (hv : v ≠ 0) :
    ENNReal.ofReal (1.26^2 * pairConstant) * avgWeight Ω v *
      (∫⁻ U, frameValue totalEstimate hd U v ∂law d) ≤
      ENNReal.ofReal (0.018 * slopeCost^2) * ENNReal.ofReal (heatWeight Ω v) := by
  rw [avgWeight_factor Ω hv,mul_assoc]
  refine (mul_le_mul_right (spherical_total hd hv) _).trans ?_
  have hp := heatWeight_nonneg Ω v
  rw [← ENNReal.ofReal_mul (mul_nonneg angularFactor_pos.le hp),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 0.018 * slopeCost^2)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (angularFactor_bound hd) hp


theorem thermal_bound (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d) :
    (∫⁻ U, framePrice totalEstimate hd Ω U ∂law d) ≤
      ENNReal.ofReal ((0.018 * heatLoss Ω (1/4)) * slopeCost^2) := by
  rw [framePrice_integral _ hd hs hf]
  refine (lintegral_mono_ae ((displacement_ae_ne hd).mono
    (fun _ hv => thermal_bound_point Ω hd hv))).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,heatWeight_integral hs hf,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 0.018 * slopeCost^2),mul_right_comm]

theorem index_budget (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d) :
    indexBudget hd Ω :=
  indexBudget_of_lintegral (framePrice_meas totalEstimate hd hs hf).aemeasurable
    (thermal_bound hs hf hd) (ae_of_all _ (framePrice_dominates hd hs hf))

end StrictPolya.Residual
end
end

/-! ## The residual endpoint estimate for positive row families -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Frames Cutoff
variable {Ω : Set (Ambient d)}

open StrictPolya.Random (Sample)
variable {hd : 100000000 ≤ d}


/-- The averaged increase caused by restoring the omitted long interactions.
The two input budgets cover the positive rows and the order bound on the residual.
All localization, commutator, angular and radial estimates are included. -/
theorem final_estimate (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d)
    {C : Frame d → Sample d → Ops d} (hC : ∀ᵐ U ∂law d, PositiveRows (C U))
    (he : Expected (law d) (fun U => averageCost hd (C U)) (100 * heatLoss Ω (1/4)))
    {g : Frame d → ℝ} (hg : Expected (law d) g (80000 * heatLoss Ω (1/4)))
    (ho : ∀ᵐ U ∂law d, OrderBound hd (residual (domain_measurable hs U) hd) (g U)) :
    Expected (law d) (frameIncrement hs hd C) (0.043 * heatLoss Ω (1/4)) :=
  frame_bound hs hf hd
    (fun U q => modulation_bound (domain_measurable hs U) (finite_domain U hs hf) hd q)
    hC he hg ho (index_budget hs hf hd)

end StrictPolya.Residual
end
end

/-! ## Replacing the discarded and short parts by a single diagonal majorant -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 85000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
variable {Ω : Set (Ambient d)}

open StrictPolya.Random
variable {hd : 100000000 ≤ d} {hs : MeasurableSet Ω} {B : Ops d}


def correctedTrial (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) : Sample d → Ops d :=
  (fun _ => derivativeBase hs hd) + correction hs hd

def diagonalTrial (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) (_ : Sample d) :=
  derivativeDiagonal hs hd

def projectedTrial (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) (ω : Sample d) :=
  derivativeDiagonal hs hd + (discarded hs hd + retained hs hd) + correction hs hd ω

def diagonalCost (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) (B : Ops d) (ω : Sample d) :=
  B + correction hs hd ω

def raisedTrial (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) (B : Ops d) (ω : Sample d) :=
  derivativeDiagonal hs hd + diagonalCost hs hd B ω

def restoredTrial (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) (B : Ops d) (ω : Sample d) :=
  raisedTrial hs hd B ω + residual hs hd

lemma projected_N (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) :
    N hd (correctedTrial hs hd) 1 = N hd (projectedTrial hs hd) 1 := by
  funext ω
  simp only [N,Weights.count,correctedTrial,projectedTrial,Pi.add_apply,
    mul_add,add_mul,weighted_decomposition]

lemma diagonal_trial_control (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) : Controlled (diagonalTrial hs hd) := by
  let := isFiniteMeasure_restrict.mpr hf.ne
  exact .const (diagonal_nuclear (corrected_nuclear hs hd (fields hd)))

lemma controlled_added {B : Big d} {F : Sample d → Big d} (h : Nuclear B) (hc : Controlled F) :
    Controlled ((fun _ : Sample d => B) + F) :=
  (Controlled.const h).add hc

lemma trial_control (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) : Controlled (correctedTrial hs hd) := by
  let := isFiniteMeasure_restrict.mpr hf.ne
  have hn : Nuclear (derivativeBase hs hd) := corrected_nuclear hs hd (fields hd)
  exact controlled_added hn (controlled hs hd)

lemma added_sa {B : Big d} {F : Sample d → Big d} (h : IsSelfAdjoint B)
    (hc : ∀ ω, (F ω).IsPositive) (ω : Sample d) :
    IsSelfAdjoint (((fun _ : Sample d => B) + F) ω) := h.add (hc ω).isSelfAdjoint

lemma trial_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) : Integrable (N hd (correctedTrial hs hd) 1) (law d) :=
  (trial_control hs hf hd).N_int hd (added_sa (B := derivativeBase hs hd)
    (corrected_selfAdjoint hs hd (fields hd)) (correction_positive hs hd)) zero_lt_one

lemma diagonal_trial_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) : Integrable (N hd (diagonalTrial hs hd) 1) (law d) :=
  (diagonal_trial_control hs hf hd).N_int hd (fun _ => diagonal_sa hs hd) zero_lt_one

lemma trial_diagonal_rows (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) :
    Rowwise (diagonalTrial hs hd) :=
  .const (diagonal_blocks (fun i => pairedFiniteBlockEntry (derivativeBase hs hd) i i))

end StrictPolya.Residual
end
end

/-! ## Adding constant and positive pieces in a family of operators -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 80000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
variable {Ω : Set (Ambient d)}

open StrictPolya.Random
variable {hd : 100000000 ≤ d} {hs : MeasurableSet Ω} {B : Ops d}


lemma positive_added {F : Sample d → Ops d} (hdg : diagonal B = B)
    (hb : TracePos B) (hF : PositiveRows F) :
    PositiveRows (fun ω => B + F ω) :=
  (PositiveRows.const hdg hb).add hF

lemma price_added (hd : 100000000 ≤ d) {F : Sample d → Ops d}
    (hb : Nuclear B) (hF : Controlled F) :
    averageCost hd (fun ω => B + F ω) =
      totalPrice hd B + ∫ ω, expenditure hd F ω ∂law d := by
  rw [averageCost_add hd (Controlled.const hb) hF,
    averageCost_const hd hb,averageCost_eq hd hF]

lemma nuclear_added {A D R Q : Ops d} (ha : Nuclear A)
    (hd : Nuclear D) (hr : Nuclear R) (hq : Nuclear Q) : Nuclear (A + (D+R) + Q) :=
  (ha.add (hd.add hr)).add hq

lemma controlled_append {F : Sample d → Ops d} (h : Controlled F) (hB : Nuclear B) :
    Controlled (fun ω => F ω + B) := h.add (.const hB)

lemma sa_append {A D : Ops d} (ha : IsSelfAdjoint A) (hd : IsSelfAdjoint D) :
    IsSelfAdjoint (A+D) := by
  rw [isSelfAdjoint_iff',map_add,ha.adjoint_eq,hd.adjoint_eq]

lemma projected_self_adjoint {A D R Q : Ops d} (ha : IsSelfAdjoint A)
    (hd : IsSelfAdjoint D) (hr : IsSelfAdjoint R) (hq : Q.IsPositive) :
    IsSelfAdjoint (A + (D+R) + Q) :=
  (ha.add (hd.add hr)).add hq.isSelfAdjoint

lemma projected_dominated {A D R Q : Ops d} (y : Vector d) (h : form D y ≤ form B y) :
    form (A + (D+R) + Q) y ≤ form (A + (B+Q) + R) y := by
  simp only [form_add]
  linarith only [h]

lemma count_mono_at {F G : Sample d → Ops d} (hd : 100000000 ≤ d) (ω : Sample d)
    (hn : Nuclear (F ω)) (hs : IsSelfAdjoint (F ω)) (kn : Nuclear (G ω))
    (ks : IsSelfAdjoint (G ω)) (ho : ∀ y, form (F ω) y ≤ form (G ω) y) :
    N hd F 1 ω ≤ N hd G 1 ω :=
  Nat.cast_le.mpr ((realized hd ω).weights.count_mono (system d)
    hn.compact hs kn.compact ks ho zero_lt_one)

end StrictPolya.Residual
end
end

/-! ## Applying the form majorant before taking inclusive counts -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 55000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
variable {Ω : Set (Ambient d)}

open StrictPolya.Random
variable {hd : 100000000 ≤ d} {hs : MeasurableSet Ω} {B : Ops d}


def shortPart (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) :=
  discarded hs hd + shortOperator hs hd

structure Replacement (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) (B : Ops d) : Prop where
  pos : TracePos B
  diag : Rows.diagonal B = B
  bound : ∀ y, form (shortPart hs hd) y ≤ form B y
  part : Nuclear (shortPart hs hd)
  rem : Nuclear (residual hs hd)
  finite : volume Ω < ⊤

lemma exists_replacement {b c : ℝ} (hf : volume Ω < ⊤)
    (h : OrderBound hd (shortPart hs hd) b) (k : OrderBound hd (residual hs hd) c) :
    ∃ B : Ops d, Replacement hs hd B ∧ totalPrice hd B ≤ b := by
  obtain ⟨hn,B,hN,hp,he,hf',hc⟩ := h
  exact ⟨B,⟨⟨hN,hp⟩,he,fun y => (le_abs_self _).trans (hf' y),hn,k.nuclear,hf⟩,hc⟩

lemma shortPart_add (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) :
    shortPart hs hd + residual hs hd = discarded hs hd + retained hs hd := by
  rw [shortPart,residual,add_assoc,add_sub_cancel]

namespace Replacement
variable (h : Replacement hs hd B)
include h


lemma positive : PositiveRows (diagonalCost hs hd B) := by
  let := isFiniteMeasure_restrict.mpr h.finite.ne
  exact positive_added h.diag h.pos (PositiveRows.correction hs hd)

lemma price :
    averageCost hd (diagonalCost hs hd B) =
      totalPrice hd B + ∫ ω, expenditure hd (correction hs hd) ω ∂law d := by
  let := isFiniteMeasure_restrict.mpr h.finite.ne
  exact price_added hd h.pos.nuclear (controlled hs hd)

lemma projected_nuclear (ω : Sample d) : Nuclear (projectedTrial hs hd ω) := by
  let := isFiniteMeasure_restrict.mpr h.finite.ne
  rw [projectedTrial,← shortPart_add]
  exact nuclear_added ((diagonal_trial_control hs h.finite hd).nuclear ω) h.part h.rem
    ((controlled hs hd).nuclear ω)

lemma raised_control : Controlled (raisedTrial hs hd B) := by
  let := isFiniteMeasure_restrict.mpr h.finite.ne
  exact controlled_added (B := derivativeDiagonal hs hd)
    (diagonal_nuclear (corrected_nuclear hs hd (fields hd))) h.positive.control

lemma restored_control : Controlled (restoredTrial hs hd B) :=
  controlled_append h.raised_control h.rem

lemma raised_sa (ω : Sample d) : IsSelfAdjoint (raisedTrial hs hd B ω) :=
  sa_append (diagonal_sa hs hd) (h.positive.positive ω).positive.isSelfAdjoint

lemma restored_sa (ω : Sample d) : IsSelfAdjoint (restoredTrial hs hd B ω) :=
  sa_append (h.raised_sa ω) (residual_sa hs h.finite hd)

lemma dominates (ω : Sample d) (y : Vector d) :
    form (projectedTrial hs hd ω) y ≤ form (restoredTrial hs hd B ω) y := by
  rw [projectedTrial,← shortPart_add]
  exact projected_dominated (A:=derivativeDiagonal hs hd) (R:=residual hs hd)
    (Q:=correction hs hd ω) y (h.bound y)

lemma count_le (ω : Sample d) :
    N hd (correctedTrial hs hd) 1 ω ≤ N hd (restoredTrial hs hd B) 1 ω := by
  rw [projected_N]
  exact count_mono_at hd ω (h.projected_nuclear ω)
    (projected_self_adjoint (diagonal_sa hs hd) (discarded_selfAdjoint hs hd)
      (retained_selfAdjoint hs hd) (correction_positive hs hd ω))
    (h.restored_control.nuclear ω) (h.restored_sa ω) (h.dominates ω)

end Replacement

end StrictPolya.Residual
end
end

/-! ## The change from the derivative diagonal to the full trial operator -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 150000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
variable {Ω : Set (Ambient d)}

open StrictPolya.Random
variable {hd : 100000000 ≤ d} {hs : MeasurableSet Ω} {B : Ops d}


def trialChange (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) : ℝ :=
  ∫ ω, N hd (correctedTrial hs hd) 1 ω - N hd (diagonalTrial hs hd) 1 ω ∂law d

lemma trialChange_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d) :
    Integrable (fun ω => N hd (correctedTrial hs hd) 1 ω - N hd (diagonalTrial hs hd) 1 ω)
      (law d) :=
  (trial_integrable hs hf hd).sub (diagonal_trial_integrable hs hf hd)

namespace Replacement
variable (h : Replacement hs hd B)
include h

lemma raised_increase :
    (∫ ω, N hd (raisedTrial hs hd B) 1 ω - N hd (diagonalTrial hs hd) 1 ω ∂law d) ≤
      averageCost hd (diagonalCost hs hd B) :=
  h.positive.increase hd (trial_diagonal_rows hs hd) (diagonal_trial_control hs h.finite hd)
    (fun _ => diagonal_sa hs hd)

lemma restored_increase :
    trialChange hs hd ≤
      averageCost hd (diagonalCost hs hd B) +
        increment hs hd (diagonalCost hs hd B) (residual hs hd) := by
  have hm := h.raised_control.N_int hd h.raised_sa zero_lt_one
  have hr := h.restored_control.N_int hd h.restored_sa zero_lt_one
  have hdg := diagonal_trial_integrable hs h.finite hd
  refine le_trans ?_ (add_le_add_left h.raised_increase _)
  change _ ≤ _ + ∫ ω, N hd (restoredTrial hs hd B) 1 ω - N hd (raisedTrial hs hd B) 1 ω ∂law d
  have ht := trial_integrable hs h.finite hd
  rw [integral_sub hm hdg,integral_sub hr hm,trialChange,integral_sub ht hdg]
  exact (sub_le_sub (integral_mono ht hr h.count_le) le_rfl).trans_eq (by ring)

end Replacement

end StrictPolya.Residual
end
end

/-! ## Expected budgets for replacing two pieces simultaneously -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 130000

set_option backward.isDefEq.respectTransparency true
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
variable {Ω : Set (Ambient d)}

open Frames
open StrictPolya.Random (N Sample totalPrice correction expenditure)
variable {hd : 100000000 ≤ d} {hs : MeasurableSet Ω}
variable {B : Frame d → Ops d}


def simpleBudget (Ω : Set (Ambient d)) :=
  0.00002 * heatLoss Ω (1/4) + 0.879 * heatLoss Ω (shortTime d)

def totalBudget (Ω : Set (Ambient d)) :=
  simpleBudget Ω + (0.013 * heatLoss Ω (1/4) + 0.176 * upperLoss Ω)

lemma short_heat_le (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d) :
    heatLoss Ω (shortTime d) ≤ heatLoss Ω (1/4) := by
  exact heatLoss_mono hs hf (shortTime_pos hd).le ((shortTime_lt hd).le.trans (by norm_num))

lemma totalBudget_le (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d) :
    totalBudget Ω ≤ 100 * heatLoss Ω (1/4) := by
  unfold totalBudget simpleBudget
  linarith only [short_heat_le hs hf hd,upperLoss_le hd Ω,heatLoss_nonneg Ω
    (by norm_num : (0:ℝ) ≤ 1/4)]

lemma replacements (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d)
    (hshort : MeanOrder hd (fun U => shortOperator (Channel.measurable hs U) hd)
      (0.879 * heatLoss Ω (shortTime d))) :
    ∃ (B : Frame d → Ops d) (g : Frame d → ℝ),
      (∀ U, Replacement (Channel.measurable hs U) hd (B U)) ∧
      Expected (law d) (fun U => totalPrice hd (B U)) (simpleBudget Ω) ∧
      Expected (law d) g (80000 * heatLoss Ω (1/4)) ∧
      ∀ U, OrderBound hd (residual (Channel.measurable hs U) hd) (g U) := by
  obtain ⟨s,hs',hS⟩ := hshort
  obtain ⟨t,ht,hT⟩ := discarded_bound hs hf hd
  obtain ⟨r,hr,hR⟩ := retained_bound hs hf hd
  have h₁ (U : Frame d) : OrderBound hd (shortPart (Channel.measurable hs U) hd) (t U + s U) := by
    rw [shortPart]
    exact OrderBound.add (hT U) (hS U)
  have h₂ (U : Frame d) : OrderBound hd (residual (Channel.measurable hs U) hd) (r U + s U) := by
    rw [residual]
    exact OrderBound.sub (hR U) (hS U)
  choose B hB hp using fun U => exists_replacement (finite_domain U hs hf) (h₁ U) (h₂ U)
  refine ⟨B,_,hB,(ht.add hs').mono hp,(hr.add hs').le ?_,h₂⟩
  linarith only [short_heat_le hs hf hd,heatLoss_nonneg Ω (by norm_num : (0:ℝ) ≤ 1/4)]

end StrictPolya.Residual
end
end

/-! ## Restoring the off-diagonal trial operator -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 120000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
variable {Ω : Set (Ambient d)}

open Frames
open StrictPolya.Random (N Sample totalPrice correction expenditure)
variable {hd : 100000000 ≤ d} {hs : MeasurableSet Ω}
variable {B : Frame d → Ops d}


def raisedCost (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) (B : Frame d → Ops d)
    (U : Frame d) :=
  diagonalCost (Channel.measurable hs U) hd (B U)

lemma raisedCost_budget (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d)
    (hB : ∀ U, Replacement (Channel.measurable hs U) hd (B U))
    (hp : Expected (law d) (fun U => totalPrice hd (B U)) (simpleBudget Ω)) :
    Expected (law d) (fun U => averageCost hd (raisedCost hs hd B U)) (totalBudget Ω) :=
  (hp.add (StrictPolya.Field.price hd hs hf)).mono (fun U => (hB U).price.le)

/-- Expected change from the derivative diagonal to the corrected trial operator.
A single diagonal majorant absorbs both order-bounded parts. -/
theorem restore (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d)
    (hshort : MeanOrder hd (fun U => shortOperator (Channel.measurable hs U) hd)
      (0.879 * heatLoss Ω (shortTime d))) :
    Expected (law d) (fun U => trialChange (Channel.measurable hs U) hd)
      (0.879 * heatLoss Ω (shortTime d) + 0.176 * upperLoss Ω +
        (0.00002 + 0.013 + 0.043) * heatLoss Ω (1/4)) := by
  obtain ⟨B,g,hB,hp,hg,ho⟩ := replacements hs hf hd hshort
  have h := raisedCost_budget hs hf hd hB hp
  have hk : ∀ᵐ U ∂law d, PositiveRows (raisedCost hs hd B U) :=
    ae_of_all _ fun U => (hB U).positive
  have hs' := final_estimate hs hf hd hk (h.le (totalBudget_le hs hf hd)) hg (ae_of_all _ ho)
  refine ((h.add hs').mono (fun U => (hB U).restored_increase)).le ?_
  unfold totalBudget simpleBudget
  exact le_of_eq (by ring)

end StrictPolya.Residual
end
end
