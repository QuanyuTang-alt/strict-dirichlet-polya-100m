/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Frames.Invariant
public import StrictPolya.Frames.Tilt
public import StrictPolya.Geometry.RowIntegral
public import StrictPolya.Times
import Mathlib.Tactic

/-! # Displacements in a random frame and heat times -/

/-! ## Thin spherical shells and orbit averages -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Frames
open TopologicalSpace
variable {d : ℕ}

open Real


theorem radial_lower {p t : ℝ} (hp : 1 ≤ p) (ht : p ≤ t) :
    1 ≤ retainedRadialDensity p 0 t := by
  have hp' : 0 < p := by linarith
  have ht' := hp'.trans_le ht
  unfold retainedRadialDensity retainedGammaFactor
  simp only [Nat.cast_zero, zero_div, add_zero, sub_zero, rpow_one, ite_eq_left ht',
    Gamma_add_one hp'.ne', div_self (mul_pos hp' (Gamma_pos_of_pos hp')).ne', one_mul]
  exact one_le_rpow ((le_div_iff₀ hp').mpr (by simpa)) (sub_nonneg.mpr hp)

theorem shell_lower (hd : 3 < d) {a : ℝ} (ha : 0 < a) :
    phaseDensity d * a ≤
    ∫ ξ : Ambient d, (Icc (-a) 0).indicator (fun _ => (1:ℝ)) (radialGap ξ)
      ∂angularFrequencyMeasure d := by
  let p : ℝ := (d:ℝ)/2
  have hp : 1 ≤ p := by
    have : (3:ℝ) < d := by exact_mod_cast hd
    unfold p; linarith
  have he := angular_integral_retainedRadialDensity (K := 0) (by omega : 0 < d)
    (fun t => (Icc (-a) 0).indicator (fun _ => (1:ℝ)) (p-t))
  simp only [add_zero,pow_zero,mul_one,div_one] at he
  refine le_trans ?_ he.ge
  apply mul_le_mul_of_nonneg_left _ (phaseDensity_nonneg d)
  have h (t : ℝ) :
      retainedRadialDensity p 0 t * (Icc (-a) 0).indicator (fun _ => (1:ℝ)) (p-t) =
      (Icc p (p+a)).indicator (retainedRadialDensity p 0) t := by
    have e : p-t ∈ Icc (-a) 0 ↔ t ∈ Icc p (p+a) := by
      simp only [mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
    simp [indicator,e]
  change a ≤ ∫ t, retainedRadialDensity p 0 t * (Icc (-a) 0).indicator (fun _ => (1:ℝ)) (p-t)
  simp_rw [h,integral_indicator measurableSet_Icc]
  have hi : IntegrableOn (retainedRadialDensity p 0) (Icc p (p+a)) := by
    apply ContinuousOn.integrableOn_Icc
    have hh : ContinuousOn (fun t : ℝ =>
        retainedGammaFactor p 0 * (t/p) ^ (p - (0:ℕ)/2 - 1)) (Icc p (p+a)) := by
      have : 0 < p := by linarith
      exact continuousOn_const.mul ((continuousOn_id.div_const _).rpow_const
        (fun t ht => Or.inl (div_pos (this.trans_le ht.1) this).ne'))
    exact hh.congr fun t ht => by
      rw [retainedRadialDensity,ite_eq_left (by linarith [ht.1] : 0 < t)]
  have h1 := setIntegral_mono_on (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
    hi measurableSet_Icc (fun t ht => radial_lower hp ht.1)
  simpa [setIntegral_const,Real.volume_real_Icc,ha.le] using h1

theorem integral_mean {g : Ambient d → ℝ} (gm : Measurable g)
    (gi : Integrable g (angularFrequencyMeasure d)) :
    (∫ ξ, mean ξ g ∂angularFrequencyMeasure d) = ∫ ξ, g ξ ∂angularFrequencyMeasure d := by
  have hm : Measurable (fun u : Frame d × Ambient d => g (dir u.2 u.1)) :=
    gm.comp iso_symm_cont.measurable
  have hpr (U : Frame d) : MeasurePreserving (iso U).symm
      (angularFrequencyMeasure d) (angularFrequencyMeasure d) :=
    (iso U).symm.measurePreserving.smul_measure _
  have hi : Integrable (fun u : Frame d × Ambient d => g (dir u.2 u.1))
      ((law d).prod (angularFrequencyMeasure d)) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun U => ((hpr U).integrable_comp_emb (iso U).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr gi,?_⟩
    simp only [dir, (hpr _).integral_comp
      (iso _).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun ξ => ‖g ξ‖)]
    exact integrable_const _
  unfold mean
  rw [← integral_integral_swap (f := fun U ξ => g (dir ξ U)) hi]
  simp only [dir, (hpr _).integral_comp
    (iso _).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding g, integral_const,
    probReal_univ, one_smul]

end Frames
end StrictPolya
end
end

/-! ## Gaussian comparison on the outer shell -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Frames
open TopologicalSpace
variable {d : ℕ}

open Real

variable {f : ℝ → ℝ} (fm : Measurable f) (fp : ∀ x, 0 ≤ f x)
  (fi : Integrable (fun x => f x * exp (-x^2)))
include fm fp fi

theorem gaussian_dilate {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun x => f (x/r) * exp (-x^2)) ∧
    (∫ x, f (x/r) * exp (-x^2)) ≤ r * ∫ x, f x * exp (-x^2) := by
  have hp : 0 < r := by linarith
  have hi := (integrable_comp_mul_left_iff _ (inv_ne_zero hp.ne')).mpr fi
  have h (x : ℝ) : f (x/r) * exp (-x^2) ≤
      f (r⁻¹ * x) * exp (-(r⁻¹*x)^2) := by
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (fp _)
    rw [exp_le_exp,neg_le_neg_iff,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity)
      ((inv_le_one₀ hp).mpr hr))
  have hi' : Integrable (fun x => f (x/r) * exp (-x^2)) := by
    apply hi.mono' (by exact ((fm.comp (measurable_id.div_const r)).mul
      (show Measurable (fun x : ℝ => exp (-x^2)) by fun_prop)).aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (fp _) (exp_pos _).le)]
    exact h x
  refine ⟨hi', (integral_mono hi' hi h).trans_eq ?_⟩
  simpa only [inv_inv,abs_of_pos hp,smul_eq_mul] using
    Measure.integral_comp_mul_left (fun x => f x * exp (-x^2)) r⁻¹

theorem gaussian_section {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun z : Ambient 1 => f (z 0/r) * exp (-‖z‖^2)) ∧
    (∫ z : Ambient 1, f (z 0/r) * exp (-‖z‖^2)) ≤ r * ∫ x, f x * exp (-x^2) := by
  obtain ⟨hi,hl⟩ := gaussian_dilate fm fp fi hr
  let g := fun (_ : Fin 1) (x : ℝ) => f (x/r) * exp (-x^2)
  have hh := ambient_integral_prod g
  have hg := ambient_integrable_prod (f := g) (fun _ => hi)
  simp only [g,Fin.prod_univ_one] at hh hg
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_one]
  exact ⟨hg,hh.trans_le hl⟩

def scale (p s : ℝ) := √(p-s) / √p
def shellTest (p a : ℝ) (f : ℝ → ℝ) (s : ℝ) (z : Ambient 1) :=
  (Icc (-a) 0).indicator (fun t => f (z 0 / scale p t)) s

omit fp fi in
theorem shell_meas (p a : ℝ) : Measurable (Function.uncurry (shellTest p a f)) := by
  unfold Function.uncurry shellTest Set.indicator
  apply Measurable.ite (measurable_fst measurableSet_Icc) _ measurable_const
  apply fm.comp
  unfold scale
  fun_prop

omit fm fi in
theorem shell_nonneg (p a s : ℝ) (z : Ambient 1) : 0 ≤ shellTest p a f s z :=
  Set.indicator_nonneg (fun _ _ => fp _) _

theorem shell_cartesian {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    Integrable (fun u : ℝ × Ambient 1 => shellTest p a f u.1 u.2 * exp (-u.1 - ‖u.2‖^2)) ∧
    (∫ u : ℝ × Ambient 1, shellTest p a f u.1 u.2 * exp (-u.1 - ‖u.2‖^2)) ≤
      a * (exp a * scale p (-a) * ∫ x, f x * exp (-x^2)) := by
  let F (z : Ambient 1) (s : ℝ) := shellTest p a f s z * exp (-s - ‖z‖^2)
  have hm : Measurable (Function.uncurry F) :=
    ((shell_meas fm p a).comp measurable_swap).mul
      (show Measurable (fun u : Ambient 1 × ℝ => exp (-u.2 - ‖u.1‖^2)) by fun_prop)
  have h0 (z s) : 0 ≤ F z s := mul_nonneg (shell_nonneg fp _ _ _ _) (exp_pos _).le
  let M := ∫ x, f x * exp (-x^2)
  let h := (Icc (-a) 0).indicator (fun _ => exp a * scale p (-a) * M)
  have hi : Integrable h := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hb (s : ℝ) : Integrable (fun z => F z s) ∧ (∫ z, F z s) ≤ h s := by
    by_cases hs : s ∈ Icc (-a) 0
    · have h1 : 1 ≤ scale p s := by
        rw [scale,le_div_iff₀ (by positivity),one_mul]
        exact sqrt_le_sqrt (by linarith [hs.2])
      have h2 : scale p s ≤ scale p (-a) :=
        div_le_div_of_nonneg_right (sqrt_le_sqrt (by linarith [hs.1])) (sqrt_nonneg _)
      have he (z) : F z s = exp (-s) * (f (z 0 / scale p s) * exp (-‖z‖^2)) := by
        unfold F; rw [shellTest,indicator_of_mem hs,sub_eq_add_neg,exp_add]; ring
      obtain ⟨hfi,hfl⟩ := gaussian_section fm fp fi h1
      simp_rw [he,h,indicator_of_mem hs,integral_const_mul]
      refine ⟨hfi.const_mul _, (mul_le_mul_of_nonneg_left hfl (exp_pos _).le).trans ?_⟩
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (exp_le_exp.mpr (by linarith [hs.1])) h2 (by linarith) (exp_pos _).le)
        (integral_nonneg fun _ => mul_nonneg (fp _) (exp_pos _).le)
    · simp [F,shellTest,h,hs]
  obtain ⟨hi',hl⟩ := integrable_prod_of_integral_le F hm h0 (fun s => (hb s).1) hi
    (fun s => (hb s).2)
  refine ⟨hi'.swap,(integral_prod_swap (Function.uncurry F)).trans_le (hl.trans_eq ?_)⟩
  simp [h,integral_indicator measurableSet_Icc,Real.volume_real_Icc,ha.le,M]

end Frames
end StrictPolya
end
end

/-! ## Density domination for spherical coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Frames
open TopologicalSpace
variable {d : ℕ}

open Real


theorem shell_mean (hd : 3 < d) (i : Fin d) {v : Ambient d} (hv : v ≠ 0)
    (a : ℝ) (f : ℝ → ℝ) (ξ : Ambient d) :
    mean ξ (fun y => shellTest ((d:ℝ)/2) a f (radialGap y)
      (retainCoords (fun _ : Fin 1 => i) y)) =
      (Icc (-a) 0).indicator (fun _ => (1:ℝ)) (radialGap ξ) *
        ∫ U, f (dir v U i * √((d:ℝ)/2) / ‖v‖) ∂law d := by
  let p := (d:ℝ)/2
  have hp : 0 < p := by
    have : 0 < d := by omega
    unfold p; positivity
  let w := (‖ξ‖ / ‖v‖) • v
  have hw : ‖ξ‖ = ‖w‖ := by
    rw [show w = _ from rfl,norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
  rw [mean_eq hw]
  have he (U : Frame d) : radialGap (dir w U) = radialGap ξ := by
    simp only [radialGap,dir_norm,hw]
  unfold mean shellTest
  simp only [he,retainCoords_apply]
  by_cases hs : radialGap ξ ∈ Icc (-a) 0
  · simp only [indicator_of_mem hs,one_mul]
    have hn : ‖ξ‖ ≠ 0 := by
      intro hn
      have := hs.2
      unfold radialGap at this
      rw [hn] at this
      unfold p at hp; linarith
    have hq : scale p (radialGap ξ) = ‖ξ‖ / √p := by
      simp only [scale,radialGap,p,sub_sub_cancel,Real.sqrt_sq (norm_nonneg _)]
    apply integral_congr_ae
    filter_upwards with U
    change f (dir w U i / scale p (radialGap ξ)) = _
    rw [hq]
    congr 1
    simp only [dir,w,map_smul,PiLp.smul_apply,smul_eq_mul]
    have := norm_ne_zero_iff.mpr hv
    have : √p ≠ 0 := (sqrt_pos.mpr hp).ne'
    change _ = _ * √p / ‖v‖
    field_simp
  · simp [hs]

variable {f : ℝ → ℝ} (fm : Measurable f) (fp : ∀ x, 0 ≤ f x)
  (fi : Integrable (fun x => f x * exp (-x^2)))
include fm fp fi

theorem shell_gaussian (hd : 3 < d) (i : Fin d) {v : Ambient d} (hv : v ≠ 0)
    {a : ℝ} (ha : 0 < a) :
    (∫ U, f (dir v U i * √((d:ℝ)/2) / ‖v‖) ∂law d) ≤
      exp (radialLoss d 1) / √π *
        (exp a * scale ((d:ℝ)/2) (-a) * ∫ x, f x * exp (-x^2)) := by
  let p := (d:ℝ)/2
  have hd' : 0 < d := by omega
  have hp : 0 < p := by unfold p; positivity
  let e := fun _ : Fin 1 => i
  have he : Function.Injective e := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨hji,hjl⟩ := shell_cartesian fm fp fi hp ha
  obtain ⟨hi,hl⟩ := angular_radialGap_le hd e he (shellTest p a f)
    (shell_meas fm p a) (shell_nonneg fp p a) hji
  have hm : Measurable (fun ξ => shellTest p a f (radialGap ξ) (retainCoords e ξ)) := (shell_meas fm p a).comp ((show Measurable (radialGap (d:=d)) by
    unfold radialGap; fun_prop).prodMk (retainCoords_continuous e).measurable)
  rw [← integral_mean hm hi] at hl
  simp only [p,e,shell_mean hd i hv,integral_mul_const,
    pow_one] at hl
  have hV := phaseDensity_pos hd'
  have hr := mul_le_mul_of_nonneg_right (shell_lower hd ha)
    (integral_nonneg (μ := law d) (f := fun U => f (dir v U i * √((d:ℝ)/2) / ‖v‖))
      (fun _ => fp _))
  refine (mul_le_mul_iff_right₀ (mul_pos hV ha)).mp ?_
  exact (hr.trans hl).trans ((mul_le_mul_of_nonneg_left hjl (by positivity)).trans_eq (by ring))

/-- Domination of the standardized frame coordinate by the Gaussian of variance 1/2. -/
theorem standardized (hd : 3 < d) (i : Fin d) {v : Ambient d} (hv : v ≠ 0) :
    (∫ U, f (dir v U i * √((d:ℝ)/2) / ‖v‖) ∂law d) ≤
      exp (radialLoss d 1) / √π * ∫ x, f x * exp (-x^2) := by
  let p := (d:ℝ)/2
  have hd' : 0 < d := by omega
  have hp : 0 < p := by unfold p; positivity
  have ht : Continuous (fun a => exp (radialLoss d 1) / √π *
      (exp a * scale p (-a) * ∫ x, f x * exp (-x^2))) := by
    unfold scale; fun_prop
  have hl := ge_of_tendsto (ht.continuousWithinAt (s := Ioi 0) (x := 0))
    (eventually_mem_nhdsWithin.mono fun a ha => shell_gaussian fm fp fi hd i hv ha)
  simpa only [scale,neg_zero,sub_zero,exp_zero,one_mul,div_self (sqrt_pos.mpr hp).ne'] using hl

end Frames
end StrictPolya
end
end

/-! ## Cosine -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Frames
open TopologicalSpace
variable {d : ℕ}

open Real


theorem coordinate_gaussian (hd : 3 < d) (i : Fin d) {v : Ambient d} (hv : v ≠ 0)
    {f : ℝ → ℝ} (fm : Measurable f) (fp : ∀ x, 0 ≤ f x)
    (fi : Integrable (fun x => f (‖v‖ / √((d:ℝ)/2) * x) * exp (-x^2))) :
    (∫ U, f (dir v U i) ∂law d) ≤
      exp (radialLoss d 1) / √π * ∫ x, f (‖v‖ / √((d:ℝ)/2) * x) * exp (-x^2) := by
  have hd' : 0 < d := by omega
  have hn := norm_pos_iff.mpr hv
  have hq : 0 < √((d:ℝ)/2) := by positivity
  have hl := standardized (f := fun x => f (‖v‖ / √((d:ℝ)/2) * x))
    (fm.comp (measurable_const.mul measurable_id)) (fun _ => fp _) fi hd i hv
  refine le_trans (le_of_eq ?_) hl
  apply integral_congr_ae
  filter_upwards with U
  congr 1
  field_simp

theorem coordinate_cos (hd : 3 < d) (i : Fin d) (v : Ambient d) (a : ℝ) :
    (∫ U, (1 - cos (a * dir v U i)) ∂law d) ≤
      exp (radialLoss d 1) * (1 - exp (-(a^2 / (2*(d:ℝ))) * ‖v‖^2)) := by
  by_cases hv : v = 0
  · simp [hv,dir]
  let b := a * (‖v‖ / √((d:ℝ)/2)) / 2
  have he (x : ℝ) : (1 - cos (a * (‖v‖ / √((d:ℝ)/2) * x))) * exp (-x^2) =
      exp (-x^2) - cos (2*b*x) * exp (-x^2) := by
    rw [show a * (‖v‖ / √((d:ℝ)/2) * x) = 2*b*x by unfold b; ring]; ring
  have hi : Integrable (fun x => cos (2*b*x) * exp (-x^2)) :=
    gaussian_integrable.bdd_mul (by fun_prop)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have hf : Integrable (fun x => (1 - cos (a * (‖v‖ / √((d:ℝ)/2) * x))) * exp (-x^2)) := by
    simp_rw [he]
    exact gaussian_integrable.sub hi
  have hl := coordinate_gaussian hd i hv (f := fun x => 1 - cos (a*x))
    (by fun_prop) (fun _ => sub_nonneg.mpr (cos_le_one _)) hf
  have hb : -b^2 = -(a^2 / (2*(d:ℝ))) * ‖v‖^2 := by
    unfold b
    rw [div_pow,mul_pow,div_pow,sq_sqrt (by positivity)]
    ring
  simp_rw [he,integral_sub gaussian_integrable hi,gaussian_integral,gaussian_cos_integral,hb] at hl
  refine hl.trans_eq ?_
  field_simp

theorem mean_cos (hd : 100000000 ≤ d) (v u : Ambient d) :
    (∫ U, (1 - cos ⟪u,dir v U⟫_ℝ) ∂law d) ≤
      1.000001 * (1 - exp (-(‖u‖^2 / (2*(d:ℝ))) * ‖v‖^2)) := by
  let i : Fin d := ⟨0,by omega⟩
  have h : ‖u‖ = ‖‖u‖ • coordinate i‖ := by
    rw [norm_smul,coord_norm,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  have he := mean_inner v h (fun x => 1 - cos x)
  simp only [mean,real_inner_smul_left,coord_inner] at he
  rw [he]
  refine (coordinate_cos (by omega) i v ‖u‖).trans
    (mul_le_mul_of_nonneg_right (exp_radialLoss_one hd).le ?_)
  rw [sub_nonneg,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

theorem mean_short (hd : 100000000 ≤ d) {e : Ambient d} (he : ‖e‖ = 1) (v : Ambient d) :
    (∫ U, (1 - cos ⟪(π/shortRadius) • iso U e,v⟫_ℝ) ∂law d) ≤
      1.000001 * (1 - exp (-shortTime d * ‖v‖^2)) := by
  have hp : 0 < π / shortRadius := by unfold shortRadius; positivity
  have h := mean_cos hd v ((π/shortRadius) • e)
  simp only [real_inner_smul_left,dir,norm_smul,Real.norm_of_nonneg hp.le,he,mul_one] at h
  simp only [real_inner_smul_left,LinearIsometryEquiv.inner_map_eq_flip]
  rwa [show shortTime d = (π/shortRadius)^2 / (2*(d:ℝ)) by unfold shortTime; ring]

theorem mean_abs (hd : 100000000 ≤ d) {e : Ambient d} (he : ‖e‖ = 1) (v : Ambient d) :
    (∫ U, |⟪iso U e,v⟫_ℝ| ∂law d) ≤ ‖v‖ / √d := by
  let i : Fin d := ⟨0,by omega⟩
  have h := mean_inner v (he.trans (coord_norm i).symm) (fun x => |x|)
  simp only [mean,coord_inner] at h
  simp only [LinearIsometryEquiv.inner_map_eq_flip]
  change (∫ U, |⟪e,dir v U⟫_ℝ| ∂law d) ≤ _
  rw [h,← sqrt_sq (norm_nonneg v),← sqrt_div (sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have hs := (convexOn_pow (𝕜:=ℝ) 2).map_integral_le (by fun_prop) isClosed_Ici
    (ae_of_all (law d) fun U => abs_nonneg (dir v U i))
    (int_cont (coord_cont v i).abs) (int_cont ((coord_cont v i).abs.pow 2))
  simpa only [Function.comp_apply,sq_abs,frame_second] using hs

end Frames
end StrictPolya
end
end
