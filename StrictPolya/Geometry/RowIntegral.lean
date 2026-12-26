/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Forms.Dirichlet
public import HighDimPolya.Lift.Gaussian
public import HighDimPolya.Localization.Position
public import StrictPolya.Geometry.Defs
public import StrictPolya.Geometry.EllipseIntegrals
public import StrictPolya.Geometry.MissBounds
public import StrictPolya.Geometry.Multiplier
public import StrictPolya.Heat
import Mathlib.Tactic

/-! # Phase volume of events requiring repeated coordinate misses -/

/-! ## A Gaussian upper bound for the gamma-normalized radial density -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 800000

/-- The maximal logarithmic loss for k retained coordinates, with a cubic upper bound. -/
def radialLoss (d k : ℕ) : ℝ :=
  ((k : ℝ)+2)^2 / (4 * (d:ℝ)) * (1 + ((k:ℝ)+2)/(d:ℝ))

lemma radialLoss_nonneg (d k : ℕ) : 0 ≤ radialLoss d k := by
  unfold radialLoss
  positivity

private lemma radial_log_bound {p c u : ℝ} (hc : 0 ≤ c) (hp : c < p) (hu : 0 < u) :
    log (u / p) * (p - c) ≤ u - p + c^2 / (2*p) * (1 + c/p) := by
  have hp' := hc.trans_lt hp
  have hb := sub_pos.mpr hp
  have hl := log_one_sub_quadratic_le (div_nonneg hc hp'.le) ((div_lt_one hp').mpr hp)
  have ht := log_le_sub_one_of_pos (div_pos hu hb)
  have he : log (u/p) = log (u/(p-c)) + log (1 - c/p) := by
    rw [show 1-c/p = (p-c)/p by field_simp,
      log_div hu.ne' hp'.ne', log_div hu.ne' hb.ne', log_div hb.ne' hp'.ne']
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right (add_le_add ht hl) hb.le).trans_eq ?_
  field_simp
  ring

theorem retainedRadialDensity_gaussian {d k : ℕ} (hk : k + 2 < d) (u : ℝ) :
    0 ≤ retainedRadialDensity ((d:ℝ)/2) k u ∧
    retainedRadialDensity ((d:ℝ)/2) k u ≤ exp (radialLoss d k) * exp (u - (d:ℝ)/2) := by
  have hr : (k:ℝ) + 2 < d := by exact_mod_cast hk
  let p := (d:ℝ)/2
  let c := (k:ℝ)/2 + 1
  have hp : c < p := by dsimp [c,p]; linarith only [hr]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp' := hc.trans_lt hp
  have hg := retainedGammaFactor_bounds (K := k) (p := p) (by dsimp [c] at hp; linarith)
  refine ⟨(retainedRadialDensity_envelope hp.le u).1, ?_⟩
  unfold retainedRadialDensity
  by_cases hu : 0 < u
  · rw [ite_eq_left hu]
    apply (mul_le_of_le_one_left (rpow_nonneg (div_nonneg hu.le hp'.le) _) hg.2).trans
    rw [rpow_def_of_pos (div_pos hu hp'), ← exp_add, exp_le_exp]
    rw [show (d:ℝ)/2 - (k:ℝ)/2 - 1 = p-c by dsimp [p,c]; ring]
    refine (radial_log_bound hc hp hu).trans_eq ?_
    dsimp [p,c,radialLoss]
    ring
  · rw [ite_eq_right hu, mul_zero]
    positivity

theorem radialLoss_early {d k : ℕ} (hd : 100000000 ≤ d) (hk : k ≤ earlyLength d + 1) :
    radialLoss d k ≤ 0.082 := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith only [hd']
  have hk' : (k:ℝ) ≤ earlyLength d + (1:ℝ) := by exact_mod_cast hk
  have hk'' : (k:ℝ) + 2 ≤ 300 * log d + 4 := by linarith only [hk',earlyLength_upper hd]
  have h0 : ((k:ℝ)+2)/(d:ℝ) ≤ 1/10000 := by
    apply (div_le_iff₀ hd0).mpr
    linarith only [hk'',log_linear_bound hd']
  have h1 : ((k:ℝ)+2)^2/(4*(d:ℝ)) ≤ 0.326/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h2 := (div_le_iff₀ hd0).mp (log_square_div_bound hd')
    have h3 := pow_le_pow_left₀ (by positivity) hk'' 2
    linarith only [h2,h3]
  exact (mul_le_mul h1 (add_le_add le_rfl h0) (by positivity) (by norm_num)).trans
    (by norm_num)

theorem radialLoss_head_extra {d k : ℕ} (hd : 100000000 ≤ d) (hk : k ≤ 1502) :
    radialLoss d k ≤ 0.0057 := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith only [hd']
  have hk' : (k:ℝ) ≤ 1502 := by exact_mod_cast hk
  have h0 : ((k:ℝ)+2)/(d:ℝ) ≤ 1/10000 := by
    apply (div_le_iff₀ hd0).mpr
    linarith only [hd',hk']
  have h1 : ((k:ℝ)+2)^2/(4*(d:ℝ)) ≤ 1504^2 / (4*100000000) :=
    div_le_div₀ (by norm_num) (pow_le_pow_left₀ (by positivity) (by linarith only [hk']) _)
      (by norm_num) (by linarith only [hd'])
  exact (mul_le_mul h1 (add_le_add le_rfl h0) (by positivity) (by norm_num)).trans
    (by norm_num)

theorem radialLoss_head {d k : ℕ} (hd : 100000000 ≤ d) (hk : k ≤ 1501) :
    radialLoss d k ≤ 0.0057 := radialLoss_head_extra hd (by omega)

theorem radialLoss_one {d : ℕ} (hd : 100000000 ≤ d) :
    radialLoss d 1 ≤ 9 / (2*(d:ℝ)) := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith only [hd']
  unfold radialLoss
  norm_num
  field_simp
  linarith only [hd']

theorem exp_radialLoss_early {d k : ℕ} (hd : 100000000 ≤ d) (hk : k ≤ earlyLength d + 1) :
    exp (radialLoss d k) < 1.09 :=
  (exp_le_exp.mpr (radialLoss_early hd hk)).trans_lt
    ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_lt (by norm_num))

theorem exp_radialLoss_head_extra {d k : ℕ} (hd : 100000000 ≤ d) (hk : k ≤ 1502) :
    exp (radialLoss d k) < 1.006 :=
  (exp_le_exp.mpr (radialLoss_head_extra hd hk)).trans_lt
    ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_lt (by norm_num))

theorem exp_radialLoss_head {d k : ℕ} (hd : 100000000 ≤ d) (hk : k ≤ 1501) :
    exp (radialLoss d k) < 1.006 := exp_radialLoss_head_extra hd (by omega)

theorem exp_radialLoss_one {d : ℕ} (hd : 100000000 ≤ d) :
    exp (radialLoss d 1) < 1.000001 := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith only [hd']
  have h : 9 / (2*(d:ℝ)) ≤ 1/10000000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hd']
  exact (exp_le_exp.mpr ((radialLoss_one hd).trans h)).trans_lt
    ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_lt (by norm_num))

end StrictPolya
end
end

/-! ## Joint Cartesian and shifted radial integrals -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {d k n : ℕ}

theorem measurable_retainedRadialDensity (p : ℝ) (k : ℕ) :
    Measurable (retainedRadialDensity p k) := by
  unfold retainedRadialDensity
  exact measurable_const.mul (Measurable.ite measurableSet_Ioi
    ((measurable_id.div_const p).pow_const _) measurable_const)

theorem integrable_sq_radius_of_integrable_density (hn : 2 < n) {g : ℝ → ℝ}
    (hm : Measurable g) (hg : ∀ u, 0 ≤ g u)
    (hi : Integrable (fun u => retainedRadialDensity (((n+k:ℕ):ℝ)/2) k u * g u)) :
    Integrable (fun y : Ambient n => g (‖y‖ ^ 2)) := by
  let p := ((n+k:ℕ):ℝ)/2
  let r (y : Ambient n) := ‖y‖^2
  let S (m : ℕ) := {u : ℝ | u ≤ m} ∩ {u | g u ≤ m}
  have hS (m : ℕ) : MeasurableSet (S m) :=
    measurableSet_Iic.inter (measurableSet_le hm measurable_const)
  have hr : Measurable r := by unfold r; fun_prop
  have hc : AECover (volume : Measure (Ambient n)) atTop (fun m => r ⁻¹' S m) := by
    refine ⟨ae_of_all _ fun y => ?_, fun m => hr (hS m)⟩
    filter_upwards [eventually_ge_atTop ⌈r y⌉₊, eventually_ge_atTop ⌈g (r y)⌉₊] with m h1 h2
    exact ⟨Nat.ceil_le.mp h1, Nat.ceil_le.mp h2⟩
  have hn' : 0 < n := by omega
  have hp : (k:ℝ)/2 + 1 ≤ p := by
    have h : (2:ℝ) < n := by exact_mod_cast hn
    unfold p
    push_cast
    linarith only [h]
  refine hc.integrable_of_integral_bounded_of_nonneg_ae
    (unitBallVolume (n+k) * p^p / √π^k * ∫ u, retainedRadialDensity p k u * g u) ?_
    (ae_of_all _ fun _ => hg _) (Eventually.of_forall fun m => ?_)
  · intro m
    have hs : r ⁻¹' S m ⊆ Metric.closedBall (0 : Ambient n) (√(m:ℝ)) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr hy.1
    have hf : volume (r ⁻¹' S m) ≠ ⊤ :=
      ((measure_mono hs).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
    have hc' : IntegrableOn (fun _ => (m:ℝ)) (r ⁻¹' S m) := integrableOn_const hf
    apply Integrable.mono' hc' (hm.comp hr).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (hr (hS m))] with y hy
    rw [Function.comp_apply, Real.norm_of_nonneg (hg _)]
    exact hy.2
  · have he : (∫ y in r ⁻¹' S m, g (‖y‖^2)) = ∫ y : Ambient n, (S m).indicator g (‖y‖^2) := by
      rw [← integral_indicator (hr (hS m))]
      exact integral_congr_ae (ae_of_all _ fun y => Set.indicator_comp_right r)
    rw [he, volume_integral_retainedRadialDensity (K := k) hn']
    apply mul_le_mul_of_nonneg_left
    · have hgi : Integrable (fun u => retainedRadialDensity p k u * (S m).indicator g u) := by
        exact (hi.indicator (hS m)).congr (ae_of_all _ fun _ =>
          Set.indicator_mul_right (S m) (retainedRadialDensity p k) g)
      apply integral_mono hgi hi
      intro u
      apply mul_le_mul_of_nonneg_left _ (retainedRadialDensity_envelope hp u).1
      by_cases h : u ∈ S m
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        exact hg _
    · have hv := unitBallVolume_pos (n+k)
      positivity

/-- The conditional density of the radial gap at retained vector z, before
multiplying by the phase volume divided by the K-th power of √π. -/
def jointDensity (d : ℕ) (s : ℝ) (z : Ambient k) : ℝ :=
  retainedRadialDensity ((d:ℝ)/2) k ((d:ℝ)/2 - ‖z‖^2 - s)

theorem measurable_jointDensity (d k : ℕ) :
    Measurable (Function.uncurry (jointDensity (k := k) d)) := by
  exact (measurable_retainedRadialDensity _ _).comp (show Measurable
    (fun u : ℝ × Ambient k => (d:ℝ)/2 - ‖u.2‖^2 - u.1) by fun_prop)

theorem jointDensity_bounds (hk : k + 2 < d) (s : ℝ) (z : Ambient k) :
    0 ≤ jointDensity d s z ∧ jointDensity d s z ≤ exp (radialLoss d k) * exp (-s-‖z‖^2) := by
  unfold jointDensity
  have h := retainedRadialDensity_gaussian hk ((d:ℝ)/2 - ‖z‖^2 - s)
  rwa [show (d:ℝ)/2 - ‖z‖^2 - s - (d:ℝ)/2 = -s - ‖z‖^2 by ring] at h

private lemma conditional_integral (hn : 2 < n) (g : ℝ → Ambient k → ℝ) (z : Ambient k) :
    let p := ((n+k:ℕ):ℝ)/2
    (∫ y : Ambient n, g (p - ‖z‖^2 - ‖y‖^2) z) =
      unitBallVolume (n+k) * p^p / √π^k * ∫ s, jointDensity (n+k) s z * g s z := by
  dsimp only
  let p := ((n+k:ℕ):ℝ)/2
  rw [volume_integral_retainedRadialDensity (K := k) (by omega : 0 < n)
    (fun u => g (p - ‖z‖^2 - u) z)]
  congr 1
  have h := integral_sub_left_eq_self (fun s => jointDensity (n+k) s z * g s z)
    volume (p - ‖z‖^2)
  simpa only [jointDensity, p, sub_sub_cancel] using h

private lemma conditional_integrable (hn : 2 < n) (g : ℝ → Ambient k → ℝ)
    (hm : Measurable (Function.uncurry g)) (hg : ∀ s z, 0 ≤ g s z) (z : Ambient k)
    (hi : Integrable (fun s => jointDensity (n+k) s z * g s z)) :
    Integrable (fun y : Ambient n => g (((n+k:ℕ):ℝ)/2 - ‖z‖^2 - ‖y‖^2) z) := by
  let p := ((n+k:ℕ):ℝ)/2
  refine integrable_sq_radius_of_integrable_density (k := k) hn
    (g := fun u => g (p - ‖z‖^2 - u) z)
    (hm.comp (show Measurable (fun u : ℝ => (p - ‖z‖^2 - u, z)) by fun_prop))
    (fun u => hg _ _) ?_
  have h := (integrable_comp_sub_left _ (p - ‖z‖^2)).mpr hi
  simpa only [jointDensity, p, sub_sub_cancel] using h

/-- Coordinate selection in a fixed orthogonal frame. -/
def retainCoords (e : Fin k → Fin d) (ξ : Ambient d) : Ambient k :=
  WithLp.toLp 2 fun i => ξ (e i)

@[simp] lemma retainCoords_apply (e : Fin k → Fin d) (ξ : Ambient d) (i : Fin k) :
    retainCoords e ξ i = ξ (e i) := rfl

lemma retainCoords_continuous (e : Fin k → Fin d) : Continuous (retainCoords e) := by
  unfold retainCoords
  exact (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) (e i))

private theorem angular_radialGap_eq_aux (hn : 2 < n)
    (e : Fin k → Fin (n+k)) (he : Function.Injective e)
    (g : ℝ → Ambient k → ℝ) (hm : Measurable (Function.uncurry g)) (hg : ∀ s z, 0 ≤ g s z)
    (hi : Integrable (fun u : ℝ × Ambient k => jointDensity (n+k) u.1 u.2 * g u.1 u.2)) :
    Integrable (fun ξ => g (radialGap ξ) (retainCoords e ξ)) (angularFrequencyMeasure (n+k)) ∧
    (∫ ξ, g (radialGap ξ) (retainCoords e ξ) ∂angularFrequencyMeasure (n+k)) =
      phaseDensity (n+k) / √π^k *
        ∫ u : ℝ × Ambient k, jointDensity (n+k) u.1 u.2 * g u.1 u.2 := by
  let p := ((n+k:ℕ):ℝ)/2
  let A := unitBallVolume (n+k) * p^p / √π^k
  let w (u : ℝ × Ambient k) := jointDensity (n+k) u.1 u.2 * g u.1 u.2
  let f (z : Ambient k × Ambient n) := g (p - ‖z.1‖^2 - ‖z.2‖^2) z.1
  have hf : Measurable f :=
    hm.comp (show Measurable (fun z : Ambient k × Ambient n =>
      (p - ‖z.1‖^2 - ‖z.2‖^2, z.1)) by fun_prop)
  have hw : Integrable w (volume.prod volume) := hi
  have hfi : Integrable f (volume.prod volume) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hw.prod_left_ae] with z hz
      exact conditional_integrable hn g hm hg z hz
    · apply (hw.integral_prod_right.const_mul A).congr
      exact ae_of_all _ fun z => by
        change A * (∫ s, w (s,z)) = ∫ y : Ambient n, ‖g (p - ‖z‖^2 - ‖y‖^2) z‖
        simp_rw [Real.norm_of_nonneg (hg _ _)]
        exact (conditional_integral hn g z).symm
  have hfe : (∫ z, f z ∂volume.prod volume) = A * ∫ u, w u ∂volume.prod volume := by
    rw [integral_prod _ hfi, integral_prod_symm _ hw, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => conditional_integral hn g z)
  let E := retainedFrameSplit e he
  have hE : MeasurePreserving E volume (volume.prod volume) := retainedFrameSplit_measurePreserving e he
  have heq : (fun ξ => g (radialGap ξ) (retainCoords e ξ)) = f ∘ E := by
    funext ξ
    have hz : retainCoords e ξ = (E ξ).1 := by
      ext j
      exact (retainedFrameSplit_fst e he ξ j).symm
    rw [hz, radialGap, retainedFrameSplit_norm_sq e he, ← sub_sub]
    rfl
  rw [heq, angularFrequencyMeasure]
  refine ⟨(hE.integrable_comp_of_integrable hfi).smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    Function.comp_def, hE.integral_comp E.toHomeomorph.measurableEmbedding f, hfe]
  change _ * (A * ∫ u, w u ∂volume.prod volume) =
    phaseDensity (n+k) / √π^k * ∫ u, w u ∂volume.prod volume
  unfold A phaseDensity p
  ring

/-- Radial gap and any ordered selection of k distinct coordinates. -/
theorem angular_radialGap_eq (hk : k + 2 < d)
    (e : Fin k → Fin d) (he : Function.Injective e)
    (g : ℝ → Ambient k → ℝ) (hm : Measurable (Function.uncurry g)) (hg : ∀ s z, 0 ≤ g s z)
    (hi : Integrable (fun u : ℝ × Ambient k => jointDensity d u.1 u.2 * g u.1 u.2)) :
    Integrable (fun ξ => g (radialGap ξ) (retainCoords e ξ)) (angularFrequencyMeasure d) ∧
    (∫ ξ, g (radialGap ξ) (retainCoords e ξ) ∂angularFrequencyMeasure d) =
      phaseDensity d / √π^k *
        ∫ u : ℝ × Ambient k, jointDensity d u.1 u.2 * g u.1 u.2 := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n + k := ⟨d-k, by omega⟩
  exact angular_radialGap_eq_aux (by omega) e he g hm hg hi

/-- Product Gaussian estimate for the radial gap and any k coordinates. -/
theorem angular_radialGap_le (hk : k + 2 < d)
    (e : Fin k → Fin d) (he : Function.Injective e)
    (g : ℝ → Ambient k → ℝ) (hm : Measurable (Function.uncurry g)) (hg : ∀ s z, 0 ≤ g s z)
    (hi : Integrable (fun u : ℝ × Ambient k => g u.1 u.2 * exp (-u.1 - ‖u.2‖^2))) :
    Integrable (fun ξ => g (radialGap ξ) (retainCoords e ξ)) (angularFrequencyMeasure d) ∧
    (∫ ξ, g (radialGap ξ) (retainCoords e ξ) ∂angularFrequencyMeasure d) ≤
      exp (radialLoss d k) * phaseDensity d / √π^k *
        ∫ u : ℝ × Ambient k, g u.1 u.2 * exp (-u.1 - ‖u.2‖^2) := by
  have hb (u : ℝ × Ambient k) : jointDensity d u.1 u.2 * g u.1 u.2 ≤
      exp (radialLoss d k) * (g u.1 u.2 * exp (-u.1 - ‖u.2‖^2)) :=
    (mul_le_mul_of_nonneg_right (jointDensity_bounds hk u.1 u.2).2 (hg _ _)).trans_eq (by ring)
  have hgi : Integrable (fun u : ℝ × Ambient k => jointDensity d u.1 u.2 * g u.1 u.2) := by
    refine (hi.const_mul (exp (radialLoss d k))).mono'
      ((measurable_jointDensity d k).mul hm).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (jointDensity_bounds hk u.1 u.2).1 (hg _ _))]
    exact hb _
  obtain ⟨h1,h2⟩ := angular_radialGap_eq hk e he g hm hg hgi
  have heq := integral_mono hgi (hi.const_mul (exp (radialLoss d k))) hb
  rw [integral_const_mul] at heq
  refine ⟨h1, h2.trans_le ?_⟩
  have hn : 0 ≤ phaseDensity d / √π^k := div_nonneg (phaseDensity_nonneg d) (by positivity)
  exact (mul_le_mul_of_nonneg_left heq hn).trans_eq (by ring)

end StrictPolya
end
end

/-! ## Joint density in an arbitrary unit direction -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}

private theorem radialGap_direction_integrable_le
    (hd : 100000000 ≤ d) (v : Ambient d) (hv : ‖v‖ = 1)
    (g : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry g)) (hg : ∀ s t, 0 ≤ g s t)
    (hi : Integrable (fun u : ℝ × ℝ => g u.1 u.2 * exp (-u.1 - u.2^2))) :
    Integrable (fun ξ => g (radialGap ξ) ⟪ξ,v⟫_ℝ) (angularFrequencyMeasure d) ∧
    (∫ ξ, g (radialGap ξ) ⟪ξ,v⟫_ℝ ∂angularFrequencyMeasure d) ≤
      exp (9/(2*(d:ℝ))) * phaseDensity d / √π *
        ∫ u : ℝ × ℝ, g u.1 u.2 * exp (-u.1 - u.2^2) := by
  let G (s : ℝ) (z : Ambient 1) := g s (lineCoordinate z)
  let F (u : ℝ × ℝ) := g u.1 u.2 * exp (-u.1 - u.2^2)
  have H := (MeasurePreserving.id (volume : Measure ℝ)).prod lineCoordinate.measurePreserving
  have he : (fun u : ℝ × Ambient 1 => G u.1 u.2 * exp (-u.1 - ‖u.2‖^2)) =
      F ∘ Prod.map id lineCoordinate := by
    funext u
    have h : ‖u.2‖^2 = (lineCoordinate u.2)^2 := by
      rw [← lineCoordinate.norm_map u.2, Real.norm_eq_abs, sq_abs]
    simp only [G,F,Function.comp_apply,Prod.map_fst,Prod.map_snd,id_eq,h]
  have h1 : Measurable (Function.uncurry G) :=
    hm.comp (measurable_id.prodMap lineCoordinate.continuous.measurable)
  have h2 : Integrable (fun u : ℝ × Ambient 1 => G u.1 u.2 * exp (-u.1 - ‖u.2‖^2)) := by
    rw [he]
    exact H.integrable_comp_of_integrable hi
  have h3 : (∫ u : ℝ × Ambient 1, G u.1 u.2 * exp (-u.1 - ‖u.2‖^2)) = ∫ u, F u := by
    rw [he, Function.comp_def]
    exact H.integral_comp (MeasurableEmbedding.id.prodMap
      lineCoordinate.toHomeomorph.measurableEmbedding) F
  let i : Fin d := ⟨0,by omega⟩
  let w := coordinate i
  have hw : ‖w‖ = 1 := by
    change ‖(PiLp.single 2 i (1:ℝ) : Ambient d)‖ = 1
    rw [PiLp.norm_single, norm_one]
  let R := (ℝ ∙ (v-w))ᗮ.reflection
  have hR : R v = w := Submodule.reflection_sub (hv.trans hw.symm)
  let e := fun _ : Fin 1 => i
  obtain ⟨hint,hb⟩ := angular_radialGap_le (by omega : 1 + 2 < d)
    e (fun _ _ _ => Subsingleton.elim _ _) G h1 (fun _ _ => hg _ _) h2
  let A (ξ : Ambient d) := G (radialGap ξ) (retainCoords e ξ)
  have eqA : (fun ξ => g (radialGap ξ) ⟪ξ,v⟫_ℝ) = A ∘ R := by
    funext ξ
    have hi' : ⟪R ξ,w⟫_ℝ = (R ξ) i := by
      simp [w,coordinate,EuclideanSpace.inner_single_right]
    rw [← hR, R.inner_map_map] at hi'
    change g ((d:ℝ)/2 - ‖ξ‖^2) ⟪ξ,v⟫_ℝ = g ((d:ℝ)/2 - ‖R ξ‖^2) ((R ξ) i)
    rw [R.norm_map, hi']
  rw [eqA]
  constructor
  · exact (R.measurePreserving.smul_measure _).integrable_comp_of_integrable hint
  · rw [Function.comp_def, angular_integral_comp_isometry R A]
    rw [h3, pow_one] at hb
    apply hb.trans
    have hf : 0 ≤ ∫ u, F u := integral_nonneg fun _ => mul_nonneg (hg _ _) (exp_pos _).le
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (radialLoss_one hd)) (phaseDensity_nonneg _))
        (sqrt_nonneg _)) hf

theorem radialGap_inner_integrable
    (hd : 100000000 ≤ d) (v : Ambient d) (hv : ‖v‖ = 1)
    (g : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry g)) (hg : ∀ s t, 0 ≤ g s t)
    (hi : Integrable (fun u : ℝ × ℝ => g u.1 u.2 * exp (-u.1 - u.2^2))) :
    Integrable (fun ξ => g (radialGap ξ) ⟪ξ,v⟫_ℝ) (angularFrequencyMeasure d) :=
  (radialGap_direction_integrable_le hd v hv g hm hg hi).1

theorem radialGap_inner_integral_le
    (hd : 100000000 ≤ d) (v : Ambient d) (hv : ‖v‖ = 1)
    (g : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry g)) (hg : ∀ s t, 0 ≤ g s t)
    (hi : Integrable (fun u : ℝ × ℝ => g u.1 u.2 * exp (-u.1 - u.2^2))) :
    (∫ ξ, g (radialGap ξ) ⟪ξ,v⟫_ℝ ∂angularFrequencyMeasure d) ≤
      1.000001 * phaseDensity d / √π *
        ∫ u : ℝ × ℝ, g u.1 u.2 * exp (-u.1 - u.2^2) := by
  apply (radialGap_direction_integrable_le hd v hv g hm hg hi).2.trans
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith only [hd']
  have h : 9 / (2*(d:ℝ)) ≤ 1/10000000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hd']
  have he : exp (9 / (2*(d:ℝ))) ≤ 1.000001 :=
    (exp_le_exp.mpr h).trans
      ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (phaseDensity_nonneg _))
      (sqrt_nonneg _)) (integral_nonneg fun _ => mul_nonneg (hg _ _) (exp_pos _).le)

end StrictPolya
end
end

/-! ## Integration over a retained coordinate block -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped ENNReal
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {k d : ℕ}

/-- Fubini's theorem for a product in orthonormal coordinates. -/
theorem ambient_integral_prod (f : Fin k → ℝ → ℝ) :
    (∫ z : Ambient k, ∏ i, f i (z i)) = ∏ i, ∫ x, f i x := by
  rw [← (PiLp.volume_preserving_toLp (Fin k)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  exact integral_fintype_prod_volume_eq_prod f

theorem ambient_integrable_prod {f : Fin k → ℝ → ℝ} (hi : ∀ i, Integrable (f i)) :
    Integrable (fun z : Ambient k => ∏ i, f i (z i)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin k)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  exact Integrable.fintype_prod (μ := fun _ => volume) hi

theorem gaussDensity_prod (z : Ambient k) :
    (∏ i, gaussDensity (z i)) = exp (-‖z‖^2) / √π^k := by
  simp only [gaussDensity, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib, EuclideanSpace.real_norm_sq_eq]

theorem angular_add_right (a : Ambient d) :
    MeasurePreserving (fun ξ => ξ + a) (angularFrequencyMeasure d) (angularFrequencyMeasure d) :=
  (measurePreserving_add_right volume a).smul_measure _

/-- A nonnegative iterated integral with an integrable bound on its sections. -/
theorem integrable_prod_of_integral_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] (g : X → Y → ℝ)
    (gm : Measurable (Function.uncurry g)) (gp : ∀ x y, 0 ≤ g x y)
    (gi : ∀ y, Integrable (fun x => g x y) μ)
    {h : Y → ℝ} (hi : Integrable h ν) (hle : ∀ y, (∫ x, g x y ∂μ) ≤ h y) :
    Integrable (Function.uncurry g) (μ.prod ν) ∧
      (∫ u, Function.uncurry g u ∂μ.prod ν) ≤ ∫ y, h y ∂ν := by
  have hg : Integrable (fun y => ∫ x, g x y ∂μ) ν := by
    apply hi.mono' (gm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (integral_nonneg fun x => gp x y)]
    exact hle y
  have h : Integrable (Function.uncurry g) (μ.prod ν) := by
    refine (integrable_prod_iff' gm.aestronglyMeasurable).mpr ⟨ae_of_all ν gi, ?_⟩
    simpa only [Function.uncurry_apply_pair, Real.norm_of_nonneg (gp _ _)] using hg
  exact ⟨h, (integral_prod_symm _ h).trans_le (integral_mono hg hi hle)⟩

/-- Radial integration followed by the Gaussian product estimate. The
majorant may depend on all retained coordinates jointly. -/
theorem angular_cartesian_bound (hk : k + 2 < d)
    (e : Fin k → Fin d) (he : Function.Injective e)
    (g : ℝ → Ambient k → ℝ) (gm : Measurable (Function.uncurry g)) (gp : ∀ s z, 0 ≤ g s z)
    (gi : ∀ z, Integrable (fun s => exp (-s) * g s z))
    {h : Ambient k → ℝ} (hi : Integrable h)
    (hle : ∀ z, (∫ s, exp (-s) * g s z) * (∏ i, gaussDensity (z i)) ≤ h z) :
    Integrable (fun ξ => g (radialGap ξ) (retainCoords e ξ)) (angularFrequencyMeasure d) ∧
    (∫ ξ, g (radialGap ξ) (retainCoords e ξ) ∂angularFrequencyMeasure d) ≤
      exp (radialLoss d k) * phaseDensity d * ∫ z, h z := by
  let F (s : ℝ) (z : Ambient k) := g s z * exp (-s - ‖z‖^2)
  have fm : Measurable (Function.uncurry F) :=
    gm.mul (show Measurable (fun u : ℝ × Ambient k => exp (-u.1 - ‖u.2‖^2)) by fun_prop)
  have fp (s z) : 0 ≤ F s z := mul_nonneg (gp _ _) (exp_pos _).le
  have fe (s z) : F s z = exp (-s) * g s z * exp (-‖z‖^2) := by
    unfold F
    rw [sub_eq_add_neg, exp_add]
    ring
  have fi (z) : Integrable (fun s => F s z) := by
    simp_rw [fe]
    exact (gi z).mul_const _
  have hp : 0 < √π^k := by positivity
  obtain ⟨hfi,hfl⟩ := integrable_prod_of_integral_le F fm fp fi (hi.mul_const (√π^k))
    (fun z => by
      simp_rw [fe, integral_mul_const]
      rw [← div_le_iff₀ hp, mul_div_assoc, ← gaussDensity_prod]
      exact hle z)
  obtain ⟨hgi,hgl⟩ := angular_radialGap_le hk e he g gm gp hfi
  refine ⟨hgi,hgl.trans ?_⟩
  have hvol := phaseDensity_nonneg d
  apply le_trans (mul_le_mul_of_nonneg_left hfl (by positivity :
    0 ≤ exp (radialLoss d k) * phaseDensity d / √π^k))
  rw [integral_mul_const]
  field_simp
  exact le_rfl


/-- The same estimate for any integrand bounded by a translated profile. -/
theorem angular_cartesian_translate (hk : k + 2 < d)
    (e : Fin k → Fin d) (he : Function.Injective e) (a : Ambient d)
    (g : ℝ → Ambient k → ℝ) (gm : Measurable (Function.uncurry g)) (gp : ∀ s z, 0 ≤ g s z)
    (gi : ∀ z, Integrable (fun s => exp (-s) * g s z))
    {h : Ambient k → ℝ} (hi : Integrable h)
    (hle : ∀ z, (∫ s, exp (-s) * g s z) * (∏ i, gaussDensity (z i)) ≤ h z)
    {f : Ambient d → ℝ} (fm : Measurable f)
    (fle : ∀ ξ, |f ξ| ≤ g (radialGap (ξ+a)) (retainCoords e (ξ+a))) :
    Integrable f (angularFrequencyMeasure d) ∧
    (∫ ξ, f ξ ∂angularFrequencyMeasure d) ≤
      exp (radialLoss d k) * phaseDensity d * ∫ z, h z := by
  obtain ⟨hgi,hgl⟩ := angular_cartesian_bound hk e he g gm gp gi hi hle
  let G (ξ : Ambient d) := g (radialGap ξ) (retainCoords e ξ)
  have h' := (angular_add_right a).integrable_comp_of_integrable hgi
  have fi : Integrable f (angularFrequencyMeasure d) :=
    h'.mono' fm.aestronglyMeasurable (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact fle ξ)
  refine ⟨fi, (integral_mono fi h' (fun ξ => (le_abs_self _).trans (fle ξ))).trans ?_⟩
  exact ((angular_add_right a).integral_comp (MeasurableEquiv.addRight a).measurableEmbedding
    G).trans_le hgl


end StrictPolya
end
end

/-! ## Retaining one additional orthogonal direction -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
open scoped InnerProductSpace
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {k d : ℕ}

/-- Splitting off the first orthonormal coordinate sends Lebesgue measure
to the product of one-dimensional and complementary Lebesgue measures. -/
theorem coordinate_split (k : ℕ) :
    MeasurePreserving (fun z : Ambient (k+1) => (z 0,retainCoords Fin.succ z))
      volume (volume.prod volume) :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin k))).comp
    ((measurePreserving_piFinSuccAbove (α := fun _ : Fin (k+1) => ℝ)
      (fun _ => volume) 0).comp (PiLp.volume_preserving_ofLp _))

theorem coordinate_split_embedding (k : ℕ) :
    MeasurableEmbedding (fun z : Ambient (k+1) => (z 0,retainCoords Fin.succ z)) :=
  (MeasurableEmbedding.id.prodMap
    (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding).comp
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding)

theorem extra_coordinate_gaussian {h : Ambient k → ℝ} (hi : Integrable h) :
    Integrable (fun z : Ambient (k+1) => gaussDensity (z 0) * h (retainCoords Fin.succ z)) ∧
      (∫ z : Ambient (k+1), gaussDensity (z 0) * h (retainCoords Fin.succ z)) = ∫ z, h z := by
  refine ⟨(coordinate_split k).integrable_comp_of_integrable
    (gaussDensity_integrable.mul_prod hi), ?_⟩
  refine ((coordinate_split k).integral_comp (coordinate_split_embedding k)
    (fun p => gaussDensity p.1 * h p.2)).trans ?_
  rw [integral_prod_mul, gaussDensity_integral, one_mul]

theorem inner_coordinate_real (x : Ambient d) (i : Fin d) : ⟪x,coordinate i⟫_ℝ = x i := by
  simp [coordinate, EuclideanSpace.inner_single_right]

/-- Orthogonal projection onto a specified coordinate subspace. -/
def keptPart (e : Fin k → Fin d) (v : Ambient d) : Ambient d :=
  ∑ i, EuclideanSpace.single (e i) (v (e i))

theorem keptPart_inner (e : Fin k → Fin d) (x v : Ambient d) :
    ⟪x,keptPart e v⟫_ℝ = ⟪retainCoords e x,retainCoords e v⟫_ℝ := by
  simp [keptPart, inner_sum,PiLp.inner_apply,
    RCLike.inner_apply]

theorem keptPart_apply {e : Fin k → Fin d} (he : Function.Injective e)
    (v : Ambient d) (i : Fin k) : keptPart e v (e i) = v (e i) := by
  rw [← inner_coordinate_real,real_inner_comm,keptPart_inner]
  simp [PiLp.inner_apply, RCLike.inner_apply, coordinate, EuclideanSpace.single,PiLp.single_apply,
    he.eq_iff]

theorem outside_coordinate (hk : k < d) (e : Fin k → Fin d) :
    ∃ j : Fin d, j ∉ Set.range e := by
  by_contra! h
  have hu : Function.Surjective e := h
  have hc := Fintype.card_le_of_surjective e hu
  simp only [Fintype.card_fin] at hc
  exact hk.not_ge hc

/-- One reflection preserves every retained coordinate and aligns the
remaining displacement with a single additional coordinate. No condition
is imposed on the length of that remaining displacement. -/
theorem retainCoords_reflection {e : Fin k → Fin d} (he : Function.Injective e)
    {j : Fin d} (hj : j ∉ Set.range e) (v : Ambient d) :
    ∃ R : Ambient d ≃ₗᵢ[ℝ] Ambient d, ∀ x : Ambient d,
      retainCoords e (R x) = retainCoords e x ∧
      ⟪x,v⟫_ℝ = ⟪retainCoords e (R x),retainCoords e v⟫_ℝ + ‖v-keptPart e v‖ * (R x) j := by
  let u := v - keptPart e v
  let w : Ambient d := EuclideanSpace.single j ‖u‖
  let R := (ℝ ∙ (u-w))ᗮ.reflection
  have huw : ‖u‖ = ‖w‖ := by
    change _ = ‖(PiLp.single 2 j ‖u‖ : Ambient d)‖
    rw [PiLp.norm_single,Real.norm_of_nonneg (norm_nonneg _)]
  have hR : R u = w := Submodule.reflection_sub huw
  have hfix (i : Fin k) : R (coordinate (e i)) = coordinate (e i) := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_coordinate_real]
    have hne : e i ≠ j := fun hi => hj ⟨i,hi⟩
    simp [u,w,keptPart_apply he,EuclideanSpace.single,hne]
  refine ⟨R,fun x => ?_⟩
  have hx : retainCoords e (R x) = retainCoords e x := by
    ext i
    rw [retainCoords_apply,retainCoords_apply,← inner_coordinate_real,← inner_coordinate_real,
      ← hfix i,R.inner_map_map,hfix i]
  refine ⟨hx,?_⟩
  have hw := R.inner_map_map x u
  rw [hR, show w = EuclideanSpace.single j ‖u‖ by rfl, EuclideanSpace.inner_single_right] at hw
  simp only [starRingEnd_apply,star_trivial] at hw
  rw [hx,← keptPart_inner,show ‖v - keptPart e v‖ * (R x) j = ⟪x,u⟫_ℝ from hw]
  unfold u
  rw [inner_sub_right]
  ring

end StrictPolya
end
end

/-! ## Radial estimates with a retained linear functional -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
open scoped InnerProductSpace
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {d k : ℕ}

/-- After retaining a coordinate block, one may retain one additional linear
functional without paying any extra factor beyond the radial dimensional loss. -/
theorem angular_linear_bound (hk : k+3 < d)
    (e : Fin k → Fin d) (he : Function.Injective e) (v : Ambient d)
    (g : ℝ → Ambient k → ℝ → ℝ)
    (gm : Measurable (fun u : ℝ × Ambient k × ℝ => g u.1 u.2.1 u.2.2))
    (gp : ∀ s z r, 0 ≤ g s z r)
    (gi : ∀ z r, Integrable (fun s => exp (-s) * g s z r))
    {h : Ambient k → ℝ} (hi : Integrable h)
    (hle : ∀ z r, (∫ s, exp (-s) * g s z r) * (∏ i, gaussDensity (z i)) ≤ h z) :
    Integrable (fun ξ => g (radialGap ξ) (retainCoords e ξ) ⟪ξ,v⟫_ℝ) (angularFrequencyMeasure d) ∧
    (∫ ξ, g (radialGap ξ) (retainCoords e ξ) ⟪ξ,v⟫_ℝ ∂angularFrequencyMeasure d) ≤
      exp (radialLoss d (k+1)) * phaseDensity d * ∫ z, h z := by
  obtain ⟨j,hj⟩ := outside_coordinate (by omega : k < d) e
  obtain ⟨R,hR⟩ := retainCoords_reflection he hj v
  let E : Fin (k+1) → Fin d := Fin.cons j e
  have hE : Function.Injective E := Fin.cons_injective_iff.mpr ⟨hj,he⟩
  let tail := retainCoords (Fin.succ : Fin k → Fin (k+1))
  let L (z : Ambient (k+1)) := ⟪tail z,retainCoords e v⟫_ℝ + ‖v-keptPart e v‖ * z 0
  let G (s : ℝ) (z : Ambient (k+1)) := g s (tail z) (L z)
  have hm : Continuous tail := retainCoords_continuous _
  have hc : Continuous L := by
    unfold L
    exact (hm.inner continuous_const).add (continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin (k+1) => ℝ) 0))
  have hgm : Measurable (Function.uncurry G) :=
    gm.comp (measurable_fst.prodMk ((hm.measurable.comp measurable_snd).prodMk
      (hc.measurable.comp measurable_snd)))
  have hle' (z) : (∫ s, exp (-s) * G s z) * (∏ i, gaussDensity (z i)) ≤
      gaussDensity (z 0) * h (tail z) := by
    rw [Fin.prod_univ_succ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hle (tail z) (L z)) (gaussDensity_pos _).le
  obtain ⟨hhi,hhe⟩ := extra_coordinate_gaussian hi
  obtain ⟨hgi,hgl⟩ := angular_cartesian_bound hk E hE G hgm (fun _ _ => gp _ _ _)
    (fun _ => gi _ _) hhi hle'
  let Φ (ξ : Ambient d) := G (radialGap ξ) (retainCoords E ξ)
  have hf : (fun ξ => g (radialGap ξ) (retainCoords e ξ) ⟪ξ,v⟫_ℝ) = Φ ∘ R := by
    funext ξ
    have ht : tail (retainCoords E (R ξ)) = retainCoords e (R ξ) := by
      ext i
      simp [tail,E]
    have h₀ : retainCoords E (R ξ) 0 = R ξ j := by simp [E]
    simp only [Φ, G, L, Function.comp_apply, ht, h₀, radialGap, R.norm_map,
      (hR ξ).2, (hR ξ).1]
  rw [hf]
  refine ⟨(R.measurePreserving.smul_measure _).integrable_comp_of_integrable hgi, ?_⟩
  rw [Function.comp_def,angular_integral_comp_isometry R Φ]
  exact hgl.trans_eq (by rw [hhe])

/-- Apply the retained linear functional estimate at a translated center. -/
theorem angular_linear_translate (hk : k+3 < d)
    (e : Fin k → Fin d) (he : Function.Injective e) (a v : Ambient d)
    (g : ℝ → Ambient k → ℝ → ℝ)
    (gm : Measurable (fun u : ℝ × Ambient k × ℝ => g u.1 u.2.1 u.2.2))
    (gp : ∀ s z r, 0 ≤ g s z r)
    (gi : ∀ z r, Integrable (fun s => exp (-s) * g s z r))
    {h : Ambient k → ℝ} (hi : Integrable h)
    (hle : ∀ z r, (∫ s, exp (-s) * g s z r) * (∏ i, gaussDensity (z i)) ≤ h z)
    {f : Ambient d → ℝ} (fm : Measurable f)
    (fle : ∀ ξ, |f ξ| ≤ g (radialGap (ξ+a)) (retainCoords e (ξ+a)) ⟪ξ+a,v⟫_ℝ) :
    Integrable f (angularFrequencyMeasure d) ∧
    (∫ ξ, f ξ ∂angularFrequencyMeasure d) ≤
      exp (radialLoss d (k+1)) * phaseDensity d * ∫ z, h z := by
  obtain ⟨hgi,hgl⟩ := angular_linear_bound hk e he v g gm gp gi hi hle
  let G (ξ : Ambient d) := g (radialGap ξ) (retainCoords e ξ) ⟪ξ,v⟫_ℝ
  have h' := (angular_add_right a).integrable_comp_of_integrable hgi
  have fi : Integrable f (angularFrequencyMeasure d) :=
    h'.mono' fm.aestronglyMeasurable (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact fle ξ)
  refine ⟨fi, (integral_mono fi h' (fun ξ => (le_abs_self _).trans (fle ξ))).trans ?_⟩
  exact ((angular_add_right a).integral_comp (MeasurableEquiv.addRight a).measurableEmbedding
    G).trans_le hgl

end StrictPolya
end
end

/-! ## Exponential tilting and central mass of the Gaussian -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
set_option maxHeartbeats 600000


/-- Unnormalized folded tilt in the Cartesian density estimate. -/
def tiltedGaussian (q x : ℝ) := exp (2*q*|x|) * gaussDensity x

def tiltNormalizer (q : ℝ) := exp (q^2) * (1+gaussErf q)

variable {q L U : ℝ}

@[simp] theorem tiltedGaussian_neg (q x : ℝ) :
    tiltedGaussian q (-x) = tiltedGaussian q x := by
  simp [tiltedGaussian]

theorem tiltedGaussian_pos (q x : ℝ) : 0 < tiltedGaussian q x :=
  mul_pos (exp_pos _) (gaussDensity_pos _)

theorem tiltedGaussian_continuous (q : ℝ) : Continuous (tiltedGaussian q) := by
  have := gaussDensity_continuous
  unfold tiltedGaussian
  fun_prop

theorem tiltedGaussian_shift (q x : ℝ) :
    tiltedGaussian q x = exp (q^2) * gaussDensity (|x| + -q) := by
  unfold tiltedGaussian gaussDensity
  rw [← mul_div_assoc,← mul_div_assoc,← exp_add,← exp_add,
    show 2*q*|x| + -x^2 = q^2 + -(|x| + -q)^2 by
      rw [add_sq,sq_abs];ring]

theorem tiltedGaussian_integrable (q : ℝ) : Integrable (tiltedGaussian q) := by
  have hi := ((gaussDensity_integrable.comp_add_right (-q)).add
    (gaussDensity_integrable.comp_add_right q)).const_mul (exp (q^2))
  apply hi.mono' (tiltedGaussian_continuous q).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (tiltedGaussian_pos _ _),tiltedGaussian_shift]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (gaussDensity_pos _).le
  · rw [abs_of_nonpos hx,← neg_add,gaussDensity_neg]
    exact le_add_of_nonneg_left (gaussDensity_pos _).le

theorem tiltedGaussian_integral (q : ℝ) : (∫ x, tiltedGaussian q x) = tiltNormalizer q := by
  have he : tiltedGaussian q = fun x => exp (q^2) * gaussDensity (|x| + -q) :=
    funext (tiltedGaussian_shift q)
  rw [he,integral_const_mul,integral_comp_abs (f:=fun x => gaussDensity (x + -q)),
    gaussDensity_add_right,zero_add,gaussErf_neg,tiltNormalizer]
  ring

theorem gaussErf_nonneg (hq : 0 ≤ q) : 0 ≤ gaussErf q := by
  simpa only [gaussErf_zero] using gaussErf_strictMono.monotone hq

theorem gaussErf_le_linear (hq : 0 ≤ q) : gaussErf q ≤ 1.13*q := by
  have he : (∫ t in (0:ℝ)..q, gaussDensity t) ≤ ∫ _ in (0:ℝ)..q, 1/√π := by
    apply intervalIntegral.integral_mono_on hq (gaussDensity_continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    exact fun x _ => div_le_div_of_nonneg_right
      (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))) (by positivity)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at he
  have h1 : 1/√π ≤ 0.565 := (div_le_iff₀ (by positivity)).mpr (by linarith [sqrt_pi_bounds.1])
  rw [gaussErf]
  linarith only [he,mul_le_mul_of_nonneg_left h1 hq]

theorem tiltNormalizer_bounds (hq : 0 ≤ q) :
    exp (q^2) ≤ tiltNormalizer q ∧ tiltNormalizer q ≤ exp (q^2+1.13*q) := by
  rw [tiltNormalizer,exp_add]
  exact ⟨le_mul_of_one_le_right (exp_pos _).le (le_add_of_nonneg_right (gaussErf_nonneg hq)),
    mul_le_mul_of_nonneg_left
      (by linarith [gaussErf_le_linear hq,add_one_le_exp (1.13*q)]) (exp_pos _).le⟩

theorem tiltNormalizer_pos (hq : 0 ≤ q) : 0 < tiltNormalizer q :=
  (exp_pos _).trans_le (tiltNormalizer_bounds hq).1

theorem tiltedGaussian_centered (hq : 0 ≤ q) (hl : 0 ≤ L) :
    (∫ x in Icc (-L) L, tiltedGaussian q x) ≤ tiltNormalizer q * gaussErf L := by
  let s := Icc (-L) L
  let C := exp (2*q*L)
  let H := ∫ x in s, tiltedGaussian q x
  have h1 : H ≤ C * gaussErf L := by
    rw [← gaussDensity_interval hl,← integral_const_mul]
    apply setIntegral_mono_on (tiltedGaussian_integrable q).integrableOn
      (gaussDensity_integrable.integrableOn.const_mul _) measurableSet_Icc
    intro x hx
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by positivity)))
        (gaussDensity_pos x).le
  have h2 : C * (1-gaussErf L) ≤ tiltNormalizer q - H := by
    have hg := integral_add_compl (s:=s) measurableSet_Icc gaussDensity_integrable
    have ht := integral_add_compl (s:=s) measurableSet_Icc (tiltedGaussian_integrable q)
    rw [gaussDensity_integral,gaussDensity_interval hl] at hg
    rw [tiltedGaussian_integral] at ht
    rw [← eq_sub_of_add_eq' hg,← eq_sub_of_add_eq' ht,← integral_const_mul]
    apply setIntegral_mono_on (gaussDensity_integrable.integrableOn.const_mul _)
      (tiltedGaussian_integrable q).integrableOn measurableSet_Icc.compl
    intro x hx
    have h : L ≤ |x| := le_of_not_gt (fun h => hx (abs_le.mp h.le))
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))) (gaussDensity_pos x).le
  change H ≤ _
  linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (gaussErf_range L).2),
    mul_le_mul_of_nonneg_right h2 (gaussErf_nonneg hl)]


theorem tiltedGaussian_right (q : ℝ) (hu : 0 ≤ U) :
    (∫ x in Ioi U, tiltedGaussian q x) = exp (q^2) * ((1-gaussErf (U-q))/2) := by
  rw [sub_eq_add_neg U q,← gaussDensity_add_right,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  rw [tiltedGaussian_shift,abs_of_nonneg (hu.trans (le_of_lt hx))]

theorem tiltedGaussian_left (q : ℝ) (hu : 0 ≤ U) :
    (∫ x in Iic (-U), tiltedGaussian q x) = exp (q^2) * ((1-gaussErf (U-q))/2) := by
  have h := integral_comp_neg_Iic (-U) (tiltedGaussian q)
  simp only [tiltedGaussian_neg,neg_neg,tiltedGaussian_right q hu] at h
  exact h

theorem tilted_miss_le (hq : 0 ≤ q) (hl : 0 ≤ L) (hu : 0 ≤ U) :
    (∫ x in missRegion L U, tiltedGaussian q x) ≤
      tiltNormalizer q * (gaussErf L+1-gaussErf (U-q)) := by
  have h := integral_missRegion_le (tiltedGaussian_integrable q)
    (fun _ => (tiltedGaussian_pos _ _).le) L U
  rw [tiltedGaussian_left q hu,tiltedGaussian_right q hu] at h
  linarith only [h,tiltedGaussian_centered hq hl,
    mul_le_mul_of_nonneg_right (tiltNormalizer_bounds hq).1 (sub_nonneg.mpr (gaussErf_range (U-q)).2)]

theorem tilted_miss_second {j : ℕ} (hj : 50 ≤ j) (hq : q ∈ Icc (0:ℝ) 0.4504) :
    (∫ x in enlargedMiss j 0, tiltedGaussian q x) ≤ tiltNormalizer q * 0.70 := by
  have hl : missEdge j = 0.670002 := by norm_num [missEdge,lowerEdge,not_lt.mpr hj]
  rw [enlargedMiss,hl,add_zero,sub_zero]
  refine (tilted_miss_le hq.1 (by norm_num) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left ?_ (tiltNormalizer_pos hq.1).le)
  have h1 := gaussErf_strictMono.monotone (show (0.670002:ℝ) ≤ 0.671 by norm_num)
  have h2 := gaussErf_strictMono.monotone (show 1.85 ≤ 2.309998-q by linarith [hq.2])
  linarith only [h1,h2,gaussErf_0_671.2,gaussErf_1_85.1]

theorem tilted_miss_cap {d j : ℕ} (hd : 100000000 ≤ d) (hj : 50 ≤ j) :
    (∫ x in {x : ℝ | axisMiss j x}, tiltedGaussian (shiftCap d j) x) ≤
      tiltNormalizer (shiftCap d j) * 0.70 := by
  rw [← enlargedMiss_zero]
  exact tilted_miss_second hj ⟨(shiftCap_pos _ _).le,shiftCap_later hd hj⟩


end StrictPolya
end
end

/-! ## A uniform product envelope for the large multiplier -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {d k m : ℕ}

/-- There is room for the first block and an extra coordinate even after
reserving three coordinates for the radial reduction. -/
theorem earlyLength_spare (hd : 100000000 ≤ d) : earlyLength d + 3 < d := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have h : (earlyLength d : ℝ) + 3 < d := by
    linarith only [earlyLength_upper hd, log_linear_bound hd', hd']
  exact_mod_cast h

/-- An injective coordinate list containing the first block, possibly
enlarged by one extra coordinate. All indices start at zero. -/
structure EarlyBlock (e : Fin k → Fin d) : Prop where
  inj : Function.Injective e
  small : k ≤ earlyLength d + 1
  contains : ∀ i : Fin d, i.val < earlyLength d → i ∈ Set.range e

/-- Upper bound on the change of the radial gap using only retained coordinates. -/
def retainedEnvelope (e : Fin k → Fin d) (z : Ambient k) :=
  2 * (∑ i, shiftCap d (e i) * |z i|) + 0.0001

variable {e : Fin k → Fin d}

theorem retainedEnvelope_continuous (e : Fin k → Fin d) : Continuous (retainedEnvelope e) := by
  unfold retainedEnvelope
  exact (continuous_const.mul (continuous_finsetSum (f := fun i : Fin k => fun z : Ambient k =>
    shiftCap d (e i) * |z i|) Finset.univ fun i _ => continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i).abs)).add continuous_const

theorem EarlyBlock.shiftEnvelope_le (he : EarlyBlock e) (hd : 100000000 ≤ d) (ξ : Ambient d)
    (hs : -9.69 ≤ radialGap ξ + shiftEnvelope ξ) :
    shiftEnvelope ξ ≤ retainedEnvelope e (retainCoords e ξ) := by
  let F (i : Fin d) := shiftCap d i * |ξ i|
  have hp (i) : 0 ≤ F i := mul_nonneg (shiftCap_pos _ _).le (abs_nonneg _)
  let s := Finset.univ.filter (fun i : Fin d => i.val < earlyLength d)
  have hsub : s ⊆ Finset.univ.image e := by
    intro i hi
    obtain ⟨j,hj⟩ := he.contains i (Finset.mem_filter.mp hi).2
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg (f := F) hsub (fun i _ _ => hp i)
  rw [Finset.sum_image he.inj.injOn] at h₁
  have h₂ := shiftEnvelope_tail hd ξ (support_radius hd ξ hs)
  have h₃ := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin d => i.val < earlyLength d) F
  simp only [not_lt] at h₃
  change 2 * (∑ i, F i) ≤ 2 * (∑ i, F (e i)) + 0.0001
  change 2 * (∑ i : Fin d with earlyLength d ≤ i.val, F i) < 0.0001 at h₂
  unfold s at h₁
  linarith only [h₁,h₂,h₃]

theorem EarlyBlock.rowMajorant_le (he : EarlyBlock e) (hd : 100000000 ≤ d) (ξ : Ambient d) :
    rowMajorant ξ ≤ 3 * levelProfile (radialGap ξ + retainedEnvelope e (retainCoords e ξ)) := by
  unfold rowMajorant
  split
  next hs =>
    exact mul_le_mul_of_nonneg_left
      (strictMono_levelProfile.monotone (add_le_add_right (he.shiftEnvelope_le hd ξ hs) _))
      (by norm_num)
  next =>
    exact mul_nonneg (by norm_num) (levelProfile_pos _).le

theorem standard_profileIntegral (hm : m = 1 ∨ m = 2) :
    0 < profileIntegral m 0.938 0.062 ∧ profileIntegral m 0.938 0.062 < 6.27 := by
  rcases hm with rfl | rfl
  · exact ⟨lt_trans (by norm_num) profileIntegral_standard_one.1, profileIntegral_standard_one.2⟩
  · exact ⟨lt_trans (by norm_num) profileIntegral_standard_two.1,
      profileIntegral_standard_two.2.trans (by norm_num)⟩

/-- Product of unnormalized tilted Gaussian densities. -/
def tiltedProduct (e : Fin k → Fin d) (z : Ambient k) :=
  ∏ i, tiltedGaussian (shiftCap d (e i)) (z i)

/-- Product of their one-dimensional masses. -/
def tiltedMass (e : Fin k → Fin d) := ∏ i, tiltNormalizer (shiftCap d (e i))

theorem tiltedProduct_pos (e : Fin k → Fin d) (z : Ambient k) : 0 < tiltedProduct e z :=
  Finset.prod_pos fun _ _ => tiltedGaussian_pos _ _

theorem tiltedProduct_integrable (e : Fin k → Fin d) : Integrable (tiltedProduct e) :=
  ambient_integrable_prod (f := fun i => tiltedGaussian (shiftCap d (e i)))
    (fun _ => tiltedGaussian_integrable _)

theorem tiltedProduct_integral (e : Fin k → Fin d) :
    (∫ z, tiltedProduct e z) = tiltedMass e := by
  unfold tiltedProduct tiltedMass
  rw [ambient_integral_prod (fun i => tiltedGaussian (shiftCap d (e i)))]
  simp_rw [tiltedGaussian_integral]

theorem tiltedMass_pos (e : Fin k → Fin d) : 0 < tiltedMass e :=
  Finset.prod_pos fun _ _ => tiltNormalizer_pos (shiftCap_pos _ _).le

theorem tiltedMass_le (he : Function.Injective e) :
    tiltedMass e ≤ exp ((∑ j : Fin d, shiftCap d j ^ 2) + 1.13 * ∑ j : Fin d, shiftCap d j) := by
  let f (j : Fin d) := shiftCap d j ^ 2 + 1.13 * shiftCap d j
  have hp (j) : 0 ≤ f j :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (shiftCap_pos d j).le)
  have h := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image e) hp
  rw [Finset.sum_image he.injOn] at h
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply le_trans _ (exp_le_exp.mpr h)
  rw [exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => (tiltNormalizer_pos (shiftCap_pos _ _).le).le)
    fun i _ => (tiltNormalizer_bounds (shiftCap_pos d (e i)).le).2

theorem retainedEnvelope_density (e : Fin k → Fin d) (z : Ambient k) :
    exp (retainedEnvelope e z) * (∏ i, gaussDensity (z i)) = exp 0.0001 * tiltedProduct e z := by
  unfold tiltedProduct retainedEnvelope tiltedGaussian
  simp only [add_comm _ (0.0001:ℝ), exp_add, Finset.mul_sum, exp_sum, Finset.prod_mul_distrib,
    mul_assoc]

end StrictPolya
end
end

/-! ## The tilted product law for retained coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {d k m : ℕ} {e : Fin k → Fin d}

private theorem retained_profile_integral (hm : m = 1 ∨ m = 2)
    (e : Fin k → Fin d) (w : Ambient k → ℝ) (z : Ambient k) :
    let G (s : ℝ) := (3 * levelProfile (s + retainedEnvelope e z))^m * w z
    Integrable (fun s => exp (-s) * G s) ∧
    (∫ s, exp (-s) * G s) * (∏ i, gaussDensity (z i)) =
      3^m * exp 0.0001 * profileIntegral m 0.938 0.062 * (tiltedProduct e z * w z) := by
  have heq (s : ℝ) : exp (-s) * ((3 * levelProfile (s + retainedEnvelope e z))^m * w z) =
      exp (-s) * mixedProfile 0.938 0.062 (s + retainedEnvelope e z)^m * (3^m * w z) := by
    change exp (-s) * ((3 * levelProfile _)^m * w z) =
      exp (-s) * levelProfile (s + retainedEnvelope e z)^m * (3^m * w z)
    rw [mul_pow]
    ring
  dsimp only
  simp_rw [heq]
  refine ⟨(mixedProfile_integrable_translate hm (by norm_num) (by norm_num) _).mul_const _, ?_⟩
  rw [integral_mul_const, profileIntegral_translate]
  calc
    _ = (exp (retainedEnvelope e z) * ∏ i, gaussDensity (z i)) *
        (3^m * profileIntegral m 0.938 0.062 * w z) := by ring
    _ = _ := by rw [retainedEnvelope_density]; ring

/-- Weighted coordinate estimate before normalizing the tilted density.
The test function may depend jointly on all retained coordinates. -/
theorem EarlyBlock.weighted_bound (he : EarlyBlock e) (hd : 100000000 ≤ d)
    (hm : m = 1 ∨ m = 2) {w : Ambient k → ℝ} (wm : Measurable w) (wp : ∀ z, 0 ≤ w z)
    (wi : Integrable (fun z => tiltedProduct e z * w z)) :
    Integrable (fun ξ => rowMajorant ξ^m * w (retainCoords e ξ)) (angularFrequencyMeasure d) ∧
    (∫ ξ, rowMajorant ξ^m * w (retainCoords e ξ) ∂angularFrequencyMeasure d) ≤
      phaseDensity d * (1.09 * 3^m * exp 0.0001 * profileIntegral m 0.938 0.062) *
        ∫ z, tiltedProduct e z * w z := by
  let g (s : ℝ) (z : Ambient k) := (3 * levelProfile (s + retainedEnvelope e z))^m * w z
  have gm : Measurable (Function.uncurry g) := by
    have mc := continuous_levelProfile.comp
      (continuous_fst.add ((retainedEnvelope_continuous e).comp continuous_snd) :
        Continuous (fun u : ℝ × Ambient k => u.1 + retainedEnvelope e u.2))
    exact (measurable_const.mul mc.measurable |>.pow_const m).mul (wm.comp measurable_snd)
  have gp (s z) : 0 ≤ g s z := mul_nonneg
    (pow_nonneg (mul_nonneg (by norm_num) (levelProfile_pos _).le) _) (wp _)
  have hdim : k + 2 < d := by
    have := he.small
    have := earlyLength_spare hd
    omega
  have zi := retained_profile_integral hm e w
  have h := angular_cartesian_translate hdim e he.inj 0 g gm gp (fun z => (zi z).1)
    (wi.const_mul (3^m * exp 0.0001 * profileIntegral m 0.938 0.062)) (fun z => (zi z).2.le)
    (((rowMajorant_measurable d).pow_const m).mul
      (wm.comp (retainCoords_continuous e).measurable)) (fun ξ => by
        simp only [Pi.mul_apply, Function.comp_apply]
        rw [add_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (rowMajorant_nonneg _) _) (wp _))]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (rowMajorant_nonneg _) (he.rowMajorant_le hd ξ) m) (wp _))
  refine ⟨h.1,h.2.trans ?_⟩
  have hp := (standard_profileIntegral hm).1
  have hv := phaseDensity_nonneg d
  have hw : 0 ≤ ∫ z, tiltedProduct e z * w z :=
    integral_nonneg fun z => mul_nonneg (tiltedProduct_pos _ _).le (wp z)
  rw [integral_const_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_radialLoss_early hd he.small).le hv) (by positivity))
  exact le_of_eq (by ring)

/-- Probability of a measurable event under the product of the tilted laws. -/
def tiltedProbability (e : Fin k → Fin d) (s : Set (Ambient k)) :=
  (∫ z in s, tiltedProduct e z) / tiltedMass e

theorem tiltedProbability_nonneg (e : Fin k → Fin d) (s : Set (Ambient k)) :
    0 ≤ tiltedProbability e s :=
  div_nonneg (integral_nonneg fun z => (tiltedProduct_pos _ z).le) (tiltedMass_pos e).le

theorem tiltedProbability_univ (e : Fin k → Fin d) : tiltedProbability e Set.univ = 1 := by
  rw [tiltedProbability, setIntegral_univ, tiltedProduct_integral, div_self (tiltedMass_pos e).ne']

/-- Any event in the retained coordinates can be paid for with its
probability under the normalized product Gaussian tilt. -/
theorem EarlyBlock.weighted_coordinate_law (he : EarlyBlock e) (hd : 100000000 ≤ d)
    (hm : m = 1 ∨ m = 2) {s : Set (Ambient k)} (hs : MeasurableSet s) :
    (∫ ξ in retainCoords e ⁻¹' s, rowMajorant ξ^m ∂angularFrequencyMeasure d) ≤
      phaseDensity d * (1.09 * 3^m * exp (0.0001 + 1.13 * (∑ j : Fin d, shiftCap d j) +
        (∑ j : Fin d, shiftCap d j ^ 2)) * profileIntegral m 0.938 0.062) *
        tiltedProbability e s := by
  let w := s.indicator (fun _ => (1:ℝ))
  have hw (z) : tiltedProduct e z * w z = s.indicator (tiltedProduct e) z := by
    by_cases hz : z ∈ s <;> simp [w,hz]
  have hi : Integrable (fun z => tiltedProduct e z * w z) := by
    simp_rw [hw]
    exact (tiltedProduct_integrable e).indicator hs
  have hl := (he.weighted_bound hd hm
    (measurable_const.indicator hs) (Set.indicator_nonneg fun _ _ => zero_le_one) hi).2
  have hw' (ξ) : rowMajorant ξ^m * w (retainCoords e ξ) =
      (retainCoords e ⁻¹' s).indicator (fun ξ => rowMajorant ξ^m) ξ := by
    by_cases hz : retainCoords e ξ ∈ s <;> simp [w,hz]
  change (∫ ξ, rowMajorant ξ^m * w (retainCoords e ξ) ∂angularFrequencyMeasure d) ≤
    _ * ∫ z, tiltedProduct e z * w z at hl
  simp_rw [hw', hw, integral_indicator hs,
    integral_indicator ((retainCoords_continuous e).measurable hs)] at hl
  refine hl.trans ?_
  have hprob : (∫ z in s, tiltedProduct e z) = tiltedMass e * tiltedProbability e s :=
    (mul_div_cancel₀ _ (tiltedMass_pos e).ne').symm
  rw [hprob, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (tiltedProbability_nonneg e s)
  have hp := (standard_profileIntegral hm).1
  have hv := phaseDensity_nonneg d
  apply le_trans (mul_le_mul_of_nonneg_left (tiltedMass_le he.inj) (by positivity))
  rw [exp_add, exp_add, exp_add]
  exact le_of_eq (by ring)

end StrictPolya
end
end

/-! ## Independent coordinate events and prefix misses -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d k : ℕ}

/-- An event which imposes separate conditions on each retained coordinate. -/
def coordinateBox (A : Fin k → Set ℝ) : Set (Ambient k) := {z | ∀ i, z i ∈ A i}

theorem measurableSet_coordinateBox {A : Fin k → Set ℝ} (ha : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (coordinateBox A) := by
  have heq : coordinateBox A =
      ⋂ i, (fun z : Ambient k => z i) ⁻¹' A i := by ext; simp [coordinateBox]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i).measurable (ha i)

theorem coordinateBox_indicator (A : Fin k → Set ℝ) (f : Fin k → ℝ → ℝ) (z : Ambient k) :
    (coordinateBox A).indicator (fun w => ∏ i, f i (w i)) z =
      ∏ i, (A i).indicator (f i) (z i) := by
  by_cases h : z ∈ coordinateBox A
  · rw [indicator_of_mem h]
    exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i) (f i)).symm
  · rw [indicator_of_notMem h]
    change ¬∀ i, z i ∈ A i at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi (f i))).symm

theorem coordinateBox_integral {A : Fin k → Set ℝ} (ha : ∀ i, MeasurableSet (A i))
    (f : Fin k → ℝ → ℝ) :
    (∫ z in coordinateBox A, ∏ i, f i (z i)) = ∏ i, ∫ x in A i, f i x := by
  rw [← integral_indicator (measurableSet_coordinateBox ha)]
  simp_rw [coordinateBox_indicator]
  rw [ambient_integral_prod (fun i => (A i).indicator (f i))]
  exact Finset.prod_congr rfl fun i _ => integral_indicator (ha i)

/-- The retained product law factors exactly on boxes. -/
theorem tiltedProbability_box (e : Fin k → Fin d) {A : Fin k → Set ℝ}
    (ha : ∀ i, MeasurableSet (A i)) :
    tiltedProbability e (coordinateBox A) =
      ∏ i, ((∫ x in A i, tiltedGaussian (shiftCap d (e i)) x) /
        tiltNormalizer (shiftCap d (e i))) := by
  unfold tiltedProbability tiltedProduct tiltedMass
  rw [coordinateBox_integral ha (fun i => tiltedGaussian (shiftCap d (e i))),
    Finset.prod_div_distrib]

/-- Impose misses on precisely the listed coordinates. -/
def coordinateMisses (e : Fin k → Fin d) (s : Finset (Fin k)) (i : Fin k) : Set ℝ :=
  if i ∈ s then {x : ℝ | axisMiss (e i) x} else Set.univ

theorem measurableSet_axisMiss (j : ℕ) : MeasurableSet {x | axisMiss j x} :=
  measurableSet_missRegion (missEdge j) 2.309998

theorem measurableSet_coordinateMisses (e : Fin k → Fin d) (s : Finset (Fin k)) (i : Fin k) :
    MeasurableSet (coordinateMisses e s i) := by
  unfold coordinateMisses
  split
  · exact measurableSet_axisMiss _
  · exact MeasurableSet.univ

theorem mem_coordinateMisses {e : Fin k → Fin d} {s : Finset (Fin k)} {z : Ambient k} :
    z ∈ coordinateBox (coordinateMisses e s) ↔ ∀ i ∈ s, axisMiss (e i) (z i) := by
  constructor
  · exact fun h i hi => by simpa [coordinateMisses,hi] using h i
  · intro h i
    by_cases hi : i ∈ s
    · simpa [coordinateMisses,hi] using h i hi
    · simp [coordinateMisses,hi]

theorem tiltedProbability_misses (hd : 100000000 ≤ d) (e : Fin k → Fin d)
    {s : Finset (Fin k)} (hs : ∀ i ∈ s, 50 ≤ (e i).val) :
    tiltedProbability e (coordinateBox (coordinateMisses e s)) ≤ 0.70^s.card := by
  rw [tiltedProbability_box e (measurableSet_coordinateMisses _ _),
    ← Finset.prod_const (s := s) (0.70 : ℝ),
    ← Finset.univ_inter s, ← Finset.prod_ite_mem, Finset.univ_inter]
  refine Finset.prod_le_prod₀ (fun i _ => div_nonneg
    (integral_nonneg fun _ => (tiltedGaussian_pos _ _).le)
    (tiltNormalizer_pos (shiftCap_pos _ _).le).le) ?_
  intro i _
  have hp := tiltNormalizer_pos (shiftCap_pos d (e i)).le
  by_cases hi : i ∈ s
  · simp only [coordinateMisses,hi,↓reduceIte]
    exact (div_le_iff₀ hp).mpr ((tilted_miss_cap hd (hs i hi)).trans_eq (mul_comm _ _))
  · simp only [coordinateMisses,hi,↓reduceIte,setIntegral_univ,tiltedGaussian_integral]
    exact (div_self hp.ne').le

theorem earlyBlock_castLE (hd : 100000000 ≤ d) :
    EarlyBlock (Fin.castLE (by have := earlyLength_spare hd; omega : earlyLength d ≤ d)) := by
  refine ⟨Fin.castLE_injective _, by omega, fun i hi => ⟨⟨i,hi⟩, ?_⟩⟩
  exact Fin.ext rfl

end StrictPolya
end
end

/-! ## Row Integral -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {d j m : ℕ}

theorem rowMajorant_pow_integrable (hd : 100000000 ≤ d) (hm : m = 1 ∨ m = 2) :
    Integrable (fun ξ => rowMajorant ξ^m) (angularFrequencyMeasure d) := by
  rcases hm with rfl | rfl
  · simpa only [pow_one] using rowMajorant_integrable hd
  · obtain ⟨C,hC⟩ := rowMajorant_bounded hd
    simp_rw [sq]
    exact (rowMajorant_integrable hd).mul_bdd (rowMajorant_measurable d).aestronglyMeasurable
      (ae_of_all _ fun ξ => (Real.norm_eq_abs _).trans_le (hC ξ))

theorem tilt_coefficient (hd : 100000000 ≤ d) (hm : m = 1 ∨ m = 2) :
    1.09 * 3^m * exp (0.0001 + 1.13 * (∑ j : Fin d, shiftCap d j) +
        (∑ j : Fin d, shiftCap d j ^ 2)) * profileIntegral m 0.938 0.062 ≤
      10^50 * (0.70:ℝ)^50 := by
  have he : exp (0.0001 + 1.13 * (∑ j : Fin d, shiftCap d j) +
      (∑ j : Fin d, shiftCap d j ^ 2)) ≤ (2.72:ℝ)^80 := by
    apply le_trans _ (pow_le_pow_left₀ (exp_pos 1).le
      (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 2.72)) 80)
    rw [← exp_natCast_mul, exp_le_exp]
    norm_num
    linarith only [shiftCap_sum hd,shiftCap_sq_sum hd]
  have hp := standard_profileIntegral hm
  have h₃ : (3:ℝ)^m ≤ 9 := by rcases hm with rfl | rfl <;> norm_num
  apply le_trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₃
    (by norm_num : (0:ℝ) ≤ 1.09)) he (exp_pos _).le (by norm_num))
    hp.2.le hp.1.le (by positivity))
  norm_num

/-- Required misses among the first j coordinates, allowing an arbitrary
finite set of exceptions. The power of 0.70 in the denominator accounts
for skipped coordinates. -/
theorem rowMajorant_misses_except (hd : 100000000 ≤ d) (hm : m = 1 ∨ m = 2)
    (hj : j ≤ earlyLength d) (skip : Finset (Fin d)) {s : Set (Ambient d)}
    (hs : ∀ ξ ∈ s, ∀ i : Fin d, i.val < j → i ∉ skip → axisMiss i (ξ i)) :
    (∫ ξ in s, rowMajorant ξ ^ m ∂angularFrequencyMeasure d) ≤
      phaseDensity d * 10^50 * 0.70^j / 0.70^skip.card := by
  classical
  have hdim := earlyLength_spare hd
  let e := Fin.castLE (show earlyLength d ≤ d by omega)
  have he : EarlyBlock e := earlyBlock_castLE hd
  let b : Fin d := ⟨j,by omega⟩
  let a : Fin d := ⟨50,by omega⟩
  let B := Finset.Ico a b
  let S := B \ skip
  let L := S.preimage e he.inj.injOn
  have hL (i) : i ∈ L ↔ 50 ≤ (e i).val ∧ (e i).val < j ∧ e i ∉ skip := by
    rw [Finset.mem_preimage, Finset.mem_sdiff, Finset.mem_Ico, and_assoc]
    rfl
  have hcard : j ≤ 50 + L.card + skip.card := by
    have h₁ : L.card = S.card := by
      rw [Finset.card_preimage, Finset.filter_true_of_mem]
      intro i hi
      exact he.contains i (lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hi).1).2 hj)
    have h₂ : B.card = j - 50 := Fin.card_Ico a b
    have h₃ : B.card ≤ S.card + skip.card := Finset.card_le_card_sdiff_add_card
    omega
  let C := coordinateBox (coordinateMisses e L)
  have hc : MeasurableSet C := measurableSet_coordinateBox (measurableSet_coordinateMisses _ _)
  have hsub : s ⊆ retainCoords e ⁻¹' C := by
    intro ξ hξ
    apply mem_coordinateMisses.mpr
    intro i hi
    exact hs ξ hξ (e i) ((hL i).mp hi).2.1 ((hL i).mp hi).2.2
  have hm₁ := setIntegral_mono_set (s := s) (t := retainCoords e ⁻¹' C)
    (rowMajorant_pow_integrable hd hm).integrableOn
    (ae_of_all _ fun ξ => pow_nonneg (rowMajorant_nonneg ξ) m)
    (ae_of_all _ fun _ => @hsub _)
  apply le_trans (hm₁.trans (he.weighted_coordinate_law hd hm hc))
  have hprob : tiltedProbability e C ≤ 0.70^L.card :=
    tiltedProbability_misses hd e fun i hi => ((hL i).mp hi).1
  have hv := phaseDensity_nonneg d
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (tilt_coefficient hd hm) hv)
    hprob (tiltedProbability_nonneg _ _) (by positivity))
  apply (le_div_iff₀ (by positivity)).mpr
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.70) (by norm_num) hcard
  rw [pow_add, pow_add] at hpow
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hpow (mul_nonneg hv (by positivity)))

theorem rowMajorant_misses (hd : 100000000 ≤ d) (hm : m = 1 ∨ m = 2)
    (hj : j ≤ earlyLength d) {s : Set (Ambient d)}
    (hs : ∀ ξ ∈ s, ∀ i : Fin d, i.val < j → axisMiss i (ξ i)) :
    (∫ ξ in s, rowMajorant ξ ^ m ∂angularFrequencyMeasure d) ≤
      phaseDensity d * 10^50 * 0.70^j := by
  simpa using rowMajorant_misses_except hd hm hj ∅ (fun ξ hξ i hi _ => hs ξ hξ i hi)

theorem rowMajorant_integral (hd : 100000000 ≤ d) (hm : m = 1 ∨ m = 2) :
    (∫ ξ, rowMajorant ξ ^ m ∂angularFrequencyMeasure d) ≤ phaseDensity d * 10^50 := by
  simpa using rowMajorant_misses (j := 0) (s := Set.univ) hd hm (Nat.zero_le _)
    (fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi))

end StrictPolya
end
end
