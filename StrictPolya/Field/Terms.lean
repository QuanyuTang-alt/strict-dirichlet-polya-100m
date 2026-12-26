/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.AxisDomination
public import StrictPolya.Geometry.EllipseIntegrals
public import StrictPolya.Rows.TailMarginals
import Mathlib.Tactic

/-! # Radial moments and bounds on the correction fields -/

/-! ## A positive radial moment in the parabolic density -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Real
variable {d : ℕ}

variable {t T c x b δ : ℝ}

theorem parabolic_lower (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) : 9 ≤ parabolicIntegral 1 t b x := by
  have hσ : parabolicCoeff 0.35 t b x ≤ 0.35 := by
    rw [parabolicCoeff]
    exact (mul_le_of_le_one_right (by positivity) (sinc_le_one _)).trans
      (mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))))
  have hu := h.coeff_slow hx hb
  have hv := h.coeff_fast hx hb
  apply (show 9 ≤ profileIntegral 1 (0.938*0.35) (0.062*2) by
    linarith only [profileIntegral_deriv_one.1]).trans
  unfold parabolicIntegral profileIntegral
  apply integral_mono (mixedProfile_integrable (.inl rfl) (by norm_num) (by norm_num))
    (mixedProfile_integrable (.inl rfl) (by positivity) (by positivity))
  intro s
  simp only [mixedProfile,pow_one]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact inv_anti₀ (by positivity)
        (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ
          (by norm_num : (0:ℝ) ≤ 0.938)) (exp_pos _).le)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (parabolicCoeff_le (σ:=2) (by norm_num) t b x)
            (by norm_num : (0:ℝ) ≤ 0.062)) (exp_pos _).le))

def radialTest (s : ℝ) := max s 0 ^ 2 / 1.7^2

theorem test_pos (s : ℝ) : 0 ≤ radialTest s := by unfold radialTest; positivity

theorem test_cont : Continuous radialTest := by unfold radialTest; fun_prop

theorem test_mono : Monotone radialTest := by
  intro a b hab
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hab le_rfl) _) (by positivity)

def envelope (s : ℝ) := (3.1/0.938/1.7^2) *
    (Ioi (0:ℝ)).indicator (fun x => x^2 * exp (-(0.65*x))) s

theorem radial_envelope : Integrable envelope ∧ (∫ s, envelope s) ≤ 9 := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=2) (p:=1) (b:=0.65)
    (by norm_num) (by norm_num) (by norm_num)
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(2:ℕ)+1) (r:=0.65)
    (by norm_num) (by norm_num)
  rw [Real.Gamma_nat_eq_factorial] at he
  norm_num [Nat.factorial,neg_mul] at h he
  rw [show (13:ℝ)/20=0.65 by norm_num] at h he
  unfold envelope
  refine ⟨(h.integrable_indicator measurableSet_Ioi).const_mul _, ?_⟩
  rw [integral_const_mul,integral_indicator measurableSet_Ioi,he]
  norm_num

end Field
end StrictPolya
end
end

/-! ## The parabolic kernel with a normalized radial insertion -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Real
variable {d : ℕ}
variable {t T c x b δ : ℝ} {k : ℕ} {σ : ℝ} {i : Fin k} {w : Ambient k → ℝ}

theorem envelope_bound (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) (s : ℝ) :
    exp (-s) * (parabolicProfile t b x s * radialTest s) ≤ envelope s := by
  rw [envelope,radialTest]
  by_cases hs : 0 < s
  · rw [indicator_of_mem (mem_Ioi.mpr hs),max_eq_left hs.le]
    have h' : levelProfile s ≤ exp (0.35*s) / 0.938 := by
      rw [levelProfile]
      apply le_trans (inv_anti₀ (by positivity : 0 < (0.938:ℝ)*exp (-0.35*s))
        (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 0.062*exp (-2*s))))
      rw [neg_mul,Real.exp_neg]; exact le_of_eq (by field_simp)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((h.profile_bounds hx hb s).2.trans (mul_le_mul_of_nonneg_left h' (by norm_num)))
      (by positivity : (0:ℝ) ≤ s^2/1.7^2)) (exp_pos (-s)).le).trans
    rw [show -(0.65*s) = -s + 0.35*s by ring,exp_add]
    exact le_of_eq (by ring)
  rw [indicator_of_notMem (show s ∉ Ioi (0:ℝ) from hs),max_eq_right (not_lt.mp hs)]
  simp

def inserted (t δ b x s : ℝ) := axisKernel t δ b x s * radialTest s

theorem inserted_integral (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) (hδ : -0.00025 ≤ δ) :
    Integrable (fun s => exp (-s) * inserted t δ b x s) ∧
    (∫ s, exp (-s) * inserted t δ b x s) ≤ ∫ s, exp (-s) * axisKernel t δ b x s := by
  let a := 1 / widthRatio t * (parabolicWeight b / (x+t*b+δ))
  have ha : 0 ≤ a := mul_nonneg (one_div_pos.mpr h.widthRatio_pos).le
    (div_nonneg (parabolicWeight_nonneg hb) (h.translated_pos hx.1 hb hδ).le)
  let f (s) := exp (-s) * inserted t δ b x s
  have hm : Measurable f := continuous_neg.rexp.measurable.mul
    ((axisKernel_measurable t δ measurable_const measurable_const measurable_id).mul
      test_cont.measurable)
  have hp (s) : 0 ≤ f s := mul_nonneg (exp_pos _).le
    (mul_nonneg (h.axisKernel_nonneg hδ hx hb _) (test_pos _))
  have hle (s) : f s ≤ a * envelope s := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (envelope_bound h hx hb s) ha)
    unfold f inserted a axisKernel; ring
  have hi : Integrable f := (radial_envelope.1.const_mul a).mono' hm.aestronglyMeasurable
    (.of_forall (fun s => (Real.norm_of_nonneg (hp s)).trans_le (hle s)))
  refine ⟨hi,(integral_mono hi (radial_envelope.1.const_mul a) hle).trans ?_⟩
  rw [integral_const_mul,(h.axisKernel_integral δ hx hb).2]
  apply (mul_le_mul_of_nonneg_left (radial_envelope.2.trans (parabolic_lower h hx hb)) ha).trans
  exact le_of_eq (by unfold a; ring)

end Field
end StrictPolya
end
end

/-! ## Retaining the head coordinates with the positive gap squared -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Real
variable {d : ℕ}
variable {t T c x b δ : ℝ} {k : ℕ} {σ : ℝ} {i : Fin k} {w : Ambient k → ℝ}

def insertProfile (ρ : Ambient d) (j : Fin d) (σ t : ℝ) (ξ : Ambient d) :=
  ∫ b in Icc (-1:ℝ) 1, inserted t (σ*ρ j) b (σ*ξ j) (radialGap (ξ+axisShift ρ j σ t b))

theorem insert_bound (hw : AxisTest i σ c w) (h : HeadData t T c)
    (hd : 100000000 ≤ d) (hk : k ≤ 1501)
    (e : Fin k → Fin d) (he : Function.Injective e) (ρ : Ambient d)
    (hδ : -0.00025 ≤ σ*ρ (e i))
    (A : ℝ → ℝ → ℝ)
    (ac : ContinuousOn (Function.uncurry A) (Icc (-1:ℝ) 1 ×ˢ Icc c 2.4))
    (ap : ∀ b ∈ Icc (-1:ℝ) 1, ∀ x ∈ Icc c 2.4, 0 ≤ A b x)
    (hl : ∀ b ∈ Icc (-1:ℝ) 1, ∀ x ∈ Icc c 2.4,
      1.006 * (∫ s, exp (-s) * axisKernel t (σ*ρ (e i)) b x s) *
        gaussDensity (x+t*b+σ*ρ (e i)) ≤ A b x) :
    let f (ξ : Ambient d) := w (retainCoords e ξ) * insertProfile ρ (e i) σ t ξ
    Integrable f (angularFrequencyMeasure d) ∧
    (∫ ξ, f ξ ∂angularFrequencyMeasure d) ≤ phaseDensity d *
      ∫ z, w z * ((∫ b in Icc (-1:ℝ) 1, A b (σ*z i)) * otherGauss i (retainCoords e ρ) z) := by
  let j := e i
  let a := axisShift ρ j σ t
  let δ := σ*ρ j
  let F (b : ℝ) (ξ : Ambient d) :=
    w (retainCoords e ξ) * inserted t δ b (σ*ξ j) (radialGap (ξ+a b))
  have fm : Measurable (Function.uncurry F) := by
    have hc := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable
    have hm : Measurable (fun p : ℝ × Ambient d => σ*p.2 j) :=
      measurable_const.mul (hc.comp measurable_snd)
    have hu : Continuous (fun p : ℝ × Ambient d => radialGap (p.2+a p.1)) :=
      (radialGap_continuous d).comp (continuous_snd.add
        ((axisShift_continuous ρ j σ t).comp continuous_fst))
    exact (hw.meas.comp ((retainCoords_continuous e).measurable.comp measurable_snd)).mul
      ((axisKernel_measurable t δ measurable_fst hm hu.measurable).mul
        (test_cont.measurable.comp hu.measurable))
  have fp (b) (hb : b ∈ Icc (-1:ℝ) 1) (ξ) : 0 ≤ F b ξ := by
    by_cases hz : w (retainCoords e ξ) = 0
    · simp [F,hz]
    · exact mul_nonneg (hw.bounds _).1 (mul_nonneg (h.axisKernel_nonneg hδ (hw.support _ hz) hb _) (test_pos _))
  have ha := hw.average (μ := angularFrequencyMeasure d) (C := phaseDensity d)
    (retainCoords e ρ) F fm A ac ap (by
      intro b hb
      refine ⟨fp b hb, ?_⟩
      have hp : Measurable (fun u : ℝ × ℝ × ℝ => inserted t δ b u.1 u.2.1) :=
        (axisKernel_measurable t δ measurable_const measurable_fst (measurable_fst.comp measurable_snd)).mul
          (test_cont.measurable.comp (measurable_fst.comp measurable_snd))
      have hac : ContinuousOn (A b) (Icc c 2.4) :=
        ac.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hb,hx⟩)
      have hr := hw.radial hd hk e he (a b) 0 (fun x s _ => inserted t δ b x s)
        hp (fun _ hx _ _ => mul_nonneg (h.axisKernel_nonneg hδ hx hb _) (test_pos _)) hac (fun x hx _ => by
          refine ⟨(inserted_integral h hx hb hδ).1, ?_⟩
          rw [show σ * a b (e i) = t*b + σ*ρ (e i) from axisShift_self hw.sign ρ j t b,
            ← add_assoc]
          apply le_trans _ (hl b hb x hx)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (inserted_integral h hx hb hδ).2 (by norm_num)) (gaussDensity_pos _).le)
      dsimp only [a,j] at hr
      simp_rw [otherGauss_shift e he] at hr
      exact hr)
  have heq (ξ) : (∫ b in Icc (-1:ℝ) 1, F b ξ) =
      w (retainCoords e ξ) * insertProfile ρ (e i) σ t ξ := by
    rw [insertProfile, ← integral_const_mul]
  simp_rw [heq] at ha
  exact ha


/-- Domination of the joint density in the signed coordinate and all
other retained coordinates by the one-axis density and translated Gaussians. -/
theorem insert_domination (hw : AxisTest i σ c w) (h : HeadData t T c)
    (hd : 100000000 ≤ d) (hk : k ≤ 1501)
    (e : Fin k → Fin d) (he : Function.Injective e) (ρ : Ambient d)
    (hδ : -0.00025 ≤ σ*ρ (e i)) :
    let f (ξ : Ambient d) := w (retainCoords e ξ) * insertProfile ρ (e i) σ t ξ
    Integrable f (angularFrequencyMeasure d) ∧
    (∫ ξ, f ξ ∂angularFrequencyMeasure d) ≤ phaseDensity d *
      ∫ z, w z * (axisDensity t (σ*z i) / widthRatio t * otherGauss i (retainCoords e ρ) z) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => axisIntegrand t p.1 p.2)
      (Icc (-1:ℝ) 1 ×ˢ Icc c 2.4) :=
    h.axisIntegrand_continuous continuous_snd.continuousOn continuous_fst.continuousOn
      (fun _ hp => hp.2) (fun _ hp => hp.1)
  have ha := insert_bound hw h hd hk e he ρ hδ (fun b x => axisIntegrand t b x / widthRatio t)
    (hc.div_const _) (fun _ hb _ hx => div_nonneg (h.axisIntegrand_nonneg hx hb)
      h.widthRatio_pos.le) (fun _ hb _ hx => h.axisKernel_bound hδ hx hb)
  simp_rw [integral_div] at ha
  exact ha


theorem min_gap {ρ ξ : Ambient d} {j : Fin d} (h : HeadData t T c)
    (hσ : |σ| = 1) (hδ : -0.00025 ≤ σ*ρ j) (hx : σ*ξ j ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) :
    radialGap (ξ+axisShift ρ j σ t 1) ≤ radialGap (ξ+axisShift ρ j σ t b) := by
  rw [axisShift_gap hσ,axisShift_gap hσ]
  have ha := h.translated_pos hx.1 hb hδ
  have hb' := h.translated_pos hx.1 (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by constructor <;> norm_num) hδ
  have hh := mul_nonneg (mul_nonneg h.pos.le (sub_nonneg.mpr hb.2)) (add_nonneg ha.le hb'.le)
  linarith only [hh]

theorem inserted_dominates {ρ ξ : Ambient d} {j : Fin d} (h : HeadData t T c)
    (hσ : |σ| = 1) (hδ : -0.00025 ≤ σ*ρ j) (hx : σ*ξ j ∈ Icc c 2.4) :
    headProfileMass ρ j σ t ξ * radialTest (radialGap (ξ+axisShift ρ j σ t 1)) ≤
    insertProfile ρ j σ t ξ := by
  let S := fun y => radialGap (ξ+axisShift ρ j σ t y)
  have hs : Continuous S := (radialGap_continuous d).comp
    (continuous_const.add (axisShift_continuous _ _ _ _))
  have hi : ContinuousOn (fun b => axisKernel t (σ*ρ j) b (σ*ξ j) (S b)) (Icc (-1:ℝ) 1) := by
    unfold axisKernel
    exact continuousOn_const.mul
      ((parabolicWeight_continuous.continuousOn.mul
        (h.profile_continuous hx hs.continuousOn)).div
        (show ContinuousOn (fun b => σ*ξ j+t*b+σ*ρ j) _ by fun_prop) (fun _ hb => (h.translated_pos hx.1 hb hδ).ne'))
  rw [headProfileMass_eq,← integral_mul_const,insertProfile]
  apply setIntegral_mono_on ((hi.integrableOn_Icc).mul_const _)
    ((hi.mul ((test_cont.comp hs).continuousOn)).integrableOn_Icc) measurableSet_Icc
  intro b hb
  exact mul_le_mul_of_nonneg_left (test_mono (min_gap h hσ hδ hx hb))
    (h.axisKernel_nonneg hδ hx hb _)

end Field
end StrictPolya
end
end

/-! ## Domination of the radial second moment at the far endpoint -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {i : Fin (4*d)}

def low (hd : 100000000 ≤ d) (i : Fin (4*d)) (ω : Sample d) (ξ : Ambient d) :=
  radialGap (ξ+axisShift (line hd (some i) ω).ρ (axis i) (Rows.sign i) (shiftWidth d (axis i)) 1)

def insertWeight (hd : 100000000 ≤ d) (i : Fin (4*d)) (ω : Sample d) (ξ : Ambient d) :=
  sampleWeight hd (some i) ω ξ * radialTest (low hd i ω ξ)

theorem insertWeight_nonneg (hd : 100000000 ≤ d) (i : Fin (4*d)) (ω : Sample d)
    (ξ : Ambient d) : 0 ≤ insertWeight hd i ω ξ :=
  mul_nonneg (sampleWeight_nonneg _ _ _ _) (test_pos _)

theorem insertWeight_meas (hd : 100000000 ≤ d) (i : Fin (4*d)) (ω : Sample d) :
    Measurable (insertWeight hd i ω) :=
  (sampleWeight_fixed hd (some i) ω).mul
    ((test_cont.comp ((radialGap_continuous d).comp (continuous_id.add continuous_const))).measurable)

theorem insertWeight_integrable (hd : 100000000 ≤ d) (i : Fin (4*d)) (ω : Sample d) :
    Integrable (insertWeight hd i ω) (angularFrequencyMeasure d) := by
  apply ((sampleMeasure_integrable hd (some i) ω).mul_const (radialTest (d/2))).mono'
    (insertWeight_meas hd i ω).aestronglyMeasurable
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (insertWeight_nonneg _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (test_mono (sub_le_self _ (sq_nonneg _)))
    (sampleWeight_nonneg _ _ _ _)

def insertMeasure (hd : 100000000 ≤ d) (i : Fin (4*d)) (ω : Sample d) :=
  (angularFrequencyMeasure d).withDensity (fun ξ => ENNReal.ofReal (insertWeight hd i ω ξ))

theorem insert_map (hd : 100000000 ≤ d) (hi : head (some i)) (ω : Sample d) :
    Measure.map (headCoords hd) (insertMeasure hd i ω) ≤
      volume.withDensity (fun z => ENNReal.ofReal (sampleDensity hd hi ω z)) := by
  let ρ := (line hd (some i) ω).ρ
  let t := shiftWidth d (axis i)
  let σ := Rows.sign i
  let a := ownIndex hd hi
  have h := headData_of_index d (head_axis hd hi)
  have hv := phaseDensity_pos (d := d) (by omega)
  have hδ : -0.00025 ≤ σ*ρ (axis i) := (line hd (some i) ω).residual_le.1
  rw [Measure.le_iff]
  intro s hs
  let g := (s ∩ ownRegion hd hi).indicator (fun _ => (1:ℝ))
  have hg := headTest hd hi hs
  have ht := insert_domination hg h hd (by norm_num) (headEmbed hd)
    (headEmbed_injective hd) ρ hδ
  let f (ξ : Ambient d) := g (headCoords hd ξ) * insertProfile ρ (axis i) σ t ξ
  let F (z : HeadPoint) := g z * (axisDensity t (σ*z a) / widthRatio t *
      otherGauss a (headCoords hd ρ) z)
  have hF : Integrable F := hg.integrable (f := fun x => axisDensity t x / widthRatio t)
    (h.axisDensity_continuous.div_const _).integrableOn_Icc (headCoords hd ρ)
  have hFe (z : HeadPoint) : F z = s.indicator (sampleDensity hd hi ω) z := by
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz]
      by_cases h' : z ∈ ownRegion hd hi
      · unfold F g sampleDensity ownDensity
        rw [indicator_of_mem (show z ∈ s ∩ ownRegion hd hi from ⟨hz,h'⟩),indicator_of_mem (show Rows.sign i * z (ownIndex hd hi) ∈ Icc (lowerEdge (axis i)) 2.4 from h'),one_mul]
      · unfold F g sampleDensity ownDensity
        rw [indicator_of_notMem (show z ∉ s ∩ ownRegion hd hi from fun ht' => h' ht'.2),zero_mul,indicator_of_notMem (show Rows.sign i * z (ownIndex hd hi) ∉ Icc (lowerEdge (axis i)) 2.4 from h'),zero_mul]
    · unfold F g
      rw [indicator_of_notMem hz,indicator_of_notMem (show z ∉ s ∩ ownRegion hd hi from fun ht' => hz ht'.1),zero_mul]
  let r := (headCoords hd) ⁻¹' s
  have hr : MeasurableSet r := hs.preimage (headCoords_continuous hd).measurable
  have he (ξ : Ambient d) : r.indicator (insertWeight hd i ω) ξ ≤ f ξ / phaseDensity d := by
    by_cases hx : ξ ∈ r ∧ ξ ∈ support (some i)
    · rw [indicator_of_mem hx.1,insertWeight,sampleWeight,headWeight_eq hd hi ω hx.2]
      unfold f g
      rw [indicator_of_mem (show headCoords hd ξ ∈ s ∩ ownRegion hd hi from
        ⟨hx.1,ownDensity_mem hd hi hx.2⟩),one_mul]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (inserted_dominates h (sign_abs _) hδ
        (ownDensity_mem hd hi hx.2)) hv.le
    · have he₀ : r.indicator (insertWeight hd i ω) ξ = 0 := by
        by_cases hr' : ξ ∈ r
        · have hn : ξ ∉ support (some i) := fun hs' => hx ⟨hr',hs'⟩
          simp [indicator_of_mem hr',insertWeight,sampleWeight,w_apply,hn]
        · exact indicator_of_notMem hr' _
      rw [he₀]
      apply div_nonneg _ hv.le
      unfold f g indicator
      split
      · rename_i hx'
        exact mul_nonneg zero_le_one
          ((mul_nonneg (h.headProfileMass_nonneg hδ hx'.2) (test_pos _)).trans
            (inserted_dominates h (sign_abs _) hδ hx'.2))
      · exact (zero_mul _).ge
  rw [Measure.map_apply (headCoords_continuous hd).measurable hs,
    insertMeasure,withDensity_apply _ hr,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (insertWeight_integrable hd i ω).integrableOn
      (Filter.Eventually.of_forall fun _ => insertWeight_nonneg hd i _ _)]
  have hFi : IntegrableOn (sampleDensity hd hi ω) s := by
    rw [← integrable_indicator_iff hs]
    exact hF.congr (Filter.Eventually.of_forall hFe)
  rw [← ofReal_integral_eq_lintegral_ofReal hFi
    (Filter.Eventually.of_forall fun _ => sampleDensity_nonneg _ _ _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← integral_indicator hr,← integral_indicator hs]
  have ht' : Integrable f (angularFrequencyMeasure d) := ht.1
  apply (integral_mono ((insertWeight_integrable hd i ω).indicator hr)
    (ht'.div_const _) he).trans
  rw [integral_div,div_le_iff₀ hv,mul_comm,← show F = _ from funext hFe]
  exact ht.2


end Field
end StrictPolya
end
end

/-! ## Tensor-product estimates after radial insertion -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {i : Fin (4*d)}

variable {c : ℝ}

def insertSize (hd : 100000000 ≤ d) (i : Fin (4*d)) (p : Ambient d → ℝ) :=
  ∫⁻ ω, ∫⁻ ξ, ENNReal.ofReal (insertWeight hd i ω ξ) * ENNReal.ofReal (p ξ)
    ∂angularFrequencyMeasure d ∂law d

theorem insert_support (hd : 100000000 ≤ d) (i : Fin (4*d)) (ω : Sample d) :
    ∀ᵐ ξ ∂insertMeasure hd i ω, ξ ∈ support (some i) := by
  rw [insertMeasure,ae_withDensity_iff (insertWeight_meas hd i ω).ennreal_ofReal]
  filter_upwards with ξ
  intro hn
  by_contra h
  simp [insertWeight,sampleWeight,w_apply,h] at hn

theorem insert_head (hd : 100000000 ≤ d) (hi : head (some i))
    {p : Ambient d → ℝ} {g : HeadPoint → ℝ} (hp : Measurable p) (hg : Measurable g)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ g (headCoords hd ξ)) :
    insertSize hd i p ≤
      ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (sampleDensity hd hi ω z) * ENNReal.ofReal (g z) ∂volume
        ∂law d := by
  unfold insertSize
  apply lintegral_mono
  intro ω
  have hm := (sampleDensity_measurable hd hi).comp
    ((measurable_const (a := ω)).prodMk (measurable_id (α := HeadPoint)))
  have hm' : Measurable (sampleDensity hd hi ω) := hm
  have h := lintegral_mono' (insert_map hd hi ω)
    (le_refl (fun z => ENNReal.ofReal (g z)))
  rw [lintegral_map hg.ennreal_ofReal (headCoords_continuous hd).measurable,
    lintegral_withDensity_eq_lintegral_mul _ hm'.ennreal_ofReal hg.ennreal_ofReal] at h
  apply le_trans _ h
  have h' := lintegral_mono_ae ((insert_support hd i ω).mono fun ξ hx =>
    ENNReal.ofReal_le_ofReal (hle ξ hx))
  rw [insertMeasure,lintegral_withDensity_eq_lintegral_mul _
    (insertWeight_meas hd i ω).ennreal_ofReal hp.ennreal_ofReal] at h'
  exact h'


theorem insert_joint (hd : 100000000 ≤ d) (hi : head (some i))
    {p : Ambient d → ℝ} {g : HeadPoint → ℝ} (hp : Measurable p) (hg : Measurable g)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ g (headCoords hd ξ)) :
    insertSize hd i p ≤
      ∫⁻ a : Triples d, ∫⁻ z, ENNReal.ofReal (joint hd hi (residuals hd a) z * g z)
        ∂volume ∂volume := by
  refine (insert_head hd hi hp hg hle).trans ?_
  let F (ω : Sample d) (z : HeadPoint) :=
    ENNReal.ofReal (sampleDensity hd hi ω z) * ENNReal.ofReal (g z)
  have hm : Measurable (Function.uncurry F) :=
    (sampleDensity_measurable hd hi).ennreal_ofReal.mul (hg.comp measurable_snd).ennreal_ofReal
  change (∫⁻ ω, ∫⁻ z, F ω z ∂volume ∂law d) ≤ _
  rw [law,lintegral_inner_mean _ _ _ hm]
  apply lintegral_mono
  intro a
  apply lintegral_mono
  intro z
  dsimp only [F]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,sampleDensity_mean,
    ENNReal.ofReal_mul (joint_nonneg hd hi _ _)]

theorem from_head (hd : 100000000 ≤ d) (hi : head (some i))
    {p : Ambient d → ℝ} {g : HeadPoint → ℝ}
    (hp : Measurable p) (hg : Measurable g) (hgn : ∀ z, 0 ≤ g z)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ g (headCoords hd ξ))
    (hb : ∀ δ : HeadIndex → ℝ, (∀ j, |δ j| ≤ 0.00025) →
      Integrable (fun z => joint hd hi δ z * g z) ∧ (∫ z, joint hd hi δ z * g z) ≤ c) :
    insertSize hd i p ≤ ENNReal.ofReal c := by
  have hn (δ : HeadIndex → ℝ) (z : HeadPoint) : 0 ≤ joint hd hi δ z * g z :=
    mul_nonneg (joint_nonneg hd hi δ z) (hgn z)
  apply (insert_joint hd hi hp hg hle).trans
  have he : (∫⁻ _ : Triples d, ENNReal.ofReal c) = ENNReal.ofReal c := by simp
  rw [← he]
  apply lintegral_mono
  intro a
  dsimp only
  obtain ⟨hint,hb'⟩ := hb (residuals hd a) (residuals_bound hd a)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (hn _))]
  exact ENNReal.ofReal_le_ofReal hb'


theorem from_effective (hd : 100000000 ≤ d) (hi : head (some i))
    {p : Ambient d → ℝ} {g : HeadPoint → ℝ}
    (hp : Measurable p) (hg : Measurable g) (hgn : ∀ z, 0 ≤ g z)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ g (headCoords hd ξ))
    (hb : ∀ δ : HeadIndex → ℝ, (∀ j, |δ j| ≤ 0.00025) →
      Integrable (fun z => productTest (effective hd hi δ) z * g z) ∧
      (∫ z, productTest (effective hd hi δ) z * g z) ≤ c) :
    insertSize hd i p ≤ ENNReal.ofReal c := by
  let a := ownIndex hd hi
  refine from_head hd hi (g := fun z => productTest (priorMask a) z * g z) hp
    ((productTest_measurable (priorMask_measurable a)).mul hg)
    (fun z => mul_nonneg (productTest_nonneg (fun j x => (priorMask_bounds a j x).1) z)
      (hgn z)) ?_ ?_
  · intro ξ hξ
    have h : productTest (priorMask a) (headCoords hd ξ) = 1 :=
      Finset.prod_eq_one (fun j _ => priorMask_of_support hd hi hξ j)
    rw [h,one_mul]
    exact hle ξ hξ
  · intro δ hδ
    have h (z : HeadPoint) : joint hd hi δ z * (productTest (priorMask a) z * g z) =
        productTest (effective hd hi δ) z * g z := by
      unfold joint productTest effective
      rw [Finset.prod_mul_distrib,mul_assoc]
    simp_rw [h]
    exact hb δ hδ


theorem from_product (hd : 100000000 ≤ d) (hi : head (some i))
    {p : Ambient d → ℝ} {f : HeadIndex → ℝ → ℝ} {b : HeadIndex → ℝ}
    (hp : Measurable p)
    (hf : ∀ j, Measurable (f j)) (hfn : ∀ j x, 0 ≤ f j x)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ productTest f (headCoords hd ξ))
    (h : ∀ δ : HeadIndex → ℝ, (∀ j, |δ j| ≤ 0.00025) →
      ∀ j, AxisCost (effective hd hi δ j) (f j) (b j))
    (hb : ∏ j, b j ≤ c) :
    insertSize hd i p ≤ ENNReal.ofReal c := by
  refine from_effective hd hi hp (productTest_measurable hf)
    (productTest_nonneg hfn) hle ?_
  intro δ hδ
  have ha := AxisCost.product (effective_nonneg hd hi δ) hfn (h δ hδ)
  exact ⟨ha.1,ha.2.trans hb⟩


end Field
end StrictPolya
end
end

/-! ## Product tests for the individual squared fields -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}

variable {p : Ambient d → ℝ} {f : ℝ → ℝ} {c : ℝ}

def Tensor (hd : 100000000 ≤ d) (i : Step) (a : HeadIndex) (p : Ambient d → ℝ) (c : ℝ) : Prop :=
  ∃ (F : HeadIndex → ℝ → ℝ) (b : HeadIndex → ℝ),
    (∀ j, Measurable (F j)) ∧ (∀ j x, 0 ≤ F j x) ∧
    (∀ l ≠ a, ∀ x, F l x ≤ 1) ∧ (∀ l ≠ a, 0.7 ≤ b l) ∧
    (∀ ξ, p ξ ≤ productTest F (headCoords hd ξ)) ∧
    (∀ δ : HeadIndex → ℝ, (∀ j, |δ j| ≤ 0.00025) →
      ∀ j, AxisCost (effective hd (step_head hd i) δ j) (F j) (b j)) ∧
    (∏ j, b j) ≤ c

theorem tensor_gated (hd : 100000000 ≤ d) (i : Step)
    (a : HeadIndex) {p : Ambient d → ℝ} {f : ℝ → ℝ} {b : HeadIndex → ℝ}

    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hgate : ∀ ξ, p ξ ≠ 0 → 0 < gate (headEmbed hd a) ξ)
    (hle : ∀ ξ, p ξ ≤ f (ξ (headEmbed hd a)))
    (hb : ∀ δ : HeadIndex → ℝ, (∀ j, |δ j| ≤ 0.00025) →
      ∀ j, AxisCost (effective hd (step_head hd i) δ j) (gateTest a f j) (b j))
    (bl : ∀ l ≠ a, 0.7 ≤ b l) :
    Tensor hd i a p (∏ j, b j) := by
  have hn := gateTest_nonneg a hfn
  refine ⟨gateTest a f,b,gateTest_measurable a hf,hn,?_,bl,?_,hb,le_rfl⟩
  · intro l hl x
    unfold gateTest
    split
    · unfold centered indicator
      split <;> norm_num
    · exact le_rfl
  intro ξ
  by_cases h : p ξ = 0
  · exact h.trans_le (productTest_nonneg hn _)
  rw [gateTest_eq hd a f (hgate ξ h)]
  exact hle ξ


theorem tensor_current (hd : 100000000 ≤ d) (i : Step)
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hgate : ∀ ξ, p ξ ≠ 0 → 0 < gate (axis (step hd i)) ξ)
    (hle : ∀ ξ, p ξ ≤ f (ξ (axis (step hd i))))
    (hf' : AxisCost (ownDensity (step hd i)) f c) :
    Tensor hd i (stepHead i) p (0.7343^(i.val/2) * c) := by
  let a := stepHead i
  have ha : a = ownIndex hd (step_head hd i) := stepHead_own hd i
  have h' : headEmbed hd a = axis (step hd i) := stepHead_axis hd i
  rw [← h'] at hgate hle
  change Tensor hd i a p (0.7343^a.val * c)
  rw [← prod_firstCost a]
  refine tensor_gated hd i a hf hfn hgate hle ?_ ?_
  swap
  · intro l hl
    unfold firstCost before atAxis
    rw [ite_eq_right hl]; split <;> norm_num
  intro δ hδ
  apply firstCost_cases
  · intro j hj
    rw [gateTest,ite_eq_left hj]
    exact axisCost_centered hd _ hδ (hj.trans_eq ha)
      (Nat.lt_trans hj (stepHead_lt i))
  · rw [gateTest,ite_eq_right (lt_irrefl _),ite_eq_left rfl,ha,effective_own]
    exact hf'
  · intro j hj
    rw [gateTest,ite_eq_right (not_lt.mpr hj.le),ite_eq_right hj.ne']
    have h := axisCost_base hd (step_head hd i) hδ j
    rwa [axisBase_after d (ha.symm.trans_lt hj)] at h

theorem tensor_earlier (hd : 100000000 ≤ d) {j i : Step} (hji : stepHead j < stepHead i)
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hgate : ∀ ξ, p ξ ≠ 0 → 0 < gate (axis (step hd j)) ξ)
    (hle : ∀ ξ, p ξ ≤ f (ξ (axis (step hd j))))
    (hf' : ∀ e : ℝ, |e| ≤ 0.00025 → AxisCost (shiftedGauss 0.72 e) f c) :
    Tensor hd i (stepHead j) p
      (0.7343 ^ (j.val/2) * c * 0.7935 ^ (i.val/2-j.val/2-1) * 1.40) := by
  let a := stepHead j
  let b := stepHead i
  have hab : a < b := hji
  have hb : b = ownIndex hd (step_head hd i) := stepHead_own hd i
  have hb' : b.val < 50 := stepHead_lt i
  have h' : headEmbed hd a = axis (step hd j) := stepHead_axis hd j
  rw [← h'] at hgate hle
  change Tensor hd i a p (0.7343 ^ a.val * c * 0.7935 ^ (b.val-a.val-1) * 1.40)
  rw [← prod_doubleCost a b]
  refine tensor_gated hd i a hf hfn hgate hle ?_ ?_
  swap
  · intro l hl
    unfold doubleCost firstCost before atAxis between
    rw [ite_eq_right hl]
    split_ifs <;> norm_num1
    omega
  intro δ hδ
  apply doubleCost_cases hab
  · intro k hk
    rw [gateTest,ite_eq_left hk]
    exact axisCost_centered hd _ hδ ((hk.trans hab).trans_eq hb)
      (Nat.lt_trans hk (stepHead_lt j))
  · rw [gateTest,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    exact (hf' _ (hδ a)).smaller (effective_measurable hd _ _ _)
      (effective_nonneg hd _ _ _) (effective_axis_first hd _ _ (hab.trans_eq hb) (stepHead_lt j)) hf hfn
  · intro k hk hk'
    rw [gateTest,ite_eq_right (not_lt.mpr hk.le),ite_eq_right hk.ne']
    have h := axisCost_base hd (step_head hd i) hδ k
    rwa [axisBase_prior d (hk'.trans_eq hb),missProb,ite_eq_left (Nat.lt_trans hk' hb')] at h
  · rw [gateTest,ite_eq_right (not_lt.mpr hab.le),ite_eq_right hab.ne']
    have h := axisCost_base hd (step_head hd i) hδ b
    rwa [← hb,axisBase_own,ownMass,ite_eq_left hb'] at h
  · intro k hk
    have hk' := hab.trans hk
    rw [gateTest,ite_eq_right (not_lt.mpr hk'.le),ite_eq_right hk'.ne']
    have h := axisCost_base hd (step_head hd i) hδ k
    rwa [axisBase_after d (hb.symm.trans_lt hk)] at h


end Field
end StrictPolya
end
end

/-! ## Support and radial cost of a single signed entry -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}

theorem tensor_self (hd : 100000000 ≤ d) (i : Step) :
    Tensor hd i (stepHead i) (fun ξ => fieldEntry hd i i ξ ^ 2)
      (currentBudget (i.val/2)) := by
  let σ := Rows.sign (step hd i)
  let f (x : ℝ) := turnRate^2 * currentBand (σ*x)
  have hf : Measurable f := measurable_const.mul
    (currentBand_measurable.comp (measurable_const.mul measurable_id))
  refine tensor_current (p:=fun ξ => fieldEntry hd i i ξ ^ 2) hd i hf (fun x => mul_nonneg (sq_nonneg _) (currentBand_nonneg _))
    (field_gate_pos hd i i) (field_current_bound hd i) ?_
  rw [ownDensity_step]
  exact (currentBand_cost.signed (sign_abs (step hd i))).scale (sq_nonneg turnRate)

theorem tensor_before (hd : 100000000 ≤ d) {j i : Step} (hji : stepHead j < stepHead i) :
    Tensor hd i (stepHead j) (fun ξ => fieldEntry hd j i ξ ^ 2)
      (earlierBudget (j.val/2) (i.val/2)) := by
  rw [earlierBudget,ite_eq_left (show j.val/2 < i.val/2 from hji)]
  let σ := Rows.sign (step hd j)
  let f (x : ℝ) := turnRate^2 * earlierBand (σ*x)
  have hf : Measurable f := measurable_const.mul
    (earlierBand_measurable.comp (measurable_const.mul measurable_id))
  refine tensor_earlier (p:=fun ξ => fieldEntry hd j i ξ ^ 2) hd hji hf (fun x => mul_nonneg (sq_nonneg _) (earlierBand_nonneg _))
    (field_gate_pos hd j i) (field_earlier_bound hd hji) ?_
  intro e he
  have hσ : |σ| = 1 := sign_abs _
  have hσe : |σ*e| ≤ 0.00025 := by rw [abs_mul,hσ,one_mul]; exact he
  exact ((earlierBand_cost hσe).shifted_signed hσ).scale (sq_nonneg turnRate)


theorem tensor_entry (hd : 100000000 ≤ d) (j i : Step) (h : stepHead j < stepHead i ∨ j = i) :
    Tensor hd i (stepHead j) (fun ξ => fieldEntry hd j i ξ ^ 2) (oneFieldBudget j i) := by
  rcases h with h|rfl
  · rw [oneFieldBudget,ite_eq_right (show j ≠ i from fun e => h.ne (congrArg stepHead e)),zero_add]
    exact tensor_before hd h
  · simp only [oneFieldBudget,ite_true,earlierBudget,lt_self_iff_false,ite_false,add_zero]
    exact tensor_self hd _

theorem active_bound (hd : 100000000 ≤ d) {ξ : Ambient d} (h : fieldEntry hd j i ξ ≠ 0) :
    |ξ (axis (step hd j))| ≤ 1 := by
  rw [← abs_signedCoord]
  have hn := sq_pos_of_ne_zero h
  rcases field_order hd h with he|rfl
  · have ht := hn.trans_le (field_earlier_bound hd he ξ)
    unfold earlierBand indicator at ht
    split at ht
    next h' => exact abs_le.mpr ⟨by linarith [h'.1],by linarith [h'.2]⟩
    · simp at ht
  · have ht := hn.trans_le (field_current_bound hd _ ξ)
    unfold currentBand indicator at ht
    split at ht
    next h' => exact abs_le.mpr ⟨by linarith [h'.1],by linarith [h'.2]⟩
    · simp at ht

theorem entry_insert (hd : 100000000 ≤ d) (j i : Step) :
    insertSize hd (step hd i) (fun ξ => fieldEntry hd j i ξ ^ 2) ≤ ENNReal.ofReal (oneFieldBudget j i) := by
  by_cases h : stepHead j < stepHead i ∨ j = i
  · obtain ⟨F,b,hm,hp,-,-,hle,hb,hc⟩ := tensor_entry hd j i h
    exact from_product hd (step_head hd i) ((fieldEntry_measurable hd j i).pow_const _)
      hm hp (fun ξ _ => hle ξ) hb hc
  have hz (ξ : Ambient d) : fieldEntry hd j i ξ = 0 :=
    by_contra fun hn => h (field_order hd hn)
  simp [insertSize,hz]

end Field
end StrictPolya
end
end
