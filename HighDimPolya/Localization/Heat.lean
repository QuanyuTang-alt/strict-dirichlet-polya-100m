/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Localization.Lift
import Mathlib.Tactic

/-! # Smooth heat cutoffs and partial Fourier transforms -/

/-! ## The heat-position decomposition and its L¹ remainder

The heat average is the free Gaussian convolution of the indicator.
All statements apply to measurable finite-volume sets, including unbounded
ones. The smooth scalar cutoff is fixed once and for all.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical ContDiff
set_option backward.isDefEq.respectTransparency false

def positionHeatAverage {d : ℕ} (Ω : Set (Ambient d)) (t : ℝ) (x : Ambient d) : ℝ :=
  ∫ y in Ω,freeHeatKernel d t (x-y)

lemma integrable_freeHeatKernel_sub_right (d : ℕ) {t : ℝ} (ht : 0<t)
    (y : Ambient d) :
    Integrable (fun x : Ambient d => freeHeatKernel d t (x-y)) := by
  exact (integrable_freeHeatKernel_sub d ht y).congr
    (Filter.Eventually.of_forall fun x => by
      change freeHeatKernel d t (y-x)=freeHeatKernel d t (x-y)
      rw [← freeHeatKernel_neg d t (y-x),neg_sub])

lemma integral_freeHeatKernel_sub_right (d : ℕ) {t : ℝ} (ht : 0<t)
    (y : Ambient d) :
    (∫ x : Ambient d,freeHeatKernel d t (x-y))=1 := by
  have he : (fun x : Ambient d => freeHeatKernel d t (x-y))=
      fun x => freeHeatKernel d t (y-x) := by
    funext x
    rw [← freeHeatKernel_neg d t (x-y),neg_sub]
  rw [he,integral_freeHeatKernel_sub d ht]

lemma heatPositionPair_integrable {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) {t : ℝ} (ht : 0<t) :
    Integrable (fun z : Ambient d × Ambient d => freeHeatKernel d t (z.1-z.2))
      (volume.prod (volume.restrict Ω)) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  apply (integrable_prod_iff' (by
    apply Continuous.aestronglyMeasurable
    unfold freeHeatKernel
    fun_prop)).mpr
  refine ⟨Filter.Eventually.of_forall (integrable_freeHeatKernel_sub_right d ht),?_⟩
  simpa only [Real.norm_of_nonneg (freeHeatKernel_pos d ht _).le,
    integral_freeHeatKernel_sub_right d ht] using
    (integrable_const (1:ℝ) : Integrable (fun _ : Ambient d => (1:ℝ))
      (volume.restrict Ω))

lemma positionHeatAverage_integrable {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) {t : ℝ} (ht : 0<t) :
    Integrable (positionHeatAverage Ω t) :=
  (heatPositionPair_integrable hf ht).integral_prod_left

lemma positionHeatAverage_integral {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) {t : ℝ} (ht : 0<t) :
    (∫ x,positionHeatAverage Ω t x)=realVolume Ω := by
  change (∫ x,∫ y in Ω,freeHeatKernel d t (x-y))=_
  rw [integral_integral_swap (heatPositionPair_integrable hf ht)]
  simp only [integral_freeHeatKernel_sub_right d ht]
  simp [realVolume,domainVolume,Measure.real]

lemma positionHeatAverage_mem_Icc {d : ℕ} (Ω : Set (Ambient d))
    {t : ℝ} (ht : 0<t) (x : Ambient d) :
    positionHeatAverage Ω t x∈Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun y => (freeHeatKernel_pos d ht _).le),?_⟩
  have hle := setIntegral_le_integral (s := Ω) (integrable_freeHeatKernel_sub d ht x)
    (Filter.Eventually.of_forall fun y => (freeHeatKernel_pos d ht _).le)
  simpa only [positionHeatAverage,integral_freeHeatKernel_sub d ht x] using hle

lemma positionHeatAverage_continuous {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) {t : ℝ} (ht : 0<t) :
    Continuous (positionHeatAverage Ω t) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  apply continuous_of_dominated (bound := fun _ : Ambient d =>
    (4*Real.pi*t)^(-(d:ℝ)/2))
  · intro x
    apply Continuous.aestronglyMeasurable
    unfold freeHeatKernel
    fun_prop
  · intro x
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (freeHeatKernel_pos d ht _).le]
      unfold freeHeatKernel
      have he : Real.exp (-‖x-y‖^2/(4*t))≤1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he
        (Real.rpow_pos_of_pos (by positivity : 0<4*Real.pi*t) _).le
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun y => by
      unfold freeHeatKernel
      fun_prop

lemma domainIndicator_integrable {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    Integrable (Ω.indicator (fun _ => (1:ℝ))) :=
  (integrable_indicator_iff hs).mpr (integrableOn_const hf.ne)

lemma domainIndicator_heat_abs {d : ℕ} {Ω : Set (Ambient d)}
    {t : ℝ} (ht : 0<t) (x : Ambient d) :
    |Ω.indicator (fun _ => (1:ℝ)) x-positionHeatAverage Ω t x|=
      Ω.indicator (fun x => 1-positionHeatAverage Ω t x) x+
        Ωᶜ.indicator (positionHeatAverage Ω t) x := by
  have hh := positionHeatAverage_mem_Icc Ω ht x
  by_cases hx : x∈Ω
  · simp only [indicator_of_mem hx,indicator_of_notMem (show x∉Ωᶜ from fun h => h hx),
      add_zero,abs_of_nonneg (sub_nonneg.mpr hh.2)]
  · simp only [indicator_of_notMem hx,zero_sub,abs_neg,
      abs_of_nonneg hh.1,indicator_of_mem (mem_compl hx),zero_add]

/-- The exact L¹ heat loss, with the real free heat content retained. -/
theorem domainIndicator_heat_L1 {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) {t : ℝ} (ht : 0<t) :
    (∫ x,|Ω.indicator (fun _ => (1:ℝ)) x-positionHeatAverage Ω t x|)=
      2*(realVolume Ω-freeHeatContent Ω t) := by
  let h := positionHeatAverage Ω t
  have hi := positionHeatAverage_integrable hf ht
  have hOne : IntegrableOn (fun _ : Ambient d => (1:ℝ)) Ω :=
    integrableOn_const hf.ne
  have h₁ : Integrable (Ω.indicator (fun x => 1-positionHeatAverage Ω t x)) := by
    have hh := (hOne.sub hi.integrableOn).integrable_indicator hs
    have he : ((fun _ : Ambient d => (1:ℝ))-positionHeatAverage Ω t)=
        (fun x => 1-positionHeatAverage Ω t x) := rfl
    rw [he] at hh
    exact hh
  have h₂ := hi.integrableOn.integrable_indicator hs.compl
  simp_rw [domainIndicator_heat_abs ht]
  rw [integral_add h₁ h₂,integral_indicator hs,integral_indicator hs.compl,
    integral_sub hOne hi.integrableOn]
  have htotal := integral_add_compl hs hi
  rw [positionHeatAverage_integral hf ht] at htotal
  have hmass : (∫ _x : Ambient d in Ω,(1:ℝ))=realVolume Ω := by
    simp [realVolume,domainVolume,Measure.real]
  change (∫ _x : Ambient d in Ω,(1:ℝ)) - freeHeatContent Ω t+
    (∫ x in Ωᶜ,positionHeatAverage Ω t x)=_
  rw [hmass]
  change freeHeatContent Ω t+(∫ x in Ωᶜ,positionHeatAverage Ω t x)=realVolume Ω at htotal
  linarith only [htotal]

def heatPositionCutoff (s : ℝ) : ℝ := Real.smoothTransition (2*s-1/2)

lemma heatPositionCutoff_mem_Icc (s : ℝ) : heatPositionCutoff s∈Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma heatPositionCutoff_zero {s : ℝ} (hs : s≤1/4) : heatPositionCutoff s=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma heatPositionCutoff_one {s : ℝ} (hs : 3/4 ≤ s) : heatPositionCutoff s=1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma heatPositionCutoff_contDiff : ContDiff ℝ ∞ heatPositionCutoff := by
  unfold heatPositionCutoff
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

lemma heatPositionCutoff_le {s : ℝ} (hs : 0 ≤ s) : heatPositionCutoff s≤4*s := by
  by_cases h : s≤1/4
  · rw [heatPositionCutoff_zero h]
    positivity
  · have hh := (heatPositionCutoff_mem_Icc s).2
    linarith

def smoothHeatPosition {d : ℕ} (Ω : Set (Ambient d)) (x : Ambient d) : ℝ :=
  heatPositionCutoff (positionHeatAverage Ω (1/4) x)

def roughHeatPosition {d : ℕ} (Ω : Set (Ambient d)) (x : Ambient d) : ℝ :=
  Ω.indicator (fun _ => (1:ℝ)) x-smoothHeatPosition Ω x

lemma smoothHeatPosition_integrable {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) : Integrable (smoothHeatPosition Ω) := by
  apply ((positionHeatAverage_integrable hf (by norm_num : (0:ℝ)<1/4)).const_mul 4).mono'
    (heatPositionCutoff_contDiff.continuous.comp (positionHeatAverage_continuous hf
      (by norm_num : (0:ℝ)<1/4))).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    change ‖heatPositionCutoff (positionHeatAverage Ω (1/4) x)‖≤_
    rw [Real.norm_of_nonneg (heatPositionCutoff_mem_Icc _).1]
    exact heatPositionCutoff_le (positionHeatAverage_mem_Icc Ω (by norm_num) x).1

lemma roughHeatPosition_integrable {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    Integrable (roughHeatPosition Ω) :=
  (domainIndicator_integrable hs hf).sub (smoothHeatPosition_integrable hf)

lemma roughHeatPosition_abs_le {d : ℕ} (Ω : Set (Ambient d)) (x : Ambient d) :
    |roughHeatPosition Ω x|≤4*
      |Ω.indicator (fun _ => (1:ℝ)) x-positionHeatAverage Ω (1/4) x| := by
  have hh := positionHeatAverage_mem_Icc Ω (by norm_num : (0:ℝ)<1/4) x
  have hG := heatPositionCutoff_mem_Icc (positionHeatAverage Ω (1/4) x)
  unfold roughHeatPosition smoothHeatPosition
  by_cases hx : x∈Ω
  · rw [indicator_of_mem hx,abs_of_nonneg (sub_nonneg.mpr hG.2),
      abs_of_nonneg (sub_nonneg.mpr hh.2)]
    by_cases h : 3/4≤positionHeatAverage Ω (1/4) x
    · rw [heatPositionCutoff_one h]
      nlinarith only [hh.2]
    · linarith only [hG.1,h]
  · rw [indicator_of_notMem hx,zero_sub,zero_sub,abs_neg,abs_neg,
      abs_of_nonneg hG.1,abs_of_nonneg hh.1]
    exact heatPositionCutoff_le hh.1

/-- L¹ bound for the remainder of the smoothed heat cutoff. -/
theorem roughHeatPosition_L1_le {d : ℕ} (hd : 0<d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    (∫ x,|roughHeatPosition Ω x|)≤8*realVolume Ω*heatDeficit Ω ((d:ℝ)/2) := by
  have hi := (domainIndicator_integrable hs hf).sub
    (positionHeatAverage_integrable hf (by norm_num : (0:ℝ)<1/4))
  have hh := integral_mono (roughHeatPosition_integrable hs hf).abs (hi.abs.const_mul 4)
    (roughHeatPosition_abs_le Ω)
  rw [integral_const_mul] at hh
  simp only [Pi.sub_apply] at hh
  rw [domainIndicator_heat_L1 hs hf (by norm_num)] at hh
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hV := realVolume_pos hp hf
  have ht : (d:ℝ)/(8*((d:ℝ)/2))=(1/4:ℝ) := by field_simp; ring
  exact hh.trans_eq (by unfold heatDeficit; rw [ht]; field_simp; ring)

end HighDimPolya

end
end

/-! ## Differential of the quarter-time heat convolution

Exponential tilting is an exact translated Gaussian. It supplies a uniform
directional first moment without estimating the full radial first moment.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real ENNReal InnerProductSpace Classical ContDiff
set_option backward.isDefEq.respectTransparency false

lemma freeHeatKernel_quarter {d : ℕ} (x : Ambient d) :
    freeHeatKernel d (1/4) x=Real.pi^(-(d:ℝ)/2)*Real.exp (-‖x‖^2) := by
  unfold freeHeatKernel
  congr 1 <;> norm_num; ring_nf

lemma quarterHeat_tilt {d : ℕ} (v x : Ambient d) :
    freeHeatKernel d (1/4) x*Real.exp (⟪v,x⟫_ℝ)=
      Real.exp (‖v‖^2/4)*freeHeatKernel d (1/4) (x-(1/2:ℝ) • v) := by
  simp only [freeHeatKernel_quarter]
  rw [mul_assoc,← Real.exp_add,mul_left_comm,← Real.exp_add]
  congr 2
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg (by norm_num),
    mul_pow,real_inner_comm x v]
  ring

lemma quarterHeat_tilt_integrable {d : ℕ} (v : Ambient d) :
    Integrable (fun x => freeHeatKernel d (1/4) x*Real.exp (⟪v,x⟫_ℝ)) := by
  simpa only [quarterHeat_tilt] using
    (integrable_freeHeatKernel_sub_right d (by norm_num : (0:ℝ)<1/4)
      ((1/2:ℝ) • v)).const_mul (Real.exp (‖v‖^2/4))

lemma quarterHeat_tilt_integral {d : ℕ} (v : Ambient d) :
    (∫ x,freeHeatKernel d (1/4) x*Real.exp (⟪v,x⟫_ℝ))=
      Real.exp (‖v‖^2/4) := by
  simp only [quarterHeat_tilt,integral_const_mul,
    integral_freeHeatKernel_sub_right d (by norm_num : (0:ℝ)<1/4),mul_one]

lemma abs_le_exp_add_exp_neg (s : ℝ) : |s|≤Real.exp s+Real.exp (-s) := by
  by_cases h : 0 ≤ s
  · rw [abs_of_nonneg h]
    linarith only [Real.add_one_le_exp s,(Real.exp_pos (-s)).le]
  · rw [abs_of_neg (lt_of_not_ge h)]
    linarith only [Real.add_one_le_exp (-s),(Real.exp_pos s).le]

lemma quarterHeat_directional_integrable {d : ℕ} (v : Ambient d) :
    Integrable (fun x => freeHeatKernel d (1/4) x*|⟪v,x⟫_ℝ|) := by
  apply ((quarterHeat_tilt_integrable v).add (quarterHeat_tilt_integrable (-v))).mono'
    (by unfold freeHeatKernel; fun_prop)
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg
      (freeHeatKernel_pos d (by norm_num : (0:ℝ)<1/4) x).le (abs_nonneg _))]
    simp only [Pi.add_apply,inner_neg_left]
    exact (mul_le_mul_of_nonneg_left (abs_le_exp_add_exp_neg ⟪v,x⟫_ℝ)
      (freeHeatKernel_pos d (by norm_num : (0:ℝ)<1/4) x).le).trans_eq (by ring)

lemma quarterHeat_directional_integral_le {d : ℕ} (v : Ambient d) :
    (∫ x,freeHeatKernel d (1/4) x*|⟪v,x⟫_ℝ|)≤2*Real.exp (‖v‖^2/4) := by
  have hh := integral_mono (quarterHeat_directional_integrable v)
    ((quarterHeat_tilt_integrable v).add (quarterHeat_tilt_integrable (-v)))
    (fun x => by
      simp only [Pi.add_apply,inner_neg_left]
      exact (mul_le_mul_of_nonneg_left (abs_le_exp_add_exp_neg ⟪v,x⟫_ℝ)
        (freeHeatKernel_pos d (by norm_num : (0:ℝ)<1/4) x).le).trans_eq (by ring))
  simp only [Pi.add_apply] at hh
  rw [integral_add (quarterHeat_tilt_integrable v) (quarterHeat_tilt_integrable (-v)),
    quarterHeat_tilt_integral v,quarterHeat_tilt_integral (-v),norm_neg] at hh
  exact hh.trans_eq (by ring)

def quarterHeatDifferential {d : ℕ} (x : Ambient d) : Ambient d →L[ℝ] ℝ :=
  (-2*freeHeatKernel d (1/4) x) • innerSL ℝ x

lemma quarterHeatDifferential_apply {d : ℕ} (x v : Ambient d) :
    quarterHeatDifferential x v=(-2*freeHeatKernel d (1/4) x)*⟪x,v⟫_ℝ := by
  simp [quarterHeatDifferential]

lemma freeHeatKernel_quarter_hasFDerivAt {d : ℕ} (x : Ambient d) :
    HasFDerivAt (freeHeatKernel d (1/4)) (quarterHeatDifferential x) x := by
  have hh := ((hasFDerivAt_id x).norm_sq.neg.exp).const_mul (Real.pi^(-(d:ℝ)/2))
  convert! hh using 1
  · funext y
    exact freeHeatKernel_quarter y
  · ext v
    simp only [quarterHeatDifferential,smul_apply,smul_eq_mul,
      innerSL_apply_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      neg_apply,Pi.neg_apply,id_eq,freeHeatKernel_quarter]
    ring

lemma quarterHeatDifferential_continuous {d : ℕ} :
    Continuous (quarterHeatDifferential : Ambient d → Ambient d →L[ℝ] ℝ) := by
  unfold quarterHeatDifferential freeHeatKernel
  fun_prop

lemma radius_exp_neg_sq_le_one {r : ℝ} (_hr : 0≤r) : r*Real.exp (-r^2)≤1 := by
  have he : r≤Real.exp (r^2) := by
    nlinarith only [Real.add_one_le_exp (r^2),sq_nonneg (r-1/2)]
  have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (-r^2)).le
  rw [← Real.exp_add,show r^2+-r^2=0 by ring,Real.exp_zero] at hh
  exact hh

lemma quarterHeatDifferential_norm_le {d : ℕ} (x : Ambient d) :
    ‖quarterHeatDifferential x‖≤2*Real.pi^(-(d:ℝ)/2) := by
  rw [quarterHeatDifferential,norm_smul,innerSL_apply_norm,Real.norm_eq_abs,
    abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (freeHeatKernel_pos d (by norm_num : (0:ℝ)<1/4) x),
    freeHeatKernel_quarter]
  have hh := mul_le_mul_of_nonneg_left (radius_exp_neg_sq_le_one (norm_nonneg x))
    (show 0≤2*Real.pi^(-(d:ℝ)/2) by positivity)
  exact (by ring : 2*(Real.pi^(-(d:ℝ)/2)*Real.exp (-‖x‖^2))*‖x‖=
    (2*Real.pi^(-(d:ℝ)/2))*(‖x‖*Real.exp (-‖x‖^2))).le.trans
      (hh.trans_eq (by ring))

lemma quarterHeatDifferential_sub_integrable {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) (x : Ambient d) :
    Integrable (fun y => quarterHeatDifferential (x-y)) (volume.restrict Ω) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  exact Integrable.of_bound (quarterHeatDifferential_continuous.comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable
    (2*Real.pi^(-(d:ℝ)/2))
    (Filter.Eventually.of_forall fun y => quarterHeatDifferential_norm_le (x-y))

/-- The derivative is the integral of the Gaussian differential.
Finite volume suffices for dominated differentiation; boundedness of Ω is
not used. The norm constant for this domination may depend on dimension. -/
theorem positionHeatAverage_quarter_hasFDerivAt {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) (x : Ambient d) :
    HasFDerivAt (positionHeatAverage Ω (1/4))
      (∫ y in Ω,quarterHeatDifferential (x-y)) x := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    (bound := fun _ => 2*Real.pi^(-(d:ℝ)/2)) (F' := fun x y => quarterHeatDifferential (x-y))
    (by simp)
  · exact Filter.Eventually.of_forall fun x => by
      unfold freeHeatKernel
      fun_prop
  · exact (integrable_freeHeatKernel_sub d (by norm_num : (0:ℝ)<1/4) x).integrableOn
  · exact (quarterHeatDifferential_sub_integrable hf x).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y x _ => quarterHeatDifferential_norm_le (x-y)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun y x _ => by
      convert! (freeHeatKernel_quarter_hasFDerivAt (x-y)).comp x
        ((hasFDerivAt_id x).sub_const y) using 1

lemma positionHeatAverage_quarter_fderiv {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) (x : Ambient d) :
    fderiv ℝ (positionHeatAverage Ω (1/4)) x=
      ∫ y in Ω,quarterHeatDifferential (x-y) :=
  (positionHeatAverage_quarter_hasFDerivAt hf x).fderiv

lemma positionHeatAverage_quarter_fderiv_continuous {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) :
    Continuous (fderiv ℝ (positionHeatAverage Ω (1/4))) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have he : fderiv ℝ (positionHeatAverage Ω (1/4))=
      (fun x => ∫ y in Ω,quarterHeatDifferential (x-y)) := by
    funext x
    exact positionHeatAverage_quarter_fderiv hf x
  rw [he]
  apply continuous_of_dominated (bound := fun _ => 2*Real.pi^(-(d:ℝ)/2))
  · intro x
    exact (quarterHeatDifferential_sub_integrable hf x).aestronglyMeasurable
  · exact fun x => Filter.Eventually.of_forall fun y =>
      quarterHeatDifferential_norm_le (x-y)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun y =>
      quarterHeatDifferential_continuous.comp (continuous_id.sub continuous_const)

/-- The operator norm bound is independent of dimension and of the domain.
Only the domination used to interchange differentiation and integration
depends on dimension; the final norm uses the exact tilted Gaussian mass. -/
theorem positionHeatAverage_quarter_fderiv_norm_le {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) (x : Ambient d) :
    ‖fderiv ℝ (positionHeatAverage Ω (1/4)) x‖≤4*Real.exp (1/4) := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  rw [positionHeatAverage_quarter_fderiv hf x,
    ContinuousLinearMap.integral_apply (quarterHeatDifferential_sub_integrable hf x) v]
  have hn (y : Ambient d) : ‖quarterHeatDifferential (x-y) v‖=
      2*(freeHeatKernel d (1/4) (x-y)*|⟪v,x-y⟫_ℝ|) := by
    rw [quarterHeatDifferential_apply,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (freeHeatKernel_pos d (by norm_num : (0:ℝ)<1/4) _),
      real_inner_comm (x-y) v]
    ring
  let f := fun y => freeHeatKernel d (1/4) (x-y)*|⟪v,x-y⟫_ℝ|
  have hi : Integrable f := by
    exact (integrable_comp_sub_left (μ := volume)
      (fun y => freeHeatKernel d (1/4) y*|⟪v,y⟫_ℝ|) x).mpr
        (quarterHeat_directional_integrable v)
  have hh : (∫ y in Ω,f y)≤2*Real.exp (1/4) := by
    have hh := setIntegral_le_integral (s := Ω) hi (Filter.Eventually.of_forall
      fun y => mul_nonneg (freeHeatKernel_pos d (by norm_num : (0:ℝ)<1/4) _).le
        (abs_nonneg _))
    have ht := quarterHeat_directional_integral_le v
    rw [hv,one_pow] at ht
    have he : (∫ y,f y)=(∫ y,freeHeatKernel d (1/4) y*|⟪v,y⟫_ℝ|) := by
      exact integral_sub_left_eq_self
        (fun y => freeHeatKernel d (1/4) y*|⟪v,y⟫_ℝ|) volume x
    exact hh.trans (he.le.trans ht)
  apply (norm_integral_le_integral_norm _).trans
  simp only [hn,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

end HighDimPolya

end
end

/-! ## Paths for the primary main bands

The active coordinate follows the first J coordinates. Each flat split
uses the two cuts at c − ρ and c + ρ with δ = ρ/8.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false

def primaryRayLow (ρ x : ℝ) : ℝ :=
  flatSplitLow (3/40-ρ) (ρ/8) x

def primaryRayHigh (ρ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  flatSplitHigh (3/40+(k:ℝ)-ρ) (ρ/8) x*
    flatSplitHigh (3/40+(k:ℝ)+ρ) (ρ/8) x

def primaryPreviousWeight (J : ℕ) (ρ : ℝ) (u : Ambient (J+1)) : ℝ :=
  ∏ i : Fin J,primaryRayLow ρ (u i.castSucc)*primaryRayLow ρ (-u i.castSucc)

def primaryMainWeight (J m : ℕ) (ρ σ : ℝ) (u : Ambient (J+1)) : ℝ :=
  primaryPreviousWeight J ρ u*
    (if σ=1 then 1 else primaryRayLow ρ (u (Fin.last J)))*
    (∏ k ∈ Finset.range (m+1),primaryRayHigh ρ k (σ*u (Fin.last J)))*
    flatSplitLow (3/40+((m+1:ℕ):ℝ)-ρ) (ρ/8) (σ*u (Fin.last J))

lemma primaryRayLow_bounds (ρ x : ℝ) :
    0≤primaryRayLow ρ x ∧ primaryRayLow ρ x≤1 := flatSplitLow_bounds _ _ _

lemma primaryRayHigh_bounds (ρ : ℝ) (k : ℕ) (x : ℝ) :
    0≤primaryRayHigh ρ k x ∧ primaryRayHigh ρ k x≤1 := by
  unfold primaryRayHigh
  have h := flatSplitHigh_bounds (3/40+(k:ℝ)-ρ) (ρ/8) x
  have h' := flatSplitHigh_bounds (3/40+(k:ℝ)+ρ) (ρ/8) x
  exact ⟨mul_nonneg h.1 h'.1,(mul_le_mul h.2 h'.2 h'.1 (by norm_num)).trans_eq (by ring)⟩

lemma primaryPreviousWeight_bounds (J : ℕ) (ρ : ℝ) (u : Ambient (J+1)) :
    0≤primaryPreviousWeight J ρ u ∧ primaryPreviousWeight J ρ u≤1 := by
  have hf (i : Fin J) : 0≤primaryRayLow ρ (u i.castSucc)*primaryRayLow ρ (-u i.castSucc) ∧
      primaryRayLow ρ (u i.castSucc)*primaryRayLow ρ (-u i.castSucc)≤1 := by
    have h := primaryRayLow_bounds ρ (u i.castSucc)
    have h' := primaryRayLow_bounds ρ (-u i.castSucc)
    exact ⟨mul_nonneg h.1 h'.1,(mul_le_mul h.2 h'.2 h'.1 (by norm_num)).trans_eq (by ring)⟩
  exact ⟨Finset.prod_nonneg (fun i _ => (hf i).1),
    Finset.prod_le_one₀ (fun i _ => (hf i).1) (fun i _ => (hf i).2)⟩

lemma primaryMainWeight_bounds (J m : ℕ) (ρ σ : ℝ) (u : Ambient (J+1)) :
    0≤primaryMainWeight J m ρ σ u ∧ primaryMainWeight J m ρ σ u≤1 := by
  have hprev := primaryPreviousWeight_bounds J ρ u
  have hneg : 0≤(if σ=1 then 1 else primaryRayLow ρ (u (Fin.last J))) ∧
      (if σ=1 then 1 else primaryRayLow ρ (u (Fin.last J)))≤1 := by
    split
    · norm_num
    · exact primaryRayLow_bounds _ _
  have hprod : 0≤∏ k ∈ Finset.range (m+1),primaryRayHigh ρ k (σ*u (Fin.last J)) ∧
      (∏ k ∈ Finset.range (m+1),primaryRayHigh ρ k (σ*u (Fin.last J)))≤1 :=
    ⟨Finset.prod_nonneg (fun k _ => (primaryRayHigh_bounds ρ k _).1),
      Finset.prod_le_one₀ (fun k _ => (primaryRayHigh_bounds ρ k _).1)
        (fun k _ => (primaryRayHigh_bounds ρ k _).2)⟩
  have hlo := flatSplitLow_bounds (3/40+((m+1:ℕ):ℝ)-ρ) (ρ/8) (σ*u (Fin.last J))
  dsimp only [primaryMainWeight]
  constructor
  · exact mul_nonneg (mul_nonneg (mul_nonneg hprev.1 hneg.1) hprod.1) hlo.1
  · calc
      _ ≤ ((1:ℝ)*1)*1*1 :=
        mul_le_mul (mul_le_mul (mul_le_mul hprev.2 hneg.2 hneg.1 (by norm_num))
          hprod.2 hprod.1 (by norm_num)) hlo.2 hlo.1 (by norm_num)
      _ = 1 := by ring

@[fun_prop] lemma contDiff_primaryRayLow (ρ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (primaryRayLow ρ) := contDiff_flatSplitLow _ _

@[fun_prop] lemma contDiff_primaryRayHigh (ρ : ℝ) (k : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (primaryRayHigh ρ k) := by
  unfold primaryRayHigh
  fun_prop

@[fun_prop] lemma contDiff_primaryPreviousWeight (J : ℕ) (ρ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (primaryPreviousWeight J ρ) := by
  unfold primaryPreviousWeight
  fun_prop

@[fun_prop] lemma contDiff_primaryMainWeight (J m : ℕ) (ρ σ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (primaryMainWeight J m ρ σ) := by
  unfold primaryMainWeight
  split <;> fun_prop

/-- The support of the product path. Each preceding coordinate
has passed both signed low rays. -/
theorem primaryMainWeight_support {J m : ℕ} {ρ σ : ℝ} (hρ : 0<ρ)
    {u : Ambient (J+1)} (hb : primaryMainWeight J m ρ σ u≠0) :
    (∀ i : Fin J,|u i.castSucc|<3/40-ρ+ρ/8) ∧
      3/40+(m:ℝ)+ρ-ρ/8<σ*u (Fin.last J) ∧
      σ*u (Fin.last J)<3/40+((m+1:ℕ):ℝ)-ρ+ρ/8 := by
  have hδ : 0<ρ/8 := by positivity
  have hprev : primaryPreviousWeight J ρ u≠0 := by
    intro hz
    simp [primaryMainWeight,hz] at hb
  have hprod : (∏ k ∈ Finset.range (m+1),primaryRayHigh ρ k (σ*u (Fin.last J)))≠0 := by
    intro hz
    simp [primaryMainWeight,hz] at hb
  have hlo : flatSplitLow (3/40+((m+1:ℕ):ℝ)-ρ) (ρ/8) (σ*u (Fin.last J))≠0 := by
    exact (mul_ne_zero_iff.mp hb).2
  have hhigh := Finset.prod_ne_zero_iff.mp hprod m (by simp)
  have hhi := flatSplitHigh_support hδ (mul_ne_zero_iff.mp hhigh).2
  refine ⟨?_,by dsimp only at hhi; linarith,hlo |> flatSplitLow_support hδ⟩
  intro i
  have hi := Finset.prod_ne_zero_iff.mp hprev i (Finset.mem_univ _)
  have hi1 := flatSplitLow_support hδ (mul_ne_zero_iff.mp hi).1
  have hi2 := flatSplitLow_support hδ (mul_ne_zero_iff.mp hi).2
  exact abs_lt.mpr ⟨by linarith only [hi2],by linarith only [hi1]⟩

/-- This supplies the support premise of the already proved genuine
primary-frequency mass estimates; there is no assumed cutoff support. -/
theorem primaryMainWeight_mem_band {J m : ℕ} {ρ σ : ℝ}
    (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {u : Ambient (J+1)} (hb : primaryMainWeight J m ρ σ u≠0) :
    u∈primaryBandBox J m σ 0 := by
  have hs := primaryMainWeight_support hρ hb
  have hactive : (m:ℝ)+1/40≤σ*u (Fin.last J) ∧
      σ*u (Fin.last J)≤(m:ℝ)+11/10 := by
    push_cast at hs
    constructor <;> linarith only [hs.2.1,hs.2.2,hρ,hρ']
  have hpre (i : Fin J) : -(1/10:ℝ)≤u i.castSucc ∧ u i.castSucc≤1/10 := by
    have hh := abs_lt.mp (hs.1 i)
    constructor <;> linarith only [hh.1,hh.2,hρ]
  constructor <;> intro i
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rcases hσ with rfl | rfl <;>
        norm_num [primaryBandLower] <;> linarith [hactive.1,hactive.2]
    · have hj : j.val≠J := by omega
      simpa [primaryBandLower,hj] using (hpre j).1
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rcases hσ with rfl | rfl <;>
        norm_num [primaryBandUpper] <;> linarith [hactive.1,hactive.2]
    · have hj : j.val≠J := by omega
      simpa [primaryBandUpper,hj] using (hpre j).2

def primaryAmbientMainWeight {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (m : ℕ) (ρ σ : ℝ) (ξ : Ambient (n+((J+1)+K))) : ℝ :=
  primaryMainWeight J m ρ σ (primarySupportFrame e he ξ).1.2

@[fun_prop] theorem contDiff_primaryAmbientMainWeight {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (m : ℕ) (ρ σ : ℝ) {s : ℕ∞} :
    ContDiff ℝ s (primaryAmbientMainWeight e he m ρ σ) := by
  unfold primaryAmbientMainWeight
  fun_prop

theorem primaryAmbientMainWeight_support {n J K m : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {ξ : Ambient (n+((J+1)+K))} (hb : primaryAmbientMainWeight e he m ρ σ ξ≠0) :
    (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ 0 :=
  primaryMainWeight_mem_band hρ hρ' hσ hb

end HighDimPolya

end
end

/-! ## A proved uniform derivative constant for the flat paths

The constant is obtained from the fixed smooth transition, never from a
presumed estimate on a primary weight. Product differentiation then
counts the cutoff factors.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set Filter
open scoped Topology Real Classical NNReal
set_option backward.isDefEq.respectTransparency false

theorem exists_flatTransitionDerivativeBound :
    ∃ C : ℝ≥0,∀ x : ℝ,‖deriv Real.smoothTransition x‖≤C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨⟨max C 0,le_max_right _ _⟩,fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [he.deriv_eq,deriv_const]
    simp
  · rcases le_or_gt x 1 with hx' | hx'
    · exact (hC x ⟨hx,hx'⟩).trans (le_max_left _ _)
    · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
        filter_upwards [lt_mem_nhds hx'] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [he.deriv_eq,deriv_const]
      simp

def flatTransitionDerivativeBound : ℝ≥0 := Classical.choose exists_flatTransitionDerivativeBound

lemma flatTransitionDerivativeBound_spec (x : ℝ) :
    ‖deriv Real.smoothTransition x‖≤flatTransitionDerivativeBound :=
  Classical.choose_spec exists_flatTransitionDerivativeBound x

def flatCutDerivativeBound (ρ : ℝ) : ℝ :=
  16*(flatTransitionDerivativeBound:ℝ)/ρ

lemma flatCutDerivativeBound_nonneg {ρ : ℝ} (hρ : 0<ρ) :
    0≤flatCutDerivativeBound ρ := by
  unfold flatCutDerivativeBound
  positivity

/-- An internal calculus predicate; its concrete instances below are
proved from the smooth cutoff definitions. -/
def UnitCurveBound (f : ℝ → ℝ) (D : ℝ) : Prop :=
  DifferentiableAt ℝ f 0 ∧ ‖f 0‖≤1 ∧ ‖deriv f 0‖≤D

lemma UnitCurveBound.const (a : ℝ) (ha : ‖a‖≤1) :
    UnitCurveBound (fun _ => a) 0 := by
  exact ⟨differentiableAt_const _,ha,by simp⟩

lemma UnitCurveBound.mul {f g : ℝ → ℝ} {D D' : ℝ}
    (hf : UnitCurveBound f D) (hg : UnitCurveBound g D') :
    UnitCurveBound (fun τ => f τ*g τ) (D+D') := by
  refine ⟨hf.1.mul hg.1,?_,?_⟩
  · rw [norm_mul]
    exact (mul_le_mul hf.2.1 hg.2.1 (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  · have hd : deriv (fun τ => f τ*g τ) 0=deriv f 0*g 0+f 0*deriv g 0 := by
      simpa only [Pi.mul_apply] using! (hf.1.hasDerivAt.mul hg.1.hasDerivAt).deriv
    rw [hd]
    calc
      _ ≤ ‖deriv f 0*g 0‖+‖f 0*deriv g 0‖ := norm_add_le _ _
      _ ≤ ‖deriv f 0‖+‖deriv g 0‖ := by
        simp only [norm_mul]
        exact add_le_add
          (by simpa using mul_le_mul_of_nonneg_left hg.2.1 (norm_nonneg (deriv f 0)))
          (by simpa using mul_le_mul_of_nonneg_right hf.2.1 (norm_nonneg (deriv g 0)))
      _ ≤ D+D' := add_le_add hf.2.2 hg.2.2

lemma UnitCurveBound.mono {f : ℝ → ℝ} {D D' : ℝ}
    (hf : UnitCurveBound f D) (h : D≤D') : UnitCurveBound f D' :=
  ⟨hf.1,hf.2.1,hf.2.2.trans h⟩

lemma UnitCurveBound.finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (D : ℝ) (hf : ∀ i∈s,UnitCurveBound (f i) D) :
    UnitCurveBound (fun τ => ∏ i∈s,f i τ) ((s.card:ℝ)*D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UnitCurveBound.const 1 (by norm_num)
  | @insert a s ha ih =>
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hh := (hf a (Finset.mem_insert_self _ _)).mul hs
    convert hh using 1
    · funext τ
      exact Finset.prod_insert ha
    · simp [Finset.card_insert_of_notMem ha]
      ring

lemma unitCurve_flatSplitHigh {ρ : ℝ} (hρ : 0<ρ) (c x a : ℝ) :
    UnitCurveBound (fun τ => flatSplitHigh c (ρ/8) (x+τ*a))
      (flatCutDerivativeBound ρ*‖a‖) := by
  let y := 2*(x-(c-ρ/8))/(ρ/8)
  have haff : HasDerivAt (fun τ : ℝ => 2*((x+τ*a)-(c-ρ/8))/(ρ/8))
      (2*a/(ρ/8)) 0 := by
    convert ((((hasDerivAt_id (0:ℝ)).mul_const a).const_add x).sub_const (c-ρ/8)).const_mul 2
      |>.div_const (ρ/8) using 1 <;> simp
  have hs := ((Real.smoothTransition.contDiff (n := 1)).differentiable
    (by norm_num) y).hasDerivAt
  have hh := hs.comp_of_eq 0 haff (by dsimp only [y]; simp)
  refine ⟨hh.differentiableAt,?_,?_⟩
  · rw [Real.norm_of_nonneg (flatSplitHigh_bounds _ _ _).1]
    exact (flatSplitHigh_bounds _ _ _).2
  · have hd : deriv (fun τ => flatSplitHigh c (ρ/8) (x+τ*a)) 0 =
        deriv Real.smoothTransition y*(2*a/(ρ/8)) := by
      simpa only [flatSplitHigh,Function.comp_apply] using! hh.deriv
    rw [hd,norm_mul,norm_div,norm_mul]
    have hδ : 0<ρ/8 := by positivity
    rw [Real.norm_of_nonneg hδ.le]
    have hc := mul_le_mul_of_nonneg_right (flatTransitionDerivativeBound_spec y)
      (show 0≤‖(2:ℝ)‖*‖a‖/(ρ/8) by positivity)
    apply hc.trans_eq
    norm_num [flatCutDerivativeBound]
    ring

lemma unitCurve_flatSplitLow {ρ : ℝ} (hρ : 0<ρ) (c x a : ℝ) :
    UnitCurveBound (fun τ => flatSplitLow c (ρ/8) (x+τ*a))
      (flatCutDerivativeBound ρ*‖a‖) := by
  let y := 2*(x-(c+ρ/8/2))/(ρ/8)
  have haff : HasDerivAt (fun τ : ℝ => 2*((x+τ*a)-(c+ρ/8/2))/(ρ/8))
      (2*a/(ρ/8)) 0 := by
    convert ((((hasDerivAt_id (0:ℝ)).mul_const a).const_add x).sub_const (c+ρ/8/2)).const_mul 2
      |>.div_const (ρ/8) using 1 <;> simp
  have hs := ((Real.smoothTransition.contDiff (n := 1)).differentiable
    (by norm_num) y).hasDerivAt
  have hh := (hs.comp_of_eq 0 haff (by dsimp only [y]; simp)).const_sub 1
  refine ⟨hh.differentiableAt,?_,?_⟩
  · rw [Real.norm_of_nonneg (flatSplitLow_bounds _ _ _).1]
    exact (flatSplitLow_bounds _ _ _).2
  · have hd : deriv (fun τ => flatSplitLow c (ρ/8) (x+τ*a)) 0 =
        -(deriv Real.smoothTransition y*(2*a/(ρ/8))) := by
      simpa only [flatSplitLow,Function.comp_apply] using! hh.deriv
    rw [hd,norm_neg,norm_mul,norm_div,norm_mul]
    have hδ : 0<ρ/8 := by positivity
    rw [Real.norm_of_nonneg hδ.le]
    have hc := mul_le_mul_of_nonneg_right (flatTransitionDerivativeBound_spec y)
      (show 0≤‖(2:ℝ)‖*‖a‖/(ρ/8) by positivity)
    apply hc.trans_eq
    norm_num [flatCutDerivativeBound]
    ring

def primaryPathDerivativeBound (J m : ℕ) (ρ : ℝ) : ℝ :=
  (2*(J:ℝ)+2*(m:ℝ)+4)*flatCutDerivativeBound ρ

theorem primaryMainWeight_curve_bound {J m : ℕ} {ρ σ : ℝ}
    (hρ : 0<ρ) (hσ : σ=1 ∨ σ=-1) (u v : Ambient (J+1)) :
    UnitCurveBound (fun τ => primaryMainWeight J m ρ σ (u+τ • v))
      (primaryPathDerivativeBound J m ρ*‖v‖) := by
  let D := flatCutDerivativeBound ρ*‖v‖
  have hD : 0≤D := mul_nonneg (flatCutDerivativeBound_nonneg hρ) (norm_nonneg _)
  have hcoord (i : Fin (J+1)) : ‖v i‖≤‖v‖ := PiLp.norm_apply_le v i
  have hlow (c : ℝ) (i : Fin (J+1)) :
      UnitCurveBound (fun τ => flatSplitLow c (ρ/8) ((u+τ • v) i)) D := by
    simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using
      (unitCurve_flatSplitLow hρ c (u i) (v i)).mono
        (mul_le_mul_of_nonneg_left (hcoord i) (flatCutDerivativeBound_nonneg hρ))
  have hlowneg (c : ℝ) (i : Fin (J+1)) :
      UnitCurveBound (fun τ => flatSplitLow c (ρ/8) (-((u+τ • v) i))) D := by
    have hh := (unitCurve_flatSplitLow hρ c (-u i) (-v i)).mono
      (by simpa only [norm_neg] using (mul_le_mul_of_nonneg_left (hcoord i)
        (flatCutDerivativeBound_nonneg hρ)))
    convert hh using 1
    funext τ
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring_nf
  have hσnorm : ‖σ*v (Fin.last J)‖≤‖v‖ := by
    rcases hσ with rfl | rfl <;> simpa using hcoord (Fin.last J)
  have hhigh (c : ℝ) :
      UnitCurveBound (fun τ => flatSplitHigh c (ρ/8) (σ*(u+τ • v) (Fin.last J))) D := by
    have hh := (unitCurve_flatSplitHigh hρ c (σ*u (Fin.last J)) (σ*v (Fin.last J))).mono
      (mul_le_mul_of_nonneg_left hσnorm (flatCutDerivativeBound_nonneg hρ))
    convert hh using 1
    funext τ
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring_nf
  have hlast :
      UnitCurveBound (fun τ => flatSplitLow (3/40+((m+1:ℕ):ℝ)-ρ) (ρ/8)
        (σ*(u+τ • v) (Fin.last J))) D := by
    have hh := (unitCurve_flatSplitLow hρ (3/40+((m+1:ℕ):ℝ)-ρ)
      (σ*u (Fin.last J)) (σ*v (Fin.last J))).mono
      (mul_le_mul_of_nonneg_left hσnorm (flatCutDerivativeBound_nonneg hρ))
    convert hh using 1
    funext τ
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring_nf
  have hprev : UnitCurveBound (fun τ => primaryPreviousWeight J ρ (u+τ • v))
      ((J:ℝ)*(D+D)) := by
    simpa only [primaryPreviousWeight,Finset.card_univ,Fintype.card_fin] using
      UnitCurveBound.finset_prod Finset.univ
        (fun i : Fin J => fun τ => primaryRayLow ρ ((u+τ • v) i.castSucc)*
          primaryRayLow ρ (-((u+τ • v) i.castSucc))) (D+D)
        (fun i _ => (hlow (3/40-ρ) i.castSucc).mul (hlowneg (3/40-ρ) i.castSucc))
  have hneg : UnitCurveBound (fun τ => if σ=1 then 1 else
      primaryRayLow ρ ((u+τ • v) (Fin.last J))) D := by
    split
    · exact (UnitCurveBound.const 1 (by norm_num)).mono hD
    · exact hlow (3/40-ρ) (Fin.last J)
  have hprod : UnitCurveBound
      (fun τ => ∏ k ∈ Finset.range (m+1),primaryRayHigh ρ k
        (σ*(u+τ • v) (Fin.last J))) (((m+1:ℕ):ℝ)*(D+D)) := by
    simpa only [Finset.card_range] using
      UnitCurveBound.finset_prod (Finset.range (m+1))
        (fun k => fun τ => primaryRayHigh ρ k (σ*(u+τ • v) (Fin.last J))) (D+D)
        (fun k _ => (hhigh (3/40+(k:ℝ)-ρ)).mul (hhigh (3/40+(k:ℝ)+ρ)))
  have hh := ((hprev.mul hneg).mul hprod).mul hlast
  convert hh using 1
  · rfl
  · dsimp only [primaryPathDerivativeBound,D]
    push_cast
    ring

end HighDimPolya

end
end

/-! ## The heat cutoff gradient has an L¹ heat-loss bound

The scalar cutoff is fixed. Its derivative bound is obtained from the
already proved bound for the smooth transition, independently of
dimension and of the domain. No gradient estimate is a premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real ENNReal InnerProductSpace Classical ContDiff
set_option backward.isDefEq.respectTransparency false

lemma heatPositionCutoff_deriv {s : ℝ} :
    deriv heatPositionCutoff s=2*deriv Real.smoothTransition (2*s-1/2) := by
  have ha : HasDerivAt (fun s : ℝ => 2*s-1/2) 2 s := by
    convert ((hasDerivAt_id s).const_mul 2).sub_const (1/2) using 1 <;> simp
  have hh := ((Real.smoothTransition.contDiff (n := 1)).differentiable
    (by norm_num) (2*s-1/2)).hasDerivAt.comp s ha
  have he : (Real.smoothTransition ∘ (fun s : ℝ => 2*s-1/2))=heatPositionCutoff := rfl
  rw [he] at hh
  simpa only [mul_comm] using hh.deriv

lemma heatPositionCutoff_deriv_norm_le (s : ℝ) :
    ‖deriv heatPositionCutoff s‖≤2*(flatTransitionDerivativeBound:ℝ) := by
  rw [heatPositionCutoff_deriv,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact mul_le_mul_of_nonneg_left (flatTransitionDerivativeBound_spec _) (by norm_num)

lemma heatPositionCutoff_deriv_zero {s : ℝ} (hs : s∉Icc (1/4:ℝ) (3/4)) :
    deriv heatPositionCutoff s=0 := by
  simp only [mem_Icc,not_and_or,not_le] at hs
  rcases hs with hs | hs
  · have he : heatPositionCutoff =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds hs] with y hy
      exact heatPositionCutoff_zero hy.le
    rw [he.deriv_eq,deriv_const]
  · have he : heatPositionCutoff =ᶠ[𝓝 s] (fun _ => (1:ℝ)) := by
      filter_upwards [lt_mem_nhds hs] with y hy
      exact heatPositionCutoff_one hy.le
    rw [he.deriv_eq,deriv_const]

lemma smoothHeatPosition_hasFDerivAt {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) (x : Ambient d) :
    HasFDerivAt (smoothHeatPosition Ω)
      (deriv heatPositionCutoff (positionHeatAverage Ω (1/4) x) •
        fderiv ℝ (positionHeatAverage Ω (1/4)) x) x := by
  have hh := (heatPositionCutoff_contDiff.differentiable (by norm_num)
    (positionHeatAverage Ω (1/4) x)).hasDerivAt.comp_hasFDerivAt x
      (positionHeatAverage_quarter_hasFDerivAt hf x)
  rw [← positionHeatAverage_quarter_fderiv hf x] at hh
  convert! hh using 1

lemma smoothHeatPosition_fderiv {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) (x : Ambient d) :
    fderiv ℝ (smoothHeatPosition Ω) x=
      deriv heatPositionCutoff (positionHeatAverage Ω (1/4) x) •
        fderiv ℝ (positionHeatAverage Ω (1/4)) x :=
  (smoothHeatPosition_hasFDerivAt hf x).fderiv

lemma smoothHeatPosition_fderiv_continuous {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) : Continuous (fderiv ℝ (smoothHeatPosition Ω)) := by
  have he : fderiv ℝ (smoothHeatPosition Ω)=(fun x =>
      deriv heatPositionCutoff (positionHeatAverage Ω (1/4) x) •
        fderiv ℝ (positionHeatAverage Ω (1/4)) x) := by
    funext x
    exact smoothHeatPosition_fderiv hf x
  rw [he]
  exact ((heatPositionCutoff_contDiff.continuous_deriv (by norm_num)).comp
    (positionHeatAverage_continuous hf (by norm_num : (0:ℝ)<1/4))).smul
      (positionHeatAverage_quarter_fderiv_continuous hf)

/-- The standard Euclidean gradient of the fixed heat cutoff. -/
def smoothHeatGradient {d : ℕ} (Ω : Set (Ambient d)) : Ambient d → Ambient d :=
  gradient (smoothHeatPosition Ω)

lemma smoothHeatGradient_norm {d : ℕ} (Ω : Set (Ambient d)) (x : Ambient d) :
    ‖smoothHeatGradient Ω x‖=‖fderiv ℝ (smoothHeatPosition Ω) x‖ := by
  exact (InnerProductSpace.toDual ℝ (Ambient d)).symm.norm_map _

lemma smoothHeatGradient_continuous {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) : Continuous (smoothHeatGradient Ω) :=
  (InnerProductSpace.toDual ℝ (Ambient d)).symm.continuous.comp
    (smoothHeatPosition_fderiv_continuous hf)

def heatGradientPointwiseConstant : ℝ :=
  (2*(flatTransitionDerivativeBound:ℝ))*(4*Real.exp (1/4))

lemma heatGradientPointwiseConstant_nonneg : 0≤heatGradientPointwiseConstant := by
  unfold heatGradientPointwiseConstant
  positivity

lemma smoothHeatGradient_norm_le {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) (x : Ambient d) :
    ‖smoothHeatGradient Ω x‖≤heatGradientPointwiseConstant := by
  rw [smoothHeatGradient_norm,smoothHeatPosition_fderiv hf x,norm_smul]
  exact mul_le_mul (heatPositionCutoff_deriv_norm_le _)
    (positionHeatAverage_quarter_fderiv_norm_le hf x) (norm_nonneg _) (by positivity)

lemma smoothHeatGradient_norm_le_loss {d : ℕ} {Ω : Set (Ambient d)}
    (hf : volume Ω<⊤) (x : Ambient d) :
    ‖smoothHeatGradient Ω x‖≤4*heatGradientPointwiseConstant*
      |Ω.indicator (fun _ => (1:ℝ)) x-positionHeatAverage Ω (1/4) x| := by
  by_cases h : positionHeatAverage Ω (1/4) x∈Icc (1/4:ℝ) (3/4)
  · have hloss : 1/4≤|Ω.indicator (fun _ => (1:ℝ)) x-positionHeatAverage Ω (1/4) x| := by
      by_cases hx : x∈Ω
      · rw [indicator_of_mem hx,abs_of_nonneg (by linarith only [h.2])]
        linarith only [h.2]
      · rw [indicator_of_notMem hx,zero_sub,abs_neg,abs_of_nonneg (by linarith only [h.1])]
        exact h.1
    have hh := mul_le_mul_of_nonneg_left hloss heatGradientPointwiseConstant_nonneg
    nlinarith only [smoothHeatGradient_norm_le hf x,hh]
  · rw [smoothHeatGradient_norm,smoothHeatPosition_fderiv hf x,
      heatPositionCutoff_deriv_zero h,zero_smul,norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) heatGradientPointwiseConstant_nonneg)
      (abs_nonneg _)

lemma smoothHeatGradient_integrable {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    Integrable (smoothHeatGradient Ω) := by
  have hi := ((domainIndicator_integrable hs hf).sub
    (positionHeatAverage_integrable hf (by norm_num : (0:ℝ)<1/4))).abs
  apply (hi.const_mul (4*heatGradientPointwiseConstant)).mono'
    (smoothHeatGradient_continuous hf).aestronglyMeasurable
  exact Filter.Eventually.of_forall (smoothHeatGradient_norm_le_loss hf)

def heatGradientL1Constant : ℝ := 8*heatGradientPointwiseConstant

/-- The gradient of `G(exp(Delta/4) indicator Ω)` has the source
L¹ bound, uniformly over all positive dimensions and finite-volume domains. -/
theorem smoothHeatGradient_L1_le {d : ℕ} (hd : 0<d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    (∫ x,‖smoothHeatGradient Ω x‖)≤
      heatGradientL1Constant*realVolume Ω*heatDeficit Ω ((d:ℝ)/2) := by
  have hi := ((domainIndicator_integrable hs hf).sub
    (positionHeatAverage_integrable hf (by norm_num : (0:ℝ)<1/4))).abs
  have hh := integral_mono (smoothHeatGradient_integrable hs hf).norm
    (hi.const_mul (4*heatGradientPointwiseConstant)) (smoothHeatGradient_norm_le_loss hf)
  rw [integral_const_mul] at hh
  simp only [Pi.sub_apply] at hh
  rw [domainIndicator_heat_L1 hs hf (by norm_num)] at hh
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hV := realVolume_pos hp hf
  have ht : (d:ℝ)/(8*((d:ℝ)/2))=(1/4:ℝ) := by field_simp; ring
  exact hh.trans_eq (by
    unfold heatGradientL1Constant heatDeficit
    rw [ht]
    field_simp
    ring)

end HighDimPolya

end
end

/-! ## Half-line primitives on the smooth heat-position slices

The coordinate chart is the original permutation, now on position
space with Lebesgue measure. The line derivative is the corresponding
component of the heat-cutoff gradient.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ComplexConjugate ContDiff
set_option backward.isDefEq.respectTransparency false

lemma coordinatePositionSplit_measurePreserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (coordinateFrequencySplit i) volume volume :=
  retainedFrameSplit_measurePreserving _ _

lemma coordinatePositionSplit_coordinate {n : ℕ} (i : Fin (n+1)) :
    coordinateFrequencySplit i (coordinate i)=(linePoint 1,0) := by
  apply Prod.ext
  · ext j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    rw [coordinateFrequencySplit_first]
    simp [coordinate,linePoint]
  · ext j
    rw [coordinateFrequencySplit_second]
    simp [coordinate,coordinateComplement_ne]

lemma coordinatePositionLine_direction {n : ℕ} (i : Fin (n+1)) :
    (coordinateFrequencySplit i).symm (linePoint 1,0)=coordinate i := by
  rw [← coordinatePositionSplit_coordinate i,
    (coordinateFrequencySplit i).symm_apply_apply]

def coordinatePositionLine {n : ℕ} (i : Fin (n+1)) (y : Ambient n) (s : ℝ) :
    Ambient (n+1) :=
  (coordinateFrequencySplit i).symm (linePoint s,y)

lemma coordinatePositionLine_hasDerivAt {n : ℕ} (i : Fin (n+1))
    (y : Ambient n) (s : ℝ) :
    HasDerivAt (coordinatePositionLine i y) (coordinate i) s := by
  have hline : HasDerivAt linePoint (linePoint 1) s := by
    convert!
      lineCoordinate.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)
      using 1
  have hp := hline.prodMk (hasDerivAt_const s y)
  have hh := (coordinateFrequencySplit i).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hp
  change HasDerivAt (coordinatePositionLine i y)
    ((coordinateFrequencySplit i).symm (linePoint 1,0)) s at hh
  rw [coordinatePositionLine_direction] at hh
  exact hh

lemma coordinatePositionLine_measurePreserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (fun p : ℝ × Ambient n => coordinatePositionLine i p.2 p.1)
      (volume.prod volume) volume := by
  have hQ := (coordinatePositionSplit_measurePreserving i).symm
    (coordinateFrequencySplit i).toHomeomorph.toMeasurableEquiv
  have hL := lineCoordinate.symm.measurePreserving.prod
    (MeasurePreserving.id (volume : Measure (Ambient n)))
  rw [← Measure.volume_eq_prod] at hL
  convert! hQ.comp hL using 1

def smoothHeatLine {n : ℕ} (Ω : Set (Ambient (n+1))) (i : Fin (n+1))
    (y : Ambient n) (s : ℝ) : ℂ :=
  (smoothHeatPosition Ω (coordinatePositionLine i y s):ℂ)

def smoothHeatLineDerivative {n : ℕ} (Ω : Set (Ambient (n+1))) (i : Fin (n+1))
    (y : Ambient n) (s : ℝ) : ℂ :=
  (smoothHeatGradient Ω (coordinatePositionLine i y s) i:ℂ)

lemma smoothHeatPosition_coordinate_derivative {d : ℕ} (Ω : Set (Ambient d))
    (x : Ambient d) (i : Fin d) :
    fderiv ℝ (smoothHeatPosition Ω) x (coordinate i)=smoothHeatGradient Ω x i := by
  rw [← inner_gradient_left]
  simp only [coordinate,smoothHeatGradient,EuclideanSpace.inner_single_right,
    starRingEnd_apply,star_trivial,one_mul]

theorem smoothHeatLine_hasDerivAt {n : ℕ} {Ω : Set (Ambient (n+1))}
    (hf : volume Ω<⊤) (i : Fin (n+1)) (y : Ambient n) (s : ℝ) :
    HasDerivAt (smoothHeatLine Ω i y) (smoothHeatLineDerivative Ω i y s) s := by
  have h := smoothHeatPosition_hasFDerivAt hf (coordinatePositionLine i y s)
  rw [← smoothHeatPosition_fderiv hf] at h
  have hl := h.comp_hasDerivAt s (coordinatePositionLine_hasDerivAt i y s)
  rw [smoothHeatPosition_coordinate_derivative] at hl
  exact hl.ofReal_comp

lemma smoothHeatLine_joint_integrable {n : ℕ} {Ω : Set (Ambient (n+1))}
    (hf : volume Ω<⊤) (i : Fin (n+1)) :
    Integrable (fun p : ℝ × Ambient n => smoothHeatLine Ω i p.2 p.1)
      (volume.prod volume) := by
  exact (coordinatePositionLine_measurePreserving i).integrable_comp_of_integrable
    (Complex.ofRealCLM.integrable_comp (smoothHeatPosition_integrable hf))

lemma smoothHeatLineDerivative_joint_integrable {n : ℕ} {Ω : Set (Ambient (n+1))}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) (i : Fin (n+1)) :
    Integrable (fun p : ℝ × Ambient n => smoothHeatLineDerivative Ω i p.2 p.1)
      (volume.prod volume) := by
  let P : Ambient (n+1) →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (coordinatePositionLine_measurePreserving i).integrable_comp_of_integrable
    (Complex.ofRealCLM.integrable_comp (P.integrable_comp
      (smoothHeatGradient_integrable hs hf)))

theorem smoothHeatLine_integrable_ae {n : ℕ} {Ω : Set (Ambient (n+1))}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) (i : Fin (n+1)) :
    ∀ᵐ y ∂volume,Integrable (smoothHeatLine Ω i y) ∧
      Integrable (smoothHeatLineDerivative Ω i y) := by
  filter_upwards [(smoothHeatLine_joint_integrable hf i).prod_left_ae,
    (smoothHeatLineDerivative_joint_integrable hs hf i).prod_left_ae] with y hu hd
  exact ⟨hu,hd⟩

theorem smoothHeatLine_halfLine_primitive_ae {n : ℕ} {Ω : Set (Ambient (n+1))}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) (i : Fin (n+1)) :
    ∀ᵐ y ∂volume,∀ s : ℝ,
      (∫ a in Iio s,smoothHeatLineDerivative Ω i y a)=smoothHeatLine Ω i y s := by
  filter_upwards [smoothHeatLine_integrable_ae hs hf i] with y hy
  exact fun s => integrableLine_halfLine_primitive _ _ hy.1 hy.2
    (smoothHeatLine_hasDerivAt hf i y) s

theorem smoothHeatLineDerivative_L1_identity {n : ℕ} {Ω : Set (Ambient (n+1))}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) (i : Fin (n+1)) :
    (∫ y : Ambient n,∫ s : ℝ,‖smoothHeatLineDerivative Ω i y s‖)=
      ∫ x : Ambient (n+1),|smoothHeatGradient Ω x i| := by
  have h := (smoothHeatLineDerivative_joint_integrable hs hf i).norm
  rw [← integral_integral_swap (f := fun s y => ‖smoothHeatLineDerivative Ω i y s‖) h,
    ← integral_prod _ h]
  have hm := (coordinatePositionLine_measurePreserving i).integral_comp
    (show MeasurableEmbedding (fun p : ℝ × Ambient n => coordinatePositionLine i p.2 p.1) from
      ((coordinateFrequencySplit i).symm.toHomeomorph.measurableEmbedding).comp
        (lineCoordinate.symm.toHomeomorph.measurableEmbedding.prodMap
          MeasurableEmbedding.id))
    (fun x : Ambient (n+1) => |smoothHeatGradient Ω x i|)
  simpa only [Function.comp_apply,smoothHeatLineDerivative,Complex.norm_real,
    Real.norm_eq_abs] using hm

end HighDimPolya

end
end

/-! ## Partial inverse Fourier integrals in the original coordinate chart

The position and frequency charts are the same permutation.
The two frequency measures retain their angular normalization.  Fubini
is used only after proving integrability of the phase kernel.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false

lemma coordinateFrequencySplit_inner {n : ℕ} (i : Fin (n+1))
    (ξ x : Ambient (n+1)) :
    ⟪ξ,x⟫_ℝ=ξ i*x i+
      ⟪(coordinateFrequencySplit i ξ).2,(coordinateFrequencySplit i x).2⟫_ℝ := by
  have h := coordinateFrequencySplit_norm_sq i (ξ+x)
  rw [norm_add_sq_real,map_add,Prod.snd_add,norm_add_sq_real] at h
  rw [coordinateFrequencySplit_norm_sq i ξ,coordinateFrequencySplit_norm_sq i x] at h
  simp only [PiLp.add_apply] at h
  nlinarith only [h]

lemma planeWave_coordinatePositionLine {n : ℕ} (i : Fin (n+1))
    (q : Ambient 1 × Ambient n) (y : Ambient n) (s : ℝ) :
    planeWave ((coordinateFrequencySplit i).symm q) (coordinatePositionLine i y s)=
      planeWave q.1 (linePoint s)*planeWave q.2 y := by
  have h := coordinateFrequencySplit_inner i ((coordinateFrequencySplit i).symm q)
    (coordinatePositionLine i y s)
  have hf (z : Ambient 1 × Ambient n) :
      ((coordinateFrequencySplit i).symm z) i=z.1 0 := by
    simpa only [(coordinateFrequencySplit i).apply_symm_apply] using
      (coordinateFrequencySplit_first i ((coordinateFrequencySplit i).symm z)).symm
  unfold coordinatePositionLine at h ⊢
  rw [hf,hf] at h
  simp only [(coordinateFrequencySplit i).apply_symm_apply] at h
  change ⟪(coordinateFrequencySplit i).symm q,
    (coordinateFrequencySplit i).symm (linePoint s,y)⟫_ℝ=
      q.1 0*s+⟪q.2,y⟫_ℝ at h
  unfold planeWave
  rw [show ⟪(coordinateFrequencySplit i).symm (linePoint s,y),
      (coordinateFrequencySplit i).symm q⟫_ℝ=
        ⟪(coordinateFrequencySplit i).symm q,
          (coordinateFrequencySplit i).symm (linePoint s,y)⟫_ℝ from real_inner_comm _ _,h,
    Complex.ofReal_add,add_mul,Complex.exp_add,
    show ⟪linePoint s,q.1⟫_ℝ=q.1 0*s from
      (real_inner_comm _ _).trans (inner_linePoint _ _),
    show ⟪y,q.2⟫_ℝ=⟪q.2,y⟫_ℝ from real_inner_comm _ _]

def coordinatePartialInverse {n : ℕ} (i : Fin (n+1))
    (f : Ambient (n+1) → ℂ) (y : Ambient n) (s : Ambient 1) : ℂ :=
  ∫ η : Ambient n,planeWave η y*f ((coordinateFrequencySplit i).symm (s,η))
    ∂angularFrequencyMeasure n

theorem coordinatePartialInverse_integrable {n : ℕ} (i : Fin (n+1))
    {f : Ambient (n+1) → ℂ} (hf : Integrable f (angularFrequencyMeasure (n+1)))
    (y : Ambient n) :
    Integrable (coordinatePartialInverse i f y) (angularFrequencyMeasure 1) := by
  have hm := (coordinateFrequencySplit_measurePreserving i).symm
    (coordinateFrequencySplit i).toHomeomorph.toMeasurableEquiv
  have h := (hm.integrable_comp_of_integrable hf).bdd_mul
    (show Continuous (fun q : Ambient 1 × Ambient n => planeWave q.2 y) from by
      unfold planeWave; fun_prop).aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall fun q => (planeWave_norm _ _).le)
  exact h.integral_prod_left

lemma coordinateInverseKernel_integrable {n : ℕ} (i : Fin (n+1))
    {f : Ambient (n+1) → ℂ} (hf : Integrable f (angularFrequencyMeasure (n+1)))
    (y : Ambient n) (s : ℝ) :
    Integrable (fun q : Ambient 1 × Ambient n =>
      planeWave q.1 (linePoint s)*(planeWave q.2 y*
        f ((coordinateFrequencySplit i).symm q)))
      ((angularFrequencyMeasure 1).prod (angularFrequencyMeasure n)) := by
  have hm := (coordinateFrequencySplit_measurePreserving i).symm
    (coordinateFrequencySplit i).toHomeomorph.toMeasurableEquiv
  exact (hm.integrable_comp_of_integrable hf).bdd_mul
    (show Continuous (fun q : Ambient 1 × Ambient n =>
      planeWave q.1 (linePoint s)*planeWave q.2 y) from by
        unfold planeWave; fun_prop).aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall fun q => by
      rw [norm_mul,planeWave_norm,planeWave_norm,one_mul]) |>.congr
        (Filter.Eventually.of_forall fun q => by
          change (planeWave q.1 (linePoint s)*planeWave q.2 y)*
            f ((coordinateFrequencySplit i).symm q)=_
          ring)

theorem angularInverseIntegral_coordinatePositionLine {n : ℕ} (i : Fin (n+1))
    {f : Ambient (n+1) → ℂ} (hf : Integrable f (angularFrequencyMeasure (n+1)))
    (y : Ambient n) (s : ℝ) :
    angularInverseIntegral f (coordinatePositionLine i y s)=
      ∫ r : Ambient 1,planeWave r (linePoint s)*coordinatePartialInverse i f y r
        ∂angularFrequencyMeasure 1 := by
  have hm := (coordinateFrequencySplit_measurePreserving i).symm
    (coordinateFrequencySplit i).toHomeomorph.toMeasurableEquiv
  rw [angularInverseIntegral,← hm.integral_comp
    (coordinateFrequencySplit i).symm.toHomeomorph.measurableEmbedding]
  change (∫ q : Ambient 1 × Ambient n,
    planeWave ((coordinateFrequencySplit i).symm q) (coordinatePositionLine i y s)*
      f ((coordinateFrequencySplit i).symm q)
      ∂(angularFrequencyMeasure 1).prod (angularFrequencyMeasure n))=_
  simp_rw [planeWave_coordinatePositionLine,mul_assoc]
  rw [integral_prod _ (coordinateInverseKernel_integrable i hf y s)]
  simp only [coordinatePartialInverse,integral_const_mul]

theorem coordinatePartialInverse_line_kernel_integrable {n : ℕ} (i : Fin (n+1))
    {f : Ambient (n+1) → ℂ} (hf : Integrable f (angularFrequencyMeasure (n+1)))
    (y : Ambient n) (s : ℝ) :
    Integrable (fun r : Ambient 1 =>
      planeWave r (linePoint s)*coordinatePartialInverse i f y r)
      (angularFrequencyMeasure 1) := by
  simpa only [coordinatePartialInverse,integral_const_mul] using
    (coordinateInverseKernel_integrable i hf y s).integral_prod_left

end HighDimPolya

end
end

/-! ## The adjoint of the coordinate lift

All input and test functions belong to the original L² spaces.  The
joint kernel is integrable by the inner-product theorem for L²; its
transverse integral is not supplied as an estimate or an operator.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false

lemma L2_coeFn_eq_of_integrable_pairing {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (v : Lp ℂ 2 μ) (H : X → ℂ)
    (hH : Integrable H μ)
    (hpair : ∀ f : Lp ℂ 2 μ,⟪f,v⟫_ℂ=∫ x,conj (f x)*H x ∂μ) :
    (v : X → ℂ)=ᵐ[μ] H := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hsf
    let : Fact (μ s<⊤) := ⟨hsf⟩
    exact ((Lp.memLp v).restrict s).integrable (by norm_num)
  · exact fun _ _ _ => hH.integrableOn
  · intro s hs hsf
    let hmem := memLp_indicator_const (μ := μ) 2 hs.nullMeasurableSet (1:ℂ) (.inr hsf.ne)
    let f : Lp ℂ 2 μ := hmem.toLp (s.indicator fun _ => (1:ℂ))
    have hf : (f : X → ℂ)=ᵐ[μ] s.indicator (fun _ => (1:ℂ)) := MemLp.coeFn_toLp _
    have h := hpair f
    rw [L2.inner_def] at h
    have hl : (∫ x,⟪f x,v x⟫_ℂ ∂μ)=∫ x in s,v x ∂μ := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx,RCLike.inner_apply']
      by_cases hxs : x∈s <;> simp [hxs]
    have hr : (∫ x,conj (f x)*H x ∂μ)=∫ x in s,H x ∂μ := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx]
      by_cases hxs : x∈s <;> simp [hxs]
    exact hl.symm.trans (h.trans hr)

namespace CoordinateSliceWeight
variable {n : ℕ} (A : CoordinateSliceWeight n) (i : Fin (n+1))

def adjointKernel (f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (v : Lp ℂ 2 (angularFrequencyMeasure (n+1)))
    (q : Ambient 1 × Ambient n) : ℂ :=
  conj (f q.1)*(conj (A.weight q)*v ((coordinateFrequencySplit i).symm q))

theorem adjointKernel_integrable (f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (v : Lp ℂ 2 (angularFrequencyMeasure (n+1))) :
    Integrable (A.adjointKernel i f v)
      ((angularFrequencyMeasure 1).prod (angularFrequencyMeasure n)) := by
  have hm := (coordinateFrequencySplit_measurePreserving i).symm
    (coordinateFrequencySplit i).toHomeomorph.toMeasurableEquiv
  have h := hm.integrable_comp_of_integrable
    (L2.integrable_inner (𝕜 := ℂ) (A.lift i f) v)
  apply h.congr
  filter_upwards [hm.quasiMeasurePreserving.ae (A.lift_coeFn i f)] with q hq
  change A.lift i f ((coordinateFrequencySplit i).symm q)=
    A.weight (coordinateFrequencySplit i ((coordinateFrequencySplit i).symm q))*
      f (coordinateFrequencySplit i ((coordinateFrequencySplit i).symm q)).1 at hq
  change ⟪A.lift i f ((coordinateFrequencySplit i).symm q),
    v ((coordinateFrequencySplit i).symm q)⟫_ℂ=A.adjointKernel i f v q
  rw [hq,(coordinateFrequencySplit i).apply_symm_apply,RCLike.inner_apply']
  simp only [adjointKernel,map_mul]
  ring

theorem lift_adjoint_inner (f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (v : Lp ℂ 2 (angularFrequencyMeasure (n+1))) :
    ⟪f,adjoint (A.lift i) v⟫_ℂ=
      ∫ s : Ambient 1,conj (f s)*
        (∫ η : Ambient n,conj (A.weight (s,η))*
          v ((coordinateFrequencySplit i).symm (s,η)) ∂angularFrequencyMeasure n)
        ∂angularFrequencyMeasure 1 := by
  have hm := (coordinateFrequencySplit_measurePreserving i).symm
    (coordinateFrequencySplit i).toHomeomorph.toMeasurableEquiv
  rw [adjoint_inner_right,L2.inner_def,← hm.integral_comp
    (coordinateFrequencySplit i).symm.toHomeomorph.measurableEmbedding]
  have he : (fun q : Ambient 1 × Ambient n =>
      ⟪A.lift i f ((coordinateFrequencySplit i).symm q),
        v ((coordinateFrequencySplit i).symm q)⟫_ℂ)=ᵐ[
          (angularFrequencyMeasure 1).prod (angularFrequencyMeasure n)]
        A.adjointKernel i f v := by
    filter_upwards [hm.quasiMeasurePreserving.ae (A.lift_coeFn i f)] with q hq
    change A.lift i f ((coordinateFrequencySplit i).symm q)=
      A.weight (coordinateFrequencySplit i ((coordinateFrequencySplit i).symm q))*
        f (coordinateFrequencySplit i ((coordinateFrequencySplit i).symm q)).1 at hq
    rw [hq,(coordinateFrequencySplit i).apply_symm_apply,RCLike.inner_apply']
    simp only [adjointKernel,map_mul]
    ring
  change (∫ q : Ambient 1 × Ambient n,
    ⟪A.lift i f ((coordinateFrequencySplit i).symm q),
      v ((coordinateFrequencySplit i).symm q)⟫_ℂ
      ∂(angularFrequencyMeasure 1).prod (angularFrequencyMeasure n))=_
  rw [integral_congr_ae he,integral_prod _ (A.adjointKernel_integrable i f v)]
  simp only [adjointKernel,integral_const_mul]

theorem lift_adjoint_inner_integrable (f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (v : Lp ℂ 2 (angularFrequencyMeasure (n+1))) :
    Integrable (fun s : Ambient 1 => conj (f s)*
      (∫ η : Ambient n,conj (A.weight (s,η))*
        v ((coordinateFrequencySplit i).symm (s,η)) ∂angularFrequencyMeasure n))
      (angularFrequencyMeasure 1) := by
  simpa only [adjointKernel,integral_const_mul] using
    (A.adjointKernel_integrable i f v).integral_prod_left

end CoordinateSliceWeight

variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 8*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (i : Fin ((n+K)+1)) (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/2)

lemma shiftMajorantLiftWeight_gaussian_cancel (y : Ambient (n+K))
    (q : Ambient 1 × Ambient (n+K)) :
    conj (lineGaussianFunction c q.1)*conj (shiftMajorantLiftWeight t R e M a i c y q)=
      (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a
        ((coordinateFrequencySplit i).symm q)):ℂ)*planeWave q.2 y := by
  simp only [lineGaussianFunction,shiftMajorantLiftWeight,map_mul,
    Complex.conj_ofReal,Complex.conj_conj]
  have hexp : (Real.exp (-c*(q.1 0)^2):ℂ)*(Real.exp (c*(q.1 0)^2):ℂ)=1 := by
    rw [← Complex.ofReal_mul,← Real.exp_add]
    simp
  linear_combination
    (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a
      ((coordinateFrequencySplit i).symm q)):ℂ)*planeWave q.2 y*hexp

theorem actualShiftMajorantCoordinateLift_gaussian_adjoint_inner
    (y : Ambient (n+K)) (f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))) :
    ⟪f,adjoint (boundedMultiplier (angularFrequencyMeasure 1) (lineGaussianClass c hc))
      (adjoint ((actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd
        e he a ha S hS hsum i c hsmall y).lift i) v)⟫_ℂ=
      ∫ s : Ambient 1,conj (f s)*
        coordinatePartialInverse i (fun ξ =>
          (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ)*v ξ) y s
        ∂angularFrequencyMeasure 1 := by
  let A := actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd
    e he a ha S hS hsum i c hsmall y
  rw [adjoint_inner_right,A.lift_adjoint_inner i]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure 1) (lineGaussianClass c hc) f,
    lineGaussianClass_coeFn c hc] with s hfs hGs
  rw [hfs,hGs,map_mul,← integral_const_mul,coordinatePartialInverse,← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun η => by
    change (conj (lineGaussianFunction c s)*conj (f s))*
      (conj (shiftMajorantLiftWeight t R e M a i c y (s,η))*
        v ((coordinateFrequencySplit i).symm (s,η)))=
      conj (f s)*(planeWave η y*
        ((Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a
          ((coordinateFrequencySplit i).symm (s,η))):ℂ)*
            v ((coordinateFrequencySplit i).symm (s,η))))
    linear_combination conj (f s)*v ((coordinateFrequencySplit i).symm (s,η))*
      (shiftMajorantLiftWeight_gaussian_cancel t R M e a i c y (s,η))

theorem actualShiftMajorantCoordinateLift_gaussian_adjoint_coeFn
    (y : Ambient (n+K)) (v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)))
    (hv : Integrable (fun ξ : Ambient ((n+K)+1) =>
      (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ)*v ξ)
        (angularFrequencyMeasure ((n+K)+1))) :
    (adjoint (boundedMultiplier (angularFrequencyMeasure 1) (lineGaussianClass c hc))
      (adjoint ((actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd
        e he a ha S hS hsum i c hsmall y).lift i) v) : Ambient 1 → ℂ)=ᵐ[
          angularFrequencyMeasure 1]
      coordinatePartialInverse i (fun ξ =>
        (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ)*v ξ) y :=
  L2_coeFn_eq_of_integrable_pairing _ _ _
    (coordinatePartialInverse_integrable i hv y)
    (fun f => actualShiftMajorantCoordinateLift_gaussian_adjoint_inner hn hK t R M
      hR hscale hd e he a ha S hS hsum i c hc hsmall y f v)

end HighDimPolya

end
end

/-! ## Partial Plancherel for the all-shift Γ lift

The transverse adjoint is identified with the original one-dimensional
Plancherel inverse.  Its inverse is the full inverse integral along the
actual position line.  Global Γ membership follows from the already
proved mass theorem, not a new mass premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false

lemma sqrtMultiplier_memLp_two {d : ℕ} (F : Ambient d → ℝ)
    (hF : Continuous F) (hpos : ∀ ξ,0≤F ξ)
    (hi : Integrable F (angularFrequencyMeasure d)) :
    MemLp (fun ξ => (Real.sqrt (F ξ):ℂ)) 2 (angularFrequencyMeasure d) := by
  apply (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hF)).aestronglyMeasurable).mpr
  change Integrable (fun ξ => ‖(Real.sqrt (F ξ):ℂ)‖^2) _
  simpa only [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hpos _)] using hi

theorem angularFourierL2_adjoint_coordinatePartial {n : ℕ}
    (i : Fin (n+1)) {F : Ambient (n+1) → ℂ}
    (hF : Integrable F (angularFrequencyMeasure (n+1)))
    (y : Ambient n) (v : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hv : (v : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1]
      coordinatePartialInverse i F y) :
    (adjoint (angularFourierL2 1).toContinuousLinearMap v : Ambient 1 → ℂ)=ᵐ[volume]
      fun x => angularInverseIntegral F ((coordinateFrequencySplit i).symm (x,y)) := by
  have hvi : Integrable (v : Ambient 1 → ℂ) (angularFrequencyMeasure 1) :=
    (coordinatePartialInverse_integrable i hF y).congr hv.symm
  refine (angularFourierL2_adjoint_coeFn_of_integrable v hvi).trans ?_
  exact Filter.Eventually.of_forall fun x => by
    change angularInverseIntegral (v : Ambient 1 → ℂ) x=
      angularInverseIntegral F ((coordinateFrequencySplit i).symm (x,y))
    rw [show (coordinateFrequencySplit i).symm (x,y)=
        coordinatePositionLine i y (x 0) by rw [coordinatePositionLine,linePoint_coordinate],
      angularInverseIntegral_coordinatePositionLine i hF]
    unfold angularInverseIntegral
    apply integral_congr_ae
    exact hv.mono fun ξ hξ => by
      change planeWave ξ x*v ξ=
        planeWave ξ (linePoint (x 0))*coordinatePartialInverse i F y ξ
      rw [hξ,linePoint_coordinate]

variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 8*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (i : Fin ((n+K)+1)) (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/2)

theorem actualShiftMajorantCoordinateLift_partialPlancherel_of_integrable
    (y : Ambient (n+K)) (v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)))
    (hv : Integrable (fun ξ : Ambient ((n+K)+1) =>
      (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ)*v ξ)
        (angularFrequencyMeasure ((n+K)+1))) :
    (adjoint (angularFourierL2 1).toContinuousLinearMap
      (adjoint (boundedMultiplier (angularFrequencyMeasure 1) (lineGaussianClass c hc))
        (adjoint ((actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd
          e he a ha S hS hsum i c hsmall y).lift i) v)) : Ambient 1 → ℂ)=ᵐ[volume]
      fun x => angularInverseIntegral (fun ξ =>
        (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ)*v ξ)
          ((coordinateFrequencySplit i).symm (x,y)) :=
  angularFourierL2_adjoint_coordinatePartial i hv y _
    (actualShiftMajorantCoordinateLift_gaussian_adjoint_coeFn hn hK t R M hR hscale hd
      e he a ha S hS hsum i c hc hsmall y v hv)

include hK hR hd he ha hS hsum in
theorem sourceShiftMajorant_sqrt_memLp_two
    (hglobal : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) :
    MemLp (fun ξ : Ambient ((n+K)+1) =>
      (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ))
        2 (angularFrequencyMeasure ((n+K)+1)) :=
  sqrtMultiplier_memLp_two _
    (continuous_sourceShiftMajorant _ _ _ _ _ _ ha)
    (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha)
    (angular_sourceShiftMajorant_mass hK t R M hR hglobal (by nlinarith only [hd])
      e he a ha S hS hsum).1

theorem actualShiftMajorantCoordinateLift_partialPlancherel
    (hglobal : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (y : Ambient (n+K)) (v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))) :
    (adjoint (angularFourierL2 1).toContinuousLinearMap
      (adjoint (boundedMultiplier (angularFrequencyMeasure 1) (lineGaussianClass c hc))
        (adjoint ((actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd
          e he a ha S hS hsum i c hsmall y).lift i) v)) : Ambient 1 → ℂ)=ᵐ[volume]
      fun x => angularInverseIntegral (fun ξ =>
        (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ)*v ξ)
          ((coordinateFrequencySplit i).symm (x,y)) :=
  actualShiftMajorantCoordinateLift_partialPlancherel_of_integrable hn hK t R M hR hscale hd
    e he a ha S hS hsum i c hc hsmall y v
      ((sourceShiftMajorant_sqrt_memLp_two hK t R M hR hd e he a ha S hS hsum hglobal).integrable_mul
        (Lp.memLp v))

end HighDimPolya

end
end

/-! ## The Γ lift applied to the smooth heat-position lines

The fixed constant precedes all dimensions, domains, coordinate frames,
shift widths, position base points, and the smooth line functions.
This module proves the line estimate; it does not identify an arbitrary
multidimensional commutator with the integral over transverse lines.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ENNReal ComplexConjugate SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1000000 in
theorem sourceShiftMajorantSmoothFlatHigh_uniform_traceNorm
    (t : ℝ) (M : ℕ) (S : ℝ) (hS : 0<S)
    (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/2) (b δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ (n K : ℕ) (hn : 0<n) (hK : 1≤K)
      (R : ℝ) (hR : R^2=(K:ℝ)/2)
      (hscale : 8*shiftMajorantLiftExponent t M≤(K:ℝ))
      (hd : 4*K*(K+3)≤(n+K)+1)
      (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
      (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j) (hsum : ∑ j,a j≤S)
      (i : Fin ((n+K)+1)) (x y : Ambient (n+K))
      (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) (u du : ℝ → ℂ)
      (hσ : (σ : Ambient 1 → ℂ)=ᵐ[volume] fun z => u (z 0))
      (hu : Integrable u) (_hdu : Integrable du) (_hderiv : ∀ s,HasDerivAt u (du s) s),
      extendedTraceNorm (liftedSmoothPositionCommutator
        (actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
          S hS hsum i c hsmall x)
        (actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
          S hS hsum i c hsmall y) i i
        (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatHighClass b δ) σ)≤
          ENNReal.ofReal (radialWeylDensity ((n+K)+1)*C*(∫ s,‖du s‖)) := by
  have hD := hasCompactSupport_deriv_of_constant_tails
    (fun x => (flatSplitHigh b δ x:ℂ)) (b-δ) (b-δ/2) 0 1
    (fun x hx => by rw [flatSplitHigh_eq_zero hδ hx,Complex.ofReal_zero])
    (fun x hx => by rw [flatSplitHigh_eq_one hδ hx,Complex.ofReal_one])
  have hθ := contDiff_infty_iff_deriv.mp
    (Complex.ofRealCLM.contDiff.comp (contDiff_flatSplitHigh b δ) :
      ContDiff ℝ ∞ (fun x => (flatSplitHigh b δ x:ℂ)))
  let φ : 𝓢(ℝ,ℂ) := hD.toSchwartzMap hθ.2
  let D := (∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖lineGaussianL2 c hc‖*
    ‖lineGaussianL2 c hc‖
  refine ⟨((2*Real.pi)/Real.sqrt Real.pi)*shiftMajorantSliceConstant t M S*D,
    by dsimp only [D]; positivity [shiftMajorantSliceConstant_nonneg t M S],
    fun n K hn hK R hR hscale hd e he a ha hsum i x y σ u du hσ hu hdu hderiv => ?_⟩
  have ht := liftedSmoothPositionPrimitive_traceNorm_le
    (actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hsmall x)
    (actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hsmall y) i i _ _ (lineFlatHighClass b δ) _ _
    (lineGaussianClass_eq_L2 c hc) (lineGaussianClass_eq_L2 c hc)
    (lineGaussianClass_coordinate_memLp_top c hc) (lineGaussianClass_coordinate_memLp_top c hc)
    (fun s => (flatSplitHigh b δ s:ℂ)) (lineRealUnitClass_coeFn _ _ _) φ
    (fun s => (hθ.1 s).hasDerivAt) σ u du hσ hu hdu hderiv
  apply ht.trans_eq
  congr 1
  change Real.sqrt (angularSliceDensity ((n+K)+1)*shiftMajorantSliceConstant t M S)*
    Real.sqrt (angularSliceDensity ((n+K)+1)*shiftMajorantSliceConstant t M S)*D*
      (∫ s,‖du s‖)=_
  rw [← pow_two,Real.sq_sqrt (mul_nonneg
    (angularSliceDensity_nonneg (by omega)) (shiftMajorantSliceConstant_nonneg _ _ _))]
  unfold angularSliceDensity
  ring

def smoothHeatLineClass {n : ℕ} (Ω : Set (Ambient (n+1))) (hf : volume Ω<⊤)
    (i : Fin (n+1)) (y : Ambient n) :
    Lp ℂ ⊤ (volume : Measure (Ambient 1)) :=
  (memLp_top_of_bound
    (((continuous_iff_continuousAt.mpr fun s =>
        (smoothHeatLine_hasDerivAt hf i y s).continuousAt).comp
          (show Continuous (fun x : Ambient 1 => x 0) from by fun_prop)).aestronglyMeasurable)
    1 (Filter.Eventually.of_forall fun x => by
      change ‖smoothHeatLine Ω i y (x 0)‖≤1
      rw [smoothHeatLine,Complex.norm_real,smoothHeatPosition,Real.norm_of_nonneg
        (heatPositionCutoff_mem_Icc _).1]
      exact (heatPositionCutoff_mem_Icc _).2)).toLp (fun x => smoothHeatLine Ω i y (x 0))

theorem smoothHeatLineClass_actual {n : ℕ} (Ω : Set (Ambient (n+1)))
    (hf : volume Ω<⊤) (i : Fin (n+1)) (y : Ambient n) :
    (smoothHeatLineClass Ω hf i y : Ambient 1 → ℂ)=ᵐ[volume]
      fun x => smoothHeatLine Ω i y (x 0) :=
  MemLp.coeFn_toLp _

theorem smoothHeatLine_lifted_halfLine_inner_ae {n p q : ℕ}
    {Ω : Set (Ambient (n+1))} (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (i : Fin (n+1)) (A : Ambient n → CoordinateSliceWeight p)
    (B : Ambient n → CoordinateSliceWeight q) (j : Fin (p+1)) (k : Fin (q+1))
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1)) :
    ∀ᵐ y ∂volume,∀ (f : Lp ℂ 2 (angularFrequencyMeasure (q+1)))
      (g : Lp ℂ 2 (angularFrequencyMeasure (p+1))),
      ⟪g,liftedSmoothPositionCommutator (A y) (B y) j k G F Θ
        (smoothHeatLineClass Ω hf i y) f⟫_ℂ=
          ∫ a,smoothHeatLineDerivative Ω i y a*
            ⟪g,liftedHalfLineSymbolCommutator (A y) (B y) j k G F Θ a f⟫_ℂ := by
  filter_upwards [smoothHeatLine_integrable_ae hs hf i] with y hy
  exact fun f g => liftedSmoothPosition_halfLine_inner (A y) (B y) j k G F Θ _
    _ _ (smoothHeatLineClass_actual Ω hf i y) hy.1 hy.2
    (smoothHeatLine_hasDerivAt hf i y) f g

set_option maxHeartbeats 1000000 in
theorem sourceShiftMajorantHeatFlatHigh_line_traceNorm
    (t : ℝ) (M : ℕ) (S : ℝ) (hS : 0<S)
    (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/2) (b δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ (n K : ℕ) (hn : 0<n) (hK : 1≤K)
      (R : ℝ) (hR : R^2=(K:ℝ)/2)
      (hscale : 8*shiftMajorantLiftExponent t M≤(K:ℝ))
      (hd : 4*K*(K+3)≤(n+K)+1)
      (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
      (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j) (hsum : ∑ j,a j≤S)
      (i : Fin ((n+K)+1))
      (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
      ∀ᵐ y ∂volume,
      extendedTraceNorm (liftedSmoothPositionCommutator
        (actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
          S hS hsum i c hsmall y)
        (actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
          S hS hsum i c hsmall y) i i
        (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatHighClass b δ)
        (smoothHeatLineClass Ω hf i y))≤
          ENNReal.ofReal (radialWeylDensity ((n+K)+1)*C*
            (∫ s,‖smoothHeatLineDerivative Ω i y s‖)) := by
  obtain ⟨C,hC,hbound⟩ := sourceShiftMajorantSmoothFlatHigh_uniform_traceNorm
    t M S hS c hc hsmall b δ hδ
  refine ⟨C,hC,fun n K hn hK R hR hscale hd e he a ha hsum i Ω hs hf => ?_⟩
  filter_upwards [smoothHeatLine_integrable_ae hs hf i] with y hy
  exact hbound n K hn hK R hR hscale hd e he a ha hsum i y y
    (smoothHeatLineClass Ω hf i y) _ _ (smoothHeatLineClass_actual Ω hf i y)
    hy.1 hy.2 (smoothHeatLine_hasDerivAt hf i y)

theorem actualHeatLine_traceMajorant_integral {n : ℕ}
    {Ω : Set (Ambient (n+1))} (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (i : Fin (n+1)) (C : ℝ) :
    (∫ y : Ambient n,radialWeylDensity (n+1)*C*
      (∫ s,‖smoothHeatLineDerivative Ω i y s‖))=
      radialWeylDensity (n+1)*C*(∫ x,|smoothHeatGradient Ω x i|) := by
  rw [integral_const_mul,smoothHeatLineDerivative_L1_identity hs hf i]

end HighDimPolya

end
end
