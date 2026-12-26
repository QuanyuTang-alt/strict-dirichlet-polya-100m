/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import StrictPolya.Average.Regularized
public import StrictPolya.Geometry.EllipseIntegrals
public import StrictPolya.Trace.Cone

/-! # Contour deformation and comparison of counts -/

/-! ## The fundamental theorem on a rectangle -/

@[expose] public section
noncomputable section
namespace StrictPolya
open ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b c d : ℝ} {F G K : ℝ → ℝ → E}

omit [CompleteSpace E] in
lemma swap_integrals (h : ContinuousOn (Function.uncurry K) (uIcc a b ×ˢ uIcc c d)) :
    (∫ x in a..b, ∫ y in c..d, K x y) = ∫ y in c..d, ∫ x in a..b, K x y :=
  intervalIntegral_intervalIntegral_swap
    ((h.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

/-- Integration of two equal partial derivatives, used both in the resolvent
calculus and in the deformation of an arc. -/
theorem rectangle_integral
    (h : ContinuousOn (Function.uncurry K) (uIcc a b ×ˢ uIcc c d))
    (hf : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc c d, HasDerivAt (fun s => F s y) (K x y) x)
    (hg : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc c d, HasDerivAt (G x) (K x y) y) :
    (∫ y in c..d, F b y - F a y) = ∫ x in a..b, G x d - G x c := by
  refine Eq.trans ?_ ((swap_integrals h).symm.trans ?_)
  · apply intervalIntegral.integral_congr
    intro y hy
    have ht : ContinuousOn (fun x => K x y) (uIcc a b) :=
      h.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx => ⟨hx,hy⟩
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hf x hx y hy) ht.intervalIntegrable).symm
  apply intervalIntegral.integral_congr
  intro x hx
  have ht : ContinuousOn (K x) (uIcc c d) :=
    h.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨hx,hy⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (hg x hx) ht.intervalIntegrable

end StrictPolya
end
end

/-! ## Contour deformation by vertical segments

The same proof applies to ellipses and to the parabola. It uses
ordinary real derivatives of the parametrization, including at both ends.
-/

@[expose] public section
noncomputable section
namespace StrictPolya
open ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Average

/-- A differentiable parametrization of an arc from −1 to 1.
The ordinate is multiplied by the homotopy parameter s. -/
structure Arc where
  a : ℝ
  b : ℝ
  le : a ≤ b
  x : ℝ → ℝ
  y : ℝ → ℝ
  dx : ℝ → ℝ
  dy : ℝ → ℝ
  hx : ∀ t, HasDerivAt x (dx t) t
  hy : ∀ t, HasDerivAt y (dy t) t
  hdx : Continuous dx
  hdy : Continuous dy
  xa : x a = -1
  xb : x b = 1
  ya : y a = 0
  yb : y b = 0

namespace Arc

variable (Z : Arc)

def lift (s t : ℝ) : ℂ := Z.x t + (s : ℂ) * (Z.y t * Complex.I)

def vel (s t : ℝ) : ℂ := Z.dx t + (s : ℂ) * (Z.dy t * Complex.I)

def vert (t : ℝ) : ℂ := Z.y t * Complex.I

def mixed (t : ℝ) : ℂ := Z.dy t * Complex.I

def region := {w | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc Z.a Z.b, Z.lift s t = w}

lemma mem_region {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc Z.a Z.b) :
    Z.lift s t ∈ Z.region := ⟨s,hs,t,ht,rfl⟩

lemma mem_arc {t : ℝ} (ht : t ∈ Icc Z.a Z.b) :
    Z.lift 1 t ∈ Z.region := Z.mem_region (right_mem_Icc.mpr zero_le_one) ht

lemma mem_segment {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : (t:ℂ) ∈ Z.region := by
  have hh : Continuous Z.x := continuous_iff_continuousAt.mpr fun s => (Z.hx s).continuousAt
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc Z.le hh.continuousOn
    (show t ∈ Icc (Z.x Z.a) (Z.x Z.b) by rwa [Z.xa,Z.xb])
  exact ⟨0, left_mem_Icc.mpr zero_le_one,r,hr,by simp [lift, hr']⟩

lemma cx : Continuous Z.x := continuous_iff_continuousAt.mpr fun t => (Z.hx t).continuousAt
lemma cy : Continuous Z.y := continuous_iff_continuousAt.mpr fun t => (Z.hy t).continuousAt

lemma clift : Continuous (Function.uncurry Z.lift) := by
  have := Z.cx
  have := Z.cy
  unfold Function.uncurry lift
  fun_prop

lemma cvel : Continuous (Function.uncurry Z.vel) := by
  have := Z.hdx
  have := Z.hdy
  unfold Function.uncurry vel
  fun_prop

lemma d_vert (t : ℝ) : HasDerivAt Z.vert (Z.mixed t) t :=
  (Z.hy t).ofReal_comp.mul_const Complex.I

lemma d_lift (s t : ℝ) : HasDerivAt (Z.lift s) (Z.vel s t) t :=
  (Z.hx t).ofReal_comp.add ((Z.d_vert t).const_mul (s:ℂ))

lemma d_s (s t : ℝ) : HasDerivAt (fun r => Z.lift r t) (Z.vert t) s := by
  simpa only [Complex.ofReal_one, one_mul] using!
    (((hasDerivAt_id' s).ofReal_comp.mul_const (Z.vert t)).const_add (Z.x t:ℂ))

lemma d_vel (s t : ℝ) : HasDerivAt (fun r => Z.vel r t) (Z.mixed t) s := by
  simpa only [Complex.ofReal_one, one_mul] using!
    (((hasDerivAt_id' s).ofReal_comp.mul_const (Z.mixed t)).const_add (Z.dx t:ℂ))

variable {f : ℂ → ℂ}

def jac (f : ℂ → ℂ) (s t : ℝ) :=
  Z.mixed t * f (Z.lift s t) + Z.vel s t * (deriv f (Z.lift s t) * Z.vert t)

lemma cjac (hf : AnalyticOnNhd ℂ f Z.region) :
    ContinuousOn (Function.uncurry (Z.jac f)) (uIcc (0:ℝ) 1 ×ˢ uIcc Z.a Z.b) := by
  rw [uIcc_of_le zero_le_one, uIcc_of_le Z.le]
  have h : MapsTo (Function.uncurry Z.lift) (Icc (0:ℝ) 1 ×ˢ Icc Z.a Z.b) Z.region :=
    fun _ hp => Z.mem_region hp.1 hp.2
  have hm : Continuous Z.mixed := by have := Z.hdy; unfold mixed; fun_prop
  have hv : Continuous Z.vert := continuous_iff_continuousAt.mpr fun t => (Z.d_vert t).continuousAt
  exact ((hm.comp continuous_snd).continuousOn.mul
    (hf.continuousOn.comp Z.clift.continuousOn h)).add
    (Z.cvel.continuousOn.mul ((hf.deriv.continuousOn.comp Z.clift.continuousOn h).mul
      (hv.comp continuous_snd).continuousOn))

lemma deform (hf : AnalyticOnNhd ℂ f Z.region) :
    (∫ t in (-1:ℝ)..1, f t) = ∫ t in Z.a..Z.b, Z.vel 1 t * f (Z.lift 1 t) := by
  have hh {s t : ℝ} (hs : s ∈ uIcc (0:ℝ) 1) (ht : t ∈ uIcc Z.a Z.b) :
      Z.lift s t ∈ Z.region := by
    rw [uIcc_of_le zero_le_one] at hs
    rw [uIcc_of_le Z.le] at ht
    exact Z.mem_region hs ht
  have he := rectangle_integral
    (F := fun s t => Z.vel s t * f (Z.lift s t))
    (G := fun s t => Z.vert t * f (Z.lift s t))
    (Z.cjac hf)
    (fun s hs t ht => (Z.d_vel s t).mul
      ((hf _ (hh hs ht)).differentiableAt.hasDerivAt.comp s (Z.d_s s t)))
    (fun s hs t ht => ((Z.d_vert t).mul
      ((hf _ (hh hs ht)).differentiableAt.hasDerivAt.comp t (Z.d_lift s t))).congr_deriv
        (by simp only [jac, Function.comp_apply]; ring))
  have hi (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable (fun t => Z.vel s t * f (Z.lift s t)) volume Z.a Z.b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le Z.le]
    exact (Z.cvel.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (hf.continuousOn.comp (continuous_iff_continuousAt.mpr fun t =>
        (Z.d_lift s t).continuousAt).continuousOn fun _ ht => Z.mem_region hs ht)
  rw [intervalIntegral.integral_sub (hi 1 (right_mem_Icc.mpr zero_le_one))
    (hi 0 (left_mem_Icc.mpr zero_le_one))] at he
  simp only [vert, Z.yb, Z.ya, Complex.ofReal_zero, zero_mul, sub_self,
    intervalIntegral.integral_zero, sub_eq_zero] at he
  rw [he]
  have hg : ContinuousOn (fun r : ℝ => f r) (Z.x '' uIcc Z.a Z.b) := by
    apply hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
    rintro _ ⟨t,ht,rfl⟩
    rw [uIcc_of_le Z.le] at ht
    exact ⟨0,left_mem_Icc.mpr zero_le_one,t,ht,by simp [lift]⟩
  have hx := intervalIntegral.integral_deriv_smul_comp' (fun t _ => Z.hx t)
    Z.hdx.continuousOn hg
  rw [Z.xa,Z.xb] at hx
  simpa only [vel, lift, Function.comp_apply, Complex.ofReal_zero, zero_mul, add_zero,
    ← Complex.coe_smul, smul_eq_mul] using hx.symm

end Arc
end Average
end StrictPolya
end
end

/-! ## Probability law of a main shift -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000


/-- Law of any one of the main coordinates, with either choice of sign. -/
def shiftLaw : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (shiftDensity x))

instance : IsProbabilityMeasure shiftLaw := by
  constructor
  rw [shiftLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal shiftDensity_integrable
      (Eventually.of_forall shiftDensity_nonneg), shiftDensity_integral, ENNReal.ofReal_one]

theorem ae_shiftLaw : ∀ᵐ x ∂shiftLaw, x ∈ Icc (-1:ℝ) 1 := by
  apply (ae_withDensity_iff shiftDensity_continuous.measurable.ennreal_ofReal).2
  filter_upwards with x hx
  exact by_contra fun h => hx (by simp [shiftDensity,h])

theorem ae_shiftLaw_abs : ∀ᵐ x ∂shiftLaw, |x| ≤ 1 := ae_shiftLaw.mono fun _ hx => abs_le.mpr hx

theorem shiftLaw_neg : Measure.map (fun x : ℝ => -x) shiftLaw = shiftLaw := by
  have hm : Measurable (fun x : ℝ => -x) := measurable_neg
  ext s hs
  rw [Measure.map_apply hm hs, shiftLaw, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  have he := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
    (f := fun x => ENNReal.ofReal (shiftDensity x)) hs
  simpa only [shiftDensity_neg] using he shiftDensity_continuous.measurable.ennreal_ofReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_shiftLaw (f : ℝ → E) :
    (∫ x, f x ∂shiftLaw) = ∫ x in Icc (-1:ℝ) 1, shiftDensity x • f x := by
  rw [shiftLaw, integral_withDensity_eq_integral_toReal_smul
    shiftDensity_continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (shiftDensity_nonneg _)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [shiftDensity,hx]

theorem interval_shiftLaw (f : ℝ → E) :
    (∫ x, f x ∂shiftLaw) = ∫ x in (-1:ℝ)..1, shiftDensity x • f x := by
  rw [integral_shiftLaw, intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]

theorem analytic_shiftKernel (x : ℂ) : AnalyticAt ℂ shiftKernel x :=
  (analyticAt_const (v := (3003:ℂ)/2048)).mul
    ((analyticAt_const.sub (analyticAt_id.pow 2)).pow 6)

theorem shiftKernel_real {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : shiftKernel x = shiftDensity x := by
  simp [shiftKernel,shiftDensity,hx]

namespace Average.Arc

def weight (Z : Arc) (t : ℝ) : ℂ := shiftKernel (Z.lift 1 t) * Z.vel 1 t

variable {f : ℂ → ℂ} (Z : Arc)

theorem deform_shift (hf : AnalyticOnNhd ℂ f Z.region) :
    (∫ t : ℝ, f t ∂shiftLaw) = ∫ t in Z.a..Z.b, Z.weight t * f (Z.lift 1 t) := by
  have h := Z.deform (f := fun w => shiftKernel w * f w)
    (fun x hx => (analytic_shiftKernel x).mul (hf x hx))
  rw [interval_shiftLaw]
  refine Eq.trans ?_ (h.trans ?_)
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    dsimp only
    rw [← Complex.coe_smul, shiftKernel_real ht]
    rfl
  apply intervalIntegral.integral_congr
  intro t _
  unfold weight
  ring

theorem weight_continuous : Continuous Z.weight := by
  have h := continuous_iff_continuousAt.mpr fun x => (analytic_shiftKernel x).continuousAt
  exact (h.comp (Z.clift.comp (continuous_const.prodMk continuous_id))).mul
    (Z.cvel.comp (continuous_const.prodMk continuous_id))

theorem continuous_weighted (hf : AnalyticOnNhd ℂ f Z.region) :
    ContinuousOn (fun t => Z.weight t * f (Z.lift 1 t)) (uIcc Z.a Z.b) := by
  rw [uIcc_of_le Z.le]
  exact Z.weight_continuous.continuousOn.mul (hf.continuousOn.comp
    (continuous_iff_continuousAt.mpr fun t => (Z.d_lift 1 t).continuousAt).continuousOn
    fun _ ht => Z.mem_arc ht)

end Average.Arc
end StrictPolya
end
end

/-! ## Moving a quadratic form of the resolvent to a contour -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Average
open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}


theorem analytic_resolvent {F : ℂ → H →L[ℂ] H} {w : ℂ}
    (hf : AnalyticAt ℂ F w) (hu : z ∈ resolventSet ℂ (F w)) :
    AnalyticAt ℂ (fun v => resolvent (F v) z) w := by
  have hh : IsUnit (algebraMap ℂ _ z - F w) := hu
  exact (analyticAt_inverse (𝕜 := ℂ) hh.unit).comp_of_eq
    ((analyticAt_const (v := algebraMap ℂ _ z)).sub hf) rfl

variable {U : ℂ → H →L[ℂ] H} {Z : Arc} {D : H →L[ℂ] H}

theorem analytic_rowR {w : ℂ} (h : AnalyticAt ℂ U w) (hu : z ∈ resolventSet ℂ (D*U w)) :
    AnalyticAt ℂ (fun v => rowR z D (U v)) w :=
  h.mul (analytic_resolvent ((analyticAt_const (v := D)).mul h) hu)

theorem analytic_form {w : ℂ} (h : AnalyticAt ℂ U w) (x y : H) :
    AnalyticAt ℂ (fun v => ⟪x,U v y⟫_ℂ) w :=
  (((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)).analyticAt (U w)).comp h

theorem integrable_shift {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ContinuousOn f (Icc (-1:ℝ) 1)) : Integrable f shiftLaw := by
  rw [← Measure.restrict_eq_self_of_ae_mem ae_shiftLaw]
  exact hf.integrableOn_compact isCompact_Icc

theorem form_deform {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Z.region) :
    (∫ b : ℝ, -(f b).im / π ∂shiftLaw) =
      ∫ b in Z.a..Z.b, -(Z.weight b * f (Z.lift 1 b)).im / π := by
  have hi : Integrable (fun b : ℝ => f b) shiftLaw :=
    integrable_shift (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun _ ht => Z.mem_segment ht)
  have ht := (Z.continuous_weighted hf).intervalIntegrable (μ := volume)
  rw [integral_div, integral_neg, intervalIntegral.integral_div, intervalIntegral.integral_neg]
  have hL := Complex.imCLM.integral_comp_comm hi
  have hR := Complex.imCLM.intervalIntegral_comp_comm ht
  simp only [Complex.imCLM_apply] at hL hR
  rw [hL,hR,Z.deform_shift hf]

/-- The conditional estimate, tested on one vector. The hypotheses on
the weight are only needed on the open arc. -/
theorem contour_bound (hd : IsCompactOperator D) (hs : Dissipative D) (hz : z ≠ 0)
    (hU : AnalyticOnNhd ℂ U Z.region) (hu : ∀ w ∈ Z.region, UpperForm z (U w))
    (x : H) {g : ℝ → ℝ} (hi : IntervalIntegrable g volume Z.a Z.b)
    (hb : ∀ t ∈ Ioo Z.a Z.b, ∃ q, 0 ≤ q ∧
      ReciprocalBound z (U (Z.lift 1 t)) x q ∧
      (‖Z.weight t‖ + (Z.weight t).re) / 2 * q / π ≤ g t) :
    (∫ b : ℝ, -(⟪x,rowR z D (U b) x⟫_ℂ).im / π ∂shiftLaw) ≤ ∫ t in Z.a..Z.b, g t := by
  have hm (w : ℂ) (hw : w ∈ Z.region) := row_mem hd hs hz (hu w hw)
  have hf : AnalyticOnNhd ℂ (fun v => ⟪x,rowR z D (U v) x⟫_ℂ) Z.region :=
    fun w hw => analytic_form (analytic_rowR (hU w hw) (hm w hw)) _ _
  rw [form_deform hf]
  apply intervalIntegral.integral_mono_on_of_le_Ioo Z.le
    ((Z.continuous_weighted hf).im.neg.div_const π).intervalIntegrable hi
  intro t ht
  obtain ⟨q,hq,hb',hg⟩ := hb t ht
  have hw := Z.mem_arc (Ioo_subset_Icc_self ht)
  exact (div_le_div_of_nonneg_right
    (rowR_slope (hm _ hw) hs (hu _ hw) hq hb' (Z.weight t)) pi_pos.le).trans hg

/-- A version for absolute bounds, including the traces of differentiated
resolvent defects. -/
theorem contour_norm_bound {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Z.region)
    {g : ℝ → ℝ} (hi : IntervalIntegrable g volume Z.a Z.b)
    (hb : ∀ t ∈ Ioo Z.a Z.b, ‖Z.weight t‖ * ‖f (Z.lift 1 t)‖ ≤ g t) :
    ‖∫ b : ℝ, f b ∂shiftLaw‖ ≤ ∫ t in Z.a..Z.b, g t := by
  rw [Z.deform_shift hf]
  apply (intervalIntegral.norm_integral_le_integral_norm Z.le).trans
  apply intervalIntegral.integral_mono_on_of_le_Ioo Z.le
    (Z.continuous_weighted hf).norm.intervalIntegrable hi
  intro t ht
  rw [norm_mul]
  exact hb t ht

end Average
end StrictPolya
end
end

/-! ## Variation in a trace class direction

The identity comes from integration over a rectangle. It only uses
operator norm differentiation and fixed bounded trace functionals.
-/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Average
open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}


lemma trace_deriv (ha : Nuclear A) {f : ℝ → H →L[ℂ] H} {s : ℝ} (hf : HasDerivAt f B s) :
    HasDerivAt (fun r => tr (f r * A)) (tr (B*A)) s :=
  ((traceFun ha).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hf

lemma trace_line (ha : Nuclear A) (hb : Nuclear B) (L : H →L[ℂ] H) (s : ℝ) :
    tr (L * (A + s • B)) = tr (L * A) + s • tr (L * B) := by
  rw [mul_add, mul_smul_comm, tr_add (ha.mul_left L) (nuclear_real (hb.mul_left L) s),
    tr_real, ← Complex.coe_smul (E := ℂ)]
  rfl

theorem trace_line_deriv (ha : Nuclear A) (hb : Nuclear B)
    {f : ℝ → H →L[ℂ] H} {s : ℝ} {v : H →L[ℂ] H} (hf : HasDerivAt f v s) :
    HasDerivAt (fun r => tr (f r * (A + r • B)))
      (tr (v * (A + s • B)) + tr (f s * B)) s := by
  simp_rw [trace_line ha hb]
  refine ((trace_deriv ha hf).add ((hasDerivAt_id' s).smul (trace_deriv hb hf))).congr_deriv ?_
  rw [one_smul, add_assoc]

/-- The common mixed derivative of the two trace integrands. -/
def cross (B L D : H →L[ℂ] H) (t : ℝ) : ℂ :=
  tr ((t • (L * D * L) + L) * B)

lemma cross_eq (hd : Nuclear A) (hb : Nuclear B) (L : H →L[ℂ] H) (t : ℝ) :
    tr (L * (t • B) * L * A) + tr (L * B) = cross B L A t := by
  unfold cross
  rw [add_mul, smul_mul_assoc, tr_add (nuclear_real (hb.mul_left _) t) (hb.mul_left _),
    mul_smul_comm, smul_mul_assoc, smul_mul_assoc, tr_real, tr_real]
  congr 2
  rw [mul_assoc (L * B), tr_mul_comm (hd.mul_left L) (L * B), ← mul_assoc]

theorem cross_left (ha : Nuclear A) (hb : Nuclear B) (hs : IsSelfAdjoint A)
    (ht : IsSelfAdjoint B) (hz : 0 < z.im) (s t : ℝ) :
    HasDerivAt (fun r => tr (resolvent (t • (A + r • B)) z * (A + r • B)))
      (cross B (resolvent (t • (A + s • B)) z) (A + s • B) t) s := by
  have h : HasDerivAt (fun r : ℝ => t • (A + r • B)) (t • B) s := by
    simpa only [one_smul] using! (((hasDerivAt_id' s).smul_const B).const_add A).const_smul t
  refine (trace_line_deriv ha hb (resolvent_deriv h
    (upper_mem (sa_real (hs.add (sa_real ht s)) t) hz))).congr_deriv ?_
  exact cross_eq (ha.add (nuclear_real hb s)) hb _ _

theorem cross_right (hb : Nuclear B) (hs : IsSelfAdjoint A) (hz : 0 < z.im) (t : ℝ) :
    HasDerivAt (fun r : ℝ => tr ((r • resolvent (r • A) z) * B))
      (cross B (resolvent (t • A) z) A t) t := by
  have h : HasDerivAt (fun r : ℝ => r • A) A t := by
    simpa only [one_smul] using! (hasDerivAt_id' t).smul_const A
  have hk := (hasDerivAt_id' t).smul (resolvent_deriv h (upper_mem (sa_real hs t) hz))
  rw [one_smul] at hk
  exact trace_deriv hb hk

theorem continuous_cross (hb : Nuclear B) (hs : IsSelfAdjoint A)
    (ht : IsSelfAdjoint B) (hz : 0 < z.im) :
    Continuous (fun p : ℝ × ℝ =>
      cross B (resolvent (p.2 • (A + p.1 • B)) z) (A + p.1 • B) p.2) := by
  let L (p : ℝ × ℝ) := resolvent (p.2 • (A + p.1 • B)) z
  have hl : Continuous L := resolvent_continuous (by fun_prop)
    (fun p => sa_real (hs.add (sa_real ht p.1)) p.2) hz
  exact (traceFun hb).continuous.comp
    (show Continuous (fun p : ℝ × ℝ => p.2 • (L p * (A + p.1 • B) * L p) + L p) by fun_prop)


theorem trace_ray_continuous (ha : Nuclear A) (hs : IsSelfAdjoint A) (hz : 0 < z.im) :
    Continuous (fun t : ℝ => tr (resolvent (t • A) z * A)) :=
  (traceFun ha).continuous.comp (ray_continuous hs hz)

theorem trace_line_continuous (hb : Nuclear B) (hs : IsSelfAdjoint A)
    (ht : IsSelfAdjoint B) (hz : 0 < z.im) :
    Continuous (fun s : ℝ => tr (resolvent (A + s • B) z * B)) :=
  (traceFun hb).continuous.comp (resolvent_continuous (by fun_prop)
    (fun s => hs.add (sa_real ht s)) hz)

/-- Integrated perturbation formula. -/
theorem regularized_diff (ha : Nuclear A) (hb : Nuclear B) (hs : IsSelfAdjoint A)
    (ht : IsSelfAdjoint B) (hz : 0 < z.im) (a b : ℝ) :
    regularized z (A + b • B) - regularized z (A + a • B) =
      ∫ s in a..b, -(tr (resolvent (A + s • B) z * B)).im / π := by
  have he := rectangle_integral
    (F := fun s t : ℝ => tr (resolvent (t • (A + s • B)) z * (A + s • B)))
    (G := fun s t : ℝ => tr ((t • resolvent (t • (A + s • B)) z) * B))
    (K := fun s t : ℝ => cross B (resolvent (t • (A + s • B)) z) (A + s • B) t)
    (a := a) (b := b) (c := 0) (d := 1)
    (continuous_cross hb hs ht hz).continuousOn
    (fun s _ t _ => cross_left ha hb hs ht hz s t)
    (fun s _ t _ => cross_right hb (hs.add (sa_real ht s)) hz t)
  have hi (s : ℝ) := (trace_ray_continuous (ha.add (nuclear_real hb s)) (hs.add (sa_real ht s))
    hz).intervalIntegrable (μ := volume) (0:ℝ) 1
  have hzero : tr (0 : H →L[ℂ] H) = 0 := by simp [tr]
  simp only [one_smul, zero_smul, zero_mul, hzero, sub_zero] at he
  rw [intervalIntegral.integral_sub (hi b) (hi a)] at he
  rw [regularized_eq (ha.add (nuclear_real hb b)) (hs.add (sa_real ht b)) hz,
    regularized_eq (ha.add (nuclear_real hb a)) (hs.add (sa_real ht a)) hz,
    ← sub_div, neg_sub_neg, ← neg_sub, ← Complex.sub_im, he, intervalIntegral.integral_div,
    intervalIntegral.integral_neg]
  rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm
    ((trace_line_continuous hb hs ht hz).intervalIntegrable a b)]
  rfl

theorem regularized_add (ha : Nuclear A) (hb : Nuclear B) (hs : IsSelfAdjoint A)
    (ht : IsSelfAdjoint B) (hz : 0 < z.im) :
    regularized z (A+B) - regularized z A =
      ∫ s in (0:ℝ)..1, -(tr (resolvent (A + s • B) z * B)).im / π := by
  simpa only [zero_smul, one_smul, add_zero] using regularized_diff ha hb hs ht hz 0 1

theorem regularized_deriv (ha : Nuclear A) (hb : Nuclear B) (hs : IsSelfAdjoint A)
    (ht : IsSelfAdjoint B) (hz : 0 < z.im) (s : ℝ) :
    HasDerivAt (fun t : ℝ => regularized z (A + t • B))
      (-(tr (resolvent (A + s • B) z * B)).im / π) s := by
  have hc := ((trace_line_continuous hb hs ht hz).im.neg.div_const π)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (0:ℝ) s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine (hd.add_const (regularized z (A + (0:ℝ) • B))).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun t => (sub_eq_iff_eq_add.mp (regularized_diff ha hb hs ht hz 0 t))


end Average
end StrictPolya
end
end

/-! ## A family of rows with a single random coordinate -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Average
open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}


/-- A family of self-adjoint contractions on the support of the shift law. -/
structure Family (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  T : ℝ → H →L[ℂ] H
  cont : ContinuousOn T (Icc (-1:ℝ) 1)
  sa : ∀ b ∈ Icc (-1:ℝ) 1, IsSelfAdjoint (T b)
  bound : ∀ b ∈ Icc (-1:ℝ) 1, ‖T b‖ ≤ 1

/-- The real linear functional giving the nonnegative Poisson kernel
on the upper half-plane resolvent. -/
def extract : ℂ →L[ℝ] ℝ := (-π⁻¹) • Complex.imCLM

lemma extract_apply (w : ℂ) : extract w = -w.im / π := by
  simp only [extract, smul_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

namespace Family
variable (F : Family H)

def mat (A : H →L[ℂ] H) (b : ℝ) := F.T b * A * F.T b
def response (z : ℂ) (A : H →L[ℂ] H) (b : ℝ) := F.T b * resolvent (F.mat A b) z * F.T b

lemma mat_self (hs : IsSelfAdjoint A) {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) :
    IsSelfAdjoint (F.mat A b) := sandwich_sa (F.sa b hb) hs

lemma mat_nuclear (ha : Nuclear A) (b : ℝ) : Nuclear (F.mat A b) :=
  (ha.mul_left _).mul_right _

lemma mat_line (A B : H →L[ℂ] H) (b s : ℝ) :
    F.mat (A + s • B) b = F.mat A b + s • F.mat B b := by
  simp only [mat, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

lemma response_eq (ha : IsCompactOperator A) (hs : IsSelfAdjoint A) (hz : 0 < z.im)
    {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) :
    F.response z A b = rowR z A (F.T b * F.T b) :=
  (rowR_real ha hs (F.sa b hb) hz).symm

lemma continuous_response {X : Type*} [TopologicalSpace X] {s : Set X}
    {b : X → ℝ} {D : X → H →L[ℂ] H} {w : X → ℂ}
    (hb : ContinuousOn b s) (hm : MapsTo b s (Icc (-1:ℝ) 1))
    (hd : ContinuousOn D s) (hs : ∀ x ∈ s, IsSelfAdjoint (D x))
    (hw : ContinuousOn w s) (hz : ∀ x ∈ s, 0 < (w x).im) :
    ContinuousOn (fun x => F.response (w x) (D x) (b x)) s := by
  have ht := F.cont.comp hb hm
  have hA := (ht.mul hd).mul ht
  refine (ht.mul ?_).mul ht
  intro x hx
  have hu := upper_mem (F.mat_self (hs x hx) (hm hx)) (hz x hx)
  have hu' : IsUnit (algebraMap ℂ _ (w x) - F.mat (D x) (b x)) := hu
  have hi : ContinuousAt Ring.inverse (algebraMap ℂ _ (w x) - F.mat (D x) (b x)) :=
    (analyticAt_inverse (𝕜 := ℂ) hu'.unit).continuousAt
  exact hi.comp_continuousWithinAt (f := fun y => algebraMap ℂ _ (w y) - F.mat (D y) (b y))
    ((((algebraMapCLM ℂ (H →L[ℂ] H)).continuous.comp_continuousOn hw).sub hA) x hx)

lemma response_integrable (hs : IsSelfAdjoint A) (hz : 0 < z.im) :
    Integrable (F.response z A) shiftLaw :=
  integrable_shift (F.continuous_response (b := id) continuousOn_id (mapsTo_id _)
    continuousOn_const (fun _ _ => hs) continuousOn_const (fun _ _ => hz))

/-- A pointwise-in-level version of the conditional resolvent bound. -/
def Bound (z : ℂ) (W : H →L[ℂ] H) (c : ℝ) : Prop :=
  ∀ A, Nuclear A → IsSelfAdjoint A → ∀ x : H,
    (∫ b, extract ⟪x,F.response z A b x⟫_ℂ ∂shiftLaw) ≤ c * (⟪x,W x⟫_ℂ).re

lemma bound_trace {W : H →L[ℂ] H} {c : ℝ} (hf : F.Bound z W c)
    (ha : Nuclear A) (hs : IsSelfAdjoint A) (hb : Nuclear B) (hp : B.IsPositive)
    (hz : 0 < z.im) :
    (∫ b, extract (tr (F.response z A b * B)) ∂shiftLaw) ≤ c * (tr (W*B)).re := by
  let r := c • Complex.reCLM
  let L := ∫ b, F.response z A b ∂shiftLaw
  have hi := F.response_integrable hs hz
  have he (g : (H →L[ℂ] H) →L[ℂ] ℂ) :
      (∫ b, extract (g (F.response z A b)) ∂shiftLaw) = extract (g L) :=
    (extract.comp (g.restrictScalars ℝ)).integral_comp_comm hi
  refine (he (traceFun hb)).trans_le (trace_form_le hb hp L W extract r ?_)
  intro x
  let g := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x)
  exact (he g).symm.trans_le (hf A ha hs x)

end Family
end Average
end StrictPolya
end
end

/-! ## Integrating a change of the regularized count -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Average
open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}

namespace Family
variable (F : Family H)


def rate (z : ℂ) (A B : H →L[ℂ] H) (b s : ℝ) : ℝ :=
  extract (tr (F.response z (A + s • B) b * B))

lemma rate_integrable (hb : Nuclear B) (hs : IsSelfAdjoint A)
    (ht : IsSelfAdjoint B) (hz : 0 < z.im) :
    Integrable (Function.uncurry (F.rate z A B))
      (shiftLaw.prod (volume.restrict (Icc (0:ℝ) 1))) := by
  rw [← Measure.restrict_eq_self_of_ae_mem ae_shiftLaw, Measure.prod_restrict]
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hc := F.continuous_response (s := Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (b := Prod.fst) (D := fun p => A + p.2 • B) continuous_fst.continuousOn
    (fun _ h => h.1) (by fun_prop) (fun p _ => hs.add (sa_real ht p.2))
    continuousOn_const (fun _ _ => hz)
  exact (extract.continuous.comp (traceFun hb).continuous).comp_continuousOn hc

lemma rate_eq (hb : Nuclear B) (A : H →L[ℂ] H) (z : ℂ) (b s : ℝ) :
    F.rate z A B b s = -(tr (resolvent (F.mat A b + s • F.mat B b) z * F.mat B b)).im / π := by
  rw [rate, response, extract_apply, ← F.mat_line]
  let L := resolvent (F.mat (A + s • B) b) z
  let T := F.T b
  change -(tr (T * L * T * B)).im / π = -(tr (L * (T * B * T))).im / π
  rw [mul_assoc T L, mul_assoc T, tr_mul_comm (hb.mul_left _) T]
  simp only [mul_assoc]

lemma regularized_increment (ha : Nuclear A) (hb : Nuclear B) (hs : IsSelfAdjoint A)
    (ht : IsSelfAdjoint B) (hz : 0 < z.im) :
    (fun b => regularized z (F.mat (A+B) b) - regularized z (F.mat A b)) =ᵐ[shiftLaw]
      (fun b => ∫ s in Icc (0:ℝ) 1, F.rate z A B b s) := by
  filter_upwards [ae_shiftLaw] with b h
  have he : F.mat (A+B) b = F.mat A b + F.mat B b := by simp [mat,mul_add,add_mul]
  rw [he, regularized_add (F.mat_nuclear ha b) (F.mat_nuclear hb b)
    (F.mat_self hs h) (F.mat_self ht h) hz, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]
  simp_rw [F.rate_eq hb]

lemma regularized_integrable (ha : Nuclear A) (hs : IsSelfAdjoint A) (hz : 0 < z.im) :
    Integrable (fun b => regularized z (F.mat A b)) shiftLaw := by
  have hi := (F.rate_integrable ha (IsSelfAdjoint.zero _) hs hz).integral_prod_left
  have hh := F.regularized_increment Nuclear.zero ha (IsSelfAdjoint.zero _) hs hz
  refine hi.congr ?_
  simpa only [Function.uncurry_apply_pair, zero_add, mat, mul_zero, zero_mul,
    regularized, tr, zero_apply, inner_zero_right, tsum_zero, Complex.zero_im, neg_zero,
    zero_div, sub_zero] using hh.symm

lemma regularized_order {W : H →L[ℂ] H} (hf : F.Bound z W 1)
    (ha : Nuclear A) (hb : Nuclear B) (hs : IsSelfAdjoint A) (hp : B.IsPositive)
    (hz : 0 < z.im) :
    (∫ b, regularized z (F.mat (A+B) b) ∂shiftLaw) -
      (∫ b, regularized z (F.mat A b) ∂shiftLaw) ≤ (tr (W*B)).re := by
  have ht := hp.isSelfAdjoint
  rw [← integral_sub (F.regularized_integrable (ha.add hb) (hs.add ht) hz)
      (F.regularized_integrable ha hs hz),
    integral_congr_ae (F.regularized_increment ha hb hs ht hz)]
  have hi := F.rate_integrable hb hs ht hz
  rw [integral_integral_swap hi]
  apply le_trans (b := ∫ _ in Icc (0:ℝ) 1, (tr (W*B)).re)
  · apply setIntegral_mono_on hi.integral_prod_right (integrable_const _) measurableSet_Icc
    intro s _
    simpa only [one_mul] using! F.bound_trace hf (ha.add (nuclear_real hb s))
      (hs.add (sa_real ht s)) hb hp hz
  simp [Real.volume_real_Icc]

end Family
end Average
end StrictPolya
end
end

/-! ## Passing the conditional resolvent estimate to inclusive counts -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Average
open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}

namespace Family
variable (F : Family H)


/-- The count restricted to the family, regarded as a real random variable. -/
def n (A : H →L[ℂ] H) (y b : ℝ) : ℝ := compactInclusiveCount (F.mat A b) y

lemma edge_small {y : ℝ} (hy : 0 < y) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ 2 * (y/4) ≤ (edge y r).re := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos hy))] with r hr hr'
  exact ⟨hr, by rw [edge_re]; linarith⟩

lemma regularized_majorant (ha : Nuclear A) (hs : IsSelfAdjoint A) {y : ℝ} (hy : 0 < y) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ b ∈ Icc (-1:ℝ) 1,
      ‖regularized (edge y r) (F.mat A b)‖ ≤ C := by
  obtain ⟨C,_,hc⟩ := sandwich_uniform ha
  refine ⟨(y/4)⁻¹ * C, ?_⟩
  filter_upwards [edge_small hy] with r hr b hb
  rw [Real.norm_eq_abs]
  exact (regularized_abs_le (F.mat_nuclear ha b) (F.mat_self hs hb)
    (edge_upper y hr.1) (by positivity) hr.2).trans
      (mul_le_mul_of_nonneg_left (hc _ _ (F.bound b hb) (F.bound b hb)) (by positivity))

lemma regularized_tendsto_ae (ha : Nuclear A) (hs : IsSelfAdjoint A) {y : ℝ} (hy : 0 < y) :
    ∀ᵐ b ∂shiftLaw, Tendsto (fun r => regularized (edge y r) (F.mat A b))
      (𝓝[>] 0) (𝓝 (F.n A y b)) :=
  ae_shiftLaw.mono fun b hb => tendsto_regularized (F.mat_nuclear ha b) (F.mat_self hs hb) hy

theorem n_integrable (ha : Nuclear A) (hs : IsSelfAdjoint A) {y : ℝ} (hy : 0 < y) :
    Integrable (F.n A y) shiftLaw := by
  obtain ⟨C,hC⟩ := F.regularized_majorant ha hs hy
  let R (r b : ℝ) := if 0 < r then regularized (edge y r) (F.mat A b) else 0
  have hm (r : ℝ) : AEStronglyMeasurable (R r) shiftLaw := by
    by_cases h : 0 < r
    · simpa only [R,h,↓reduceIte] using
        (F.regularized_integrable ha hs (edge_upper y h)).aestronglyMeasurable
    · simp only [R,h,↓reduceIte]
      exact aestronglyMeasurable_const
  have hl := F.regularized_tendsto_ae ha hs hy
  refine (integrable_const C).mono' (aestronglyMeasurable_of_tendsto_ae (𝓝[>] 0) hm ?_) ?_
  · filter_upwards [hl] with b hb
    refine hb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (ite_eq_left (show 0 < r from hr)).symm
  filter_upwards [hl,ae_shiftLaw] with b hb hb'
  exact le_of_tendsto hb.norm (hC.mono fun _ h => h b hb')

theorem tendsto_regularized_mean (ha : Nuclear A) (hs : IsSelfAdjoint A) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun r => ∫ b, regularized (edge y r) (F.mat A b) ∂shiftLaw)
      (𝓝[>] 0) (𝓝 (∫ b, F.n A y b ∂shiftLaw)) := by
  obtain ⟨C,hC⟩ := F.regularized_majorant ha hs hy
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrable_const C) (F.regularized_tendsto_ae ha hs hy)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (F.regularized_integrable ha hs (edge_upper y hr)).aestronglyMeasurable
  exact hC.mono fun _ h => ae_shiftLaw.mono h

theorem order {W : H →L[ℂ] H} (hf : ∀ᶠ r in 𝓝[>] 0, F.Bound (edge 1 r) W 1)
    (ha : Nuclear A) (hb : Nuclear B) (hs : IsSelfAdjoint A) (hp : B.IsPositive) :
    (∫ b, F.n (A+B) 1 b - F.n A 1 b ∂shiftLaw) ≤ (tr (W*B)).re := by
  have hc := ha.add hb
  have ht := hs.add hp.isSelfAdjoint
  rw [integral_sub (F.n_integrable hc ht zero_lt_one) (F.n_integrable ha hs zero_lt_one)]
  refine le_of_tendsto ((F.tendsto_regularized_mean hc ht zero_lt_one).sub
    (F.tendsto_regularized_mean ha hs zero_lt_one)) ?_
  filter_upwards [hf,self_mem_nhdsWithin] with r hr hr'
  exact F.regularized_order hr ha hb hs hp (edge_upper _ hr')

end Family
end Average
end StrictPolya
end
end
