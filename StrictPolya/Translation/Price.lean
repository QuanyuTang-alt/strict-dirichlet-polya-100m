/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Rademacher
public import StrictPolya.Frames.Cosine
public import StrictPolya.Rows.FrameTranslation
import Mathlib.Tactic

/-! # Frequency translation and the heat deficit -/

/-! ## Integer dilation of the time in the heat loss -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Translation
open Rows Real
variable {d : ℕ} {Ω : Set (Ambient d)}


theorem boundary_add (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (q r : Ambient d) :
    translationLoss Ω (q+r) ≤ translationLoss Ω q + translationLoss Ω r := by
  unfold translationLoss
  rw [← integral_add_right_eq_self (fun x => ‖translationDifference Ω r x‖) q,
    ← integral_add (translationDifference_integrable hs hf q).norm
      ((translationDifference_integrable hs hf r).norm.comp_add_right q)]
  apply integral_mono (translationDifference_integrable hs hf (q+r)).norm
    ((translationDifference_integrable hs hf q).norm.add
      ((translationDifference_integrable hs hf r).norm.comp_add_right q))
  intro x
  unfold translationDifference
  simp only [Pi.add_apply,← add_assoc]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem boundary_mul (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (n : ℕ) (q : Ambient d) :
    translationLoss Ω ((n:ℝ) • q) ≤ (n:ℝ) * translationLoss Ω q := by
  induction n with
  | zero => simp [translationLoss,translationDifference]
  | succ n ih =>
    rw [Nat.cast_succ,add_smul,one_smul,add_mul,one_mul]
    exact (boundary_add hs hf _ q).trans (add_le_add ih le_rfl)

def bell (q : Ambient d) := exp (-‖q‖^2)
def mass (d : ℕ) := (4 * π)^(-(d:ℝ) / 2)

theorem mass_pos (d : ℕ) : 0 < mass d := by unfold mass; positivity

theorem bell_integral (d : ℕ) : (∫ q, bell q ∂angularFrequencyMeasure d) = mass d := by
  have h := angular_integral_heat_phase (t := 1) (by norm_num) (0 : Ambient d)
  apply Complex.ofReal_injective
  simp only [inner_zero_left,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,neg_mul,
    integral_complex_ofReal,freeHeatKernel,mul_one,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,neg_zero,zero_div,Real.exp_zero] at h
  exact h

theorem bell_int (d : ℕ) : Integrable bell (angularFrequencyMeasure d) :=
  .of_integral_ne_zero (by rw [bell_integral]; exact (mass_pos d).ne')

theorem bell_cos (w : Ambient d) :
    (∫ q, bell q * cos ⟪w,q⟫_ℝ ∂angularFrequencyMeasure d) =
      mass d * exp (-‖w‖^2/4) := by
  have h := angular_integral_heat_phase (t := 1) (by norm_num) w
  simp only [neg_mul,one_mul,mul_one,freeHeatKernel] at h
  have hi : Integrable (fun q : Ambient d =>
      Complex.exp (↑⟪w,q⟫_ℝ * Complex.I) * (bell q : ℂ)) (angularFrequencyMeasure d) := by
    refine (bell_int d).mono' ?_ ?_
    · unfold bell; fun_prop
    · filter_upwards with q
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,bell,Real.norm_of_nonneg
        (exp_pos _).le]
  apply_fun Complex.re at h
  erw [← RCLike.re_to_complex,← integral_re hi] at h
  simpa only [RCLike.re_to_complex,Complex.ofReal_re,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_im,mul_zero,sub_zero,mass,bell,mul_comm (exp _) (cos _)] using! h

def stretch (a : ℝ) (q : Ambient d) := (2 * √a) • q

theorem bell_gap {a : ℝ} (ha : 0 ≤ a) (v : Ambient d) :
    (∫ q, bell q * (1-cos ⟪stretch a q,v⟫_ℝ) ∂angularFrequencyMeasure d) =
      mass d * (1-exp (-a * ‖v‖^2)) := by
  have he (q : Ambient d) : ⟪stretch a q,v⟫_ℝ = ⟪stretch a v,q⟫_ℝ := by
    simp [stretch,real_inner_smul_left,real_inner_comm q v]
  have hi : Integrable (fun q => bell q * cos ⟪stretch a v,q⟫_ℝ)
      (angularFrequencyMeasure d) :=
    (bell_int d).mul_bdd (by fun_prop)
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  simp_rw [he,mul_sub,mul_one]
  rw [integral_sub (bell_int d) hi,bell_integral,bell_cos,stretch,norm_smul,
    Real.norm_of_nonneg (by positivity),mul_pow,mul_pow,Real.sq_sqrt ha]
  ring_nf

theorem gap_bound (t : ℝ) : ‖1 - cos t‖ ≤ 2 := by
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  linarith only [neg_one_le_cos t]

theorem mul_gap_int {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {f : X → ℝ} {g : Y → ℝ} {k : X → Y → ℝ}
    (hi : Integrable f μ) (hj : Integrable g ν)
    (hk : Measurable (Function.uncurry k)) :
    Integrable (Function.uncurry fun x y => f x * (g y * (1-cos (k x y)))) (μ.prod ν) := by
  simpa only [Function.uncurry,mul_assoc] using!
    (hi.mul_prod hj).mul_bdd (g := fun u => 1 - cos (Function.uncurry k u))
      (measurable_const.sub hk.cos).aestronglyMeasurable (ae_of_all _ fun _ => gap_bound _)

theorem boundary_gauss (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun q => bell q * translationLoss Ω (stretch a q)) (angularFrequencyMeasure d) ∧
    phaseDensity d * (∫ q, bell q * translationLoss Ω (stretch a q) ∂angularFrequencyMeasure d) =
      2 * mass d * heatLoss Ω a := by
  have hi := mul_gap_int (bell_int d) (integrable_domainFourierIndicator_sq hs hf)
    (k := fun q v => ⟪stretch a q,v⟫_ℝ)
    (by unfold Function.uncurry stretch; fun_prop)
  have he (q : Ambient d) :
      bell q * translationLoss Ω (stretch a q) =
      2 * ∫ v, bell q * (‖domainFourierIndicator Ω v‖^2 *
        (1-cos ⟪stretch a q,v⟫_ℝ)) ∂angularFrequencyMeasure d := by
    rw [translationLoss_fourier hs hf,integral_const_mul]; ring
  simp_rw [he]
  refine ⟨hi.integral_prod_left.const_mul 2,?_⟩
  rw [integral_const_mul,integral_integral_swap hi]
  have he' (v : Ambient d) :
      (∫ q, bell q * (‖domainFourierIndicator Ω v‖^2 *
        (1-cos ⟪stretch a q,v⟫_ℝ)) ∂angularFrequencyMeasure d) =
      mass d * (‖domainFourierIndicator Ω v‖^2 * (1 - exp (-a * ‖v‖^2))) := by
    simp_rw [mul_left_comm (bell _) (‖domainFourierIndicator Ω v‖^2)]
    rw [integral_const_mul,bell_gap ha]
    ring
  simp_rw [he',integral_const_mul,heatLoss]
  ring

/-- Subadditivity of physical translations gives the linear loss bound
for dilating the standard deviation by an integer. -/
theorem heatLoss_scale (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    heatLoss Ω ((n:ℝ)^2 * a) ≤ (n:ℝ) * heatLoss Ω a := by
  obtain ⟨hi,he⟩ := boundary_gauss hs hf ha
  obtain ⟨hi',he'⟩ := boundary_gauss hs hf (mul_nonneg (sq_nonneg (n:ℝ)) ha)
  have h (q : Ambient d) : stretch ((n:ℝ)^2 * a) q = (n:ℝ) • stretch a q := by
    rw [stretch,stretch,Real.sqrt_mul (sq_nonneg _),sqrt_sq (by positivity),smul_smul]
    congr 1
    ring
  apply (mul_le_mul_iff_right₀ (mul_pos (show (0:ℝ)<2 by norm_num) (mass_pos d))).mp
  rw [mul_left_comm _ (n:ℝ),← he',← he,mul_left_comm (n:ℝ) (phaseDensity d),
    ← integral_const_mul (n:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (phaseDensity_nonneg _)
  apply integral_mono hi' (hi.const_mul (n:ℝ))
  intro q
  dsimp only
  rw [h,mul_left_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (boundary_mul hs hf n _) (exp_pos _).le

end Translation
end StrictPolya
end
end

/-! ## Supporting lines for the heat loss -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Translation
open Rows Real
variable {d : ℕ} {Ω : Set (Ambient d)}


def slopeW (a : ℝ) (v : Ambient d) := exp (-a * ‖v‖^2) * ‖v‖^2
def initW (a : ℝ) (v : Ambient d) := 1-exp (-a * ‖v‖^2) - slopeW a v * a

def slope (Ω : Set (Ambient d)) (a : ℝ) :=
  ∫ v, ‖domainFourierIndicator Ω v‖^2 * slopeW a v ∂angularFrequencyMeasure d

def init (Ω : Set (Ambient d)) (a : ℝ) :=
  ∫ v, ‖domainFourierIndicator Ω v‖^2 * initW a v ∂angularFrequencyMeasure d

theorem tangent (a t : ℝ) (v : Ambient d) :
    1-exp (-t * ‖v‖^2) ≤ initW a v + slopeW a v * t := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a*‖v‖^2 - t*‖v‖^2))
    (exp_pos (-a*‖v‖^2)).le
  rw [← exp_add,show -a * ‖v‖^2 + (a * ‖v‖^2 - t * ‖v‖^2) = -t * ‖v‖^2 by ring] at h
  unfold initW slopeW; linarith only [h]

theorem slopeW_nonneg (a : ℝ) (v : Ambient d) : 0 ≤ slopeW a v :=
  mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem initW_nonneg (a : ℝ) (v : Ambient d) : 0 ≤ initW a v := by
  simpa using tangent a 0 v

theorem init_nonneg (Ω : Set (Ambient d)) (a : ℝ) : 0 ≤ init Ω a :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (initW_nonneg _ _)

theorem slope_nonneg (Ω : Set (Ambient d)) (a : ℝ) : 0 ≤ slope Ω a :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (slopeW_nonneg _ _)

variable {a : ℝ} (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (ha : 0 < a)

include hs hf ha in
theorem slope_int : Integrable (fun v => ‖domainFourierIndicator Ω v‖^2 * slopeW a v)
    (angularFrequencyMeasure d) := by
  have hc := domainFourierIndicator_continuous hs hf
  refine (integrable_domainFourierIndicator_sq hs hf).mul_bdd (c := 1/a) ?_ ?_
  · unfold slopeW; fun_prop
  filter_upwards with v
  rw [Real.norm_of_nonneg (slopeW_nonneg _ _),slopeW,neg_mul,exp_neg,
    inv_mul_le_iff₀ (exp_pos _),← mul_div_assoc,mul_one,le_div_iff₀ ha,mul_comm]
  linarith [add_one_le_exp (a*‖v‖^2)]

include hs hf in
theorem init_int (h : 0 ≤ a) : Integrable (fun v => ‖domainFourierIndicator Ω v‖^2 * initW a v)
    (angularFrequencyMeasure d) := by
  have hc := domainFourierIndicator_continuous hs hf
  refine (integrable_domainFourierIndicator_sq hs hf).mul_bdd (c := 1) ?_ ?_
  · unfold initW slopeW; fun_prop
  filter_upwards with v
  rw [Real.norm_of_nonneg (initW_nonneg _ _),initW]
  exact (sub_le_self _ (mul_nonneg (slopeW_nonneg _ _) h)).trans
    (sub_le_self _ (exp_pos _).le)

include hs hf ha in
theorem tangent_eq : phaseDensity d * (init Ω a + slope Ω a * a) = heatLoss Ω a := by
  unfold init slope heatLoss
  rw [← integral_mul_const,← integral_add (init_int hs hf ha.le) ((slope_int hs hf ha).mul_const _)]
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  unfold initW
  ring

include hs hf ha in
theorem tangent_bound {t : ℝ} (ht : 0 ≤ t) :
    (∫ v, ‖domainFourierIndicator Ω v‖^2 *
      (1-exp (-t*‖v‖^2)) ∂angularFrequencyMeasure d) ≤ init Ω a + slope Ω a * t := by
  unfold init slope
  rw [← integral_mul_const,← integral_add (init_int hs hf ha.le) ((slope_int hs hf ha).mul_const _)]
  refine integral_mono (integrable_heatLoss hs hf ht)
    ((init_int hs hf ha.le).add ((slope_int hs hf ha).mul_const _)) ?_
  intro v
  simp only [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (tangent _ _ _) (sq_nonneg _)

end Translation
end StrictPolya
end
end

/-! ## Compactly supported locally Lipschitz symbols -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Translation
open Rows Real
variable {d : ℕ} {Ω : Set (Ambient d)}

open Metric
open scoped NNReal
variable {f : Ambient d → ℂ}


structure Regular (f : Ambient d → ℂ) : Prop where
  lip : LocallyLipschitz f
  supp : HasCompactSupport f

def partialD (f : Ambient d → ℂ) (i : Fin d) (x : Ambient d) :=
  fderiv ℝ f x (coordinate i)

theorem partialD_meas (f : Ambient d → ℂ) (i : Fin d) : Measurable (partialD f i) := by
  exact (ContinuousLinearMap.apply ℝ ℂ (coordinate i)).continuous.measurable.comp
    (measurable_fderiv ℝ f)

namespace Regular
variable (h : Regular f)
include h

theorem cont : Continuous f := h.lip.continuous

theorem int : Integrable f := h.cont.integrable_of_hasCompactSupport h.supp

theorem int_sq : Integrable (fun x => ‖f x‖^2) := by
  apply (h.cont.norm.pow 2).integrable_of_hasCompactSupport
  simpa only [pow_two] using! h.supp.norm.mul_right (f' := fun x => ‖f x‖)

theorem data : ∃ (R : ℝ) (C : ℝ≥0), tsupport f ⊆ closedBall 0 R ∧
    LipschitzOnWith C f (closedBall 0 (R+2)) := by
  obtain ⟨R,hR⟩ := h.supp.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 (R+2)) h.lip.locallyLipschitzOn
  exact ⟨R,C,hR,hC⟩

theorem diff : ∀ᵐ x, DifferentiableAt ℝ f x := by
  obtain ⟨R,C,hR,hC⟩ := h.data
  filter_upwards [hC.ae_differentiableWithinAt_of_mem (μ:=volume)] with x hx
  by_cases hx' : x ∈ tsupport f
  · have hb : closedBall (0:Ambient d) (R+2) ∈ 𝓝 x :=
      closedBall_mem_nhds_of_mem
        (mem_ball.mpr ((mem_closedBall.mp (hR hx')).trans_lt (by linarith)))
    exact (hx (mem_of_mem_nhds hb)).differentiableAt hb
  exact (HasFDerivAt.of_notMem_tsupport ℝ hx').differentiableAt

theorem partial_int (i : Fin d) :
    Integrable (partialD f i) ∧ Integrable (fun x => ‖partialD f i x‖^2) := by
  obtain ⟨R,C,hR,hC⟩ := h.data
  let K := tsupport f
  have hm : MeasurableSet K := h.supp.isCompact.measurableSet
  have hB (x) : ‖partialD f i x‖ ≤ K.indicator (fun _ => (C:ℝ)) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have hb : closedBall (0:Ambient d) (R+2) ∈ 𝓝 x :=
        closedBall_mem_nhds_of_mem
          (mem_ball.mpr ((mem_closedBall.mp (hR hx)).trans_lt (by linarith)))
      apply le_trans ((fderiv ℝ f x).le_opNorm (coordinate i))
      rw [Frames.coord_norm,mul_one]
      exact norm_fderiv_le_of_lipschitzOn ℝ hb hC
    simp [partialD,fderiv_of_notMem_tsupport ℝ hx,indicator_of_notMem hx]
  have hc (c : ℝ) : Integrable (K.indicator fun _ => c) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const h.supp.isCompact.measure_lt_top.ne)
  refine ⟨(hc C).mono' (partialD_meas f i).aestronglyMeasurable (ae_of_all _ hB),
    (hc ((C:ℝ)^2)).mono' (((partialD_meas f i).norm.pow_const 2).aestronglyMeasurable) ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2).trans_eq ?_
  by_cases hx : x ∈ K <;> simp [hx]

theorem difference_bound (i : Fin d) :
    ∃ b : Ambient d → ℝ, Integrable b ∧
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ x, ‖t⁻¹ • (f (x + t • coordinate i) - f x)‖ ≤ b x := by
  obtain ⟨R,C,hR,hC⟩ := h.data
  let K := closedBall (0:Ambient d) (R+1)
  refine ⟨K.indicator fun _ => (C:ℝ),
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne),?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 zero_lt_one),
    self_mem_nhdsWithin] with t ht ht' x
  have ht0 : t ≠ 0 := ht'
  have hv : ‖t • coordinate i‖ < 1 := by
    rw [norm_smul,Frames.coord_norm,mul_one]
    simpa only [mem_ball,dist_zero_right] using ht
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,norm_smul,norm_inv]
    have hx1 : ‖x‖ ≤ R+1 := by simpa only [K,mem_closedBall,dist_zero_right] using hx
    have ha : x + t • coordinate i ∈ closedBall (0:Ambient d) (R+2) := by
      rw [mem_closedBall,dist_zero_right]
      exact (norm_add_le _ _).trans (by linarith)
    have hb : x ∈ closedBall (0:Ambient d) (R+2) := by
      rw [mem_closedBall,dist_zero_right]; linarith
    have hh := hC.dist_le_mul _ ha _ hb
    rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul,Frames.coord_norm,mul_one] at hh
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr ht0)).mpr (hh.trans_eq (mul_comm _ _))
  have hx1 : R+1 < ‖x‖ := by simpa [K,mem_closedBall] using hx
  have h0 (y : Ambient d) (hy : R < ‖y‖) : f y = 0 := by
    by_contra hh
    have he := hR (subset_tsupport f hh)
    rw [mem_closedBall,dist_zero_right] at he; linarith
  have hx2 : R < ‖x + t • coordinate i‖ := by
    linarith [norm_sub_le (x + t • coordinate i) (t • coordinate i) |>.trans'
      (by rw [add_sub_cancel_right] : ‖x‖ ≤ ‖x + t • coordinate i - t • coordinate i‖)]
  rw [indicator_of_notMem hx,h0 _ hx2,h0 x (by linarith),sub_self,smul_zero,norm_zero]

end Regular

end Translation
end StrictPolya
end
end

/-! ## Plancherel identities for mass and gradient -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Translation
open Rows Real
variable {d : ℕ} {Ω : Set (Ambient d)}

open Metric
open scoped NNReal
variable {f : Ambient d → ℂ}


def factor (d : ℕ) : ℝ := ((2*π)^d)⁻¹
def dual (f : Ambient d → ℂ) (x : Ambient d) := factor d * ‖angularFourier f x‖^2

theorem factor_pos (d : ℕ) : 0 < factor d := by unfold factor; positivity

theorem dual_nonneg (f : Ambient d → ℂ) (x) : 0 ≤ dual f x :=
  mul_nonneg (factor_pos _).le (sq_nonneg _)

theorem pl_mass (hi : Integrable f) (hs : Integrable (fun ξ => ‖f ξ‖^2)) :
    Integrable (dual f) (angularFrequencyMeasure d) ∧
    (∫ x, dual f x ∂angularFrequencyMeasure d) =
      ∫ ξ, ‖f ξ‖^2 ∂angularFrequencyMeasure d := by
  constructor
  · have hp := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hs
    let v := angularFourierL2 d (hp.toLp f)
    have hv := (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)
    apply (hv.const_mul (factor d)).congr
    filter_upwards [angularFourierL2_coeFn_of_integrable (hp.toLp f) hi hp.coeFn_toLp] with x hx
    change v x = angularFourier f x at hx
    simp only [dual,hx]
  · simp only [dual,integral_const_mul,← l1_l2_plancherel hi hs]
    rw [angularFrequencyMeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
    rfl

namespace Regular
variable (h : Regular f)
include h

theorem partial_fourier (i : Fin d) (x : Ambient d) :
    angularFourier (partialD f i) x =
      ((x i : ℂ) * Complex.I) * angularFourier f x := by
  let phase (ξ : Ambient d) := Complex.exp (-(↑⟪ξ,x⟫_ℝ * Complex.I))
  let F (t : ℝ) (ξ : Ambient d) :=
    phase ξ * (t⁻¹ • (f (ξ + t • coordinate i) - f ξ))
  obtain ⟨b,hb,hb'⟩ := h.difference_bound i
  have hc := h.cont
  have ht : Tendsto (fun t => ∫ ξ, F t ξ) (𝓝[≠] 0)
      (𝓝 (angularFourier (partialD f i) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb ?_
    · exact Eventually.of_forall fun t => by unfold F phase; fun_prop
    · filter_upwards [hb'] with t ht
      filter_upwards with ξ
      have hu : ‖phase ξ‖ = 1 := by
        rw [show phase ξ = Complex.exp (↑(-⟪ξ,x⟫_ℝ) * Complex.I) by
          simp [phase],Complex.norm_exp_ofReal_mul_I]
      rw [show F t ξ = _ from rfl,norm_mul,hu,one_mul]
      exact ht ξ
    · filter_upwards [h.diff] with ξ hξ
      exact tendsto_const_nhds.mul
        ((hξ.hasFDerivAt.hasLineDerivAt (coordinate i)).tendsto_slope_zero)
  let g (t : ℝ) := Complex.exp (↑(t * x i) * Complex.I) * angularFourier f x
  have hg : HasDerivAt g (((x i : ℂ) * Complex.I) * angularFourier f x) 0 := by
    simpa only [g,id_eq,one_mul,zero_mul,Complex.ofReal_zero,Complex.exp_zero]
      using ((((hasDerivAt_id (0:ℝ)).mul_const (x i)).ofReal_comp.mul_const Complex.I).cexp.mul_const
        (angularFourier f x))
  apply tendsto_nhds_unique ht
  refine hg.tendsto_slope_zero.congr' (Eventually.of_forall fun t => ?_)
  have he : (∫ ξ, F t ξ) =
      t⁻¹ • angularFourier (fun ξ => f (ξ + t • coordinate i) - f ξ) x := by
    unfold F angularFourier phase
    simp_rw [mul_smul_comm,integral_smul]
  dsimp only
  rw [he,angularFourier_sub (h.int.comp_add_right _) h.int,angularFourier_translate,
    real_inner_smul_left,Frames.coord_inner]
  simp [g]

theorem dual_int : Integrable (dual f) (angularFrequencyMeasure d) :=
  (pl_mass h.int h.int_sq).1

theorem dual_mass : (∫ x, dual f x ∂angularFrequencyMeasure d) =
    ∫ ξ, ‖f ξ‖^2 ∂angularFrequencyMeasure d :=
  (pl_mass h.int h.int_sq).2

theorem dual_partial (i : Fin d) :
    Integrable (fun x => dual f x * (x i)^2) (angularFrequencyMeasure d) ∧
    (∫ x, dual f x * (x i)^2 ∂angularFrequencyMeasure d) =
      ∫ ξ, ‖partialD f i ξ‖^2 ∂angularFrequencyMeasure d := by
  have he (x) : dual f x * (x i)^2 = dual (partialD f i) x := by
    simp only [dual,h.partial_fourier,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_I,mul_one,mul_pow,sq_abs]
    ring
  simp_rw [he]
  exact pl_mass (h.partial_int i).1 (h.partial_int i).2

end Regular

def gradMass (f : Ambient d → ℂ) (ξ : Ambient d) := ∑ i, ‖partialD f i ξ‖^2

theorem gradMass_nonneg (f : Ambient d → ℂ) (ξ) : 0 ≤ gradMass f ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Regular.grad_int (h : Regular f) :
    Integrable (gradMass f) (angularFrequencyMeasure d) :=
  integrable_finsetSum _ fun i _ => (h.partial_int i).2.smul_measure ENNReal.ofReal_ne_top

theorem Regular.dual_grad (h : Regular f) :
    Integrable (fun x => dual f x * ‖x‖^2) (angularFrequencyMeasure d) ∧
    (∫ x, dual f x * ‖x‖^2 ∂angularFrequencyMeasure d) =
      ∫ ξ, gradMass f ξ ∂angularFrequencyMeasure d := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  have hi (i : Fin d) (_ : i ∈ Finset.univ) := (h.dual_partial i).1
  constructor
  · exact integrable_finsetSum _ hi
  unfold gradMass
  rw [integral_finsetSum _ hi]
  erw [integral_finsetSum _ (fun i _ => (h.partial_int i).2.smul_measure ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl (fun i _ => (h.dual_partial i).2)

end Translation
end StrictPolya
end
end

/-! ## Fourier representation of squared displacement costs -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 180000

namespace Translation
open Rows Real
variable {d : ℕ} {Ω : Set (Ambient d)}

open Metric
open scoped NNReal
variable {f : Ambient d → ℂ}

open Frames

def disp (f : Ambient d → ℂ) (v : Ambient d) :=
  ∫ ξ, ‖f ξ - f (ξ-v)‖^2 ∂angularFrequencyMeasure d

def expense (Ω : Set (Ambient d)) (f : Ambient d → ℂ) :=
  ∫ v, ‖domainFourierIndicator Ω v‖^2 * disp f v ∂angularFrequencyMeasure d

theorem expense_nonneg (Ω : Set (Ambient d)) (f : Ambient d → ℂ) : 0 ≤ expense Ω f :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

theorem Regular.disp_int (h : Regular f) (v : Ambient d) :
    Integrable (fun ξ => ‖f ξ - f (ξ-v)‖^2) := by
  have hp := (memLp_two_iff_integrable_sq_norm h.int.aestronglyMeasurable).mpr h.int_sq
  have ht := hp.sub (hp.comp_measurePreserving (measurePreserving_add_right volume (-v)))
  simpa only [sub_eq_add_neg,Pi.sub_apply,Function.comp_apply] using!
    (memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).mp ht

theorem Regular.disp_fourier (h : Regular f) (v : Ambient d) :
    disp f v = 2 * ∫ x, dual f x * (1-cos ⟪x,v⟫_ℝ) ∂angularFrequencyMeasure d := by
  let g (ξ : Ambient d) := f ξ - f (ξ + -v)
  have hv : Integrable g := h.int.sub (h.int.comp_add_right _)
  have he := (pl_mass hv (h.disp_int v)).2
  change (∫ x, dual g x ∂angularFrequencyMeasure d) = disp f v at he
  rw [← he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he' : angularFourier g x =
      (1 - Complex.exp (↑⟪-v,x⟫_ℝ * Complex.I)) * angularFourier f x := by
    rw [sub_mul,one_mul,← angularFourier_translate,← angularFourier_sub h.int
      (h.int.comp_add_right _)]
  rw [dual,he',norm_mul,mul_pow,phase_difference_sq,inner_neg_left,cos_neg,real_inner_comm,dual]
  ring

def integrand (Ω : Set (Ambient d)) (f : Ambient d → ℂ) (U : Frame d)
    (v x : Ambient d) :=
  ‖domainFourierIndicator Ω v‖^2 * (dual f x * (1-cos ⟪x,dir v U⟫_ℝ))

theorem Regular.expense_eq (h : Regular f) (Ω : Set (Ambient d)) (U : Frame d) :
    expense (domain U Ω) f =
      2 * ∫ v, ∫ x, integrand Ω f U v x ∂angularFrequencyMeasure d
        ∂angularFrequencyMeasure d := by
  rw [expense,transfer U Ω (disp f),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  change ‖domainFourierIndicator Ω v‖^2 * disp f (dir v U) = _
  rw [h.disp_fourier]
  unfold integrand
  rw [integral_const_mul,mul_left_comm]

theorem Regular.expense_eq' (h : Regular f) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (U : Frame d) :
    expense (domain U Ω) f =
      2 * ∫ u, integrand Ω f U u.1 u.2 ∂(angularFrequencyMeasure d).prod
        (angularFrequencyMeasure d) := by
  rw [h.expense_eq]
  congr 1
  exact integral_integral (mul_gap_int (integrable_domainFourierIndicator_sq hs hf)
    h.dual_int (k := fun v x => ⟪x,dir v U⟫_ℝ) (by
      unfold Function.uncurry dir; fun_prop))

theorem Regular.integrand_int (h : Regular f) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) :
    Integrable (Function.uncurry fun U (u : Ambient d × Ambient d) =>
      integrand Ω f U u.1 u.2)
      ((law d).prod ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d))) := by
  let k (x : Frame d × (Ambient d × Ambient d)) := ⟪x.2.2,dir x.2.1 x.1⟫_ℝ
  have hq : Continuous (fun x : Frame d × (Ambient d × Ambient d) => (x.1,x.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have hc' := (iso_symm_cont (d:=d)).comp hq
  have hc : Continuous k := by
    unfold k dir
    have hl : Continuous (fun x : Frame d × (Ambient d × Ambient d) => x.2.2) :=
      continuous_snd.snd
    simpa only [Function.comp_def] using! hl.inner (𝕜:=ℝ) hc'
  have hi := ((integrable_domainFourierIndicator_sq hs hf).mul_prod h.dual_int).comp_snd (law d)
  have hi' := hi.mul_bdd (g := fun x => 1 - cos (k x))
    (measurable_const.sub hc.measurable.cos).aestronglyMeasurable
    (ae_of_all _ fun _ => gap_bound _)
  simpa only [Function.uncurry,integrand,mul_assoc,k] using! hi'

theorem Regular.expense_int (h : Regular f) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Integrable (fun U => expense (domain U Ω) f) (law d) := by
  simp_rw [h.expense_eq' hs hf]
  exact (h.integrand_int hs hf).integral_prod_left.const_mul _

end Translation
end StrictPolya
end
end

/-! ## The averaged cost of translating a symbol -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Translation
open Rows Real
variable {d : ℕ} {Ω : Set (Ambient d)}

open Metric
open scoped NNReal
variable {f : Ambient d → ℂ}

open Frames

def bill (Ω : Set (Ambient d)) (a M D : ℝ) :=
  2.000002 * (init Ω a * M + (slope Ω a / (2 * (d:ℝ))) * D)

theorem bill_mono (Ω : Set (Ambient d)) (a : ℝ) {M D M' D' : ℝ}
    (hM : M ≤ M') (hD : D ≤ D') : bill Ω a M D ≤ bill Ω a M' D' :=
  mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hM (init_nonneg _ _))
    (mul_le_mul_of_nonneg_left hD (div_nonneg (slope_nonneg _ _) (by positivity)))) (by norm_num)

theorem pointwise (hd : 100000000 ≤ d) (Ω : Set (Ambient d)) (f : Ambient d → ℂ)
    (v x : Ambient d) :
    (∫ U, integrand Ω f U v x ∂law d) ≤
      1.000001 * (dual f x * (‖domainFourierIndicator Ω v‖^2 *
        (1-exp (-(‖x‖^2/(2*(d:ℝ))) * ‖v‖^2)))) := by
  unfold integrand
  rw [integral_const_mul,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mean_cos hd v x) (dual_nonneg _ _)) (sq_nonneg _)).trans_eq (by ring)


theorem integrated (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    {a : ℝ} (ha : 0 < a) (f : Ambient d → ℂ) (x : Ambient d) :
    (∫ v, (∫ U, integrand Ω f U v x ∂law d) ∂angularFrequencyMeasure d) ≤
      1.000001 * (init Ω a * dual f x +
        (slope Ω a / (2*(d:ℝ))) * (dual f x * ‖x‖^2)) := by
  have ht : 0 ≤ ‖x‖^2 / (2*(d:ℝ)) := by positivity
  have hi := ((integrable_heatLoss hs hf ht).const_mul (dual f x)).const_mul (1.000001:ℝ)
  have hn (v : Ambient d) (U : Frame d) : 0 ≤ integrand Ω f U v x := by
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (dual_nonneg _ _) (sub_nonneg.mpr (cos_le_one _)))
  refine (integral_mono_of_nonneg (ae_of_all _ fun v => integral_nonneg (hn v)) hi
    (ae_of_all _ fun v => pointwise hd Ω f v x)).trans ?_
  rw [integral_const_mul,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (tangent_bound hs hf ha ht) (dual_nonneg f x)) (by norm_num : (0:ℝ) ≤ 1.000001)).trans_eq
    (by ring)

/-- A linear estimate in the two energies, valid for any chosen heat time.
The same supporting line can be used for an entire family of symbols. -/
theorem Regular.expense_le (h : Regular f) (hd : 100000000 ≤ d)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) {a : ℝ} (ha : 0 < a) :
    (∫ U, expense (domain U Ω) f ∂law d) ≤
      bill Ω a (∫ ξ, ‖f ξ‖^2 ∂angularFrequencyMeasure d)
        (∫ ξ, gradMass f ξ ∂angularFrequencyMeasure d) := by
  have hi := h.integrand_int hs hf
  have hx := h.dual_int.const_mul (init Ω a)
  have hy := h.dual_grad.1.const_mul (slope Ω a / (2*(d:ℝ)))
  have hu := (hx.add hy).const_mul (1.000001:ℝ)
  simp_rw [h.expense_eq' hs hf,integral_const_mul]
  erw [integral_integral_swap hi, integral_prod_symm _ hi.integral_prod_right]
  refine (mul_le_mul_of_nonneg_left (integral_mono
    hi.integral_prod_right.integral_prod_right hu
      (fun x => integrated hd hs hf ha f x)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hx hy,integral_const_mul,integral_const_mul,
    h.dual_mass,h.dual_grad.2]
  unfold bill
  ring

end Translation
end StrictPolya
end
end

/-! ## Choosing the comparison heat time -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Translation
open Rows Real
variable {d : ℕ} {Ω : Set (Ambient d)}


theorem bill_add (Ω : Set (Ambient d)) (a M D M' D' : ℝ) :
    bill Ω a (M+M') (D+D') = bill Ω a M D + bill Ω a M' D' := by
  unfold bill; ring

theorem bill_sum {ι : Type*} (s : Finset ι) (Ω : Set (Ambient d))
    (a : ℝ) (M D : ι → ℝ) :
    (∑ i ∈ s, bill Ω a (M i) (D i)) =
      bill Ω a (∑ i ∈ s, M i) (∑ i ∈ s, D i) := by
  simp only [bill,mul_add,Finset.mul_sum,Finset.sum_add_distrib]

theorem bill_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (Ω : Set (Ambient d)) (a : ℝ) {M D : X → ℝ}
    (hM : Integrable M μ) (hD : Integrable D μ) :
    (∫ x, bill Ω a (M x) (D x) ∂μ) =
      bill Ω a (∫ x, M x ∂μ) (∫ x, D x ∂μ) := by
  unfold bill
  rw [integral_const_mul,integral_add (hM.const_mul _) (hD.const_mul _),
    integral_const_mul,integral_const_mul]

theorem bill_int {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (Ω : Set (Ambient d)) (a : ℝ) {M D : X → ℝ}
    (hM : Integrable M μ) (hD : Integrable D μ) :
    Integrable (fun x => bill Ω a (M x) (D x)) μ :=
  ((hM.const_mul _).add (hD.const_mul _)).const_mul _

theorem bill_nonneg (Ω : Set (Ambient d)) (a : ℝ) {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) :
    0 ≤ bill Ω a M D := by
  simpa only [bill,mul_zero,add_zero] using bill_mono Ω a hM hD

def price (A D : ℝ) := 2.001 * (A + √(2*A*D))

variable (hd : 0 < d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    {m A D : ℝ} (hm : 0 ≤ m) (hA : 0 < A) (hD : 0 < D)

include hd hs hf hm hA hD

omit hm in
theorem bill_scale :
    bill Ω (D/(2*A)) (m * phaseDensity d * A) (d * m * phaseDensity d * D) =
      2.000002 * (m * A * heatLoss Ω (D/(2*A))) := by
  rw [← tangent_eq hs hf (by positivity : 0 < D/(2*A))]
  unfold bill
  field_simp

theorem bill_ceiling {n : ℕ} (hn : 2*D/A ≤ (n:ℝ)^2) :
    bill Ω (D/(2*A)) (m * phaseDensity d * A) (d * m * phaseDensity d * D) ≤
      m * heatLoss Ω (1/4) * (2.001 * A * n) := by
  rw [bill_scale hd hs hf hA hD]
  have hlt : D/(2*A) ≤ (n:ℝ)^2 * (1/4) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hA).mp hn]
  have he := (heatLoss_mono hs hf (by positivity : 0 ≤ D/(2*A)) hlt).trans
    (heatLoss_scale hs hf (by norm_num : (0:ℝ) ≤ 1/4) n)
  refine (mul_le_mul (by norm_num : (2.000002:ℝ) ≤ 2.001)
    (mul_le_mul_of_nonneg_left he (mul_nonneg hm hA.le))
    (mul_nonneg (mul_nonneg hm hA.le) (heatLoss_nonneg _ (by positivity)))
    (by norm_num)).trans_eq ?_
  ring

theorem bill_sqrt :
    bill Ω (D/(2*A)) (m * phaseDensity d * A) (d * m * phaseDensity d * D) ≤
      m * heatLoss Ω (1/4) * price A D := by
  let n := ⌈√(2*D/A)⌉₊
  have hn : 2*D/A ≤ (n:ℝ)^2 :=
    (sqrt_le_left (by positivity)).mp (Nat.le_ceil _)
  apply (bill_ceiling hd hs hf hm hA hD hn).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hm (heatLoss_nonneg _ (by norm_num)))
  have he : A * √(2*D/A) = √(2*A*D) := by
    rw [← sqrt_sq hA.le,← sqrt_mul (sq_nonneg _),sqrt_sq hA.le]
    congr 1
    field_simp
  unfold price
  have h := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (sqrt_nonneg (2*D/A))) hA
  rw [mul_add,he] at h
  unfold n
  linarith

theorem bill_two (h : D ≤ 2*A) :
    bill Ω (D/(2*A)) (m * phaseDensity d * A) (d * m * phaseDensity d * D) ≤
      m * heatLoss Ω (1/4) * (4.002 * A) := by
  refine (bill_ceiling hd hs hf hm hA hD (n:=2) ?_).trans_eq ?_
  · rw [div_le_iff₀ hA]
    norm_num; linarith
  · push_cast; ring

end Translation
end StrictPolya
end
end
