/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Filters
public import StrictPolya.Channel.Phase
public import StrictPolya.Frames.Invariant
public import StrictPolya.Level.Limit
import Mathlib.Tactic

/-! # Channel counts and the two sides of each comparison -/

/-! ## The uncompressed logarithm at real shifts -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
variable (L : Channel d n)

variable (hs : MeasurableSet Ω)
local notation "U" => LinearIsometry.toContinuousLinearMap (inclusion hs n)
local notation "V" => LinearIsometry.toContinuousLinearMap (domainFourierIsometry hs)

open Average
variable (f : C(K,ℝ)) {z : ℂ}

def liftR (K : Set (Ambient d)) [CompactSpace K] : C(K,ℝ) →L[ℝ] Operator d n :=
  ((L.lift K).restrictScalars ℝ).comp (complexify K)

theorem liftR_def : L.liftR K f = L.lift K (complexify K f) := rfl

theorem liftR_real : L.liftR K f = L.raise (realSymbol f).op := by
  rw [← actR_eq];rfl

theorem self : IsSelfAdjoint (L.liftR K f) := by
  change adjoint (L.liftR K f) = _
  rw [liftR_real,raise_adj,RealSymbol.adjoint_op]

def radial (hi : 0 < z.im) (t : ℝ) : C(K,ℂ) where
  toFun x := (f x:ℂ) / (z - ↑(t*f x))
  continuous_toFun := by fun_prop (disch := intro; exact upper_ne hi _)

omit [CompactSpace K] in
theorem radial_cont (hi : 0 < z.im) : Continuous (radial f hi) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [Function.uncurry_def,radial,ContinuousMap.coe_mk]
  fun_prop (disch := intro; exact upper_ne hi _)

theorem along (hi : 0 < z.im) (t : ℝ) :
    resolvent (t • L.liftR K f) z * L.liftR K f = L.lift K (radial f hi t) := by
  rw [← map_smul, liftR_def, liftR_def]
  apply L.resolvent_mul
  · rw [← liftR_def,map_smul]
    exact upper_mem (sa_real (L.self f) _) hi
  intro x
  exact mul_div_cancel₀ _ (upper_ne hi (t * f x))

def logSymbol (hi : 0 < z.im) : C(K,ℂ) :=
  ∫ t in (0:ℝ)..1, radial f hi t

theorem logSymbol_apply (hi : 0 < z.im) (ξ : Ambient d) :
    extract (Multipliers.extend (logSymbol f hi) ξ) =
      step z (Multipliers.extend f ξ) := by
  by_cases h : ξ ∈ K
  · let E : C(K,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (⟨ξ,h⟩ : K)
    rw [extend_mem _ h,extend_mem _ h,step_ray hi]
    change extract (E (∫ t in (0:ℝ)..1, radial f hi t)) = _
    rw [← E.intervalIntegral_comp_comm ((radial_cont f hi).intervalIntegrable _ _),
      ← extract.intervalIntegral_comp_comm (f:=fun t => E (radial f hi t)) ((E.continuous.comp (radial_cont f hi)).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [extract_apply, E, ContinuousMap.evalCLM_apply, radial, ContinuousMap.coe_mk]
  · rw [extend_out _ h,extend_out _ h,step_zero,map_zero]

theorem ray_lift (hi : 0 < z.im) :
    ray z (L.liftR K f) * L.liftR K f = L.lift K (logSymbol f hi) := by
  let E := (ContinuousLinearMap.mul ℂ (Operator d n)).flip (L.liftR K f)
  change E (∫ t in (0:ℝ)..1, resolvent (t • L.liftR K f) z) = _
  rw [← E.intervalIntegral_comp_comm ((ray_continuous (L.self f) hi).intervalIntegrable _ _),
    logSymbol,← (L.lift K).intervalIntegral_comp_comm ((radial_cont f hi).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun t _ => L.along f hi t

end Channel
end StrictPolya
end
end

/-! ## Regularized and inclusive counts in a localized channel -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
variable (L : Channel d n)

variable (hs : MeasurableSet Ω)
local notation "U" => LinearIsometry.toContinuousLinearMap (inclusion hs n)
local notation "V" => LinearIsometry.toContinuousLinearMap (domainFourierIsometry hs)

open Average
variable (f : C(K,ℝ)) {z : ℂ}


def relative (y : ℝ) :=
  (compactInclusiveCount (Defect.sand (L.localized hs K) (L.liftR K f)) y : ℝ) -
    realVolume Ω * ∫ ξ, (if y ≤ Multipliers.extend f ξ then (1:ℝ) else 0)
      ∂angularFrequencyMeasure d

def smooth (r y : ℝ) :=
  extract (Defect.value (L.localized hs K) (L.liftR K f) (edge y r))

omit [CompactSpace K] in
theorem free_step_bound (z : ℂ) (ξ : Ambient d) :
    ‖step z (Multipliers.extend f ξ)‖ ≤ K.indicator (fun _ => (1:ℝ)) ξ := by
  by_cases h : ξ ∈ K
  · rw [indicator_of_mem h,Real.norm_eq_abs];exact step_abs_le _ _
  · rw [indicator_of_notMem h,extend_out _ h,step_zero,norm_zero]

theorem cap_int (K : Set (Ambient d)) [CompactSpace K] :
    Integrable (K.indicator fun _ => (1:ℝ)) (angularFrequencyMeasure d) :=
  (integrable_indicator_iff (compact K).measurableSet).mpr (integrableOn_const (angular_lt K).ne)

theorem free_limit {y : ℝ} (hy : 0 < y) :
    Tendsto (fun r => ∫ ξ, step (edge y r) (Multipliers.extend f ξ)
        ∂angularFrequencyMeasure d) (𝓝[>] 0)
      (𝓝 (∫ ξ, (if y ≤ Multipliers.extend f ξ then (1:ℝ) else 0) ∂angularFrequencyMeasure d)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_
    (Eventually.of_forall fun r => ae_of_all _ (free_step_bound f (edge y r)))
    (cap_int K) (ae_of_all _ fun ξ => step_inclusive hy _)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ((step_continuous (edge_upper y hr)).measurable.comp
    (extend_measurable f)).aestronglyMeasurable

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem free_trace (hi : 0 < z.im) :
    extract (tr (Defect.sand (L.localized hs K) (ray z (L.liftR K f) * L.liftR K f))) =
      realVolume Ω * ∫ ξ, step z (Multipliers.extend f ξ) ∂angularFrequencyMeasure d := by
  rw [L.ray_lift f hi,sand,trace,← Complex.real_smul,map_smul,smul_eq_mul,
    ← extract.integral_comp_comm (compact_int _)]
  simp_rw [logSymbol_apply]

theorem smooth_eq {y r : ℝ} (hr : 0 < r) :
    L.smooth hs f r y = regularized (edge y r) (Defect.sand (L.localized hs K) (L.liftR K f)) -
      realVolume Ω * ∫ ξ, step (edge y r) (Multipliers.extend f ξ) ∂angularFrequencyMeasure d := by
  rw [smooth, Defect.value_eq, L.free_trace hs f (edge_upper y hr)]

theorem limit {y : ℝ} (hy : 0 < y) :
    Tendsto (fun r => L.smooth hs f r y) (𝓝[>] 0) (𝓝 (L.relative hs f y)) := by
  have h := tendsto_regularized (Defect.sand_nuclear (L.finite hs K) _)
    (Defect.sand_self _ (L.self f)) hy
  apply (h.sub ((free_limit f hy).const_mul (realVolume Ω))).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (L.smooth_eq hs f hr).symm

end Channel
end StrictPolya
end
end

/-! ## Uniform bounds before the level parameter tends to zero -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
variable (L : Channel d n)

variable (hs : MeasurableSet Ω)
local notation "U" => LinearIsometry.toContinuousLinearMap (inclusion hs n)
local notation "V" => LinearIsometry.toContinuousLinearMap (domainFourierIsometry hs)

open Average
variable (f : C(K,ℝ)) {z : ℂ}

open Defect

theorem traceNorm_bound [IsFiniteMeasure (volume.restrict Ω)] (A : Operator d n) :
    (extendedTraceNorm (Defect.sand (L.localized hs K) A)).toReal ≤
      ‖A‖ * energy (L.localized hs K) := by
  have h := extendedTraceNorm_adjoint_sandwich_contraction (L.localized hs K)
    (referenceBasis (DomainRows Ω n)) A (ContinuousLinearMap.id ℂ _)
    (L.finite hs K) norm_id_le
  rw [comp_id] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg))

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem uniform {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : X → C(K,ℝ)} (hc : Continuous F) :
    ∃ C, ∀ r ∈ Level.small, ∀ y ∈ Level.band, ∀ x, ‖L.smooth hs (F x) r y‖ ≤ C := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (((L.liftR K).continuous.comp hc).continuousOn)
  refine ⟨(0.4:ℝ)⁻¹ * (M * energy (L.localized hs K)) +
    ‖realVolume Ω‖ * (∫ ξ, K.indicator (fun _ => (1:ℝ)) ξ ∂angularFrequencyMeasure d),?_⟩
  intro r hr y hy x
  rw [smooth_eq _ _ _ hr.1]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [Real.norm_eq_abs]
    have h := Level.lower_edge hy hr.2
    apply (regularized_abs_le (sand_nuclear (L.finite hs K) _)
      (sand_self _ (L.self (F x))) (Average.edge_upper y hr.1)
      (by norm_num : (0:ℝ) < 0.4) (by rw [edge_re];linarith)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (L.traceNorm_bound hs _).trans (mul_le_mul_of_nonneg_right (hM x trivial) (en_pos _))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_integral_le_of_norm_le (cap_int K) (ae_of_all _ (free_step_bound (F x) _)))
      (norm_nonneg _)

theorem smooth_cont {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {F : X → C(K,ℝ)} (hc : Continuous F)
    {r : ℝ} (hr : 0 < r) :
    Continuous (fun p : ℝ × X => L.smooth hs (F p.2) r p.1) :=
  extract.continuous.comp (cont_value (L.finite hs K)
    (((L.liftR K).continuous.comp hc).comp continuous_snd) ((edge_cont r).comp continuous_fst)
    (fun _ => L.self _) (fun _ => Average.edge_upper _ hr))

end Channel
end StrictPolya
end
end

/-! ## Inclusive relative counts averaged in the real shift variables -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
variable (L : Channel d n)

variable (hs : MeasurableSet Ω)
local notation "U" => LinearIsometry.toContinuousLinearMap (inclusion hs n)
local notation "V" => LinearIsometry.toContinuousLinearMap (domainFourierIsometry hs)

open Average
variable (f : C(K,ℝ)) {z : ℂ}

open StrictPolya.Random
variable [IsFiniteMeasure (volume.restrict Ω)] {F : Sample d → C(K,ℝ)}

theorem dominated (hc : Continuous F) {y : ℝ} (hy : y ∈ Level.band) :
    Integrable (fun ω => L.relative hs (F ω) y) (law d) ∧
    Tendsto (fun r => ∫ ω, L.smooth hs (F ω) r y ∂law d)
      (𝓝[>] 0) (𝓝 (∫ ω, L.relative hs (F ω) y ∂law d)) := by
  obtain ⟨C,hC⟩ := L.uniform hs hc
  apply Level.dominated (C:=C)
  · intro r hr
    exact ((L.smooth_cont hs hc hr.1).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact fun r hr => ae_of_all _ (hC r hr y hy)
  · exact ae_of_all _ fun ω => L.limit hs (F ω) (Level.pos hy)

theorem convergence (hc : Continuous F) :
    Level.Limit (Defect.average (L.localized hs K) (fun ω => L.liftR K (F ω)))
      (fun y => ∫ ω, L.relative hs (F ω) y ∂law d) := by
  obtain ⟨C,hC⟩ := L.uniform hs hc
  refine ⟨fun r hr => ?_,⟨C,fun r hr y hy => ?_⟩,fun y hy => (L.dominated hs hc hy).2⟩
  · exact (Level.continuous_average (law d)
      (f:=fun y ω => L.smooth hs (F ω) r y) (L.smooth_cont hs hc hr.1)).continuousOn
  · apply le_trans (norm_integral_le_of_norm_le (integrable_const C)
      (ae_of_all _ (hC r hr y hy)))
    simp

end Channel
end StrictPolya
end
end

/-! ## A row at a sample of the real shifts and its complex continuation -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Average StrictPolya.Random
variable (hd : 100000000 ≤ d) (i : Index (4*d)) (out : Bool)

def actual (ω : Sample d) : C(carrier hd i,ℝ) where
  toFun ξ := mask i out ξ * levelProfile (gap hd ω ξ)
  continuous_toFun := by
    have hg : Continuous (fun ξ : carrier hd i => gap hd ω ξ) :=
      (gap_cont hd).comp (f:=fun ξ : carrier hd i => (ω,ξ.val))
        (continuous_const.prodMk continuous_subtypeVal)
    exact ((mask_cont i out).comp continuous_subtypeVal).mul (continuous_levelProfile.comp hg)

theorem actual_cont : Continuous (actual hd i out) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((mask_cont i out).comp (continuous_subtypeVal.comp continuous_snd)).mul
    (continuous_levelProfile.comp ((gap_cont hd).comp
      (f:=fun p : Sample d × carrier hd i => (p.1,p.2.val))
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))))

theorem actual_apply (ω : Sample d) (ξ : Ambient d) :
    Multipliers.extend (actual hd i out ω) ξ = mask i out ξ * levelProfile (gap hd ω ξ) := by
  by_cases h : ξ ∈ carrier hd i
  · rw [extend_mem _ h];rfl
  rw [extend_out _ h,mask_zero out h,zero_mul]

theorem actual_out (ω : Sample d) (ξ : Ambient d) :
    Multipliers.extend (actual hd i true ω) ξ =
      (realized hd ω).weights.Q ξ * (system d).output ξ i^2 := by
  rw [actual_apply,mask_out]
  change _ = (taper ξ * levelProfile (gap hd ω ξ)) * _
  ring

theorem actual_in (k : Fin (4*d)) (ω : Sample d) (ξ : Ambient d) :
    Multipliers.extend (actual hd (some k) false ω) ξ =
      (realized hd ω).weights.Q ξ * (system d).input ξ (some k)^2 := by
  rw [actual_apply,mask_in]
  change _ = (taper ξ * levelProfile (gap hd ω ξ)) * _
  ring

def curve (ω : Sample d) : ℂ → C(carrier hd i,ℂ) := (data (line hd i ω) out).value

theorem real_match (ω : Sample d) (b : Main) :
    complexify _ (actual hd i out (set i ω b)) = curve hd i out ω b.val := by
  have hg (ξ : Ambient d) : gap hd (set i ω b) ξ = (line hd i ω).lowered b.val ξ := by
    unfold gap
    rw [realized_set, show main₀ (set i ω b) = (line hd i ω).centerShift b.val from
      congrArg Shift.z₀ (realized_set hd i ω b)]
    rfl
  ext ξ : 1
  have he : (data (line hd i ω) out).regular b.val := (line hd i ω).regular_real b.val
  rw [curve,Profile.value_apply _ he]
  change ↑(mask i out ξ * levelProfile (gap hd (set i ω b) ξ)) =
    ↑(mask i out ξ) * continuedProfile ((line hd i ω).polynomial b.val ξ)
  rw [hg,Line.polynomial_real,continuedProfile_real,Complex.ofReal_mul]

def curvePoly (p : ℝ × Sample d) : C(carrier hd i,ℂ) :=
  (line hd i p.2).polynomial (deformedArc (height i) p.1)

theorem polynomial_cont : Continuous (curvePoly hd i) := by
  have hc : Continuous (fun ω => (line hd i ω).z₀) :=
    main₀_cont.comp ((set_cont i).comp (continuous_id.prodMk continuous_const))
  have hb := line_cont hd i
  have he : Continuous (deformedArc (height i)) := by unfold deformedArc; fun_prop
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [Function.uncurry_def,curvePoly,Line.polynomial_apply]
  have hconst : Continuous (fun p : (ℝ × Sample d) × carrier hd i =>
      (line hd i p.1.2).constantPart p.2) :=
    ((radialGap_continuous d).comp ((continuous_subtypeVal.comp continuous_snd).add
      (hb.comp (continuous_snd.comp continuous_fst)))).sub
      ((continuous_const.mul (continuous_const.add (hc.comp (continuous_snd.comp continuous_fst)))).mul
        ((centerTaper_continuous d).comp (continuous_subtypeVal.comp continuous_snd)))
  have hs : Continuous (fun p : (ℝ × Sample d) × carrier hd i =>
      (line hd i p.1.2).slope p.2) := by
    cases i with
    | none =>
      exact continuous_const.mul
        ((centerTaper_continuous d).comp (continuous_subtypeVal.comp continuous_snd))
    | some k =>
      exact continuous_const.mul
        (((signed_cont k).comp (continuous_subtypeVal.comp continuous_snd)).add
          ((signed_cont k).comp (hb.comp (continuous_snd.comp continuous_fst))))
  exact ((Complex.continuous_ofReal.comp hconst).sub
    ((he.comp (continuous_fst.comp continuous_fst)).mul (Complex.continuous_ofReal.comp hs))).sub
      (((he.comp (continuous_fst.comp continuous_fst)).pow 2).mul continuous_const)

end Channel
end StrictPolya
end
end

/-! ## Joint continuity in the real parameters on the complex contour -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Average StrictPolya.Random
variable (hd : 100000000 ≤ d) (i : Index (4*d)) (out : Bool)


theorem curve_cont {p : ℝ × Sample d} (ht : p.1 ∈ Level.Angles) :
    ContinuousAt (fun q : ℝ × Sample d => curve hd i out q.2 (deformedArc (height i) q.1)) p := by
  have he := polynomial_cont hd i
  have hc : Continuous (fun q => denom (curvePoly hd i q)) := by
    have h (σ : ℝ) : Continuous (fun q => NormedSpace.exp ((-↑σ:ℂ) • curvePoly hd i q)) :=
      NormedSpace.exp_continuous.comp ((continuous_const (y:=(-↑σ:ℂ))).smul he)
    exact ((continuous_const (y:=(↑(0.938:ℝ):ℂ))).smul (h 0.35)).add
      ((continuous_const (y:=(↑(0.062:ℝ):ℂ))).smul (h 2))
  have hm : IsUnit (denom (curvePoly hd i p)) := by
    rw [ContinuousMap.isUnit_iff_forall_isUnit]
    intro ξ
    rw [denom_apply, isUnit_iff_ne_zero]
    exact regular (line hd i p.2) (Defect.ellipse_mem (height i) ht) ξ
  exact (continuousAt_const (y:=(data (line hd i p.2) out).amplitude)).mul
    (inverse_continuousAt (𝕜:=ℂ) hc.continuousAt hm)

variable (L : Channel d n) (hs : MeasurableSet Ω)

def realOp (ω : Sample d) := L.liftR _ (actual hd i out ω)
def complexOp (ω : Sample d) (w : ℂ) := L.lift _ (curve hd i out ω w)

theorem path [IsFiniteMeasure (volume.restrict Ω)] :
    Defect.Path (L.localized hs (carrier hd i)) i (realOp hd i out L) (complexOp hd i out L)
      (height i) where
  finite := L.finite hs _
  continuous := (L.liftR _).continuous.comp (actual_cont hd i out)
  self _ := L.self _
  analytic ω w hw :=
    ((L.lift (carrier hd i)).analyticAt (curve hd i out ω w)).comp
      ((data (line hd i ω) out).value_analytic (regular _ hw))
  match_real ω b := by rw [realOp,complexOp,liftR_def,real_match]
  arch p hp := (L.lift _).continuous.continuousAt.comp (curve_cont hd i out hp.1)
  regular ω w hw z _ hi := by
    have h := value_im (line hd i ω) out hw
    rw [complexOp,curve,sand]
    exact ⟨L.lift_mem hi h,L.compressed_mem hs hi h⟩

def fee (r : ℝ) := Defect.charge (L.localized hs (carrier hd i)) (complexOp hd i out L)
  (height i) r

def mean (r : ℝ) := Defect.average (L.localized hs (carrier hd i)) (realOp hd i out L) r

def inclusive (y : ℝ) := ∫ ω, L.relative hs (actual hd i out ω) y ∂law d

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem fee_account {r : ℝ} (hr : r ∈ Level.small) :
    Level.Account (mean hd i out L hs r) (fee hd i out L hs r) :=
  (path hd i out L hs).bound hr.1 hr.2

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem fee_nonneg (r y t ω) : 0 ≤ fee hd i out L hs r y t ω :=
  Defect.charge_nonneg _ _ _ _ _ _ _

theorem mean_limit : Level.Limit (mean hd i out L hs) (inclusive hd i out L hs) :=
  L.convergence hs (actual_cont hd i out)

end Channel
end StrictPolya
end
end

/-! ## The two sides of a signed row -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
variable (L : Channel d n)

variable (hs : MeasurableSet Ω)
local notation "U" => LinearIsometry.toContinuousLinearMap (inclusion hs n)
local notation "V" => LinearIsometry.toContinuousLinearMap (domainFourierIsometry hs)

open StrictPolya.Random

def outgoing (S : System d n) (i : Index n) : Channel d n where
  row := rotationEntry S i
  norm ξ := by
    change ∑ j, (S.rotation ξ i j)^2 = 1
    simpa only [ite_true,sq] using S.row_dot ξ i i

def incoming (d n : ℕ) : Channel d n where
  row i := ⟨fun _ => if i = none then 1 else 0,measurable_const,1,fun _ => by split <;> norm_num⟩
  norm ξ := by
    change ∑ i : Index n, (if i = none then (1:ℝ) else 0)^2 = 1
    simp

def side (i : Index (4*d)) (out : Bool) :=
  if out then outgoing (system d) i else incoming d (4*d)

theorem incoming_adj (v : RowSpace d n) : adjoint (incoming d n).embed v = v none := by
  rw [adjoint_apply,Fintype.sum_eq_single none]
  · have he : (incoming d n).row none = 1 := RealSymbol.ext fun _ => rfl
    rw [he,RealSymbol.op_one,one_apply_eq_self]
  · intro i hi
    apply Lp.ext
    filter_upwards [((incoming d n).row i).coeFn (v i),
      Lp.coeFn_zero ℂ 2 (angularFrequencyMeasure d)] with ξ he hz
    rw [he,show (incoming d n).row i ξ = 0 from ite_eq_right hi,Complex.ofReal_zero,zero_mul,hz]
    rfl

theorem outgoing_adj (S : System d n) (i : Index n) (v : RowSpace d n) :
    adjoint (outgoing S i).embed v = rotate S v i := by
  rw [adjoint_apply,rotate,blockMatrix_apply]
  rfl

def rootOp (b : RealSymbol d) := b.root.op.comp ((adjoint L.embed).comp U)

theorem root_gram (b : RealSymbol d) (hb : ∀ ξ, 0 ≤ b ξ) :
    (adjoint (L.rootOp hs b)).comp (L.rootOp hs b) =
      isometricCompression (inclusion hs n) (L.raise b.op) := by
  have he : b.root.op * b.root.op = b.op := by
    rw [← RealSymbol.op_mul,b.root_mul_self hb]
  rw [rootOp,adjoint_comp,adjoint_comp,RealSymbol.adjoint_op,adjoint_adjoint,
    isometricCompression,raise_def]
  simp only [comp_assoc]
  rw [← comp_assoc b.root.op, ← mul_def,he]

theorem compression_real (f : C(K,ℝ)) {b : RealSymbol d}
    (he : ∀ ξ, Multipliers.extend f ξ = b ξ) (hb : ∀ ξ, 0 ≤ b ξ) :
    Defect.sand (L.localized hs K) (L.liftR K f) =
      (adjoint (L.rootOp hs b)).comp (L.rootOp hs b) := by
  rw [liftR_def,sand,← liftR_def,liftR_real,show realSymbol f = b from RealSymbol.ext he,
    root_gram _ _ _ hb]

theorem root_incoming (n : ℕ) (b : RealSymbol d) :
    (incoming d n).rootOp hs b = (Rows.factor hs b).comp (pr (n:=n) none) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [rootOp,comp_apply,comp_apply,incoming_adj]
  rfl

theorem pr_adjoint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (i : Index n) : adjoint (pr (H:=H) i) = inj i := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left,PiLp.inner_apply,inj,pairedFiniteBlockInclusion_apply,
    Fintype.sum_eq_single i]
  · rw [PiLp.single_eq_same];rfl
  · intro j hj
    rw [PiLp.single_apply,ite_eq_right hj,inner_zero_left]

theorem root_incoming_product (n : ℕ) (b : RealSymbol d) :
    ((incoming d n).rootOp hs b).comp (adjoint ((incoming d n).rootOp hs b)) =
      (Rows.factor hs b).comp (adjoint (Rows.factor hs b)) := by
  rw [root_incoming,adjoint_comp,pr_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  simp only [comp_apply,pr,inj,PiLp.proj_apply,pairedFiniteBlockInclusion_apply,
    PiLp.single_eq_same]

end Channel
end StrictPolya
end
end

/-! ## Identification with the separated counts from Gram factorization -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open Average StrictPolya.Random
variable (hd : 100000000 ≤ d) (i : Index (4*d)) (out : Bool)

variable (hs : MeasurableSet Ω) (ω : Sample d)

theorem root_out (ξ : Ambient d) :
    (realSymbol (actual hd i true ω)).root ξ =
      (system d).output ξ i * Real.sqrt ((realized hd ω).weights.Q ξ) := by
  rw [RealSymbol.root_apply]
  change Real.sqrt (Multipliers.extend (actual hd i true ω) ξ) = _
  rw [actual_out,Real.sqrt_mul ((realized hd ω).weights.nonneg ξ),
    Real.sqrt_sq ((system d).output_bounds ξ i).1,mul_comm]

theorem factor_out :
    (side i true).rootOp hs (realSymbol (actual hd i true ω)) =
      (realized hd ω).weights.outputFactor (system d) hs i := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  let v := (inclusion hs (4*d)).toContinuousLinearMap x
  let b := (realSymbol (actual hd i true ω)).root
  filter_upwards [b.coeFn (rotate (system d) v i), rotate_coeFn (system d) v i,
    (realized hd ω).weights.outputFactor_coeFn (system d) hs i x] with ξ h₁ h₂ h₃
  rw [rootOp,comp_apply,comp_apply,show side i true = outgoing (system d) i by rfl,
    outgoing_adj]
  change b.op (rotate (system d) v i) ξ = _
  rw [h₁,h₂,h₃,show b ξ = _ from root_out hd i ω ξ]
  rfl

theorem compression_out :
    Defect.sand ((side i true).localized hs (carrier hd i))
      (realOp hd i true (side i true) ω) =
      (realized hd ω).weights.outputCompression (system d) hs i := by
  have hp (ξ) : 0 ≤ realSymbol (actual hd i true ω) ξ := by
    change 0 ≤ Multipliers.extend (actual hd i true ω) ξ
    rw [actual_out]
    exact mul_nonneg ((realized hd ω).weights.nonneg _) (sq_nonneg _)
  rw [realOp,compression_real _ _ _ (fun _ => rfl) hp,factor_out]
  rfl

theorem relative_out (y : ℝ) :
    (side i true).relative hs (actual hd i true ω) y =
      (realized hd ω).weights.outputRelative (system d) hs i y := by
  unfold relative Weights.outputRelative IntegrableQuantumSymbol.freeCount
  rw [← show realOp hd i true (side i true) ω =
      (side i true).liftR _ (actual hd i true ω) from rfl,compression_out]
  simp_rw [actual_out]
  rfl

variable [IsFiniteMeasure (volume.restrict Ω)] (k : Fin (4*d)) {y : ℝ}

theorem count_in (hy : 0 < y) :
    compactInclusiveCount (Defect.sand ((side (some k) false).localized hs (carrier hd (some k)))
      (realOp hd (some k) false (side (some k) false) ω)) y =
    compactInclusiveCount ((realized hd ω).weights.inputCompression (system d) hs (some k)) y := by
  let W := (realized hd ω).weights
  let b := W.inputSymbol (system d) (some k)
  have he (ξ) : Multipliers.extend (actual hd (some k) false ω) ξ = b ξ :=
    (actual_in hd k ω ξ).trans (W.inputSymbol_apply _ _ _).symm
  have hp := W.inputSymbol_nonneg (system d) (some k)
  have hC := factor_compact hs b hp (W.inputSymbol_integrable _ _)
  have hD : IsCompactOperator ((incoming d (4*d)).rootOp hs b) := by
    rw [root_incoming];exact hC.comp_clm _
  rw [realOp,compression_real _ _ _ he hp,show side (some k) false = incoming d (4*d) by rfl,
    compactInclusiveCount_adjoint_products _ hD hy,root_incoming_product,
    ← compactInclusiveCount_adjoint_products _ hC hy]
  exact congrArg (fun A => compactInclusiveCount A y) (W.inputFactor_gram _ _ _)

theorem relative_in (hy : 0 < y) :
    (side (some k) false).relative hs (actual hd (some k) false ω) y =
      (realized hd ω).weights.inputRelative (system d) hs (some k) y := by
  unfold relative Weights.inputRelative IntegrableQuantumSymbol.freeCount
  rw [← show realOp hd (some k) false (side (some k) false) ω =
      (side (some k) false).liftR _ (actual hd (some k) false ω) from rfl,count_in _ _ _ _ hy]
  simp_rw [actual_in]
  rfl

end Channel
end StrictPolya
end
end

/-! ## The averaged relative count of one row -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open StrictPolya.Random
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

theorem zero_count {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {y : ℝ} (hy : 0 < y) : (compactInclusiveCount (0 : H →L[ℂ] H) y : ℝ) = 0 := by
  have h := Average.tendsto_regularized (A:=(0 : H →L[ℂ] H)) Nuclear.zero
    (by simp [isSelfAdjoint_iff]) hy
  simp only [Average.regularized,mul_zero,tr_zero,Complex.zero_im,neg_zero,zero_div] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem relative_none (ω : Sample d) {y : ℝ} (hy : 0 < y) :
    (side (d:=d) none false).relative hs (actual hd none false ω) y = 0 := by
  have he : actual hd none false ω = 0 := by
    ext ξ
    change (0:ℝ) * _ = 0
    rw [zero_mul]
  have hz (ξ) : Multipliers.extend (0 : C(carrier hd none,ℝ)) ξ = 0 := by
    by_cases h : ξ ∈ carrier hd none
    · rw [extend_mem _ h];rfl
    exact extend_out _ h
  rw [relative,he,map_zero,← Defect.sandwich_apply,map_zero,zero_count hy]
  simp only [hz,ite_eq_right (not_le.mpr hy),integral_zero,mul_zero,sub_zero]

def difference (i : Index (4*d)) (y : ℝ) (ω : Sample d) :=
  (side i true).relative hs (actual hd i true ω) y -
  (side i false).relative hs (actual hd i false ω) y

def rowCount (i : Index (4*d)) (y : ℝ) := ∫ ω, difference hd hs i y ω ∂law d

def rowMean (i : Index (4*d)) (r y : ℝ) :=
  mean hd i true (side i true) hs r y - mean hd i false (side i false) hs r y

def rowFee (i : Index (4*d)) (r : ℝ) : Level.Charge d :=
  ∑ out : Bool, fee hd i out (side i out) hs r

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem side_integrable (i : Index (4*d)) (out : Bool) {y : ℝ} (hy : y ∈ Level.band) :
    Integrable (fun ω => (side i out).relative hs (actual hd i out ω) y) (law d) :=
  ((side i out).dominated hs (actual_cont hd i out) hy).1

theorem difference_int (i : Index (4*d)) {y : ℝ} (hy : y ∈ Level.band) :
    Integrable (difference hd hs i y) (law d) :=
  (side_integrable hd hs i true hy).sub (side_integrable hd hs i false hy)

theorem row_limit (i : Index (4*d)) :
    Level.Limit (rowMean hd hs i) (rowCount hd hs i) := by
  have h := (mean_limit hd i true (side i true) hs).sub
    (mean_limit hd i false (side i false) hs)
  refine ⟨h.cont,h.bound,fun y hy => ?_⟩
  unfold rowCount difference
  rw [integral_sub (side_integrable hd hs i true hy) (side_integrable hd hs i false hy)]
  exact h.point _ hy

theorem row_account (i : Index (4*d)) {r : ℝ} (hr : r ∈ Level.small) :
    Level.Account (rowMean hd hs i r) (rowFee hd hs i r) := by
  rw [rowFee,Fintype.sum_bool]
  exact (fee_account hd i true (side i true) hs hr).sub
    (fee_account hd i false (side i false) hs hr)

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem row_nonneg (i : Index (4*d)) (r y t ω) : 0 ≤ rowFee hd hs i r y t ω := by
  simp only [rowFee,Finset.sum_apply]
  exact Finset.sum_nonneg fun out _ => fee_nonneg hd i out _ _ _ _ _ _

end Channel
end StrictPolya
end
end

/-! ## Separated counts under the product shift law -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open StrictPolya.Random
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

def counts (y : ℝ) (ω : Sample d) :=
  (realized hd ω).weights.separated (system d) hs y

def averageCount (y : ℝ) := ∫ ω, counts hd hs y ω ∂law d

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem counts_eq {y : ℝ} (hy : 0 < y) (ω : Sample d) :
    counts hd hs y ω = ∑ i, difference hd hs i y ω := by
  rw [counts,Weights.separated,difference_sum]
  simp_rw [relative_out]
  rw [Fintype.sum_option (fun i => (side i false).relative hs (actual hd i false ω) y),
    relative_none hd hs ω hy,zero_add]
  simp_rw [relative_in hd hs ω _ hy]
where
  difference_sum :
      (∑ i, difference hd hs i y ω) =
      (∑ i, (side i true).relative hs (actual hd i true ω) y) -
      (∑ i, (side i false).relative hs (actual hd i false ω) y) :=
    Finset.sum_sub_distrib _ _

theorem counts_int {y : ℝ} (hy : y ∈ Level.band) : Integrable (counts hd hs y) (law d) := by
  simp_rw [funext (counts_eq hd hs (Level.pos hy))]
  exact integrable_finsetSum _ fun i _ => difference_int hd hs i hy

theorem average_eq {y : ℝ} (hy : y ∈ Level.band) :
    averageCount hd hs y = ∑ i, rowCount hd hs i y := by
  unfold averageCount
  simp_rw [counts_eq hd hs (Level.pos hy)]
  exact integral_finsetSum _ fun i _ => difference_int hd hs i hy

theorem average_int : Integrable (averageCount hd hs) Level.law :=
  (integrable_finsetSum _ (fun i _ => (row_limit hd hs i).integral.1)).congr
    (Level.ae_law.mono fun _ hy => (average_eq hd hs hy).symm)

theorem deviation_eq :
    Level.deviation (averageCount hd hs) = ∑ i, Level.deviation (rowCount hd hs i) := by
  simp only [Level.deviation,average_eq hd hs Level.mem_one,Finset.sum_sub_distrib]
  rw [← integral_finsetSum _ (fun i _ => (row_limit hd hs i).integral.1)]
  exact congrArg (_ - ·) (integral_congr_ae (Level.ae_law.mono fun _ => average_eq hd hs))

theorem group_dev (s : Finset (Index (4*d))) :
    Level.deviation (fun y => ∑ i ∈ s, rowCount hd hs i y) =
      ∑ i ∈ s, Level.deviation (rowCount hd hs i) := by
  simp only [Level.deviation,Finset.sum_sub_distrib]
  rw [integral_finsetSum s (fun i _ => (row_limit hd hs i).integral.1)]

end Channel
end StrictPolya
end
end

/-! ## Integrating level separation over a finite group of rows -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
open StrictPolya.Random
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

open Real Frames

include hs

theorem measurable (U : Frame d) : MeasurableSet (domain U Ω) :=
  hs.preimage (iso U).continuous.measurable

theorem finite_domain (hf : volume Ω < ⊤) (U : Frame d) :
    IsFiniteMeasure (volume.restrict (domain U Ω)) := by
  rw [isFiniteMeasure_restrict]
  exact (Frames.finite_domain U hs hf).ne

def cost (U : Frame d) (i : Index (4*d)) (r y θ : ℝ) :=
  ∫ ω, rowFee hd (measurable hs U) i r y θ ω ∂Random.law d

def dev (U : Frame d) (i : Index (4*d)) :=
  Level.deviation (rowCount hd (measurable hs U) i)

theorem cost_sum (hf : volume Ω < ⊤) (U : Frame d) (s : Finset (Index (4*d)))
    {r y θ : ℝ} (hr : r ∈ Level.small) (hy : y ∈ Level.band) (ht : θ ∈ Level.Angles) :
    ∑ i ∈ s, cost hd hs U i r y θ =
      ∫ ω, (∑ i ∈ s, rowFee hd (measurable hs U) i r) y θ ω ∂Random.law d := by
  have := finite_domain hs hf U
  simp only [Finset.sum_apply]
  exact (integral_finsetSum _ fun i _ => Level.integrable _
    ((row_account hd (measurable hs U) i hr).1.on_sample hy ht)).symm

theorem grouping (hf : volume Ω < ⊤) (s : Finset (Index (4*d))) {c : ℝ → ℝ}
    (hc : IntegrableOn c Level.Angles) (h : ∀ r ∈ Level.small, ∀ y ∈ Level.band,
      ∀ θ ∈ Ioo (0:ℝ) π, Expected (Frames.law d)
        (fun U => ∑ i ∈ s, cost hd hs U i r y θ) (c θ)) :
    Expected (Frames.law d) (fun U => |∑ i ∈ s, dev hd hs U i|)
      (Level.radius^2/12 * ∫ θ in Level.Angles, c θ) := by
  have hF (U : Frame d) : Level.Limit
      (fun r y => ∑ i ∈ s, rowMean hd (measurable hs U) i r y)
      (fun y => ∑ i ∈ s, rowCount hd (measurable hs U) i y) := by
    have := finite_domain hs hf U
    exact Level.Limit.sum _ (fun i _ => row_limit hd _ i)
  have he (U : Frame d) :
      ∑ i ∈ s, dev hd hs U i = Level.deviation
        (fun y => ∑ i ∈ s, rowCount hd (measurable hs U) i y) := by
    have := finite_domain hs hf U
    exact (group_dev hd _ _).symm
  simp_rw [he]
  apply Level.Limit.expected hF
  intro r hr
  let q := fun U => ∑ i ∈ s, rowFee hd (measurable hs U) i r
  have ha (U : Frame d) :
      Level.Account (fun y => ∑ i ∈ s, rowMean hd (measurable hs U) i r y) (q U) := by
    have := finite_domain hs hf U
    exact Level.Account.sum s (fun i _ => row_account hd _ i hr)
  apply Level.Bend.average (fun U => (ha U).2)
  intro y hy
  have ht : ∀ᵐ t ∂volume.restrict Level.Angles, t ∈ Ioo (0:ℝ) π := by
    rw [show volume.restrict Level.Angles = volume.restrict (Ioo (0:ℝ) π) from
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  refine Expected.continuousOn_integral (F:=fun U t => ∫ ω, q U y t ω ∂Random.law d)
    isCompact_Icc (ae_restrict_mem measurableSet_Icc) ?_ (fun U => (ha U).1.on_arc hy) hc ?_
  · intro U t _
    apply integral_nonneg
    intro ω
    simp only [q,Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ => row_nonneg hd _ i _ _ _ _
  · filter_upwards [ht] with t hθ
    apply (h r hr y hy t hθ).mono
    intro U
    exact (cost_sum hd hs hf U s hr hy (Ioo_subset_Icc_self hθ)).symm.le

end Channel
end StrictPolya
end
end
