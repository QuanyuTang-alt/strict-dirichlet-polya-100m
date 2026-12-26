/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Resolvent.Logarithm
import Mathlib.Tactic

/-! # Parameter continuity and logarithmic averages -/

/-! ## Differentiation of a compact parameter integral

Joint continuity of the integrand and its actual derivative on a
compact disk times the unit interval supplies the measurable slices
and a uniform integrable bound. The conclusion is a derivative of
the interval integral.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter Metric
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

theorem intervalIntegral_hasDerivAt_of_continuousOn_disk_prod
    {F F' : ℂ → ℝ → ℂ} {c x : ℂ} {r : ℝ}
    (hx : x ∈ ball c r)
    (hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2)
      (closedBall c r ×ˢ Icc (0:ℝ) 1))
    (hF' : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2)
      (closedBall c r ×ˢ Icc (0:ℝ) 1))
    (hd : ∀ z ∈ closedBall c r,∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun w => F w t) (F' z t) z) :
    HasDerivAt (fun z => ∫ t in (0:ℝ)..1,F z t)
      (∫ t in (0:ℝ)..1,F' x t) x := by
  have hslice {z : ℂ} (hz : z ∈ closedBall c r) :
      ContinuousOn (F z) (Icc (0:ℝ) 1) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hz,ht⟩)
  have hslice' {z : ℂ} (hz : z ∈ closedBall c r) :
      ContinuousOn (F' z) (Icc (0:ℝ) 1) :=
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hz,ht⟩)
  obtain ⟨B,hB⟩ := (isCompact_closedBall c r).prod isCompact_Icc
    |>.exists_bound_of_continuousOn hF'
  have hn : closedBall c r ∈ 𝓝 x :=
    mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  have hm : ∀ᶠ z in 𝓝 x,AEStronglyMeasurable (F z)
      (volume.restrict (Ι (0:ℝ) 1)) := by
    filter_upwards [hn] with z hz
    simpa only [uIoc_of_le (by norm_num : (0:ℝ)≤1)] using
      ((hslice hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hm' : AEStronglyMeasurable (F' x)
      (volume.restrict (Ι (0:ℝ) 1)) := by
    simpa only [uIoc_of_le (by norm_num : (0:ℝ)≤1)] using
      ((hslice' (ball_subset_closedBall hx)).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
  have hb : ∀ᵐ t ∂volume,t ∈ Ι (0:ℝ) 1 →
      ∀ z ∈ closedBall c r,‖F' z t‖≤B := by
    refine ae_of_all _ (fun t ht z hz => ?_)
    have ht' : t ∈ Ioc (0:ℝ) 1 := by
      simpa only [uIoc_of_le (by norm_num : (0:ℝ)≤1)] using ht
    exact hB (z,t) ⟨hz,⟨ht'.1.le,ht'.2⟩⟩
  have hd' : ∀ᵐ t ∂volume,t ∈ Ι (0:ℝ) 1 →
      ∀ z ∈ closedBall c r,HasDerivAt (fun w => F w t) (F' z t) z := by
    refine ae_of_all _ (fun t ht z hz => ?_)
    have ht' : t ∈ Ioc (0:ℝ) 1 := by
      simpa only [uIoc_of_le (by norm_num : (0:ℝ)≤1)] using ht
    exact hd z hz t ⟨ht'.1.le,ht'.2⟩
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    ((hslice (ball_subset_closedBall hx)).intervalIntegrable_of_Icc (by norm_num))
    hm' hb intervalIntegrable_const hd').2

end HighDimPolya

end
end

/-! ## Derivatives of the ray inverse and HS actions

The inverse derivative keeps both ordered inverse factors. These
lemmas will differentiate the two compression trace factors.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

variable {H G ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

lemma hsColumnsLeftAction_continuousOn {Z : Type*} [TopologicalSpace Z]
    {s : Set Z} (b : HilbertBasis ι ℂ H)
    {C : Z → G →L[ℂ] G} {x : Z → ℓ²(ι,G)}
    (hC : ContinuousOn C s) (hx : ContinuousOn x s) :
    ContinuousOn (fun z => hsColumnsLeftAction b (C z) (x z)) s := by
  simpa only [Function.comp_def,hsColumnsLeftMap_apply] using
    ((hsColumnsLeftMap b).continuous.comp_continuousOn hC).clm_apply hx

lemma hsColumnsRightAction_continuousOn {Z : Type*} [TopologicalSpace Z]
    {s : Set Z} (b : HilbertBasis ι ℂ H)
    {C : Z → H →L[ℂ] H} {x : Z → ℓ²(ι,G)}
    (hx : ContinuousOn x s) (hC : ContinuousOn C s) :
    ContinuousOn (fun z => hsColumnsRightAction b (x z) (C z)) s := by
  simpa only [Function.comp_def,hsColumnsRightMap_apply] using
    ((hsColumnsRightMap b).continuous.comp_continuousOn hx).clm_apply hC

lemma hsColumnsLeftAction_complex_hasDerivAt (b : HilbertBasis ι ℂ H)
    {C : ℂ → G →L[ℂ] G} {x : ℂ → ℓ²(ι,G)}
    {C' : G →L[ℂ] G} {x' : ℓ²(ι,G)} {z : ℂ}
    (hC : HasDerivAt C C' z) (hx : HasDerivAt x x' z) :
    HasDerivAt (fun w => hsColumnsLeftAction b (C w) (x w))
      (hsColumnsLeftAction b C' (x z)+hsColumnsLeftAction b (C z) x') z := by
  simpa only [hsColumnsLeftMap_apply,add_comm] using
    (hsColumnsLeftMap b).hasDerivAt_of_bilinear (fun _ => hC) (fun _ => hx)

lemma hsColumnsRightAction_complex_hasDerivAt (b : HilbertBasis ι ℂ H)
    {C : ℂ → H →L[ℂ] H} {x : ℂ → ℓ²(ι,G)}
    {C' : H →L[ℂ] H} {x' : ℓ²(ι,G)} {z : ℂ}
    (hx : HasDerivAt x x' z) (hC : HasDerivAt C C' z) :
    HasDerivAt (fun w => hsColumnsRightAction b (x w) (C w))
      (hsColumnsRightAction b x' (C z)+hsColumnsRightAction b (x z) C') z := by
  simpa only [hsColumnsRightMap_apply,add_comm] using
    (hsColumnsRightMap b).hasDerivAt_of_bilinear (fun _ => hx) (fun _ => hC)

lemma logRayInverse_uncurry_continuousOn
    {M : ℂ → H →L[ℂ] H} (hM : Continuous M) (k : ℂ) {s : Set (ℂ × ℝ)}
    (hu : ∀ p ∈ s,IsUnit (logRayDenominator (k • M p.1) p.2)) :
    ContinuousOn (fun p : ℂ × ℝ => logRayInverse (k • M p.1) p.2) s := by
  have hd : Continuous (fun p : ℂ × ℝ => logRayDenominator (k • M p.1) p.2) := by
    simpa only [logRayDenominator,Function.comp_def,Pi.smul_def',Pi.sub_def] using
      continuous_const.sub
        ((Complex.continuous_ofReal.comp continuous_snd).smul
          (continuous_const.smul (hM.comp continuous_fst)))
  intro p hp
  have hi : ContinuousAt Ring.inverse (logRayDenominator (k • M p.1) p.2) := by
    rw [← (hu p hp).unit_spec]
    exact NormedRing.inverse_continuousAt _
  simpa only [Function.comp_def,logRayInverse] using
    hi.comp_continuousWithinAt
      (f := fun p : ℂ × ℝ => logRayDenominator (k • M p.1) p.2)
      (s := s) (x := p) hd.continuousWithinAt

/-- Joint continuity on a local parameter set. The multiplier need
only be continuous there; no global extension is imposed. -/
lemma logRayInverse_uncurry_continuousOn_local
    {M : ℂ → H →L[ℂ] H} {s : Set (ℂ × ℝ)}
    (hM : ContinuousOn (fun p : ℂ × ℝ => M p.1) s) (k : ℂ)
    (hu : ∀ p ∈ s,IsUnit (logRayDenominator (k • M p.1) p.2)) :
    ContinuousOn (fun p : ℂ × ℝ => logRayInverse (k • M p.1) p.2) s := by
  have hd : ContinuousOn (fun p : ℂ × ℝ => logRayDenominator (k • M p.1) p.2) s := by
    simpa only [logRayDenominator,Function.comp_def,Pi.smul_def',Pi.sub_def] using
      continuousOn_const.sub
        (((Complex.continuous_ofReal.comp continuous_snd).continuousOn).smul
          (continuousOn_const.smul hM))
  intro p hp
  have hi : ContinuousAt Ring.inverse (logRayDenominator (k • M p.1) p.2) := by
    rw [← (hu p hp).unit_spec]
    exact NormedRing.inverse_continuousAt _
  simpa only [Function.comp_def,logRayInverse] using
    hi.comp_continuousWithinAt
      (f := fun p : ℂ × ℝ => logRayDenominator (k • M p.1) p.2)
      (s := s) (x := p) (hd p hp)

/-- A concrete derivative formula with the ring inverse.
The same inverse is present on both sides of the derivative. -/
lemma logRayInverse_parameter_hasDerivAt
    {M : ℂ → H →L[ℂ] H} {M' : H →L[ℂ] H} {z : ℂ} (k : ℂ) (t : ℝ)
    (hM : HasDerivAt M M' z)
    (hunit : IsUnit (logRayDenominator (k • M z) t)) :
    HasDerivAt (fun w => logRayInverse (k • M w) t)
      (logRayInverse (k • M z) t*(((t:ℂ)*k) • M')*
        logRayInverse (k • M z) t) z := by
  have hd : HasDerivAt (fun w => logRayDenominator (k • M w) t)
      (-(((t:ℂ)*k) • M')) z := by
    simpa only [logRayDenominator,smul_smul,Pi.sub_def,Pi.smul_apply,zero_sub] using
      (hasDerivAt_const z (1:H →L[ℂ] H)).sub ((hM.const_smul k).const_smul (t:ℂ))
  have hr : HasFDerivAt Ring.inverse
      (-mulLeftRight ℂ (H →L[ℂ] H)
        (Ring.inverse (logRayDenominator (k • M z) t))
        (Ring.inverse (logRayDenominator (k • M z) t)))
      (logRayDenominator (k • M z) t) := by
    simpa only [← Ring.inverse_unit,IsUnit.unit_spec] using
      (hasFDerivAt_ringInverse (𝕜 := ℂ) hunit.unit)
  simpa only [logRayInverse,Function.comp_def,neg_apply,mulLeftRight_apply,
    mul_neg,neg_mul,neg_neg] using hr.comp_hasDerivAt z hd

end HighDimPolya

end
end

/-! ## Holomorphy of the primary principal log trace in gamma

The trace remains the original absolutely convergent diagonal series.
Its compact-ray HS representation is differentiated with the two
actual inverses. A smaller circle stays inside the proved inverse
disk, including at every point of its circumference.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Metric Set
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
set_option maxHeartbeats 400000 in
omit [Countable κ] in
/-- Gamma holomorphy on the open inverse disk. No trace,
holomorphy or differentiability bound is supplied by the caller. -/
theorem correctedPrincipalLogTrace_gamma_differentiableAt {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖<D.gammaDiskRadius z) :
    DifferentiableAt ℂ (fun w => D.correctedPrincipalLogTrace hs b hl w a z) γ := by
  let U := domainFourierIsometry hs
  let M (w : ℂ) := D.correctedMultiplier hl w z
  let A (w : ℂ) := D.correctedCompression hs hl w z
  let X (w : ℂ) := D.correctedOffLeftColumns hs b c hl w z
  let Y (w : ℂ) := D.correctedOffRightColumns hs b hl w z
  let S := closedBall (γ₀:ℂ) (D.gammaDiskRadius z) ×ˢ Icc (0:ℝ) 1
  let R (w : ℂ) (t : ℝ) := logRayInverse ((a:ℂ)⁻¹ • M w) t
  let C (w : ℂ) (t : ℝ) := logRayInverse ((a:ℂ)⁻¹ • A w) t
  let Rp (w : ℂ) (t : ℝ) :=
    R w t*(((t:ℂ)*(a:ℂ)⁻¹) • deriv M w)*R w t
  let Cp (w : ℂ) (t : ℝ) :=
    C w t*(((t:ℂ)*(a:ℂ)⁻¹) • deriv A w)*C w t
  let x (w : ℂ) (t : ℝ) := ((t/a^2:ℝ):ℂ) • hsColumnsLeftAction c (C w t) (X w)
  let y (w : ℂ) (t : ℝ) :=
    hsColumnsLeftAction b (R w t) (hsColumnsRightAction b (Y w) (C w t))
  let xp (w : ℂ) (t : ℝ) := ((t/a^2:ℝ):ℂ) •
    (hsColumnsLeftAction c (Cp w t) (X w)+hsColumnsLeftAction c (C w t) (deriv X w))
  let yp (w : ℂ) (t : ℝ) :=
    hsColumnsLeftAction b (Rp w t) (hsColumnsRightAction b (Y w) (C w t))+
      hsColumnsLeftAction b (R w t)
        (hsColumnsRightAction b (deriv Y w) (C w t)+
          hsColumnsRightAction b (Y w) (Cp w t))
  let F (w : ℂ) (t : ℝ) := hsRectangularTrace b c (x w t) (y w t)
  let Fp (w : ℂ) (t : ℝ) :=
    hsRectangularTrace b c (xp w t) (y w t)+hsRectangularTrace b c (x w t) (yp w t)
  have hM : Differentiable ℂ M := D.correctedMultiplier_gamma_differentiable hl z
  have hA : Differentiable ℂ A := D.correctedCompression_gamma_differentiable hs hl z
  have hX : Differentiable ℂ X := by
    intro w
    exact hsColumnsRightAction_complex_differentiableAt c
      (D.correctedLeftColumns_gamma_differentiable b c hl z w) (differentiableAt_const _)
  have hY : Differentiable ℂ Y := by
    intro w
    exact hsColumnsLeftAction_complex_differentiableAt b (differentiableAt_const _)
      (D.correctedRightColumns_gamma_differentiable b hl z w)
  have hreg (w : ℂ) (hw : w ∈ closedBall (γ₀:ℂ) (D.gammaDiskRadius z)) :
      LogRayRegular ((a:ℂ)⁻¹ • M w) ∧ LogRayRegular ((a:ℂ)⁻¹ • A w) :=
    D.correctedPrincipalLog_ray_regular hs b hl ha γ₀ hγ₀ hz hu
      (mem_closedBall_iff_norm.mp hw)
  have hRc : ContinuousOn (fun p : ℂ × ℝ => R p.1 p.2) S := by
    exact logRayInverse_uncurry_continuousOn hM.continuous (a:ℂ)⁻¹
      (fun p hp => (hreg p.1 hp.1).1 p.2 hp.2)
  have hCc : ContinuousOn (fun p : ℂ × ℝ => C p.1 p.2) S := by
    exact logRayInverse_uncurry_continuousOn hA.continuous (a:ℂ)⁻¹
      (fun p hp => (hreg p.1 hp.1).2 p.2 hp.2)
  have hMc : ContinuousOn (fun p : ℂ × ℝ => deriv M p.1) S :=
    (hM.deriv.continuous.comp continuous_fst).continuousOn
  have hAc : ContinuousOn (fun p : ℂ × ℝ => deriv A p.1) S :=
    (hA.deriv.continuous.comp continuous_fst).continuousOn
  have hcoef : ContinuousOn (fun p : ℂ × ℝ => (p.2:ℂ)*(a:ℂ)⁻¹) S := by fun_prop
  have hscale : ContinuousOn (fun p : ℂ × ℝ => ((p.2/a^2:ℝ):ℂ)) S := by fun_prop
  have hRpc : ContinuousOn (fun p : ℂ × ℝ => Rp p.1 p.2) S :=
    (hRc.mul (hcoef.smul hMc)).mul hRc
  have hCpc : ContinuousOn (fun p : ℂ × ℝ => Cp p.1 p.2) S :=
    (hCc.mul (hcoef.smul hAc)).mul hCc
  have hXc : ContinuousOn (fun p : ℂ × ℝ => X p.1) S :=
    (hX.continuous.comp continuous_fst).continuousOn
  have hYc : ContinuousOn (fun p : ℂ × ℝ => Y p.1) S :=
    (hY.continuous.comp continuous_fst).continuousOn
  have hXpc : ContinuousOn (fun p : ℂ × ℝ => deriv X p.1) S :=
    (hX.deriv.continuous.comp continuous_fst).continuousOn
  have hYpc : ContinuousOn (fun p : ℂ × ℝ => deriv Y p.1) S :=
    (hY.deriv.continuous.comp continuous_fst).continuousOn
  have hxc : ContinuousOn (fun p : ℂ × ℝ => x p.1 p.2) S :=
    hscale.smul (hsColumnsLeftAction_continuousOn c hCc hXc)
  have hyc : ContinuousOn (fun p : ℂ × ℝ => y p.1 p.2) S :=
    hsColumnsLeftAction_continuousOn b hRc (hsColumnsRightAction_continuousOn b hYc hCc)
  have hxpc : ContinuousOn (fun p : ℂ × ℝ => xp p.1 p.2) S :=
    hscale.smul ((hsColumnsLeftAction_continuousOn c hCpc hXc).add
      (hsColumnsLeftAction_continuousOn c hCc hXpc))
  have hypc : ContinuousOn (fun p : ℂ × ℝ => yp p.1 p.2) S :=
    (hsColumnsLeftAction_continuousOn b hRpc
      (hsColumnsRightAction_continuousOn b hYc hCc)).add
        (hsColumnsLeftAction_continuousOn b hRc
          ((hsColumnsRightAction_continuousOn b hYpc hCc).add
            (hsColumnsRightAction_continuousOn b hYc hCpc)))
  have htrace {v : ℂ × ℝ → ℓ²(κ,ComplexDomainL2 Ω)}
      {w : ℂ × ℝ → ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d))}
      (hv : ContinuousOn v S) (hw : ContinuousOn w S) :
      ContinuousOn (fun p => hsRectangularTrace b c (v p) (w p)) S := by
    simpa only [Function.comp_def,hsRectangularTraceMap_apply] using
      ((hsRectangularTraceMap b c).continuous.comp_continuousOn hv).clm_apply hw
  have hFc : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) S := htrace hxc hyc
  have hFpc : ContinuousOn (fun p : ℂ × ℝ => Fp p.1 p.2) S :=
    (htrace hxpc hyc).add (htrace hxc hypc)
  have hFd (w : ℂ) (hw : w ∈ closedBall (γ₀:ℂ) (D.gammaDiskRadius z))
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun w => F w t) (Fp w t) w := by
    have hr : HasDerivAt (fun w => R w t) (Rp w t) w :=
      logRayInverse_parameter_hasDerivAt (a:ℂ)⁻¹ t (hM w).hasDerivAt
        ((hreg w hw).1 t ht)
    have hc : HasDerivAt (fun w => C w t) (Cp w t) w :=
      logRayInverse_parameter_hasDerivAt (a:ℂ)⁻¹ t (hA w).hasDerivAt
        ((hreg w hw).2 t ht)
    have hx : HasDerivAt (fun w => x w t) (xp w t) w := by
      convert
        (hsColumnsLeftAction_complex_hasDerivAt c hc (hX w).hasDerivAt).const_smul
          ((t/a^2:ℝ):ℂ) using 1
    have hy : HasDerivAt (fun w => y w t) (yp w t) w :=
      hsColumnsLeftAction_complex_hasDerivAt b hr
        (hsColumnsRightAction_complex_hasDerivAt b (hY w).hasDerivAt hc)
    exact hsRectangularTrace_complex_hasDerivAt b c hx hy
  have hInt := intervalIntegral_hasDerivAt_of_continuousOn_disk_prod
    (mem_ball_iff_norm.mpr hγ) hFc hFpc hFd
  have heq (w : ℂ) (hw : w ∈ closedBall (γ₀:ℂ) (D.gammaDiskRadius z)) :
      D.correctedPrincipalLogTrace hs b hl w a z=∫ t in (0:ℝ)..1,F w t := by
    have hw' := mem_closedBall_iff_norm.mp hw
    rw [(D.correctedPrincipalLogTrace_ray_identity hs b c hl ha γ₀ hγ₀ hz hu hw').2]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hF (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        (columnOperator c (x w t)).comp (columnOperator b (y w t))=
          relativeRayLogIntegrand U (M w) a t := by
      dsimp only [x,y,X,Y]
      simp only [map_smul,columnOperator_leftAction,columnOperator_rightAction,
        D.correctedOffLeftColumns_operator hs b c,D.correctedOffRightColumns_operator hs b,
        smul_comp,comp_assoc]
      exact (relativeRayLogIntegrand_fixed_HS_factor U (M w) ha
        (fun s hs' => D.correctedMultiplier_disk_resolvent hl hs' γ₀ hγ₀ hz hu hw')
        (fun s hs' => D.correctedCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hw'
          (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp)) ht).symm
    dsimp only [F]
    rw [hsRectangularTrace_eq]
    simp_rw [hF t ⟨ht.1.le,ht.2⟩,
      relativeRayLogIntegrand_eq_resolvent U (M w) ha ht.1
        (D.correctedMultiplier_disk_resolvent hl (div_pos ha ht.1) γ₀ hγ₀ hz hu hw')
        (D.correctedCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hw'
          (Complex.ofReal_ne_zero.mpr (div_pos ha ht.1).ne') (by simp)),
      smul_apply,inner_smul_right]
    rw [tsum_mul_left]
    rfl
  have he : (fun w => D.correctedPrincipalLogTrace hs b hl w a z)=ᶠ[𝓝 γ]
      (fun w => ∫ t in (0:ℝ)..1,F w t) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr hγ)] with w hw
    exact heq w (ball_subset_closedBall hw)
  exact hInt.differentiableAt.congr_of_eventuallyEq he

include c in
omit [Countable κ] in
theorem correctedPrincipalLogTrace_gamma_openDisk_holomorphic {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    DifferentiableOn ℂ (fun w => D.correctedPrincipalLogTrace hs b hl w a z)
      (ball (γ₀:ℂ) (D.gammaDiskRadius z)) := by
  intro w hw
  exact (D.correctedPrincipalLogTrace_gamma_differentiableAt hs b c hl ha γ₀ hγ₀ hz hu
    (mem_ball_iff_norm.mp hw)).differentiableWithinAt

include c in
omit [Countable κ] in
/-- The entire smaller closed circle is in the proved open inverse
disk, so differentiation at the circumference is genuine. -/
theorem correctedPrincipalLogTrace_gamma_halfDisk_holomorphic {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    DifferentiableOn ℂ (fun w => D.correctedPrincipalLogTrace hs b hl w a z)
      (closedBall (γ₀:ℂ) (D.gammaDiskRadius z/2)) := by
  apply (D.correctedPrincipalLogTrace_gamma_openDisk_holomorphic hs b c hl ha γ₀ hγ₀ hz hu).mono
  intro w hw
  exact mem_ball_iff_norm.mpr ((mem_closedBall_iff_norm.mp hw).trans_lt
    (by linarith [D.gammaDiskRadius_pos hu]))

omit [Countable κ] in
include c in
/-- Exact Cauchy representation of the derivative of the actual
principal log trace; the reciprocal-square factor is retained. -/
theorem correctedPrincipalLogTrace_gamma_cauchy {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    ∮ w in C((γ₀:ℂ),D.gammaDiskRadius z/2),
      (1/(w-(γ₀:ℂ))^2) • D.correctedPrincipalLogTrace hs b hl w a z=
      (2*Real.pi*Complex.I) •
        deriv (fun w => D.correctedPrincipalLogTrace hs b hl w a z) (γ₀:ℂ) := by
  exact DifferentiableOn.deriv_eq_smul_circleIntegral (by
    exact div_pos (D.gammaDiskRadius_pos hu) (by norm_num))
    (D.correctedPrincipalLogTrace_gamma_halfDisk_holomorphic hs b c hl ha γ₀ hγ₀ hz hu)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The weighted kernel as one continuous L² path in gamma

The product measure retains both angular Fourier factors. Its squared
L² norm is the existing weightedKernel, with the raw symbol.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def weightedKernelFunction (Ω : Set (Ambient d)) (l : ℝ) (γ z : ℂ)
    (p : Ambient d × Ambient d) : ℂ :=
  ((D.weight z p.1+D.weight z p.2:ℝ):ℂ)^6*
    ((D.correctedRaw l γ z p.2-D.correctedRaw l γ z p.1)*
      domainFourierIndicator Ω (p.1-p.2))

lemma weightedKernelFunction_norm_sq (Ω : Set (Ambient d)) (l : ℝ) (γ z : ℂ)
    (p : Ambient d × Ambient d) :
    ‖D.weightedKernelFunction Ω l γ z p‖^2=
      (D.weight z p.1+D.weight z p.2)^12*
        ‖(D.correctedRaw l γ z p.2-D.correctedRaw l γ z p.1)*
          domainFourierIndicator Ω (p.1-p.2)‖^2 := by
  have hw : 0 ≤ D.weight z p.1+D.weight z p.2 := by
    linarith [D.weight_one_le z p.1,D.weight_one_le z p.2]
  simp only [weightedKernelFunction,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hw,mul_pow,← pow_mul]

lemma weightedKernelFunction_affine (Ω : Set (Ambient d)) (l : ℝ) (γ z : ℂ) :
    D.weightedKernelFunction Ω l γ z=
      D.weightedKernelFunction Ω l 0 z+
        γ • (D.weightedKernelFunction Ω l 1 z-D.weightedKernelFunction Ω l 0 z) := by
  funext p
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  unfold weightedKernelFunction correctedRaw correctedProfile
  ring

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include hs in
lemma weightedKernelFunction_measurable (l : ℝ) (γ z : ℂ) :
    Measurable (D.weightedKernelFunction Ω l γ z) := by
  have hf : volume Ω<⊤ := by
    simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter] using
      measure_lt_top (volume.restrict Ω) univ
  unfold weightedKernelFunction
  exact ((Complex.continuous_ofReal.measurable.comp
    ((D.measurable_weight z).comp measurable_fst |>.add
      ((D.measurable_weight z).comp measurable_snd))).pow_const 6).mul
    (((D.measurable_correctedRaw l γ z).comp measurable_snd |>.sub
      ((D.measurable_correctedRaw l γ z).comp measurable_fst)).mul
        ((domainFourierIndicator_continuous hs hf).measurable.comp
          (measurable_fst.sub measurable_snd)))

include hs in
lemma weightedKernel_eq_product {l : ℝ} (hl : 0<l) (γ : ℂ)
    {z : ℂ} (hz : z ∈ primaryStrip n) :
    D.weightedKernel (Ω := Ω) hl γ z=
      ∫⁻ p,ENNReal.ofReal (‖D.weightedKernelFunction Ω l γ z p‖^2)
        ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d) := by
  rw [lintegral_prod _ ((D.weightedKernelFunction_measurable hs l γ z).norm.pow_const 2
    |>.ennreal_ofReal.aemeasurable),D.weightedKernel_eq_raw hl γ hz]
  simp_rw [D.weightedKernelFunction_norm_sq]

include hs b c in
lemma weightedKernelFunction_memLp {l : ℝ} (hl : 0<l) (γ : ℂ)
    {z : ℂ} (hz : z ∈ primaryStrip n) :
    MemLp (D.weightedKernelFunction Ω l γ z) 2
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) := by
  have hm : AEStronglyMeasurable (D.weightedKernelFunction Ω l γ z)
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) :=
    (D.weightedKernelFunction_measurable hs l γ z).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ⟨hm.norm.pow 2,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _),
    ← D.weightedKernel_eq_product hs hl γ hz]
  exact D.weightedKernel_lt_top hs c b hl γ z

def weightedKernelL2 {l : ℝ} (hl : 0<l) (γ : ℂ)
    {z : ℂ} (hz : z ∈ primaryStrip n) :
    Lp ℂ 2 ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) :=
  (D.weightedKernelFunction_memLp hs b c hl γ hz).toLp _

lemma weightedKernelL2_sq_norm {l : ℝ} (hl : 0<l) (γ : ℂ)
    {z : ℂ} (hz : z ∈ primaryStrip n) :
    ‖D.weightedKernelL2 hs b c hl γ hz‖^2=
      (D.weightedKernel (Ω := Ω) hl γ z).toReal := by
  have he : ENNReal.ofReal (‖D.weightedKernelL2 hs b c hl γ hz‖^2)=
      D.weightedKernel (Ω := Ω) hl γ z := by
    rw [ofReal_sq_norm_L2,D.weightedKernel_eq_product hs hl γ hz]
    apply lintegral_congr_ae
    filter_upwards [(D.weightedKernelFunction_memLp hs b c hl γ hz).coeFn_toLp]
      with p hp
    change ENNReal.ofReal (‖(D.weightedKernelFunction_memLp hs b c hl γ hz).toLp _ p‖^2)=_
    rw [hp]
  rw [← he,ENNReal.toReal_ofReal (sq_nonneg _)]

lemma weightedKernelL2_affine {l : ℝ} (hl : 0<l) (γ : ℂ)
    {z : ℂ} (hz : z ∈ primaryStrip n) :
    D.weightedKernelL2 hs b c hl γ hz=
      D.weightedKernelL2 hs b c hl 0 hz+
        γ • (D.weightedKernelL2 hs b c hl 1 hz-D.weightedKernelL2 hs b c hl 0 hz) := by
  unfold weightedKernelL2
  rw [← MemLp.toLp_sub,← MemLp.toLp_const_smul,← MemLp.toLp_add]
  apply MemLp.toLp_congr
  exact Eventually.of_forall (congrFun (D.weightedKernelFunction_affine Ω l γ z))

lemma weightedKernelL2_gamma_continuous {l : ℝ} (hl : 0<l)
    {z : ℂ} (hz : z ∈ primaryStrip n) :
    Continuous (fun γ => D.weightedKernelL2 hs b c hl γ hz) := by
  have he : (fun γ => D.weightedKernelL2 hs b c hl γ hz)=
      (fun γ => D.weightedKernelL2 hs b c hl 0 hz+
        γ • (D.weightedKernelL2 hs b c hl 1 hz-D.weightedKernelL2 hs b c hl 0 hz)) :=
    funext (fun γ => D.weightedKernelL2_affine hs b c hl γ hz)
  rw [he]
  exact continuous_const.add (continuous_id.smul continuous_const)

include hs b c in
theorem weightedKernel_toReal_gamma_continuous {l : ℝ} (hl : 0<l)
    {z : ℂ} (hz : z ∈ primaryStrip n) :
    Continuous (fun γ => (D.weightedKernel (Ω := Ω) hl γ z).toReal) := by
  have he : (fun γ => (D.weightedKernel (Ω := Ω) hl γ z).toReal)=
      (fun γ => ‖D.weightedKernelL2 hs b c hl γ hz‖^2) :=
    funext (fun γ => (D.weightedKernelL2_sq_norm hs b c hl γ hz).symm)
  rw [he]
  exact (D.weightedKernelL2_gamma_continuous hs b c hl hz).norm.pow 2

include hs b c in
theorem weightedKernel_circle_intervalIntegrable {l : ℝ} (hl : 0<l)
    {z : ℂ} (hz : z ∈ primaryStrip n) (γ₀ : ℂ) (r : ℝ) :
    IntervalIntegrable
      (fun θ => (D.weightedKernel (Ω := Ω) hl (circleMap γ₀ r θ) z).toReal)
      volume 0 (2*Real.pi) :=
  ((D.weightedKernel_toReal_gamma_continuous hs b c hl hz).comp
    (continuous_circleMap γ₀ r)).intervalIntegrable _ _

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Cauchy's formula with the finite weighted-kernel circle average

The right side is an integral, not a supremum. The coefficient retains
the independent positive spectral level and the exact angular 2π.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Filter Metric Set
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
theorem correctedPrincipalLogTrace_gamma_circle_average_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    ‖deriv (fun γ => D.correctedPrincipalLogTrace hs b hl γ a z) (γ₀:ℂ)‖≤
      ((4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
        (a⁻¹^2/2+a⁻¹^3/3))/(2*Real.pi*(D.gammaDiskRadius z/2))*
          ∫ θ in (0:ℝ)..2*Real.pi,
            (D.weightedKernel (Ω := Ω) hl
              (circleMap (γ₀:ℂ) (D.gammaDiskRadius z/2) θ) z).toReal := by
  let r := D.gammaDiskRadius z/2
  let B := (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
    (a⁻¹^2/2+a⁻¹^3/3)
  let G (γ : ℂ) := D.correctedPrincipalLogTrace hs b hl γ a z
  let w (θ : ℝ) := circleMap (γ₀:ℂ) r θ
  let J (θ : ℝ) := deriv (circleMap (γ₀:ℂ) r) θ • ((1/(w θ-(γ₀:ℂ))^2) • G (w θ))
  let F (θ : ℝ) := (D.weightedKernel (Ω := Ω) hl (w θ) z).toReal
  have hr : 0<r := div_pos (D.gammaDiskRadius_pos hu) (by norm_num)
  have hrR : r<D.gammaDiskRadius z := by
    dsimp only [r]
    linarith [D.gammaDiskRadius_pos hu]
  have hw (θ : ℝ) : ‖w θ-(γ₀:ℂ)‖=r :=
    mem_sphere_iff_norm.mp (circleMap_mem_sphere (γ₀:ℂ) hr.le θ)
  have hJ (θ : ℝ) : ‖J θ‖=r⁻¹*‖G (w θ)‖ := by
    dsimp only [J]
    rw [norm_smul,norm_smul,deriv_circleMap,norm_mul,norm_circleMap_zero,
      abs_of_pos hr,Complex.norm_I,mul_one,norm_div,norm_one,norm_pow,hw]
    field_simp
  have hGc : Continuous (fun θ : ℝ => G (w θ)) := by
    rw [continuous_iff_continuousAt]
    intro θ
    exact (D.correctedPrincipalLogTrace_gamma_differentiableAt hs b c hl ha
      γ₀ hγ₀ hz hu ((hw θ).trans_lt hrR)).continuousAt.comp
        (continuous_circleMap (γ₀:ℂ) r).continuousAt
  have hJi : IntervalIntegrable (fun θ => ‖J θ‖) volume 0 (2*Real.pi) := by
    have he : (fun θ => ‖J θ‖)=(fun θ => r⁻¹*‖G (w θ)‖) := funext hJ
    rw [he]
    exact (continuous_const.mul hGc.norm).intervalIntegrable _ _
  have hFi : IntervalIntegrable F volume 0 (2*Real.pi) :=
    D.weightedKernel_circle_intervalIntegrable hs b c hl hz (γ₀:ℂ) r
  have hbound (θ : ℝ) : ‖J θ‖≤(r⁻¹*B)*F θ := by
    rw [hJ]
    exact (mul_le_mul_of_nonneg_left
      (D.correctedPrincipalLogTrace_weighted_bound hs b c hl ha γ₀ hγ₀ hz hu
        ((hw θ).le.trans hrR.le)) (inv_nonneg.mpr hr.le)).trans_eq (by
          dsimp only [G,B,F]
          ring)
  have hI : ‖∫ θ in (0:ℝ)..2*Real.pi,J θ‖≤
      (r⁻¹*B)*(∫ θ in (0:ℝ)..2*Real.pi,F θ) := by
    calc
      _ ≤ ∫ θ in (0:ℝ)..2*Real.pi,‖J θ‖ :=
        intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
      _ ≤ ∫ θ in (0:ℝ)..2*Real.pi,(r⁻¹*B)*F θ :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le hJi
          (hFi.const_mul _) (fun θ _ => hbound θ)
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hC := congrArg norm
    (D.correctedPrincipalLogTrace_gamma_cauchy hs b c hl ha γ₀ hγ₀ hz hu)
  have hpi : ‖(2*Real.pi*Complex.I:ℂ)‖=2*Real.pi := by
    simp
  change ‖∫ θ in (0:ℝ)..2*Real.pi,J θ‖=‖(2*Real.pi*Complex.I:ℂ) • deriv G (γ₀:ℂ)‖ at hC
  rw [norm_smul,hpi] at hC
  rw [hC] at hI
  have hdiv : ‖deriv G (γ₀:ℂ)‖≤
      ((r⁻¹*B)*(∫ θ in (0:ℝ)..2*Real.pi,F θ))/(2*Real.pi) :=
    (le_div_iff₀ Real.two_pi_pos).mpr (by
      rw [mul_comm ‖deriv G (γ₀:ℂ)‖]
      exact hI)
  exact hdiv.trans_eq (by dsimp only [B,r,F,w]; field_simp)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Upper-strip holomorphy of the original principal log trace

The multiplier and both off-diagonal HS factors are
holomorphic on the strip. A local compact disk stays in that strip.
The ray integral is identified with the original absolute diagonal trace.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Metric Set
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

lemma primaryUpperStrip_isOpen (n : ℕ) : IsOpen (primaryUpperStrip n) :=
  (primaryStrip_isOpen n).inter (isOpen_lt continuous_const Complex.continuous_im)

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
set_option maxHeartbeats 500000 in
omit [Countable κ] in
theorem correctedPrincipalLogTrace_upper_differentiableAt {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z₀ : ℂ} (hz₀ : z₀ ∈ primaryUpperStrip n) :
    DifferentiableAt ℂ (fun z => D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a z) z₀ := by
  let U := domainFourierIsometry hs
  let T := primaryUpperStrip n
  let M := D.correctedMultiplier hl (γ:ℂ)
  let A := D.correctedCompression hs hl (γ:ℂ)
  let X := D.correctedOffLeftColumns hs b c hl (γ:ℂ)
  let Y := D.correctedOffRightColumns hs b hl (γ:ℂ)
  have hT : IsOpen T := primaryUpperStrip_isOpen n
  obtain ⟨ε,hε,hεT⟩ := Metric.isOpen_iff.mp hT z₀ hz₀
  let r := ε/2
  have hr : 0<r := div_pos hε (by norm_num)
  have hdisk : closedBall z₀ r⊆T := by
    intro z hz
    exact hεT (mem_ball_iff_norm.mpr ((mem_closedBall_iff_norm.mp hz).trans_lt
      (by dsimp only [r]; linarith)))
  let S := closedBall z₀ r ×ˢ Icc (0:ℝ) 1
  let R (z : ℂ) (t : ℝ) := logRayInverse ((a:ℂ)⁻¹ • M z) t
  let C (z : ℂ) (t : ℝ) := logRayInverse ((a:ℂ)⁻¹ • A z) t
  let Rp (z : ℂ) (t : ℝ) :=
    R z t*(((t:ℂ)*(a:ℂ)⁻¹) • deriv M z)*R z t
  let Cp (z : ℂ) (t : ℝ) :=
    C z t*(((t:ℂ)*(a:ℂ)⁻¹) • deriv A z)*C z t
  let x (z : ℂ) (t : ℝ) := ((t/a^2:ℝ):ℂ) • hsColumnsLeftAction c (C z t) (X z)
  let y (z : ℂ) (t : ℝ) :=
    hsColumnsLeftAction b (R z t) (hsColumnsRightAction b (Y z) (C z t))
  let xp (z : ℂ) (t : ℝ) := ((t/a^2:ℝ):ℂ) •
    (hsColumnsLeftAction c (Cp z t) (X z)+hsColumnsLeftAction c (C z t) (deriv X z))
  let yp (z : ℂ) (t : ℝ) :=
    hsColumnsLeftAction b (Rp z t) (hsColumnsRightAction b (Y z) (C z t))+
      hsColumnsLeftAction b (R z t)
        (hsColumnsRightAction b (deriv Y z) (C z t)+
          hsColumnsRightAction b (Y z) (Cp z t))
  let F (z : ℂ) (t : ℝ) := hsRectangularTrace b c (x z t) (y z t)
  let Fp (z : ℂ) (t : ℝ) :=
    hsRectangularTrace b c (xp z t) (y z t)+hsRectangularTrace b c (x z t) (yp z t)
  have hM : DifferentiableOn ℂ M T :=
    (D.correctedMultiplier_holomorphic hl (γ:ℂ)).mono inter_subset_left
  have hA : DifferentiableOn ℂ A T :=
    (D.correctedCompression_holomorphic hs hl (γ:ℂ)).mono inter_subset_left
  have hX : DifferentiableOn ℂ X T := by
    intro z hz
    exact (hsColumnsRightAction_complex_differentiableAt c
      ((D.correctedLeftColumns_holomorphic b c hl (γ:ℂ) z hz.1).differentiableAt
        ((primaryStrip_isOpen n).mem_nhds hz.1))
      (differentiableAt_const _)).differentiableWithinAt
  have hY : DifferentiableOn ℂ Y T := by
    intro z hz
    exact (hsColumnsLeftAction_complex_differentiableAt b
      (differentiableAt_const _)
      ((D.correctedRightColumns_holomorphic b hl (γ:ℂ) z hz.1).differentiableAt
        ((primaryStrip_isOpen n).mem_nhds hz.1))).differentiableWithinAt
  have hMpos (z : ℂ) (hz : z ∈ T) (s : ℝ) (hs' : 0<s) :
      (s:ℂ) ∈ resolventSet ℂ (M z) :=
    D.correctedMultiplier_upper_resolvent hl hs' γ hγ hz.1 hz.2
  have hApos (z : ℂ) (hz : z ∈ T) (s : ℝ) (hs' : 0<s) :
      (s:ℂ) ∈ resolventSet ℂ (A z) :=
    D.correctedCompression_upper_resolvent hs b hl γ hγ hz.1 hz.2
      (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp)
  have hreg (z : ℂ) (hz : z ∈ T) :
      LogRayRegular ((a:ℂ)⁻¹ • M z) ∧ LogRayRegular ((a:ℂ)⁻¹ • A z) :=
    ⟨logRayRegular_of_positive_resolvent _ ha (hMpos z hz),
      logRayRegular_of_positive_resolvent _ ha (hApos z hz)⟩
  have hproj : ∀ p ∈ S,p.1 ∈ T := fun p hp => hdisk hp.1
  have hRc : ContinuousOn (fun p : ℂ × ℝ => R p.1 p.2) S :=
    logRayInverse_uncurry_continuousOn_local
      (hM.continuousOn.comp continuous_fst.continuousOn hproj) (a:ℂ)⁻¹
      (fun p hp => (hreg p.1 (hproj p hp)).1 p.2 hp.2)
  have hCc : ContinuousOn (fun p : ℂ × ℝ => C p.1 p.2) S :=
    logRayInverse_uncurry_continuousOn_local
      (hA.continuousOn.comp continuous_fst.continuousOn hproj) (a:ℂ)⁻¹
      (fun p hp => (hreg p.1 (hproj p hp)).2 p.2 hp.2)
  have hMc : ContinuousOn (fun p : ℂ × ℝ => deriv M p.1) S :=
    (hM.deriv hT).continuousOn.comp continuous_fst.continuousOn hproj
  have hAc : ContinuousOn (fun p : ℂ × ℝ => deriv A p.1) S :=
    (hA.deriv hT).continuousOn.comp continuous_fst.continuousOn hproj
  have hcoef : ContinuousOn (fun p : ℂ × ℝ => (p.2:ℂ)*(a:ℂ)⁻¹) S := by fun_prop
  have hscale : ContinuousOn (fun p : ℂ × ℝ => ((p.2/a^2:ℝ):ℂ)) S := by fun_prop
  have hRpc : ContinuousOn (fun p : ℂ × ℝ => Rp p.1 p.2) S :=
    (hRc.mul (hcoef.smul hMc)).mul hRc
  have hCpc : ContinuousOn (fun p : ℂ × ℝ => Cp p.1 p.2) S :=
    (hCc.mul (hcoef.smul hAc)).mul hCc
  have hXc : ContinuousOn (fun p : ℂ × ℝ => X p.1) S :=
    hX.continuousOn.comp continuous_fst.continuousOn hproj
  have hYc : ContinuousOn (fun p : ℂ × ℝ => Y p.1) S :=
    hY.continuousOn.comp continuous_fst.continuousOn hproj
  have hXpc : ContinuousOn (fun p : ℂ × ℝ => deriv X p.1) S :=
    (hX.deriv hT).continuousOn.comp continuous_fst.continuousOn hproj
  have hYpc : ContinuousOn (fun p : ℂ × ℝ => deriv Y p.1) S :=
    (hY.deriv hT).continuousOn.comp continuous_fst.continuousOn hproj
  have hxc : ContinuousOn (fun p : ℂ × ℝ => x p.1 p.2) S :=
    hscale.smul (hsColumnsLeftAction_continuousOn c hCc hXc)
  have hyc : ContinuousOn (fun p : ℂ × ℝ => y p.1 p.2) S :=
    hsColumnsLeftAction_continuousOn b hRc (hsColumnsRightAction_continuousOn b hYc hCc)
  have hxpc : ContinuousOn (fun p : ℂ × ℝ => xp p.1 p.2) S :=
    hscale.smul ((hsColumnsLeftAction_continuousOn c hCpc hXc).add
      (hsColumnsLeftAction_continuousOn c hCc hXpc))
  have hypc : ContinuousOn (fun p : ℂ × ℝ => yp p.1 p.2) S :=
    (hsColumnsLeftAction_continuousOn b hRpc
      (hsColumnsRightAction_continuousOn b hYc hCc)).add
        (hsColumnsLeftAction_continuousOn b hRc
          ((hsColumnsRightAction_continuousOn b hYpc hCc).add
            (hsColumnsRightAction_continuousOn b hYc hCpc)))
  have htrace {v : ℂ × ℝ → ℓ²(κ,ComplexDomainL2 Ω)}
      {w : ℂ × ℝ → ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d))}
      (hv : ContinuousOn v S) (hw : ContinuousOn w S) :
      ContinuousOn (fun p => hsRectangularTrace b c (v p) (w p)) S := by
    simpa only [Function.comp_def,hsRectangularTraceMap_apply] using
      ((hsRectangularTraceMap b c).continuous.comp_continuousOn hv).clm_apply hw
  have hFc : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) S := htrace hxc hyc
  have hFpc : ContinuousOn (fun p : ℂ × ℝ => Fp p.1 p.2) S :=
    (htrace hxpc hyc).add (htrace hxc hypc)
  have hFd (z : ℂ) (hz : z ∈ closedBall z₀ r) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun z => F z t) (Fp z t) z := by
    have hMz := (hM z (hdisk hz)).differentiableAt (hT.mem_nhds (hdisk hz))
    have hAz := (hA z (hdisk hz)).differentiableAt (hT.mem_nhds (hdisk hz))
    have hXz := (hX z (hdisk hz)).differentiableAt (hT.mem_nhds (hdisk hz))
    have hYz := (hY z (hdisk hz)).differentiableAt (hT.mem_nhds (hdisk hz))
    have hrz : HasDerivAt (fun z => R z t) (Rp z t) z :=
      logRayInverse_parameter_hasDerivAt (a:ℂ)⁻¹ t hMz.hasDerivAt
        ((hreg z (hdisk hz)).1 t ht)
    have hcz : HasDerivAt (fun z => C z t) (Cp z t) z :=
      logRayInverse_parameter_hasDerivAt (a:ℂ)⁻¹ t hAz.hasDerivAt
        ((hreg z (hdisk hz)).2 t ht)
    have hx : HasDerivAt (fun z => x z t) (xp z t) z := by
      convert (hsColumnsLeftAction_complex_hasDerivAt c hcz hXz.hasDerivAt).const_smul
        ((t/a^2:ℝ):ℂ) using 1
    have hy : HasDerivAt (fun z => y z t) (yp z t) z :=
      hsColumnsLeftAction_complex_hasDerivAt b hrz
        (hsColumnsRightAction_complex_hasDerivAt b hYz.hasDerivAt hcz)
    exact hsRectangularTrace_complex_hasDerivAt b c hx hy
  have hInt := intervalIntegral_hasDerivAt_of_continuousOn_disk_prod
    (mem_ball_self hr) hFc hFpc hFd
  have heq (z : ℂ) (hz : z ∈ T) :
      D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a z=∫ t in (0:ℝ)..1,F z t := by
    have hγdisk : ‖(γ:ℂ)-(γ:ℂ)‖≤D.gammaDiskRadius z := by
      simp only [sub_self,norm_zero]
      exact (D.gammaDiskRadius_pos hz.2).le
    rw [(D.correctedPrincipalLogTrace_ray_identity hs b c hl ha γ hγ hz.1 hz.2 hγdisk).2]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hF (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        (columnOperator c (x z t)).comp (columnOperator b (y z t))=
          relativeRayLogIntegrand U (M z) a t := by
      dsimp only [x,y,X,Y]
      simp only [map_smul,columnOperator_leftAction,columnOperator_rightAction,
        D.correctedOffLeftColumns_operator hs b c,D.correctedOffRightColumns_operator hs b,
        smul_comp,comp_assoc]
      exact (relativeRayLogIntegrand_fixed_HS_factor U (M z) ha
        (hMpos z hz) (hApos z hz) ht).symm
    dsimp only [F]
    rw [hsRectangularTrace_eq]
    simp_rw [hF t ⟨ht.1.le,ht.2⟩,
      relativeRayLogIntegrand_eq_resolvent U (M z) ha ht.1
        (hMpos z hz (a/t) (div_pos ha ht.1)) (hApos z hz (a/t) (div_pos ha ht.1)),
      smul_apply,inner_smul_right]
    rw [tsum_mul_left]
    rfl
  have he : (fun z => D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a z)=ᶠ[𝓝 z₀]
      (fun z => ∫ t in (0:ℝ)..1,F z t) := by
    filter_upwards [hT.mem_nhds hz₀] with z hz
    exact heq z hz
  exact hInt.differentiableAt.congr_of_eventuallyEq he

include c in
omit [Countable κ] in
theorem correctedPrincipalLogTrace_upper_holomorphic {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2) :
    DifferentiableOn ℂ (fun z => D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a z)
      (primaryUpperStrip n) := by
  intro z hz
  exact (D.correctedPrincipalLogTrace_upper_differentiableAt hs b c hl ha γ hγ hz).differentiableWithinAt

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Two-sided trace continuity and quantum-log holomorphy

The absolute diagonal variation is bounded by the variation of the
genuine second HS factor. The principal logarithm is treated only
where its actual ray is regular. No nonnormal spectral trace formula
or algebraic multiplicity conclusion is asserted here.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Metric Set
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

set_option maxHeartbeats 1600000 in
/-- Holomorphy of the original absolute trace, from an actual fixed
HS product and inverse regularity on an open set. -/
theorem principalRayLogTrace_holomorphic_of_fixed_HS
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℂ → ℓ²(ι,G)) (A : ℂ → H →L[ℂ] H) (a : ℝ)
    {U : Set ℂ} (hU : IsOpen U)
    (hy : DifferentiableOn ℂ y U) (hA : DifferentiableOn ℂ A U)
    (hfactor : ∀ z ∈ U,A z=(columnOperator c x).comp (columnOperator b (y z)))
    (hreg : ∀ z ∈ U,LogRayRegular ((a:ℂ)⁻¹ • A z)) :
    DifferentiableOn ℂ
      (fun z => ∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ • A z) (b i)⟫_ℂ) U := by
  intro z₀ hz₀
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let r := ε/2
  have hr : 0<r := div_pos hε (by norm_num)
  have hdisk : closedBall z₀ r⊆U := by
    intro z hz
    exact hεU (mem_ball_iff_norm.mpr ((mem_closedBall_iff_norm.mp hz).trans_lt
      (by dsimp only [r]; linarith)))
  let S := closedBall z₀ r ×ˢ Icc (0:ℝ) 1
  let R (z : ℂ) (t : ℝ) := logRayInverse ((a:ℂ)⁻¹ • A z) t
  let Rp (z : ℂ) (t : ℝ) :=
    R z t*(((t:ℂ)*(a:ℂ)⁻¹) • deriv A z)*R z t
  let v (z : ℂ) (t : ℝ) := -((a:ℂ)⁻¹ • hsColumnsRightAction b (y z) (R z t))
  let vp (z : ℂ) (t : ℝ) := -((a:ℂ)⁻¹ •
    (hsColumnsRightAction b (deriv y z) (R z t)+hsColumnsRightAction b (y z) (Rp z t)))
  let F (z : ℂ) (t : ℝ) := hsRectangularTrace b c x (v z t)
  let Fp (z : ℂ) (t : ℝ) := hsRectangularTrace b c x (vp z t)
  have hproj : ∀ p ∈ S,p.1 ∈ U := fun p hp => hdisk hp.1
  have hRc : ContinuousOn (fun p : ℂ × ℝ => R p.1 p.2) S :=
    logRayInverse_uncurry_continuousOn_local
      (hA.continuousOn.comp continuous_fst.continuousOn hproj) (a:ℂ)⁻¹
      (fun p hp => hreg p.1 (hproj p hp) p.2 hp.2)
  have hAc : ContinuousOn (fun p : ℂ × ℝ => deriv A p.1) S :=
    (hA.deriv hU).continuousOn.comp continuous_fst.continuousOn hproj
  have hcoef : ContinuousOn (fun p : ℂ × ℝ => (p.2:ℂ)*(a:ℂ)⁻¹) S := by fun_prop
  have hRpc : ContinuousOn (fun p : ℂ × ℝ => Rp p.1 p.2) S :=
    (hRc.mul (hcoef.smul hAc)).mul hRc
  have hyc : ContinuousOn (fun p : ℂ × ℝ => y p.1) S :=
    hy.continuousOn.comp continuous_fst.continuousOn hproj
  have hypc : ContinuousOn (fun p : ℂ × ℝ => deriv y p.1) S :=
    (hy.deriv hU).continuousOn.comp continuous_fst.continuousOn hproj
  have hvc : ContinuousOn (fun p : ℂ × ℝ => v p.1 p.2) S := by
    have h := (hsColumnsRightAction_continuousOn b hyc hRc).const_smul (a:ℂ)⁻¹
    intro p hp
    exact (h p hp).neg
  have hvpc : ContinuousOn (fun p : ℂ × ℝ => vp p.1 p.2) S := by
    have h := ((hsColumnsRightAction_continuousOn b hypc hRc).add
      (hsColumnsRightAction_continuousOn b hyc hRpc)).const_smul (a:ℂ)⁻¹
    intro p hp
    exact (h p hp).neg
  have hFc : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) S :=
    (hsRectangularTraceMap b c x).continuous.comp_continuousOn hvc
  have hFpc : ContinuousOn (fun p : ℂ × ℝ => Fp p.1 p.2) S :=
    (hsRectangularTraceMap b c x).continuous.comp_continuousOn hvpc
  have hFd (z : ℂ) (hz : z ∈ closedBall z₀ r) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun z => F z t) (Fp z t) z := by
    have hAz := (hA z (hdisk hz)).differentiableAt (hU.mem_nhds (hdisk hz))
    have hyz := (hy z (hdisk hz)).differentiableAt (hU.mem_nhds (hdisk hz))
    have hRz : HasDerivAt (fun z => R z t) (Rp z t) z :=
      logRayInverse_parameter_hasDerivAt (a:ℂ)⁻¹ t hAz.hasDerivAt
        (hreg z (hdisk hz) t ht)
    have hv : HasDerivAt (fun z => v z t) (vp z t) z :=
      ((hsColumnsRightAction_complex_hasDerivAt b hyz.hasDerivAt hRz).const_smul
        (a:ℂ)⁻¹).neg
    exact (hsRectangularTraceMap b c x).hasFDerivAt.comp_hasDerivAt z hv
  have hInt := intervalIntegral_hasDerivAt_of_continuousOn_disk_prod
    (mem_ball_self hr) hFc hFpc hFd
  have heq (z : ℂ) (hz : z ∈ U) :
      (∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ • A z) (b i)⟫_ℂ)=
        ∫ t in (0:ℝ)..1,F z t := by
    rw [(principalRayLog_trace_HS_identity b c x (y z) (A z) a
      (hfactor z hz) (hreg z hz)).2]
    have he := (hsRectangularTraceMap b c x).intervalIntegral_comp_comm
      (principalRayHSRightIntegrand_intervalIntegrable b (y z) (A z) a (hreg z hz))
    exact he.symm
  have he : (fun z => ∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ • A z) (b i)⟫_ℂ)
      =ᶠ[𝓝 z₀] (fun z => ∫ t in (0:ℝ)..1,F z t) := by
    filter_upwards [hU.mem_nhds hz₀] with z hz
    exact heq z hz
  exact (hInt.differentiableAt.congr_of_eventuallyEq he).differentiableWithinAt

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
set_option maxHeartbeats 1600000 in
theorem correctedCompression_absolute_trace_bound {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    Summable (fun i => ‖⟪b i,D.correctedCompression hs hl γ z (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,D.correctedCompression hs hl γ z (b i)⟫_ℂ‖)≤
      ((1+‖γ‖)*D.boundConstant)*(realVolume Ω*
        (∫ ξ,liftedTrialSymbol D.E D.t D.R D.e D.r ξ ∂angularFrequencyMeasure d)) := by
  rw [D.correctedCompression_fixed_HS_factor hs b c hl γ]
  have h := hsRectangularTrace_absolute_bound b c (D.fixedTraceLeft b c)
    (D.fixedTraceRight b hl γ z)
  refine ⟨h.1,h.2.trans ?_⟩
  calc
    _ ≤ ‖D.fixedTraceLeft b c‖*(((1+‖γ‖)*D.boundConstant)*‖D.fixedTraceLeft b c‖) :=
      mul_le_mul_of_nonneg_left (D.fixedTraceRight_norm_le b c hl γ z) (norm_nonneg _)
    _ = ((1+‖γ‖)*D.boundConstant)*‖D.fixedTraceLeft b c‖^2 := by ring
    _ = _ := by rw [D.fixedTraceLeft_norm_sq b c]

set_option maxHeartbeats 1600000 in
theorem correctedCompression_absolute_trace_variation {l : ℝ} (hl : 0<l)
    (γ z w : ℂ) :
    Summable (fun i =>
      ‖⟪b i,(D.correctedCompression hs hl γ z-D.correctedCompression hs hl γ w) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,(D.correctedCompression hs hl γ z-
      D.correctedCompression hs hl γ w) (b i)⟫_ℂ‖)≤
      ‖D.fixedTraceLeft b c‖*‖D.fixedTraceRight b hl γ z-D.fixedTraceRight b hl γ w‖ := by
  have he : D.correctedCompression hs hl γ z-D.correctedCompression hs hl γ w=
      (columnOperator c (D.fixedTraceLeft b c)).comp
        (columnOperator b (D.fixedTraceRight b hl γ z-D.fixedTraceRight b hl γ w)) := by
    rw [D.correctedCompression_fixed_HS_factor hs b c hl γ,
      D.correctedCompression_fixed_HS_factor hs b c hl γ,map_sub,comp_sub]
  rw [he]
  exact hsRectangularTrace_absolute_bound b c _ _

include c in
theorem correctedCompression_trace_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ) :
    DifferentiableOn ℂ
      (fun z => ∑' i,⟪b i,D.correctedCompression hs hl γ z (b i)⟫_ℂ)
      (primaryStrip n) := by
  have he : (fun z => ∑' i,⟪b i,D.correctedCompression hs hl γ z (b i)⟫_ℂ)=
      (fun z => hsRectangularTrace b c (D.fixedTraceLeft b c) (D.fixedTraceRight b hl γ z)) := by
    funext z
    rw [D.correctedCompression_fixed_HS_factor hs b c hl γ,hsRectangularTrace_eq]
  rw [he]
  intro z hz
  exact (hsRectangularTraceMap b c (D.fixedTraceLeft b c)).differentiableAt.comp_differentiableWithinAt
    z (D.fixedTraceRight_holomorphic b hl γ z hz)

def fixedQuantumLogRight {l : ℝ} (hl : 0<l) (γ : ℂ) (a : ℝ) (z : ℂ) :
    ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d)) :=
  principalRayHSRight b (D.fixedTraceRight b hl γ z) (D.correctedCompression hs hl γ z) a

theorem quantumPrincipalLogTrace_fixed_HS_identity {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    D.quantumPrincipalLogTrace hs b hl γ a z=
      hsRectangularTrace b c (D.fixedTraceLeft b c) (D.fixedQuantumLogRight hs b hl γ a z) :=
  (principalRayLog_trace_HS_identity b c _ _ _ _
    (D.correctedCompression_fixed_HS_factor hs b c hl γ)
    (D.correctedPrincipalLog_ray_regular hs b hl ha γ₀ hγ₀ hz hu hγ).2).2

include c in
theorem quantumPrincipalLogTrace_upper_holomorphic {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2) :
    DifferentiableOn ℂ (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a)
      (primaryUpperStrip n) := by
  apply principalRayLogTrace_holomorphic_of_fixed_HS b c (D.fixedTraceLeft b c)
    (D.fixedTraceRight b hl (γ:ℂ)) (D.correctedCompression hs hl (γ:ℂ)) a
    (primaryUpperStrip_isOpen n)
    ((D.fixedTraceRight_holomorphic b hl (γ:ℂ)).mono inter_subset_left)
    ((D.correctedCompression_holomorphic hs hl (γ:ℂ)).mono inter_subset_left)
    (fun _ _ => D.correctedCompression_fixed_HS_factor hs b c hl (γ:ℂ))
  intro z hz
  exact logRayRegular_of_positive_resolvent _ ha (fun s hs' =>
    D.correctedCompression_upper_resolvent hs b hl γ hγ hz.1 hz.2
      (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp))

/-- Consume the fixed factor in the manuscript's original relative trace. -/
theorem correctedPrincipalLogTrace_eq_fixed_HS_sub_classical {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    D.correctedPrincipalLogTrace hs b hl γ a z=
      hsRectangularTrace b c (D.fixedTraceLeft b c) (D.fixedQuantumLogRight hs b hl γ a z)-
      (realVolume Ω:ℂ)*(∫ ξ,D.correctedClassicalLogRaw l γ a z ξ
        ∂angularFrequencyMeasure d) := by
  have h := (D.correctedPrincipalLogTrace_eq_quantum_sub_classical hs b c
    hl ha γ₀ hγ₀ hz hu hγ).2
  change D.correctedPrincipalLogTrace hs b hl γ a z=
    D.quantumPrincipalLogTrace hs b hl γ a z-_ at h
  rw [D.quantumPrincipalLogTrace_fixed_HS_identity hs b c hl ha γ₀ hγ₀ hz hu hγ] at h
  exact h

end PrimaryProfileData
end HighDimPolya

end
end
