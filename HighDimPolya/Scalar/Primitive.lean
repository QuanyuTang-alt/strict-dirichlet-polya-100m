/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Comparison
public import HighDimPolya.Scalar.Evolution
import Mathlib.Tactic

/-! # Integrated trace identity and lifted primitive -/

/-! ## Integrated scalar relative trace on compact time intervals

The continuous coefficient and the differential identity are proved for
the full compact spectrum. The integrating factor is exp(-t).
This module treats compact smooth tests, not the tail at infinity.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal ContDiff
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2400000 in
/-- Source scalar evolution for a compact smooth test xφ(x). The
constant is chosen before dimension, domain and translation, and both
positive and negative times in the prescribed compact interval occur. -/
theorem actualScalar_relative_trace_integrated_compact
    (φ : ℝ → ℝ) (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → φ x=0)
    (A : ℝ) (hA : 0≤A) :
    ∃ C : ℝ,0≤C ∧ ∀ {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤),∀ t ∈ Icc (-A) A,
    |actualScalarRelativeTrace hs ((d:ℝ)/2) R e r (fun x => x*φ x) t-
      Real.exp t*actualScalarRelativeTrace hs ((d:ℝ)/2) R e r (fun x => x*φ x) 0|≤
      (C/Real.sqrt ((d:ℝ)/2))*
        (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨CFun,hCc,hC0,htrace⟩ :=
    actualScalar_relative_trace_derivative_continuousCoefficient φ hcφ hφ hs0 hzero
  have h0mem : (0:ℝ) ∈ Icc (-A) A := ⟨by linarith,hA⟩
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0mem⟩ hCc.continuousOn
  let C₀ := CFun u
  have hC₀ : 0≤C₀ := hC0 u
  have hCbound (v : ℝ) (hv : v ∈ Icc (-A) A) : CFun v≤C₀ := hmax hv
  refine ⟨Real.exp A^2*C₀*A,by positivity,?_⟩
  intro d K hd R e r Ω hs hp hf t ht
  let p : ℝ := (d:ℝ)/2
  let W := weylTerm Ω p*heatDeficit Ω p
  let Q := actualScalarRelativeTrace hs p R e r (fun x => x*φ x)
  let F := fun v : ℝ => Real.exp (-v)*Q v
  have hdim : 0<d := by omega
  have hp0 : 0<p := half_pos (by exact_mod_cast hdim : (0:ℝ)<d)
  have hsqrt : 0<Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hW : 0≤W := by
    have ha := (heatDeficit_bounds hdim hs hp hf hp0).1.le
    have hw : 0≤weylTerm Ω p := by
      convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
        (radialWeylDensity_pos hdim).le using 1
      dsimp [p,weylTerm,radialWeylDensity]
      ring
    exact mul_nonneg hw ha
  let B := (Real.exp A*C₀/Real.sqrt p)*W
  have hB : 0≤B := by dsimp [B]; positivity
  have hFd (v : ℝ) (hv : v ∈ Icc (-A) A) :
      ∃ γ : ℝ,HasDerivAt F γ v ∧ |γ|≤B := by
    obtain ⟨δ,hδ,herr⟩ := htrace v hd R e r hs hp hf
    change HasDerivAt Q δ v at hδ
    change |δ-Q v|≤(CFun v/Real.sqrt p)*W at herr
    have he : HasDerivAt (fun v : ℝ => Real.exp (-v))
        (-Real.exp (-v)) v := by
      convert ((hasDerivAt_id v).neg).exp using 1 <;> simp
    have hγ : HasDerivAt F (Real.exp (-v)*(δ-Q v)) v := by
      convert he.mul hδ using 1
      ring
    refine ⟨Real.exp (-v)*(δ-Q v),hγ,?_⟩
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    have heA : Real.exp (-v)≤Real.exp A := Real.exp_le_exp.mpr (by linarith [hv.1])
    calc
      Real.exp (-v)*|δ-Q v| ≤ Real.exp A*((CFun v/Real.sqrt p)*W) :=
        mul_le_mul heA herr (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp A*((C₀/Real.sqrt p)*W) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hCbound v hv) hsqrt.le) hW)
          (Real.exp_pos _).le
      _ = B := by dsimp [B]; ring
  have hdiff (v : ℝ) (hv : v ∈ Icc (-A) A) : DifferentiableAt ℝ F v :=
    (hFd v hv).choose_spec.1.differentiableAt
  have hderiv (v : ℝ) (hv : v ∈ Icc (-A) A) : ‖deriv F v‖≤B := by
    obtain ⟨γ,hγ,hbound⟩ := hFd v hv
    rw [hγ.deriv,Real.norm_eq_abs]
    exact hbound
  have hm := (convex_Icc (-A) A).norm_image_sub_le_of_norm_deriv_le
    hdiff hderiv h0mem ht
  have hm' : |F t-F 0|≤B*A := by
    simp only [sub_zero,Real.norm_eq_abs] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hB)
  have hcancel : Real.exp t*(F t-F 0)=Q t-Real.exp t*Q 0 := by
    dsimp [F]
    rw [mul_sub,← mul_assoc,← Real.exp_add]
    simp
  have heA : Real.exp t≤Real.exp A := Real.exp_le_exp.mpr ht.2
  have hfinal := mul_le_mul heA hm' (abs_nonneg _) (Real.exp_pos _).le
  rw [← abs_of_pos (Real.exp_pos t),← abs_mul,hcancel] at hfinal
  change |Q t-Real.exp t*Q 0|≤(Real.exp A^2*C₀*A/Real.sqrt p)*W
  exact hfinal.trans_eq (by dsimp [B]; ring)

set_option maxHeartbeats 1200000 in
/-- Removing the auxiliary xφ representation: smooth division is
local division away from zero and identically zero near zero. -/
theorem actualScalar_relative_trace_integrated_compact_test
    (ψ : ℝ → ℝ) (hcψ : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → ψ x=0)
    (A : ℝ) (hA : 0≤A) :
    ∃ C : ℝ,0≤C ∧ ∀ {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤),∀ t ∈ Icc (-A) A,
    |actualScalarRelativeTrace hs ((d:ℝ)/2) R e r ψ t-
      Real.exp t*actualScalarRelativeTrace hs ((d:ℝ)/2) R e r ψ 0|≤
      (C/Real.sqrt ((d:ℝ)/2))*
        (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  let φ := fun x : ℝ => ψ x/x
  have hcφ : HasCompactSupport φ := by
    rw [hasCompactSupport_iff_eventuallyEq] at hcψ ⊢
    filter_upwards [hcψ] with x hx
    change ψ x/x=0
    change ψ x=0 at hx
    rw [hx,zero_div]
  have hzφ : ∀ x,|x|<s → φ x=0 := by
    intro x hx
    dsimp [φ]
    rw [hzero x hx,zero_div]
  have hφ : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : |x|<s
    · have hnb : ∀ᶠ y in nhds x,|y|<s :=
        (continuous_abs.tendsto x).eventually_lt_const hx
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hnb] with y hy
      exact hzφ y hy
    · have hx0 : x≠0 := by
        intro hx0
        apply hx
        simpa [hx0] using hs0
      exact hψ.contDiffAt.div contDiffAt_id hx0
  have hrepr : (fun x : ℝ => x*φ x)=ψ := by
    funext x
    by_cases hx : x=0
    · have hz := hzero 0 (by simpa using hs0)
      simp only [hx,zero_mul,hz]
    · dsimp [φ]
      field_simp
  obtain ⟨C,hC,hbound⟩ := actualScalar_relative_trace_integrated_compact φ hcφ hφ hs0 hzφ A hA
  rw [hrepr] at hbound
  exact ⟨C,hC,hbound⟩

end HighDimPolya

end
end

/-! ## Scalar frequency trace and the radial domain trace

Fourier inclusion identifies U* g U with P g P on its range. Their
zero eigenspaces can differ; the supplied test vanishes near zero.
The D_p below is the radial multiplier loss, not a Dirichlet loss.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped ENNReal InnerProductSpace NNReal ContDiff
set_option backward.isDefEq.respectTransparency false

lemma liftedInterpolationSymbolTop_zero_radial {d K : ℕ} (R : ℝ)
    (e : Fin K → Fin d) :
    liftedInterpolationSymbolTop ((d:ℝ)/2) 0 R e 0 0=radialSymbolTop d := by
  apply Lp.ext
  filter_upwards [liftedInterpolationSymbolTop_coeFn ((d:ℝ)/2) 0 R e 0 0,
    radialSymbolTop_coeFn d] with x hG hg
  rw [hG,hg,liftedInterpolationSymbol_zero]
  simp only [add_zero,radialSymbol]
  congr 2
  ring

set_option maxHeartbeats 1200000 in
/-- Exact full nonzero spectral trace under the Fourier
inclusion; neither space's compact eigenmodes are renamed by fiat. -/
theorem domain_frequency_spectral_trace {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hc : IsCompactOperator (domainMultiplierCompression hs h))
    (hp : (domainMultiplierCompression hs h).IsPositive)
    {f : ℝ → ℝ} {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    (∑' i : CompactEigenIndex (domainMultiplierCompression hs h),f i.1.re)=
      ∑' i : CompactEigenIndex (domainFourierProjection hs*
        boundedMultiplier _ h*domainFourierProjection hs),f i.1.re := by
  let U := domainFourierIsometry hs
  let A := domainMultiplierCompression hs h
  have he := compact_cutoff_trace_isometric_extension U A hc hp hs0 hzero
  have hB : U.toContinuousLinearMap.comp (A.comp (adjoint U.toContinuousLinearMap))=
      domainFourierProjection hs*boundedMultiplier _ h*
        domainFourierProjection hs := by
    change U.toContinuousLinearMap.comp
      (((adjoint U.toContinuousLinearMap).comp
        ((boundedMultiplier _ h).comp U.toContinuousLinearMap)).comp
          (adjoint U.toContinuousLinearMap))=
      ((U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)).comp
        (boundedMultiplier _ h)).comp
          (U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap))
    simp only [comp_assoc]
  rw [hB] at he
  exact he

theorem radial_frequency_spectral_trace {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {f : ℝ → ℝ} {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    (∑' i : RadialEigenIndex hs,f i.1.re)=
      ∑' i : CompactEigenIndex (domainFourierProjection hs*
        boundedMultiplier _ (radialSymbolTop d)*domainFourierProjection hs),f i.1.re :=
  domain_frequency_spectral_trace hs (radialSymbolTop d)
    (radial_compression_isCompactOperator hs) (radial_compression_isPositive hs) hs0 hzero

theorem shifted_radial_frequency_spectral_trace {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    {f : ℝ → ℝ} {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    (∑' i : RadialEigenIndex hs,f i.1.re)=
      ∑' i : CompactEigenIndex (domainFourierProjection hs*
        boundedMultiplier _ (translatedSymbolTop r (radialSymbolTop d))*
          domainFourierProjection hs),f i.1.re := by
  let V := domainModulationEquiv Ω r
  let A := domainMultiplierCompression hs (radialSymbolTop d)
  let A' := domainMultiplierCompression hs (translatedSymbolTop r (radialSymbolTop d))
  have hAe : A'=V.conjStarAlgEquiv A := translatedCompression_eq_conjugate hs r _
  have hcp : IsCompactOperator A' := by
    rw [hAe,LinearIsometryEquiv.conjStarAlgEquiv_apply]
    exact ((radial_compression_isCompactOperator hs).comp_clm
      (V.symm : ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω)).clm_comp
        (V : ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω)
  have hpp : A'.IsPositive := by
    rw [hAe,LinearIsometryEquiv.conjStarAlgEquiv_apply,← V.adjoint_eq_symm]
    exact (radial_compression_isPositive hs).conj_adjoint _
  have he := compact_cutoff_trace_unitary_conjugation V A
    (radial_compression_isCompactOperator hs) (radial_compression_isPositive hs) hs0 hzero
  rw [← hAe] at he
  exact he.trans (domain_frequency_spectral_trace hs _ hcp hpp hs0 hzero)

lemma liftedInterpolationSymbolTop_zero_shifted_radial {d K : ℕ} (R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    liftedInterpolationSymbolTop ((d:ℝ)/2) 0 R e r 0=
      translatedSymbolTop r (radialSymbolTop d) := by
  apply Lp.ext
  filter_upwards [liftedInterpolationSymbolTop_coeFn ((d:ℝ)/2) 0 R e r 0,
    translatedSymbolTop_coeFn r (radialSymbolTop d),
    (measurePreserving_add_right (angularFrequencyMeasure d) r).quasiMeasurePreserving.ae
      (radialSymbolTop_coeFn d)] with x hG htr hg
  rw [hG,htr,hg,liftedInterpolationSymbol_zero]
  dsimp [radialSymbol]
  congr 2
  ring

theorem actualScalar_relative_trace_zero_shifted_radial {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (R : ℝ) (e : Fin K → Fin d) (r : Ambient d) {f : ℝ → ℝ} {s : ℝ}
    (hs0 : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    actualScalarRelativeTrace hs ((d:ℝ)/2) R e r f 0=
      (∑' i : RadialEigenIndex hs,f i.1.re)-
        realVolume Ω*(∫ x,f (radialSymbol d x) ∂angularFrequencyMeasure d) := by
  unfold actualScalarRelativeTrace
  rw [liftedInterpolationSymbolTop_zero_shifted_radial]
  dsimp only
  rw [← shifted_radial_frequency_spectral_trace hs r hs0 hzero]
  have hg (x : Ambient d) : profile (0-(‖x+r‖^2-(d:ℝ)/2))=radialSymbol d (x+r) := by
    dsimp [radialSymbol]
    congr 1
    ring
  simp_rw [hg]
  rw [integral_add_right_eq_self (fun x => f (radialSymbol d x)) r]

theorem actualScalar_relative_trace_zero_radial {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (R : ℝ) (e : Fin K → Fin d) {f : ℝ → ℝ} {s : ℝ}
    (hs0 : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    actualScalarRelativeTrace hs ((d:ℝ)/2) R e 0 f 0=
      (∑' i : RadialEigenIndex hs,f i.1.re)-
        realVolume Ω*(∫ x,f (radialSymbol d x) ∂angularFrequencyMeasure d) := by
  unfold actualScalarRelativeTrace
  rw [liftedInterpolationSymbolTop_zero_radial]
  dsimp only
  rw [← radial_frequency_spectral_trace hs hs0 hzero]
  congr 1
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [add_zero,radialSymbol]
    congr 1
    ring_nf

set_option maxHeartbeats 1200000 in
/-- The frequency-space R_0 for a primitive equals its
proved D_p integral. This also applies to a primitive with constant
tail, provided it vanishes near zero; no tail evolution is claimed. -/
theorem actualScalar_relative_trace_zero_primitive {d K : ℕ} (hdim : 0<d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω)
    (hf : volume Ω<⊤) [IsFiniteMeasure (volume.restrict Ω)]
    (R : ℝ) (e : Fin K → Fin d) {h h' : ℝ → ℝ} {C L : ℝ≥0}
    (hh : LipschitzWith L h) (hb : ∀ y,‖h y‖≤C) (hh' : Continuous h')
    (hd : ∀ y,HasDerivAt h (h' y) y) (h0 : h 0=0)
    {B : ℝ} (hB : 0≤B) (hbound : ∀ y,‖h' y‖≤B)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → testPrimitive h x=0) :
    actualScalarRelativeTrace hs ((d:ℝ)/2) R e 0 (testPrimitive h) 0=
      -(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2))*
        (∫ y in Ioi (0:ℝ),radialDp hs y*h' y) := by
  rw [actualScalar_relative_trace_zero_radial hs R e hs0 hzero]
  have he := shifted_radial_testPrimitive_spectral_trace hdim hs hp hf (0:Ambient d)
    hh hb hh' hd h0 hB hbound
  simp_rw [shiftedRadialEigenbasis_apply,
    shiftedRadialMode_cfc_diagonal hs 0 (testPrimitive_lipschitz hh.continuous hb)] at he
  simpa only [add_zero] using he

theorem actualScalar_relative_trace_zero_shifted_primitive {d K : ℕ} (hdim : 0<d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω)
    (hf : volume Ω<⊤) [IsFiniteMeasure (volume.restrict Ω)]
    (R : ℝ) (e : Fin K → Fin d) (r : Ambient d) {h h' : ℝ → ℝ} {C L : ℝ≥0}
    (hh : LipschitzWith L h) (hb : ∀ y,‖h y‖≤C) (hh' : Continuous h')
    (hd : ∀ y,HasDerivAt h (h' y) y) (h0 : h 0=0)
    {B : ℝ} (hB : 0≤B) (hbound : ∀ y,‖h' y‖≤B)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → testPrimitive h x=0) :
    actualScalarRelativeTrace hs ((d:ℝ)/2) R e r (testPrimitive h) 0=
      -(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2))*
        (∫ y in Ioi (0:ℝ),radialDp hs y*h' y) := by
  have he := actualScalar_relative_trace_zero_primitive hdim hs hp hf R e
    hh hb hh' hd h0 hB hbound hs0 hzero
  rw [actualScalar_relative_trace_zero_radial hs R e hs0 hzero] at he
  rw [actualScalar_relative_trace_zero_shifted_radial hs R e r hs0 hzero]
  exact he

set_option maxHeartbeats 1200000 in
/-- Integrated compact-test scalar lemma with the original radial
domain spectral reference. The arbitrary real shift has been discharged. -/
theorem actualScalar_relative_trace_integrated_radial_reference
    (ψ : ℝ → ℝ) (hcψ : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → ψ x=0)
    (A : ℝ) (hA : 0≤A) :
    ∃ C : ℝ,0≤C ∧ ∀ {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤),∀ t ∈ Icc (-A) A,
    |actualScalarRelativeTrace hs ((d:ℝ)/2) R e r ψ t-
      Real.exp t*((∑' i : RadialEigenIndex hs,ψ i.1.re)-
        realVolume Ω*(∫ x,ψ (radialSymbol d x) ∂angularFrequencyMeasure d))|≤
      (C/Real.sqrt ((d:ℝ)/2))*
        (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨C,hC,hbound⟩ :=
    actualScalar_relative_trace_integrated_compact_test ψ hcψ hψ hs0 hzero A hA
  refine ⟨C,hC,?_⟩
  intro d K hd R e r Ω hs hp hf t ht
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have he := hbound hd R e r hs hp hf t ht
  rw [actualScalar_relative_trace_zero_shifted_radial hs R e r hs0 hzero] at he
  exact he

end HighDimPolya

end
end

/-! ## Taylor control of the scalar relative trace

The Fourier probability measures are built from actual domain eigenvectors.
This supplies uniform control of a small second-derivative approximation
error, including tests with a constant tail. It is not a scalar evolution
estimate by itself.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped InnerProductSpace ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

section Domain
variable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

/-- The probability measure of the Fourier image of the supplied actual
normalized domain basis vector. -/
def domainBasisFourierMeasure (i : ι) : Measure (Ambient d) :=
  (angularFrequencyMeasure d).withDensity (fun ξ =>
    ENNReal.ofReal (‖domainFourierIsometry hs (b i) ξ‖^2))

instance domainBasisFourierMeasure_probability (i : ι) :
    IsProbabilityMeasure (domainBasisFourierMeasure hs b i) := by
  constructor
  rw [domainBasisFourierMeasure,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← ofReal_sq_norm_L2,LinearIsometry.norm_map,
    b.orthonormal.norm_eq_one,one_pow,ENNReal.ofReal_one]

omit [IsFiniteMeasure (volume.restrict Ω)] [Countable ι] in
lemma integral_domainBasisFourierMeasure (i : ι) (f : Ambient d → ℝ) :
    (∫ ξ,f ξ ∂domainBasisFourierMeasure hs b i)=
      ∫ ξ,f ξ*‖domainFourierIsometry hs (b i) ξ‖^2 ∂angularFrequencyMeasure d := by
  rw [domainBasisFourierMeasure,integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]
  · exact ((Lp.stronglyMeasurable _).norm.measurable.pow_const 2).ennreal_ofReal
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

omit [IsFiniteMeasure (volume.restrict Ω)] [Countable ι] in
lemma domainBasisFourierMeasure_quadratic (q : Ambient d → ℝ)
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : (Q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] fun ξ => (q ξ:ℂ))
    (i : ι) :
    (∫ ξ,q ξ ∂domainBasisFourierMeasure hs b i)=
      Complex.re ⟪domainMultiplierCompression hs Q (b i),b i⟫_ℂ := by
  rw [integral_domainBasisFourierMeasure,domainMultiplierCompression,
    comp_apply,comp_apply,adjoint_inner_left,L2.inner_def]
  change (∫ ξ,q ξ*‖domainFourierIsometry hs (b i) ξ‖^2 ∂angularFrequencyMeasure d)=
    RCLike.re (∫ ξ,⟪boundedMultiplier (angularFrequencyMeasure d) Q
      (domainFourierIsometry hs (b i)) ξ,domainFourierIsometry hs (b i) ξ⟫_ℂ
        ∂angularFrequencyMeasure d)
  rw [← integral_re (𝕜 := ℂ) (L2.integrable_inner
    (boundedMultiplier (angularFrequencyMeasure d) Q (domainFourierIsometry hs (b i)))
      (domainFourierIsometry hs (b i)))]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) Q
    (domainFourierIsometry hs (b i)),hQ] with ξ hm hq
  rw [hm,hq]
  change q ξ*‖domainFourierIsometry hs (b i) ξ‖^2=
    Complex.re ⟪(q ξ:ℂ) • domainFourierIsometry hs (b i) ξ,
      domainFourierIsometry hs (b i) ξ⟫_ℂ
  rw [inner_smul_left,inner_self_eq_norm_sq_to_K,Complex.conj_ofReal]
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  change q ξ*(‖domainFourierIsometry hs (b i) ξ‖*‖domainFourierIsometry hs (b i) ξ‖)=
    q ξ*((‖domainFourierIsometry hs (b i) ξ‖:ℂ).re*(‖domainFourierIsometry hs (b i) ξ‖:ℂ).re-
      (‖domainFourierIsometry hs (b i) ξ‖:ℂ).im*(‖domainFourierIsometry hs (b i) ξ‖:ℂ).im)
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

omit [IsFiniteMeasure (volume.restrict Ω)] [Countable ι] in
lemma domainBasisFourierMeasure_second (q : Ambient d → ℝ)
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : (Q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] fun ξ => (q ξ:ℂ))
    (i : ι) :
    (∫ ξ,q ξ^2 ∂domainBasisFourierMeasure hs b i)=
      ‖boundedMultiplier (angularFrequencyMeasure d) Q
        (domainFourierIsometry hs (b i))‖^2 := by
  rw [integral_domainBasisFourierMeasure,sq_norm_L2_eq_integral]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) Q
    (domainFourierIsometry hs (b i)),hQ] with ξ hm hq
  rw [hm,hq,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

set_option maxHeartbeats 1200000 in
lemma domainBasisFourierMeasure_positive_trace (a : Ambient d → ℝ)
    (hc : Continuous a) (ha : ∀ ξ,0≤a ξ)
    (hi : Integrable a (angularFrequencyMeasure d)) :
    Summable (fun i => ∫ ξ,a ξ ∂domainBasisFourierMeasure hs b i) ∧
    (∑' i,∫ ξ,a ξ ∂domainBasisFourierMeasure hs b i)=
      realVolume Ω*(∫ ξ,a ξ ∂angularFrequencyMeasure d) := by
  have hdiag (i : ι) :
      Complex.re ⟪positiveMultiplierCompression Ω a hc ha hi (b i),b i⟫_ℂ=
        ∫ ξ,a ξ ∂domainBasisFourierMeasure hs b i := by
    rw [integral_domainBasisFourierMeasure]
    exact positiveMultiplierCompression_quadratic hs a hc ha hi _
  have ht := positiveMultiplierCompression_trace Ω a hc ha hi b
  unfold positiveDiagonalTrace at ht
  simp_rw [hdiag] at ht
  have hn (i : ι) : 0≤∫ ξ,a ξ ∂domainBasisFourierMeasure hs b i := integral_nonneg ha
  have hfin : (∑' i,ENNReal.ofReal (∫ ξ,a ξ ∂domainBasisFourierMeasure hs b i))≠⊤ := by
    rw [ht]
    exact (ENNReal.mul_lt_top
      (by simpa using measure_lt_top (volume.restrict Ω) univ) ENNReal.ofReal_lt_top).ne
  have hsum : Summable (fun i => ∫ ξ,a ξ ∂domainBasisFourierMeasure hs b i) := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using ENNReal.summable_toReal hfin
  refine ⟨hsum,?_⟩
  have hr := congrArg ENNReal.toReal ht
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hsum,
    ENNReal.toReal_ofReal (tsum_nonneg hn),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg ha)] at hr
  exact hr

set_option maxHeartbeats 1200000 in
lemma domainBasisFourierMeasure_signed_trace (a : Ambient d → ℝ)
    (hc : Continuous a) (hi : Integrable a (angularFrequencyMeasure d))
    (he : ∀ i,Integrable a (domainBasisFourierMeasure hs b i)) :
    Summable (fun i => ∫ ξ,a ξ ∂domainBasisFourierMeasure hs b i) ∧
    (∑' i,∫ ξ,a ξ ∂domainBasisFourierMeasure hs b i)=
      realVolume Ω*(∫ ξ,a ξ ∂angularFrequencyMeasure d) := by
  have hp := domainBasisFourierMeasure_positive_trace hs b
    (fun ξ => max (a ξ) 0) (hc.max continuous_const) (fun _ => le_max_right _ _) hi.pos_part
  have hn := domainBasisFourierMeasure_positive_trace hs b
    (fun ξ => max (-a ξ) 0) (hc.neg.max continuous_const) (fun _ => le_max_right _ _) hi.neg_part
  have hpoint (i : ι) : (∫ ξ,a ξ ∂domainBasisFourierMeasure hs b i)=
      (∫ ξ,max (a ξ) 0 ∂domainBasisFourierMeasure hs b i)-
        (∫ ξ,max (-a ξ) 0 ∂domainBasisFourierMeasure hs b i) :=
    integral_eq_integral_pos_part_sub_integral_neg_part (he i)
  simp_rw [hpoint]
  refine ⟨hp.1.sub hn.1,?_⟩
  rw [hp.1.tsum_sub hn.1,hp.2,hn.2,← mul_sub]
  congr 1
  exact (integral_eq_integral_pos_part_sub_integral_neg_part hi).symm

end Domain

set_option maxHeartbeats 800000 in
/-- Linearity of the full spectral relative trace. The
cutoff at zero proves summability; continuity proves the free integrals
at fixed dimension, without requiring compact support at infinity. -/
theorem actualScalarRelativeTrace_sub {d K : ℕ} (hd : 0<d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (R : ℝ) (e : Fin K → Fin d)
    (r : Ambient d) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {s : ℝ} (hs0 : 0<s) (hzf : ∀ x,|x|<s → f x=0)
    (hzg : ∀ x,|x|<s → g x=0) (t : ℝ) :
    actualScalarRelativeTrace hs ((d:ℝ)/2) R e r (fun x => f x-g x) t=
      actualScalarRelativeTrace hs ((d:ℝ)/2) R e r f t-
        actualScalarRelativeTrace hs ((d:ℝ)/2) R e r g t := by
  let P := domainFourierProjection hs
  let G := boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
  let A := P*G*P
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable ι := hilbertBasis_countable_of_separable b
  have hc : IsCompactOperator A := isCompactOperator_of_hilbertSchmidtEnergy_lt_top A b
    (actualScalar_compression_HS hs ((d:ℝ)/2) t R e r b)
  have hA : IsSelfAdjoint A :=
    (liftedInterpolationMultiplier_isSelfAdjoint ((d:ℝ)/2) t R e r 0).conjugate_self
      (domainFourierProjection_isSelfAdjoint hs)
  have hsf := compact_cutoff_spectral_summable A hc hA hs0 hzf
  have hsg := compact_cutoff_spectral_summable A hc hA hs0 hzg
  have hif : Integrable (fun ξ : Ambient d => f (profile (t-(‖ξ+r‖^2-(d:ℝ)/2))))
      (angularFrequencyMeasure d) := by
    simpa only [one_mul] using actualScalar_free_radial_integrable hd t r
      (w := fun _ => 1) continuous_const hf hs0 hzf
  have hig : Integrable (fun ξ : Ambient d => g (profile (t-(‖ξ+r‖^2-(d:ℝ)/2))))
      (angularFrequencyMeasure d) := by
    simpa only [one_mul] using actualScalar_free_radial_integrable hd t r
      (w := fun _ => 1) continuous_const hg hs0 hzg
  unfold actualScalarRelativeTrace
  change (∑' i : CompactEigenIndex A,(f i.1.re-g i.1.re))-
    realVolume Ω*(∫ ξ,f (profile (t-(‖ξ+r‖^2-(d:ℝ)/2)))-
      g (profile (t-(‖ξ+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d)=_
  rw [hsf.tsum_sub hsg,integral_sub hif hig]
  ring

set_option maxHeartbeats 1600000 in
/-- Scalar Taylor on the domain compression eigenvectors. Its
right-hand side is the off-diagonal energy, with no uniform
estimate supplied as a premise. -/
theorem domain_multiplier_spectral_trace_taylor {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (q : Ambient d → ℝ) (hq : Continuous q) {B : ℝ}
    (hqb : ∀ ξ,‖q ξ‖≤B)
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : (Q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] fun ξ => (q ξ:ℂ))
    (hc : IsCompactOperator (domainMultiplierCompression hs Q))
    (hA : IsSelfAdjoint (domainMultiplierCompression hs Q))
    {f f' : ℝ → ℝ} {M L : ℝ≥0} (hf : LipschitzWith M f)
    (hd : ∀ x,HasDerivAt f (f' x) x) (hL : LipschitzWith L f')
    (hi : Integrable (fun ξ => f (q ξ)) (angularFrequencyMeasure d))
    {s : ℝ} (hs0 : 0<s) (hz : ∀ x,|x|<s → f x=0)
    (hMU : hilbertSchmidtEnergy
      ((boundedMultiplier (angularFrequencyMeasure d) Q).comp
        (domainFourierIsometry hs).toContinuousLinearMap)
      (compactEigenbasis _ hc hA)<⊤) :
    let b := compactEigenbasis _ hc hA
    |(∑' i : CompactEigenIndex (domainMultiplierCompression hs Q),f i.1.re)-
      realVolume Ω*(∫ ξ,f (q ξ) ∂angularFrequencyMeasure d)|≤
      (L:ℝ)*(hilbertSchmidtEnergy
        (compressionOffDiagonal (domainFourierIsometry hs)
          (boundedMultiplier (angularFrequencyMeasure d) Q)) b).toReal := by
  let A := domainMultiplierCompression hs Q
  let b := compactEigenbasis A hc hA
  let U := domainFourierIsometry hs
  let G := boundedMultiplier (angularFrequencyMeasure d) Q
  let T := compressionOffDiagonal U G
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : Countable (CompactEigenIndex A) := hilbertBasis_countable_of_separable b
  have hqc (i : CompactEigenIndex A) : Integrable q (domainBasisFourierMeasure hs b i) :=
    Integrable.of_bound hq.aestronglyMeasurable B (Eventually.of_forall hqb)
  have hq2 (i : CompactEigenIndex A) :
      Integrable (fun ξ => q ξ^2) (domainBasisFourierMeasure hs b i) :=
    Integrable.of_bound (hq.pow 2).aestronglyMeasurable (B^2) (Eventually.of_forall fun ξ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hqb ξ) 2)
  have hmean (i : CompactEigenIndex A) :
      (∫ ξ,q ξ ∂domainBasisFourierMeasure hs b i)=i.1.re := by
    rw [domainBasisFourierMeasure_quadratic hs b q Q hQ,
      compactEigenbasis_eigen A hc hA,inner_smul_left,inner_self_eq_norm_sq_to_K,
      b.orthonormal.norm_eq_one]
    change Complex.re ((starRingEnd ℂ) i.1*(1:ℂ)^2)=i.1.re
    rw [one_pow,mul_one,Complex.conj_re]
  have hsecond := domainBasisFourierMeasure_second hs b q Q hQ
  have heigen (i : CompactEigenIndex A) : ‖A (b i)‖^2=i.1.re^2 := by
    rw [compactEigenbasis_eigen A hc hA,norm_smul,b.orthonormal.norm_eq_one,mul_one]
    have hr : (i.1.re:ℂ)=i.1 := Complex.conj_eq_iff_re.mp (compactEigenbasis_conj A hc hA i)
    rw [← hr,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_re]
  have hiv (i : CompactEigenIndex A) :
      Integrable (fun ξ => (q ξ-i.1.re)^2) (domainBasisFourierMeasure hs b i) := by
    have he : (fun ξ => (q ξ-i.1.re)^2)=fun ξ =>
        (q ξ^2-2*i.1.re*q ξ)+i.1.re^2 := by funext ξ; ring
    rw [he]
    exact ((hq2 i).sub ((hqc i).const_mul (2*i.1.re))).add (integrable_const _)
  have hv (i : CompactEigenIndex A) :
      (∫ ξ,(q ξ-i.1.re)^2 ∂domainBasisFourierMeasure hs b i)=‖T (b i)‖^2 := by
    have he : (fun ξ => (q ξ-i.1.re)^2)=fun ξ =>
        (q ξ^2-2*i.1.re*q ξ)+i.1.re^2 := by funext ξ; ring
    have hiSub : Integrable (fun ξ => q ξ^2-2*i.1.re*q ξ)
        (domainBasisFourierMeasure hs b i) := (hq2 i).sub ((hqc i).const_mul _)
    rw [he,integral_add hiSub (integrable_const (i.1.re^2)),
      integral_sub (hq2 i) ((hqc i).const_mul (2*i.1.re)),integral_const_mul,
      hmean,hsecond,integral_const,probReal_univ,smul_eq_mul,one_mul]
    have ht : ‖T (b i)‖^2=‖G (U (b i))‖^2-‖A (b i)‖^2 :=
      isometric_inclusion_variance_norm U (G (U (b i)))
    rw [ht,heigen]
    ring
  have hif (i : CompactEigenIndex A) :
      Integrable (fun ξ => f (q ξ)) (domainBasisFourierMeasure hs b i) :=
    Integrable.of_bound (hf.continuous.comp hq).aestronglyMeasurable (‖f 0‖+(M:ℝ)*B)
      (Eventually.of_forall fun ξ => by
        have hh := hf.norm_sub_le (q ξ) 0
        rw [sub_zero] at hh
        have hm := hh.trans (mul_le_mul_of_nonneg_left (hqb ξ) M.coe_nonneg)
        calc ‖f (q ξ)‖=‖(f (q ξ)-f 0)+f 0‖ := by rw [sub_add_cancel]
             _ ≤ ‖f (q ξ)-f 0‖+‖f 0‖ := norm_add_le _ _
             _ ≤ ‖f 0‖+(M:ℝ)*B := by linarith only [hm])
  have herr (i : CompactEigenIndex A) :
      |(∫ ξ,f (q ξ) ∂domainBasisFourierMeasure hs b i)-f i.1.re|≤(L:ℝ)*‖T (b i)‖^2 := by
    have hil : Integrable (fun ξ => (q ξ-i.1.re)*f' i.1.re)
        (domainBasisFourierMeasure hs b i) :=
      ((hqc i).sub (integrable_const i.1.re)).mul_const (f' i.1.re)
    have hiSub : Integrable (fun ξ => f (q ξ)-f i.1.re)
        (domainBasisFourierMeasure hs b i) := (hif i).sub (integrable_const _)
    have hir : Integrable (fun ξ => f (q ξ)-f i.1.re-(q ξ-i.1.re)*f' i.1.re)
        (domainBasisFourierMeasure hs b i) := hiSub.sub hil
    have hr :
        (∫ ξ,f (q ξ)-f i.1.re-(q ξ-i.1.re)*f' i.1.re
          ∂domainBasisFourierMeasure hs b i)=
        (∫ ξ,f (q ξ) ∂domainBasisFourierMeasure hs b i)-f i.1.re := by
      rw [integral_sub hiSub hil,
        integral_sub (hif i) (integrable_const _),integral_mul_const,
        integral_sub (hqc i) (integrable_const _),hmean]
      simp only [integral_const,probReal_univ,smul_eq_mul,one_mul,sub_self,zero_mul,sub_zero]
    rw [← hr,← hv,← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (integral_mono hir.abs ((hiv i).const_mul (L:ℝ)) fun ξ =>
        scalar_taylor_error hd hL (q ξ) i.1.re)
  have hTHS := compressionOffDiagonal_energy_lt_top U G b hMU
  have hsumT := hs_summable_columns T b hTHS
  have hsumE : Summable (fun i : CompactEigenIndex A =>
      |(∫ ξ,f (q ξ) ∂domainBasisFourierMeasure hs b i)-f i.1.re|) :=
    (hsumT.mul_left (L:ℝ)).of_nonneg_of_le (fun _ => abs_nonneg _) herr
  have hfree := domainBasisFourierMeasure_signed_trace hs b (fun ξ => f (q ξ))
    (hf.continuous.comp hq) hi hif
  have hsum := compact_cutoff_spectral_summable A hc hA hs0 hz
  change |(∑' i : CompactEigenIndex A,f i.1.re)-
    realVolume Ω*(∫ ξ,f (q ξ) ∂angularFrequencyMeasure d)|≤
    (L:ℝ)*(hilbertSchmidtEnergy T b).toReal
  rw [← hfree.2,← hsum.tsum_sub hfree.1]
  have hn := norm_tsum_le_tsum_norm (f := fun i : CompactEigenIndex A =>
    f i.1.re-(∫ ξ,f (q ξ) ∂domainBasisFourierMeasure hs b i)) (hsum.sub hfree.1).norm
  simp only [Real.norm_eq_abs] at hn
  have hn' : |∑' i : CompactEigenIndex A,
      (f i.1.re-(∫ ξ,f (q ξ) ∂domainBasisFourierMeasure hs b i))|≤
      ∑' i : CompactEigenIndex A,
        |(∫ ξ,f (q ξ) ∂domainBasisFourierMeasure hs b i)-f i.1.re| := by
    simpa only [abs_sub_comm] using hn
  exact hn'.trans ((hsumE.tsum_le_tsum herr (hsumT.mul_left (L:ℝ))).trans_eq (by
    rw [tsum_mul_left,← hilbertSchmidtEnergy_toReal_eq_tsum T b hTHS]))

set_option maxHeartbeats 1600000 in
/-- Scalar relative trace Taylor bound, uniform in dimension,
domain and every translation. Only scalar Lipschitz/derivative data
are input; compactness, positivity and commutator energy are proved. -/
theorem actualScalar_relative_trace_taylor_bound {d K : ℕ} (hdim : 4≤d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hfin : volume Ω<⊤)
    {f f' : ℝ → ℝ} {M L : ℝ≥0} (hf : LipschitzWith M f)
    (hd : ∀ x,HasDerivAt f (f' x) x) (hL : LipschitzWith L f')
    {s : ℝ} (hs0 : 0<s) (hz : ∀ x,|x|<s → f x=0) :
    |actualScalarRelativeTrace hs ((d:ℝ)/2) R e r f t|≤
      (L:ℝ)*scalarProfileCommutatorConstant t*
        (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let p : ℝ := (d:ℝ)/2
  let q := fun ξ : Ambient d => profile (t-(‖ξ+r‖^2-p))
  let Q := liftedInterpolationSymbolTop p t R e r 0
  let U := domainFourierIsometry hs
  let G := boundedMultiplier (angularFrequencyMeasure d) Q
  let P := domainFourierProjection hs
  let A := domainMultiplierCompression hs Q
  let W := weylTerm Ω p*heatDeficit Ω p
  have hqc : Continuous q := continuous_profile.comp (by fun_prop)
  have hq0 : ∀ ξ,0≤q ξ := fun ξ => (profile_pos _).le
  have hqb : ∀ ξ,‖q ξ‖≤profile (t+p) := by
    intro ξ
    rw [Real.norm_of_nonneg (hq0 ξ)]
    exact strictMono_profile.monotone (by nlinarith only [sq_nonneg ‖ξ+r‖])
  have hQ : (Q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] fun ξ => (q ξ:ℂ) := by
    simpa only [liftedInterpolationSymbol_zero] using
      liftedInterpolationSymbolTop_coeFn p t R e r 0
  have hG : IsSelfAdjoint G := liftedInterpolationMultiplier_isSelfAdjoint p t R e r 0
  obtain ⟨κ,c,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable κ := hilbertBasis_countable_of_separable c
  let q₂ := (shiftedScalarProfile_memLp_two p t r).toLp (fun ξ => (q ξ:ℂ))
  have hq₂ : (q₂ : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] Q :=
    (MemLp.coeFn_toLp _).trans hQ.symm
  have hGP : hilbertSchmidtEnergy (G*P) c<⊤ :=
    boundedL2_projection_energy_lt_top hs q₂ Q hq₂ c
  have hGU {ι : Type} (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
      hilbertSchmidtEnergy (G.comp U.toContinuousLinearMap) b<⊤ := by
    have he := hilbertSchmidtEnergy_comp_isometry_adjoint
      (G.comp U.toContinuousLinearMap) U b c
    have hop : (G.comp U.toContinuousLinearMap).comp (adjoint U.toContinuousLinearMap)=G*P := by
      change (G.comp U.toContinuousLinearMap).comp (adjoint U.toContinuousLinearMap)=
        G.comp (U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap))
      exact comp_assoc _ _ _
    rw [hop] at he
    rwa [← he]
  obtain ⟨ι,b₀,_⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  have hAc : IsCompactOperator A := by
    apply isCompactOperator_of_hilbertSchmidtEnergy_lt_top A b₀
    exact (hilbertSchmidtEnergy_comp_left (adjoint U.toContinuousLinearMap)
      (G.comp U.toContinuousLinearMap) b₀).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hGU b₀))
  have hAp : A.IsPositive := by
    rw [show A=positiveMultiplierCompression Ω q hqc hq0
        (integrable_shiftedScalarProfile p t r) from
      (positiveMultiplierCompression_eq_domainMultiplierCompression hs q hqc hq0
        (integrable_shiftedScalarProfile p t r) Q hQ).symm]
    exact positiveMultiplierCompression_isPositive Ω q hqc hq0 _
  let b := compactEigenbasis A hAc hAp.isSelfAdjoint
  have h0 : f 0=0 := hz 0 (by simpa using hs0)
  have hif : Integrable (fun ξ => f (q ξ)) (angularFrequencyMeasure d) := by
    apply ((integrable_shiftedScalarProfile p t r).norm.const_mul (M:ℝ)).mono'
      (hf.continuous.comp hqc).aestronglyMeasurable
    exact Eventually.of_forall fun ξ => by
      simpa only [h0,sub_zero,Function.comp_apply,q] using hf.norm_sub_le (q ξ) 0
  have ht := domain_multiplier_spectral_trace_taylor hs q hqc hqb Q hQ
    hAc hAp.isSelfAdjoint hf hd hL hif hs0 hz (hGU b)
  dsimp only at ht
  have hJ := actualScalar_commutator_upper_uniform hdim t R e r hs hp hfin c
  have he := compression_commutator_energy U G hG b c
  change hilbertSchmidtEnergy (fourierMultiplierCommutator hs Q) c=
    2*hilbertSchmidtEnergy (compressionOffDiagonal U G) b at he
  have hTle : hilbertSchmidtEnergy (compressionOffDiagonal U G) b≤
      ENNReal.ofReal (scalarProfileCommutatorConstant t*W) := by
    calc _ ≤ 2*hilbertSchmidtEnergy (compressionOffDiagonal U G) b := by
           rw [two_mul]; exact le_add_right le_rfl
         _ = hilbertSchmidtEnergy (fourierMultiplierCommutator hs Q) c := he.symm
         _ ≤ _ := by convert hJ using 1; dsimp [W,p]; ring_nf
  have hW' : 0≤W := by
    have hα := (heatDeficit_bounds (by omega : 0<d) hs hp hfin
      (half_pos (show (0:ℝ)<d by exact_mod_cast (show 0<d by omega)))).1.le
    have hw : 0≤weylTerm Ω p := by
      convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
        (radialWeylDensity_pos (by omega : 0<d)).le using 1
      dsimp [p,weylTerm,radialWeylDensity]; ring
    exact mul_nonneg hw hα
  have hTr : (hilbertSchmidtEnergy (compressionOffDiagonal U G) b).toReal≤
      scalarProfileCommutatorConstant t*W := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTle
    rwa [ENNReal.toReal_ofReal (mul_nonneg (scalarProfileCommutatorConstant_nonneg t) hW')] at hh
  unfold actualScalarRelativeTrace
  change |(∑' i : CompactEigenIndex (P*G*P),f i.1.re)-
    realVolume Ω*(∫ ξ,f (q ξ) ∂angularFrequencyMeasure d)|≤(L:ℝ)*scalarProfileCommutatorConstant t*W
  rw [← domain_frequency_spectral_trace hs Q hAc hAp hs0 hz]
  exact ht.trans ((mul_le_mul_of_nonneg_left hTr L.coe_nonneg).trans_eq (by ring))

end HighDimPolya

end
end

/-! ## Compact approximation of bounded smooth tests with constant tails

The approximation is chosen before dimension, domain and translation.
The small quantity is the Lipschitz constant of the derivative of the
error; the spectral Taylor theorem will consume this quantity.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped NNReal ContDiff
set_option backward.isDefEq.respectTransparency false

lemma smooth_compactDerivative_bounded (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport (deriv ψ)) :
    ∃ C : ℝ,0≤C ∧ ∀ x,‖ψ x‖≤C := by
  have hi : Integrable (deriv ψ) volume :=
    (hψ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc
  refine ⟨‖ψ 0‖+∫ y,‖deriv ψ y‖,by positivity,?_⟩
  intro x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => (hψ.differentiable (by simp) y).hasDerivAt)
    (hi.intervalIntegrable : IntervalIntegrable (deriv ψ) volume 0 x)
  have hnorm : ‖ψ x-ψ 0‖≤∫ y,‖deriv ψ y‖ := by
    rw [← hFTC]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun y => norm_nonneg _)
        hi.norm)
  calc ‖ψ x‖=‖(ψ x-ψ 0)+ψ 0‖ := by rw [sub_add_cancel]
       _ ≤ ‖ψ x-ψ 0‖+‖ψ 0‖ := norm_add_le _ _
       _ ≤ ‖ψ 0‖+∫ y,‖deriv ψ y‖ := by linarith only [hnorm]

set_option maxHeartbeats 1200000 in
theorem bounded_smooth_compactDerivative_approximation
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport (deriv ψ)) {C : ℝ}
    (hC : 0≤C) (hb : ∀ x,‖ψ x‖≤C)
    {ε : ℝ≥0} (hε : 0<ε) :
    ∃ g : ℝ → ℝ,HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      (∀ x,ψ x=0 → g x=0) ∧
      ∃ M : ℝ≥0,LipschitzWith M (fun x => ψ x-g x) ∧
        LipschitzWith ε (deriv (fun x => ψ x-g x)) := by
  let β : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hβ : ContDiff ℝ ∞ (β : ℝ → ℝ) := β.contDiff
  have hβ1 : ContDiff ℝ ∞ (deriv (β : ℝ → ℝ)) :=
    (contDiff_infty_iff_deriv.mp hβ).2
  have hψ1 : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  obtain ⟨D,hD⟩ := (hβ1.continuous_deriv (by simp)).bounded_above_of_compact_support
    β.hasCompactSupport.deriv.deriv
  have hD0 : 0≤D := (norm_nonneg _).trans (hD 0)
  obtain ⟨B,hB,hout⟩ := hc.exists_pos_le_norm
  let L : ℝ := max (B+1) (max 1 (C*D/(ε:ℝ)+1))
  have hBL : B<L := lt_of_lt_of_le (lt_add_one B) (le_max_left _ _)
  have hL1 : 1≤L := (le_max_left _ _).trans (le_max_right _ _)
  have hL : 0<L := lt_of_lt_of_le zero_lt_one hL1
  have hLε : C*D/(ε:ℝ)≤L :=
    (le_add_of_nonneg_right zero_le_one).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hscale : C*D/L^2≤(ε:ℝ) := by
    have he : (0:ℝ)<ε := by exact_mod_cast hε
    have hmul : C*D≤(ε:ℝ)*L := by
      have hh := (div_le_iff₀ he).mp hLε
      nlinarith only [hh]
    apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
    nlinarith only [hmul,hL1,mul_nonneg he.le (mul_nonneg hL.le (sub_nonneg.mpr hL1))]
  let k : ℝ → ℝ := fun x => β (x/L)
  have hk : ContDiff ℝ ∞ k := hβ.comp (contDiff_id.div_const L)
  have hkc : HasCompactSupport k := by
    convert β.hasCompactSupport.comp_homeomorph
      (Homeomorph.mulLeft₀ L⁻¹ (inv_ne_zero hL.ne')) using 1
    ext x
    change β (x/L)=β (L⁻¹*x)
    rw [div_eq_inv_mul]
  let g : ℝ → ℝ := fun x => ψ x*k x
  let f : ℝ → ℝ := fun x => ψ x-g x
  have hg : ContDiff ℝ ∞ g := hψ.mul hk
  have hgc : HasCompactSupport g := hkc.mul_left
  have hfc : HasCompactSupport (deriv f) := by
    have he : deriv f=deriv ψ-deriv g := by
      funext x
      exact deriv_sub (hψ.differentiable (by simp) x) (hg.differentiable (by simp) x)
    rw [he]
    exact hc.sub hgc.deriv
  have hf : ContDiff ℝ ∞ f := hψ.sub hg
  have hf1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hkder (x : ℝ) : HasDerivAt k (deriv (β : ℝ → ℝ) (x/L)/L) x := by
    convert ((hβ.differentiable (by simp) (x/L)).hasDerivAt).comp x
      ((hasDerivAt_id x).div_const L) using 1 <;> simp [k,div_eq_mul_inv,Function.comp_def]
  have hkformula : deriv k=fun x => deriv (β : ℝ → ℝ) (x/L)/L := by
    funext x
    exact (hkder x).deriv
  have hk2 (x : ℝ) :
      HasDerivAt (deriv k) (deriv (deriv (β : ℝ → ℝ)) (x/L)/L^2) x := by
    rw [hkformula]
    convert (((hβ1.differentiable (by simp) (x/L)).hasDerivAt).comp x
      ((hasDerivAt_id x).div_const L)).div_const L using 1 <;>
        simp [div_eq_mul_inv,pow_two,mul_assoc]
  have hfder (x : ℝ) : deriv f x=
      deriv ψ x*(1-k x)-ψ x*deriv k x := by
    have hh := ((hψ.differentiable (by simp) x).hasDerivAt).sub
      (((hψ.differentiable (by simp) x).hasDerivAt).mul (hkder x))
    change HasDerivAt f _ x at hh
    rw [hh.deriv,(hkder x).deriv]
    ring
  have hf2 (x : ℝ) : deriv (deriv f) x=
      deriv (deriv ψ) x*(1-k x)-2*deriv ψ x*deriv k x-
        ψ x*deriv (deriv k) x := by
    have he : deriv f=fun y => deriv ψ y*(1-k y)-ψ y*deriv k y :=
      funext hfder
    rw [he]
    have hh :=
      (((hψ1.differentiable (by simp) x).hasDerivAt).mul
        ((hasDerivAt_const x (1:ℝ)).sub (hkder x))).sub
      (((hψ.differentiable (by simp) x).hasDerivAt).mul (hk2 x))
    change HasDerivAt (fun y => deriv ψ y*(1-k y)-ψ y*deriv k y) _ x at hh
    rw [hh.deriv,(hkder x).deriv,(hk2 x).deriv]
    simp only [Pi.sub_apply]
    ring
  have hbound (x : ℝ) : ‖deriv (deriv f) x‖≤(ε:ℝ) := by
    by_cases hx : |x|<L
    · have hnb : ∀ᶠ y in nhds x,|y|<L :=
        (continuous_abs.tendsto x).eventually_lt_const hx
      have hfe : f=ᶠ[nhds x] (fun _ => (0:ℝ)) := by
        filter_upwards [hnb] with y hy
        have hmem : y/L ∈ Metric.closedBall (0:ℝ) β.rIn := by
          change dist (y/L) 0≤1
          rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hL]
          exact (div_le_iff₀ hL).mpr (by simpa only [one_mul] using hy.le)
        simp only [f,g,k,β.one_of_mem_closedBall hmem,mul_one,sub_self]
      rw [hfe.deriv.deriv_eq]
      simpa only [deriv_const',deriv_const,norm_zero] using ε.coe_nonneg
    · have hxB : B<‖x‖ := by rw [Real.norm_eq_abs]; linarith only [hBL,le_of_not_gt hx]
      have hnb : ∀ᶠ y in nhds x,B<‖y‖ :=
        (continuous_norm.tendsto x).eventually (eventually_gt_nhds hxB)
      have hde : deriv ψ=ᶠ[nhds x] (fun _ => (0:ℝ)) := by
        filter_upwards [hnb] with y hy
        exact hout y hy.le
      have hd0 : deriv ψ x=0 := hde.eq_of_nhds
      have hd20 : deriv (deriv ψ) x=0 := by
        simpa only [deriv_const] using hde.deriv_eq
      simp only [hf2,hd0,hd20,mul_zero,zero_mul,sub_zero,zero_sub,norm_neg,norm_mul,
        (hk2 x).deriv,norm_div,Real.norm_of_nonneg (sq_nonneg L)]
      calc
        ‖ψ x‖*(‖deriv (deriv (β : ℝ → ℝ)) (x/L)‖/L^2)
          ≤ C*(D/L^2) := mul_le_mul (hb x)
            (div_le_div_of_nonneg_right (hD (x/L)) (sq_nonneg L)) (by positivity) hC
        _ = C*D/L^2 := by ring
        _ ≤ (ε:ℝ) := hscale
  obtain ⟨M,hM⟩ := realSmooth_compactDerivative_lipschitz f hfc hf
  refine ⟨g,hgc,hg,fun x hx => by simp [g,hx],M,hM,?_⟩
  apply lipschitzWith_of_nnNorm_deriv_le (hf1.differentiable (by simp))
  intro x
  exact_mod_cast hbound x

lemma dimension_inverse_sqrt_small {C ε : ℝ} (hC : 0≤C) (hε : 0<ε) :
    ∃ d₀ : ℕ,4≤d₀ ∧ ∀ d ≥ d₀,C/Real.sqrt ((d:ℝ)/2)≤ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(C/ε)^2)
  refine ⟨max 4 N,le_max_left _ _,?_⟩
  intro d hd
  have hd4 : 4≤d := (le_max_left _ _).trans hd
  have hNd : N≤d := (le_max_right _ _).trans hd
  have hdim : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hp : 0<(d:ℝ)/2 := half_pos hdim
  have hs := Real.sqrt_pos.mpr hp
  have hNdR : (N:ℝ)≤d := by exact_mod_cast hNd
  have hq : 0≤C/ε := div_nonneg hC hε.le
  have hsq := Real.sq_sqrt hp.le
  have hroot : C/ε≤Real.sqrt ((d:ℝ)/2) := by
    nlinarith only [hN,hNdR,hsq,Real.sqrt_nonneg ((d:ℝ)/2),hq]
  have hh := (div_le_iff₀ hε).mp hroot
  exact (div_le_iff₀ hs).mpr (by nlinarith only [hh])

set_option maxHeartbeats 1600000 in
/-- Uniform scalar evolution for the source tests with constant tails.
This proves an arbitrarily small normalized error, with the threshold
chosen before dimension, domain, frame and translation. -/
theorem actualScalar_relative_trace_integrated_constantTail
    (ψ : ℝ → ℝ) (hc : HasCompactSupport (deriv ψ)) (hψ : ContDiff ℝ ∞ ψ)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → ψ x=0)
    (A : ℝ) (hA : 0≤A) {ε : ℝ} (hε : 0<ε) :
    ∃ d₀ : ℕ,4≤d₀ ∧ ∀ d ≥ d₀,∀ {K : ℕ} (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤),∀ t ∈ Icc (-A) A,
    |actualScalarRelativeTrace hs ((d:ℝ)/2) R e r ψ t-
      Real.exp t*actualScalarRelativeTrace hs ((d:ℝ)/2) R e r ψ 0|≤
      ε*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hCg : Continuous scalarProfileCommutatorConstant := by
    change Continuous (fun t : ℝ => 5*Real.exp (4*|t|)^2*radialTranslationConstant)
    fun_prop
  have h0mem : (0:ℝ) ∈ Icc (-A) A := ⟨by linarith,hA⟩
  obtain ⟨u,hu,humax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0mem⟩ hCg.continuousOn
  let B : ℝ := scalarProfileCommutatorConstant u+
    Real.exp A*scalarProfileCommutatorConstant 0+1
  have hB : 0<B := by
    dsimp [B]
    have hu0 := scalarProfileCommutatorConstant_nonneg u
    have h00 := scalarProfileCommutatorConstant_nonneg 0
    positivity
  let η : ℝ≥0 := ⟨ε/(2*B),by positivity⟩
  have hη : 0<η := by change 0<ε/(2*B); positivity
  obtain ⟨C,hC,hbounded⟩ := smooth_compactDerivative_bounded ψ hψ hc
  obtain ⟨g,hgc,hg,hgzero,M,hM,hηLip⟩ :=
    bounded_smooth_compactDerivative_approximation ψ hψ hc hC hbounded hη
  have hzg : ∀ x,|x|<s → g x=0 := fun x hx => hgzero x (hzero x hx)
  let f : ℝ → ℝ := fun x => ψ x-g x
  have hzf : ∀ x,|x|<s → f x=0 := fun x hx => by simp only [f,hzero x hx,hzg x hx,sub_self]
  have hfd (x : ℝ) : HasDerivAt f (deriv f x) x :=
    ((hψ.sub hg).differentiable (by simp) x).hasDerivAt
  obtain ⟨Cg,hCg0,hcompact⟩ := actualScalar_relative_trace_integrated_compact_test
    g hgc hg hs0 hzg A hA
  obtain ⟨d₀,hd₀,hsmall⟩ := dimension_inverse_sqrt_small hCg0 (half_pos hε)
  refine ⟨d₀,hd₀,?_⟩
  intro d hd K R e r Ω hs hp hf t ht
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hd4 : 4≤d := hd₀.trans hd
  let W : ℝ := weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)
  have hW : 0≤W := by
    have hα := (heatDeficit_bounds (by omega : 0<d) hs hp hf
      (half_pos (show (0:ℝ)<d by exact_mod_cast (show 0<d by omega)))).1.le
    have hw : 0≤weylTerm Ω ((d:ℝ)/2) := by
      convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
        (radialWeylDensity_pos (by omega : 0<d)).le using 1
      dsimp [weylTerm,radialWeylDensity]; ring
    exact mul_nonneg hw hα
  have herrt := actualScalar_relative_trace_taylor_bound hd4 t R e r hs hp hf
    hM hfd hηLip hs0 hzf
  have herr0 := actualScalar_relative_trace_taylor_bound hd4 0 R e r hs hp hf
    hM hfd hηLip hs0 hzf
  change |actualScalarRelativeTrace hs ((d:ℝ)/2) R e r f t|≤
    (η:ℝ)*scalarProfileCommutatorConstant t*W at herrt
  change |actualScalarRelativeTrace hs ((d:ℝ)/2) R e r f 0|≤
    (η:ℝ)*scalarProfileCommutatorConstant 0*W at herr0
  have herr : |actualScalarRelativeTrace hs ((d:ℝ)/2) R e r f t-
      Real.exp t*actualScalarRelativeTrace hs ((d:ℝ)/2) R e r f 0|≤
      (η:ℝ)*scalarProfileCommutatorConstant t*W+
        Real.exp t*((η:ℝ)*scalarProfileCommutatorConstant 0*W) :=
    (abs_sub _ _).trans (add_le_add herrt
    (by simpa only [abs_mul,abs_of_pos (Real.exp_pos t)] using
      mul_le_mul_of_nonneg_left herr0 (Real.exp_pos t).le))
  have heA : Real.exp t≤Real.exp A := Real.exp_le_exp.mpr ht.2
  have hCt : scalarProfileCommutatorConstant t ≤ scalarProfileCommutatorConstant u := humax ht
  have hηbound : (η:ℝ)*(scalarProfileCommutatorConstant t+
      Real.exp t*scalarProfileCommutatorConstant 0)≤ε/2 := by
    have hsum : scalarProfileCommutatorConstant t+
        Real.exp t*scalarProfileCommutatorConstant 0≤B := by
      have hh := mul_le_mul_of_nonneg_right heA (scalarProfileCommutatorConstant_nonneg 0)
      dsimp [B]
      linarith only [hCt,hh]
    calc
      _ ≤ (η:ℝ)*B := mul_le_mul_of_nonneg_left hsum η.coe_nonneg
      _ = ε/2 := by
        change (ε/(2*B))*B=ε/2
        field_simp [hB.ne']

  have htail : |actualScalarRelativeTrace hs ((d:ℝ)/2) R e r f t-
      Real.exp t*actualScalarRelativeTrace hs ((d:ℝ)/2) R e r f 0|≤(ε/2)*W :=
    herr.trans (by nlinarith only [mul_le_mul_of_nonneg_right hηbound hW])
  have hcomp := (hcompact hd4 R e r hs hp hf t ht).trans
    (mul_le_mul_of_nonneg_right (hsmall d hd) hW)
  have hlin (v : ℝ) : actualScalarRelativeTrace hs ((d:ℝ)/2) R e r f v=
    actualScalarRelativeTrace hs ((d:ℝ)/2) R e r ψ v-
      actualScalarRelativeTrace hs ((d:ℝ)/2) R e r g v :=
    actualScalarRelativeTrace_sub (by omega : 0<d) hs R e r
      hψ.continuous hg.continuous hs0 hzero hzg v
  have htotal := (abs_add_le
    (actualScalarRelativeTrace hs ((d:ℝ)/2) R e r g t-
      Real.exp t*actualScalarRelativeTrace hs ((d:ℝ)/2) R e r g 0)
    (actualScalarRelativeTrace hs ((d:ℝ)/2) R e r f t-
      Real.exp t*actualScalarRelativeTrace hs ((d:ℝ)/2) R e r f 0)).trans
      (add_le_add hcomp htail)
  rw [hlin t,hlin 0] at htotal
  change |actualScalarRelativeTrace hs ((d:ℝ)/2) R e r ψ t-
      Real.exp t*actualScalarRelativeTrace hs ((d:ℝ)/2) R e r ψ 0|≤ε*W
  convert htotal using 1
  · apply congrArg (fun x : ℝ => |x|)
    ring
  · dsimp only [W]
    ring

lemma testPrimitive_smooth {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (testPrimitive h) := by
  have hd : deriv (testPrimitive h)=h := funext fun x =>
    (hasDerivAt_testPrimitive hh.continuous x).deriv
  exact contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hasDerivAt_testPrimitive hh.continuous x).differentiableAt,hd.symm ▸ hh⟩

lemma testPrimitive_zero_near {h : ℝ → ℝ} {s : ℝ} (hs : 0<s)
    (hz : ∀ y,|y|<s → h y=0) :
    ∀ x,|x|<s → testPrimitive h x=0 := by
  intro x hx
  have he : ∫ y in (0:ℝ)..x,h y=∫ y in (0:ℝ)..x,(0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : min (0:ℝ) x ≤ y ∧ y ≤ max (0:ℝ) x := hy
    apply hz
    exact abs_lt.mpr
      ⟨(lt_min (by linarith) (abs_lt.mp hx).1).trans_le hy'.1,
        hy'.2.trans_lt (max_lt hs (abs_lt.mp hx).2)⟩
  simpa only [testPrimitive,intervalIntegral.integral_zero] using he

set_option maxHeartbeats 1600000 in
/-- The scalar evolution now uses the exact actual radial D_p
identity for the manuscript's primitive tests, including their constant
tails. All scalar bounds are proved from the compact smooth integrand. -/
theorem actualScalar_relative_trace_primitive_uniform
    (h : ℝ → ℝ) (hc : HasCompactSupport h) (hh : ContDiff ℝ ∞ h)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → h x=0)
    (A : ℝ) (hA : 0≤A) {ε : ℝ} (hε : 0<ε) :
    ∃ d₀ : ℕ,4≤d₀ ∧ ∀ d ≥ d₀,∀ {K : ℕ} (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤),∀ t ∈ Icc (-A) A,
    |actualScalarRelativeTrace hs ((d:ℝ)/2) R e r (testPrimitive h) t+
      Real.exp t*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2))*
        (∫ y in Ioi (0:ℝ),radialDp hs y*deriv h y)|≤
      ε*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hdprim : deriv (testPrimitive h)=h := funext fun x =>
    (hasDerivAt_testPrimitive hh.continuous x).deriv
  have hcp : HasCompactSupport (deriv (testPrimitive h)) := hdprim.symm ▸ hc
  have hzp := testPrimitive_zero_near hs0 hzero
  obtain ⟨d₀,hd₀,hbound⟩ := actualScalar_relative_trace_integrated_constantTail
    (testPrimitive h) hcp (testPrimitive_smooth hh) hs0 hzp A hA hε
  obtain ⟨L,hL⟩ := realCompactSmooth_lipschitz h hc hh
  obtain ⟨x,hx⟩ := hh.continuous.norm.exists_forall_ge_of_hasCompactSupport hc.norm
  let C : ℝ≥0 := ‖h x‖₊
  have hb : ∀ y,‖h y‖≤C := hx
  have hdc := hh.continuous_deriv (by simp)
  obtain ⟨z,hz⟩ := hdc.norm.exists_forall_ge_of_hasCompactSupport hc.deriv.norm
  have hhd (y : ℝ) : HasDerivAt h (deriv h y) y :=
    (hh.differentiable (by simp) y).hasDerivAt
  have h0 : h 0=0 := hzero 0 (by simpa using hs0)
  refine ⟨d₀,hd₀,?_⟩
  intro d hd K R e r Ω hs hp hf t ht
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hd0 : 0<d := by omega
  have he := actualScalar_relative_trace_zero_shifted_primitive hd0 hs hp hf R e r
    hL hb hdc hhd h0 (norm_nonneg (deriv h z)) hz hs0 hzp
  have htbound := hbound d hd R e r hs hp hf t ht
  rw [he] at htbound
  convert htbound using 1; ring_nf

end HighDimPolya

end
end

/-! ## Lifted relative traces for the source primitive tests

The constants are fixed from the scalar test before any dimension or
domain. The rank-one multiplier spectrum is distinct from both
the Dirichlet spectrum and the radial compression spectrum.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace NNReal ENNReal ContDiff SchwartzMap
set_option backward.isDefEq.respectTransparency false

/-- Full nonzero spectral relative trace of the rank-one
lifted compression. The zero test used below makes the kernel irrelevant. -/
def actualLiftedRelativeTrace {d K : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (E t R : ℝ) (hR : R≠0)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2≤R^2*profileRatio t) (r : Ambient d) (f : ℝ → ℝ) : ℝ :=
  (∑' i : CompactEigenIndex (shiftedTrialScalarCompression Ω E t R hR e he hscale r),
    f i.1.re)-realVolume Ω*(∫ ξ,f (liftedTrialSymbol E t R e r ξ) ∂angularFrequencyMeasure d)

lemma actualInterpolationRelativeTrace_zero_scalar {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    (f : ℝ → ℝ) :
    actualInterpolationRelativeTrace hs E t R e r f 0=
      actualScalarRelativeTrace hs E R e r f t := by
  unfold actualInterpolationRelativeTrace actualScalarRelativeTrace
  simp only [liftedInterpolationSymbol_zero]

set_option maxHeartbeats 1400000 in
/-- The fixed-constant version of the lifted/scalar comparison. The
entire estimate, including its test constants, is uniform in the domain.
No trace or commutator estimate is supplied as a premise. -/
theorem actual_lifted_to_scalar_with_constants {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (hR : R^2=(K:ℝ)/2) (hRne : R≠0)
    (hscale : 8*(16/profileRatio t+1)≤(K:ℝ)) (hscale' : 2≤R^2*profileRatio t)
    (hdim : 4*K*(K+2)≤n+K) (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r : Ambient (n+K)) (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2)≤1/(K:ℝ))
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω)
    (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (f : ℝ → ℝ) (hc : HasCompactSupport (deriv f)) (hd : ContDiff ℝ ∞ f)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → f x=0)
    {M L : ℝ≥0} (hM : LipschitzWith M f) (hL : LipschitzWith L (deriv f))
    {B : ℝ} (hB : 0≤B) (hbound : ∀ x,|deriv f x|≤B) :
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    Summable (fun i : CompactEigenIndex
      (shiftedTrialScalarCompression Ω (((n+K:ℕ):ℝ)/2) t R hRne e he hscale' r) => f i.1.re) ∧
      Integrable (fun ξ => f (liftedTrialSymbol (((n+K:ℕ):ℝ)/2) t R e r ξ))
        (angularFrequencyMeasure (n+K)) ∧
    |actualLiftedRelativeTrace Ω (((n+K:ℕ):ℝ)/2) t R hRne e he hscale' r f-
      actualScalarRelativeTrace hs (((n+K:ℕ):ℝ)/2) R e r f t|≤
      (liftedSmoothTraceCoefficient t K L B+
        scalarReplacementTraceCoefficient t K
          (realCompactSchwartzTest (deriv f) hc (contDiff_infty_iff_deriv.mp hd).2) L)*
        (weylTerm Ω (((n+K:ℕ):ℝ)/2)*heatDeficit Ω (((n+K:ℕ):ℝ)/2)) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let E : ℝ := ((n+K:ℕ):ℝ)/2
  let S := shiftedTrialProjectionCompression hs E t R e r
  let A := shiftedTrialScalarCompression Ω E t R hRne e he hscale' r
  have h0 : f 0=0 := hzero 0 (by simpa using hs0)
  have hder (y : ℝ) : HasDerivAt f (deriv f y) y :=
    (hd.differentiable (by simp) y).hasDerivAt
  have h0' : deriv f 0=0 := cutoff_derivative_zero hder hzero 0 (by simpa using hs0)
  have hsum := shiftedTrialScalar_test_summable Ω E t R hRne e he hscale' r hM h0
  have hi := integrable_liftedInterpolation_test E t R e he hscale' r 1 hM h0
  simp_rw [liftedInterpolationSymbol_one] at hi
  refine ⟨hsum,hi,?_⟩
  let : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞)≠⊤) := ⟨by norm_num⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K)))
  let : Countable ι := hilbertBasis_countable_of_separable b
  have hrepl := lifted_scalarReplacement_endpoint_with_constants hn hK t R hR hscale hdim
    e he r hr hs hp hf b f hc hd hs0 hzero hM hL
  have hmain := shiftedTrial_smooth_spectral_trace_uniform hn hK t R hR hRne hscale hdim
    e he r hr hs hp hf hM h0 hder hL h0' hB hbound
  dsimp only at hmain
  have hrel : actualInterpolationRelativeTrace hs E t R e r f 1=
      (∑' i : CompactEigenIndex S,f i.1.re)-
        realVolume Ω*(∫ ξ,f (liftedTrialSymbol E t R e r ξ) ∂angularFrequencyMeasure (n+K)) := by
    have hspec := shiftedTrial_squareRoot_spectral_trace hs E t R e he hscale' r hs0 hzero
    dsimp only [actualInterpolationRelativeTrace]
    rw [liftedInterpolationSymbolTop_one,← hspec]
    simp_rw [liftedInterpolationSymbol_one]
    rfl
  have hall := (abs_add_le
    ((∑' i : CompactEigenIndex A,f i.1.re)-(∑' j : CompactEigenIndex S,f j.1.re))
    (actualInterpolationRelativeTrace hs E t R e r f 1-
      actualInterpolationRelativeTrace hs E t R e r f 0)).trans (add_le_add hmain hrepl)
  rw [hrel,actualInterpolationRelativeTrace_zero_scalar] at hall
  dsimp only [E,A] at hall
  unfold actualLiftedRelativeTrace
  convert hall using 1 <;> ring_nf

set_option maxHeartbeats 1400000 in
/-- Lifted primitive estimate. Test constants and the dimension
threshold precede all choices of domain and frame. The error depending
on K is kept explicit. -/
theorem actual_lifted_primitive_trace_uniform
    (h : ℝ → ℝ) (hc : HasCompactSupport h) (hh : ContDiff ℝ ∞ h)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → h x=0)
    (T : ℝ) (hT : 0≤T) {ε : ℝ} (hε : 0<ε) :
    ∃ (L : ℝ≥0) (B : ℝ) (d₀ : ℕ),LipschitzWith L h ∧ 0≤B ∧
      (∀ x,|h x|≤B) ∧ 4≤d₀ ∧
    ∀ {n K : ℕ},0<n → 1≤K → d₀≤n+K →
      ∀ (t R : ℝ) (hR : R^2=(K:ℝ)/2) (hRne : R≠0)
      (hscale : 8*(16/profileRatio t+1)≤(K:ℝ)) (hscale' : 2≤R^2*profileRatio t),
      4*K*(K+2)≤n+K → ∀ (e : Fin K → Fin (n+K)) (he : Function.Injective e)
      (r : Ambient (n+K)),(∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2)≤1/(K:ℝ) →
      ∀ {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (hf : volume Ω<⊤),t ∈ Icc (-T) T →
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    |actualLiftedRelativeTrace Ω (((n+K:ℕ):ℝ)/2) t R hRne e he hscale' r (testPrimitive h)+
      Real.exp t*(weylTerm Ω (((n+K:ℕ):ℝ)/2)*heatDeficit Ω (((n+K:ℕ):ℝ)/2))*
        (∫ y in Ioi (0:ℝ),radialDp hs y*deriv h y)|≤
      (ε+liftedSmoothTraceCoefficient t K L B+
        scalarReplacementTraceCoefficient t K (realCompactSchwartzTest h hc hh) L)*
        (weylTerm Ω (((n+K:ℕ):ℝ)/2)*heatDeficit Ω (((n+K:ℕ):ℝ)/2)) := by
  obtain ⟨L,hL⟩ := realCompactSmooth_lipschitz h hc hh
  obtain ⟨x,hx⟩ := hh.continuous.norm.exists_forall_ge_of_hasCompactSupport hc.norm
  let M : ℝ≥0 := ‖h x‖₊
  let B : ℝ := ‖h x‖
  have hB : 0≤B := norm_nonneg _
  have hbound : ∀ y,|h y|≤B := by simpa only [Real.norm_eq_abs,B] using hx
  have hMb : ∀ y,‖h y‖≤M := hx
  have hprim : ContDiff ℝ ∞ (testPrimitive h) := testPrimitive_smooth hh
  have hdprim : deriv (testPrimitive h)=h := funext fun y =>
    (hasDerivAt_testPrimitive hh.continuous y).deriv
  have hcp : HasCompactSupport (deriv (testPrimitive h)) := hdprim.symm ▸ hc
  have hzp := testPrimitive_zero_near hs0 hzero
  have hMp := testPrimitive_lipschitz hh.continuous hMb
  have hLp : LipschitzWith L (deriv (testPrimitive h)) := hdprim.symm ▸ hL
  have hBp : ∀ y,|deriv (testPrimitive h) y|≤B := by simpa only [hdprim] using hbound
  obtain ⟨d₀,hd₀,hscalar⟩ := actualScalar_relative_trace_primitive_uniform
    h hc hh hs0 hzero T hT hε
  refine ⟨L,B,d₀,hL,hB,hbound,hd₀,?_⟩
  intro n K hn hK hdim₀ t R hR hRne hscale hscale' hdim e he r hr Ω hs hp hf ht
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hlift := (actual_lifted_to_scalar_with_constants hn hK t R hR hRne hscale hscale'
    hdim e he r hr hs hp hf (testPrimitive h) hcp hprim hs0 hzp hMp hLp hB hBp).2.2
  have htest : realCompactSchwartzTest (deriv (testPrimitive h)) hcp
      (contDiff_infty_iff_deriv.mp hprim).2=realCompactSchwartzTest h hc hh := by
    ext y
    simp only [realCompactSchwartzTest_apply,hdprim]
  rw [htest] at hlift
  have hsc := hscalar (n+K) hdim₀ R e r hs hp hf t ht
  have hall := (abs_add_le
    (actualLiftedRelativeTrace Ω (((n+K:ℕ):ℝ)/2) t R hRne e he hscale' r (testPrimitive h)-
      actualScalarRelativeTrace hs (((n+K:ℕ):ℝ)/2) R e r (testPrimitive h) t)
    (actualScalarRelativeTrace hs (((n+K:ℕ):ℝ)/2) R e r (testPrimitive h) t+
      Real.exp t*(weylTerm Ω (((n+K:ℕ):ℝ)/2)*heatDeficit Ω (((n+K:ℕ):ℝ)/2))*
        (∫ y in Ioi (0:ℝ),radialDp hs y*deriv h y))).trans (add_le_add hlift hsc)
  convert hall using 1 <;> ring_nf

end HighDimPolya

end
end
