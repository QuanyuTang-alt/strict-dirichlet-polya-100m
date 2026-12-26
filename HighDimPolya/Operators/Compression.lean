/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Moments.Fractional
import Mathlib.Tactic

/-! # Compressed exponentials and spectral calculus -/

/-! ## The compressed exponential Duhamel identity

This is an identity of bounded operators, obtained by differentiating the
literal product path. No Duhamel or trace estimate is assumed. The integral
is the Bochner integral in the operator norm, with oriented endpoints.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace

section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def operatorEvolution (X : A) (v : ℝ) : A := NormedSpace.exp (v • X)

lemma operatorEvolution_hasDerivAt (X : A) (v : ℝ) :
    HasDerivAt (operatorEvolution X) (operatorEvolution X v * X) v :=
  hasDerivAt_exp_smul_const X v

lemma operatorEvolution_hasDerivAt_left (X : A) (v : ℝ) :
    HasDerivAt (operatorEvolution X) (X * operatorEvolution X v) v :=
  hasDerivAt_exp_smul_const' X v

lemma continuous_operatorEvolution (X : A) : Continuous (operatorEvolution X) :=
  continuous_iff_continuousAt.mpr fun v => (operatorEvolution_hasDerivAt X v).continuousAt

omit [CompleteSpace A] in
@[simp] lemma operatorEvolution_zero (X : A) : operatorEvolution X 0 = 1 := by
  simp [operatorEvolution]

def compressionDuhamelIntegrand (P X : A) (h v : ℝ) : A :=
  P * operatorEvolution X v * (1-P) * X * P *
    operatorEvolution (P*X*P) (h-v) * P

lemma continuous_compressionDuhamelIntegrand (P X : A) (h : ℝ) :
    Continuous (compressionDuhamelIntegrand P X h) := by
  unfold compressionDuhamelIntegrand
  exact (((((continuous_const.mul (continuous_operatorEvolution X)).mul
    continuous_const).mul continuous_const).mul continuous_const).mul
      ((continuous_operatorEvolution (P*X*P)).comp
        (continuous_const.sub continuous_id))).mul continuous_const

set_option maxHeartbeats 800000 in
lemma compressionDuhamel_path_hasDerivAt (P X : A) (hP : P*P=P) (h v : ℝ) :
    HasDerivAt (fun s => P*operatorEvolution X s*P*
      operatorEvolution (P*X*P) (h-s)*P)
      (compressionDuhamelIntegrand P X h v) v := by
  have he := operatorEvolution_hasDerivAt X v
  have hf := (operatorEvolution_hasDerivAt_left (P*X*P) (h-v)).scomp v
    ((hasDerivAt_const v h).sub (hasDerivAt_id v))
  have hd := (((he.const_mul P).mul_const P).mul hf).mul_const P
  simp only [Function.comp_def, Pi.mul_apply, zero_sub, neg_one_smul] at hd
  have hPa (Y : A) : P*(P*Y)=P*Y := by rw [← mul_assoc, hP]
  convert hd using 1
  unfold compressionDuhamelIntegrand
  noncomm_ring [hPa]

set_option maxHeartbeats 800000 in
/-- The exact source Duhamel identity before taking a weighted trace.
It holds for every real Fourier parameter, including negative parameters. -/
theorem compressionDuhamel_identity (P X : A) (hP : P*P=P) (h : ℝ) :
    P*operatorEvolution X h*P-P*operatorEvolution (P*X*P) h*P =
      ∫ v in (0:ℝ)..h,compressionDuhamelIntegrand P X h v := by
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := h) (fun v _ => compressionDuhamel_path_hasDerivAt P X hP h v)
    ((continuous_compressionDuhamelIntegrand P X h).intervalIntegrable 0 h)
  simpa only [operatorEvolution_zero, sub_self, sub_zero, mul_one, mul_assoc, hP] using ht.symm

end Algebra

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Apply the proved identity to the Fourier-domain projection.
The generator is exactly i times the given bounded operator. -/
theorem domainFourierProjection_duhamel {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω)
    (G : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure d)) (h : ℝ) :
    let P := domainFourierProjection hs
    P*operatorEvolution (Complex.I • G) h*P-
      P*operatorEvolution (P*(Complex.I • G)*P) h*P =
      ∫ v in (0:ℝ)..h,compressionDuhamelIntegrand P (Complex.I • G) h v := by
  dsimp only
  exact compressionDuhamel_identity _ _
    (domainFourierProjection_idempotent hs) h

end Hilbert
end HighDimPolya

end
end

/-! ## Exponentials of the continuous-symbol multipliers

A continuous ring representation on actual L² proves the operator
exponential identity. The pointwise phase is not assumed to represent an
operator exponential.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]

def continuousSymbolClass (μ : Measure X) (f : X →ᵇ ℂ) : Lp ℂ ⊤ μ :=
  (f.memLp_top (μ := μ)).toLp f

lemma continuousSymbolClass_coeFn (μ : Measure X) (f : X →ᵇ ℂ) :
    (continuousSymbolClass μ f : X → ℂ) =ᵐ[μ] f :=
  MemLp.coeFn_toLp _

def continuousSymbolMultiplier (μ : Measure X) (f : X →ᵇ ℂ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := boundedMultiplier μ (continuousSymbolClass μ f)

lemma continuousSymbolMultiplier_norm_le (μ : Measure X) (f : X →ᵇ ℂ) :
    ‖continuousSymbolMultiplier μ f‖ ≤ ‖f‖ := by
  apply boundedMultiplier_norm_le μ _ (norm_nonneg f)
  filter_upwards [continuousSymbolClass_coeFn μ f] with x hx
  rw [hx]
  exact f.norm_coe_le_norm x

lemma continuousSymbolMultiplier_add (μ : Measure X) (f g : X →ᵇ ℂ) :
    continuousSymbolMultiplier μ (f+g) =
      continuousSymbolMultiplier μ f+continuousSymbolMultiplier μ g := by
  have he : continuousSymbolClass μ (f+g)=continuousSymbolClass μ f+continuousSymbolClass μ g := by
    apply Lp.ext
    filter_upwards [continuousSymbolClass_coeFn μ (f+g),continuousSymbolClass_coeFn μ f,
      continuousSymbolClass_coeFn μ g,Lp.coeFn_add (continuousSymbolClass μ f)
        (continuousSymbolClass μ g)] with x hx hf hg hs
    rw [hx,hs,Pi.add_apply,hf,hg]
    rfl
  unfold continuousSymbolMultiplier
  rw [he,boundedMultiplier_add]

lemma continuousSymbolMultiplier_mul (μ : Measure X) (f g : X →ᵇ ℂ) :
    continuousSymbolMultiplier μ (f*g) =
      continuousSymbolMultiplier μ f*continuousSymbolMultiplier μ g := by
  apply boundedMultiplier_comp_of_ae
  filter_upwards [continuousSymbolClass_coeFn μ (f*g),continuousSymbolClass_coeFn μ f,
    continuousSymbolClass_coeFn μ g] with x hx hf hg
  rw [hx,hf,hg]
  rfl

lemma continuousSymbolMultiplier_one (μ : Measure X) :
    continuousSymbolMultiplier μ (1 : X →ᵇ ℂ)=1 := by
  have hh : (continuousSymbolClass μ (1 : X →ᵇ ℂ) : X → ℂ) =ᵐ[μ] fun _ => 1 :=
    continuousSymbolClass_coeFn μ _
  simpa only [continuousSymbolMultiplier,one_smul] using boundedMultiplier_const_apply μ _ 1 hh

lemma continuousSymbolMultiplier_zero (μ : Measure X) :
    continuousSymbolMultiplier μ (0 : X →ᵇ ℂ)=0 := by
  have hh : (continuousSymbolClass μ (0 : X →ᵇ ℂ) : X → ℂ) =ᵐ[μ] fun _ => 0 :=
    continuousSymbolClass_coeFn μ _
  change boundedMultiplier μ (continuousSymbolClass μ 0)=0
  exact (boundedMultiplier_const_apply μ _ (0 : ℂ) hh).trans
    (show (0 : ℂ) • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)=0 by
      apply ContinuousLinearMap.ext
      intro v
      change (0 : ℂ) • v=0
      exact zero_smul ℂ v)

def continuousSymbolMultiplierHom (μ : Measure X) :
    (X →ᵇ ℂ) →+* (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun := continuousSymbolMultiplier μ
  map_zero' := continuousSymbolMultiplier_zero μ
  map_one' := continuousSymbolMultiplier_one μ
  map_add' := continuousSymbolMultiplier_add μ
  map_mul' := continuousSymbolMultiplier_mul μ

lemma continuous_continuousSymbolMultiplierHom (μ : Measure X) :
    Continuous (continuousSymbolMultiplierHom μ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub]
  exact continuousSymbolMultiplier_norm_le μ (f-g)

lemma continuousSymbolMultiplier_smul (μ : Measure X) (f : X →ᵇ ℂ) (c : ℂ) :
    continuousSymbolMultiplier μ (c • f)=c • continuousSymbolMultiplier μ f := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn μ (continuousSymbolClass μ (c • f)) v,
    boundedMultiplier_coeFn μ (continuousSymbolClass μ f) v,
    continuousSymbolClass_coeFn μ (c • f),continuousSymbolClass_coeFn μ f,
    Lp.coeFn_smul c (continuousSymbolMultiplier μ f v)] with x hc hf hcs hfs hsv
  change boundedMultiplier μ (continuousSymbolClass μ (c • f)) v x =
    (c • (continuousSymbolMultiplier μ f v)) x
  rw [hc,hsv,Pi.smul_apply]
  change continuousSymbolClass μ (c • f) x*v x=
    c*boundedMultiplier μ (continuousSymbolClass μ f) v x
  rw [hf,hcs,hfs]
  change (c*f x)*v x=c*(f x*v x)
  exact mul_assoc _ _ _

def continuousSymbolEvaluation (x : X) : (X →ᵇ ℂ) →+* ℂ where
  toFun := fun f => f x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

omit [MeasurableSpace X] [BorelSpace X] in
lemma continuousSymbol_exp_apply (f : X →ᵇ ℂ) (x : X) :
    (NormedSpace.exp f : X →ᵇ ℂ) x=Complex.exp (f x) := by
  have hh := NormedSpace.map_exp (continuousSymbolEvaluation x)
    (BoundedContinuousFunction.evalCLM ℂ x).continuous f
  change (NormedSpace.exp f : X →ᵇ ℂ) x=NormedSpace.exp (f x) at hh
  simpa only [Complex.exp_eq_exp_ℂ] using hh

lemma continuousSymbolMultiplier_exponential (μ : Measure X) (f : X →ᵇ ℂ) :
    NormedSpace.exp (continuousSymbolMultiplier μ f)=
      continuousSymbolMultiplier μ (NormedSpace.exp f) := by
  exact (NormedSpace.map_exp (continuousSymbolMultiplierHom μ)
    (continuous_continuousSymbolMultiplierHom μ) f).symm

/-- Exponentiating the multiplier gives exactly the phase
representative for any continuous bounded real symbol. -/
theorem boundedMultiplier_phase_exponential (μ : Measure X)
    (f : X →ᵇ ℂ) (g k : Lp ℂ ⊤ μ) (β : ℝ)
    (hg : (g : X → ℂ) =ᵐ[μ] f)
    (hk : (k : X → ℂ) =ᵐ[μ] fun x => Complex.exp ((β : ℂ)*Complex.I*f x))
    :
    operatorEvolution (Complex.I • boundedMultiplier μ g) β=boundedMultiplier μ k := by
  have hg' : g=continuousSymbolClass μ f := Lp.ext (hg.trans
    (continuousSymbolClass_coeFn μ f).symm)
  have hk' : k=continuousSymbolClass μ (((β:ℂ)*Complex.I) • f |> NormedSpace.exp) := by
    apply Lp.ext
    filter_upwards [hk,continuousSymbolClass_coeFn μ
      (NormedSpace.exp (((β:ℂ)*Complex.I) • f))] with x hx hy
    rw [hx,hy,continuousSymbol_exp_apply]
    rfl
  rw [hg',hk']
  change operatorEvolution (Complex.I • continuousSymbolMultiplier μ f) β=_
  have hs := continuousSymbolMultiplier_smul μ f ((β:ℂ)*Complex.I)
  have hreal : β • (Complex.I • continuousSymbolMultiplier μ f)=
      ((β:ℂ)*Complex.I) • continuousSymbolMultiplier μ f := by
    rw [← smul_assoc]
    rfl
  change NormedSpace.exp (β • (Complex.I • continuousSymbolMultiplier μ f))=
    continuousSymbolMultiplier μ (NormedSpace.exp (((β:ℂ)*Complex.I) • f))
  rw [hreal]
  rw [← hs,continuousSymbolMultiplier_exponential]

end HighDimPolya

end
end

/-! ## Functional calculus of the free multiplication operator

The continuous bounded symbols act by a continuous unital star algebra
homomorphism on the frequency L² space. Functional calculus is
therefore the scalar composition, including the value at zero.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]

lemma continuousSymbolMultiplier_star (μ : Measure X) (f : X →ᵇ ℂ) :
    continuousSymbolMultiplier μ (star f)=star (continuousSymbolMultiplier μ f) := by
  change boundedMultiplier μ (continuousSymbolClass μ (star f))=
    adjoint (boundedMultiplier μ (continuousSymbolClass μ f))
  rw [boundedMultiplier_adjoint]
  congr 1

def continuousSymbolMultiplierStarHom (μ : Measure X) :
    (X →ᵇ ℂ) →⋆ₐ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun := continuousSymbolMultiplier μ
  map_zero' := continuousSymbolMultiplier_zero μ
  map_one' := continuousSymbolMultiplier_one μ
  map_add' := continuousSymbolMultiplier_add μ
  map_mul' := continuousSymbolMultiplier_mul μ
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    simpa only [continuousSymbolMultiplier_one] using
      continuousSymbolMultiplier_smul μ (1 : X →ᵇ ℂ) c
  map_star' := continuousSymbolMultiplier_star μ

def continuousSymbolEvaluationStarHom (x : X) : (X →ᵇ ℂ) →⋆ₐ[ℂ] ℂ where
  toRingHom := continuousSymbolEvaluation x
  commutes' _ := rfl
  map_star' _ := rfl

omit [MeasurableSpace X] [BorelSpace X] in
lemma continuousSymbol_cfc_apply (q : X →ᵇ ℂ) (f : ℂ → ℂ)
    (hf : Continuous f) (x : X) :
    (cfc (p := IsStarNormal) f q : X →ᵇ ℂ) x=f (q x) := by
  let φ := continuousSymbolEvaluationStarHom x
  have hq : IsStarNormal q := inferInstance
  have hx : IsStarNormal (φ q) := inferInstance
  have ht := φ.map_cfc f q hf.continuousOn
    (BoundedContinuousFunction.evalCLM ℂ x).continuous hq hx
  change (cfc (p := IsStarNormal) f q : X →ᵇ ℂ) x=
    cfc (p := IsStarNormal) f (q x) at ht
  exact ht.trans (cfc_algebraMap (R := ℂ) (A := ℂ) (p := IsStarNormal) (q x) f)

set_option maxHeartbeats 800000 in
/-- No multiplier functional-calculus identity is a hypothesis. Only
the representatives of the input and output L∞ classes are used. -/
theorem boundedMultiplier_cfc_of_continuous (μ : Measure X)
    (q : X →ᵇ ℂ) (Q F : Lp ℂ ⊤ μ) (f : ℂ → ℂ) (hf : Continuous f)
    (hQ : (Q : X → ℂ)=ᵐ[μ] q)
    (hF : (F : X → ℂ)=ᵐ[μ] fun x => f (q x)) :
    cfc (p := IsStarNormal) f (boundedMultiplier μ Q)=boundedMultiplier μ F := by
  have hQ' : Q=continuousSymbolClass μ q :=
    Lp.ext (hQ.trans (continuousSymbolClass_coeFn μ q).symm)
  have hF' : F=continuousSymbolClass μ (cfc (p := IsStarNormal) f q) := by
    apply Lp.ext
    filter_upwards [hF,continuousSymbolClass_coeFn μ (cfc (p := IsStarNormal) f q)]
      with x hx hy
    rw [hx,hy,continuousSymbol_cfc_apply q f hf]
  rw [hQ',hF']
  let φ := continuousSymbolMultiplierStarHom μ
  have hq : IsStarNormal q := inferInstance
  have hM : IsStarNormal (φ q) := by
    constructor
    show Commute (star (φ q)) (φ q)
    rw [← map_star]
    exact (IsStarNormal.star_comm_self (x := q)).map φ
  exact (φ.map_cfc f q hf.continuousOn
    (continuous_continuousSymbolMultiplierHom μ) hq hM).symm

end HighDimPolya

end
end

/-! ## Scalar tests of Fourier multipliers

The exact double-integral commutator kernel gives the Lipschitz estimate.
It is then identified with the free functional calculus.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal BoundedContinuousFunction

lemma lipschitz_complex_re_test {f : ℝ → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith L (fun z : ℂ => f z.re) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [dist_eq_norm,dist_eq_norm]
  apply (hf.norm_sub_le z.re w.re).trans
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  simpa only [Complex.sub_re,Real.norm_eq_abs] using Complex.abs_re_le_norm (z-w)

def continuousTestSymbol {X : Type*} [TopologicalSpace X]
    (q : X →ᵇ ℂ) {f : ℝ → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) : X →ᵇ ℂ :=
  q.comp (fun z : ℂ => f z.re) (lipschitz_complex_re_test hf)

set_option maxHeartbeats 800000 in
theorem fourierTestCommutator_energy_le {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (q : Ambient d → ℝ) (Q F : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : (Q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] fun x => (q x:ℂ))
    {f : ℝ → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hF : (F : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] fun x => f (q x))
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs F) b ≤
      ENNReal.ofReal ((L:ℝ)^2)*hilbertSchmidtEnergy (fourierMultiplierCommutator hs Q) b := by
  rw [fourierMultiplierCommutator_energy_kernel,fourierMultiplierCommutator_energy_kernel]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hQ,hF] with ξ hQξ hFξ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hQ,hF] with η hQη hFη
  rw [hQξ,hQη,hFξ,hFη,← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [norm_mul,norm_mul,← mul_assoc,← Complex.ofReal_sub,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hf.norm_sub_le (q η) (q ξ)) (norm_nonneg _)

theorem continuousTestMultiplier_eq_cfc {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    (μ : Measure X) (q : X →ᵇ ℂ) (Q : Lp ℂ ⊤ μ)
    (hQ : (Q : X → ℂ)=ᵐ[μ] q)
    {f : ℝ → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    continuousSymbolMultiplier μ (continuousTestSymbol q hf)=
      cfc (p := IsStarNormal) (fun z : ℂ => f z.re) (boundedMultiplier μ Q) := by
  exact (boundedMultiplier_cfc_of_continuous μ q Q
    (continuousSymbolClass μ (continuousTestSymbol q hf)) _ (lipschitz_complex_re_test hf).continuous
    hQ (continuousSymbolClass_coeFn μ (continuousTestSymbol q hf))).symm

end HighDimPolya

end
end
