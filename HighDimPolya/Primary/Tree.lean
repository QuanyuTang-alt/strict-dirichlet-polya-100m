/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Primary.Factors
import Mathlib.Tactic

/-! # Coordinate traces and partition trees -/

/-! ## Fourier synthesis on the original selected coordinates

The coefficient is integrated against ordinary K-dimensional volume.
The phase is exp(i 2π <ν,z>), so no Jacobian is suppressed. All
multiplier identities act on the original frequency Hilbert space.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProductSpace ComplexConjugate SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def selectedCoordinates {K d : ℕ} (e : Fin K → Fin d) (ξ : Ambient d) : Ambient K :=
  WithLp.toLp 2 (fun k => ξ (e k))

@[fun_prop] lemma continuous_selectedCoordinates {K d : ℕ} (e : Fin K → Fin d) :
    Continuous (selectedCoordinates e) := by
  exact (PiLp.continuous_toLp 2 (fun _ : Fin K => ℝ)).comp
    (continuous_pi fun k => PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) (e k))

def coordinateFourierPhase {K d : ℕ} (e : Fin K → Fin d) (ν : Ambient K) :
    EndpointUnitMask d where
  weight := fun ξ => Complex.exp ((2*Real.pi*⟪ν,selectedCoordinates e ξ⟫_ℝ:ℝ)*Complex.I)
  measurable_weight := (show Continuous (fun ξ : Ambient d =>
    Complex.exp ((2*Real.pi*⟪ν,selectedCoordinates e ξ⟫_ℝ:ℝ)*Complex.I)) from by
      fun_prop).measurable
  norm_le_one := fun ξ => (Complex.norm_exp_ofReal_mul_I _).le

def coordinateFourierParameters {K d : ℕ} (e : Fin K → Fin d) (ν : Ambient K) :
    List (Fin d × ℝ) :=
  List.ofFn fun k => (e k,2*Real.pi*ν k)

lemma coordinateFourierPhase_eq_product {K d : ℕ}
    (e : Fin K → Fin d) (ν : Ambient K) :
    (coordinateFourierPhase e ν).multiplier=
      (coordinateExponentialProduct (coordinateFourierParameters e ν)).multiplier := by
  apply EndpointUnitMask.multiplier_eq_of_weight_eq
  intro ξ
  simp only [coordinateExponentialProduct,EndpointUnitMask.product_weight,
    coordinateFourierParameters,List.map_ofFn,List.prod_ofFn,
    coordinateExponentialMask,coordinateFourierPhase,Function.comp_apply]
  change Complex.exp ((2*Real.pi*⟪ν,selectedCoordinates e ξ⟫_ℝ:ℝ)*Complex.I)=
    ∏ k,Complex.exp ((2*Real.pi*ν k*ξ (e k):ℝ)*Complex.I)
  rw [← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,selectedCoordinates]
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

def coordinateFourierSynthesis {K : ℕ} (ρ : Ambient K → ℂ) (z : Ambient K) : ℂ :=
  ∫ ν,ρ ν*Complex.exp ((2*Real.pi*⟪ν,z⟫_ℝ:ℝ)*Complex.I)

lemma coordinateFourierSynthesis_continuous {K : ℕ} {ρ : Ambient K → ℂ}
    (hρ : Integrable ρ) : Continuous (coordinateFourierSynthesis ρ) := by
  apply continuous_of_dominated (bound := fun ν => ‖ρ ν‖)
  · intro z
    exact (hρ.mul_bdd (show Continuous (fun ν : Ambient K =>
      Complex.exp ((2*Real.pi*⟪ν,z⟫_ℝ:ℝ)*Complex.I)) from by fun_prop).aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun ν =>
        (Complex.norm_exp_ofReal_mul_I _).le)).aestronglyMeasurable
  · intro z
    exact Filter.Eventually.of_forall fun ν => by
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  · exact hρ.norm
  · exact Filter.Eventually.of_forall fun ν => by fun_prop

lemma coordinateFourierSynthesis_norm_le {K : ℕ} (ρ : Ambient K → ℂ) (z : Ambient K) :
    ‖coordinateFourierSynthesis ρ z‖ ≤ ∫ ν,‖ρ ν‖ := by
  apply (norm_integral_le_integral_norm _).trans_eq
  congr 1
  funext ν
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

def coordinateFourierSynthesisClass {K d : ℕ} (e : Fin K → Fin d)
    (ρ : Ambient K → ℂ) (hρ : Integrable ρ) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (memLp_top_of_bound
    ((coordinateFourierSynthesis_continuous hρ).comp
      (continuous_selectedCoordinates e)).aestronglyMeasurable
    (∫ ν,‖ρ ν‖) (Filter.Eventually.of_forall fun ξ =>
      coordinateFourierSynthesis_norm_le ρ (selectedCoordinates e ξ))).toLp
    (fun ξ => coordinateFourierSynthesis ρ (selectedCoordinates e ξ))

lemma coordinateFourierSynthesisClass_actual {K d : ℕ} (e : Fin K → Fin d)
    (ρ : Ambient K → ℂ) (hρ : Integrable ρ) :
    (coordinateFourierSynthesisClass e ρ hρ : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => coordinateFourierSynthesis ρ (selectedCoordinates e ξ) :=
  MemLp.coeFn_toLp _

lemma coordinateFourierPhase_inner_integrable {K d : ℕ}
    (e : Fin K → Fin d) {ρ : Ambient K → ℂ} (hρ : Integrable ρ)
    (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    Integrable (fun ν => ρ ν*⟪v,(coordinateFourierPhase e ν).multiplier u⟫_ℂ) := by
  let F : Ambient K → Ambient d → ℂ := fun ν ξ =>
    ρ ν*(conj (v ξ)*u ξ)*
      Complex.exp ((2*Real.pi*⟪ν,selectedCoordinates e ξ⟫_ℝ:ℝ)*Complex.I)
  have hi : Integrable (fun ξ : Ambient d => conj (v ξ)*u ξ)
      (angularFrequencyMeasure d) := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) v u
  have hF : Integrable (Function.uncurry F) (volume.prod (angularFrequencyMeasure d)) :=
    (hρ.mul_prod hi).mul_bdd
      (show Continuous (fun p : Ambient K × Ambient d =>
        Complex.exp ((2*Real.pi*⟪p.1,selectedCoordinates e p.2⟫_ℝ:ℝ)*Complex.I)) from by
          fun_prop).aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun p =>
        (Complex.norm_exp_ofReal_mul_I _).le)
  apply hF.integral_prod_left.congr
  exact Filter.Eventually.of_forall fun ν => by
    change (∫ ξ,F ν ξ ∂angularFrequencyMeasure d)=
      ρ ν*⟪v,(coordinateFourierPhase e ν).multiplier u⟫_ℂ
    rw [L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(coordinateFourierPhase e ν).multiplier_actual u] with ξ hξ
    rw [hξ,RCLike.inner_apply']
    dsimp only [F,coordinateFourierPhase]
    ring

theorem coordinateFourierSynthesisMultiplier_inner {K d : ℕ}
    (e : Fin K → Fin d) (ρ : Ambient K → ℂ) (hρ : Integrable ρ)
    (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ⟪v,boundedMultiplier (angularFrequencyMeasure d)
      (coordinateFourierSynthesisClass e ρ hρ) u⟫_ℂ=
      ∫ ν,ρ ν*⟪v,(coordinateFourierPhase e ν).multiplier u⟫_ℂ := by
  let μ := angularFrequencyMeasure d
  let F : Ambient K → Ambient d → ℂ := fun ν ξ =>
    ρ ν*(conj (v ξ)*u ξ)*
      Complex.exp ((2*Real.pi*⟪ν,selectedCoordinates e ξ⟫_ℝ:ℝ)*Complex.I)
  have hi : Integrable (fun ξ : Ambient d => conj (v ξ)*u ξ) μ := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) v u
  have hF : Integrable (Function.uncurry F) (volume.prod μ) :=
    (hρ.mul_prod hi).mul_bdd
      (show Continuous (fun p : Ambient K × Ambient d =>
        Complex.exp ((2*Real.pi*⟪p.1,selectedCoordinates e p.2⟫_ℝ:ℝ)*Complex.I)) from by
          fun_prop).aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun p =>
        (Complex.norm_exp_ofReal_mul_I _).le)
  have ht (ν : Ambient K) :
      ρ ν*⟪v,(coordinateFourierPhase e ν).multiplier u⟫_ℂ=∫ ξ,F ν ξ ∂μ := by
    rw [L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(coordinateFourierPhase e ν).multiplier_actual u] with ξ hξ
    rw [hξ,RCLike.inner_apply']
    dsimp only [F,coordinateFourierPhase]
    ring
  simp_rw [ht]
  rw [integral_integral_swap hF,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_coeFn μ (coordinateFourierSynthesisClass e ρ hρ) u,
    coordinateFourierSynthesisClass_actual e ρ hρ] with ξ hξ hρξ
  rw [hξ,hρξ,RCLike.inner_apply']
  have he : (fun ν => F ν ξ)=(fun ν =>
      (conj (v ξ)*u ξ)*
        (ρ ν*Complex.exp ((2*Real.pi*⟪ν,selectedCoordinates e ξ⟫_ℝ:ℝ)*Complex.I))) := by
    funext ν
    dsimp only [F]
    ring
  rw [he,integral_const_mul]
  dsimp only [coordinateFourierSynthesis]
  ring

end HighDimPolya

end
end

/-! ## The masked multiplier difference under Fourier synthesis

The weak integral is proved for every input and test vector. No
Dirichlet operator or mode is substituted for the weighted operator.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def maskedMultiplierDifference {d : ℕ}
    (T Z : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure d))
    (φ ψ : EndpointUnitMask d) :=
  φ.multiplier.comp ((T.comp Z-Z.comp T).comp ψ.multiplier)

lemma maskedMultiplierDifference_inner_split {d : ℕ}
    (T Z : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure d))
    (φ ψ : EndpointUnitMask d) (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ⟪v,maskedMultiplierDifference T Z φ ψ u⟫_ℂ=
      ⟪adjoint T (adjoint φ.multiplier v),Z (ψ.multiplier u)⟫_ℂ-
        ⟪adjoint φ.multiplier v,Z (T (ψ.multiplier u))⟫_ℂ := by
  rw [maskedMultiplierDifference,comp_apply,← adjoint_inner_left φ.multiplier,
    comp_apply,sub_apply,comp_apply,comp_apply,inner_sub_right,← adjoint_inner_left T]

lemma maskedCoordinateFourierPhase_inner_integrable {K d : ℕ}
    (e : Fin K → Fin d) {ρ : Ambient K → ℂ} (hρ : Integrable ρ)
    (T : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    (φ ψ : EndpointUnitMask d) (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    Integrable (fun ν => ρ ν*⟪v,maskedMultiplierDifference T
      (coordinateFourierPhase e ν).multiplier φ ψ u⟫_ℂ) := by
  have h1 := coordinateFourierPhase_inner_integrable e hρ (ψ.multiplier u)
    (adjoint T (adjoint φ.multiplier v))
  have h2 := coordinateFourierPhase_inner_integrable e hρ (T (ψ.multiplier u))
    (adjoint φ.multiplier v)
  apply (h1.sub h2).congr
  exact Filter.Eventually.of_forall fun ν => by
    dsimp only [Pi.sub_apply]
    rw [maskedMultiplierDifference_inner_split]
    ring

theorem maskedCoordinateFourierSynthesis_inner {K d : ℕ}
    (e : Fin K → Fin d) (ρ : Ambient K → ℂ) (hρ : Integrable ρ)
    (T : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    (φ ψ : EndpointUnitMask d) (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ⟪v,maskedMultiplierDifference T
      (boundedMultiplier (angularFrequencyMeasure d) (coordinateFourierSynthesisClass e ρ hρ))
        φ ψ u⟫_ℂ=
      ∫ ν,ρ ν*⟪v,maskedMultiplierDifference T
        (coordinateFourierPhase e ν).multiplier φ ψ u⟫_ℂ := by
  rw [maskedMultiplierDifference_inner_split,coordinateFourierSynthesisMultiplier_inner,
    coordinateFourierSynthesisMultiplier_inner,
    ← integral_sub (coordinateFourierPhase_inner_integrable e hρ _ _)
      (coordinateFourierPhase_inner_integrable e hρ _ _)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ν => by
    dsimp only
    rw [maskedMultiplierDifference_inner_split]
    ring

lemma maskedMultiplierDifference_endpoint {d : ℕ}
    (T : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    (φ θ ψ : EndpointUnitMask d) :
    maskedMultiplierDifference T θ.multiplier φ ψ=
      EndpointDifferenceTerm.operator T ⟨φ,θ,ψ⟩ := rfl

end HighDimPolya

end
end

/-! ## Compact smooth differences on K selected coordinates

Fourier inversion and all polynomial coefficient moments are derived
from the Schwartz transform. Constants outside compact support
cancel in the commutator.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false

theorem coordinateFourierSynthesis_fourier {K : ℕ} (φ : 𝓢(Ambient K,ℂ)) (z : Ambient K) :
    coordinateFourierSynthesis ((𝓕 φ : 𝓢(Ambient K,ℂ)) : Ambient K → ℂ) z=φ z := by
  calc
    coordinateFourierSynthesis ((𝓕 φ : 𝓢(Ambient K,ℂ)) : Ambient K → ℂ) z=
        (𝓕⁻ (𝓕 φ) : 𝓢(Ambient K,ℂ)) z := by
      rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ν => by
        dsimp only
        rw [smul_eq_mul,mul_comm]
    _=φ z := congrArg (fun ψ : 𝓢(Ambient K,ℂ) => ψ z)
      (FourierTransform.fourierInv_fourier_eq φ)

theorem coordinateFourierCoefficient_moments {K : ℕ}
    (φ : 𝓢(Ambient K,ℂ)) (k : ℕ) :
    Integrable (fun ν : Ambient K => ‖ν‖^k*‖(𝓕 φ) ν‖) :=
  (𝓕 φ).integrable_pow_mul volume k

theorem coordinateFourierCoefficient_coordinate_moment {K : ℕ}
    (φ : 𝓢(Ambient K,ℂ)) (k : Fin K) :
    Integrable (fun ν : Ambient K => ‖(𝓕 φ) ν‖*|2*Real.pi*ν k|) := by
  have hi : Integrable (fun ν : Ambient K => (2*Real.pi)*‖ν‖*‖(𝓕 φ) ν‖) := by
    simpa only [pow_one,mul_assoc] using
      (coordinateFourierCoefficient_moments φ 1).const_mul (2*Real.pi)
  apply hi.mono' (by fun_prop)
  exact Filter.Eventually.of_forall fun ν => by
    simp only [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (norm_nonneg _),
      abs_of_pos (by positivity : 0<2*Real.pi)]
    have hk : |ν k| ≤ ‖ν‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ν k
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk (by positivity : 0≤2*Real.pi)) (norm_nonneg ((𝓕 φ) ν))]

def coordinateSchwartzClass {K d : ℕ} (e : Fin K → Fin d) (φ : 𝓢(Ambient K,ℂ)) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (memLp_top_of_bound
    (φ.continuous.comp (continuous_selectedCoordinates e)).aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 φ) (Filter.Eventually.of_forall fun ξ =>
      φ.norm_le_seminorm ℝ (selectedCoordinates e ξ))).toLp
    (fun ξ => φ (selectedCoordinates e ξ))

lemma coordinateSchwartzClass_actual {K d : ℕ} (e : Fin K → Fin d)
    (φ : 𝓢(Ambient K,ℂ)) :
    (coordinateSchwartzClass e φ : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => φ (selectedCoordinates e ξ) :=
  MemLp.coeFn_toLp _

theorem coordinateSchwartzClass_eq_synthesis {K d : ℕ} (e : Fin K → Fin d)
    (φ : 𝓢(Ambient K,ℂ)) :
    coordinateSchwartzClass e φ=
      coordinateFourierSynthesisClass e
        ((𝓕 φ : 𝓢(Ambient K,ℂ)) : Ambient K → ℂ) (𝓕 φ).integrable := by
  apply Lp.ext
  filter_upwards [coordinateSchwartzClass_actual e φ,
    coordinateFourierSynthesisClass_actual e
      ((𝓕 φ : 𝓢(Ambient K,ℂ)) : Ambient K → ℂ) (𝓕 φ).integrable]
    with ξ hφ hF
  rw [hφ,hF,coordinateFourierSynthesis_fourier]

theorem compactDifference_multiplier_difference {K d : ℕ} (e : Fin K → Fin d)
    (θ : Ambient K → ℂ) (c₀ : ℂ) (hs : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport (fun z => θ z-c₀))
    (Θ : EndpointUnitMask d) (hΘ : ∀ ξ,Θ.weight ξ=θ (selectedCoordinates e ξ))
    (T : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    (φ ψ : EndpointUnitMask d) :
    maskedMultiplierDifference T Θ.multiplier φ ψ=
      maskedMultiplierDifference T
        (boundedMultiplier (angularFrequencyMeasure d) (coordinateSchwartzClass e
          (hc.toSchwartzMap (hs.sub contDiff_const)))) φ ψ := by
  let f : 𝓢(Ambient K,ℂ) := hc.toSchwartzMap (hs.sub contDiff_const)
  have he : Θ.multiplier=
      boundedMultiplier (angularFrequencyMeasure d) (coordinateSchwartzClass e f)+c₀ • 1 := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [Θ.multiplier_actual u,
      boundedMultiplier_coeFn (angularFrequencyMeasure d) (coordinateSchwartzClass e f) u,
      coordinateSchwartzClass_actual e f,
      Lp.coeFn_add (boundedMultiplier (angularFrequencyMeasure d) (coordinateSchwartzClass e f) u)
        (c₀ • u),Lp.coeFn_smul c₀ u] with ξ hθ hmult hf hadd hsmul
    change Θ.multiplier u ξ=
      (boundedMultiplier (angularFrequencyMeasure d) (coordinateSchwartzClass e f) u+c₀ • u) ξ
    rw [hθ,hadd,Pi.add_apply,hmult,hf,hsmul,Pi.smul_apply,hΘ]
    change θ (selectedCoordinates e ξ)*u ξ=
      (θ (selectedCoordinates e ξ)-c₀)*u ξ+c₀*u ξ
    ring
  rw [he]
  apply ContinuousLinearMap.ext
  intro u
  change φ.multiplier
      (T (boundedMultiplier (angularFrequencyMeasure d) (coordinateSchwartzClass e f)
        (ψ.multiplier u)+c₀ • ψ.multiplier u)-
          (boundedMultiplier (angularFrequencyMeasure d) (coordinateSchwartzClass e f)
            (T (ψ.multiplier u))+c₀ • T (ψ.multiplier u)))=
    φ.multiplier
      (T (boundedMultiplier (angularFrequencyMeasure d) (coordinateSchwartzClass e f)
        (ψ.multiplier u))-
          boundedMultiplier (angularFrequencyMeasure d) (coordinateSchwartzClass e f)
            (T (ψ.multiplier u)))
  rw [map_add,map_smul]
  congr 1
  abel

end HighDimPolya

end
end

/-! ## The two-primary trace bound for K-coordinate Fourier integrals

Each original coordinate contributes its literal Fourier first moment.
The coefficients are chosen before Ω. The trace estimate is
proved by integrating finite orthonormal tests of the exponential
product bound, rather than assumed in a Fourier representation.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def coordinateFourierMoment {K : ℕ} (ρ : Ambient K → ℂ) (k : Fin K) : ℝ :=
  ∫ ν,‖ρ ν‖*|2*Real.pi*ν k|

def coordinateFourierCoefficients {K d : ℕ} (C : ℝ) (e : Fin K → Fin d)
    (ρ : Ambient K → ℂ) (i : Fin d) : ℝ :=
  ∑ k,if i=e k then C*coordinateFourierMoment ρ k else 0

lemma coordinateFourierCoefficients_nonneg {K d : ℕ} (C : ℝ) (hC : 0 ≤ C)
    (e : Fin K → Fin d) (ρ : Ambient K → ℂ) (i : Fin d) :
    0 ≤ coordinateFourierCoefficients C e ρ i := by
  apply Finset.sum_nonneg
  intro k _
  split
  · exact mul_nonneg hC (integral_nonneg fun ν => mul_nonneg (norm_nonneg _) (abs_nonneg _))
  · exact le_rfl

lemma coordinateFourierCoefficients_mass {K d : ℕ} (C : ℝ) (e : Fin K → Fin d)
    (ρ : Ambient K → ℂ) :
    (∑ i,coordinateFourierCoefficients C e ρ i)=
      C*(∑ k,coordinateFourierMoment ρ k) := by
  simp only [coordinateFourierCoefficients]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum]

lemma coordinateFourierCoefficients_cost {K d : ℕ} (C : ℝ) (e : Fin K → Fin d)
    (ρ : Ambient K → ℂ) (Ω : Set (Ambient d)) :
    primaryCoordinateGradientCost Ω (coordinateFourierCoefficients C e ρ)=
      ∑ k,coordinateFourierMoment ρ k*
        (C*(∫ x,|smoothHeatGradient Ω x (e k)|)) := by
  simp only [primaryCoordinateGradientCost,coordinateFourierCoefficients,Finset.sum_mul,
    ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma coordinateFourierParameters_cost {K d : ℕ} (C : ℝ) (e : Fin K → Fin d)
    (ν : Ambient K) (Ω : Set (Ambient d)) :
    primaryCoordinateGradientCost Ω
      (exponentialProductCoefficients C (coordinateFourierParameters e ν))=
        ∑ k,C*|2*Real.pi*ν k| * (∫ x,|smoothHeatGradient Ω x (e k)|) := by
  rw [exponentialProductCoefficients_cost]
  simp only [coordinateFourierParameters,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

variable {n K J L b m : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (hJ : 4*(J+3)≤(n+K)+1) (hL : 4*(L+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
  (h : Fin (L+1) → Fin ((n+K)+1)) (hh : Function.Injective h)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (ρ₀ σ σ' : ℝ) (hρ₀ : 0<ρ₀) (hρ₀' : ρ₀<1/200)
  (hσ : σ=1 ∨ σ=-1) (hσ' : σ'=1 ∨ σ'=-1)
  (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)

include hn hJ hL hg hh hρ₀ hρ₀' hσ hσ' hsmall in
theorem primaryCoordinateFourierSynthesis_traceNorm
    (ρ : Ambient K → ℂ) (hρ : Integrable ρ)
    (hm : ∀ k,Integrable (fun ν : Ambient K => ‖ρ ν‖*|2*Real.pi*ν k|))
    (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    extendedTraceNorm (maskedMultiplierDifference
      (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
        g h a ha S hS hsum ρ₀ σ σ' Ω hf)
      (boundedMultiplier (angularFrequencyMeasure ((n+K)+1))
        (coordinateFourierSynthesisClass e ρ hρ)) φ ψ) ≤
      ENNReal.ofReal (primaryCoordinateGradientCost Ω
        (coordinateFourierCoefficients (primaryExponentialTraceMass
          (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc) e ρ)) := by
  let T := primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
    g h a ha S hS hsum ρ₀ σ σ' Ω hf
  let C := primaryExponentialTraceMass (n := n) (K := K) (J := J) (L := L)
    (b := b) (m := m) t M S c hc
  have hC : 0 ≤ C := primaryExponentialTraceMass_nonneg t M S c hc
  let A := fun ν : Ambient K => maskedMultiplierDifference T
    (coordinateFourierPhase e ν).multiplier φ ψ
  let B := fun ν : Ambient K => ∑ k,(‖ρ ν‖*|2*Real.pi*ν k|)*
    (C*(∫ x,|smoothHeatGradient Ω x (e k)|))
  have hBi : Integrable B := integrable_finsetSum _ (fun k _ => (hm k).mul_const _)
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro s u hu v hv
  apply ENNReal.ofReal_le_ofReal
  have hi (r : Fin s) := maskedCoordinateFourierPhase_inner_integrable e hρ T φ ψ (u r) (v r)
  have hfinite (ν : Ambient K) :
      (∑ r : Fin s,‖ρ ν*⟪v r,A ν (u r)⟫_ℂ‖) ≤ B ν := by
    have ht := primaryExponentialProduct_endpoint_traceNorm (b := b) (m := m)
      hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ₀ σ σ'
      hρ₀ hρ₀' hσ hσ' c hc hsmall (coordinateFourierParameters e ν) φ ψ Ω hs hf
    have hop : A ν=EndpointDifferenceTerm.operator T
        ⟨φ,coordinateExponentialProduct (coordinateFourierParameters e ν),ψ⟩ := by
      simp only [A,maskedMultiplierDifference,EndpointDifferenceTerm.operator,
        coordinateFourierPhase_eq_product]
    rw [← hop] at ht
    have htest := (finite_orthonormal_trace_le (A ν) hu hv).trans ht
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htest
    change (ENNReal.ofReal (∑ r : Fin s,‖⟪v r,A ν (u r)⟫_ℂ‖)).toReal ≤
      (ENNReal.ofReal (primaryCoordinateGradientCost Ω
        (exponentialProductCoefficients C (coordinateFourierParameters e ν)))).toReal at hreal
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      ENNReal.toReal_ofReal (primaryCoordinateGradientCost_nonneg Ω _
        (exponentialProductCoefficients_nonneg C hC _))] at hreal
    simp only [norm_mul,← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left hreal (norm_nonneg _)).trans_eq
    rw [coordinateFourierParameters_cost,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [B]
    ring
  calc
    (∑ r : Fin s,‖⟪v r,maskedMultiplierDifference T
      (boundedMultiplier (angularFrequencyMeasure ((n+K)+1))
        (coordinateFourierSynthesisClass e ρ hρ)) φ ψ (u r)⟫_ℂ‖)
        ≤ ∑ r : Fin s,∫ ν,‖ρ ν*⟪v r,A ν (u r)⟫_ℂ‖ := by
          apply Finset.sum_le_sum
          intro r _
          rw [maskedCoordinateFourierSynthesis_inner]
          exact norm_integral_le_integral_norm _
    _=∫ ν,∑ r : Fin s,‖ρ ν*⟪v r,A ν (u r)⟫_ℂ‖ := by
      rw [integral_finsetSum _ (fun r _ => (hi r).norm)]
    _ ≤ ∫ ν,B ν := integral_mono
      (integrable_finsetSum _ (fun r _ => (hi r).norm)) hBi hfinite
    _=primaryCoordinateGradientCost Ω (coordinateFourierCoefficients C e ρ) := by
      dsimp only [B]
      rw [integral_finsetSum _ (fun k _ => (hm k).mul_const _),
        coordinateFourierCoefficients_cost]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_mul_const]
      rfl

include hn hJ hL hg hh hρ₀ hρ₀' hσ hσ' hsmall in
theorem primaryCoordinateSchwartz_traceNorm
    (f : 𝓢(Ambient K,ℂ)) (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    extendedTraceNorm (maskedMultiplierDifference
      (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
        g h a ha S hS hsum ρ₀ σ σ' Ω hf)
      (boundedMultiplier (angularFrequencyMeasure ((n+K)+1))
        (coordinateSchwartzClass e f)) φ ψ) ≤
      ENNReal.ofReal (primaryCoordinateGradientCost Ω
        (coordinateFourierCoefficients (primaryExponentialTraceMass
          (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc)
          e ((𝓕 f : 𝓢(Ambient K,ℂ)) : Ambient K → ℂ))) := by
  rw [coordinateSchwartzClass_eq_synthesis]
  exact primaryCoordinateFourierSynthesis_traceNorm (b := b) (m := m)
    hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ₀ σ σ'
    hρ₀ hρ₀' hσ hσ' c hc hsmall _ (𝓕 f).integrable
    (coordinateFourierCoefficient_coordinate_moment f) φ ψ Ω hs hf

include hn hJ hL hg hh hρ₀ hρ₀' hσ hσ' hsmall in
theorem primaryCompactDifference_coefficients
    (θ : Ambient K → ℂ) (c₀ : ℂ) (hθ : ContDiff ℝ ∞ θ)
    (hcompact : HasCompactSupport (fun z => θ z-c₀))
    (Θ : EndpointUnitMask ((n+K)+1))
    (hΘ : ∀ ξ,Θ.weight ξ=θ (selectedCoordinates e ξ)) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ i,0 ≤ β i) ∧
      (∑ i,β i)=primaryExponentialTraceMass (n := n) (K := K)
        (J := J) (L := L) (b := b) (m := m) t M S c hc*
          (∑ k,coordinateFourierMoment
            (𝓕 (hcompact.toSchwartzMap (hθ.sub contDiff_const)) : 𝓢(Ambient K,ℂ)) k) ∧
      ∀ (φ ψ : EndpointUnitMask ((n+K)+1))
        (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        extendedTraceNorm (EndpointDifferenceTerm.operator
          (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
            g h a ha S hS hsum ρ₀ σ σ' Ω hf) ⟨φ,Θ,ψ⟩) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  let f := hcompact.toSchwartzMap (hθ.sub contDiff_const)
  let C := primaryExponentialTraceMass (n := n) (K := K)
    (J := J) (L := L) (b := b) (m := m) t M S c hc
  refine ⟨coordinateFourierCoefficients C e (𝓕 f : 𝓢(Ambient K,ℂ)),
    coordinateFourierCoefficients_nonneg C (primaryExponentialTraceMass_nonneg t M S c hc) e _,
    coordinateFourierCoefficients_mass C e _,?_⟩
  intro φ ψ Ω hs hf
  rw [← maskedMultiplierDifference_endpoint,
    compactDifference_multiplier_difference e θ c₀ hθ hcompact Θ hΘ]
  exact primaryCoordinateSchwartz_traceNorm (b := b) (m := m)
    hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ₀ σ σ'
    hρ₀ hρ₀' hσ hσ' c hc hsmall f φ ψ Ω hs hf

end HighDimPolya

end
end

/-! ## Added compact-mask splits consume the Fourier trace bound

The four entries are the original flat split rotation, evaluated on the
compactly supported mask in the selected K coordinates. The constant
entry at mask value zero cancels without changing the operator.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory FourierTransform
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def compactSplitEntry {K : ℕ} (v : Ambient K → ℝ) (b δ : ℝ) (p q : Fin 2)
    (z : Ambient K) : ℂ :=
  (flatSplitRotation b δ (v z) p q:ℂ)

lemma compactSplitEntry_smooth {K : ℕ} (v : Ambient K → ℝ)
    (hv : ContDiff ℝ ∞ v) (b δ : ℝ) (p q : Fin 2) :
    ContDiff ℝ ∞ (compactSplitEntry v b δ p q) :=
  Complex.ofRealCLM.contDiff.comp
    (((contDiff_pi.mp ((contDiff_pi.mp (contDiff_flatSplitRotation b δ)) p)) q).comp hv)

lemma compactSplitEntry_hasCompactDifference {K : ℕ} (v : Ambient K → ℝ)
    (hv : HasCompactSupport v) (b δ : ℝ) (p q : Fin 2) :
    HasCompactSupport (fun z =>
      compactSplitEntry v b δ p q z-(flatSplitRotation b δ 0 p q:ℂ)) := by
  change HasCompactSupport
    ((fun s : ℝ => (flatSplitRotation b δ s p q:ℂ)-(flatSplitRotation b δ 0 p q:ℂ)) ∘ v)
  exact hv.comp_left (by simp)

def compactSplitEntrySchwartz {K : ℕ} (v : Ambient K → ℝ)
    (hs : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (b δ : ℝ) (p q : Fin 2) :
    𝓢(Ambient K,ℂ) :=
  (compactSplitEntry_hasCompactDifference v hc b δ p q).toSchwartzMap
    ((compactSplitEntry_smooth v hs b δ p q).sub contDiff_const)

def compactSplitEntryMask {K d : ℕ} (e : Fin K → Fin d) (v : Ambient K → ℝ)
    (hs : ContDiff ℝ ∞ v) (b δ : ℝ) (p q : Fin 2) : EndpointUnitMask d where
  weight := fun ξ => compactSplitEntry v b δ p q (selectedCoordinates e ξ)
  measurable_weight :=
    ((compactSplitEntry_smooth v hs b δ p q).continuous.comp
      (continuous_selectedCoordinates e)).measurable
  norm_le_one := fun ξ => by
    change ‖(flatSplitRotation b δ (v (selectedCoordinates e ξ)) p q:ℂ)‖ ≤ 1
    rw [Complex.norm_real]
    exact flatSplitRotation_norm_le_one b δ _ p q

lemma compactSplitEntryMask_cos {K d : ℕ} (e : Fin K → Fin d) (v : Ambient K → ℝ)
    (hs : ContDiff ℝ ∞ v) (b δ : ℝ) :
    (compactSplitEntryMask e v hs b δ 0 0).multiplier=
      (flatRotationCosMask b δ (fun ξ => v (selectedCoordinates e ξ))
        (hs.continuous.comp (continuous_selectedCoordinates e)).measurable).multiplier := by
  apply EndpointUnitMask.multiplier_eq_of_weight_eq
  intro ξ
  simp [compactSplitEntryMask,compactSplitEntry,flatSplitRotation,
    flatRotationCosMask,EndpointUnitMask.ofReal]

lemma compactSplitEntryMask_sin {K d : ℕ} (e : Fin K → Fin d) (v : Ambient K → ℝ)
    (hs : ContDiff ℝ ∞ v) (b δ : ℝ) :
    (compactSplitEntryMask e v hs b δ 0 1).multiplier=
      (flatRotationSinMask b δ (fun ξ => v (selectedCoordinates e ξ))
        (hs.continuous.comp (continuous_selectedCoordinates e)).measurable).multiplier := by
  apply EndpointUnitMask.multiplier_eq_of_weight_eq
  intro ξ
  simp [compactSplitEntryMask,compactSplitEntry,flatSplitRotation,
    flatRotationSinMask,EndpointUnitMask.ofReal]

lemma compactSplitEntryMask_negSin {K d : ℕ} (e : Fin K → Fin d) (v : Ambient K → ℝ)
    (hs : ContDiff ℝ ∞ v) (b δ : ℝ) :
    (compactSplitEntryMask e v hs b δ 1 0).multiplier=
      (flatRotationSinMask b δ (fun ξ => v (selectedCoordinates e ξ))
        (hs.continuous.comp (continuous_selectedCoordinates e)).measurable).neg.multiplier := by
  apply EndpointUnitMask.multiplier_eq_of_weight_eq
  intro ξ
  simp [compactSplitEntryMask,compactSplitEntry,flatSplitRotation,
    flatRotationSinMask,EndpointUnitMask.ofReal,EndpointUnitMask.neg]

variable {n K J L b m : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (hJ : 4*(J+3)≤(n+K)+1) (hL : 4*(L+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
  (h : Fin (L+1) → Fin ((n+K)+1)) (hh : Function.Injective h)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (ρ σ σ' : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  (hσ : σ=1 ∨ σ=-1) (hσ' : σ'=1 ∨ σ'=-1)
  (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryCompactSplitEntry_coefficients
    (v : Ambient K → ℝ) (hs : ContDiff ℝ ∞ v) (hv : HasCompactSupport v)
    (b₀ δ : ℝ) (p q : Fin 2) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ i,0 ≤ β i) ∧
      (∑ i,β i)=primaryExponentialTraceMass (n := n) (K := K)
        (J := J) (L := L) (b := b) (m := m) t M S c hc*
          (∑ k,coordinateFourierMoment
            (𝓕 (compactSplitEntrySchwartz v hs hv b₀ δ p q) : 𝓢(Ambient K,ℂ)) k) ∧
      ∀ (φ ψ : EndpointUnitMask ((n+K)+1))
        (Ω : Set (Ambient ((n+K)+1))) (_hΩ : MeasurableSet Ω) (hf : volume Ω<⊤),
        extendedTraceNorm (EndpointDifferenceTerm.operator
          (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
            g h a ha S hS hsum ρ σ σ' Ω hf)
          ⟨φ,compactSplitEntryMask e v hs b₀ δ p q,ψ⟩) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) :=
  primaryCompactDifference_coefficients (b := b) (m := m)
    hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ'
    hρ hρ' hσ hσ' c hc hsmall (compactSplitEntry v b₀ δ p q)
    (flatSplitRotation b₀ δ 0 p q:ℂ) (compactSplitEntry_smooth v hs b₀ δ p q)
    (compactSplitEntry_hasCompactDifference v hv b₀ δ p q)
    (compactSplitEntryMask e v hs b₀ δ p q) (fun _ => rfl)

end HighDimPolya

end
end

/-! ## Mixed coordinate and compact-mask split programs

The compact masks are a fixed finite list of actual smooth functions.
The predicates below inspect the existing split constructors and their
evaluated row factors. They contain no trace or counting estimates.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory FourierTransform
open scoped Classical ENNReal SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

structure CompactFlatSplit (K : ℕ) where
  mask : Ambient K → ℝ
  smooth : ContDiff ℝ ∞ mask
  compact : HasCompactSupport mask
  level : ℝ
  width : ℝ
  width_pos : 0 < width

namespace CompactFlatSplit
variable {K d : ℕ}

def momentMass (s : CompactFlatSplit K) : ℝ :=
  ∑ p : Fin 2,∑ q : Fin 2,∑ k : Fin K,
    coordinateFourierMoment
      (𝓕 (compactSplitEntrySchwartz s.mask s.smooth s.compact s.level s.width p q) :
        𝓢(Ambient K,ℂ)) k

lemma momentMass_nonneg (s : CompactFlatSplit K) : 0 ≤ s.momentMass :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)

lemma entry_moment_le (s : CompactFlatSplit K) (p q : Fin 2) :
    (∑ k,coordinateFourierMoment
      (𝓕 (compactSplitEntrySchwartz s.mask s.smooth s.compact s.level s.width p q) :
        𝓢(Ambient K,ℂ)) k) ≤ s.momentMass := by
  let A := fun (p q : Fin 2) => ∑ k,coordinateFourierMoment
    (𝓕 (compactSplitEntrySchwartz s.mask s.smooth s.compact s.level s.width p q) :
      𝓢(Ambient K,ℂ)) k
  have hA : ∀ p q,0 ≤ A p q := fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)
  change A p q ≤ ∑ p,∑ q,A p q
  exact (Finset.single_le_sum (fun q _ => hA p q) (Finset.mem_univ q)).trans
    (Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun q _ => hA p q)
      (Finset.mem_univ p))

def pathCut (s : CompactFlatSplit K) (e : Fin K → Fin d) (high : Bool) :
    FlatPathCut d where
  level := s.level
  width := s.width
  width_pos := s.width_pos
  coordinateFn := fun ξ => s.mask (selectedCoordinates e ξ)
  coordinate_measurable := (s.smooth.continuous.comp (continuous_selectedCoordinates e)).measurable
  high := high

end CompactFlatSplit

def compactSplitMomentMass {K : ℕ} (ss : List (CompactFlatSplit K)) : ℝ :=
  (ss.map CompactFlatSplit.momentMass).sum

lemma compactSplitMomentMass_nonneg {K : ℕ} (ss : List (CompactFlatSplit K)) :
    0 ≤ compactSplitMomentMass ss :=
  List.sum_nonneg (by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    exact s.momentMass_nonneg)

lemma compactSplitMomentMass_member_le {K : ℕ} (ss : List (CompactFlatSplit K))
    (s : CompactFlatSplit K) (hs : s∈ss) :
    s.momentMass ≤ compactSplitMomentMass ss := by
  induction ss with
  | nil => simp at hs
  | cons a ss ih =>
    simp only [List.mem_cons] at hs
    simp only [compactSplitMomentMass,List.map_cons,List.sum_cons]
    rcases hs with rfl | hs
    · exact le_add_of_nonneg_right (compactSplitMomentMass_nonneg ss)
    · exact (ih hs).trans (le_add_of_nonneg_left a.momentMass_nonneg)

def IsMixedRotationFactor {K d : ℕ} (e : Fin K → Fin d)
    (ss : List (CompactFlatSplit K)) (δ : ℝ) (a : EndpointUnitMask d) : Prop :=
  IsCoordinateRotationFactor δ a ∨
    ∃ s∈ss,∃ p q : Fin 2,∀ ξ,
      a.weight ξ=(compactSplitEntryMask e s.mask s.smooth s.level s.width p q).weight ξ

def IsMixedFlatCut {K d : ℕ} (e : Fin K → Fin d)
    (ss : List (CompactFlatSplit K)) (δ level width : ℝ) (x : Ambient d → ℝ) : Prop :=
  (width=δ ∧ ∃ i : Fin d,∃ ε : Bool,x=fun ξ => flatRotationCoordinateSign ε*ξ i) ∨
    ∃ s∈ss,level=s.level ∧ width=s.width ∧ x=fun ξ => s.mask (selectedCoordinates e ξ)

lemma mixedCut_rotationFactors {K d : ℕ} (e : Fin K → Fin d)
    (ss : List (CompactFlatSplit K)) (δ level width : ℝ)
    (x : Ambient d → ℝ) (hx : Measurable x)
    (hcut : IsMixedFlatCut e ss δ level width x) :
    IsMixedRotationFactor e ss δ (flatRotationCosMask level width x hx) ∧
      IsMixedRotationFactor e ss δ (flatRotationSinMask level width x hx) ∧
      IsMixedRotationFactor e ss δ (flatRotationSinMask level width x hx).neg := by
  rcases hcut with ⟨hw,i,ε,he⟩ | ⟨s,hs,hl,hw,he⟩
  · subst width
    exact ⟨Or.inl (cos_isCoordinateRotationFactor δ level x hx i ε he),
      Or.inl (sin_isCoordinateRotationFactor δ level x hx i ε he),
      Or.inl (negSin_isCoordinateRotationFactor δ level x hx i ε he)⟩
  · subst level
    subst width
    subst x
    refine ⟨Or.inr ⟨s,hs,0,0,?_⟩,Or.inr ⟨s,hs,0,1,?_⟩,Or.inr ⟨s,hs,1,0,?_⟩⟩
    all_goals
      intro ξ
      simp [flatRotationCosMask,flatRotationSinMask,EndpointUnitMask.ofReal,
        EndpointUnitMask.neg,compactSplitEntryMask,compactSplitEntry,flatSplitRotation]

namespace FlatSplitProgram
variable {K d N : ℕ}

def UsesMixedSplits (e : Fin K → Fin d) (ss : List (CompactFlatSplit K))
    (δ : ℝ) : {N : ℕ} → FlatSplitProgram d N → Prop
  | _,.initial => True
  | _,.split p _ level width _ x _ =>
      p.UsesMixedSplits e ss δ ∧ IsMixedFlatCut e ss δ level width x

lemma usesMixedSplits_of_coordinate (p : FlatSplitProgram d N)
    (e : Fin K → Fin d) (ss : List (CompactFlatSplit K)) (δ : ℝ)
    (hp : p.UsesCoordinateSplits δ) : p.UsesMixedSplits e ss δ := by
  induction p with
  | initial => trivial
  | @split N p k level width hw x hx ih =>
    exact ⟨ih hp.1,Or.inl hp.2⟩

theorem rowFactors_mixed (p : FlatSplitProgram d N) (e : Fin K → Fin d)
    (ss : List (CompactFlatSplit K)) (δ : ℝ) (hp : p.UsesMixedSplits e ss δ)
    (i j : FlatPartitionIndex N) :
    ∀ a∈p.rowFactors i j,IsMixedRotationFactor e ss δ a := by
  induction p with
  | initial => simp [rowFactors]
  | @split N p k level width hw x hx ih =>
    obtain ⟨hcos,hsin,hneg⟩ := mixedCut_rotationFactors e ss δ level width x hx hp.2
    cases i with
    | none =>
      cases j with
      | none =>
        simpa only [rowFactors,List.mem_singleton] using
          (fun a (ha : a=flatRotationCosMask level width x hx) => ha ▸ hcos)
      | some j =>
        simp only [rowFactors,List.mem_cons]
        intro a ha
        rcases ha with rfl | ha
        · exact hneg
        · exact ih hp.1 k j a ha
    | some i =>
      cases j with
      | none =>
        by_cases hi : i=k
        · simp only [rowFactors,hi,ite_true,List.mem_singleton]
          intro a ha
          subst a
          exact hsin
        · simp only [rowFactors,ite_eq_right hi,List.mem_singleton]
          intro a ha
          subst a
          exact Or.inl (zero_isCoordinateRotationFactor δ)
      | some j =>
        by_cases hi : i=k
        · subst i
          simp only [rowFactors,ite_true,List.mem_cons]
          intro a ha
          rcases ha with rfl | ha
          · exact hcos
          · exact ih hp.1 k j a ha
        · simpa only [rowFactors,ite_eq_right hi] using ih hp.1 i j

end FlatSplitProgram

namespace FlatSplitPath
variable {K d : ℕ}

lemma step_usesMixedSplits (p : FlatSplitPath d) (e : Fin K → Fin d)
    (ss : List (CompactFlatSplit K)) (δ : ℝ) (hp : p.program.UsesMixedSplits e ss δ)
    (a : FlatPathCut d) (ha : IsMixedFlatCut e ss δ a.level a.width a.coordinateFn) :
    (p.step a).program.UsesMixedSplits e ss δ := ⟨hp,ha⟩

lemma run_usesMixedSplits (p : FlatSplitPath d) (e : Fin K → Fin d)
    (ss : List (CompactFlatSplit K)) (δ : ℝ) (hp : p.program.UsesMixedSplits e ss δ)
    (cuts : List (FlatPathCut d))
    (hc : ∀ a∈cuts,IsMixedFlatCut e ss δ a.level a.width a.coordinateFn) :
    (p.run cuts).program.UsesMixedSplits e ss δ := by
  induction cuts generalizing p with
  | nil => exact hp
  | cons a cuts ih =>
    exact ih (p.step a) (step_usesMixedSplits p e ss δ hp a (hc a List.mem_cons_self))
      (fun b hb => hc b (List.mem_cons_of_mem _ hb))

lemma run_compact_usesMixedSplits (p : FlatSplitPath d) (e : Fin K → Fin d)
    (ss : List (CompactFlatSplit K)) (δ : ℝ) (hp : p.program.UsesMixedSplits e ss δ)
    (cuts : List (CompactFlatSplit K × Bool)) (hc : ∀ s∈cuts,s.1∈ss) :
    (p.run (cuts.map fun s => s.1.pathCut e s.2)).program.UsesMixedSplits e ss δ := by
  apply run_usesMixedSplits p e ss δ hp
  intro a ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  exact Or.inr ⟨s.1,hc s hs,rfl,rfl,rfl⟩

end FlatSplitPath
end HighDimPolya

end
end

/-! ## Ancestral depth of the rows of the original split program

Splitting a different row leaves both the depth and the old structural
columns unchanged. A structural column may still vanish at a particular
momentum; an inactive column vanishes identically. No row is discarded
from the evaluated orthogonal matrix.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace FlatSplitProgram
variable {d N : ℕ}

def rowDepth : {N : ℕ} → FlatSplitProgram d N → FlatPartitionIndex N → ℕ
  | _,.initial,_ => 0
  | _,.split p k _ _ _ _ _,some i => if i=k then p.rowDepth i+1 else p.rowDepth i
  | _,.split p k _ _ _ _ _,none => p.rowDepth k+1

def rowColumnActive : {N : ℕ} → FlatSplitProgram d N →
    FlatPartitionIndex N → FlatPartitionIndex N → Bool
  | _,.initial,_,_ => true
  | _,.split p _ _ _ _ _ _,some i,some j => p.rowColumnActive i j
  | _,.split _ k _ _ _ _ _,some i,none => decide (i=k)
  | _,.split p k _ _ _ _ _,none,some j => p.rowColumnActive k j
  | _,.split _ _ _ _ _ _ _,none,none => true

def rowActiveColumnCount (p : FlatSplitProgram d N) (i : FlatPartitionIndex N) : ℕ :=
  ∑ j,if p.rowColumnActive i j then 1 else 0

theorem rowDepth_le (p : FlatSplitProgram d N) (i : FlatPartitionIndex N) :
    p.rowDepth i ≤ N := by
  induction p with
  | initial => simp [rowDepth]
  | @split N p k c δ hδ x hx ih =>
    cases i with
    | none => exact Nat.succ_le_succ (ih k)
    | some i =>
      simp only [rowDepth]
      split
      · exact Nat.succ_le_succ (ih i)
      · exact (ih i).trans (Nat.le_succ _)

theorem rowFactors_length_le_depth (p : FlatSplitProgram d N)
    (i j : FlatPartitionIndex N) (hij : p.rowColumnActive i j=true) :
    (p.rowFactors i j).length ≤ p.rowDepth i := by
  induction p with
  | initial => simp [rowFactors,rowDepth]
  | @split N p k c δ hδ x hx ih =>
    cases i with
    | none =>
      cases j with
      | none => simp [rowFactors,rowDepth]
      | some j =>
        exact Nat.succ_le_succ (ih k j hij)
    | some i =>
      cases j with
      | none =>
        have hi : i=k := by simpa only [rowColumnActive,decide_eq_true_eq] using hij
        subst i
        simp [rowFactors,rowDepth]
      | some j =>
        by_cases hi : i=k
        · simpa only [rowFactors,rowDepth,hi,ite_true,List.length_cons] using
            Nat.succ_le_succ (ih i j hij)
        · simpa only [rowFactors,rowDepth,ite_eq_right hi] using ih i j hij

theorem rowColumn_inactive_weight (p : FlatSplitProgram d N)
    (i j : FlatPartitionIndex N) (hij : p.rowColumnActive i j=false)
    (ξ : Ambient d) :
    (EndpointUnitMask.product (p.rowFactors i j)).weight ξ=0 := by
  induction p with
  | initial => simp [rowColumnActive] at hij
  | @split N p k c δ hδ x hx ih =>
    cases i with
    | none =>
      cases j with
      | none => simp [rowColumnActive] at hij
      | some j =>
        simp only [rowFactors,EndpointUnitMask.product,EndpointUnitMask.mul,ih k j hij,
          mul_zero]
    | some i =>
      cases j with
      | none =>
        have hi : i≠k := by simpa only [rowColumnActive,decide_eq_false_iff_not] using hij
        simp [rowFactors,hi,EndpointUnitMask.product,EndpointUnitMask.mul,EndpointUnitMask.zero]
      | some j =>
        by_cases hi : i=k
        · simp only [rowFactors,ite_eq_left hi,EndpointUnitMask.product,EndpointUnitMask.mul,
            ih i j hij,mul_zero]
        · simpa only [rowFactors,ite_eq_right hi] using ih i j hij

theorem rowColumn_inactive_rotation (p : FlatSplitProgram d N)
    (i j : FlatPartitionIndex N) (hij : p.rowColumnActive i j=false)
    (ξ : Ambient d) : p.evaluate.rotation ξ i j=0 := by
  have heq := p.rowColumn_inactive_weight i j hij ξ
  rw [p.rowFactors_actual] at heq
  exact_mod_cast heq

theorem rowMultiplier_inactive (p : FlatSplitProgram d N)
    (i j : FlatPartitionIndex N) (hij : p.rowColumnActive i j=false) :
    p.rowMultiplier i j=0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [(EndpointUnitMask.product (p.rowFactors i j)).multiplier_actual u,
    (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := angularFrequencyMeasure d))] with ξ h h₀
  simpa only [rowMultiplier,p.rowColumn_inactive_weight i j hij ξ,zero_mul,zero_apply,h₀,
    Pi.zero_apply]
    using h

theorem rowActiveColumnCount_le_depth (p : FlatSplitProgram d N)
    (i : FlatPartitionIndex N) :
    p.rowActiveColumnCount i ≤ p.rowDepth i+1 := by
  induction p with
  | initial => simp [rowActiveColumnCount,rowColumnActive,rowDepth,FlatPartitionIndex]
  | @split N p k c δ hδ x hx ih =>
    cases i with
    | none =>
      change (∑ j : Option (FlatPartitionIndex N),
        if (p.split k c δ hδ x hx).rowColumnActive none j then 1 else 0) ≤ _
      rw [Fintype.sum_option]
      simpa [rowColumnActive,rowDepth,rowActiveColumnCount,Nat.succ_eq_add_one,
        Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using Nat.succ_le_succ (ih k)
    | some i =>
      change (∑ j : Option (FlatPartitionIndex N),
        if (p.split k c δ hδ x hx).rowColumnActive (some i) j then 1 else 0) ≤ _
      rw [Fintype.sum_option]
      by_cases hi : i=k
      · simpa [rowColumnActive,rowDepth,hi,rowActiveColumnCount,Nat.succ_eq_add_one,
          Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using Nat.succ_le_succ (ih i)
      · simpa [rowColumnActive,rowDepth,hi,rowActiveColumnCount] using ih i

def rowActiveFactorCount (p : FlatSplitProgram d N) (i j : FlatPartitionIndex N) : ℕ :=
  if p.rowColumnActive i j then (p.rowFactors i j).length else 0

theorem rowActiveFactorCount_le (p : FlatSplitProgram d N)
    (i j : FlatPartitionIndex N) :
    p.rowActiveFactorCount i j ≤
      (if p.rowColumnActive i j then 1 else 0)*p.rowDepth i := by
  cases hij : p.rowColumnActive i j
  · simp [rowActiveFactorCount,hij]
  · simpa only [rowActiveFactorCount,hij,ite_true,one_mul] using
      p.rowFactors_length_le_depth i j hij

theorem rowActiveFactorCount_total_le (p : FlatSplitProgram d N)
    (i : FlatPartitionIndex N) :
    (∑ j,p.rowActiveFactorCount i j) ≤ p.rowDepth i*(p.rowDepth i+1) := by
  calc
    (∑ j,p.rowActiveFactorCount i j) ≤
        ∑ j,(if p.rowColumnActive i j then 1 else 0)*p.rowDepth i :=
      Finset.sum_le_sum fun j _ => p.rowActiveFactorCount_le i j
    _=p.rowActiveColumnCount i*p.rowDepth i := by
      rw [← Finset.sum_mul]
      rfl
    _≤(p.rowDepth i+1)*p.rowDepth i :=
      Nat.mul_le_mul_right _ (p.rowActiveColumnCount_le_depth i)
    _=p.rowDepth i*(p.rowDepth i+1) := Nat.mul_comm _ _

end FlatSplitProgram

namespace FlatSplitPath
variable {d : ℕ}

theorem step_rowDepth (p : FlatSplitPath d) (a : FlatPathCut d) :
    (p.step a).program.rowDepth (p.step a).selected=
      p.program.rowDepth p.selected+1 := by
  cases ha : a.high <;> simp [step,FlatSplitProgram.rowDepth,ha]

theorem run_rowDepth (p : FlatSplitPath d) (cuts : List (FlatPathCut d)) :
    (p.run cuts).program.rowDepth (p.run cuts).selected=
      p.program.rowDepth p.selected+cuts.length := by
  induction cuts generalizing p with
  | nil => simp [run]
  | cons a cuts ih =>
    change ((p.step a).run cuts).program.rowDepth ((p.step a).run cuts).selected=_
    rw [ih,step_rowDepth]
    simp only [List.length_cons]
    omega

end FlatSplitPath
end HighDimPolya

end
end

/-! ## One original orthogonal program for a finite branching cut tree

Both outputs are recursively split in the same program. The high subtree
is executed first; its leaves are carried through the low subtree by the
literal embedding of old rows. Input overlaps are never removed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

inductive FlatCutTree (d : ℕ) where
  | leaf
  | branch (cut : FlatPathCut d) (high low : FlatCutTree d)

namespace FlatCutTree
variable {d : ℕ}

def Leaf : FlatCutTree d → Type
  | .leaf => Unit
  | .branch _ high low => Sum high.Leaf low.Leaf

def splitCount : FlatCutTree d → ℕ
  | .leaf => 0
  | .branch _ high low => 1+high.splitCount+low.splitCount

def leafCuts : (T : FlatCutTree d) → T.Leaf → List (FlatPathCut d)
  | .leaf,_ => []
  | .branch a high _,.inl i => {a with high := true}::high.leafCuts i
  | .branch a _ low,.inr i => {a with high := false}::low.leafCuts i

structure RunResult (d N : ℕ) (T : FlatCutTree d) where
  length : ℕ
  program : FlatSplitProgram d length
  embed : FlatPartitionIndex N → FlatPartitionIndex length
  leaves : T.Leaf → FlatPartitionIndex length

def run : (T : FlatCutTree d) → {N : ℕ} →
    FlatSplitProgram d N → FlatPartitionIndex N → RunResult d N T
  | .leaf,N,p,k => ⟨N,p,id,fun _ => k⟩
  | .branch a high low,_,p,k =>
      let ph := high.run
        (.split p k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable) (some k)
      let pl := low.run ph.program (ph.embed none)
      ⟨pl.length,pl.program,fun i => pl.embed (ph.embed (some i)),fun
        | .inl i => pl.embed (ph.leaves i)
        | .inr i => pl.leaves i⟩

theorem run_length (T : FlatCutTree d) {N : ℕ}
    (p : FlatSplitProgram d N) (k : FlatPartitionIndex N) :
    (T.run p k).length=N+T.splitCount := by
  induction T generalizing N with
  | leaf => simp [run,splitCount]
  | branch a high low ihh ihl =>
    simp only [run,splitCount]
    rw [ihl,ihh]
    omega

theorem run_embed_injective (T : FlatCutTree d) {N : ℕ}
    (p : FlatSplitProgram d N) (k : FlatPartitionIndex N) :
    Function.Injective (T.run p k).embed := by
  induction T generalizing N with
  | leaf => exact Function.injective_id
  | branch a high low ihh ihl =>
    exact (ihl _ _).comp ((ihh _ _).comp (Option.some_injective _))

theorem run_leaf_ne_other (T : FlatCutTree d) {N : ℕ}
    (p : FlatSplitProgram d N) (k i : FlatPartitionIndex N) (hi : i≠k)
    (j : T.Leaf) : (T.run p k).leaves j≠(T.run p k).embed i := by
  induction T generalizing N with
  | leaf => exact Ne.symm hi
  | branch a high low ihh ihl =>
    let ps := p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable
    let ph := high.run ps (some k)
    let pl := low.run ph.program (ph.embed none)
    cases j with
    | inl j =>
      change pl.embed (ph.leaves j)≠pl.embed (ph.embed (some i))
      exact (low.run_embed_injective _ _).ne
        (ihh ps (some k) (some i) (fun h => hi (Option.some.inj h)) j)
    | inr j =>
      change pl.leaves j≠pl.embed (ph.embed (some i))
      apply ihl _ _ (ph.embed (some i)) _ j
      exact (high.run_embed_injective _ _).ne (by simp)

theorem run_other (T : FlatCutTree d) {N : ℕ}
    (p : FlatSplitProgram d N) (k i : FlatPartitionIndex N) (hi : i≠k) :
    (T.run p k).program.rowDepth ((T.run p k).embed i)=p.rowDepth i ∧
      ∀ ξ,(T.run p k).program.evaluate.output ξ ((T.run p k).embed i)=
        p.evaluate.output ξ i := by
  induction T generalizing N with
  | leaf => exact ⟨rfl,fun _ => rfl⟩
  | branch a high low ihh ihl =>
    let ps := p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable
    let ph := high.run ps (some k)
    let pl := low.run ph.program (ph.embed none)
    have hhigh := ihh ps (some k) (some i) (fun h => hi (Option.some.inj h))
    have hlow := ihl ph.program (ph.embed none) (ph.embed (some i))
      ((high.run_embed_injective ps (some k)).ne (by simp))
    refine ⟨hlow.1.trans (hhigh.1.trans ?_),fun ξ => (hlow.2 ξ).trans
      ((hhigh.2 ξ).trans ?_)⟩
    · simp [ps,FlatSplitProgram.rowDepth,hi]
    · simp [ps,FlatSplitProgram.evaluate,FlatPartitionSystem.split,splitOutputWeights,hi]

theorem run_leaf_depth (T : FlatCutTree d) {N : ℕ}
    (p : FlatSplitProgram d N) (k : FlatPartitionIndex N) (j : T.Leaf) :
    (T.run p k).program.rowDepth ((T.run p k).leaves j)=
      p.rowDepth k+(T.leafCuts j).length := by
  induction T generalizing N with
  | leaf => simp [run,leafCuts]
  | branch a high low ihh ihl =>
    let ps := p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable
    let ph := high.run ps (some k)
    let pl := low.run ph.program (ph.embed none)
    cases j with
    | inl j =>
      have hne := high.run_leaf_ne_other ps (some k) none (by simp) j
      have hother := low.run_other ph.program (ph.embed none) (ph.leaves j) hne
      change pl.program.rowDepth (pl.embed (ph.leaves j))=_
      rw [hother.1,ihh]
      simp [ps,FlatSplitProgram.rowDepth,leafCuts,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm]
    | inr j =>
      have hother := high.run_other ps (some k) none (by simp)
      change pl.program.rowDepth (pl.leaves j)=_
      rw [ihl,hother.1]
      simp [ps,FlatSplitProgram.rowDepth,leafCuts,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm]

theorem run_leaf_weight (T : FlatCutTree d) {N : ℕ}
    (p : FlatSplitProgram d N) (k : FlatPartitionIndex N) (j : T.Leaf) (ξ : Ambient d) :
    (T.run p k).program.evaluate.output ξ ((T.run p k).leaves j)=
      p.evaluate.output ξ k*((T.leafCuts j).map fun a => a.factor ξ).prod := by
  induction T generalizing N with
  | leaf => simp [run,leafCuts]
  | branch a high low ihh ihl =>
    let ps := p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable
    let ph := high.run ps (some k)
    let pl := low.run ph.program (ph.embed none)
    cases j with
    | inl j =>
      have hne := high.run_leaf_ne_other ps (some k) none (by simp) j
      have hother := low.run_other ph.program (ph.embed none) (ph.leaves j) hne
      change pl.program.evaluate.output ξ (pl.embed (ph.leaves j))=_
      rw [hother.2 ξ,ihh]
      simp [ps,FlatSplitProgram.evaluate,leafCuts,FlatPathCut.factor,mul_assoc]
    | inr j =>
      have hother := high.run_other ps (some k) none (by simp)
      change pl.program.evaluate.output ξ (pl.leaves j)=_
      rw [ihl,hother.2 ξ]
      simp [ps,FlatSplitProgram.evaluate,leafCuts,FlatPathCut.factor,mul_assoc]

theorem run_leaves_injective (T : FlatCutTree d) {N : ℕ}
    (p : FlatSplitProgram d N) (k : FlatPartitionIndex N) :
    Function.Injective (T.run p k).leaves := by
  induction T generalizing N with
  | leaf => intro i j _; cases i; cases j; rfl
  | branch a high low ihh ihl =>
    let ps := p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable
    let ph := high.run ps (some k)
    let pl := low.run ph.program (ph.embed none)
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact congrArg Sum.inl ((ihh ps (some k)) ((low.run_embed_injective _ _) hij))
      | inr j =>
        have hne := high.run_leaf_ne_other ps (some k) none (by simp) i
        exact False.elim (low.run_leaf_ne_other ph.program (ph.embed none) (ph.leaves i) hne
          j hij.symm)
    | inr i =>
      cases j with
      | inl j =>
        have hne := high.run_leaf_ne_other ps (some k) none (by simp) j
        exact False.elim (low.run_leaf_ne_other ph.program (ph.embed none) (ph.leaves j) hne
          i hij)
      | inr j => exact congrArg Sum.inr ((ihl _ _) hij)

def UsesMixedCuts {K : ℕ} (e : Fin K → Fin d) (ss : List (CompactFlatSplit K))
    (δ : ℝ) : FlatCutTree d → Prop
  | .leaf => True
  | .branch a high low =>
      IsMixedFlatCut e ss δ a.level a.width a.coordinateFn ∧
        high.UsesMixedCuts e ss δ ∧ low.UsesMixedCuts e ss δ

theorem run_usesMixedSplits {K : ℕ} (T : FlatCutTree d)
    (e : Fin K → Fin d) (ss : List (CompactFlatSplit K)) (δ : ℝ)
    (hT : T.UsesMixedCuts e ss δ) {N : ℕ}
    (p : FlatSplitProgram d N) (hp : p.UsesMixedSplits e ss δ) (k : FlatPartitionIndex N) :
    (T.run p k).program.UsesMixedSplits e ss δ := by
  induction T generalizing N with
  | leaf => exact hp
  | branch a high low ihh ihl =>
    let ps := p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable
    let ph := high.run ps (some k)
    have hps : ps.UsesMixedSplits e ss δ := ⟨hp,hT.1⟩
    exact ihl hT.2.2 ph.program (ihh hT.2.1 ps hps (some k)) (ph.embed none)

def fromOne (T : FlatCutTree d) : RunResult d 0 T := T.run .initial ()

theorem fromOne_leaf_depth (T : FlatCutTree d) (j : T.Leaf) :
    T.fromOne.program.rowDepth (T.fromOne.leaves j)=(T.leafCuts j).length := by
  simpa only [fromOne,FlatSplitProgram.rowDepth,zero_add] using T.run_leaf_depth .initial () j

theorem fromOne_leaf_weight (T : FlatCutTree d) (j : T.Leaf) (ξ : Ambient d) :
    T.fromOne.program.evaluate.output ξ (T.fromOne.leaves j)=
      ((T.leafCuts j).map fun a => a.factor ξ).prod := by
  simpa only [fromOne,FlatSplitProgram.evaluate,FlatPartitionSystem.initial,one_mul] using
    T.run_leaf_weight .initial () j ξ

theorem fromOne_inclusive_count (T : FlatCutTree d) (ξ : Ambient d) (q E : ℝ) :
    (∑ i,if E≤q*T.fromOne.program.evaluate.input ξ i^2 then 1 else 0 : ℕ)=
      ∑ i,if E≤q*T.fromOne.program.evaluate.output ξ i^2 then 1 else 0 :=
  T.fromOne.program.evaluate_inclusive_count ξ q E

def bind : (T : FlatCutTree d) → (T.Leaf → FlatCutTree d) → FlatCutTree d
  | .leaf,f => f ()
  | .branch a high low,f => .branch a
      (high.bind (fun i => f (.inl i))) (low.bind (fun i => f (.inr i)))

def bindLeaf : (T : FlatCutTree d) → (f : T.Leaf → FlatCutTree d) →
    (i : T.Leaf) → (f i).Leaf → (T.bind f).Leaf
  | .leaf,_,_,j => j
  | .branch _ high _,f,.inl i,j => .inl (high.bindLeaf (fun i => f (.inl i)) i j)
  | .branch _ _ low,f,.inr i,j => .inr (low.bindLeaf (fun i => f (.inr i)) i j)

theorem bindLeaf_cuts (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d)
    (i : T.Leaf) (j : (f i).Leaf) :
    (T.bind f).leafCuts (T.bindLeaf f i j)=T.leafCuts i++(f i).leafCuts j := by
  induction T with
  | leaf => cases i; rfl
  | branch a high low ihh ihl =>
    cases i with
    | inl i => simpa only [bind,bindLeaf,leafCuts,List.cons_append] using
        congrArg (List.cons {a with high := true}) (ihh (fun i => f (.inl i)) i j)
    | inr i => simpa only [bind,bindLeaf,leafCuts,List.cons_append] using
        congrArg (List.cons {a with high := false}) (ihl (fun i => f (.inr i)) i j)

theorem bind_usesMixedCuts {K : ℕ} (T : FlatCutTree d) (f : T.Leaf → FlatCutTree d)
    (e : Fin K → Fin d) (ss : List (CompactFlatSplit K)) (δ : ℝ)
    (hT : T.UsesMixedCuts e ss δ) (hf : ∀ i,(f i).UsesMixedCuts e ss δ) :
    (T.bind f).UsesMixedCuts e ss δ := by
  induction T with
  | leaf => exact hf ()
  | branch a high low ihh ihl =>
    exact ⟨hT.1,ihh _ hT.2.1 (fun i => hf (.inl i)),
      ihl _ hT.2.2 (fun i => hf (.inr i))⟩

def pathTree : List (FlatPathCut d) → FlatCutTree d
  | [] => .leaf
  | a::as => if a.high then .branch a (pathTree as) .leaf
      else .branch a .leaf (pathTree as)

theorem pathTree_has_leaf (cuts : List (FlatPathCut d)) :
    ∃ j : (pathTree cuts).Leaf,(pathTree cuts).leafCuts j=cuts := by
  induction cuts with
  | nil => exact ⟨(),rfl⟩
  | cons a cuts ih =>
    obtain ⟨j,hj⟩ := ih
    rcases a with ⟨level,width,hwidth,x,hx,high⟩
    cases high
    · refine ⟨Sum.inr j,?_⟩
      simp [pathTree,leafCuts,hj]
    · refine ⟨Sum.inl j,?_⟩
      simp [pathTree,leafCuts,hj]

theorem pathTree_usesMixedCuts {K : ℕ} (cuts : List (FlatPathCut d))
    (e : Fin K → Fin d) (ss : List (CompactFlatSplit K)) (δ : ℝ)
    (hc : ∀ a∈cuts,IsMixedFlatCut e ss δ a.level a.width a.coordinateFn) :
    (pathTree cuts).UsesMixedCuts e ss δ := by
  induction cuts with
  | nil => trivial
  | cons a cuts ih =>
    have ha := hc a List.mem_cons_self
    have hs := ih (fun b hb => hc b (List.mem_cons_of_mem _ hb))
    cases hh : a.high <;> simp only [pathTree,hh,ite_true,Bool.false_eq_true,ite_false,
      UsesMixedCuts]
    · exact ⟨ha,trivial,hs⟩
    · exact ⟨ha,hs,trivial⟩

end FlatCutTree
end HighDimPolya

end
end

/-! ## The original primary path on the original ambient coordinates

Every original cut, auxiliary column and inclusive free count survives.
The selected output is the previously defined primary main weight.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def FlatPathCut.UsesCoordinate {d : ℕ} (a : FlatPathCut d) (δ : ℝ) : Prop :=
  a.width=δ ∧ ∃ i : Fin d,∃ ε : Bool,
    a.coordinateFn=fun ξ => flatRotationCoordinateSign ε*ξ i

lemma coordinateFlatPathCut_usesCoordinate {d : ℕ} (i : Fin d)
    (σ b δ : ℝ) (hδ : 0<δ) (high : Bool) (hσ : σ=1 ∨ σ=-1) :
    (coordinateFlatPathCut i σ b δ hδ high).UsesCoordinate δ := by
  refine ⟨rfl,?_⟩
  rcases hσ with rfl | rfl
  · exact ⟨i,true,rfl⟩
  · exact ⟨i,false,rfl⟩

lemma primaryPreviousCuts_usesCoordinate (J : ℕ) (ρ : ℝ) (hρ : 0<ρ) :
    ∀ a∈primaryPreviousCuts J ρ hρ,a.UsesCoordinate (ρ/8) := by
  intro a ha
  obtain ⟨as,has,ha⟩ := List.mem_flatten.mp ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp has
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · exact coordinateFlatPathCut_usesCoordinate _ _ _ _ _ _ (Or.inl rfl)
  · exact coordinateFlatPathCut_usesCoordinate _ _ _ _ _ _ (Or.inr rfl)

lemma primaryActiveCuts_usesCoordinate (J m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ)
    (hσ : σ=1 ∨ σ=-1) :
    ∀ a∈primaryActiveCuts J m ρ σ hρ,a.UsesCoordinate (ρ/8) := by
  intro a ha
  obtain ⟨as,has,ha⟩ := List.mem_flatten.mp ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp has
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  all_goals exact coordinateFlatPathCut_usesCoordinate _ _ _ _ _ _ hσ

theorem primaryMainCuts_usesCoordinate (J m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ)
    (hσ : σ=1 ∨ σ=-1) :
    ∀ a∈primaryMainCuts J m ρ σ hρ,a.UsesCoordinate (ρ/8) := by
  intro a ha
  simp only [primaryMainCuts,List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · exact primaryPreviousCuts_usesCoordinate J ρ hρ a ha
  · by_cases hs : σ=1
    · simp [hs] at ha
    · simp only [ite_eq_right hs,List.mem_singleton] at ha
      subst a
      exact coordinateFlatPathCut_usesCoordinate _ _ _ _ _ _ (Or.inl rfl)
  · exact primaryActiveCuts_usesCoordinate J m ρ σ hρ hσ a ha
  · simp only [List.mem_singleton] at ha
    subst a
    exact coordinateFlatPathCut_usesCoordinate _ _ _ _ _ _ hσ

def FlatPathCut.primaryPullback {d J : ℕ} (a : FlatPathCut (J+1))
    (g : Fin (J+1) → Fin d) : FlatPathCut d where
  level := a.level
  width := a.width
  width_pos := a.width_pos
  coordinateFn := fun ξ => a.coordinateFn (primaryBandCoordinates g ξ)
  coordinate_measurable := a.coordinate_measurable.comp (continuous_primaryBandCoordinates g).measurable
  high := a.high

lemma FlatPathCut.primaryPullback_factor {d J : ℕ} (a : FlatPathCut (J+1))
    (g : Fin (J+1) → Fin d) (ξ : Ambient d) :
    (a.primaryPullback g).factor ξ=a.factor (primaryBandCoordinates g ξ) := rfl

lemma FlatPathCut.primaryPullback_usesCoordinate {d J : ℕ} (a : FlatPathCut (J+1))
    (g : Fin (J+1) → Fin d) (δ : ℝ) (ha : a.UsesCoordinate δ) :
    (a.primaryPullback g).UsesCoordinate δ := by
  rcases ha with ⟨hw,i,ε,hx⟩
  refine ⟨hw,g i,ε,?_⟩
  funext ξ
  change a.coordinateFn (primaryBandCoordinates g ξ)=_
  rw [hx]
  rfl

def primaryAmbientFlatPath {d J : ℕ} (g : Fin (J+1) → Fin d)
    (m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ) : FlatSplitPath d :=
  FlatSplitPath.fromCuts ((primaryMainCuts J m ρ σ hρ).map fun a => a.primaryPullback g)

theorem primaryAmbientFlatPath_weight {d J : ℕ} (g : Fin (J+1) → Fin d)
    (m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ) (ξ : Ambient d) :
    (primaryAmbientFlatPath g m ρ σ hρ).weight ξ=primaryBandMainWeight g m ρ σ ξ := by
  unfold primaryAmbientFlatPath
  rw [FlatSplitPath.fromCuts_weight]
  simp only [List.map_map]
  exact (FlatSplitPath.fromCuts_weight (primaryMainCuts J m ρ σ hρ)
    (primaryBandCoordinates g ξ)).symm.trans
      (primaryMainFlatPath_weight J m ρ σ hρ (primaryBandCoordinates g ξ))

theorem primaryAmbientFlatPath_length_le {d J : ℕ} (g : Fin (J+1) → Fin d)
    (m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ) :
    (primaryAmbientFlatPath g m ρ σ hρ).length ≤ 2*J+2*m+4 := by
  unfold primaryAmbientFlatPath FlatSplitPath.fromCuts
  rw [FlatSplitPath.run_length]
  simpa only [FlatSplitPath.initial,zero_add,List.length_map] using primaryMainCuts_length_le J m ρ σ hρ

theorem primaryAmbientFlatPath_usesCoordinateSplits {d J : ℕ}
    (g : Fin (J+1) → Fin d) (m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ) (hσ : σ=1 ∨ σ=-1) :
    (primaryAmbientFlatPath g m ρ σ hρ).program.UsesCoordinateSplits (ρ/8) := by
  apply FlatSplitPath.fromCuts_usesCoordinateSplits
  intro a ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  exact s.primaryPullback_usesCoordinate g (ρ/8)
    (primaryMainCuts_usesCoordinate J m ρ σ hρ hσ s hs)

theorem primaryAmbientFlatPath_inclusive_count {d J : ℕ}
    (g : Fin (J+1) → Fin d) (m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ)
    (ξ : Ambient d) (q E : ℝ) :
    (∑ i,if E≤q*(primaryAmbientFlatPath g m ρ σ hρ).system.input ξ i^2 then 1 else 0 : ℕ)=
      ∑ i,if E≤q*(primaryAmbientFlatPath g m ρ σ hρ).system.output ξ i^2 then 1 else 0 :=
  (primaryAmbientFlatPath g m ρ σ hρ).system.inclusive_count ξ q E

end HighDimPolya

end
end

/-! ## The common primary tree of signed rays and paired cuts

Each separated ray has all main bands, buffers and its terminal tail.
The two signed low branches pass to the next coordinate. Thus the
construction has one terminal center and retains every auxiliary input
of its evaluated program.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primaryTreeCut {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (k : ℕ) (upper high : Bool) : FlatPathCut d :=
  coordinateFlatPathCut i σ (3/40+(k:ℝ)+(if upper then ρ else -ρ)) (ρ/8)
    (by positivity) high

@[simp] lemma primaryTreeCut_with_high {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (k : ℕ) (upper high high' : Bool) :
    {primaryTreeCut i σ ρ hρ k upper high with high := high'}=
      primaryTreeCut i σ ρ hρ k upper high' := rfl

def primaryTreeHighCuts {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (start count : ℕ) : List (FlatPathCut d) :=
  (List.ofFn fun k : Fin count =>
    [primaryTreeCut i σ ρ hρ (start+k.val) false true,
      primaryTreeCut i σ ρ hρ (start+k.val) true true]).flatten

lemma primaryTreeHighCuts_succ {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (start count : ℕ) :
    primaryTreeHighCuts i σ ρ hρ start (count+1)=
      [primaryTreeCut i σ ρ hρ start false true,primaryTreeCut i σ ρ hρ start true true]++
        primaryTreeHighCuts i σ ρ hρ (start+1) count := by
  unfold primaryTreeHighCuts
  rw [List.ofFn_succ,List.flatten_cons]
  simp [Nat.add_left_comm,Nat.add_comm]

def primaryRayBandsTree {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ) :
    ℕ → ℕ → FlatCutTree d
  | _,0 => .leaf
  | start,count+1 =>
      .branch (primaryTreeCut i σ ρ hρ (start+1) false true)
        (.branch (primaryTreeCut i σ ρ hρ (start+1) true true)
          (primaryRayBandsTree i σ ρ hρ (start+1) count) .leaf) .leaf

def primaryRayEntryTree {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (count : ℕ) (next : FlatCutTree d) : FlatCutTree d :=
  .branch (primaryTreeCut i σ ρ hρ 0 false true)
    (.branch (primaryTreeCut i σ ρ hρ 0 true true)
      (primaryRayBandsTree i σ ρ hρ 0 count) .leaf) next

def primaryGlobalFlatTree {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) : FlatCutTree d :=
  coords.foldr (fun i next =>
    primaryRayEntryTree i 1 ρ hρ count (primaryRayEntryTree i (-1) ρ hρ count next)) .leaf

def primaryTreePreviousCuts {d : ℕ} (coords : List (Fin d)) (ρ : ℝ) (hρ : 0<ρ) :=
  (coords.map fun i =>
    [primaryTreeCut i 1 ρ hρ 0 false false,primaryTreeCut i (-1) ρ hρ 0 false false]).flatten

def FlatCutTree.HasLeafCuts {d : ℕ} (T : FlatCutTree d) (cuts : List (FlatPathCut d)) :=
  ∃ j : T.Leaf,T.leafCuts j=cuts

theorem primaryRayBandsTree_has_main {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (start count m : ℕ) (hm : m<count) :
    (primaryRayBandsTree i σ ρ hρ start count).HasLeafCuts
      (primaryTreeHighCuts i σ ρ hρ (start+1) m++
        [primaryTreeCut i σ ρ hρ (start+m+1) false false]) := by
  induction count generalizing start m with
  | zero => omega
  | succ count ih =>
    cases m with
    | zero =>
      refine ⟨Sum.inr (),?_⟩
      simp [primaryRayBandsTree,FlatCutTree.leafCuts,primaryTreeHighCuts]
    | succ m =>
      obtain ⟨j,hj⟩ := ih (start+1) m (by omega)
      refine ⟨Sum.inl (Sum.inl j),?_⟩
      simp only [primaryRayBandsTree,FlatCutTree.leafCuts,hj]
      rw [primaryTreeHighCuts_succ]
      simp [Nat.add_left_comm,Nat.add_comm]

theorem primaryRayEntryTree_has_main {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (count m : ℕ) (hm : m<count) (next : FlatCutTree d) :
    (primaryRayEntryTree i σ ρ hρ count next).HasLeafCuts
      (primaryTreeHighCuts i σ ρ hρ 0 (m+1)++
        [primaryTreeCut i σ ρ hρ (m+1) false false]) := by
  obtain ⟨j,hj⟩ := primaryRayBandsTree_has_main i σ ρ hρ 0 count m hm
  refine ⟨Sum.inl (Sum.inl j),?_⟩
  simp only [primaryRayEntryTree,FlatCutTree.leafCuts,hj]
  rw [primaryTreeHighCuts_succ]
  simp

theorem primaryGlobalFlatTree_has_main {d : ℕ} (pre suffix : List (Fin d))
    (i : Fin d) (count m : ℕ) (hm : m<count) (ρ σ : ℝ) (hρ : 0<ρ)
    (hσ : σ=1 ∨ σ=-1) :
    (primaryGlobalFlatTree (pre++i::suffix) count ρ hρ).HasLeafCuts
      (primaryTreePreviousCuts pre ρ hρ++
        (if σ=1 then [] else [primaryTreeCut i 1 ρ hρ 0 false false])++
        primaryTreeHighCuts i σ ρ hρ 0 (m+1)++
        [primaryTreeCut i σ ρ hρ (m+1) false false]) := by
  induction pre with
  | nil =>
    rcases hσ with rfl | rfl
    · simpa [primaryGlobalFlatTree,primaryTreePreviousCuts] using
        primaryRayEntryTree_has_main i 1 ρ hρ count m hm
          (primaryRayEntryTree i (-1) ρ hρ count (primaryGlobalFlatTree suffix count ρ hρ))
    · obtain ⟨j,hj⟩ := primaryRayEntryTree_has_main i (-1) ρ hρ count m hm
        (primaryGlobalFlatTree suffix count ρ hρ)
      refine ⟨Sum.inr j,?_⟩
      change {primaryTreeCut i 1 ρ hρ 0 false true with high := false}::
        (primaryRayEntryTree i (-1) ρ hρ count (primaryGlobalFlatTree suffix count ρ hρ)).leafCuts j=_
      rw [hj]
      norm_num [primaryTreePreviousCuts]
  | cons a pre ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨Sum.inr (Sum.inr j),?_⟩
    change {primaryTreeCut a 1 ρ hρ 0 false true with high := false}::
      {primaryTreeCut a (-1) ρ hρ 0 false true with high := false}::
        (primaryGlobalFlatTree (pre++i::suffix) count ρ hρ).leafCuts j=_
    rw [hj]
    simp [primaryTreePreviousCuts,List.append_assoc]

lemma primaryTreeHighCuts_product {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (count : ℕ) (ξ : Ambient d) :
    ((primaryTreeHighCuts i σ ρ hρ 0 count).map fun a => a.factor ξ).prod=
      ∏ k ∈ Finset.range count,primaryRayHigh ρ k (σ*ξ i) := by
  simp only [primaryTreeHighCuts,List.map_flatten,List.map_ofFn,List.prod_flatten,
    List.prod_ofFn,Function.comp_apply,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    FlatPathCut.factor,primaryTreeCut,coordinateFlatPathCut,ite_true,Bool.false_eq_true,ite_false,
    zero_add,mul_one]
  convert Fin.prod_univ_eq_prod_range (fun k => primaryRayHigh ρ k (σ*ξ i)) count using 1
  simp [primaryRayHigh,sub_eq_add_neg]

theorem primaryGlobalFlatTree_has_primary_weight {d J : ℕ} (g : Fin (J+1) → Fin d)
    (suffix : List (Fin d)) (count m : ℕ) (hm : m<count) (ρ σ : ℝ) (hρ : 0<ρ)
    (hσ : σ=1 ∨ σ=-1) :
    let T := primaryGlobalFlatTree
      ((List.ofFn fun i : Fin J => g i.castSucc)++g (Fin.last J)::suffix) count ρ hρ
    ∃ j : T.Leaf,
      T.fromOne.program.rowDepth (T.fromOne.leaves j)≤2*J+2*m+4 ∧
      ∀ ξ,T.fromOne.program.evaluate.output ξ (T.fromOne.leaves j)=
        primaryBandMainWeight g m ρ σ ξ := by
  dsimp only
  obtain ⟨j,hj⟩ := primaryGlobalFlatTree_has_main
    (List.ofFn fun i : Fin J => g i.castSucc) suffix (g (Fin.last J)) count m hm ρ σ hρ hσ
  refine ⟨j,?_,?_⟩
  · rw [FlatCutTree.fromOne_leaf_depth,hj]
    simp only [List.length_append,primaryTreePreviousCuts,List.map_ofFn,List.length_flatten,
      List.map_ofFn,List.sum_ofFn,primaryTreeHighCuts]
    by_cases hs : σ=1 <;> simp [hs] <;> omega
  · intro ξ
    rw [FlatCutTree.fromOne_leaf_weight,hj]
    simp only [List.map_append,List.prod_append,primaryTreeHighCuts_product]
    by_cases hs : σ=1 <;>
      simp [hs,primaryTreePreviousCuts,List.map_ofFn,List.map_flatten,List.prod_flatten,
      List.prod_ofFn,FlatPathCut.factor,primaryTreeCut,coordinateFlatPathCut,
      primaryBandMainWeight,primaryMainWeight,primaryPreviousWeight,primaryRayLow,
      primaryBandCoordinates,sub_eq_add_neg,mul_assoc]

lemma primaryTreeCut_mixed {d K : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (hσ : σ=1 ∨ σ=-1) (k : ℕ) (upper high : Bool) (e : Fin K → Fin d)
    (ss : List (CompactFlatSplit K)) :
    IsMixedFlatCut e ss (ρ/8) (primaryTreeCut i σ ρ hρ k upper high).level
      (primaryTreeCut i σ ρ hρ k upper high).width
      (primaryTreeCut i σ ρ hρ k upper high).coordinateFn :=
  Or.inl (coordinateFlatPathCut_usesCoordinate i σ _ _ _ high hσ)

theorem primaryRayBandsTree_mixed {d K : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (hσ : σ=1 ∨ σ=-1) (start count : ℕ) (e : Fin K → Fin d)
    (ss : List (CompactFlatSplit K)) :
    (primaryRayBandsTree i σ ρ hρ start count).UsesMixedCuts e ss (ρ/8) := by
  induction count generalizing start with
  | zero => trivial
  | succ count ih =>
    exact ⟨primaryTreeCut_mixed _ _ _ _ hσ _ _ _ e ss,
      ⟨primaryTreeCut_mixed _ _ _ _ hσ _ _ _ e ss,ih _,trivial⟩,trivial⟩

theorem primaryRayEntryTree_mixed {d K : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (hσ : σ=1 ∨ σ=-1) (count : ℕ) (next : FlatCutTree d) (e : Fin K → Fin d)
    (ss : List (CompactFlatSplit K)) (hnext : next.UsesMixedCuts e ss (ρ/8)) :
    (primaryRayEntryTree i σ ρ hρ count next).UsesMixedCuts e ss (ρ/8) :=
  ⟨primaryTreeCut_mixed _ _ _ _ hσ _ _ _ e ss,
    ⟨primaryTreeCut_mixed _ _ _ _ hσ _ _ _ e ss,
      primaryRayBandsTree_mixed i σ ρ hρ hσ 0 count e ss,trivial⟩,hnext⟩

theorem primaryGlobalFlatTree_mixed {d K : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (CompactFlatSplit K)) :
    (primaryGlobalFlatTree coords count ρ hρ).UsesMixedCuts e ss (ρ/8) := by
  induction coords with
  | nil => trivial
  | cons i coords ih =>
    exact primaryRayEntryTree_mixed i 1 ρ hρ (Or.inl rfl) count _ e ss
      (primaryRayEntryTree_mixed i (-1) ρ hρ (Or.inr rfl) count _ e ss ih)

def primaryRefinedGlobalTree {d K : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d)
    (cuts : (primaryGlobalFlatTree coords count ρ hρ).Leaf →
      List (CompactFlatSplit K × Bool)) : FlatCutTree d :=
  (primaryGlobalFlatTree coords count ρ hρ).bind
    (fun i => FlatCutTree.pathTree ((cuts i).map fun s => s.1.pathCut e s.2))

theorem primaryRefinedGlobalTree_mixed {d K : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (CompactFlatSplit K))
    (cuts : (primaryGlobalFlatTree coords count ρ hρ).Leaf →
      List (CompactFlatSplit K × Bool)) (hc : ∀ i,∀ s∈cuts i,s.1∈ss) :
    (primaryRefinedGlobalTree coords count ρ hρ e cuts).UsesMixedCuts e ss (ρ/8) := by
  apply FlatCutTree.bind_usesMixedCuts _ _ e ss (ρ/8)
    (primaryGlobalFlatTree_mixed coords count ρ hρ e ss)
  intro i
  apply FlatCutTree.pathTree_usesMixedCuts
  intro a ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  exact Or.inr ⟨s.1,hc i s hs,rfl,rfl,rfl⟩

theorem primaryRefinedGlobalTree_has_primary_weight {d K J : ℕ}
    (g : Fin (J+1) → Fin d) (suffix : List (Fin d)) (count m : ℕ) (hm : m<count)
    (ρ σ : ℝ) (hρ : 0<ρ) (hσ : σ=1 ∨ σ=-1) (e : Fin K → Fin d)
    (cuts : (primaryGlobalFlatTree
      ((List.ofFn fun i : Fin J => g i.castSucc)++g (Fin.last J)::suffix) count ρ hρ).Leaf →
        List (CompactFlatSplit K × Bool)) :
    let T := primaryGlobalFlatTree
      ((List.ofFn fun i : Fin J => g i.castSucc)++g (Fin.last J)::suffix) count ρ hρ
    let U := primaryRefinedGlobalTree
      ((List.ofFn fun i : Fin J => g i.castSucc)++g (Fin.last J)::suffix) count ρ hρ e cuts
    ∃ k : T.Leaf,∃ j : U.Leaf,
      U.fromOne.program.rowDepth (U.fromOne.leaves j)≤2*J+2*m+4+(cuts k).length ∧
      ∀ ξ,U.fromOne.program.evaluate.output ξ (U.fromOne.leaves j)=
        primaryBandMainWeight g m ρ σ ξ*
          ((cuts k).map fun s =>
            if s.2 then flatSplitHigh s.1.level s.1.width (s.1.mask (selectedCoordinates e ξ))
              else flatSplitLow s.1.level s.1.width (s.1.mask (selectedCoordinates e ξ))).prod := by
  let T := primaryGlobalFlatTree
    ((List.ofFn fun i : Fin J => g i.castSucc)++g (Fin.last J)::suffix) count ρ hρ
  let f := fun k : T.Leaf => FlatCutTree.pathTree ((cuts k).map fun s => s.1.pathCut e s.2)
  obtain ⟨k,hdepth,hweight⟩ :=
    primaryGlobalFlatTree_has_primary_weight g suffix count m hm ρ σ hρ hσ
  obtain ⟨j,hj⟩ := FlatCutTree.pathTree_has_leaf ((cuts k).map fun s => s.1.pathCut e s.2)
  refine ⟨k,T.bindLeaf f k j,?_,?_⟩
  · change (T.bind f).fromOne.program.rowDepth ((T.bind f).fromOne.leaves (T.bindLeaf f k j))≤_
    rw [FlatCutTree.fromOne_leaf_depth,FlatCutTree.bindLeaf_cuts,hj,List.length_append,
      List.length_map]
    have hd := hdepth
    rw [FlatCutTree.fromOne_leaf_depth] at hd
    exact Nat.add_le_add_right hd _
  · intro ξ
    change (T.bind f).fromOne.program.evaluate.output ξ
      ((T.bind f).fromOne.leaves (T.bindLeaf f k j))=_
    rw [FlatCutTree.fromOne_leaf_weight,FlatCutTree.bindLeaf_cuts,hj,List.map_append,
      List.prod_append,← T.fromOne_leaf_weight k ξ,hweight]
    congr 1
    rw [List.map_map]
    rfl

end HighDimPolya

end
end

/-! ## Every output and every overlap input of a finite cut tree

Leaves enumerate all output rows of `fromOne`, not a selected subsystem.
Internal nodes enumerate precisely the appended overlap inputs. Their
weights are computed in the original evaluated program.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.FlatCutTree
open MeasureTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {d : ℕ}

instance leafFintype : (T : FlatCutTree d) → Fintype T.Leaf
  | .leaf => inferInstanceAs (Fintype Unit)
  | .branch _ high low => by
      letI := leafFintype high
      letI := leafFintype low
      exact inferInstanceAs (Fintype (Sum high.Leaf low.Leaf))

theorem leaf_card (T : FlatCutTree d) : Fintype.card T.Leaf=T.splitCount+1 := by
  induction T with
  | leaf => simp [Leaf,splitCount]
  | branch a high low ihh ihl =>
    change Fintype.card (Sum high.Leaf low.Leaf)=_
    rw [Fintype.card_sum,ihh,ihl]
    simp [splitCount]
    omega

theorem fromOne_leaves_bijective (T : FlatCutTree d) :
    Function.Bijective T.fromOne.leaves := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨T.run_leaves_injective .initial (),?_⟩
  rw [leaf_card,flatPartitionIndex_card]
  have h := T.run_length .initial ()
  change (T.run .initial ()).length=0+T.splitCount at h
  change T.splitCount+1=(T.run .initial ()).length+1
  omega

def outputEquiv (T : FlatCutTree d) : T.Leaf ≃ FlatPartitionIndex T.fromOne.length :=
  Equiv.ofBijective T.fromOne.leaves T.fromOne_leaves_bijective

theorem fromOne_output_sum (T : FlatCutTree d) {A : Type*} [AddCommMonoid A]
    (f : FlatPartitionIndex T.fromOne.length → A) :
    (∑ j : T.Leaf,f (T.fromOne.leaves j))=∑ i,f i :=
  T.outputEquiv.sum_comp f

def Node : FlatCutTree d → Type
  | .leaf => Empty
  | .branch _ high low => Sum Unit (Sum high.Node low.Node)

instance nodeFintype : (T : FlatCutTree d) → Fintype T.Node
  | .leaf => inferInstanceAs (Fintype Empty)
  | .branch _ high low => by
      letI := nodeFintype high
      letI := nodeFintype low
      exact inferInstanceAs (Fintype (Sum Unit (Sum high.Node low.Node)))

theorem node_card (T : FlatCutTree d) : Fintype.card T.Node=T.splitCount := by
  induction T with
  | leaf => simp [Node,splitCount]
  | branch a high low ihh ihl =>
    change Fintype.card (Sum Unit (Sum high.Node low.Node))=_
    rw [Fintype.card_sum,Fintype.card_sum,ihh,ihl]
    simp [splitCount]
    omega

def nodeCuts : (T : FlatCutTree d) → T.Node → List (FlatPathCut d)
  | .branch _ _ _,.inl _ => []
  | .branch a high _,.inr (.inl i) => {a with high := true}::high.nodeCuts i
  | .branch a _ low,.inr (.inr i) => {a with high := false}::low.nodeCuts i

def nodeCut : (T : FlatCutTree d) → T.Node → FlatPathCut d
  | .branch a _ _,.inl _ => a
  | .branch _ high _,.inr (.inl i) => high.nodeCut i
  | .branch _ _ low,.inr (.inr i) => low.nodeCut i

def runInput : (T : FlatCutTree d) → {N : ℕ} →
    (p : FlatSplitProgram d N) → (k : FlatPartitionIndex N) →
      T.Node → FlatPartitionIndex (T.run p k).length
  | .branch a high low,_,p,k,i =>
      let ps := p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable
      let ph := high.run ps (some k)
      let pl := low.run ph.program (ph.embed none)
      match i with
      | .inl _ => pl.embed (ph.embed none)
      | .inr (.inl i) => pl.embed (high.runInput ps (some k) i)
      | .inr (.inr i) => low.runInput ph.program (ph.embed none) i

theorem run_input_old (T : FlatCutTree d) {N : ℕ}
    (p : FlatSplitProgram d N) (k i : FlatPartitionIndex N) (ξ : Ambient d) :
    (T.run p k).program.evaluate.input ξ ((T.run p k).embed i)=p.evaluate.input ξ i := by
  induction T generalizing N with
  | leaf => rfl
  | branch a high low ihh ihl =>
    rw [run]
    rw [ihl,ihh]
    rfl

theorem runInput_ne_old (T : FlatCutTree d) {N : ℕ}
    (p : FlatSplitProgram d N) (k i : FlatPartitionIndex N) (j : T.Node) :
    T.runInput p k j≠(T.run p k).embed i := by
  induction T generalizing N with
  | leaf => exact j.elim
  | branch a high low ihh ihl =>
    let ps := p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable
    let ph := high.run ps (some k)
    let pl := low.run ph.program (ph.embed none)
    rcases j with _ | (j | j)
    · change pl.embed (ph.embed none)≠pl.embed (ph.embed (some i))
      exact (low.run_embed_injective _ _).ne ((high.run_embed_injective _ _).ne (by simp))
    · change pl.embed (high.runInput ps (some k) j)≠pl.embed (ph.embed (some i))
      exact (low.run_embed_injective _ _).ne (ihh ps (some k) (some i) j)
    · exact ihl ph.program (ph.embed none) (ph.embed (some i)) j

theorem runInput_injective (T : FlatCutTree d) {N : ℕ}
    (p : FlatSplitProgram d N) (k : FlatPartitionIndex N) :
    Function.Injective (T.runInput p k) := by
  induction T generalizing N with
  | leaf => intro i; exact i.elim
  | branch a high low ihh ihl =>
    let ps := p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable
    let ph := high.run ps (some k)
    let pl := low.run ph.program (ph.embed none)
    intro i j hij
    rcases i with i | (i | i) <;> rcases j with j | (j | j)
    · cases i; cases j; rfl
    · exact False.elim (high.runInput_ne_old ps (some k) none j
        ((low.run_embed_injective _ _) hij).symm)
    · exact False.elim (low.runInput_ne_old ph.program (ph.embed none) (ph.embed none) j hij.symm)
    · exact False.elim (high.runInput_ne_old ps (some k) none i
        ((low.run_embed_injective _ _) hij))
    · exact congrArg (fun x => Sum.inr (Sum.inl x))
        ((ihh ps (some k)) ((low.run_embed_injective _ _) hij))
    · exact False.elim (low.runInput_ne_old ph.program (ph.embed none)
        (high.runInput ps (some k) i) j hij.symm)
    · exact False.elim (low.runInput_ne_old ph.program (ph.embed none) (ph.embed none) i hij)
    · exact False.elim (low.runInput_ne_old ph.program (ph.embed none)
        (high.runInput ps (some k) j) i hij)
    · exact congrArg (fun x => Sum.inr (Sum.inr x)) ((ihl _ _) hij)

def inputMap (T : FlatCutTree d) {N : ℕ}
    (p : FlatSplitProgram d N) (k : FlatPartitionIndex N) :
    Sum (FlatPartitionIndex N) T.Node → FlatPartitionIndex (T.run p k).length :=
  Sum.elim (T.run p k).embed (T.runInput p k)

theorem inputMap_bijective (T : FlatCutTree d) {N : ℕ}
    (p : FlatSplitProgram d N) (k : FlatPartitionIndex N) :
    Function.Bijective (T.inputMap p k) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (T.run_embed_injective p k hij)
      | inr j => exact False.elim (T.runInput_ne_old p k i j hij.symm)
    | inr i =>
      cases j with
      | inl j => exact False.elim (T.runInput_ne_old p k j i hij)
      | inr j => exact congrArg Sum.inr (T.runInput_injective p k hij)
  · rw [Fintype.card_sum,flatPartitionIndex_card,node_card,flatPartitionIndex_card,run_length]
    omega

def inputEquiv (T : FlatCutTree d) {N : ℕ} (p : FlatSplitProgram d N)
    (k : FlatPartitionIndex N) :
    Sum (FlatPartitionIndex N) T.Node ≃ FlatPartitionIndex (T.run p k).length :=
  Equiv.ofBijective (T.inputMap p k) (T.inputMap_bijective p k)

theorem runInput_weight (T : FlatCutTree d) {N : ℕ}
    (p : FlatSplitProgram d N) (k : FlatPartitionIndex N) (j : T.Node) (ξ : Ambient d) :
    (T.run p k).program.evaluate.input ξ (T.runInput p k j)=
      p.evaluate.output ξ k*((T.nodeCuts j).map fun a => a.factor ξ).prod*
        flatSplitHigh (T.nodeCut j).level (T.nodeCut j).width ((T.nodeCut j).coordinateFn ξ)*
        flatSplitLow (T.nodeCut j).level (T.nodeCut j).width ((T.nodeCut j).coordinateFn ξ) := by
  induction T generalizing N with
  | leaf => exact j.elim
  | branch a high low ihh ihl =>
    let ps := p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable
    let ph := high.run ps (some k)
    let pl := low.run ph.program (ph.embed none)
    rcases j with _ | (j | j)
    · change pl.program.evaluate.input ξ (pl.embed (ph.embed none))=_
      rw [low.run_input_old,high.run_input_old]
      simp [ps,FlatSplitProgram.evaluate,FlatPartitionSystem.split,appendWeights,nodeCuts,nodeCut]
    · change pl.program.evaluate.input ξ (pl.embed (high.runInput ps (some k) j))=_
      rw [low.run_input_old,ihh]
      simp [ps,FlatSplitProgram.evaluate,FlatPartitionSystem.split,splitOutputWeights,
        nodeCuts,nodeCut,FlatPathCut.factor,mul_assoc]
    · change pl.program.evaluate.input ξ (low.runInput ph.program (ph.embed none) j)=_
      rw [ihl,(high.run_other ps (some k) none (by simp)).2]
      simp [ps,FlatSplitProgram.evaluate,FlatPartitionSystem.split,splitOutputWeights,
        nodeCuts,nodeCut,FlatPathCut.factor,mul_assoc]

theorem fromOne_input_sum (T : FlatCutTree d) {A : Type*} [AddCommMonoid A]
    (f : FlatPartitionIndex T.fromOne.length → A) :
    (∑ i,f i)=f (T.fromOne.embed ())+
      ∑ j : T.Node,f (T.runInput .initial () j) := by
  dsimp only [fromOne] at f ⊢
  rw [← (T.inputEquiv .initial ()).sum_comp f,Fintype.sum_sum_type]
  simp [inputEquiv,Equiv.ofBijective,inputMap,FlatPartitionIndex]

end HighDimPolya.FlatCutTree

end
end
