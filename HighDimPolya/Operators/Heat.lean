/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Operators.Fourier
import Mathlib.Tactic

/-! # Heat content and Fourier intensity -/

/-! ## Bounded multipliers on L² and the Fourier-domain projection -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

variable {X : Type*} [MeasurableSpace X]

/-- Multiplication by an actual essentially bounded measurable function. -/
def boundedMultiplier (μ : Measure X) (h : Lp ℂ ⊤ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ({ toFun := fun u => h • u
     map_add' := fun u v => Lp.add_smul h u v
     map_smul' := fun c u => by
       change h • (c • u) = c • (h • u)
       exact (Lp.smul_comm c h u).symm } : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).mkContinuous ‖h‖
       (fun u => Lp.norm_smul_le h u)

lemma boundedMultiplier_coeFn (μ : Measure X) (h : Lp ℂ ⊤ μ) (u : Lp ℂ 2 μ) :
    (boundedMultiplier μ h u : X → ℂ) =ᵐ[μ] fun x => h x * u x := by
  exact Lp.coeFn_lpSMul h u

lemma boundedMultiplier_add (μ : Measure X) (h l : Lp ℂ ⊤ μ) :
    boundedMultiplier μ (h+l) = boundedMultiplier μ h + boundedMultiplier μ l := by
  apply ContinuousLinearMap.ext
  intro u
  change ((h+l) • u : Lp ℂ 2 μ) = h • u + l • u
  exact Lp.smul_add (r := 2) h l u

/-- Fourier isometric inclusion of actual domain functions, via zero extension. -/
def domainFourierIsometry {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) :
    ComplexDomainL2 Ω →ₗᵢ[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (angularFourierL2 d).comp (zeroExtendL2 hs)

/-- The orthogonal projection on the Fourier image of domain `L²`. -/
def domainFourierProjection {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (domainFourierIsometry hs).toContinuousLinearMap.comp (adjoint (domainFourierIsometry hs).toContinuousLinearMap)

lemma domainFourierProjection_idempotent {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) :
    (domainFourierProjection hs).comp (domainFourierProjection hs) = domainFourierProjection hs := by
  let U := (domainFourierIsometry hs).toContinuousLinearMap
  have hU := (isometry_iff_adjoint_comp_self U).mp (domainFourierIsometry hs).isometry
  change (U.comp (adjoint U)).comp (U.comp (adjoint U)) = U.comp (adjoint U)
  rw [comp_assoc, ← comp_assoc (adjoint U), hU]
  rfl

lemma domainFourierProjection_isSelfAdjoint {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) :
    IsSelfAdjoint (domainFourierProjection hs) :=
  (isPositive_self_comp_adjoint _).isSelfAdjoint

/-- The bounded multiplier compressed to actual domain `L²`. -/
def domainMultiplierCompression {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) : ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  (adjoint (domainFourierIsometry hs).toContinuousLinearMap).comp
    ((boundedMultiplier (angularFrequencyMeasure d) h).comp (domainFourierIsometry hs).toContinuousLinearMap)

/-- The square-root factor construction equals the compression of the
same bounded positive multiplier. This is an operator equality on actual `L²(Ω)`. -/
lemma positiveMultiplierCompression_eq_domainMultiplierCompression {d : ℕ}
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (a : Ambient d → ℝ) (hc : Continuous a) (ha : ∀ ξ, 0 ≤ a ξ)
    (hi : Integrable a (angularFrequencyMeasure d)) (h : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hh : (h : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (a ξ : ℂ)) :
    positiveMultiplierCompression Ω a hc ha hi = domainMultiplierCompression hs h := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [positiveMultiplierCompression, domainMultiplierCompression, comp_apply, comp_apply,
    adjoint_inner_left, adjoint_inner_left, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [positiveMultiplierFactor_fourier hs a hc ha hi u,
    positiveMultiplierFactor_fourier hs a hc ha hi v,
    boundedMultiplier_coeFn (angularFrequencyMeasure d) h (domainFourierIsometry hs u), hh]
    with ξ hfu hfv hmult haξ
  change ⟪positiveMultiplierFactor Ω a hc ha hi u ξ,
    positiveMultiplierFactor Ω a hc ha hi v ξ⟫_ℂ =
    ⟪boundedMultiplier (angularFrequencyMeasure d) h (domainFourierIsometry hs u) ξ,
      domainFourierIsometry hs v ξ⟫_ℂ
  rw [hfu, hfv, hmult, haξ]
  change ⟪(Real.sqrt (a ξ) : ℂ) * angularFourierL2 d (zeroExtendL2 hs u) ξ,
    (Real.sqrt (a ξ) : ℂ) * angularFourierL2 d (zeroExtendL2 hs v) ξ⟫_ℂ =
    ⟪(a ξ : ℂ) * angularFourierL2 d (zeroExtendL2 hs u) ξ,
      angularFourierL2 d (zeroExtendL2 hs v) ξ⟫_ℂ
  simp only [RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  have hsqrt : (Real.sqrt (a ξ) : ℂ) * (Real.sqrt (a ξ) : ℂ) = (a ξ : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (ha ξ)]
  calc _ = ((Real.sqrt (a ξ) : ℂ) * (Real.sqrt (a ξ) : ℂ)) *
        (starRingEnd ℂ) (angularFourierL2 d (zeroExtendL2 hs u) ξ) *
        angularFourierL2 d (zeroExtendL2 hs v) ξ := by ring
       _ = _ := by rw [hsqrt]

lemma boundedMultiplier_adjoint (μ : Measure X) (h : Lp ℂ ⊤ μ) :
    adjoint (boundedMultiplier μ h) = boundedMultiplier μ (star h) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_coeFn μ h v, boundedMultiplier_coeFn μ (star h) u,
    Lp.coeFn_star h] with x hv hu hh
  change ⟪boundedMultiplier μ h v x, u x⟫_ℂ = ⟪v x, boundedMultiplier μ (star h) u x⟫_ℂ
  rw [hv, hu, hh]
  change ⟪h x * v x, u x⟫_ℂ = ⟪v x, conj (h x) * u x⟫_ℂ
  simp only [RCLike.inner_apply', map_mul]
  ring

lemma boundedMultiplier_isSelfAdjoint_of_real (μ : Measure X) (h : Lp ℂ ⊤ μ)
    (hh : (star h : X → ℂ) =ᵐ[μ] h) : IsSelfAdjoint (boundedMultiplier μ h) := by
  have he : (star h : Lp ℂ ⊤ μ) = h := Lp.ext ((Lp.coeFn_star h).trans hh)
  rw [isSelfAdjoint_iff', boundedMultiplier_adjoint, he]

end HighDimPolya

end
end

/-!
## Heat-kernel normalization

The Gaussian in the main statement has total mass one with respect to actual
Euclidean Lebesgue measure, in every natural dimension.
-/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory

theorem integral_freeHeatKernel (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ v : Ambient d, freeHeatKernel d t v = 1 := by
  have h4t : 0 < 4 * t := by positivity
  have hexp (v : Ambient d) : -‖v‖ ^ 2 / (4 * t) = -(4 * t)⁻¹ * ‖v‖ ^ 2 := by ring
  have hdim : Module.finrank ℝ (Ambient d) = d := by simp [Ambient]
  unfold freeHeatKernel
  simp_rw [hexp, integral_const_mul]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.2 h4t), hdim, div_inv_eq_mul,
    show Real.pi * (4 * t) = 4 * Real.pi * t by ring, neg_div,
    Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi * t)]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne'

theorem integrable_freeHeatKernel (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (freeHeatKernel d t) :=
  Integrable.of_integral_ne_zero (by rw [integral_freeHeatKernel d ht]; exact one_ne_zero)

end HighDimPolya

end
end

/-! ## The angular Fourier representation of the free Gaussian heat kernel -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace

set_option maxHeartbeats 1000000 in
/-- The inverse angular Fourier integral of the free heat multiplier. -/
theorem angular_integral_heat_phase {d : ℕ} {t : ℝ} (ht : 0 < t) (w : Ambient d) :
    (∫ ξ : Ambient d, Complex.exp (↑(⟪w, ξ⟫_ℝ) * Complex.I) *
      (Real.exp (-t * ‖ξ‖ ^ 2) : ℂ) ∂angularFrequencyMeasure d) =
      (freeHeatKernel d t w : ℂ) := by
  have hpi : 0 < π := Real.pi_pos
  have ht4 : 0 < 4 * t := by positivity
  have hc : (2 * π) ^ d ≠ (0 : ℝ) := by positivity
  have hphase (ξ : Ambient d) : Complex.exp (↑(⟪w, ξ⟫_ℝ) * Complex.I) *
      (Real.exp (-t * ‖ξ‖ ^ 2) : ℂ) =
      Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪w, ξ⟫_ℝ : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow]
    congr 1
    ring
  simp_rw [hphase]
  rw [angularFrequencyMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)),
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add (show 0 < (t : ℂ).re from ht) Complex.I w,
    finrank_euclideanSpace_fin, Complex.I_sq]
  have harg : (-1 : ℂ) * (‖w‖ : ℂ) ^ 2 / (4 * (t : ℂ)) =
      ((-‖w‖ ^ 2 / (4 * t) : ℝ) : ℂ) := by
    push_cast
    ring
  have hcast : (π / (t : ℂ)) ^ ((d : ℂ) / 2) =
      ((π / t : ℝ) ^ ((d : ℝ) / 2) : ℝ) := by
    rw [Complex.ofReal_cpow (div_nonneg hpi.le ht.le)]
    push_cast
    rfl
  rw [harg, ← Complex.ofReal_exp, hcast, freeHeatKernel, Complex.real_smul]
  simp only [← Complex.ofReal_mul, Complex.ofReal_inj]
  have hnorm : ((2 * π : ℝ) ^ d)⁻¹ * (π / t) ^ ((d : ℝ) / 2) =
      (4 * π * t) ^ (-(d : ℝ) / 2) := by
    let p : ℝ := (d : ℝ) / 2
    have htwo : (2 : ℝ) * p = (d : ℝ) := by dsimp [p]; ring
    have hbase : 0 < (2 * π : ℝ) := by positivity
    have hpow : ((2 * π : ℝ) ^ (2 : ℕ)) ^ p = (2 * π : ℝ) ^ d := by
      rw [← Real.rpow_natCast_mul hbase.le, Nat.cast_ofNat, htwo, Real.rpow_natCast]
    change ((2 * π : ℝ) ^ d)⁻¹ * (π / t) ^ p = (4 * π * t) ^ (-(d : ℝ) / 2)
    rw [show -(d : ℝ) / 2 = -p by dsimp [p]; ring, Real.rpow_neg (by positivity),
      ← hpow, ← div_eq_inv_mul, ← Real.div_rpow (div_nonneg hpi.le ht.le) (sq_nonneg _),
      ← Real.inv_rpow (by positivity : 0 ≤ 4 * π * t)]
    congr 1
    field_simp
    norm_num
  rw [← mul_assoc, hnorm]

end HighDimPolya

end
end

/-! ## Fourier representation of the free heat content of a finite-volume set -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

/-- The angular Fourier transform of the domain indicator, in set-integral form. -/
def domainFourierIndicator {d : ℕ} (Ω : Set (Ambient d)) (ξ : Ambient d) : ℂ :=
  ∫ x in Ω, conj (planeWave ξ x)

lemma domainFourierIndicator_eq {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (ξ : Ambient d) : domainFourierIndicator Ω ξ =
      angularFourier (Ω.indicator (fun _ => (1 : ℂ))) ξ := by
  rw [domainFourierIndicator, angularFourier, ← integral_indicator hs]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change Ω.indicator (fun y => conj (planeWave ξ y)) x =
    Complex.exp (-(↑(⟪x, ξ⟫_ℝ) * Complex.I)) * Ω.indicator (fun _ => (1 : ℂ)) x
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx, indicator_of_mem hx, mul_one, planeWave_conj]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

lemma heat_phase_planeWave {d : ℕ} (ξ x y : Ambient d) :
    Complex.exp (↑(⟪x - y, ξ⟫_ℝ) * Complex.I) = planeWave ξ x * conj (planeWave ξ y) := by
  rw [planeWave_conj, planeWave, ← Complex.exp_add, inner_sub_left, Complex.ofReal_sub]
  congr 1
  ring

set_option maxHeartbeats 1400000 in
/-- The Gaussian heat content is the Fourier intensity integrated against the free heat multiplier. -/
theorem freeHeatContent_eq_angular_integral {d : ℕ} (Ω : Set (Ambient d))
    (hf : volume Ω < ⊤) {t : ℝ} (ht : 0 < t) :
    freeHeatContent Ω t = ∫ ξ, Real.exp (-t * ‖ξ‖ ^ 2) * ‖domainFourierIndicator Ω ξ‖ ^ 2
      ∂angularFrequencyMeasure d := by
  let μ : Measure (Ambient d) := volume.restrict Ω
  let ν := angularFrequencyMeasure d
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hf⟩
  let : SFinite ν := by unfold ν angularFrequencyMeasure; infer_instance
  let g (ξ : Ambient d) := Real.exp (-t * ‖ξ‖ ^ 2)
  let D := domainFourierIndicator Ω
  let F (z : Ambient d × Ambient d) (ξ : Ambient d) :=
    Complex.exp (↑(⟪z.1 - z.2, ξ⟫_ℝ) * Complex.I) * (g ξ : ℂ)
  have hg : Integrable g ν := by
    have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (show 0 < (t : ℂ).re from ht) (0 : ℂ) (0 : Ambient d)
    have he (ξ : Ambient d) : ‖Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
        0 * (⟪(0 : Ambient d), ξ⟫_ℝ : ℂ))‖ = g ξ := by
      rw [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hg' : Integrable g (volume : Measure (Ambient d)) := by
      simpa only [he] using hi.norm
    exact hg'.smul_measure ENNReal.ofReal_ne_top
  have hF : Integrable (Function.uncurry F) ((μ.prod μ).prod ν) := by
    refine (hg.comp_snd (μ.prod μ)).mono' (by
      apply Continuous.aestronglyMeasurable
      unfold Function.uncurry F g
      fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    change ‖F z.1 z.2‖ ≤ g z.2
    unfold F
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hleft : (∫ z, ∫ ξ, F z ξ ∂ν ∂μ.prod μ) = (freeHeatContent Ω t : ℂ) := by
    simp only [F, g, ν, angular_integral_heat_phase ht]
    rw [integral_complex_ofReal, Complex.ofReal_inj, freeHeatContent]
    apply integral_prod
    exact hF.integral_prod_left.re.congr (Filter.Eventually.of_forall fun z => by
      change (∫ ξ, F z ξ ∂ν).re = freeHeatKernel d t (z.1 - z.2)
      rw [show (∫ ξ, F z ξ ∂ν) = (freeHeatKernel d t (z.1 - z.2) : ℂ) from
        angular_integral_heat_phase ht _, Complex.ofReal_re])
  have hright (ξ : Ambient d) : (∫ z, F z ξ ∂μ.prod μ) = (g ξ * ‖D ξ‖ ^ 2 : ℝ) := by
    simp_rw [F, heat_phase_planeWave]
    rw [integral_mul_const, integral_prod_mul (planeWave ξ) (fun y => conj (planeWave ξ y))]
    change ((∫ x, planeWave ξ x ∂μ) * D ξ) * (g ξ : ℂ) = _
    have hconj : (∫ x, planeWave ξ x ∂μ) = conj (D ξ) := by
      dsimp only [D, domainFourierIndicator]
      rw [integral_conj, Complex.conj_conj]
    rw [hconj, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    rw [mul_comm (‖D ξ‖ ^ 2)]
  have h := (integral_integral_swap hF).trans (integral_congr_ae (Filter.Eventually.of_forall hright))
  rw [hleft, integral_complex_ofReal, Complex.ofReal_inj] at h
  exact h

end HighDimPolya

end
end

/-! ## The manuscript's Fourier-intensity probability measure -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace ENNReal

lemma domainFourierIndicator_continuous {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) : Continuous (domainFourierIndicator Ω) := by
  have hi : Integrable (Ω.indicator (fun _ => (1 : ℂ))) :=
    (integrableOn_const hf.ne).integrable_indicator hs
  have hc : Continuous (FourierTransform.fourier (Ω.indicator (fun _ => (1 : ℂ)))) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (show Continuous fun z : Ambient d × Ambient d => (innerₗ (Ambient d)) z.1 z.2 from by
        simp only [innerₗ_apply_apply]; fun_prop) hi
  have he : domainFourierIndicator Ω = fun ξ =>
      FourierTransform.fourier (Ω.indicator (fun _ => (1 : ℂ))) ((2 * Real.pi : ℝ)⁻¹ • ξ) := by
    funext ξ
    rw [domainFourierIndicator_eq hs, angularFourier_eq_fourier]
  rw [he]
  exact hc.comp (continuous_const_smul _)

/-- Full Plancherel mass of the domain indicator in angular frequencies. -/
lemma integral_domainFourierIndicator_sq {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    (∫ ξ, ‖domainFourierIndicator Ω ξ‖ ^ 2 ∂angularFrequencyMeasure d) = realVolume Ω := by
  let u : Lp ℂ 2 (volume : Measure (Ambient d)) := indicatorConstLp 2 hs hf.ne 1
  have hi : Integrable (Ω.indicator (fun _ => (1 : ℂ))) :=
    (integrableOn_const hf.ne).integrable_indicator hs
  have hu : (u : Ambient d → ℂ) =ᵐ[volume] Ω.indicator (fun _ => 1) := indicatorConstLp_coeFn
  have hF := angularFourierL2_coeFn_of_integrable u hi hu
  have he : (∫ ξ, ‖domainFourierIndicator Ω ξ‖ ^ 2 ∂angularFrequencyMeasure d) =
      ‖angularFourierL2 d u‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [hF] with ξ hξ
    rw [inner_self_eq_norm_sq, hξ, ← domainFourierIndicator_eq hs]
  rw [he, LinearIsometry.norm_map]
  have hu' : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]
    simp only [inner_self_eq_norm_sq]
  rw [hu']
  calc (∫ x, ‖u x‖ ^ 2) = ∫ x, Ω.indicator (fun _ => (1 : ℝ)) x := by
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        rw [hx]
        by_cases hm : x ∈ Ω
        · rw [indicator_of_mem hm, indicator_of_mem hm, norm_one, one_pow]
        · rw [indicator_of_notMem hm, indicator_of_notMem hm, norm_zero,
            zero_pow (by decide : (2 : ℕ) ≠ 0)]
       _ = realVolume Ω := by
        rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
        rfl

lemma integrable_domainFourierIndicator_sq {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Integrable (fun ξ => ‖domainFourierIndicator Ω ξ‖ ^ 2) (angularFrequencyMeasure d) := by
  let u : Lp ℂ 2 (volume : Measure (Ambient d)) := indicatorConstLp 2 hs hf.ne 1
  have hi : Integrable (Ω.indicator (fun _ => (1 : ℂ))) :=
    (integrableOn_const hf.ne).integrable_indicator hs
  have hu : (u : Ambient d → ℂ) =ᵐ[volume] Ω.indicator (fun _ => 1) := indicatorConstLp_coeFn
  have hF := angularFourierL2_coeFn_of_integrable u hi hu
  refine ((Lp.memLp (angularFourierL2 d u)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).congr ?_
  filter_upwards [hF] with ξ hξ
  rw [hξ, ← domainFourierIndicator_eq hs]

/-- Literal Fourier-intensity measure `V⁻¹ |χ̂(v)|² d v̄`. -/
def fourierIntensityMeasure {d : ℕ} (Ω : Set (Ambient d)) : Measure (Ambient d) :=
  (angularFrequencyMeasure d).withDensity
    (fun ξ => ENNReal.ofReal ((realVolume Ω)⁻¹ * ‖domainFourierIndicator Ω ξ‖ ^ 2))

lemma fourierIntensityMeasure_mass {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    fourierIntensityMeasure Ω univ = 1 := by
  have hV : 0 < realVolume Ω := realVolume_pos hp hf
  have hi := (integrable_domainFourierIndicator_sq hs hf).const_mul (realVolume Ω)⁻¹
  rw [fourierIntensityMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun ξ => mul_nonneg (inv_nonneg.mpr hV.le) (sq_nonneg _)),
    integral_const_mul, integral_domainFourierIndicator_sq hs hf, inv_mul_cancel₀ hV.ne', ENNReal.ofReal_one]

/-- The measure is a probability measure, uniformly over finite-volume sets. -/
lemma fourierIntensityMeasure_isProbability {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    IsProbabilityMeasure (fourierIntensityMeasure Ω) := ⟨fourierIntensityMeasure_mass hs hp hf⟩

lemma integral_fourierIntensityMeasure {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) (g : Ambient d → ℝ) :
    (∫ ξ, g ξ ∂fourierIntensityMeasure Ω) =
      (realVolume Ω)⁻¹ * ∫ ξ, ‖domainFourierIndicator Ω ξ‖ ^ 2 * g ξ ∂angularFrequencyMeasure d := by
  have hV : 0 ≤ (realVolume Ω)⁻¹ := inv_nonneg.mpr (realVolume_pos hp hf).le
  have hm : Measurable (fun ξ => ENNReal.ofReal ((realVolume Ω)⁻¹ * ‖domainFourierIndicator Ω ξ‖ ^ 2)) :=
    (continuous_const.mul ((domainFourierIndicator_continuous hs hf).norm.pow 2)).measurable.ennreal_ofReal
  rw [fourierIntensityMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg hV (sq_nonneg _)), smul_eq_mul, mul_assoc]
  rw [integral_const_mul]

/-- The manuscript's heat loss is the average of the exact Gaussian loss
against its Fourier-intensity probability measure. -/
lemma heatDeficit_eq_fourierIntensity {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {E : ℝ} (hE : 0 < E) :
    heatDeficit Ω E = ∫ ξ, 1 - Real.exp (-((d : ℝ) / (8 * E)) * ‖ξ‖ ^ 2)
      ∂fourierIntensityMeasure Ω := by
  let t : ℝ := (d : ℝ) / (8 * E)
  have ht : 0 < t := heatTime_pos hd hE
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  have hi : Integrable (fun ξ : Ambient d => Real.exp (-t * ‖ξ‖ ^ 2)) (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    apply Filter.Eventually.of_forall
    intro ξ
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
  change 1 - freeHeatContent Ω t / realVolume Ω =
    ∫ ξ, 1 - Real.exp (-t * ‖ξ‖ ^ 2) ∂fourierIntensityMeasure Ω
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_fourierIntensityMeasure hs hp hf]
  rw [freeHeatContent_eq_angular_integral Ω hf ht]
  simp_rw [mul_comm (‖domainFourierIndicator Ω _‖ ^ 2)]
  rw [div_eq_inv_mul]

end HighDimPolya

end
end

/-! ## The Fourier projection kernel

First establish the vector integral description of the adjoint on L¹∩L²;
then evaluate the real projection on that dense, integrable class.
-/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ComplexConjugate

lemma planeWaveVector_inner {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (ξ η : Ambient d) :
    ⟪planeWaveVector Ω ξ, planeWaveVector Ω η⟫_ℂ = domainFourierIndicator Ω (ξ-η) := by
  rw [L2.inner_def, domainFourierIndicator]
  apply integral_congr_ae
  filter_upwards [planeWaveVector_coeFn Ω ξ, planeWaveVector_coeFn Ω η] with x hξ hη
  change ⟪planeWaveVector Ω ξ x, planeWaveVector Ω η x⟫_ℂ = _
  rw [hξ, hη, RCLike.inner_apply', planeWave_conj, planeWave_conj, planeWave, ← Complex.exp_add,
    inner_sub_right, Complex.ofReal_sub]
  congr 1
  ring

/-- The adjoint of the domain Fourier inclusion is the vector integral
of plane waves against the frequency function. -/
lemma domainFourierIsometry_adjoint_integral {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (v : Lp ℂ 2 (angularFrequencyMeasure d))
    (hi : Integrable (v : Ambient d → ℂ) (angularFrequencyMeasure d)) :
    adjoint (domainFourierIsometry hs).toContinuousLinearMap v =
      ∫ ξ, v ξ • planeWaveVector Ω ξ ∂angularFrequencyMeasure d := by
  have hvec : Integrable (fun ξ => v ξ • planeWaveVector Ω ξ) (angularFrequencyMeasure d) := by
    apply hi.smul_bdd ‖planeWaveVector Ω (0 : Ambient d)‖
      (continuous_planeWaveVector Ω).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ξ
    have he := planeWaveVector_real_sq_norm Ω ξ
    have he0 := planeWaveVector_real_sq_norm Ω (0 : Ambient d)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp (le_of_eq (he.trans he0.symm))
  apply ext_inner_left ℂ
  intro u
  rw [adjoint_inner_right, ← integral_inner hvec, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [angularFourierL2_zeroExtend_coeFn hs u] with ξ hξ
  change ⟪domainFourierIsometry hs u ξ, v ξ⟫_ℂ = ⟪u, v ξ • planeWaveVector Ω ξ⟫_ℂ
  change domainFourierIsometry hs u ξ = ⟪planeWaveVector Ω ξ, u⟫_ℂ at hξ
  rw [hξ, RCLike.inner_apply', inner_smul_right, inner_conj_symm]
  ring

/-- On every integrable L² input, the orthogonal projection has exactly
the manuscript kernel `χ̂(ξ-η)` and angular frequency measure. -/
lemma domainFourierProjection_coeFn {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (v : Lp ℂ 2 (angularFrequencyMeasure d))
    (hi : Integrable (v : Ambient d → ℂ) (angularFrequencyMeasure d)) :
    (domainFourierProjection hs v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ∫ η, domainFourierIndicator Ω (ξ-η) * v η ∂angularFrequencyMeasure d := by
  change (domainFourierIsometry hs (adjoint (domainFourierIsometry hs).toContinuousLinearMap v) :
    Ambient d → ℂ) =ᵐ[_] _
  refine (angularFourierL2_zeroExtend_coeFn hs _).trans ?_
  apply Filter.Eventually.of_forall
  intro ξ
  change ⟪planeWaveVector Ω ξ, adjoint (domainFourierIsometry hs).toContinuousLinearMap v⟫_ℂ = _
  rw [domainFourierIsometry_adjoint_integral hs v hi]
  have hvec : Integrable (fun η => v η • planeWaveVector Ω η) (angularFrequencyMeasure d) := by
    apply hi.smul_bdd ‖planeWaveVector Ω (0 : Ambient d)‖
      (continuous_planeWaveVector Ω).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro η
    have he := planeWaveVector_real_sq_norm Ω η
    have he0 := planeWaveVector_real_sq_norm Ω (0 : Ambient d)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp (le_of_eq (he.trans he0.symm))
  rw [← integral_inner hvec]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro η
  change ⟪planeWaveVector Ω ξ, v η • planeWaveVector Ω η⟫_ℂ = domainFourierIndicator Ω (ξ-η) * v η
  rw [inner_smul_right, planeWaveVector_inner, mul_comm]

end HighDimPolya

end
end
