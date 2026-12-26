/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Basics.Geometry
import Mathlib.Tactic

/-! # Angular Fourier transform and Hilbert–Schmidt factorizations -/

/-! ## Fourier convention of the manuscript -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory FourierTransform
open scoped Real InnerProductSpace SchwartzMap

/-- The frequency measure in the convention with phase `-x · ξ`. -/
def angularFrequencyMeasure (d : ℕ) : Measure (Ambient d) :=
  ENNReal.ofReal (((2 * π : ℝ) ^ d)⁻¹) • volume

/-- Fourier integral in the convention with phase `-x · ξ`. -/
def angularFourier {d : ℕ} (f : Ambient d → ℂ) (ξ : Ambient d) : ℂ :=
  ∫ x, Complex.exp (-(↑(⟪x, ξ⟫_ℝ) * Complex.I)) * f x

theorem angularFourier_eq_fourier {d : ℕ} (f : Ambient d → ℂ) (ξ : Ambient d) :
    angularFourier f ξ = 𝓕 f ((2 * π : ℝ)⁻¹ • ξ) := by
  rw [angularFourier, Real.fourier_eq']
  have hp : (2 * π : ℝ) ≠ 0 := ne_of_gt (by positivity)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [inner_smul_right, smul_eq_mul]
  have h : -2 * π * ((2 * π : ℝ)⁻¹ * ⟪x, ξ⟫_ℝ) = -⟪x, ξ⟫_ℝ := by
    calc
      _ = -((2 * π : ℝ) * (2 * π : ℝ)⁻¹) * ⟪x, ξ⟫_ℝ := by ring
      _ = _ := by rw [mul_inv_cancel₀ hp, neg_mul, one_mul]
  rw [h, Complex.ofReal_neg, neg_mul]

/-- Dilation from angular frequencies to Mathlib's frequencies preserves the
corresponding measures, including the factor `(2π)⁻ᵈ`. -/
theorem angularDilation_measurePreserving (d : ℕ) :
    MeasurePreserving (fun ξ : Ambient d => (2 * π : ℝ)⁻¹ • ξ)
      (angularFrequencyMeasure d) volume := by
  have hp : 0 < (2 * π : ℝ) := by positivity
  have hpow : 0 < (2 * π : ℝ) ^ d := pow_pos hp d
  have hm : Measurable (fun ξ : Ambient d => (2 * π : ℝ)⁻¹ • ξ) :=
    measurable_const_smul _
  refine ⟨hm, ?_⟩
  rw [angularFrequencyMeasure, Measure.map_smul _ hm.aemeasurable,
    Measure.map_addHaar_smul volume (inv_ne_zero hp.ne'), finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_pos hpow, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpow.le),
    inv_mul_cancel₀ hpow.ne', ENNReal.ofReal_one, one_smul]

/-- The L² angular Fourier transform: first use Mathlib's Plancherel isometry,
then change variables to the angular frequency measure. -/
def angularFourierL2 (d : ℕ) : (Lp ℂ 2 (volume : Measure (Ambient d))) →ₗᵢ[ℂ]
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (angularDilation_measurePreserving d)).comp
    (Lp.fourierTransformₗᵢ (Ambient d) ℂ).toLinearIsometry

set_option maxHeartbeats 800000 in
/-- Agreement of the angular Plancherel map with the integral on the Schwartz core. -/
theorem angularFourierL2_coeFn_schwartz {d : ℕ} (f : 𝓢(Ambient d, ℂ)) :
    (angularFourierL2 d (f.toLp 2) : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      angularFourier f := by
  change ((Lp.compMeasurePreserving _ (angularDilation_measurePreserving d)
    (𝓕 (f.toLp 2))) : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] angularFourier f
  rw [SchwartzMap.toLp_fourier_eq]
  refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
  have h := (angularDilation_measurePreserving d).quasiMeasurePreserving.ae
    ((𝓕 f).coeFn_toLp (p := 2) two_ne_zero volume)
  filter_upwards [h] with ξ hξ
  let η : Ambient d := (2 * π : ℝ)⁻¹ • ξ
  change ((𝓕 f).toLp 2 volume : Ambient d → ℂ) η = angularFourier f ξ
  change ((𝓕 f).toLp 2 volume : Ambient d → ℂ) η = 𝓕 f η at hξ
  exact hξ.trans ((congrFun (SchwartzMap.fourier_coe f) η).trans
    (angularFourier_eq_fourier (f : Ambient d → ℂ) ξ).symm)

/-- The Jacobian exactly cancels the density of the angular frequency measure. -/
theorem integral_angularFrequency_comp {d : ℕ} (g : Ambient d → ℝ) :
    (∫ ξ, g ((2 * π : ℝ)⁻¹ • ξ) ∂angularFrequencyMeasure d) = ∫ η, g η := by
  have hp : 0 < (2 * π : ℝ) := by positivity
  have hpow : 0 < (2 * π : ℝ) ^ d := pow_pos hp d
  rw [angularFrequencyMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpow.le),
    Measure.integral_comp_inv_smul_of_nonneg volume g hp.le,
    finrank_euclideanSpace_fin, smul_smul, inv_mul_cancel₀ hpow.ne', one_smul]

/-- Plancherel on Schwartz functions in the manuscript's convention. -/
theorem integral_norm_sq_angularFourier {d : ℕ} (f : 𝓢(Ambient d, ℂ)) :
    (∫ ξ, ‖angularFourier f ξ‖ ^ 2 ∂angularFrequencyMeasure d) = ∫ x, ‖f x‖ ^ 2 := by
  simp_rw [angularFourier_eq_fourier, ← SchwartzMap.fourier_coe]
  rw [integral_angularFrequency_comp (fun η => ‖𝓕 f η‖ ^ 2)]
  exact SchwartzMap.integral_norm_sq_fourier f

end HighDimPolya

end
end

/-! ## Radial integration in the manuscript's shifted squared-radius variable -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Metric
open scoped Real

set_option maxHeartbeats 1000000 in
/-- The exact radial change of variables with `p = d/2`, also in odd dimensions. -/
theorem angular_integral_radialDensity {d : ℕ} (hd : 0 < d) (g : ℝ → ℝ) :
    let p : ℝ := (d : ℝ) / 2
    (∫ ξ : Ambient d, g (‖ξ‖ ^ 2 - p) ∂angularFrequencyMeasure d) =
      (unitBallVolume d * p ^ p / (2 * π) ^ d) * ∫ s, radialDensity p s * g s := by
  dsimp only
  let p : ℝ := (d : ℝ) / 2
  change (∫ ξ : Ambient d, g (‖ξ‖ ^ 2 - p) ∂angularFrequencyMeasure d) =
    (unitBallVolume d * p ^ p / (2 * π) ^ d) * ∫ s, radialDensity p s * g s
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp : 0 < p := half_pos hdR
  have hdim : 0 < Module.finrank ℝ (Ambient d) := by simpa [Ambient] using hd
  let : Nontrivial (Ambient d) := Module.nontrivial_of_finrank_pos hdim
  have him : (fun r : ℝ => r ^ 2 - p) '' Ioi 0 = Ioi (-p) := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      change -p < r ^ 2 - p
      linarith only [sq_pos_of_pos (show 0 < r from hr)]
    · intro hs
      have hsp : 0 < s + p := by linarith only [show -p < s from hs]
      refine ⟨Real.sqrt (s + p), Real.sqrt_pos.2 hsp, ?_⟩
      change (Real.sqrt (s + p)) ^ 2 - p = s
      rw [Real.sq_sqrt hsp.le]
      ring
  have hinj : InjOn (fun r : ℝ => r ^ 2 - p) (Ioi 0) := by
    intro x hx y hy he
    exact (sq_eq_sq₀ (show 0 < x from hx).le (show 0 < y from hy).le).mp (sub_left_injective he)
  have hj := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun r : ℝ => r ^ 2 - p) (f' := fun r : ℝ => 2 * r)
    measurableSet_Ioi (fun r _ => ((hasDerivAt_pow 2 r).sub_const p |>.hasDerivWithinAt).congr_deriv (by ring))
    hinj (fun s => radialDensity p s * g s)
  rw [him] at hj
  have hind : (∫ s, radialDensity p s * g s) = ∫ s in Ioi (-p), radialDensity p s * g s := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun s => ?_
    by_cases hs : -p < s
    · rw [indicator_of_mem (show s ∈ Ioi (-p) from hs)]
    · have hz : radialDensity p s = 0 := by simp only [radialDensity, ite_eq_right hs]
      rw [indicator_of_notMem (show s ∉ Ioi (-p) from hs)]
      change radialDensity p s * g s = 0
      rw [hz, zero_mul]
  rw [angularFrequencyMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_fun_norm_addHaar volume (fun r : ℝ => g (r ^ 2 - p)),
    finrank_euclideanSpace_fin, hind, hj]
  simp only [nsmul_eq_mul, smul_eq_mul, Measure.real]
  rw [show (volume (ball (0 : Ambient d) 1)).toReal = unitBallVolume d from rfl]
  change ((2 * π : ℝ) ^ d)⁻¹ * ((d : ℝ) * (unitBallVolume d *
    ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * g (r ^ 2 - p))) =
    (unitBallVolume d * p ^ p / (2 * π) ^ d) *
      ∫ r in Ioi (0 : ℝ), |2 * r| * (radialDensity p (r ^ 2 - p) * g (r ^ 2 - p))
  have he : (d : ℝ) * (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * g (r ^ 2 - p)) =
      p ^ p * ∫ r in Ioi (0 : ℝ), |2 * r| * (radialDensity p (r ^ 2 - p) * g (r ^ 2 - p)) := by
    simp only [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_of_lt hd), Nat.cast_one]
    have hb : 1 + (r ^ 2 - p) / p = r ^ 2 / p := by field_simp; ring
    have hs : -p < r ^ 2 - p := by linarith only [sq_pos_of_pos hr']
    change (d : ℝ) * (r ^ (d - 1) * g (r ^ 2 - p)) =
      p ^ p * (|2 * r| * (radialDensity p (r ^ 2 - p) * g (r ^ 2 - p)))
    have hρ : radialDensity p (r ^ 2 - p) = (r ^ 2 / p) ^ (p - 1) := by
      simp only [radialDensity, ite_eq_left hs, hb]
    rw [hρ, abs_of_pos (mul_pos (by norm_num) hr'),
      Real.div_rpow (sq_nonneg _) hp.le, ← Real.rpow_natCast_mul hr'.le,
      ← Real.rpow_natCast r (d - 1), hcast]
    have hex : (2 : ℝ) * (p - 1) + 1 = (d : ℝ) - 1 := by dsimp [p]; ring
    rw [← hex, Real.rpow_add hr', Real.rpow_one]
    have hpow : p ^ p = p ^ (p - 1) * p := by
      calc
        p ^ p = p ^ (p - 1 + 1) := by rw [sub_add_cancel]
        _ = _ := by rw [Real.rpow_add hp, Real.rpow_one]
    rw [hpow]
    have hpw : p ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    field_simp
    dsimp [p]
    ring_nf
  rw [show ((2 * π : ℝ) ^ d)⁻¹ * ((d : ℝ) * (unitBallVolume d *
      ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * g (r ^ 2 - p))) =
      (unitBallVolume d / (2 * π) ^ d) * ((d : ℝ) *
        ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * g (r ^ 2 - p)) by ring, he]
  ring

end HighDimPolya

end
end

/-! ## Basis-independent Hilbert–Schmidt energy -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal

variable {𝕜 H G ι κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

lemma hasSum_norm_sq_inner (b : HilbertBasis ι 𝕜 H) (x : H) :
    HasSum (fun i => ‖inner 𝕜 (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply, b.repr.norm_map] using h

lemma tsum_ofReal_norm_sq_inner (b : HilbertBasis ι 𝕜 H) (x : H) :
    ∑' i, ENNReal.ofReal (‖inner 𝕜 (b i) x‖ ^ 2) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hasSum_norm_sq_inner b x).summable,
    (hasSum_norm_sq_inner b x).tsum_eq]

/-- Squared Hilbert–Schmidt norm in extended nonnegative reals, so non-HS
operators have infinite energy rather than an invented finite value. -/
def hilbertSchmidtEnergy (T : H →L[𝕜] G) (b : HilbertBasis ι 𝕜 H) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (‖T (b i)‖ ^ 2)

lemma hilbertSchmidtEnergy_columns (T : H →L[𝕜] G) (b : HilbertBasis ι 𝕜 H)
    (c : HilbertBasis κ 𝕜 G) : hilbertSchmidtEnergy T b =
      ∑' i, ∑' j, ENNReal.ofReal (‖inner 𝕜 (c j) (T (b i))‖ ^ 2) := by
  simp only [hilbertSchmidtEnergy, tsum_ofReal_norm_sq_inner]

lemma hilbertSchmidtEnergy_adjoint [CompleteSpace H] [CompleteSpace G]
    (T : H →L[𝕜] G) (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis κ 𝕜 G) :
    hilbertSchmidtEnergy (adjoint T) c = hilbertSchmidtEnergy T b := by
  rw [hilbertSchmidtEnergy_columns _ c b, hilbertSchmidtEnergy_columns _ b c, tsum_comm]
  apply tsum_congr
  intro i
  apply tsum_congr
  intro j
  rw [adjoint_inner_right, norm_inner_symm]

/-- Changing the source Hilbert basis does not change the energy. -/
lemma hilbertSchmidtEnergy_basis_independent [CompleteSpace H] [CompleteSpace G]
    {ι' : Type*} (T : H →L[𝕜] G) (b : HilbertBasis ι 𝕜 H) (b' : HilbertBasis ι' 𝕜 H) :
    hilbertSchmidtEnergy T b = hilbertSchmidtEnergy T b' := by
  obtain ⟨κ, c, _⟩ := exists_hilbertBasis 𝕜 G
  exact (hilbertSchmidtEnergy_adjoint T b c).symm.trans (hilbertSchmidtEnergy_adjoint T b' c)

/-- Membership in the Hilbert–Schmidt class, not a premise about the paper's estimates. -/
def IsHilbertSchmidt (T : H →L[𝕜] G) : Prop :=
  ∃ (ι : Type*) (b : HilbertBasis ι 𝕜 H), hilbertSchmidtEnergy T b < ⊤

end HighDimPolya

end
end

/-! ## Compact evaluation against continuous Hilbert-space vectors

If vectors `k x` vary continuously on a compact parameter space, the functions
`x ↦ ⟪k x, u⟫` for `u` in a bounded set form a relatively compact family.
The Hilbert space itself need not be finite-dimensional. -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory BoundedContinuousFunction
open scoped InnerProductSpace

variable {X H : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Continuous evaluation in the linear argument of the inner product. -/
def kernelEvaluationLin (k : C(X, H)) : H →ₗ[ℂ] (X →ᵇ ℂ) where
  toFun u := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => ⟪k x, u⟫_ℂ, k.continuous.inner continuous_const⟩
  map_add' u v := by
    ext x
    exact inner_add_right (k x) u v
  map_smul' c u := by
    ext x
    exact inner_smul_right (k x) u c

lemma kernelEvaluationLin_bound (k : C(X, H)) (u : H) :
    ‖kernelEvaluationLin k u‖ ≤ ‖k‖ * ‖u‖ := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro x
  change ‖⟪k x, u⟫_ℂ‖ ≤ ‖k‖ * ‖u‖
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (ContinuousMap.norm_coe_le_norm k x) (norm_nonneg _))

/-- The evaluation family as a bounded operator into the supremum norm. -/
def kernelEvaluation (k : C(X, H)) : H →L[ℂ] (X →ᵇ ℂ) :=
  (kernelEvaluationLin k).mkContinuous ‖k‖ (kernelEvaluationLin_bound k)

@[simp] lemma kernelEvaluation_apply (k : C(X, H)) (u : H) (x : X) :
    kernelEvaluation k u x = ⟪k x, u⟫_ℂ := rfl

/-- Compactness holds before the output is included in a finite-measure `L²`. -/
theorem kernelEvaluation_isCompactOperator (k : C(X, H)) :
    IsCompactOperator (kernelEvaluation k) := by
  let S := kernelEvaluation k '' Metric.closedBall 0 1
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (kernelEvaluation k).toLinearMap zero_lt_one).2
  change IsCompact (closure S)
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖k‖) (isCompact_closedBall _ _) S
  · rintro _ x ⟨u, hu, rfl⟩
    have hu' : ‖u‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
    rw [Metric.mem_closedBall, dist_zero_right, kernelEvaluation_apply]
    calc ‖⟪k x, u⟫_ℂ‖ ≤ ‖k x‖ * ‖u‖ := norm_inner_le_norm _ _
         _ ≤ ‖k‖ * 1 := mul_le_mul (ContinuousMap.norm_coe_le_norm k x) hu' (norm_nonneg _) (norm_nonneg _)
         _ = ‖k‖ := mul_one _
  · intro x
    apply Metric.equicontinuousAt_of_continuity_modulus (fun y => ‖k x - k y‖)
    · have hc : Continuous (fun y : X => ‖k x - k y‖) :=
        (continuous_const.sub k.continuous).norm
      have hh := hc.continuousAt (x := x)
      change Filter.Tendsto (fun y : X => ‖k x - k y‖) (nhds x) (nhds ‖k x - k x‖) at hh
      simpa only [sub_self, norm_zero] using hh
    · apply Filter.Eventually.of_forall
      intro y g
      obtain ⟨u, hu, hg⟩ := g.property
      have hu' : ‖u‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
      change dist ((g : X →ᵇ ℂ) x) ((g : X →ᵇ ℂ) y) ≤ _
      rw [← hg, kernelEvaluation_apply, kernelEvaluation_apply, dist_eq_norm, ← inner_sub_left]
      have hle := mul_le_mul_of_nonneg_left hu' (norm_nonneg (k x - k y))
      rw [mul_one] at hle
      exact (norm_inner_le_norm _ _).trans hle

/-- The evaluation family into any actual finite-measure target `L²`. -/
def kernelEvaluationL2 [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (k : C(X, H)) : H →L[ℂ] Lp ℂ 2 μ :=
  (BoundedContinuousFunction.toLp 2 μ ℂ).comp (kernelEvaluation k)

theorem kernelEvaluationL2_isCompactOperator [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (k : C(X, H)) :
    IsCompactOperator (kernelEvaluationL2 μ k) :=
  (kernelEvaluation_isCompactOperator k).clm_comp (BoundedContinuousFunction.toLp 2 μ ℂ)

section Sections

variable {Y : Type*} [MeasurableSpace Y] [FirstCountableTopology X]
  (μ : Measure Y) [IsFiniteMeasure μ]

omit [CompactSpace X] in
/-- Joint boundedness and separate continuity in the parameter imply continuity
of the sections as actual `L²` classes, without any compactness of the source. -/
theorem continuous_boundedL2Sections (F : X → Y → ℂ) (C : ℝ)
    (hm : ∀ x, AEStronglyMeasurable (F x) μ)
    (hc : ∀ y, Continuous (fun x => F x y))
    (hb : ∀ x y, ‖F x y‖ ≤ C) :
    Continuous (fun x => (MemLp.of_bound (p := 2) (hm x) C
      (Filter.Eventually.of_forall (hb x))).toLp (F x)) := by
  let hmem (x : X) : MemLp (F x) 2 μ :=
    MemLp.of_bound (hm x) C (Filter.Eventually.of_forall (hb x))
  let G (x : X) : Lp ℂ 2 μ := (hmem x).toLp (F x)
  change Continuous G
  apply continuous_iff_continuousAt.2
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have he (z : X) : ‖G z - G x‖ = Real.sqrt (∫ y, ‖F z y - F x y‖ ^ 2 ∂μ) := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (G z) (G x), (hmem z).coeFn_toLp, (hmem x).coeFn_toLp] with y hd hz hx
    change RCLike.re ⟪(G z - G x) y, (G z - G x) y⟫_ℂ = _
    rw [inner_self_eq_norm_sq, hd]
    change ‖G z y - G x y‖ ^ 2 = _
    change G z y = F z y at hz
    change G x y = F x y at hx
    rw [hz, hx]
  simp_rw [he]
  have hi : Filter.Tendsto (fun z : X => ∫ y, ‖F z y - F x y‖ ^ 2 ∂μ) (nhds x) (nhds 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (F := fun z : X => fun y => ‖F z y - F x y‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun _ => (2 * |C|) ^ 2)
      (Filter.Eventually.of_forall fun z => ((hm z).sub (hm x)).norm.pow 2)
      (Filter.Eventually.of_forall fun z => Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        calc
          ‖F z y - F x y‖ ≤ ‖F z y‖ + ‖F x y‖ := norm_sub_le _ _
          _ ≤ |C| + |C| := add_le_add ((hb z y).trans (le_abs_self _)) ((hb x y).trans (le_abs_self _))
          _ = 2 * |C| := (two_mul _).symm)
      (integrable_const _) (Filter.Eventually.of_forall fun y => by
        have hcy : Continuous (fun z : X => ‖F z y - F x y‖ ^ 2) :=
          ((hc y).sub continuous_const).norm.pow 2
        simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hcy.tendsto x)
    simpa only [integral_zero] using h
  have hh := (Real.continuous_sqrt.tendsto 0).comp hi
  rw [Real.sqrt_zero] at hh
  exact hh.congr (fun _ => rfl)

end Sections
end HighDimPolya

end
end

/-! ## Compact Fourier cutoff on a finite-volume domain -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory Metric
open scoped InnerProductSpace ComplexConjugate

abbrev ComplexDomainL2 {d : ℕ} (Ω : Set (Ambient d)) := Lp ℂ 2 (volume.restrict Ω)
abbrev FrequencyBall (d : ℕ) (R : ℝ) := ↥(closedBall (0 : Ambient d) R)

/-- Angular frequency measure transported to the frequency ball itself. -/
def ballFrequencyMeasure (d : ℕ) (R : ℝ) : Measure (FrequencyBall d R) :=
  (angularFrequencyMeasure d).comap Subtype.val

instance ballFrequencyMeasure_isFinite (d : ℕ) (R : ℝ) :
    IsFiniteMeasure (ballFrequencyMeasure d R) := by
  have h := (isCompact_closedBall (0 : Ambient d) R).measure_lt_top (μ := volume)
  refine ⟨?_⟩
  rw [ballFrequencyMeasure, comap_subtypeVal_apply measurableSet_closedBall,
    Set.image_univ, Subtype.range_coe, angularFrequencyMeasure, smul_apply]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-- Plane waves in the convention dual to the manuscript's Fourier integral. -/
def planeWave {d : ℕ} (ξ x : Ambient d) : ℂ :=
  Complex.exp (↑(⟪x, ξ⟫_ℝ) * Complex.I)

theorem planeWave_norm {d : ℕ} (ξ x : Ambient d) : ‖planeWave ξ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem planeWave_conj {d : ℕ} (ξ x : Ambient d) :
    conj (planeWave ξ x) = Complex.exp (-(↑(⟪x, ξ⟫_ℝ) * Complex.I)) := by
  unfold planeWave
  simp only [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

/-- The plane wave restricted to Ω as a genuine `L²` vector. -/
def planeWaveVector {d : ℕ} (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
    (ξ : Ambient d) : ComplexDomainL2 Ω :=
  (MemLp.of_bound (p := 2)
    (show Continuous (planeWave ξ) from by unfold planeWave; fun_prop).aestronglyMeasurable
    1 (Filter.Eventually.of_forall (fun x => (planeWave_norm ξ x).le))).toLp (planeWave ξ)

theorem planeWaveVector_coeFn {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (ξ : Ambient d) :
    (planeWaveVector Ω ξ : Ambient d → ℂ) =ᵐ[volume.restrict Ω] planeWave ξ :=
  MemLp.coeFn_toLp _

theorem continuous_planeWaveVector {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] : Continuous (planeWaveVector Ω) := by
  exact continuous_boundedL2Sections (volume.restrict Ω) planeWave 1
    (fun ξ => (show Continuous (planeWave ξ) from by unfold planeWave; fun_prop).aestronglyMeasurable)
    (fun x => by unfold planeWave; fun_prop) (fun ξ x => (planeWave_norm ξ x).le)

/-- The compact cutoff operator from domain L² to the ball of angular frequencies. -/
def compactFourierCutoff {d : ℕ} (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
    (R : ℝ) : ComplexDomainL2 Ω →L[ℂ] Lp ℂ 2 (ballFrequencyMeasure d R) := by
  letI : CompactSpace (FrequencyBall d R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact kernelEvaluationL2 (ballFrequencyMeasure d R)
    ⟨fun ξ : FrequencyBall d R => planeWaveVector Ω (ξ : Ambient d),
      (continuous_planeWaveVector Ω).comp continuous_subtypeVal⟩

theorem compactFourierCutoff_isCompactOperator {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (R : ℝ) :
    IsCompactOperator (compactFourierCutoff Ω R) := by
  let : CompactSpace (FrequencyBall d R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact kernelEvaluationL2_isCompactOperator _ _

/-- Its kernel is the exponential in the manuscript, with no boundedness assumption on Ω. -/
theorem compactFourierCutoff_coeFn {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (R : ℝ) (u : ComplexDomainL2 Ω) :
    (compactFourierCutoff Ω R u : FrequencyBall d R → ℂ) =ᵐ[ballFrequencyMeasure d R]
      fun ξ => ∫ x in Ω, Complex.exp (-(↑(⟪x, (ξ : Ambient d)⟫_ℝ) * Complex.I)) * u x := by
  let : CompactSpace (FrequencyBall d R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let k : C(FrequencyBall d R, ComplexDomainL2 Ω) :=
    ⟨fun ξ => planeWaveVector Ω (ξ : Ambient d), (continuous_planeWaveVector Ω).comp continuous_subtypeVal⟩
  change (BoundedContinuousFunction.toLp 2 (ballFrequencyMeasure d R) ℂ (kernelEvaluation k u) :
    FrequencyBall d R → ℂ) =ᵐ[_] _
  refine (BoundedContinuousFunction.coeFn_toLp 2 (ballFrequencyMeasure d R) ℂ _).trans ?_
  apply Filter.Eventually.of_forall
  intro ξ
  rw [kernelEvaluation_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [planeWaveVector_coeFn Ω (ξ : Ambient d)] with x hx
  change ⟪planeWaveVector Ω (ξ : Ambient d) x, u x⟫_ℂ = _
  rw [hx, RCLike.inner_apply', planeWave_conj]

/-- The angular Fourier transform restricted to the frequency ball. -/
def angularFrequencyRestrict (d : ℕ) (R : ℝ) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (ballFrequencyMeasure d R) :=
  (Lp.compMeasurePreservingₗᵢ ℂ Subtype.val
      (measurePreserving_subtypeVal (μa := angularFrequencyMeasure d) measurableSet_closedBall)).toContinuousLinearMap.comp
    (LpToLpRestrictCLM (Ambient d) ℂ ℂ (angularFrequencyMeasure d) 2 (closedBall 0 R))

theorem angularFrequencyRestrict_coeFn (d : ℕ) (R : ℝ) (F : Lp ℂ 2 (angularFrequencyMeasure d)) :
    (angularFrequencyRestrict d R F : FrequencyBall d R → ℂ) =ᵐ[ballFrequencyMeasure d R]
      fun ξ => F ξ := by
  let s : Set (Ambient d) := closedBall 0 R
  let μ := angularFrequencyMeasure d
  let h := measurePreserving_subtypeVal (μa := μ) (s := s) measurableSet_closedBall
  let G := LpToLpRestrictCLM (Ambient d) ℂ ℂ μ 2 s F
  exact (Lp.coeFn_compMeasurePreserving G h).trans
    (h.quasiMeasurePreserving.ae (LpToLpRestrictCLM_coeFn ℂ s F))

/-- Identify the compact kernel cutoff with the Plancherel restriction on the
Schwartz core supported in the domain. -/
theorem compactFourierCutoff_schwartz {d : ℕ} (Ω : Set (Ambient d)) (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (R : ℝ) (f : SchwartzMap (Ambient d) ℂ)
    (hf : ∀ x ∉ Ω, f x = 0) :
    compactFourierCutoff Ω R (LpToLpRestrictCLM (Ambient d) ℂ ℂ volume 2 Ω (f.toLp 2)) =
      angularFrequencyRestrict d R (angularFourierL2 d (f.toLp 2)) := by
  let F := f.toLp 2 volume
  let u := LpToLpRestrictCLM (Ambient d) ℂ ℂ volume 2 Ω F
  have hu : (u : Ambient d → ℂ) =ᵐ[volume.restrict Ω] f :=
    (LpToLpRestrictCLM_coeFn ℂ Ω F).trans (f.coeFn_toLp (p := 2) two_ne_zero volume).restrict
  have hF := (ae_restrict_iff_subtype (μ := angularFrequencyMeasure d)
    (s := closedBall (0 : Ambient d) R) measurableSet_closedBall).1
      (angularFourierL2_coeFn_schwartz f).restrict
  apply Lp.ext
  filter_upwards [compactFourierCutoff_coeFn Ω R u,
    angularFrequencyRestrict_coeFn d R (angularFourierL2 d F), hF] with ξ hcut hres hspec
  change compactFourierCutoff Ω R u ξ = angularFrequencyRestrict d R (angularFourierL2 d F) ξ
  rw [hcut, hres, hspec, angularFourier]
  have hind : Ω.indicator (fun x : Ambient d =>
      Complex.exp (-(↑(⟪x, (ξ : Ambient d)⟫_ℝ) * Complex.I)) * f x) =
      fun x => Complex.exp (-(↑(⟪x, (ξ : Ambient d)⟫_ℝ) * Complex.I)) * f x := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hf x hx, mul_zero]
  rw [← hind, integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx]

end HighDimPolya

end
end

/-! ## Hilbert–Schmidt identity for integral-kernel evaluation operators -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped InnerProductSpace ENNReal

variable {X H ι : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The squared norm of an actual `L²` class equals its nonnegative integral. -/
lemma ofReal_sq_norm_L2 (μ : Measure X) (v : Lp ℂ 2 μ) :
    ENNReal.ofReal (‖v‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 2) ∂μ := by
  have hi : Integrable (fun x => ‖v x‖ ^ 2) μ := by
    simpa only [inner_self_eq_norm_sq (𝕜 := ℂ)] using (L2.integrable_inner (𝕜 := ℂ) v v).re
  have he : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner v v)]
    simp only [inner_self_eq_norm_sq]
  rw [he, ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]

lemma sq_norm_L2_eq_integral (μ : Measure X) (v : Lp ℂ 2 μ) :
    ‖v‖^2 = ∫ x, ‖v x‖^2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner v v)]
  simp only [inner_self_eq_norm_sq]

/-- Parseval and Tonelli give the kernel-energy identity on the source
and target Hilbert spaces. The hypothesis is the operator's kernel equation,
not a finiteness or trace assumption. -/
lemma hilbertSchmidtEnergy_eq_lintegral_kernel [Countable ι]
    (μ : Measure X) (T : H →L[ℂ] Lp ℂ 2 μ) (b : HilbertBasis ι ℂ H)
    (k : X → H) (hk : AEStronglyMeasurable k μ)
    (hT : ∀ u : H, (T u : X → ℂ) =ᵐ[μ] fun x => ⟪k x, u⟫_ℂ) :
    hilbertSchmidtEnergy T b = ∫⁻ x, ENNReal.ofReal (‖k x‖ ^ 2) ∂μ := by
  unfold hilbertSchmidtEnergy
  simp_rw [ofReal_sq_norm_L2]
  have he (i : ι) : (fun x => ENNReal.ofReal (‖T (b i) x‖ ^ 2)) =ᵐ[μ]
      fun x => ENNReal.ofReal (‖⟪k x, b i⟫_ℂ‖ ^ 2) :=
    (hT (b i)).mono fun x hx => by
      change ENNReal.ofReal (‖T (b i) x‖ ^ 2) = ENNReal.ofReal (‖⟪k x, b i⟫_ℂ‖ ^ 2)
      rw [hx]
  simp_rw [lintegral_congr_ae (he _)]
  rw [← lintegral_tsum (fun i => (hk.inner aestronglyMeasurable_const).norm.aemeasurable.pow_const 2 |>.ennreal_ofReal)]
  apply lintegral_congr
  intro x
  exact (tsum_congr fun i => congrArg (fun r : ℝ => ENNReal.ofReal (r ^ 2))
    (norm_inner_symm (k x) (b i))).trans (tsum_ofReal_norm_sq_inner b (k x))

/-- Plane waves have their precise domain-volume norm in actual domain `L²`. -/
lemma planeWaveVector_sq_norm {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (ξ : Ambient d) :
    ENNReal.ofReal (‖planeWaveVector Ω ξ‖ ^ 2) = volume Ω := by
  rw [ofReal_sq_norm_L2]
  have he : (fun x => ENNReal.ofReal (‖planeWaveVector Ω ξ x‖ ^ 2)) =ᵐ[volume.restrict Ω]
      fun _ => (1 : ℝ≥0∞) := (planeWaveVector_coeFn Ω ξ).mono fun x hx => by
        change ENNReal.ofReal (‖planeWaveVector Ω ξ x‖ ^ 2) = 1
        rw [hx, planeWave_norm, one_pow, ENNReal.ofReal_one]
  rw [lintegral_congr_ae he, lintegral_const]
  simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul]

/-- The finite-frequency cutoff is Hilbert–Schmidt, with the exact
squared kernel norm; the domain is not assumed bounded. -/
lemma compactFourierCutoff_hilbertSchmidtEnergy {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (R : ℝ) [Countable ι]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    hilbertSchmidtEnergy (compactFourierCutoff Ω R) b =
      volume Ω * ballFrequencyMeasure d R Set.univ := by
  let : CompactSpace (FrequencyBall d R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let k : C(FrequencyBall d R, ComplexDomainL2 Ω) :=
    ⟨fun ξ => planeWaveVector Ω (ξ : Ambient d),
      (continuous_planeWaveVector Ω).comp continuous_subtypeVal⟩
  rw [hilbertSchmidtEnergy_eq_lintegral_kernel (ballFrequencyMeasure d R)
    (compactFourierCutoff Ω R) b k k.continuous.aestronglyMeasurable]
  · simp only [k, ContinuousMap.coe_mk, planeWaveVector_sq_norm, lintegral_const]
  · intro u
    change (BoundedContinuousFunction.toLp 2 (ballFrequencyMeasure d R) ℂ (kernelEvaluation k u) :
      FrequencyBall d R → ℂ) =ᵐ[_] _
    exact (BoundedContinuousFunction.coeFn_toLp 2 (ballFrequencyMeasure d R) ℂ _).trans
      (Filter.Eventually.of_forall fun x => kernelEvaluation_apply k u x)

end HighDimPolya

end
end

/-! ## Evaluation against a square-integrable Hilbert-space kernel -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped InnerProductSpace ENNReal

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma innerKernel_memLp (μ : Measure X) (k : X → H) (hk : MemLp k 2 μ) (u : H) :
    MemLp (fun x => ⟪k x, u⟫_ℂ) 2 μ := by
  apply (hk.norm.mul_const ‖u‖).mono'
    (hk.aestronglyMeasurable.inner aestronglyMeasurable_const)
  exact Filter.Eventually.of_forall fun x => norm_inner_le_norm (k x) u

/-- Kernel evaluation, constructed in `L²`, not in a space of formal functions. -/
def l2KernelEvaluationLin (μ : Measure X) (k : X → H) (hk : MemLp k 2 μ) :
    H →ₗ[ℂ] Lp ℂ 2 μ where
  toFun u := (innerKernel_memLp μ k hk u).toLp (fun x => ⟪k x, u⟫_ℂ)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(innerKernel_memLp μ k hk (u+v)).coeFn_toLp,
      (innerKernel_memLp μ k hk u).coeFn_toLp, (innerKernel_memLp μ k hk v).coeFn_toLp,
      Lp.coeFn_add ((innerKernel_memLp μ k hk u).toLp _)
        ((innerKernel_memLp μ k hk v).toLp _)] with x hs hu hv ha
    change (innerKernel_memLp μ k hk (u+v)).toLp _ x = _
    rw [hs, ha]
    change ⟪k x, u + v⟫_ℂ = (innerKernel_memLp μ k hk u).toLp _ x +
      (innerKernel_memLp μ k hk v).toLp _ x
    rw [hu, hv, inner_add_right]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(innerKernel_memLp μ k hk (c • u)).coeFn_toLp,
      (innerKernel_memLp μ k hk u).coeFn_toLp,
      Lp.coeFn_smul c ((innerKernel_memLp μ k hk u).toLp _)] with x hs hu hc
    change (innerKernel_memLp μ k hk (c • u)).toLp _ x =
      (c • (innerKernel_memLp μ k hk u).toLp _) x
    rw [hs, hc]
    change ⟪k x, c • u⟫_ℂ = c * (innerKernel_memLp μ k hk u).toLp _ x
    rw [hu, inner_smul_right]

lemma l2KernelEvaluationLin_bound (μ : Measure X) (k : X → H) (hk : MemLp k 2 μ) (u : H) :
    ‖l2KernelEvaluationLin μ k hk u‖ ≤ (eLpNorm k 2 μ).toReal * ‖u‖ := by
  change ‖(innerKernel_memLp μ k hk u).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  have hle : eLpNorm (fun x => ⟪k x, u⟫_ℂ) 2 μ ≤
      eLpNorm (‖u‖ • (fun x => ‖k x‖)) 2 μ := by
    apply eLpNorm_mono_ae (hk.aestronglyMeasurable.inner aestronglyMeasurable_const)
    apply Filter.Eventually.of_forall
    intro x
    change ‖⟪k x, u⟫_ℂ‖ ≤ ‖‖u‖ * ‖k x‖‖
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    exact norm_inner_le_norm _ _
  have he : eLpNorm (‖u‖ • (fun x => ‖k x‖)) 2 μ =
      ENNReal.ofReal ‖u‖ * eLpNorm k 2 μ := by
    rw [eLpNorm_const_smul, eLpNorm_norm k hk.aestronglyMeasurable, ← ofReal_norm,
      Real.norm_of_nonneg (norm_nonneg _)]
  rw [he] at hle
  have hfinite : ENNReal.ofReal ‖u‖ * eLpNorm k 2 μ ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.eLpNorm_lt_top).ne
  have h := ENNReal.toReal_mono hfinite hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), mul_comm] at h
  exact h

/-- Bounded evaluation operator for an arbitrary square-integrable Hilbert kernel. -/
def l2KernelEvaluation (μ : Measure X) (k : X → H) (hk : MemLp k 2 μ) :
    H →L[ℂ] Lp ℂ 2 μ :=
  (l2KernelEvaluationLin μ k hk).mkContinuous (eLpNorm k 2 μ).toReal
    (l2KernelEvaluationLin_bound μ k hk)

lemma l2KernelEvaluation_coeFn (μ : Measure X) (k : X → H) (hk : MemLp k 2 μ) (u : H) :
    (l2KernelEvaluation μ k hk u : X → ℂ) =ᵐ[μ] fun x => ⟪k x, u⟫_ℂ :=
  (innerKernel_memLp μ k hk u).coeFn_toLp

/-- Exact Hilbert–Schmidt identity for the bounded kernel operator just constructed. -/
lemma l2KernelEvaluation_hilbertSchmidtEnergy {ι : Type*} [Countable ι]
    (μ : Measure X) (k : X → H) (hk : MemLp k 2 μ) (b : HilbertBasis ι ℂ H) :
    hilbertSchmidtEnergy (l2KernelEvaluation μ k hk) b =
      ∫⁻ x, ENNReal.ofReal (‖k x‖ ^ 2) ∂μ :=
  hilbertSchmidtEnergy_eq_lintegral_kernel μ _ b k hk.aestronglyMeasurable
    (l2KernelEvaluation_coeFn μ k hk)

lemma l2KernelEvaluation_hilbertSchmidtEnergy_lt_top {ι : Type*} [Countable ι]
    (μ : Measure X) (k : X → H) (hk : MemLp k 2 μ) (b : HilbertBasis ι ℂ H) :
    hilbertSchmidtEnergy (l2KernelEvaluation μ k hk) b < ⊤ := by
  rw [l2KernelEvaluation_hilbertSchmidtEnergy]
  have hi := hk.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

end HighDimPolya

end
end

/-! ## Agreement of the Fourier integral and Plancherel on integrable L² classes -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap InnerProductSpace

lemma fourierL2_integral_pairing {d : ℕ} (v : Lp ℂ 2 (volume : Measure (Ambient d)))
    {f : Ambient d → ℂ} (hf : Integrable f) (hvf : (v : Ambient d → ℂ) =ᵐ[volume] f)
    (φ : 𝓢(Ambient d, ℂ)) :
    (∫ x, φ x * (𝓕 v : Lp ℂ 2 volume) x) = ∫ x, φ x * 𝓕 f x := by
  have hp : (𝓕 (v : 𝓢'(Ambient d, ℂ))) φ = ∫ x, φ x * 𝓕 f x := by
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      integral_congr_ae (hvf.mono fun x hx => by rw [hx]), SchwartzMap.fourier_coe]
    have hL : Continuous fun p : Ambient d × Ambient d => (innerₗ (Ambient d)) p.1 p.2 := by
      simp only [innerₗ_apply_apply]
      fun_prop
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar hL
      (φ.integrable (μ := volume)) hf
    rw [flip_innerₗ] at h
    convert h using 1
  rw [Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply] at hp
  simpa only [smul_eq_mul] using hp

/-- The integral Fourier transform agrees a.e. with the `L²` isometry
for every integrable representative, not merely the Schwartz core. -/
lemma fourierL2_coeFn_of_integrable {d : ℕ} (v : Lp ℂ 2 (volume : Measure (Ambient d)))
    {f : Ambient d → ℂ} (hf : Integrable f) (hvf : (v : Ambient d → ℂ) =ᵐ[volume] f) :
    ((𝓕 v : Lp ℂ 2 volume) : Ambient d → ℂ) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) := by
    change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Ambient d)) f)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (show Continuous fun z : Ambient d × Ambient d => (innerₗ (Ambient d)) z.1 z.2 from by
        simp only [innerₗ_apply_apply]; fun_prop) hf
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 v : Lp ℂ 2 volume)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro g hg hgc
  let φ : 𝓢(Ambient d, ℂ) :=
    (hgc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
  have he (x : Ambient d) : φ x = (g x : ℂ) := rfl
  simpa only [he, Complex.real_smul, smul_eq_mul] using fourierL2_integral_pairing v hf hvf φ

/-- The manuscript's angular Fourier integral agrees with its actual Plancherel map. -/
lemma angularFourierL2_coeFn_of_integrable {d : ℕ}
    (v : Lp ℂ 2 (volume : Measure (Ambient d))) {f : Ambient d → ℂ}
    (hf : Integrable f) (hvf : (v : Ambient d → ℂ) =ᵐ[volume] f) :
    (angularFourierL2 d v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] angularFourier f := by
  change (Lp.compMeasurePreserving _ (angularDilation_measurePreserving d)
    (𝓕 v : Lp ℂ 2 volume) : Ambient d → ℂ) =ᵐ[_] _
  refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
  have h := (angularDilation_measurePreserving d).quasiMeasurePreserving.ae
    (fourierL2_coeFn_of_integrable v hf hvf)
  filter_upwards [h] with ξ hξ
  exact hξ.trans (angularFourier_eq_fourier f ξ).symm

end HighDimPolya

end
end

/-! ## Zero extension and complementary restrictions on L² -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}

/-- Extend an actual restricted-measure class by zero. -/
def zeroExtendL2 (hs : MeasurableSet s) : Lp ℂ 2 (μ.restrict s) →ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let hmem (f : Lp ℂ 2 (μ.restrict s)) : MemLp (s.indicator (f : X → ℂ)) 2 μ :=
    (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)
  let T (f : Lp ℂ 2 (μ.restrict s)) : Lp ℂ 2 μ := (hmem f).toLp _
  have hcongr {f g : X → ℂ} (h : f =ᵐ[μ.restrict s] g) : s.indicator f =ᵐ[μ] s.indicator g := by
    filter_upwards [(ae_restrict_iff' hs).1 h] with x hx
    by_cases hm : x ∈ s
    · simp only [indicator_of_mem hm, hx hm]
    · simp only [indicator_of_notMem hm]
  refine { toFun := T, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }
  · intro f g
    apply Lp.ext
    filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
      Lp.coeFn_add (T f) (T g), hcongr (Lp.coeFn_add f g)] with x ha hf hg ht hc
    change T (f + g) x = (T f + T g) x
    rw [ha, ht, Pi.add_apply, hf, hg, hc, indicator_add']
    rfl
  · intro c f
    apply Lp.ext
    filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp, Lp.coeFn_smul c (T f),
      hcongr (Lp.coeFn_smul c f)] with x ha hf ht hc
    change T (c • f) x = (c • T f) x
    rw [ha, ht, Pi.smul_apply, hf, hc]
    exact indicator_const_smul_apply s c (f : X → ℂ) x
  · intro f
    change ‖(hmem f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, Lp.norm_def]

theorem zeroExtendL2_coeFn (hs : MeasurableSet s) (f : Lp ℂ 2 (μ.restrict s)) :
    (zeroExtendL2 hs f : X → ℂ) =ᵐ[μ] s.indicator (f : X → ℂ) :=
  MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f))

/-- Removing a restriction followed by zero extension leaves precisely the
complementary restriction, extended by zero. -/
theorem sub_zeroExtend_restrict (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    f - zeroExtendL2 hs (LpToLpRestrictCLM X ℂ ℂ μ 2 s f) =
      zeroExtendL2 hs.compl (LpToLpRestrictCLM X ℂ ℂ μ 2 sᶜ f) := by
  apply Lp.ext
  let u := LpToLpRestrictCLM X ℂ ℂ μ 2 s f
  let v := LpToLpRestrictCLM X ℂ ℂ μ 2 sᶜ f
  filter_upwards [Lp.coeFn_sub f (zeroExtendL2 hs u), zeroExtendL2_coeFn hs u,
    zeroExtendL2_coeFn hs.compl v, (ae_restrict_iff' hs).1 (LpToLpRestrictCLM_coeFn ℂ s f),
    (ae_restrict_iff' hs.compl).1 (LpToLpRestrictCLM_coeFn ℂ sᶜ f)] with x hx hu hv h₁ h₂
  change (f - zeroExtendL2 hs u) x = zeroExtendL2 hs.compl v x
  rw [hx, Pi.sub_apply, hu, hv]
  by_cases hm : x ∈ s
  · rw [indicator_of_mem hm, indicator_of_notMem (show x ∉ sᶜ from fun h => h hm), h₁ hm, sub_self]
  · rw [indicator_of_notMem hm, indicator_of_mem (show x ∈ sᶜ from hm), h₂ hm, sub_zero]

end HighDimPolya

end
end

/-! ## Positive Fourier multiplier compression by Hilbert–Schmidt factorization

The factor is the square-root multiplier applied to the Fourier kernel
on `L²(Ω)`. Its adjoint product is a positive bounded operator, and its positive
diagonal trace equals the volume times the multiplier integral.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal

lemma planeWaveVector_real_sq_norm {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (ξ : Ambient d) :
    ‖planeWaveVector Ω ξ‖ ^ 2 = realVolume Ω := by
  have h := congrArg ENNReal.toReal (planeWaveVector_sq_norm Ω ξ)
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), realVolume, domainVolume] using h

/-- The vector-valued kernel of the square-root multiplier factor. -/
def positiveMultiplierKernel {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ) (ξ : Ambient d) : ComplexDomainL2 Ω :=
  (Real.sqrt (a ξ) : ℂ) • planeWaveVector Ω ξ

lemma positiveMultiplierKernel_sq_norm {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ) (ha : ∀ ξ, 0 ≤ a ξ)
    (ξ : Ambient d) : ‖positiveMultiplierKernel Ω a ξ‖ ^ 2 = realVolume Ω * a ξ := by
  rw [positiveMultiplierKernel, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (ha ξ), planeWaveVector_real_sq_norm, mul_comm]

lemma positiveMultiplierKernel_memLp {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ)
    (hc : Continuous a) (ha : ∀ ξ, 0 ≤ a ξ) (hi : Integrable a (angularFrequencyMeasure d)) :
    MemLp (positiveMultiplierKernel Ω a) 2 (angularFrequencyMeasure d) := by
  have hk : Continuous (positiveMultiplierKernel Ω a) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hc)).smul
      (continuous_planeWaveVector Ω))
  apply (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).2
  simp_rw [positiveMultiplierKernel_sq_norm Ω a ha]
  exact hi.const_mul _

/-- The real square-root factor on actual domain `L²` and full angular-frequency `L²`. -/
def positiveMultiplierFactor {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ)
    (hc : Continuous a) (ha : ∀ ξ, 0 ≤ a ξ) (hi : Integrable a (angularFrequencyMeasure d)) :
    ComplexDomainL2 Ω →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  l2KernelEvaluation _ (positiveMultiplierKernel Ω a)
    (positiveMultiplierKernel_memLp Ω a hc ha hi)

lemma positiveMultiplierFactor_coeFn {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ)
    (hc : Continuous a) (ha : ∀ ξ, 0 ≤ a ξ) (hi : Integrable a (angularFrequencyMeasure d))
    (u : ComplexDomainL2 Ω) :
    (positiveMultiplierFactor Ω a hc ha hi u : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (Real.sqrt (a ξ) : ℂ) * ⟪planeWaveVector Ω ξ, u⟫_ℂ := by
  refine (l2KernelEvaluation_coeFn (angularFrequencyMeasure d) (positiveMultiplierKernel Ω a)
    (positiveMultiplierKernel_memLp Ω a hc ha hi) u).mono fun ξ hξ => ?_
  change positiveMultiplierFactor Ω a hc ha hi u ξ =
    (Real.sqrt (a ξ) : ℂ) * ⟪planeWaveVector Ω ξ, u⟫_ℂ
  change positiveMultiplierFactor Ω a hc ha hi u ξ = ⟪positiveMultiplierKernel Ω a ξ, u⟫_ℂ at hξ
  rw [hξ, positiveMultiplierKernel, inner_smul_left, Complex.conj_ofReal]

/-- Adjoint-product compression, built from its verified square-root factor. -/
def positiveMultiplierCompression {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ)
    (hc : Continuous a) (ha : ∀ ξ, 0 ≤ a ξ) (hi : Integrable a (angularFrequencyMeasure d)) :
    ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  (adjoint (positiveMultiplierFactor Ω a hc ha hi)).comp (positiveMultiplierFactor Ω a hc ha hi)

lemma positiveMultiplierCompression_isPositive {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ)
    (hc : Continuous a) (ha : ∀ ξ, 0 ≤ a ξ) (hi : Integrable a (angularFrequencyMeasure d)) :
    (positiveMultiplierCompression Ω a hc ha hi).IsPositive :=
  isPositive_adjoint_comp_self _

/-- Positive diagonal trace of a positive operator in an actual Hilbert basis.
Finiteness and basis independence are proved for the compression below. -/
def positiveDiagonalTrace {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (Complex.re ⟪T (b i), b i⟫_ℂ)

lemma positiveMultiplierCompression_trace {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ)
    (hc : Continuous a) (ha : ∀ ξ, 0 ≤ a ξ) (hi : Integrable a (angularFrequencyMeasure d))
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    positiveDiagonalTrace (positiveMultiplierCompression Ω a hc ha hi) b =
      volume Ω * ENNReal.ofReal (∫ ξ, a ξ ∂angularFrequencyMeasure d) := by
  have htrace : positiveDiagonalTrace (positiveMultiplierCompression Ω a hc ha hi) b =
      hilbertSchmidtEnergy (positiveMultiplierFactor Ω a hc ha hi) b := by
    unfold positiveDiagonalTrace hilbertSchmidtEnergy
    apply tsum_congr
    intro i
    rw [positiveMultiplierCompression, comp_apply, adjoint_inner_left]
    change ENNReal.ofReal (RCLike.re ⟪positiveMultiplierFactor Ω a hc ha hi (b i),
      positiveMultiplierFactor Ω a hc ha hi (b i)⟫_ℂ) = _
    rw [inner_self_eq_norm_sq]
  rw [htrace, positiveMultiplierFactor, l2KernelEvaluation_hilbertSchmidtEnergy]
  simp_rw [positiveMultiplierKernel_sq_norm Ω a ha]
  have hV : 0 ≤ realVolume Ω := ENNReal.toReal_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul (realVolume Ω))
    (Filter.Eventually.of_forall fun ξ => mul_nonneg hV (ha ξ)),
    integral_const_mul, ENNReal.ofReal_mul hV]
  have hfinite : volume Ω ≠ ⊤ := by
    exact (show volume Ω < ⊤ from by simpa using (measure_lt_top (volume.restrict Ω) Set.univ)).ne
  rw [realVolume, domainVolume, ENNReal.ofReal_toReal hfinite]

/-- Domain Fourier kernel evaluated on every actual `L²(Ω)` class agrees
with the Plancherel transform of its zero extension. -/
lemma angularFourierL2_zeroExtend_coeFn {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (u : ComplexDomainL2 Ω) :
    (angularFourierL2 d (zeroExtendL2 hs u) : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ⟪planeWaveVector Ω ξ, u⟫_ℂ := by
  have hi : Integrable (Ω.indicator (u : Ambient d → ℂ)) :=
    (integrable_indicator_iff hs).2 (MemLp.integrable (by norm_num) (Lp.memLp u))
  refine (angularFourierL2_coeFn_of_integrable (zeroExtendL2 hs u) hi (zeroExtendL2_coeFn hs u)).trans ?_
  apply Filter.Eventually.of_forall
  intro ξ
  change angularFourier (Ω.indicator (u : Ambient d → ℂ)) ξ = ⟪planeWaveVector Ω ξ, u⟫_ℂ
  rw [angularFourier, L2.inner_def]
  have hind : (fun x => Complex.exp (-(↑(⟪x, ξ⟫_ℝ) * Complex.I)) * Ω.indicator (u : Ambient d → ℂ) x) =
      Ω.indicator (fun x => Complex.exp (-(↑(⟪x, ξ⟫_ℝ) * Complex.I)) * u x) := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  rw [hind, integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [planeWaveVector_coeFn Ω ξ] with x hx
  rw [hx, RCLike.inner_apply', planeWave_conj]

/-- The factor is exactly the square-root multiplier of the angular
Fourier transform of the zero extension. -/
lemma positiveMultiplierFactor_fourier {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ)
    (hc : Continuous a) (ha : ∀ ξ, 0 ≤ a ξ) (hi : Integrable a (angularFrequencyMeasure d))
    (u : ComplexDomainL2 Ω) :
    (positiveMultiplierFactor Ω a hc ha hi u : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (Real.sqrt (a ξ) : ℂ) * angularFourierL2 d (zeroExtendL2 hs u) ξ := by
  filter_upwards [positiveMultiplierFactor_coeFn Ω a hc ha hi u,
    angularFourierL2_zeroExtend_coeFn hs u] with ξ hfactor hfourier
  rw [hfactor, hfourier]

/-- Source characterization: the quadratic form of the compression is
precisely the Fourier multiplier form on zero-extended domain functions. -/
lemma positiveMultiplierCompression_quadratic {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ)
    (hc : Continuous a) (ha : ∀ ξ, 0 ≤ a ξ) (hi : Integrable a (angularFrequencyMeasure d))
    (u : ComplexDomainL2 Ω) :
    (⟪positiveMultiplierCompression Ω a hc ha hi u, u⟫_ℂ).re =
      ∫ ξ, a ξ * ‖angularFourierL2 d (zeroExtendL2 hs u) ξ‖ ^ 2 ∂angularFrequencyMeasure d := by
  rw [positiveMultiplierCompression, comp_apply, adjoint_inner_left]
  change RCLike.re ⟪positiveMultiplierFactor Ω a hc ha hi u,
    positiveMultiplierFactor Ω a hc ha hi u⟫_ℂ = _
  rw [L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [positiveMultiplierFactor_fourier hs a hc ha hi u] with ξ hξ
  rw [inner_self_eq_norm_sq, hξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (ha ξ)]

end HighDimPolya

end
end
