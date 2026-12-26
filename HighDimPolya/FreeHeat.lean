/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Forms.Dirichlet
public import HighDimPolya.Statement
import Mathlib.Tactic

/-! # The free heat semigroup

The coefficient in the counting bound is written in the statement using
the Gaussian kernel. We check its identification with the whole-space
heat semigroup pairing. We prove strong continuity, the semigroup law
and the contraction estimate, and identify the strong derivative at zero
on Schwartz functions with Mathlib's Laplacian.

The proof works in angular frequencies, so the multiplier of the Laplacian
is −|ξ|². The factor (2π)⁻ᵈ is in the Plancherel measure.
-/

@[expose] public section
noncomputable section
namespace DirichletPolya
open HighDimPolya MeasureTheory Filter Set
open scoped ENNReal NNReal Real Topology InnerProductSpace SchwartzMap
namespace FreeHeat
variable {d : ℕ}

abbrev State (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))
abbrev Frequency (d : ℕ) := Lp ℂ 2 (angularFrequencyMeasure d)

/-- The inverse change of frequency variable in Plancherel's theorem. -/
lemma angular_surjective (d : ℕ) : Function.Surjective (angularFourierL2 d) := by
  have hp : 0 < (2 * π : ℝ) := by positivity
  have hm : MeasurePreserving (fun ξ : Ambient d => (2 * π : ℝ) • ξ)
      volume (angularFrequencyMeasure d) := by
    refine ⟨measurable_const_smul _, ?_⟩
    rw [Measure.map_addHaar_smul volume hp.ne', finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hp d))]
    rfl
  intro g
  obtain ⟨f, hf⟩ := (Lp.fourierTransformₗᵢ (Ambient d) ℂ).surjective
    (Lp.compMeasurePreserving _ hm g)
  refine ⟨f, ?_⟩
  change Lp.compMeasurePreserving _ (angularDilation_measurePreserving d)
    ((Lp.fourierTransformₗᵢ (Ambient d) ℂ) f) = g
  rw [hf, ← Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
  exact Eventually.of_forall fun ξ => congrArg g (smul_inv_smul₀ hp.ne' ξ)

/-- Plancherel in the convention with phase −x · ξ. -/
def transform (d : ℕ) : State d ≃ₗᵢ[ℂ] Frequency d :=
  LinearIsometryEquiv.ofSurjective (angularFourierL2 d) (angular_surjective d)

def symbol (t : ℝ≥0) (ξ : Space d) : ℂ :=
  Real.exp (-(t : ℝ) * ‖ξ‖ ^ 2)

lemma symbol_bound (t : ℝ≥0) (ξ : Space d) : ‖symbol t ξ‖ ≤ 1 := by
  rw [symbol, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.coe_nonneg) (sq_nonneg _)

lemma mem_top (d : ℕ) (t : ℝ≥0) :
    MemLp (symbol (d := d) t) ⊤ (angularFrequencyMeasure d) := by
  have hc : Continuous (symbol (d := d) t) := by unfold symbol; fun_prop
  exact memLp_top_of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall (symbol_bound t))

/-- The free Euclidean heat semigroup on the whole space, defined by the
angular Fourier multiplier exp(−t |ξ|²). -/
def evolution (d : ℕ) (t : ℝ≥0) : State d →L[ℂ] State d :=
  (transform d).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((boundedMultiplier _ ((mem_top d t).toLp _)).comp
      (transform d).toLinearIsometry.toContinuousLinearMap)

lemma fourier_evolution (t : ℝ≥0) (u : State d) :
    (transform d (evolution d t u) : Space d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => symbol t ξ * transform d u ξ := by
  change (transform d ((transform d).symm
    (boundedMultiplier _ ((mem_top d t).toLp _) (transform d u))) :
      Space d → ℂ) =ᵐ[angularFrequencyMeasure d] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [boundedMultiplier_coeFn _ ((mem_top d t).toLp _) (transform d u),
    MemLp.coeFn_toLp (mem_top d t)] with ξ h hξ
  rw [h, hξ]

theorem evolution_zero (u : State d) : evolution d 0 u = u := by
  apply (transform d).injective
  apply Lp.ext
  filter_upwards [fourier_evolution 0 u] with ξ h
  simp only [h, symbol, NNReal.coe_zero, neg_zero, zero_mul, Real.exp_zero,
    Complex.ofReal_one, one_mul]

theorem evolution_add (s t : ℝ≥0) (u : State d) :
    evolution d (s + t) u = evolution d s (evolution d t u) := by
  apply (transform d).injective
  apply Lp.ext
  filter_upwards [fourier_evolution (s + t) u, fourier_evolution s (evolution d t u),
    fourier_evolution t u] with ξ h h₁ h₂
  simp only [h, h₁, h₂, symbol, NNReal.coe_add, neg_add, add_mul, Real.exp_add,
    Complex.ofReal_mul, mul_assoc]

theorem norm_evolution_le (t : ℝ≥0) (u : State d) : ‖evolution d t u‖ ≤ ‖u‖ := by
  rw [← (transform d).norm_map (evolution d t u), ← (transform d).norm_map u]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [fourier_evolution t u] with ξ h
  rw [h, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (symbol_bound _ _)

/-- The free heat content is the L² pairing of the indicator with its
evolution. No boundary condition enters the heat operator here. -/
theorem pairing {Ω : Set (Space d)} (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    let u : State d := indicatorConstLp 2 hs hf.ne 1
    (freeHeatContent Ω t : ℂ) = ⟪u, evolution d t u⟫_ℂ := by
  let u : State d := indicatorConstLp 2 hs hf.ne 1
  have hi : Integrable (Ω.indicator (fun _ => (1 : ℂ))) :=
    (integrableOn_const hf.ne).integrable_indicator hs
  have hu : (u : Space d → ℂ) =ᵐ[volume] Ω.indicator (fun _ => 1) := indicatorConstLp_coeFn
  have hF : (transform d u : Space d → ℂ) =ᵐ[angularFrequencyMeasure d]
      domainFourierIndicator Ω :=
    (angularFourierL2_coeFn_of_integrable u hi hu).trans
      (Eventually.of_forall fun ξ => (domainFourierIndicator_eq hs ξ).symm)
  change (freeHeatContent Ω t : ℂ) = ⟪u, evolution d t u⟫_ℂ
  rw [freeHeatContent_eq_angular_integral Ω hf ht, ← (transform d).inner_map_map,
    L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [fourier_evolution t u, hF] with ξ h hξ
  rw [h, hξ, ← smul_eq_mul (symbol t ξ), inner_smul_right, symbol,
    inner_self_eq_norm_sq_to_K, Complex.ofReal_mul, Complex.ofReal_pow]
  rfl

/-- Plancherel and dominated convergence turn pointwise convergence of
a Fourier error into strong convergence in the physical space. -/
lemma strong_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (u : ι → State d) (v b : State d) (e : ι → Space d → ℂ)
    (he : ∀ᶠ i in l, (transform d (u i - v) : Space d → ℂ) =ᵐ[angularFrequencyMeasure d] e i)
    (hb : ∀ᶠ i in l, ∀ᵐ ξ ∂angularFrequencyMeasure d, ‖e i ξ‖ ≤ 2 * ‖transform d b ξ‖)
    (hz : ∀ ξ, Tendsto (fun i => e i ξ) l (𝓝 0)) :
    Tendsto u l (𝓝 v) := by
  have hbound : Integrable (fun ξ => 4 * ‖transform d b ξ‖ ^ 2)
      (angularFrequencyMeasure d) :=
    ((Lp.memLp (transform d b)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul 4
  have hm : ∀ᶠ i in l, AEStronglyMeasurable (fun ξ => ‖e i ξ‖ ^ 2)
      (angularFrequencyMeasure d) := by
    filter_upwards [he] with i hi
    exact ((Lp.aestronglyMeasurable _).congr hi).norm.pow 2
  have hdom : ∀ᶠ i in l, ∀ᵐ ξ ∂angularFrequencyMeasure d,
      ‖‖e i ξ‖ ^ 2‖ ≤ 4 * ‖transform d b ξ‖ ^ 2 := by
    filter_upwards [hb] with i hi
    filter_upwards [hi] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [mul_pow, show (2 : ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (norm_nonneg _) hξ 2
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun i ξ => ‖e i ξ‖ ^ 2) (f := fun _ => (0 : ℝ)) _ hm hdom hbound
    (Eventually.of_forall fun ξ => by simpa using ((hz ξ).norm.pow 2))
  rw [integral_zero] at h
  have hn : Tendsto (fun i => ‖u i - v‖ ^ 2) l (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [he] with i hi
    rw [← (transform d).norm_map, ← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [hi] with ξ hξ
    rw [inner_self_eq_norm_sq, hξ]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hn.sqrt

/-- Strong continuity, including at time zero. -/
theorem continuous_evolution (u : State d) : Continuous fun t => evolution d t u := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine strong_limit (fun s => evolution d s u) (evolution d t u) u
    (fun s ξ => (symbol s ξ - symbol t ξ) * transform d u ξ) ?_ ?_ ?_
  · refine Eventually.of_forall fun s => ?_
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (transform d (evolution d s u)) (transform d (evolution d t u)),
      fourier_evolution s u, fourier_evolution t u]
      with ξ h h₁ h₂
    rw [h, Pi.sub_apply, h₁, h₂, sub_mul]
  · refine Eventually.of_forall fun s => Eventually.of_forall fun ξ => ?_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans ((add_le_add (symbol_bound _ _) (symbol_bound _ _)).trans
      (by norm_num))
  · intro ξ
    have hc : Continuous fun s => symbol s ξ := by unfold symbol; fun_prop
    simpa using ((hc.tendsto t).sub_const (symbol t ξ)).mul_const (transform d u ξ)

open LineDeriv Laplacian FourierTransform

/-- The symbol of Mathlib's Laplacian is −|ξ|² in angular frequencies. -/
lemma laplacian_symbol (f : 𝓢(Space d, ℂ)) (ξ : Space d) :
    angularFourier (Δ f : 𝓢(Space d, ℂ)) ξ = (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * angularFourier f ξ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hsum : angularFourier (Δ f : 𝓢(Space d, ℂ)) ξ =
      ∑ i, angularFourier (∂_{b i} (∂_{b i} f) : 𝓢(Space d, ℂ)) ξ := by
    rw [SchwartzMap.laplacian_eq_sum b]
    simp only [angularFourier_eq_fourier, ← SchwartzMap.fourier_coe, fourier_sum,
      sum_apply]
  rw [hsum, EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum,
    ← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [angularFourier_lineDeriv, angularFourier_lineDeriv]
  have hi : ⟪ξ, b i⟫_ℝ = ξ i := by
    rw [show b i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply _ _ i,
      EuclideanSpace.inner_single_right]
    simp
  rw [hi, Complex.ofReal_pow, ← mul_assoc, ← sq, mul_pow, Complex.I_sq]
  ring

lemma transform_laplacian (f : 𝓢(Space d, ℂ)) :
    (transform d ((Δ f).toLp 2 volume) : Space d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * transform d (f.toLp 2 volume) ξ := by
  change (angularFourierL2 d ((Δ f).toLp 2 volume) : Space d → ℂ) =ᵐ[angularFrequencyMeasure d]
    fun ξ => (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * angularFourierL2 d (f.toLp 2 volume) ξ
  filter_upwards [angularFourierL2_coeFn_schwartz (Δ f), angularFourierL2_coeFn_schwartz f]
    with ξ h₁ h₂
  rw [h₁, h₂, laplacian_symbol]

/-- Error in the difference quotient for a single frequency of squared norm a. -/
def remainder (a t : ℝ) : ℝ := t⁻¹ * (Real.exp (-t * a) - 1) + a

lemma remainder_zero (a : ℝ) : Tendsto (remainder a) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t * a)) (-a) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).neg.mul_const a).exp)
  have ht := (hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).add_const a
  unfold remainder
  simpa only [zero_add, neg_zero, zero_mul, Real.exp_zero, neg_add_cancel, smul_eq_mul] using ht

lemma remainder_bound {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    |remainder a t| ≤ a := by
  have he := Real.add_one_le_exp (-t * a)
  have he' := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) ha)
  have hlo : -a ≤ t⁻¹ * (Real.exp (-t * a) - 1) := by
    rw [le_inv_mul_iff₀ ht]
    linarith
  have hhi := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (sub_nonpos.mpr he')
  rw [remainder, abs_of_nonneg (by linarith)]
  linarith

/-- On Schwartz functions the strong right derivative at zero is the
ordinary Euclidean Laplacian, with no additional normalization factor. -/
theorem generator (f : 𝓢(Space d, ℂ)) :
    HasDerivWithinAt (fun t : ℝ => evolution d t.toNNReal (f.toLp 2 volume))
      ((Δ f).toLp 2 volume) (Ici 0) 0 := by
  let u : State d := f.toLp 2 volume
  let v : State d := (Δ f).toLp 2 volume
  have hv : (transform d v : Space d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * transform d u ξ := transform_laplacian f
  -- In frequency space the error in the difference quotient is dominated
  -- by the transform of the Laplacian.
  have hq : Tendsto (fun t : ℝ => t⁻¹ • (evolution d t.toNNReal u - u))
      (𝓝[>] 0) (𝓝 v) := by
    refine strong_limit _ _ v
      (fun t ξ => (remainder (‖ξ‖ ^ 2) t : ℂ) * transform d u ξ) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      let w := evolution d t.toNNReal u
      have hT : transform d (t⁻¹ • (w - u)) = t⁻¹ • transform d (w - u) :=
        (transform d).toLinearIsometry.toContinuousLinearMap.map_smul_of_tower t⁻¹ (w - u)
      rw [map_sub, hT, map_sub]
      filter_upwards [Lp.coeFn_sub ((t⁻¹ : ℝ) • (transform d w - transform d u)) (transform d v),
        Lp.coeFn_smul (t⁻¹ : ℝ) (transform d w - transform d u),
        Lp.coeFn_sub (transform d w) (transform d u), fourier_evolution t.toNNReal u, hv]
        with ξ h₀ h₁ h₂ h₃ h₄
      change (((t⁻¹ : ℝ) • (transform d w - transform d u) - transform d v) : Frequency d) ξ = _
      rw [h₀, Pi.sub_apply, h₁, Pi.smul_apply, Complex.real_smul, h₂, Pi.sub_apply, h₄]
      change transform d w ξ = _ at h₃
      rw [h₃, symbol, Real.coe_toNNReal _ ht'.le, remainder, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv]
      ring
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hv] with ξ hξ
      rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ξ‖)]
      exact (mul_le_mul_of_nonneg_right (remainder_bound (sq_nonneg _) ht) (norm_nonneg _)).trans
        (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (by norm_num))
    · intro ξ
      simpa using ((Complex.continuous_ofReal.tendsto _).comp
        (remainder_zero (‖ξ‖ ^ 2))).mul_const (transform d u ξ)
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext t
    simp [lt_iff_le_and_ne, ne_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope, hset]
  refine hq.congr' ?_
  exact Eventually.of_forall fun t => by simp [slope_def_module, u, evolution_zero]

end FreeHeat

/-- The normalized heat loss in the statements agrees with the free
semigroup pairing at precisely t = d/(8E). -/
theorem alpha_eq_heat_pairing {d : ℕ} (hd : 0 < d) {Ω : Set (Space d)}
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) {E : ℝ} (hE : 0 < E) :
    let u : FreeHeat.State d := indicatorConstLp 2 hs hf.ne 1
    let t := ((d : ℝ) / (8 * E)).toNNReal
    alpha Ω E = 1 - (⟪u, FreeHeat.evolution d t u⟫_ℂ).re / vol Ω := by
  have ht : 0 < (d : ℝ) / (8 * E) := by positivity
  have he := Real.coe_toNNReal _ ht.le
  have h := FreeHeat.pairing hs hf _ (ht.trans_eq he.symm)
  dsimp only at h ⊢
  rw [← h, Complex.ofReal_re, he]
  rfl

end DirichletPolya
end
end
