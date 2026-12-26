/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Forms.Spectrum
import Mathlib.Tactic

/-! # Complexification, gradient lift and shifted trial forms -/

/-! ## Complexification of the Dirichlet spectral trial space

The complex modes are the pointwise complexifications of the real
Dirichlet modes, with the same multiplicity index. Real and imaginary parts
of every low-energy vector have representatives in the closed form.
No radial compressed-multiplier spectrum is used in this module.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

def realPartL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := Complex.reCLM.compLpL 2 μ

def imagPartL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := Complex.imCLM.compLpL 2 μ

lemma complexifyL2_inner {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u v : Lp ℝ 2 μ) :
    ⟪complexifyL2 μ u, complexifyL2 μ v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, (inner ℝ (u x) (v x) : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [complexifyL2_coeFn μ u, complexifyL2_coeFn μ v] with x hu hv
      rw [hu, hv]
      simp
    _ = _ := integral_complex_ofReal

lemma complexifyL2_inner_re {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u : Lp ℝ 2 μ) (v : Lp ℂ 2 μ) :
    (⟪complexifyL2 μ u, v⟫_ℂ).re = ⟪u, realPartL2 μ v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  rw [← RCLike.re_eq_complex_re, ← integral_re (𝕜 := ℂ)
    (L2.integrable_inner (𝕜 := ℂ) (complexifyL2 μ u) v)]
  apply integral_congr_ae
  filter_upwards [complexifyL2_coeFn μ u, Complex.reCLM.coeFn_compLpL v] with x hu hv
  rw [hu]
  change (inner ℂ (u x : ℂ) (v x)).re = inner ℝ (u x) (realPartL2 μ v x)
  rw [show realPartL2 μ v x = (v x).re from hv]
  simp

lemma complexifyL2_inner_im {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u : Lp ℝ 2 μ) (v : Lp ℂ 2 μ) :
    (⟪complexifyL2 μ u, v⟫_ℂ).im = ⟪u, imagPartL2 μ v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  rw [← RCLike.im_eq_complex_im, ← integral_im (𝕜 := ℂ)
    (L2.integrable_inner (𝕜 := ℂ) (complexifyL2 μ u) v)]
  apply integral_congr_ae
  filter_upwards [complexifyL2_coeFn μ u, Complex.imCLM.coeFn_compLpL v] with x hu hv
  rw [hu]
  change (inner ℂ (u x : ℂ) (v x)).im = inner ℝ (u x) (imagPartL2 μ v x)
  rw [show imagPartL2 μ v x = (v x).im from hv]
  simp

lemma complexL2_decomposition {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v : Lp ℂ 2 μ) :
    complexifyL2 μ (realPartL2 μ v) + Complex.I • complexifyL2 μ (imagPartL2 μ v) = v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (complexifyL2 μ (realPartL2 μ v))
      (Complex.I • complexifyL2 μ (imagPartL2 μ v)),
    complexifyL2_coeFn μ (realPartL2 μ v),
    Lp.coeFn_smul Complex.I (complexifyL2 μ (imagPartL2 μ v)),
    complexifyL2_coeFn μ (imagPartL2 μ v),
    Complex.reCLM.coeFn_compLpL v, Complex.imCLM.coeFn_compLpL v] with x ha hr hs hi hre him
  rw [ha, Pi.add_apply, hr, hs, Pi.smul_apply, hi]
  change (realPartL2 μ v x : ℂ) + Complex.I * (imagPartL2 μ v x : ℂ) = v x
  rw [show realPartL2 μ v x = (v x).re from hre,
    show imagPartL2 μ v x = (v x).im from him, mul_comm]
  exact Complex.re_add_im (v x)

lemma complexL2_norm_sq_parts {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u v : Lp ℝ 2 μ) :
    ‖complexifyL2 μ u + Complex.I • complexifyL2 μ v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  simp only [complexifyL2_inner]
  simp [real_inner_comm, pow_two, Complex.mul_re]

def complexDirichletModeVector {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (i : DirichletMode Ω) : ComplexDomainL2 Ω :=
  complexifyL2 (volume.restrict Ω) (dirichletModeVector ho hf i)

lemma complexDirichletModeVector_orthonormal {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) :
    Orthonormal ℂ (complexDirichletModeVector ho hf) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [complexDirichletModeVector, complexDirichletModeVector, complexifyL2_inner,
    orthonormal_iff_ite.mp (dirichletModeVector_orthonormal ho hf)]
  split_ifs <;> simp

lemma complexDirichletModeVector_orthogonal_eq_bot {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) :
    (Submodule.span ℂ (range (complexDirichletModeVector ho hf)))ᗮ = ⊥ := by
  apply le_antisymm
  · intro v hv
    have hz (i : DirichletMode Ω) : ⟪complexDirichletModeVector ho hf i, v⟫_ℂ = 0 :=
      ((Submodule.span ℂ (range (complexDirichletModeVector ho hf))).mem_orthogonal v).mp hv
        _ (Submodule.subset_span ⟨i, rfl⟩)
    have hre : realPartL2 (volume.restrict Ω) v = 0 := by
      apply (realDirichletEigenbasis ho hf).repr.injective
      ext i
      rw [HilbertBasis.repr_apply_apply, realDirichletEigenbasis_apply,
        ← complexifyL2_inner_re]
      change (⟪complexDirichletModeVector ho hf i, v⟫_ℂ).re = _
      simp [hz]
    have him : imagPartL2 (volume.restrict Ω) v = 0 := by
      apply (realDirichletEigenbasis ho hf).repr.injective
      ext i
      rw [HilbertBasis.repr_apply_apply, realDirichletEigenbasis_apply,
        ← complexifyL2_inner_im]
      change (⟪complexDirichletModeVector ho hf i, v⟫_ℂ).im = _
      simp [hz]
    have hd := complexL2_decomposition (volume.restrict Ω) v
    rw [hre, him, map_zero, smul_zero, add_zero] at hd
    change v = 0
    exact hd.symm
  · exact bot_le

/-- A complete complex Hilbert basis with exactly the real multiplicity indices. -/
def complexDirichletEigenbasis {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) : HilbertBasis (DirichletMode Ω) ℂ (ComplexDomainL2 Ω) :=
  HilbertBasis.mkOfOrthogonalEqBot (complexDirichletModeVector_orthonormal ho hf)
    (complexDirichletModeVector_orthogonal_eq_bot ho hf)

lemma complexDirichletEigenbasis_apply {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (i : DirichletMode Ω) :
    complexDirichletEigenbasis ho hf i = complexDirichletModeVector ho hf i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

/-- The complex span of all actual modes at or below E. -/
def complexDirichletLowSpace {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (E : ℝ) : Submodule ℂ (ComplexDomainL2 Ω) :=
  Submodule.span ℂ (range (fun i : {i : DirichletMode Ω // i.energy ≤ E} =>
    complexDirichletModeVector ho hf i.val))

lemma complexDirichletLowSpace_finiteDimensional {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) :
    FiniteDimensional ℂ (complexDirichletLowSpace ho hf E) := by
  let := (finite_dirichletMode_le ho hf E).fintype
  exact FiniteDimensional.span_of_finite ℂ (finite_range _)

lemma complexDirichletLowSpace_finrank {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) :
    Module.finrank ℂ (complexDirichletLowSpace ho hf E) = realDirichletCount ho hf E := by
  let := (finite_dirichletMode_le ho hf E).fintype
  have hi := (complexDirichletModeVector_orthonormal ho hf).linearIndependent.comp
    (fun i : {i : DirichletMode Ω // i.energy ≤ E} => i.val) Subtype.val_injective
  calc
    _ = Fintype.card {i : DirichletMode Ω // i.energy ≤ E} := finrank_span_eq_card hi
    _ = _ := Set.fintypeCard_eq_ncard _

lemma smul_complexifyL2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (c : ℂ) (u : Lp ℝ 2 μ) :
    c • complexifyL2 μ u =
      complexifyL2 μ (c.re • u) + Complex.I • complexifyL2 μ (c.im • u) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul c (complexifyL2 μ u), complexifyL2_coeFn μ u,
    Lp.coeFn_add (complexifyL2 μ (c.re • u)) (Complex.I • complexifyL2 μ (c.im • u)),
    complexifyL2_coeFn μ (c.re • u), complexifyL2_coeFn μ (c.im • u),
    Lp.coeFn_smul Complex.I (complexifyL2 μ (c.im • u)),
    Lp.coeFn_smul c.re u, Lp.coeFn_smul c.im u] with x hc hu ha hr hi hI hcr hci
  rw [hc, Pi.smul_apply, hu, ha, Pi.add_apply, hr, hI, Pi.smul_apply, hi, hcr, hci,
    Pi.smul_apply, Pi.smul_apply]
  change c * (u x : ℂ) = (c.re * u x : ℝ) + Complex.I * (c.im * u x : ℝ)
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  calc
    _ = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * (u x : ℂ) := by
      rw [Complex.re_add_im]
    _ = _ := by ring

/-- Every complex low-energy vector is represented by actual real and imaginary
closed-form vectors. Its full gradient energy satisfies the spectral bound. -/
theorem complexDirichletLowSpace_closedForm {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) (v : ComplexDomainL2 Ω)
    (hv : v ∈ complexDirichletLowSpace ho hf E) :
    ∃ uR uI : dirichletGraph Ω,
      uR ∈ realDirichletLowSpace ho hf E ∧ uI ∈ realDirichletLowSpace ho hf E ∧
      v = complexifyL2 (volume.restrict Ω) (domainEmbedding Ω uR) +
        Complex.I • complexifyL2 (volume.restrict Ω) (domainEmbedding Ω uI) ∧
      graphEnergy Ω uR uR + graphEnergy Ω uI uI ≤ E * ‖v‖ ^ 2 := by
  classical
  let I := {i : DirichletMode Ω // i.energy ≤ E}
  let : Fintype I := (finite_dirichletMode_le ho hf E).fintype
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  let uR : dirichletGraph Ω := ∑ i : I, (c i).re • dirichletModeFormVector ho hf i.val
  let uI : dirichletGraph Ω := ∑ i : I, (c i).im • dirichletModeFormVector ho hf i.val
  have hR : uR ∈ realDirichletLowSpace ho hf E := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hI : uI ∈ realDirichletLowSpace ho hf E := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have he : (∑ i : I, c i • complexDirichletModeVector ho hf i.val) =
      complexifyL2 (volume.restrict Ω) (domainEmbedding Ω uR) +
        Complex.I • complexifyL2 (volume.restrict Ω) (domainEmbedding Ω uI) := by
    simp only [uR, uI, map_sum, map_smul, domainEmbedding_dirichletModeFormVector,
      complexDirichletModeVector, smul_complexifyL2]
    rw [Finset.sum_add_distrib, Finset.smul_sum]
  refine ⟨uR, uI, hR, hI, he, ?_⟩
  rw [he, complexL2_norm_sq_parts, mul_add]
  exact add_le_add (realDirichletLowSpace_energy_le ho hf E uR hR)
    (realDirichletLowSpace_energy_le ho hf E uI hI)

/-- The manuscript’s entire complex spectral trial space has dimension N(E), with
an actual closed-form representative and energy inequality for every vector. -/
theorem exists_complexDirichlet_inclusive_trial_space {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) :
    ∃ V : Submodule ℂ (ComplexDomainL2 Ω), FiniteDimensional ℂ V ∧
      Module.finrank ℂ V = realDirichletCount ho hf E ∧
      ∀ v ∈ V, ∃ uR uI : dirichletGraph Ω,
        uR ∈ realDirichletLowSpace ho hf E ∧ uI ∈ realDirichletLowSpace ho hf E ∧
        v = complexifyL2 (volume.restrict Ω) (domainEmbedding Ω uR) +
          Complex.I • complexifyL2 (volume.restrict Ω) (domainEmbedding Ω uI) ∧
        graphEnergy Ω uR uR + graphEnergy Ω uI uI ≤ E * ‖v‖ ^ 2 := by
  exact ⟨complexDirichletLowSpace ho hf E, complexDirichletLowSpace_finiteDimensional ho hf E,
    complexDirichletLowSpace_finrank ho hf E, complexDirichletLowSpace_closedForm ho hf E⟩

end HighDimPolya

end
end

/-! ## Fourier gradients on arbitrary finite-volume Dirichlet domains

Extend the Schwartz derivative identity through the closed form by
continuous plane-wave pairings. This retains the angular phase and measure.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap LineDeriv
open scoped InnerProductSpace SchwartzMap

lemma complexify_restrictL2 {d : ℕ} (Ω : Set (Ambient d)) (f : WholeL2 d) :
    complexifyL2 (volume.restrict Ω) (restrictL2 Ω f) =
      LpToLpRestrictCLM (Ambient d) ℂ ℂ volume 2 Ω (complexifyL2 volume f) := by
  apply Lp.ext
  filter_upwards [complexifyL2_coeFn (volume.restrict Ω) (restrictL2 Ω f),
    restrictL2_coeFn Ω f, LpToLpRestrictCLM_coeFn ℂ Ω (complexifyL2 volume f),
    (complexifyL2_coeFn volume f).restrict (s := Ω)] with x hc hr hres hf
  rw [hc, hres, hf, hr]

lemma zeroExtend_complexify_restrictL2 {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (f : WholeL2 d) (hz : restrictL2 Ωᶜ f = 0) :
    zeroExtendL2 hs (complexifyL2 (volume.restrict Ω) (restrictL2 Ω f)) =
      complexifyL2 volume f := by
  apply Lp.ext
  have hzero := (restrictL2_coeFn Ωᶜ f).symm.trans ((Lp.eq_zero_iff_ae_eq_zero).mp hz)
  filter_upwards [zeroExtendL2_coeFn hs (complexifyL2 (volume.restrict Ω) (restrictL2 Ω f)),
    complexifyL2_coeFn volume f,
    (ae_restrict_iff' hs).mp ((complexifyL2_coeFn (volume.restrict Ω)
      (restrictL2 Ω f)).trans ((restrictL2_coeFn Ω f).mono fun x hx => congrArg Complex.ofReal hx)),
    (ae_restrict_iff' hs.compl).mp hzero] with x he hc hin hout
  rw [he, hc]
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx, hin hx]
  · rw [indicator_of_notMem hx, hout hx]
    rfl

lemma complexSmoothCore_lineDeriv_apply {d : ℕ} {Ω : Set (Ambient d)}
    (u : smoothCore Ω) (v x : Ambient d) :
    (∂_{v} (complexSmoothCore u) : 𝓢(Ambient d, ℂ)) x =
      (fderiv ℝ (u : Ambient d → ℝ) x v : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd : HasFDerivAt (complexSmoothCore u : Ambient d → ℂ)
      (Complex.ofRealCLM.comp (fderiv ℝ (u : Ambient d → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (u.property.1.differentiable (by simp) x).hasFDerivAt
  rw [hd.fderiv]
  rfl

lemma complexSmoothCore_lineDeriv_toLp {d : ℕ} {Ω : Set (Ambient d)}
    (u : smoothCore Ω) (v : Ambient d) :
    (∂_{v} (complexSmoothCore u) : 𝓢(Ambient d, ℂ)).toLp 2 volume =
      complexifyL2 volume (smoothDeriv Ω v u) := by
  apply Lp.ext
  filter_upwards [(∂_{v} (complexSmoothCore u) : 𝓢(Ambient d, ℂ)).coeFn_toLp (p := 2) two_ne_zero volume,
    complexifyL2_coeFn volume (smoothDeriv Ω v u),
    (smoothCore_deriv_memLp u v).coeFn_toLp] with x hd hc hr
  rw [hd, hc]
  change (∂_{v} (complexSmoothCore u) : 𝓢(Ambient d, ℂ)) x =
    (((smoothCore_deriv_memLp u v).toLp _ : Ambient d → ℝ) x : ℂ)
  rw [hr, complexSmoothCore_lineDeriv_apply]

lemma planeWaveVector_inner_restrict_schwartz {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (f : 𝓢(Ambient d, ℂ)) (hf : ∀ x ∉ Ω, f x = 0) (ξ : Ambient d) :
    ⟪planeWaveVector Ω ξ, LpToLpRestrictCLM (Ambient d) ℂ ℂ volume 2 Ω
      (f.toLp 2 volume)⟫_ℂ = angularFourier f ξ := by
  rw [L2.inner_def, angularFourier]
  have hind : Ω.indicator (fun x : Ambient d =>
      Complex.exp (-(↑⟪x, ξ⟫_ℝ * Complex.I)) * f x) =
      fun x => Complex.exp (-(↑⟪x, ξ⟫_ℝ * Complex.I)) * f x := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hf x hx, mul_zero]
  rw [← hind, integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [planeWaveVector_coeFn Ω ξ,
    (LpToLpRestrictCLM_coeFn ℂ Ω (f.toLp 2 volume)).trans (f.coeFn_toLp (p := 2) two_ne_zero volume).restrict]
    with x hp hf'
  rw [hp, hf', RCLike.inner_apply', planeWave_conj]

/-- Pointwise kernel form of the weak derivative's actual Fourier transform. -/
theorem dirichletGradient_fourier_pairing {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)] (i : Fin d)
    (ξ : Ambient d) (u : dirichletGraph Ω) :
    ⟪planeWaveVector Ω ξ, complexifyL2 (volume.restrict Ω)
        (restrictL2 Ω (graphDeriv Ω i u))⟫_ℂ =
      (↑⟪ξ, coordinate i⟫_ℝ * Complex.I) *
        ⟪planeWaveVector Ω ξ, complexifyL2 (volume.restrict Ω)
          (domainEmbedding Ω u)⟫_ℂ := by
  refine (denseRange_smoothToGraph Ω).induction_on (p := fun w =>
    ⟪planeWaveVector Ω ξ, complexifyL2 (volume.restrict Ω)
        (restrictL2 Ω (graphDeriv Ω i w))⟫_ℂ =
      (↑⟪ξ, coordinate i⟫_ℝ * Complex.I) *
        ⟪planeWaveVector Ω ξ, complexifyL2 (volume.restrict Ω)
          (domainEmbedding Ω w)⟫_ℂ) u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro w
  rw [graphDeriv_smoothToGraph, complexify_restrictL2,
    ← complexSmoothCore_lineDeriv_toLp]
  have hD (x : Ambient d) (hx : x ∉ Ω) :
      (∂_{coordinate i} (complexSmoothCore w) : 𝓢(Ambient d, ℂ)) x = 0 := by
    rw [complexSmoothCore_lineDeriv_apply, smoothDeriv_zero_outside w _ hx,
      Complex.ofReal_zero]
  have hV (x : Ambient d) (hx : x ∉ Ω) : complexSmoothCore w x = 0 := by
    rw [complexSmoothCore_apply, smoothCore_zero_outside w hx, Complex.ofReal_zero]
  rw [planeWaveVector_inner_restrict_schwartz ho.measurableSet _ hD,
    angularFourier_lineDeriv]
  congr 1
  change angularFourier (complexSmoothCore w) ξ =
    ⟪planeWaveVector Ω ξ, complexifyL2 (volume.restrict Ω)
      (restrictL2 Ω (smoothValue Ω w))⟫_ℂ
  rw [complexify_restrictL2, ← complexSmoothCore_toLp,
    planeWaveVector_inner_restrict_schwartz ho.measurableSet _ hV]

/-- The Plancherel transform of every closed-form derivative equals
the unbounded angular multiplier i ξ_i times that of its actual value. -/
theorem formFourier_deriv_ae {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)] (i : Fin d)
    (u : dirichletGraph Ω) :
    (angularFourierL2 d (complexifyL2 volume (graphDeriv Ω i u)) : Ambient d → ℂ)
      =ᵐ[angularFrequencyMeasure d] fun ξ =>
        (↑⟪ξ, coordinate i⟫_ℝ * Complex.I) * formFourier Ω u ξ := by
  have hD := angularFourierL2_zeroExtend_coeFn ho.measurableSet
    (complexifyL2 (volume.restrict Ω) (restrictL2 Ω (graphDeriv Ω i u)))
  have hV := angularFourierL2_zeroExtend_coeFn ho.measurableSet
    (complexifyL2 (volume.restrict Ω) (domainEmbedding Ω u))
  rw [zeroExtend_complexify_restrictL2 ho.measurableSet _ (restrictL2_compl_graphDeriv
    ho.measurableSet u i)] at hD
  change (angularFourierL2 d (zeroExtendL2 ho.measurableSet
    (complexifyL2 (volume.restrict Ω) (restrictL2 Ω (graphValue Ω u)))) :
    Ambient d → ℂ) =ᵐ[_] _ at hV
  rw [zeroExtend_complexify_restrictL2 ho.measurableSet _ (restrictL2_compl_graphValue
    ho.measurableSet u)] at hV
  filter_upwards [hD, hV] with ξ hd hv
  change angularFourierL2 d (complexifyL2 volume (graphDeriv Ω i u)) ξ =
    (↑⟪ξ, coordinate i⟫_ℝ * Complex.I) *
      angularFourierL2 d (complexifyL2 volume (graphValue Ω u)) ξ
  rw [hd, hv, dirichletGradient_fourier_pairing ho i ξ u]

def complexFormValue {d : ℕ} (Ω : Set (Ambient d)) (uR uI : dirichletGraph Ω) :
    Lp ℂ 2 (volume : Measure (Ambient d)) :=
  complexifyL2 volume (graphValue Ω uR) + Complex.I • complexifyL2 volume (graphValue Ω uI)

def complexFormGradient {d : ℕ} (Ω : Set (Ambient d)) (i : Fin d)
    (uR uI : dirichletGraph Ω) : Lp ℂ 2 (volume : Measure (Ambient d)) :=
  complexifyL2 volume (graphDeriv Ω i uR) +
    Complex.I • complexifyL2 volume (graphDeriv Ω i uI)

def complexFormFourier {d : ℕ} (Ω : Set (Ambient d)) (uR uI : dirichletGraph Ω) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  angularFourierL2 d (complexFormValue Ω uR uI)

/-- The value is the zero extension, and its derivatives have the same
support. These are L² equalities on arbitrary measurable domains. -/
lemma complexFormValue_eq_zeroExtend {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (uR uI : dirichletGraph Ω) :
    complexFormValue Ω uR uI = zeroExtendL2 hs
      (complexifyL2 (volume.restrict Ω) (domainEmbedding Ω uR) +
        Complex.I • complexifyL2 (volume.restrict Ω) (domainEmbedding Ω uI)) := by
  rw [map_add, map_smul]
  change _ = zeroExtendL2 hs (complexifyL2 (volume.restrict Ω)
    (restrictL2 Ω (graphValue Ω uR))) + Complex.I • zeroExtendL2 hs
      (complexifyL2 (volume.restrict Ω) (restrictL2 Ω (graphValue Ω uI)))
  rw [zeroExtend_complexify_restrictL2 hs _ (restrictL2_compl_graphValue hs uR),
    zeroExtend_complexify_restrictL2 hs _ (restrictL2_compl_graphValue hs uI)]
  rfl

lemma complexFormGradient_eq_zeroExtend {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (i : Fin d) (uR uI : dirichletGraph Ω) :
    complexFormGradient Ω i uR uI = zeroExtendL2 hs
      (complexifyL2 (volume.restrict Ω) (restrictL2 Ω (graphDeriv Ω i uR)) +
        Complex.I • complexifyL2 (volume.restrict Ω) (restrictL2 Ω (graphDeriv Ω i uI))) := by
  rw [map_add, map_smul,
    zeroExtend_complexify_restrictL2 hs _ (restrictL2_compl_graphDeriv hs uR i),
    zeroExtend_complexify_restrictL2 hs _ (restrictL2_compl_graphDeriv hs uI i)]
  rfl

theorem complexFormFourier_deriv_ae {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)] (i : Fin d)
    (uR uI : dirichletGraph Ω) :
    (angularFourierL2 d (complexFormGradient Ω i uR uI) : Ambient d → ℂ)
      =ᵐ[angularFrequencyMeasure d] fun ξ =>
        (↑⟪ξ, coordinate i⟫_ℝ * Complex.I) * complexFormFourier Ω uR uI ξ := by
  let DR := angularFourierL2 d (complexifyL2 volume (graphDeriv Ω i uR))
  let DI := angularFourierL2 d (complexifyL2 volume (graphDeriv Ω i uI))
  have hd : angularFourierL2 d (complexFormGradient Ω i uR uI) = DR + Complex.I • DI := by
    simp only [complexFormGradient, map_add, map_smul, DR, DI]
  have hv : complexFormFourier Ω uR uI = formFourier Ω uR + Complex.I • formFourier Ω uI := by
    simp only [complexFormFourier, complexFormValue, map_add, map_smul]
    rfl
  rw [hd]
  filter_upwards [Lp.coeFn_add DR (Complex.I • DI), Lp.coeFn_smul Complex.I DI,
    formFourier_deriv_ae ho i uR, formFourier_deriv_ae ho i uI,
    Lp.coeFn_add (formFourier Ω uR) (Complex.I • formFourier Ω uI),
    Lp.coeFn_smul Complex.I (formFourier Ω uI)] with ξ ha hs hR hI hVa hVs
  rw [ha, Pi.add_apply, hs, Pi.smul_apply]
  change DR ξ + Complex.I * DI ξ = _
  change DR ξ = (↑⟪ξ, coordinate i⟫_ℝ * Complex.I) * formFourier Ω uR ξ at hR
  change DI ξ = (↑⟪ξ, coordinate i⟫_ℝ * Complex.I) * formFourier Ω uI ξ at hI
  rw [hR, hI, hv, hVa, Pi.add_apply, hVs, Pi.smul_apply]
  change _ = (↑⟪ξ, coordinate i⟫_ℝ * Complex.I) *
    (formFourier Ω uR ξ + Complex.I * formFourier Ω uI ξ)
  ring

lemma complexFormFourier_weight_eq_sum_ae {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)] (uR uI : dirichletGraph Ω) :
    (fun ξ => ‖ξ‖ ^ 2 * ‖complexFormFourier Ω uR uI ξ‖ ^ 2)
      =ᵐ[angularFrequencyMeasure d] fun ξ =>
        ∑ i : Fin d, ‖angularFourierL2 d (complexFormGradient Ω i uR uI) ξ‖ ^ 2 := by
  filter_upwards [ae_all_iff.mpr (fun i => complexFormFourier_deriv_ae ho i uR uI)] with ξ hξ
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hξ i, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_pow,
    coordinate, EuclideanSpace.inner_single_right]
  simp

theorem complexFormFourier_weight_integrable {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)] (uR uI : dirichletGraph Ω) :
    Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖complexFormFourier Ω uR uI ξ‖ ^ 2)
      (angularFrequencyMeasure d) := by
  have hi : Integrable (fun ξ =>
      ∑ i : Fin d, ‖angularFourierL2 d (complexFormGradient Ω i uR uI) ξ‖ ^ 2)
      (angularFrequencyMeasure d) :=
    integrable_finsetSum _ (fun i _ =>
      (Lp.memLp (angularFourierL2 d (complexFormGradient Ω i uR uI))).integrable_norm_pow
        (by decide : (2 : ℕ) ≠ 0))
  exact hi.congr (complexFormFourier_weight_eq_sum_ae ho uR uI).symm

/-- Full Plancherel energy of the complex closed-form vector, with the
unbounded weight |ξ|², rather than a frequency cutoff or a tail bound. -/
theorem complexFormFourier_weighted_norm_sq {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)] (uR uI : dirichletGraph Ω) :
    (∫ ξ, ‖ξ‖ ^ 2 * ‖complexFormFourier Ω uR uI ξ‖ ^ 2 ∂angularFrequencyMeasure d) =
      graphEnergy Ω uR uR + graphEnergy Ω uI uI := by
  rw [integral_congr_ae (complexFormFourier_weight_eq_sum_ae ho uR uI),
    integral_finsetSum _ (fun i _ =>
      (Lp.memLp (angularFourierL2 d (complexFormGradient Ω i uR uI))).integrable_norm_pow
        (by decide : (2 : ℕ) ≠ 0))]
  simp_rw [← complexL2_norm_sq, LinearIsometry.norm_map, complexFormGradient,
    complexL2_norm_sq_parts]
  rw [Finset.sum_add_distrib]
  simp only [graphEnergy, real_inner_self_eq_norm_sq]

/-- The spectral energy offset in the manuscript’s trial argument.
The only premise is membership in the inclusive Dirichlet low space. -/
theorem complexDirichletLowSpace_fourier_energy {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) (v : ComplexDomainL2 Ω)
    (hv : v ∈ complexDirichletLowSpace ho hf E) :
    ∃ uR uI : dirichletGraph Ω,
      v = complexifyL2 (volume.restrict Ω) (domainEmbedding Ω uR) +
        Complex.I • complexifyL2 (volume.restrict Ω) (domainEmbedding Ω uI) ∧
      complexFormValue Ω uR uI = zeroExtendL2 ho.measurableSet v ∧
      (∀ i : Fin d, ∃ w : ComplexDomainL2 Ω,
        complexFormGradient Ω i uR uI = zeroExtendL2 ho.measurableSet w) ∧
      Integrable (fun ξ => (‖ξ‖ ^ 2 - E) * ‖complexFormFourier Ω uR uI ξ‖ ^ 2)
        (angularFrequencyMeasure d) ∧
      (∫ ξ, (‖ξ‖ ^ 2 - E) * ‖complexFormFourier Ω uR uI ξ‖ ^ 2
        ∂angularFrequencyMeasure d) ≤ 0 := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  obtain ⟨uR, uI, _, _, he, henergy⟩ := complexDirichletLowSpace_closedForm ho hf E v hv
  have hvalue : complexFormValue Ω uR uI = zeroExtendL2 ho.measurableSet v := by
    rw [he, complexFormValue_eq_zeroExtend ho.measurableSet]
  have hmass : (∫ ξ, ‖complexFormFourier Ω uR uI ξ‖ ^ 2 ∂angularFrequencyMeasure d) =
      ‖v‖ ^ 2 := by
    rw [← complexL2_norm_sq, complexFormFourier, LinearIsometry.norm_map,
      hvalue, LinearIsometry.norm_map]
  have hmi := (Lp.memLp (complexFormFourier Ω uR uI)).integrable_norm_pow
    (by decide : (2 : ℕ) ≠ 0)
  have hi := (complexFormFourier_weight_integrable ho uR uI).sub (hmi.const_mul E)
  have hid : (fun ξ => (‖ξ‖ ^ 2 - E) * ‖complexFormFourier Ω uR uI ξ‖ ^ 2) =
      fun ξ => ‖ξ‖ ^ 2 * ‖complexFormFourier Ω uR uI ξ‖ ^ 2 -
        E * ‖complexFormFourier Ω uR uI ξ‖ ^ 2 := by
    funext ξ
    ring
  refine ⟨uR, uI, he, hvalue, ?_, hid ▸ hi, ?_⟩
  · intro i
    exact ⟨_, complexFormGradient_eq_zeroExtend ho.measurableSet i uR uI⟩
  · rw [hid, integral_sub (complexFormFourier_weight_integrable ho uR uI) (hmi.const_mul E),
      integral_const_mul, complexFormFourier_weighted_norm_sq ho, hmass]
    linarith

end HighDimPolya

end
end

/-! ## The finite-dimensional first-derivative lift

The derivative map uses the unique orthonormal coefficients of the actual
inclusive Dirichlet modes. It is complex linear, with values in domain L².
The lift therefore preserves support and dimension on the entire trial space.
The present module treats zero translation; shifted modulation is separate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

/-- Canonical derivative of the inclusive spectral projection. -/
def complexLowGradient {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (E : ℝ) (i : Fin d) :
    ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω := by
  letI := (finite_dirichletMode_le ho hf E).fintype
  exact ∑ j : {j : DirichletMode Ω // j.energy ≤ E},
    (innerSL ℂ (complexDirichletModeVector ho hf j.val)).smulRight
      (complexifyL2 (volume.restrict Ω)
        (restrictL2 Ω (graphDeriv Ω i (dirichletModeFormVector ho hf j.val))))

lemma complexLowGradient_apply {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (E : ℝ) (i : Fin d) (v : ComplexDomainL2 Ω) :
    complexLowGradient ho hf E i v =
      @Finset.sum {j : DirichletMode Ω // j.energy ≤ E} (ComplexDomainL2 Ω) _
        (by letI := (finite_dirichletMode_le ho hf E).fintype; exact Finset.univ)
        (fun j => ⟪complexDirichletModeVector ho hf j.val, v⟫_ℂ •
          complexifyL2 (volume.restrict Ω)
            (restrictL2 Ω (graphDeriv Ω i (dirichletModeFormVector ho hf j.val)))) := by
  simp [complexLowGradient, sum_apply]

lemma complexLowGradient_mode {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (E : ℝ) (i : Fin d)
    (j : {j : DirichletMode Ω // j.energy ≤ E}) :
    complexLowGradient ho hf E i (complexDirichletModeVector ho hf j.val) =
      complexifyL2 (volume.restrict Ω)
        (restrictL2 Ω (graphDeriv Ω i (dirichletModeFormVector ho hf j.val))) := by
  classical
  let := (finite_dirichletMode_le ho hf E).fintype
  have horth : Orthonormal ℂ (fun j : {j : DirichletMode Ω // j.energy ≤ E} =>
      complexDirichletModeVector ho hf j.val) :=
    (complexDirichletModeVector_orthonormal ho hf).comp Subtype.val Subtype.val_injective
  rw [complexLowGradient_apply]
  simp only [orthonormal_iff_ite.mp horth, ite_smul, one_smul, zero_smul]
  simp

/-- Pointwise Fourier derivative pairing for the whole complex trial space. -/
theorem complexLowGradient_fourier_pairing {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) [IsFiniteMeasure (volume.restrict Ω)]
    (E : ℝ) (i : Fin d) (ξ : Ambient d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E) :
    ⟪planeWaveVector Ω ξ, complexLowGradient ho hf E i v⟫_ℂ =
      (↑⟪ξ, coordinate i⟫_ℝ * Complex.I) * ⟪planeWaveVector Ω ξ, v⟫_ℂ := by
  refine Submodule.span_induction
    (p := fun v _ => ⟪planeWaveVector Ω ξ, complexLowGradient ho hf E i v⟫_ℂ =
      (↑⟪ξ, coordinate i⟫_ℝ * Complex.I) * ⟪planeWaveVector Ω ξ, v⟫_ℂ)
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, rfl⟩
    rw [complexLowGradient_mode]
    have h := dirichletGradient_fourier_pairing ho i ξ (dirichletModeFormVector ho hf j.val)
    rw [domainEmbedding_dirichletModeFormVector] at h
    exact h
  · simp
  · intro u v _ _ hu hv
    rw [map_add, inner_add_right, hu, hv, inner_add_right, mul_add]
  · intro c u _ hu
    rw [map_smul, inner_smul_right, hu, inner_smul_right]
    ring

/-- Actual Fourier multiplier identity on every vector in the inclusive space. -/
theorem complexLowGradient_fourier_ae {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) (i : Fin d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E) :
    (domainFourierIsometry ho.measurableSet (complexLowGradient ho hf E i v) :
      Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ =>
        (↑⟪ξ, coordinate i⟫_ℝ * Complex.I) * domainFourierIsometry ho.measurableSet v ξ := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  filter_upwards [angularFourierL2_zeroExtend_coeFn ho.measurableSet
    (complexLowGradient ho hf E i v), angularFourierL2_zeroExtend_coeFn ho.measurableSet v]
    with ξ hD hV
  change domainFourierIsometry ho.measurableSet (complexLowGradient ho hf E i v) ξ =
    ⟪planeWaveVector Ω ξ, complexLowGradient ho hf E i v⟫_ℂ at hD
  change domainFourierIsometry ho.measurableSet v ξ = ⟪planeWaveVector Ω ξ, v⟫_ℂ at hV
  rw [hD, hV, complexLowGradient_fourier_pairing ho hf E i ξ v hv]

/-- Position-space lift: the value and selected actual first derivatives. -/
def dirichletGradientLift {d K : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (E R : ℝ) (e : Fin K → Fin d) :
    ComplexDomainL2 Ω →ₗ[ℂ] PiLp 2 (fun _ : Fin (K + 1) => ComplexDomainL2 Ω) where
  toFun v := WithLp.toLp 2 (Fin.cases ((Real.sqrt 2 : ℂ)⁻¹ • v)
    (fun j => (-Complex.I / ((Real.sqrt 2 : ℂ) * (R : ℂ))) •
      complexLowGradient ho hf E (e j) v))
  map_add' u v := by
    apply PiLp.ext
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp
    · simp [map_add]
  map_smul' c v := by
    apply PiLp.ext
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [smul_comm c]
    · simp [map_smul, smul_comm c]

lemma dirichletGradientLift_zero {d K : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (E R : ℝ) (e : Fin K → Fin d) (v : ComplexDomainL2 Ω) :
    dirichletGradientLift ho hf E R e v 0 = (Real.sqrt 2 : ℂ)⁻¹ • v := rfl

lemma dirichletGradientLift_succ {d K : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (E R : ℝ) (e : Fin K → Fin d) (v : ComplexDomainL2 Ω) (j : Fin K) :
    dirichletGradientLift ho hf E R e v j.succ =
      (-Complex.I / ((Real.sqrt 2 : ℂ) * (R : ℂ))) • complexLowGradient ho hf E (e j) v := rfl

lemma dirichletGradientLift_injective {d K : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (E R : ℝ) (e : Fin K → Fin d) :
    Function.Injective (dirichletGradientLift ho hf E R e) := by
  intro u v h
  have he := congrArg (fun w : PiLp 2 (fun _ : Fin (K + 1) => ComplexDomainL2 Ω) => w 0) h
  rw [dirichletGradientLift_zero, dirichletGradientLift_zero] at he
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  exact (smul_right_injective _ (inv_ne_zero hn)) he

/-- The lift retains the inclusive count as its complex dimension. -/
theorem dirichletGradientLift_finrank {d K : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (E R : ℝ) (e : Fin K → Fin d) :
    Module.finrank ℂ ((complexDirichletLowSpace ho hf E).map
      (dirichletGradientLift ho hf E R e)) = realDirichletCount ho hf E := by
  rw [← (Submodule.equivMapOfInjective (dirichletGradientLift ho hf E R e)
    (dirichletGradientLift_injective ho hf E R e) (complexDirichletLowSpace ho hf E)).finrank_eq]
  exact complexDirichletLowSpace_finrank ho hf E

/-- The zeroth Fourier component is the value divided by sqrt(2). -/
lemma dirichletGradientLift_fourier_zero {d K : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (E R : ℝ) (e : Fin K → Fin d) (v : ComplexDomainL2 Ω) :
    (domainFourierIsometry ho.measurableSet (dirichletGradientLift ho hf E R e v 0) :
      Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ =>
        (Real.sqrt 2 : ℂ)⁻¹ * domainFourierIsometry ho.measurableSet v ξ := by
  rw [dirichletGradientLift_zero, map_smul]
  exact Lp.coeFn_smul _ _

/-- The remaining Fourier components are exactly ξ_e/(sqrt(2) R) times
the Fourier value. This is the manuscript’s sqrt(B) a lift at zero shift. -/
theorem dirichletGradientLift_fourier_succ {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (v : ComplexDomainL2 Ω)
    (hv : v ∈ complexDirichletLowSpace ho hf E) (j : Fin K) :
    (domainFourierIsometry ho.measurableSet (dirichletGradientLift ho hf E R e v j.succ) :
      Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ =>
        ((⟪ξ, coordinate (e j)⟫_ℝ / (Real.sqrt 2 * R) : ℝ) : ℂ) *
          domainFourierIsometry ho.measurableSet v ξ := by
  rw [dirichletGradientLift_succ, map_smul]
  filter_upwards [Lp.coeFn_smul (-Complex.I / ((Real.sqrt 2 : ℂ) * (R : ℂ)))
    (domainFourierIsometry ho.measurableSet (complexLowGradient ho hf E (e j) v)),
    complexLowGradient_fourier_ae ho hf E (e j) v hv] with ξ hs hd
  rw [hs, Pi.smul_apply, hd]
  change (-Complex.I / ((Real.sqrt 2 : ℂ) * (R : ℂ))) *
    ((↑⟪ξ, coordinate (e j)⟫_ℝ * Complex.I) *
      domainFourierIsometry ho.measurableSet v ξ) = _
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  have htwo : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [Complex.ofReal_div, Complex.ofReal_mul]
  field_simp
  simp

end HighDimPolya

end
end

/-! ## Support-preserving modulation and angular Fourier translation

The multiplier is exp(-i x·r) on domain L². Its Fourier image is û(ξ+r),
with the same angular measure. The energy identity uses the closed-form
Dirichlet spectral space, rather than an assumed shifted trace estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

lemma modulationSymbol_memLp {d : ℕ} (Ω : Set (Ambient d)) (r : Ambient d) :
    MemLp (planeWave (-r)) ⊤ (volume.restrict Ω) :=
  memLp_top_of_bound
    (show Continuous (planeWave (-r)) from by unfold planeWave; fun_prop).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun x => (planeWave_norm (-r) x).le)

def modulationSymbol {d : ℕ} (Ω : Set (Ambient d)) (r : Ambient d) :
    Lp ℂ ⊤ (volume.restrict Ω) :=
  (modulationSymbol_memLp Ω r).toLp (planeWave (-r))

lemma modulationSymbol_coeFn {d : ℕ} (Ω : Set (Ambient d)) (r : Ambient d) :
    (modulationSymbol Ω r : Ambient d → ℂ) =ᵐ[volume.restrict Ω] planeWave (-r) :=
  (modulationSymbol_memLp Ω r).coeFn_toLp

/-- Position modulation on the restricted-measure space. -/
def domainModulation {d : ℕ} (Ω : Set (Ambient d)) (r : Ambient d) :
    ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  boundedMultiplier (volume.restrict Ω) (modulationSymbol Ω r)

lemma domainModulation_coeFn {d : ℕ} (Ω : Set (Ambient d)) (r : Ambient d)
    (v : ComplexDomainL2 Ω) :
    (domainModulation Ω r v : Ambient d → ℂ) =ᵐ[volume.restrict Ω]
      fun x => planeWave (-r) x * v x := by
  filter_upwards [boundedMultiplier_coeFn (volume.restrict Ω) (modulationSymbol Ω r) v,
    modulationSymbol_coeFn Ω r] with x hmul hs
  rw [show domainModulation Ω r v x = modulationSymbol Ω r x * v x from hmul, hs]

lemma domainModulation_norm {d : ℕ} (Ω : Set (Ambient d)) (r : Ambient d)
    (v : ComplexDomainL2 Ω) :
    ‖domainModulation Ω r v‖ = ‖v‖ := by
  have hsq : ‖domainModulation Ω r v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [complexL2_norm_sq, complexL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [domainModulation_coeFn Ω r v] with x hx
    rw [hx, norm_mul, planeWave_norm, one_mul]
  nlinarith [norm_nonneg (domainModulation Ω r v), norm_nonneg v]

lemma domainModulation_injective {d : ℕ} (Ω : Set (Ambient d)) (r : Ambient d) :
    Function.Injective (domainModulation Ω r) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change domainModulation Ω r v = 0 at hv
  have hn := domainModulation_norm Ω r v
  rw [hv, norm_zero] at hn
  exact norm_eq_zero.mp hn.symm

/-- The exact kernel shift has a plus sign in frequency. -/
lemma planeWaveVector_inner_domainModulation {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (r ξ : Ambient d) (v : ComplexDomainL2 Ω) :
    ⟪planeWaveVector Ω ξ, domainModulation Ω r v⟫_ℂ =
      ⟪planeWaveVector Ω (ξ + r), v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [planeWaveVector_coeFn Ω ξ, planeWaveVector_coeFn Ω (ξ + r),
    domainModulation_coeFn Ω r v] with x hξ hξr hm
  rw [hξ, hξr, hm]
  simp only [RCLike.inner_apply', planeWave_conj]
  rw [planeWave, inner_neg_right, Complex.ofReal_neg, neg_mul,
    ← mul_assoc, ← Complex.exp_add, inner_add_right, Complex.ofReal_add]
  congr 2
  ring

def frequencyTranslation (d : ℕ) (r : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) →ₗᵢ[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun ξ => ξ + r)
    (measurePreserving_add_right (angularFrequencyMeasure d) r)

lemma frequencyTranslation_coeFn {d : ℕ} (r : Ambient d)
    (u : Lp ℂ 2 (angularFrequencyMeasure d)) :
    (frequencyTranslation d r u : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => u (ξ + r) :=
  Lp.coeFn_compMeasurePreserving u
    (measurePreserving_add_right (angularFrequencyMeasure d) r)

/-- Translation of the Plancherel image, as an L² equality. -/
theorem domainModulation_fourier {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    (v : ComplexDomainL2 Ω) :
    domainFourierIsometry hs (domainModulation Ω r v) =
      frequencyTranslation d r (domainFourierIsometry hs v) := by
  apply Lp.ext
  filter_upwards [angularFourierL2_zeroExtend_coeFn hs (domainModulation Ω r v),
    frequencyTranslation_coeFn r (domainFourierIsometry hs v),
    (measurePreserving_add_right (angularFrequencyMeasure d) r).quasiMeasurePreserving.ae
      (angularFourierL2_zeroExtend_coeFn hs v)] with ξ hmod ht hv
  change domainFourierIsometry hs (domainModulation Ω r v) ξ =
    ⟪planeWaveVector Ω ξ, domainModulation Ω r v⟫_ℂ at hmod
  change domainFourierIsometry hs v (ξ + r) =
    ⟪planeWaveVector Ω (ξ + r), v⟫_ℂ at hv
  rw [hmod, ht, hv, planeWaveVector_inner_domainModulation]

theorem domainModulation_fourier_coeFn {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    (v : ComplexDomainL2 Ω) :
    (domainFourierIsometry hs (domainModulation Ω r v) : Ambient d → ℂ)
      =ᵐ[angularFrequencyMeasure d] fun ξ => domainFourierIsometry hs v (ξ + r) := by
  rw [domainModulation_fourier hs]
  exact frequencyTranslation_coeFn r _

/-- The shifted Fourier energy of every actual inclusive trial vector.
No restriction on the size or direction of the real translation is needed. -/
theorem complexDirichletLowSpace_shifted_fourier_energy {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) (r : Ambient d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E) :
    Integrable (fun ξ => (‖ξ + r‖ ^ 2 - E) *
      ‖domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ‖ ^ 2)
      (angularFrequencyMeasure d) ∧
    (∫ ξ, (‖ξ + r‖ ^ 2 - E) *
      ‖domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ‖ ^ 2
      ∂angularFrequencyMeasure d) ≤ 0 := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  obtain ⟨uR, uI, _, hval, _, hi, he⟩ :=
    complexDirichletLowSpace_fourier_energy ho hf E v hv
  have hfour : complexFormFourier Ω uR uI = domainFourierIsometry ho.measurableSet v := by
    rw [complexFormFourier, hval]
    rfl
  rw [hfour] at hi he
  have hshift := hi.comp_add_right r
  have hae : (fun ξ => (‖ξ + r‖ ^ 2 - E) *
      ‖domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ‖ ^ 2)
      =ᵐ[angularFrequencyMeasure d] fun ξ => (‖ξ + r‖ ^ 2 - E) *
        ‖domainFourierIsometry ho.measurableSet v (ξ + r)‖ ^ 2 :=
    (domainModulation_fourier_coeFn ho.measurableSet r v).mono fun ξ hξ => by
      dsimp only at hξ ⊢
      rw [hξ]
  refine ⟨hshift.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add_right_eq_self
    (fun ξ => (‖ξ‖ ^ 2 - E) * ‖domainFourierIsometry ho.measurableSet v ξ‖ ^ 2) r]
  exact he

end HighDimPolya

end
end

/-! ## The first-derivative lift at every real shift

The selected derivative component is the modulated derivative minus i r_e
times the modulated value. Its Fourier coefficient is ξ_e û(ξ+r). All vectors
are domain L² classes, and the whole inclusive trial space retains its dimension.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

def shiftedDirichletGradientLift {d K : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (E R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    ComplexDomainL2 Ω →ₗ[ℂ] PiLp 2 (fun _ : Fin (K + 1) => ComplexDomainL2 Ω) where
  toFun v := WithLp.toLp 2 (Fin.cases ((Real.sqrt 2 : ℂ)⁻¹ • domainModulation Ω r v)
    (fun j => (-Complex.I / ((Real.sqrt 2 : ℂ) * (R : ℂ))) •
      domainModulation Ω r (complexLowGradient ho hf E (e j) v) -
      ((⟪r, coordinate (e j)⟫_ℝ / (Real.sqrt 2 * R) : ℝ) : ℂ) •
        domainModulation Ω r v))
  map_add' u v := by
    apply PiLp.ext
    intro k
    refine Fin.cases ?_ (fun j => ?_) k <;> simp [map_add, add_sub_add_comm]
  map_smul' c v := by
    apply PiLp.ext
    intro k
    refine Fin.cases ?_ (fun j => ?_) k <;> simp [map_smul, smul_sub, smul_comm c]

lemma shiftedDirichletGradientLift_zero {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E R : ℝ) (e : Fin K → Fin d)
    (r : Ambient d) (v : ComplexDomainL2 Ω) :
    shiftedDirichletGradientLift ho hf E R e r v 0 =
      (Real.sqrt 2 : ℂ)⁻¹ • domainModulation Ω r v := rfl

lemma shiftedDirichletGradientLift_succ {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E R : ℝ) (e : Fin K → Fin d)
    (r : Ambient d) (v : ComplexDomainL2 Ω) (j : Fin K) :
    shiftedDirichletGradientLift ho hf E R e r v j.succ =
      (-Complex.I / ((Real.sqrt 2 : ℂ) * (R : ℂ))) •
        domainModulation Ω r (complexLowGradient ho hf E (e j) v) -
      ((⟪r, coordinate (e j)⟫_ℝ / (Real.sqrt 2 * R) : ℝ) : ℂ) •
        domainModulation Ω r v := rfl

lemma shiftedDirichletGradientLift_injective {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E R : ℝ) (e : Fin K → Fin d)
    (r : Ambient d) : Function.Injective (shiftedDirichletGradientLift ho hf E R e r) := by
  intro u v h
  have he := congrArg (fun w : PiLp 2 (fun _ : Fin (K + 1) => ComplexDomainL2 Ω) => w 0) h
  rw [shiftedDirichletGradientLift_zero, shiftedDirichletGradientLift_zero] at he
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  exact domainModulation_injective Ω r ((smul_right_injective _ (inv_ne_zero hn)) he)

theorem shiftedDirichletGradientLift_finrank {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E R : ℝ) (e : Fin K → Fin d)
    (r : Ambient d) :
    Module.finrank ℂ ((complexDirichletLowSpace ho hf E).map
      (shiftedDirichletGradientLift ho hf E R e r)) = realDirichletCount ho hf E := by
  rw [← (Submodule.equivMapOfInjective (shiftedDirichletGradientLift ho hf E R e r)
    (shiftedDirichletGradientLift_injective ho hf E R e r)
      (complexDirichletLowSpace ho hf E)).finrank_eq]
  exact complexDirichletLowSpace_finrank ho hf E

/-- The unnormalized source vector sqrt(B) a, with its literal constants. -/
def gradientLiftCoordinates {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (ξ : Ambient d) : PiLp 2 (fun _ : Fin (K + 1) => ℂ) :=
  WithLp.toLp 2 (Fin.cases ((Real.sqrt 2 : ℂ)⁻¹)
    (fun j => ((⟪ξ, coordinate (e j)⟫_ℝ / (Real.sqrt 2 * R) : ℝ) : ℂ)))

lemma gradientLiftCoordinates_zero {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (ξ : Ambient d) : gradientLiftCoordinates R e ξ 0 = (Real.sqrt 2 : ℂ)⁻¹ := rfl

lemma gradientLiftCoordinates_succ {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (ξ : Ambient d) (j : Fin K) : gradientLiftCoordinates R e ξ j.succ =
      ((⟪ξ, coordinate (e j)⟫_ℝ / (Real.sqrt 2 * R) : ℝ) : ℂ) := rfl

/-- Every Fourier component has the source coefficient, on every trial vector. -/
theorem shiftedDirichletGradientLift_fourier_pairing {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) [IsFiniteMeasure (volume.restrict Ω)]
    (E R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (r ξ : Ambient d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E)
    (k : Fin (K + 1)) :
    ⟪planeWaveVector Ω ξ, shiftedDirichletGradientLift ho hf E R e r v k⟫_ℂ =
      gradientLiftCoordinates R e ξ k *
        ⟪planeWaveVector Ω ξ, domainModulation Ω r v⟫_ℂ := by
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [shiftedDirichletGradientLift_zero, inner_smul_right, gradientLiftCoordinates_zero]
  · rw [shiftedDirichletGradientLift_succ, inner_sub_right, inner_smul_right,
      inner_smul_right, planeWaveVector_inner_domainModulation,
      complexLowGradient_fourier_pairing ho hf E (e j) (ξ + r) v hv,
      planeWaveVector_inner_domainModulation, gradientLiftCoordinates_succ,
      inner_add_left]
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
    have htwo : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_add]
    field_simp
    simp
    ring

theorem shiftedDirichletGradientLift_fourier {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (r : Ambient d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E)
    (k : Fin (K + 1)) :
    (domainFourierIsometry ho.measurableSet
      (shiftedDirichletGradientLift ho hf E R e r v k) : Ambient d → ℂ)
      =ᵐ[angularFrequencyMeasure d] fun ξ => gradientLiftCoordinates R e ξ k *
        domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  filter_upwards [angularFourierL2_zeroExtend_coeFn ho.measurableSet
    (shiftedDirichletGradientLift ho hf E R e r v k),
    angularFourierL2_zeroExtend_coeFn ho.measurableSet (domainModulation Ω r v)]
    with ξ hL hV
  change domainFourierIsometry ho.measurableSet
    (shiftedDirichletGradientLift ho hf E R e r v k) ξ =
      ⟪planeWaveVector Ω ξ, shiftedDirichletGradientLift ho hf E R e r v k⟫_ℂ at hL
  change domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ =
    ⟪planeWaveVector Ω ξ, domainModulation Ω r v⟫_ℂ at hV
  rw [hL, hV, shiftedDirichletGradientLift_fourier_pairing ho hf E R hR e r ξ v hv k]

end HighDimPolya

end
end

/-! ## Measurability and boundedness of the lifted profile

These elementary bounds are used to prove the trial-form integrability.
The large branch parameter is the unique parameter already constructed
from its logarithmic derivative equation.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma profile_add_nonneg_le (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    profile (x + h) ≤ profile x + h := by
  have hl : LipschitzWith 1 profile :=
    lipschitzWith_of_nnNorm_deriv_le differentiable_profile (fun x => by
      rw [← NNReal.coe_le_coe, coe_nnNorm, deriv_profile,
        Real.norm_of_nonneg (profileSlope_pos x).le]
      exact (profileSlope_lt_one x).le)
  have hb := hl.norm_sub_le (x + h) x
  simp only [NNReal.coe_one, add_sub_cancel_left, Real.norm_of_nonneg hh, one_mul] at hb
  have hle := le_abs_self (profile (x + h) - profile x)
  rw [Real.norm_eq_abs] at hb
  linarith

lemma monotone_liftedParameter (t : ℝ) :
    Monotone (fun B : {b : ℝ // 1 ≤ b} => liftedParameter t B) := by
  intro B C hBC
  apply strictAnti_profileRatio.le_iff_ge.mp
  rw [liftedParameter_spec, liftedParameter_spec]
  exact div_le_div_of_nonneg_left (profileRatio_pos t).le
    (lt_of_lt_of_le zero_lt_one B.property) hBC

/-- A continuous-input extension used only to express the large branch
measurably. For B≥1 its value is exactly the uniquely defined t_B. -/
def extendedLiftedParameter (t B : ℝ) : ℝ :=
  liftedParameter t ⟨max 1 B, le_max_left _ _⟩

lemma monotone_extendedLiftedParameter (t : ℝ) :
    Monotone (extendedLiftedParameter t) := by
  intro B C hBC
  exact monotone_liftedParameter t (max_le_max_left 1 hBC)

lemma measurable_extendedLiftedParameter (t : ℝ) :
    Measurable (extendedLiftedParameter t) :=
  (monotone_extendedLiftedParameter t).measurable

lemma extendedLiftedParameter_eq (t : ℝ) (B : {b : ℝ // 1 ≤ b}) :
    extendedLiftedParameter t B.val = liftedParameter t B := by
  unfold extendedLiftedParameter
  simp only [max_eq_right B.property]

lemma liftedProfile_eq_piecewise (t : ℝ) (B : {b : ℝ // 0 < b}) (s : ℝ) :
    liftedProfile t B s =
      if B.val ≤ 1 then profile (t - s / B.val)
      else profile t * profile (extendedLiftedParameter t B.val - s) /
        profile (extendedLiftedParameter t B.val) := by
  unfold liftedProfile smallLiftedProfile largeLiftedProfile
  split
  · rfl
  · rename_i h
    rw [extendedLiftedParameter_eq t ⟨B.val, (lt_of_not_ge h).le⟩]

lemma measurable_liftedProfile {Y : Type*} [MeasurableSpace Y] (t : ℝ)
    (B : Y → {b : ℝ // 0 < b}) (s : Y → ℝ)
    (hB : Measurable (fun x => (B x).val)) (hs : Measurable s) :
    Measurable (fun x => liftedProfile t (B x) (s x)) := by
  simp_rw [liftedProfile_eq_piecewise]
  exact (continuous_profile.measurable.comp (measurable_const.sub (hs.div hB))).ite
    (measurableSet_le hB measurable_const)
    ((measurable_const.mul (continuous_profile.measurable.comp
      (((measurable_extendedLiftedParameter t).comp hB).sub hs))).div
        (continuous_profile.measurable.comp ((measurable_extendedLiftedParameter t).comp hB)))

/-- A dimension-independent bound at a lower-bounded squared-radius offset.
It includes both branches and does not require an upper bound for B. -/
theorem liftedProfile_le_of_half_le (t : ℝ) (B : {b : ℝ // 0 < b})
    (hB : (1 : ℝ) / 2 ≤ B.val) (s A : ℝ) (hA : 0 ≤ A) (hs : -A ≤ s) :
    liftedProfile t B s ≤ profile (t + 2 * A) + profile t + A := by
  unfold liftedProfile
  split
  · have hx : t - s / B.val ≤ t + 2 * A := by
      have hm : -s ≤ 2 * A * B.val := by nlinarith
      have hd := (div_le_iff₀ B.property).mpr hm
      rw [neg_div] at hd
      linarith
    have hp := strictMono_profile.monotone hx
    change profile (t - s / B.val) ≤ _
    linarith [profile_pos t]
  · rename_i h
    let C : {b : ℝ // 1 ≤ b} := ⟨B.val, (lt_of_not_ge h).le⟩
    have hu : profile t ≤ profile (liftedParameter t C) :=
      strictMono_profile.monotone (liftedParameter_ge t C)
    have hx : profile (liftedParameter t C - s) ≤ profile (liftedParameter t C) + A :=
      (strictMono_profile.monotone (show liftedParameter t C - s ≤
        liftedParameter t C + A by linarith)).trans (profile_add_nonneg_le _ hA)
    have hlarge : largeLiftedProfile t C s ≤ profile t + A := by
      unfold largeLiftedProfile
      apply (div_le_iff₀ (profile_pos _)).mpr
      nlinarith [profile_pos t, mul_nonneg hA (sub_nonneg.mpr hu)]
    change largeLiftedProfile t C s ≤ _
    linarith [profile_pos (t + 2 * A)]

end HighDimPolya

end
end

/-! ## Scalar estimate for the first-derivative trial map

We first prove the scalar inequality for an arbitrary measure with an
integrable weight. The Fourier and support identities then connect this
inequality to the trial map.
-/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory

/-- Integrate the manuscript's pointwise weighted tangent estimate.
The integrability conditions are ordinary hypotheses of this internal analytic
lemma; they are not added to the advertised main theorem. -/
theorem integral_liftedProfile_tangent {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (t : ℝ) (B : Y → {b : ℝ // 0 < b}) (s w : Y → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hl : Integrable (fun x => -profileSlope t * s x * w x) μ)
    (hr : Integrable (fun x => (B x).val * (liftedProfile t (B x) (s x) - profile t) *
      w x) μ) :
    ∫ x, -profileSlope t * s x * w x ∂μ ≤
      ∫ x, (B x).val * (liftedProfile t (B x) (s x) - profile t) * w x ∂μ := by
  apply integral_mono hl hr
  intro x
  exact mul_le_mul_of_nonneg_right (liftedProfile_tangent t (B x) (s x)) (hw x)

/-- If the weighted energy offset has nonpositive integral, the trial
quadratic form is nonnegative. This does not assume a spectral inequality. -/
theorem integral_liftedProfile_sub_nonneg {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (t : ℝ) (B : Y → {b : ℝ // 0 < b}) (s w : Y → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hs : Integrable (fun x => s x * w x) μ)
    (hr : Integrable (fun x => (B x).val * (liftedProfile t (B x) (s x) - profile t) *
      w x) μ)
    (henergy : ∫ x, s x * w x ∂μ ≤ 0) :
    0 ≤ ∫ x, (B x).val * (liftedProfile t (B x) (s x) - profile t) * w x ∂μ := by
  have hl : Integrable (fun x => -profileSlope t * s x * w x) μ := by
    simpa only [mul_assoc] using hs.const_mul (-profileSlope t)
  have ht := integral_liftedProfile_tangent μ t B s w hw hl hr
  have hid : (fun x => -profileSlope t * s x * w x) =
      (fun x => -profileSlope t * (s x * w x)) := by
    funext x
    exact mul_assoc _ _ _
  rw [hid, integral_const_mul] at ht
  have hp := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (profileSlope_pos t).le)
    henergy
  exact hp.trans ht

end HighDimPolya

end
end

/-! ## The actual, integrable, shifted vector trial inequality

The weight is the squared norm of the source vector sqrt(B) a. Integrability
comes from the L² Fourier components of the support-preserving lift
and from the proved bounded lifted symbol, with no trace or counting premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

def gradientLiftWeight {d K : ℕ} (R : ℝ) (e : Fin K → Fin d) (ξ : Ambient d) : ℝ :=
  1 / 2 + (∑ j : Fin K, ⟪ξ, coordinate (e j)⟫_ℝ ^ 2) / (2 * R ^ 2)

lemma gradientLiftWeight_half_le {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (ξ : Ambient d) : (1 : ℝ) / 2 ≤ gradientLiftWeight R e ξ := by
  have hn : 0 ≤ (∑ j : Fin K, ⟪ξ, coordinate (e j)⟫_ℝ ^ 2) / (2 * R ^ 2) := by
    positivity
  unfold gradientLiftWeight
  linarith

lemma gradientLiftWeight_pos {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (ξ : Ambient d) : 0 < gradientLiftWeight R e ξ := by
  linarith [gradientLiftWeight_half_le R e ξ]

lemma continuous_gradientLiftWeight {d K : ℕ} (R : ℝ) (e : Fin K → Fin d) :
    Continuous (gradientLiftWeight R e) := by
  unfold gradientLiftWeight
  fun_prop

/-- At the manuscript's R = sqrt(K/2), this is exactly 1/2 + |z|²/K. -/
lemma gradientLiftWeight_source {d K : ℕ} (_hK : 0 < K) (e : Fin K → Fin d)
    (ξ : Ambient d) :
    gradientLiftWeight (Real.sqrt ((K : ℝ) / 2)) e ξ =
      1 / 2 + (∑ j : Fin K, ⟪ξ, coordinate (e j)⟫_ℝ ^ 2) / (K : ℝ) := by
  have hKn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  unfold gradientLiftWeight
  rw [Real.sq_sqrt (div_nonneg hKn (by norm_num))]
  congr 2
  ring

/-- The source normalization sqrt(2) R is retained exactly. -/
lemma gradientLiftCoordinates_norm_sq {d K : ℕ} (R : ℝ) (_hR : R ≠ 0)
    (e : Fin K → Fin d) (ξ : Ambient d) :
    ‖gradientLiftCoordinates R e ξ‖ ^ 2 = gradientLiftWeight R e ξ := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  have hzero : ‖gradientLiftCoordinates R e ξ 0‖ ^ 2 = (1 : ℝ) / 2 := by
    rw [gradientLiftCoordinates_zero, norm_inv, inv_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    norm_num
  have hsucc (j : Fin K) : ‖gradientLiftCoordinates R e ξ j.succ‖ ^ 2 =
      ⟪ξ, coordinate (e j)⟫_ℝ ^ 2 / (2 * R ^ 2) := by
    rw [gradientLiftCoordinates_succ, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  simp_rw [hzero, hsucc]
  rw [← Finset.sum_div]
  rfl

def liftedTrialSymbol {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d) (r ξ : Ambient d) : ℝ :=
  liftedProfile t ⟨gradientLiftWeight R e ξ, gradientLiftWeight_pos R e ξ⟩
    (‖ξ + r‖ ^ 2 - E)

lemma measurable_liftedTrialSymbol {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (r : Ambient d) : Measurable (liftedTrialSymbol E t R e r) := by
  exact measurable_liftedProfile t _ _
    (continuous_gradientLiftWeight R e).measurable (by fun_prop)

lemma liftedTrialSymbol_pos {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (r ξ : Ambient d) : 0 < liftedTrialSymbol E t R e r ξ :=
  liftedProfile_pos _ _ _

lemma liftedTrialSymbol_bound {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (r ξ : Ambient d) :
    liftedTrialSymbol E t R e r ξ ≤ profile (t + 2 * |E|) + profile t + |E| := by
  apply liftedProfile_le_of_half_le t _ (gradientLiftWeight_half_le R e ξ) _ |E|
    (abs_nonneg E)
  nlinarith [sq_nonneg ‖ξ + r‖, le_abs_self E]

/-- The inclusive free threshold is the translated closed frequency ball. -/
lemma liftedTrialSymbol_ge_iff {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (r ξ : Ambient d) :
    profile t ≤ liftedTrialSymbol E t R e r ξ ↔ ‖ξ + r‖ ^ 2 ≤ E := by
  rw [liftedTrialSymbol, liftedProfile_ge_iff]
  exact sub_nonpos

/-- Squared Fourier norm of the vector lift, pointwise almost everywhere. -/
lemma shiftedDirichletGradientLift_mass_ae {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (r : Ambient d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E) :
    (fun ξ => gradientLiftWeight R e ξ *
      ‖domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ‖ ^ 2)
      =ᵐ[angularFrequencyMeasure d] fun ξ =>
        ∑ k : Fin (K + 1), ‖domainFourierIsometry ho.measurableSet
          (shiftedDirichletGradientLift ho hf E R e r v k) ξ‖ ^ 2 := by
  filter_upwards [ae_all_iff.mpr (fun k =>
    shiftedDirichletGradientLift_fourier ho hf E R hR e r v hv k)] with ξ hξ
  simp_rw [hξ, norm_mul, mul_pow]
  rw [← Finset.sum_mul, ← PiLp.norm_sq_eq_of_L2,
    gradientLiftCoordinates_norm_sq R hR e ξ]

theorem shiftedDirichletGradientLift_mass_integrable {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (r : Ambient d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E) :
    Integrable (fun ξ => gradientLiftWeight R e ξ *
      ‖domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ‖ ^ 2)
      (angularFrequencyMeasure d) :=
  (integrable_finsetSum _ (fun k _ =>
    (Lp.memLp (domainFourierIsometry ho.measurableSet
      (shiftedDirichletGradientLift ho hf E R e r v k))).integrable_norm_pow
        (by decide : (2 : ℕ) ≠ 0))).congr
          (shiftedDirichletGradientLift_mass_ae ho hf E R hR e r v hv).symm

/-- No integrability premise is assumed for the trial form. -/
theorem shiftedDirichlet_trial_form_integrable {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (r : Ambient d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E) :
    Integrable (fun ξ => gradientLiftWeight R e ξ *
      (liftedTrialSymbol E t R e r ξ - profile t) *
      ‖domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ‖ ^ 2)
      (angularFrequencyMeasure d) := by
  have hi := (shiftedDirichletGradientLift_mass_integrable ho hf E R hR e r v hv).bdd_mul
    ((measurable_liftedTrialSymbol E t R e r).sub measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => show
      ‖liftedTrialSymbol E t R e r ξ - profile t‖ ≤
        profile (t + 2 * |E|) + 2 * profile t + |E| from by
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      constructor <;> linarith [liftedTrialSymbol_pos E t R e r ξ,
        liftedTrialSymbol_bound E t R e r ξ, profile_pos (t + 2 * |E|), profile_pos t,
        abs_nonneg E])
  convert hi using 1
  funext ξ
  dsimp only [Pi.sub_apply]
  ring

/-- Source trial inequality for EVERY vector in the inclusive space,
at EVERY real shift. No trace/count estimate or energy estimate is a premise. -/
theorem shiftedDirichlet_trial_form_nonneg {d K : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (r : Ambient d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E) :
    0 ≤ ∫ ξ, gradientLiftWeight R e ξ *
      (liftedTrialSymbol E t R e r ξ - profile t) *
      ‖domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ‖ ^ 2
      ∂angularFrequencyMeasure d := by
  have he := complexDirichletLowSpace_shifted_fourier_energy ho hf E r v hv
  exact integral_liftedProfile_sub_nonneg (angularFrequencyMeasure d) t
    (fun ξ => ⟨gradientLiftWeight R e ξ, gradientLiftWeight_pos R e ξ⟩)
    (fun ξ => ‖ξ + r‖ ^ 2 - E)
    (fun ξ => ‖domainFourierIsometry ho.measurableSet (domainModulation Ω r v) ξ‖ ^ 2)
    (fun _ => sq_nonneg _) he.1
    (shiftedDirichlet_trial_form_integrable ho hf E t R hR e r v hv) he.2

end HighDimPolya

end
end
