/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Moments.Compression
import Mathlib.Tactic

/-! # Scalar spectral measures and positive-part trace layers -/

/-! ## Hilbert eigenbases of compact self-adjoint operators

The zero eigenspace is retained, as required in divided-difference arguments.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Module.End Set
open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

instance compactEigenspace_complete (T : H →L[𝕜] H) (μ : 𝕜) :
    CompleteSpace (eigenspace T.toLinearMap μ) := by
  have he : eigenspace T.toLinearMap μ = (T - μ • ContinuousLinearMap.id 𝕜 H).ker := by
    ext x
    rw [mem_eigenspace_iff, LinearMap.mem_ker]
    change T x = μ • x ↔ T x - μ • x = 0
    exact sub_eq_zero.symm
  rw [he]
  infer_instance

/-- Basis-index set in each eigenspace, including the kernel. -/
def compactEigenspaceIndex (T : H →L[𝕜] H) (μ : 𝕜) : Set (eigenspace T.toLinearMap μ) :=
  (exists_hilbertBasis 𝕜 (eigenspace T.toLinearMap μ)).choose

def compactEigenspaceHilbertBasis (T : H →L[𝕜] H) (μ : 𝕜) :
    HilbertBasis (compactEigenspaceIndex T μ) 𝕜 (eigenspace T.toLinearMap μ) :=
  (exists_hilbertBasis 𝕜 (eigenspace T.toLinearMap μ)).choose_spec.choose

def CompactEigenIndex (T : H →L[𝕜] H) := Σ μ : 𝕜, compactEigenspaceIndex T μ

def compactEigenvector (T : H →L[𝕜] H) (i : CompactEigenIndex T) : H :=
  (compactEigenspaceHilbertBasis T i.1 i.2 : H)

lemma compactEigenvector_eigen (T : H →L[𝕜] H) (i : CompactEigenIndex T) :
    T (compactEigenvector T i) = i.1 • compactEigenvector T i :=
  mem_eigenspace_iff.mp (compactEigenspaceHilbertBasis T i.1 i.2).property

lemma compactEigenvector_orthonormal (T : H →L[𝕜] H) (hT : IsSelfAdjoint T) :
    Orthonormal 𝕜 (compactEigenvector T) := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  exact hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (fun μ => (compactEigenspaceHilbertBasis T μ).orthonormal)

lemma compactEigenvector_dense (T : H →L[𝕜] H) (hc : IsCompactOperator T)
    (hT : IsSelfAdjoint T) :
    (Submodule.span 𝕜 (range (compactEigenvector T))).topologicalClosure = ⊤ := by
  let S := (Submodule.span 𝕜 (range (compactEigenvector T))).topologicalClosure
  have hsub (μ : 𝕜) : eigenspace T.toLinearMap μ ≤ S := by
    intro x hx
    let z : eigenspace T.toLinearMap μ := ⟨x, hx⟩
    have hh := ((compactEigenspaceHilbertBasis T μ).hasSum_repr z).mapL
      (eigenspace T.toLinearMap μ).subtypeL
    apply mem_closure_of_tendsto hh
    apply Filter.Eventually.of_forall
    intro s
    change (∑ i ∈ s, (eigenspace T.toLinearMap μ).subtypeL
      ((compactEigenspaceHilbertBasis T μ).repr z i • compactEigenspaceHilbertBasis T μ i)) ∈
      Submodule.span 𝕜 (range (compactEigenvector T))
    apply Submodule.sum_mem
    intro i hi
    rw [map_smul]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩
  have he := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT)
  have horth : Sᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    calc Sᗮ ≤ (⨆ μ : 𝕜, eigenspace T.toLinearMap μ)ᗮ :=
           Submodule.orthogonal_le (iSup_le hsub)
         _ = ⊥ := he
  exact Submodule.orthogonal_eq_bot_iff.mp horth

/-- Spectral Hilbert basis of the compact self-adjoint operator. -/
def compactEigenbasis (T : H →L[𝕜] H) (hc : IsCompactOperator T) (hT : IsSelfAdjoint T) :
    HilbertBasis (CompactEigenIndex T) 𝕜 H :=
  HilbertBasis.mk (compactEigenvector_orthonormal T hT) (compactEigenvector_dense T hc hT).ge

lemma compactEigenbasis_eigen (T : H →L[𝕜] H) (hc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    (i : CompactEigenIndex T) : T (compactEigenbasis T hc hT i) = i.1 • compactEigenbasis T hc hT i := by
  have hb := congrFun (HilbertBasis.coe_mk (compactEigenvector_orthonormal T hT)
    (compactEigenvector_dense T hc hT).ge) i
  change compactEigenbasis T hc hT i = compactEigenvector T i at hb
  rw [hb]
  exact compactEigenvector_eigen T i

lemma compactEigenbasis_norm (T : H →L[𝕜] H) (hc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    (i : CompactEigenIndex T) : ‖i.1‖ ≤ ‖T‖ := by
  have hn := (compactEigenbasis T hc hT).orthonormal.norm_eq_one i
  have hb := T.le_opNorm (compactEigenbasis T hc hT i)
  rw [compactEigenbasis_eigen, norm_smul, hn, mul_one, mul_one] at hb
  exact hb

lemma compactEigenbasis_conj (T : H →L[𝕜] H) (hc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    (i : CompactEigenIndex T) : star i.1 = i.1 := by
  have hn : compactEigenbasis T hc hT i ≠ 0 := by
    intro hz
    have he := (compactEigenbasis T hc hT).orthonormal.norm_eq_one i
    rw [hz, norm_zero] at he
    norm_num at he
  have he := compactEigenbasis_eigen T hc hT i
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT).conj_eigenvalue_eq_self
    (hasEigenvalue_of_hasEigenvector ⟨by exact mem_genEigenspace_one.mpr he, hn⟩)

end HighDimPolya

end
end

/-! ## Eigenbasis of the radial compressed multiplier -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Module.End
open scoped InnerProductSpace ENNReal

lemma radial_compression_isCompactOperator {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] :
    IsCompactOperator (domainMultiplierCompression hs (radialSymbolTop d)) := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable ι := hilbertBasis_countable_of_separable b
  exact isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b
    (radial_compression_energy_lt_top hs b)

def RadialEigenIndex {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) :=
  CompactEigenIndex (domainMultiplierCompression hs (radialSymbolTop d))

def radialEigenbasis {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : HilbertBasis (RadialEigenIndex hs) ℂ (ComplexDomainL2 Ω) :=
  compactEigenbasis _ (radial_compression_isCompactOperator hs) (radial_compression_isSelfAdjoint hs)

lemma radialEigenbasis_eigen {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    domainMultiplierCompression hs (radialSymbolTop d) (radialEigenbasis hs i) =
      i.1 • radialEigenbasis hs i :=
  compactEigenbasis_eigen _ (radial_compression_isCompactOperator hs) (radial_compression_isSelfAdjoint hs) i

lemma radialEigenbasis_norm {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    ‖i.1‖ ≤ ‖domainMultiplierCompression hs (radialSymbolTop d)‖ :=
  compactEigenbasis_norm _ (radial_compression_isCompactOperator hs) (radial_compression_isSelfAdjoint hs) i

lemma radialEigenbasis_real {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) : star i.1 = i.1 :=
  compactEigenbasis_conj _ (radial_compression_isCompactOperator hs) (radial_compression_isSelfAdjoint hs) i

lemma radialEigenbasis_nonneg {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) : 0 ≤ i.1.re := by
  have hh := (radial_compression_isPositive hs).re_inner_nonneg_left (radialEigenbasis hs i)
  rw [radialEigenbasis_eigen, inner_smul_left, inner_self_eq_norm_sq_to_K,
    (radialEigenbasis hs).orthonormal.norm_eq_one] at hh
  have he : 0 ≤ RCLike.re i.1 := by
    simpa only [map_one, one_pow, mul_one, RCLike.conj_re] using hh
  exact he

instance radialEigenIndex_countable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : Countable (RadialEigenIndex hs) := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact hilbertBasis_countable_of_separable (radialEigenbasis hs)

lemma radialEigenbasis_square_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : Summable (fun i : RadialEigenIndex hs => ‖i.1‖^2) := by
  have he (i : RadialEigenIndex hs) : ‖domainMultiplierCompression hs (radialSymbolTop d)
      (radialEigenbasis hs i)‖^2 = ‖i.1‖^2 := by
    rw [radialEigenbasis_eigen, norm_smul, (radialEigenbasis hs).orthonormal.norm_eq_one, mul_one]
  have hh := hs_summable_columns (domainMultiplierCompression hs (radialSymbolTop d))
    (radialEigenbasis hs) (radial_compression_energy_lt_top hs (radialEigenbasis hs))
  exact hh.congr he

/-- The real trace of the square equals the convergent square sum of the
actual eigenvalues, with every geometric multiplicity retained. -/
lemma radialEigenbasis_square_trace {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (hsProductTrace (domainMultiplierCompression hs (radialSymbolTop d))
      (domainMultiplierCompression hs (radialSymbolTop d)) (radialEigenbasis hs)).re =
      ∑' i : RadialEigenIndex hs, ‖i.1‖^2 := by
  rw [hsProductTrace_self_re _ _ (radial_compression_energy_lt_top hs (radialEigenbasis hs))]
  apply tsum_congr
  intro i
  rw [radialEigenbasis_eigen, norm_smul, (radialEigenbasis hs).orthonormal.norm_eq_one, mul_one]

/-- The sharp γ=2 trace-loss lower bound expressed directly in the genuine
compression spectrum, rather than in an abstract sequence. -/
lemma radialEigenbasis_second_loss_lower {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ < 1) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d), ∀ hs : MeasurableSet Ω,
      ∀ hp : 0 < volume Ω, ∀ hf : volume Ω < ⊤,
      letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
      (1-c₀) * profileSquareMass * weylTerm Ω ((d:ℝ)/2) * heatDeficit Ω ((d:ℝ)/2) ≤
        realVolume Ω * (∫ ξ, radialSymbol d ξ^2 ∂angularFrequencyMeasure d) -
          ∑' i : RadialEigenIndex hs, ‖i.1‖^2 := by
  obtain ⟨D, hD⟩ := radialSecondTraceLoss_lower hc₀ hc₁
  refine ⟨D, fun d hd Ω hs hp hf => ?_⟩
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hh := hD d hd Ω hs hp hf (RadialEigenIndex hs) (radialEigenbasis hs)
  rw [radialSecondTraceLoss, radialEigenbasis_square_trace hs] at hh
  exact hh

lemma radialEigenbasis_norm_eq_real {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) : ‖i.1‖ = i.1.re := by
  have he : (i.1.re : ℂ) = i.1 := Complex.conj_eq_iff_re.mp (radialEigenbasis_real hs i)
  rw [← he, Complex.norm_real, Real.norm_of_nonneg (radialEigenbasis_nonneg hs i), Complex.ofReal_re]

lemma radialEigenbasis_positive_trace {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∑' i : RadialEigenIndex hs, ENNReal.ofReal i.1.re) =
      volume Ω * ENNReal.ofReal (∫ ξ, radialSymbol d ξ ∂angularFrequencyMeasure d) := by
  have hh := radial_compression_positive_trace hs (radialEigenbasis hs)
  have he : positiveDiagonalTrace (domainMultiplierCompression hs (radialSymbolTop d)) (radialEigenbasis hs) =
      ∑' i : RadialEigenIndex hs, ENNReal.ofReal i.1.re := by
    unfold positiveDiagonalTrace
    apply tsum_congr
    intro i
    rw [radialEigenbasis_eigen, inner_smul_left, inner_self_eq_norm_sq_to_K,
      (radialEigenbasis hs).orthonormal.norm_eq_one]
    have hx : Complex.re ((starRingEnd ℂ) i.1 * (↑(1:ℝ):ℂ)^2) = i.1.re := by
      change Complex.re ((starRingEnd ℂ) i.1 * (1:ℂ)^2) = i.1.re
      rw [one_pow, mul_one, Complex.conj_re]
    exact congrArg ENNReal.ofReal hx
  exact he.symm.trans hh

lemma radialEigenbasis_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : Summable (fun i : RadialEigenIndex hs => i.1.re) := by
  have hf : (∑' i : RadialEigenIndex hs, ENNReal.ofReal i.1.re) ≠ ⊤ := by
    rw [radialEigenbasis_positive_trace hs]
    exact (ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) Set.univ)
      ENNReal.ofReal_lt_top).ne
  have hh := ENNReal.summable_toReal hf
  simpa only [ENNReal.toReal_ofReal (radialEigenbasis_nonneg hs _)] using hh

lemma radialEigenbasis_trace {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∑' i : RadialEigenIndex hs, i.1.re) = realVolume Ω *
      ∫ ξ, radialSymbol d ξ ∂angularFrequencyMeasure d := by
  have hh := radialEigenbasis_positive_trace hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (radialEigenbasis_nonneg hs) (radialEigenbasis_summable hs)] at hh
  have hf : volume Ω ≠ ⊤ := by
    exact (show volume Ω < ⊤ from by simpa using measure_lt_top (volume.restrict Ω) Set.univ).ne
  have hV : volume Ω = ENNReal.ofReal (realVolume Ω) := by
    rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf]
  rw [hV, ← ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)] at hh
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (radialEigenbasis_nonneg hs))
    (mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun ξ => (radialSymbol_pos d ξ).le)))).mp hh

/-- Counting windows of the compressed multiplier are finite, including
all eigenvectors at the positive threshold. -/
lemma radialEigenbasis_threshold_finite {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {y : ℝ} (hy : 0 < y) :
    {i : RadialEigenIndex hs | y ≤ i.1.re}.Finite := by
  let S := {i : RadialEigenIndex hs | y ≤ i.1.re}
  have hS : Summable (fun i : S => i.val.1.re) :=
    (radialEigenbasis_summable hs).subtype (fun i => i ∈ S)
  have hc : Summable (fun _ : S => y) :=
    hS.of_nonneg_of_le (fun _ => hy.le) (fun i => i.property)
  have : Finite S := Finite.of_summable_const hy hc
  exact Set.finite_coe_iff.mp (inferInstance : Finite S)

end HighDimPolya

end
end

/-! ## Fourier spectral measures of radial compression eigenvectors -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal

/-- The measure is built from the Fourier image of a normalized
eigenvector, not from a supplied probability or moment package. -/
def radialEigenMeasure {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) : Measure (Ambient d) :=
  (angularFrequencyMeasure d).withDensity (fun ξ => ENNReal.ofReal
    (‖domainFourierIsometry hs (radialEigenbasis hs i) ξ‖^2))

lemma radialEigenMeasure_mass {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    radialEigenMeasure hs i univ = 1 := by
  rw [radialEigenMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_sq_norm_L2, LinearIsometry.norm_map,
    (radialEigenbasis hs).orthonormal.norm_eq_one, one_pow, ENNReal.ofReal_one]

instance radialEigenMeasure_probability {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    IsProbabilityMeasure (radialEigenMeasure hs i) := ⟨radialEigenMeasure_mass hs i⟩

lemma integral_radialEigenMeasure {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) (h : Ambient d → ℝ) :
    (∫ ξ, h ξ ∂radialEigenMeasure hs i) = ∫ ξ,
      h ξ * ‖domainFourierIsometry hs (radialEigenbasis hs i) ξ‖^2 ∂angularFrequencyMeasure d := by
  rw [radialEigenMeasure, integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]
  · exact ((Lp.stronglyMeasurable _).norm.measurable.pow_const 2).ennreal_ofReal
  · exact Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)

lemma integrable_radialSymbol_eigenMeasure {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    Integrable (radialSymbol d) (radialEigenMeasure hs i) := by
  apply Integrable.of_bound (radialSymbol_continuous d).aestronglyMeasurable (profile ((d:ℝ)/2))
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (radialSymbol_pos d ξ).le]
  exact radialSymbol_le d ξ

/-- The first moment is exactly the corresponding genuine eigenvalue. -/
lemma radialEigenMeasure_mean {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    (∫ ξ, radialSymbol d ξ ∂radialEigenMeasure hs i) = i.1.re := by
  rw [integral_radialEigenMeasure]
  have hh := positiveMultiplierCompression_quadratic hs (radialSymbol d)
    (radialSymbol_continuous d) (fun ξ => (radialSymbol_pos d ξ).le)
    (integrable_radialSymbol d) (radialEigenbasis hs i)
  rw [positiveMultiplierCompression_eq_domainMultiplierCompression hs (radialSymbol d)
    (radialSymbol_continuous d) (fun ξ => (radialSymbol_pos d ξ).le)
    (integrable_radialSymbol d) (radialSymbolTop d) (radialSymbolTop_coeFn d),
    radialEigenbasis_eigen, inner_smul_left, inner_self_eq_norm_sq_to_K,
    (radialEigenbasis hs).orthonormal.norm_eq_one] at hh
  change Complex.re ((starRingEnd ℂ) i.1 * (1:ℂ)^2) = _ at hh
  rw [one_pow, mul_one, Complex.conj_re] at hh
  exact hh.symm

/-- Scalar Jensen for the positive-part test, on the eigenvector
spectral measure. This is the nonnegativity ingredient for D_p. -/
lemma radialEigenMeasure_positive_part {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) (y : ℝ) :
    max (i.1.re-y) 0 ≤ ∫ ξ, max (radialSymbol d ξ-y) 0 ∂radialEigenMeasure hs i := by
  have hi := ((integrable_radialSymbol_eigenMeasure hs i).sub (integrable_const y)).pos_part
  change Integrable (fun ξ => max (radialSymbol d ξ-y) 0) (radialEigenMeasure hs i) at hi
  apply max_le
  · have hm := integral_mono ((integrable_radialSymbol_eigenMeasure hs i).sub (integrable_const y)) hi
      (fun ξ => le_max_left (radialSymbol d ξ-y) 0)
    change (∫ ξ, radialSymbol d ξ-y ∂radialEigenMeasure hs i) ≤ _ at hm
    rw [integral_sub (integrable_radialSymbol_eigenMeasure hs i) (integrable_const y),
      radialEigenMeasure_mean, integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
    exact hm
  · exact integral_nonneg (fun _ => le_max_right _ _)

lemma integrable_radialSymbol_sq_eigenMeasure {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    Integrable (fun ξ => radialSymbol d ξ^2) (radialEigenMeasure hs i) := by
  apply Integrable.of_bound ((radialSymbol_continuous d).pow 2).aestronglyMeasurable
    (profile ((d:ℝ)/2)^2)
  apply Filter.Eventually.of_forall
  intro ξ
  change ‖radialSymbol d ξ^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (radialSymbol_pos d ξ).le (radialSymbol_le d ξ) 2

/-- The second spectral-measure moment is the full multiplier column
energy of the normalized compression eigenvector. -/
lemma radialEigenMeasure_second {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    (∫ ξ, radialSymbol d ξ^2 ∂radialEigenMeasure hs i) =
      ‖boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
        (domainFourierIsometry hs (radialEigenbasis hs i))‖^2 := by
  rw [integral_radialEigenMeasure, sq_norm_L2_eq_integral]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) (radialSymbolTop d)
    (domainFourierIsometry hs (radialEigenbasis hs i)), radialSymbolTop_coeFn d] with ξ hM hg
  rw [hM, hg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma integrable_radialSymbol_variance {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    Integrable (fun ξ => (radialSymbol d ξ-i.1.re)^2) (radialEigenMeasure hs i) := by
  have he : (fun ξ => (radialSymbol d ξ-i.1.re)^2) = fun ξ =>
      radialSymbol d ξ^2 - 2*i.1.re*radialSymbol d ξ + i.1.re^2 := by
    funext ξ
    ring
  rw [he]
  exact ((integrable_radialSymbol_sq_eigenMeasure hs i).sub
    ((integrable_radialSymbol_eigenMeasure hs i).const_mul (2*i.1.re))).add (integrable_const _)

/-- Scalar variance in each normalized eigenvector spectral measure.
No variance bound is a premise of this equality. -/
lemma radialEigenMeasure_variance {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    (∫ ξ, (radialSymbol d ξ-i.1.re)^2 ∂radialEigenMeasure hs i) =
      ‖boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
        (domainFourierIsometry hs (radialEigenbasis hs i))‖^2 - ‖i.1‖^2 := by
  have he : (fun ξ => (radialSymbol d ξ-i.1.re)^2) = fun ξ =>
      (radialSymbol d ξ^2 - 2*i.1.re*radialSymbol d ξ) + i.1.re^2 := by
    funext ξ
    ring
  rw [he]
  have hfirst := (integrable_radialSymbol_sq_eigenMeasure hs i).sub
    ((integrable_radialSymbol_eigenMeasure hs i).const_mul (2*i.1.re))
  change Integrable (fun ξ => radialSymbol d ξ^2 - 2*i.1.re*radialSymbol d ξ) (radialEigenMeasure hs i) at hfirst
  rw [integral_add hfirst (integrable_const _)]
  have hsub : (∫ ξ, radialSymbol d ξ^2 - 2*i.1.re*radialSymbol d ξ ∂radialEigenMeasure hs i) =
      (∫ ξ, radialSymbol d ξ^2 ∂radialEigenMeasure hs i) -
      (∫ ξ, 2*i.1.re*radialSymbol d ξ ∂radialEigenMeasure hs i) :=
    integral_sub (integrable_radialSymbol_sq_eigenMeasure hs i)
      ((integrable_radialSymbol_eigenMeasure hs i).const_mul (2*i.1.re))
  rw [hsub, integral_const_mul, radialEigenMeasure_mean, radialEigenMeasure_second,
    integral_const, probReal_univ, smul_eq_mul, one_mul, radialEigenbasis_norm_eq_real hs i]
  ring

lemma radialEigenMeasure_variance_sum {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∑' i : RadialEigenIndex hs, ∫ ξ, (radialSymbol d ξ-i.1.re)^2 ∂radialEigenMeasure hs i) =
      radialSecondTraceLoss hs (radialEigenbasis hs) := by
  simp_rw [radialEigenMeasure_variance]
  have hM := hs_summable_columns ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)).comp
    (domainFourierIsometry hs).toContinuousLinearMap) (radialEigenbasis hs)
    (radial_multiplier_inclusion_energy_lt_top hs (radialEigenbasis hs))
  change Summable (fun i : RadialEigenIndex hs => ‖boundedMultiplier (angularFrequencyMeasure d)
    (radialSymbolTop d) (domainFourierIsometry hs (radialEigenbasis hs i))‖^2) at hM
  rw [hM.tsum_sub (radialEigenbasis_square_summable hs), radial_multiplier_free_trace hs,
    radialSecondTraceLoss, radialEigenbasis_square_trace hs]

lemma radialEigenMeasure_variance_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : Summable (fun i : RadialEigenIndex hs =>
      ∫ ξ, (radialSymbol d ξ-i.1.re)^2 ∂radialEigenMeasure hs i) := by
  have hM := hs_summable_columns ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)).comp
    (domainFourierIsometry hs).toContinuousLinearMap) (radialEigenbasis hs)
    (radial_multiplier_inclusion_energy_lt_top hs (radialEigenbasis hs))
  change Summable (fun i : RadialEigenIndex hs => ‖boundedMultiplier (angularFrequencyMeasure d)
    (radialSymbolTop d) (domainFourierIsometry hs (radialEigenbasis hs i))‖^2) at hM
  have hh := hM.sub (radialEigenbasis_square_summable hs)
  exact hh.congr (fun i => (radialEigenMeasure_variance hs i).symm)

end HighDimPolya

end
end

/-! ## Positive-part trace discrepancy of the radial compression -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal

lemma radialPositivePart_continuous (d : ℕ) (y : ℝ) :
    Continuous (fun ξ => max (radialSymbol d ξ-y) 0) :=
  ((radialSymbol_continuous d).sub continuous_const).max continuous_const

lemma integrable_radialPositivePart (d : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Integrable (fun ξ => max (radialSymbol d ξ-y) 0) (angularFrequencyMeasure d) := by
  refine (integrable_radialSymbol d).mono' (radialPositivePart_continuous d y).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ hy) (radialSymbol_pos d ξ).le

lemma radialPositivePart_diagonal {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {y : ℝ} (hy : 0 ≤ y) (i : RadialEigenIndex hs) :
    (⟪positiveMultiplierCompression Ω (fun ξ => max (radialSymbol d ξ-y) 0)
      (radialPositivePart_continuous d y) (fun _ => le_max_right _ _) (integrable_radialPositivePart d hy)
      (radialEigenbasis hs i), radialEigenbasis hs i⟫_ℂ).re =
      ∫ ξ, max (radialSymbol d ξ-y) 0 ∂radialEigenMeasure hs i := by
  rw [integral_radialEigenMeasure]
  exact positiveMultiplierCompression_quadratic hs _ _ _ _ _

lemma radialPositivePart_sum_integrals {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {y : ℝ} (hy : 0 ≤ y) :
    (∑' i : RadialEigenIndex hs, ENNReal.ofReal
      (∫ ξ, max (radialSymbol d ξ-y) 0 ∂radialEigenMeasure hs i)) =
      volume Ω * ENNReal.ofReal (∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d) := by
  have hh := positiveMultiplierCompression_trace Ω (fun ξ => max (radialSymbol d ξ-y) 0)
    (radialPositivePart_continuous d y) (fun _ => le_max_right _ _) (integrable_radialPositivePart d hy) (radialEigenbasis hs)
  unfold positiveDiagonalTrace at hh
  simp_rw [radialPositivePart_diagonal hs hy] at hh
  exact hh

lemma radialPositivePart_integrals_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {y : ℝ} (hy : 0 ≤ y) :
    Summable (fun i : RadialEigenIndex hs =>
      ∫ ξ, max (radialSymbol d ξ-y) 0 ∂radialEigenMeasure hs i) := by
  have hf : (∑' i : RadialEigenIndex hs, ENNReal.ofReal
      (∫ ξ, max (radialSymbol d ξ-y) 0 ∂radialEigenMeasure hs i)) ≠ ⊤ := by
    rw [radialPositivePart_sum_integrals hs hy]
    exact (ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) univ)
      ENNReal.ofReal_lt_top).ne
  have hh := ENNReal.summable_toReal hf
  have hn (i : RadialEigenIndex hs) : 0 ≤ ∫ ξ, max (radialSymbol d ξ-y) 0 ∂radialEigenMeasure hs i :=
    integral_nonneg (fun _ => le_max_right _ _)
  simpa only [ENNReal.toReal_ofReal (hn _)] using hh

lemma radialPositivePart_integrals_trace {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {y : ℝ} (hy : 0 ≤ y) :
    (∑' i : RadialEigenIndex hs, ∫ ξ, max (radialSymbol d ξ-y) 0 ∂radialEigenMeasure hs i) =
      realVolume Ω * ∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d := by
  have hh := radialPositivePart_sum_integrals hs hy
  have hn (i : RadialEigenIndex hs) : 0 ≤ ∫ ξ, max (radialSymbol d ξ-y) 0 ∂radialEigenMeasure hs i :=
    integral_nonneg (fun _ => le_max_right _ _)
  rw [← ENNReal.ofReal_tsum_of_nonneg hn (radialPositivePart_integrals_summable hs hy)] at hh
  have hf : volume Ω ≠ ⊤ := by
    exact (show volume Ω < ⊤ from by simpa using measure_lt_top (volume.restrict Ω) univ).ne
  have hV : volume Ω = ENNReal.ofReal (realVolume Ω) := by
    rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf]
  rw [hV, ← ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)] at hh
  exact (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg (fun _ => integral_nonneg (fun _ => le_max_right _ _)))
    (mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun _ => le_max_right _ _)))).mp hh

lemma radialPositivePart_eigen_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {y : ℝ} (hy : 0 ≤ y) :
    Summable (fun i : RadialEigenIndex hs => max (i.1.re-y) 0) := by
  exact (radialEigenbasis_summable hs).of_nonneg_of_le (fun _ => le_max_right _ _)
    (fun i => max_le (sub_le_self _ hy) (radialEigenbasis_nonneg hs i))

/-- Nonnormalized positive-part trace loss. The eigenvalue sum is
convergent and is the spectral trace of the compressed positive part. -/
def radialPositivePartLoss {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (y : ℝ) : ℝ :=
  realVolume Ω * (∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d) -
    ∑' i : RadialEigenIndex hs, max (i.1.re-y) 0

lemma radialPositivePartLoss_nonneg {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ radialPositivePartLoss hs y := by
  unfold radialPositivePartLoss
  apply sub_nonneg.mpr
  rw [← radialPositivePart_integrals_trace hs hy]
  exact Summable.tsum_le_tsum (fun i => radialEigenMeasure_positive_part hs i y)
    (radialPositivePart_eigen_summable hs hy) (radialPositivePart_integrals_summable hs hy)

end HighDimPolya

end
end

/-! ## Exact positive-part layer integral -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma positivePart_layer_integral {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in Ioi (0:ℝ), max (x-y) 0) = x^2/2 := by
  have he : (∫ y in Ioi (0:ℝ), max (x-y) 0) =
      ∫ y in Ioc (0:ℝ) x, max (x-y) 0 := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi Ioc_subset_Ioi_self ?_
    apply Filter.Eventually.of_forall
    intro y hy
    have hxy : x < y := by
      rcases hy with ⟨hy0, hyx⟩
      have hn : ¬ y ≤ x := fun h => hyx ⟨hy0, h⟩
      exact lt_of_not_ge hn
    exact max_eq_right (sub_nonpos.mpr hxy.le)
  rw [he, ← intervalIntegral.integral_of_le hx]
  have hf : (∫ y in (0:ℝ)..x, max (x-y) 0) = ∫ y in (0:ℝ)..x, x-y := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y hy
    rw [uIoc_of_le hx] at hy
    exact max_eq_left (sub_nonneg.mpr hy.2)
  rw [hf]
  have hi : (∫ y in (0:ℝ)..x, x-y) =
      (∫ _ in (0:ℝ)..x, x) - ∫ y in (0:ℝ)..x, y := by
    exact intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
  rw [hi, intervalIntegral.integral_const, integral_id]
  simp only [sub_zero, smul_eq_mul, zero_pow (by decide : (2:ℕ) ≠ 0)]
  ring

lemma integrableOn_positivePart_layer {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y => max (x-y) 0) (Ioi (0:ℝ)) := by
  have hf : IntegrableOn (fun y => max (x-y) 0) (Ioc (0:ℝ) x) :=
    ((continuous_const.sub continuous_id).max continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hz : IntegrableOn (fun y => max (x-y) 0) (Ioi x) := by
    apply integrableOn_zero.congr_fun _ measurableSet_Ioi
    intro y hy
    exact (max_eq_right (sub_nonpos.mpr hy.le)).symm
  rw [← Ioc_union_Ioi_eq_Ioi hx]
  exact integrableOn_union.mpr ⟨hf, hz⟩

lemma integrable_positivePart_product {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (f : X → ℝ) (hm : StronglyMeasurable f) (hn : ∀ x, 0 ≤ f x)
    (h2 : Integrable (fun x => f x^2) μ) :
    Integrable (fun z : X × ℝ => max (f z.1-z.2) 0) (μ.prod (volume.restrict (Ioi 0))) := by
  have hsm : StronglyMeasurable (fun z : X × ℝ => max (f z.1-z.2) 0) :=
    ((hm.measurable.comp measurable_fst).sub measurable_snd).max measurable_const |>.stronglyMeasurable
  apply (integrable_prod_iff hsm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun x => integrableOn_positivePart_layer (hn x)), ?_⟩
  have he (x : X) : (∫ y in Ioi (0:ℝ), ‖max (f x-y) 0‖) = f x^2/2 := by
    simp_rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact positivePart_layer_integral (hn x)
  simp_rw [he]
  exact h2.div_const 2

/-- Fubini gives the second layer moment of an actual nonnegative L² profile. -/
lemma positivePart_integral_swap {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (f : X → ℝ) (hm : StronglyMeasurable f) (hn : ∀ x, 0 ≤ f x)
    (h2 : Integrable (fun x => f x^2) μ) :
    (∫ y in Ioi (0:ℝ), ∫ x, max (f x-y) 0 ∂μ) = (∫ x, f x^2 ∂μ)/2 := by
  rw [← integral_integral_swap (integrable_positivePart_product μ f hm hn h2)]
  simp_rw [positivePart_layer_integral (hn _)]
  exact integral_div 2 _

end HighDimPolya

end
end

/-! ## Exact second layer moment of the positive-part trace loss -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma integrableOn_radialPositivePart_free (d : ℕ) :
    IntegrableOn (fun y => ∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d) (Ioi (0:ℝ)) :=
  (integrable_positivePart_product (angularFrequencyMeasure d) (radialSymbol d)
    (radialSymbol_continuous d).stronglyMeasurable (fun ξ => (radialSymbol_pos d ξ).le)
    (integrable_radialSymbol_sq d)).integral_prod_right

lemma radialPositivePart_free_layer (d : ℕ) :
    (∫ y in Ioi (0:ℝ), ∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d) =
      (∫ ξ, radialSymbol d ξ^2 ∂angularFrequencyMeasure d)/2 :=
  positivePart_integral_swap (angularFrequencyMeasure d) (radialSymbol d)
    (radialSymbol_continuous d).stronglyMeasurable (fun ξ => (radialSymbol_pos d ξ).le)
    (integrable_radialSymbol_sq d)

lemma radialPositivePart_eigen_layer {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∫ y in Ioi (0:ℝ), ∑' i : RadialEigenIndex hs, max (i.1.re-y) 0) =
      (∑' i : RadialEigenIndex hs, ‖i.1‖^2)/2 := by
  have hi (i : RadialEigenIndex hs) : IntegrableOn (fun y => max (i.1.re-y) 0) (Ioi (0:ℝ)) :=
    integrableOn_positivePart_layer (radialEigenbasis_nonneg hs i)
  have he (i : RadialEigenIndex hs) : (∫ y in Ioi (0:ℝ), ‖max (i.1.re-y) 0‖) = ‖i.1‖^2/2 := by
    simp_rw [Real.norm_of_nonneg (le_max_right _ _)]
    rw [positivePart_layer_integral (radialEigenbasis_nonneg hs i), radialEigenbasis_norm_eq_real hs i]
  have hsum : Summable (fun i : RadialEigenIndex hs => ∫ y in Ioi (0:ℝ), ‖max (i.1.re-y) 0‖) := by
    simp_rw [he]
    exact (radialEigenbasis_square_summable hs).div_const 2
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  have hv (i : RadialEigenIndex hs) : (∫ y in Ioi (0:ℝ), max (i.1.re-y) 0) = ‖i.1‖^2/2 := by
    rw [positivePart_layer_integral (radialEigenbasis_nonneg hs i), radialEigenbasis_norm_eq_real hs i]
  simp_rw [hv]
  exact tsum_div_const

lemma integrableOn_radialPositivePart_eigen {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    IntegrableOn (fun y => ∑' i : RadialEigenIndex hs, max (i.1.re-y) 0) (Ioi (0:ℝ)) := by
  refine ((integrableOn_radialPositivePart_free d).const_mul (realVolume Ω)).mono' ?_ ?_
  · exact (Measurable.tsum (fun i : RadialEigenIndex hs =>
      (measurable_const.sub measurable_id).max measurable_const)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (tsum_nonneg (fun _ => le_max_right _ _))]
    have hh := radialPositivePartLoss_nonneg hs hy.le
    exact sub_nonneg.mp hh

lemma integrableOn_radialPositivePartLoss {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : IntegrableOn (radialPositivePartLoss hs) (Ioi (0:ℝ)) :=
  ((integrableOn_radialPositivePart_free d).const_mul (realVolume Ω)).sub
    (integrableOn_radialPositivePart_eigen hs)

/-- Exact second layer moment in the compression spectrum. -/
lemma radialPositivePartLoss_layer {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∫ y in Ioi (0:ℝ), radialPositivePartLoss hs y) = radialSecondTraceLoss hs (radialEigenbasis hs)/2 := by
  change (∫ y in Ioi (0:ℝ), realVolume Ω *
    (∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d) -
    ∑' i : RadialEigenIndex hs, max (i.1.re-y) 0) = _
  rw [integral_sub ((integrableOn_radialPositivePart_free d).const_mul (realVolume Ω))
    (integrableOn_radialPositivePart_eigen hs), integral_const_mul, radialPositivePart_free_layer,
    radialPositivePart_eigen_layer, radialSecondTraceLoss, radialEigenbasis_square_trace hs]
  ring

/-- The first D_p moment lower estimate before normalization, with the
manuscript's exact factor one half. -/
lemma radialPositivePartLoss_layer_lower {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ < 1) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d), ∀ hs : MeasurableSet Ω,
      ∀ _hp : 0 < volume Ω, ∀ hf : volume Ω < ⊤,
      letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
      ((1-c₀)*profileSquareMass/2) * weylTerm Ω ((d:ℝ)/2) * heatDeficit Ω ((d:ℝ)/2) ≤
        ∫ y in Ioi (0:ℝ), radialPositivePartLoss hs y := by
  obtain ⟨D, hD⟩ := radialSecondTraceLoss_lower hc₀ hc₁
  refine ⟨D, fun d hd Ω hs hp hf => ?_⟩
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hh := hD d hd Ω hs hp hf (RadialEigenIndex hs) (radialEigenbasis hs)
  rw [radialPositivePartLoss_layer hs]
  nlinarith only [hh]

/-- Normalized D_p from the manuscript, using the compressed
spectrum and its proved convergent positive-part trace. -/
@[expose] def radialDp {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (y : ℝ) : ℝ :=
  radialPositivePartLoss hs y / (weylTerm Ω ((d:ℝ)/2) * heatDeficit Ω ((d:ℝ)/2))

lemma radialDp_nonneg {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ radialDp hs y := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hW : 0 < weylTerm Ω ((d:ℝ)/2) := by
    have he : weylTerm Ω ((d:ℝ)/2) = realVolume Ω * radialWeylDensity d := by
      unfold weylTerm radialWeylDensity
      ring
    rw [he]
    exact mul_pos (realVolume_pos hp hf) (radialWeylDensity_pos hd)
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hα := (heatDeficit_bounds hd hs hp hf (half_pos hdR)).1
  exact div_nonneg (radialPositivePartLoss_nonneg hs hy) (mul_pos hW hα).le

lemma radialDp_layer {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∫ y in Ioi (0:ℝ), radialDp hs y) = radialSecondTraceLoss hs (radialEigenbasis hs) /
      (2 * (weylTerm Ω ((d:ℝ)/2) * heatDeficit Ω ((d:ℝ)/2))) := by
  unfold radialDp
  rw [integral_div, radialPositivePartLoss_layer hs]
  ring

lemma integrableOn_radialDp {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : IntegrableOn (radialDp hs) (Ioi (0:ℝ)) :=
  (integrableOn_radialPositivePartLoss hs).div_const _

/-- Lower bound for the first normalized integral of Dₚ.
The weighted upper bounds are proved in the tail estimates. -/
lemma radialDp_layer_lower {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ < 1) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d), ∀ hs : MeasurableSet Ω,
      ∀ _hp : 0 < volume Ω, ∀ _hf : volume Ω < ⊤,
      ((1-c₀)*profileSquareMass/2) ≤ ∫ y in Ioi (0:ℝ), radialDp hs y := by
  obtain ⟨D, hD⟩ := radialPositivePartLoss_layer_lower hc₀ hc₁
  refine ⟨max D 1, fun d hd Ω hs hp hf => ?_⟩
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hdim : 0 < d := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right D 1).trans hd)
  have hW : 0 < weylTerm Ω ((d:ℝ)/2) := by
    have he : weylTerm Ω ((d:ℝ)/2) = realVolume Ω * radialWeylDensity d := by
      unfold weylTerm radialWeylDensity
      ring
    rw [he]
    exact mul_pos (realVolume_pos hp hf) (radialWeylDensity_pos hdim)
  have hdR : (0:ℝ) < d := by exact_mod_cast hdim
  have hα := (heatDeficit_bounds hdim hs hp hf (half_pos hdR)).1
  have hh := hD d ((le_max_left D 1).trans hd) Ω hs hp hf
  unfold radialDp
  rw [integral_div]
  apply (le_div_iff₀ (mul_pos hW hα)).mpr
  simpa only [mul_assoc] using hh

/-- Uniform little-o formulation of the first moment lower bound, with the
literal J/2 constant and a threshold independent of the finite-volume set. -/
lemma radialDp_layer_lower_epsilon {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d), ∀ hs : MeasurableSet Ω,
      ∀ _hp : 0 < volume Ω, ∀ _hf : volume Ω < ⊤,
      profileSquareMass/2-ε ≤ ∫ y in Ioi (0:ℝ), radialDp hs y := by
  let c₀ := min (ε/profileSquareMass) (1/2:ℝ)
  have hJ := profileSquareMass_pos
  have hc₀ : 0 < c₀ := lt_min (div_pos hε hJ) (by norm_num)
  have hc₁ : c₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨D, hD⟩ := radialDp_layer_lower hc₀ hc₁
  refine ⟨D, fun d hd Ω hs hp hf => ?_⟩
  have hh := hD d hd Ω hs hp hf
  have hm := (mul_le_mul_of_nonneg_right (min_le_left (ε/profileSquareMass) (1/2:ℝ)) hJ.le)
  rw [div_mul_cancel₀ ε hJ.ne'] at hm
  change c₀*profileSquareMass ≤ ε at hm
  linarith only [hh, hm, hε]

end HighDimPolya

end
end

/-! ## Exact y-weighted positive-part layer integral -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma positivePart_weighted_layer_integral {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in Ioi (0:ℝ), y*max (x-y) 0) = x^3/6 := by
  have he : (∫ y in Ioi (0:ℝ), y*max (x-y) 0) =
      ∫ y in Ioc (0:ℝ) x, y*max (x-y) 0 := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi Ioc_subset_Ioi_self ?_
    apply Filter.Eventually.of_forall
    intro y hy
    have hxy : x < y := by
      rcases hy with ⟨hy0, hyx⟩
      exact lt_of_not_ge (fun h => hyx ⟨hy0, h⟩)
    rw [max_eq_right (sub_nonpos.mpr hxy.le), mul_zero]
  rw [he, ← intervalIntegral.integral_of_le hx]
  have hf : (∫ y in (0:ℝ)..x, y*max (x-y) 0) = ∫ y in (0:ℝ)..x, x*y-y^2 := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y hy
    rw [uIoc_of_le hx] at hy
    rw [max_eq_left (sub_nonneg.mpr hy.2)]
    ring
  rw [hf]
  have he' : (∫ y in (0:ℝ)..x, x*y-y^2) =
      (∫ y in (0:ℝ)..x, x*y)-(∫ y in (0:ℝ)..x, y^2) :=
    intervalIntegral.integral_sub ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      ((continuous_id.pow 2).intervalIntegrable _ _)
  rw [he', intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num
  ring

lemma integrableOn_positivePart_weighted_layer {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y => y*max (x-y) 0) (Ioi (0:ℝ)) := by
  have hf : IntegrableOn (fun y => y*max (x-y) 0) (Ioc (0:ℝ) x) :=
    (continuous_id.mul ((continuous_const.sub continuous_id).max continuous_const)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hz : IntegrableOn (fun y => y*max (x-y) 0) (Ioi x) := by
    apply integrableOn_zero.congr_fun _ measurableSet_Ioi
    intro y hy
    change (0:ℝ) = y*max (x-y) 0
    rw [max_eq_right (sub_nonpos.mpr hy.le), mul_zero]
  rw [← Ioc_union_Ioi_eq_Ioi hx]
  exact integrableOn_union.mpr ⟨hf, hz⟩

lemma integrable_positivePart_weighted_product {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (f : X → ℝ) (hm : StronglyMeasurable f) (hn : ∀ x, 0 ≤ f x)
    (h3 : Integrable (fun x => f x^3) μ) :
    Integrable (fun z : X × ℝ => z.2*max (f z.1-z.2) 0) (μ.prod (volume.restrict (Ioi 0))) := by
  have hsm : StronglyMeasurable (fun z : X × ℝ => z.2*max (f z.1-z.2) 0) :=
    (measurable_snd.mul (((hm.measurable.comp measurable_fst).sub measurable_snd).max measurable_const)).stronglyMeasurable
  apply (integrable_prod_iff hsm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun x => integrableOn_positivePart_weighted_layer (hn x)), ?_⟩
  have he (x : X) : (∫ y in Ioi (0:ℝ), ‖y*max (f x-y) 0‖) = f x^3/6 := by
    have hh : (fun y => ‖y*max (f x-y) 0‖) =ᵐ[volume.restrict (Ioi 0)] fun y => y*max (f x-y) 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact Real.norm_of_nonneg (mul_nonneg hy.le (le_max_right _ _))
    rw [integral_congr_ae hh]
    exact positivePart_weighted_layer_integral (hn x)
  simp_rw [he]
  exact h3.div_const 6

lemma positivePart_weighted_integral_swap {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (f : X → ℝ) (hm : StronglyMeasurable f) (hn : ∀ x, 0 ≤ f x)
    (h3 : Integrable (fun x => f x^3) μ) :
    (∫ y in Ioi (0:ℝ), ∫ x, y*max (f x-y) 0 ∂μ) = (∫ x, f x^3 ∂μ)/6 := by
  rw [← integral_integral_swap (integrable_positivePart_weighted_product μ f hm hn h3)]
  simp_rw [positivePart_weighted_layer_integral (hn _)]
  exact integral_div 6 _

end HighDimPolya

end
end

/-! ## Exact y-weighted moment in the radial compression spectrum -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma integrable_radialSymbol_cube (d : ℕ) :
    Integrable (fun ξ => radialSymbol d ξ^3) (angularFrequencyMeasure d) := by
  refine ((integrable_radialSymbol_sq d).const_mul (profile ((d:ℝ)/2))).mono'
    ((radialSymbol_continuous d).pow 3).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun ξ => by
    rw [Real.norm_of_nonneg (pow_nonneg (radialSymbol_pos d ξ).le 3)]
    have hh := mul_le_mul_of_nonneg_right (radialSymbol_le d ξ) (sq_nonneg (radialSymbol d ξ))
    convert hh using 1; ring)

lemma radialEigenbasis_cube_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : Summable (fun i : RadialEigenIndex hs => i.1.re^3) := by
  apply ((radialEigenbasis_square_summable hs).mul_left
    ‖domainMultiplierCompression hs (radialSymbolTop d)‖).of_nonneg_of_le
  · intro i
    exact pow_nonneg (radialEigenbasis_nonneg hs i) 3
  · intro i
    have hh := mul_le_mul_of_nonneg_right (radialEigenbasis_norm hs i) (sq_nonneg ‖i.1‖)
    rw [radialEigenbasis_norm_eq_real hs i] at hh
    rw [radialEigenbasis_norm_eq_real hs i]
    convert hh using 1; ring

lemma radialPositivePart_weighted_free_layer (d : ℕ) :
    (∫ y in Ioi (0:ℝ), y*(∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d)) =
      (∫ ξ, radialSymbol d ξ^3 ∂angularFrequencyMeasure d)/6 := by
  simp_rw [← integral_const_mul]
  exact positivePart_weighted_integral_swap (angularFrequencyMeasure d) (radialSymbol d)
    (radialSymbol_continuous d).stronglyMeasurable (fun ξ => (radialSymbol_pos d ξ).le)
    (integrable_radialSymbol_cube d)

lemma radialPositivePart_weighted_eigen_layer {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∫ y in Ioi (0:ℝ), y*(∑' i : RadialEigenIndex hs, max (i.1.re-y) 0)) =
      (∑' i : RadialEigenIndex hs, i.1.re^3)/6 := by
  have hi (i : RadialEigenIndex hs) : IntegrableOn (fun y => y*max (i.1.re-y) 0) (Ioi (0:ℝ)) :=
    integrableOn_positivePart_weighted_layer (radialEigenbasis_nonneg hs i)
  have he (i : RadialEigenIndex hs) : (∫ y in Ioi (0:ℝ), ‖y*max (i.1.re-y) 0‖) = i.1.re^3/6 := by
    apply (integral_congr_ae ?_).trans (positivePart_weighted_layer_integral (radialEigenbasis_nonneg hs i))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact Real.norm_of_nonneg (mul_nonneg hy.le (le_max_right _ _))
  have hsum : Summable (fun i : RadialEigenIndex hs => ∫ y in Ioi (0:ℝ), ‖y*max (i.1.re-y) 0‖) := by
    simp_rw [he]
    exact (radialEigenbasis_cube_summable hs).div_const 6
  simp_rw [← tsum_mul_left]
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  simp_rw [positivePart_weighted_layer_integral (radialEigenbasis_nonneg hs _)]
  exact tsum_div_const

lemma integrableOn_radialPositivePart_weighted_free (d : ℕ) :
    IntegrableOn (fun y => y*(∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d)) (Ioi (0:ℝ)) := by
  have hi := (integrable_positivePart_weighted_product (angularFrequencyMeasure d) (radialSymbol d)
    (radialSymbol_continuous d).stronglyMeasurable (fun ξ => (radialSymbol_pos d ξ).le)
    (integrable_radialSymbol_cube d)).integral_prod_right
  simp_rw [integral_const_mul] at hi
  exact hi

lemma integrableOn_radialPositivePart_weighted_eigen {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    IntegrableOn (fun y => y*(∑' i : RadialEigenIndex hs, max (i.1.re-y) 0)) (Ioi (0:ℝ)) := by
  refine ((integrableOn_radialPositivePart_weighted_free d).const_mul (realVolume Ω)).mono' ?_ ?_
  · exact (measurable_id.mul (Measurable.tsum (fun i : RadialEigenIndex hs =>
      (measurable_const.sub measurable_id).max measurable_const))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg hy.le (tsum_nonneg (fun _ => le_max_right _ _)))]
    have hh := sub_nonneg.mp (radialPositivePartLoss_nonneg hs hy.le)
    have hm := mul_le_mul_of_nonneg_left hh hy.le
    convert hm using 1; ring

lemma radialPositivePartLoss_weighted_layer {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∫ y in Ioi (0:ℝ), y*radialPositivePartLoss hs y) =
      (realVolume Ω*(∫ ξ, radialSymbol d ξ^3 ∂angularFrequencyMeasure d)-
        ∑' i : RadialEigenIndex hs, i.1.re^3)/6 := by
  have he : (fun y => y*radialPositivePartLoss hs y) = fun y =>
      realVolume Ω*(y*(∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d))-
        y*(∑' i : RadialEigenIndex hs, max (i.1.re-y) 0) := by
    funext y
    unfold radialPositivePartLoss
    ring
  rw [he, integral_sub ((integrableOn_radialPositivePart_weighted_free d).const_mul (realVolume Ω))
    (integrableOn_radialPositivePart_weighted_eigen hs), integral_const_mul,
    radialPositivePart_weighted_free_layer, radialPositivePart_weighted_eigen_layer]
  ring

lemma integrableOn_radialPositivePartLoss_weighted {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    IntegrableOn (fun y => y*radialPositivePartLoss hs y) (Ioi (0:ℝ)) := by
  have he : (fun y => y*radialPositivePartLoss hs y) = fun y =>
      realVolume Ω*(y*(∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d))-
        y*(∑' i : RadialEigenIndex hs, max (i.1.re-y) 0) := by
    funext y
    unfold radialPositivePartLoss
    ring
  rw [he]
  exact ((integrableOn_radialPositivePart_weighted_free d).const_mul (realVolume Ω)).sub
    (integrableOn_radialPositivePart_weighted_eigen hs)

lemma radialDp_weighted_layer {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∫ y in Ioi (0:ℝ), y*radialDp hs y) =
      (realVolume Ω*(∫ ξ, radialSymbol d ξ^3 ∂angularFrequencyMeasure d)-
        ∑' i : RadialEigenIndex hs, i.1.re^3)/
        (6*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2))) := by
  have he : (fun y => y*radialDp hs y) = fun y => (y*radialPositivePartLoss hs y)/
      (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
    funext y
    unfold radialDp
    ring
  rw [he, integral_div, radialPositivePartLoss_weighted_layer]
  ring

lemma integrableOn_radialDp_weighted {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    IntegrableOn (fun y => y*radialDp hs y) (Ioi (0:ℝ)) := by
  have he : (fun y => y*radialDp hs y) = fun y => (y*radialPositivePartLoss hs y)/
      (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
    funext y
    unfold radialDp
    ring
  rw [he]
  exact (integrableOn_radialPositivePartLoss_weighted hs).div_const _

end HighDimPolya

end
end
