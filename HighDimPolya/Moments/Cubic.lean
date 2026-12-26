/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Moments.Layers
import Mathlib.Tactic

/-! # Cubic trace deficit and translations of the squared symbol -/

/-! ## Radial multiplier cubic column identity -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

lemma radial_multiplier_isPositive (d : ℕ) :
    (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)).IsPositive := by
  apply (isPositive_def').mpr
  refine ⟨radial_multiplier_isSelfAdjoint d, fun u => ?_⟩
  change 0 ≤ RCLike.re ⟪boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d) u,u⟫_ℂ
  rw [L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  apply integral_nonneg_of_ae
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) (radialSymbolTop d) u,
    radialSymbolTop_coeFn d] with ξ hM hg
  change 0 ≤ Complex.re ⟪boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d) u ξ,u ξ⟫_ℂ
  rw [hM, hg, ← smul_eq_mul, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
  change 0 ≤ Complex.re ((radialSymbol d ξ:ℂ)*((‖u ξ‖:ℂ)^2))
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (radialSymbol_pos d ξ).le (sq_nonneg _)

lemma radial_multiplier_cubic_column {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    Complex.re ⟪boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
      (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
        (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
          (domainFourierIsometry hs (radialEigenbasis hs i)))),
      domainFourierIsometry hs (radialEigenbasis hs i)⟫_ℂ =
      ∫ ξ, radialSymbol d ξ^3 ∂radialEigenMeasure hs i := by
  rw [integral_radialEigenMeasure]
  rw [L2.inner_def]
  change RCLike.re (∫ ξ : Ambient d, ⟪boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
      (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
        (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
          (domainFourierIsometry hs (radialEigenbasis hs i)))) ξ,
      domainFourierIsometry hs (radialEigenbasis hs i) ξ⟫_ℂ ∂angularFrequencyMeasure d) = _
  rw [← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  let u := domainFourierIsometry hs (radialEigenbasis hs i)
  let M := boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) (radialSymbolTop d) u,
    boundedMultiplier_coeFn (angularFrequencyMeasure d) (radialSymbolTop d) (M u),
    boundedMultiplier_coeFn (angularFrequencyMeasure d) (radialSymbolTop d) (M (M u)),
    radialSymbolTop_coeFn d] with ξ h1 h2 h3 hg
  change Complex.re ⟪M (M (M u)) ξ,u ξ⟫_ℂ = radialSymbol d ξ^3*‖u ξ‖^2
  rw [h3, h2, h1, hg]
  have he : (radialSymbol d ξ:ℂ)*((radialSymbol d ξ:ℂ)*((radialSymbol d ξ:ℂ)*u ξ)) =
      ((radialSymbol d ξ^3:ℝ):ℂ) • u ξ := by simp only [smul_eq_mul, Complex.ofReal_pow]; ring
  rw [he, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
  change Complex.re (((radialSymbol d ξ^3:ℝ):ℂ)*((‖u ξ‖:ℂ)^2)) = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma radial_cubic_column_upper {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    (∫ ξ, radialSymbol d ξ^3 ∂radialEigenMeasure hs i)-i.1.re^3 ≤
      ‖compressionOffDiagonal (domainFourierIsometry hs)
        (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)) (radialEigenbasis hs i)‖^2 +
      ‖compressionOffDiagonal (domainFourierIsometry hs)
        ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)).comp
          (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d))) (radialEigenbasis hs i)‖^2 := by
  have he : adjoint (domainFourierIsometry hs).toContinuousLinearMap
      (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
        (domainFourierIsometry hs (radialEigenbasis hs i))) = (i.1.re:ℂ) • radialEigenbasis hs i := by
    have hh := radialEigenbasis_eigen hs i
    change _ = i.1 • radialEigenbasis hs i at hh
    rw [Complex.conj_eq_iff_re.mp (radialEigenbasis_real hs i)]
    exact hh
  have hh := compression_cubic_eigen_loss_upper (domainFourierIsometry hs)
    (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)) (radial_multiplier_isPositive d)
    (radialEigenbasis hs i) i.1.re (radialEigenbasis_nonneg hs i) he
  rw [radial_multiplier_cubic_column hs i, (radialEigenbasis hs).orthonormal.norm_eq_one, one_pow, mul_one] at hh
  exact hh

end HighDimPolya

end
end

/-! ## Free positive-symbol trace in eigenvector spectral measures -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace ENNReal

lemma positiveSymbol_diagonal_eigenMeasure {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ) (hc : Continuous a)
    (ha : ∀ ξ, 0 ≤ a ξ) (hi : Integrable a (angularFrequencyMeasure d)) (i : RadialEigenIndex hs) :
    (⟪positiveMultiplierCompression Ω a hc ha hi (radialEigenbasis hs i), radialEigenbasis hs i⟫_ℂ).re =
      ∫ ξ, a ξ ∂radialEigenMeasure hs i := by
  rw [integral_radialEigenMeasure]
  exact positiveMultiplierCompression_quadratic hs a hc ha hi _

lemma positiveSymbol_sum_integrals {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ) (hc : Continuous a)
    (ha : ∀ ξ, 0 ≤ a ξ) (hi : Integrable a (angularFrequencyMeasure d)) :
    (∑' i : RadialEigenIndex hs, ENNReal.ofReal (∫ ξ, a ξ ∂radialEigenMeasure hs i)) =
      volume Ω*ENNReal.ofReal (∫ ξ, a ξ ∂angularFrequencyMeasure d) := by
  have hh := positiveMultiplierCompression_trace Ω a hc ha hi (radialEigenbasis hs)
  unfold positiveDiagonalTrace at hh
  simp_rw [positiveSymbol_diagonal_eigenMeasure hs a hc ha hi] at hh
  exact hh

lemma positiveSymbol_integrals_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ) (hc : Continuous a)
    (ha : ∀ ξ, 0 ≤ a ξ) (hi : Integrable a (angularFrequencyMeasure d)) :
    Summable (fun i : RadialEigenIndex hs => ∫ ξ, a ξ ∂radialEigenMeasure hs i) := by
  have hf : (∑' i : RadialEigenIndex hs, ENNReal.ofReal (∫ ξ, a ξ ∂radialEigenMeasure hs i)) ≠ ⊤ := by
    rw [positiveSymbol_sum_integrals hs a hc ha hi]
    exact (ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) univ)
      ENNReal.ofReal_lt_top).ne
  have hh := ENNReal.summable_toReal hf
  have hn (i : RadialEigenIndex hs) : 0 ≤ ∫ ξ, a ξ ∂radialEigenMeasure hs i := integral_nonneg ha
  simpa only [ENNReal.toReal_ofReal (hn _)] using hh

lemma positiveSymbol_integrals_trace {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (a : Ambient d → ℝ) (hc : Continuous a)
    (ha : ∀ ξ, 0 ≤ a ξ) (hi : Integrable a (angularFrequencyMeasure d)) :
    (∑' i : RadialEigenIndex hs, ∫ ξ, a ξ ∂radialEigenMeasure hs i) =
      realVolume Ω*∫ ξ, a ξ ∂angularFrequencyMeasure d := by
  have hh := positiveSymbol_sum_integrals hs a hc ha hi
  have hn (i : RadialEigenIndex hs) : 0 ≤ ∫ ξ, a ξ ∂radialEigenMeasure hs i := integral_nonneg ha
  rw [← ENNReal.ofReal_tsum_of_nonneg hn (positiveSymbol_integrals_summable hs a hc ha hi)] at hh
  have hf : volume Ω ≠ ⊤ := by simpa using (measure_lt_top (volume.restrict Ω) univ).ne
  have hV : volume Ω = ENNReal.ofReal (realVolume Ω) := by
    rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf]
  rw [hV, ← ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)] at hh
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hn)
    (mul_nonneg ENNReal.toReal_nonneg (integral_nonneg ha))).mp hh

end HighDimPolya

end
end

/-! ## Finiteness and real energy of compression off-diagonal maps -/

public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

lemma compressionOffDiagonal_energy_le {ι : Type*} (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    (b : HilbertBasis ι ℂ H) :
    hilbertSchmidtEnergy (compressionOffDiagonal U M) b ≤ hilbertSchmidtEnergy (M.comp U.toContinuousLinearMap) b := by
  unfold hilbertSchmidtEnergy
  apply tsum_le_tsum
  intro i
  change ENNReal.ofReal (‖M (U (b i))-U (adjoint U.toContinuousLinearMap (M (U (b i))))‖^2) ≤ _
  rw [isometric_inclusion_variance_norm]
  exact ENNReal.ofReal_le_ofReal (sub_le_self _ (sq_nonneg _))

lemma compressionOffDiagonal_energy_lt_top {ι : Type*} (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    (b : HilbertBasis ι ℂ H) (hMU : hilbertSchmidtEnergy (M.comp U.toContinuousLinearMap) b < ⊤) :
    hilbertSchmidtEnergy (compressionOffDiagonal U M) b < ⊤ :=
  (compressionOffDiagonal_energy_le U M b).trans_lt hMU

lemma compressionOffDiagonal_real_energy {ι : Type*} (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    (b : HilbertBasis ι ℂ H) (hMU : hilbertSchmidtEnergy (M.comp U.toContinuousLinearMap) b < ⊤) :
    hilbertSchmidtEnergy (compressionOffDiagonal U M) b =
      ENNReal.ofReal (∑' i, ‖compressionOffDiagonal U M (b i)‖^2) :=
  hilbertSchmidtEnergy_ofReal_sum _ b (compressionOffDiagonal_energy_lt_top U M b hMU)

end HighDimPolya

end
end

/-! ## Cubic trace loss bounded by the two off-diagonal energies -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal

lemma radial_multiplier_square_inclusion_energy_lt_top {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] :
    hilbertSchmidtEnergy (((boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)).comp
      (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d))).comp
      (domainFourierIsometry hs).toContinuousLinearMap) (radialEigenbasis hs) < ⊤ := by
  rw [comp_assoc]
  have hh := hilbertSchmidtEnergy_comp_left (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d))
    ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)).comp
      (domainFourierIsometry hs).toContinuousLinearMap) (radialEigenbasis hs)
  exact hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (radial_multiplier_inclusion_energy_lt_top hs (radialEigenbasis hs)))

lemma radial_cubic_trace_loss_upper {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    realVolume Ω*(∫ ξ, radialSymbol d ξ^3 ∂angularFrequencyMeasure d)-
      (∑' i : RadialEigenIndex hs, i.1.re^3) ≤
      (∑' i : RadialEigenIndex hs, ‖compressionOffDiagonal (domainFourierIsometry hs)
        (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)) (radialEigenbasis hs i)‖^2)+
      (∑' i : RadialEigenIndex hs, ‖compressionOffDiagonal (domainFourierIsometry hs)
        ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)).comp
          (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d))) (radialEigenbasis hs i)‖^2) := by
  have hfree := positiveSymbol_integrals_summable hs (fun ξ => radialSymbol d ξ^3)
    ((radialSymbol_continuous d).pow 3) (fun ξ => pow_nonneg (radialSymbol_pos d ξ).le 3)
    (integrable_radialSymbol_cube d)
  rw [← positiveSymbol_integrals_trace hs (fun ξ => radialSymbol d ξ^3)
    ((radialSymbol_continuous d).pow 3) (fun ξ => pow_nonneg (radialSymbol_pos d ξ).le 3)
    (integrable_radialSymbol_cube d), ← hfree.tsum_sub (radialEigenbasis_cube_summable hs)]
  have h1 := hs_summable_columns _ (radialEigenbasis hs)
    (compressionOffDiagonal_energy_lt_top (domainFourierIsometry hs)
      (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)) (radialEigenbasis hs)
      (radial_multiplier_inclusion_energy_lt_top hs (radialEigenbasis hs)))
  have h2 := hs_summable_columns _ (radialEigenbasis hs)
    (compressionOffDiagonal_energy_lt_top (domainFourierIsometry hs)
      ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)).comp
        (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d))) (radialEigenbasis hs)
      (radial_multiplier_square_inclusion_energy_lt_top hs))
  rw [← h1.tsum_add h2]
  exact Summable.tsum_le_tsum (radial_cubic_column_upper hs)
    (hfree.sub (radialEigenbasis_cube_summable hs)) (h1.add h2)

end HighDimPolya

end
end

/-! ## Square-profile derivative moments -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma integrable_radialSymbol_fourth (d : ℕ) :
    Integrable (fun ξ => radialSymbol d ξ^4) (angularFrequencyMeasure d) := by
  refine ((integrable_radialSymbol_sq d).const_mul (profile ((d:ℝ)/2)^2)).mono'
    ((radialSymbol_continuous d).pow 4).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (pow_nonneg (radialSymbol_pos d ξ).le 4)]
  have hh := pow_le_pow_left₀ (radialSymbol_pos d ξ).le (radialSymbol_le d ξ) 2
  have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg (radialSymbol d ξ))
  convert hm using 1; ring

lemma integrable_radialDensity_squareSlope {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun s => radialDensity p s*(2*profile (-s)*profileSlope (-s))^2) := by
  have hc : Continuous (fun s : ℝ => (2*profile (-s)*profileSlope (-s))^2) :=
    ((continuous_const.mul (continuous_profile.comp continuous_neg)).mul
      (continuous_profileSlope.comp continuous_neg)).pow 2
  refine integrable_squareSlopeEnvelope.mono'
    ((measurable_radialDensity p).mul hc.measurable).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_of_nonneg (mul_nonneg (radialDensity_bounds hp s).1 (sq_nonneg _))]
  exact radialDensity_squareSlope_le hp s

lemma integrable_radialDensity_radius_squareSlope {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun s => radialDensity p s*((p+s)*(2*profile (-s)*profileSlope (-s))^2)) := by
  have hc : Continuous (fun s : ℝ => (p+s)*(2*profile (-s)*profileSlope (-s))^2) :=
    (continuous_const.add continuous_id).mul (((continuous_const.mul
      (continuous_profile.comp continuous_neg)).mul (continuous_profileSlope.comp continuous_neg)).pow 2)
  refine (integrable_squareSlopeRadiusEnvelope.const_mul p).mono'
    ((measurable_radialDensity p).mul hc.measurable).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro s
  have hn : 0 ≤ radialDensity p s*((p+s)*(2*profile (-s)*profileSlope (-s))^2) := by
    by_cases hs : -p < s
    · exact mul_nonneg (radialDensity_bounds hp s).1 (mul_nonneg (by linarith only [hs]) (sq_nonneg _))
    · rw [radialDensity, ite_eq_right hs, zero_mul]
  rw [Real.norm_of_nonneg hn]
  exact radialDensity_radius_squareSlope_le hp s

lemma integral_squareSlope_le {d : ℕ} (hd : 4 ≤ d) :
    (∫ ξ : Ambient d, (2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2
      ∂angularFrequencyMeasure d) ≤ radialWeylDensity d*∫ s, squareSlopeEnvelope s := by
  have hdim : 0 < d := by omega
  have hdR : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2:ℝ) ≤ (d:ℝ)/2 := by linarith only [hdR]
  have he := angular_integral_radialDensity hdim (fun s => (2*profile (-s)*profileSlope (-s))^2)
  dsimp only at he
  simp only [neg_sub] at he
  unfold radialSymbol
  rw [he]
  change radialWeylDensity d*(∫ s, radialDensity ((d:ℝ)/2) s*(2*profile (-s)*profileSlope (-s))^2) ≤ _
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_radialDensity_squareSlope hp)
    integrable_squareSlopeEnvelope (radialDensity_squareSlope_le hp)) (radialWeylDensity_pos hdim).le

lemma integral_radius_squareSlope_le {d : ℕ} (hd : 4 ≤ d) :
    (∫ ξ : Ambient d, ‖ξ‖^2*(2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2
      ∂angularFrequencyMeasure d) ≤ radialWeylDensity d*((d:ℝ)/2)*∫ s, squareSlopeRadiusEnvelope s := by
  have hdim : 0 < d := by omega
  have hdR : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2:ℝ) ≤ (d:ℝ)/2 := by linarith only [hdR]
  have he := angular_integral_radialDensity hdim (fun s => (((d:ℝ)/2)+s)*(2*profile (-s)*profileSlope (-s))^2)
  dsimp only at he
  simp only [neg_sub, add_sub_cancel] at he
  unfold radialSymbol
  rw [he]
  change radialWeylDensity d*(∫ s, radialDensity ((d:ℝ)/2) s*
    ((((d:ℝ)/2)+s)*(2*profile (-s)*profileSlope (-s))^2)) ≤ _
  have hi := integral_mono (integrable_radialDensity_radius_squareSlope hp)
    (integrable_squareSlopeRadiusEnvelope.const_mul ((d:ℝ)/2)) (radialDensity_radius_squareSlope_le hp)
  rw [integral_const_mul] at hi
  have hh := mul_le_mul_of_nonneg_left hi (radialWeylDensity_pos hdim).le
  simpa only [mul_assoc] using hh

lemma integrable_squareSlope (d : ℕ) :
    Integrable (fun ξ : Ambient d => (2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2)
      (angularFrequencyMeasure d) := by
  have hc : Continuous (fun ξ : Ambient d => (2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2) :=
    ((continuous_const.mul (radialSymbol_continuous d)).mul
      (continuous_profileSlope.comp (continuous_const.sub (continuous_norm.pow 2)))).pow 2
  refine ((integrable_radialSymbol_sq d).const_mul 4).mono' hc.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hb : profileSlope ((d:ℝ)/2-‖ξ‖^2)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (profileSlope_pos _).le (profileSlope_lt_one _).le 2
  have hm := mul_le_mul_of_nonneg_left hb (sq_nonneg (radialSymbol d ξ))
  nlinarith only [hm]

lemma integrable_radius_squareSlope (d : ℕ) :
    Integrable (fun ξ : Ambient d => ‖ξ‖^2*(2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2)
      (angularFrequencyMeasure d) := by
  refine ((integrable_radius_radialSlope_sq d).const_mul (4*profile ((d:ℝ)/2)^2)).mono' ?_ ?_
  · exact ((continuous_norm.pow 2).mul (((continuous_const.mul (radialSymbol_continuous d)).mul
      (continuous_profileSlope.comp (continuous_const.sub (continuous_norm.pow 2)))).pow 2)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro ξ
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hh := pow_le_pow_left₀ (radialSymbol_pos d ξ).le (radialSymbol_le d ξ) 2
    have hm := mul_le_mul_of_nonneg_right hh
      (mul_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg (profileSlope ((d:ℝ)/2-‖ξ‖^2))))
    nlinarith only [hm]

lemma integrable_radialDensity_profile_fourth {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun s => radialDensity p s*profile (-s)^4) := by
  refine integrable_profileFourthEnvelope.mono'
    ((measurable_radialDensity p).mul ((continuous_profile.comp continuous_neg).pow 4).measurable).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_of_nonneg (mul_nonneg (radialDensity_bounds hp s).1 (pow_nonneg (profile_pos _).le 4))]
  exact radialDensity_profile_fourth_le hp s

lemma integral_radialSymbol_fourth_le {d : ℕ} (hd : 4 ≤ d) :
    (∫ ξ, radialSymbol d ξ^4 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*∫ s, profileFourthEnvelope s := by
  have hdim : 0 < d := by omega
  have hdR : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2:ℝ) ≤ (d:ℝ)/2 := by linarith only [hdR]
  have he := angular_integral_radialDensity hdim (fun s => profile (-s)^4)
  dsimp only at he
  simp only [neg_sub] at he
  unfold radialSymbol
  rw [he]
  change radialWeylDensity d*(∫ s, radialDensity ((d:ℝ)/2) s*profile (-s)^4) ≤ _
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_radialDensity_profile_fourth hp)
    integrable_profileFourthEnvelope (radialDensity_profile_fourth_le hp)) (radialWeylDensity_pos hdim).le

end HighDimPolya

end
end

/-! ## Square-profile translation integral upper bound -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace

lemma integrable_radialSquare_difference (d : ℕ) (v : Ambient d) :
    Integrable (fun ξ => (radialSymbol d (ξ+v)^2-radialSymbol d ξ^2)^2)
      (angularFrequencyMeasure d) := by
  have hm : MemLp (fun ξ => radialSymbol d ξ^2) 2 (angularFrequencyMeasure d) := by
    apply (memLp_two_iff_integrable_sq_norm ((radialSymbol_continuous d).pow 2).aestronglyMeasurable).mpr
    convert integrable_radialSymbol_fourth d using 1
    funext ξ
    change ‖radialSymbol d ξ^2‖^2 = radialSymbol d ξ^4
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have ht := hm.comp_measurePreserving (measurePreserving_add_right (angularFrequencyMeasure d) v)
  have hh := (ht.sub hm).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  simpa only [Function.comp_apply, Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hh

lemma integrable_squareSlope_direction (d : ℕ) (v : Ambient d) :
    Integrable (fun ξ : Ambient d => (⟪ξ,v⟫_ℝ)^2*
      (2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2) (angularFrequencyMeasure d) := by
  have hi : Integrable (fun ξ : Ambient d =>
      (2*profile ((d:ℝ)/2-‖ξ‖^2)*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2*‖ξ‖^2)
      (angularFrequencyMeasure d) := by
    simpa only [radialSymbol, mul_comm] using integrable_radius_squareSlope d
  have hc : Continuous (fun r : ℝ => (2*profile ((d:ℝ)/2-r)*profileSlope ((d:ℝ)/2-r))^2) :=
    ((continuous_const.mul (continuous_profile.comp (continuous_const.sub continuous_id))).mul
      (continuous_profileSlope.comp (continuous_const.sub continuous_id))).pow 2
  have hh := integrable_radial_direction _ hc.measurable hi v
  simpa only [radialSymbol, mul_comm] using hh

lemma integral_squareSlope_direction {d : ℕ} (hd : 0 < d) (v : Ambient d) :
    (∫ ξ : Ambient d, (⟪ξ,v⟫_ℝ)^2*(2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2
      ∂angularFrequencyMeasure d) = (‖v‖^2/(d:ℝ))*∫ ξ : Ambient d,
      ‖ξ‖^2*(2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2 ∂angularFrequencyMeasure d := by
  have hi : Integrable (fun ξ : Ambient d =>
      (2*profile ((d:ℝ)/2-‖ξ‖^2)*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2*‖ξ‖^2)
      (angularFrequencyMeasure d) := by
    simpa only [radialSymbol, mul_comm] using integrable_radius_squareSlope d
  have hc : Continuous (fun r : ℝ => (2*profile ((d:ℝ)/2-r)*profileSlope ((d:ℝ)/2-r))^2) :=
    ((continuous_const.mul (continuous_profile.comp (continuous_const.sub continuous_id))).mul
      (continuous_profileSlope.comp (continuous_const.sub continuous_id))).pow 2
  have hh := radial_direction_second_moment _ hc.measurable hi v
  change (d:ℝ)*(∫ ξ, (2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2*(⟪ξ,v⟫_ℝ)^2
    ∂angularFrequencyMeasure d) = ‖v‖^2*(∫ ξ, (2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2*‖ξ‖^2
      ∂angularFrequencyMeasure d) at hh
  simp only [mul_comm ((2*radialSymbol d _*profileSlope _)^2)] at hh
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  calc
    _ = (‖v‖^2 * ∫ ξ : Ambient d, ‖ξ‖^2*(2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2
        ∂angularFrequencyMeasure d)/(d:ℝ) :=
      (eq_div_iff hd0).mpr (by simpa only [mul_comm] using hh)
    _ = _ := by ring

lemma radialSquare_translation_integral_upper {d : ℕ} (hd : 0 < d) (v : Ambient d) :
    (∫ ξ, (radialSymbol d (ξ+v)^2-radialSymbol d ξ^2)^2 ∂angularFrequencyMeasure d) ≤
      (16*‖v‖^2/(d:ℝ))*(∫ ξ : Ambient d,
        ‖ξ‖^2*(2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2 ∂angularFrequencyMeasure d) +
      4*‖v‖^4*(∫ ξ : Ambient d, (2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2
        ∂angularFrequencyMeasure d) := by
  let q : Ambient d → ℝ := fun ξ => (8*(⟪ξ,v⟫_ℝ)^2+2*‖v‖^4)*
    (2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2
  have hq : Integrable q (angularFrequencyMeasure d) := by
    have hi := ((integrable_squareSlope_direction d v).const_mul 8).add
      ((integrable_squareSlope d).const_mul (2*‖v‖^4))
    convert hi using 1
    funext ξ
    change (8*(⟪ξ,v⟫_ℝ)^2+2*‖v‖^4)*(2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2 = _
    dsimp only [Pi.add_apply]
    ring
  have hqt : Integrable (fun ξ => q (ξ+v)) (angularFrequencyMeasure d) := hq.comp_add_right v
  have hb := integral_mono (integrable_radialSquare_difference d v) (hq.add hqt)
    (radialSymbolSquare_translation_difference_sq_le · v)
  change _ ≤ ∫ ξ, q ξ+q (ξ+v) ∂angularFrequencyMeasure d at hb
  rw [integral_add hq hqt, integral_add_right_eq_self q v] at hb
  have he : (∫ ξ, q ξ ∂angularFrequencyMeasure d) =
      8*(∫ ξ : Ambient d, (⟪ξ,v⟫_ℝ)^2*(2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2
        ∂angularFrequencyMeasure d) +
      2*‖v‖^4*(∫ ξ : Ambient d, (2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2
        ∂angularFrequencyMeasure d) := by
    have hf : q = fun ξ => 8*((⟪ξ,v⟫_ℝ)^2*(2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2) +
      (2*‖v‖^4)*(2*radialSymbol d ξ*profileSlope ((d:ℝ)/2-‖ξ‖^2))^2 := by funext ξ; dsimp [q]; ring
    rw [hf, integral_add ((integrable_squareSlope_direction d v).const_mul 8)
      ((integrable_squareSlope d).const_mul (2*‖v‖^4)), integral_const_mul, integral_const_mul]
  rw [he, integral_squareSlope_direction hd v] at hb
  convert hb using 1; ring

lemma radialSquare_translation_large (d : ℕ) (v : Ambient d) :
    (∫ ξ, (radialSymbol d (ξ+v)^2-radialSymbol d ξ^2)^2 ∂angularFrequencyMeasure d) ≤
      4*(∫ ξ, radialSymbol d ξ^4 ∂angularFrequencyMeasure d) := by
  have h1 := (integrable_radialSymbol_fourth d).comp_add_right v
  have h2 := integrable_radialSymbol_fourth d
  have he : (∫ ξ, 2*radialSymbol d (ξ+v)^4+2*radialSymbol d ξ^4 ∂angularFrequencyMeasure d) =
      4*(∫ ξ, radialSymbol d ξ^4 ∂angularFrequencyMeasure d) := by
    rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul,
      integral_add_right_eq_self (fun ξ => radialSymbol d ξ^4) v]
    ring
  apply le_trans _ he.le
  apply integral_mono (integrable_radialSquare_difference d v) ((h1.const_mul 2).add (h2.const_mul 2))
  intro ξ
  change (radialSymbol d (ξ+v)^2-radialSymbol d ξ^2)^2 ≤ 2*radialSymbol d (ξ+v)^4+2*radialSymbol d ξ^4
  nlinarith only [sq_nonneg (radialSymbol d (ξ+v)^2+radialSymbol d ξ^2)]

end HighDimPolya

end
end
