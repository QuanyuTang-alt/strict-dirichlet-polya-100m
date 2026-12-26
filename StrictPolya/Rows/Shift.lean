/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.Defs
public import StrictPolya.Geometry.Levels
public import StrictPolya.Geometry.Multiplier
public import StrictPolya.Pressure.Sandwich
public import StrictPolya.Rows.Energy
import Mathlib.Tactic

/-! # Rotating the weighted spectral count -/

/-! ## Transport of the weighted spectral count by the row rotation -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

namespace Weights
variable {d n : ℕ} {Ω : Set (Ambient d)} (W : Weights d) (S : System d n)

/-- Symbol of an input compression. The central input is level Q. -/
def inputSymbol (i : Index n) : RealSymbol d :=
  W.Q * (inputRoot S i * inputRoot S i)

theorem inputSymbol_apply (i : Index n) (ξ : Ambient d) :
    W.inputSymbol S i ξ = W.Q ξ * S.input ξ i ^ 2 := by
  rw [sq]
  rfl

theorem inputSymbol_nonneg (i : Index n) (ξ : Ambient d) : 0 ≤ W.inputSymbol S i ξ := by
  rw [W.inputSymbol_apply]
  exact mul_nonneg (W.nonneg ξ) (sq_nonneg _)

theorem inputSymbol_integrable (i : Index n) :
    Integrable (W.inputSymbol S i).val (angularFrequencyMeasure d) := by
  apply W.integrable_q.mono' (W.inputSymbol S i).meas.aestronglyMeasurable
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (W.inputSymbol_nonneg S i ξ), W.inputSymbol_apply]
  exact mul_le_of_le_one_right (W.nonneg ξ) (pow_le_one₀ (S.input_bounds ξ i).1 (S.input_bounds ξ i).2)

theorem inputSymbol_root (i : Index n) :
    (W.inputSymbol S i).root = inputRoot S i * W.Q.root := by
  ext ξ
  rw [RealSymbol.root_apply, W.inputSymbol_apply, Real.sqrt_mul (W.nonneg ξ),
    Real.sqrt_sq (S.input_bounds ξ i).1, mul_comm]
  rfl

def inputFactor (hs : MeasurableSet Ω) (i : Index n) := factor hs (W.inputSymbol S i)

def inputCompression (hs : MeasurableSet Ω) (i : Index n) := compress hs (W.inputSymbol S i)

theorem inputFactor_gram (hs : MeasurableSet Ω) (i : Index n) :
    (adjoint (W.inputFactor S hs i)).comp (W.inputFactor S hs i) = W.inputCompression S hs i :=
  factor_gram hs _ (W.inputSymbol_nonneg S i)

theorem inputCompression_compact (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (i : Index n) : IsCompactOperator (W.inputCompression S hs i) :=
  compress_compact hs _ (W.inputSymbol_nonneg S i) (W.inputSymbol_integrable S i)

theorem inputCompression_positive (hs : MeasurableSet Ω) (i : Index n) :
    (W.inputCompression S hs i).IsPositive := by
  rw [← W.inputFactor_gram]
  exact isPositive_adjoint_comp_self _

/-- The weighted Gram factor on the entire row space. -/
def fullFactor (hs : MeasurableSet Ω) : DomainRows Ω n →L[ℂ] RowSpace d n :=
  (W.T S).comp (baseFactor hs W.Γ S)

theorem fullFactor_compact (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] :
    IsCompactOperator (W.fullFactor S hs) :=
  (baseFactor_compact hs W.Γ W.gamma_nonneg W.integrable S).clm_comp (W.T S)

theorem fullFactor_product (hs : MeasurableSet Ω) :
    (W.fullFactor S hs).comp (adjoint (W.fullFactor S hs)) =
      W.T S * base hs W.Γ S * W.T S := by
  rw [fullFactor, adjoint_comp, W.adjoint_T, base_eq_product]
  rfl

theorem weighted_entry (i j : Index n) :
    (W.rootWeight S i).op * (rotationEntry S i j).op * W.Γ.root.op =
      (rotationEntry S i j).op * (W.inputSymbol S j).root.op := by
  rw [mul_assoc, (rotationEntry S i j).op_commute W.Γ.root |>.eq, ← mul_assoc,
    ← RealSymbol.op_mul, W.rootWeight_gamma, W.inputSymbol_root, RealSymbol.op_mul,
    RealSymbol.op_mul, mul_assoc, W.Q.root.op_commute (rotationEntry S i j) |>.eq,
    ← mul_assoc, rotation_intertwines, mul_assoc]

/-- Applying the row scaling after rotation is equivalent to rotating the
separate scalar factors. This is the operator version of the pointwise swap. -/
theorem fullFactor_eq (hs : MeasurableSet Ω) :
    W.fullFactor S hs = (rotate S).comp (pairedFiniteBlockMap (W.inputFactor S hs)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp only [fullFactor, T, baseFactor, comp_apply, pairedFiniteBlockDiagonal_apply, rotate,
    blockMatrix_apply, pairedFiniteBlockMap_apply, factor, inputFactor, map_sum]
  exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (W.weighted_entry S i j)
    (domainFourierIsometry hs (v j))

theorem fullFactor_gram (hs : MeasurableSet Ω) :
    (adjoint (W.fullFactor S hs)).comp (W.fullFactor S hs) =
      pairedFiniteBlockDiagonal (W.inputCompression S hs) := by
  have he : (adjoint (rotate S)).comp (rotate S) = 1 := adjoint_mul_rotate S
  rw [W.fullFactor_eq, adjoint_comp, comp_assoc, ← comp_assoc (adjoint (rotate S)), he,
    adjoint_pairedFiniteBlockMap]
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  exact DFunLike.congr_fun (W.inputFactor_gram S hs i) (u i)

/-- Full Gram identity, preserving the multiplicity of endpoint roots. -/
theorem count_base (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {y : ℝ} (hy : 0 < y) :
    W.count S (base hs W.Γ S) y = ∑ i, compactInclusiveCount (W.inputCompression S hs i) y := by
  rw [count, ← W.fullFactor_product]
  exact compactInclusiveCount_gram_blocks _ _ (W.fullFactor_gram S hs)
    (W.inputCompression_compact S hs) (fun i => (W.inputCompression_positive S hs i).isSelfAdjoint) hy

end Weights

end StrictPolya.Rows
end
end

/-! ## Separated relative counts and the diagonal defect -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {d n : ℕ} {Ω : Set (Ambient d)}

theorem adjoint_proj (i : Index n) :
    adjoint (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Index n => Frequency d) i) =
      pairedFiniteBlockInclusion (blocks := fun _ : Index n => Frequency d) i := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [adjoint_inner_left, PiLp.inner_apply, pairedFiniteBlockInclusion_apply]
  rw [Fintype.sum_eq_single i]
  · rw [PiLp.single_eq_same]
    rfl
  · intro j hj
    rw [PiLp.single_apply, ite_eq_right hj, inner_zero_left]

namespace Weights

variable (W : Weights d) (S : System d n) (hs : MeasurableSet Ω)

theorem weighted_compact {D : Operator d n} (hc : IsCompactOperator D) :
    IsCompactOperator (W.T S * D * W.T S) :=
  (hc.clm_comp (W.T S)).comp_clm (W.T S)

theorem weighted_selfAdjoint {D : Operator d n} (ha : IsSelfAdjoint D) :
    IsSelfAdjoint (W.T S * D * W.T S) := by
  have h : star (W.T S) = W.T S := W.adjoint_T S
  simpa only [h] using ha.conjugate (W.T S)

theorem weighted_diagonal (D : Operator d n) :
    W.T S * diagonal D * W.T S = diagonal (W.T S * D * W.T S) := by
  rw [T, diagonal_mul_right, diagonal_mul_left]

theorem count_diagonal {D : Operator d n} (hc : IsCompactOperator D) (ha : IsSelfAdjoint D)
    {y : ℝ} (hy : 0 < y) :
    W.count S (diagonal D) y = ∑ i,
      compactInclusiveCount (pairedFiniteBlockEntry (W.T S * D * W.T S) i i) y := by
  rw [count, W.weighted_diagonal]
  exact diagonal_count (W.weighted_compact S hc) (W.weighted_selfAdjoint S ha) hy

/-- One weighted row of the full factor, with compression on the domain side. -/
def outputFactor (i : Index n) : DomainRows Ω n →L[ℂ] Frequency d :=
  (PiLp.proj 2 (fun _ : Index n => Frequency d) i).comp (W.fullFactor S hs)

def outputCompression (i : Index n) : DomainRows Ω n →L[ℂ] DomainRows Ω n :=
  (adjoint (W.outputFactor S hs i)).comp (W.outputFactor S hs i)

theorem outputFactor_product (i : Index n) :
    (W.outputFactor S hs i).comp (adjoint (W.outputFactor S hs i)) =
      pairedFiniteBlockEntry (W.T S * base hs W.Γ S * W.T S) i i := by
  rw [outputFactor, adjoint_comp, adjoint_proj, ← W.fullFactor_product]
  rfl

theorem outputFactor_compact [IsFiniteMeasure (volume.restrict Ω)] (i : Index n) :
    IsCompactOperator (W.outputFactor S hs i) :=
  (W.fullFactor_compact S hs).clm_comp (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Index n => Frequency d) i)

theorem outputCompression_compact [IsFiniteMeasure (volume.restrict Ω)] (i : Index n) :
    IsCompactOperator (W.outputCompression S hs i) :=
  (W.outputFactor_compact S hs i).clm_comp (adjoint (W.outputFactor S hs i))

theorem outputCompression_positive (i : Index n) : (W.outputCompression S hs i).IsPositive :=
  isPositive_adjoint_comp_self _

/-- The row factor is multiplication by the square root of `bᵢQ` after
taking the indicated rotated Fourier coordinate. -/
theorem outputFactor_coeFn (i : Index n) (v : DomainRows Ω n) :
    (W.outputFactor S hs i v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ((S.output ξ i * Real.sqrt (W.Q ξ) : ℝ) : ℂ) *
        ∑ j, (S.rotation ξ i j : ℂ) * domainFourierIsometry hs (v j) ξ := by
  let u : RowSpace d n := pairedFiniteBlockMap
    (fun _ : Index n => factor hs W.Γ) v
  have hu (j : Index n) :
      (u j : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
        fun ξ => (Real.sqrt (W.Γ ξ) : ℂ) * domainFourierIsometry hs (v j) ξ :=
    W.Γ.root.coeFn (domainFourierIsometry hs (v j))
  change ((W.rootWeight S i).op (rotate S u i) : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] _
  filter_upwards [(W.rootWeight S i).coeFn (rotate S u i), rotate_coeFn S u i,
    ae_all_iff.mpr hu] with ξ hw hr hj
  have he := congrArg (fun a : RealSymbol d => (a ξ : ℂ)) (W.rootWeight_gamma S i)
  simp only [RealSymbol.mul_apply, RealSymbol.root_apply, Complex.ofReal_mul] at he
  rw [hw, hr]
  simp only [hj, Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _ = ((outputRoot S i ξ : ℂ) * Real.sqrt (W.Q ξ)) * _
  rw [← he]
  ring

theorem count_diagonal_base [IsFiniteMeasure (volume.restrict Ω)] {y : ℝ} (hy : 0 < y) :
    W.count S (diagonal (base hs W.Γ S)) y =
      ∑ i, compactInclusiveCount (W.outputCompression S hs i) y := by
  rw [W.count_diagonal S (base_compact hs W.Γ W.gamma_nonneg W.integrable S)
    (base_positive hs W.Γ S).isSelfAdjoint hy]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← W.outputFactor_product]
  exact (compactInclusiveCount_adjoint_products _ (W.outputFactor_compact S hs i) hy).symm

def symbol : IntegrableQuantumSymbol d := ⟨W.Q.val, W.Q.meas, W.nonneg, W.integrable_q⟩

def inputRelative (i : Index n) (y : ℝ) : ℝ :=
  (compactInclusiveCount (W.inputCompression S hs i) y : ℝ) -
    W.symbol.freeCount Ω (S.sideWeight true i) y

def outputRelative (i : Index n) (y : ℝ) : ℝ :=
  (compactInclusiveCount (W.outputCompression S hs i) y : ℝ) -
    W.symbol.freeCount Ω (S.sideWeight false i) y

/-- Separated count. The subtraction omits precisely the central input. -/
def separated (y : ℝ) : ℝ :=
  (∑ i, W.outputRelative S hs i y) - ∑ i : Fin n, W.inputRelative S hs (some i) y

theorem defect [IsFiniteMeasure (volume.restrict Ω)] {y : ℝ} (hy : 0 < y) :
    W.separated S hs y =
      W.inputRelative S hs none y + (W.count S (diagonal (base hs W.Γ S)) y : ℝ) -
        (W.count S (base hs W.Γ S) y : ℝ) := by
  rw [W.count_diagonal_base S hs hy, W.count_base S hs hy, Nat.cast_sum, Nat.cast_sum]
  have hf := S.sideFreeBalance Ω W.symbol hy
  unfold separated outputRelative inputRelative
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hf, Fintype.sum_option
    (fun i => W.symbol.freeCount Ω (S.sideWeight true i) y), Fintype.sum_option
    (fun i => (compactInclusiveCount (W.inputCompression S hs i) y : ℝ))]
  ring

end Weights

end StrictPolya.Rows
end
end

/-! ## Comparison of scalar compression counts after translation -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {d n : ℕ} {Ω : Set (Ambient d)}

theorem scalar_inner_ae (f : RealSymbol d) (v : Frequency d) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d, ⟪f.op v ξ, v ξ⟫_ℂ =
      ((f ξ * ‖v ξ‖ ^ 2 : ℝ) : ℂ) := by
  filter_upwards [f.coeFn v] with ξ hξ
  rw [hξ, RCLike.inner_apply', map_mul, Complex.conj_ofReal, mul_assoc,
    mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]

theorem integrable_quadratic (f : RealSymbol d) (v : Frequency d) :
    Integrable (fun ξ => f ξ * ‖v ξ‖ ^ 2) (angularFrequencyMeasure d) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (f.op v) v).re.congr
  filter_upwards [scalar_inner_ae f v] with ξ he
  change (⟪f.op v ξ,v ξ⟫_ℂ).re = _
  rw [he, Complex.ofReal_re]

theorem op_quadratic (f : RealSymbol d) (v : Frequency d) :
    (⟪f.op v,v⟫_ℂ).re = ∫ ξ, f ξ * ‖v ξ‖ ^ 2 ∂angularFrequencyMeasure d := by
  rw [L2.inner_def, integral_congr_ae (scalar_inner_ae f v), integral_complex_ofReal,
    Complex.ofReal_re]

theorem compress_quadratic (hs : MeasurableSet Ω) (f : RealSymbol d) (v : ComplexDomainL2 Ω) :
    (⟪compress hs f v,v⟫_ℂ).re =
      ∫ ξ, f ξ * ‖domainFourierIsometry hs v ξ‖^2 ∂angularFrequencyMeasure d := by
  rw [compress, domainMultiplierCompression, comp_apply, adjoint_inner_left]
  exact op_quadratic f _

def RealSymbol.shift (f : RealSymbol d) (ρ : Ambient d) : RealSymbol d where
  val ξ := f (ξ + ρ)
  meas := f.meas.comp (measurable_id.add measurable_const)
  bound := by
    obtain ⟨c,hc⟩ := f.bound
    exact ⟨c, fun ξ => hc _⟩

theorem compress_shift_quadratic (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (f : RealSymbol d) (ρ : Ambient d) (v : ComplexDomainL2 Ω) :
    (⟪compress hs f (domainModulation Ω (-ρ) v), domainModulation Ω (-ρ) v⟫_ℂ).re =
      ∫ ξ, f (ξ+ρ) * ‖domainFourierIsometry hs v ξ‖^2 ∂angularFrequencyMeasure d := by
  rw [compress_quadratic, ← integral_add_right_eq_self _ ρ]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_add_right (angularFrequencyMeasure d) ρ).quasiMeasurePreserving.ae
    (domainModulation_fourier_coeFn hs (-ρ) v)] with ξ he
  change domainFourierIsometry hs (domainModulation Ω (-ρ) v) (ξ+ρ) =
    domainFourierIsometry hs v (ξ+ρ + -ρ) at he
  rw [he, add_neg_cancel_right]

private theorem affine_rearrange {a y z u F G : ℝ} (hy : 0 < y) (hz : 0 < z) (ha : 0 < a)
    (h : y * u ≤ F) (hi : F / y ≤ (1 - a) * u + a * (G / z)) : z * u ≤ G := by
  have he := ((le_div_iff₀ hy).mpr ((mul_comm u y).le.trans h)).trans hi
  rw [mul_comm, ← le_div_iff₀ hz]
  apply le_of_mul_le_mul_left _ ha
  linarith only [he]

theorem integral_affine_comparison (f g : RealSymbol d) (v : Frequency d)
    {a y z : ℝ} (hy : 0 < y) (hz : 0 < z) (ha : 0 < a)
    (h : ∀ ξ, f ξ / y ≤ 1 - a + a * (g ξ / z))
    (hlo : y * ‖v‖^2 ≤ ∫ ξ, f ξ * ‖v ξ‖^2 ∂angularFrequencyMeasure d) :
    z * ‖v‖^2 ≤ ∫ ξ, g ξ * ‖v ξ‖^2 ∂angularFrequencyMeasure d := by
  have hnorm : Integrable (fun ξ => ‖v ξ‖^2) (angularFrequencyMeasure d) := by
    simpa only [RealSymbol.one_apply, one_mul] using integrable_quadratic 1 v
  have hi := integral_mono (g := fun ξ => (1-a)*‖v ξ‖^2 + a * (g ξ * ‖v ξ‖^2 / z))
    ((integrable_quadratic f v).div_const y)
    ((hnorm.const_mul (1-a)).add (((integrable_quadratic g v).div_const z).const_mul a))
    (fun ξ => by
      dsimp only
      have hξ := mul_le_mul_of_nonneg_right (h ξ) (sq_nonneg ‖v ξ‖)
      convert hξ using 1 <;> ring)
  rw [integral_div, integral_add (hnorm.const_mul (1-a))
    (((integrable_quadratic g v).div_const z).const_mul a), integral_const_mul,
    integral_const_mul, integral_div, ← sq_norm_L2_eq_integral _ v] at hi
  exact affine_rearrange hy hz ha hlo hi

/-- A tangent comparison of normalized symbols transfers the inclusive count.
Modulation is injective and preserves the mass of each trial vector. -/
theorem count_affine_comparison (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (f g : RealSymbol d) (hf : ∀ ξ, 0 ≤ f ξ) (hg : ∀ ξ, 0 ≤ g ξ)
    (hfi : Integrable f.val (angularFrequencyMeasure d))
    (hgi : Integrable g.val (angularFrequencyMeasure d))
    (ρ : Ambient d) {a y z : ℝ} (hy : 0 < y) (hz : 0 < z) (ha : 0 < a)
    (h : ∀ ξ, f ξ / y ≤ 1 - a + a * (g (ξ+ρ) / z)) :
    compactInclusiveCount (compress hs f) y ≤ compactInclusiveCount (compress hs g) z := by
  obtain ⟨V,hV,hr,hq⟩ := exists_pairedCompactCountAbove_trial true (compress hs f)
    (compress_compact hs f hf hfi) (compress_selfAdjoint hs f) hy
  let M := domainModulation Ω (-ρ)
  let V' := V.map M.toLinearMap
  let : FiniteDimensional ℂ V' := Module.Finite.map _ _
  have hr' : Module.finrank ℂ V' = compactInclusiveCount (compress hs f) y :=
    (Submodule.equivMapOfInjective M.toLinearMap (domainModulation_injective Ω (-ρ)) V).finrank_eq.symm.trans hr
  rw [← hr']
  refine finrank_le_compactInclusiveCount _ (compress_compact hs g hg hgi)
    (compress_selfAdjoint hs g) hz _ ?_
  rintro _ ⟨v,hv,rfl⟩
  change z * ‖M v‖ ^ 2 ≤ (⟪compress hs g (M v), M v⟫_ℂ).re
  unfold M
  rw [domainModulation_norm, compress_shift_quadratic, ← (domainFourierIsometry hs).norm_map v]
  apply integral_affine_comparison f (g.shift ρ) _ hy hz ha h
  rw [(domainFourierIsometry hs).norm_map, ← compress_quadratic]
  by_cases hv0 : v = 0
  · simp [hv0]
  · exact hq v hv hv0

end StrictPolya.Rows
end
end

/-! ## Fourier jets of the actual Dirichlet trial space -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ} {Ω : Set (Ambient d)}

theorem projection_fixes (hs : MeasurableSet Ω) (v : ComplexDomainL2 Ω) :
    domainFourierProjection hs (domainFourierIsometry hs v) = domainFourierIsometry hs v := by
  let U := (domainFourierIsometry hs).toContinuousLinearMap
  have he : adjoint U (U v) = v :=
    DFunLike.congr_fun ((isometry_iff_adjoint_comp_self U).mp
      (domainFourierIsometry hs).isometry) v
  exact congrArg U he

/-- The modulated Fourier isometry for an arbitrary real frequency shift. -/
def jet (hs : MeasurableSet Ω) (ρ : Ambient d) : ComplexDomainL2 Ω →L[ℂ] Frequency d :=
  (domainFourierIsometry hs).toContinuousLinearMap.comp (domainModulation Ω ρ)

@[simp] theorem jet_norm (hs : MeasurableSet Ω) (ρ : Ambient d) (v : ComplexDomainL2 Ω) :
    ‖jet hs ρ v‖ = ‖v‖ :=
  ((domainFourierIsometry hs).norm_map _).trans (domainModulation_norm Ω ρ v)

theorem jet_injective (hs : MeasurableSet Ω) (ρ : Ambient d) :
    Function.Injective (jet hs ρ) :=
  (domainFourierIsometry hs).injective.comp (domainModulation_injective Ω ρ)

theorem jet_rank (ho : IsOpen Ω) (hf : volume Ω < ⊤) (ρ : Ambient d) (E : ℝ) :
    Module.finrank ℂ ((complexDirichletLowSpace ho hf E).map (jet ho.measurableSet ρ).toLinearMap) =
      realDirichletCount ho hf E :=
  (Submodule.equivMapOfInjective (jet ho.measurableSet ρ).toLinearMap
    (jet_injective _ _) _).finrank_eq.symm.trans (complexDirichletLowSpace_finrank ho hf E)

@[simp] theorem projection_jet (hs : MeasurableSet Ω) (ρ : Ambient d) (v : ComplexDomainL2 Ω) :
    domainFourierProjection hs (jet hs ρ v) = jet hs ρ v :=
  projection_fixes hs _

/-- A representative of the coordinate times the shifted Fourier trial. -/
def jetDerivative (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) (ρ : Ambient d) (j : Fin d)
    (v : ComplexDomainL2 Ω) : Frequency d :=
  (Real.sqrt 2 : ℂ) • domainFourierIsometry ho.measurableSet
    (shiftedDirichletGradientLift ho hf E 1 id ρ v j.succ)

theorem jetDerivative_coeFn (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) (ρ : Ambient d)
    (j : Fin d) (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E) :
    (jetDerivative ho hf E ρ j v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (ξ j : ℂ) * jet ho.measurableSet ρ v ξ := by
  unfold jetDerivative
  filter_upwards [shiftedDirichletGradientLift_fourier ho hf E 1 one_ne_zero id ρ v hv j.succ,
    Lp.coeFn_smul (Real.sqrt 2 : ℂ) (domainFourierIsometry ho.measurableSet
      (shiftedDirichletGradientLift ho hf E 1 id ρ v j.succ))] with ξ ht hs
  rw [hs, Pi.smul_apply, smul_eq_mul, ht, gradientLiftCoordinates_succ]
  simp only [id_eq, coordinate, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
    one_mul, mul_one, Complex.ofReal_div]
  change (Real.sqrt 2 : ℂ) * (_ * jet ho.measurableSet ρ v ξ) = _
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  field_simp

@[simp] theorem projection_jetDerivative (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ)
    (ρ : Ambient d) (j : Fin d) (v : ComplexDomainL2 Ω) :
    domainFourierProjection ho.measurableSet (jetDerivative ho hf E ρ j v) =
      jetDerivative ho hf E ρ j v := by
  rw [jetDerivative, map_smul, projection_fixes]

theorem jet_energy (ho : IsOpen Ω) (hf : volume Ω < ⊤) (ρ : Ambient d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf ((d : ℝ)/2)) :
    Integrable (fun ξ => radialGap (ξ+ρ) * ‖jet ho.measurableSet ρ v ξ‖^2)
      (angularFrequencyMeasure d) ∧
    0 ≤ ∫ ξ, radialGap (ξ+ρ) * ‖jet ho.measurableSet ρ v ξ‖^2 ∂angularFrequencyMeasure d := by
  obtain ⟨hi,he⟩ := complexDirichletLowSpace_shifted_fourier_energy ho hf _ ρ v hv
  have eq (ξ : Ambient d) :
      radialGap (ξ+ρ) * ‖jet ho.measurableSet ρ v ξ‖^2 =
        -((‖ξ+ρ‖^2 - (d : ℝ)/2) *
          ‖domainFourierIsometry ho.measurableSet (domainModulation Ω ρ v) ξ‖^2) := by
    rw [radialGap, ← neg_sub (‖ξ+ρ‖^2) ((d:ℝ)/2), neg_mul]
    rfl
  simp_rw [eq, integral_neg]
  exact ⟨hi.neg, neg_nonneg.mpr he⟩

/-- The Sobolev weight makes the commutators bounded between ordinary L² spaces. -/
def jetWeight (ξ : Ambient d) : ℝ := Real.sqrt (1 + ‖ξ‖^2)

theorem jetWeight_pos (ξ : Ambient d) : 0 < jetWeight ξ := Real.sqrt_pos.mpr (by positivity)
theorem jetWeight_sq (ξ : Ambient d) : jetWeight ξ ^ 2 = 1 + ‖ξ‖^2 :=
  Real.sq_sqrt (by positivity)

theorem jetWeight_ge_one (ξ : Ambient d) : 1 ≤ jetWeight ξ := by
  rw [jetWeight, Real.one_le_sqrt]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem jetWeight_ge_norm (ξ : Ambient d) : ‖ξ‖ ≤ jetWeight ξ :=
  (Real.sqrt_sq (norm_nonneg ξ)).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one))

theorem jetWeight_integrable (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) (ρ : Ambient d)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf E) :
    MemLp (fun ξ => (jetWeight ξ : ℂ) * jet ho.measurableSet ρ v ξ) 2
      (angularFrequencyMeasure d) := by
  let φ := jet ho.measurableSet ρ v
  have hm : Measurable (fun ξ => (jetWeight ξ : ℂ) * φ ξ) := by
    have hh : Measurable (@jetWeight d) := by unfold jetWeight; fun_prop
    exact (Complex.measurable_ofReal.comp hh).mul (Lp.stronglyMeasurable φ).measurable
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  have h0 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ)).mp (Lp.memLp φ)
  have h1 (j : Fin d) :
      Integrable (fun ξ => ‖(ξ j : ℂ) * φ ξ‖^2) (angularFrequencyMeasure d) :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (jetDerivative ho hf E ρ j v))).mp (Lp.memLp _) |>.congr
        ((jetDerivative_coeFn ho hf E ρ j v hv).mono fun _ h => by dsimp only; rw [h])
  apply (h0.add (integrable_finsetSum Finset.univ (fun j _ => h1 j))).congr
  filter_upwards with ξ
  change ‖φ ξ‖ ^ 2 + (∑ j : Fin d, ‖(ξ j : ℂ) * φ ξ‖ ^ 2) = ‖(jetWeight ξ : ℂ) * φ ξ‖ ^ 2
  simp only [norm_mul, Complex.norm_real, mul_pow, jetWeight_sq, PiLp.norm_sq_eq_of_L2,
    add_mul, one_mul, Finset.sum_mul, Real.norm_eq_abs, sq_abs]

end StrictPolya.Rows
end
end

/-! ## Scalar algebra of the trial correction -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

/-- The ratio q / √Q with a removable value at Q = 1. -/
def trialRatio (s Q : ℝ) : ℝ :=
  if Q = 1 then 1 else Real.sqrt Q * (0.4523 * s / (Q-1))

def trialCoefficient (s Q : ℝ) : ℝ := Real.sqrt Q * trialRatio s Q

def trialSlack (s Q : ℝ) : ℝ :=
  2 * trialCoefficient s Q - trialRatio s Q ^ 2 - (1 + 0.4523 * s)

/-- The scalar majorized by the shift-independent correction. -/
def trialLambda (s Q : ℝ) : ℝ :=
  if Q = 1 then
    2 * 0.4523 ^ 2 / (0.4523 ^ 2 - 1.65 ^ 2 * 0.062 * (1-0.062)) - 1
  else (Q-1)^2/(Q-(1 + 0.4523*s)) - Q

variable {s Q : ℝ}

theorem trialCoefficient_eq (hQ : 0 ≤ Q) (hne : Q ≠ 1) :
    trialCoefficient s Q = Q * (0.4523 * s / (Q-1)) := by
  rw [trialCoefficient, trialRatio, ite_eq_right hne, ← mul_assoc, Real.mul_self_sqrt hQ]

theorem trialRatio_sq (hQ : 0 ≤ Q) (hne : Q ≠ 1) :
    trialRatio s Q ^ 2 = Q * (0.4523 * s / (Q-1)) ^ 2 := by
  rw [trialRatio, ite_eq_right hne, mul_pow, Real.sq_sqrt hQ]

theorem trialLambda_nonneg (hA : Q ≠ 1 → 1 + 0.4523*s < Q)
    (hi : Q * (1 - 0.4523*s) ≤ 1) : 0 ≤ trialLambda s Q := by
  rw [trialLambda]
  split
  · norm_num
  · rename_i h
    rw [sub_nonneg, le_div_iff₀ (sub_pos.mpr (hA h))]
    linarith only [hi]

theorem trialLambda_alt (hne : Q ≠ 1) (hA : 1 + 0.4523*s < Q) :
    trialLambda s Q = 0.4523*s-1+(0.4523*s)^2/(Q-(1 + 0.4523*s)) := by
  rw [trialLambda, ite_eq_right hne]
  have hn := (sub_pos.mpr hA).ne'
  field_simp
  ring

theorem trialSlack_eq (hQ : 0 ≤ Q) (hne : Q ≠ 1) (hA : 1 + 0.4523*s < Q) :
    trialSlack s Q = ((Q-(1 + 0.4523*s))/(Q-1))^2 * trialLambda s Q := by
  rw [trialSlack, trialRatio_sq hQ hne, trialCoefficient_eq hQ hne, trialLambda, ite_eq_right hne]
  have hn := (sub_pos.mpr hA).ne'
  have hn' := sub_ne_zero.mpr hne
  field_simp
  ring

theorem trialCoefficient_sub_one (hQ : 0 ≤ Q) (hne : Q ≠ 1) (hA : 1 + 0.4523*s < Q) :
    trialCoefficient s Q - 1 = (Q-(1 + 0.4523*s))/(Q-1) * trialLambda s Q := by
  rw [trialCoefficient_eq hQ hne, trialLambda, ite_eq_right hne]
  have hn := (sub_pos.mpr hA).ne'
  have hn' := sub_ne_zero.mpr hne
  field_simp
  ring

theorem trialSlack_nonneg (hQ : 0 ≤ Q) (h1 : Q = 1 → s = 0)
    (hA : Q ≠ 1 → 1 + 0.4523*s < Q) (hi : Q * (1 - 0.4523*s) ≤ 1) :
    0 ≤ trialSlack s Q := by
  by_cases h : Q = 1
  · rw [h1 h, h]
    norm_num [trialSlack, trialCoefficient, trialRatio]
  · rw [trialSlack_eq hQ h (hA h)]
    exact mul_nonneg (sq_nonneg _) (trialLambda_nonneg hA hi)

theorem trial_identity (hQ : 0 ≤ Q) (h1 : Q = 1 → s = 0)
    (hA : Q ≠ 1 → 1 + 0.4523*s < Q) :
    (trialCoefficient s Q - 1)^2 = trialSlack s Q * trialLambda s Q := by
  by_cases h : Q = 1
  · rw [h1 h,h]
    norm_num [trialSlack, trialCoefficient, trialRatio]
  · rw [trialSlack_eq hQ h (hA h), trialCoefficient_sub_one hQ h (hA h)]
    ring

theorem trialCoefficient_pos (hQ : 0 < Q) (h1 : Q = 1 ↔ s = 0)
    (hp : 0 < s → 1 < Q) (hn : s < 0 → Q < 1) :
    0 < trialCoefficient s Q := by
  rcases lt_trichotomy s 0 with h | h | h
  · have hq := hn h
    rw [trialCoefficient_eq hQ.le hq.ne]
    exact mul_pos hQ (div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) h)
      (sub_neg.mpr hq))
  · rw [h1.mpr h]
    norm_num [trialCoefficient, trialRatio]
  · have hq := hp h
    rw [trialCoefficient_eq hQ.le hq.ne']
    exact mul_pos hQ (div_pos (mul_pos (by norm_num) h) (sub_pos.mpr hq))

theorem trialRatio_bound {C B : ℝ} (hQ : 0 ≤ Q) (hC : Q ≤ C) (hB : 0 ≤ B)
    (hs : Q ≠ 0 → -B ≤ s) (hr : 0 ≤ trialSlack s Q) :
    |trialRatio s Q| ≤ Real.sqrt C + Real.sqrt (C + B) := by
  by_cases h : Q = 0
  · simp only [h, trialRatio, zero_ne_one, ite_false, Real.sqrt_zero, zero_mul, abs_zero]
    positivity
  have hx : (trialRatio s Q - Real.sqrt Q)^2 ≤ C + B := by
    rw [trialSlack, trialCoefficient] at hr
    nlinarith only [Real.sq_sqrt hQ, hs h, hC, hB, hr]
  have hy := (Real.sqrt_le_sqrt hx)
  rw [Real.sqrt_sq_eq_abs] at hy
  have hg := Real.sqrt_le_sqrt hC
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hy).1, Real.sqrt_nonneg Q, Real.sqrt_nonneg C],
    by linarith only [(abs_le.mp hy).2, hg]⟩

end StrictPolya.Rows
end
end

/-! ## The central row, its free count, and the pressure comparison -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {d n : ℕ} {Ω : Set (Ambient d)}

def freeCount (Ω : Set (Ambient d)) (f : RealSymbol d) (y : ℝ) : ℝ :=
  realVolume Ω * ∫ ξ, if y ≤ f ξ then (1 : ℝ) else 0 ∂angularFrequencyMeasure d

def relative (hs : MeasurableSet Ω) (f : RealSymbol d) (y : ℝ) : ℝ :=
  (compactInclusiveCount (compress hs f) y : ℝ) - freeCount Ω f y

theorem freeCount_eq_weyl (Ω : Set (Ambient d)) (f : RealSymbol d) {E y : ℝ} (hE : 0 < E)
    (ρ : Ambient d) (h : ∀ ξ, y ≤ f ξ ↔ ‖ξ + ρ‖^2 ≤ E) :
    freeCount Ω f y = weylTerm Ω E := by
  rw [freeCount, ← shiftedTrialSymbol_freeCount Ω hE 0 1 (Fin.elim0 : Fin 0 → Fin d) ρ]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [Set.indicator, Set.mem_ofPred_eq, liftedTrialSymbol_ge_iff, h]

namespace Weights
variable (W : Weights d) (m : Masks d n) (hs : MeasurableSet Ω)

@[simp] theorem inputSymbol_none : W.inputSymbol m.system none = W.Q := by
  ext ξ
  simp only [W.inputSymbol_apply, Masks.system_input_none, one_pow, mul_one]

theorem central_freeCount (y : ℝ) :
    W.symbol.freeCount Ω (m.system.sideWeight true none) y = freeCount Ω W.Q y := by
  simp only [symbol, IntegrableQuantumSymbol.freeCount, IntegrableQuantumSymbol.freeIndicator,
    FlatPartitionSystem.sideWeight, ite_true, Masks.system_input_none, one_pow, mul_one, freeCount]

theorem central_relative (y : ℝ) :
    W.inputRelative m.system hs none y = relative hs W.Q y := by
  rw [inputRelative, inputCompression, W.inputSymbol_none, W.central_freeCount, relative]

theorem separated_eq [IsFiniteMeasure (volume.restrict Ω)] {y : ℝ} (hy : 0 < y) :
    W.separated m.system hs y =
      relative hs W.Q y + (W.count m.system (diagonal (base hs W.Γ m.system)) y : ℝ) -
        (W.count m.system (base hs W.Γ m.system) y : ℝ) := by
  rw [W.defect m.system hs hy, W.central_relative]

/-- Rewriting at the exact level after cancelling the auxiliary inputs. -/
theorem separated_sub_count [IsFiniteMeasure (volume.restrict Ω)] {y : ℝ} (hy : 0 < y) :
    W.separated m.system hs y - (W.count m.system (diagonal (base hs W.Γ m.system)) y : ℝ) =
      -freeCount Ω W.Q y -
        ∑ i : Fin n, (compactInclusiveCount (W.inputCompression m.system hs (some i)) y : ℝ) := by
  rw [W.separated_eq m hs hy, W.count_base m.system hs hy, Nat.cast_sum, Fintype.sum_option,
    inputCompression, W.inputSymbol_none, relative]
  simp only [inputCompression]
  ring

end Weights

/-- The same angular Gaussian symbol used for the pressure estimate. -/
def gaussian (d : ℕ) : RealSymbol d where
  val := pressureSymbol
  meas := Pressure.continuous_symbol.measurable
  bound := ⟨Pressure.peak d ^ 2, fun ξ => by
    rw [abs_of_pos (Pressure.symbol_pos _)]
    exact Pressure.symbol_bound _⟩

theorem gaussian_compress (hs : MeasurableSet Ω) :
    compress hs (gaussian d) = domainMultiplierCompression hs (Pressure.symbolTop d) := by
  have he : (gaussian d).lp = Pressure.symbolTop d :=
    Lp.ext ((gaussian d).mem.coeFn_toLp.trans (Pressure.symbolTop_coeFn d).symm)
  rw [compress, he]

theorem gaussian_freeCount (Ω : Set (Ambient d)) {l : ℝ} (hl : l < (d:ℝ)/2) :
    freeCount Ω (gaussian d) (Pressure.level l) = weylTerm Ω ((d:ℝ)/2 - l) := by
  apply freeCount_eq_weyl _ _ (sub_pos.mpr hl) 0
  intro ξ
  change Pressure.level l ≤ pressureSymbol ξ ↔ _
  rw [Pressure.pressureSymbol_eq_level, Pressure.level_le_level, radialGap, add_zero]
  exact le_sub_comm

theorem relative_gaussian_bound (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (W : Weights d) (ρ : Ambient d) {l : ℝ} (hl : |l| ≤ 0.0022) (hlp : l < (d : ℝ)/2)
    (h : ∀ ξ, W.Q ξ / levelProfile l ≤ 1 - (11/5)*levelSlope l +
      ((11/5)*levelSlope l) * (pressureSymbol (ξ+ρ) / Real.exp (l/(11/5))))
    (he : ∀ ξ, levelProfile l ≤ W.Q ξ ↔ l ≤ radialGap (ξ+ρ)) :
    relative hs W.Q (levelProfile l) ≤
      (compactInclusiveCount (domainMultiplierCompression hs (Pressure.symbolTop d)) (Pressure.level l) : ℝ) -
        weylTerm Ω ((d:ℝ)/2 - l) := by
  have hf : freeCount Ω W.Q (levelProfile l) = weylTerm Ω ((d:ℝ)/2 - l) := by
    apply freeCount_eq_weyl _ _ (sub_pos.mpr hlp) ρ
    intro ξ
    rw [he, radialGap]
    exact le_sub_comm
  have ha : 0 < 11/5 * levelSlope l := (levelProfile_sandwich 0 hl).1
  rw [relative, hf, ← gaussian_compress]
  refine sub_le_sub ?_ le_rfl
  exact Nat.cast_le.mpr (count_affine_comparison hs W.Q (gaussian d) W.nonneg
    (fun ξ => (Pressure.symbol_pos ξ).le) W.integrable_q Pressure.symbol_integrable
    ρ (levelProfile_pos l) (Pressure.level_pos l) ha h)

end StrictPolya.Rows
end
end

/-! ## The concrete shifted rows and their trial multipliers -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ} {Ω : Set (Ambient d)}

def majorant (hd : 100000000 ≤ d) : RealSymbol d where
  val := rowMajorant
  meas := rowMajorant_measurable d
  bound := rowMajorant_bounded hd

/-- The data used by the spectral argument for one realization. -/
structure Shift (d : ℕ) where
  hd : 100000000 ≤ d
  ρ : Ambient d
  z₀ : ℝ
  hρ : ∀ j : Fin d, |ρ j| ≤ shiftCap d j
  hz : |z₀| ≤ 1

namespace Shift
variable (a : Shift d)

def weights : Weights d where
  Q := ⟨rowMultiplier a.ρ a.z₀, (rowMultiplier_continuous _ _).measurable,
    rowMultiplier_bounded a.hd _ _⟩
  Γ := majorant a.hd
  nonneg := rowMultiplier_nonneg _ _
  le ξ := by
    change rowMultiplier a.ρ a.z₀ ξ ≤ rowMajorant ξ
    linarith only [rowMultiplier_le_majorant a.hρ a.hz ξ, rowMajorant_nonneg ξ]
  integrable := rowMajorant_integrable a.hd

def gap (ξ : Ambient d) : ℝ := radialGap (ξ + a.ρ)

@[simp] theorem weights_Q (ξ : Ambient d) :
    a.weights.Q ξ = rowMultiplier a.ρ a.z₀ ξ := rfl

@[simp] theorem weights_majorant : a.weights.Γ = majorant a.hd := rfl

include a in
theorem positive_energy : 0 < (d:ℝ)/2 := by
  have hd : 100000000 ≤ (d:ℝ) := by exact_mod_cast a.hd
  linarith

theorem gap_continuous : Continuous a.gap :=
  (radialGap_continuous d).comp (continuous_id.add continuous_const)

theorem relative_bound (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {l : ℝ} (hl : |l| ≤ 0.0022) :
    relative hs a.weights.Q (levelProfile l) ≤
      (compactInclusiveCount (domainMultiplierCompression hs (Pressure.symbolTop d)) (Pressure.level l) : ℝ) -
        weylTerm Ω ((d : ℝ)/2 - l) := by
  have hd : 100000000 ≤ (d:ℝ) := by exact_mod_cast a.hd
  have hp : l < (d:ℝ)/2 := by linarith only [hd,(abs_le.mp hl).2]
  exact relative_gaussian_bound hs a.weights a.ρ hl hp
    (rowMultiplier_sandwich a.hd a.hρ a.hz hl)
    (levelProfile_le_rowMultiplier_iff a.hd a.hρ a.hz hl)

theorem one_le_iff (ξ : Ambient d) : 1 ≤ a.weights.Q ξ ↔ 0 ≤ a.gap ξ := by
  simpa only [levelProfile_zero,weights_Q,gap] using
    levelProfile_le_rowMultiplier_iff a.hd a.hρ a.hz (l := 0) (by norm_num) ξ

theorem freeCount_eq (Ω : Set (Ambient d)) :
    freeCount Ω a.weights.Q 1 = weylTerm Ω ((d : ℝ)/2) := by
  apply freeCount_eq_weyl Ω _ a.positive_energy a.ρ
  intro ξ
  rw [a.one_le_iff, gap, radialGap, sub_nonneg]

theorem Q_lt_one {ξ : Ambient d} (h : a.gap ξ < 0) : a.weights.Q ξ < 1 :=
  lt_of_not_ge ((not_le.mpr h) ∘ (a.one_le_iff ξ).mp)

theorem one_lt_Q {ξ : Ambient d} (h : 0 < a.gap ξ) : 1 < a.weights.Q ξ :=
  (lt_add_of_pos_right 1 (mul_pos (by norm_num : (0:ℝ) < 0.4523) h)).trans_le
    (rowMultiplier_tangent a.hd a.hρ a.hz ξ)

theorem Q_eq_one_iff (ξ : Ambient d) : a.weights.Q ξ = 1 ↔ a.gap ξ = 0 := by
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt (fun hp => (a.one_lt_Q hp).ne' h)) ((a.one_le_iff ξ).mp h.ge)
  · intro h
    change radialGap (ξ + a.ρ) = 0 at h
    rw [weights_Q, rowMultiplier_eq_levelProfile a.hd a.hρ a.hz ξ (by rw [h]; norm_num), h,
      levelProfile_zero]

theorem strict_tangent (ξ : Ambient d) (h : a.weights.Q ξ ≠ 1) :
    1 + 0.4523*a.gap ξ < a.weights.Q ξ :=
  rowMultiplier_tangent_strict a.hd a.hρ a.hz ξ ((a.Q_eq_one_iff ξ).not.mp h)

def slack (ξ : Ambient d) : ℝ := trialSlack (a.gap ξ) (a.weights.Q ξ)
def Λ (ξ : Ambient d) : ℝ := trialLambda (a.gap ξ) (a.weights.Q ξ)

theorem slack_nonneg (ξ : Ambient d) : 0 ≤ a.slack ξ :=
  trialSlack_nonneg (a.weights.nonneg ξ) (a.Q_eq_one_iff ξ).mp (a.strict_tangent ξ)
    (rowMultiplier_inv_tangent a.hd a.hρ a.hz ξ)

theorem lambda_nonneg (ξ : Ambient d) : 0 ≤ a.Λ ξ :=
  trialLambda_nonneg (a.strict_tangent ξ) (rowMultiplier_inv_tangent a.hd a.hρ a.hz ξ)

theorem gap_bound (ξ : Ambient d) (h : a.weights.Q ξ ≠ 0) :
    -(0.708 * Real.sqrt d + ‖a.ρ‖)^2 ≤ a.gap ξ := by
  have he := rowMultiplier_support a.hd a.ρ a.z₀ (show ξ ∈ Function.support _ from h)
  rw [Metric.mem_closedBall, dist_zero_right] at he
  have hx := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le ξ a.ρ).trans (add_le_add_left he _)) 2
  rw [gap, radialGap]
  linarith only [hx, Nat.cast_nonneg (α := ℝ) d]

/-- The central multiplier of the trial map. -/
def ratio : RealSymbol d where
  val ξ := trialRatio (a.gap ξ) (a.weights.Q ξ)
  meas := Measurable.ite (measurableSet_eq_fun a.weights.Q.meas measurable_const) measurable_const
    (a.weights.Q.meas.sqrt.mul ((measurable_const.mul a.gap_continuous.measurable).div
      (a.weights.Q.meas.sub measurable_const)))
  bound := by
    obtain ⟨C,hC⟩ := a.weights.Q.bound
    refine ⟨Real.sqrt C + Real.sqrt (C + (0.708 * Real.sqrt d + ‖a.ρ‖)^2), fun ξ => ?_⟩
    exact trialRatio_bound (a.weights.nonneg ξ) ((le_abs_self _).trans (hC ξ)) (sq_nonneg _)
      (a.gap_bound ξ) (a.slack_nonneg ξ)

def q : RealSymbol d := a.weights.Q.root * a.ratio

theorem q_pos (ξ : Ambient d) (h : 0 < a.weights.Q ξ) : 0 < a.q ξ :=
  trialCoefficient_pos h (a.Q_eq_one_iff ξ) a.one_lt_Q a.Q_lt_one

theorem q_sq (ξ : Ambient d) :
    (a.q ξ - 1)^2 = a.slack ξ * a.Λ ξ :=
  trial_identity (a.weights.nonneg ξ) (a.Q_eq_one_iff ξ).mp (a.strict_tangent ξ)

theorem ratio_support :
    Function.support a.ratio.val ⊆ Function.support a.weights.Q.val := by
  intro ξ hξ h
  apply hξ
  change trialRatio (a.gap ξ) (a.weights.Q ξ) = 0
  rw [h]
  norm_num [trialRatio]

theorem q_support : Function.support a.q.val ⊆ Function.support a.weights.Q.val := by
  intro ξ hξ
  exact a.ratio_support ((mul_ne_zero_iff.mp hξ).2)

theorem slack_eq (ξ : Ambient d) :
    a.slack ξ = 2*a.q ξ - a.ratio ξ ^ 2 - (1 + 0.4523*a.gap ξ) := rfl

end Shift

end StrictPolya.Rows
end
end
