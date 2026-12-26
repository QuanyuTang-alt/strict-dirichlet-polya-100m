/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Budgets
public import HighDimPolya.Pairing.Compact
import Mathlib.Tactic

/-! # Compact block sections and parameter averages -/

/-! ## Physical Shift Full Weight -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Filter
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6100000

section FullWeight
variable {d K : ℕ} (support : Set (Ambient d)) (E t R : ℝ) {threshold : ℝ} (ht : 0<threshold)
  (γ : ℝ) (hγ : |γ| * (1+4/threshold)≤1/2) (retained : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
  (width : Fin d → ℝ) (hwidth : ∀ idx,0≤width idx)
  (point : Ambient d) (hp : point∈allowedFrequencyShifts width)

local notation "μ" => (Measure.restrict (angularFrequencyMeasure d) support)
local notation "symbol" => (physicalShiftSymbol E t R threshold γ retained M width point)

def physicalShiftFullSymbol : Lp ℂ ⊤ μ :=
  (physicalShiftSymbol_exists_bounded_representative support E t R ht γ hγ retained hM
    width hwidth point hp).choose

local notation "fullSymbol" =>
  (physicalShiftFullSymbol support E t R ht γ hγ retained hM width hwidth point hp)

theorem physicalShiftFullSymbol_coeFn :
    (fullSymbol : Ambient d → ℂ) =ᵐ[μ] symbol :=
  (physicalShiftSymbol_exists_bounded_representative support E t R ht γ hγ retained hM
    width hwidth point hp).choose_spec

theorem physicalShiftFullSymbol_eq_of_coeFn (representative : Lp ℂ ⊤ μ)
    (hrep : (representative : Ambient d → ℂ) =ᵐ[μ] symbol) : fullSymbol=representative := by
  apply Lp.ext
  exact (physicalShiftFullSymbol_coeFn support E t R ht γ hγ retained hM width hwidth point hp).trans hrep.symm

def physicalShiftFullWeight : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  boundedMultiplier μ fullSymbol

local notation "weight" =>
  (physicalShiftFullWeight support E t R ht γ hγ retained hM width hwidth point hp)

theorem physicalShiftFullWeight_positive_injective : IsPositive weight ∧ Function.Injective weight := by
  apply boundedMultiplier_positive_injective
  filter_upwards [physicalShiftFullSymbol_coeFn support E t R ht γ hγ retained hM width hwidth point hp] with ξ hξ
  rw [hξ]
  exact physicalShiftSymbol_positive E t R ht γ hγ retained hM width hwidth point hp ξ

theorem physicalShiftFullWeight_norm_le : ‖weight‖≤6*Real.exp 8 := by
  apply boundedMultiplier_norm_le μ fullSymbol (by positivity)
  filter_upwards [physicalShiftFullSymbol_coeFn support E t R ht γ hγ retained hM width hwidth point hp] with ξ hξ
  rw [hξ]
  exact physicalShiftSymbol_norm_le E t R ht γ hγ retained hM width hwidth point hp ξ

theorem physicalShiftFullWeight_compression_eq_section {piece : Type*}
    [NormedAddCommGroup piece] [InnerProductSpace ℂ piece] [CompleteSpace piece] [FiniteDimensional ℂ piece]
    (sectionMap : piece →ₗᵢ[ℂ] Lp ℂ 2 μ) :
    isometricCompression sectionMap weight =
      physicalShiftSection sectionMap E t R threshold γ retained M width point :=
  (physicalShiftSection_eq_compression sectionMap E t R threshold γ retained M width point fullSymbol
    (physicalShiftFullSymbol_coeFn support E t R ht γ hγ retained hM width hwidth point hp)).symm

theorem selfAdjoint_physicalSectionReference {piece : Type*}
    [NormedAddCommGroup piece] [InnerProductSpace ℂ piece] [CompleteSpace piece]
    (sectionMap : piece →ₗᵢ[ℂ] Lp ℂ 2 μ) (reference : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (href : IsSelfAdjoint reference) : IsSelfAdjoint (isometricCompression sectionMap reference) := by
  have h := href.conj_adjoint (adjoint sectionMap.toContinuousLinearMap)
  rw [adjoint_adjoint] at h
  exact h

theorem eventually_physicalShiftFullWeight_pencilCount_aligned_eq {ι index : Type*} {filter : Filter index}
    (inclusive : Bool) (basis : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (sections : index → Finset ι)
    (reference : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (href : IsSelfAdjoint reference)
    (htrace : extendedTraceNorm reference < ⊤) (error : index → ℝ) (hlimit : Tendsto error filter (𝓝 0))
    (herror : ∀ᶠ idx in filter,
      let project := pairedBasisProjection basis (sections idx)
      (6*Real.exp 8)*‖project.comp (reference.comp project)-reference‖≤error idx)
    {level : ℝ} (hl : 0<level) :
    ∀ᶠ idx in filter,
      let localMap := pairedBasisInclusion basis (sections idx)
      let localReference := isometricCompression localMap reference
      let localWeight := physicalShiftSection localMap E t R threshold γ retained M width point
      pairedFinitePencilCount inclusive localReference (selfAdjoint_physicalSectionReference support localMap reference href)
        (pairedAlignedLevel inclusive level (error idx)) localWeight
        (physicalShiftSection_isSelfAdjoint localMap E t R threshold γ retained M width point) =
      pairedCompactCountAbove inclusive (pairedWeightedOperator weight reference) level := by
  obtain ⟨hpos,hinj⟩ := physicalShiftFullWeight_positive_injective support E t R ht γ hγ retained hM width hwidth point hp
  have hb := physicalShiftFullWeight_norm_le support E t R ht γ hγ retained hM width hwidth point hp
  filter_upwards [eventually_pairedBasisWeightedCount_aligned_eq inclusive basis sections weight reference
    hpos hinj href htrace _ hb error hlimit herror hl] with idx hcount
  let localMap := pairedBasisInclusion basis (sections idx)
  let localRef := isometricCompression localMap reference
  let localWeight := physicalShiftSection localMap E t R threshold γ retained M width point
  let levelShift := pairedAlignedLevel inclusive level (error idx)
  obtain ⟨hlocal,hunit⟩ := physicalShiftSection_positive_unit_of_allowed localMap E t R ht γ hγ retained hM
    width hwidth point hp
  have heq : isometricCompression localMap weight = localWeight :=
    physicalShiftFullWeight_compression_eq_section support E t R ht γ hγ retained hM width hwidth point hp localMap
  have hlocalRef := selfAdjoint_physicalSectionReference support localMap reference href
  calc
    _ = finiteEigenCountAbove inclusive (pairedWeightedOperator localWeight localRef)
        (pairedWeightedOperator_isSelfAdjoint localWeight localRef hlocal hlocalRef) levelShift :=
      pairedFinitePencilCount_eq_weightedCount inclusive localRef hlocalRef levelShift localWeight hlocal hunit
    _ = _ := by
      change finiteEigenCountAbove inclusive
        (pairedWeightedOperator (physicalShiftSection localMap E t R threshold γ retained M width point) localRef)
        _ levelShift = _
      simpa only [pairedBasisWeightedSection,localMap,heq] using hcount

end FullWeight
end HighDimPolya

end
end

/-! ## Paired Block Pencil Realization -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexOrder ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000

theorem pairedBlockDiagonal_positive_injective {label : Type*} [Fintype label] {spaces : label → Type*}
    [∀ row, NormedAddCommGroup (spaces row)] [∀ row, InnerProductSpace ℂ (spaces row)]
    [∀ row, CompleteSpace (spaces row)] (weight : ∀ row, spaces row →L[ℂ] spaces row)
    (hpos : ∀ row, (weight row).IsPositive) (hinj : ∀ row, Function.Injective (weight row)) :
    (pairedFiniteBlockDiagonal weight).IsPositive ∧ Function.Injective (pairedFiniteBlockDiagonal weight) := by
  refine ⟨(isPositive_iff' _).mpr ⟨isSelfAdjoint_iff_isSymmetric.mpr ?_, ?_⟩, ?_⟩
  · intro first second
    change ⟪pairedFiniteBlockDiagonal weight first,second⟫_ℂ =
      ⟪first,pairedFiniteBlockDiagonal weight second⟫_ℂ
    rw [PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro row _
    exact (isSelfAdjoint_iff_isSymmetric.mp (hpos row).isSelfAdjoint) (first row) (second row)
  · intro point
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun row _ => (hpos row).inner_nonneg_left (point row)
  · intro first second heq
    apply PiLp.ext
    intro row
    exact hinj row (congrArg (fun value : PiLp 2 spaces => value row) heq)

theorem norm_pairedBlockDiagonal_le {label : Type*} [Fintype label] {spaces : label → Type*}
    [∀ row, NormedAddCommGroup (spaces row)] [∀ row, InnerProductSpace ℂ (spaces row)]
    (weight : ∀ row, spaces row →L[ℂ] spaces row) {bound : ℝ} (hb : 0 ≤ bound)
    (hweight : ∀ row, ‖weight row‖ ≤ bound) :
    ‖pairedFiniteBlockDiagonal weight‖ ≤ bound := by
  apply opNorm_le_bound _ hb
  intro point
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun row _ => ?_
  change ‖weight row (point row)‖^2 ≤ bound^2*‖point row‖^2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hweight row) (norm_nonneg _))) 2

theorem pairedBlockSection_compress_isSelfAdjoint {label : Type*} [Fintype label] {spaces indices : label → Type*}
    [∀ row, NormedAddCommGroup (spaces row)] [∀ row, InnerProductSpace ℂ (spaces row)]
    [∀ row, CompleteSpace (spaces row)] (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hself : IsSelfAdjoint operator) :
    IsSelfAdjoint (isometricCompression (pairedBlockSectionInclusion basis cuts) operator) := by
  have h := hself.conj_adjoint (adjoint (pairedBlockSectionInclusion basis cuts).toContinuousLinearMap)
  rw [adjoint_adjoint] at h
  exact h

theorem pairedBlockSection_pencil_realization {label : Type*} [Fintype label] {spaces indices : label → Type*}
    [∀ row, NormedAddCommGroup (spaces row)] [∀ row, InnerProductSpace ℂ (spaces row)]
    [∀ row, CompleteSpace (spaces row)] (inclusive : Bool)
    (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row)) (cuts : ∀ row, Finset (indices row))
    (weight reference : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hweight : weight.IsPositive) (hinj : Function.Injective weight) (href : IsSelfAdjoint reference)
    {level : ℝ} (hl : 0<level) :
    let includeSection := pairedBlockSectionInclusion basis cuts
    let project := pairedBasisProjection (pairedBlockBasis basis) (pairedBlockSectionIndices cuts)
    let realized := pairedWeightedOperator weight (project.comp (reference.comp project))
    let finiteWeight := isometricCompression includeSection weight
    let finiteRef := isometricCompression includeSection reference
    IsCompactOperator realized ∧ IsSelfAdjoint realized ∧
      pairedCompactCountAbove inclusive realized level =
        pairedFinitePencilCount inclusive finiteRef
          (pairedBlockSection_compress_isSelfAdjoint basis cuts reference href) level finiteWeight
          (pairedBlockSection_compress_isSelfAdjoint basis cuts weight hweight.isSelfAdjoint) := by
  intro includeSection project realized finiteWeight finiteRef
  obtain ⟨lift, heq⟩ := exists_pairedWeightedSection_isometry includeSection weight reference hweight hinj
  have hp := pairedBlockSection_projection basis cuts
  change (includeSection.toContinuousLinearMap.comp (adjoint includeSection.toContinuousLinearMap)) = project at hp
  rw [hp] at heq
  have hw := isometricCompression_positive_injective includeSection weight hweight hinj
  have hunit : IsUnit finiteWeight := ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
    ((LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr hw.2))
  let finiteWeighted := pairedWeightedOperator finiteWeight finiteRef
  have hself := pairedWeightedOperator_isSelfAdjoint finiteWeight finiteRef hw.1
    (pairedBlockSection_compress_isSelfAdjoint basis cuts reference href)
  let : LocallyCompactSpace (PairedBlockSectionSpace basis cuts) :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℂ _
  have hcompact : IsCompactOperator finiteWeighted := isCompactOperator_of_locallyCompactSpace_dom finiteWeighted
  change lift.toContinuousLinearMap.comp (finiteWeighted.comp (adjoint lift.toContinuousLinearMap)) = realized at heq
  refine ⟨?_, ?_, ?_⟩
  · rw [← heq]
    exact (hcompact.comp_clm _).clm_comp _
  · rw [← heq]
    exact hself.conj_adjoint lift.toContinuousLinearMap
  · rw [← heq, pairedCompactCountAbove_isometry_extension_eq inclusive finiteWeighted hcompact hself lift hl,
      pairedCompactCountAbove_eq_finiteEigenCountAbove inclusive finiteWeighted hself hl]
    exact (pairedFinitePencilCount_eq_weightedCount inclusive finiteRef
      (pairedBlockSection_compress_isSelfAdjoint basis cuts reference href) level finiteWeight hw.1 hunit).symm

end HighDimPolya

end
end

/-! ## Physical Shift Block Weight -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000

theorem nearestAllowedShift_neg_eq_of_allowed {d : ℕ} (width : Fin d → ℝ) (point : Ambient d)
    (h : point ∈ allowedFrequencyShifts width) : nearestAllowedShift width (-point) = point := by
  apply PiLp.ext
  intro coord
  obtain ⟨hlo,hhi⟩ := abs_le.mp (h coord)
  change (if -point coord < -width coord then width coord
    else if width coord < -point coord then -width coord else -(-point coord)) = point coord
  rw [ite_eq_right (by linarith only [hhi]), ite_eq_right (by linarith only [hlo]), neg_neg]

abbrev PhysicalShiftBlockSpace {d : ℕ} {label : Type*} (support : label → Set (Ambient d)) (row : label) : Type :=
  Lp ℂ 2 (Measure.restrict (angularFrequencyMeasure d) (support row))

section PhysicalBlock
variable {d K : ℕ} {label : Type*} [Fintype label] (support : label → Set (Ambient d))
  (E t R : ℝ) {threshold : ℝ} (ht : 0<threshold)
  (γ : ℝ) (hγ : |γ| * (1+4/threshold)≤1/2) (retained : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
  (width : Fin d → ℝ) (hwidth : ∀ idx,0≤width idx)

def physicalShiftFullBlockWeight (point : Ambient d) :
    PiLp 2 (PhysicalShiftBlockSpace support) →L[ℂ] PiLp 2 (PhysicalShiftBlockSpace support) :=
  let clipped := nearestAllowedShift width (-point)
  let hclip := nearestAllowedShift_mem width hwidth (-point)
  pairedFiniteBlockDiagonal (fun row => physicalShiftFullWeight (support row) E t R ht γ hγ retained hM
    width hwidth clipped hclip)

theorem physicalShiftFullBlockWeight_positive_injective (point : Ambient d) :
    let weight := physicalShiftFullBlockWeight support E t R ht γ hγ retained hM width hwidth point
    weight.IsPositive ∧ Function.Injective weight := by
  intro weight
  apply pairedBlockDiagonal_positive_injective
  · intro row
    exact (physicalShiftFullWeight_positive_injective (support row) E t R ht γ hγ retained hM width hwidth
      (nearestAllowedShift width (-point)) (nearestAllowedShift_mem width hwidth (-point))).1
  · intro row
    exact (physicalShiftFullWeight_positive_injective (support row) E t R ht γ hγ retained hM width hwidth
      (nearestAllowedShift width (-point)) (nearestAllowedShift_mem width hwidth (-point))).2

theorem physicalShiftFullBlockWeight_norm_le (point : Ambient d) :
    ‖physicalShiftFullBlockWeight support E t R ht γ hγ retained hM width hwidth point‖ ≤ 6*Real.exp 8 := by
  apply norm_pairedBlockDiagonal_le _ (by positivity)
  intro row
  exact physicalShiftFullWeight_norm_le (support row) E t R ht γ hγ retained hM width hwidth
    (nearestAllowedShift width (-point)) (nearestAllowedShift_mem width hwidth (-point))

variable {indices : label → Type*}
  (basis : ∀ row, HilbertBasis (indices row) ℂ (PhysicalShiftBlockSpace support row))
  (cuts : ∀ row, Finset (indices row))

theorem physicalShiftFullBlockWeight_compress (point : Ambient d) (hpoint : point∈allowedFrequencyShifts width) :
    isometricCompression (pairedBlockSectionInclusion basis cuts)
      (physicalShiftFullBlockWeight support E t R ht γ hγ retained hM width hwidth point) =
      pairedFiniteBlockDiagonal (fun row => physicalShiftSection (pairedBasisInclusion (basis row) (cuts row))
        E t R threshold γ retained M width point) := by
  unfold physicalShiftFullBlockWeight
  dsimp only
  rw [pairedBlockSection_compress_diagonal]
  congr 1
  funext row
  rw [physicalShiftFullWeight_compression_eq_section, nearestAllowedShift_neg_eq_of_allowed width point hpoint]

include hwidth in
theorem physicalShiftBlockSection_stronglyMeasurable :
    StronglyMeasurable (fun point => pairedFiniteBlockDiagonal (fun row =>
      physicalShiftSection (pairedBasisInclusion (basis row) (cuts row)) E t R threshold γ retained M width point)) := by
  apply pairedFiniteBlockDiagonal_stronglyMeasurable
  intro row
  exact physicalShiftSection_stronglyMeasurable (pairedBasisInclusion (basis row) (cuts row))
    E t R threshold γ retained M width hwidth

end PhysicalBlock
end HighDimPolya

end
end

/-! ## Supported Gram Integral -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

theorem restrictedMultiplier_inner {d : ℕ} {s : Set (Ambient d)} (hs : MeasurableSet s)
    (f g : Lp ℂ 2 (angularFrequencyMeasure d)) (u : Ambient d → ℂ)
    (F G : Ambient d → ℂ) (hf : (f : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] F)
    (hg : (g : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] G)
    (hz : ∀ x,x∉s → F x=0)
    (U : Lp ℂ ⊤ ((angularFrequencyMeasure d).restrict s))
    (hu : (U : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict s] u) :
    let restrict := adjoint (zeroExtendL2 (μ := angularFrequencyMeasure d) hs).toContinuousLinearMap
    let h := fun x => ⟪F x,u x*G x⟫_ℂ
    Integrable h (angularFrequencyMeasure d) ∧
      ⟪restrict f,boundedMultiplier _ U (restrict g)⟫_ℂ = ∫ x,h x ∂angularFrequencyMeasure d := by
  intro restrict h
  let μ := angularFrequencyMeasure d
  have hr (a : Lp ℂ 2 μ) : (restrict a : Ambient d → ℂ) =ᵐ[μ.restrict s] a := by
    unfold restrict
    rw [zeroExtendL2_adjoint_eq_restrict]
    exact LpToLpRestrictCLM_coeFn ℂ s a
  have he : (fun x => ⟪restrict f x,boundedMultiplier _ U (restrict g) x⟫_ℂ) =ᵐ[μ.restrict s] h := by
    filter_upwards [hr f,hr g,hf.filter_mono (ae_restrict_le),hg.filter_mono (ae_restrict_le),
      boundedMultiplier_coeFn _ U (restrict g),hu] with x h1 h2 h3 h4 h5 h6
    unfold h
    rw [h5,h6,h1,h2,h3,h4]
  have hsupport : s.indicator h=h := by
    funext x
    by_cases hx : x∈s
    · exact Set.indicator_of_mem hx _
    rw [Set.indicator_of_notMem hx]
    simp [h,hz x hx]
  constructor
  · have hi := (L2.integrable_inner (𝕜 := ℂ) (restrict f) (boundedMultiplier _ U (restrict g))).congr he
    exact hsupport ▸ (show Integrable (s.indicator h) μ from (integrable_indicator_iff hs).2 hi)
  · rw [L2.inner_def,integral_congr_ae he,← integral_indicator hs,hsupport]

theorem supported_sum_inner {label : Type} [Fintype label] {d : ℕ}
    (s : label → Set (Ambient d)) (hs : ∀ i,MeasurableSet (s i))
    (f g : label → Lp ℂ 2 (angularFrequencyMeasure d)) (u : Ambient d → ℂ)
    (F G : label → Ambient d → ℂ)
    (hf : ∀ i,(f i : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] F i)
    (hg : ∀ i,(g i : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] G i)
    (hz : ∀ i x,x∉s i → F i x=0)
    (U : ∀ i,Lp ℂ ⊤ ((angularFrequencyMeasure d).restrict (s i)))
    (hu : ∀ i,(U i : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict (s i)] u)
    (a b : PiLp 2 (PhysicalShiftBlockSpace s))
    (ha : ∀ i,a i = adjoint (zeroExtendL2 (μ := angularFrequencyMeasure d) (hs i)).toContinuousLinearMap (f i))
    (hb : ∀ i,b i = adjoint (zeroExtendL2 (μ := angularFrequencyMeasure d) (hs i)).toContinuousLinearMap (g i)) :
    ⟪a,pairedFiniteBlockDiagonal (fun i => boundedMultiplier _ (U i)) b⟫_ℂ =
      ∫ x,∑ i,⟪F i x,u x*G i x⟫_ℂ ∂angularFrequencyMeasure d := by
  have hi (i : label) := restrictedMultiplier_inner (hs i) (f i) (g i) u (F i) (G i) (hf i) (hg i)
    (hz i) (U i) (hu i)
  rw [PiLp.inner_apply,integral_finsetSum _ (fun i _ => (hi i).1)]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪a i,boundedMultiplier _ (U i) (b i)⟫_ℂ = _
  rw [ha i,hb i]
  exact (hi i).2

end HighDimPolya

end
end

/-! ## Partition Gram Transport -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 230000

structure IntegrableQuantumSymbol (d : ℕ) where
  val : Ambient d → ℝ
  meas : Measurable val
  nonneg : ∀ ξ,0≤val ξ
  integrable : Integrable val (angularFrequencyMeasure d)

namespace FlatPartitionSystem
variable {d K : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : FlatPartitionSystem d ι)
  (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
  (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)
  (q : IntegrableQuantumSymbol d) (side : Bool)
local notation "X" => (PiLp 2 (fun _ : ι => VectorDomainL2 Ω (K+1)))

def partitionQuantumFactor (i : ι) :=
  rankOneMultiplierFactor Ω (gradientLiftDirection R e) (continuous_gradientLiftDirection R e)
    (gradientLiftDirection_norm_sq R hR e) (S.sideWeight side i) q.val (S.sideWeight_measurable side i)
    (S.sideWeight_bound side i) q.meas q.nonneg q.integrable

local notation "A" => (S.partitionQuantumFactor Ω R hR e q side)

theorem partitionQuantumFactor_compact (i : ι) : IsCompactOperator (A i) :=
  rankOneMultiplierFactor_isCompactOperator Ω (gradientLiftDirection R e) (continuous_gradientLiftDirection R e)
    (gradientLiftDirection_norm_sq R hR e) (S.sideWeight side i) q.val (S.sideWeight_measurable side i)
    (S.sideWeight_bound side i) q.meas q.nonneg q.integrable

theorem partitionQuantumFactor_coeFn (i : ι) (v : VectorDomainL2 Ω (K+1)) :
    (A i v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ =>
      ((S.sideWeight side i ξ*Real.sqrt (q.val ξ):ℝ):ℂ)*partitionAmplitude Ω R e v ξ :=
  rankOneMultiplierFactor_coeFn Ω (gradientLiftDirection R e) (continuous_gradientLiftDirection R e)
    (gradientLiftDirection_norm_sq R hR e) (S.sideWeight side i) q.val (S.sideWeight_measurable side i)
    (S.sideWeight_bound side i) q.meas q.nonneg q.integrable v

variable {label : Type} [Fintype label] (row : label ≃ ι)
  (s : label → Set (Ambient d)) (hs : ∀ i,MeasurableSet (s i))
  (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
local notation "V" => (fun i => zeroExtendL2 (μ := angularFrequencyMeasure d) (hs i))
local notation "rows" => (fun i => S.gramRow R hR e b hb side (row i))
local notation "T" => (supportedRowFactor (ι := ι) (n := K+1) Ω V rows)

theorem supportedGram_transport (hout : ∀ i ξ, ξ∉s i → S.output ξ (row i)=0)
    (u : Ambient d → ℝ) (hu : ∀ ξ,u ξ*b ξ^2=q.val ξ)
    (U : ∀ i,Lp ℂ ⊤ ((angularFrequencyMeasure d).restrict (s i)))
    (hU : ∀ i,(U i : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict (s i)] fun ξ => (u ξ:ℂ))
    (v w : X) :
    ⟪T v,pairedFiniteBlockDiagonal (fun i => boundedMultiplier _ (U i)) (T w)⟫_ℂ =
      ∑ i,⟪A i (v i),A i (w i)⟫_ℂ := by
  let F := fun (x : X) i => partitionRowFactor (ι := ι) (n := K+1) Ω (rows i) x
  let G := fun (x : X) i => S.gramAmplitude Ω R e b side x (row i)
  have hrep (x : X) (i : label) : (F x i : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] G x i :=
    S.gramAmplitude_coeFn Ω R hR e b hb side x (row i)
  have hz (i : label) (ξ : Ambient d) (hx : ξ∉s i) : G v i ξ=0 := by
    simp [G,gramAmplitude,hout i ξ hx]
  rw [supported_sum_inner s hs (F v) (F w) (fun ξ => (u ξ:ℂ)) (G v) (G w)
    (hrep v) (hrep w) hz U hU (T v) (T w) (fun _ => rfl) (fun _ => rfl)]
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ => L2.integrable_inner (𝕜 := ℂ) (A i (v i)) (A i (w i)))]
  have hrep' (x : X) : ∀ᵐ ξ ∂angularFrequencyMeasure d,∀ i,
      A i (x i) ξ = ((S.sideWeight side i ξ*Real.sqrt (q.val ξ):ℝ):ℂ)*partitionAmplitude Ω R e (x i) ξ :=
    ae_all_iff.mpr fun i => S.partitionQuantumFactor_coeFn Ω R hR e q side i (x i)
  apply integral_congr_ae
  filter_upwards [hrep' v,hrep' w] with ξ hv hw
  refine (row.sum_comp (fun i => ⟪S.gramAmplitude Ω R e b side v i ξ,
      (u ξ:ℂ)*S.gramAmplitude Ω R e b side w i ξ⟫_ℂ)).trans ?_
  refine (S.gramAmplitude_inner Ω R e b side v w ξ (q.nonneg ξ) (hu ξ)).trans ?_
  exact Finset.sum_congr rfl fun i _ => by rw [hv i,hw i]

end FlatPartitionSystem
end HighDimPolya

end
end

/-! ## Paired Block Aligned Sections -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Filter
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

variable {label : Type*} [Fintype label] {spaces indices : label → Type*}
  [∀ row, NormedAddCommGroup (spaces row)] [∀ row, InnerProductSpace ℂ (spaces row)]
  [∀ row, CompleteSpace (spaces row)]

def pairedBlockDoubleCompression (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) :
    PiLp 2 spaces →L[ℂ] PiLp 2 spaces :=
  let project := pairedBasisProjection (pairedBlockBasis basis) (pairedBlockSectionIndices cuts)
  project.comp (operator.comp project)

theorem exists_pairedBlockAlignedSections [∀ row, Countable (indices row)]
    (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (left right : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hleft : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry left row col) < ⊤)
    (hright : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry right row col) < ⊤)
    {weightBound level : ℝ} (hb : 0 ≤ weightBound) (hl : 0 < level) :
    ∃ (cuts : ℕ → ∀ row, Finset (indices row)) (error : ℕ → ℝ),
      (∀ row, Tendsto (fun step => cuts step row) atTop atTop) ∧ Tendsto error atTop (𝓝 0) ∧
      ∀ step, 0 ≤ error step ∧ error step ≤ level/2 ∧
        weightBound*‖pairedBlockDoubleCompression basis (cuts step) left-left‖ ≤ error step ∧
        weightBound*‖pairedBlockDoubleCompression basis (cuts step) right-right‖ ≤ error step := by
  let initialCuts := fun (step : ℕ) (row : label) => pairedCountableSection (indices row) step
  have hinit (row : label) : Tendsto (fun step => initialCuts step row) atTop atTop :=
    tendsto_pairedCountableSection (indices row)
  have ht (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
      (htc : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry operator row col) < ⊤) :
      Tendsto (fun step => ‖pairedBlockDoubleCompression basis (initialCuts step) operator-operator‖)
        atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mp
    simpa only [pairedBlockDoubleCompression, pairedBlockSection_projection] using
      tendsto_pairedBlockSection_double_of_entries basis initialCuts hinit operator htc
  let initialError := fun step =>
    weightBound*(‖pairedBlockDoubleCompression basis (initialCuts step) left-left‖ +
      ‖pairedBlockDoubleCompression basis (initialCuts step) right-right‖)
  have herror : Tendsto initialError atTop (𝓝 0) := by
    simpa only [initialError, add_zero, mul_zero] using
      (tendsto_const_nhds (x := weightBound)).mul ((ht left hleft).add (ht right hright))
  obtain ⟨start,hstart⟩ := eventually_atTop.1 ((tendsto_order.1 herror).2 (level/2) (half_pos hl))
  refine ⟨fun step => initialCuts (step+start), fun step => initialError (step+start), ?_, ?_, ?_⟩
  · exact fun row => (hinit row).comp (tendsto_add_atTop_nat start)
  · exact herror.comp (tendsto_add_atTop_nat start)
  · intro step
    refine ⟨mul_nonneg hb (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      (hstart (step+start) (by omega)).le, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hb
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hb

end HighDimPolya

end
end

/-! ## Physical Shift Block Compact Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Filter Set
open scoped Classical ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

private theorem pairedFinitePencilCount_congr_weight {work : Type*}
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    (inclusive : Bool) (reference : work →L[ℂ] work) (href : IsSelfAdjoint reference) (level : ℝ)
    {first second : work →L[ℂ] work} (hf : IsSelfAdjoint first) (hs : IsSelfAdjoint second)
    (he : first=second) :
    pairedFinitePencilCount inclusive reference href level first hf =
      pairedFinitePencilCount inclusive reference href level second hs := by
  subst second
  rfl

private theorem pairedWeightedOperator_compact_self {work : Type*}
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
    (weight operator : work →L[ℂ] work) (hc : IsCompactOperator operator) (hs : IsSelfAdjoint operator) :
    IsCompactOperator (pairedWeightedOperator weight operator) ∧
      IsSelfAdjoint (pairedWeightedOperator weight operator) := by
  let root := CFC.sqrt weight
  have hroot : IsSelfAdjoint root := (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg weight)).isSelfAdjoint
  have he := hs.conj_adjoint root
  rw [isSelfAdjoint_iff'.mp hroot] at he
  exact ⟨(hc.comp_clm root).clm_comp root, he⟩

section Block
variable {label : Type*} [Fintype label] {spaces indices : label → Type*}
  [∀ row, NormedAddCommGroup (spaces row)] [∀ row, InnerProductSpace ℂ (spaces row)]
  [∀ row, CompleteSpace (spaces row)]

def pairedSectionFiniteLoss (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (cuts : ∀ row, Finset (indices row)) (inclusive : Bool)
    (left right : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hlself : IsSelfAdjoint left) (hrself : IsSelfAdjoint right) (level : ℝ)
    (weight : PairedBlockSectionSpace basis cuts →L[ℂ] PairedBlockSectionSpace basis cuts)
    (hself : IsSelfAdjoint weight) : ℝ :=
  let sectionMap := pairedBlockSectionInclusion basis cuts
  pairedFinitePencilAbsDifference inclusive (isometricCompression sectionMap left)
    (isometricCompression sectionMap right)
    (pairedBlockSection_compress_isSelfAdjoint basis cuts left hlself)
    (pairedBlockSection_compress_isSelfAdjoint basis cuts right hrself) level weight hself

theorem integrable_pairedBlockCompactLoss_le_of_finite_sections
    {X : Type*} [MeasurableSpace X] [∀ row, Countable (indices row)]
    (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
    (law : Measure X) [IsFiniteMeasure law] (inclusive : Bool)
    (left right : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hlself : IsSelfAdjoint left) (hrself : IsSelfAdjoint right)
    (hltrace : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry left row col)<⊤)
    (hrtrace : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry right row col)<⊤)
    (weight : X → PiLp 2 spaces →L[ℂ] PiLp 2 spaces) {weightBound : ℝ} (hwB : 0≤weightBound)
    (hweight : ∀ point, (weight point).IsPositive ∧ Function.Injective (weight point))
    (hweightNorm : ∀ point, ‖weight point‖≤weightBound)
    (finiteWeight : ∀ (cuts : ∀ row, Finset (indices row)), X →
      PairedBlockSectionSpace basis cuts →L[ℂ] PairedBlockSectionSpace basis cuts)
    (hFiniteSelf : ∀ cuts point, IsSelfAdjoint (finiteWeight cuts point))
    (hFiniteMeas : ∀ cuts, StronglyMeasurable (finiteWeight cuts))
    (hmatch : ∀ cuts, (fun point => isometricCompression (pairedBlockSectionInclusion basis cuts) (weight point))
      =ᵐ[law] finiteWeight cuts)
    {level bound : ℝ} (hl : 0<level) (hb : 0≤bound)
    (hfinite : ∀ cuts testLevel, testLevel∈Icc (level/2) (2*level) →
      (∫ point, pairedSectionFiniteLoss basis cuts inclusive left right hlself hrself testLevel
        (finiteWeight cuts point) (hFiniteSelf cuts point) ∂law)≤bound) :
    let loss := fun point => |(pairedCompactCountAbove inclusive (pairedWeightedOperator (weight point) left) level:ℝ) -
      pairedCompactCountAbove inclusive (pairedWeightedOperator (weight point) right) level|
    Integrable loss law ∧ (∫ point, loss point ∂law)≤bound := by
  intro loss
  obtain ⟨cuts,error,_,herror,hcuts⟩ :=
    exists_pairedBlockAlignedSections basis left right hltrace hrtrace hwB hl
  let testLevel := fun step => pairedAlignedLevel inclusive level (error step)
  have hlevels (step : ℕ) : testLevel step ∈ Icc (level/2) (2*level) := by
    obtain ⟨hpos,hsmall,_,_⟩ := hcuts step
    cases inclusive <;> change _ ∧ _ <;> constructor <;>
      dsimp [testLevel, pairedAlignedLevel] <;> linarith only [hpos,hsmall,hl]
  have hpositive (step : ℕ) : 0<testLevel step := (half_pos hl).trans_le (hlevels step).1
  let realized := fun operator (step : ℕ) point =>
    pairedWeightedOperator (weight point) (pairedBlockDoubleCompression basis (cuts step) operator)
  let full := fun operator point => pairedWeightedOperator (weight point) operator
  have hfull (point : X) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hs : IsSelfAdjoint operator)
      (htc : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry operator row col)<⊤) :
      IsCompactOperator (full operator point) ∧ IsSelfAdjoint (full operator point) := by
    have hc := isCompactOperator_of_hilbertSchmidtEnergy_lt_top operator (pairedBlockBasis basis)
      (pairedBlockBasis_energy_lt_top_of_entries basis operator htc)
    exact pairedWeightedOperator_compact_self (weight point) operator hc hs
  have hreal (step : ℕ) (point : X) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
      (hs : IsSelfAdjoint operator) :=
    pairedBlockSection_pencil_realization inclusive basis (cuts step) (weight point) operator
      (hweight point).1 (hweight point).2 hs (hpositive step)
  have hweightedError (step : ℕ) (point : X) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
      (he : weightBound*‖pairedBlockDoubleCompression basis (cuts step) operator-operator‖ ≤ error step) :
      ‖realized operator step point-full operator point‖ ≤ error step :=
    (norm_pairedWeightedOperator_sub_le (weight point) _ operator (hweight point).1).trans
      ((mul_le_mul_of_nonneg_right (hweightNorm point) (norm_nonneg _)).trans he)
  let finiteLoss := fun step point =>
    pairedSectionFiniteLoss basis (cuts step) inclusive left right hlself hrself (testLevel step)
      (finiteWeight (cuts step) point) (hFiniteSelf (cuts step) point)
  have heq (step : ℕ) : (fun point =>
      |(pairedCompactCountAbove inclusive (realized left step point) (testLevel step):ℝ) -
        pairedCompactCountAbove inclusive (realized right step point) (testLevel step)|) =ᵐ[law] finiteLoss step := by
    filter_upwards [hmatch (cuts step)] with point he
    have hpencil (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hs : IsSelfAdjoint operator) :=
      ((hreal step point operator hs).2.2).trans
        (pairedFinitePencilCount_congr_weight inclusive _ _ (testLevel step) _ (hFiniteSelf (cuts step) point) he)
    exact congrArg abs (congrArg₂ (fun (first second : ℕ) => (first:ℝ)-second)
      (hpencil left hlself) (hpencil right hrself))
  refine integrable_abs_pairedCompactCountAbove_le_of_aligned_sections law inclusive (full left) (full right)
    (realized left) (realized right) hl hb error herror ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun point => ⟨hfull point left hlself hltrace, hfull point right hrself hrtrace⟩
  · exact Eventually.of_forall fun point => Eventually.of_forall fun step =>
      ⟨⟨(hreal step point left hlself).1,(hreal step point left hlself).2.1⟩,
        (hreal step point right hrself).1,(hreal step point right hrself).2.1⟩
  · exact Eventually.of_forall fun point => Eventually.of_forall fun step =>
      ⟨hweightedError step point left (hcuts step).2.2.1, hweightedError step point right (hcuts step).2.2.2⟩
  · intro step
    have hi (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hs : IsSelfAdjoint operator) :=
      integrable_pairedFinitePencilCount law inclusive
        (isometricCompression (pairedBlockSectionInclusion basis (cuts step)) operator)
        (pairedBlockSection_compress_isSelfAdjoint basis (cuts step) operator hs) (testLevel step)
        (hFiniteMeas (cuts step)) (hFiniteSelf (cuts step))
    have hLoss : Integrable (finiteLoss step) law := ((hi left hlself).sub (hi right hrself)).abs
    exact hLoss.congr (heq step).symm
  · intro step
    exact (integral_congr_ae (heq step)).trans_le (hfinite (cuts step) (testLevel step) (hlevels step))

end Block

section Physical
variable {d K : ℕ} {label : Type*} [Fintype label] {indices : label → Type*}
  (support : label → Set (Ambient d))
  (basis : ∀ row, HilbertBasis (indices row) ℂ (PhysicalShiftBlockSpace support row))
  (E t R threshold γ : ℝ) (retained : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ)

def physicalShiftBlockFiniteLoss (inclusive : Bool) (cuts : ∀ row, Finset (indices row))
    (left right : PiLp 2 (PhysicalShiftBlockSpace support) →L[ℂ] PiLp 2 (PhysicalShiftBlockSpace support))
    (hleft : IsSelfAdjoint left) (hright : IsSelfAdjoint right) (level : ℝ) (point : Ambient d) : ℝ :=
  let sectionMap := pairedBlockSectionInclusion basis cuts
  let localWeight := fun row => physicalShiftSection (pairedBasisInclusion (basis row) (cuts row))
    E t R threshold γ retained M width point
  let hw := pairedFiniteBlockDiagonal_isSelfAdjoint localWeight (fun row =>
    physicalShiftSection_isSelfAdjoint (pairedBasisInclusion (basis row) (cuts row))
      E t R threshold γ retained M width point)
  pairedFinitePencilAbsDifference inclusive (isometricCompression sectionMap left)
    (isometricCompression sectionMap right)
    (pairedBlockSection_compress_isSelfAdjoint basis cuts left hleft)
    (pairedBlockSection_compress_isSelfAdjoint basis cuts right hright)
    level (pairedFiniteBlockDiagonal localWeight) hw

theorem integrable_physicalShiftBlockFiniteLoss (hwidth : ∀ coord, 0≤width coord)
    (law : Measure (Ambient d)) [IsFiniteMeasure law]
    (inclusive : Bool) (cuts : ∀ row, Finset (indices row))
    (left right : PiLp 2 (PhysicalShiftBlockSpace support) →L[ℂ] PiLp 2 (PhysicalShiftBlockSpace support))
    (hleft : IsSelfAdjoint left) (hright : IsSelfAdjoint right) (level : ℝ) :
    Integrable (physicalShiftBlockFiniteLoss support basis E t R threshold γ retained M width
      inclusive cuts left right hleft hright level) law := by
  let localWeight := fun point row => physicalShiftSection (pairedBasisInclusion (basis row) (cuts row))
    E t R threshold γ retained M width point
  let hw := fun point => pairedFiniteBlockDiagonal_isSelfAdjoint (localWeight point) (fun row =>
    physicalShiftSection_isSelfAdjoint (pairedBasisInclusion (basis row) (cuts row)) E t R threshold γ retained M width point)
  have hm : StronglyMeasurable (fun point => pairedFiniteBlockDiagonal (localWeight point)) :=
    physicalShiftBlockSection_stronglyMeasurable support E t R (threshold := threshold) γ retained (M := M)
      width hwidth basis cuts
  have hi (operator : PiLp 2 (PhysicalShiftBlockSpace support) →L[ℂ] PiLp 2 (PhysicalShiftBlockSpace support))
      (hs : IsSelfAdjoint operator) :=
    integrable_pairedFinitePencilCount law inclusive (isometricCompression (pairedBlockSectionInclusion basis cuts) operator)
      (pairedBlockSection_compress_isSelfAdjoint basis cuts operator hs) level hm hw
  exact ((hi left hleft).sub (hi right hright)).abs

theorem integrable_physicalShiftBlockCompactLoss_le_of_finite [∀ row, Countable (indices row)]
    (ht : 0<threshold) (hγ : |γ| * (1+4/threshold)≤1/2) (hM : 2≤M)
    (hwidth : ∀ coord,0≤width coord) (law : Measure (Ambient d)) [IsFiniteMeasure law]
    (hlegal : ∀ᵐ point ∂law, point ∈ allowedFrequencyShifts width) (inclusive : Bool)
    (left right : PiLp 2 (PhysicalShiftBlockSpace support) →L[ℂ] PiLp 2 (PhysicalShiftBlockSpace support))
    (hlself : IsSelfAdjoint left) (hrself : IsSelfAdjoint right)
    (hltrace : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry left row col)<⊤)
    (hrtrace : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry right row col)<⊤)
    {level bound : ℝ} (hl : 0<level) (hb : 0≤bound)
    (hfinite : ∀ (cuts : ∀ row, Finset (indices row)) (testLevel : ℝ), testLevel∈Icc (level/2) (2*level) →
      (∫ point, physicalShiftBlockFiniteLoss support basis E t R threshold γ retained M width inclusive cuts
        left right hlself hrself testLevel point ∂law) ≤ bound) :
    let weight := physicalShiftFullBlockWeight support E t R ht γ hγ retained hM width hwidth
    let loss := fun point => |(pairedCompactCountAbove inclusive (pairedWeightedOperator (weight point) left) level:ℝ) -
      pairedCompactCountAbove inclusive (pairedWeightedOperator (weight point) right) level|
    Integrable loss law ∧ (∫ point, loss point ∂law) ≤ bound := by
  intro weight loss
  let localWeight (cuts : ∀ row, Finset (indices row)) (point : Ambient d) (row : label) :=
    physicalShiftSection (pairedBasisInclusion (basis row) (cuts row)) E t R threshold γ retained M width point
  let finiteWeight := fun cuts point => pairedFiniteBlockDiagonal (localWeight cuts point)
  let hself (cuts : ∀ row, Finset (indices row)) (point : Ambient d) : IsSelfAdjoint (finiteWeight cuts point) :=
    pairedFiniteBlockDiagonal_isSelfAdjoint (localWeight cuts point) (fun row =>
      physicalShiftSection_isSelfAdjoint (pairedBasisInclusion (basis row) (cuts row)) E t R threshold γ retained M width point)
  refine integrable_pairedBlockCompactLoss_le_of_finite_sections basis law inclusive left right hlself hrself
    hltrace hrtrace weight (weightBound := 6*Real.exp 8) (by positivity)
    (physicalShiftFullBlockWeight_positive_injective support E t R ht γ hγ retained hM width hwidth)
    (physicalShiftFullBlockWeight_norm_le support E t R ht γ hγ retained hM width hwidth)
    finiteWeight hself
    (fun cuts => physicalShiftBlockSection_stronglyMeasurable support E t R (threshold := threshold) γ
      retained (M := M) width hwidth basis cuts) ?_ hl hb hfinite
  intro cuts
  exact (by
    filter_upwards [hlegal] with point hpoint
    exact physicalShiftFullBlockWeight_compress support E t R ht γ hγ retained hM width hwidth basis cuts point hpoint)

end Physical
end HighDimPolya

end
end

/-! ## Physical Shift Parameter Measurable -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory InnerProductSpace
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

theorem physicalShiftSymbol_param_measurable {d K : ℕ} {X : Type*} [MeasurableSpace X]
    (E t R threshold : ℝ) (retained : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ) (hw : ∀ coord,0≤width coord)
    (gamma : X→ℝ) (shift : X→Ambient d) (hgamma : Measurable gamma) (hshift : Measurable shift) :
    Measurable (fun p : X × Ambient d => physicalShiftSymbol E t R threshold
      (gamma p.1) retained M width (shift p.1) p.2) := by
  let B := fun p : X × Ambient d =>
    (⟨gradientLiftWeight R retained p.2,gradientLiftWeight_pos _ _ _⟩ : {b : ℝ // 0<b})
  let radius := fun p : X × Ambient d => ‖p.2+shift p.1‖^2-E
  let q := fun p : X × Ambient d => liftedTrialSymbol E t R retained (shift p.1) p.2
  let gamma' := fun p : X × Ambient d => gamma p.1
  have hB : Measurable (fun p => (B p).val) :=
    (continuous_gradientLiftWeight R retained).measurable.comp measurable_snd
  have hγ : Measurable gamma' := hgamma.comp measurable_fst
  have hsum : Measurable (fun p : X × Ambient d => p.2+shift p.1) :=
    measurable_snd.add (hshift.comp measurable_fst)
  have hradius : Measurable radius := (hsum.norm.pow_const 2).sub measurable_const
  have hq : Measurable q := measurable_liftedProfile t B radius hB hradius
  have hΓ := (continuous_sourceShiftMajorant E t R retained M width hw).measurable.comp
    (measurable_snd : Measurable (fun p : X × Ambient d => p.2))
  have hc : Measurable (fun p => realCorrectedProfile threshold (B p) (gamma' p) (q p)) := by
    unfold realCorrectedProfile realRationalCorrection
    fun_prop
  exact Complex.continuous_ofReal.measurable.comp (hc.div hΓ)

theorem physicalShiftSection_param_stronglyMeasurable {d K : ℕ} {X : Type*} [MeasurableSpace X]
    {support : Set (Ambient d)} {work : Type*}
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (E t R threshold : ℝ) (retained : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ) (hw : ∀ coord,0≤width coord)
    (gamma : X→ℝ) (shift : X→Ambient d) (hgamma : Measurable gamma) (hshift : Measurable shift) :
    StronglyMeasurable (fun point => physicalShiftSection V E t R threshold (gamma point) retained M width (shift point)) := by
  let b := stdOrthonormalBasis ℂ work
  have hsymbol := physicalShiftSymbol_param_measurable E t R threshold retained M width hw gamma shift hgamma hshift
  have hv (idx : Fin (Module.finrank ℂ work)) : Measurable (fun p : X × Ambient d => V (b idx) p.2) :=
    (Lp.stronglyMeasurable (V (b idx))).measurable.comp measurable_snd
  have hentry (row col : Fin (Module.finrank ℂ work)) :
      Measurable (fun point => physicalShiftSectionEntry V E t R threshold (gamma point) retained M width
        (shift point) row col) := by
    have h := (Complex.continuous_conj.measurable.comp (hv row)).mul (hsymbol.mul (hv col))
    exact (h.stronglyMeasurable.integral_prod_right' (ν := (angularFrequencyMeasure d).restrict support)).measurable
  change StronglyMeasurable (fun point => ∑ row,∑ col,
    physicalShiftSectionEntry V E t R threshold (gamma point) retained M width (shift point) row col •
      rankOne ℂ (b row) (b col))
  exact Finset.stronglyMeasurable_fun_sum _ fun row _ => Finset.stronglyMeasurable_fun_sum _ fun col _ =>
    (hentry row col).stronglyMeasurable.smul stronglyMeasurable_const

end HighDimPolya

end
end

/-! ## Physical Center Affine Path -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set Filter InnerProductSpace
open scoped Classical Complex ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000

def physicalCenterAuxiliaryStrip : Set ℂ := {z | |z.re|<1 ∧ |z.im|<1}

theorem physicalCenterAuxiliaryStrip_isOpen : IsOpen physicalCenterAuxiliaryStrip :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem physicalCenterAuxiliaryStrip_rectangle :
    Icc (-(3/4):ℝ) (3/4) ×ℂ Icc 0 (1/2) ⊆ physicalCenterAuxiliaryStrip := by
  intro point hp
  exact ⟨(abs_le.mpr hp.1).trans_lt (by norm_num),
    by rw [abs_of_nonneg hp.2.1]; exact hp.2.2.trans_lt (by norm_num)⟩

private theorem physicalCenterGamma_im (d : ℕ) (sign : Bool) (z : ℂ) :
    (centralGamma d (primaryLabelSign sign) z).im = -z.im/(d:ℝ) := by
  unfold centralGamma
  rw [Complex.sub_im,Complex.ofReal_im,← Complex.ofReal_natCast,Complex.div_ofReal_im,zero_sub,neg_div]

theorem physicalCenterGamma_norm_le_half {d : ℕ} (hd : 8≤d) (sign : Bool) {z : ℂ}
    (hz : z∈physicalCenterAuxiliaryStrip) :
    ‖centralGamma d (primaryLabelSign sign) z‖ ≤ 1/2 := by
  have hd' : (8:ℝ)≤d := by exact_mod_cast hd
  have hpos : 0<(d:ℝ) := by linarith only [hd']
  have hsign : |primaryLabelSign sign|=1 := by cases sign <;> simp [primaryLabelSign]
  have hnorm : ‖z‖≤2 := (Complex.norm_le_abs_re_add_abs_im _).trans
    (by linarith only [hz.1,hz.2])
  have hconstant : ‖((primaryLabelSign sign*3/(2*(d:ℝ)):ℝ):ℂ)‖=3/(2*(d:ℝ)) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,hsign,abs_of_nonneg (by norm_num : (0:ℝ)≤3),
      one_mul,abs_of_pos (by positivity : 0<2*(d:ℝ))]
  unfold centralGamma
  calc
    _ ≤ ‖((primaryLabelSign sign*3/(2*(d:ℝ)):ℝ):ℂ)‖+‖z/(d:ℂ)‖ := norm_sub_le _ _
    _ ≤ 3/(2*(d:ℝ))+2/(d:ℝ) := by
      rw [hconstant,norm_div,← Complex.ofReal_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hnorm hpos.le)
    _ = 7/(2*(d:ℝ)) := by ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by linarith only [hd'])

def physicalCenterAffineSymbol {d : ℕ} (sign : Bool) (profile correction majorant : Ambient d → ℝ)
    (z : ℂ) (ξ : Ambient d) : ℂ :=
  ((profile ξ:ℂ)+centralGamma d (primaryLabelSign sign) z*(correction ξ:ℂ))/(majorant ξ:ℂ)

theorem physicalCenterAffine_holomorphicPath {d : ℕ} (hd : 8≤d) (sign : Bool)
    {support : Set (Ambient d)} (hs : MeasurableSet support)
    (profile correction majorant : Ambient d → ℝ) (hq : Measurable profile)
    (hp : Measurable correction) (hΓ : Measurable majorant)
    {margin : ℝ} (hm : 0 < margin)
    (hdata : ∀ ξ∈support, 0 < profile ξ ∧ profile ξ ≤ majorant ξ ∧ (profile ξ)^2 ≤ majorant ξ ∧
      margin ≤ correction ξ ∧ correction ξ ≤ profile ξ) :
    Nonempty (SupportedDirectionalMultiplierPath support
      (physicalCenterAffineSymbol sign profile correction majorant) physicalCenterAuxiliaryStrip
      true (margin/(4*(d:ℝ)))) := by
  let f := physicalCenterAffineSymbol sign profile correction majorant
  let μ := (angularFrequencyMeasure d).restrict support
  let slope := fun (_ : ℂ) ξ => (-(d:ℂ)⁻¹)*(correction ξ:ℂ)/(majorant ξ:ℂ)
  have hd' : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hnorm (z : ℂ) (hz : z∈physicalCenterAuxiliaryStrip) (ξ : Ambient d) (hξ : ξ∈support) :
      ‖f z ξ‖ ≤ 2*profile ξ/majorant ξ := by
    obtain ⟨hq0,hqΓ,_,hp0,hpq⟩ := hdata ξ hξ
    have hΓ0 : 0 < majorant ξ := hq0.trans_le hqΓ
    have hγ := physicalCenterGamma_norm_le_half hd sign hz
    change ‖((profile ξ:ℂ)+centralGamma d (primaryLabelSign sign) z*(correction ξ:ℂ))/(majorant ξ:ℂ)‖≤_
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΓ0]
    apply div_le_div_of_nonneg_right _ hΓ0.le
    calc
      _ ≤ ‖(profile ξ:ℂ)‖+‖centralGamma d (primaryLabelSign sign) z*(correction ξ:ℂ)‖ := norm_add_le _ _
      _ = profile ξ+‖centralGamma d (primaryLabelSign sign) z‖*correction ξ := by
        rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_pos hq0,abs_of_pos (hm.trans_le hp0)]
      _ ≤ profile ξ+(1/2)*profile ξ := add_le_add le_rfl
        (mul_le_mul hγ hpq (hm.trans_le hp0).le (by norm_num))
      _ ≤ _ := by linarith only [hq0]
  have hnorm2 (z : ℂ) (hz : z∈physicalCenterAuxiliaryStrip) (ξ : Ambient d) (hξ : ξ∈support) :
      ‖f z ξ‖ ≤ 2 := by
    obtain ⟨hq0,hqΓ,_,_,_⟩ := hdata ξ hξ
    exact (hnorm z hz ξ hξ).trans ((div_le_iff₀ (hq0.trans_le hqΓ)).2
      (mul_le_mul_of_nonneg_left hqΓ (by norm_num)))
  have hqMeas := Complex.continuous_ofReal.measurable.comp hq
  have hpMeas := Complex.continuous_ofReal.measurable.comp hp
  have hΓMeas := Complex.continuous_ofReal.measurable.comp hΓ
  have hfMeas (z : ℂ) : Measurable (f z) := (hqMeas.add (measurable_const.mul hpMeas)).div hΓMeas
  have hslopeMeas (z : ℂ) : Measurable (slope z) := (measurable_const.mul hpMeas).div hΓMeas
  have hderiv (z : ℂ) (_ : z∈physicalCenterAuxiliaryStrip) (ξ : Ambient d) (_ : ξ∈support) :
      HasDerivAt (fun point => f point ξ) (slope z ξ) z := by
    have hγ : HasDerivAt (centralGamma d (primaryLabelSign sign)) (-(d:ℂ)⁻¹) z := by
      let offset : ℂ := ((primaryLabelSign sign*3/(2*(d:ℝ)):ℝ):ℂ)
      have he : ((fun _ : ℂ => offset)-(fun point => point/(d:ℂ))) =
          centralGamma d (primaryLabelSign sign) := rfl
      have hh : HasDerivAt ((fun _ : ℂ => offset)-(fun point => point/(d:ℂ))) (0-1/(d:ℂ)) z :=
        (hasDerivAt_const z offset).sub ((hasDerivAt_id z).div_const (d:ℂ))
      simpa only [he,zero_sub,one_div] using hh
    simpa only [f,physicalCenterAffineSymbol,slope,Pi.add_apply,zero_add] using
      ((hasDerivAt_const z (profile ξ:ℂ)).add (hγ.mul_const (correction ξ:ℂ))).div_const (majorant ξ:ℂ)
  have hzero : (0:ℂ)∈physicalCenterAuxiliaryStrip := by simp [physicalCenterAuxiliaryStrip]
  obtain ⟨Q,hhol,hvalue⟩ := complex_lp_top_holomorphic_restrict (angularFrequencyMeasure d)
    hs physicalCenterAuxiliaryStrip_isOpen 0 hzero f slope hfMeas hslopeMeas hderiv (by norm_num) hnorm2
  refine ⟨⟨Q,fun z hz => (hvalue z hz).1,?_,?_,?_,?_⟩⟩
  · intro z hz
    exact (boundedMultiplierComplexMap μ).differentiableAt.comp_differentiableWithinAt z (hhol z hz)
  · intro z hz
    have hnormW : ‖boundedMultiplier μ (Q z)‖≤2 := by
      apply boundedMultiplier_norm_le μ (Q z) (by norm_num)
      filter_upwards [ae_restrict_mem hs,(hvalue z hz).1] with ξ hξ hQ
      rw [hQ]
      exact hnorm2 z hz ξ hξ
    exact hnormW.trans (by linarith only [Real.add_one_le_exp (8:ℝ)])
  · intro z hz hreal
    apply boundedMultiplier_positive_injective
    filter_upwards [ae_restrict_mem hs,(hvalue z hz).1] with ξ hξ hQ
    obtain ⟨hq0,hqΓ,_,hp0,hpq⟩ := hdata ξ hξ
    have hg : centralGamma d (primaryLabelSign sign) z =
        ((centralGamma d (primaryLabelSign sign) z).re:ℂ) := by
      apply Complex.ext
      · simp
      · rw [physicalCenterGamma_im,hreal,neg_zero,zero_div,Complex.ofReal_im]
    have hγre : -(1/2:ℝ)≤(centralGamma d (primaryLabelSign sign) z).re := by
      have h := (Complex.abs_re_le_norm _).trans (physicalCenterGamma_norm_le_half hd sign hz)
      exact (abs_le.mp h).1
    refine ⟨(profile ξ+(centralGamma d (primaryLabelSign sign) z).re*correction ξ)/majorant ξ,?_,?_⟩
    · apply div_pos _ (hq0.trans_le hqΓ)
      have he := mul_le_mul_of_nonneg_right hγre (hm.trans_le hp0).le
      linarith only [hq0,hpq,he]
    · rw [hQ]
      change ((profile ξ:ℂ)+centralGamma d (primaryLabelSign sign) z*(correction ξ:ℂ))/(majorant ξ:ℂ) = _
      rw [hg]
      push_cast
      rfl
  · intro z hz hu
    have him (ξ : Ambient d) :
        -(f z ξ).im = z.im*correction ξ/((d:ℝ)*majorant ξ) := by
      dsimp only [f,physicalCenterAffineSymbol]
      rw [Complex.div_ofReal_im,Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_im,
        Complex.ofReal_im,mul_zero,zero_add,Complex.ofReal_re,physicalCenterGamma_im]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    apply boundedMultiplier_signed_sector μ (Q z) (primaryLabelSign true) (margin/(4*(d:ℝ))*z.im)
    · filter_upwards [ae_restrict_mem hs,(hvalue z hz).1] with ξ hξ hQ
      obtain ⟨hq0,hqΓ,hq2,hp0,_⟩ := hdata ξ hξ
      have hΓ0 := hq0.trans_le hqΓ
      have hsquared : ‖f z ξ‖^2 ≤ 4/majorant ξ := by
        calc
          _ ≤ (2*profile ξ/majorant ξ)^2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm z hz ξ hξ) 2
          _ = 4*(profile ξ)^2/(majorant ξ)^2 := by ring
          _ ≤ 4*majorant ξ/(majorant ξ)^2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq2 (by norm_num)) (sq_nonneg _)
          _ = _ := by field_simp [hΓ0.ne']
      rw [hQ,show primaryLabelSign true=1 from rfl,neg_mul,one_mul,him]
      calc
        _ ≤ margin/(4*(d:ℝ))*z.im*(4/majorant ξ) :=
          mul_le_mul_of_nonneg_left hsquared (by positivity)
        _ = z.im*margin/((d:ℝ)*majorant ξ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp0 hu.le) (by positivity)
    · filter_upwards [ae_restrict_mem hs,(hvalue z hz).1] with ξ hξ hQ
      obtain ⟨hq0,hqΓ,_,hp0,_⟩ := hdata ξ hξ
      rw [hQ,show primaryLabelSign true=1 from rfl,neg_mul,one_mul,him]
      exact div_pos (mul_pos hu (hm.trans_le hp0)) (mul_pos hd' (hq0.trans_le hqΓ))

end HighDimPolya

end
end

/-! ## Physical Center Weight Path -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7300000

def physicalCenterShiftSymbol {d K : ℕ} (E t R threshold : ℝ) (retained : Fin K → Fin d)
    (M : ℕ) (width : Fin d → ℝ) (r : Ambient d) (sign : Bool) (z : ℂ) (ξ : Ambient d) : ℂ :=
  let q := liftedTrialSymbol E t R retained r ξ
  let B := ⟨gradientLiftWeight R retained ξ,gradientLiftWeight_pos R retained ξ⟩
  correctedProfile threshold B (centralGamma d (primaryLabelSign sign) z) (q:ℂ) /
    (sourceShiftMajorant E t R retained M width ξ:ℂ)

def physicalCenterRealGamma (d : ℕ) (sign : Bool) (x : ℝ) : ℝ :=
  primaryLabelSign sign*3/(2*(d:ℝ))-x/(d:ℝ)

theorem physicalCenterShiftSymbol_real {d K : ℕ} (E t R threshold : ℝ) (retained : Fin K → Fin d)
    (M : ℕ) (width : Fin d → ℝ) (r : Ambient d) (sign : Bool) (x : ℝ) (ξ : Ambient d) :
    physicalCenterShiftSymbol E t R threshold retained M width r sign (x:ℂ) ξ =
      physicalShiftSymbol E t R threshold (physicalCenterRealGamma d sign x) retained M width r ξ := by
  unfold physicalCenterShiftSymbol physicalShiftSymbol
  have hg : centralGamma d (primaryLabelSign sign) (x:ℂ) = ((physicalCenterRealGamma d sign x:ℝ):ℂ) := by
    unfold centralGamma physicalCenterRealGamma
    push_cast
    rfl
  dsimp only
  rw [hg,correctedProfile_ofReal,Complex.ofReal_div]

theorem physicalCenterShift_holomorphicPath {d K : ℕ} (hd : 8 ≤ d) {support : Set (Ambient d)}
    (hs : MeasurableSet support) (E t R : ℝ) {threshold : ℝ} (ht : 0<threshold)
    (retained : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
    (width : Fin d → ℝ) (hw : ∀ coord,0≤width coord) (r : Ambient d)
    (hr : r∈allowedFrequencyShifts width) (sign : Bool)
    (hcenter : ∀ ξ∈support, 1≤liftedTrialSymbol E t R retained r ξ ∧
      2*threshold≤liftedTrialSymbol E t R retained r ξ ∧ gradientLiftWeight R retained ξ≤1) :
    Nonempty (SupportedDirectionalMultiplierPath support
      (physicalCenterShiftSymbol E t R threshold retained M width r sign) physicalCenterAuxiliaryStrip
      true (1/(144*(d:ℝ)))) := by
  let q := liftedTrialSymbol E t R retained r
  let B := gradientLiftWeight R retained
  let p := fun ξ => realRationalCorrection threshold (q ξ)/(1+B ξ)
  let Γ := sourceShiftMajorant E t R retained M width
  have hq : Measurable q := measurable_liftedTrialSymbol E t R retained r
  have hB : Measurable B := (continuous_gradientLiftWeight R retained).measurable
  have hp : Measurable p := by
    dsimp only [p,realRationalCorrection]
    fun_prop
  have hΓ : Measurable Γ := (continuous_sourceShiftMajorant E t R retained M width hw).measurable
  have hdata (ξ : Ambient d) (hξ : ξ∈support) :
      0<q ξ ∧ q ξ≤Γ ξ ∧ (q ξ)^2≤Γ ξ ∧ 1/36≤p ξ ∧ p ξ≤q ξ := by
    obtain ⟨hql,hqThreshold,hB1⟩ := hcenter ξ hξ
    have hq0 : 0<q ξ := liftedTrialSymbol_pos _ _ _ _ _ _
    have hB0 : 0<B ξ := gradientLiftWeight_pos _ _ _
    have hsum : (1+B ξ)*(q ξ+(q ξ)^2)≤Γ ξ :=
      (sourceShiftMajorant_first_last E t R retained (m := 2) (by decide) width hw ξ r hr).trans
        (sourceShiftMajorant_mono_degree E t R retained hM width hw ξ)
    have hsum' : q ξ+(q ξ)^2≤Γ ξ :=
      (le_mul_of_one_le_left (by positivity) (by linarith only [hB0])).trans hsum
    refine ⟨hq0,(le_add_of_nonneg_right (sq_nonneg _)).trans hsum',
      (le_add_of_nonneg_left hq0.le).trans hsum',?_,?_⟩
    · apply (le_div_iff₀ (show 0<1+B ξ by positivity)).2
      have hlarge := realRationalCorrection_large_lower ht hql hqThreshold
      linarith only [hB1,hlarge]
    · exact (div_le_self (realRationalCorrection_nonneg hq0.le) (by linarith only [hB0])).trans
        ((realRationalCorrection_le ht hq0.le).trans (min_le_right _ _))
  have hpath := physicalCenterAffine_holomorphicPath hd sign hs q p Γ hq hp hΓ
    (margin := 1/36) (by norm_num) hdata
  have hsymbol : physicalCenterAffineSymbol sign q p Γ =
      physicalCenterShiftSymbol E t R threshold retained M width r sign := by
    funext z ξ
    unfold physicalCenterAffineSymbol physicalCenterShiftSymbol
    dsimp only [q,p,B,Γ,correctedProfile]
    rw [rationalCorrection_ofReal]
    push_cast
    ring
  have he : (1/36:ℝ)/(4*(d:ℝ))=1/(144*(d:ℝ)) := by ring
  simpa only [hsymbol,he] using hpath

theorem SupportedDirectionalMultiplierPath.sectionOperator_eq_physicalCenterShift {d K : ℕ}
    {support : Set (Ambient d)} {E t R threshold : ℝ} {retained : Fin K → Fin d}
    {M : ℕ} {width : Fin d → ℝ} {r : Ambient d} {sign : Bool} {rate : ℝ}
    (path : SupportedDirectionalMultiplierPath support
      (physicalCenterShiftSymbol E t R threshold retained M width r sign) physicalCenterAuxiliaryStrip true rate)
    {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support)) {x : ℝ}
    (hx : (x:ℂ)∈physicalCenterAuxiliaryStrip) :
    path.sectionOperator V (x:ℂ) = physicalShiftSection V E t R threshold (physicalCenterRealGamma d sign x)
      retained M width r := by
  apply (physicalShiftSection_eq_compression V E t R threshold (physicalCenterRealGamma d sign x)
    retained M width r (path.symbol (x:ℂ)) ?_).symm
  filter_upwards [path.agrees (x:ℂ) hx] with ξ hξ
  exact hξ.trans (physicalCenterShiftSymbol_real E t R threshold retained M width r sign x ξ)

end HighDimPolya

end
end

/-! ## Physical Param Block Compact Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

def physicalParamFullBlockWeight {d K : ℕ} {label : Type*} [Fintype label]
    (support : label → Set (Ambient d)) (E t R : ℝ) {threshold : ℝ} (ht : 0<threshold)
    (retained : Fin K → Fin d) {M : ℕ} (hM : 2≤M) (width : Fin d → ℝ) (hw : ∀ coord,0≤width coord)
    (gamma : ℝ) (shift : Ambient d) :=
  if hg : |gamma| * (1+4/threshold)≤1/2 then
    physicalShiftFullBlockWeight support E t R ht gamma hg retained hM width hw shift
  else
    physicalShiftFullBlockWeight support E t R ht 0 (by norm_num) retained hM width hw shift

theorem integrable_physicalParamBlockCompactLoss_le_of_finite
    {d K : ℕ} {label : Type*} [Fintype label] {indices : label → Type*} [∀ row, Countable (indices row)]
    {X : Type*} [MeasurableSpace X] (law : Measure X) [IsFiniteMeasure law]
    (support : label → Set (Ambient d))
    (basis : ∀ row, HilbertBasis (indices row) ℂ (PhysicalShiftBlockSpace support row))
    (E t R : ℝ) {threshold : ℝ} (ht : 0<threshold) (retained : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
    (width : Fin d → ℝ) (hw : ∀ coord,0≤width coord)
    (gamma : X→ℝ) (shift : X→Ambient d) (hgammaMeas : Measurable gamma) (hshiftMeas : Measurable shift)
    (hgamma : ∀ᵐ point ∂law, |gamma point| * (1+4/threshold)≤1/2)
    (hshift : ∀ᵐ point ∂law, shift point∈allowedFrequencyShifts width)
    (inclusive : Bool)
    (left right : PiLp 2 (PhysicalShiftBlockSpace support) →L[ℂ] PiLp 2 (PhysicalShiftBlockSpace support))
    (hlself : IsSelfAdjoint left) (hrself : IsSelfAdjoint right)
    (hltrace : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry left row col)<⊤)
    (hrtrace : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry right row col)<⊤)
    {level bound : ℝ} (hl : 0<level) (hb : 0≤bound)
    (hfinite : ∀ (cuts : ∀ row, Finset (indices row)) testLevel, testLevel∈Icc (level/2) (2*level) →
      (∫ point, physicalShiftBlockFiniteLoss support basis E t R threshold (gamma point) retained M width
        inclusive cuts left right hlself hrself testLevel (shift point) ∂law)≤bound) :
    let weight := fun point => physicalParamFullBlockWeight support E t R ht retained hM width hw (gamma point) (shift point)
    let loss := fun point => |(pairedCompactCountAbove inclusive (pairedWeightedOperator (weight point) left) level:ℝ) -
      pairedCompactCountAbove inclusive (pairedWeightedOperator (weight point) right) level|
    Integrable loss law ∧ (∫ point, loss point ∂law)≤bound := by
  intro weight loss
  let localWeight (cuts : ∀ row, Finset (indices row)) (point : X) (row : label) :=
    physicalShiftSection (pairedBasisInclusion (basis row) (cuts row)) E t R threshold (gamma point)
      retained M width (shift point)
  let finiteWeight := fun cuts point => pairedFiniteBlockDiagonal (localWeight cuts point)
  let hself (cuts : ∀ row, Finset (indices row)) (point : X) : IsSelfAdjoint (finiteWeight cuts point) :=
    pairedFiniteBlockDiagonal_isSelfAdjoint (localWeight cuts point) (fun row =>
      physicalShiftSection_isSelfAdjoint (pairedBasisInclusion (basis row) (cuts row))
        E t R threshold (gamma point) retained M width (shift point))
  have hmeas (cuts : ∀ row, Finset (indices row)) : StronglyMeasurable (finiteWeight cuts) := by
    apply pairedFiniteBlockDiagonal_stronglyMeasurable
    intro row
    exact physicalShiftSection_param_stronglyMeasurable (pairedBasisInclusion (basis row) (cuts row))
      E t R threshold retained M width hw gamma shift hgammaMeas hshiftMeas
  have hpos (point : X) : (weight point).IsPositive ∧ Function.Injective (weight point) := by
    dsimp only [weight,physicalParamFullBlockWeight]
    split <;> exact physicalShiftFullBlockWeight_positive_injective support E t R ht _ _ retained hM width hw (shift point)
  have hnorm (point : X) : ‖weight point‖≤6*Real.exp 8 := by
    dsimp only [weight,physicalParamFullBlockWeight]
    split <;> exact physicalShiftFullBlockWeight_norm_le support E t R ht _ _ retained hM width hw (shift point)
  have hmatch (cuts : ∀ row, Finset (indices row)) :
      (fun point => isometricCompression (pairedBlockSectionInclusion basis cuts) (weight point))
        =ᵐ[law] finiteWeight cuts := by
    filter_upwards [hgamma,hshift] with point hg hr
    dsimp only [weight,physicalParamFullBlockWeight]
    rw [dite_eq_left hg]
    exact physicalShiftFullBlockWeight_compress support E t R ht (gamma point) hg retained hM width hw
      basis cuts (shift point) hr
  exact integrable_pairedBlockCompactLoss_le_of_finite_sections basis law inclusive left right hlself hrself
    hltrace hrtrace weight (by positivity : 0≤6*Real.exp 8) hpos hnorm finiteWeight hself hmeas hmatch hl hb hfinite

theorem ae_physicalCenterProduct_parameters {d : ℕ} (hd : 0<d) {lower threshold : ℝ}
    (hl : 0<lower) (hlt : lower≤threshold) (hdim : 4*(1+4/lower)≤(d:ℝ))
    (width : Fin d → ℝ) (hw : ∀ coord,0<width coord) (sign : Bool) :
    ∀ᵐ p : Ambient d × ℝ ∂(pairedCoordinateIndependentLaw width).prod (pairedCoordinateLaw 1),
      |physicalCenterRealGamma d sign p.2| * (1+4/threshold)≤1/2 ∧
        p.1∈allowedFrequencyShifts width := by
  let μ := pairedCoordinateIndependentLaw width
  let ν := pairedCoordinateLaw 1
  let : IsProbabilityMeasure μ := pairedCoordinateIndependentLaw_isProbability width hw
  let : IsProbabilityMeasure ν := pairedCoordinateLaw_isProbability (by norm_num : (0:ℝ)<1)
  have hX : ∀ᵐ x ∂ν, |x|≤1/2 := by
    apply (ae_withDensity_iff (pairedCoordinateDensity_contDiff 1).continuous.measurable.ennreal_ofReal).2
    filter_upwards with x hx
    exact (pairedCoordinateDensity_support (by norm_num : (0:ℝ)<1)
      (fun he => hx (by rw [he,ENNReal.ofReal_zero]))).le
  have hR := ae_pairedCoordinateIndependentLaw_allowed width hw
  have hfirst := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hR
  have hsecond := (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hX
  filter_upwards [hfirst,hsecond] with p hp hx
  refine ⟨correctedProfile_smallness_of_dimension hl hlt hd hdim ?_,hp⟩
  have he : (centralGamma d (primaryLabelSign sign) (p.2:ℂ)).re=physicalCenterRealGamma d sign p.2 := by
    unfold centralGamma physicalCenterRealGamma
    rw [Complex.sub_re,Complex.ofReal_re,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.ofReal_re]
  rw [← he]
  exact centralGamma_real_bound hd (primaryLabelSign_cases sign) hx

end HighDimPolya

end
end
