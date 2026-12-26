/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pencil.Determinant
import Mathlib.Tactic

/-! # Orthogonal sections and bent logarithms -/

/-! ## Domain orthogonal sections of the original quantum operator

The matrices are the coefficients of E A E in a finite subset of
the domain Hilbert basis. Unlike a truncation of a frequency HS
factor, this construction preserves the imaginary quadratic form.
Characteristic-root multiplicities are retained in the logarithm.
No infinite-dimensional boundary count is asserted.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false

variable {H ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance orthogonalSectionsDecidableEq : DecidableEq ι := Classical.decEq ι

def finiteBasisSynthesis (b : HilbertBasis ι ℂ H) (F : Finset ι) :
    (F → ℂ) →ₗ[ℂ] H where
  toFun v := ∑ i : F, v i • b i
  map_add' v w := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z v := by
    simp only [Pi.smul_apply,smul_smul,Finset.smul_sum,smul_eq_mul,RingHom.id_apply]

def finiteBasisAnalysis (b : HilbertBasis ι ℂ H) (F : Finset ι) :
    H →ₗ[ℂ] (F → ℂ) :=
  LinearMap.pi (fun i => (innerSL ℂ (b i)).toLinearMap)

def basisFiniteProjection (b : HilbertBasis ι ℂ H) (F : Finset ι) : H →L[ℂ] H :=
  ∑ i ∈ F, (innerSL ℂ (b i)).smulRight (b i)

omit [CompleteSpace H] in
lemma basisFiniteProjection_apply (b : HilbertBasis ι ℂ H) (F : Finset ι) (v : H) :
    basisFiniteProjection b F v = ∑ i ∈ F, ⟪b i,v⟫_ℂ • b i := by
  simp only [basisFiniteProjection,sum_apply,smulRight_apply]
  rfl

omit [CompleteSpace H] in
lemma basisFiniteProjection_linear_factor (b : HilbertBasis ι ℂ H) (F : Finset ι) :
    (basisFiniteProjection b F).toLinearMap =
      (finiteBasisSynthesis b F).comp (finiteBasisAnalysis b F) := by
  apply LinearMap.ext
  intro v
  change basisFiniteProjection b F v = _
  rw [basisFiniteProjection_apply]
  exact (Finset.sum_coe_sort F (fun i => ⟪b i,v⟫_ℂ • b i)).symm

omit [CompleteSpace H] in
lemma finiteBasisAnalysis_synthesis (b : HilbertBasis ι ℂ H) (F : Finset ι)
    (v : F → ℂ) :
    finiteBasisAnalysis b F (finiteBasisSynthesis b F v) = v := by
  funext i
  exact (b.orthonormal.comp (fun i : F => (i:ι)) Subtype.val_injective).inner_right_fintype v i

omit [CompleteSpace H] in
lemma finiteBasisSynthesis_injective (b : HilbertBasis ι ℂ H) (F : Finset ι) :
    Function.Injective (finiteBasisSynthesis b F) :=
  Function.LeftInverse.injective (finiteBasisAnalysis_synthesis b F)

omit [CompleteSpace H] in
lemma basisFiniteProjection_synthesis (b : HilbertBasis ι ℂ H) (F : Finset ι)
    (v : F → ℂ) :
    basisFiniteProjection b F (finiteBasisSynthesis b F v) =
      finiteBasisSynthesis b F v := by
  change (basisFiniteProjection b F).toLinearMap _ = _
  rw [basisFiniteProjection_linear_factor,LinearMap.comp_apply,
    finiteBasisAnalysis_synthesis]

def basisOrthogonalCompression (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (F : Finset ι) : H →L[ℂ] H :=
  (basisFiniteProjection b F).comp (A.comp (basisFiniteProjection b F))

def basisOrthogonalMatrix (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (F : Finset ι) : Matrix F F ℂ :=
  fun i j => ⟪b i,A (b j)⟫_ℂ

omit [CompleteSpace H] in
lemma basisOrthogonalMatrix_linear_factor (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (F : Finset ι) :
    Matrix.mulVecLin (basisOrthogonalMatrix b A F) =
      (finiteBasisAnalysis b F).comp (A.toLinearMap.comp (finiteBasisSynthesis b F)) := by
  apply LinearMap.ext
  intro v
  funext i
  change (Matrix.mulVecLin (basisOrthogonalMatrix b A F) v) i =
    ⟪b i,A (∑ j : F,v j • b j)⟫_ℂ
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    basisOrthogonalMatrix,map_sum,map_smul,inner_sum,inner_smul_right,mul_comm]

omit [CompleteSpace H] in
theorem basisOrthogonalCompression_algebraic_multiplicity
    (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) (F : Finset ι)
    {μ : ℂ} (hμ : μ≠0) :
    Module.finrank ℂ (Module.End.maxGenEigenspace
      (basisOrthogonalCompression b A F).toLinearMap μ) =
      (basisOrthogonalMatrix b A F).charpoly.roots.count μ := by
  let S := finiteBasisSynthesis b F
  let T := (finiteBasisAnalysis b F).comp
    (A.toLinearMap.comp (basisFiniteProjection b F).toLinearMap)
  have hST : (basisOrthogonalCompression b A F).toLinearMap = S.comp T := by
    apply LinearMap.ext
    intro v
    change (basisFiniteProjection b F).toLinearMap (A (basisFiniteProjection b F v)) = _
    rw [basisFiniteProjection_linear_factor]
    rfl
  have hTS : T.comp S = Matrix.mulVecLin (basisOrthogonalMatrix b A F) := by
    rw [basisOrthogonalMatrix_linear_factor]
    apply LinearMap.ext
    intro v
    funext i
    change ⟪b i,A (basisFiniteProjection b F (finiteBasisSynthesis b F v))⟫_ℂ = _
    rw [basisFiniteProjection_synthesis]
    rfl
  rw [Polynomial.count_roots,hST]
  have hm := product_maxGenEigenspace_charpoly S T hμ
  rw [hTS,Matrix.charpoly_mulVecLin] at hm
  exact hm

omit [CompleteSpace H] in
/-- The hypotheses are the imaginary quadratic form and its genuine
zero case. Both are proved from the multiplier below. -/
theorem basisOrthogonalMatrix_root_im_neg
    (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) (F : Finset ι)
    (hn : ∀ v : H,(⟪v,A v⟫_ℂ).im≤0)
    (hz : ∀ v : H,(⟪v,A v⟫_ℂ).im=0 → A v=0)
    {μ : ℂ} (hμ : μ≠0)
    (hr : μ ∈ (basisOrthogonalMatrix b A F).charpoly.roots) :
    μ.im<0 := by
  have heig : Module.End.HasEigenvalue
      (Matrix.mulVecLin (basisOrthogonalMatrix b A F)) μ := by
    -- Use the coordinate basis for the two finite-dimensional instances.
    let : Module.Free ℂ (F → ℂ) := Module.Free.of_basis (Pi.basisFun ℂ F)
    let : Module.Finite ℂ (F → ℂ) := Module.Finite.of_basis (Pi.basisFun ℂ F)
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly
      (Matrix.mulVecLin (basisOrthogonalMatrix b A F)) μ).mpr
    rw [Matrix.charpoly_mulVecLin]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hr
  obtain ⟨f,hf⟩ := heig.exists_hasEigenvector
  let v := finiteBasisSynthesis b F f
  have hc (i : F) : ⟪b i,A v⟫_ℂ = μ*f i := by
    have he := congrFun hf.apply_eq_smul i
    rw [basisOrthogonalMatrix_linear_factor] at he
    exact he
  have hvcoeff (i : F) : ⟪b i,v⟫_ℂ=f i :=
    congrFun (finiteBasisAnalysis_synthesis b F f) i
  have hinner : ⟪v,A v⟫_ℂ=⟪v,μ • v⟫_ℂ := by
    change ⟪∑ i : F,f i • b i,A v⟫_ℂ=⟪∑ i : F,f i • b i,μ • v⟫_ℂ
    simp only [sum_inner,inner_smul_left,inner_smul_right,hc,hvcoeff]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have him : (⟪v,A v⟫_ℂ).im=μ.im*‖v‖^2 := by
    rw [hinner,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change (μ*(‖v‖:ℂ)^2).im=_
    simp only [← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_add]
  by_contra hneg
  have hnon : 0≤μ.im := le_of_not_gt hneg
  have hzero : (⟪v,A v⟫_ℂ).im=0 :=
    le_antisymm (hn v) (by rw [him]; exact mul_nonneg hnon (sq_nonneg _))
  have hAv := hz v hzero
  apply hf.2
  funext i
  have h := hc i
  rw [hAv,inner_zero_right] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hμ

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

def orthogonalQuantumMatrix {l : ℝ} (hl : 0<l) (γ z : ℂ)
    (F : Finset ι) : Matrix F F ℂ :=
  basisOrthogonalMatrix b (D.correctedCompression hs hl γ z) F

def orthogonalQuantumCompression {l : ℝ} (hl : 0<l) (γ z : ℂ)
    (F : Finset ι) : ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  basisOrthogonalCompression b (D.correctedCompression hs hl γ z) F

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem correctedCompression_imaginary_form {l : ℝ} (hl : 0<l)
    (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    (∀ v,(⟪v,D.correctedCompression hs hl (γ:ℂ) z v⟫_ℂ).im≤0) ∧
      (∀ v,(⟪v,D.correctedCompression hs hl (γ:ℂ) z v⟫_ℂ).im=0 →
        D.correctedCompression hs hl (γ:ℂ) z v=0) := by
  let Q := D.correctedLp hl (γ:ℂ) D.base_memLp_top z
  have hsign : ∀ᵐ ξ ∂angularFrequencyMeasure d,Q ξ=0 ∨ (Q ξ).im<0 := by
    filter_upwards [MemLp.coeFn_toLp
      (D.correctedExtension_memLp hl (γ:ℂ) D.base_memLp_top z)] with ξ hξ
    change Q ξ=D.correctedExtension l (γ:ℂ) z ξ at hξ
    rw [hξ,congrFun (D.correctedExtension_eq hz l (γ:ℂ)) ξ]
    exact D.correctedRaw_strict_sign hl γ hγ hz hu ξ
  let U := domainFourierIsometry hs
  let M := boundedMultiplier (angularFrequencyMeasure d) Q
  have he (v) : ⟪v,D.correctedCompression hs hl (γ:ℂ) z v⟫_ℂ =
      ⟪U v,M (U v)⟫_ℂ :=
    isometricCompression_inner U M v v
  constructor
  · intro v
    rw [he]
    exact boundedMultiplier_im_nonpos _ Q hsign (U v)
  · intro v hv
    rw [he] at hv
    have hm := boundedMultiplier_zero_of_im_eq_zero _ Q hsign (U v) hv
    change adjoint U.toContinuousLinearMap (M (U v))=0
    rw [hm,map_zero]

omit [Countable ι] [IsFiniteMeasure (volume.restrict Ω)] in
theorem orthogonalQuantumMatrix_root_im_neg {l : ℝ} (hl : 0<l)
    (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (F : Finset ι) {μ : ℂ} (hμ : μ≠0)
    (hr : μ ∈ (D.orthogonalQuantumMatrix hs b hl (γ:ℂ) z F).charpoly.roots) :
    μ.im<0 := by
  have h := D.correctedCompression_imaginary_form hs hl γ hγ hz hu
  exact basisOrthogonalMatrix_root_im_neg b _ F h.1 h.2 hμ hr

omit [IsFiniteMeasure (volume.restrict Ω)] [Countable ι] in
theorem orthogonalQuantumCompression_algebraic_multiplicity {l : ℝ}
    (hl : 0<l) (γ z : ℂ) (F : Finset ι) {μ : ℂ} (hμ : μ≠0) :
    Module.finrank ℂ (Module.End.maxGenEigenspace
      (D.orthogonalQuantumCompression hs b hl γ z F).toLinearMap μ) =
      (D.orthogonalQuantumMatrix hs b hl γ z F).charpoly.roots.count μ :=
  basisOrthogonalCompression_algebraic_multiplicity b _ F hμ

omit [Countable ι] [IsFiniteMeasure (volume.restrict Ω)] in
/-- The branch is controlled per root, including all repetitions of
the characteristic polynomial and the harmless zero roots. -/
theorem orthogonalQuantumMatrix_root_log_slitPlane {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (F : Finset ι) {μ : ℂ}
    (hr : μ ∈ (D.orthogonalQuantumMatrix hs b hl (γ:ℂ) z F).charpoly.roots) :
    1-(a:ℂ)⁻¹*μ ∈ Complex.slitPlane := by
  by_cases hμ : μ=0
  · simp [hμ,Complex.mem_slitPlane_iff]
  · have hm := D.orthogonalQuantumMatrix_root_im_neg hs b hl γ hγ hz hu F hμ hr
    apply Complex.mem_slitPlane_iff.mpr
    right
    have hi : (1-(a:ℂ)⁻¹*μ).im = -(a⁻¹*μ.im) := by
      simp only [← Complex.ofReal_inv,Complex.sub_im,Complex.one_im,
        Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
        add_zero,zero_sub]
    rw [hi]
    exact ne_of_gt (neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr ha) hm))

omit [Countable ι] [IsFiniteMeasure (volume.restrict Ω)] in
theorem orthogonalQuantumMatrix_log_ray_unit {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (F : Finset ι) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    IsUnit (1-((t:ℂ)*(a:ℂ)⁻¹) •
      D.orthogonalQuantumMatrix hs b hl (γ:ℂ) z F) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [matrix_det_one_sub_smul]
  intro he
  obtain ⟨μ,hμ,he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp he)
  have hs := D.orthogonalQuantumMatrix_root_log_slitPlane hs b hl ha γ hγ hz hu F hμ
  have hw : 1+(-((a:ℂ)⁻¹*μ)) ∈ Complex.slitPlane := by
    simpa only [sub_eq_add_neg] using hs
  have hn := Complex.slitPlane_ne_zero
    (StarConvex.add_smul_mem Complex.starConvex_one_slitPlane hw ht.1 ht.2)
  apply hn
  simpa only [Complex.real_smul,sub_eq_add_neg,mul_neg,mul_assoc] using he

omit [Countable ι] [IsFiniteMeasure (volume.restrict Ω)] in
/-- The orthogonal section, with a proved nonsingular ray,
has the principal roots logarithm with polynomial multiplicities.
This is the finite starting point for the quantum boundary count. -/
theorem orthogonalQuantumMatrix_principalLog_roots_integral {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) (F : Finset ι) :
    (∫ t in (0:ℝ)..1,-(a:ℂ)⁻¹ *
      Matrix.trace ((1-((t:ℂ)*(a:ℂ)⁻¹) •
        D.orthogonalQuantumMatrix hs b hl (γ:ℂ) z F)⁻¹ *
        D.orthogonalQuantumMatrix hs b hl (γ:ℂ) z F)) =
      ((D.orthogonalQuantumMatrix hs b hl (γ:ℂ) z F).charpoly.roots.map
        (fun μ => Complex.log (1-(a:ℂ)⁻¹*μ))).sum :=
  matrix_principalLog_roots_integral _ _ (fun _ ht =>
    D.orthogonalQuantumMatrix_log_ray_unit hs b hl ha γ hγ hz hu F ht)

omit [Countable ι] [IsFiniteMeasure (volume.restrict Ω)] in
theorem orthogonalQuantumMatrix_root_log_im_nonneg {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) (F : Finset ι)
    {μ : ℂ}
    (hr : μ ∈ (D.orthogonalQuantumMatrix hs b hl (γ:ℂ) z F).charpoly.roots) :
    0 ≤ (Complex.log (1-(a:ℂ)⁻¹*μ)).im ∧
      (Complex.log (1-(a:ℂ)⁻¹*μ)).im ≤ Real.pi := by
  rw [Complex.log_im]
  refine ⟨Complex.arg_nonneg_iff.mpr ?_,Complex.arg_le_pi _⟩
  by_cases hμ : μ=0
  · simp [hμ]
  · have hm := D.orthogonalQuantumMatrix_root_im_neg hs b hl γ hγ hz hu F hμ hr
    simp only [← Complex.ofReal_inv,Complex.sub_im,Complex.one_im,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      add_zero,zero_sub]
    exact (neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr ha) hm)).le

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The domain orthogonal logarithmic traces converge to the original

The left HS factor is projected in its range; the right HS factor is
truncated in its domain basis. Their product is exactly E A E.
The principal ray inverse is controlled in the compact path norm.
No spectral convergence or imaginary boundary count is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
local instance orthogonalLogLimitDecidableEq : DecidableEq ι := Classical.decEq ι

omit [CompleteSpace H] in
lemma basisFiniteProjection_basis (b : HilbertBasis ι ℂ H) (F : Finset ι) (i : ι) :
    basisFiniteProjection b F (b i) = if i∈F then b i else 0 := by
  rw [basisFiniteProjection_apply]
  simp only [orthonormal_iff_ite.mp b.orthonormal]
  simp

omit [CompleteSpace H] in
lemma basisFiniteProjection_norm_le (b : HilbertBasis ι ℂ H) (F : Finset ι) :
    ‖basisFiniteProjection b F‖≤1 := by
  apply opNorm_le_bound _ (by norm_num)
  intro v
  let P := basisFiniteProjection b F
  have hc (i : ι) (hi : i∈F) : ⟪b i,P v⟫_ℂ=⟪b i,v⟫_ℂ := by
    change ⟪b i,basisFiniteProjection b F v⟫_ℂ = _
    rw [basisFiniteProjection_apply]
    exact b.orthonormal.inner_right_sum _ hi
  have he : ⟪P v,P v⟫_ℂ=⟪P v,v⟫_ℂ := by
    have hs (w : H) : ⟪P v,w⟫_ℂ =
        ∑ i ∈ F, (starRingEnd ℂ) ⟪b i,v⟫_ℂ * ⟪b i,w⟫_ℂ := by
      change ⟪basisFiniteProjection b F v,w⟫_ℂ = _
      rw [basisFiniteProjection_apply]
      simp only [sum_inner,inner_smul_left]
    rw [hs,hs]
    exact Finset.sum_congr rfl (fun i hi => by rw [hc i hi])
  have hb : ‖P v‖^2≤‖P v‖*‖v‖ := by
    calc
      _ = (⟪P v,P v⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ = (⟪P v,v⟫_ℂ).re := congrArg Complex.re he
      _ ≤ ‖⟪P v,v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖P v‖*‖v‖ := norm_inner_le_norm _ _
  change ‖P v‖≤1*‖v‖
  rw [one_mul]
  nlinarith [norm_nonneg (P v),norm_nonneg v]

omit [CompleteSpace H] in
lemma basisFiniteProjection_tendsto_apply (b : HilbertBasis ι ℂ H) (v : H) :
    Tendsto (fun F : Finset ι => basisFiniteProjection b F v) atTop (𝓝 v) := by
  simpa only [HasSum,SummationFilter.unconditional_filter,
    basisFiniteProjection_apply,b.repr_apply_apply] using b.hasSum_repr v

lemma hsColumnsRightAction_basisFiniteProjection (b : HilbertBasis ι ℂ H)
    (y : ℓ²(ι,G)) (F : Finset ι) :
    hsColumnsRightAction b y (basisFiniteProjection b F)=finiteHSColumns y F := by
  apply lp.ext
  funext i
  rw [hsColumnsRightAction_apply,basisFiniteProjection_basis,finiteHSColumns_apply]
  split_ifs <;> simp only [columnOperator_rectangular_basis,map_zero]

set_option maxHeartbeats 1600000 in
lemma hsColumnsLeftAction_basisFiniteProjection_tendsto
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G) (x : ℓ²(κ,H)) :
    Tendsto (fun F : Finset ι => hsColumnsLeftAction c (basisFiniteProjection b F) x)
      atTop (𝓝 x) := by
  let X (F : Finset ι) := hsColumnsLeftAction c (basisFiniteProjection b F) x
  have hbound (F : Finset ι) (k : κ) : ‖X F k-x k‖≤2*‖x k‖ := by
    have hn := (basisFiniteProjection b F).le_opNorm (x k)
    have hp := basisFiniteProjection_norm_le b F
    have h := norm_sub_le (basisFiniteProjection b F (x k)) (x k)
    dsimp only [X]
    rw [hsColumnsLeftAction_apply]
    nlinarith [norm_nonneg (x k)]
  have hs : Summable (fun k : κ => 4*‖x k‖^2) := by
    have hx := (lp.hasSum_norm (p := 2) (by norm_num) x).summable
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hx.mul_left 4
  have ht : Tendsto (fun F : Finset ι => ∑' k : κ,‖X F k-x k‖^2)
      atTop (𝓝 (0:ℝ)) := by
    have hc (k : κ) : Tendsto (fun F : Finset ι => ‖X F k-x k‖^2)
        atTop (𝓝 (0:ℝ)) := by
      simpa only [X,hsColumnsLeftAction_apply,sub_self,norm_zero,
        zero_pow (by norm_num : (2:ℕ)≠0)] using
        ((basisFiniteProjection_tendsto_apply b (x k)).sub_const (x k)).norm.pow 2
    have hh : ∀ᶠ F : Finset ι in atTop,∀ k : κ,‖‖X F k-x k‖^2‖≤4*‖x k‖^2 := by
      apply Eventually.of_forall
      intro F k
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := pow_le_pow_left₀ (norm_nonneg (X F k-x k)) (hbound F k) 2
      nlinarith
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hs hc hh
  have he (F : Finset ι) : (∑' k : κ,‖X F k-x k‖^2)=‖X F-x‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,FunLike.coe_sub,Pi.sub_apply] using
      (lp.hasSum_norm (p := 2) (by norm_num) (X F-x)).tsum_eq
  simp_rw [he] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),Real.sqrt_zero] using ht.sqrt

lemma basisOrthogonalCompression_HS_factor (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset ι) :
    basisOrthogonalCompression b ((columnOperator c x).comp (columnOperator b y)) F =
      (columnOperator c (hsColumnsLeftAction c (basisFiniteProjection b F) x)).comp
        (columnOperator b (finiteHSColumns y F)) := by
  rw [← hsColumnsRightAction_basisFiniteProjection b y F,
    columnOperator_leftAction,columnOperator_rightAction]
  rfl

lemma basisOrthogonalCompression_HS_tendsto (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) :
    Tendsto (fun F : Finset ι =>
      basisOrthogonalCompression b ((columnOperator c x).comp (columnOperator b y)) F)
      atTop (𝓝 ((columnOperator c x).comp (columnOperator b y))) := by
  simp_rw [basisOrthogonalCompression_HS_factor b c x y]
  have hleft : Tendsto
      (fun F : Finset ι => columnOperator c (hsColumnsLeftAction c (basisFiniteProjection b F) x))
      atTop (𝓝 (columnOperator c x)) :=
    ((columnOperator c).continuous.tendsto x).comp
      (hsColumnsLeftAction_basisFiniteProjection_tendsto b c x)
  have hright : Tendsto (fun F : Finset ι => columnOperator b (finiteHSColumns y F))
      atTop (𝓝 (columnOperator b y)) :=
    ((columnOperator b).continuous.tendsto y).comp (finiteHSColumns_tendsto y)
  exact ((compL ℂ H G H).continuous₂.tendsto
    (columnOperator c x,columnOperator b y)).comp (hleft.prodMk_nhds hright)

lemma principalRayHSRight_norm_le_path (b : HilbertBasis ι ℂ H)
    (y : ℓ²(ι,G)) (A : H →L[ℂ] H) (a : ℝ)
    (hreg : LogRayRegular ((a:ℂ)⁻¹ • A)) :
    ‖principalRayHSRight b y A a‖ ≤
      ‖(a:ℂ)⁻¹‖*‖y‖*‖Ring.inverse (logRayDenominatorPath ((a:ℂ)⁻¹ • A))‖ := by
  have hb (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      ‖principalRayHSRightIntegrand b y A a t‖ ≤
        ‖(a:ℂ)⁻¹‖*‖y‖*‖Ring.inverse (logRayDenominatorPath ((a:ℂ)⁻¹ • A))‖ := by
    have hp : ‖logRayInverse ((a:ℂ)⁻¹ • A) t‖≤
        ‖Ring.inverse (logRayDenominatorPath ((a:ℂ)⁻¹ • A))‖ := by
      have h := (Ring.inverse (logRayDenominatorPath ((a:ℂ)⁻¹ • A))).norm_coe_le_norm
        ⟨t,ht.1.le,ht.2⟩
      simpa only [logRayDenominatorPath_inverse_apply _ hreg] using h
    rw [principalRayHSRightIntegrand,norm_neg,norm_smul]
    exact (mul_le_mul_of_nonneg_left
      ((hsColumnsRightAction_norm_le b y _).trans
        (mul_le_mul_of_nonneg_left hp (norm_nonneg y))) (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm
  simpa only [principalRayHSRight,sub_zero,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 1)
      (by simpa only [uIoc_of_le (by norm_num : (0:ℝ)≤1)] using hb)

lemma principalRayHSRight_sub_columns (b : HilbertBasis ι ℂ H)
    (y w : ℓ²(ι,G)) (A : H →L[ℂ] H) (a : ℝ)
    (hreg : LogRayRegular ((a:ℂ)⁻¹ • A)) :
    principalRayHSRight b y A a-principalRayHSRight b w A a =
      principalRayHSRight b (y-w) A a := by
  rw [principalRayHSRight,principalRayHSRight,← intervalIntegral.integral_sub
    (principalRayHSRightIntegrand_intervalIntegrable b y A a hreg)
    (principalRayHSRightIntegrand_intervalIntegrable b w A a hreg)]
  apply intervalIntegral.integral_congr
  intro t ht
  change -((a:ℂ)⁻¹ • hsColumnsRightMap b y _)-
    -((a:ℂ)⁻¹ • hsColumnsRightMap b w _)=
      -((a:ℂ)⁻¹ • hsColumnsRightMap b (y-w) _)
  rw [map_sub,sub_apply,smul_sub]
  abel

set_option maxHeartbeats 1600000 in
lemma principalRayHSRight_tendsto_with_columns {J : Type*} {L : Filter J}
    (b : HilbertBasis ι ℂ H) (a : ℝ)
    {Y : J → ℓ²(ι,G)} {y : ℓ²(ι,G)}
    {A : J → H →L[ℂ] H} {A₀ : H →L[ℂ] H}
    (hy : Tendsto Y L (𝓝 y)) (hA : Tendsto A L (𝓝 A₀))
    (hreg : LogRayRegular ((a:ℂ)⁻¹ • A₀)) :
    Tendsto (fun j => principalRayHSRight b (Y j) (A j) a)
      L (𝓝 (principalRayHSRight b y A₀ a)) := by
  let B j := ‖(a:ℂ)⁻¹‖*‖Y j-y‖*
    ‖Ring.inverse (logRayDenominatorPath ((a:ℂ)⁻¹ • A j))‖
  have hinv := logRayDenominatorPath_inverse_tendsto (hA.const_smul (a:ℂ)⁻¹) hreg
  have hB : Tendsto B L (𝓝 (0:ℝ)) := by
    simpa only [sub_self,norm_zero,mul_zero,zero_mul] using
      ((hy.sub_const y).norm.const_mul ‖(a:ℂ)⁻¹‖).mul hinv.norm
  have hb : ∀ᶠ j in L,
      ‖principalRayHSRight b (Y j) (A j) a-principalRayHSRight b y (A j) a‖≤B j := by
    filter_upwards [logRayRegular_eventually (hA.const_smul (a:ℂ)⁻¹) hreg] with j hj
    rw [principalRayHSRight_sub_columns b _ _ _ _ hj]
    exact principalRayHSRight_norm_le_path b _ _ _ hj
  have ht : Tendsto (fun j =>
      principalRayHSRight b (Y j) (A j) a-principalRayHSRight b y (A j) a)
      L (𝓝 (0:ℓ²(ι,G))) := squeeze_zero_norm' hb hB
  have h := ht.add (principalRayHSRight_tendsto b y a hA hreg)
  simpa only [sub_add_cancel,zero_add] using h

set_option maxHeartbeats 1600000 in
theorem basisOrthogonalCompression_principalLogTrace_tendsto
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (a : ℝ)
    (hreg : LogRayRegular ((a:ℂ)⁻¹ •
      (columnOperator c x).comp (columnOperator b y))) :
    Tendsto (fun F : Finset ι => ∑' i,⟪b i,principalRayLog
      ((a:ℂ)⁻¹ • basisOrthogonalCompression b
        ((columnOperator c x).comp (columnOperator b y)) F) (b i)⟫_ℂ)
      atTop (𝓝 (∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ •
        (columnOperator c x).comp (columnOperator b y)) (b i)⟫_ℂ)) := by
  let A := (columnOperator c x).comp (columnOperator b y)
  let AF (F : Finset ι) := basisOrthogonalCompression b A F
  let XF (F : Finset ι) := hsColumnsLeftAction c (basisFiniteProjection b F) x
  let YF (F : Finset ι) := finiteHSColumns y F
  have hA : Tendsto AF atTop (𝓝 A) := basisOrthogonalCompression_HS_tendsto b c x y
  have hx : Tendsto XF atTop (𝓝 x) := hsColumnsLeftAction_basisFiniteProjection_tendsto b c x
  have hy := principalRayHSRight_tendsto_with_columns b a (finiteHSColumns_tendsto y) hA hreg
  have ht := (hsRectangularTraceMap b c).continuous₂.tendsto
    (x,principalRayHSRight b y A a) |>.comp (hx.prodMk_nhds hy)
  have he : (fun F : Finset ι => ∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ • AF F) (b i)⟫_ℂ)
      =ᶠ[atTop] (fun F => hsRectangularTrace b c (XF F)
        (principalRayHSRight b (YF F) (AF F) a)) := by
    filter_upwards [logRayRegular_eventually (hA.const_smul (a:ℂ)⁻¹) hreg] with F hF
    exact (principalRayLog_trace_HS_identity b c (XF F) (YF F) (AF F) a
      (basisOrthogonalCompression_HS_factor b c x y F) hF).2
  rw [(principalRayLog_trace_HS_identity b c x y A a rfl hreg).2]
  exact ht.congr' he.symm

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)] [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
theorem orthogonalQuantumPrincipalLogTrace_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryUpperStrip n) :
    Tendsto (fun F : Finset ι => ∑' i,⟪b i,principalRayLog
      ((a:ℂ)⁻¹ • D.orthogonalQuantumCompression hs b hl (γ:ℂ) z F) (b i)⟫_ℂ)
      atTop (𝓝 (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z)) := by
  have hreg : LogRayRegular ((a:ℂ)⁻¹ •
      (columnOperator c (D.fixedTraceLeft b c)).comp
        (columnOperator b (D.fixedTraceRight b hl (γ:ℂ) z))) := by
    rw [← D.correctedCompression_fixed_HS_factor hs b c hl (γ:ℂ)]
    exact logRayRegular_of_positive_resolvent _ ha (fun s hs' =>
      D.correctedCompression_upper_resolvent hs b hl γ hγ hz.1 hz.2
        (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp))
  have h := basisOrthogonalCompression_principalLogTrace_tendsto b c
    (D.fixedTraceLeft b c) (D.fixedTraceRight b hl (γ:ℂ) z) a hreg
  rw [← D.correctedCompression_fixed_HS_factor hs b c hl (γ:ℂ)] at h
  exact h

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Principal roots sums for domain orthogonal sections

Finite column families identify E A E with an already verified
finite HS product. Thus its literal logarithmic trace is the matrix
roots sum, and the roots sums converge to the original quantum trace.
This controls the branch sign; no real-axis boundary count is claimed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false

variable {H ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance orthogonalRootsLimitDecidableEq : DecidableEq ι := Classical.decEq ι

def finiteBasisColumns (b : HilbertBasis ι ℂ H) (F : Finset ι) : ℓ²(ι,H) :=
  ∑ i ∈ F,lp.single 2 i (b i)

def finiteBasisOperatorColumns (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
    (F : Finset ι) : ℓ²(ι,H) :=
  ∑ i ∈ F,lp.single 2 i (A (b i))

omit [CompleteSpace H] in
lemma finiteBasisColumns_apply (b : HilbertBasis ι ℂ H) (F : Finset ι) (i : ι) :
    finiteBasisColumns b F i=if i∈F then b i else 0 := by
  simp only [finiteBasisColumns,FunLike.coe_sum,Finset.sum_apply,lp.coeFn_single,
    Finset.sum_pi_single]

lemma columnOperator_finiteBasisColumns (b : HilbertBasis ι ℂ H) (F : Finset ι) :
    columnOperator b (finiteBasisColumns b F)=basisFiniteProjection b F := by
  simp only [finiteBasisColumns,map_sum,columnOperator_single,basisFiniteProjection]

lemma columnOperator_finiteBasisOperatorColumns (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (F : Finset ι) :
    columnOperator b (finiteBasisOperatorColumns b A F)=A.comp (basisFiniteProjection b F) := by
  ext v
  simp only [finiteBasisOperatorColumns,map_sum,columnOperator_single,sum_apply,
    smulRight_apply,comp_apply,basisFiniteProjection_apply,map_smul]
  rfl

lemma basisOrthogonalCompression_eq_finiteHS (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (F : Finset ι) :
    basisOrthogonalCompression b A F =
      finiteHSCompression b b (finiteBasisColumns b F) (finiteBasisOperatorColumns b A F) F := by
  have hx : finiteHSColumns (finiteBasisColumns b F) F=finiteBasisColumns b F := by
    apply lp.ext
    funext i
    rw [finiteHSColumns_apply,finiteBasisColumns_apply]
    split_ifs <;> rfl
  rw [finiteHSCompression,hx,columnOperator_finiteBasisColumns,
    columnOperator_finiteBasisOperatorColumns]
  rfl

lemma basisOrthogonalMatrix_eq_finiteHS (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (F : Finset ι) :
    basisOrthogonalMatrix b A F =
      finiteHSCoefficientMatrix b b (finiteBasisColumns b F) (finiteBasisOperatorColumns b A F) F := by
  ext i j
  change ⟪b i,A (b j)⟫_ℂ=
    ⟪b i,columnOperator b (finiteBasisOperatorColumns b A F) (finiteBasisColumns b F j)⟫_ℂ
  rw [columnOperator_finiteBasisOperatorColumns,finiteBasisColumns_apply,
    ite_eq_left j.property,comp_apply,basisFiniteProjection_basis,ite_eq_left j.property]

theorem basisOrthogonalCompression_principalLogTrace_roots
    (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) (F : Finset ι) (a : ℝ)
    (hreg : LogRayRegular ((a:ℂ)⁻¹ • basisOrthogonalCompression b A F)) :
    (∑' i,⟪b i,principalRayLog
      ((a:ℂ)⁻¹ • basisOrthogonalCompression b A F) (b i)⟫_ℂ) =
      ((basisOrthogonalMatrix b A F).charpoly.roots.map
        (fun μ => Complex.log (1-(a:ℂ)⁻¹*μ))).sum := by
  rw [basisOrthogonalCompression_eq_finiteHS] at hreg ⊢
  rw [basisOrthogonalMatrix_eq_finiteHS]
  exact finiteHSCompression_principalLogTrace_roots b b _ _ F a hreg

lemma multiset_sum_im_nonneg (m : Multiset ℂ) (h : ∀ z ∈ m,0≤z.im) : 0 ≤ (m.sum).im := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons z m ih =>
    rw [Multiset.sum_cons,Complex.add_im]
    exact add_nonneg (h z (by simp)) (ih (fun w hw => h w (by simp [hw])))

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
theorem orthogonalQuantumCompression_logRayRegular_eventually {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryUpperStrip n) :
    ∀ᶠ F : Finset ι in atTop, LogRayRegular
      ((a:ℂ)⁻¹ • D.orthogonalQuantumCompression hs b hl (γ:ℂ) z F) := by
  have hA := basisOrthogonalCompression_HS_tendsto b c
    (D.fixedTraceLeft b c) (D.fixedTraceRight b hl (γ:ℂ) z)
  rw [← D.correctedCompression_fixed_HS_factor hs b c hl (γ:ℂ)] at hA
  apply logRayRegular_eventually (hA.const_smul (a:ℂ)⁻¹)
  exact logRayRegular_of_positive_resolvent _ ha (fun s hs' =>
    D.correctedCompression_upper_resolvent hs b hl γ hγ hz.1 hz.2
      (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp))

include c in
theorem orthogonalQuantumMatrix_rootsLog_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryUpperStrip n) :
    Tendsto (fun F : Finset ι =>
      ((D.orthogonalQuantumMatrix hs b hl (γ:ℂ) z F).charpoly.roots.map
        (fun μ => Complex.log (1-(a:ℂ)⁻¹*μ))).sum)
      atTop (𝓝 (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z)) := by
  have he : (fun F : Finset ι => ∑' i,⟪b i,principalRayLog
      ((a:ℂ)⁻¹ • D.orthogonalQuantumCompression hs b hl (γ:ℂ) z F) (b i)⟫_ℂ)
      =ᶠ[atTop] (fun F =>
        ((D.orthogonalQuantumMatrix hs b hl (γ:ℂ) z F).charpoly.roots.map
          (fun μ => Complex.log (1-(a:ℂ)⁻¹*μ))).sum) := by
    filter_upwards [D.orthogonalQuantumCompression_logRayRegular_eventually
      hs b c hl ha γ hγ hz] with F hF
    exact basisOrthogonalCompression_principalLogTrace_roots b _ F a hF
  exact (D.orthogonalQuantumPrincipalLogTrace_tendsto hs b c hl ha γ hγ hz).congr' he

include c in
/-- The original quantum logarithmic trace has the correct branch
sign. The proof uses the convergent roots sums, not exp(trace). -/
theorem quantumPrincipalLogTrace_im_nonneg {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryUpperStrip n) :
    0≤(D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z).im := by
  have ht := Complex.continuous_im.tendsto
      (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z) |>.comp
    (D.orthogonalQuantumMatrix_rootsLog_tendsto hs b c hl ha γ hγ hz)
  apply ge_of_tendsto ht
  apply Eventually.of_forall
  intro F
  apply multiset_sum_im_nonneg
  intro w hw
  obtain ⟨μ,hμ,rfl⟩ := Multiset.mem_map.mp hw
  exact (D.orthogonalQuantumMatrix_root_log_im_nonneg hs b hl ha γ hγ
    hz.1 hz.2 F hμ).1

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Inverses on the bent operator path

The complete path is regular for the upper primary compression
and for its regular real selfadjoint endpoint. The path inverse is the
ring inverse in the original Hilbert space. No count estimate is used.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false

lemma bentLogPath_ne_zero {s : ℝ} (hs : 0 < s) : bentLogPath s≠0 := by
  intro h
  have := congrArg Complex.re h
  simp only [bentLogPath_re,Complex.zero_re] at this
  linarith

lemma bentLogPath_inv_im_nonneg {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    0 ≤ ((bentLogPath s)⁻¹).im := by
  rw [Complex.inv_im,bentLogPath_im]
  apply div_nonneg
  · nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  · exact Complex.normSq_nonneg _

lemma bentLogPath_inv_im_pos {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    0 < ((bentLogPath s)⁻¹).im := by
  rw [Complex.inv_im,bentLogPath_im]
  apply div_pos
  · nlinarith [mul_pos hs.1 (sub_pos.mpr hs.2)]
  · exact Complex.normSq_pos.mpr (bentLogPath_ne_zero hs.1)

lemma bentLogPath_norm_le_two {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖bentLogPath s‖ ≤ 2 := by
  have h := norm_sub_le (s:ℂ) ((s*(1-s):ℝ)*Complex.I)
  have hp : 0 ≤ s*(1-s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hsp : s*(1-s) ≤ 1 := by nlinarith [sq_nonneg s]
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1,
    Real.norm_of_nonneg hp,Complex.norm_I,mul_one] at h
  exact h.trans (by linarith [hs.2])

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def bentLogDenominator (X : H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H :=
  1-bentLogPath s • X

def BentLogRegular (X : H →L[ℂ] H) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, IsUnit (bentLogDenominator X s)

def bentLogInverse (X : H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H :=
  Ring.inverse (bentLogDenominator X s)

def bentLogIntegrand (X : H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H :=
  -(bentLogPathDeriv s • X)*bentLogInverse X s

def bentOperatorLog (X : H →L[ℂ] H) : H →L[ℂ] H :=
  ∫ s in (0:ℝ)..1,bentLogIntegrand X s

omit [CompleteSpace H] in
lemma bentLogDenominator_isUnit_of_resolvent (X : H →L[ℂ] H) {s : ℝ}
    (hs : bentLogPath s≠0)
    (hr : (bentLogPath s)⁻¹ ∈ resolventSet ℂ X) :
    IsUnit (bentLogDenominator X s) := by
  change IsUnit (algebraMap ℂ (H →L[ℂ] H) (bentLogPath s)⁻¹-X) at hr
  rw [Algebra.algebraMap_eq_smul_one] at hr
  have h := IsUnit.smul (Units.mk0 (bentLogPath s) hs) hr
  change IsUnit (bentLogPath s • ((bentLogPath s)⁻¹ • (1:H →L[ℂ] H)-X)) at h
  simpa only [bentLogDenominator,smul_sub,smul_smul,mul_inv_cancel₀ hs,one_smul] using h

omit [CompleteSpace H] in
theorem bentLogRegular_of_upper_resolvent (X : H →L[ℂ] H)
    (hr : ∀ z : ℂ,z≠0 → 0 ≤ z.im → z ∈ resolventSet ℂ X) :
    BentLogRegular X := by
  intro s hs
  by_cases hs₀ : s=0
  · simp [bentLogDenominator,hs₀]
  have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs₀)
  exact bentLogDenominator_isUnit_of_resolvent X (bentLogPath_ne_zero hsp)
    (hr _ (inv_ne_zero (bentLogPath_ne_zero hsp)) (bentLogPath_inv_im_nonneg hs))

/-- The only excluded real spectral value is the endpoint
unit condition. The interior inverse follows from selfadjointness. -/
theorem bentLogRegular_of_selfAdjoint (X : H →L[ℂ] H) (hX : IsSelfAdjoint X)
    (hunit : IsUnit (1-X)) : BentLogRegular X := by
  intro s hs
  by_cases hs₀ : s=0
  · simp [bentLogDenominator,hs₀]
  by_cases hs₁ : s=1
  · simpa only [bentLogDenominator,hs₁,bentLogPath_one,one_smul] using hunit
  have hsp : s ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hs.1 (Ne.symm hs₀),lt_of_le_of_ne hs.2 hs₁⟩
  apply bentLogDenominator_isUnit_of_resolvent X (bentLogPath_ne_zero hsp.1)
  rw [spectrum.mem_resolventSet_iff]
  by_contra hn
  have hspec := spectrum.mem_iff.mpr hn
  exact (bentLogPath_inv_im_pos hsp).ne'
    (hX.im_eq_zero_of_mem_spectrum hspec)

lemma bentLogInverse_continuousOn (X : H →L[ℂ] H) (hX : BentLogRegular X) :
    ContinuousOn (bentLogInverse X) (Icc (0:ℝ) 1) := by
  intro s hs
  have hi : ContinuousAt Ring.inverse (bentLogDenominator X s) := by
    rw [← (hX s hs).unit_spec]
    exact NormedRing.inverse_continuousAt _
  exact hi.comp_continuousWithinAt
    (continuous_const.sub (bentLogPath_continuous.smul continuous_const)).continuousWithinAt

lemma bentLogIntegrand_intervalIntegrable (X : H →L[ℂ] H) (hX : BentLogRegular X) :
    IntervalIntegrable (bentLogIntegrand X) volume 0 1 :=
  (((bentLogPathDeriv_continuous.smul continuous_const).neg).continuousOn.mul
    (bentLogInverse_continuousOn X hX)).intervalIntegrable_of_Icc (by norm_num)

def bentLogDenominatorPath (X : H →L[ℂ] H) : C(Icc (0:ℝ) 1,H →L[ℂ] H) :=
  ⟨fun s => bentLogDenominator X s,
    (continuous_const.sub (bentLogPath_continuous.smul continuous_const)).comp
      continuous_subtypeVal⟩

lemma bentLogDenominatorPath_lipschitz :
    LipschitzWith 2 (bentLogDenominatorPath (H := H)) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [NNReal.coe_ofNat,dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 2*‖X-Y‖)).mpr
  intro s
  change ‖bentLogDenominator X s-bentLogDenominator Y s‖ ≤ 2*‖X-Y‖
  have he : bentLogDenominator X s-bentLogDenominator Y s=
      -(bentLogPath s) • (X-Y) := by
    simp only [bentLogDenominator,smul_sub,neg_smul]
    abel
  rw [he,norm_smul,norm_neg]
  exact mul_le_mul_of_nonneg_right (bentLogPath_norm_le_two s.2) (norm_nonneg _)

lemma bentLogDenominatorPath_isUnit_iff (X : H →L[ℂ] H) :
    IsUnit (bentLogDenominatorPath X) ↔ BentLogRegular X := by
  rw [ContinuousMap.isUnit_iff_forall_isUnit]
  exact ⟨fun h s hs => h ⟨s,hs⟩,fun h s => h s s.2⟩

lemma bentLogDenominatorPath_inverse_apply (X : H →L[ℂ] H)
    (hX : BentLogRegular X) (s : Icc (0:ℝ) 1) :
    Ring.inverse (bentLogDenominatorPath X) s=bentLogInverse X s := by
  let ev : C(Icc (0:ℝ) 1,H →L[ℂ] H) →* (H →L[ℂ] H) :=
    FunLike.evalMonoidHom C(Icc (0:ℝ) 1,H →L[ℂ] H) s
  exact (bentLogDenominatorPath_isUnit_iff X).mpr hX |>.map_ringInverse ev

theorem bentLogRegular_eventually {J : Type*} {L : Filter J}
    {X : J → H →L[ℂ] H} {X₀ : H →L[ℂ] H}
    (hX : Tendsto X L (𝓝 X₀)) (hreg : BentLogRegular X₀) :
    ∀ᶠ j in L,BentLogRegular (X j) := by
  have ht := bentLogDenominatorPath_lipschitz.continuous.tendsto X₀ |>.comp hX
  have hu := (bentLogDenominatorPath_isUnit_iff X₀).mpr hreg
  exact (ht.eventually (Units.isOpen.mem_nhds hu)).mono
    (fun j hj => (bentLogDenominatorPath_isUnit_iff (X j)).mp hj)

theorem bentLogDenominatorPath_inverse_tendsto {J : Type*} {L : Filter J}
    {X : J → H →L[ℂ] H} {X₀ : H →L[ℂ] H}
    (hX : Tendsto X L (𝓝 X₀)) (hreg : BentLogRegular X₀) :
    Tendsto (fun j => Ring.inverse (bentLogDenominatorPath (X j))) L
      (𝓝 (Ring.inverse (bentLogDenominatorPath X₀))) := by
  have hu := (bentLogDenominatorPath_isUnit_iff X₀).mpr hreg
  have hi : ContinuousAt Ring.inverse (bentLogDenominatorPath X₀) := by
    rw [← hu.unit_spec]
    exact NormedRing.inverse_continuousAt _
  exact hi.tendsto.comp
    (bentLogDenominatorPath_lipschitz.continuous.tendsto X₀ |>.comp hX)

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

omit [IsFiniteMeasure (volume.restrict Ω)] in
lemma correctedCompression_real_isSelfAdjoint {l : ℝ} (hl : 0 < l)
    (γ : ℝ) {x : ℝ} (hx : (x:ℂ) ∈ primaryStrip n) :
    IsSelfAdjoint (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) := by
  apply isometric_compression_isSelfAdjoint
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [MemLp.coeFn_toLp
    (D.correctedExtension_memLp hl (γ:ℂ) D.base_memLp_top (x:ℂ))] with ξ hξ
  change conj (D.correctedLp hl (γ:ℂ) D.base_memLp_top (x:ℂ) ξ)=
    D.correctedLp hl (γ:ℂ) D.base_memLp_top (x:ℂ) ξ
  change D.correctedLp hl (γ:ℂ) D.base_memLp_top (x:ℂ) ξ=
    D.correctedExtension l (γ:ℂ) (x:ℂ) ξ at hξ
  rw [hξ,congrFun (D.correctedExtension_eq hx l (γ:ℂ)) ξ,D.correctedRaw_real]
  exact Complex.conj_ofReal _

include b in
theorem correctedCompression_bentLogRegular_upper {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {z : ℂ} (hz : z ∈ primaryUpperStrip n) :
    BentLogRegular ((a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) z) := by
  apply bentLogRegular_of_upper_resolvent
  intro k hk hkim
  have hr := D.correctedCompression_upper_resolvent hs b hl γ hγ hz.1 hz.2
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hk)
    (by simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      add_zero] using mul_nonneg ha.le hkim)
  change IsUnit (algebraMap ℂ (ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω)
    ((a:ℂ)*k)-D.correctedCompression hs hl (γ:ℂ) z) at hr
  rw [Algebra.algebraMap_eq_smul_one] at hr
  have hu := IsUnit.smul (Units.mk0 (a:ℂ) (Complex.ofReal_ne_zero.mpr ha.ne'))⁻¹ hr
  change IsUnit ((a:ℂ)⁻¹ • (((a:ℂ)*k) •
    (1:ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω)-_)) at hu
  change IsUnit (algebraMap ℂ (ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω) k-
    (a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) z)
  rw [Algebra.algebraMap_eq_smul_one]
  simpa only [smul_sub,smul_smul,← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'),one_mul] using hu

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem correctedCompression_bentLogRegular_real {l a : ℝ}
    (hl : 0 < l) (_ha : 0 < a) (γ : ℝ) {x : ℝ}
    (hx : (x:ℂ) ∈ primaryStrip n)
    (hunit : IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ))) :
    BentLogRegular ((a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) := by
  apply bentLogRegular_of_selfAdjoint _ _ hunit
  have hscalar : IsSelfAdjoint (a:ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact isSelfAdjoint_iff.mpr (Complex.conj_ofReal _)
  exact hscalar.smul (D.correctedCompression_real_isSelfAdjoint hs hl γ hx)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The bent logarithm as a rectangular HS product

The full operator logarithm has an absolutely summable, basis
independent trace. Compact-path inverse continuity is consumed in the
actual HS topology, including variation of the second factor.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

lemma bentLogPathDeriv_norm_le_two {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖bentLogPathDeriv s‖ ≤ 2 := by
  have h := norm_sub_le (1:ℂ) ((1-2*s:ℝ)*Complex.I)
  simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one] at h
  have hb : |1-2*s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2],by linarith [hs.1]⟩
  exact h.trans (by linarith)

variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def bentHSRightIntegrand (b : HilbertBasis ι ℂ H) (y : ℓ²(ι,G))
    (A : H →L[ℂ] H) (a s : ℝ) : ℓ²(ι,G) :=
  -((bentLogPathDeriv s*(a:ℂ)⁻¹) •
    hsColumnsRightAction b y (bentLogInverse ((a:ℂ)⁻¹ • A) s))

def bentHSRight (b : HilbertBasis ι ℂ H) (y : ℓ²(ι,G))
    (A : H →L[ℂ] H) (a : ℝ) : ℓ²(ι,G) :=
  ∫ s in (0:ℝ)..1,bentHSRightIntegrand b y A a s

lemma bentHSRightIntegrand_intervalIntegrable (b : HilbertBasis ι ℂ H)
    (y : ℓ²(ι,G)) (A : H →L[ℂ] H) (a : ℝ)
    (hreg : BentLogRegular ((a:ℂ)⁻¹ • A)) :
    IntervalIntegrable (bentHSRightIntegrand b y A a) volume 0 1 := by
  have hi := (hsColumnsRightMap b y).continuous.comp_continuousOn
    (bentLogInverse_continuousOn _ hreg)
  have hc := (bentLogPathDeriv_continuous.mul
    (continuous_const (y := (a:ℂ)⁻¹))).continuousOn.smul hi
  exact hc.neg.intervalIntegrable_of_Icc (by norm_num)

theorem bentOperatorLog_HS_factor
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (A : H →L[ℂ] H) (a : ℝ)
    (hA : A=(columnOperator c x).comp (columnOperator b y))
    (hreg : BentLogRegular ((a:ℂ)⁻¹ • A)) :
    bentOperatorLog ((a:ℂ)⁻¹ • A)=
      (columnOperator c x).comp (columnOperator b (bentHSRight b y A a)) := by
  let L := (compL ℂ H G H (columnOperator c x)).comp (columnOperator b)
  have he := L.intervalIntegral_comp_comm
    (bentHSRightIntegrand_intervalIntegrable b y A a hreg)
  change (∫ s in (0:ℝ)..1,(columnOperator c x).comp
    (columnOperator b (bentHSRightIntegrand b y A a s)))=
      (columnOperator c x).comp (columnOperator b (bentHSRight b y A a)) at he
  rw [← he,bentOperatorLog]
  apply intervalIntegral.integral_congr
  intro s hs
  simp only [bentHSRightIntegrand,map_neg,map_smul,columnOperator_rightAction,
    comp_neg,comp_smul,bentLogIntegrand,smul_smul]
  rw [hA]
  rfl

theorem bentOperatorLog_trace_HS_identity
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (A : H →L[ℂ] H) (a : ℝ)
    (hA : A=(columnOperator c x).comp (columnOperator b y))
    (hreg : BentLogRegular ((a:ℂ)⁻¹ • A)) :
    Summable (fun i => ‖⟪b i,bentOperatorLog ((a:ℂ)⁻¹ • A) (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,bentOperatorLog ((a:ℂ)⁻¹ • A) (b i)⟫_ℂ)=
      hsRectangularTrace b c x (bentHSRight b y A a) := by
  rw [bentOperatorLog_HS_factor b c x y A a hA hreg]
  exact ⟨(hsRectangularTrace_absolute_bound b c x _).1,(hsRectangularTrace_eq b c x _).symm⟩

theorem bentOperatorLog_trace_basis_independent {ι' : Type*}
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H)
    (c : HilbertBasis κ ℂ G) (x : ℓ²(κ,H)) (y : ℓ²(ι,G))
    (A : H →L[ℂ] H) (a : ℝ)
    (hA : A=(columnOperator c x).comp (columnOperator b y))
    (hreg : BentLogRegular ((a:ℂ)⁻¹ • A)) :
    (∑' i,⟪b i,bentOperatorLog ((a:ℂ)⁻¹ • A) (b i)⟫_ℂ)=
      ∑' i,⟪b' i,bentOperatorLog ((a:ℂ)⁻¹ • A) (b' i)⟫_ℂ := by
  let S := adjoint (columnOperator c x)
  let T := columnOperator b (bentHSRight b y A a)
  have hS : hilbertSchmidtEnergy S b < ⊤ := by
    dsimp only [S]
    rw [hilbertSchmidtEnergy_adjoint]
    exact columnOperator_rectangular_HS c x
  have h := hsProductTrace_basis_independent S T b b' hS
    (columnOperator_rectangular_HS b _)
  rw [bentOperatorLog_HS_factor b c x y A a hA hreg]
  simpa only [hsProductTrace,S,T,adjoint_inner_left,comp_apply] using h

lemma bentHSRight_norm_le_path (b : HilbertBasis ι ℂ H)
    (y : ℓ²(ι,G)) (A : H →L[ℂ] H) (a : ℝ)
    (hreg : BentLogRegular ((a:ℂ)⁻¹ • A)) :
    ‖bentHSRight b y A a‖ ≤ 2*‖(a:ℂ)⁻¹‖*‖y‖*
      ‖Ring.inverse (bentLogDenominatorPath ((a:ℂ)⁻¹ • A))‖ := by
  have hb (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      ‖bentHSRightIntegrand b y A a s‖ ≤ 2*‖(a:ℂ)⁻¹‖*‖y‖*
        ‖Ring.inverse (bentLogDenominatorPath ((a:ℂ)⁻¹ • A))‖ := by
    have hp : ‖bentLogInverse ((a:ℂ)⁻¹ • A) s‖ ≤
        ‖Ring.inverse (bentLogDenominatorPath ((a:ℂ)⁻¹ • A))‖ := by
      simpa only [bentLogDenominatorPath_inverse_apply _ hreg] using
        (Ring.inverse (bentLogDenominatorPath ((a:ℂ)⁻¹ • A))).norm_coe_le_norm
          ⟨s,hs.1.le,hs.2⟩
    have hc : ‖bentLogPathDeriv s‖*‖(a:ℂ)⁻¹‖ ≤ 2*‖(a:ℂ)⁻¹‖ :=
      mul_le_mul_of_nonneg_right (bentLogPathDeriv_norm_le_two ⟨hs.1.le,hs.2⟩)
        (norm_nonneg _)
    rw [bentHSRightIntegrand,norm_neg,norm_smul,norm_mul]
    exact (mul_le_mul hc ((hsColumnsRightAction_norm_le b y _).trans
      (mul_le_mul_of_nonneg_left hp (norm_nonneg y))) (norm_nonneg _)
      (by positivity)).trans_eq (mul_assoc _ _ _).symm
  simpa only [bentHSRight,sub_zero,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (by simpa only [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hb)

lemma bentHSRight_sub_columns (b : HilbertBasis ι ℂ H) (y w : ℓ²(ι,G))
    (A : H →L[ℂ] H) (a : ℝ) (hreg : BentLogRegular ((a:ℂ)⁻¹ • A)) :
    bentHSRight b y A a-bentHSRight b w A a=bentHSRight b (y-w) A a := by
  rw [bentHSRight,bentHSRight,← intervalIntegral.integral_sub
    (bentHSRightIntegrand_intervalIntegrable b y A a hreg)
    (bentHSRightIntegrand_intervalIntegrable b w A a hreg)]
  apply intervalIntegral.integral_congr
  intro s hs
  change -(_ • hsColumnsRightMap b y _)- -(_ • hsColumnsRightMap b w _)=
    -(_ • hsColumnsRightMap b (y-w) _)
  rw [map_sub,sub_apply,smul_sub]
  abel

set_option maxHeartbeats 1600000 in
theorem bentHSRight_tendsto {J : Type*} {L : Filter J}
    (b : HilbertBasis ι ℂ H) (y : ℓ²(ι,G)) (a : ℝ)
    {A : J → H →L[ℂ] H} {A₀ : H →L[ℂ] H}
    (hA : Tendsto A L (𝓝 A₀)) (hreg : BentLogRegular ((a:ℂ)⁻¹ • A₀)) :
    Tendsto (fun j => bentHSRight b y (A j) a) L (𝓝 (bentHSRight b y A₀ a)) := by
  let X j := (a:ℂ)⁻¹ • A j
  let X₀ := (a:ℂ)⁻¹ • A₀
  have hX : Tendsto X L (𝓝 X₀) := hA.const_smul (a:ℂ)⁻¹
  have hi := bentLogDenominatorPath_inverse_tendsto hX hreg
  let C := 2*‖(a:ℂ)⁻¹‖*‖y‖
  have hb : ∀ᶠ j in L, ‖bentHSRight b y (A j) a-bentHSRight b y A₀ a‖ ≤
      C*‖Ring.inverse (bentLogDenominatorPath (X j))-
        Ring.inverse (bentLogDenominatorPath X₀)‖ := by
    filter_upwards [bentLogRegular_eventually hX hreg] with j hj
    rw [bentHSRight,bentHSRight,← intervalIntegral.integral_sub
      (bentHSRightIntegrand_intervalIntegrable b y (A j) a hj)
      (bentHSRightIntegrand_intervalIntegrable b y A₀ a hreg)]
    have hbound (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
        ‖bentHSRightIntegrand b y (A j) a s-bentHSRightIntegrand b y A₀ a s‖ ≤
          C*‖Ring.inverse (bentLogDenominatorPath (X j))-
            Ring.inverse (bentLogDenominatorPath X₀)‖ := by
      have he : bentHSRightIntegrand b y (A j) a s-bentHSRightIntegrand b y A₀ a s=
          -((bentLogPathDeriv s*(a:ℂ)⁻¹) •
            hsColumnsRightAction b y (bentLogInverse (X j) s-bentLogInverse X₀ s)) := by
        change -(_ • hsColumnsRightMap b y _)- -(_ • hsColumnsRightMap b y _)=
          -(_ • hsColumnsRightMap b y (_-_))
        rw [map_sub,smul_sub]
        abel
      have hp : ‖bentLogInverse (X j) s-bentLogInverse X₀ s‖ ≤
          ‖Ring.inverse (bentLogDenominatorPath (X j))-
            Ring.inverse (bentLogDenominatorPath X₀)‖ := by
        simpa only [sub_apply,bentLogDenominatorPath_inverse_apply (X j) hj,
          bentLogDenominatorPath_inverse_apply X₀ hreg] using
          (Ring.inverse (bentLogDenominatorPath (X j))-
            Ring.inverse (bentLogDenominatorPath X₀)).norm_coe_le_norm ⟨s,hs.1.le,hs.2⟩
      have hc : ‖bentLogPathDeriv s‖*‖(a:ℂ)⁻¹‖ ≤ 2*‖(a:ℂ)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (bentLogPathDeriv_norm_le_two ⟨hs.1.le,hs.2⟩)
          (norm_nonneg _)
      rw [he,norm_neg,norm_smul,norm_mul]
      exact (mul_le_mul hc ((hsColumnsRightAction_norm_le b y _).trans
        (mul_le_mul_of_nonneg_left hp (norm_nonneg y))) (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp only [C]; ring)
    simpa only [sub_zero,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
        (by simpa only [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hbound)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun j => C*‖Ring.inverse (bentLogDenominatorPath (X j))-
      Ring.inverse (bentLogDenominatorPath X₀)‖) L (𝓝 (0:ℝ)) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (hi.sub_const (Ring.inverse (bentLogDenominatorPath X₀))).norm.const_mul C
  exact squeeze_zero' (Eventually.of_forall (fun j => norm_nonneg _)) hb ht

theorem bentHSRight_tendsto_with_columns {J : Type*} {L : Filter J}
    (b : HilbertBasis ι ℂ H) (a : ℝ) {Y : J → ℓ²(ι,G)} {y : ℓ²(ι,G)}
    {A : J → H →L[ℂ] H} {A₀ : H →L[ℂ] H}
    (hy : Tendsto Y L (𝓝 y)) (hA : Tendsto A L (𝓝 A₀))
    (hreg : BentLogRegular ((a:ℂ)⁻¹ • A₀)) :
    Tendsto (fun j => bentHSRight b (Y j) (A j) a) L (𝓝 (bentHSRight b y A₀ a)) := by
  let B j := 2*‖(a:ℂ)⁻¹‖*‖Y j-y‖*
    ‖Ring.inverse (bentLogDenominatorPath ((a:ℂ)⁻¹ • A j))‖
  have hinv := bentLogDenominatorPath_inverse_tendsto (hA.const_smul (a:ℂ)⁻¹) hreg
  have hB : Tendsto B L (𝓝 (0:ℝ)) := by
    simpa only [sub_self,norm_zero,mul_zero,zero_mul] using
      ((hy.sub_const y).norm.const_mul (2*‖(a:ℂ)⁻¹‖)).mul hinv.norm
  have hb : ∀ᶠ j in L,
      ‖bentHSRight b (Y j) (A j) a-bentHSRight b y (A j) a‖ ≤ B j := by
    filter_upwards [bentLogRegular_eventually (hA.const_smul (a:ℂ)⁻¹) hreg] with j hj
    rw [bentHSRight_sub_columns b _ _ _ _ hj]
    exact bentHSRight_norm_le_path b _ _ _ hj
  have ht := squeeze_zero_norm' hb hB
  simpa only [sub_add_cancel,zero_add] using ht.add (bentHSRight_tendsto b y a hA hreg)

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)] [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
/-- Trace of the bent logarithm of the compression. -/
theorem correctedCompression_bentTrace_regular_tendsto {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) {x : ℝ}
    (hx : (x:ℂ) ∈ primaryStrip n)
    (hunit : IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ))) :
    Tendsto (fun z : ℂ => ∑' i,⟪b i,bentOperatorLog
      ((a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) z) (b i)⟫_ℂ)
      (𝓝 (x:ℂ)) (𝓝 (∑' i,⟪b i,bentOperatorLog
        ((a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) (b i)⟫_ℂ)) := by
  have hreg := D.correctedCompression_bentLogRegular_real hs hl ha γ hx hunit
  have hA := ((D.correctedCompression_holomorphic hs hl (γ:ℂ)).continuousOn
    (x:ℂ) hx).continuousAt ((primaryStrip_isOpen n).mem_nhds hx)
  have hy := ((D.fixedTraceRight_holomorphic b hl (γ:ℂ)).continuousOn
    (x:ℂ) hx).continuousAt ((primaryStrip_isOpen n).mem_nhds hx)
  have ht := bentHSRight_tendsto_with_columns b a hy.tendsto hA.tendsto hreg
  have hT := ((hsRectangularTraceMap b c (D.fixedTraceLeft b c)).continuous.tendsto
    (bentHSRight b (D.fixedTraceRight b hl (γ:ℂ) (x:ℂ))
      (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a)).comp ht
  rw [(bentOperatorLog_trace_HS_identity b c _ _ _ _
    (D.correctedCompression_fixed_HS_factor hs b c hl (γ:ℂ)) hreg).2]
  apply hT.congr'
  filter_upwards [bentLogRegular_eventually
    (hA.tendsto.const_smul (a:ℂ)⁻¹) hreg] with z hz
  exact (bentOperatorLog_trace_HS_identity b c _ _ _ _
    (D.correctedCompression_fixed_HS_factor hs b c hl (γ:ℂ)) hz).2.symm

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Full spectral multiplicity in the bent logarithmic trace

The compact eigenbasis includes every eigenspace and the kernel.
Each positive eigenvalue above the threshold contributes +pi for
each basis vector in that eigenspace. The original upper quantum
trace is not identified with the bent trace in this module.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ENNReal lp ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma bentLogInverse_eigenvector (X : H →L[ℂ] H) (hX : BentLogRegular X)
    {v : H} {w : ℂ} (hv : X v=w • v) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hw : 1-bentLogPath s*w≠0) :
    bentLogInverse X s v=(1-bentLogPath s*w)⁻¹ • v := by
  have he := congrArg (fun T : H →L[ℂ] H => T ((1-bentLogPath s*w)⁻¹ • v))
    (Ring.inverse_mul_cancel (bentLogDenominator X s) (hX s hs))
  change bentLogInverse X s
    (bentLogDenominator X s ((1-bentLogPath s*w)⁻¹ • v))=
      (1-bentLogPath s*w)⁻¹ • v at he
  have hd : bentLogDenominator X s v=(1-bentLogPath s*w) • v := by
    simp only [bentLogDenominator,sub_apply,one_apply_eq_self,smul_apply,
      hv,smul_smul,sub_smul,one_smul]
  simp only [map_smul,hd,smul_smul,inv_mul_cancel₀ hw,one_smul] at he
  exact he

omit [CompleteSpace H] in
lemma bentLogRegular_eigenvalue_ne_one (X : H →L[ℂ] H) (hX : BentLogRegular X)
    {v : H} (hv₀ : v≠0) {w : ℂ} (hv : X v=w • v) : w≠1 := by
  intro hw
  have hunit := hX 1 (by norm_num)
  have he := congrArg (fun T : H →L[ℂ] H => T v)
    (Ring.inverse_mul_cancel (bentLogDenominator X 1) hunit)
  have hd : bentLogDenominator X 1 v=0 := by
    simp only [bentLogDenominator,bentLogPath_one,one_smul,sub_apply,
      one_apply_eq_self,hv,hw,one_smul,sub_self]
  change Ring.inverse (bentLogDenominator X 1) (bentLogDenominator X 1 v)=v at he
  rw [hd,map_zero] at he
  exact hv₀ he.symm

theorem bentOperatorLog_eigenvector_real (X : H →L[ℂ] H) (hX : BentLogRegular X)
    {v : H} (hv₀ : v≠0) {w : ℂ} (hv : X v=w • v) (hw : w.im=0) :
    bentOperatorLog X v=Complex.log (1-w) • v := by
  have hw₁ := bentLogRegular_eigenvalue_ne_one X hX hv₀ hv
  rw [bentOperatorLog,ContinuousLinearMap.intervalIntegral_apply
    (bentLogIntegrand_intervalIntegrable X hX) v]
  have he : (fun s : ℝ => bentLogIntegrand X s v)=ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
      (fun s => bentScalarLogIntegrand w s • v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change (-(bentLogPathDeriv s • X)) (bentLogInverse X s v)=_
    rw [neg_apply,bentLogInverse_eigenvector X hX hv ⟨hs.1.le,hs.2⟩
      (bentLogDenominator_ne_zero_of_real hw hw₁ ⟨hs.1.le,hs.2⟩),
      smul_apply,map_smul,hv,smul_smul,← neg_smul]
    simp only [smul_smul]
    congr 1
    unfold bentScalarLogIntegrand
    ring
  rw [intervalIntegral.integral_congr_ae_restrict
    (by simpa only [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using he),
    intervalIntegral.integral_smul_const,bentScalarLog_integral_of_real hw hw₁]

/-- Counts actual eigenspace basis vectors, with full multiplicity. -/
def compactStrictCount (A : H →L[ℂ] H) (a : ℝ) : ℕ :=
  Nat.card {i : CompactEigenIndex A | a < i.1.re}

lemma compactStrictCount_finite (A : H →L[ℂ] H) (hcA : IsCompactOperator A)
    (hA : IsSelfAdjoint A) {a : ℝ} (ha : 0 < a) :
    {i : CompactEigenIndex A | a < i.1.re}.Finite := by
  apply (compactEigenbasis_threshold_finite A hcA hA ha).subset
  intro i hi
  change a < i.1.re at hi
  exact le_of_lt hi

section HSProduct
variable {G ι κ : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem bentOperatorLog_summable_in_basis {ι' : Type*}
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H)
    (c : HilbertBasis κ ℂ G) (x : ℓ²(κ,H)) (y : ℓ²(ι,G))
    (A : H →L[ℂ] H) (a : ℝ)
    (hA : A=(columnOperator c x).comp (columnOperator b y))
    (hreg : BentLogRegular ((a:ℂ)⁻¹ • A)) :
    Summable (fun i => ⟪b' i,bentOperatorLog ((a:ℂ)⁻¹ • A) (b' i)⟫_ℂ) := by
  let S := adjoint (columnOperator c x)
  let T := columnOperator b (bentHSRight b y A a)
  have hS : hilbertSchmidtEnergy S b' < ⊤ := by
    dsimp only [S]
    rw [hilbertSchmidtEnergy_adjoint]
    exact columnOperator_rectangular_HS c x
  have hT : hilbertSchmidtEnergy T b' < ⊤ := by
    rw [← hilbertSchmidtEnergy_basis_independent T b b']
    exact columnOperator_rectangular_HS b _
  rw [bentOperatorLog_HS_factor b c x y A a hA hreg]
  simpa only [S,T,adjoint_inner_left,comp_apply] using
    hs_summable_diagonal S T b' hS hT

theorem bentOperatorLog_compact_trace_im
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (A : H →L[ℂ] H)
    (hfactor : A=(columnOperator c x).comp (columnOperator b y))
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    {a : ℝ} (ha : 0 < a) (hunit : IsUnit (1-(a:ℂ)⁻¹ • A)) :
    (∑' i,⟪b i,bentOperatorLog ((a:ℂ)⁻¹ • A) (b i)⟫_ℂ).im=
      Real.pi*(compactStrictCount A a:ℝ) := by
  classical
  have hscalar : IsSelfAdjoint (a:ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact isSelfAdjoint_iff.mpr (Complex.conj_ofReal _)
  have hreg := bentLogRegular_of_selfAdjoint _ (hscalar.smul hA) hunit
  let e := compactEigenbasis A hcA hA
  rw [bentOperatorLog_trace_basis_independent b e c x y A a hfactor hreg,
    Complex.im_tsum (bentOperatorLog_summable_in_basis b e c x y A a hfactor hreg)]
  have hdiag (i : CompactEigenIndex A) :
      (⟪e i,bentOperatorLog ((a:ℂ)⁻¹ • A) (e i)⟫_ℂ).im=
        if a < i.1.re then Real.pi else 0 := by
    have hv : ((a:ℂ)⁻¹ • A) (e i)=((a:ℂ)⁻¹*i.1) • e i := by
      rw [smul_apply,compactEigenbasis_eigen A hcA hA i,smul_smul]
    have hi : i.1=(i.1.re:ℂ) :=
      (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj A hcA hA i)).symm
    have hw : ((a:ℂ)⁻¹*i.1).im=0 := by rw [hi,← Complex.ofReal_inv,← Complex.ofReal_mul]; simp
    have hw₁ := bentLogRegular_eigenvalue_ne_one _ hreg (e.orthonormal.ne_zero i) hv
    have hiff : (1 < a⁻¹*i.1.re) ↔ a < i.1.re := by
      rw [mul_comm,← div_eq_mul_inv,one_lt_div ha]
    rw [bentOperatorLog_eigenvector_real _ hreg (e.orthonormal.ne_zero i) hv hw,
      inner_smul_right,inner_self_eq_norm_sq_to_K,e.orthonormal.norm_eq_one i]
    simp only [RCLike.ofReal_one,one_pow,mul_one]
    have hlog := bentScalarLog_integral_of_real hw hw₁
    rw [← hlog,hi,← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.ofReal_re,
      bentScalarLog_integral_im_real _ (by
        intro h; apply hw₁; rw [hi,← Complex.ofReal_inv,← Complex.ofReal_mul,h]; simp)]
    simp only [hiff]
  simp_rw [hdiag]
  let S := {i : CompactEigenIndex A | a < i.1.re}
  have hf : S.Finite := compactStrictCount_finite A hcA hA ha
  let : Fintype S := hf.fintype
  have hs : Function.support (fun i : CompactEigenIndex A =>
      if a < i.1.re then Real.pi else 0) ⊆ S := by
    intro i hi
    by_contra hn
    exact hi (ite_eq_right hn)
  rw [← tsum_subtype_eq_of_support_subset hs]
  have he : ∀ i : S,(if a < i.val.1.re then Real.pi else 0)=Real.pi :=
    fun i => ite_eq_left i.property
  simp_rw [he]
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp [compactStrictCount,S,Nat.card_eq_fintype_card,mul_comm]

end HSProduct

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
/-- Spectral multiplicity of the real corrected compression,
including the entire eigenspace at the threshold. -/
theorem correctedCompression_bentTrace_im_count {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) {x : ℝ}
    (hx : (x:ℂ) ∈ primaryStrip n)
    (hunit : IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ))) :
    (∑' i,⟪b i,bentOperatorLog
      ((a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) (b i)⟫_ℂ).im=
      Real.pi*(compactStrictCount (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ) :=
  bentOperatorLog_compact_trace_im b c (D.fixedTraceLeft b c)
    (D.fixedTraceRight b hl (γ:ℂ) (x:ℂ)) _
    (D.correctedCompression_fixed_HS_factor hs b c hl (γ:ℂ))
    (D.correctedCompression_isCompact hs b hl (γ:ℂ) (x:ℂ))
    (D.correctedCompression_real_isSelfAdjoint hs hl γ hx) ha hunit

include c in
/-- The bent trace approaches pi times the strict count
from every complex direction at a regular real point. -/
theorem correctedCompression_bentTrace_im_regular_tendsto {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) {x : ℝ}
    (hx : (x:ℂ) ∈ primaryStrip n)
    (hunit : IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ))) :
    Tendsto (fun z : ℂ => (∑' i,⟪b i,bentOperatorLog
      ((a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) z) (b i)⟫_ℂ).im)
      (𝓝 (x:ℂ)) (𝓝 (Real.pi*
        (compactStrictCount (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ))) := by
  have ht := (Complex.continuous_im.tendsto _).comp
    (D.correctedCompression_bentTrace_regular_tendsto hs b c hl ha γ hx hunit)
  rw [D.correctedCompression_bentTrace_im_count hs b c hl ha γ hx hunit] at ht
  exact ht

end PrimaryProfileData
end HighDimPolya

end
end
