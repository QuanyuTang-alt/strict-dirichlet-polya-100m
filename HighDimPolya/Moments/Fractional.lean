/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Moments.Translation
import Mathlib.Tactic

/-! # Fractional powers and trace bounds -/

/-! ## Bounded spectral multipliers in an Hilbert basis -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace lp ENNReal

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma boundedBasisWeights_mem (a : ι → ℂ) {C : ℝ} (ha : ∀ i, ‖a i‖ ≤ C) (x : ℓ²(ι,ℂ)) :
    Memℓp (fun i => a i*x i) 2 := by
  apply ((lp.memℓp x).norm.const_smul C).mono
  intro i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)

def boundedBasisWeights (a : ι → ℂ) {C : ℝ} (ha : ∀ i, ‖a i‖ ≤ C) (x : ℓ²(ι,ℂ)) : ℓ²(ι,ℂ) :=
  ⟨fun i => a i*x i, boundedBasisWeights_mem a ha x⟩

lemma boundedBasisWeights_norm (a : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C)
    (x : ℓ²(ι,ℂ)) : ‖boundedBasisWeights a ha x‖ ≤ C*‖x‖ := by
  have he := lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (x := boundedBasisWeights a ha x) (y := C • lp.toNorm x) (fun i => by
      change ‖a i*x i‖ ≤ ‖C*‖x i‖‖
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _))
  rw [norm_smul, Real.norm_of_nonneg hC, lp.norm_toNorm] at he
  exact he

def boundedBasisMultiplier (a : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) :
    ℓ²(ι,ℂ) →L[ℂ] ℓ²(ι,ℂ) :=
  ({ toFun := boundedBasisWeights a ha
     map_add' := fun x y => by
       apply lp.ext
       funext i
       change a i*(x i+y i) = a i*x i+a i*y i
       ring
     map_smul' := fun c x => by
       apply lp.ext
       funext i
       change a i*(c*x i) = c*(a i*x i)
       ring } : ℓ²(ι,ℂ) →ₗ[ℂ] ℓ²(ι,ℂ)).mkContinuous C (boundedBasisWeights_norm a hC ha)

/-- Spectral multiplier defined on the Hilbert space, not merely on
an abstract list of numbers. -/
def hilbertBasisMultiplier (b : HilbertBasis ι ℂ H) (a : ι → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) : H →L[ℂ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((boundedBasisMultiplier a hC ha).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

omit [CompleteSpace H] in
lemma hilbertBasisMultiplier_apply (b : HilbertBasis ι ℂ H) (a : ι → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) (u : H) (j : ι) :
    b.repr (hilbertBasisMultiplier b a hC ha u) j = a j * b.repr u j := by
  change b.repr (b.repr.symm (boundedBasisWeights a ha (b.repr u))) j = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

omit [CompleteSpace H] in
lemma hilbertBasisMultiplier_eigen (b : HilbertBasis ι ℂ H) (a : ι → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) (j : ι) :
    hilbertBasisMultiplier b a hC ha (b j) = a j • b j := by
  classical
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [hilbertBasisMultiplier_apply]
  simp only [map_smul, b.repr_self]
  by_cases h : i = j
  · subst i
    simp
  · simp [lp.single_apply, h]

omit [CompleteSpace H] in
lemma hilbertBasis_ext_operator (b : HilbertBasis ι ℂ H) {S T : H →L[ℂ] H}
    (he : ∀ i, S (b i) = T (b i)) : S = T := by
  apply ContinuousLinearMap.ext
  intro u
  have hS := ((b.hasSum_repr u).mapL S).tsum_eq
  have hT := ((b.hasSum_repr u).mapL T).tsum_eq
  rw [← hS, ← hT]
  apply tsum_congr
  intro i
  rw [map_smul, map_smul, he]

omit [CompleteSpace H] in
/-- The bounded eigenwise construction recovers the operator when
its weights are the eigenvalues. -/
lemma hilbertBasisMultiplier_eq_operator (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H)
    (a : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C)
    (he : ∀ i, T (b i) = a i • b i) : hilbertBasisMultiplier b a hC ha = T := by
  apply hilbertBasis_ext_operator b
  intro i
  rw [hilbertBasisMultiplier_eigen, he]

/-- The adjoint of an actual diagonal operator acts by conjugate weights.
The identity is proved on the full Hilbert space, not just a finite section. -/
lemma diagonal_adjoint_eigen (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) (a : ι → ℂ)
    (he : ∀ i, T (b i) = a i • b i) (i : ι) : adjoint T (b i) = star (a i) • b i := by
  apply b.repr.injective
  apply lp.ext
  funext j
  change b.repr (adjoint T (b i)) j = b.repr (star (a i) • b i) j
  rw [b.repr_apply_apply, b.repr_apply_apply, adjoint_inner_right, he, inner_smul_left, inner_smul_right]
  by_cases h : j = i
  · subst j
    rfl
  · rw [b.orthonormal.inner_eq_zero h, mul_zero, mul_zero]

lemma hilbertBasisMultiplier_isSelfAdjoint (b : HilbertBasis ι ℂ H) (a : ι → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) (hr : ∀ i, star (a i) = a i) :
    IsSelfAdjoint (hilbertBasisMultiplier b a hC ha) := by
  apply isSelfAdjoint_iff'.mpr
  apply hilbertBasis_ext_operator b
  intro i
  rw [diagonal_adjoint_eigen b _ a (hilbertBasisMultiplier_eigen b a hC ha), hr,
    hilbertBasisMultiplier_eigen]

end HighDimPolya

end
end

/-! ## Continuous functional calculus on self-adjoint eigenvectors -/

public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Module.End Set Topology Filter
open scoped InnerProductSpace ComplexConjugate ContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma selfAdjoint_eigenvalue_mem_spectrum (T : H →L[ℂ] H) {μ : ℂ} {v : H}
    (he : T v = μ • v) (hv : v ≠ 0) : μ ∈ spectrum ℂ T := by
  rw [ContinuousLinearMap.spectrum_eq]
  exact (hasEigenvalue_of_hasEigenvector ⟨mem_genEigenspace_one.mpr he, hv⟩).mem_spectrum

lemma cfcHom_selfAdjoint_eigen (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) {μ : ℂ} {v : H}
    (he : T v = μ • v) (hv : v ≠ 0) (f : C(spectrum ℂ T, ℂ)) :
    (cfcHom hT.isStarNormal f) v = f ⟨μ, selfAdjoint_eigenvalue_mem_spectrum T he hv⟩ • v := by
  let z : spectrum ℂ T := ⟨μ, selfAdjoint_eigenvalue_mem_spectrum T he hv⟩
  have hμ : conj μ = μ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT).conj_eigenvalue_eq_self
      (hasEigenvalue_of_hasEigenvector ⟨mem_genEigenspace_one.mpr he, hv⟩)
  change (cfcHom hT.isStarNormal f) v = f z • v
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    change (cfcHom hT.isStarNormal (algebraMap ℂ C(spectrum ℂ T, ℂ) r)) v = r • v
    rw [AlgHomClass.commutes]
    rfl
  | id =>
    rw [cfcHom_id]
    exact he
  | star_id =>
    rw [map_star, cfcHom_id]
    change (adjoint T) v = conj μ • v
    rw [(isSelfAdjoint_iff').mp hT, hμ]
    exact he
  | add f g hf hg =>
    rw [map_add, add_apply, hf, hg]
    exact (add_smul (f z) (g z) v).symm
  | mul f g hf hg =>
    rw [map_mul]
    change (cfcHom hT.isStarNormal f) ((cfcHom hT.isStarNormal g) v) = (f z*g z) • v
    rw [hg, map_smul, hf, smul_smul]
    congr 1
    ring
  | frequently f hf =>
    have hclosed : IsClosed {g : C(spectrum ℂ T, ℂ) | (cfcHom hT.isStarNormal g) v = g z • v} := by
      apply isClosed_eq
      · have hc : Continuous (fun g : C(spectrum ℂ T, ℂ) => cfcHom hT.isStarNormal g) :=
          cfcHom_continuous hT.isStarNormal
        exact (ContinuousLinearMap.apply ℂ H v).continuous.comp hc
      · have hc : Continuous (fun g : C(spectrum ℂ T, ℂ) => g z) := continuous_eval_const z
        exact hc.smul continuous_const
    exact hclosed.mem_of_frequently_of_tendsto hf tendsto_id

lemma cfc_selfAdjoint_eigen (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) {μ : ℂ} {v : H}
    (he : T v = μ • v) (hv : v ≠ 0) {f : ℂ → ℂ} (hf : Continuous f) :
    cfc f T v = f μ • v := by
  rw [cfc_apply f T hT.isStarNormal hf.continuousOn]
  exact cfcHom_selfAdjoint_eigen T hT he hv ⟨_, hf.continuousOn.domRestrict⟩

lemma cfc_real_selfAdjoint_eigen (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) {μ : ℂ} {v : H}
    (he : T v = μ • v) (hv : v ≠ 0) {f : ℝ → ℝ} (hf : Continuous f) :
    cfc f T v = (f μ.re:ℂ) • v := by
  rw [cfc_real_eq_complex f hT]
  exact cfc_selfAdjoint_eigen T hT he hv (Complex.continuous_ofReal.comp (hf.comp Complex.continuous_re))

end HighDimPolya

end
end

/-! ## Reflection pinching and fractional operator concavity

This is infrastructure for compression Jensen. It is not a Dirichlet result.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Set
open scoped InnerProductSpace
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

instance reflection_realCFC : ContinuousFunctionalCalculus ℝ (G →L[ℂ] G) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

/-- The orthogonal reflection associated with an orthogonal projection. -/
def projectionReflection (Q : G →L[ℂ] G) : G →L[ℂ] G := (2:ℝ) • Q - 1

lemma projectionReflection_isSelfAdjoint (Q : G →L[ℂ] G) (hQ : IsSelfAdjoint Q) :
    IsSelfAdjoint (projectionReflection Q) := by
  unfold projectionReflection
  exact ((IsSelfAdjoint.all (2:ℝ)).smul hQ).sub (IsSelfAdjoint.one _)

omit [CompleteSpace G] in
lemma projectionReflection_square (Q : G →L[ℂ] G) (hQ : Q*Q=Q) :
    projectionReflection Q*projectionReflection Q = 1 := by
  unfold projectionReflection
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hQ]
  module

lemma projectionReflection_mem_unitary (Q : G →L[ℂ] G) (hQ : IsSelfAdjoint Q) (hQQ : Q*Q=Q) :
    projectionReflection Q ∈ unitary (G →L[ℂ] G) := by
  rw [Unitary.mem_iff, (projectionReflection_isSelfAdjoint Q hQ).star_eq]
  exact ⟨projectionReflection_square Q hQQ, projectionReflection_square Q hQQ⟩

lemma reflection_conjugate_rpow (Q M : G →L[ℂ] G) (hQ : IsSelfAdjoint Q) (hQQ : Q*Q=Q)
    (hM : 0 ≤ M) {θ : ℝ} (hθ : 0 ≤ θ) :
    CFC.rpow (projectionReflection Q*M*projectionReflection Q) θ =
      projectionReflection Q*CFC.rpow M θ*projectionReflection Q := by
  let S : unitary (G →L[ℂ] G) := ⟨projectionReflection Q, projectionReflection_mem_unitary Q hQ hQQ⟩
  let φ := Unitary.conjStarAlgAut ℂ (G →L[ℂ] G) S
  have hSM : 0 ≤ projectionReflection Q*M*projectionReflection Q :=
    (projectionReflection_isSelfAdjoint Q hQ).conjugate_nonneg hM
  have hφ : Continuous φ := by
    change Continuous (fun x : G →L[ℂ] G => projectionReflection Q*x*star (projectionReflection Q))
    fun_prop
  have he := StarAlgHomClass.map_cfc φ (fun x : ℝ => x^θ) M
    (Real.continuous_rpow_const hθ).continuousOn hφ
    (IsSelfAdjoint.of_nonneg hM) (IsSelfAdjoint.of_nonneg (show 0 ≤ φ M from by
      simpa only [φ, Unitary.conjStarAlgAut_apply, S, (projectionReflection_isSelfAdjoint Q hQ).star_eq] using hSM))
  rw [← CFC.rpow_eq_cfc_real hM, ← CFC.rpow_eq_cfc_real (show 0 ≤ φ M from by
    simpa only [φ, Unitary.conjStarAlgAut_apply, S, (projectionReflection_isSelfAdjoint Q hQ).star_eq] using hSM)] at he
  simpa only [CFC.rpow_eq_pow, φ, Unitary.conjStarAlgAut_apply, S,
    (projectionReflection_isSelfAdjoint Q hQ).star_eq] using he.symm

lemma reflection_pinching_rpow_le (Q M : G →L[ℂ] G) (hQ : IsSelfAdjoint Q) (hQQ : Q*Q=Q)
    (hM : 0 ≤ M) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    (1/2:ℝ) • CFC.rpow M θ + (1/2:ℝ) •
      (projectionReflection Q*CFC.rpow M θ*projectionReflection Q) ≤
      CFC.rpow ((1/2:ℝ) • M+(1/2:ℝ) • (projectionReflection Q*M*projectionReflection Q)) θ := by
  have hSM : 0 ≤ projectionReflection Q*M*projectionReflection Q :=
    (projectionReflection_isSelfAdjoint Q hQ).conjugate_nonneg hM
  have hh := (CFC.concaveOn_rpow (A := G →L[ℂ] G) hθ).2 hM hSM
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+(1/2:ℝ)=1)
  change (1/2:ℝ) • CFC.rpow M θ + (1/2:ℝ) • CFC.rpow
    (projectionReflection Q*M*projectionReflection Q) θ ≤ CFC.rpow
      ((1/2:ℝ) • M+(1/2:ℝ) • (projectionReflection Q*M*projectionReflection Q)) θ at hh
  rw [reflection_conjugate_rpow Q M hQ hQQ hM hθ.1] at hh
  exact hh

omit [CompleteSpace G] in
/-- The pinched operator removes only the two off-diagonal blocks. -/
lemma projectionReflection_pinching (Q M : G →L[ℂ] G) :
    (1/2:ℝ) • M+(1/2:ℝ) • (projectionReflection Q*M*projectionReflection Q) =
      Q*M*Q+(1-Q)*M*(1-Q) := by
  unfold projectionReflection
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

omit [CompleteSpace G] in
lemma projectionReflection_on_range (Q : G →L[ℂ] G) {v : G} (hv : Q v=v) :
    projectionReflection Q v = v := by
  change (2:ℝ) • Q v-v = v
  rw [hv]
  module

omit [CompleteSpace G] in
/-- Eigenvectors of the compressed block are genuine eigenvectors of the
pinched full operator, with exactly the same eigenvalue. -/
lemma reflection_pinching_eigen (Q M : G →L[ℂ] G) {v : G} {μ : ℂ}
    (hv : Q v=v) (he : Q (M v)=μ • v) :
    ((1/2:ℝ) • M+(1/2:ℝ) • (projectionReflection Q*M*projectionReflection Q)) v=μ • v := by
  rw [projectionReflection_pinching]
  change Q (M (Q v))+(1-Q) (M ((1-Q) v))=μ • v
  rw [hv, he]
  have hz : (1-Q) v=0 := by change v-Q v=0; rw [hv, sub_self]
  rw [hz, map_zero, map_zero, add_zero]

lemma reflection_pinching_nonneg (Q M : G →L[ℂ] G) (hQ : IsSelfAdjoint Q) (hM : 0 ≤ M) :
    0 ≤ (1/2:ℝ) • M+(1/2:ℝ) • (projectionReflection Q*M*projectionReflection Q) := by
  apply add_nonneg
  · exact smul_nonneg (by norm_num) hM
  · exact smul_nonneg (by norm_num) ((projectionReflection_isSelfAdjoint Q hQ).conjugate_nonneg hM)

lemma reflection_pinching_fractional_eigen (Q M : G →L[ℂ] G) (hQ : IsSelfAdjoint Q)
    (hM : 0 ≤ M) {v : G} (hv : v ≠ 0) {μ : ℂ} (he : Q v=v) (heM : Q (M v)=μ • v)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    CFC.rpow ((1/2:ℝ) • M+(1/2:ℝ) • (projectionReflection Q*M*projectionReflection Q)) θ v =
      ((μ.re^θ : ℝ) : ℂ) • v := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real (reflection_pinching_nonneg Q M hQ hM)]
  exact cfc_real_selfAdjoint_eigen _ (IsSelfAdjoint.of_nonneg (reflection_pinching_nonneg Q M hQ hM))
    (reflection_pinching_eigen Q M he heM) hv (Real.continuous_rpow_const hθ)

/-- Compression Jensen on every genuine compressed eigenvector. The proof
uses reflection pinching, hence no assumed resolvent or Jensen estimate. -/
lemma compression_fractional_eigen_inner_le (Q M : G →L[ℂ] G) (hQ : IsSelfAdjoint Q)
    (hQQ : Q*Q=Q) (hM : 0 ≤ M) {v : G} (hv : v ≠ 0) {μ : ℂ}
    (he : Q v=v) (heM : Q (M v)=μ • v) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    Complex.re ⟪CFC.rpow M θ v,v⟫_ℂ ≤ μ.re^θ*‖v‖^2 := by
  have hh := reflection_pinching_rpow_le Q M hQ hQQ hM hθ
  have hn := (ContinuousLinearMap.le_def.mp hh).re_inner_nonneg_left v
  have hS := (isSelfAdjoint_iff').mp (projectionReflection_isSelfAdjoint Q hQ)
  have hSv := projectionReflection_on_range Q he
  have hi : ⟪projectionReflection Q (CFC.rpow M θ (projectionReflection Q v)),v⟫_ℂ =
      ⟪CFC.rpow M θ v,v⟫_ℂ := by
    rw [← hS, adjoint_inner_left, hS, hSv]
  change 0 ≤ RCLike.re ⟪
    CFC.rpow ((1/2:ℝ) • M+(1/2:ℝ) • (projectionReflection Q*M*projectionReflection Q)) θ v-
      ((1/2:ℝ) • CFC.rpow M θ v+(1/2:ℝ) •
        projectionReflection Q (CFC.rpow M θ (projectionReflection Q v))),v⟫_ℂ at hn
  rw [reflection_pinching_fractional_eigen Q M hQ hM hv he heM hθ.1,
    inner_sub_left, inner_add_left,
    inner_smul_left_eq_smul (CFC.rpow M θ v) v (1/2:ℝ),
    inner_smul_left_eq_smul (projectionReflection Q (CFC.rpow M θ (projectionReflection Q v))) v (1/2:ℝ),
    hi, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K] at hn
  change 0 ≤ Complex.re ((((μ.re^θ : ℝ):ℂ)*((‖v‖:ℂ)^2))-
    ((1/2:ℝ) • ⟪CFC.rpow M θ v,v⟫_ℂ+(1/2:ℝ) • ⟪CFC.rpow M θ v,v⟫_ℂ)) at hn
  rw [Complex.sub_re, Complex.add_re] at hn
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    ← Complex.ofReal_pow, zero_mul, mul_zero, sub_zero] at hn
  change 0 ≤ μ.re^θ*‖v‖^2-((1/2:ℝ)*Complex.re ⟪CFC.rpow M θ v,v⟫_ℂ+
    (1/2:ℝ)*Complex.re ⟪CFC.rpow M θ v,v⟫_ℂ) at hn
  linarith only [hn]

end HighDimPolya

end
end

/-! ## Full fractional compression Jensen on an Hilbert eigenbasis

The input eigenbasis is a typing/representation datum for this general
infrastructure theorem. Source-facing instances must construct it.
-/

public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Set
open scoped InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

lemma isometric_inclusion_projection_mul (U : H →ₗᵢ[ℂ] G) :
    (U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)).comp
      (U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)) =
        U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap) := by
  have hU := (isometry_iff_adjoint_comp_self U.toContinuousLinearMap).mp U.isometry
  rw [comp_assoc, ← comp_assoc (adjoint U.toContinuousLinearMap), hU]
  rfl

lemma cfc_pinching_intertwines_basis {ι : Type*} (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    (hM : 0 ≤ M) (b : HilbertBasis ι ℂ H) (a : ι → ℂ)
    (he : ∀ i, adjoint U.toContinuousLinearMap (M (U (b i)))=a i • b i)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    (CFC.rpow ((1/2:ℝ) • M+(1/2:ℝ) •
      (projectionReflection (U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap))*M*
        projectionReflection (U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)))) θ).comp
      U.toContinuousLinearMap =
      U.toContinuousLinearMap.comp (CFC.rpow
        ((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)) θ) := by
  let Q := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
  have hQ : IsSelfAdjoint Q := (isPositive_self_comp_adjoint _).isSelfAdjoint
  have hC : 0 ≤ (adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap) :=
    nonneg_iff_isPositive.mpr (nonneg_iff_isPositive.mp hM |>.adjoint_conj U.toContinuousLinearMap)
  have hU := (isometry_iff_adjoint_comp_self U.toContinuousLinearMap).mp U.isometry
  have hbext {S T : H →L[ℂ] G} (heq : ∀ i, S (b i)=T (b i)) : S=T := by
    apply ContinuousLinearMap.ext
    intro u
    have hS := ((b.hasSum_repr u).mapL S).tsum_eq
    have hT := ((b.hasSum_repr u).mapL T).tsum_eq
    rw [← hS, ← hT]
    apply tsum_congr
    intro i
    rw [map_smul, map_smul, heq]
  apply hbext
  intro i
  have hb : b i ≠ 0 := by
    intro hz
    have hn := b.orthonormal.norm_eq_one i
    rw [hz, norm_zero] at hn
    norm_num at hn
  have hv : U (b i) ≠ 0 := fun hz => hb (U.injective (by simpa using hz))
  have hQv : Q (U (b i))=U (b i) := by
    change U (adjoint U.toContinuousLinearMap (U (b i))) = _
    have h := congrArg (fun T : H →L[ℂ] H => T (b i)) hU
    change adjoint U.toContinuousLinearMap (U (b i))=b i at h
    rw [h]
  have hQe : Q (M (U (b i)))=a i • U (b i) := by
    change U (adjoint U.toContinuousLinearMap (M (U (b i)))) = _
    rw [he, map_smul]
  have h1 := reflection_pinching_fractional_eigen Q M hQ hM hv hQv hQe hθ
  have h2 := cfc_real_selfAdjoint_eigen
    ((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap))
    (IsSelfAdjoint.of_nonneg hC) (he i) hb (Real.continuous_rpow_const hθ)
  rw [← CFC.rpow_eq_cfc_real hC] at h2
  change CFC.rpow ((1/2:ℝ) • M+(1/2:ℝ) • (projectionReflection Q*M*projectionReflection Q)) θ (U (b i)) =
    U (CFC.rpow ((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)) θ (b i))
  rw [h1]
  change _ = U ((((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap))^θ) (b i))
  rw [h2, map_smul]

/-- Full operator compression Jensen, proved by reflection pinching and a
constructed Hilbert eigenbasis, rather than by an assumed Jensen bound. -/
lemma compression_fractional_jensen {ι : Type*} (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    (hM : 0 ≤ M) (b : HilbertBasis ι ℂ H) (a : ι → ℂ)
    (he : ∀ i, adjoint U.toContinuousLinearMap (M (U (b i)))=a i • b i)
    {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    (adjoint U.toContinuousLinearMap).comp ((CFC.rpow M θ).comp U.toContinuousLinearMap) ≤
      CFC.rpow ((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)) θ := by
  let Q := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
  have hQ : IsSelfAdjoint Q := (isPositive_self_comp_adjoint _).isSelfAdjoint
  have hQQ : Q*Q=Q := isometric_inclusion_projection_mul U
  have hU := (isometry_iff_adjoint_comp_self U.toContinuousLinearMap).mp U.isometry
  have hQU : Q.comp U.toContinuousLinearMap=U.toContinuousLinearMap := by
    dsimp [Q]
    rw [comp_assoc, hU]
    rfl
  have hSU : (projectionReflection Q).comp U.toContinuousLinearMap=U.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    apply projectionReflection_on_range
    exact congrArg (fun T : H →L[ℂ] G => T u) hQU
  have hS := (isSelfAdjoint_iff').mp (projectionReflection_isSelfAdjoint Q hQ)
  have hUS : (adjoint U.toContinuousLinearMap).comp (projectionReflection Q)=adjoint U.toContinuousLinearMap := by
    have h := congrArg adjoint hSU
    simpa only [adjoint_comp, hS] using h
  have hh := reflection_pinching_rpow_le Q M hQ hQQ hM hθ
  have hp := (ContinuousLinearMap.le_def.mp hh).adjoint_conj U.toContinuousLinearMap
  have hJ := cfc_pinching_intertwines_basis U M hM b a he hθ.1
  change (CFC.rpow ((1/2:ℝ) • M+(1/2:ℝ) • (projectionReflection Q*M*projectionReflection Q)) θ).comp
    U.toContinuousLinearMap = U.toContinuousLinearMap.comp (CFC.rpow
      ((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)) θ) at hJ
  have heq : (adjoint U.toContinuousLinearMap).comp
    (((CFC.rpow ((1/2:ℝ) • M+(1/2:ℝ) • (projectionReflection Q*M*projectionReflection Q)) θ)-
      ((1/2:ℝ) • CFC.rpow M θ+(1/2:ℝ) • (projectionReflection Q*CFC.rpow M θ*projectionReflection Q))).comp
        U.toContinuousLinearMap) =
      CFC.rpow ((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)) θ-
        (adjoint U.toContinuousLinearMap).comp ((CFC.rpow M θ).comp U.toContinuousLinearMap) := by
    rw [sub_comp, comp_sub, hJ, ← comp_assoc, hU]
    change _ - _ = _
    rw [add_comp, comp_add, smul_comp, comp_smul, smul_comp, comp_smul]
    have hT : (adjoint U.toContinuousLinearMap).comp
        ((projectionReflection Q*CFC.rpow M θ*projectionReflection Q).comp U.toContinuousLinearMap) =
        (adjoint U.toContinuousLinearMap).comp ((CFC.rpow M θ).comp U.toContinuousLinearMap) := by
      change (adjoint U.toContinuousLinearMap).comp
        (((projectionReflection Q).comp (CFC.rpow M θ)).comp ((projectionReflection Q).comp U.toContinuousLinearMap)) = _
      rw [hSU, ← comp_assoc, ← comp_assoc, hUS, comp_assoc]
    rw [hT]
    change CFC.rpow ((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)) θ-
      ((1/2:ℝ) • ((adjoint U.toContinuousLinearMap).comp ((CFC.rpow M θ).comp U.toContinuousLinearMap))+
        (1/2:ℝ) • ((adjoint U.toContinuousLinearMap).comp ((CFC.rpow M θ).comp U.toContinuousLinearMap))) = _
    module
  have hn : 0 ≤ (adjoint U.toContinuousLinearMap).comp
    (((CFC.rpow ((1/2:ℝ) • M+(1/2:ℝ) • (projectionReflection Q*M*projectionReflection Q)) θ)-
      ((1/2:ℝ) • CFC.rpow M θ+(1/2:ℝ) • (projectionReflection Q*CFC.rpow M θ*projectionReflection Q))).comp
        U.toContinuousLinearMap) := nonneg_iff_isPositive.mpr hp
  rw [heq] at hn
  exact sub_nonneg.mp hn

end HighDimPolya

end
end

/-! ## Lipschitz error in the eigenvector spectral measures

These integral bounds are the scalar spectral-measure ingredient of the HS
functional-calculus comparison; no unproved functional calculus is assumed.
-/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace ENNReal NNReal

lemma radialEigenMeasure_lipschitz_pointwise {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs)
    {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) (ξ : Ambient d) :
    (h (radialSymbol d ξ)-h i.1.re)^2 ≤ (L:ℝ)^2 * (radialSymbol d ξ-i.1.re)^2 := by
  have hb := hh.dist_le_mul (radialSymbol d ξ) i.1.re
  rw [Real.dist_eq, Real.dist_eq] at hb
  have he := pow_le_pow_left₀ (abs_nonneg _) hb 2
  simpa only [sq_abs, mul_pow] using he

lemma integrable_radialEigenMeasure_lipschitz {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs)
    {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    Integrable (fun ξ => (h (radialSymbol d ξ)-h i.1.re)^2) (radialEigenMeasure hs i) := by
  refine ((integrable_radialSymbol_variance hs i).const_mul ((L:ℝ)^2)).mono' ?_ ?_
  · exact ((hh.continuous.comp (radialSymbol_continuous d)).sub continuous_const).pow 2 |>.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro ξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact radialEigenMeasure_lipschitz_pointwise hs i hh ξ

lemma radialEigenMeasure_lipschitz_error {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs)
    {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    (∫ ξ, (h (radialSymbol d ξ)-h i.1.re)^2 ∂radialEigenMeasure hs i) ≤
      (L:ℝ)^2 * (∫ ξ, (radialSymbol d ξ-i.1.re)^2 ∂radialEigenMeasure hs i) := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_radialEigenMeasure_lipschitz hs i hh)
    ((integrable_radialSymbol_variance hs i).const_mul ((L:ℝ)^2))
    (radialEigenMeasure_lipschitz_pointwise hs i hh)

lemma radialEigenMeasure_lipschitz_errors_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    Summable (fun i : RadialEigenIndex hs =>
      ∫ ξ, (h (radialSymbol d ξ)-h i.1.re)^2 ∂radialEigenMeasure hs i) :=
  ((radialEigenMeasure_variance_summable hs).mul_left ((L:ℝ)^2)).of_nonneg_of_le
    (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun i => radialEigenMeasure_lipschitz_error hs i hh)

/-- The sum of the spectral-measure errors is at most L² times the
compression variance. -/
lemma radialEigenMeasure_lipschitz_errors_sum {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    (∑' i : RadialEigenIndex hs, ∫ ξ, (h (radialSymbol d ξ)-h i.1.re)^2 ∂radialEigenMeasure hs i) ≤
      (L:ℝ)^2 * radialSecondTraceLoss hs (radialEigenbasis hs) := by
  rw [← radialEigenMeasure_variance_sum hs, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun i => radialEigenMeasure_lipschitz_error hs i hh)
    (radialEigenMeasure_lipschitz_errors_summable hs hh)
    ((radialEigenMeasure_variance_summable hs).mul_left ((L:ℝ)^2))

end HighDimPolya

end
end

/-! ## Operator realization of the Lipschitz spectral comparison

The eigenwise operator has a proved unique bounded realization on the actual
compression eigenbasis; comparison with Mathlib's cfc is kept separate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal

instance domainL2_realContinuousFunctionalCalculus {d : ℕ} (Ω : Set (Ambient d)) :
    ContinuousFunctionalCalculus ℝ (ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω) IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ (ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω) IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω)

lemma lipschitz_value_bound {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h)
    {x C : ℝ} (_hC : 0 ≤ C) (hx : ‖x‖ ≤ C) : ‖h x‖ ≤ ‖h 0‖ + (L:ℝ)*C := by
  have hb := hh.dist_le_mul x 0
  rw [dist_zero_right] at hb
  rw [dist_eq_norm] at hb
  have hn : ‖h x‖ ≤ ‖h x-h 0‖ + ‖h 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (h x-h 0) (h 0)
  have he := mul_le_mul_of_nonneg_left hx L.coe_nonneg
  linarith only [hb, hn, he]

lemma radial_composed_symbol_memLp {d : ℕ} {h : ℝ → ℝ} {L : ℝ≥0}
    (hh : LipschitzWith L h) : MemLp (fun ξ : Ambient d => (h (radialSymbol d ξ):ℂ)) ⊤
      (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.comp (hh.continuous.comp (radialSymbol_continuous d))).aestronglyMeasurable
    (‖h 0‖+(L:ℝ)*profile ((d:ℝ)/2))
  apply Filter.Eventually.of_forall
  intro ξ
  change ‖(h (radialSymbol d ξ):ℂ)‖ ≤ _
  rw [Complex.norm_real]
  apply lipschitz_value_bound hh (profile_pos _).le
  rw [Real.norm_of_nonneg (radialSymbol_pos d ξ).le]
  exact radialSymbol_le d ξ

def radialComposedSymbolTop {d : ℕ} {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (radial_composed_symbol_memLp hh).toLp (fun ξ => (h (radialSymbol d ξ):ℂ))

lemma radialComposedSymbolTop_coeFn {d : ℕ} {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    (radialComposedSymbolTop hh : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (h (radialSymbol d ξ):ℂ) := (radial_composed_symbol_memLp hh).coeFn_toLp

lemma radial_spectral_weights_bound {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h)
    (i : RadialEigenIndex hs) : ‖(h i.1.re:ℂ)‖ ≤
      ‖h 0‖+(L:ℝ)*‖domainMultiplierCompression hs (radialSymbolTop d)‖ := by
  rw [Complex.norm_real]
  apply lipschitz_value_bound hh (norm_nonneg _)
  rw [Real.norm_of_nonneg (radialEigenbasis_nonneg hs i), ← radialEigenbasis_norm_eq_real hs i]
  exact radialEigenbasis_norm hs i

/-- Bounded eigenwise realization on the compressed multiplier. -/
def radialSpectralFunction {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  hilbertBasisMultiplier (radialEigenbasis hs) (fun i => (h i.1.re:ℂ))
    (add_nonneg (norm_nonneg _) (mul_nonneg L.coe_nonneg (norm_nonneg _)))
    (radial_spectral_weights_bound hs hh)

lemma radialSpectralFunction_eigen {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h)
    (i : RadialEigenIndex hs) : radialSpectralFunction hs hh (radialEigenbasis hs i) =
      (h i.1.re:ℂ) • radialEigenbasis hs i := hilbertBasisMultiplier_eigen _ _ _ _ i

lemma radialSpectralFunction_unique {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h)
    (T : ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω)
    (hT : ∀ i : RadialEigenIndex hs, T (radialEigenbasis hs i) = (h i.1.re:ℂ) • radialEigenbasis hs i) :
    T = radialSpectralFunction hs hh := by
  apply hilbertBasis_ext_operator (radialEigenbasis hs)
  intro i
  rw [hT, radialSpectralFunction_eigen]

/-- Difference between the free and eigenwise spectral multiplier on
the Fourier-included domain space. -/
def radialSpectralError {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    ComplexDomainL2 Ω →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (boundedMultiplier (angularFrequencyMeasure d) (radialComposedSymbolTop hh)).comp
      (domainFourierIsometry hs).toContinuousLinearMap -
    (domainFourierIsometry hs).toContinuousLinearMap.comp (radialSpectralFunction hs hh)

lemma radialSpectralError_eigen_coeFn {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h)
    (i : RadialEigenIndex hs) :
    (radialSpectralError hs hh (radialEigenbasis hs i) : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ((h (radialSymbol d ξ)-h i.1.re:ℝ):ℂ) *
        domainFourierIsometry hs (radialEigenbasis hs i) ξ := by
  have he : radialSpectralError hs hh (radialEigenbasis hs i) =
      boundedMultiplier (angularFrequencyMeasure d) (radialComposedSymbolTop hh)
        (domainFourierIsometry hs (radialEigenbasis hs i)) -
        (h i.1.re:ℂ) • domainFourierIsometry hs (radialEigenbasis hs i) := by
    rw [radialSpectralError, sub_apply, comp_apply, comp_apply, radialSpectralFunction_eigen, map_smul]
    rfl
  rw [he]
  let u := domainFourierIsometry hs (radialEigenbasis hs i)
  let m := boundedMultiplier (angularFrequencyMeasure d) (radialComposedSymbolTop hh) u
  filter_upwards [Lp.coeFn_sub m ((h i.1.re:ℂ) • u), boundedMultiplier_coeFn (angularFrequencyMeasure d)
    (radialComposedSymbolTop hh) u,
    Lp.coeFn_smul (h i.1.re:ℂ) u,
    radialComposedSymbolTop_coeFn hh] with ξ hsub hm hsm hc
  rw [hsub]
  change boundedMultiplier (angularFrequencyMeasure d) (radialComposedSymbolTop hh)
    (domainFourierIsometry hs (radialEigenbasis hs i)) ξ -
    ((h i.1.re:ℂ) • domainFourierIsometry hs (radialEigenbasis hs i)) ξ = _
  rw [hm, hsm]
  change radialComposedSymbolTop hh ξ * domainFourierIsometry hs (radialEigenbasis hs i) ξ -
    (h i.1.re:ℂ) * domainFourierIsometry hs (radialEigenbasis hs i) ξ = _
  rw [hc, Complex.ofReal_sub, sub_mul]

lemma radialSpectralError_eigen_energy {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h)
    (i : RadialEigenIndex hs) : ‖radialSpectralError hs hh (radialEigenbasis hs i)‖^2 =
      ∫ ξ, (h (radialSymbol d ξ)-h i.1.re)^2 ∂radialEigenMeasure hs i := by
  rw [sq_norm_L2_eq_integral, integral_radialEigenMeasure]
  apply integral_congr_ae
  filter_upwards [radialSpectralError_eigen_coeFn hs hh i] with ξ hx
  rw [hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma radialSpectralError_energy {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    hilbertSchmidtEnergy (radialSpectralError hs hh) (radialEigenbasis hs) =
      ENNReal.ofReal (∑' i : RadialEigenIndex hs,
        ∫ ξ, (h (radialSymbol d ξ)-h i.1.re)^2 ∂radialEigenMeasure hs i) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (radialEigenMeasure_lipschitz_errors_summable hs hh)]
  unfold hilbertSchmidtEnergy
  apply tsum_congr
  intro i
  rw [radialSpectralError_eigen_energy]

/-- Hilbert–Schmidt energy comparison for the compressed operators. -/
lemma radialSpectralError_energy_le {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    hilbertSchmidtEnergy (radialSpectralError hs hh) (radialEigenbasis hs) ≤
      ENNReal.ofReal ((L:ℝ)^2 * radialSecondTraceLoss hs (radialEigenbasis hs)) := by
  rw [radialSpectralError_energy]
  exact ENNReal.ofReal_le_ofReal (radialEigenMeasure_lipschitz_errors_sum hs hh)

/-- Full-frequency extension of the eigenwise spectral function, exactly as
in the manuscript, including h(0)≠0: extend on the Fourier domain range only. -/
def radialExtendedSpectralFunction {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (domainFourierIsometry hs).toContinuousLinearMap.comp ((radialSpectralFunction hs hh).comp
    (adjoint (domainFourierIsometry hs).toContinuousLinearMap))

lemma radialSpectralError_extension {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    (radialSpectralError hs hh).comp (adjoint (domainFourierIsometry hs).toContinuousLinearMap) =
      (boundedMultiplier (angularFrequencyMeasure d) (radialComposedSymbolTop hh)).comp
        (domainFourierProjection hs) - radialExtendedSpectralFunction hs hh := by
  apply ContinuousLinearMap.ext
  intro v
  change boundedMultiplier (angularFrequencyMeasure d) (radialComposedSymbolTop hh)
    (domainFourierIsometry hs (adjoint (domainFourierIsometry hs).toContinuousLinearMap v)) -
    domainFourierIsometry hs (radialSpectralFunction hs hh
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap v)) = _
  rfl

/-- The full-frequency operator error has the same HS energy as the
error on the included domain Hilbert space. -/
lemma radialExtendedSpectralFunction_energy_le {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) {κ : Type*}
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d) (radialComposedSymbolTop hh)).comp
      (domainFourierProjection hs) - radialExtendedSpectralFunction hs hh) c ≤
      ENNReal.ofReal ((L:ℝ)^2 * radialSecondTraceLoss hs (radialEigenbasis hs)) := by
  rw [← radialSpectralError_extension hs hh,
    hilbertSchmidtEnergy_comp_isometry_adjoint _ (domainFourierIsometry hs) (radialEigenbasis hs) c]
  exact radialSpectralError_energy_le hs hh

lemma radialExtendedSpectralFunction_error_finite {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) {κ : Type*}
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d) (radialComposedSymbolTop hh)).comp
      (domainFourierProjection hs) - radialExtendedSpectralFunction hs hh) c < ⊤ :=
  (radialExtendedSpectralFunction_energy_le hs hh c).trans_lt ENNReal.ofReal_lt_top

/-- The full-frequency Lipschitz error is at most half the commutator
energy. -/
lemma radialExtendedSpectralFunction_energy_commutator {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) {κ : Type*}
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d) (radialComposedSymbolTop hh)).comp
      (domainFourierProjection hs) - radialExtendedSpectralFunction hs hh) c ≤
      ENNReal.ofReal ((L:ℝ)^2/2) *
        hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbolTop d)) c := by
  have he : ENNReal.ofReal ((L:ℝ)^2 * radialSecondTraceLoss hs (radialEigenbasis hs)) =
      ENNReal.ofReal ((L:ℝ)^2/2) *
        hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbolTop d)) c := by
    rw [← radialSecondTraceLoss_commutator hs (radialEigenbasis hs) c]
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (L:ℝ)^2/2)]
    congr 1
    ring
  exact (radialExtendedSpectralFunction_energy_le hs hh c).trans_eq he

/-- An eigenwise realization of the identity scalar function is exactly the
original compressed multiplier, not a surrogate operator. -/
lemma radialSpectralFunction_id {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {L : ℝ≥0} (hh : LipschitzWith L (fun x : ℝ => x)) :
    radialSpectralFunction hs hh = domainMultiplierCompression hs (radialSymbolTop d) := by
  apply hilbertBasis_ext_operator (radialEigenbasis hs)
  intro i
  rw [radialSpectralFunction_eigen, radialEigenbasis_eigen]
  have he : (i.1.re:ℂ) = i.1 := Complex.conj_eq_iff_re.mp (radialEigenbasis_real hs i)
  rw [he]

lemma radialSpectralFunction_const {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (a : ℝ) {L : ℝ≥0}
    (hh : LipschitzWith L (fun _ : ℝ => a)) :
    radialSpectralFunction hs hh = (a:ℂ) • ContinuousLinearMap.id ℂ (ComplexDomainL2 Ω) := by
  apply hilbertBasis_ext_operator (radialEigenbasis hs)
  intro i
  rw [radialSpectralFunction_eigen]
  rfl

/-- The bounded eigenwise realization is exactly Mathlib's real continuous
functional calculus of the radial compressed multiplier. -/
lemma radialSpectralFunction_eq_cfc {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    radialSpectralFunction hs hh = cfc (p := IsSelfAdjoint) h (domainMultiplierCompression hs (radialSymbolTop d)) := by
  apply hilbertBasis_ext_operator (radialEigenbasis hs)
  intro i
  rw [radialSpectralFunction_eigen]
  apply (cfc_real_selfAdjoint_eigen _ (radial_compression_isSelfAdjoint hs)
    (radialEigenbasis_eigen hs i) ?_ hh.continuous).symm
  intro hz
  have hn := (radialEigenbasis hs).orthonormal.norm_eq_one i
  rw [hz, norm_zero] at hn
  norm_num at hn

/-- All-frequency HS comparison with Mathlib continuous functional
calculus, before the paper-specific dimension-uniform CWα upper bound. -/
lemma radial_cfc_energy_commutator {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) {κ : Type*}
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d) (radialComposedSymbolTop hh)).comp
      (domainFourierProjection hs) - (domainFourierIsometry hs).toContinuousLinearMap.comp
      ((cfc (p := IsSelfAdjoint) h (domainMultiplierCompression hs (radialSymbolTop d))).comp
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap))) c ≤
      ENNReal.ofReal ((L:ℝ)^2/2) *
        hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbolTop d)) c := by
  rw [← radialSpectralFunction_eq_cfc hs hh]
  exact radialExtendedSpectralFunction_energy_commutator hs hh c

end HighDimPolya

end
end

/-! ## Fractional Jensen instantiated at the radial compression -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

instance frequency_realCFC (d : ℕ) : ContinuousFunctionalCalculus ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

lemma radial_fractional_compression_jensen {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    (adjoint (domainFourierIsometry hs).toContinuousLinearMap).comp
      ((CFC.rpow (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)) θ).comp
        (domainFourierIsometry hs).toContinuousLinearMap) ≤
      CFC.rpow (domainMultiplierCompression hs (radialSymbolTop d)) θ := by
  apply compression_fractional_jensen (domainFourierIsometry hs)
    (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d))
    (nonneg_iff_isPositive.mpr (radial_multiplier_isPositive d))
    (radialEigenbasis hs) (fun i => i.1) ?_ hθ
  intro i
  exact radialEigenbasis_eigen hs i

lemma radialFractional_cfc_eigen {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {θ : ℝ} (hθ : 0 ≤ θ) (i : RadialEigenIndex hs) :
    CFC.rpow (domainMultiplierCompression hs (radialSymbolTop d)) θ (radialEigenbasis hs i) =
      ((i.1.re^θ : ℝ):ℂ) • radialEigenbasis hs i := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real (nonneg_iff_isPositive.mpr (radial_compression_isPositive hs))]
  exact cfc_real_selfAdjoint_eigen _ (radial_compression_isSelfAdjoint hs)
    (radialEigenbasis_eigen hs i) (fun hz => by
      have hn := (radialEigenbasis hs).orthonormal.norm_eq_one i
      rw [hz, norm_zero] at hn
      norm_num at hn) (Real.continuous_rpow_const hθ)

lemma radialFractional_cfc_column_sq {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    ‖CFC.rpow (domainMultiplierCompression hs (radialSymbolTop d)) (3/4) (radialEigenbasis hs i)‖^2 =
      i.1.re^(3/2:ℝ) := by
  rw [radialFractional_cfc_eigen hs (by norm_num : (0:ℝ) ≤ 3/4), norm_smul,
    (radialEigenbasis hs).orthonormal.norm_eq_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (radialEigenbasis_nonneg hs i) _)]
  rw [← Real.rpow_mul_natCast (radialEigenbasis_nonneg hs i) (3/4) 2]
  norm_num

end HighDimPolya

end
end

/-! ## Pointwise norm control and algebra laws for L² multipliers -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
variable {X : Type*} [MeasurableSpace X]

lemma boundedMultiplier_norm_le (μ : Measure X) (h : Lp ℂ ⊤ μ) {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ᵐ x ∂μ, ‖h x‖ ≤ C) : ‖boundedMultiplier μ h‖ ≤ C := by
  apply opNorm_le_bound _ hC
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hh, boundedMultiplier_coeFn μ h u] with x hx hmu
  rw [hmu, norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

lemma boundedMultiplier_real_smul (μ : Measure X) (h : Lp ℂ ⊤ μ) (r : ℝ) :
    boundedMultiplier μ (r • h) = r • boundedMultiplier μ h := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn μ (r • h) u,
    boundedMultiplier_coeFn μ h u, Lp.coeFn_smul r h,
    Lp.coeFn_smul r (boundedMultiplier μ h u)] with x ha hb hc hd
  change boundedMultiplier μ (r • h) u x = (r • boundedMultiplier μ h u) x
  rw [ha, hd, Pi.smul_apply, hb, hc, Pi.smul_apply]
  exact smul_mul_assoc r (h x) (u x)

lemma boundedMultiplier_const_apply (μ : Measure X) (h : Lp ℂ ⊤ μ) (r : ℂ)
    (hh : (h : X → ℂ) =ᵐ[μ] fun _ => r) : boundedMultiplier μ h = r • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn μ h u, hh, Lp.coeFn_smul r u] with x hx hr hru
  change boundedMultiplier μ h u x = (r • u) x
  rw [hx, hr, hru]
  rfl

lemma boundedMultiplier_comp_of_ae (μ : Measure X) (h k l : Lp ℂ ⊤ μ)
    (hl : (l : X → ℂ) =ᵐ[μ] fun x => h x*k x) :
    boundedMultiplier μ l = (boundedMultiplier μ h).comp (boundedMultiplier μ k) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn μ l u,
    boundedMultiplier_coeFn μ h (boundedMultiplier μ k u), boundedMultiplier_coeFn μ k u,
    hl] with x hlx hhx hkx hlv
  change boundedMultiplier μ l u x = boundedMultiplier μ h (boundedMultiplier μ k u) x
  rw [hlx, hhx, hkx, hlv, mul_assoc]

end HighDimPolya

end
end

/-! ## Fractional multipliers identified with operator powers

Positive square-root uniqueness avoids any assumption about the spectrum of
multiplication on a noncompact frequency space.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

instance frequency_real_smulComm (d : ℕ) : SMulCommClass ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) where
  smul_comm r A B := by
    apply ContinuousLinearMap.ext
    intro u
    change r • A (B u) = A (r • B u)
    exact (A.map_smul_of_tower r (B u)).symm

instance frequency_real_scalarTower (d : ℕ) : IsScalarTower ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) where
  smul_assoc r A B := by
    apply ContinuousLinearMap.ext
    intro u
    rfl

lemma radialPower_memLp_top (d : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    MemLp (fun ξ : Ambient d => ((radialSymbol d ξ^θ : ℝ) : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  have hc : Continuous (fun ξ : Ambient d => ((radialSymbol d ξ^θ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hθ).comp (radialSymbol_continuous d))
  apply memLp_top_of_bound hc.aestronglyMeasurable (profile ((d:ℝ)/2)^θ)
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (radialSymbol_pos d ξ).le θ)]
  exact Real.rpow_le_rpow (radialSymbol_pos d ξ).le (radialSymbol_le d ξ) hθ

def radialPowerTop (d : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (radialPower_memLp_top d hθ).toLp (fun ξ => ((radialSymbol d ξ^θ : ℝ) : ℂ))

lemma radialPowerTop_coeFn (d : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (radialPowerTop d hθ : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ((radialSymbol d ξ^θ : ℝ) : ℂ) := (radialPower_memLp_top d hθ).coeFn_toLp

lemma radialPowerTop_mul (d : ℕ) {θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η) :
    boundedMultiplier (angularFrequencyMeasure d) (radialPowerTop d (add_nonneg hθ hη)) =
      boundedMultiplier (angularFrequencyMeasure d) (radialPowerTop d hθ) *
        boundedMultiplier (angularFrequencyMeasure d) (radialPowerTop d hη) := by
  apply boundedMultiplier_comp_of_ae
  filter_upwards [radialPowerTop_coeFn d (add_nonneg hθ hη),
    radialPowerTop_coeFn d hθ, radialPowerTop_coeFn d hη] with ξ ha hb hc
  rw [ha, hb, hc, Real.rpow_add (radialSymbol_pos d ξ), Complex.ofReal_mul]

lemma radialPower_multiplier_positive (d : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (boundedMultiplier (angularFrequencyMeasure d) (radialPowerTop d hθ)).IsPositive := by
  apply isPositive_def'.mpr
  refine ⟨boundedMultiplier_isSelfAdjoint_of_real _ _ ?_, fun u => ?_⟩
  · filter_upwards [radialPowerTop_coeFn d hθ] with ξ hx
    change star (radialPowerTop d hθ ξ) = radialPowerTop d hθ ξ
    rw [hx]
    exact Complex.conj_ofReal _
  · change 0 ≤ RCLike.re ⟪boundedMultiplier (angularFrequencyMeasure d) (radialPowerTop d hθ) u,u⟫_ℂ
    rw [L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    apply integral_nonneg_of_ae
    filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) (radialPowerTop d hθ) u,
      radialPowerTop_coeFn d hθ] with ξ hM hg
    change 0 ≤ Complex.re ⟪boundedMultiplier (angularFrequencyMeasure d) (radialPowerTop d hθ) u ξ,u ξ⟫_ℂ
    rw [hM, hg, ← smul_eq_mul, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
    change 0 ≤ Complex.re (((radialSymbol d ξ^θ:ℝ):ℂ)*((‖u ξ‖:ℂ)^2))
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (Real.rpow_nonneg (radialSymbol_pos d ξ).le θ) (sq_nonneg _)

lemma radialPowerTop_one (d : ℕ) : radialPowerTop d (by norm_num : (0:ℝ) ≤ 1) = radialSymbolTop d := by
  apply Lp.ext
  filter_upwards [radialPowerTop_coeFn d (by norm_num : (0:ℝ) ≤ 1), radialSymbolTop_coeFn d] with ξ hx hy
  rw [hx, hy, Real.rpow_one]

lemma radialPower_multiplier_sqrt (d : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    CFC.sqrt (boundedMultiplier (angularFrequencyMeasure d) (radialPowerTop d hθ)) =
      boundedMultiplier (angularFrequencyMeasure d) (radialPowerTop d (div_nonneg hθ (by norm_num : (0:ℝ) ≤ 2))) := by
  apply CFC.sqrt_unique (hb := nonneg_iff_isPositive.mpr (radialPower_multiplier_positive d (div_nonneg hθ (by norm_num : (0:ℝ) ≤ 2))))
  rw [← radialPowerTop_mul d (div_nonneg hθ (by norm_num : (0:ℝ) ≤ 2)) (div_nonneg hθ (by norm_num : (0:ℝ) ≤ 2))]
  congr 2
  ring

lemma radialPower_multiplier_three (d : ℕ) :
    boundedMultiplier (angularFrequencyMeasure d) (radialPowerTop d (by norm_num : (0:ℝ) ≤ 3)) =
      (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d))^3 := by
  have h2 := radialPowerTop_mul d (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
  have h3 := radialPowerTop_mul d (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 1)
  norm_num at h2 h3
  rw [radialPowerTop_one] at h2 h3
  rw [h3, h2, pow_succ, pow_two]

lemma radialFractional_multiplier_eq_rpow (d : ℕ) :
    boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d) =
      CFC.rpow (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)) (3/4) := by
  have ht : radialFractionalTop d = radialPowerTop d (by norm_num : (0:ℝ) ≤ 3/4) := by
    apply Lp.ext
    filter_upwards [radialFractionalTop_coeFn d, radialPowerTop_coeFn d (by norm_num : (0:ℝ) ≤ 3/4)] with ξ hx hy
    rw [hx, hy]
    rfl
  rw [ht]
  have hh := radialPower_multiplier_sqrt d (by norm_num : (0:ℝ) ≤ 3)
  have hq := radialPower_multiplier_sqrt d (by norm_num : (0:ℝ) ≤ 3/2)
  norm_num at hh hq
  rw [radialPower_multiplier_three] at hh
  rw [← hq, ← hh, CFC.rpow_eq_pow, CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow,
    ← CFC.rpow_natCast _ 3 (nonneg_iff_isPositive.mpr (radial_multiplier_isPositive d))]
  norm_num only [Nat.cast_ofNat]
  rw [CFC.rpow_rpow_of_exponent_nonneg _ (3:ℝ) (1/2:ℝ) (by norm_num) (by norm_num)
      (nonneg_iff_isPositive.mpr (radial_multiplier_isPositive d)),
    CFC.rpow_rpow_of_exponent_nonneg _ (3*(1/2):ℝ) (1/2:ℝ) (by norm_num) (by norm_num)
      (nonneg_iff_isPositive.mpr (radial_multiplier_isPositive d))]
  norm_num

end HighDimPolya

end
end
