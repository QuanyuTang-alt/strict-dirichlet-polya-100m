/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.FrozenY
public import HighDimPolya.Resolvent.Logarithm
import Mathlib.Tactic

/-! # Finite matrix compression and Fourier kernels -/

/-! ## Finite matrices of Hilbert-space operators

The space carries its L² product norm. Its product Hilbert basis is
constructed from the scalar basis, and the squared Hilbert--Schmidt
norm is exactly the sum of the squared norms of all matrix blocks.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal Classical
set_option backward.isDefEq.respectTransparency false

variable {H κ : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {N : ℕ}

omit [CompleteSpace H] in
lemma finiteHilbertSingle_inner (i j : Fin N) (x y : H) :
    ⟪PiLp.single (β := fun _ : Fin N => H) 2 i x,
      PiLp.single (β := fun _ : Fin N => H) 2 j y⟫_ℂ=
      if i=j then ⟪x,y⟫_ℂ else 0 := by
  by_cases hij : i=j
  · subst j
    simp [PiLp.inner_apply,PiLp.single_apply,apply_ite]
  · simp [PiLp.inner_apply,PiLp.single_apply,apply_ite,hij,Ne.symm hij]

omit [CompleteSpace H] in
lemma finiteHilbertSingle_inner_right (i : Fin N) (x : H)
    (v : PiLp 2 (fun _ : Fin N => H)) :
    ⟪PiLp.single 2 i x,v⟫_ℂ=⟪x,v i⟫_ℂ := by
  rw [PiLp.inner_apply,Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

omit [CompleteSpace H] in
lemma finiteHilbertBasis_orthonormal (c : HilbertBasis κ ℂ H) :
    Orthonormal ℂ (fun p : Fin N × κ =>
      PiLp.single (β := fun _ : Fin N => H) 2 p.1 (c p.2)) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [finiteHilbertSingle_inner]
  by_cases h : p.1=q.1
  · simp only [ite_eq_left h]
    rw [orthonormal_iff_ite.mp c.orthonormal]
    congr 1
    exact propext ⟨fun h' => Prod.ext h h',fun h' => congrArg Prod.snd h'⟩
  · simp only [ite_eq_right h]
    rw [ite_eq_right (fun h' => h (congrArg Prod.fst h'))]

omit [CompleteSpace H] in
lemma finiteHilbertBasis_total (c : HilbertBasis κ ℂ H) :
    (Submodule.span ℂ (Set.range
      (fun p : Fin N × κ =>
        PiLp.single (β := fun _ : Fin N => H) 2 p.1 (c p.2))))ᗮ=⊥ := by
  apply le_antisymm _ bot_le
  intro v hv
  rw [Submodule.mem_bot]
  apply PiLp.ext
  intro i
  have hzero (k : κ) : ⟪c k,v i⟫_ℂ=0 := by
    rw [← finiteHilbertSingle_inner_right]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (i,k))) hv
  have hh := hasSum_norm_sq_inner c (v i)
  simp only [hzero,norm_zero,zero_pow (by norm_num : 2≠0)] at hh
  have hn : ‖v i‖^2=0 := hh.unique hasSum_zero
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (v i)])

def finiteHilbertBasis (c : HilbertBasis κ ℂ H) :
    HilbertBasis (Fin N × κ) ℂ (PiLp 2 (fun _ : Fin N => H)) :=
  HilbertBasis.mkOfOrthogonalEqBot (finiteHilbertBasis_orthonormal c)
    (finiteHilbertBasis_total c)

@[simp] lemma finiteHilbertBasis_apply (c : HilbertBasis κ ℂ H) (p : Fin N × κ) :
    finiteHilbertBasis c p=PiLp.single 2 p.1 (c p.2) := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) p

def finiteMatrixOperator (T : Fin N → Fin N → H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin N => H) →L[ℂ] PiLp 2 (fun _ : Fin N => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i =>
      ∑ j : Fin N,(T i j).comp (PiLp.proj 2 (fun _ : Fin N => H) j)))

omit [CompleteSpace H] in
@[simp] lemma finiteMatrixOperator_apply (T : Fin N → Fin N → H →L[ℂ] H)
    (v : PiLp 2 (fun _ : Fin N => H)) (i : Fin N) :
    finiteMatrixOperator T v i=∑ j : Fin N,T i j (v j) := by
  simp [finiteMatrixOperator]

omit [CompleteSpace H] in
@[simp] lemma finiteMatrixOperator_single (T : Fin N → Fin N → H →L[ℂ] H)
    (j : Fin N) (v : H) (i : Fin N) :
    finiteMatrixOperator T (PiLp.single 2 j v) i=T i j v := by
  simp [finiteMatrixOperator_apply,PiLp.single_apply,apply_ite]

def finiteDiagonalOperator (T : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin N => H) →L[ℂ] PiLp 2 (fun _ : Fin N => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i =>
      T.comp (PiLp.proj 2 (fun _ : Fin N => H) i)))

omit [CompleteSpace H] in
@[simp] lemma finiteDiagonalOperator_apply (T : H →L[ℂ] H)
    (v : PiLp 2 (fun _ : Fin N => H)) (i : Fin N) :
    finiteDiagonalOperator T v i=T (v i) := by
  simp [finiteDiagonalOperator]

omit [CompleteSpace H] in
lemma finiteDiagonalOperator_comp_matrix (S : H →L[ℂ] H)
    (T : Fin N → Fin N → H →L[ℂ] H) :
    (finiteDiagonalOperator S).comp (finiteMatrixOperator T)=
      finiteMatrixOperator (fun i j => S.comp (T i j)) := by
  ext v i
  simp [map_sum]

omit [CompleteSpace H] in
lemma finiteMatrixOperator_comp_diagonal (S : H →L[ℂ] H)
    (T : Fin N → Fin N → H →L[ℂ] H) :
    (finiteMatrixOperator T).comp (finiteDiagonalOperator S)=
      finiteMatrixOperator (fun i j => (T i j).comp S) := by
  ext v i
  simp

omit [CompleteSpace H] in
lemma finiteMatrixOperator_sub (S T : Fin N → Fin N → H →L[ℂ] H) :
    finiteMatrixOperator (fun i j => S i j-T i j)=
      finiteMatrixOperator S-finiteMatrixOperator T := by
  ext v i
  simp [Finset.sum_sub_distrib]

set_option maxHeartbeats 500000 in
/-- Exact block energy, with no factor depending on the number of
matrix coordinates. This also holds for infinite energy. -/
theorem finiteMatrixOperator_energy (T : Fin N → Fin N → H →L[ℂ] H)
    (c : HilbertBasis κ ℂ H) :
    hilbertSchmidtEnergy (finiteMatrixOperator T) (finiteHilbertBasis c)=
      ∑ i : Fin N,∑ j : Fin N,hilbertSchmidtEnergy (T i j) c := by
  unfold hilbertSchmidtEnergy
  simp only [finiteHilbertBasis_apply]
  rw [tsum_prod (f := fun j k => ENNReal.ofReal
    (‖finiteMatrixOperator T (PiLp.single (β := fun _ : Fin N => H) 2 j (c k))‖^2))]
  simp only [tsum_fintype,PiLp.norm_sq_eq_of_L2,finiteMatrixOperator_single,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  have hs (j : Fin N) :
      (∑' k,∑ i : Fin N,ENNReal.ofReal (‖T i j (c k)‖^2))=
        ∑ i : Fin N,∑' k,ENNReal.ofReal (‖T i j (c k)‖^2) := by
    calc
      _ = ∑' k,∑' i : Fin N,ENNReal.ofReal (‖T i j (c k)‖^2) := by
        simp only [tsum_fintype]
      _ = ∑' i : Fin N,∑' k,ENNReal.ofReal (‖T i j (c k)‖^2) := tsum_comm
      _ = _ := by simp only [tsum_fintype]
  simp_rw [hs]
  rw [Finset.sum_comm]

section Isometry
variable {G : Type*} [NormedAddCommGroup G]
  [InnerProductSpace ℂ G] [CompleteSpace G]

def finiteDiagonalIsometry (U : H →ₗᵢ[ℂ] G) :
    PiLp 2 (fun _ : Fin N => H) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin N => G) where
  toFun v := WithLp.toLp 2 (fun i => U (v i))
  map_add' v w := by ext i; simp
  map_smul' z v := by ext i; simp
  norm_map' v := by
    change ‖WithLp.toLp 2 (fun i : Fin N => U (v i))‖=‖v‖
    have hh : ‖WithLp.toLp 2 (fun i : Fin N => U (v i))‖^2=‖v‖^2 := by
      simp only [PiLp.norm_sq_eq_of_L2,LinearIsometry.norm_map]
    nlinarith only [hh,norm_nonneg v,
      norm_nonneg (WithLp.toLp 2 (fun i : Fin N => U (v i)))]

omit [CompleteSpace H] [CompleteSpace G] in
@[simp] lemma finiteDiagonalIsometry_apply (U : H →ₗᵢ[ℂ] G)
    (v : PiLp 2 (fun _ : Fin N => H)) (i : Fin N) :
    finiteDiagonalIsometry U v i=U (v i) := rfl

lemma finiteDiagonalIsometry_adjoint_apply (U : H →ₗᵢ[ℂ] G)
    (v : PiLp 2 (fun _ : Fin N => G)) :
    adjoint (finiteDiagonalIsometry U).toContinuousLinearMap v=
      WithLp.toLp 2 (fun i : Fin N => adjoint U.toContinuousLinearMap (v i)) := by
  apply ext_inner_right ℂ
  intro w
  rw [adjoint_inner_left,PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [adjoint_inner_left]
  rfl

lemma finiteDiagonalIsometry_projection (U : H →ₗᵢ[ℂ] G) :
    (finiteDiagonalIsometry (N := N) U).toContinuousLinearMap.comp
      (adjoint (finiteDiagonalIsometry U).toContinuousLinearMap)=
        finiteDiagonalOperator
          (U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)) := by
  ext v i
  simp [finiteDiagonalIsometry_adjoint_apply]

end Isometry

end HighDimPolya

end
end

/-! ## The rank-one matrix reciprocal

The pointwise matrix has one scalar eigenvalue and a zero orthogonal
complement. Its inverse is controlled in the Hilbert operator norm,
not in the Frobenius norm of the inverse matrix.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Matrix ContinuousLinearMap
open scoped InnerProductSpace Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false

def matrixHilbertOperator {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    PiLp 2 (fun _ : Fin N => ℂ) →L[ℂ] PiLp 2 (fun _ : Fin N => ℂ) :=
  (Matrix.toLpLin 2 2 A).toContinuousLinearMap

@[simp] lemma matrixHilbertOperator_apply {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (v : PiLp 2 (fun _ : Fin N => ℂ))
    (i : Fin N) :
    matrixHilbertOperator A v i=∑ j : Fin N,A i j*v j := rfl

lemma matrixHilbertOperator_entry_norm_le {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖A i j‖≤‖matrixHilbertOperator A‖ := by
  have he : matrixHilbertOperator A (PiLp.single 2 j (1:ℂ)) i=A i j := by
    simp [matrixHilbertOperator_apply,PiLp.single_apply]
  have hh := (PiLp.norm_apply_le
    (matrixHilbertOperator A (PiLp.single 2 j (1:ℂ))) i).trans
      ((matrixHilbertOperator A).le_opNorm (PiLp.single 2 j (1:ℂ)))
  simpa only [he,PiLp.norm_single,norm_one,mul_one] using hh

lemma matrixHilbertOperator_outer {N : ℕ} (u : PiLp 2 (fun _ : Fin N => ℂ)) :
    matrixHilbertOperator (vectorOuterMatrix u u)=InnerProductSpace.rankOne ℂ u u := by
  ext v i
  rw [matrixHilbertOperator_apply]
  simp only [InnerProductSpace.rankOne_apply,PiLp.smul_apply,smul_eq_mul,
    PiLp.inner_apply,RCLike.inner_apply',vectorOuterMatrix]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma matrixHilbertOperator_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matrixHilbertOperator (A+B)=matrixHilbertOperator A+matrixHilbertOperator B := by
  ext v i
  simp [matrixHilbertOperator_apply,add_mul,Finset.sum_add_distrib]

lemma matrixHilbertOperator_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matrixHilbertOperator (A-B)=matrixHilbertOperator A-matrixHilbertOperator B := by
  ext v i
  simp [matrixHilbertOperator_apply,sub_mul,Finset.sum_sub_distrib]

lemma matrixHilbertOperator_smul {N : ℕ} (z : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    matrixHilbertOperator (z • A)=z • matrixHilbertOperator A := by
  ext v i
  simp [matrixHilbertOperator_apply,Finset.mul_sum,mul_assoc]

lemma matrixHilbertOperator_one {N : ℕ} :
    matrixHilbertOperator (1 : Matrix (Fin N) (Fin N) ℂ)=1 := by
  ext v i
  simp [matrixHilbertOperator_apply,Matrix.one_apply,ite_mul]

lemma matrixHilbertOperator_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matrixHilbertOperator (A*B)=matrixHilbertOperator A*matrixHilbertOperator B := by
  ext v i
  simp only [matrixHilbertOperator_apply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,
    mul_apply_eq_comp,mul_assoc]
  rw [Finset.sum_comm]

lemma matrixHilbertOperator_conjTranspose {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) :
    matrixHilbertOperator A.conjTranspose=adjoint (matrixHilbertOperator A) := by
  have he (B : Matrix (Fin N) (Fin N) ℂ) :
      matrixHilbertOperator B=(Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)) B := by
    ext v i
    rfl
  rw [he,he]
  exact map_star (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)) A

/-- Frobenius multiplication by a matrix costs its Hilbert operator
norm. In particular a reciprocal costs no square-root coordinate factor. -/
lemma frobenius_mul_left_hilbert_norm {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    ‖A*B‖≤‖matrixHilbertOperator A‖*‖B‖ := by
  have hcol (j : Fin N) :
      ∑ i : Fin N,‖(A*B) i j‖^2≤
        ‖matrixHilbertOperator A‖^2*(∑ i : Fin N,‖B i j‖^2) := by
    have hh := pow_le_pow_left₀ (norm_nonneg _)
      ((matrixHilbertOperator A).le_opNorm (WithLp.toLp 2 (fun i => B i j))) 2
    simpa only [mul_pow,PiLp.norm_sq_eq_of_L2,matrixHilbertOperator_apply,
      PiLp.toLp_apply,Matrix.mul_apply] using! hh
  have hs := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hcol j)
  simp only [← Finset.mul_sum] at hs
  have hsq : ‖A*B‖^2≤‖matrixHilbertOperator A‖^2*‖B‖^2 := by
    rw [frobenius_matrix_norm_sq,frobenius_matrix_norm_sq]
    convert! hs using 1
    · exact Finset.sum_comm
    · congr 1
      exact Finset.sum_comm
  nlinarith only [hsq,norm_nonneg (A*B),
    mul_nonneg (norm_nonneg (matrixHilbertOperator A)) (norm_nonneg B)]

lemma frobenius_mul_right_hilbert_norm {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    ‖A*B‖≤‖A‖*‖matrixHilbertOperator B‖ := by
  have hh := frobenius_mul_left_hilbert_norm B.conjTranspose A.conjTranspose
  rw [← Matrix.conjTranspose_mul,Matrix.frobenius_norm_conjTranspose,
    Matrix.frobenius_norm_conjTranspose,matrixHilbertOperator_conjTranspose,
    LinearIsometryEquiv.norm_map] at hh
  exact hh.trans_eq (mul_comm _ _)

lemma frobenius_sandwich_hilbert_norm {N : ℕ}
    (A B C : Matrix (Fin N) (Fin N) ℂ) :
    ‖A*B*C‖≤‖matrixHilbertOperator A‖*‖B‖*‖matrixHilbertOperator C‖ :=
  (frobenius_mul_right_hilbert_norm (A*B) C).trans
    (mul_le_mul_of_nonneg_right (frobenius_mul_left_hilbert_norm A B)
      (norm_nonneg _))

lemma inverse_difference_ordered {A : Type*} [Ring A]
    (X Y R S : A) (hR : R*X=1) (hS : Y*S=1) :
    S-R=R*(X-Y)*S := by
  rw [mul_sub,sub_mul,hR,one_mul,mul_assoc,hS,mul_one]

def rankOneMatrixReciprocal {N : ℕ} (u : PiLp 2 (fun _ : Fin N => ℂ)) (a q : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  a⁻¹ • (1-vectorOuterMatrix u u)+(a-q)⁻¹ • vectorOuterMatrix u u

lemma idempotent_scalar_reciprocal {A : Type*} [Ring A] [Algebra ℂ A]
    (P : A) (hP : P*P=P) (a q : ℂ) (ha : a≠0) (haq : a-q≠0) :
    (a • (1:A)-q • P)*(a⁻¹ • (1-P)+(a-q)⁻¹ • P)=1 ∧
      (a⁻¹ • (1-P)+(a-q)⁻¹ • P)*(a • (1:A)-q • P)=1 := by
  have hcoeff : a*(a-q)⁻¹-q*(a-q)⁻¹=1 := by
    rw [← sub_mul,mul_inv_cancel₀ haq]
  have hzero : P*(1-P)=0 := by rw [mul_sub,mul_one,hP,sub_self]
  have hzero' : (1-P)*P=0 := by rw [sub_mul,one_mul,hP,sub_self]
  constructor
  · simp only [mul_add,sub_mul,smul_mul_assoc,mul_smul_comm,smul_smul,
      one_mul,hzero,hP,smul_zero,sub_zero]
    rw [← sub_smul,smul_smul,inv_mul_cancel₀ haq,inv_mul_cancel₀ ha,one_smul,one_smul]
    abel
  · simp only [add_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,
      mul_one,hzero',hP,smul_zero,smul_add,zero_add,smul_smul,
      mul_inv_cancel₀ ha,one_smul]
    rw [add_sub_assoc,← sub_smul,hcoeff,one_smul]
    abel

lemma rankOneMatrixReciprocal_inverse {N : ℕ} (u : PiLp 2 (fun _ : Fin N => ℂ))
    (hu : ‖u‖^2=1) (a q : ℂ) (ha : a≠0) (haq : a-q≠0) :
    (a • (1 : Matrix (Fin N) (Fin N) ℂ)-q • vectorOuterMatrix u u)*
        rankOneMatrixReciprocal u a q=1 ∧
      rankOneMatrixReciprocal u a q*
        (a • (1 : Matrix (Fin N) (Fin N) ℂ)-q • vectorOuterMatrix u u)=1 :=
  idempotent_scalar_reciprocal _ (vectorOuterMatrix_self_idempotent u hu) a q ha haq

lemma rankOne_orthogonal_complement {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u v : H) (hu : ‖u‖=1) :
    ⟪v-InnerProductSpace.rankOne ℂ u u v,InnerProductSpace.rankOne ℂ u u v⟫_ℂ=0 := by
  have huu : ⟪u,u⟫_ℂ=1 := by rw [inner_self_eq_norm_sq_to_K,hu]; norm_num
  simp only [InnerProductSpace.rankOne_apply,inner_sub_left,inner_smul_left,
    inner_smul_right,huu,mul_one]
  rw [inner_conj_symm]
  ring

lemma rankOneMatrixReciprocal_norm_le {N : ℕ} (u : PiLp 2 (fun _ : Fin N => ℂ))
    (hu : ‖u‖=1) (a q : ℂ) {C : ℝ} (hC : 0≤C)
    (ha : ‖a⁻¹‖≤C) (haq : ‖(a-q)⁻¹‖≤C) :
    ‖matrixHilbertOperator (rankOneMatrixReciprocal u a q)‖≤C := by
  apply opNorm_le_bound _ hC
  intro v
  let p := InnerProductSpace.rankOne ℂ u u v
  have ho : ⟪v-p,p⟫_ℂ=0 := rankOne_orthogonal_complement u v hu
  have hv : ‖v‖^2=‖v-p‖^2+‖p‖^2 := by
    have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v-p) p ho
    rw [sub_add_cancel] at hh
    nlinarith only [hh]
  have hx : matrixHilbertOperator (rankOneMatrixReciprocal u a q) v=
      a⁻¹ • (v-p)+(a-q)⁻¹ • p := by
    simp only [rankOneMatrixReciprocal,matrixHilbertOperator_add,
      matrixHilbertOperator_smul,matrixHilbertOperator_sub,matrixHilbertOperator_one,
      matrixHilbertOperator_outer,add_apply,smul_apply,sub_apply]
    rfl
  have hs : ⟪a⁻¹ • (v-p),(a-q)⁻¹ • p⟫_ℂ=0 := by
    rw [inner_smul_left,inner_smul_right,ho,mul_zero,mul_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (a⁻¹ • (v-p)) ((a-q)⁻¹ • p) hs
  rw [← hx] at hp
  simp only [norm_smul] at hp
  have h₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ha 2) (sq_nonneg ‖v-p‖)
  have h₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) haq 2) (sq_nonneg ‖p‖)
  nlinarith only [hp,hv,h₁,h₂,norm_nonneg
    (matrixHilbertOperator (rankOneMatrixReciprocal u a q) v),
    mul_nonneg hC (norm_nonneg v)]

end HighDimPolya

end
end

/-! ## Finite L² products and their matrix representatives

The norm comparison integrates the pointwise Hilbert norm of all
coordinates together. No coordinate number enters its bound.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
variable {X : Type*} [MeasurableSpace X] {N : ℕ} (μ : Measure X)

def finiteLpRepresentative (v : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ)) (x : X) :
    PiLp 2 (fun _ : Fin N => ℂ) :=
  WithLp.toLp 2 (fun i => v i x)

@[simp] lemma finiteLpRepresentative_apply
    (v : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ)) (x : X) (i : Fin N) :
    finiteLpRepresentative μ v x i=v i x := rfl

lemma finiteLpRepresentative_norm_sq_integrable
    (v : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ)) :
    Integrable (fun x => ‖finiteLpRepresentative μ v x‖^2) μ := by
  simp only [PiLp.norm_sq_eq_of_L2,finiteLpRepresentative_apply]
  apply integrable_finsetSum
  intro i _
  simpa only [inner_self_eq_norm_sq (𝕜 := ℂ)] using
    (L2.integrable_inner (𝕜 := ℂ) (v i) (v i)).re

lemma finiteLp_norm_sq_eq_integral (v : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ)) :
    ‖v‖^2=∫ x,‖finiteLpRepresentative μ v x‖^2 ∂μ := by
  simp only [PiLp.norm_sq_eq_of_L2,finiteLpRepresentative_apply]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun i _ => sq_norm_L2_eq_integral μ (v i))
  · intro i _
    simpa only [inner_self_eq_norm_sq (𝕜 := ℂ)] using
      (L2.integrable_inner (𝕜 := ℂ) (v i) (v i)).re

lemma finiteLp_norm_le_of_pointwise
    (v w : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ))
    {C : ℝ} (hC : 0≤C)
    (hpoint : ∀ᵐ x ∂μ,
      ‖finiteLpRepresentative μ v x‖≤C*‖finiteLpRepresentative μ w x‖) :
    ‖v‖≤C*‖w‖ := by
  have hs : ∀ᵐ x ∂μ,‖finiteLpRepresentative μ v x‖^2≤
      C^2*‖finiteLpRepresentative μ w x‖^2 := by
    filter_upwards [hpoint] with x hx
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hi := integral_mono_ae (finiteLpRepresentative_norm_sq_integrable μ v)
    ((finiteLpRepresentative_norm_sq_integrable μ w).const_mul (C^2)) hs
  rw [integral_const_mul,← finiteLp_norm_sq_eq_integral,
    ← finiteLp_norm_sq_eq_integral] at hi
  nlinarith only [hi,norm_nonneg v,mul_nonneg hC (norm_nonneg w)]

lemma finiteLpMatrix_coeFn
    (Q : Fin N → Fin N → Lp ℂ ⊤ μ)
    (A : X → Matrix (Fin N) (Fin N) ℂ)
    (hQ : ∀ i j,(Q i j : X → ℂ)=ᵐ[μ] fun x => A x i j)
    (v : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ)) (i : Fin N) :
    (finiteMatrixOperator (fun i j => boundedMultiplier μ (Q i j)) v i : X → ℂ)
      =ᵐ[μ] fun x => ∑ j : Fin N,A x i j*v j x := by
  rw [finiteMatrixOperator_apply]
  have hrep : ∀ᵐ x ∂μ,∀ j : Fin N,
      boundedMultiplier μ (Q i j) (v j) x=A x i j*v j x := by
    rw [ae_all_iff]
    intro j
    filter_upwards [boundedMultiplier_coeFn μ (Q i j) (v j),hQ i j] with x hm hq
    rw [hm,hq]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : Fin N =>
    boundedMultiplier μ (Q i j) (v j)),hrep] with x hsum hx
  rw [hsum]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => hx j)

lemma finiteLpMatrix_vector_coeFn
    (Q : Fin N → Fin N → Lp ℂ ⊤ μ)
    (A : X → Matrix (Fin N) (Fin N) ℂ)
    (hQ : ∀ i j,(Q i j : X → ℂ)=ᵐ[μ] fun x => A x i j)
    (v : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ)) :
    (fun x => finiteLpRepresentative μ
      (finiteMatrixOperator (fun i j => boundedMultiplier μ (Q i j)) v) x)
      =ᵐ[μ] fun x => matrixHilbertOperator (A x) (finiteLpRepresentative μ v x) := by
  have hh : ∀ᵐ x ∂μ,∀ i : Fin N,
      finiteMatrixOperator (fun i j => boundedMultiplier μ (Q i j)) v i x=
        ∑ j : Fin N,A x i j*v j x :=
    ae_all_iff.mpr (fun i => finiteLpMatrix_coeFn μ Q A hQ v i)
  filter_upwards [hh] with x hx
  apply PiLp.ext
  intro i
  exact hx i

lemma finiteLpRepresentative_smul (z : ℂ)
    (v : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ)) :
    (fun x => finiteLpRepresentative μ (z • v) x)=ᵐ[μ]
      fun x => z • finiteLpRepresentative μ v x := by
  have hh : ∀ᵐ x ∂μ,∀ i : Fin N,(z • v i) x=z*v i x :=
    ae_all_iff.mpr (fun i => by
      filter_upwards [Lp.coeFn_smul z (v i)] with x hx
      exact hx)
  filter_upwards [hh] with x hx
  apply PiLp.ext
  intro i
  exact hx i

lemma finiteLpRepresentative_sub (v w : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ)) :
    (fun x => finiteLpRepresentative μ (v-w) x)=ᵐ[μ]
      fun x => finiteLpRepresentative μ v x-finiteLpRepresentative μ w x := by
  have hh : ∀ᵐ x ∂μ,∀ i : Fin N,(v i-w i) x=v i x-w i x :=
    ae_all_iff.mpr (fun i => Lp.coeFn_sub (v i) (w i))
  filter_upwards [hh] with x hx
  apply PiLp.ext
  intro i
  exact hx i

lemma finiteLp_ext (v w : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ))
    (h : (fun x => finiteLpRepresentative μ v x)=ᵐ[μ]
      fun x => finiteLpRepresentative μ w x) : v=w := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  exact h.mono fun x hx => congrArg (fun y : PiLp 2 (fun _ : Fin N => ℂ) => y i) hx

set_option maxHeartbeats 700000 in
lemma finiteLpMatrix_inverse
    (Q R : Fin N → Fin N → Lp ℂ ⊤ μ)
    (A B : X → Matrix (Fin N) (Fin N) ℂ)
    (hQ : ∀ i j,(Q i j : X → ℂ)=ᵐ[μ] fun x => A x i j)
    (hR : ∀ i j,(R i j : X → ℂ)=ᵐ[μ] fun x => B x i j) (a : ℂ)
    (hinv : ∀ x,(a • (1 : Matrix (Fin N) (Fin N) ℂ)-A x)*B x=1 ∧
      B x*(a • (1 : Matrix (Fin N) (Fin N) ℂ)-A x)=1) :
    let M := finiteMatrixOperator (fun i j => boundedMultiplier μ (Q i j))
    let T := finiteMatrixOperator (fun i j => boundedMultiplier μ (R i j))
    (a • (1 : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ) →L[ℂ]
      PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ))-M)*T=1 ∧
    T*(a • (1 : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ) →L[ℂ]
      PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ))-M)=1 := by
  dsimp only
  let M := finiteMatrixOperator (fun i j => boundedMultiplier μ (Q i j))
  let T := finiteMatrixOperator (fun i j => boundedMultiplier μ (R i j))
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    change a • T v-M (T v)=v
    apply finiteLp_ext μ
    filter_upwards [finiteLpRepresentative_sub μ (a • T v) (M (T v)),
      finiteLpRepresentative_smul μ a (T v),
      finiteLpMatrix_vector_coeFn μ Q A hQ (T v),
      finiteLpMatrix_vector_coeFn μ R B hR v] with x hsub hsm hM hT
    rw [hsub,hsm,hM,hT]
    have hh := congrArg (fun C => matrixHilbertOperator C
      (finiteLpRepresentative μ v x)) (hinv x).1
    simpa only [matrixHilbertOperator_mul,matrixHilbertOperator_sub,
      matrixHilbertOperator_smul,matrixHilbertOperator_one,
      mul_apply_eq_comp,sub_apply,smul_apply,one_apply_eq_self] using hh
  · apply ContinuousLinearMap.ext
    intro v
    change T (a • v-M v)=v
    apply finiteLp_ext μ
    filter_upwards [finiteLpMatrix_vector_coeFn μ R B hR (a • v-M v),
      finiteLpRepresentative_sub μ (a • v) (M v),
      finiteLpRepresentative_smul μ a v,
      finiteLpMatrix_vector_coeFn μ Q A hQ v] with x hT hsub hsm hM
    rw [hT,hsub,hsm,hM]
    have hh := congrArg (fun C => matrixHilbertOperator C
      (finiteLpRepresentative μ v x)) (hinv x).2
    simpa only [matrixHilbertOperator_mul,matrixHilbertOperator_sub,
      matrixHilbertOperator_smul,matrixHilbertOperator_one,
      mul_apply_eq_comp,sub_apply,smul_apply,one_apply_eq_self] using hh

end HighDimPolya

end
end

/-! ## Compression and imaginary energy on the finite L² product -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Classical
set_option backward.isDefEq.respectTransparency false

section Compact
variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {N : ℕ}

def finiteHilbertInclusion (i : Fin N) :
    H →L[ℂ] PiLp 2 (fun _ : Fin N => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : Fin N => H) i)

omit [CompleteSpace H] in
@[simp] lemma finiteHilbertInclusion_apply (i : Fin N) (v : H) :
    finiteHilbertInclusion i v=PiLp.single 2 i v := rfl

omit [CompleteSpace H] in
lemma finiteMatrixOperator_eq_sum (T : Fin N → Fin N → H →L[ℂ] H) :
    finiteMatrixOperator T=∑ i : Fin N,∑ j : Fin N,
      (finiteHilbertInclusion i).comp
        ((T i j).comp (PiLp.proj 2 (fun _ : Fin N => H) j)) := by
  ext v k
  simp [finiteMatrixOperator_apply,Pi.single_apply]

omit [CompleteSpace H] in
theorem finiteMatrixOperator_isCompact (T : Fin N → Fin N → H →L[ℂ] H)
    (hT : ∀ i j,IsCompactOperator (T i j)) :
    IsCompactOperator (finiteMatrixOperator T) := by
  rw [finiteMatrixOperator_eq_sum]
  change (∑ i : Fin N,∑ j : Fin N,
    (finiteHilbertInclusion i).comp
      ((T i j).comp (PiLp.proj 2 (fun _ : Fin N => H) j)))∈
    compactOperator (RingHom.id ℂ) _ _
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact ((hT i j).comp_clm (PiLp.proj 2 (fun _ : Fin N => H) j)).clm_comp
    (finiteHilbertInclusion i)

end Compact

section Compression
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] {N : ℕ}

lemma finiteMatrixOperator_isometricCompression (U : H →ₗᵢ[ℂ] G)
    (T : Fin N → Fin N → G →L[ℂ] G) :
    isometricCompression (finiteDiagonalIsometry U) (finiteMatrixOperator T)=
      finiteMatrixOperator (fun i j => isometricCompression U (T i j)) := by
  ext v i
  simp [isometricCompression,finiteDiagonalIsometry_adjoint_apply,map_sum]

end Compression

section Integral
variable {X : Type*} [MeasurableSpace X] {N : ℕ} (μ : Measure X)

lemma finiteLp_inner_integrable
    (v w : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ)) :
    Integrable (fun x => ⟪finiteLpRepresentative μ v x,
      finiteLpRepresentative μ w x⟫_ℂ) μ := by
  simp only [PiLp.inner_apply,finiteLpRepresentative_apply]
  exact integrable_finsetSum _ (fun i _ => L2.integrable_inner (v i) (w i))

lemma finiteLp_inner_eq_integral
    (v w : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ)) :
    ⟪v,w⟫_ℂ=∫ x,⟪finiteLpRepresentative μ v x,
      finiteLpRepresentative μ w x⟫_ℂ ∂μ := by
  simp only [PiLp.inner_apply,finiteLpRepresentative_apply]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun i _ => L2.inner_def (v i) (w i))
  · exact fun i _ => L2.integrable_inner (v i) (w i)

/-- The pointwise energy is integrated with all coordinates together. -/
lemma finiteLpMatrix_imaginary_energy
    (Q : Fin N → Fin N → Lp ℂ ⊤ μ)
    (A : X → Matrix (Fin N) (Fin N) ℂ)
    (hQ : ∀ i j,(Q i j : X → ℂ)=ᵐ[μ] fun x => A x i j)
    {τ : ℝ} (hsign : ∀ᵐ x ∂μ,∀ u : PiLp 2 (fun _ : Fin N => ℂ),
      τ*‖matrixHilbertOperator (A x) u‖^2≤
        -(⟪u,matrixHilbertOperator (A x) u⟫_ℂ).im)
    (v : PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ)) :
    τ*‖finiteMatrixOperator (fun i j => boundedMultiplier μ (Q i j)) v‖^2≤
      -(⟪v,finiteMatrixOperator (fun i j => boundedMultiplier μ (Q i j)) v⟫_ℂ).im := by
  let M := finiteMatrixOperator (fun i j => boundedMultiplier μ (Q i j))
  change τ*‖M v‖^2≤-(⟪v,M v⟫_ℂ).im
  rw [finiteLp_norm_sq_eq_integral μ (M v),finiteLp_inner_eq_integral,
    ← RCLike.im_eq_complex_im,
    ← integral_im (𝕜 := ℂ) (finiteLp_inner_integrable μ v (M v)),
    ← integral_const_mul,← integral_neg]
  apply integral_mono_ae
    ((finiteLpRepresentative_norm_sq_integrable μ (M v)).const_mul τ)
    ((finiteLp_inner_integrable μ v (M v)).im.neg)
  filter_upwards [finiteLpMatrix_vector_coeFn μ Q A hQ v,hsign] with x hx hs
  change τ*‖finiteLpRepresentative μ (M v) x‖^2≤
    -(⟪finiteLpRepresentative μ v x,finiteLpRepresentative μ (M v) x⟫_ℂ).im
  rw [hx]
  exact hs _

end Integral
end HighDimPolya

end
end

/-! ## The primary matrix Fourier commutator

Every matrix entry is the bounded representative of the previously
proved corrected matrix. The operator acts on the finite L² product
of the original Fourier space. Its weighted commutator consumes the
literal Frobenius twelve-weight kernel without a coordinate factor.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set
open scoped InnerProductSpace ENNReal Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

lemma frobenius_matrix_entry_norm_le {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : ‖M i j‖≤‖M‖ := by
  have h₁ := PiLp.norm_apply_le
    (WithLp.toLp 2 (fun i : Fin N => WithLp.toLp 2 (fun j : Fin N => M i j))) i
  have h₂ := PiLp.norm_apply_le (WithLp.toLp 2 (fun j : Fin N => M i j)) j
  exact h₂.trans h₁

lemma ofReal_weighted_frobenius_sq {N : ℕ} (a b : ℝ)
    (ha : 0≤a) (hb : 0≤b) (M : Matrix (Fin N) (Fin N) ℂ) :
    ENNReal.ofReal (a*‖M‖^2*b)=
      ∑ i : Fin N,∑ j : Fin N,ENNReal.ofReal (a*‖M i j‖^2*b) := by
  rw [frobenius_matrix_norm_sq]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => mul_nonneg (mul_nonneg ha (sq_nonneg _)) hb))]
  apply Finset.sum_congr rfl
  intro i _
  exact ENNReal.ofReal_sum_of_nonneg
    (fun j _ => mul_nonneg (mul_nonneg ha (sq_nonneg _)) hb)

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

lemma radius_ne_zero : D.R≠0 := by
  intro h
  have hh := D.hscale
  simp [h] at hh
  linarith

lemma correctedMatrixEntry_memLp {l : ℝ} (hl : 0<l) (γ z : ℂ)
    (i j : Fin (K+1)) :
    MemLp (fun ξ => D.correctedMatrix l γ z ξ i j) ⊤ (angularFrequencyMeasure d) := by
  apply D.base_memLp_top.of_le_mul
    (((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp (D.measurable_correctedMatrix l γ z))).aestronglyMeasurable)
    (c := (1+‖γ‖)*D.boundConstant)
  apply Filter.Eventually.of_forall
  intro ξ
  have h := (frobenius_matrix_entry_norm_le (D.correctedMatrix l γ z ξ) i j).trans
    ((D.correctedMatrix_norm D.radius_ne_zero l γ z ξ).le.trans
      (D.correctedExtension_norm_bound hl γ z ξ))
  simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (liftedTrialSymbol_pos _ _ _ _ _ _)] using! h

def correctedMatrixEntryLp {l : ℝ} (hl : 0<l) (γ z : ℂ)
    (i j : Fin (K+1)) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (D.correctedMatrixEntry_memLp hl γ z i j).toLp _

lemma correctedMatrixEntryLp_coeFn {l : ℝ} (hl : 0<l) (γ z : ℂ)
    (i j : Fin (K+1)) :
    (D.correctedMatrixEntryLp hl γ z i j : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => D.correctedMatrix l γ z ξ i j :=
  MemLp.coeFn_toLp _

def correctedMatrixMultiplier {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) :=
  finiteMatrixOperator (fun i j => boundedMultiplier _
    (D.correctedMatrixEntryLp hl γ z i j))

set_option maxHeartbeats 500000 in
/-- Coordinatewise action of the matrix multiplier, on its
literal finite product of Fourier L² spaces. -/
lemma correctedMatrixMultiplier_coeFn {l : ℝ} (hl : 0<l) (γ z : ℂ)
    (v : PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)))
    (i : Fin (K+1)) :
    (D.correctedMatrixMultiplier hl γ z v i : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => ∑ j : Fin (K+1),D.correctedMatrix l γ z ξ i j*v j ξ := by
  have hrep : ∀ᵐ ξ ∂angularFrequencyMeasure d,∀ j : Fin (K+1),
      boundedMultiplier _ (D.correctedMatrixEntryLp hl γ z i j) (v j) ξ=
        D.correctedMatrix l γ z ξ i j*v j ξ := by
    rw [ae_all_iff]
    intro j
    filter_upwards [boundedMultiplier_coeFn _ (D.correctedMatrixEntryLp hl γ z i j) (v j),
      D.correctedMatrixEntryLp_coeFn hl γ z i j] with ξ hm he
    rw [hm,he]
  have hop : D.correctedMatrixMultiplier hl γ z v i=
      ∑ j : Fin (K+1),boundedMultiplier _ (D.correctedMatrixEntryLp hl γ z i j) (v j) :=
    finiteMatrixOperator_apply _ _ _
  rw [hop]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : Fin (K+1) =>
    boundedMultiplier _ (D.correctedMatrixEntryLp hl γ z i j) (v j)),hrep] with ξ hsum hx
  rw [hsum]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => hx j)

def matrixFourierProjection (_D : PrimaryProfileData d K m)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) :
    PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) :=
  finiteDiagonalOperator (domainFourierProjection hs)

def matrixWeightMultiplier (z : ℂ) :
    PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) :=
  finiteDiagonalOperator (D.weightMultiplier z)

def weightedMatrixFourierCommutator {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) :=
  (D.matrixWeightMultiplier z).comp
    (D.matrixFourierProjection hs*D.correctedMatrixMultiplier hl γ z-
      D.correctedMatrixMultiplier hl γ z*D.matrixFourierProjection hs)

set_option maxHeartbeats 700000 in
lemma weightedMatrixFourierCommutator_blocks {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    D.weightedMatrixFourierCommutator hs hl γ z=
      finiteMatrixOperator (fun i j =>
        (D.weightMultiplier z).comp
          (fourierMultiplierCommutator hs (D.correctedMatrixEntryLp hl γ z i j))) := by
  let T := fun i j : Fin (K+1) => boundedMultiplier (angularFrequencyMeasure d)
    (D.correctedMatrixEntryLp hl γ z i j)
  change (finiteDiagonalOperator (D.weightMultiplier z)).comp
    ((finiteDiagonalOperator (domainFourierProjection hs)).comp (finiteMatrixOperator T)-
      (finiteMatrixOperator T).comp (finiteDiagonalOperator (domainFourierProjection hs)))=_
  rw [finiteDiagonalOperator_comp_matrix,finiteMatrixOperator_comp_diagonal,
    ← finiteMatrixOperator_sub,finiteDiagonalOperator_comp_matrix]
  rfl

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {κ : Type*} [Countable κ]
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

set_option maxHeartbeats 900000 in
include hs in
/-- Exact sum of the entry twelve-weight kernels is the full
Frobenius kernel of the matrix, including both angular measures. -/
lemma weightedMatrixKernel_eq_sum_entries {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    D.weightedMatrixKernel Ω l γ z=
      ∑ i : Fin (K+1),∑ j : Fin (K+1),
        weightedFourierKernelEnergy Ω (D.correctedMatrixEntryLp hl γ z i j)
          (D.weightLp z) := by
  let Q := D.correctedMatrixEntryLp hl γ z
  let W := D.weightLp z
  have hrep : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      (∀ i j : Fin (K+1),Q i j ξ=D.correctedMatrix l γ z ξ i j) ∧
        ‖W ξ‖=D.weight z ξ := by
    have hQ : ∀ᵐ ξ ∂angularFrequencyMeasure d,∀ i j : Fin (K+1),
        Q i j ξ=D.correctedMatrix l γ z ξ i j :=
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j =>
        D.correctedMatrixEntryLp_coeFn hl γ z i j))
    filter_upwards [hQ,MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hq hw
    change W ξ=D.weightRaw z ξ at hw
    refine ⟨hq,?_⟩
    rw [hw,weightRaw,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
  let F := fun i j : Fin (K+1) => fun p : Ambient d × Ambient d =>
    ENNReal.ofReal ((‖W p.1‖+‖W p.2‖)^12*
      ‖(Q i j p.2-Q i j p.1)*domainFourierIndicator Ω (p.1-p.2)‖^2)
  have hF (i j : Fin (K+1)) : AEMeasurable (F i j)
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) := by
    dsimp [F]
    exact (((Lp.aestronglyMeasurable W).aemeasurable.comp_quasiMeasurePreserving
      quasiMeasurePreserving_fst).norm.add
      ((Lp.aestronglyMeasurable W).aemeasurable.comp_quasiMeasurePreserving
        quasiMeasurePreserving_snd).norm).pow_const 12 |>.mul
      ((((Lp.aestronglyMeasurable (Q i j)).aemeasurable.comp_quasiMeasurePreserving
        quasiMeasurePreserving_snd).sub
        ((Lp.aestronglyMeasurable (Q i j)).aemeasurable.comp_quasiMeasurePreserving
          quasiMeasurePreserving_fst)).mul
          ((domainFourierIndicator_continuous hs
            (by simpa using measure_lt_top (volume.restrict Ω) univ)).measurable.comp
            (measurable_fst.sub measurable_snd)).aemeasurable |>.norm.pow_const 2)
        |>.ennreal_ofReal
  have he (ξ η : Ambient d) (hx : (∀ i j,Q i j ξ=D.correctedMatrix l γ z ξ i j) ∧
      ‖W ξ‖=D.weight z ξ)
      (hy : (∀ i j,Q i j η=D.correctedMatrix l γ z η i j) ∧
        ‖W η‖=D.weight z η) :
      ENNReal.ofReal ((D.weight z ξ+D.weight z η)^12*
        ‖D.correctedMatrix l γ z η-D.correctedMatrix l γ z ξ‖^2*
          ‖domainFourierIndicator Ω (ξ-η)‖^2)=
        ∑ i,∑ j,F i j (ξ,η) := by
    dsimp only [F]
    simp_rw [hx.1,hy.1,hx.2,hy.2,norm_mul,mul_pow]
    have hh := ofReal_weighted_frobenius_sq
      ((D.weight z ξ+D.weight z η)^12) (‖domainFourierIndicator Ω (ξ-η)‖^2)
      (by positivity) (sq_nonneg _)
      (D.correctedMatrix l γ z η-D.correctedMatrix l γ z ξ)
    convert! hh using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simp only [Matrix.sub_apply]
    ring
  unfold weightedMatrixKernel weightedFourierKernelEnergy
  have hraw : (∫⁻ ξ,∫⁻ η,ENNReal.ofReal
      ((D.weight z ξ+D.weight z η)^12*
        ‖D.correctedMatrix l γ z η-D.correctedMatrix l γ z ξ‖^2*
          ‖domainFourierIndicator Ω (ξ-η)‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d)=
      ∫⁻ p,∑ i,∑ j,F i j p
        ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d) := by
    rw [lintegral_prod]
    · apply lintegral_congr_ae
      filter_upwards [hrep] with ξ hx
      apply lintegral_congr_ae
      filter_upwards [hrep] with η hy
      exact he ξ η hx hy
    · exact Finset.aemeasurable_fun_sum _ (fun i _ =>
        Finset.aemeasurable_fun_sum _ (fun j _ => hF i j))
  rw [hraw,lintegral_finsetSum']
  · apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_finsetSum']
    · apply Finset.sum_congr rfl
      intro j _
      exact lintegral_prod _ (hF i j)
    · exact fun j _ => hF i j
  · exact fun i _ => Finset.aemeasurable_fun_sum _ (fun j _ => hF i j)

set_option maxHeartbeats 500000 in
/-- Left weighting acts on the true matrix commutator. No F₀ bound
or coordinate number appears in the coefficient. -/
theorem weightedMatrixFourierCommutator_energy_le {l : ℝ}
    (hl : 0<l) (γ z : ℂ) :
    hilbertSchmidtEnergy (D.weightedMatrixFourierCommutator hs hl γ z)
      (finiteHilbertBasis c)≤D.weightedMatrixKernel Ω l γ z := by
  rw [D.weightedMatrixFourierCommutator_blocks hs hl γ z,
    finiteMatrixOperator_energy,D.weightedMatrixKernel_eq_sum_entries hs hl γ z]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply weightedFourierCommutator_energy_le_twelve hs c
  filter_upwards [MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hw
  change D.weightLp z ξ=D.weightRaw z ξ at hw
  rw [hw,weightRaw,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
  exact D.weight_one_le z ξ

def matrixFourierIsometry (_D : PrimaryProfileData d K m) :
    PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω) →ₗᵢ[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) :=
  finiteDiagonalIsometry (domainFourierIsometry hs)

omit [IsFiniteMeasure (volume.restrict Ω)] in
lemma matrixFourierIsometry_projection :
    (D.matrixFourierIsometry hs).toContinuousLinearMap.comp
      (adjoint (D.matrixFourierIsometry hs).toContinuousLinearMap)=
        D.matrixFourierProjection hs :=
  finiteDiagonalIsometry_projection _

def weightedMatrixOffDiagonal {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) :=
  ((D.matrixWeightMultiplier z).comp (D.matrixFourierIsometry hs).toContinuousLinearMap).comp
    (adjoint (compressionOffDiagonal (D.matrixFourierIsometry hs)
      (adjoint (D.correctedMatrixMultiplier hl γ z))))

set_option maxHeartbeats 500000 in
/-- The source block X is lifted back to the original vector Fourier
space before F₀ acts. Its energy is bounded by the same matrix
kernel, with no commutation of F₀ through the domain projection. -/
theorem weightedMatrixOffDiagonal_energy_le {l : ℝ}
    (hl : 0<l) (γ z : ℂ) :
    hilbertSchmidtEnergy (D.weightedMatrixOffDiagonal hs hl γ z)
      (finiteHilbertBasis c)≤D.weightedMatrixKernel Ω l γ z := by
  have hh := weighted_compressionOffDiagonal_adjoint_energy_le
    (D.matrixFourierIsometry hs) (D.correctedMatrixMultiplier hl γ z)
      (D.matrixWeightMultiplier z) (finiteHilbertBasis c)
  dsimp only at hh
  rw [D.matrixFourierIsometry_projection hs] at hh
  exact hh.trans (D.weightedMatrixFourierCommutator_energy_le hs c hl γ z)

end PrimaryProfileData

set_option maxHeartbeats 1000000 in
/-- The manuscript’s actual vector matrix X block has W alpha primary
decay. The current support is the main band with active continuation
and zero frozen real base translations. -/
theorem actual_primary_weighted_matrix_offDiagonal_bound {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 8*((24:ℝ)+96/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {κ : Type*} [Countable κ]
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+((J+1)+K))))) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (by norm_num at hscale ⊢; exact hscale)) hρ hρ' hσ
    hilbertSchmidtEnergy (D.weightedMatrixOffDiagonal hs hl γ z)
      (finiteHilbertBasis c)≤
      ENNReal.ofReal (5*primaryWeightedTranslationMassConstant ρ t l γ*
        Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*
          weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2)*
            heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2)) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
      (by norm_num at hscale ⊢; exact hscale)) hρ hρ' hσ
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  exact (D.weightedMatrixOffDiagonal_energy_le hs c hl γ z).trans
    (actual_primary_weighted_matrix_kernel_bound hn hK e he t hscale
      hdim hretain hρ hρ' hσ hl γ hz hs hp hf)

end HighDimPolya

end
end

/-! ## The inverse of the primary matrix multiplier

This is the vector Fourier L² operator, with the original rank-one
projector at each momentum. Both inverse identities are proved and
the reciprocal is identified with the unique resolvent.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

def correctedMatrixReciprocal (l a : ℝ) (γ z : ℂ) (ξ : Ambient d) :
    Matrix (Fin (K+1)) (Fin (K+1)) ℂ :=
  rankOneMatrixReciprocal (gradientLiftDirection D.R D.e ξ) (a:ℂ)
    (D.correctedExtension l γ z ξ)

lemma measurable_correctedMatrixReciprocal (l a : ℝ) (γ z : ℂ) :
    Measurable (D.correctedMatrixReciprocal l a γ z) := by
  have hp : Measurable (gradientLiftProjector D.R D.e) :=
    (differentiable_gradientLiftProjector D.R D.e).continuous.measurable
  have hq : Measurable (D.correctedExtension l γ z) :=
    D.measurable_correctedRaw l γ (primaryClip m z)
  change Measurable (fun ξ => (a:ℂ)⁻¹ • (1-gradientLiftProjector D.R D.e ξ)+
    ((a:ℂ)-D.correctedExtension l γ z ξ)⁻¹ • gradientLiftProjector D.R D.e ξ)
  exact ((measurable_const : Measurable (fun _ : Ambient d => (a:ℂ)⁻¹)).smul
    (measurable_const.sub hp)).add
    (((measurable_const.sub hq).inv).smul hp)

lemma matrixReciprocalGap_pos {a : ℝ} (ha : 0<a) {z : ℂ} (hu : 0<z.im) :
    0 < min (a/2) (D.gammaDiskSector z*a/2) := by
  exact lt_min (by positivity) (by
    exact div_pos (mul_pos (D.gammaDiskSector_pos hu) ha) (by norm_num))

lemma correctedMatrix_isStarNormal (l : ℝ) (γ z : ℂ) (ξ : Ambient d) :
    IsStarNormal (D.correctedMatrix l γ z ξ) := by
  rw [isStarNormal_iff,commute_iff_eq]
  have hp : star (gradientLiftProjector D.R D.e ξ)=gradientLiftProjector D.R D.e ξ :=
    gradientLiftProjector_conjTranspose D.R D.e ξ
  simp only [correctedMatrix,star_smul,hp,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm]

/-- The pointwise Hilbert operator norm keeps F₀ at the same momentum.
The zero eigenvalues on the orthogonal complement are included. -/
theorem correctedMatrixReciprocal_norm_le_weight {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) (ξ : Ambient d) :
    ‖matrixHilbertOperator (D.correctedMatrixReciprocal l a γ z ξ)‖≤
      D.weight z ξ/min (a/2) (D.gammaDiskSector z*a/2) := by
  have hδ := D.matrixReciprocalGap_pos ha hu
  have hF : 0<D.weight z ξ :=
    lt_of_lt_of_le (by norm_num) (D.weight_one_le z ξ)
  have hpoint := D.correctedRaw_disk_reciprocal_weighted hl ha γ₀ hγ₀ hz hu hγ ξ
  have ha' : ‖(a:ℂ)⁻¹‖≤D.weight z ξ/min (a/2) (D.gammaDiskSector z*a/2) := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ ha hδ).mpr
    have hδa : min (a/2) (D.gammaDiskSector z*a/2)≤a :=
      (min_le_left _ _).trans (by linarith)
    simpa only [one_mul] using
      hδa.trans (le_mul_of_one_le_left ha.le (D.weight_one_le z ξ))
  have hn : ‖gradientLiftDirection D.R D.e ξ‖=1 := by
    nlinarith only [gradientLiftDirection_norm_sq D.R D.radius_ne_zero D.e ξ,
      norm_nonneg (gradientLiftDirection D.R D.e ξ)]
  apply rankOneMatrixReciprocal_norm_le _ hn _ _ (div_nonneg hF.le hδ.le) ha'
  simpa only [congrFun (D.correctedExtension_eq hz l γ) ξ] using hpoint.2

theorem correctedMatrixReciprocal_inverse {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) (ξ : Ambient d) :
    ((a:ℂ) • (1 : Matrix (Fin (K+1)) (Fin (K+1)) ℂ)-
      D.correctedMatrix l γ z ξ)*D.correctedMatrixReciprocal l a γ z ξ=1 ∧
    D.correctedMatrixReciprocal l a γ z ξ*
      ((a:ℂ) • (1 : Matrix (Fin (K+1)) (Fin (K+1)) ℂ)-
        D.correctedMatrix l γ z ξ)=1 := by
  apply rankOneMatrixReciprocal_inverse _
    (gradientLiftDirection_norm_sq D.R D.radius_ne_zero D.e ξ) _ _
    (Complex.ofReal_ne_zero.mpr ha.ne')
  simpa only [congrFun (D.correctedExtension_eq hz l γ) ξ] using
    (D.correctedRaw_disk_reciprocal_weighted hl ha γ₀ hγ₀ hz hu hγ ξ).1

lemma correctedMatrixReciprocalEntry_memLp {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) (i j : Fin (K+1)) :
    MemLp (fun ξ => D.correctedMatrixReciprocal l a γ z ξ i j)
      ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound
    (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (D.measurable_correctedMatrixReciprocal l a γ z))).aestronglyMeasurable)
    (D.weightBound z/min (a/2) (D.gammaDiskSector z*a/2))
  apply Filter.Eventually.of_forall
  intro ξ
  exact ((matrixHilbertOperator_entry_norm_le _ i j).trans
    (D.correctedMatrixReciprocal_norm_le_weight hl ha γ₀ hγ₀ hz hu hγ ξ)).trans
    (div_le_div_of_nonneg_right (D.weight_le_bound z ξ)
      (D.matrixReciprocalGap_pos ha hu).le)

def correctedMatrixReciprocalEntryLp {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) (i j : Fin (K+1)) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (D.correctedMatrixReciprocalEntry_memLp hl ha γ₀ hγ₀ hz hu hγ i j).toLp _

lemma correctedMatrixReciprocalEntryLp_coeFn {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) (i j : Fin (K+1)) :
    (D.correctedMatrixReciprocalEntryLp hl ha γ₀ hγ₀ hz hu hγ i j :
      Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
        fun ξ => D.correctedMatrixReciprocal l a γ z ξ i j :=
  MemLp.coeFn_toLp _

def correctedMatrixReciprocalMultiplier {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) :=
  finiteMatrixOperator (fun i j => boundedMultiplier _
    (D.correctedMatrixReciprocalEntryLp hl ha γ₀ hγ₀ hz hu hγ i j))

theorem correctedMatrixMultiplier_inverse {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    let R := D.correctedMatrixReciprocalMultiplier hl ha γ₀ hγ₀ hz hu hγ
    ((a:ℂ) • 1-D.correctedMatrixMultiplier hl γ z)*R=1 ∧
      R*((a:ℂ) • 1-D.correctedMatrixMultiplier hl γ z)=1 :=
  finiteLpMatrix_inverse _ _ _ _ _
    (D.correctedMatrixEntryLp_coeFn hl γ z)
    (D.correctedMatrixReciprocalEntryLp_coeFn hl ha γ₀ hγ₀ hz hu hγ) (a:ℂ)
    (D.correctedMatrixReciprocal_inverse hl ha γ₀ hγ₀ hz hu hγ)

theorem correctedMatrixMultiplier_disk_resolvent {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    (a:ℂ)∈resolventSet ℂ (D.correctedMatrixMultiplier hl γ z) := by
  have hh := D.correctedMatrixMultiplier_inverse hl ha γ₀ hγ₀ hz hu hγ
  apply spectrum.mem_resolventSet_of_left_right_inverse
  · simpa only [Algebra.algebraMap_eq_smul_one] using hh.1
  · simpa only [Algebra.algebraMap_eq_smul_one] using hh.2

theorem correctedMatrixMultiplier_resolvent_eq {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    resolvent (D.correctedMatrixMultiplier hl γ z) (a:ℂ)=
      D.correctedMatrixReciprocalMultiplier hl ha γ₀ hγ₀ hz hu hγ := by
  let M := D.correctedMatrixMultiplier hl γ z
  let R := D.correctedMatrixReciprocalMultiplier hl ha γ₀ hγ₀ hz hu hγ
  have hm := D.correctedMatrixMultiplier_disk_resolvent hl ha γ₀ hγ₀ hz hu hγ
  have hh := (D.correctedMatrixMultiplier_inverse hl ha γ₀ hγ₀ hz hu hγ).1
  calc
    _ = resolvent M (a:ℂ)*1 := (mul_one _).symm
    _ = resolvent M (a:ℂ)*(((a:ℂ) • 1-M)*R) := by rw [hh]
    _ = R := by rw [← mul_assoc,operator_resolvent_left_inverse M hm,one_mul]

lemma matrixWeightMultiplier_vector_coeFn (z : ℂ)
    (v : PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d))) :
    (fun ξ => finiteLpRepresentative _ (D.matrixWeightMultiplier z v) ξ)
      =ᵐ[angularFrequencyMeasure d] fun ξ =>
        (D.weight z ξ:ℂ) • finiteLpRepresentative _ v ξ := by
  have hh : ∀ᵐ ξ ∂angularFrequencyMeasure d,∀ i : Fin (K+1),
      D.weightMultiplier z (v i) ξ=(D.weight z ξ:ℂ)*v i ξ := by
    rw [ae_all_iff]
    intro i
    filter_upwards [boundedMultiplier_coeFn _ (D.weightLp z) (v i),
      MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hm hw
    change D.weightLp z ξ=D.weightRaw z ξ at hw
    change boundedMultiplier _ (D.weightLp z) (v i) ξ=(D.weight z ξ:ℂ)*v i ξ
    rw [hm,hw,weightRaw]
  filter_upwards [hh] with ξ hx
  apply PiLp.ext
  intro i
  exact hx i

theorem correctedMatrixMultiplier_resolvent_vector_coeFn {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z)
    (v : PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d))) :
    (fun ξ => finiteLpRepresentative _
      (resolvent (D.correctedMatrixMultiplier hl γ z) (a:ℂ) v) ξ)
      =ᵐ[angularFrequencyMeasure d] fun ξ =>
        matrixHilbertOperator (D.correctedMatrixReciprocal l a γ z ξ)
          (finiteLpRepresentative _ v ξ) := by
  rw [D.correctedMatrixMultiplier_resolvent_eq hl ha γ₀ hγ₀ hz hu hγ]
  exact finiteLpMatrix_vector_coeFn _ _ _
    (D.correctedMatrixReciprocalEntryLp_coeFn hl ha γ₀ hγ₀ hz hu hγ) v

/-- The vector resolvent is controlled by F₀ on its input.
The coefficient contains neither a global F₀ bound nor K+1. -/
theorem correctedMatrixMultiplier_resolvent_norm_le_weight {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z)
    (v : PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d))) :
    ‖resolvent (D.correctedMatrixMultiplier hl γ z) (a:ℂ) v‖≤
      (min (a/2) (D.gammaDiskSector z*a/2))⁻¹*‖D.matrixWeightMultiplier z v‖ := by
  apply finiteLp_norm_le_of_pointwise _ _ _
    (inv_nonneg.mpr (D.matrixReciprocalGap_pos ha hu).le)
  filter_upwards [D.correctedMatrixMultiplier_resolvent_vector_coeFn hl ha γ₀ hγ₀ hz hu hγ v,
    D.matrixWeightMultiplier_vector_coeFn z v] with ξ hr hw
  rw [hr,hw,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
  have hh := ((matrixHilbertOperator (D.correctedMatrixReciprocal l a γ z ξ)).le_opNorm
    (finiteLpRepresentative _ v ξ)).trans
      (mul_le_mul_of_nonneg_right
        (D.correctedMatrixReciprocal_norm_le_weight hl ha γ₀ hγ₀ hz hu hγ ξ)
        (norm_nonneg _))
  exact hh.trans_eq (by ring)

/-- The reciprocal difference has the exact noncommutative order:
the matrix difference is between the two pointwise inverses. -/
theorem correctedMatrixReciprocal_difference {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) (ξ η : Ambient d) :
    D.correctedMatrixReciprocal l a γ z η-D.correctedMatrixReciprocal l a γ z ξ=
      D.correctedMatrixReciprocal l a γ z ξ*
        (D.correctedMatrix l γ z η-D.correctedMatrix l γ z ξ)*
          D.correctedMatrixReciprocal l a γ z η := by
  have hh := inverse_difference_ordered _ _ _ _
    (D.correctedMatrixReciprocal_inverse hl ha γ₀ hγ₀ hz hu hγ ξ).2
    (D.correctedMatrixReciprocal_inverse hl ha γ₀ hγ₀ hz hu hγ η).1
  have he : ((a:ℂ) • (1 : Matrix (Fin (K+1)) (Fin (K+1)) ℂ)-
      D.correctedMatrix l γ z ξ)-
      ((a:ℂ) • (1 : Matrix (Fin (K+1)) (Fin (K+1)) ℂ)-
        D.correctedMatrix l γ z η)=
      D.correctedMatrix l γ z η-D.correctedMatrix l γ z ξ := by abel
  rw [he] at hh
  exact hh

theorem correctedMatrixReciprocal_difference_norm {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) (ξ η : Ambient d) :
    ‖D.correctedMatrixReciprocal l a γ z η-D.correctedMatrixReciprocal l a γ z ξ‖≤
      (min (a/2) (D.gammaDiskSector z*a/2))⁻¹^2*
        D.weight z ξ*D.weight z η*
          ‖D.correctedMatrix l γ z η-D.correctedMatrix l γ z ξ‖ := by
  rw [D.correctedMatrixReciprocal_difference hl ha γ₀ hγ₀ hz hu hγ ξ η]
  have hh := frobenius_sandwich_hilbert_norm
    (D.correctedMatrixReciprocal l a γ z ξ)
    (D.correctedMatrix l γ z η-D.correctedMatrix l γ z ξ)
    (D.correctedMatrixReciprocal l a γ z η)
  have hξ := D.correctedMatrixReciprocal_norm_le_weight hl ha γ₀ hγ₀ hz hu hγ ξ
  have hη := D.correctedMatrixReciprocal_norm_le_weight hl ha γ₀ hγ₀ hz hu hγ η
  have hFξ : 0≤D.weight z ξ := le_trans (by norm_num) (D.weight_one_le z ξ)
  have hFη : 0≤D.weight z η := le_trans (by norm_num) (D.weight_one_le z η)
  have hδ := (D.matrixReciprocalGap_pos ha hu).le
  refine hh.trans ?_
  calc
    _ ≤ (D.weight z ξ/min (a/2) (D.gammaDiskSector z*a/2))*
        ‖D.correctedMatrix l γ z η-D.correctedMatrix l γ z ξ‖*
        (D.weight z η/min (a/2) (D.gammaDiskSector z*a/2)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hξ (norm_nonneg _))
        hη (norm_nonneg _) (mul_nonneg (div_nonneg hFξ hδ) (norm_nonneg _))
    _ = _ := by ring

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Exact weighted Fourier kernel for finite matrix multipliers

The block energy is summed before estimating the matrix difference.
Both angular measures and the Frobenius norm are literal.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped InnerProductSpace ENNReal Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

lemma finiteMatrixOperator_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N : ℕ}
    (T : Fin N → Fin N → H →L[ℂ] H) :
    adjoint (finiteMatrixOperator T)=finiteMatrixOperator (fun i j => adjoint (T j i)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [adjoint_inner_left,PiLp.inner_apply,PiLp.inner_apply]
  simp only [finiteMatrixOperator_apply,inner_sum, sum_inner,adjoint_inner_left]
  rw [Finset.sum_comm]

variable {d N : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]

def finiteMatrixSymbol
    (Q : Fin N → Fin N → Lp ℂ ⊤ (angularFrequencyMeasure d))
    (ξ : Ambient d) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => Q i j ξ

def finiteMatrixFourierCommutator
    (Q : Fin N → Fin N → Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    PiLp 2 (fun _ : Fin N => Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ]
      PiLp 2 (fun _ : Fin N => Lp ℂ 2 (angularFrequencyMeasure d)) :=
  finiteDiagonalOperator (domainFourierProjection hs)*
      finiteMatrixOperator (fun i j => boundedMultiplier _ (Q i j))-
    finiteMatrixOperator (fun i j => boundedMultiplier _ (Q i j))*
      finiteDiagonalOperator (domainFourierProjection hs)

omit [IsFiniteMeasure (volume.restrict Ω)] in
lemma finiteMatrixFourierCommutator_blocks
    (Q : Fin N → Fin N → Lp ℂ ⊤ (angularFrequencyMeasure d))
    (W : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    (finiteDiagonalOperator (boundedMultiplier _ W)).comp
      (finiteMatrixFourierCommutator hs Q)=
        finiteMatrixOperator (fun i j => (boundedMultiplier _ W).comp
          (fourierMultiplierCommutator hs (Q i j))) := by
  unfold finiteMatrixFourierCommutator
  change (finiteDiagonalOperator (boundedMultiplier _ W)).comp
    ((finiteDiagonalOperator (domainFourierProjection hs)).comp
        (finiteMatrixOperator (fun i j => boundedMultiplier _ (Q i j)))-
      (finiteMatrixOperator (fun i j => boundedMultiplier _ (Q i j))).comp
        (finiteDiagonalOperator (domainFourierProjection hs)))=_
  rw [finiteDiagonalOperator_comp_matrix,finiteMatrixOperator_comp_diagonal,
    ← finiteMatrixOperator_sub,finiteDiagonalOperator_comp_matrix]
  rfl

set_option maxHeartbeats 900000 in
/-- Equality, including infinite energies. The matrix is assembled
from the L∞ representatives; no dimension factor is introduced. -/
theorem finiteMatrixFourierCommutator_energy_kernel
    (Q : Fin N → Fin N → Lp ℂ ⊤ (angularFrequencyMeasure d))
    (W : Lp ℂ ⊤ (angularFrequencyMeasure d))
    {κ : Type*} [Countable κ]
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy ((finiteDiagonalOperator (boundedMultiplier _ W)).comp
      (finiteMatrixFourierCommutator hs Q)) (finiteHilbertBasis c)=
      ∫⁻ ξ,∫⁻ η,ENNReal.ofReal
        (‖W ξ‖^2*‖finiteMatrixSymbol Q η-finiteMatrixSymbol Q ξ‖^2*
            ‖domainFourierIndicator Ω (ξ-η)‖^2)
          ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  rw [finiteMatrixFourierCommutator_blocks,finiteMatrixOperator_energy]
  simp_rw [weightedFourierCommutator_energy_kernel hs _ _ c]
  let F := fun i j : Fin N => fun p : Ambient d × Ambient d =>
    ENNReal.ofReal (‖W p.1‖^2*‖Q i j p.2-Q i j p.1‖^2*
      ‖domainFourierIndicator Ω (p.1-p.2)‖^2)
  have hF (i j : Fin N) : AEMeasurable (F i j)
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) := by
    dsimp [F]
    have hw := ((Lp.aestronglyMeasurable W).aemeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_fst (μ := angularFrequencyMeasure d)
        (ν := angularFrequencyMeasure d))).norm.pow_const 2
    have hq := (((Lp.aestronglyMeasurable (Q i j)).aemeasurable.comp_quasiMeasurePreserving
        quasiMeasurePreserving_snd).sub
        ((Lp.aestronglyMeasurable (Q i j)).aemeasurable.comp_quasiMeasurePreserving
          quasiMeasurePreserving_fst)).norm.pow_const 2
    have hc := (((domainFourierIndicator_continuous hs
        (by simpa using measure_lt_top (volume.restrict Ω) Set.univ)).measurable.comp
        (measurable_fst.sub measurable_snd)).norm.pow_const 2).aemeasurable
          (μ := (angularFrequencyMeasure d).prod (angularFrequencyMeasure d))
    exact ((hw.mul hq).mul hc).ennreal_ofReal
  have he (ξ η : Ambient d) :
      ENNReal.ofReal (‖W ξ‖^2*‖finiteMatrixSymbol Q η-finiteMatrixSymbol Q ξ‖^2*
          ‖domainFourierIndicator Ω (ξ-η)‖^2)=∑ i,∑ j,F i j (ξ,η) :=
    ofReal_weighted_frobenius_sq _ _ (sq_nonneg _) (sq_nonneg _) _
  have hraw : (∫⁻ ξ,∫⁻ η,ENNReal.ofReal
      (‖W ξ‖^2*‖finiteMatrixSymbol Q η-finiteMatrixSymbol Q ξ‖^2*
          ‖domainFourierIndicator Ω (ξ-η)‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d)=
      ∫⁻ p,∑ i,∑ j,F i j p
        ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d) := by
    rw [lintegral_prod]
    · apply lintegral_congr
      intro ξ
      apply lintegral_congr
      exact he ξ
    · exact Finset.aemeasurable_fun_sum _ (fun i _ =>
        Finset.aemeasurable_fun_sum _ (fun j _ => hF i j))
  rw [hraw,lintegral_finsetSum']
  · apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_finsetSum']
    · apply Finset.sum_congr rfl
      intro j _
      rw [lintegral_prod _ (hF i j)]
      apply lintegral_congr
      intro ξ
      apply lintegral_congr
      intro η
      dsimp only [F]
      simp only [norm_mul,mul_pow,mul_assoc]
    · exact fun j _ => hF i j
  · exact fun i _ => Finset.aemeasurable_fun_sum _ (fun j _ => hF i j)

end HighDimPolya

end
end

/-! ## The weighted matrix resolvent Y kernel

The reciprocal difference uses Hilbert operator norms on its two
outer factors and the Frobenius norm on the original matrix difference.
The weight stays on the left of the Fourier commutator.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

theorem correctedMatrixReciprocal_weighted_difference {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) (ξ η : Ambient d) :
    D.weight z ξ*
        ‖(D.correctedMatrixReciprocal l a γ z η).conjTranspose-
          (D.correctedMatrixReciprocal l a γ z ξ).conjTranspose‖≤
      (min (a/2) (D.gammaDiskSector z*a/2))⁻¹^2*
        (D.weight z ξ+D.weight z η)^6*
          ‖D.correctedMatrix l γ z η-D.correctedMatrix l γ z ξ‖ := by
  rw [← Matrix.conjTranspose_sub,Matrix.frobenius_norm_conjTranspose]
  have hx : 0≤D.weight z ξ := le_trans (by norm_num) (D.weight_one_le z ξ)
  have hy : 0≤D.weight z η := le_trans (by norm_num) (D.weight_one_le z η)
  have hs : 1≤D.weight z ξ+D.weight z η := by linarith [D.weight_one_le z ξ]
  have hp : D.weight z ξ*(D.weight z ξ*D.weight z η)≤
      (D.weight z ξ+D.weight z η)^6 := by
    calc
      _ ≤ (D.weight z ξ+D.weight z η)*
          ((D.weight z ξ+D.weight z η)*(D.weight z ξ+D.weight z η)) := by
        gcongr <;> linarith
      _ = (D.weight z ξ+D.weight z η)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hs (by norm_num)
  calc
    _ ≤ D.weight z ξ*((min (a/2) (D.gammaDiskSector z*a/2))⁻¹^2*
        D.weight z ξ*D.weight z η*
          ‖D.correctedMatrix l γ z η-D.correctedMatrix l γ z ξ‖) :=
      mul_le_mul_of_nonneg_left
        (D.correctedMatrixReciprocal_difference_norm hl ha γ₀ hγ₀ hz hu hγ ξ η) hx
    _ = (min (a/2) (D.gammaDiskSector z*a/2))⁻¹^2*
        (D.weight z ξ*(D.weight z ξ*D.weight z η))*
          ‖D.correctedMatrix l γ z η-D.correctedMatrix l γ z ξ‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) (norm_nonneg _)

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {κ : Type*} [Countable κ]
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def weightedMatrixResolventCommutator {l : ℝ} (hl : 0<l) (a γ z : ℂ) :
    PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) :=
  (D.matrixWeightMultiplier z).comp
    (D.matrixFourierProjection hs*adjoint (resolvent (D.correctedMatrixMultiplier hl γ z) a)-
      adjoint (resolvent (D.correctedMatrixMultiplier hl γ z) a)*D.matrixFourierProjection hs)

set_option maxHeartbeats 900000 in
/-- The vector resolvent commutator is bounded by δ⁻⁴
times the same twelve-weight kernel as the matrix X block. -/
theorem weightedMatrixResolventCommutator_energy_le {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    hilbertSchmidtEnergy (D.weightedMatrixResolventCommutator hs hl (a:ℂ) γ z)
        (finiteHilbertBasis c)≤
      ENNReal.ofReal ((min (a/2) (D.gammaDiskSector z*a/2))⁻¹^4)*
        D.weightedMatrixKernel Ω l γ z := by
  let R := D.correctedMatrixReciprocalEntryLp hl ha γ₀ hγ₀ hz hu hγ
  let Q := fun i j : Fin (K+1) => star (R j i)
  let W := D.weightLp z
  have hop : D.weightedMatrixResolventCommutator hs hl (a:ℂ) γ z=
      (finiteDiagonalOperator (boundedMultiplier _ W)).comp
        (finiteMatrixFourierCommutator hs Q) := by
    unfold weightedMatrixResolventCommutator
    rw [D.correctedMatrixMultiplier_resolvent_eq hl ha γ₀ hγ₀ hz hu hγ]
    simp only [correctedMatrixReciprocalMultiplier,finiteMatrixOperator_adjoint,
      boundedMultiplier_adjoint]
    rfl
  have hrep : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      finiteMatrixSymbol Q ξ=(D.correctedMatrixReciprocal l a γ z ξ).conjTranspose ∧
        ‖W ξ‖=D.weight z ξ := by
    have hq : ∀ᵐ ξ ∂angularFrequencyMeasure d,∀ i j : Fin (K+1),
        Q i j ξ=(D.correctedMatrixReciprocal l a γ z ξ).conjTranspose i j := by
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro j
      filter_upwards [Lp.coeFn_star (R j i),
        D.correctedMatrixReciprocalEntryLp_coeFn hl ha γ₀ hγ₀ hz hu hγ j i]
        with ξ hstar hr
      change star (R j i) ξ=(D.correctedMatrixReciprocal l a γ z ξ).conjTranspose i j
      rw [hstar,Pi.star_apply]
      change star (R j i ξ)=star (D.correctedMatrixReciprocal l a γ z ξ j i)
      rw [hr]
    filter_upwards [hq,MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hq hw
    refine ⟨by ext i j; exact hq i j,?_⟩
    change W ξ=D.weightRaw z ξ at hw
    rw [hw,weightRaw,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
  rw [hop,finiteMatrixFourierCommutator_energy_kernel hs Q W c,
    weightedMatrixKernel,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hrep] with ξ hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hrep] with η hy
  rw [hx.1,hy.1,hx.2,← ENNReal.ofReal_mul (by positivity :
    0≤(min (a/2) (D.gammaDiskSector z*a/2))⁻¹^4)]
  apply ENNReal.ofReal_le_ofReal
  have hh := pow_le_pow_left₀
    (mul_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ)) (norm_nonneg _))
    (D.correctedMatrixReciprocal_weighted_difference hl ha γ₀ hγ₀ hz hu hγ ξ η) 2
  have ht := mul_le_mul_of_nonneg_right hh
    (sq_nonneg ‖domainFourierIndicator Ω (ξ-η)‖)
  simpa only [mul_pow,← pow_mul,show 2*2=4 by norm_num,show 6*2=12 by norm_num,
    mul_assoc] using ht

def weightedMatrixResolventOffDiagonal {l : ℝ} (hl : 0<l) (a γ z : ℂ) :
    PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) :=
  ((D.matrixWeightMultiplier z).comp (D.matrixFourierIsometry hs).toContinuousLinearMap).comp
    (adjoint (compressionOffDiagonal (D.matrixFourierIsometry hs)
      (resolvent (D.correctedMatrixMultiplier hl γ z) a)))

/-- The source Y block is lifted to the original vector
Fourier space before weighting. F₀ is never commuted through P. -/
theorem weightedMatrixResolventOffDiagonal_energy_le {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    hilbertSchmidtEnergy (D.weightedMatrixResolventOffDiagonal hs hl (a:ℂ) γ z)
        (finiteHilbertBasis c)≤
      ENNReal.ofReal ((min (a/2) (D.gammaDiskSector z*a/2))⁻¹^4)*
        D.weightedMatrixKernel Ω l γ z := by
  have hh := weighted_compressionOffDiagonal_adjoint_energy_le
    (D.matrixFourierIsometry hs) (adjoint (resolvent (D.correctedMatrixMultiplier hl γ z) (a:ℂ)))
      (D.matrixWeightMultiplier z) (finiteHilbertBasis c)
  dsimp only at hh
  rw [adjoint_adjoint,D.matrixFourierIsometry_projection hs] at hh
  exact hh.trans (D.weightedMatrixResolventCommutator_energy_le hs c
    hl ha γ₀ hγ₀ hz hu hγ)

end PrimaryProfileData

set_option maxHeartbeats 1000000 in
/-- Main-band source decay for the weighted matrix Y block.
All kernel estimates are consumed from the primary construction. -/
theorem actual_primary_weighted_matrix_resolvent_offDiagonal_bound {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 8*((24:ℝ)+96/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l a : ℝ} (hl : 0<l) (ha : 0<a) (γ₀ : ℝ)
    (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {κ : Type*} [Countable κ]
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+((J+1)+K))))) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (by norm_num at hscale ⊢; exact hscale)) hρ hρ' hσ
    ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z →
    hilbertSchmidtEnergy (D.weightedMatrixResolventOffDiagonal hs hl (a:ℂ) γ z)
      (finiteHilbertBasis c)≤
      ENNReal.ofReal ((min (a/2) (D.gammaDiskSector z*a/2))⁻¹^4)*
        ENNReal.ofReal (5*primaryWeightedTranslationMassConstant ρ t l γ*
          Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*
            weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2)*
              heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2)) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
      (by norm_num at hscale ⊢; exact hscale)) hρ hρ' hσ
  intro hγ
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  exact (D.weightedMatrixResolventOffDiagonal_energy_le hs c hl ha γ₀ hγ₀ hz hu hγ).trans
    (mul_le_mul' le_rfl (actual_primary_weighted_matrix_kernel_bound hn hK e he t hscale
      hdim hretain hρ hρ' hσ hl γ hz hs hp hf))

end HighDimPolya

end
end

/-! ## The inverse of the primary vector domain compression

Compactness comes from the square-integrable entries.
The global amplitude and weight bounds are used only to construct
the inverse; they are not coefficients in the source trace estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false

lemma rankOneMatrix_imaginary_energy {N : ℕ}
    (u v : PiLp 2 (fun _ : Fin N => ℂ)) (hu : ‖u‖=1)
    (q : ℂ) {τ : ℝ} (hsign : τ*‖q‖^2≤-q.im) :
    τ*‖matrixHilbertOperator (q • vectorOuterMatrix u u) v‖^2≤
      -(⟪v,matrixHilbertOperator (q • vectorOuterMatrix u u) v⟫_ℂ).im := by
  rw [matrixHilbertOperator_smul,matrixHilbertOperator_outer,smul_apply,
    InnerProductSpace.rankOne_apply,smul_smul,norm_smul,norm_mul,hu,mul_one,mul_pow]
  have he : ⟪v,(q*⟪u,v⟫_ℂ) • u⟫_ℂ=q*(‖⟪u,v⟫_ℂ‖^2:ℝ) := by
    have hc : ⟪v,u⟫_ℂ=star ⟪u,v⟫_ℂ := (inner_conj_symm v u).symm
    rw [inner_smul_right,hc]
    have hh := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (⟪u,v⟫_ℂ)
    simp only [RCLike.inner_apply'] at hh
    rw [← RCLike.ofReal_pow] at hh
    calc
      _ = q*((starRingEnd ℂ) (⟪u,v⟫_ℂ)*⟪u,v⟫_ℂ) := by
        simp only [RCLike.star_def]
        ring
      _ = _ := by rw [hh]; rfl
  rw [he,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
  nlinarith only [mul_le_mul_of_nonneg_right hsign (sq_nonneg ‖⟪u,v⟫_ℂ‖)]

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

lemma correctedMatrixEntry_memLp_two {l : ℝ} (hl : 0<l) (γ z : ℂ)
    (i j : Fin (K+1)) :
    MemLp (fun ξ => D.correctedMatrix l γ z ξ i j) 2 (angularFrequencyMeasure d) := by
  apply D.base_memLp_two.of_le_mul
    (((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp (D.measurable_correctedMatrix l γ z))).aestronglyMeasurable)
    (c := (1+‖γ‖)*D.boundConstant)
  apply Filter.Eventually.of_forall
  intro ξ
  have h := (frobenius_matrix_entry_norm_le (D.correctedMatrix l γ z ξ) i j).trans
    ((D.correctedMatrix_norm D.radius_ne_zero l γ z ξ).le.trans
      (D.correctedExtension_norm_bound hl γ z ξ))
  simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (liftedTrialSymbol_pos _ _ _ _ _ _)] using! h

def correctedMatrixCompression {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω) :=
  isometricCompression (D.matrixFourierIsometry hs) (D.correctedMatrixMultiplier hl γ z)

lemma correctedMatrixCompression_eq_blocks {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    D.correctedMatrixCompression hs hl γ z=
      finiteMatrixOperator (fun i j =>
        domainMultiplierCompression hs (D.correctedMatrixEntryLp hl γ z i j)) :=
  finiteMatrixOperator_isometricCompression _ _

theorem correctedMatrixCompression_isCompact {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    IsCompactOperator (D.correctedMatrixCompression hs hl γ z) := by
  rw [D.correctedMatrixCompression_eq_blocks hs hl γ z]
  apply finiteMatrixOperator_isCompact
  intro i j
  apply domainMultiplierCompression_isCompact hs _ _ b
  exact (memLp_congr_ae (D.correctedMatrixEntryLp_coeFn hl γ z i j).symm).mp
    (D.correctedMatrixEntry_memLp_two hl γ z i j)

def matrixDiskCoercivity (γ z : ℂ) : ℝ :=
  D.gammaDiskSector z/(D.amplitudeBound γ*D.weightBound z)

lemma matrixDiskCoercivity_pos {γ z : ℂ} (hu : 0<z.im) :
    0<D.matrixDiskCoercivity γ z :=
  div_pos (D.gammaDiskSector_pos hu)
    (mul_pos (D.amplitudeBound_pos γ) (D.weightBound_pos z))

lemma correctedRaw_disk_unweighted_energy {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) (ξ : Ambient d) :
    D.matrixDiskCoercivity γ z*‖D.correctedRaw l γ z ξ‖^2≤
      -(D.correctedRaw l γ z ξ).im := by
  have hi : 0≤-(D.correctedRaw l γ z ξ).im := by
    rcases D.correctedRaw_disk_strict_sign hl γ₀ hγ₀ hz hu hγ ξ with h | h
    · simp [h]
    · linarith
  have hs := (D.correctedRaw_disk_weighted_sector hl γ₀ hγ₀ hz hu hγ ξ).trans
    (mul_le_mul_of_nonneg_left (D.weight_le_bound z ξ) hi)
  have hh := mul_le_mul_of_nonneg_right hs (norm_nonneg (D.correctedRaw l γ z ξ))
  have ha := mul_le_mul_of_nonneg_left (D.correctedRaw_norm_le_bound hl γ hz ξ)
    (mul_nonneg hi (D.weightBound_pos z).le)
  unfold matrixDiskCoercivity
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos (D.amplitudeBound_pos γ) (D.weightBound_pos z))).mpr
  nlinarith only [hh,ha]

theorem correctedMatrixMultiplier_disk_imaginary_energy {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z)
    (v : PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d))) :
    D.matrixDiskCoercivity γ z*‖D.correctedMatrixMultiplier hl γ z v‖^2≤
      -(⟪v,D.correctedMatrixMultiplier hl γ z v⟫_ℂ).im := by
  apply finiteLpMatrix_imaginary_energy _ _ (D.correctedMatrix l γ z)
    (D.correctedMatrixEntryLp_coeFn hl γ z) _ v
  apply Filter.Eventually.of_forall
  intro ξ u
  have hn : ‖gradientLiftDirection D.R D.e ξ‖=1 := by
    nlinarith only [gradientLiftDirection_norm_sq D.R D.radius_ne_zero D.e ξ,
      norm_nonneg (gradientLiftDirection D.R D.e ξ)]
  apply rankOneMatrix_imaginary_energy _ _ hn
  simpa only [congrFun (D.correctedExtension_eq hz l γ) ξ] using
    D.correctedRaw_disk_unweighted_energy hl γ₀ hγ₀ hz hu hγ ξ

/-- The vector compression, with all its nonzero spectrum,
has a genuine inverse throughout the closed upper half-plane. -/
theorem correctedMatrixCompression_disk_resolvent {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    {l : ℝ} (hl : 0<l) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z)
    {a : ℂ} (ha : a≠0) (haim : 0≤a.im) :
    a∈resolventSet ℂ (D.correctedMatrixCompression hs hl γ z) :=
  isometricCompression_mem_resolventSet_of_sign (D.matrixFourierIsometry hs)
    (D.correctedMatrixMultiplier hl γ z) (D.matrixDiskCoercivity_pos hu)
    (D.correctedMatrixMultiplier_disk_imaginary_energy hl γ₀ hγ₀ hz hu hγ)
    (D.correctedMatrixCompression_isCompact hs b hl γ z) ha haim

end PrimaryProfileData
end HighDimPolya

end
end
