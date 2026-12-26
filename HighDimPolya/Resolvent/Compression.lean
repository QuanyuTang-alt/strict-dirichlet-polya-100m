/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Scalar.Polynomials
import Mathlib.Tactic

/-! # Weighted compressions and dissipative resolvents -/

/-! ## The resolvent of an orthogonal compression

All inverses below are the algebraic resolvent at a point of its
resolvent set. The compression acts on the original Hilbert space of
the isometric inclusion, rather than on a replacement spectral model.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace G] in
lemma operator_resolvent_right_inverse (M : G →L[ℂ] G) {z : ℂ}
    (hz : z ∈ resolventSet ℂ M) :
    (z • (1 : G →L[ℂ] G)-M)*resolvent M z=1 := by
  simpa only [resolvent,Algebra.algebraMap_eq_smul_one] using
    Ring.mul_inverse_cancel (algebraMap ℂ (G →L[ℂ] G) z-M) hz

omit [CompleteSpace G] in
lemma operator_resolvent_left_inverse (M : G →L[ℂ] G) {z : ℂ}
    (hz : z ∈ resolventSet ℂ M) :
    resolvent M z*(z • (1 : G →L[ℂ] G)-M)=1 := by
  simpa only [resolvent,Algebra.algebraMap_eq_smul_one] using
    Ring.inverse_mul_cancel (algebraMap ℂ (G →L[ℂ] G) z-M) hz

/-- The operator on the source of the isometric inclusion. -/
def isometricCompression (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) : H →L[ℂ] H :=
  (adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)

/-- The inverse after compression minus the compression of the inverse. -/
def relativeCompressionResolvent (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) (z : ℂ) :
    H →L[ℂ] H :=
  resolvent (isometricCompression U M) z-
    (adjoint U.toContinuousLinearMap).comp ((resolvent M z).comp U.toContinuousLinearMap)

lemma isometricCompression_apply (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) (v : H) :
    isometricCompression U M v=adjoint U.toContinuousLinearMap (M (U v)) := rfl

set_option maxHeartbeats 800000 in
/-- The exact compressed resolvent equation from the manuscript.
No commutativity or self-adjointness of the complexified multiplier is
required. Both membership hypotheses assert genuine invertibility. -/
theorem relativeCompressionResolvent_identity (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) {z : ℂ}
    (hM : z ∈ resolventSet ℂ M)
    (hC : z ∈ resolventSet ℂ (isometricCompression U M)) :
    relativeCompressionResolvent U M z=
      -(resolvent (isometricCompression U M) z).comp
        ((adjoint U.toContinuousLinearMap).comp
          (M.comp (compressionOffDiagonal U (resolvent M z)))) := by
  let R := resolvent M z
  let C := resolvent (isometricCompression U M) z
  have hR (v : G) : z • R v-M (R v)=v := by
    have h := congrArg (fun T : G →L[ℂ] G => T v)
      (operator_resolvent_right_inverse M hM)
    exact h
  have hCl (v : H) : C (z • v-isometricCompression U M v)=v := by
    have h := congrArg (fun T : H →L[ℂ] H => T v)
      (operator_resolvent_left_inverse (isometricCompression U M) hC)
    exact h
  apply ContinuousLinearMap.ext
  intro v
  let w := adjoint U.toContinuousLinearMap (R (U v))
  have he : z • w-isometricCompression U M w=
      v+adjoint U.toContinuousLinearMap
        (M (R (U v)-U (adjoint U.toContinuousLinearMap (R (U v))))) := by
    have hh := congrArg (adjoint U.toContinuousLinearMap) (hR (U v))
    rw [map_sub,map_smul,isometric_inclusion_adjoint_left_inverse] at hh
    change z • w-adjoint U.toContinuousLinearMap (M (R (U v)))=v at hh
    simp only [isometricCompression_apply,map_sub,w]
    change z • adjoint U.toContinuousLinearMap (R (U v))-
        adjoint U.toContinuousLinearMap
          (M (U (adjoint U.toContinuousLinearMap (R (U v)))))=_
    calc
      _ = (z • adjoint U.toContinuousLinearMap (R (U v))-
          adjoint U.toContinuousLinearMap (M (R (U v))))+
          (adjoint U.toContinuousLinearMap (M (R (U v)))-
            adjoint U.toContinuousLinearMap
              (M (U (adjoint U.toContinuousLinearMap (R (U v)))))) := by abel
      _ = _ := by rw [hh]
  have hh := hCl w
  rw [he,map_add] at hh
  change C v-w= -C (adjoint U.toContinuousLinearMap
    (M (R (U v)-U (adjoint U.toContinuousLinearMap (R (U v))))))
  rw [← hh]
  abel

lemma compressionOffDiagonal_adjoint (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) :
    adjoint (compressionOffDiagonal U (adjoint M))=
      (adjoint U.toContinuousLinearMap).comp M-
        ((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)).comp
          (adjoint U.toContinuousLinearMap) := by
  rw [compressionOffDiagonal,map_sub]
  simp only [adjoint_comp,adjoint_adjoint,comp_assoc]

lemma compressionOffDiagonal_apply_projection_zero (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) (v : H) :
    adjoint U.toContinuousLinearMap (compressionOffDiagonal U M v)=0 := by
  exact congrArg (fun T : H →L[ℂ] H => T v) (compressionOffDiagonal_orthogonal U M)

/-- The difference is a product of the two non-diagonal maps.
The adjoint on M is intentional: complexified multipliers need not be
self-adjoint. This is the trace-class factorization used below. -/
theorem relativeCompressionResolvent_factorization (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) {z : ℂ}
    (hM : z ∈ resolventSet ℂ M)
    (hC : z ∈ resolventSet ℂ (isometricCompression U M)) :
    relativeCompressionResolvent U M z=
      -(resolvent (isometricCompression U M) z).comp
        ((adjoint (compressionOffDiagonal U (adjoint M))).comp
          (compressionOffDiagonal U (resolvent M z))) := by
  rw [relativeCompressionResolvent_identity U M hM hC,
    compressionOffDiagonal_adjoint]
  congr 2
  apply ContinuousLinearMap.ext
  intro v
  simp only [comp_apply,sub_apply,
    compressionOffDiagonal_apply_projection_zero,map_zero,sub_zero]

end HighDimPolya

end
end

/-! ## The absolute trace of the compressed resolvent difference

The trace is the convergent diagonal series. A weighted range
form estimate is applied columnwise, without commuting the weight with
the projection. This is the trace step of the source resolvent argument,
not a claimed logarithmic boundary-count theorem.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

variable {H G F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace H] [CompleteSpace G] in
lemma hs_column_norm_product_bound {ι : Type*}
    (X Y : G →L[ℂ] H) (b : HilbertBasis ι ℂ G)
    (hX : hilbertSchmidtEnergy X b<⊤) (hY : hilbertSchmidtEnergy Y b<⊤) :
    Summable (fun i => ‖X (b i)‖*‖Y (b i)‖) ∧
    (∑' i,‖X (b i)‖*‖Y (b i)‖)≤
      Real.sqrt (hilbertSchmidtEnergy X b).toReal*
        Real.sqrt (hilbertSchmidtEnergy Y b).toReal := by
  let x : lp (fun _ : ι => ℝ) 2 := ⟨fun i => ‖X (b i)‖,memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_norm] using hs_summable_columns X b hX)⟩
  let y : lp (fun _ : ι => ℝ) 2 := ⟨fun i => ‖Y (b i)‖,memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_norm] using hs_summable_columns Y b hY)⟩
  have hx : ‖x‖^2=(hilbertSchmidtEnergy X b).toReal := by
    rw [hilbertSchmidtEnergy_toReal_eq_tsum X b hX]
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_norm,x,lp.coe_mk] using
      (lp.hasSum_norm (p := 2) (by norm_num) x).tsum_eq.symm
  have hy : ‖y‖^2=(hilbertSchmidtEnergy Y b).toReal := by
    rw [hilbertSchmidtEnergy_toReal_eq_tsum Y b hY]
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_norm,y,lp.coe_mk] using
      (lp.hasSum_norm (p := 2) (by norm_num) y).tsum_eq.symm
  have hx' : ‖x‖=Real.sqrt (hilbertSchmidtEnergy X b).toReal :=
    (Real.sqrt_sq (norm_nonneg x)).symm.trans (congrArg Real.sqrt hx)
  have hy' : ‖y‖=Real.sqrt (hilbertSchmidtEnergy Y b).toReal :=
    (Real.sqrt_sq (norm_nonneg y)).symm.trans (congrArg Real.sqrt hy)
  have hs : Summable (fun i => ‖X (b i)‖*‖Y (b i)‖) := by
    simpa only [Real.inner_apply,x,y,lp.coe_mk] using (lp.hasSum_inner x y (𝕜 := ℝ)).summable
  refine ⟨hs,?_⟩
  calc
    _ = ⟪x,y⟫_ℝ := by simp only [lp.inner_eq_tsum,Real.inner_apply,x,y,lp.coe_mk]
    _ ≤ ‖x‖*‖y‖ := real_inner_le_norm _ _
    _ = _ := by rw [hx',hy']

/-- A genuine cyclic trace identity across the two Hilbert spaces,
including absolute summability of the original diagonal. -/
theorem hs_triple_trace {ι κ : Type*} (C : H →L[ℂ] H)
    (X Y : G →L[ℂ] H) (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (hX : hilbertSchmidtEnergy X c<⊤) (hY : hilbertSchmidtEnergy Y c<⊤) :
    Summable (fun i => ⟪b i,(C.comp (X.comp (adjoint Y))) (b i)⟫_ℂ) ∧
    (∑' i,⟪b i,(C.comp (X.comp (adjoint Y))) (b i)⟫_ℂ)=
      hsProductTrace Y (C.comp X) c := by
  have hCX : hilbertSchmidtEnergy (C.comp X) c<⊤ :=
    (hilbertSchmidtEnergy_comp_left C X c).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX)
  have hY' : hilbertSchmidtEnergy (adjoint Y) b<⊤ := by
    rwa [hilbertSchmidtEnergy_adjoint Y c b]
  have hCX' : hilbertSchmidtEnergy (adjoint (C.comp X)) b<⊤ := by
    rwa [hilbertSchmidtEnergy_adjoint (C.comp X) c b]
  have he (i : ι) : ⟪b i,(C.comp (X.comp (adjoint Y))) (b i)⟫_ℂ=
      ⟪adjoint (C.comp X) (b i),adjoint Y (b i)⟫_ℂ := by
    rw [adjoint_inner_left]
    rfl
  refine ⟨by simpa only [he] using hs_summable_diagonal _ _ b hCX' hY',?_⟩
  simp only [he]
  change hsProductTrace (adjoint (C.comp X)) (adjoint Y) b=_
  simpa only [adjoint_adjoint] using
    hsProductTrace_adjoint (adjoint (C.comp X)) (adjoint Y) b c hCX' hY'

omit [CompleteSpace F] in
/-- The manuscript’s weighted range form bound controls the trace after
cyclicity. There is no interchange of W and the orthogonal projection. -/
theorem hs_triple_trace_weighted_bound {ι κ : Type*} (C : H →L[ℂ] H)
    (X Y : G →L[ℂ] H) (W : H →L[ℂ] F)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    {B : ℝ} (hB : 0≤B) (hW : ∀ v : H,‖v‖≤‖W v‖)
    (hWX : hilbertSchmidtEnergy (W.comp X) c<⊤)
    (hWY : hilbertSchmidtEnergy (W.comp Y) c<⊤)
    (hform : ∀ v h : H,‖⟪v,C h⟫_ℂ‖≤B*‖W v‖*‖W h‖) :
    Summable (fun i => ⟪b i,(C.comp (X.comp (adjoint Y))) (b i)⟫_ℂ) ∧
    ‖∑' i,⟪b i,(C.comp (X.comp (adjoint Y))) (b i)⟫_ℂ‖≤
      B*Real.sqrt (hilbertSchmidtEnergy (W.comp X) c).toReal*
        Real.sqrt (hilbertSchmidtEnergy (W.comp Y) c).toReal := by
  have henergy (T : G →L[ℂ] H) :
      hilbertSchmidtEnergy T c≤hilbertSchmidtEnergy (W.comp T) c := by
    unfold hilbertSchmidtEnergy
    exact tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (hW (T (c i))) 2)
  have ht := hs_triple_trace C X Y b c
    ((henergy X).trans_lt hWX) ((henergy Y).trans_lt hWY)
  have hn := hs_column_norm_product_bound (W.comp Y) (W.comp X) c hWY hWX
  have hsum : Summable (fun j => ⟪Y (c j),C (X (c j))⟫_ℂ) :=
    hs_summable_diagonal Y (C.comp X) c ((henergy Y).trans_lt hWY)
      ((hilbertSchmidtEnergy_comp_left C X c).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((henergy X).trans_lt hWX)))
  refine ⟨ht.1,?_⟩
  rw [ht.2,hsProductTrace]
  calc
    _ ≤ ∑' j,‖⟪Y (c j),C (X (c j))⟫_ℂ‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' j,B*(‖W (Y (c j))‖*‖W (X (c j))‖) :=
      hsum.norm.tsum_le_tsum (fun j => by
        simpa only [mul_assoc] using hform (Y (c j)) (X (c j))) (hn.1.mul_left B)
    _ = B*(∑' j,‖W (Y (c j))‖*‖W (X (c j))‖) := tsum_mul_left
    _ ≤ B*(Real.sqrt (hilbertSchmidtEnergy (W.comp Y) c).toReal*
        Real.sqrt (hilbertSchmidtEnergy (W.comp X) c).toReal) :=
      mul_le_mul_of_nonneg_left hn.2 hB
    _ = _ := by ring

/-- The ordinary bounded range estimate is a special case of the
columnwise weighted estimate. -/
theorem hs_triple_trace_norm_le {ι κ : Type*} (C : H →L[ℂ] H)
    (X Y : G →L[ℂ] H) (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (hX : hilbertSchmidtEnergy X c<⊤) (hY : hilbertSchmidtEnergy Y c<⊤) :
    Summable (fun i => ⟪b i,(C.comp (X.comp (adjoint Y))) (b i)⟫_ℂ) ∧
    ‖∑' i,⟪b i,(C.comp (X.comp (adjoint Y))) (b i)⟫_ℂ‖≤
      ‖C‖*Real.sqrt (hilbertSchmidtEnergy X c).toReal*
        Real.sqrt (hilbertSchmidtEnergy Y c).toReal := by
  have hf (v h : H) :
      ‖⟪v,C h⟫_ℂ‖≤‖C‖*‖(1 : H →L[ℂ] H) v‖*‖(1 : H →L[ℂ] H) h‖ := by
    simp only [one_apply_eq_self]
    calc
      _ ≤ ‖v‖*‖C h‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖*(‖C‖*‖h‖) := mul_le_mul_of_nonneg_left (C.le_opNorm h) (norm_nonneg v)
      _ = _ := by ring
  simpa only [one_def,id_comp] using hs_triple_trace_weighted_bound C X Y
    (1 : H →L[ℂ] H) b c (norm_nonneg C) (by intro v; simp)
    (by simpa only [one_def,id_comp] using hX)
    (by simpa only [one_def,id_comp] using hY) hf

/-- The relative resolvent has an absolutely convergent trace
as soon as its two off-diagonal factors are Hilbert--Schmidt. -/
theorem relativeCompressionResolvent_trace {ι κ : Type*}
    (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) {z : ℂ}
    (hM : z ∈ resolventSet ℂ M)
    (hC : z ∈ resolventSet ℂ (isometricCompression U M))
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (hX : hilbertSchmidtEnergy (compressionOffDiagonal U (adjoint M)) b<⊤)
    (hY : hilbertSchmidtEnergy (compressionOffDiagonal U (resolvent M z)) b<⊤) :
    Summable (fun i => ⟪b i,relativeCompressionResolvent U M z (b i)⟫_ℂ) ∧
    (∑' i,⟪b i,relativeCompressionResolvent U M z (b i)⟫_ℂ)=
      -hsProductTrace (adjoint (compressionOffDiagonal U (resolvent M z)))
        ((resolvent (isometricCompression U M) z).comp
          (adjoint (compressionOffDiagonal U (adjoint M)))) c := by
  have hXa : hilbertSchmidtEnergy (adjoint (compressionOffDiagonal U (adjoint M))) c<⊤ := by
    rwa [hilbertSchmidtEnergy_adjoint _ b c]
  have hYa : hilbertSchmidtEnergy (adjoint (compressionOffDiagonal U (resolvent M z))) c<⊤ := by
    rwa [hilbertSchmidtEnergy_adjoint _ b c]
  have ht := hs_triple_trace (resolvent (isometricCompression U M) z)
    (adjoint (compressionOffDiagonal U (adjoint M)))
    (adjoint (compressionOffDiagonal U (resolvent M z))) b c hXa hYa
  simp only [adjoint_adjoint] at ht
  simp_rw [relativeCompressionResolvent_factorization U M hM hC,neg_apply,inner_neg_right]
  exact ⟨ht.1.neg,by rw [tsum_neg,ht.2]⟩

end HighDimPolya

end
end

/-! ## Complex bilinear traces of the rectangular HS factors

Adjoint columns are conjugate linear; the inner product conjugates
them a second time. Thus the product trace, across two Hilbert
spaces, is complex bilinear and holomorphic along complex HS paths.
The trace remains the absolutely convergent original diagonal series.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace H] in
lemma columnOperator_rectangular_basis (b : HilbertBasis ι ℂ H)
    (x : ℓ²(ι,G)) (i : ι) : columnOperator b x (b i)=x i := by
  classical
  rw [columnOperator_apply,tsum_eq_single i]
  · rw [inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
    simp
  · intro j hj
    rw [b.orthonormal.inner_eq_zero hj,zero_smul]

omit [CompleteSpace H] in
lemma columnOperator_rectangular_energy (b : HilbertBasis ι ℂ H)
    (x : ℓ²(ι,G)) :
    hilbertSchmidtEnergy (columnOperator b x) b=ENNReal.ofReal (‖x‖^2) := by
  have hs : Summable (fun i => ‖x i‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (p := 2) (by norm_num) x).summable
  have he : (∑' i,‖x i‖^2)=‖x‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (p := 2) (by norm_num) x).tsum_eq
  simp only [hilbertSchmidtEnergy,columnOperator_rectangular_basis]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs,he]

omit [CompleteSpace H] in
lemma columnOperator_rectangular_HS (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,G)) :
    hilbertSchmidtEnergy (columnOperator b x) b<⊤ := by
  rw [columnOperator_rectangular_energy]
  exact ENNReal.ofReal_lt_top

/-- Columns of the unique actual adjoint, in the other Hilbert basis. -/
def hsRectangularAdjoint (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(ι,G)) : ℓ²(κ,H) :=
  hsOperatorColumns (adjoint (columnOperator b x)) c (by
    rw [hilbertSchmidtEnergy_adjoint]
    exact columnOperator_rectangular_HS b x)

lemma hsRectangularAdjoint_norm (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (x : ℓ²(ι,G)) :
    ‖hsRectangularAdjoint b c x‖=‖x‖ := by
  have h := hsOperatorColumns_norm_sq (adjoint (columnOperator b x)) c (by
    rw [hilbertSchmidtEnergy_adjoint]; exact columnOperator_rectangular_HS b x)
  change ‖hsRectangularAdjoint b c x‖^2=_ at h
  rw [hilbertSchmidtEnergy_adjoint,columnOperator_rectangular_energy,
    ENNReal.toReal_ofReal (sq_nonneg _)] at h
  nlinarith only [h,norm_nonneg x,norm_nonneg (hsRectangularAdjoint b c x)]

lemma hsRectangularAdjoint_add (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (x y : ℓ²(ι,G)) :
    hsRectangularAdjoint b c (x+y)=hsRectangularAdjoint b c x+hsRectangularAdjoint b c y := by
  apply lp.ext
  funext i
  change adjoint (columnOperator b (x+y)) (c i)=
    adjoint (columnOperator b x) (c i)+adjoint (columnOperator b y) (c i)
  rw [map_add,map_add,add_apply]

lemma hsRectangularAdjoint_smul (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (x : ℓ²(ι,G)) (z : ℂ) :
    hsRectangularAdjoint b c (z • x)=
      (starRingEnd ℂ z) • hsRectangularAdjoint b c x := by
  apply lp.ext
  funext i
  change adjoint (columnOperator b (z • x)) (c i)=
    (starRingEnd ℂ z) • adjoint (columnOperator b x) (c i)
  rw [map_smul,map_smulₛₗ,smul_apply]

/-- The complex trace of A B, where A and B go in opposite directions. -/
def hsRectangularTrace (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) : ℂ :=
  ⟪hsRectangularAdjoint c b x,y⟫_ℂ

lemma hsRectangularTrace_eq (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) :
    hsRectangularTrace b c x y=
      ∑' i,⟪b i,(columnOperator c x).comp (columnOperator b y) (b i)⟫_ℂ := by
  rw [hsRectangularTrace,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  change ⟪adjoint (columnOperator c x) (b i),y i⟫_ℂ=_
  rw [adjoint_inner_left,comp_apply,columnOperator_rectangular_basis]

lemma hsRectangularTrace_summable (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) :
    Summable (fun i => ⟪b i,(columnOperator c x).comp (columnOperator b y) (b i)⟫_ℂ) := by
  have h := (lp.hasSum_inner (hsRectangularAdjoint c b x) y (𝕜 := ℂ)).summable
  simpa only [hsRectangularAdjoint,hsOperatorColumns,lp.coe_mk,adjoint_inner_left,comp_apply,
    columnOperator_rectangular_basis] using h

lemma hsRectangularTrace_norm_le (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) :
    ‖hsRectangularTrace b c x y‖≤‖x‖*‖y‖ := by
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hsRectangularAdjoint_norm])

/-- A continuous complex bilinear map on the HS column spaces. -/
def hsRectangularTraceMap (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G) :
    ℓ²(κ,H) →L[ℂ] ℓ²(ι,G) →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun x :=
        { toFun := hsRectangularTrace b c x
          map_add' y z := by simp only [hsRectangularTrace,inner_add_right]
          map_smul' z y := by
            simp only [hsRectangularTrace,inner_smul_right,smul_eq_mul,RingHom.id_apply] }
      map_add' x y := by
        apply LinearMap.ext
        intro z
        simp only [LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,
          hsRectangularTrace,hsRectangularAdjoint_add,inner_add_left]
      map_smul' z x := by
        apply LinearMap.ext
        intro y
        simp only [LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,
          hsRectangularTrace,hsRectangularAdjoint_smul,inner_smul_left,
          starRingEnd_apply,star_star,smul_eq_mul,RingHom.id_apply] }
    1 (fun x y => by rw [one_mul]; exact hsRectangularTrace_norm_le b c x y)

lemma hsRectangularTraceMap_apply (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) :
    hsRectangularTraceMap b c x y=hsRectangularTrace b c x y := rfl

lemma hsRectangularTrace_complex_hasDerivAt
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    {x : ℂ → ℓ²(κ,H)} {y : ℂ → ℓ²(ι,G)}
    {x' : ℓ²(κ,H)} {y' : ℓ²(ι,G)} {z : ℂ}
    (hx : HasDerivAt x x' z) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun w => hsRectangularTrace b c (x w) (y w))
      (hsRectangularTrace b c x' (y z)+hsRectangularTrace b c (x z) y') z := by
  simpa only [hsRectangularTraceMap_apply,add_comm] using
    (hsRectangularTraceMap b c).hasDerivAt_of_bilinear (fun _ => hx) (fun _ => hy)

end HighDimPolya

end
end

/-! ## Bounded complex actions on the rectangular HS column space

Both actions reconstruct the operator compositions. They
provide the HS holomorphy of the two resolvent factors below.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

variable {H G ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def hsColumnsLeftAction (b : HilbertBasis ι ℂ H) (C : G →L[ℂ] G)
    (x : ℓ²(ι,G)) : ℓ²(ι,G) :=
  hsOperatorColumns (C.comp (columnOperator b x)) b
    ((hilbertSchmidtEnergy_comp_left C (columnOperator b x) b).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (columnOperator_rectangular_HS b x)))

lemma hsColumnsLeftAction_apply (b : HilbertBasis ι ℂ H) (C : G →L[ℂ] G)
    (x : ℓ²(ι,G)) (i : ι) : hsColumnsLeftAction b C x i=C (x i) := by
  change C (columnOperator b x (b i))=_
  rw [columnOperator_rectangular_basis]

lemma columnOperator_leftAction (b : HilbertBasis ι ℂ H) (C : G →L[ℂ] G)
    (x : ℓ²(ι,G)) :
    columnOperator b (hsColumnsLeftAction b C x)=C.comp (columnOperator b x) :=
  columnOperator_hsOperatorColumns _ b _

lemma hsColumnsLeftAction_norm_le (b : HilbertBasis ι ℂ H) (C : G →L[ℂ] G)
    (x : ℓ²(ι,G)) : ‖hsColumnsLeftAction b C x‖≤‖C‖*‖x‖ := by
  have h := hilbertSchmidtEnergy_comp_left C (columnOperator b x) b
  rw [← columnOperator_leftAction,columnOperator_rectangular_energy,
    columnOperator_rectangular_energy,← ENNReal.ofReal_mul (sq_nonneg _)] at h
  have hr := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤‖C‖^2*‖x‖^2)).mp h
  nlinarith only [hr,norm_nonneg (hsColumnsLeftAction b C x),
    mul_nonneg (norm_nonneg C) (norm_nonneg x)]

def hsColumnsLeftMap (b : HilbertBasis ι ℂ H) :
    (G →L[ℂ] G) →L[ℂ] ℓ²(ι,G) →L[ℂ] ℓ²(ι,G) :=
  LinearMap.mkContinuous₂
    { toFun C :=
        { toFun := hsColumnsLeftAction b C
          map_add' x y := by
            apply lp.ext
            funext i
            simp only [hsColumnsLeftAction_apply,FunLike.coe_add,Pi.add_apply,map_add]
          map_smul' z x := by
            apply lp.ext
            funext i
            simp only [hsColumnsLeftAction_apply,FunLike.coe_smul,Pi.smul_apply,map_smul,
              RingHom.id_apply] }
      map_add' C D := by
        apply LinearMap.ext
        intro x
        apply lp.ext
        funext i
        simp only [LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,
          hsColumnsLeftAction_apply,add_apply]
      map_smul' z C := by
        apply LinearMap.ext
        intro x
        apply lp.ext
        funext i
        simp only [LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,
          hsColumnsLeftAction_apply,smul_apply,RingHom.id_apply] }
    1 (fun C x => by rw [one_mul]; exact hsColumnsLeftAction_norm_le b C x)

lemma hsColumnsLeftMap_apply (b : HilbertBasis ι ℂ H) (C : G →L[ℂ] G)
    (x : ℓ²(ι,G)) : hsColumnsLeftMap b C x=hsColumnsLeftAction b C x := rfl

def hsColumnsRightAction (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,G))
    (C : H →L[ℂ] H) : ℓ²(ι,G) :=
  hsOperatorColumns ((columnOperator b x).comp C) b
    ((hilbertSchmidtEnergy_comp_right (columnOperator b x) C b b).trans_lt
      (ENNReal.mul_lt_top (columnOperator_rectangular_HS b x) ENNReal.ofReal_lt_top))

lemma hsColumnsRightAction_apply (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,G))
    (C : H →L[ℂ] H) (i : ι) :
    hsColumnsRightAction b x C i=columnOperator b x (C (b i)) := rfl

lemma columnOperator_rightAction (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,G))
    (C : H →L[ℂ] H) :
    columnOperator b (hsColumnsRightAction b x C)=(columnOperator b x).comp C :=
  columnOperator_hsOperatorColumns _ b _

lemma hsColumnsRightAction_norm_le (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,G))
    (C : H →L[ℂ] H) : ‖hsColumnsRightAction b x C‖≤‖x‖*‖C‖ := by
  have h := hilbertSchmidtEnergy_comp_right (columnOperator b x) C b b
  rw [← columnOperator_rightAction,columnOperator_rectangular_energy,
    columnOperator_rectangular_energy,← ENNReal.ofReal_mul (sq_nonneg _)] at h
  have hr := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤‖x‖^2*‖C‖^2)).mp h
  nlinarith only [hr,norm_nonneg (hsColumnsRightAction b x C),
    mul_nonneg (norm_nonneg x) (norm_nonneg C)]

def hsColumnsRightMap (b : HilbertBasis ι ℂ H) :
    ℓ²(ι,G) →L[ℂ] (H →L[ℂ] H) →L[ℂ] ℓ²(ι,G) :=
  LinearMap.mkContinuous₂
    { toFun x :=
        { toFun := hsColumnsRightAction b x
          map_add' C D := by
            apply lp.ext
            funext i
            simp only [hsColumnsRightAction_apply,add_apply,map_add]
          map_smul' z C := by
            apply lp.ext
            funext i
            simp only [hsColumnsRightAction_apply,smul_apply,map_smul,
              RingHom.id_apply] }
      map_add' x y := by
        apply LinearMap.ext
        intro C
        apply lp.ext
        funext i
        simp only [LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,
          hsColumnsRightAction_apply,map_add,add_apply]
      map_smul' z x := by
        apply LinearMap.ext
        intro C
        apply lp.ext
        funext i
        simp only [LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,
          hsColumnsRightAction_apply,map_smul,smul_apply,RingHom.id_apply] }
    1 (fun x C => by rw [one_mul]; exact hsColumnsRightAction_norm_le b x C)

lemma hsColumnsRightMap_apply (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,G))
    (C : H →L[ℂ] H) : hsColumnsRightMap b x C=hsColumnsRightAction b x C := rfl

lemma hsColumnsLeftAction_complex_differentiableAt (b : HilbertBasis ι ℂ H)
    {C : ℂ → G →L[ℂ] G} {x : ℂ → ℓ²(ι,G)} {z : ℂ}
    (hC : DifferentiableAt ℂ C z) (hx : DifferentiableAt ℂ x z) :
    DifferentiableAt ℂ (fun w => hsColumnsLeftAction b (C w) (x w)) z := by
  simpa only [hsColumnsLeftMap_apply] using
    ((hsColumnsLeftMap b).hasDerivAt_of_bilinear (fun _ => hC.hasDerivAt)
      (fun _ => hx.hasDerivAt)).differentiableAt

lemma hsColumnsRightAction_complex_differentiableAt (b : HilbertBasis ι ℂ H)
    {C : ℂ → H →L[ℂ] H} {x : ℂ → ℓ²(ι,G)} {z : ℂ}
    (hx : DifferentiableAt ℂ x z) (hC : DifferentiableAt ℂ C z) :
    DifferentiableAt ℂ (fun w => hsColumnsRightAction b (x w) (C w)) z := by
  simpa only [hsColumnsRightMap_apply] using
    ((hsColumnsRightMap b).hasDerivAt_of_bilinear (fun _ => hx.hasDerivAt)
      (fun _ => hC.hasDerivAt)).differentiableAt

end HighDimPolya

end
end

/-! ## Complex linear maps from Fourier symbols to HS columns

The right map is multiplication followed by the domain Fourier
inclusion. The left map is its complex linear transpose: the
adjoint of the inclusion weighted with the conjugate symbol.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

lemma weightedDomainFourier_complex_smul {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (q : Lp ℂ 2 (angularFrequencyMeasure d)) (z : ℂ) :
    weightedDomainFourier Ω (z • q)=z • weightedDomainFourier Ω q := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [weightedDomainFourier_coeFn Ω (z • q) u,
    weightedDomainFourier_coeFn Ω q u,Lp.coeFn_smul z q,
    Lp.coeFn_smul z (weightedDomainFourier Ω q u)] with ξ hsm hq ha hb
  change weightedDomainFourier Ω (z • q) u ξ=(z • weightedDomainFourier Ω q u) ξ
  rw [hsm,ha,Pi.smul_apply,hb,Pi.smul_apply,hq,smul_eq_mul,smul_eq_mul,mul_assoc]

lemma boundedMultiplier_complex_smul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Q : Lp ℂ ⊤ μ) (z : ℂ) :
    boundedMultiplier μ (z • Q)=z • boundedMultiplier μ Q := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn μ (z • Q) u,
    boundedMultiplier_coeFn μ Q u,Lp.coeFn_smul z Q,
    Lp.coeFn_smul z (boundedMultiplier μ Q u)] with ξ hsm hq ha hb
  change boundedMultiplier μ (z • Q) u ξ=(z • boundedMultiplier μ Q u) ξ
  rw [hsm,ha,Pi.smul_apply,hb,Pi.smul_apply,hq,smul_eq_mul,smul_eq_mul,mul_assoc]

def boundedMultiplierComplexMap {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Lp ℂ ⊤ μ →L[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  ({ toFun := boundedMultiplier μ
     map_add' := boundedMultiplier_add μ
     map_smul' := fun z Q => boundedMultiplier_complex_smul μ Q z } :
    Lp ℂ ⊤ μ →ₗ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).mkContinuous 1 (fun Q => by
      rw [one_mul]
      apply opNorm_le_bound _ (norm_nonneg _)
      exact fun u => Lp.norm_smul_le Q u)

lemma boundedMultiplierComplexMap_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : Lp ℂ ⊤ μ) : boundedMultiplierComplexMap μ Q=boundedMultiplier μ Q := rfl

lemma complexLp_star_add {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q v : Lp ℂ 2 μ) : star (q+v)=star q+star v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (q+v),Lp.coeFn_add q v,
    Lp.coeFn_add (star q) (star v),Lp.coeFn_star q,Lp.coeFn_star v] with x hs ha ht hq hv
  rw [hs,Pi.star_apply,ha,Pi.add_apply,ht,Pi.add_apply,hq,Pi.star_apply,hv,Pi.star_apply,star_add]

lemma complexLp_star_smul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : Lp ℂ 2 μ) (z : ℂ) : star (z • q)=(star z) • star q := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (z • q),Lp.coeFn_smul z q,
    Lp.coeFn_smul (star z) (star q),Lp.coeFn_star q] with x hs ha ht hq
  rw [hs,Pi.star_apply,ha,Pi.smul_apply,ht,Pi.smul_apply,hq,Pi.star_apply]
  simp only [smul_eq_mul,star_mul,mul_comm]

lemma complexLp_norm_star {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : Lp ℂ 2 μ) : ‖star q‖=‖q‖ := by
  have h (v : Lp ℂ 2 μ) : ‖star v‖≤‖v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_star v] with x hx
    rw [hx,Pi.star_apply,norm_star]
  exact le_antisymm (h q) (by simpa only [star_star] using h (star q))

variable {d : ℕ} (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

lemma weightedDomainFourier_HS (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    hilbertSchmidtEnergy (weightedDomainFourier Ω q) b<⊤ := by
  rw [weightedDomainFourier_energy]
  exact ENNReal.mul_lt_top
    (by simpa using measure_lt_top (volume.restrict Ω) Set.univ) ENNReal.ofReal_lt_top

def weightedDomainFourierColumns (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d)) :=
  hsOperatorColumns (weightedDomainFourier Ω q) b (weightedDomainFourier_HS Ω b q)

lemma weightedDomainFourierColumns_norm (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ‖weightedDomainFourierColumns Ω b q‖=Real.sqrt (realVolume Ω)*‖q‖ := by
  have h := hsOperatorColumns_norm_sq (weightedDomainFourier Ω q) b
    (weightedDomainFourier_HS Ω b q)
  change ‖weightedDomainFourierColumns Ω b q‖^2=_ at h
  rw [weightedDomainFourier_energy,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] at h
  change ‖weightedDomainFourierColumns Ω b q‖^2=realVolume Ω*‖q‖^2 at h
  have hs := Real.sq_sqrt (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
  have hp : (Real.sqrt (realVolume Ω)*‖q‖)^2=realVolume Ω*‖q‖^2 := by
    rw [mul_pow,hs]
  nlinarith only [h,hp,norm_nonneg (weightedDomainFourierColumns Ω b q),
    mul_nonneg (Real.sqrt_nonneg (realVolume Ω)) (norm_nonneg q)]

lemma weightedDomainFourierColumns_add (q v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    weightedDomainFourierColumns Ω b (q+v)=
      weightedDomainFourierColumns Ω b q+weightedDomainFourierColumns Ω b v := by
  apply lp.ext
  funext i
  change weightedDomainFourier Ω (q+v) (b i)=
    weightedDomainFourier Ω q (b i)+weightedDomainFourier Ω v (b i)
  rw [weightedDomainFourier_add,add_apply]

lemma weightedDomainFourierColumns_smul (q : Lp ℂ 2 (angularFrequencyMeasure d)) (z : ℂ) :
    weightedDomainFourierColumns Ω b (z • q)=z • weightedDomainFourierColumns Ω b q := by
  apply lp.ext
  funext i
  change weightedDomainFourier Ω (z • q) (b i)=z • weightedDomainFourier Ω q (b i)
  rw [weightedDomainFourier_complex_smul,smul_apply]

def weightedDomainFourierColumnMap :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d)) :=
  ({ toFun := weightedDomainFourierColumns Ω b
     map_add' := weightedDomainFourierColumns_add Ω b
     map_smul' := fun z q => weightedDomainFourierColumns_smul Ω b q z } :
    Lp ℂ 2 (angularFrequencyMeasure d) →ₗ[ℂ] ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d))).mkContinuous
      (Real.sqrt (realVolume Ω)) (fun q => (weightedDomainFourierColumns_norm Ω b q).le)

lemma weightedDomainFourierColumnMap_apply (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    weightedDomainFourierColumnMap Ω b q=weightedDomainFourierColumns Ω b q := rfl

lemma columnOperator_weightedDomainFourierColumns (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    columnOperator b (weightedDomainFourierColumns Ω b q)=weightedDomainFourier Ω q :=
  columnOperator_hsOperatorColumns _ b _

variable {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def weightedDomainFourierLeftColumns (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ℓ²(κ,ComplexDomainL2 Ω) :=
  hsRectangularAdjoint b c (weightedDomainFourierColumns Ω b (star q))

lemma columnOperator_weightedDomainFourierLeftColumns (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    columnOperator c (weightedDomainFourierLeftColumns Ω b c q)=
      adjoint (weightedDomainFourier Ω (star q)) := by
  rw [weightedDomainFourierLeftColumns,hsRectangularAdjoint,columnOperator_hsOperatorColumns,
    columnOperator_weightedDomainFourierColumns]

lemma weightedDomainFourierLeftColumns_add (q v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    weightedDomainFourierLeftColumns Ω b c (q+v)=
      weightedDomainFourierLeftColumns Ω b c q+weightedDomainFourierLeftColumns Ω b c v := by
  simp only [weightedDomainFourierLeftColumns,complexLp_star_add,weightedDomainFourierColumns_add,
    hsRectangularAdjoint_add]

lemma weightedDomainFourierLeftColumns_smul (q : Lp ℂ 2 (angularFrequencyMeasure d)) (z : ℂ) :
    weightedDomainFourierLeftColumns Ω b c (z • q)=z • weightedDomainFourierLeftColumns Ω b c q := by
  simp only [weightedDomainFourierLeftColumns,complexLp_star_smul,weightedDomainFourierColumns_smul,
    hsRectangularAdjoint_smul,starRingEnd_apply,star_star]

lemma weightedDomainFourierLeftColumns_norm (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ‖weightedDomainFourierLeftColumns Ω b c q‖=Real.sqrt (realVolume Ω)*‖q‖ := by
  rw [weightedDomainFourierLeftColumns,hsRectangularAdjoint_norm,
    weightedDomainFourierColumns_norm,complexLp_norm_star]

def weightedDomainFourierLeftColumnMap :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] ℓ²(κ,ComplexDomainL2 Ω) :=
  ({ toFun := weightedDomainFourierLeftColumns Ω b c
     map_add' := weightedDomainFourierLeftColumns_add Ω b c
     map_smul' := fun z q => weightedDomainFourierLeftColumns_smul Ω b c q z } :
    Lp ℂ 2 (angularFrequencyMeasure d) →ₗ[ℂ] ℓ²(κ,ComplexDomainL2 Ω)).mkContinuous
      (Real.sqrt (realVolume Ω)) (fun q => (weightedDomainFourierLeftColumns_norm Ω b c q).le)

lemma weightedDomainFourierLeftColumnMap_apply (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    weightedDomainFourierLeftColumnMap Ω b c q=weightedDomainFourierLeftColumns Ω b c q := rfl

end HighDimPolya

end
end

/-! ## Exact inverse commutators and off-diagonal energy

The reciprocal formula is an identity of bounded operators at points
of the resolvent set. It controls the two factors in the relative
resolvent trace by the single actual projection commutator.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace G] in
/-- The exact reciprocal difference, with its noncommutative order. -/
theorem operator_resolvent_commutator (P M : G →L[ℂ] G) {z : ℂ}
    (hM : z ∈ resolventSet ℂ M) :
    P*resolvent M z-resolvent M z*P=
      resolvent M z*(P*M-M*P)*resolvent M z := by
  let R := resolvent M z
  have hMR (v : G) : M (R v)=z • R v-v := by
    have hh := congrArg (fun T : G →L[ℂ] G => T v)
      (operator_resolvent_right_inverse M hM)
    change z • R v-M (R v)=v at hh
    apply eq_sub_iff_add_eq.mpr
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hh).symm
  have hRM (v : G) : R (M v)=z • R v-v := by
    have hh := congrArg (fun T : G →L[ℂ] G => T v)
      (operator_resolvent_left_inverse M hM)
    change R (z • v-M v)=v at hh
    rw [map_sub,map_smul] at hh
    apply eq_sub_iff_add_eq.mpr
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hh).symm
  apply ContinuousLinearMap.ext
  intro v
  change P (R v)-R (P v)=R (P (M (R v))-M (P (R v)))
  rw [map_sub,hMR,map_sub,map_smul,map_sub,map_smul,hRM]
  abel

lemma isometricProjection_norm_le (U : H →ₗᵢ[ℂ] G) :
    ‖U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)‖≤1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  change ‖U (adjoint U.toContinuousLinearMap v)‖≤1*‖v‖
  rw [LinearIsometry.norm_map,one_mul]
  have hv := isometric_inclusion_variance_norm U v
  have hs := sq_nonneg ‖v-U (adjoint U.toContinuousLinearMap v)‖
  nlinarith only [hv,hs,norm_nonneg v,norm_nonneg (adjoint U.toContinuousLinearMap v)]

lemma isometricComplement_norm_le (U : H →ₗᵢ[ℂ] G) :
    ‖(1 : G →L[ℂ] G)-U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)‖≤1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  change ‖v-U (adjoint U.toContinuousLinearMap v)‖≤1*‖v‖
  rw [one_mul]
  have hv := isometric_inclusion_variance_norm U v
  nlinarith only [hv,sq_nonneg ‖adjoint U.toContinuousLinearMap v‖,
    norm_nonneg v,norm_nonneg (v-U (adjoint U.toContinuousLinearMap v))]

omit [CompleteSpace H] [CompleteSpace G] in
lemma isometricInclusion_norm_le (U : H →ₗᵢ[ℂ] G) :
    ‖U.toContinuousLinearMap‖≤1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  change ‖U v‖≤1*‖v‖
  rw [LinearIsometry.norm_map,one_mul]

lemma isometricAdjoint_norm_le (U : H →ₗᵢ[ℂ] G) :
    ‖adjoint U.toContinuousLinearMap‖≤1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact isometricInclusion_norm_le U

lemma compressionOffDiagonal_resolvent_commutator (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) {z : ℂ} (hM : z ∈ resolventSet ℂ M) :
    let P := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
    compressionOffDiagonal U (resolvent M z)=
      -((resolvent M z).comp
        ((P*M-M*P).comp ((resolvent M z).comp U.toContinuousLinearMap))) := by
  dsimp only
  rw [← comp_assoc]
  change compressionOffDiagonal U (resolvent M z)=
    -((resolvent M z*
      ((U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap))*M-
        M*(U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)))*
          resolvent M z).comp U.toContinuousLinearMap)
  rw [← operator_resolvent_commutator _ M hM]
  apply ContinuousLinearMap.ext
  intro v
  have hU (h : H) : adjoint U.toContinuousLinearMap (U.toContinuousLinearMap h)=h :=
    isometric_inclusion_adjoint_left_inverse U h
  simp only [compressionOffDiagonal,sub_apply,mul_apply_eq_comp,comp_apply,neg_apply,
    hU]
  abel

lemma compressionOffDiagonal_adjoint_commutator (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) :
    let P := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
    adjoint (compressionOffDiagonal U (adjoint M))=
      (adjoint U.toContinuousLinearMap).comp
        ((P*M-M*P).comp (1-P)) := by
  dsimp only
  rw [compressionOffDiagonal_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  have hU (h : H) : adjoint U.toContinuousLinearMap (U.toContinuousLinearMap h)=h :=
    isometric_inclusion_adjoint_left_inverse U h
  simp only [sub_apply,mul_apply_eq_comp,comp_apply,one_apply_eq_self,map_sub,
    hU]
  abel

/-- The first source factor is controlled by the full genuine commutator. -/
theorem compressionOffDiagonal_adjoint_energy_le {ι κ : Type*}
    (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G) :
    let P := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
    hilbertSchmidtEnergy (compressionOffDiagonal U (adjoint M)) b≤
      hilbertSchmidtEnergy (P*M-M*P) c := by
  dsimp only
  rw [← hilbertSchmidtEnergy_adjoint (compressionOffDiagonal U (adjoint M)) b c,
    compressionOffDiagonal_adjoint_commutator]
  let P := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
  have hQ := isometricComplement_norm_le U
  have hn : ENNReal.ofReal (‖(1 : G →L[ℂ] G)-P‖^2)≤1 :=
    (ENNReal.ofReal_le_ofReal (pow_le_one₀ (norm_nonneg _) hQ)).trans_eq (by norm_num)
  have hUa : ENNReal.ofReal (‖adjoint U.toContinuousLinearMap‖^2)≤1 :=
    (ENNReal.ofReal_le_ofReal (pow_le_one₀ (norm_nonneg _) (isometricAdjoint_norm_le U))).trans_eq
      (by norm_num)
  calc
    _ ≤ ENNReal.ofReal (‖adjoint U.toContinuousLinearMap‖^2)*
        hilbertSchmidtEnergy ((P*M-M*P).comp (1-P)) c :=
      hilbertSchmidtEnergy_comp_left _ _ _
    _ ≤ 1*hilbertSchmidtEnergy ((P*M-M*P).comp (1-P)) c := by gcongr
    _ = hilbertSchmidtEnergy ((P*M-M*P).comp (1-P)) c := one_mul _
    _ ≤ hilbertSchmidtEnergy (P*M-M*P) c*ENNReal.ofReal (‖(1 : G →L[ℂ] G)-P‖^2) :=
      hilbertSchmidtEnergy_comp_right _ _ c c
    _ ≤ hilbertSchmidtEnergy (P*M-M*P) c*1 := by gcongr
    _ = _ := mul_one _

/-- The second source factor costs precisely two reciprocal operator
norms, before squaring its Hilbert--Schmidt norm. -/
theorem compressionOffDiagonal_resolvent_energy_le {ι κ : Type*}
    (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) {z : ℂ}
    (hM : z ∈ resolventSet ℂ M)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G) :
    let P := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
    hilbertSchmidtEnergy (compressionOffDiagonal U (resolvent M z)) b≤
      ENNReal.ofReal (‖resolvent M z‖^4)*hilbertSchmidtEnergy (P*M-M*P) c := by
  dsimp only
  rw [compressionOffDiagonal_resolvent_commutator U M hM]
  have hneg (T : H →L[ℂ] G) : hilbertSchmidtEnergy (-T) b=hilbertSchmidtEnergy T b := by
    unfold hilbertSchmidtEnergy
    simp only [neg_apply,norm_neg]
  rw [hneg]
  let P := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
  let R := resolvent M z
  have hU : ENNReal.ofReal (‖U.toContinuousLinearMap‖^2)≤1 :=
    (ENNReal.ofReal_le_ofReal (pow_le_one₀ (norm_nonneg _) (isometricInclusion_norm_le U))).trans_eq
      (by norm_num)
  calc
    _ ≤ ENNReal.ofReal (‖R‖^2)*
        hilbertSchmidtEnergy ((P*M-M*P).comp (R.comp U.toContinuousLinearMap)) b :=
      hilbertSchmidtEnergy_comp_left _ _ _
    _ ≤ ENNReal.ofReal (‖R‖^2)*
        (hilbertSchmidtEnergy ((P*M-M*P).comp R) c*ENNReal.ofReal (‖U.toContinuousLinearMap‖^2)) := by
      gcongr
      simpa only [comp_assoc] using
        hilbertSchmidtEnergy_comp_right ((P*M-M*P).comp R) U.toContinuousLinearMap b c
    _ ≤ ENNReal.ofReal (‖R‖^2)*hilbertSchmidtEnergy ((P*M-M*P).comp R) c := by
      calc
        _ ≤ ENNReal.ofReal (‖R‖^2)*(hilbertSchmidtEnergy ((P*M-M*P).comp R) c*1) := by gcongr
        _ = _ := by rw [mul_one]
    _ ≤ ENNReal.ofReal (‖R‖^2)*
        (hilbertSchmidtEnergy (P*M-M*P) c*ENNReal.ofReal (‖R‖^2)) :=
      by gcongr; exact hilbertSchmidtEnergy_comp_right _ R c c
    _ = _ := by
      rw [mul_left_comm,← ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
      congr 2
      ring

set_option maxHeartbeats 800000 in
/-- An absolute trace bound in terms of the commutator alone.
No trace-class estimate or trace value is supplied as a hypothesis. -/
theorem relativeCompressionResolvent_commutator_trace_bound {ι κ : Type*}
    (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) {z : ℂ}
    (hM : z ∈ resolventSet ℂ M)
    (hC : z ∈ resolventSet ℂ (isometricCompression U M))
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (hD : hilbertSchmidtEnergy
      ((U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap))*M-
        M*(U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap))) c<⊤) :
    Summable (fun i => ⟪b i,relativeCompressionResolvent U M z (b i)⟫_ℂ) ∧
    ‖∑' i,⟪b i,relativeCompressionResolvent U M z (b i)⟫_ℂ‖≤
      ‖resolvent (isometricCompression U M) z‖*‖resolvent M z‖^2*
        (hilbertSchmidtEnergy
          ((U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap))*M-
            M*(U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap))) c).toReal := by
  let P := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
  let D := hilbertSchmidtEnergy (P*M-M*P) c
  let R := resolvent M z
  let C := resolvent (isometricCompression U M) z
  let X := adjoint (compressionOffDiagonal U (adjoint M))
  let Y := adjoint (compressionOffDiagonal U R)
  have hXle : hilbertSchmidtEnergy X c≤D := by
    dsimp only [X]
    rw [hilbertSchmidtEnergy_adjoint _ b c]
    exact compressionOffDiagonal_adjoint_energy_le U M b c
  have hYle : hilbertSchmidtEnergy Y c≤ENNReal.ofReal (‖R‖^4)*D := by
    dsimp only [Y]
    rw [hilbertSchmidtEnergy_adjoint _ b c]
    exact compressionOffDiagonal_resolvent_energy_le U M hM b c
  have hX : hilbertSchmidtEnergy X c<⊤ := hXle.trans_lt hD
  have hYtop : ENNReal.ofReal (‖R‖^4)*D<⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD
  have hY : hilbertSchmidtEnergy Y c<⊤ := hYle.trans_lt hYtop
  have ht := hs_triple_trace_norm_le C X Y b c hX hY
  have he : relativeCompressionResolvent U M z= -C.comp (X.comp (adjoint Y)) := by
    simp only [C,X,Y,R,adjoint_adjoint]
    exact relativeCompressionResolvent_factorization U M hM hC
  have hx : (hilbertSchmidtEnergy X c).toReal≤D.toReal :=
    ENNReal.toReal_mono hD.ne hXle
  have hy : (hilbertSchmidtEnergy Y c).toReal≤‖R‖^4*D.toReal := by
    have hh := ENNReal.toReal_mono hYtop.ne hYle
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg R) 4)] using hh
  have hs : Real.sqrt D.toReal*Real.sqrt (‖R‖^4*D.toReal)=‖R‖^2*D.toReal := by
    rw [Real.sqrt_mul (pow_nonneg (norm_nonneg R) 4)]
    have hr : Real.sqrt (‖R‖^4)=‖R‖^2 := by
      rw [show ‖R‖^4=(‖R‖^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
    rw [hr]
    calc
      _ = ‖R‖^2*(Real.sqrt D.toReal)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  simp_rw [he,neg_apply,inner_neg_right]
  refine ⟨ht.1.neg,?_⟩
  rw [tsum_neg,norm_neg]
  calc
    _ ≤ ‖C‖*Real.sqrt (hilbertSchmidtEnergy X c).toReal*
        Real.sqrt (hilbertSchmidtEnergy Y c).toReal := ht.2
    _ ≤ ‖C‖*Real.sqrt D.toReal*Real.sqrt (‖R‖^4*D.toReal) := by
      gcongr
    _ = ‖C‖*‖R‖^2*D.toReal := by rw [mul_assoc,hs]; ring

end HighDimPolya

end
end

/-! ## The compressed spectrum under a strict imaginary energy sign

This is the spectral step in the manuscript's upper-strip argument.
The compression is the `U† M U`.  Compactness and the sign
exclude every nonzero spectral value in the closed upper half-plane.
No compressed inverse or replacement spectral model is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

lemma isometricCompression_inner (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) (v w : H) :
    ⟪v,isometricCompression U M w⟫_ℂ=⟪U v,M (U w)⟫_ℂ := by
  change ⟪v,adjoint U.toContinuousLinearMap (M (U w))⟫_ℂ=_
  rw [adjoint_inner_right]
  rfl

/-- A nonzero actual compressed eigenvalue is strictly below the real
axis. The energy on the right is that of the uncompressed operator. -/
theorem isometricCompression_eigenvalue_im_neg (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) {τ : ℝ} (hτ : 0<τ)
    (hsign : ∀ v : G,τ*‖M v‖^2≤-(⟪v,M v⟫_ℂ).im)
    {z : ℂ} (hz : z≠0)
    (heig : Module.End.HasEigenvalue (isometricCompression U M : Module.End ℂ H) z) :
    z.im<0 := by
  obtain ⟨v,hv⟩ := heig.exists_hasEigenvector
  have he : isometricCompression U M v=z • v := hv.apply_eq_smul
  have hinner : (⟪U v,M (U v)⟫_ℂ).im=z.im*‖v‖^2 := by
    rw [← isometricCompression_inner U M v v,he,inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    change (z*(‖v‖:ℂ)^2).im=z.im*‖v‖^2
    simp only [← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_add]
  have h := hsign (U v)
  rw [hinner] at h
  by_contra hn
  have hz' : 0≤z.im := le_of_not_gt hn
  have hm : M (U v)=0 := by
    have hnon := mul_nonneg hz' (sq_nonneg ‖v‖)
    have hs : ‖M (U v)‖^2=0 := by
      nlinarith only [h,hnon,hτ,sq_nonneg ‖M (U v)‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have hzero : z • v=0 := by
    rw [← he,isometricCompression_apply,hm,map_zero]
  exact hv.2 ((smul_eq_zero.mp hzero).resolve_left hz)

/-- Fredholm supplies the inverse of the compression,
once the pointwise sign has been integrated into the displayed energy
inequality. This is not an assumption of compressed invertibility. -/
theorem isometricCompression_mem_resolventSet_of_sign (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) {τ : ℝ} (hτ : 0<τ)
    (hsign : ∀ v : G,τ*‖M v‖^2≤-(⟪v,M v⟫_ℂ).im)
    (hcompact : IsCompactOperator (isometricCompression U M))
    {z : ℂ} (hz : z≠0) (him : 0≤z.im) :
    z ∈ resolventSet ℂ (isometricCompression U M) := by
  apply (hcompact.hasEigenvalue_or_mem_resolventSet hz).resolve_left
  intro heig
  exact (isometricCompression_eigenvalue_im_neg U M hτ hsign hz heig).not_ge him

/-- An elementary quantitative version of the imaginary-energy
argument. It will be applied to the inverse equation. -/
lemma imaginaryEnergy_lower_bound {l τ x y m : ℝ} (hl : 0 < l) (hτ : 0 < τ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (_hm : 0 ≤ m)
    (htriangle : l*x ≤ y+m) (henergy : τ*m^2 ≤ x*y) :
    min (l/2) (τ*l^2/4)*x ≤ y := by
  by_cases hcase : l/2*x ≤ y
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hx).trans hcase
  · have hxm : l/2*x < m := by linarith
    have hs : (l/2*x)^2 ≤ m^2 :=
      pow_le_pow_left₀ (by positivity) hxm.le 2
    have hs' := mul_le_mul_of_nonneg_left hs hτ.le
    have ht : x*(τ*l^2/4*x)≤x*y := by
      nlinarith only [hs',henergy]
    have hx' : 0<x := by
      by_contra hn
      have hz : x=0 := le_antisymm (le_of_not_gt hn) hx
      simp only [hz,mul_zero] at hcase
      exact hcase hy
    have hb : τ*l^2/4*x ≤ y := (mul_le_mul_iff_right₀ hx').mp (by
      simpa only [mul_comm x] using ht)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hx).trans hb

/-- The inverse on the original space obeys a local norm bound
from the sign, with no inverse estimate as a hypothesis. -/
theorem isometricCompression_resolvent_norm_le_of_sign (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) {τ l : ℝ} (hτ : 0<τ) (hl : 0<l)
    (hsign : ∀ v : G,τ*‖M v‖^2≤-(⟪v,M v⟫_ℂ).im)
    (hcompact : IsCompactOperator (isometricCompression U M)) :
    ‖resolvent (isometricCompression U M) (l:ℂ)‖≤
      (min (l/2) (τ*l^2/4))⁻¹ := by
  let δ := min (l/2) (τ*l^2/4)
  have hδ : 0<δ := by dsimp only [δ]; positivity
  let A := isometricCompression U M
  have hA : (l:ℂ) ∈ resolventSet ℂ A :=
    isometricCompression_mem_resolventSet_of_sign U M hτ hsign hcompact
      (Complex.ofReal_ne_zero.mpr hl.ne') (by simp)
  let C := resolvent A (l:ℂ)
  apply opNorm_le_bound _ (inv_nonneg.mpr hδ.le)
  intro w
  let v := C w
  have he : (l:ℂ) • v-A v=w := by
    exact congrArg (fun T : H →L[ℂ] H => T w)
      (operator_resolvent_right_inverse A hA)
  have hAv : ‖A v‖≤‖M (U v)‖ := by
    calc
      _ ≤ ‖adjoint U.toContinuousLinearMap‖*‖M (U v)‖ :=
        (adjoint U.toContinuousLinearMap).le_opNorm _
      _ ≤ 1*‖M (U v)‖ := by gcongr; exact isometricAdjoint_norm_le U
      _ = _ := one_mul _
  have ht : l*‖v‖≤‖w‖+‖M (U v)‖ := by
    have h := norm_add_le w (A v)
    have he' : (l:ℂ) • v=w+A v := sub_eq_iff_eq_add.mp he
    rw [← he',norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl] at h
    linarith
  have hi : (⟪v,w⟫_ℂ).im=-(⟪U v,M (U v)⟫_ℂ).im := by
    rw [← he,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
      isometricCompression_inner]
    change (((l:ℂ)*(‖v‖:ℂ)^2)-⟪U v,M (U v)⟫_ℂ).im=_
    simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.sub_im,
      Complex.ofReal_im,zero_sub]
  have hen : τ*‖M (U v)‖^2≤‖v‖*‖w‖ := by
    calc
      _ ≤ -(⟪U v,M (U v)⟫_ℂ).im := hsign (U v)
      _ = (⟪v,w⟫_ℂ).im := hi.symm
      _ ≤ ‖⟪v,w⟫_ℂ‖ := Complex.im_le_norm _
      _ ≤ ‖v‖*‖w‖ := norm_inner_le_norm _ _
  have hb := imaginaryEnergy_lower_bound hl hτ (norm_nonneg v) (norm_nonneg w)
    (norm_nonneg (M (U v))) ht hen
  change ‖v‖≤δ⁻¹*‖w‖
  exact (le_inv_mul_iff₀ hδ).mpr hb

end HighDimPolya

end
end

/-! ## The reciprocal multiplier and Fourier resolvent trace

Uniform pointwise separation constructs the reciprocal as an actual
L-infinity function and proves that its multiplier is the genuine
inverse. The relative trace uses the existing angular Fourier kernel,
with the original frequency measure and domain projection.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [MeasurableSpace X]

lemma reciprocalMultiplier_memLp (μ : Measure X) (Q : Lp ℂ ⊤ μ) (z : ℂ)
    {δ : ℝ} (hδ : 0<δ) (hsep : ∀ᵐ x ∂μ,δ≤‖z-Q x‖) :
    MemLp (fun x => (z-Q x)⁻¹) ⊤ μ := by
  apply memLp_top_of_bound ((aestronglyMeasurable_const.sub (Lp.aestronglyMeasurable Q)).inv₀) δ⁻¹
  filter_upwards [hsep] with x hx
  change ‖(z-Q x)⁻¹‖≤δ⁻¹
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hδ hx

/-- An actual essentially bounded reciprocal, on a genuine separated
spectral parameter. There is no branch selecting a zero multiplier. -/
def reciprocalMultiplierSymbol (μ : Measure X) (Q : Lp ℂ ⊤ μ) (z : ℂ)
    {δ : ℝ} (hδ : 0<δ) (hsep : ∀ᵐ x ∂μ,δ≤‖z-Q x‖) : Lp ℂ ⊤ μ :=
  (reciprocalMultiplier_memLp μ Q z hδ hsep).toLp _

lemma reciprocalMultiplierSymbol_coeFn (μ : Measure X) (Q : Lp ℂ ⊤ μ) (z : ℂ)
    {δ : ℝ} (hδ : 0<δ) (hsep : ∀ᵐ x ∂μ,δ≤‖z-Q x‖) :
    (reciprocalMultiplierSymbol μ Q z hδ hsep : X → ℂ)=ᵐ[μ] fun x => (z-Q x)⁻¹ :=
  MemLp.coeFn_toLp _

set_option maxHeartbeats 800000 in
theorem reciprocalMultiplier_inverse (μ : Measure X) (Q : Lp ℂ ⊤ μ) (z : ℂ)
    {δ : ℝ} (hδ : 0<δ) (hsep : ∀ᵐ x ∂μ,δ≤‖z-Q x‖) :
    let M := boundedMultiplier μ Q
    let R := boundedMultiplier μ (reciprocalMultiplierSymbol μ Q z hδ hsep)
    (z • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)-M)*R=1 ∧
      R*(z • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)-M)=1 := by
  let S := reciprocalMultiplierSymbol μ Q z hδ hsep
  let M := boundedMultiplier μ Q
  let R := boundedMultiplier μ S
  have hn : ∀ᵐ x ∂μ,z-Q x≠0 := hsep.mono fun x hx =>
    norm_pos_iff.mp (hδ.trans_le hx)
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    change z • R v-M (R v)=v
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (z • R v) (M (R v)),
      Lp.coeFn_smul z (R v),boundedMultiplier_coeFn μ Q (R v),
      boundedMultiplier_coeFn μ S v,reciprocalMultiplierSymbol_coeFn μ Q z hδ hsep,hn]
      with x hsub hsm hM hR hS hx
    change (z • R v-M (R v)) x=v x
    rw [hsub,Pi.sub_apply,hsm,Pi.smul_apply,hM,hR,hS]
    change z*((z-Q x)⁻¹*v x)-Q x*((z-Q x)⁻¹*v x)=v x
    field_simp
  · apply ContinuousLinearMap.ext
    intro v
    change R (z • v-M v)=v
    apply Lp.ext
    filter_upwards [boundedMultiplier_coeFn μ S (z • v-M v),
      Lp.coeFn_sub (z • v) (M v),Lp.coeFn_smul z v,boundedMultiplier_coeFn μ Q v,
      reciprocalMultiplierSymbol_coeFn μ Q z hδ hsep,hn]
      with x hR hsub hsm hM hS hx
    change R (z • v-M v) x=v x
    rw [hR,hsub,Pi.sub_apply,hsm,Pi.smul_apply,hM,hS]
    change (z-Q x)⁻¹*(z*v x-Q x*v x)=v x
    field_simp

theorem boundedMultiplier_mem_resolventSet (μ : Measure X) (Q : Lp ℂ ⊤ μ) (z : ℂ)
    {δ : ℝ} (hδ : 0<δ) (hsep : ∀ᵐ x ∂μ,δ≤‖z-Q x‖) :
    z ∈ resolventSet ℂ (boundedMultiplier μ Q) := by
  have hh := reciprocalMultiplier_inverse μ Q z hδ hsep
  apply spectrum.mem_resolventSet_of_left_right_inverse
  · simpa only [Algebra.algebraMap_eq_smul_one] using hh.1
  · simpa only [Algebra.algebraMap_eq_smul_one] using hh.2

/-- The reciprocal multiplier is equal to the unique genuine inverse,
not merely an operator satisfying a desired numerical estimate. -/
theorem boundedMultiplier_resolvent_eq (μ : Measure X) (Q : Lp ℂ ⊤ μ) (z : ℂ)
    {δ : ℝ} (hδ : 0<δ) (hsep : ∀ᵐ x ∂μ,δ≤‖z-Q x‖) :
    resolvent (boundedMultiplier μ Q) z=
      boundedMultiplier μ (reciprocalMultiplierSymbol μ Q z hδ hsep) := by
  let M := boundedMultiplier μ Q
  let R := boundedMultiplier μ (reciprocalMultiplierSymbol μ Q z hδ hsep)
  have hM := boundedMultiplier_mem_resolventSet μ Q z hδ hsep
  have hh := (reciprocalMultiplier_inverse μ Q z hδ hsep).1
  calc
    _ = resolvent M z*1 := (mul_one _).symm
    _ = resolvent M z*((z • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)-M)*R) := by rw [hh]
    _ = R := by rw [← mul_assoc,operator_resolvent_left_inverse M hM,one_mul]

theorem boundedMultiplier_resolvent_norm_le (μ : Measure X) (Q : Lp ℂ ⊤ μ) (z : ℂ)
    {δ : ℝ} (hδ : 0<δ) (hsep : ∀ᵐ x ∂μ,δ≤‖z-Q x‖) :
    ‖resolvent (boundedMultiplier μ Q) z‖≤δ⁻¹ := by
  rw [boundedMultiplier_resolvent_eq μ Q z hδ hsep]
  apply boundedMultiplier_norm_le μ _ (inv_nonneg.mpr hδ.le)
  filter_upwards [reciprocalMultiplierSymbol_coeFn μ Q z hδ hsep,hsep] with x hx hs
  rw [hx,norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hδ hs

/-- The relative trace is controlled by the double
Fourier-kernel integral, with no replacement count or trace premise. -/
theorem domainMultiplier_relative_resolvent_kernel_trace {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d)) (z : ℂ)
    {δ : ℝ} (hδ : 0<δ)
    (hsep : ∀ᵐ ξ ∂angularFrequencyMeasure d,δ≤‖z-Q ξ‖)
    (hC : z ∈ resolventSet ℂ (domainMultiplierCompression hs Q))
    {ι κ : Type*} [Countable κ]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (hkernel : (∫⁻ ξ,∫⁻ η,ENNReal.ofReal
      (‖(Q η-Q ξ)*domainFourierIndicator Ω (ξ-η)‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d)<⊤) :
    Summable (fun i => ⟪b i,relativeCompressionResolvent (domainFourierIsometry hs)
      (boundedMultiplier _ Q) z (b i)⟫_ℂ) ∧
    ‖∑' i,⟪b i,relativeCompressionResolvent (domainFourierIsometry hs)
      (boundedMultiplier _ Q) z (b i)⟫_ℂ‖≤
      ‖resolvent (domainMultiplierCompression hs Q) z‖*(δ⁻¹)^2*
        (∫⁻ ξ,∫⁻ η,ENNReal.ofReal
          (‖(Q η-Q ξ)*domainFourierIndicator Ω (ξ-η)‖^2)
            ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d).toReal := by
  have he := fourierMultiplierCommutator_energy_kernel hs Q c
  have hD : hilbertSchmidtEnergy (fourierMultiplierCommutator hs Q) c<⊤ := by
    rw [he]
    exact hkernel
  have ht := relativeCompressionResolvent_commutator_trace_bound
    (domainFourierIsometry hs) (boundedMultiplier _ Q)
    (boundedMultiplier_mem_resolventSet _ Q z hδ hsep) hC b c hD
  change Summable (fun i => ⟪b i,relativeCompressionResolvent (domainFourierIsometry hs)
      (boundedMultiplier _ Q) z (b i)⟫_ℂ) ∧
    ‖∑' i,⟪b i,relativeCompressionResolvent (domainFourierIsometry hs)
      (boundedMultiplier _ Q) z (b i)⟫_ℂ‖≤
      ‖resolvent (domainMultiplierCompression hs Q) z‖*‖resolvent (boundedMultiplier _ Q) z‖^2*
        (hilbertSchmidtEnergy (fourierMultiplierCommutator hs Q) c).toReal at ht
  rw [he] at ht
  refine ⟨ht.1,ht.2.trans ?_⟩
  have hn := boundedMultiplier_resolvent_norm_le _ Q z hδ hsep
  gcongr

end HighDimPolya

end
end

/-! ## Holomorphy of the relative-resolvent trace

The two fixed off-diagonal factors are genuine Hilbert--Schmidt maps.
The inverse factors are the resolvents.  Their HS product
representation proves complex holomorphy of the original trace series
on the intersection of the two resolvent sets.
This is not a principal trace-log or a real boundary-count theorem.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal lp Topology
set_option backward.isDefEq.respectTransparency false

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

lemma compressionOffDiagonal_resolvent_compressed_factor (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) {z : ℂ} (hM : z ∈ resolventSet ℂ M)
    (hC : z ∈ resolventSet ℂ (isometricCompression U M)) :
    let P := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
    compressionOffDiagonal U (resolvent M z)=
      (1-P).comp ((resolvent M z).comp
        ((compressionOffDiagonal U M).comp (resolvent (isometricCompression U M) z))) := by
  let R := resolvent M z
  let A := isometricCompression U M
  let C := resolvent A z
  have hAc (v : H) : z • C v-A (C v)=v :=
    congrArg (fun T : H →L[ℂ] H => T v) (operator_resolvent_right_inverse A hC)
  have hUc (v : H) : z • U (C v)-U (A (C v))=U v := by
    simpa only [map_sub,map_smul] using congrArg U (hAc v)
  have he (v : H) : z • U (C v)-M (U (C v))=
      U v-compressionOffDiagonal U M (C v) := by
    change z • U (C v)-M (U (C v))=U v-(M (U (C v))-U (A (C v)))
    calc
      _ = (z • U (C v)-U (A (C v)))-(M (U (C v))-U (A (C v))) := by abel
      _ = _ := by rw [hUc]
  have hRU (v : H) : R (U v)=U (C v)+R (compressionOffDiagonal U M (C v)) := by
    have hleft : R (z • U (C v)-M (U (C v)))=U (C v) :=
      congrArg (fun T : G →L[ℂ] G => T (U (C v)))
        (operator_resolvent_left_inverse M hM)
    rw [he,map_sub] at hleft
    exact sub_eq_iff_eq_add.mp hleft
  dsimp only
  apply ContinuousLinearMap.ext
  intro v
  change R (U v)-U (adjoint U.toContinuousLinearMap (R (U v)))=
    R (compressionOffDiagonal U M (C v))-
      U (adjoint U.toContinuousLinearMap (R (compressionOffDiagonal U M (C v))))
  rw [hRU,map_add,isometric_inclusion_adjoint_left_inverse,map_add]
  abel

lemma compressionOffDiagonal_adjoint_apply_inclusion (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) (v : H) :
    adjoint (compressionOffDiagonal U (adjoint M)) (U.toContinuousLinearMap v)=0 := by
  rw [compressionOffDiagonal_adjoint]
  change adjoint U.toContinuousLinearMap (M (U v))-
    adjoint U.toContinuousLinearMap (M (U (adjoint U.toContinuousLinearMap (U v))))=0
  rw [isometric_inclusion_adjoint_left_inverse,sub_self]

lemma relativeCompressionResolvent_fixed_HS_factor (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) {z : ℂ} (hM : z ∈ resolventSet ℂ M)
    (hC : z ∈ resolventSet ℂ (isometricCompression U M)) :
    relativeCompressionResolvent U M z=
      -(resolvent (isometricCompression U M) z).comp
        ((adjoint (compressionOffDiagonal U (adjoint M))).comp
          ((resolvent M z).comp
            ((compressionOffDiagonal U M).comp (resolvent (isometricCompression U M) z)))) := by
  rw [relativeCompressionResolvent_factorization U M hM hC,
    compressionOffDiagonal_resolvent_compressed_factor U M hM hC]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [comp_apply,sub_apply,one_apply_eq_self,map_sub,
    compressionOffDiagonal_adjoint_apply_inclusion,sub_zero]

/-- The same series that appeared in the resolvent trace bound. -/
def relativeCompressionResolventTrace {ι : Type*} (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) (b : HilbertBasis ι ℂ H) (z : ℂ) : ℂ :=
  ∑' i,⟪b i,relativeCompressionResolvent U M z (b i)⟫_ℂ

set_option maxHeartbeats 1500000 in
theorem relativeCompressionResolventTrace_holomorphic {ι κ : Type*}
    (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (hX : hilbertSchmidtEnergy (compressionOffDiagonal U (adjoint M)) b<⊤)
    (hY : hilbertSchmidtEnergy (compressionOffDiagonal U M) b<⊤) :
    DifferentiableOn ℂ (relativeCompressionResolventTrace U M b)
      (resolventSet ℂ M ∩ resolventSet ℂ (isometricCompression U M)) := by
  let A := isometricCompression U M
  let X := adjoint (compressionOffDiagonal U (adjoint M))
  let Y := compressionOffDiagonal U M
  have hX' : hilbertSchmidtEnergy X c<⊤ := by
    dsimp only [X]
    rwa [hilbertSchmidtEnergy_adjoint]
  let x₀ := hsOperatorColumns X c hX'
  let y₀ := hsOperatorColumns Y b hY
  have hx₀ : columnOperator c x₀=X := columnOperator_hsOperatorColumns _ c _
  have hy₀ : columnOperator b y₀=Y := columnOperator_hsOperatorColumns _ b _
  let x (z : ℂ) := hsColumnsLeftAction c (resolvent A z) x₀
  let y (z : ℂ) := hsColumnsLeftAction b (resolvent M z)
    (hsColumnsRightAction b y₀ (resolvent A z))
  let F (z : ℂ) := -hsRectangularTrace b c (x z) (y z)
  have heq (z : ℂ) (hz : z ∈ resolventSet ℂ M ∩ resolventSet ℂ A) :
      relativeCompressionResolventTrace U M b z=F z := by
    dsimp only [F]
    rw [hsRectangularTrace_eq]
    simp only [x,y,columnOperator_leftAction,columnOperator_rightAction,
      hx₀,hy₀]
    unfold relativeCompressionResolventTrace
    rw [relativeCompressionResolvent_fixed_HS_factor U M hz.1 hz.2]
    simp only [neg_apply,inner_neg_right,tsum_neg,comp_assoc]
    rfl
  intro z hz
  have hR := (spectrum.hasDerivAt_resolvent_const_left hz.1).differentiableAt
  have hC := (spectrum.hasDerivAt_resolvent_const_left hz.2).differentiableAt
  have hx : DifferentiableAt ℂ x z :=
    hsColumnsLeftAction_complex_differentiableAt c hC (differentiableAt_const _)
  have hy : DifferentiableAt ℂ y z :=
    hsColumnsLeftAction_complex_differentiableAt b hR
      (hsColumnsRightAction_complex_differentiableAt b (differentiableAt_const _) hC)
  have hF : DifferentiableAt ℂ F z :=
    (hsRectangularTrace_complex_hasDerivAt b c hx.hasDerivAt hy.hasDerivAt).differentiableAt.neg
  have hneigh : ∀ᶠ w in 𝓝 z,w ∈ resolventSet ℂ M ∩ resolventSet ℂ A :=
    ((isOpen_resolventSet ℂ M).inter (isOpen_resolventSet ℂ A)).mem_nhds hz
  exact (hF.congr_of_eventuallyEq (hneigh.mono fun w hw => heq w hw)).differentiableWithinAt

end HighDimPolya

end
end

/-! ## The complex Fourier multiplier and its compressed inverse

Square-integrability constructs the Hilbert--Schmidt
multiplier-inclusion. A pointwise imaginary sign is integrated on L²,
then used to prove genuine invertibility of the domain compression.
The frequency measure is unchanged.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [MeasurableSpace X]

lemma boundedMultiplier_imaginary_energy (μ : Measure X) (Q : Lp ℂ ⊤ μ)
    {τ : ℝ} (_hτ : 0<τ)
    (hsign : ∀ᵐ x ∂μ,τ*‖Q x‖^2≤-(Q x).im) (v : Lp ℂ 2 μ) :
    τ*‖boundedMultiplier μ Q v‖^2≤-(⟪v,boundedMultiplier μ Q v⟫_ℂ).im := by
  let M := boundedMultiplier μ Q
  have he (x : X) : (⟪v x,Q x*v x⟫_ℂ).im=(Q x).im*‖v x‖^2 := by
    rw [← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change (Q x*(‖v x‖:ℂ)^2).im=(Q x).im*‖v x‖^2
    simp only [← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_add]
  have hnorm : ‖M v‖^2=∫ x,‖M v x‖^2 ∂μ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,
      ← integral_re (L2.integrable_inner (M v) (M v))]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hnint : Integrable (fun x => ‖M v x‖^2) μ := by
    simpa only [inner_self_eq_norm_sq (𝕜 := ℂ)] using
      (L2.integrable_inner (𝕜 := ℂ) (M v) (M v)).re
  have hiint := (L2.integrable_inner (𝕜 := ℂ) v (M v)).im
  change τ*‖M v‖^2≤-(⟪v,M v⟫_ℂ).im
  rw [hnorm,L2.inner_def,← RCLike.im_eq_complex_im,
    ← integral_im (𝕜 := ℂ) (L2.integrable_inner v (M v)),
    ← integral_const_mul,← integral_neg]
  apply integral_mono_ae (hnint.const_mul τ) hiint.neg
  filter_upwards [boundedMultiplier_coeFn μ Q v,hsign] with x hM hx
  change τ*‖M v x‖^2≤-(⟪v x,M v x⟫_ℂ).im
  rw [hM,norm_mul,mul_pow,he]
  nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg ‖v x‖)]

/-- The complex multiplier compression is compact on L²(Ω);
neither a bounded domain nor a smooth boundary is needed. -/
theorem domainMultiplierCompression_isCompact {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : MemLp (Q : Ambient d → ℂ) 2 (angularFrequencyMeasure d))
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    IsCompactOperator (domainMultiplierCompression hs Q) := by
  let q := hQ.toLp (Q : Ambient d → ℂ)
  have he : (q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] Q :=
    MemLp.coeFn_toLp _
  have hfinite : hilbertSchmidtEnergy (weightedDomainFourier Ω q) b<⊤ := by
    rw [weightedDomainFourier_energy]
    exact ENNReal.mul_lt_top
      (by simpa using measure_lt_top (volume.restrict Ω) Set.univ)
      ENNReal.ofReal_lt_top
  have hc := isCompactOperator_of_hilbertSchmidtEnergy_lt_top
    (weightedDomainFourier Ω q) b hfinite
  rw [weightedDomainFourier_eq_bounded hs q Q he] at hc
  exact hc.clm_comp (adjoint (domainFourierIsometry hs).toContinuousLinearMap)

lemma boundedDomainFourier_energy_lt_top {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : MemLp (Q : Ambient d → ℂ) 2 (angularFrequencyMeasure d))
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    hilbertSchmidtEnergy ((boundedMultiplier _ Q).comp
      (domainFourierIsometry hs).toContinuousLinearMap) b<⊤ := by
  let q := hQ.toLp (Q : Ambient d → ℂ)
  have he : (q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] Q := MemLp.coeFn_toLp _
  rw [← weightedDomainFourier_eq_bounded hs q Q he,weightedDomainFourier_energy]
  exact ENNReal.mul_lt_top
    (by simpa using measure_lt_top (volume.restrict Ω) Set.univ) ENNReal.ofReal_lt_top

lemma boundedDomainFourier_adjoint_energy_lt_top {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : MemLp (Q : Ambient d → ℂ) 2 (angularFrequencyMeasure d))
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    hilbertSchmidtEnergy ((adjoint (boundedMultiplier _ Q)).comp
      (domainFourierIsometry hs).toContinuousLinearMap) b<⊤ := by
  rw [boundedMultiplier_adjoint]
  apply boundedDomainFourier_energy_lt_top hs (star Q) _ b
  exact (memLp_congr_ae (Lp.coeFn_star Q).symm).mp hQ.star

/-- Finiteness of the double kernel for complex multipliers.
It follows from Q in L², without a supplied commutator estimate. -/
theorem fourierMultiplierCommutator_complex_energy_lt_top
    {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)]
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : MemLp (Q : Ambient d → ℂ) 2 (angularFrequencyMeasure d))
    {ι κ : Type*} [Countable ι] [Countable κ]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs Q) c<⊤ := by
  let U := (domainFourierIsometry hs).toContinuousLinearMap
  let M := boundedMultiplier (angularFrequencyMeasure d) Q
  let P := domainFourierProjection hs
  have hMP : hilbertSchmidtEnergy (M.comp P) c<⊤ := by
    change hilbertSchmidtEnergy ((M.comp U).comp (adjoint U)) c<⊤
    rw [hilbertSchmidtEnergy_comp_isometry_adjoint (M.comp U) (domainFourierIsometry hs) b c]
    exact boundedDomainFourier_energy_lt_top hs Q hQ b
  have hMsP : hilbertSchmidtEnergy ((adjoint M).comp P) c<⊤ := by
    change hilbertSchmidtEnergy (((adjoint M).comp U).comp (adjoint U)) c<⊤
    rw [hilbertSchmidtEnergy_comp_isometry_adjoint _ (domainFourierIsometry hs) b c]
    exact boundedDomainFourier_adjoint_energy_lt_top hs Q hQ b
  have hPM : hilbertSchmidtEnergy (P.comp M) c<⊤ := by
    have h : adjoint ((adjoint M).comp P)=P.comp M := by
      rw [adjoint_comp,adjoint_adjoint,
        (isSelfAdjoint_iff').mp (domainFourierProjection_isSelfAdjoint hs)]
    rw [← h,hilbertSchmidtEnergy_adjoint _ c c]
    exact hMsP
  have hneg : hilbertSchmidtEnergy (-(M.comp P)) c=hilbertSchmidtEnergy (M.comp P) c := by
    unfold hilbertSchmidtEnergy
    simp only [neg_apply,norm_neg]
  change hilbertSchmidtEnergy (P.comp M-M.comp P) c<⊤
  rw [sub_eq_add_neg]
  exact (hilbertSchmidtEnergy_add_le _ _ c).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (by rw [hneg]; exact ENNReal.add_lt_top.mpr ⟨hPM,hMP⟩))

/-- Holomorphy of the same Fourier compressed-resolvent trace,
with both HS factors established from Q in L². -/
theorem domainMultiplier_relative_resolventTrace_holomorphic
    {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)]
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : MemLp (Q : Ambient d → ℂ) 2 (angularFrequencyMeasure d))
    {ι κ : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    DifferentiableOn ℂ
      (relativeCompressionResolventTrace (domainFourierIsometry hs) (boundedMultiplier _ Q) b)
      (resolventSet ℂ (boundedMultiplier _ Q) ∩
        resolventSet ℂ (domainMultiplierCompression hs Q)) :=
  relativeCompressionResolventTrace_holomorphic (domainFourierIsometry hs) (boundedMultiplier _ Q) b c
    (compressionOffDiagonal_energy_lt_top _ _ b (boundedDomainFourier_adjoint_energy_lt_top hs Q hQ b))
    (compressionOffDiagonal_energy_lt_top _ _ b (boundedDomainFourier_energy_lt_top hs Q hQ b))

/-- Every nonzero parameter in the closed upper half-plane is in the
actual compressed resolvent set. The sign is a literal pointwise
condition on Q; compactness and the compressed inverse are proved. -/
theorem domainMultiplierCompression_mem_resolventSet_of_sign
    {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)]
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : MemLp (Q : Ambient d → ℂ) 2 (angularFrequencyMeasure d))
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    {τ : ℝ} (hτ : 0<τ)
    (hsign : ∀ᵐ ξ ∂angularFrequencyMeasure d,τ*‖Q ξ‖^2≤-(Q ξ).im)
    {z : ℂ} (hz : z≠0) (him : 0≤z.im) :
    z ∈ resolventSet ℂ (domainMultiplierCompression hs Q) :=
  isometricCompression_mem_resolventSet_of_sign (domainFourierIsometry hs)
    (boundedMultiplier _ Q) hτ (boundedMultiplier_imaginary_energy _ Q hτ hsign)
    (domainMultiplierCompression_isCompact hs Q hQ b) hz him

/-- Strict imaginary energy gives uniform separation from every
positive real level, including values where the real part agrees. -/
lemma complex_separation_of_imaginary_energy {q : ℂ} {τ l : ℝ}
    (hτ : 0<τ) (hl : 0<l) (hsign : τ*‖q‖^2≤-q.im) :
    min (l/2) (τ*l^2/4)≤‖(l:ℂ)-q‖ := by
  by_cases hq : ‖q‖≤l/2
  · have ht := norm_le_norm_add_norm_sub q (l:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,norm_sub_rev] at ht
    have hn : l/2≤‖(l:ℂ)-q‖ := by
      linarith
    exact (min_le_left _ _).trans hn
  · have hq' : l/2≤‖q‖ := le_of_not_ge hq
    have hs := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0≤l/2) hq' 2) hτ.le
    have hi : -q.im≤‖(l:ℂ)-q‖ := by
      simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub] using
        Complex.im_le_norm ((l:ℂ)-q)
    exact (min_le_right _ _).trans (by nlinarith only [hs,hsign,hi])

/-- The earlier relative-resolvent trace now uses the proven
compressed inverse and its proven norm bound. It has no compressed
invertibility or resolvent-norm hypothesis. -/
theorem domainMultiplier_relative_resolvent_kernel_trace_of_sign
    {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)]
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : MemLp (Q : Ambient d → ℂ) 2 (angularFrequencyMeasure d))
    {ι κ : Type*} [Countable ι] [Countable κ]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {τ l : ℝ} (hτ : 0<τ) (hl : 0<l)
    (hsign : ∀ᵐ ξ ∂angularFrequencyMeasure d,τ*‖Q ξ‖^2≤-(Q ξ).im)
    (hkernel : (∫⁻ ξ,∫⁻ η,ENNReal.ofReal
      (‖(Q η-Q ξ)*domainFourierIndicator Ω (ξ-η)‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d)<⊤) :
    Summable (fun i => ⟪b i,relativeCompressionResolvent (domainFourierIsometry hs)
      (boundedMultiplier _ Q) (l:ℂ) (b i)⟫_ℂ) ∧
    ‖∑' i,⟪b i,relativeCompressionResolvent (domainFourierIsometry hs)
      (boundedMultiplier _ Q) (l:ℂ) (b i)⟫_ℂ‖≤
      ((min (l/2) (τ*l^2/4))⁻¹)^3*
        (∫⁻ ξ,∫⁻ η,ENNReal.ofReal
          (‖(Q η-Q ξ)*domainFourierIndicator Ω (ξ-η)‖^2)
            ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d).toReal := by
  let δ := min (l/2) (τ*l^2/4)
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hsep : ∀ᵐ ξ ∂angularFrequencyMeasure d,δ≤‖(l:ℂ)-Q ξ‖ :=
    hsign.mono fun ξ hξ => complex_separation_of_imaginary_energy hτ hl hξ
  have hC := domainMultiplierCompression_mem_resolventSet_of_sign hs Q hQ b hτ hsign
    (Complex.ofReal_ne_zero.mpr hl.ne') (z := (l:ℂ)) (by simp)
  have ht := domainMultiplier_relative_resolvent_kernel_trace hs Q (l:ℂ)
    hδ hsep hC b c hkernel
  have hn := isometricCompression_resolvent_norm_le_of_sign (domainFourierIsometry hs)
    (boundedMultiplier _ Q) hτ hl (boundedMultiplier_imaginary_energy _ Q hτ hsign)
    (domainMultiplierCompression_isCompact hs Q hQ b)
  refine ⟨ht.1,ht.2.trans ?_⟩
  calc
    _ ≤ δ⁻¹*(δ⁻¹)^2*
        (∫⁻ ξ,∫⁻ η,ENNReal.ofReal
          (‖(Q η-Q ξ)*domainFourierIndicator Ω (ξ-η)‖^2)
            ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d).toReal := by
      gcongr
      exact hn
    _ = _ := by ring

/-- The trace bound with no kernel finiteness, trace,
compressed inverse, or inverse norm supplied as a hypothesis. -/
theorem domainMultiplier_relative_resolvent_trace_of_sign
    {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)]
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : MemLp (Q : Ambient d → ℂ) 2 (angularFrequencyMeasure d))
    {ι κ : Type*} [Countable ι] [Countable κ]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {τ l : ℝ} (hτ : 0<τ) (hl : 0<l)
    (hsign : ∀ᵐ ξ ∂angularFrequencyMeasure d,τ*‖Q ξ‖^2≤-(Q ξ).im) :
    Summable (fun i => ⟪b i,relativeCompressionResolvent (domainFourierIsometry hs)
      (boundedMultiplier _ Q) (l:ℂ) (b i)⟫_ℂ) ∧
    ‖relativeCompressionResolventTrace (domainFourierIsometry hs) (boundedMultiplier _ Q) b (l:ℂ)‖≤
      ((min (l/2) (τ*l^2/4))⁻¹)^3*
        (∫⁻ ξ,∫⁻ η,ENNReal.ofReal
          (‖(Q η-Q ξ)*domainFourierIndicator Ω (ξ-η)‖^2)
            ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d).toReal := by
  apply domainMultiplier_relative_resolvent_kernel_trace_of_sign hs Q hQ b c hτ hl hsign
  rw [← fourierMultiplierCommutator_energy_kernel hs Q c]
  exact fourierMultiplierCommutator_complex_energy_lt_top hs Q hQ b c

end HighDimPolya

end
end

/-! ## Strict dissipation for the Fourier compression

The Fredholm argument uses strict negativity of the imaginary part
wherever the symbol is nonzero. This qualitative condition is verified
for the corrected primary symbol. The inverse estimates use weights.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
variable {X : Type*} [MeasurableSpace X]

lemma boundedMultiplier_imaginary_integral (μ : Measure X) (Q : Lp ℂ ⊤ μ) (v : Lp ℂ 2 μ) :
    Integrable (fun x => (Q x).im*‖v x‖^2) μ ∧
      (⟪v,boundedMultiplier μ Q v⟫_ℂ).im=∫ x,(Q x).im*‖v x‖^2 ∂μ := by
  let M := boundedMultiplier μ Q
  have he : (fun x => (⟪v x,M v x⟫_ℂ).im)=ᵐ[μ] fun x => (Q x).im*‖v x‖^2 := by
    filter_upwards [boundedMultiplier_coeFn μ Q v] with x hx
    rw [hx,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change (Q x*(‖v x‖:ℂ)^2).im=(Q x).im*‖v x‖^2
    simp only [← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_im,
      mul_zero,Complex.ofReal_re,zero_add]
  have hint : Integrable (fun x => (⟪v x,M v x⟫_ℂ).im) μ := by
    simpa only [RCLike.im_eq_complex_im] using
      (L2.integrable_inner (𝕜 := ℂ) v (M v)).im
  refine ⟨hint.congr he,?_⟩
  rw [L2.inner_def,← RCLike.im_eq_complex_im,
    ← integral_im (𝕜 := ℂ) (L2.integrable_inner v (M v))]
  exact integral_congr_ae he

lemma boundedMultiplier_im_nonpos (μ : Measure X) (Q : Lp ℂ ⊤ μ)
    (hsign : ∀ᵐ x ∂μ,Q x=0 ∨ (Q x).im<0) (v : Lp ℂ 2 μ) :
    (⟪v,boundedMultiplier μ Q v⟫_ℂ).im≤0 := by
  rw [(boundedMultiplier_imaginary_integral μ Q v).2]
  apply integral_nonpos_of_ae
  filter_upwards [hsign] with x hx
  apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  rcases hx with hx | hx
  · simp [hx]
  · exact hx.le

lemma boundedMultiplier_zero_of_im_eq_zero (μ : Measure X) (Q : Lp ℂ ⊤ μ)
    (hsign : ∀ᵐ x ∂μ,Q x=0 ∨ (Q x).im<0) (v : Lp ℂ 2 μ)
    (hzero : (⟪v,boundedMultiplier μ Q v⟫_ℂ).im=0) :
    boundedMultiplier μ Q v=0 := by
  have hi := boundedMultiplier_imaginary_integral μ Q v
  have hn : 0 ≤ᵐ[μ] fun x => -((Q x).im*‖v x‖^2) := by
    filter_upwards [hsign] with x hx
    apply neg_nonneg.mpr
    apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rcases hx with hx | hx
    · simp [hx]
    · exact hx.le
  have he : ∫ x,-((Q x).im*‖v x‖^2) ∂μ=0 := by
    rw [integral_neg,← hi.2,hzero,neg_zero]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hn hi.1.neg).mp he
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn μ Q v,hsign,hae,
    (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ))] with x hM hx he h0
  rw [hM,h0]
  rcases hx with hx | hx
  · rw [hx,zero_mul]
    rfl
  · have hn : ‖v x‖^2=0 := by
      change -((Q x).im*‖v x‖^2)=0 at he
      nlinarith [sq_nonneg ‖v x‖]
    have hv : v x=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    rw [hv,mul_zero]
    rfl

theorem domainMultiplierCompression_mem_resolventSet_of_strict_sign
    {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)]
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : MemLp (Q : Ambient d → ℂ) 2 (angularFrequencyMeasure d))
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (hsign : ∀ᵐ ξ ∂angularFrequencyMeasure d,Q ξ=0 ∨ (Q ξ).im<0)
    {z : ℂ} (hz : z≠0) (him : 0 ≤ z.im) :
    z ∈ resolventSet ℂ (domainMultiplierCompression hs Q) := by
  have hc := domainMultiplierCompression_isCompact hs Q hQ b
  apply (hc.hasEigenvalue_or_mem_resolventSet hz).resolve_left
  intro heig
  obtain ⟨v,hv⟩ := heig.exists_hasEigenvector
  let U := domainFourierIsometry hs
  let M := boundedMultiplier (angularFrequencyMeasure d) Q
  have he : domainMultiplierCompression hs Q v=z • v := hv.apply_eq_smul
  have hinner : (⟪U v,M (U v)⟫_ℂ).im=z.im*‖v‖^2 := by
    rw [← isometricCompression_inner U M v v]
    change (⟪v,domainMultiplierCompression hs Q v⟫_ℂ).im=_
    rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change (z*(‖v‖:ℂ)^2).im=z.im*‖v‖^2
    simp only [← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,mul_zero,zero_add]
  have hn := boundedMultiplier_im_nonpos _ Q hsign (U v)
  have hi : (⟪U v,M (U v)⟫_ℂ).im=0 :=
    le_antisymm hn (by rw [hinner]; exact mul_nonneg him (sq_nonneg _))
  have hm := boundedMultiplier_zero_of_im_eq_zero _ Q hsign (U v) hi
  have hzero : z • v=0 := by
    rw [← he]
    change adjoint U.toContinuousLinearMap (M (U v))=0
    rw [hm,map_zero]
  exact hv.2 ((smul_eq_zero.mp hzero).resolve_left hz)

end HighDimPolya

end
end
