/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Operators.Heat
import Mathlib.Tactic

/-! # Hilbert–Schmidt products and Fourier commutators -/

/-! ## Basis independence of traces of Hilbert–Schmidt products

The trace is the absolutely convergent diagonal series. A double
Parseval expansion proves independence of the Hilbert basis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal

variable {H G ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace H] [CompleteSpace G] in
lemma hs_summable_columns (T : H →L[ℂ] G) (b : HilbertBasis ι ℂ H)
    (hT : hilbertSchmidtEnergy T b < ⊤) : Summable (fun i => ‖T (b i)‖ ^ 2) := by
  have h := ENNReal.summable_toReal hT.ne
  simpa only [hilbertSchmidtEnergy, ENNReal.toReal_ofReal (sq_nonneg _)] using h

omit [CompleteSpace H] [CompleteSpace G] in
lemma hs_summable_diagonal (S T : H →L[ℂ] G) (b : HilbertBasis ι ℂ H)
    (hS : hilbertSchmidtEnergy S b < ⊤) (hT : hilbertSchmidtEnergy T b < ⊤) :
    Summable (fun i => ⟪S (b i), T (b i)⟫_ℂ) := by
  apply ((hs_summable_columns S b hS).add (hs_summable_columns T b hT)).of_norm_bounded
  intro i
  have hprod : 0 ≤ ‖S (b i)‖ * ‖T (b i)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbound : ‖S (b i)‖ * ‖T (b i)‖ ≤ ‖S (b i)‖ ^ 2 + ‖T (b i)‖ ^ 2 := by
    nlinarith only [sq_nonneg (‖S (b i)‖ - ‖T (b i)‖), hprod]
  exact (norm_inner_le_norm _ _).trans hbound

/-- The trace of `S†T`, computed from its actual diagonal series. -/
def hsProductTrace (S T : H →L[ℂ] G) (b : HilbertBasis ι ℂ H) : ℂ :=
  ∑' i, ⟪S (b i), T (b i)⟫_ℂ

omit [CompleteSpace H] [CompleteSpace G] in
lemma hs_summable_matrix_product (S T : H →L[ℂ] G) (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (hS : hilbertSchmidtEnergy S b < ⊤)
    (hT : hilbertSchmidtEnergy T b < ⊤) :
    Summable (fun z : ι × κ => ⟪S (b z.1), c z.2⟫_ℂ * ⟪c z.2, T (b z.1)⟫_ℂ) := by
  have hS' : Summable (fun z : ι × κ => ‖⟪c z.2, S (b z.1)⟫_ℂ‖ ^ 2) := by
    apply (ENNReal.summable_toReal (show (∑' z : ι × κ,
      ENNReal.ofReal (‖⟪c z.2, S (b z.1)⟫_ℂ‖ ^ 2)) ≠ ⊤ from by
        rw [show (∑' z : ι × κ, ENNReal.ofReal (‖⟪c z.2, S (b z.1)⟫_ℂ‖ ^ 2)) =
          ∑' i : ι, ∑' j : κ, ENNReal.ofReal (‖⟪c j, S (b i)⟫_ℂ‖ ^ 2) from
            tsum_prod (f := fun i j => ENNReal.ofReal (‖⟪c j, S (b i)⟫_ℂ‖ ^ 2))]
        simp_rw [tsum_ofReal_norm_sq_inner]
        exact hS.ne)).congr
    intro z
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have hT' : Summable (fun z : ι × κ => ‖⟪c z.2, T (b z.1)⟫_ℂ‖ ^ 2) := by
    apply (ENNReal.summable_toReal (show (∑' z : ι × κ,
      ENNReal.ofReal (‖⟪c z.2, T (b z.1)⟫_ℂ‖ ^ 2)) ≠ ⊤ from by
        rw [show (∑' z : ι × κ, ENNReal.ofReal (‖⟪c z.2, T (b z.1)⟫_ℂ‖ ^ 2)) =
          ∑' i : ι, ∑' j : κ, ENNReal.ofReal (‖⟪c j, T (b i)⟫_ℂ‖ ^ 2) from
            tsum_prod (f := fun i j => ENNReal.ofReal (‖⟪c j, T (b i)⟫_ℂ‖ ^ 2))]
        simp_rw [tsum_ofReal_norm_sq_inner]
        exact hT.ne)).congr
    intro z
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  apply (hS'.add hT').of_norm_bounded
  intro z
  rw [norm_mul, norm_inner_symm (S (b z.1)) (c z.2)]
  nlinarith only [sq_nonneg (‖⟪c z.2, S (b z.1)⟫_ℂ‖ - ‖⟪c z.2, T (b z.1)⟫_ℂ‖),
    mul_nonneg (norm_nonneg (⟪c z.2, S (b z.1)⟫_ℂ)) (norm_nonneg (⟪c z.2, T (b z.1)⟫_ℂ))]

/-- Cyclicity of the two Hilbert–Schmidt factors is an equality of actual
convergent series on the two Hilbert spaces. -/
lemma hsProductTrace_adjoint (S T : H →L[ℂ] G) (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (hS : hilbertSchmidtEnergy S b < ⊤)
    (hT : hilbertSchmidtEnergy T b < ⊤) :
    hsProductTrace S T b = hsProductTrace (adjoint T) (adjoint S) c := by
  have hs := hs_summable_matrix_product S T b c hS hT
  unfold hsProductTrace
  calc (∑' i, ⟪S (b i), T (b i)⟫_ℂ) =
        ∑' i, ∑' j, ⟪S (b i), c j⟫_ℂ * ⟪c j, T (b i)⟫_ℂ := by
          apply tsum_congr
          intro i
          exact (c.tsum_inner_mul_inner _ _).symm
       _ = ∑' j, ∑' i, ⟪S (b i), c j⟫_ℂ * ⟪c j, T (b i)⟫_ℂ := hs.tsum_comm.symm
       _ = ∑' j, ⟪adjoint T (c j), adjoint S (c j)⟫_ℂ := by
          apply tsum_congr
          intro j
          have hentry (i : ι) : ⟪S (b i), c j⟫_ℂ * ⟪c j, T (b i)⟫_ℂ =
              ⟪adjoint T (c j), b i⟫_ℂ * ⟪b i, adjoint S (c j)⟫_ℂ := by
            rw [adjoint_inner_left T, adjoint_inner_right S, mul_comm]
          simp_rw [hentry]
          exact b.tsum_inner_mul_inner _ _

lemma hsProductTrace_basis_independent {ι' : Type*} (S T : H →L[ℂ] G)
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H)
    (hS : hilbertSchmidtEnergy S b < ⊤) (hT : hilbertSchmidtEnergy T b < ⊤) :
    hsProductTrace S T b = hsProductTrace S T b' := by
  obtain ⟨κ, c, _⟩ := exists_hilbertBasis ℂ G
  have hS' : hilbertSchmidtEnergy S b' < ⊤ := by
    rwa [← hilbertSchmidtEnergy_basis_independent S b b']
  have hT' : hilbertSchmidtEnergy T b' < ⊤ := by
    rwa [← hilbertSchmidtEnergy_basis_independent T b b']
  exact (hsProductTrace_adjoint S T b c hS hT).trans (hsProductTrace_adjoint S T b' c hS' hT').symm

end HighDimPolya

end
end

/-! ## Trace formula for products of square-integrable kernel operators -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped InnerProductSpace ENNReal

variable {X H ι : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Countable ι]

omit [CompleteSpace H] in
/-- The trace of the product of two Hilbert-kernel evaluations is their
integrated kernel inner product. Both integrability and interchange are proved. -/
lemma l2KernelEvaluation_product_trace (μ : Measure X) (k l : X → H)
    (hk : MemLp k 2 μ) (hl : MemLp l 2 μ) (b : HilbertBasis ι ℂ H) :
    hsProductTrace (l2KernelEvaluation μ k hk) (l2KernelEvaluation μ l hl) b =
      ∫ x, ⟪l x, k x⟫_ℂ ∂μ := by
  let S := l2KernelEvaluation μ k hk
  let T := l2KernelEvaluation μ l hl
  let F (i : ι) (x : X) : ℂ := ⟪b i, k x⟫_ℂ * ⟪l x, b i⟫_ℂ
  have hF (i : ι) : Integrable (F i) μ := by
    refine (L2.integrable_inner (S (b i)) (T (b i))).congr ?_
    filter_upwards [l2KernelEvaluation_coeFn μ k hk (b i),
      l2KernelEvaluation_coeFn μ l hl (b i)] with x hS hT
    change ⟪S (b i) x, T (b i) x⟫_ℂ = F i x
    rw [hS, hT, RCLike.inner_apply', ← inner_conj_symm, Complex.conj_conj]
  have hcoeffS (i : ι) : (fun x => ‖S (b i) x‖ ^ 2) =ᵐ[μ] fun x => ‖⟪b i, k x⟫_ℂ‖ ^ 2 := by
    filter_upwards [l2KernelEvaluation_coeFn μ k hk (b i)] with x hx
    rw [hx, norm_inner_symm]
  have hcoeffT (i : ι) : (fun x => ‖T (b i) x‖ ^ 2) =ᵐ[μ] fun x => ‖⟪l x, b i⟫_ℂ‖ ^ 2 := by
    filter_upwards [l2KernelEvaluation_coeFn μ l hl (b i)] with x hx
    rw [hx]
  have hSi (i : ι) : Integrable (fun x => ‖⟪b i, k x⟫_ℂ‖ ^ 2) μ :=
    ((Lp.memLp (S (b i))).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).congr (hcoeffS i)
  have hTi (i : ι) : Integrable (fun x => ‖⟪l x, b i⟫_ℂ‖ ^ 2) μ :=
    ((Lp.memLp (T (b i))).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).congr (hcoeffT i)
  have hn (v : Lp ℂ 2 μ) : (∫ x, ‖v x‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    simp only [inner_self_eq_norm_sq]
  have hsum : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    have hS := l2KernelEvaluation_hilbertSchmidtEnergy_lt_top μ k hk b
    have hT := l2KernelEvaluation_hilbertSchmidtEnergy_lt_top μ l hl b
    apply ((hs_summable_columns S b hS).add (hs_summable_columns T b hT)).of_nonneg_of_le
      (fun i => integral_nonneg (fun _ => norm_nonneg _))
    intro i
    have hle := integral_mono ((hF i).norm) ((hSi i).add (hTi i)) (fun x => by
      dsimp only [F, Pi.add_apply]
      rw [norm_mul]
      have hprod : 0 ≤ ‖⟪b i, k x⟫_ℂ‖ * ‖⟪l x, b i⟫_ℂ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith only [sq_nonneg (‖⟪b i, k x⟫_ℂ‖ - ‖⟪l x, b i⟫_ℂ‖), hprod])
    dsimp only [Pi.add_apply] at hle
    rw [integral_add (hSi i) (hTi i), ← integral_congr_ae (hcoeffS i),
      ← integral_congr_ae (hcoeffT i), hn, hn] at hle
    exact hle
  have hterm (i : ι) : ⟪S (b i), T (b i)⟫_ℂ = ∫ x, F i x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [l2KernelEvaluation_coeFn μ k hk (b i),
      l2KernelEvaluation_coeFn μ l hl (b i)] with x hS hT
    change ⟪S (b i) x, T (b i) x⟫_ℂ = F i x
    rw [hS, hT, RCLike.inner_apply', ← inner_conj_symm, Complex.conj_conj]
  change (∑' i, ⟪S (b i), T (b i)⟫_ℂ) = _
  simp_rw [hterm]
  rw [integral_tsum_of_summable_integral_norm hF hsum]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [F]
  simp_rw [mul_comm]
  exact b.tsum_inner_mul_inner (l x) (k x)

end HighDimPolya

end
end

/-! ## Compactness of operators of finite Hilbert–Schmidt energy -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace lp ENNReal

variable {𝕜 H G ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

omit [NormedSpace 𝕜 G] [CompleteSpace G] in
lemma columnSeries_summable_norm (b : HilbertBasis ι 𝕜 H) (f : ℓ²(ι, G)) (u : H) :
    Summable (fun i => ‖⟪b i, u⟫_𝕜‖ * ‖f i‖) := by
  simpa [lp.toNorm, b.repr_apply_apply] using lp.summable_mul (p := 2) (q := 2)
    (by simpa using Real.HolderConjugate.two_two) (lp.toNorm (b.repr u)) (lp.toNorm f)

omit [CompleteSpace G] in
lemma columnSeries_bound (b : HilbertBasis ι 𝕜 H) (f : ℓ²(ι, G)) (u : H) :
    ‖∑' i, ⟪b i, u⟫_𝕜 • f i‖ ≤ ‖f‖ * ‖u‖ := by
  refine (norm_tsum_le_tsum_norm (by simpa only [norm_smul] using columnSeries_summable_norm b f u)).trans ?_
  have h := lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
    (by simpa using Real.HolderConjugate.two_two) (lp.toNorm (b.repr u)) (lp.toNorm f)
  rw [lp.norm_toNorm, lp.norm_toNorm, b.repr.norm_map] at h
  simpa [lp.toNorm, b.repr_apply_apply, norm_smul, mul_comm] using h

lemma columnSeries_summable (b : HilbertBasis ι 𝕜 H) (f : ℓ²(ι, G)) (u : H) :
    Summable (fun i => ⟪b i, u⟫_𝕜 • f i) :=
  .of_norm (by simpa only [norm_smul] using columnSeries_summable_norm b f u)

/-- The continuous operator represented by a square-summable column family. -/
def columnOperator (b : HilbertBasis ι 𝕜 H) : ℓ²(ι, G) →L[𝕜] H →L[𝕜] G :=
  LinearMap.mkContinuous₂
    { toFun f :=
        { toFun u := ∑' i, ⟪b i, u⟫_𝕜 • f i
          map_add' u v := by
            simp only [inner_add_right, add_smul]
            exact (columnSeries_summable b f u).tsum_add (columnSeries_summable b f v)
          map_smul' c u := by
            simp only [inner_smul_right, mul_smul, RingHom.id_apply]
            exact tsum_const_smul'' c }
      map_add' f g := by
        ext u
        simp only [FunLike.coe_add, Pi.add_apply, smul_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        exact (columnSeries_summable b f u).tsum_add (columnSeries_summable b g u)
      map_smul' c f := by
        ext u
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_comm _ c, LinearMap.smul_apply,
          LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
        exact tsum_const_smul'' c }
    1 (fun f u => by rw [one_mul]; exact columnSeries_bound b f u)

lemma columnOperator_apply (b : HilbertBasis ι 𝕜 H) (f : ℓ²(ι, G)) (u : H) :
    columnOperator b f u = ∑' i, ⟪b i, u⟫_𝕜 • f i := rfl

lemma columnOperator_single (b : HilbertBasis ι 𝕜 H) [DecidableEq ι] (i : ι) (v : G) :
    columnOperator b (lp.single 2 i v) = (innerSL 𝕜 (b i)).smulRight v := by
  ext u
  rw [columnOperator_apply, tsum_eq_single i (fun j hj => by simp [Pi.single_eq_of_ne hj])]
  simp

lemma columnOperator_compact (b : HilbertBasis ι 𝕜 H) (f : ℓ²(ι, G)) :
    IsCompactOperator (columnOperator b f) := by
  classical
  have hs := (lp.hasSum_single ENNReal.ofNat_ne_top f).mapL (columnOperator b)
  refine isCompactOperator_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
  refine (compactOperator (RingHom.id 𝕜) H G).sum_mem fun i _ => ?_
  rw [columnOperator_single]
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL 𝕜 (b i))).clm_comp
    ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (f i))

/-- Every finite-energy Hilbert–Schmidt operator is compact on its actual spaces. -/
lemma isCompactOperator_of_hilbertSchmidtEnergy_lt_top
    {G' : Type*} [NormedAddCommGroup G'] [InnerProductSpace 𝕜 G'] [CompleteSpace G']
    (T : H →L[𝕜] G') (b : HilbertBasis ι 𝕜 H)
    (hT : hilbertSchmidtEnergy T b < ⊤) : IsCompactOperator T := by
  have hc : Summable (fun i => ‖T (b i)‖ ^ 2) := by
    have h := ENNReal.summable_toReal hT.ne
    simpa only [hilbertSchmidtEnergy, ENNReal.toReal_ofReal (sq_nonneg _)] using h
  have hm : Memℓp (fun i => T (b i)) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using hc
  let f : ℓ²(ι, G') := ⟨fun i => T (b i), hm⟩
  have he : columnOperator b f = T := by
    ext u
    rw [columnOperator_apply]
    have hf (i : ι) : f i = T (b i) := rfl
    simp only [hf]
    simpa only [b.repr_apply_apply, map_smul] using ((b.hasSum_repr u).mapL T).tsum_eq
  rw [← he]
  exact columnOperator_compact b f

end HighDimPolya

end
end

/-! ## Ideal laws for Hilbert–Schmidt energy -/

public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal

variable {𝕜 H G F ι κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

omit [CompleteSpace H] [CompleteSpace G] in
lemma hilbertSchmidtEnergy_smul (T : H →L[𝕜] G) (b : HilbertBasis ι 𝕜 H) (c : 𝕜) :
    hilbertSchmidtEnergy (c • T) b = ENNReal.ofReal (‖c‖ ^ 2) * hilbertSchmidtEnergy T b := by
  unfold hilbertSchmidtEnergy
  simp only [smul_apply, norm_smul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.tsum_mul_left

omit [CompleteSpace H] [CompleteSpace G] in
lemma hilbertSchmidtEnergy_add_le (S T : H →L[𝕜] G) (b : HilbertBasis ι 𝕜 H) :
    hilbertSchmidtEnergy (S+T) b ≤ 2 * (hilbertSchmidtEnergy S b + hilbertSchmidtEnergy T b) := by
  unfold hilbertSchmidtEnergy
  rw [mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  apply tsum_le_tsum
  intro i
  change ENNReal.ofReal (‖(S+T) (b i)‖ ^ 2) ≤
    2 * ENNReal.ofReal (‖S (b i)‖ ^ 2) + 2 * ENNReal.ofReal (‖T (b i)‖ ^ 2)
  rw [add_apply]
  have hnorm := norm_add_le (S (b i)) (T (b i))
  have hsq : ‖S (b i) + T (b i)‖ ^ 2 ≤ 2 * ‖S (b i)‖ ^ 2 + 2 * ‖T (b i)‖ ^ 2 := by
    nlinarith only [hnorm, norm_nonneg (S (b i)+T (b i)), norm_nonneg (S (b i)),
      norm_nonneg (T (b i)), sq_nonneg (‖S (b i)‖ - ‖T (b i)‖)]
  have h := ENNReal.ofReal_le_ofReal hsq
  rw [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * ‖S (b i)‖ ^ 2)
    (by positivity : 0 ≤ 2 * ‖T (b i)‖ ^ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at h
  exact h

omit [CompleteSpace H] [CompleteSpace G] [CompleteSpace F] in
lemma hilbertSchmidtEnergy_comp_left (A : G →L[𝕜] F) (T : H →L[𝕜] G) (b : HilbertBasis ι 𝕜 H) :
    hilbertSchmidtEnergy (A.comp T) b ≤ ENNReal.ofReal (‖A‖ ^ 2) * hilbertSchmidtEnergy T b := by
  unfold hilbertSchmidtEnergy
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro i
  change ENNReal.ofReal (‖A (T (b i))‖ ^ 2) ≤ ENNReal.ofReal (‖A‖ ^ 2) * ENNReal.ofReal (‖T (b i)‖ ^ 2)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

lemma hilbertSchmidtEnergy_comp_right (T : G →L[𝕜] F) (B : H →L[𝕜] G)
    (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis κ 𝕜 G) :
    hilbertSchmidtEnergy (T.comp B) b ≤ hilbertSchmidtEnergy T c * ENNReal.ofReal (‖B‖ ^ 2) := by
  obtain ⟨ν, e, _⟩ := exists_hilbertBasis 𝕜 F
  rw [← hilbertSchmidtEnergy_adjoint _ b e, adjoint_comp]
  have h := hilbertSchmidtEnergy_comp_left (adjoint B) (adjoint T) e
  rw [hilbertSchmidtEnergy_adjoint T c e, LinearIsometryEquiv.norm_map adjoint] at h
  exact h.trans_eq (mul_comm _ _)

/-- Extending by the adjoint of an isometric inclusion preserves the energy
exactly; the extra orthogonal directions contribute zero. -/
lemma hilbertSchmidtEnergy_comp_isometry_adjoint (T : H →L[𝕜] F) (U : H →ₗᵢ[𝕜] G)
    (b : HilbertBasis ι 𝕜 H) (c : HilbertBasis κ 𝕜 G) :
    hilbertSchmidtEnergy (T.comp (adjoint U.toContinuousLinearMap)) c = hilbertSchmidtEnergy T b := by
  obtain ⟨ν, e, _⟩ := exists_hilbertBasis 𝕜 F
  rw [← hilbertSchmidtEnergy_adjoint _ c e, adjoint_comp, adjoint_adjoint]
  change hilbertSchmidtEnergy (U.toContinuousLinearMap.comp (adjoint T)) e = hilbertSchmidtEnergy T b
  have he : hilbertSchmidtEnergy (U.toContinuousLinearMap.comp (adjoint T)) e =
      hilbertSchmidtEnergy (adjoint T) e := by
    unfold hilbertSchmidtEnergy
    apply tsum_congr
    intro i
    change ENNReal.ofReal (‖U (adjoint T (e i))‖ ^ 2) = _
    rw [LinearIsometry.norm_map]
  rw [he]
  exact hilbertSchmidtEnergy_adjoint T b e

end HighDimPolya

end
end

/-! ## Exact Hilbert–Schmidt energy of a multiplier times the domain Fourier inclusion -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal

lemma weightedPlaneWave_memLp {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (h : Lp ℂ 2 (angularFrequencyMeasure d)) :
    MemLp (fun ξ => conj (h ξ) • planeWaveVector Ω ξ) 2 (angularFrequencyMeasure d) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h)).smul (continuous_planeWaveVector Ω).aestronglyMeasurable)).2
  have he (ξ : Ambient d) : ‖conj (h ξ) • planeWaveVector Ω ξ‖ ^ 2 =
      realVolume Ω * ‖h ξ‖ ^ 2 := by
    rw [norm_smul, Complex.norm_conj, mul_pow, planeWaveVector_real_sq_norm, mul_comm]
  change Integrable (fun ξ => ‖conj (h ξ) • planeWaveVector Ω ξ‖ ^ 2) (angularFrequencyMeasure d)
  simp_rw [he]
  exact ((Lp.memLp h).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _

/-- Square-integrable multiplier on the Fourier image of domain `L²`. -/
def weightedDomainFourier {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (h : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ComplexDomainL2 Ω →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  l2KernelEvaluation _ (fun ξ => conj (h ξ) • planeWaveVector Ω ξ) (weightedPlaneWave_memLp Ω h)

lemma weightedDomainFourier_coeFn {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (h : Lp ℂ 2 (angularFrequencyMeasure d))
    (u : ComplexDomainL2 Ω) :
    (weightedDomainFourier Ω h u : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => h ξ * ⟪planeWaveVector Ω ξ, u⟫_ℂ := by
  refine (l2KernelEvaluation_coeFn _ (fun ξ => conj (h ξ) • planeWaveVector Ω ξ)
    (weightedPlaneWave_memLp Ω h) u).mono fun ξ hx => ?_
  change weightedDomainFourier Ω h u ξ = h ξ * ⟪planeWaveVector Ω ξ, u⟫_ℂ
  change weightedDomainFourier Ω h u ξ = ⟪conj (h ξ) • planeWaveVector Ω ξ, u⟫_ℂ at hx
  rw [hx, inner_smul_left, Complex.conj_conj]

/-- Exact energy `V∫|h|²` of the real multiplier-inclusion operator. -/
lemma weightedDomainFourier_energy {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (h : Lp ℂ 2 (angularFrequencyMeasure d))
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    hilbertSchmidtEnergy (weightedDomainFourier Ω h) b = volume Ω * ENNReal.ofReal (‖h‖ ^ 2) := by
  rw [weightedDomainFourier, l2KernelEvaluation_hilbertSchmidtEnergy]
  simp_rw [norm_smul, Complex.norm_conj, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), planeWaveVector_sq_norm]
  rw [lintegral_mul_const', ← ofReal_sq_norm_L2, mul_comm]
  exact (show volume Ω < ⊤ from by simpa using measure_lt_top (volume.restrict Ω) Set.univ).ne

/-- Agreement with bounded multiplication when the two representatives coincide a.e. -/
lemma weightedDomainFourier_eq_bounded {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (h : Lp ℂ 2 (angularFrequencyMeasure d))
    (hb : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hh : (h : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] hb) :
    weightedDomainFourier Ω h = (boundedMultiplier (angularFrequencyMeasure d) hb).comp
      (domainFourierIsometry hs).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [weightedDomainFourier_coeFn Ω h u,
    angularFourierL2_zeroExtend_coeFn hs u,
    boundedMultiplier_coeFn (angularFrequencyMeasure d) hb (domainFourierIsometry hs u), hh]
    with ξ hw hU hM he
  change weightedDomainFourier Ω h u ξ = boundedMultiplier (angularFrequencyMeasure d) hb (domainFourierIsometry hs u) ξ
  change domainFourierIsometry hs u ξ = ⟪planeWaveVector Ω ξ, u⟫_ℂ at hU
  rw [hw, hM, he, hU]

/-- The multiplier-projection operator on full frequency `L²`. -/
def weightedFourierProjection {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (h : Lp ℂ 2 (angularFrequencyMeasure d)) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (weightedDomainFourier Ω h).comp (adjoint (domainFourierIsometry hs).toContinuousLinearMap)

lemma weightedFourierProjection_energy {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (h : Lp ℂ 2 (angularFrequencyMeasure d))
    {ι κ : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (weightedFourierProjection hs h) c =
      volume Ω * ENNReal.ofReal (‖h‖ ^ 2) := by
  rw [weightedFourierProjection, hilbertSchmidtEnergy_comp_isometry_adjoint _ (domainFourierIsometry hs) b c,
    weightedDomainFourier_energy]

lemma weightedFourierProjection_eq_bounded {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (h : Lp ℂ 2 (angularFrequencyMeasure d))
    (hb : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hh : (h : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] hb) :
    weightedFourierProjection hs h = (boundedMultiplier (angularFrequencyMeasure d) hb).comp
      (domainFourierProjection hs) := by
  rw [weightedFourierProjection, weightedDomainFourier_eq_bounded hs h hb hh, domainFourierProjection, comp_assoc]

/-- The commutator with a bounded square-integrable multiplier. -/
def fourierMultiplierCommutator {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (domainFourierProjection hs).comp (boundedMultiplier (angularFrequencyMeasure d) h) -
    (boundedMultiplier (angularFrequencyMeasure d) h).comp (domainFourierProjection hs)

lemma fourierMultiplierCommutator_eq_adjoint_sub {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ 2 (angularFrequencyMeasure d)) (hb : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hh : (h : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] hb)
    (hr : (star hb : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] hb) :
    fourierMultiplierCommutator hs hb = adjoint (weightedFourierProjection hs h) -
      weightedFourierProjection hs h := by
  have hM := (isSelfAdjoint_iff').mp (boundedMultiplier_isSelfAdjoint_of_real _ hb hr)
  have hP := (isSelfAdjoint_iff').mp (domainFourierProjection_isSelfAdjoint hs)
  rw [weightedFourierProjection_eq_bounded hs h hb hh, adjoint_comp, hM, hP]
  rfl

/-- Finiteness of the real commutator energy follows from actual multiplier
factorization, not from a commutator estimate supplied as a hypothesis. -/
lemma fourierMultiplierCommutator_energy_le {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ 2 (angularFrequencyMeasure d)) (hb : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hh : (h : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] hb)
    (hr : (star hb : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] hb)
    {ι κ : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs hb) c ≤
      4 * (volume Ω * ENNReal.ofReal (‖h‖ ^ 2)) := by
  rw [fourierMultiplierCommutator_eq_adjoint_sub hs h hb hh hr, sub_eq_add_neg]
  have hle := hilbertSchmidtEnergy_add_le (adjoint (weightedFourierProjection hs h))
    (-weightedFourierProjection hs h) c
  rw [hilbertSchmidtEnergy_adjoint _ c c, ← neg_one_smul ℂ (weightedFourierProjection hs h),
    hilbertSchmidtEnergy_smul, norm_neg, norm_one, one_pow, ENNReal.ofReal_one, one_mul,
    weightedFourierProjection_energy hs h b c, neg_one_smul] at hle
  convert hle using 1; ring

end HighDimPolya

end
end

/-! ## Fourier commutator kernel on integrable inputs -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ComplexConjugate

/-- The exact Fourier projection kernel is uniformly bounded by domain volume. -/
lemma domainFourierIndicator_norm_le {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (ξ : Ambient d) :
    ‖domainFourierIndicator Ω ξ‖ ≤ realVolume Ω := by
  rw [domainFourierIndicator]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [Complex.norm_conj, planeWave_norm, integral_const, smul_eq_mul, mul_one]
  simp only [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, realVolume, domainVolume]

lemma integrable_projectionKernel_mul {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω)
    (v : Lp ℂ 2 (angularFrequencyMeasure d))
    (hi : Integrable (v : Ambient d → ℂ) (angularFrequencyMeasure d)) (ξ : Ambient d) :
    Integrable (fun η => domainFourierIndicator Ω (ξ-η) * v η) (angularFrequencyMeasure d) := by
  have hf : volume Ω < ⊤ := by simpa using measure_lt_top (volume.restrict Ω) univ
  refine hi.bdd_mul (domainFourierIndicator_continuous hs hf |>.comp (continuous_const.sub continuous_id)
    |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun η => domainFourierIndicator_norm_le Ω (ξ-η))

/-- The commutator acts by the difference kernel
`(h(η)-h(ξ))χ̂(ξ-η)`, with no formal or abstract substitute operator. -/
lemma fourierMultiplierCommutator_coeFn {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) (v : Lp ℂ 2 (angularFrequencyMeasure d))
    (hi : Integrable (v : Ambient d → ℂ) (angularFrequencyMeasure d)) :
    (fourierMultiplierCommutator hs h v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ∫ η, (h η-h ξ) * domainFourierIndicator Ω (ξ-η) * v η ∂angularFrequencyMeasure d := by
  let M := boundedMultiplier (angularFrequencyMeasure d) h
  let P := domainFourierProjection hs
  have hMv : Integrable (M v : Ambient d → ℂ) (angularFrequencyMeasure d) := by
    refine (hi.mul_of_top_right (Lp.memLp h)).congr ?_
    exact (boundedMultiplier_coeFn _ h v).symm
  have hf : volume Ω < ⊤ := by simpa using measure_lt_top (volume.restrict Ω) univ
  have hkernel (ξ : Ambient d) : Integrable (fun η => domainFourierIndicator Ω (ξ-η) * (h η * v η))
      (angularFrequencyMeasure d) := by
    refine (hi.mul_of_top_right (Lp.memLp h)).bdd_mul
      ((domainFourierIndicator_continuous hs hf).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => domainFourierIndicator_norm_le Ω (ξ-η))
  have hinner (ξ : Ambient d) : (∫ η, domainFourierIndicator Ω (ξ-η) * M v η ∂angularFrequencyMeasure d) =
      ∫ η, domainFourierIndicator Ω (ξ-η) * (h η * v η) ∂angularFrequencyMeasure d := by
    apply integral_congr_ae
    filter_upwards [boundedMultiplier_coeFn _ h v] with η hη
    rw [hη]
  filter_upwards [Lp.coeFn_sub (P (M v)) (M (P v)),
    domainFourierProjection_coeFn hs (M v) hMv,
    domainFourierProjection_coeFn hs v hi, boundedMultiplier_coeFn _ h (P v)]
    with ξ hsub hPM hP hMP
  change (P (M v) - M (P v)) ξ = _
  rw [hsub, Pi.sub_apply, hPM, hMP, hP, hinner]
  rw [← integral_const_mul, ← integral_sub (hkernel ξ)
    ((integrable_projectionKernel_mul Ω hs v hi ξ).const_mul (h ξ))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro η
  ring

/-- Hilbert-valued row of the commutator on full frequency L². -/
@[expose] def fourierCommutatorRow {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) (ξ : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  adjoint (boundedMultiplier _ h) (domainFourierIsometry hs (planeWaveVector Ω ξ)) -
    conj (h ξ) • domainFourierIsometry hs (planeWaveVector Ω ξ)

lemma fourierCommutatorRow_aestronglyMeasurable {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    AEStronglyMeasurable (fourierCommutatorRow hs h) (angularFrequencyMeasure d) := by
  have hc := (domainFourierIsometry hs).continuous.comp (continuous_planeWaveVector Ω)
  exact ((adjoint (boundedMultiplier _ h)).continuous.comp hc).aestronglyMeasurable.sub
    ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h)).smul
      hc.aestronglyMeasurable)

/-- The Hilbert row equation holds on every L² input, not just L¹∩L². -/
lemma fourierMultiplierCommutator_row_coeFn {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    (fourierMultiplierCommutator hs h v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ⟪fourierCommutatorRow hs h ξ, v⟫_ℂ := by
  let U := (domainFourierIsometry hs).toContinuousLinearMap
  let M := boundedMultiplier (angularFrequencyMeasure d) h
  let P := domainFourierProjection hs
  filter_upwards [Lp.coeFn_sub (P (M v)) (M (P v)),
    angularFourierL2_zeroExtend_coeFn hs (adjoint U (M v)),
    angularFourierL2_zeroExtend_coeFn hs (adjoint U v),
    boundedMultiplier_coeFn _ h (P v)] with ξ hsub hPM hP hMP
  change (P (M v) - M (P v)) ξ = _
  change P (M v) ξ = ⟪planeWaveVector Ω ξ, adjoint U (M v)⟫_ℂ at hPM
  change P v ξ = ⟪planeWaveVector Ω ξ, adjoint U v⟫_ℂ at hP
  rw [hsub, Pi.sub_apply, hPM, hMP, hP]
  simp only [fourierCommutatorRow, inner_sub_left, inner_smul_left, Complex.conj_conj]
  rw [adjoint_inner_left]
  change ⟪planeWaveVector Ω ξ, adjoint U (M v)⟫_ℂ - h ξ *
    ⟪planeWaveVector Ω ξ, adjoint U v⟫_ℂ =
    ⟪U (planeWaveVector Ω ξ), M v⟫_ℂ - h ξ * ⟪U (planeWaveVector Ω ξ), v⟫_ℂ
  rw [adjoint_inner_right, adjoint_inner_right]

/-- Exact energy identity for the commutator, via Parseval and Tonelli.
No finiteness or kernel identity is assumed. -/
lemma fourierMultiplierCommutator_energy_row {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) {κ : Type*} [Countable κ]
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs h) c =
      ∫⁻ ξ, ENNReal.ofReal (‖fourierCommutatorRow hs h ξ‖ ^ 2) ∂angularFrequencyMeasure d :=
  hilbertSchmidtEnergy_eq_lintegral_kernel _ _ c _
    (fourierCommutatorRow_aestronglyMeasurable hs h)
    (fourierMultiplierCommutator_row_coeFn hs h)

/-- The Hilbert row is the conjugate of the two-variable difference kernel. -/
lemma fourierCommutatorRow_coeFn {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) (ξ : Ambient d) :
    (fourierCommutatorRow hs h ξ : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun η => conj ((h η - h ξ) * domainFourierIndicator Ω (ξ-η)) := by
  let u := domainFourierIsometry hs (planeWaveVector Ω ξ)
  rw [fourierCommutatorRow, boundedMultiplier_adjoint]
  filter_upwards [Lp.coeFn_sub (boundedMultiplier _ (star h) u) (conj (h ξ) • u),
    boundedMultiplier_coeFn _ (star h) u, Lp.coeFn_star h, Lp.coeFn_smul (conj (h ξ)) u,
    angularFourierL2_zeroExtend_coeFn hs (planeWaveVector Ω ξ)] with η hsub hm hstar hsm hu
  change (boundedMultiplier _ (star h) u - conj (h ξ) • u) η = _
  change u η = ⟪planeWaveVector Ω η, planeWaveVector Ω ξ⟫_ℂ at hu
  rw [hsub, Pi.sub_apply, hm, hsm, hstar]
  change conj (h η) * u η - conj (h ξ) * u η = _
  rw [hu, ← inner_conj_symm, planeWaveVector_inner]
  simp only [map_mul, map_sub]
  ring

/-- Exact double-integral formula for the Fourier commutator, including
possibly infinite energy. Angular-frequency normalization is unchanged. -/
lemma fourierMultiplierCommutator_energy_kernel {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) {κ : Type*} [Countable κ]
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs h) c =
      ∫⁻ ξ, ∫⁻ η, ENNReal.ofReal
        (‖(h η - h ξ) * domainFourierIndicator Ω (ξ-η)‖ ^ 2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  rw [fourierMultiplierCommutator_energy_row]
  apply lintegral_congr
  intro ξ
  rw [ofReal_sq_norm_L2]
  apply lintegral_congr_ae
  filter_upwards [fourierCommutatorRow_coeFn hs h ξ] with η he
  rw [he, Complex.norm_conj]

end HighDimPolya

end
end

/-! ## Exact translation formula for Fourier commutator energy -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

instance angularFrequencyMeasure_isAddLeftInvariant (d : ℕ) :
    (angularFrequencyMeasure d).IsAddLeftInvariant := by
  unfold angularFrequencyMeasure
  infer_instance

instance angularFrequencyMeasure_isAddRightInvariant (d : ℕ) :
    (angularFrequencyMeasure d).IsAddRightInvariant := by
  unfold angularFrequencyMeasure
  infer_instance

instance angularFrequencyMeasure_sigmaFinite (d : ℕ) : SigmaFinite (angularFrequencyMeasure d) := by
  unfold angularFrequencyMeasure
  change SigmaFinite ((Real.toNNReal (((2 * Real.pi : ℝ) ^ d)⁻¹)) •
    (volume : Measure (Ambient d)))
  infer_instance

lemma domainFourierIndicator_norm_neg {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (v : Ambient d) :
    ‖domainFourierIndicator Ω (-v)‖ = ‖domainFourierIndicator Ω v‖ := by
  simpa only [planeWaveVector_inner, zero_sub, sub_zero] using
    norm_inner_symm (𝕜 := ℂ) (planeWaveVector Ω (0 : Ambient d)) (planeWaveVector Ω v)

/-- The commutator's squared Hilbert–Schmidt norm is a weighted
translation difference, with the manuscript's exact angular normalization. -/
lemma fourierMultiplierCommutator_energy_translation {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) {κ : Type*} [Countable κ]
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs h) c =
      ∫⁻ v, ENNReal.ofReal (‖domainFourierIndicator Ω v‖ ^ 2) *
        (∫⁻ ξ, ENNReal.ofReal (‖h (ξ+v) - h ξ‖ ^ 2) ∂angularFrequencyMeasure d)
        ∂angularFrequencyMeasure d := by
  rw [fourierMultiplierCommutator_energy_kernel]
  have hf : volume Ω < ⊤ := by simpa using measure_lt_top (volume.restrict Ω) univ
  have ht (ξ : Ambient d) :
      (∫⁻ η, ENNReal.ofReal (‖(h η-h ξ) * domainFourierIndicator Ω (ξ-η)‖ ^ 2)
        ∂angularFrequencyMeasure d) =
      ∫⁻ v, ENNReal.ofReal (‖h (ξ+v)-h ξ‖ ^ 2) *
        ENNReal.ofReal (‖domainFourierIndicator Ω v‖ ^ 2) ∂angularFrequencyMeasure d := by
    rw [← lintegral_add_left_eq_self (μ := angularFrequencyMeasure d) _ ξ]
    apply lintegral_congr
    intro v
    rw [show ξ-(ξ+v) = -v by abel, norm_mul, mul_pow, domainFourierIndicator_norm_neg,
      ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [ht]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro v
    rw [lintegral_mul_const', mul_comm]
    exact ENNReal.ofReal_ne_top
  · apply Measurable.aemeasurable
    exact (((Lp.stronglyMeasurable h).comp_measurable (measurable_fst.add measurable_snd)).sub
      ((Lp.stronglyMeasurable h).comp_measurable measurable_fst)).norm.measurable.pow_const 2
      |>.ennreal_ofReal.mul (((domainFourierIndicator_continuous hs hf).norm.pow 2).measurable.comp
        measurable_snd |>.ennreal_ofReal)

/-- Change of density for the manuscript's literal Fourier-intensity measure,
valid for arbitrary measurable nonnegative functions, including infinite integrals. -/
lemma lintegral_fourierIntensityMeasure {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (g : Ambient d → ℝ≥0∞) (hg : Measurable g) :
    volume Ω * (∫⁻ v, g v ∂fourierIntensityMeasure Ω) =
      ∫⁻ v, ENNReal.ofReal (‖domainFourierIndicator Ω v‖ ^ 2) * g v
        ∂angularFrequencyMeasure d := by
  have hV := realVolume_pos hp hf
  have hv : ENNReal.ofReal (realVolume Ω) = volume Ω := by
    rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf.ne]
  have hvInv : volume Ω * ENNReal.ofReal ((realVolume Ω)⁻¹) = 1 := by
    rw [← hv, ← ENNReal.ofReal_mul hV.le, mul_inv_cancel₀ hV.ne', ENNReal.ofReal_one]
  have hm : Measurable (fun v => ENNReal.ofReal ((realVolume Ω)⁻¹ * ‖domainFourierIndicator Ω v‖ ^ 2)) :=
    (measurable_const.mul ((domainFourierIndicator_continuous hs hf).measurable.norm.pow_const 2)).ennreal_ofReal
  rw [fourierIntensityMeasure, lintegral_withDensity_eq_lintegral_mul _ hm hg]
  simp only [Pi.mul_apply, ENNReal.ofReal_mul (inv_nonneg.mpr hV.le)]
  rw [← lintegral_const_mul' (μ := angularFrequencyMeasure d) (volume Ω)
    (fun v => ENNReal.ofReal ((realVolume Ω)⁻¹) * ENNReal.ofReal (‖domainFourierIndicator Ω v‖ ^ 2) * g v) hf.ne]
  apply lintegral_congr
  intro v
  rw [← mul_assoc, ← mul_assoc, hvInv, one_mul]

/-- Manuscript-normalized exact identity for the commutator: domain
volume times the probability average of squared translation differences. -/
lemma fourierMultiplierCommutator_energy_probability {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) {κ : Type*} [Countable κ]
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs h) c =
      volume Ω * (∫⁻ v, (∫⁻ ξ, ENNReal.ofReal (‖h (ξ+v)-h ξ‖ ^ 2)
        ∂angularFrequencyMeasure d) ∂fourierIntensityMeasure Ω) := by
  rw [fourierMultiplierCommutator_energy_translation]
  apply (lintegral_fourierIntensityMeasure hs hp hf _ _).symm
  have hm : Measurable (fun q : Ambient d × Ambient d =>
      ENNReal.ofReal (‖h (q.2+q.1)-h q.2‖ ^ 2)) :=
    ((((Lp.stronglyMeasurable h).comp_measurable (measurable_snd.add measurable_fst)).sub
      ((Lp.stronglyMeasurable h).comp_measurable measurable_snd)).norm.measurable.pow_const 2).ennreal_ofReal
  exact hm.lintegral_prod_right'

end HighDimPolya

end
end

/-!
## The pointwise summed-mask estimate

This is the algebraic estimate displayed in the manuscript's section
“Summation before averaging”. It applies in particular to matrices equipped
with the Hilbert--Schmidt norm. The integrated estimates use this bound before averaging over frames.
-/

@[expose] public section
namespace HighDimPolya

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- Squaring the triangle inequality with the factor two. -/
theorem norm_add_sq_le_two (x y : X) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have ht := norm_add_le x y
  have hp := sq_nonneg (‖x‖ - ‖y‖)
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x + y)]

/-- Choose the smaller endpoint in the mask-difference term. -/
theorem mask_difference_sq_le_left (a b : ℝ) (A B : X) :
    ‖a • A - b • B‖ ^ 2 ≤
      2 * b ^ 2 * ‖A - B‖ ^ 2 + 2 * (a - b) ^ 2 * ‖A‖ ^ 2 := by
  have hid : a • A - b • B = b • (A - B) + (a - b) • A := by
    simp only [smul_sub, sub_smul]
    abel
  rw [hid]
  have ht := norm_add_sq_le_two (b • (A - B)) ((a - b) • A)
  simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc] using ht

/-- The other endpoint expansion. -/
theorem mask_difference_sq_le_right (a b : ℝ) (A B : X) :
    ‖a • A - b • B‖ ^ 2 ≤
      2 * a ^ 2 * ‖A - B‖ ^ 2 + 2 * (a - b) ^ 2 * ‖B‖ ^ 2 := by
  have hid : a • A - b • B = a • (A - B) + (a - b) • B := by
    simp only [smul_sub, sub_smul]
    abel
  rw [hid]
  have ht := norm_add_sq_le_two (a • (A - B)) ((a - b) • B)
  simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc] using ht

/-- The finite summed estimate, with the endpoint norm product exactly as
printed, rather than a one-sided majorant. Use `a i = u_i(ξ)^2` and
`b i = u_i(η)^2` to obtain the manuscript's fourth-power mask bounds. -/
theorem summed_mask_difference {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (A B : X) (L : ℝ)
    (ha : ∑ i ∈ s, (a i) ^ 2 ≤ L) (hb : ∑ i ∈ s, (b i) ^ 2 ≤ L) :
    ∑ i ∈ s, ‖a i • A - b i • B‖ ^ 2 ≤
      2 * L * ‖A - B‖ ^ 2 +
        2 * ‖A‖ * ‖B‖ * ∑ i ∈ s, (a i - b i) ^ 2 := by
  by_cases hAB : ‖A‖ ≤ ‖B‖
  · have hs := Finset.sum_le_sum (fun i (_ : i ∈ s) =>
      mask_difference_sq_le_left (a i) (b i) A B)
    have he : ∑ i ∈ s,
        (2 * (b i) ^ 2 * ‖A - B‖ ^ 2 + 2 * (a i - b i) ^ 2 * ‖A‖ ^ 2) =
        2 * (∑ i ∈ s, (b i) ^ 2) * ‖A - B‖ ^ 2 +
          2 * ‖A‖ ^ 2 * (∑ i ∈ s, (a i - b i) ^ 2) := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [he] at hs
    have h1 := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖A - B‖)
    have h2 := mul_le_mul_of_nonneg_left hAB (norm_nonneg A)
    have h3 : 0 ≤ ∑ i ∈ s, (a i - b i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    nlinarith
  · have hBA : ‖B‖ ≤ ‖A‖ := (lt_of_not_ge hAB).le
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ s) =>
      mask_difference_sq_le_right (a i) (b i) A B)
    have he : ∑ i ∈ s,
        (2 * (a i) ^ 2 * ‖A - B‖ ^ 2 + 2 * (a i - b i) ^ 2 * ‖B‖ ^ 2) =
        2 * (∑ i ∈ s, (a i) ^ 2) * ‖A - B‖ ^ 2 +
          2 * ‖B‖ ^ 2 * (∑ i ∈ s, (a i - b i) ^ 2) := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [he] at hs
    have h1 := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖A - B‖)
    have h2 := mul_le_mul_of_nonneg_left hBA (norm_nonneg B)
    have h3 : 0 ≤ ∑ i ∈ s, (a i - b i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    nlinarith

end HighDimPolya

end

/-! ## Elementary Gaussian-loss comparison and L² translation bound

These are analytic ingredients of the scalar commutator argument, not a
claim that the dimension-uniform radial estimates or main theorem are proved.
-/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-- A uniform elementary comparison with the precise Gaussian loss in the
manuscript. The constant does not depend on dimension or domain. -/
lemma min_one_le_gaussianLoss {r : ℝ} (hr : 0 ≤ r) :
    min 1 r ≤ 5 * (1 - Real.exp (-r / 4)) := by
  have haux (s : ℝ) : (4+s) * Real.exp (-s/4) ≤ 4 := by
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s/4))
      (Real.exp_pos (-s/4)).le
    have hex : Real.exp (s/4) * Real.exp (-s/4) = 1 := by
      rw [← Real.exp_add, show s/4 + -s/4 = 0 by ring, Real.exp_zero]
    rw [hex] at he
    nlinarith only [he]
  have hnonneg : 0 ≤ 1 - Real.exp (-r/4) := by
    have he := Real.exp_le_one_iff.mpr (show -r/4 ≤ 0 by linarith)
    linarith only [he]
  by_cases hsmall : r ≤ 1
  · rw [min_eq_right hsmall]
    have hb := haux r
    have hm := mul_nonneg (sub_nonneg.mpr hsmall) hnonneg
    nlinarith only [hb, hm]
  · rw [min_eq_left (le_of_not_ge hsmall)]
    have he : Real.exp (-r/4) ≤ Real.exp (-(1:ℝ)/4) := by
      apply Real.exp_le_exp.mpr
      linarith only [le_of_not_ge hsmall]
    have hb := haux 1
    nlinarith only [he, hb]

/-- Actual L² translation differences satisfy the universal four-times norm
bound. This is the large-translation half of the manuscript argument. -/
lemma angular_translation_difference_le {d : ℕ}
    (h : Lp ℂ 2 (angularFrequencyMeasure d)) (v : Ambient d) :
    (∫⁻ ξ, ENNReal.ofReal (‖h (ξ+v) - h ξ‖ ^ 2) ∂angularFrequencyMeasure d) ≤
      4 * ENNReal.ofReal (‖h‖ ^ 2) := by
  have hm : Measurable (fun ξ => ENNReal.ofReal (‖h (ξ+v)‖ ^ 2)) :=
    (((Lp.stronglyMeasurable h).comp_measurable (measurable_id.add measurable_const)).norm.measurable.pow_const 2).ennreal_ofReal
  have hn : Measurable (fun ξ => ENNReal.ofReal (‖h ξ‖ ^ 2)) :=
    ((Lp.stronglyMeasurable h).norm.measurable.pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ ξ, 2 * ENNReal.ofReal (‖h (ξ+v)‖ ^ 2) +
        2 * ENNReal.ofReal (‖h ξ‖ ^ 2) ∂angularFrequencyMeasure d := by
      apply lintegral_mono
      intro ξ
      have hb := norm_add_sq_le_two (h (ξ+v)) (-h ξ)
      rw [norm_neg, ← sub_eq_add_neg] at hb
      have he := ENNReal.ofReal_le_ofReal hb
      rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (sq_nonneg _))
          (mul_nonneg (by norm_num) (sq_nonneg _)),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] at he
      exact he
    _ = 4 * ENNReal.ofReal (‖h‖ ^ 2) := by
      rw [lintegral_add_left (hm.const_mul 2), lintegral_const_mul 2 hm,
        lintegral_const_mul 2 hn,
        lintegral_add_right_eq_self (μ := angularFrequencyMeasure d)
          (fun ξ => ENNReal.ofReal (‖h ξ‖ ^ 2)) v, ← ofReal_sq_norm_L2]
      ring

end HighDimPolya

end
end
