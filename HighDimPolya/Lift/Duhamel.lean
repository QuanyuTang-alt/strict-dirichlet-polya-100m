/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Translation
public import HighDimPolya.Operators.Compression
import Mathlib.Tactic

/-! # Duhamel expansion for Schwartz tests -/

/-! ## Cauchy--Schwarz for the convergent HS trace -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal
variable {H G ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace H] [CompleteSpace G] in
lemma hilbertSchmidtEnergy_toReal_eq_tsum (T : H →L[ℂ] G) (b : HilbertBasis ι ℂ H)
    (hT : hilbertSchmidtEnergy T b < ⊤) :
    (hilbertSchmidtEnergy T b).toReal = ∑' i, ‖T (b i)‖^2 := by
  have hs := hs_summable_columns T b hT
  rw [hilbertSchmidtEnergy, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs,
    ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))]

omit [CompleteSpace H] [CompleteSpace G] in
/-- The trace bound follows from the column sequences in Hilbert l². -/
theorem hsProductTrace_norm_sq_le (S T : H →L[ℂ] G) (b : HilbertBasis ι ℂ H)
    (hS : hilbertSchmidtEnergy S b < ⊤) (hT : hilbertSchmidtEnergy T b < ⊤) :
    ‖hsProductTrace S T b‖^2 ≤
      (hilbertSchmidtEnergy S b).toReal * (hilbertSchmidtEnergy T b).toReal := by
  let x : lp (fun _ : ι => G) 2 := ⟨fun i => S (b i), memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs_summable_columns S b hS)⟩
  let y : lp (fun _ : ι => G) 2 := ⟨fun i => T (b i), memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs_summable_columns T b hT)⟩
  have hx : ‖x‖^2 = (hilbertSchmidtEnergy S b).toReal := by
    rw [hilbertSchmidtEnergy_toReal_eq_tsum S b hS]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, x, lp.coe_mk] using
      (lp.hasSum_norm (p := 2) (by norm_num) x).tsum_eq.symm
  have hy : ‖y‖^2 = (hilbertSchmidtEnergy T b).toReal := by
    rw [hilbertSchmidtEnergy_toReal_eq_tsum T b hT]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, y, lp.coe_mk] using
      (lp.hasSum_norm (p := 2) (by norm_num) y).tsum_eq.symm
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x y (𝕜 := ℂ)) 2
  rw [mul_pow, hx, hy] at h
  exact h

lemma hilbertSchmidt_pair_diagonal (K D : H →L[ℂ] H) (v : H) :
    ⟪v,K.comp D v⟫_ℂ = ⟪adjoint K v,D v⟫_ℂ := by
  rw [adjoint_inner_left]
  rfl

theorem hilbertSchmidt_pair_trace_norm_sq_le (K D : H →L[ℂ] H)
    (b : HilbertBasis ι ℂ H)
    (hK : hilbertSchmidtEnergy K b < ⊤) (hD : hilbertSchmidtEnergy D b < ⊤) :
    Summable (fun i => ⟪b i,K.comp D (b i)⟫_ℂ) ∧
    ‖(∑' i, ⟪b i,K.comp D (b i)⟫_ℂ)‖^2 ≤
      (hilbertSchmidtEnergy K b).toReal * (hilbertSchmidtEnergy D b).toReal := by
  have hKa : hilbertSchmidtEnergy (adjoint K) b < ⊤ := by
    rwa [hilbertSchmidtEnergy_adjoint K b b]
  constructor
  · simpa only [hilbertSchmidt_pair_diagonal] using
      hs_summable_diagonal (adjoint K) D b hKa hD
  · simpa only [hsProductTrace, ← hilbertSchmidt_pair_diagonal,
      hilbertSchmidtEnergy_adjoint K b b] using hsProductTrace_norm_sq_le (adjoint K) D b hKa hD

/-- Absolute diagonal Cauchy--Schwarz. This controls the series before
cancellation, as required for trace--integral interchange. -/
theorem hilbertSchmidt_pair_absolute_trace_sq_le (K D : H →L[ℂ] H)
    (b : HilbertBasis ι ℂ H)
    (hK : hilbertSchmidtEnergy K b < ⊤) (hD : hilbertSchmidtEnergy D b < ⊤) :
    Summable (fun i => ‖⟪b i,K.comp D (b i)⟫_ℂ‖) ∧
    (∑' i, ‖⟪b i,K.comp D (b i)⟫_ℂ‖)^2 ≤
      (hilbertSchmidtEnergy K b).toReal * (hilbertSchmidtEnergy D b).toReal := by
  let S := adjoint K
  have hS : hilbertSchmidtEnergy S b < ⊤ := by
    simpa only [S,hilbertSchmidtEnergy_adjoint K b b] using hK
  let x : lp (fun _ : ι => ℝ) 2 := ⟨fun i => ‖S (b i)‖, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_norm] using hs_summable_columns S b hS)⟩
  let y : lp (fun _ : ι => ℝ) 2 := ⟨fun i => ‖D (b i)‖, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_norm] using hs_summable_columns D b hD)⟩
  have hx : ‖x‖^2 = (hilbertSchmidtEnergy K b).toReal := by
    rw [← hilbertSchmidtEnergy_adjoint K b b,hilbertSchmidtEnergy_toReal_eq_tsum S b hS]
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_norm,x, lp.coe_mk] using
      (lp.hasSum_norm (p := 2) (by norm_num) x).tsum_eq.symm
  have hy : ‖y‖^2 = (hilbertSchmidtEnergy D b).toReal := by
    rw [hilbertSchmidtEnergy_toReal_eq_tsum D b hD]
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_norm,y, lp.coe_mk] using
      (lp.hasSum_norm (p := 2) (by norm_num) y).tsum_eq.symm
  have hs := (hilbertSchmidt_pair_trace_norm_sq_le K D b hK hD).1.norm
  have hxy : Summable (fun i => ‖S (b i)‖*‖D (b i)‖) := by
    have hh : Summable (fun i => ⟪x i,y i⟫_ℝ) := (lp.hasSum_inner x y (𝕜 := ℝ)).summable
    simpa only [Real.inner_apply,x,y, lp.coe_mk] using hh
  have hle : (∑' i, ‖⟪b i,K.comp D (b i)⟫_ℂ‖) ≤ ‖x‖*‖y‖ := by
    calc _ ≤ ∑' i, ‖S (b i)‖*‖D (b i)‖ :=
      hs.tsum_le_tsum (fun i => by
        rw [hilbertSchmidt_pair_diagonal]
        exact norm_inner_le_norm _ _) hxy
    _ = ⟪x,y⟫_ℝ := by simp only [lp.inner_eq_tsum,Real.inner_apply,x,y,lp.coe_mk]
    _ ≤ ‖x‖*‖y‖ := real_inner_le_norm _ _
  refine ⟨hs,?_⟩
  have hh := pow_le_pow_left₀ (tsum_nonneg (fun _ => norm_nonneg _)) hle 2
  rwa [mul_pow,hx,hy] at hh

theorem hilbertSchmidt_pair_real_trace_bound (K D : H →L[ℂ] H)
    (b : HilbertBasis ι ℂ H)
    (hK : hilbertSchmidtEnergy K b < ⊤) (hD : hilbertSchmidtEnergy D b < ⊤) :
    |∑' i, Complex.re ⟪b i,K.comp D (b i)⟫_ℂ| ≤
      Real.sqrt (hilbertSchmidtEnergy K b).toReal *
        Real.sqrt (hilbertSchmidtEnergy D b).toReal := by
  have ht := hilbertSchmidt_pair_trace_norm_sq_le K D b hK hD
  have hr : |∑' i, Complex.re ⟪b i,K.comp D (b i)⟫_ℂ| ≤
      ‖∑' i, ⟪b i,K.comp D (b i)⟫_ℂ‖ := by
    have he : (∑' i, Complex.re ⟪b i,K.comp D (b i)⟫_ℂ) =
        Complex.re (∑' i, ⟪b i,K.comp D (b i)⟫_ℂ) :=
      (ht.1.hasSum.mapL Complex.reCLM).tsum_eq
    rw [he]
    exact Complex.abs_re_le_norm _
  have hs : (Real.sqrt (hilbertSchmidtEnergy K b).toReal *
      Real.sqrt (hilbertSchmidtEnergy D b).toReal)^2 =
      (hilbertSchmidtEnergy K b).toReal * (hilbertSchmidtEnergy D b).toReal := by
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hn := mul_nonneg (Real.sqrt_nonneg (hilbertSchmidtEnergy K b).toReal)
    (Real.sqrt_nonneg (hilbertSchmidtEnergy D b).toReal)
  exact hr.trans (by nlinarith only [ht.2, hs, hn,
    (norm_nonneg (∑' i, ⟪b i,K.comp D (b i)⟫_ℂ))])

end HighDimPolya

end
end

/-! ## The weighted trace integrand in compressed Duhamel

The weighted off-diagonal factor is bounded by the commutators of D U
and D. The other factor is bounded by the commutator of G. These are
literal products of bounded operators with absolutely summable diagonals.
The analytic bounds in this abstract lemma are discharged for the actual
lifted symbols in `LiftedDuhamelTrace`.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma selfAdjoint_projection_norm_le (P : H →L[ℂ] H)
    (hP : IsSelfAdjoint P) (hPP : P*P=P) : ‖P‖ ≤ 1 := by
  have hh := hP.norm_mul_self
  rw [hPP] at hh
  nlinarith only [hh,norm_nonneg P]

lemma selfAdjoint_complement_norm_le (P : H →L[ℂ] H)
    (hP : IsSelfAdjoint P) (hPP : P*P=P) : ‖1-P‖ ≤ 1 := by
  apply selfAdjoint_projection_norm_le _ ((IsSelfAdjoint.one _).sub hP)
  noncomm_ring [hPP]

lemma unitary_norm_le (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    ‖U‖ ≤ 1 := by
  cases subsingleton_or_nontrivial (H →L[ℂ] H) with
  | inl h => have := h; simpa only [Subsingleton.elim U 0,norm_zero] using (zero_le_one : (0:ℝ) ≤ 1)
  | inr h => have := h; exact (CStarRing.norm_of_mem_unitary hU).le

lemma selfAdjoint_operatorEvolution_norm_le (G : H →L[ℂ] H)
    (hG : IsSelfAdjoint G) (v : ℝ) :
    ‖operatorEvolution (Complex.I • G) v‖ ≤ 1 := by
  let a : selfAdjoint (H →L[ℂ] H) := ⟨v • G,(IsSelfAdjoint.all v).smul hG⟩
  have he : operatorEvolution (Complex.I • G) v=(selfAdjoint.expUnitary a : H →L[ℂ] H) := by
    change NormedSpace.exp (v • (Complex.I • G))=NormedSpace.exp (Complex.I • (v • G))
    rw [smul_comm]
  rw [he]
  exact unitary_norm_le _ (selfAdjoint.expUnitary a).2

omit [CompleteSpace H] in
lemma hilbertSchmidtEnergy_mul_left_contraction {ι : Type*}
    (S T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (hS : ‖S‖ ≤ 1) :
    hilbertSchmidtEnergy (S*T) b ≤ hilbertSchmidtEnergy T b := by
  have hn : ENNReal.ofReal (‖S‖^2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hS,norm_nonneg S])
  exact (hilbertSchmidtEnergy_comp_left S T b).trans
    (by simpa only [one_mul] using mul_le_mul_left hn (hilbertSchmidtEnergy T b))

lemma hilbertSchmidtEnergy_mul_right_contraction {ι : Type*}
    (T S : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (hS : ‖S‖ ≤ 1) :
    hilbertSchmidtEnergy (T*S) b ≤ hilbertSchmidtEnergy T b := by
  have hn : ENNReal.ofReal (‖S‖^2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hS,norm_nonneg S])
  exact (hilbertSchmidtEnergy_comp_right T S b b).trans
    (by simpa only [mul_one] using mul_le_mul_right hn (hilbertSchmidtEnergy T b))

omit [CompleteSpace H] in
lemma hilbertSchmidtEnergy_neg_eq {ι : Type*}
    (T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) :
    hilbertSchmidtEnergy (-T) b=hilbertSchmidtEnergy T b := by
  unfold hilbertSchmidtEnergy
  simp only [neg_apply,norm_neg]

omit [CompleteSpace H] in
lemma hilbertSchmidtEnergy_sub_le {ι : Type*}
    (S T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) :
    hilbertSchmidtEnergy (S-T) b ≤ 2*(hilbertSchmidtEnergy S b+hilbertSchmidtEnergy T b) := by
  simpa only [sub_eq_add_neg,hilbertSchmidtEnergy_neg_eq] using hilbertSchmidtEnergy_add_le S (-T) b

def weightedDuhamelFactor (P D U : H →L[ℂ] H) : H →L[ℂ] H :=
  P*D*P*U*(1-P)

def ordinaryDuhamelFactor (P G V : H →L[ℂ] H) : H →L[ℂ] H :=
  (1-P)*G*P*V*P

omit [CompleteSpace H] in
lemma weightedDuhamelFactor_eq (P D U : H →L[ℂ] H) (hPP : P*P=P) :
    weightedDuhamelFactor P D U=
      (P*(D*U)-(D*U)*P)*(1-P)-(P*D-D*P)*(1-P)*U*(1-P) := by
  have hPa (Y : H →L[ℂ] H) : P*(P*Y)=P*Y := by rw [← mul_assoc,hPP]
  unfold weightedDuhamelFactor
  noncomm_ring [hPP,hPa]

omit [CompleteSpace H] in
lemma ordinaryDuhamelFactor_eq (P G V : H →L[ℂ] H) (hPP : P*P=P) :
    ordinaryDuhamelFactor P G V=-((1-P)*(P*G-G*P)*V*P) := by
  have hPa (Y : H →L[ℂ] H) : P*(P*Y)=P*Y := by rw [← mul_assoc,hPP]
  unfold ordinaryDuhamelFactor
  noncomm_ring [hPa]

lemma weightedDuhamelFactor_energy_le {ι : Type*}
    (P D U : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hU : ‖U‖ ≤ 1) (b : HilbertBasis ι ℂ H) :
    hilbertSchmidtEnergy (weightedDuhamelFactor P D U) b ≤
      2*(hilbertSchmidtEnergy (P*(D*U)-(D*U)*P) b+
        hilbertSchmidtEnergy (P*D-D*P) b) := by
  have hQ := selfAdjoint_complement_norm_le P hP hPP
  rw [weightedDuhamelFactor_eq P D U hPP]
  apply (hilbertSchmidtEnergy_sub_le _ _ b).trans
  gcongr
  · exact hilbertSchmidtEnergy_mul_right_contraction _ _ b hQ
  · exact (hilbertSchmidtEnergy_mul_right_contraction _ _ b hQ).trans
      ((hilbertSchmidtEnergy_mul_right_contraction _ _ b hU).trans
        (hilbertSchmidtEnergy_mul_right_contraction _ _ b hQ))

lemma ordinaryDuhamelFactor_energy_le {ι : Type*}
    (P G V : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hV : ‖V‖ ≤ 1) (b : HilbertBasis ι ℂ H) :
    hilbertSchmidtEnergy (ordinaryDuhamelFactor P G V) b ≤
      hilbertSchmidtEnergy (P*G-G*P) b := by
  rw [ordinaryDuhamelFactor_eq P G V hPP,hilbertSchmidtEnergy_neg_eq]
  exact (hilbertSchmidtEnergy_mul_right_contraction _ _ b (selfAdjoint_projection_norm_le P hP hPP)).trans
    ((hilbertSchmidtEnergy_mul_right_contraction _ _ b hV).trans
      (hilbertSchmidtEnergy_mul_left_contraction _ _ b (selfAdjoint_complement_norm_le P hP hPP)))

def weightedCompressionDuhamelIntegrand (P D G : H →L[ℂ] H) (h v : ℝ) : H →L[ℂ] H :=
  weightedDuhamelFactor P D (operatorEvolution (Complex.I • G) v)*
    ordinaryDuhamelFactor P G (operatorEvolution (Complex.I • (P*G*P)) (h-v))

lemma continuous_weightedCompressionDuhamelIntegrand (P D G : H →L[ℂ] H) (h : ℝ) :
    Continuous (weightedCompressionDuhamelIntegrand P D G h) := by
  unfold weightedCompressionDuhamelIntegrand weightedDuhamelFactor ordinaryDuhamelFactor
  exact ((continuous_const.mul (continuous_operatorEvolution (Complex.I • G))).mul
    continuous_const).mul ((continuous_const.mul
      ((continuous_operatorEvolution (Complex.I • (P*G*P))).comp
        (continuous_const.sub continuous_id))).mul continuous_const)

omit [CompleteSpace H] in
lemma compression_imaginary_generator (P G : H →L[ℂ] H) :
    P*(Complex.I • G)*P=Complex.I • (P*G*P) := by
  rw [mul_smul_comm,smul_mul_assoc]

set_option maxHeartbeats 800000 in
lemma weightedCompressionDuhamelIntegrand_eq (P D G : H →L[ℂ] H)
    (hPP : P*P=P) (h v : ℝ) :
    (P*D*P)*compressionDuhamelIntegrand P (Complex.I • G) h v=
      Complex.I • weightedCompressionDuhamelIntegrand P D G h v := by
  have hPa (Y : H →L[ℂ] H) : P*(P*Y)=P*Y := by rw [← mul_assoc,hPP]
  unfold compressionDuhamelIntegrand weightedCompressionDuhamelIntegrand
    weightedDuhamelFactor ordinaryDuhamelFactor
  rw [compression_imaginary_generator]
  simp only [mul_smul_comm,smul_mul_assoc]
  congr 1
  noncomm_ring [hPa,hPP]

set_option maxHeartbeats 800000 in
/-- The integral in the weighted exponential difference.
It is the same integrand bounded below by Hilbert--Schmidt products. -/
theorem weightedCompressionDuhamel_identity (P D G : H →L[ℂ] H)
    (hPP : P*P=P) (h : ℝ) :
    (P*D*P)*(P*operatorEvolution (Complex.I • G) h*P-
      P*operatorEvolution (Complex.I • (P*G*P)) h*P)=
      Complex.I • ∫ v in (0:ℝ)..h,weightedCompressionDuhamelIntegrand P D G h v := by
  rw [← compression_imaginary_generator,compressionDuhamel_identity P _ hPP h]
  have hint := (continuous_compressionDuhamelIntegrand P (Complex.I • G) h).intervalIntegrable
    (μ := volume) 0 h
  have hh := (ContinuousLinearMap.mul ℝ (H →L[ℂ] H) (P*D*P)).intervalIntegral_comp_comm hint
  change (∫ v in (0:ℝ)..h,(P*D*P)*compressionDuhamelIntegrand P (Complex.I • G) h v)=
    (P*D*P)*(∫ v in (0:ℝ)..h,compressionDuhamelIntegrand P (Complex.I • G) h v) at hh
  rw [← hh]
  simp_rw [weightedCompressionDuhamelIntegrand_eq P D G hPP]
  rw [intervalIntegral.integral_smul]

set_option maxHeartbeats 1000000 in
/-- An actual absolutely convergent complex trace. No unspecified trace
functional or assigned value replaces the diagonal series. -/
theorem weightedDuhamel_absolute_trace_integrand_bound {ι : Type*}
    (P D G : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hG : IsSelfAdjoint G) (h v : ℝ) (b : HilbertBasis ι ℂ H)
    (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hphase : hilbertSchmidtEnergy
      (P*(D*operatorEvolution (Complex.I • G) v)-(D*operatorEvolution (Complex.I • G) v)*P) b ≤
        ENNReal.ofReal A)
    (hD : hilbertSchmidtEnergy (P*D-D*P) b ≤ ENNReal.ofReal B)
    (hcomm : hilbertSchmidtEnergy (P*G-G*P) b ≤ ENNReal.ofReal C) :
    Summable (fun i => ‖⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖)^2 ≤
      2*(A+B)*C := by
  let U := operatorEvolution (Complex.I • G) v
  let V := operatorEvolution (Complex.I • (P*G*P)) (h-v)
  let S := weightedDuhamelFactor P D U
  let T := ordinaryDuhamelFactor P G V
  have hS : hilbertSchmidtEnergy S b ≤ ENNReal.ofReal (2*(A+B)) := by
    apply (weightedDuhamelFactor_energy_le P D U hP hPP
      (selfAdjoint_operatorEvolution_norm_le G hG v) b).trans
    have hh := mul_le_mul_right (add_le_add hphase hD) (2 : ℝ≥0∞)
    rw [← ENNReal.ofReal_add hA hB,← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] at hh
    simpa only [ENNReal.ofReal_ofNat,U] using hh
  have hT : hilbertSchmidtEnergy T b ≤ ENNReal.ofReal C :=
    (ordinaryDuhamelFactor_energy_le P G V hP hPP
      (selfAdjoint_operatorEvolution_norm_le (P*G*P) (hG.conjugate_self hP) (h-v)) b).trans hcomm
  have hSf := hS.trans_lt ENNReal.ofReal_lt_top
  have hTf := hT.trans_lt ENNReal.ofReal_lt_top
  have hSr : (hilbertSchmidtEnergy S b).toReal ≤ 2*(A+B) := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*(A+B))] at hh
  have hTr : (hilbertSchmidtEnergy T b).toReal ≤ C := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
    rwa [ENNReal.toReal_ofReal hC] at hh
  have ht := hilbertSchmidt_pair_absolute_trace_sq_le S T b hSf hTf
  refine ⟨ht.1,ht.2.trans ?_⟩
  exact mul_le_mul hSr hTr ENNReal.toReal_nonneg (by positivity)

/-- The trace-value estimate follows from the stronger absolute estimate. -/
theorem weightedDuhamel_trace_integrand_bound {ι : Type*}
    (P D G : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hG : IsSelfAdjoint G) (h v : ℝ) (b : HilbertBasis ι ℂ H)
    (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hphase : hilbertSchmidtEnergy
      (P*(D*operatorEvolution (Complex.I • G) v)-(D*operatorEvolution (Complex.I • G) v)*P) b ≤
        ENNReal.ofReal A)
    (hD : hilbertSchmidtEnergy (P*D-D*P) b ≤ ENNReal.ofReal B)
    (hcomm : hilbertSchmidtEnergy (P*G-G*P) b ≤ ENNReal.ofReal C) :
    Summable (fun i => ⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ) ∧
    ‖∑' i,⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖^2 ≤
      2*(A+B)*C := by
  have ht := weightedDuhamel_absolute_trace_integrand_bound
    P D G hP hPP hG h v b A B C hA hB hC hphase hD hcomm
  exact ⟨ht.1.of_norm, (pow_le_pow_left₀ (norm_nonneg _)
    (norm_tsum_le_tsum_norm ht.1) 2).trans ht.2⟩

end HighDimPolya

end
end

/-! ## The manuscript’s lifted Duhamel trace integrand

Both abstract commutator premises are discharged by the already proved
estimates for the symbols. The resulting squared trace bound has
one factor 1/K. Real Dirichlet modes are not used as multiplier modes.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped InnerProductSpace ENNReal BoundedContinuousFunction

lemma liftedInterpolationSymbol_norm_bound {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u : ℝ) (x : Ambient d) :
    ‖(liftedInterpolationSymbol E t R e r u x : ℂ)‖ ≤
      profile (t+E)+‖u‖*(profile (t+2*|E|)+profile t+|E|+profile (t+E)) := by
  have hD : ‖liftedReplacementSymbol E t R e r x‖ ≤
      profile (t+2*|E|)+profile t+|E|+profile (t+E) := by
    unfold liftedReplacementSymbol
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg (liftedTrialSymbol_pos E t R e r x).le,
      Real.norm_of_nonneg (profile_pos _).le]
    exact add_le_add (liftedTrialSymbol_bound E t R e r x)
      (strictMono_profile.monotone (by nlinarith only [sq_nonneg ‖x+r‖]))
  rw [Complex.norm_real]
  unfold liftedInterpolationSymbol
  refine (norm_add_le _ _).trans ?_
  rw [Real.norm_of_nonneg (profile_pos _).le,norm_mul]
  exact add_le_add (strictMono_profile.monotone (by nlinarith only [sq_nonneg ‖x+r‖]))
    (mul_le_mul_of_nonneg_left hD (norm_nonneg u))

def liftedInterpolationBounded {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u : ℝ) : Ambient d →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (liftedInterpolationSymbol E t R e r u x : ℂ),
      Complex.continuous_ofReal.comp (continuous_liftedInterpolationSymbol E t R e r u)⟩
    (2*(profile (t+E)+‖u‖*(profile (t+2*|E|)+profile t+|E|+profile (t+E))))
    (fun x y => by
      rw [dist_eq_norm]
      apply (norm_sub_le _ _).trans
      have hx := liftedInterpolationSymbol_norm_bound E t R e r u x
      have hy := liftedInterpolationSymbol_norm_bound E t R e r u y
      change ‖(liftedInterpolationSymbol E t R e r u x : ℂ)‖+
        ‖(liftedInterpolationSymbol E t R e r u y : ℂ)‖ ≤ _
      linarith only [hx,hy])

lemma liftedInterpolationMultiplier_isSelfAdjoint {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u : ℝ) :
    IsSelfAdjoint (boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop E t R e r u)) := by
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [liftedInterpolationSymbolTop_coeFn E t R e r u] with x hx
  change star (liftedInterpolationSymbolTop E t R e r u x)=liftedInterpolationSymbolTop E t R e r u x
  rw [hx]
  exact Complex.conj_ofReal _

set_option maxHeartbeats 800000 in
/-- The small-phase multiplier is literally D times exp(i beta G). -/
theorem liftedPhaseMultiplier_eq_exponential {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u β : ℝ) :
    boundedMultiplier (angularFrequencyMeasure d) (liftedPhaseSymbolTop E t R e r u β)=
      boundedMultiplier (angularFrequencyMeasure d) (liftedReplacementSymbolTop E t R e r)*
        operatorEvolution (Complex.I • boundedMultiplier (angularFrequencyMeasure d)
          (liftedInterpolationSymbolTop E t R e r u)) β := by
  let μ := angularFrequencyMeasure d
  let f := liftedInterpolationBounded E t R e r u
  let k := continuousSymbolClass μ (NormedSpace.exp (((β:ℂ)*Complex.I) • f))
  have hg : (liftedInterpolationSymbolTop E t R e r u : Ambient d → ℂ)=ᵐ[μ] f :=
    liftedInterpolationSymbolTop_coeFn E t R e r u
  have hk : (k : Ambient d → ℂ)=ᵐ[μ] fun x => Complex.exp ((β:ℂ)*Complex.I*f x) := by
    filter_upwards [continuousSymbolClass_coeFn μ (NormedSpace.exp (((β:ℂ)*Complex.I) • f))] with x hx
    rw [hx,continuousSymbol_exp_apply]
    rfl
  have hExp := boundedMultiplier_phase_exponential μ f
    (liftedInterpolationSymbolTop E t R e r u) k β hg hk
  rw [hExp]
  apply boundedMultiplier_comp_of_ae
  filter_upwards [liftedPhaseSymbolTop_coeFn E t R e r u β,
    liftedReplacementSymbolTop_coeFn E t R e r,hk] with x hp hD hq
  rw [hp,hD,hq]
  unfold liftedPhaseSymbol
  congr 2
  change ((β*liftedInterpolationSymbol E t R e r u x : ℝ):ℂ)*Complex.I=
    (β:ℂ)*Complex.I*(liftedInterpolationSymbol E t R e r u x : ℂ)
  push_cast
  ring

/-- The weighted exponential difference, on the Fourier image
of the domain, is the Bochner integral of the bounded trace integrand. -/
theorem liftedDuhamel_identity {d K : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) (u h : ℝ) :
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure d) (liftedReplacementSymbolTop E t R e r)
    let G := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r u)
    (P*D*P)*(P*operatorEvolution (Complex.I • G) h*P-
      P*operatorEvolution (Complex.I • (P*G*P)) h*P)=
      Complex.I • ∫ v in (0:ℝ)..h,weightedCompressionDuhamelIntegrand P D G h v := by
  dsimp only
  exact weightedCompressionDuhamel_identity _ _ _ (domainFourierProjection_idempotent hs) h

def liftedDuhamelTraceConstant (t : ℝ) : ℝ :=
  10*(liftedPhaseTranslationConstant t 1+liftedReplacementTranslationConstant t)*
    liftedInterpolationTranslationConstant t

lemma liftedDuhamelTraceConstant_nonneg (t : ℝ) : 0 ≤ liftedDuhamelTraceConstant t := by
  unfold liftedDuhamelTraceConstant
  exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg
    (liftedPhaseTranslationConstant_nonneg t 1) (liftedReplacementTranslationConstant_nonneg t)))
      (liftedInterpolationTranslationConstant_nonneg t)

set_option maxHeartbeats 1500000 in
/-- Squared norm bound for the Duhamel trace integrand, giving a
factor of K^(-1/2) uniformly in the Fourier and evolution parameters. -/
theorem liftedDuhamel_absolute_trace_integrand_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u h v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K)))) :
    let E : ℝ := ((n+K:ℕ):ℝ)/2
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
    let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
    Summable (fun i => ‖⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖)^2 ≤
      liftedDuhamelTraceConstant t*(1+|v|)^2/(K:ℝ)*(weylTerm Ω E*heatDeficit Ω E)^2 := by
  dsimp only
  let E : ℝ := ((n+K:ℕ):ℝ)/2
  let P := domainFourierProjection hs
  let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
  let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
  let Wα := weylTerm Ω E*heatDeficit Ω E
  have hdim0 : 0 < n+K := by omega
  have hα : 0 ≤ heatDeficit Ω E :=
    (heatDeficit_bounds hdim0 hs hp hf
      (half_pos (show (0:ℝ) < (n+K:ℕ) by exact_mod_cast hdim0))).1.le
  have hW : 0 ≤ weylTerm Ω E := by
    convert mul_nonneg (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)
      (radialWeylDensity_pos hdim0).le using 1
    dsimp [E]
    unfold weylTerm radialWeylDensity
    ring
  have hWα : 0 ≤ Wα := mul_nonneg hW hα
  have hscale' : 8*(8/profileRatio t+1) ≤ (K:ℝ) := by
    have h := profileRatio_pos t
    have hh : 8/profileRatio t ≤ 16/profileRatio t := div_le_div_of_nonneg_right (by norm_num) h.le
    nlinarith only [hscale,hh]
  let A := 5*liftedPhaseTranslationConstant t 1*(1+|v|)^2/(K:ℝ)*Wα
  let B := 5*liftedReplacementTranslationConstant t/(K:ℝ)*Wα
  let C := liftedInterpolationTranslationConstant t*Wα
  have hA : 0 ≤ A := mul_nonneg (div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (liftedPhaseTranslationConstant_nonneg t 1))
      (sq_nonneg _)) (Nat.cast_nonneg K)) hWα
  have hB : 0 ≤ B := mul_nonneg (div_nonneg
    (mul_nonneg (by norm_num) (liftedReplacementTranslationConstant_nonneg t))
      (Nat.cast_nonneg K)) hWα
  have hC : 0 ≤ C := mul_nonneg (liftedInterpolationTranslationConstant_nonneg t) hWα
  have hphase : hilbertSchmidtEnergy
      (P*(D*operatorEvolution (Complex.I • G) v)-(D*operatorEvolution (Complex.I • G) v)*P) b ≤
        ENNReal.ofReal A := by
    have hh := liftedPhase_commutator_upper_uniform hn hK t R hR hscale hdim e he r hr
      u v hu0 hu1 hs hp hf b
    dsimp only at hh
    unfold fourierMultiplierCommutator at hh
    rw [liftedPhaseMultiplier_eq_exponential] at hh
    change hilbertSchmidtEnergy
      (P*(D*operatorEvolution (Complex.I • G) v)-(D*operatorEvolution (Complex.I • G) v)*P) b ≤
        ENNReal.ofReal (5*liftedPhaseTranslationConstant t 1*(1+|v|)^2/(K:ℝ)*
          weylTerm Ω E*heatDeficit Ω E) at hh
    convert hh using 1; dsimp only [A,Wα]; ring_nf
  have hD : hilbertSchmidtEnergy (P*D-D*P) b ≤ ENNReal.ofReal B := by
    have hh := liftedReplacement_commutator_upper_uniform hn hK t R hR hscale' hdim e he r hr hs hp hf b
    dsimp only at hh
    change hilbertSchmidtEnergy (P*D-D*P) b ≤
      ENNReal.ofReal (5*liftedReplacementTranslationConstant t/(K:ℝ)*weylTerm Ω E*heatDeficit Ω E) at hh
    convert hh using 1; dsimp only [B,Wα]; ring_nf
  have hcomm : hilbertSchmidtEnergy (P*G-G*P) b ≤ ENNReal.ofReal C := by
    have hh := liftedInterpolation_commutator_upper_uniform hn hK t R hR hscale' hdim e he r hr
      u hu0 hu1 hs hp hf b
    dsimp only at hh
    change hilbertSchmidtEnergy (P*G-G*P) b ≤
      ENNReal.ofReal (liftedInterpolationTranslationConstant t*weylTerm Ω E*heatDeficit Ω E) at hh
    convert hh using 1; dsimp only [C,Wα]; ring_nf
  have ht := weightedDuhamel_absolute_trace_integrand_bound P D G (domainFourierProjection_isSelfAdjoint hs)
    (domainFourierProjection_idempotent hs) (liftedInterpolationMultiplier_isSelfAdjoint E t R e r u)
      h v b A B C hA hB hC hphase hD hcomm
  refine ⟨ht.1,ht.2.trans ?_⟩
  change 2*(A+B)*C ≤ liftedDuhamelTraceConstant t*(1+|v|)^2/(K:ℝ)*Wα^2
  have hv : 1 ≤ (1+|v|)^2 := by nlinarith only [abs_nonneg v,sq_nonneg |v|]
  have hrep := liftedReplacementTranslationConstant_nonneg t
  have hinter := liftedInterpolationTranslationConstant_nonneg t
  have hmul := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ 10*liftedReplacementTranslationConstant t*
      liftedInterpolationTranslationConstant t/(K:ℝ)*Wα^2 by positivity)
  have hh := add_le_add_left hmul
    (10*liftedPhaseTranslationConstant t 1*(1+|v|)^2*
      liftedInterpolationTranslationConstant t/(K:ℝ)*Wα^2)
  convert hh using 1 <;> dsimp only [A,B,C,liftedDuhamelTraceConstant] <;> ring

/-- The previous trace-value estimate is retained with its exact statement. -/
theorem liftedDuhamel_trace_integrand_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u h v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K)))) :
    let E : ℝ := ((n+K:ℕ):ℝ)/2
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
    let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
    Summable (fun i => ⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ) ∧
    ‖∑' i,⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖^2 ≤
      liftedDuhamelTraceConstant t*(1+|v|)^2/(K:ℝ)*(weylTerm Ω E*heatDeficit Ω E)^2 := by
  have ht := liftedDuhamel_absolute_trace_integrand_uniform
    hn hK t R hR hscale hdim e he r hr u h v hu0 hu1 hs hp hf b
  dsimp only at ht ⊢
  exact ⟨ht.1.of_norm, (pow_le_pow_left₀ (norm_nonneg _)
    (norm_tsum_le_tsum_norm ht.1) 2).trans ht.2⟩

end HighDimPolya

end
end

/-! ## Trace--integral interchange for weighted Duhamel

Dominated convergence applies to the absolute diagonal series. The
interchange is proved for the operator-norm Bochner integral, rather
than postulated for an unspecified trace functional.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1000000 in
/-- Absolute diagonal domination gives interchange for an arbitrary
Bochner-integrable bounded-operator family. -/
theorem operatorTrace_integral_absolute {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (μ : Measure X) (F : X → H →L[ℂ] H) (hF : Integrable F μ)
    (b : HilbertBasis ι ℂ H) (B : X → ℝ) (hBi : Integrable B μ)
    (hsum : ∀ᵐ x ∂μ,Summable (fun i => ‖⟪b i,F x (b i)⟫_ℂ‖))
    (hbound : ∀ᵐ x ∂μ,(∑' i,‖⟪b i,F x (b i)⟫_ℂ‖) ≤ B x) :
    Summable (fun i => ‖⟪b i,(∫ x,F x ∂μ) (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,(∫ x,F x ∂μ) (b i)⟫_ℂ)=
      ∫ x,∑' i,⟪b i,F x (b i)⟫_ℂ ∂μ ∧
    (∑' i,‖⟪b i,(∫ x,F x ∂μ) (b i)⟫_ℂ‖) ≤ ∫ x,B x ∂μ := by
  let f (i : ι) (x : X) : ℂ := ⟪b i,F x (b i)⟫_ℂ
  have hfi (i : ι) : Integrable (f i) μ :=
    (innerSL ℂ (b i)).integrable_comp ((ContinuousLinearMap.apply ℂ H (b i)).integrable_comp hF)
  have hm : AEMeasurable (fun x => ∑' i,‖f i x‖) μ :=
    AEMeasurable.tsum (fun i => (hfi i).norm.aemeasurable)
  have htotal : Integrable (fun x => ∑' i,‖f i x‖) μ := by
    apply hBi.mono' hm.aestronglyMeasurable
    filter_upwards [hbound] with x hx
    rw [Real.norm_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]
    exact hx
  have hn := hasSum_integral_of_dominated_convergence
    (μ := μ) (F := fun i x => ‖f i x‖) (f := fun x => ∑' i,‖f i x‖)
    (fun i x => ‖f i x‖) (fun i => (hfi i).norm.aestronglyMeasurable)
    (fun i => ae_of_all _ (fun x => by simp only [norm_norm,le_refl]))
    hsum htotal (hsum.mono (fun _ hx => hx.hasSum))
  have hs := hn.summable.of_nonneg_of_le
    (fun i => norm_nonneg (∫ x,f i x ∂μ)) (fun i => norm_integral_le_integral_norm (f i))
  have ht := integral_tsum_of_summable_integral_norm hfi hn.summable
  have he (i : ι) : ⟪b i,(∫ x,F x ∂μ) (b i)⟫_ℂ = ∫ x,f i x ∂μ := by
    rw [integral_apply hF]
    exact ((innerSL ℂ (b i)).integral_comp_comm
      ((ContinuousLinearMap.apply ℂ H (b i)).integrable_comp hF)).symm
  simp_rw [he]
  refine ⟨hs,ht,?_⟩
  calc (∑' i,‖∫ x,f i x ∂μ‖) ≤ ∑' i,∫ x,‖f i x‖ ∂μ :=
      hs.tsum_le_tsum (fun i => norm_integral_le_integral_norm (f i)) hn.summable
    _ = ∫ x,∑' i,‖f i x‖ ∂μ := hn.tsum_eq
    _ ≤ ∫ x,B x ∂μ := integral_mono_ae htotal hBi hbound

set_option maxHeartbeats 800000 in
theorem continuousOperatorTrace_intervalIntegral {ι : Type*} [Countable ι]
    (F : ℝ → H →L[ℂ] H) (hF : Continuous F) (b : HilbertBasis ι ℂ H)
    (a z A : ℝ)
    (hsum : ∀ v ∈ uIcc a z, Summable (fun i => ‖⟪b i,F v (b i)⟫_ℂ‖))
    (hbound : ∀ v ∈ uIcc a z, (∑' i,‖⟪b i,F v (b i)⟫_ℂ‖) ≤ A) :
    Summable (fun i => ⟪b i,(∫ v in a..z,F v) (b i)⟫_ℂ) ∧
    (∑' i,⟪b i,(∫ v in a..z,F v) (b i)⟫_ℂ)=
      ∫ v in a..z,∑' i,⟪b i,F v (b i)⟫_ℂ := by
  let f (i : ι) (v : ℝ) : ℂ := ⟪b i,F v (b i)⟫_ℂ
  have hc (i : ι) : Continuous (f i) :=
    continuous_const.inner (hF.clm_apply continuous_const)
  have hm : Measurable (fun v => ∑' i,‖f i v‖) :=
    Measurable.tsum (fun i => (hc i).norm.measurable)
  have hbi : IntervalIntegrable (fun v => ∑' i,‖f i v‖) volume a z := by
    rw [intervalIntegrable_iff]
    refine (intervalIntegrable_const (c := A) (μ := volume) (a := a) (b := z)).def'.mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [Real.norm_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]
    exact hbound v (uIoc_subset_uIcc hv)
  have ht := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := a) (b := z) (μ := volume)
    (F := f) (f := fun v => ∑' i,f i v) (fun i v => ‖f i v‖)
    (fun i => (hc i).aestronglyMeasurable)
    (fun _ => ae_of_all _ (fun _ _ => le_rfl))
    (ae_of_all _ (fun v hv => hsum v (uIoc_subset_uIcc hv))) hbi
    (ae_of_all _ (fun v hv => (hsum v (uIoc_subset_uIcc hv)).of_norm.hasSum))
  have he (i : ι) : ⟪b i,(∫ v in a..z,F v) (b i)⟫_ℂ =
      ∫ v in a..z,f i v := by
    rw [ContinuousLinearMap.intervalIntegral_apply (hF.intervalIntegrable a z)]
    exact ((innerSL ℂ (b i)).intervalIntegral_comp_comm
      ((hF.clm_apply continuous_const).intervalIntegrable a z)).symm
  simpa only [he,f] using (show Summable (fun i => ∫ v in a..z,f i v) ∧
    (∑' i,∫ v in a..z,f i v)=∫ v in a..z,∑' i,f i v from ⟨ht.summable,ht.tsum_eq⟩)

theorem continuousOperatorTrace_intervalIntegral_absolute {ι : Type*} [Countable ι]
    (F : ℝ → H →L[ℂ] H) (hF : Continuous F) (b : HilbertBasis ι ℂ H) (a z A : ℝ)
    (hsum : ∀ v ∈ uIcc a z,Summable (fun i => ‖⟪b i,F v (b i)⟫_ℂ‖))
    (hbound : ∀ v ∈ uIcc a z,(∑' i,‖⟪b i,F v (b i)⟫_ℂ‖) ≤ A) :
    Summable (fun i => ‖⟪b i,(∫ v in a..z,F v) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,(∫ v in a..z,F v) (b i)⟫_ℂ‖) ≤ A*|z-a| := by
  have ht := operatorTrace_integral_absolute (volume.restrict (uIoc a z)) F
    (hF.intervalIntegrable a z).def' b (fun _ => A)
    (intervalIntegrable_const (c := A) (μ := volume) (a := a) (b := z)).def'
    ((ae_restrict_mem measurableSet_uIoc).mono (fun v hv => hsum v (uIoc_subset_uIcc hv)))
    ((ae_restrict_mem measurableSet_uIoc).mono (fun v hv => hbound v (uIoc_subset_uIcc hv)))
  have he (i : ι) :
      ‖⟪b i,(∫ v in a..z,F v) (b i)⟫_ℂ‖ =
      ‖⟪b i,(∫ v in uIoc a z,F v) (b i)⟫_ℂ‖ := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    split_ifs <;> simp only [one_smul,neg_one_smul,neg_apply,inner_neg_right,norm_neg]
  simp_rw [he]
  refine ⟨ht.1,ht.2.2.trans_eq ?_⟩
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
  change (volume (uIoc a z)).toReal*A=A*|z-a|
  rw [Real.volume_uIoc,ENNReal.toReal_ofReal (abs_nonneg _),mul_comm]

theorem weightedDuhamel_absolute_trace_bound {ι : Type*} [Countable ι]
    (P D G : H →L[ℂ] H) (hPP : P*P=P) (h : ℝ) (b : HilbertBasis ι ℂ H) (A : ℝ)
    (hsum : ∀ v ∈ uIcc (0:ℝ) h,
      Summable (fun i => ‖⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖))
    (hbound : ∀ v ∈ uIcc (0:ℝ) h,
      (∑' i,‖⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖) ≤ A) :
    let T := (P*D*P)*(P*operatorEvolution (Complex.I • G) h*P-
      P*operatorEvolution (Complex.I • (P*G*P)) h*P)
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,T (b i)⟫_ℂ‖) ≤ A*|h| := by
  dsimp only
  have ht := continuousOperatorTrace_intervalIntegral_absolute
    (weightedCompressionDuhamelIntegrand P D G h)
    (continuous_weightedCompressionDuhamelIntegrand P D G h) b 0 h A hsum hbound
  rw [weightedCompressionDuhamel_identity P D G hPP h]
  simpa only [smul_apply,inner_smul_right,norm_mul,Complex.norm_I,one_mul,sub_zero] using ht

set_option maxHeartbeats 1000000 in
/-- Internal abstract interchange theorem. The bound premises are
discharged for the lifted symbols in `LiftedDuhamelIntegral`. -/
theorem weightedDuhamel_trace_identity_bound {ι : Type*} [Countable ι]
    (P D G : H →L[ℂ] H) (hPP : P*P=P) (h : ℝ) (b : HilbertBasis ι ℂ H) (A : ℝ)
    (hsum : ∀ v ∈ uIcc (0:ℝ) h,
      Summable (fun i => ‖⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖))
    (hbound : ∀ v ∈ uIcc (0:ℝ) h,
      (∑' i,‖⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖) ≤ A) :
    let T := (P*D*P)*(P*operatorEvolution (Complex.I • G) h*P-
      P*operatorEvolution (Complex.I • (P*G*P)) h*P)
    Summable (fun i => ⟪b i,T (b i)⟫_ℂ) ∧
    (∑' i,⟪b i,T (b i)⟫_ℂ)=Complex.I*
      (∫ v in (0:ℝ)..h,∑' i,⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ) ∧
    ‖∑' i,⟪b i,T (b i)⟫_ℂ‖ ≤ A*|h| := by
  dsimp only
  let F := weightedCompressionDuhamelIntegrand P D G h
  have ht := continuousOperatorTrace_intervalIntegral F
    (continuous_weightedCompressionDuhamelIntegrand P D G h) b 0 h A hsum hbound
  have he (i : ι) :
      ⟪b i,((P*D*P)*(P*operatorEvolution (Complex.I • G) h*P-
        P*operatorEvolution (Complex.I • (P*G*P)) h*P)) (b i)⟫_ℂ =
      Complex.I*⟪b i,(∫ v in (0:ℝ)..h,F v) (b i)⟫_ℂ := by
    rw [weightedCompressionDuhamel_identity P D G hPP h,smul_apply,inner_smul_right]
  simp_rw [he]
  refine ⟨ht.1.mul_left _,?_,?_⟩
  · rw [tsum_mul_left,ht.2]
  · rw [tsum_mul_left,ht.2,norm_mul,Complex.norm_I,one_mul]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := h) (C := A)
      (f := fun v => ∑' i,⟪b i,F v (b i)⟫_ℂ) (fun v hv =>
        (norm_tsum_le_tsum_norm (hsum v (uIoc_subset_uIcc hv))).trans
          (hbound v (uIoc_subset_uIcc hv)))
    simpa only [sub_zero] using hh

end HighDimPolya

end
end

/-! ## The integrated lifted Duhamel trace

All absolute-series domination premises of the internal interchange
theorem are discharged using the lifted commutator estimates.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped InnerProductSpace ENNReal

set_option maxHeartbeats 1200000 in
/-- The factor `sqrt(C(t)/K)` holds at every real Fourier parameter
before the outer integral. -/
theorem liftedDuhamel_absolute_trace_identity_bound {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u h : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K)))) :
    let E : ℝ := ((n+K:ℕ):ℝ)/2
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
    let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
    let T := (P*D*P)*(P*operatorEvolution (Complex.I • G) h*P-
      P*operatorEvolution (Complex.I • (P*G*P)) h*P)
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,T (b i)⟫_ℂ)=Complex.I*
      (∫ v in (0:ℝ)..h,∑' i,⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ) ∧
    (∑' i,‖⟪b i,T (b i)⟫_ℂ‖) ≤
      Real.sqrt (liftedDuhamelTraceConstant t/(K:ℝ))*(1+|h|)*
        (weylTerm Ω E*heatDeficit Ω E)*|h| := by
  dsimp only
  let E : ℝ := ((n+K:ℕ):ℝ)/2
  let P := domainFourierProjection hs
  let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
  let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
  let Wα := weylTerm Ω E*heatDeficit Ω E
  have hd0 : 0 < n+K := by omega
  have hα := (heatDeficit_bounds hd0 hs hp hf
    (half_pos (show (0:ℝ) < (n+K:ℕ) by exact_mod_cast hd0))).1.le
  have hW : 0 ≤ weylTerm Ω E := by
    convert mul_nonneg (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)
      (radialWeylDensity_pos hd0).le using 1
    dsimp [E]
    unfold weylTerm radialWeylDensity
    ring
  have hWα : 0 ≤ Wα := mul_nonneg hW hα
  have hratio : 0 ≤ liftedDuhamelTraceConstant t/(K:ℝ) :=
    div_nonneg (liftedDuhamelTraceConstant_nonneg t) (Nat.cast_nonneg K)
  let A := Real.sqrt (liftedDuhamelTraceConstant t/(K:ℝ))*(1+|h|)*Wα
  have ha (v : ℝ) : 0 ≤ Real.sqrt (liftedDuhamelTraceConstant t/(K:ℝ))*(1+|v|)*Wα :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) hWα
  have hsq (v : ℝ) :
      (Real.sqrt (liftedDuhamelTraceConstant t/(K:ℝ))*(1+|v|)*Wα)^2 =
      liftedDuhamelTraceConstant t*(1+|v|)^2/(K:ℝ)*Wα^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hratio]
    ring
  have ht (v : ℝ) := liftedDuhamel_absolute_trace_integrand_uniform
    hn hK t R hR hscale hdim e he r hr u h v hu0 hu1 hs hp hf b
  have hbound (v : ℝ) (hv : v ∈ uIcc (0:ℝ) h) :
      (∑' i,‖⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖) ≤ A := by
    have hh := (ht v).2
    change (∑' i,‖⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖)^2 ≤
      liftedDuhamelTraceConstant t*(1+|v|)^2/(K:ℝ)*Wα^2 at hh
    rw [← hsq v] at hh
    have hle : (∑' i,‖⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖) ≤
        Real.sqrt (liftedDuhamelTraceConstant t/(K:ℝ))*(1+|v|)*Wα := by
      nlinarith only [hh,ha v]
    apply hle.trans
    have hparam : |v| ≤ |h| := by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hv
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hparam) (Real.sqrt_nonneg _)) hWα
  have hi := weightedDuhamel_trace_identity_bound P D G
    (domainFourierProjection_idempotent hs) h b A (fun v _ => (ht v).1) hbound
  have ha := weightedDuhamel_absolute_trace_bound P D G
    (domainFourierProjection_idempotent hs) h b A (fun v _ => (ht v).1) hbound
  exact ⟨ha.1,hi.2.1,ha.2⟩

/-- Preserve the trace-value statement, now deduced from absolute domination. -/
theorem liftedDuhamel_trace_identity_bound {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u h : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K)))) :
    let E : ℝ := ((n+K:ℕ):ℝ)/2
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
    let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
    let T := (P*D*P)*(P*operatorEvolution (Complex.I • G) h*P-
      P*operatorEvolution (Complex.I • (P*G*P)) h*P)
    Summable (fun i => ⟪b i,T (b i)⟫_ℂ) ∧
    (∑' i,⟪b i,T (b i)⟫_ℂ)=Complex.I*
      (∫ v in (0:ℝ)..h,∑' i,⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ) ∧
    ‖∑' i,⟪b i,T (b i)⟫_ℂ‖ ≤
      Real.sqrt (liftedDuhamelTraceConstant t/(K:ℝ))*(1+|h|)*
        (weylTerm Ω E*heatDeficit Ω E)*|h| := by
  have ht := liftedDuhamel_absolute_trace_identity_bound
    hn hK t R hR hscale hdim e he r hr u h hu0 hu1 hs hp hf b
  exact ⟨ht.1.of_norm,ht.2.1,(norm_tsum_le_tsum_norm ht.1).trans ht.2.2⟩

end HighDimPolya

end
end

/-! ## Fourier inversion for bounded selfadjoint operators

The scalar test is a Schwartz function, so both its Fourier transform
and the weighted moments used by Duhamel are integrable. Mathlib's
Fourier parameter uses the phase 2 pi h x; the domain frequency
convention remains unchanged.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap FourierTransform
open scoped FourierTransform InnerProductSpace SchwartzMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma selfAdjoint_cfc_phase (G : H →L[ℂ] H) (hG : IsSelfAdjoint G) (β : ℝ) :
    cfc (p := IsStarNormal) (fun z : ℂ => Complex.exp ((β:ℂ)*Complex.I*(z.re:ℂ))) G =
      operatorEvolution (Complex.I • G) β := by
  let c : ℂ := (β:ℂ)*Complex.I
  have hnormal : IsStarNormal (c • G) := by
    have hh := cfc_predicate (p := IsStarNormal) (fun z : ℂ => c*z) G
    rwa [cfc_const_mul_id c G hG.isStarNormal] at hh
  have he :
      cfc (p := IsStarNormal) (fun z : ℂ => Complex.exp (c*z)) G =
      NormedSpace.exp (c • G) := by
    rw [cfc_comp_const_mul c Complex.exp G (by fun_prop) hG.isStarNormal,
      CFC.complex_exp_eq_normedSpace_exp hnormal]
  have hr : β • (Complex.I • G)=c • G := by
    rw [← smul_assoc]
    rfl
  rw [operatorEvolution,hr,← he]
  apply cfc_congr
  intro z hz
  rw [hG.mem_spectrum_eq_re hz]
  rfl

def schwartzFourierPhase (f : 𝓢(ℝ,ℂ)) (h : ℝ) (z : ℂ) : ℂ :=
  (𝓕 f) h*Complex.exp (((2*Real.pi*h*z.re:ℝ):ℂ)*Complex.I)

lemma continuous_schwartzFourierPhase (f : 𝓢(ℝ,ℂ)) :
    Continuous (Function.uncurry (schwartzFourierPhase f)) := by
  unfold schwartzFourierPhase
  exact ((𝓕 f).continuous.comp continuous_fst).mul
    (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_fst).mul
          (Complex.continuous_re.comp continuous_snd))).mul continuous_const)))

lemma schwartzFourierPhase_norm (f : 𝓢(ℝ,ℂ)) (h : ℝ) (z : ℂ) :
    ‖schwartzFourierPhase f h z‖=‖(𝓕 f) h‖ := by
  rw [schwartzFourierPhase,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

lemma schwartzFourierPhase_cfc (f : 𝓢(ℝ,ℂ)) (G : H →L[ℂ] H)
    (hG : IsSelfAdjoint G) (h : ℝ) :
    cfc (p := IsStarNormal) (schwartzFourierPhase f h) G =
      (𝓕 f) h • operatorEvolution (Complex.I • G) (2*Real.pi*h) := by
  have hp : schwartzFourierPhase f h = fun z : ℂ =>
      (𝓕 f) h*Complex.exp (((2*Real.pi*h:ℝ):ℂ)*Complex.I*(z.re:ℂ)) := by
    funext z
    unfold schwartzFourierPhase
    congr 2
    push_cast
    ring
  rw [hp,cfc_const_mul _ _ G (by fun_prop),selfAdjoint_cfc_phase G hG]

set_option maxHeartbeats 800000 in
theorem selfAdjoint_schwartz_fourier (f : 𝓢(ℝ,ℂ))
    (G : H →L[ℂ] H) (hG : IsSelfAdjoint G) :
    Integrable (fun h : ℝ => (𝓕 f) h • operatorEvolution (Complex.I • G) (2*Real.pi*h)) ∧
    cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G =
      ∫ h : ℝ,(𝓕 f) h • operatorEvolution (Complex.I • G) (2*Real.pi*h) := by
  have hcont : ContinuousOn (Function.uncurry (schwartzFourierPhase f))
      (Set.univ ×ˢ spectrum ℂ G) := (continuous_schwartzFourierPhase f).continuousOn
  have hbound : ∀ᵐ h : ℝ ∂volume,∀ z ∈ spectrum ℂ G,
      ‖schwartzFourierPhase f h z‖ ≤ ‖(𝓕 f) h‖ :=
    ae_of_all _ (fun h z _ => (schwartzFourierPhase_norm f h z).le)
  have hi := integrable_cfc (p := IsStarNormal) (schwartzFourierPhase f)
    (fun h => ‖(𝓕 f) h‖) G hcont hbound (𝓕 f).integrable.norm.2 hG.isStarNormal
  have ht := cfc_integral (p := IsStarNormal) (schwartzFourierPhase f)
    (fun h => ‖(𝓕 f) h‖) G hcont hbound (𝓕 f).integrable.norm.2 hG.isStarNormal
  have hinv (z : ℂ) : f z.re=∫ h : ℝ,schwartzFourierPhase f h z := by
    have hh := congrArg (fun g : 𝓢(ℝ,ℂ) => g z.re)
      (fourierInv_fourier_eq (F := 𝓢(ℝ,ℂ)) f)
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at hh
    simpa only [schwartzFourierPhase,Real.inner_apply,smul_eq_mul,
      mul_comm,mul_left_comm,mul_assoc] using hh.symm
  simp_rw [schwartzFourierPhase_cfc f G hG] at hi ht
  refine ⟨hi,?_⟩
  exact (cfc_congr (p := IsStarNormal) (fun z _ => hinv z)).trans ht

end HighDimPolya

end
end

/-! ## Weighted Schwartz functional calculus and Duhamel traces

The Fourier family is Bochner integrable in the operator norm.
Absolute diagonal domination justifies the outer Fourier interchange.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped FourierTransform SchwartzMap InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def schwartzDuhamelWeight (f : 𝓢(ℝ,ℂ)) (h : ℝ) : ℝ :=
  ‖(𝓕 f) h‖*(1+|2*Real.pi*h|)*|2*Real.pi*h|

def schwartzDuhamelMoment (f : 𝓢(ℝ,ℂ)) : ℝ := ∫ h,schwartzDuhamelWeight f h

lemma schwartzDuhamelWeight_integrable (f : 𝓢(ℝ,ℂ)) :
    Integrable (schwartzDuhamelWeight f) := by
  have hi := (((𝓕 f).integrable_pow_mul volume 1).const_mul (2*Real.pi)).add
    (((𝓕 f).integrable_pow_mul volume 2).const_mul ((2*Real.pi)^2))
  convert hi using 1
  funext h
  unfold schwartzDuhamelWeight
  rw [abs_mul,abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  simp only [Real.norm_eq_abs,pow_one,Pi.add_apply]
  ring

lemma schwartzDuhamelMoment_nonneg (f : 𝓢(ℝ,ℂ)) : 0 ≤ schwartzDuhamelMoment f :=
  integral_nonneg (fun _ => by unfold schwartzDuhamelWeight; positivity)

set_option maxHeartbeats 800000 in
theorem weighted_schwartz_fourier_identity (f : 𝓢(ℝ,ℂ)) (P D G : H →L[ℂ] H)
    (hP : IsSelfAdjoint P) (hG : IsSelfAdjoint G) :
    let T (h : ℝ) := (P*D*P)*(P*operatorEvolution (Complex.I • G) h*P-
      P*operatorEvolution (Complex.I • (P*G*P)) h*P)
    Integrable (fun h : ℝ => (𝓕 f) h • T (2*Real.pi*h)) ∧
    (P*D*P)*(P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G*P-
      P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) (P*G*P)*P)=
      ∫ h : ℝ,(𝓕 f) h • T (2*Real.pi*h) := by
  dsimp only
  let A := H →L[ℂ] H
  let L : A →L[ℂ] A := mulLeftRight ℂ A ((P*D*P)*P) P
  let a (h : ℝ) := (𝓕 f) h • operatorEvolution (Complex.I • G) (2*Real.pi*h)
  let b (h : ℝ) := (𝓕 f) h • operatorEvolution (Complex.I • (P*G*P)) (2*Real.pi*h)
  have ha := selfAdjoint_schwartz_fourier f G hG
  have hb := selfAdjoint_schwartz_fourier f (P*G*P) (hG.conjugate_self hP)
  have hi : Integrable (fun h => a h-b h) := ha.1.sub hb.1
  have he (h : ℝ) : L (a h-b h) =
      (𝓕 f) h • ((P*D*P)*(P*operatorEvolution (Complex.I • G) (2*Real.pi*h)*P-
        P*operatorEvolution (Complex.I • (P*G*P)) (2*Real.pi*h)*P)) := by
    change ((P*D*P)*P)*(a h-b h)*P=_
    dsimp only [a,b]
    rw [← smul_sub,mul_smul_comm,smul_mul_assoc]
    congr 1
    noncomm_ring
  refine ⟨by simpa only [he] using L.integrable_comp hi,?_⟩
  have ht := L.integral_comp_comm hi
  rw [integral_sub ha.1 hb.1,← ha.2,← hb.2] at ht
  simp_rw [he] at ht
  rw [ht]
  change _=((P*D*P)*P)*(cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G-
    cfc (p := IsStarNormal) (fun z : ℂ => f z.re) (P*G*P))*P
  noncomm_ring

set_option maxHeartbeats 1000000 in
/-- Internal Fourier theorem: the absolute exponential trace premise
is discharged by actual lifted estimates in `LiftedSchwartzDuhamel`. -/
theorem weighted_schwartz_absolute_trace_bound {ι : Type*} [Countable ι]
    (f : 𝓢(ℝ,ℂ)) (P D G : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hG : IsSelfAdjoint G)
    (b : HilbertBasis ι ℂ H) (A : ℝ)
    (hexp : ∀ β : ℝ,
      let T := (P*D*P)*(P*operatorEvolution (Complex.I • G) β*P-
        P*operatorEvolution (Complex.I • (P*G*P)) β*P)
      Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
      (∑' i,‖⟪b i,T (b i)⟫_ℂ‖) ≤ A*(1+|β|)*|β|) :
    let S := (P*D*P)*(P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G*P-
      P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) (P*G*P)*P)
    Summable (fun i => ‖⟪b i,S (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,S (b i)⟫_ℂ)=∫ h : ℝ,(𝓕 f) h*
      (∑' i,⟪b i,((P*D*P)*(P*operatorEvolution (Complex.I • G) (2*Real.pi*h)*P-
        P*operatorEvolution (Complex.I • (P*G*P)) (2*Real.pi*h)*P)) (b i)⟫_ℂ) ∧
    (∑' i,‖⟪b i,S (b i)⟫_ℂ‖) ≤ A*schwartzDuhamelMoment f := by
  dsimp only
  let T (β : ℝ) := (P*D*P)*(P*operatorEvolution (Complex.I • G) β*P-
    P*operatorEvolution (Complex.I • (P*G*P)) β*P)
  let F (h : ℝ) := (𝓕 f) h • T (2*Real.pi*h)
  have hF := weighted_schwartz_fourier_identity f P D G hP hG
  have hsum (h : ℝ) : Summable (fun i => ‖⟪b i,F h (b i)⟫_ℂ‖) := by
    simpa only [F,smul_apply,inner_smul_right,norm_mul] using
      (hexp (2*Real.pi*h)).1.mul_left ‖(𝓕 f) h‖
  have hbound (h : ℝ) : (∑' i,‖⟪b i,F h (b i)⟫_ℂ‖) ≤
      A*schwartzDuhamelWeight f h := by
    simp only [F,smul_apply,inner_smul_right,norm_mul,tsum_mul_left]
    have hh := mul_le_mul_of_nonneg_left (hexp (2*Real.pi*h)).2 (norm_nonneg ((𝓕 f) h))
    convert hh using 1; dsimp only [schwartzDuhamelWeight,T]; ring
  have ht := operatorTrace_integral_absolute volume F hF.1 b
    (fun h => A*schwartzDuhamelWeight f h)
    ((schwartzDuhamelWeight_integrable f).const_mul A)
    (ae_of_all _ hsum) (ae_of_all _ hbound)
  rw [← hF.2] at ht
  refine ⟨ht.1,?_,?_⟩
  · convert ht.2.1 using 1
    simp only [F,smul_apply,inner_smul_right,tsum_mul_left,T]
  · simpa only [integral_const_mul,schwartzDuhamelMoment] using ht.2.2

/-- The trace-value API follows from absolute domination. -/
theorem weighted_schwartz_trace_bound {ι : Type*} [Countable ι]
    (f : 𝓢(ℝ,ℂ)) (P D G : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hG : IsSelfAdjoint G)
    (b : HilbertBasis ι ℂ H) (A : ℝ)
    (hexp : ∀ β : ℝ,
      let T := (P*D*P)*(P*operatorEvolution (Complex.I • G) β*P-
        P*operatorEvolution (Complex.I • (P*G*P)) β*P)
      Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
      (∑' i,‖⟪b i,T (b i)⟫_ℂ‖) ≤ A*(1+|β|)*|β|) :
    let S := (P*D*P)*(P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G*P-
      P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) (P*G*P)*P)
    Summable (fun i => ‖⟪b i,S (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,S (b i)⟫_ℂ)=∫ h : ℝ,(𝓕 f) h*
      (∑' i,⟪b i,((P*D*P)*(P*operatorEvolution (Complex.I • G) (2*Real.pi*h)*P-
        P*operatorEvolution (Complex.I • (P*G*P)) (2*Real.pi*h)*P)) (b i)⟫_ℂ) ∧
    ‖∑' i,⟪b i,S (b i)⟫_ℂ‖ ≤ A*schwartzDuhamelMoment f := by
  have ht := weighted_schwartz_absolute_trace_bound f P D G hP hG b A hexp
  exact ⟨ht.1,ht.2.1,(norm_tsum_le_tsum_norm ht.1).trans ht.2.2⟩

end HighDimPolya

end
end

/-! ## lifted Schwartz functional-calculus trace

This uses both Duhamel interchanges, the operator
Fourier inversion, and the lifted commutator estimates. No
analytic trace comparison is a hypothesis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped FourierTransform SchwartzMap InnerProductSpace ENNReal

set_option maxHeartbeats 1000000 in
/-- The first weighted term of the scalar replacement in source line
227, for every Schwartz test (in particular for compact smooth ψ′).
The sign is free minus compressed; its absolute bound is unchanged. -/
theorem lifted_schwartz_duhamel_absolute_trace_bound {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K))))
    (f : 𝓢(ℝ,ℂ)) :
    let E : ℝ := ((n+K:ℕ):ℝ)/2
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
    let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
    let S := (P*D*P)*(P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G*P-
      P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) (P*G*P)*P)
    Summable (fun i => ‖⟪b i,S (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,S (b i)⟫_ℂ)=∫ h : ℝ,(𝓕 f) h*
      (∑' i,⟪b i,((P*D*P)*(P*operatorEvolution (Complex.I • G) (2*Real.pi*h)*P-
        P*operatorEvolution (Complex.I • (P*G*P)) (2*Real.pi*h)*P)) (b i)⟫_ℂ) ∧
    (∑' i,‖⟪b i,S (b i)⟫_ℂ‖) ≤
      Real.sqrt (liftedDuhamelTraceConstant t/(K:ℝ))*
        (weylTerm Ω E*heatDeficit Ω E)*schwartzDuhamelMoment f := by
  dsimp only
  let E : ℝ := ((n+K:ℕ):ℝ)/2
  let P := domainFourierProjection hs
  let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
  let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
  let A := Real.sqrt (liftedDuhamelTraceConstant t/(K:ℝ))*(weylTerm Ω E*heatDeficit Ω E)
  apply weighted_schwartz_absolute_trace_bound f P D G
    (domainFourierProjection_isSelfAdjoint hs) (liftedInterpolationMultiplier_isSelfAdjoint E t R e r u) b A
  intro β
  have ht := liftedDuhamel_absolute_trace_identity_bound
    hn hK t R hR hscale hdim e he r hr u β hu0 hu1 hs hp hf b
  dsimp only at ht ⊢
  refine ⟨ht.1,ht.2.2.trans_eq ?_⟩
  dsimp only [A,E]
  ring

/-- Preserve the earlier actual trace-value statement. -/
theorem lifted_schwartz_duhamel_trace_bound {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K))))
    (f : 𝓢(ℝ,ℂ)) :
    let E : ℝ := ((n+K:ℕ):ℝ)/2
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
    let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
    let S := (P*D*P)*(P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G*P-
      P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) (P*G*P)*P)
    Summable (fun i => ‖⟪b i,S (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,S (b i)⟫_ℂ)=∫ h : ℝ,(𝓕 f) h*
      (∑' i,⟪b i,((P*D*P)*(P*operatorEvolution (Complex.I • G) (2*Real.pi*h)*P-
        P*operatorEvolution (Complex.I • (P*G*P)) (2*Real.pi*h)*P)) (b i)⟫_ℂ) ∧
    ‖∑' i,⟪b i,S (b i)⟫_ℂ‖ ≤
      Real.sqrt (liftedDuhamelTraceConstant t/(K:ℝ))*
        (weylTerm Ω E*heatDeficit Ω E)*schwartzDuhamelMoment f := by
  have ht := lifted_schwartz_duhamel_absolute_trace_bound hn hK t R hR hscale hdim e he r hr
    u hu0 hu1 hs hp hf b f
  exact ⟨ht.1,ht.2.1,(norm_tsum_le_tsum_norm ht.1).trans ht.2.2⟩

end HighDimPolya

end
end

/-! ## The second scalar-replacement trace

This uses the small replacement commutator and the ordinary test
commutator for the lifted interpolation. There is no trace bound
or functional-calculus representation premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal BoundedContinuousFunction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 800000 in
theorem offDiagonal_absolute_trace_bound {ι : Type*}
    (P D F : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (b : HilbertBasis ι ℂ H) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : hilbertSchmidtEnergy (P*D-D*P) b ≤ ENNReal.ofReal B)
    (hF : hilbertSchmidtEnergy (P*F-F*P) b ≤ ENNReal.ofReal C) :
    Summable (fun i => ‖⟪b i,(P*D*(1-P)*F*P) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,(P*D*(1-P)*F*P) (b i)⟫_ℂ‖)^2 ≤ B*C := by
  let S := P*D*(1-P)
  let T := (1-P)*F*P
  have hPn := selfAdjoint_projection_norm_le P hP hPP
  have hQn := selfAdjoint_complement_norm_le P hP hPP
  have hPa (Y : H →L[ℂ] H) : P*(P*Y)=P*Y := by rw [← mul_assoc,hPP]
  have hSe : S=P*(P*D-D*P)*(1-P) := by dsimp [S]; noncomm_ring [hPP,hPa]
  have hTe : T=-((1-P)*(P*F-F*P)*P) := by dsimp [T]; noncomm_ring [hPP,hPa]
  have hS : hilbertSchmidtEnergy S b ≤ ENNReal.ofReal B := by
    rw [hSe]
    exact (hilbertSchmidtEnergy_mul_right_contraction _ _ b hQn).trans
      ((hilbertSchmidtEnergy_mul_left_contraction _ _ b hPn).trans hD)
  have hT : hilbertSchmidtEnergy T b ≤ ENNReal.ofReal C := by
    rw [hTe,hilbertSchmidtEnergy_neg_eq]
    exact (hilbertSchmidtEnergy_mul_right_contraction _ _ b hPn).trans
      ((hilbertSchmidtEnergy_mul_left_contraction _ _ b hQn).trans hF)
  have hSr : (hilbertSchmidtEnergy S b).toReal ≤ B := by
    simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
  have hTr : (hilbertSchmidtEnergy T b).toReal ≤ C := by
    simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
  have he : S*T=P*D*(1-P)*F*P := by dsimp [S,T]; noncomm_ring [hPP,hPa]
  have ht := hilbertSchmidt_pair_absolute_trace_sq_le S T b
    (hS.trans_lt ENNReal.ofReal_lt_top) (hT.trans_lt ENNReal.ofReal_lt_top)
  rw [← he]
  exact ⟨ht.1,ht.2.trans (mul_le_mul hSr hTr ENNReal.toReal_nonneg hB)⟩

set_option maxHeartbeats 1000000 in
theorem liftedTest_commutator_upper_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(8/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K))))
    {f : ℝ → ℂ} {L : ℝ≥0} (hLip : LipschitzWith L f) :
    let E : ℝ := ((n+K:ℕ):ℝ)/2
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
    let F := cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G
    hilbertSchmidtEnergy (P*F-F*P) b ≤ ENNReal.ofReal ((L:ℝ)^2)*
      ENNReal.ofReal (liftedInterpolationTranslationConstant t*weylTerm Ω E*heatDeficit Ω E) := by
  dsimp only
  let E : ℝ := ((n+K:ℕ):ℝ)/2
  let μ := angularFrequencyMeasure (n+K)
  let q := liftedInterpolationBounded E t R e r u
  let Q := liftedInterpolationSymbolTop E t R e r u
  let F := continuousSymbolClass μ (continuousTestSymbol q hLip)
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hQ : (Q : Ambient (n+K) → ℂ)=ᵐ[μ] q :=
    liftedInterpolationSymbolTop_coeFn E t R e r u
  have hF : (F : Ambient (n+K) → ℂ)=ᵐ[μ] fun x => f (liftedInterpolationSymbol E t R e r u x) := by
    filter_upwards [continuousSymbolClass_coeFn μ (continuousTestSymbol q hLip)] with x hx
    change F x=f ((liftedInterpolationSymbol E t R e r u x : ℂ).re) at hx
    simpa only [Complex.ofReal_re] using hx
  have hFe := continuousTestMultiplier_eq_cfc μ q Q hQ hLip
  rw [← hFe]
  exact (fourierTestCommutator_energy_le hs _ Q F
    (liftedInterpolationSymbolTop_coeFn E t R e r u) hLip hF b).trans
      (mul_le_mul_right (liftedInterpolation_commutator_upper_uniform
        hn hK t R hR hscale hdim e he r hr u hu0 hu1 hs hp hf b) _)

def liftedOffDiagonalTraceConstant (t : ℝ) : ℝ :=
  5*liftedReplacementTranslationConstant t*liftedInterpolationTranslationConstant t

lemma liftedOffDiagonalTraceConstant_nonneg (t : ℝ) : 0 ≤ liftedOffDiagonalTraceConstant t := by
  unfold liftedOffDiagonalTraceConstant
  exact mul_nonneg (mul_nonneg (by norm_num) (liftedReplacementTranslationConstant_nonneg t))
    (liftedInterpolationTranslationConstant_nonneg t)

set_option maxHeartbeats 1200000 in
/-- Bound on the second trace term before cancellation. -/
theorem lifted_offDiagonal_trace_bound {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(8/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K))))
    {f : ℝ → ℂ} {L : ℝ≥0} (hLip : LipschitzWith L f) :
    let E : ℝ := ((n+K:ℕ):ℝ)/2
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
    let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
    let F := cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G
    Summable (fun i => ‖⟪b i,(P*D*(1-P)*F*P) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,(P*D*(1-P)*F*P) (b i)⟫_ℂ‖) ≤
      Real.sqrt (liftedOffDiagonalTraceConstant t/(K:ℝ))*(L:ℝ)*(weylTerm Ω E*heatDeficit Ω E) := by
  dsimp only
  let E : ℝ := ((n+K:ℕ):ℝ)/2
  let P := domainFourierProjection hs
  let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
  let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
  let F := cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G
  let Wα := weylTerm Ω E*heatDeficit Ω E
  have hd : 0 < n+K := by omega
  have hα := (heatDeficit_bounds hd hs hp hf
    (half_pos (show (0:ℝ) < (n+K:ℕ) by exact_mod_cast hd))).1.le
  have hW : 0 ≤ weylTerm Ω E := by
    convert mul_nonneg (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg) (radialWeylDensity_pos hd).le using 1
    dsimp [E]; unfold weylTerm radialWeylDensity; ring
  have hWα : 0 ≤ Wα := mul_nonneg hW hα
  let B := 5*liftedReplacementTranslationConstant t/(K:ℝ)*Wα
  let C := (L:ℝ)^2*liftedInterpolationTranslationConstant t*Wα
  have hrep := liftedReplacementTranslationConstant_nonneg t
  have hinter := liftedInterpolationTranslationConstant_nonneg t
  have hB : 0 ≤ B := by dsimp [B]; exact mul_nonneg (by positivity) hWα
  have hC : 0 ≤ C := by dsimp [C]; exact mul_nonneg (by positivity) hWα
  have hD : hilbertSchmidtEnergy (P*D-D*P) b ≤ ENNReal.ofReal B := by
    have hh := liftedReplacement_commutator_upper_uniform hn hK t R hR hscale hdim e he r hr hs hp hf b
    dsimp only at hh
    change hilbertSchmidtEnergy (P*D-D*P) b ≤
      ENNReal.ofReal (5*liftedReplacementTranslationConstant t/(K:ℝ)*weylTerm Ω E*heatDeficit Ω E) at hh
    convert hh using 1; dsimp only [B,Wα,E]; ring_nf
  have hF : hilbertSchmidtEnergy (P*F-F*P) b ≤ ENNReal.ofReal C := by
    have hh := liftedTest_commutator_upper_uniform hn hK t R hR hscale hdim e he r hr u hu0 hu1 hs hp hf b hLip
    dsimp only at hh
    rw [← ENNReal.ofReal_mul (sq_nonneg _)] at hh
    convert hh using 1; dsimp only [C,Wα,E]; ring_nf
  have ht := offDiagonal_absolute_trace_bound P D F (domainFourierProjection_isSelfAdjoint hs)
    (domainFourierProjection_idempotent hs) b B C hB hC hD hF
  have hr0 : 0 ≤ liftedOffDiagonalTraceConstant t/(K:ℝ) :=
    div_nonneg (liftedOffDiagonalTraceConstant_nonneg t) (Nat.cast_nonneg K)
  have ha : 0 ≤ Real.sqrt (liftedOffDiagonalTraceConstant t/(K:ℝ))*(L:ℝ)*Wα := by positivity
  have heq : (Real.sqrt (liftedOffDiagonalTraceConstant t/(K:ℝ))*(L:ℝ)*Wα)^2=B*C := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hr0]
    dsimp [B,C,liftedOffDiagonalTraceConstant]
    ring
  refine ⟨ht.1,?_⟩
  rw [← heq] at ht
  nlinarith only [ht.2,ha]

end HighDimPolya

end
end

/-! ## The manuscript’s real compact smooth tests

No complex surrogate test is chosen. The Schwartz map evaluates to the
complex embedding of exactly the supplied real function.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped SchwartzMap NNReal ContDiff

def realCompactSchwartzTest (f : ℝ → ℝ) (hc : HasCompactSupport f)
    (hd : ContDiff ℝ ∞ f) : 𝓢(ℝ,ℂ) :=
  (hc.comp_left (g := fun x : ℝ => (x:ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd)

@[simp] lemma realCompactSchwartzTest_apply (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) (x : ℝ) :
    realCompactSchwartzTest f hc hd x=(f x:ℂ) := rfl

theorem realCompactSmooth_lipschitz (f : ℝ → ℝ) (hc : HasCompactSupport f)
    (hd : ContDiff ℝ ∞ f) : ∃ L : ℝ≥0,LipschitzWith L f := by
  have hder : Continuous (deriv f) := hd.continuous_deriv (by simp)
  obtain ⟨x,hx⟩ := hder.norm.exists_forall_ge_of_hasCompactSupport hc.deriv.norm
  refine ⟨‖deriv f x‖₊,lipschitzWith_of_nnNorm_deriv_le (hd.differentiable (by simp)) ?_⟩
  intro y
  exact_mod_cast hx y

lemma realTest_complex_lipschitz {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) : LipschitzWith L (fun x => (f x:ℂ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real] using hf.norm_sub_le x y

theorem realCompactSchwartzTest_cfc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (G : H →L[ℂ] H)
    (hG : IsSelfAdjoint G) (f : ℝ → ℝ) (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) :
    cfc (p := IsStarNormal) (fun z : ℂ => realCompactSchwartzTest f hc hd z.re) G=
      cfc (p := IsSelfAdjoint) f G := by
  exact (cfc_real_eq_complex f hG).symm

end HighDimPolya

end
end
