/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.LinearTrace
import Mathlib.Tactic

/-! # Functional calculus and smooth trace comparison -/

/-! ## CFC versus a free multiplier under orthogonal compression

The compact compression eigenbasis, including its kernel, compares
each L² column pointwise. No spectral measure or CFC estimate is a premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance compressionMultiplierCfc : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

set_option maxHeartbeats 800000 in
theorem multiplier_compression_cfc_energy_le (μ : Measure X)
    (U : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (q : X → ℝ)
    (Q F : Lp ℂ ⊤ μ) (hQ : (Q : X → ℂ) =ᵐ[μ] fun x => (q x:ℂ))
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hF : (F : X → ℂ) =ᵐ[μ] fun x => (f (q x):ℂ))
    (hc : IsCompactOperator ((adjoint U.toContinuousLinearMap).comp
      ((boundedMultiplier μ Q).comp U.toContinuousLinearMap)))
    {ι : Type*} (b : HilbertBasis ι ℂ H) :
    let C := (adjoint U.toContinuousLinearMap).comp ((boundedMultiplier μ Q).comp U.toContinuousLinearMap)
    hilbertSchmidtEnergy ((boundedMultiplier μ F).comp U.toContinuousLinearMap -
      U.toContinuousLinearMap.comp (cfc (p := IsSelfAdjoint) f C)) b ≤
      ENNReal.ofReal ((L:ℝ)^2) * hilbertSchmidtEnergy
        (compressionOffDiagonal U (boundedMultiplier μ Q)) b := by
  let M := boundedMultiplier μ Q
  let C := (adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)
  have hM : IsSelfAdjoint M := by
    apply boundedMultiplier_isSelfAdjoint_of_real
    filter_upwards [hQ] with x hq
    change conj (Q x) = Q x
    rw [hq]
    exact Complex.conj_ofReal _
  have hC : IsSelfAdjoint C := isometric_compression_isSelfAdjoint U M hM
  let a := compactEigenbasis C hc hC
  let T := (boundedMultiplier μ F).comp U.toContinuousLinearMap -
    U.toContinuousLinearMap.comp (cfc (p := IsSelfAdjoint) f C)
  let S := compressionOffDiagonal U M
  have hcol (i : CompactEigenIndex C) : ‖T (a i)‖ ≤ (L:ℝ) * ‖S (a i)‖ := by
    let v := U (a i)
    have hreal : i.1 = (i.1.re:ℂ) :=
      (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj C hc hC i)).symm
    have hce : cfc (p := IsSelfAdjoint) f C (a i) = (f i.1.re:ℂ) • a i :=
      cfc_real_selfAdjoint_eigen C hC (compactEigenbasis_eigen C hc hC i)
        (a.orthonormal.ne_zero i) hf.continuous
    have hTe : T (a i) = boundedMultiplier μ F v - (f i.1.re:ℂ) • v := by
      simp only [T,sub_apply,comp_apply,hce,map_smul,v]
      rfl
    have hSe : S (a i) = boundedMultiplier μ Q v - (i.1.re:ℂ) • v := by
      change M (U (a i)) - U (C (a i)) = _
      rw [compactEigenbasis_eigen C hc hC, map_smul, hreal]
      rfl
    rw [hTe,hSe]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (boundedMultiplier μ F v) ((f i.1.re:ℂ) • v),
      Lp.coeFn_sub (boundedMultiplier μ Q v) ((i.1.re:ℂ) • v),
      boundedMultiplier_coeFn μ F v,boundedMultiplier_coeFn μ Q v,
      Lp.coeFn_smul (f i.1.re:ℂ) v,Lp.coeFn_smul (i.1.re:ℂ) v,hF,hQ]
      with x ht hs ht' hs' htf hsq hfx hqx
    rw [ht,hs]
    change ‖boundedMultiplier μ F v x - ((f i.1.re:ℂ) • v) x‖ ≤
      (L:ℝ) * ‖boundedMultiplier μ Q v x - ((i.1.re:ℂ) • v) x‖
    rw [ht',hs',htf,hsq,hfx,hqx]
    change ‖(f (q x):ℂ) * v x - (f i.1.re:ℂ) * v x‖ ≤
      (L:ℝ) * ‖(q x:ℂ) * v x - (i.1.re:ℂ) * v x‖
    rw [← sub_mul,← sub_mul,← Complex.ofReal_sub,← Complex.ofReal_sub,
      norm_mul,norm_mul,← mul_assoc,Complex.norm_real,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hf.norm_sub_le (q x) i.1.re) (norm_nonneg _)
  change hilbertSchmidtEnergy T b ≤ ENNReal.ofReal ((L:ℝ)^2) * hilbertSchmidtEnergy S b
  rw [hilbertSchmidtEnergy_basis_independent T b a,hilbertSchmidtEnergy_basis_independent S b a]
  unfold hilbertSchmidtEnergy
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro i
  change ENNReal.ofReal (‖T (a i)‖^2) ≤
    ENNReal.ofReal ((L:ℝ)^2) * ENNReal.ofReal (‖S (a i)‖^2)
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hcol i) 2)

set_option maxHeartbeats 800000 in
/-- Exact factor one half for the full-frequency extension. -/
theorem multiplier_compression_cfc_extension_energy_le (μ : Measure X)
    (U : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (q : X → ℝ)
    (Q F : Lp ℂ ⊤ μ) (hQ : (Q : X → ℂ) =ᵐ[μ] fun x => (q x:ℂ))
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hF : (F : X → ℂ) =ᵐ[μ] fun x => (f (q x):ℂ))
    (hc : IsCompactOperator ((adjoint U.toContinuousLinearMap).comp
      ((boundedMultiplier μ Q).comp U.toContinuousLinearMap)))
    {ι κ : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ (Lp ℂ 2 μ)) :
    let P := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
    let C := (adjoint U.toContinuousLinearMap).comp ((boundedMultiplier μ Q).comp U.toContinuousLinearMap)
    hilbertSchmidtEnergy ((boundedMultiplier μ F).comp P -
      U.toContinuousLinearMap.comp ((cfc (p := IsSelfAdjoint) f C).comp
        (adjoint U.toContinuousLinearMap))) c ≤
      ENNReal.ofReal ((L:ℝ)^2/2) * hilbertSchmidtEnergy
        (P.comp (boundedMultiplier μ Q) - (boundedMultiplier μ Q).comp P) c := by
  let M := boundedMultiplier μ Q
  have hM : IsSelfAdjoint M := by
    apply boundedMultiplier_isSelfAdjoint_of_real
    filter_upwards [hQ] with x hq
    change conj (Q x) = Q x
    rw [hq]
    exact Complex.conj_ofReal _
  change hilbertSchmidtEnergy ((boundedMultiplier μ F).comp
    (U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)) -
    U.toContinuousLinearMap.comp ((cfc (p := IsSelfAdjoint) f
      ((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap))).comp
        (adjoint U.toContinuousLinearMap))) c ≤
    ENNReal.ofReal ((L:ℝ)^2/2) * hilbertSchmidtEnergy
      ((U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)).comp M -
        M.comp (U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap))) c
  rw [compression_commutator_energy U M hM b c]
  have hfactor : ENNReal.ofReal ((L:ℝ)^2/2) * 2 = ENNReal.ofReal ((L:ℝ)^2) := by
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [← mul_assoc,hfactor]
  have hext :
      (boundedMultiplier μ F).comp (U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)) -
        U.toContinuousLinearMap.comp ((cfc (p := IsSelfAdjoint) f
          ((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap))).comp
            (adjoint U.toContinuousLinearMap)) =
      ((boundedMultiplier μ F).comp U.toContinuousLinearMap -
        U.toContinuousLinearMap.comp (cfc (p := IsSelfAdjoint) f
          ((adjoint U.toContinuousLinearMap).comp (M.comp U.toContinuousLinearMap)))).comp
            (adjoint U.toContinuousLinearMap) := by
    rw [sub_comp]
    simp only [comp_assoc]
  rw [hext,hilbertSchmidtEnergy_comp_isometry_adjoint _ U b c]
  exact multiplier_compression_cfc_energy_le μ U q Q F hQ hf hF hc b

end HighDimPolya

end
end

/-! ## Shifted scalar compression CFC and linear trace comparison

The generic compactness and representation premises are discharged by the
literal shifted symbol. A uniform commutator estimate follows separately.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

local instance shiftedCompressionDomainCfc {d : ℕ} (Ω : Set (Ambient d)) :
    ContinuousFunctionalCalculus ℝ (ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω) IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ (ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω)
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω)

def shiftedTrialSymbolTop {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  shiftedTestLpTop E t R e r LipschitzWith.id rfl

def shiftedTrialSymbolTwo {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (he : Function.Injective e) (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  shiftedTestLpTwo E t R e he hscale r LipschitzWith.id rfl

lemma shiftedTrialSymbolTop_coeFn {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    (shiftedTrialSymbolTop E t R e r : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (liftedTrialSymbol E t R e r ξ:ℂ) :=
  shiftedTestLpTop_coeFn E t R e r LipschitzWith.id rfl

lemma shiftedTrialSymbolTwo_coeFn {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (he : Function.Injective e) (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d) :
    (shiftedTrialSymbolTwo E t R e he hscale r : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (liftedTrialSymbol E t R e r ξ:ℂ) :=
  shiftedTestLpTwo_coeFn E t R e he hscale r LipschitzWith.id rfl

def shiftedSymbolCompression {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  domainMultiplierCompression hs (shiftedTrialSymbolTop E t R e r)

lemma shiftedSymbolMultiplier_isSelfAdjoint {d K : ℕ}
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    IsSelfAdjoint (boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSymbolTop E t R e r)) := by
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [shiftedTrialSymbolTop_coeFn E t R e r] with ξ hξ
  change conj (shiftedTrialSymbolTop E t R e r ξ) = shiftedTrialSymbolTop E t R e r ξ
  rw [hξ]
  exact Complex.conj_ofReal _

lemma shiftedSymbolCompression_isSelfAdjoint {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    IsSelfAdjoint (shiftedSymbolCompression hs E t R e r) :=
  isometric_compression_isSelfAdjoint (domainFourierIsometry hs) _
    (shiftedSymbolMultiplier_isSelfAdjoint E t R e r)

lemma shiftedSymbolCompression_compact {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d) :
    IsCompactOperator (shiftedSymbolCompression hs E t R e r) := by
  let h := shiftedTrialSymbolTwo E t R e he hscale r
  have heq : weightedDomainFourier Ω h =
      (boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSymbolTop E t R e r)).comp
        (domainFourierIsometry hs).toContinuousLinearMap :=
    weightedDomainFourier_eq_bounded hs h _
      ((shiftedTrialSymbolTwo_coeFn E t R e he hscale r).trans
        (shiftedTrialSymbolTop_coeFn E t R e r).symm)
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable ι := hilbertBasis_countable_of_separable b
  have hc : IsCompactOperator (weightedDomainFourier Ω h) :=
    isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b
      (l2KernelEvaluation_hilbertSchmidtEnergy_lt_top _ _ _ b)
  change IsCompactOperator ((adjoint (domainFourierIsometry hs).toContinuousLinearMap).comp
    ((boundedMultiplier _ _).comp (domainFourierIsometry hs).toContinuousLinearMap))
  rw [← heq]
  exact hc.clm_comp _

def shiftedSymbolExtendedCfc {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    (f : ℝ → ℝ) : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (domainFourierIsometry hs).toContinuousLinearMap.comp
    ((cfc (p := IsSelfAdjoint) f (shiftedSymbolCompression hs E t R e r)).comp
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap))

set_option maxHeartbeats 800000 in
theorem shiftedSymbol_cfc_energy_commutator {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (h0 : f 0 = 0)
    {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d)
      (shiftedTestLpTop E t R e r hf h0)).comp (domainFourierProjection hs) -
        shiftedSymbolExtendedCfc hs E t R e r f) c ≤
      ENNReal.ofReal ((L:ℝ)^2/2) *
        hilbertSchmidtEnergy (fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)) c := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  exact multiplier_compression_cfc_extension_energy_le (angularFrequencyMeasure d)
    (domainFourierIsometry hs) (liftedTrialSymbol E t R e r)
    (shiftedTrialSymbolTop E t R e r) (shiftedTestLpTop E t R e r hf h0)
    (shiftedTrialSymbolTop_coeFn E t R e r) hf (shiftedTestLpTop_coeFn E t R e r hf h0)
    (shiftedSymbolCompression_compact hs E t R e he hscale r) b c

lemma shiftedSymbol_commutator_energy_lt_top {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d)
    {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)) c < ⊤ := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable ι := hilbertBasis_countable_of_separable b
  have hreal : (star (shiftedTrialSymbolTop E t R e r) : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      shiftedTrialSymbolTop E t R e r := by
    filter_upwards [shiftedTrialSymbolTop_coeFn E t R e r] with ξ hξ
    change conj (shiftedTrialSymbolTop E t R e r ξ) = shiftedTrialSymbolTop E t R e r ξ
    rw [hξ]
    exact Complex.conj_ofReal _
  have hb := fourierMultiplierCommutator_energy_le hs
    (shiftedTrialSymbolTwo E t R e he hscale r) (shiftedTrialSymbolTop E t R e r)
    ((shiftedTrialSymbolTwo_coeFn E t R e he hscale r).trans
      (shiftedTrialSymbolTop_coeFn E t R e r).symm) hreal b c
  exact hb.trans_lt (ENNReal.mul_lt_top (by norm_num)
    (ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) Set.univ)
      ENNReal.ofReal_lt_top))

lemma shiftedSymbol_cfc_error_energy_lt_top {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (h0 : f 0 = 0)
    {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d)
      (shiftedTestLpTop E t R e r hf h0)).comp (domainFourierProjection hs) -
        shiftedSymbolExtendedCfc hs E t R e r f) c < ⊤ :=
  (shiftedSymbol_cfc_energy_commutator hs E t R e he hscale r hf h0 c).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (shiftedSymbol_commutator_energy_lt_top hs E t R e he hscale r c))

set_option maxHeartbeats 1000000 in
/-- The compression CFC linear term is compared with the exact
f(q)PD integral. Both energies are proved finite before taking `toReal`.
The remaining uniform analytic commutator and midpoint bounds are separate. -/
theorem shiftedSymbol_cfc_linear_trace_error {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (h0 : f 0 = 0)
    {κ : Type*} [Countable κ]
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let D := shiftedTrialDifference hs E t R hR e r
    |(∑' i,Complex.re ⟪c i,(shiftedSymbolExtendedCfc hs E t R e r f).comp D (c i)⟫_ℂ) -
      (∫ ξ,∫ η,shiftedLinearTraceKernel E t R e r f ξ η Ω
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d)| ≤
      Real.sqrt (((L:ℝ)^2/2) *
        (hilbertSchmidtEnergy (fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)) c).toReal) *
        Real.sqrt (hilbertSchmidtEnergy D c).toReal := by
  let D := shiftedTrialDifference hs E t R hR e r
  let M := (boundedMultiplier (angularFrequencyMeasure d) (shiftedTestLpTop E t R e r hf h0)).comp
    (domainFourierProjection hs)
  let C := shiftedSymbolExtendedCfc hs E t R e r f
  let Δ := M-C
  let J := fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)
  have hD : hilbertSchmidtEnergy D c < ⊤ :=
    shiftedTrialDifference_energy_lt_top hs E t R hR e he hscale r c
  have hJ : hilbertSchmidtEnergy J c < ⊤ :=
    shiftedSymbol_commutator_energy_lt_top hs E t R e he hscale r c
  have hΔ : hilbertSchmidtEnergy Δ c < ⊤ :=
    shiftedSymbol_cfc_error_energy_lt_top hs E t R e he hscale r hf h0 c
  have hfin : ENNReal.ofReal ((L:ℝ)^2/2) * hilbertSchmidtEnergy J c < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ
  have hEr : (hilbertSchmidtEnergy Δ c).toReal ≤
      ((L:ℝ)^2/2) * (hilbertSchmidtEnergy J c).toReal := by
    have h := ENNReal.toReal_mono hfin.ne
      (shiftedSymbol_cfc_energy_commutator hs E t R e he hscale r hf h0 c)
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h
  have hsM := shiftedTrialDifference_real_diagonal_summable hs E t R hR e he hscale r M c
  have hsC := shiftedTrialDifference_real_diagonal_summable hs E t R hR e he hscale r C c
  have htr : (∑' i,Complex.re ⟪c i,M.comp D (c i)⟫_ℂ) -
      (∑' i,Complex.re ⟪c i,C.comp D (c i)⟫_ℂ) =
      ∑' i,Complex.re ⟪c i,Δ.comp D (c i)⟫_ℂ := by
    rw [← hsM.tsum_sub hsC]
    apply tsum_congr
    intro i
    simp only [Δ,sub_comp,sub_apply,inner_sub_right,Complex.sub_re]
    rfl
  have htrace := hilbertSchmidt_pair_real_trace_bound Δ D c hΔ hD
  rw [← htr,abs_sub_comm] at htrace
  have hi : (∑' i,Complex.re ⟪c i,M.comp D (c i)⟫_ℂ) =
      ∫ ξ,∫ η,shiftedLinearTraceKernel E t R e r f ξ η Ω
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d :=
    (shiftedTrial_test_multiplier_linear_trace hs E t R hR e he hscale r hf h0 c).2.2.2
  rw [hi] at htrace
  exact htrace.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEr) (Real.sqrt_nonneg _))

end HighDimPolya

end
end

/-! ## CFC under the isometric inclusion, including the zero complement -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

local instance isometricExtensionCfcH :
    ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

local instance isometricExtensionCfcG :
    ContinuousFunctionalCalculus ℝ (G →L[ℂ] G) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

/-- This is nonunital: the identity maps to the range projection. -/
def isometricExtensionHom (U : H →ₗᵢ[ℂ] G) :
    (H →L[ℂ] H) →⋆ₙₐ[ℂ] (G →L[ℂ] G) where
  toFun T := U.toContinuousLinearMap.comp (T.comp (adjoint U.toContinuousLinearMap))
  map_zero' := by simp
  map_add' S T := by simp only [add_comp, comp_add]
  map_mul' S T := by
    apply ContinuousLinearMap.ext
    intro v
    change U (S (T (adjoint U.toContinuousLinearMap v))) =
      U (S (adjoint U.toContinuousLinearMap (U (T (adjoint U.toContinuousLinearMap v)))))
    rw [isometric_inclusion_adjoint_left_inverse]
  map_smul' z T := by simp only [smul_comp, comp_smul, MonoidHom.id_apply]
  map_star' T := by
    change U.toContinuousLinearMap.comp ((adjoint T).comp (adjoint U.toContinuousLinearMap)) =
      adjoint (U.toContinuousLinearMap.comp (T.comp (adjoint U.toContinuousLinearMap)))
    rw [adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]

lemma isometricExtensionHom_continuous (U : H →ₗᵢ[ℂ] G) :
    Continuous (isometricExtensionHom U) := by
  change Continuous (fun T : H →L[ℂ] H =>
    U.toContinuousLinearMap.comp (T.comp (adjoint U.toContinuousLinearMap)))
  fun_prop

lemma isometricExtensionHom_isSelfAdjoint (U : H →ₗᵢ[ℂ] G)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (isometricExtensionHom U T) := by
  change star (isometricExtensionHom U T) = isometricExtensionHom U T
  rw [← map_star, hT.star_eq]

/-- `f 0 = 0` makes the full-space CFC vanish on the orthogonal
complement. No spectral identification is assumed. -/
theorem isometricExtensionHom_cfc (U : H →ₗᵢ[ℂ] G)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) :
    isometricExtensionHom U (cfc (p := IsSelfAdjoint) f T) =
      cfc (p := IsSelfAdjoint) f (isometricExtensionHom U T) := by
  have h := (isometricExtensionHom U).map_cfcₙ f T hf.continuousOn h0
    (isometricExtensionHom_continuous U) hT
    (isometricExtensionHom_isSelfAdjoint U T hT)
  simpa only [cfcₙ_eq_cfc (hf0 := h0)] using h

lemma isometricExtensionHom_compact (U : H →ₗᵢ[ℂ] G)
    (T : H →L[ℂ] H) (hT : IsCompactOperator T) :
    IsCompactOperator (isometricExtensionHom U T) :=
  (hT.comp_clm (adjoint U.toContinuousLinearMap)).clm_comp U.toContinuousLinearMap

end HighDimPolya

end
end

/-! ## The sqrt(q) P sqrt(q) versus P q P bridge

The weighted square-root commutator is controlled through its literal
Fourier row. No spectral equality or Hilbert--Schmidt estimate is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

lemma sqrt_difference_weight_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| * Real.sqrt y ≤ |x-y| := by
  have he : x-y = (Real.sqrt x-Real.sqrt y) * (Real.sqrt x+Real.sqrt y) := by
    nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy]
  rw [he, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)

def weightedFourierCommutatorRow {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d)) (ξ : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  adjoint (boundedMultiplier (angularFrequencyMeasure d) w) (fourierCommutatorRow hs w ξ)

lemma weightedFourierCommutatorRow_aestronglyMeasurable {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    AEStronglyMeasurable (weightedFourierCommutatorRow hs w) (angularFrequencyMeasure d) :=
  (adjoint (boundedMultiplier (angularFrequencyMeasure d) w)).continuous.comp_aestronglyMeasurable
    (fourierCommutatorRow_aestronglyMeasurable hs w)

lemma weightedFourierCommutator_row_coeFn {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d)) (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ((fourierMultiplierCommutator hs w).comp (boundedMultiplier _ w) v : Ambient d → ℂ)
      =ᵐ[angularFrequencyMeasure d] fun ξ => ⟪weightedFourierCommutatorRow hs w ξ,v⟫_ℂ := by
  refine (fourierMultiplierCommutator_row_coeFn hs w (boundedMultiplier _ w v)).mono fun ξ hξ => ?_
  change fourierMultiplierCommutator hs w (boundedMultiplier _ w v) ξ =
    ⟪adjoint (boundedMultiplier (angularFrequencyMeasure d) w)
      (fourierCommutatorRow hs w ξ),v⟫_ℂ
  rw [hξ, adjoint_inner_left]

lemma weightedFourierCommutatorRow_coeFn {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d)) (ξ : Ambient d) :
    (weightedFourierCommutatorRow hs w ξ : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun η => conj ((w η-w ξ) * w η * domainFourierIndicator Ω (ξ-η)) := by
  rw [weightedFourierCommutatorRow, boundedMultiplier_adjoint]
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) (star w)
    (fourierCommutatorRow hs w ξ), Lp.coeFn_star w, fourierCommutatorRow_coeFn hs w ξ]
      with η hm hw hrow
  change boundedMultiplier (angularFrequencyMeasure d) (star w) (fourierCommutatorRow hs w ξ) η = _
  simp only [Pi.star_apply] at hw
  rw [hm,hw,hrow]
  change conj (w η) * conj ((w η-w ξ) * domainFourierIndicator Ω (ξ-η)) = _
  simp only [map_mul]
  ring

set_option maxHeartbeats 800000 in
theorem weighted_sqrt_commutator_energy_le {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (q : Ambient d → ℝ) (hq : ∀ ξ, 0 ≤ q ξ)
    (Q w : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : (Q : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (q ξ:ℂ))
    (hw : (w : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (Real.sqrt (q ξ):ℂ))
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy ((fourierMultiplierCommutator hs w).comp (boundedMultiplier _ w)) b ≤
      hilbertSchmidtEnergy (fourierMultiplierCommutator hs Q) b := by
  rw [hilbertSchmidtEnergy_eq_lintegral_kernel _ _ b _
    (weightedFourierCommutatorRow_aestronglyMeasurable hs w)
    (weightedFourierCommutator_row_coeFn hs w), fourierMultiplierCommutator_energy_row]
  apply lintegral_mono_ae
  filter_upwards [hQ,hw] with ξ hQξ hwξ
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [weightedFourierCommutatorRow_coeFn hs w ξ,
    fourierCommutatorRow_coeFn hs Q ξ,hQ,hw] with η hleft hright hQη hwη
  change ‖weightedFourierCommutatorRow hs w ξ η‖ ≤ ‖fourierCommutatorRow hs Q ξ η‖
  rw [hleft,hright,Complex.norm_conj,Complex.norm_conj,hwη,hwξ,hQη,hQξ]
  rw [← Complex.ofReal_sub,← Complex.ofReal_sub,norm_mul,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := sqrt_difference_weight_le (hq ξ) (hq η)
  rw [abs_sub_comm (Real.sqrt (q ξ)),abs_sub_comm (q ξ)] at h
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

local instance squareRootFrequencyCfc (d : ℕ) :
    ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

lemma rangeProjection_energy_comp_le (U : H →ₗᵢ[ℂ] G) (T : G →L[ℂ] G)
    {ι : Type*} (b : HilbertBasis ι ℂ G) :
    hilbertSchmidtEnergy ((U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)).comp T) b ≤
      hilbertSchmidtEnergy T b := by
  unfold hilbertSchmidtEnergy
  apply tsum_le_tsum
  intro i
  apply ENNReal.ofReal_le_ofReal
  change ‖U (adjoint U.toContinuousLinearMap (T (b i)))‖^2 ≤ ‖T (b i)‖^2
  rw [LinearIsometry.norm_map]
  have h := sq_nonneg ‖T (b i)-U (adjoint U.toContinuousLinearMap (T (b i)))‖
  rw [isometric_inclusion_variance_norm] at h
  linarith only [h]

lemma shiftedTrialSqrtMultiplier_sq {d K : ℕ}
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    (boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r)).comp
      (boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r)) =
      boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSymbolTop E t R e r) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d)
    (shiftedTrialSqrtLp E t R e r)
    (boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r) v),
    boundedMultiplier_coeFn (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r) v,
    boundedMultiplier_coeFn (angularFrequencyMeasure d) (shiftedTrialSymbolTop E t R e r) v,
    shiftedTrialSqrtLp_coeFn E t R e r,shiftedTrialSymbolTop_coeFn E t R e r]
      with ξ hww hw hq hsqrt hsymbol
  change boundedMultiplier _ _ (boundedMultiplier _ _ v) ξ = boundedMultiplier _ _ v ξ
  rw [hww,hw,hq,hsqrt,hsymbol,← mul_assoc,← Complex.ofReal_mul,← sq,
    Real.sq_sqrt (liftedTrialSymbol_pos E t R e r ξ).le]

set_option maxHeartbeats 800000 in
/-- A coarse constant four suffices; the q commutator is retained. -/
theorem shiftedTrial_sqrt_compression_energy_le {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (shiftedTrialProjectionCompression hs E t R e r -
      isometricExtensionHom (domainFourierIsometry hs) (shiftedSymbolCompression hs E t R e r)) b ≤
      4 * hilbertSchmidtEnergy (fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)) b := by
  let P := domainFourierProjection hs
  let M := boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r)
  let Q := boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSymbolTop E t R e r)
  let Jw := fourierMultiplierCommutator hs (shiftedTrialSqrtLp E t R e r)
  let J := fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)
  have hP : P.comp P = P := by
    apply ContinuousLinearMap.ext
    intro v
    change domainFourierIsometry hs (adjoint (domainFourierIsometry hs).toContinuousLinearMap
      (domainFourierIsometry hs (adjoint (domainFourierIsometry hs).toContinuousLinearMap v))) = _
    rw [isometric_inclusion_adjoint_left_inverse]
    rfl
  have he : shiftedTrialProjectionCompression hs E t R e r -
      isometricExtensionHom (domainFourierIsometry hs) (shiftedSymbolCompression hs E t R e r) =
      -Jw.comp M + P.comp J := by
    change M.comp (P.comp M) - P.comp (Q.comp P) = _
    change M.comp (P.comp M) - P.comp (Q.comp P) =
      -(P.comp M-M.comp P).comp M + P.comp (P.comp Q-Q.comp P)
    rw [sub_comp,comp_sub]
    simp only [comp_assoc]
    rw [← comp_assoc P P Q,hP,show M.comp M = Q from shiftedTrialSqrtMultiplier_sq E t R e r]
    abel
  have h1 : hilbertSchmidtEnergy (-Jw.comp M) b ≤ hilbertSchmidtEnergy J b := by
    rw [← neg_one_smul ℂ (Jw.comp M),hilbertSchmidtEnergy_smul]
    simp only [norm_neg,norm_one,one_pow,ENNReal.ofReal_one,one_mul]
    exact weighted_sqrt_commutator_energy_le hs (liftedTrialSymbol E t R e r)
      (fun ξ => (liftedTrialSymbol_pos E t R e r ξ).le) _ _
      (shiftedTrialSymbolTop_coeFn E t R e r) (shiftedTrialSqrtLp_coeFn E t R e r) b
  have h2 : hilbertSchmidtEnergy (P.comp J) b ≤ hilbertSchmidtEnergy J b :=
    rangeProjection_energy_comp_le (domainFourierIsometry hs) J b
  rw [he]
  exact (hilbertSchmidtEnergy_add_le _ _ b).trans
    ((mul_le_mul' (le_refl 2) (add_le_add h1 h2)).trans_eq (by ring))

lemma shiftedSymbolExtendedCfc_eq_cfc {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) :
    shiftedSymbolExtendedCfc hs E t R e r f =
      cfc (p := IsSelfAdjoint) f
        (isometricExtensionHom (domainFourierIsometry hs) (shiftedSymbolCompression hs E t R e r)) :=
  isometricExtensionHom_cfc (domainFourierIsometry hs) _
    (shiftedSymbolCompression_isSelfAdjoint hs E t R e r) hf h0

set_option maxHeartbeats 1000000 in
/-- Trace estimate for `f(sqrt(q) P sqrt(q)) - f(q)P`.
The explicit factor nine is uniform in the dimension. -/
theorem shiftedTrial_sqrt_cfc_energy_le {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (h0 : f 0 = 0)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (cfc (p := IsSelfAdjoint) f
      (shiftedTrialProjectionCompression hs E t R e r) -
      (boundedMultiplier (angularFrequencyMeasure d) (shiftedTestLpTop E t R e r hf h0)).comp
        (domainFourierProjection hs)) b ≤
      ENNReal.ofReal (9*(L:ℝ)^2) *
        hilbertSchmidtEnergy (fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)) b := by
  let A := shiftedTrialProjectionCompression hs E t R e r
  let C := shiftedSymbolExtendedCfc hs E t R e r f
  let T := (boundedMultiplier (angularFrequencyMeasure d) (shiftedTestLpTop E t R e r hf h0)).comp
    (domainFourierProjection hs)
  let Q := isometricExtensionHom (domainFourierIsometry hs) (shiftedSymbolCompression hs E t R e r)
  let J := fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)
  have h1 : hilbertSchmidtEnergy (cfc (p := IsSelfAdjoint) f A-C) b ≤
      ENNReal.ofReal (4*(L:ℝ)^2) * hilbertSchmidtEnergy J b := by
    change hilbertSchmidtEnergy (cfc (p := IsSelfAdjoint) f A-
      shiftedSymbolExtendedCfc hs E t R e r f) b ≤ _
    rw [shiftedSymbolExtendedCfc_eq_cfc hs E t R e r hf.continuous h0]
    have h := compact_cfc_hilbertSchmidtEnergy_le A Q
      (shiftedTrialProjectionCompression_compact hs E t R e he hscale r)
      (shiftedTrialProjectionCompression_positive hs E t R e r).isSelfAdjoint
      (isometricExtensionHom_compact (domainFourierIsometry hs) _
        (shiftedSymbolCompression_compact hs E t R e he hscale r))
      (isometricExtensionHom_isSelfAdjoint (domainFourierIsometry hs) _
        (shiftedSymbolCompression_isSelfAdjoint hs E t R e r)) hf b
    apply h.trans
    have hsqrt := shiftedTrial_sqrt_compression_energy_le hs E t R e r b
    have hh := mul_le_mul' (le_refl (ENNReal.ofReal ((L:ℝ)^2))) hsqrt
    convert hh using 1
    rw [← mul_assoc,← ENNReal.ofReal_ofNat (n := 4),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    ring
  have h2 : hilbertSchmidtEnergy (C-T) b ≤
      ENNReal.ofReal ((L:ℝ)^2/2) * hilbertSchmidtEnergy J b := by
    have heq : C-T = -(T-C) := by abel
    rw [heq,← neg_one_smul ℂ (T-C),hilbertSchmidtEnergy_smul]
    simp only [norm_neg,norm_one,one_pow,ENNReal.ofReal_one,one_mul]
    exact shiftedSymbol_cfc_energy_commutator hs E t R e he hscale r hf h0 b
  have heq : cfc (p := IsSelfAdjoint) f A-T =
      (cfc (p := IsSelfAdjoint) f A-C)+(C-T) := by abel
  change hilbertSchmidtEnergy (cfc (p := IsSelfAdjoint) f A-T) b ≤ _
  rw [heq]
  apply (hilbertSchmidtEnergy_add_le _ _ b).trans
  apply (mul_le_mul' (le_refl 2) (add_le_add h1 h2)).trans_eq
  have hc : (2:ℝ≥0∞) *
      (ENNReal.ofReal (4*(L:ℝ)^2)+ENNReal.ofReal ((L:ℝ)^2/2)) =
      ENNReal.ofReal (9*(L:ℝ)^2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [← add_mul,← mul_assoc,hc]

set_option maxHeartbeats 1000000 in
/-- The scalar square-root CFC linear trace is compared with the
source's exact chord kernel. Energies are finite before `toReal` is used. -/
theorem shiftedTrial_sqrt_cfc_linear_trace_error {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (h0 : f 0 = 0)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let A := shiftedTrialProjectionCompression hs E t R e r
    let D := shiftedTrialDifference hs E t R hR e r
    |(∑' i,Complex.re ⟪b i,(cfc (p := IsSelfAdjoint) f A).comp D (b i)⟫_ℂ) -
      (∫ ξ,∫ η,shiftedLinearTraceKernel E t R e r f ξ η Ω
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d)| ≤
      Real.sqrt (9*(L:ℝ)^2 *
        (hilbertSchmidtEnergy (fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)) b).toReal) *
        Real.sqrt (hilbertSchmidtEnergy D b).toReal := by
  let A := shiftedTrialProjectionCompression hs E t R e r
  let D := shiftedTrialDifference hs E t R hR e r
  let F := cfc (p := IsSelfAdjoint) f A
  let T := (boundedMultiplier (angularFrequencyMeasure d) (shiftedTestLpTop E t R e r hf h0)).comp
    (domainFourierProjection hs)
  let J := fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)
  have hD : hilbertSchmidtEnergy D b < ⊤ :=
    shiftedTrialDifference_energy_lt_top hs E t R hR e he hscale r b
  have hE : hilbertSchmidtEnergy (F-T) b ≤ ENNReal.ofReal (9*(L:ℝ)^2) *
      hilbertSchmidtEnergy J b :=
    shiftedTrial_sqrt_cfc_energy_le hs E t R e he hscale r hf h0 b
  have hfin : ENNReal.ofReal (9*(L:ℝ)^2) * hilbertSchmidtEnergy J b < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (shiftedSymbol_commutator_energy_lt_top hs E t R e he hscale r b)
  have hEr : (hilbertSchmidtEnergy (F-T) b).toReal ≤
      9*(L:ℝ)^2 * (hilbertSchmidtEnergy J b).toReal := by
    have h := ENNReal.toReal_mono hfin.ne hE
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h
  have hsF := shiftedTrialDifference_real_diagonal_summable hs E t R hR e he hscale r F b
  have hsT := shiftedTrialDifference_real_diagonal_summable hs E t R hR e he hscale r T b
  have htr : (∑' i,Complex.re ⟪b i,F.comp D (b i)⟫_ℂ) -
      (∑' i,Complex.re ⟪b i,T.comp D (b i)⟫_ℂ) =
      ∑' i,Complex.re ⟪b i,(F-T).comp D (b i)⟫_ℂ := by
    rw [← hsF.tsum_sub hsT]
    apply tsum_congr
    intro i
    simp only [sub_comp,sub_apply,inner_sub_right,Complex.sub_re]
    rfl
  have htrace := hilbertSchmidt_pair_real_trace_bound (F-T) D b (hE.trans_lt hfin) hD
  rw [← htr] at htrace
  have hi := (shiftedTrial_test_multiplier_linear_trace hs E t R hR e he hscale r hf h0 b).2.2.2
  change (∑' i,Complex.re ⟪b i,T.comp D (b i)⟫_ℂ) = _ at hi
  rw [hi] at htrace
  exact htrace.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEr) (Real.sqrt_nonneg _))

end HighDimPolya

end
end

/-! ## The lifted smooth trace comparison

The D energy and the chord-kernel linear trace are now bounded uniformly.
The remaining actual q commutator is displayed in the conclusion. This is
not the full lifted trace lemma or either final Dirichlet theorem.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal

local instance smoothLiftedFrequencyCfc (d : ℕ) :
    ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

set_option maxHeartbeats 1000000 in
/-- Full spectral sums of the two compact operators, with all
multiplicity indices. Every term involving D has an unconditional bound.
The q commutator is the remaining actual analytic quantity, not a premise. -/
theorem shiftedTrial_smooth_spectral_trace_bound {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2) (hRne : R ≠ 0)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {f f' : ℝ → ℝ} {M L : ℝ≥0}
    (hLip : LipschitzWith M f) (h0 : f 0 = 0)
    (hd : ∀ x,HasDerivAt f (f' x) x) (hLip' : LipschitzWith L f') (h0' : f' 0 = 0)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x,|f' x| ≤ B) :
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    let E : ℝ := ((n+K:ℕ):ℝ)/2
    let hscale' : 2 ≤ R^2*profileRatio t := by rw [hR]; nlinarith only [hscale]
    let A := shiftedTrialScalarCompression Ω E t R hRne e he hscale' r
    let S := shiftedTrialProjectionCompression hs E t R e r
    let b := compactEigenbasis S (shiftedTrialProjectionCompression_compact hs E t R e he hscale' r)
      (shiftedTrialProjectionCompression_positive hs E t R e r).isSelfAdjoint
    let Wα := weylTerm Ω E*heatDeficit Ω E
    let Dbound := liftedDifferenceEnergyConstant t/(K:ℝ)^2*Wα
    let J := fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)
    |(∑' i : CompactEigenIndex A,f i.1.re)-(∑' j : CompactEigenIndex S,f j.1.re)| ≤
      B*liftedLinearTraceConstant t/(K:ℝ)*Wα +
        Real.sqrt (9*(L:ℝ)^2*(hilbertSchmidtEnergy J b).toReal)*Real.sqrt Dbound +
        (L:ℝ)/2*Dbound := by
  dsimp only
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let E : ℝ := ((n+K:ℕ):ℝ)/2
  have hscale' : 2 ≤ R^2*profileRatio t := by rw [hR]; nlinarith only [hscale]
  let A := shiftedTrialScalarCompression Ω E t R hRne e he hscale' r
  let S := shiftedTrialProjectionCompression hs E t R e r
  let b := compactEigenbasis S (shiftedTrialProjectionCompression_compact hs E t R e he hscale' r)
    (shiftedTrialProjectionCompression_positive hs E t R e r).isSelfAdjoint
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : Countable (CompactEigenIndex S) := hilbertBasis_countable_of_separable b
  let D := shiftedTrialDifference hs E t R hRne e r
  let J := fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)
  let Wα := weylTerm Ω E*heatDeficit Ω E
  let Dbound := liftedDifferenceEnergyConstant t/(K:ℝ)^2*Wα
  let T := ∑' j : CompactEigenIndex S,Complex.re
    ⟪b j,(cfc (p := IsSelfAdjoint) f' S).comp D (b j)⟫_ℂ
  let G := ∫ ξ,∫ η,shiftedLinearTraceKernel E t R e r f' ξ η Ω
    ∂angularFrequencyMeasure (n+K) ∂angularFrequencyMeasure (n+K)
  have hDen := shiftedTrialDifference_energy_uniform hn hK t R hR hscale hdim
    e he r hr hs hp hf b
  change hilbertSchmidtEnergy D b ≤ ENNReal.ofReal
    (liftedDifferenceEnergyConstant t/(K:ℝ)^2*weylTerm Ω E*heatDeficit Ω E) at hDen
  have hDbEq : liftedDifferenceEnergyConstant t/(K:ℝ)^2*weylTerm Ω E*heatDeficit Ω E =
      Dbound := by dsimp [Dbound,Wα]; ring
  rw [hDbEq] at hDen
  have hDr : (hilbertSchmidtEnergy D b).toReal ≤ Dbound := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDen
    have hDb : 0 ≤ Dbound := by
      have hd0 : 0 < n+K := by omega
      have hα := (heatDeficit_bounds hd0 hs hp hf
        (half_pos (show (0:ℝ) < (n+K:ℕ) by exact_mod_cast hd0))).1.le
      have hW : 0 ≤ weylTerm Ω E := by
        convert mul_nonneg (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)
          (radialWeylDensity_pos hd0).le using 1
        dsimp [E]
        unfold weylTerm radialWeylDensity
        ring
      exact mul_nonneg (div_nonneg (liftedDifferenceEnergyConstant_nonneg t) (sq_nonneg _))
        (mul_nonneg hW hα)
    change (hilbertSchmidtEnergy D b).toReal ≤ ENNReal.toReal (ENNReal.ofReal Dbound) at h
    rwa [ENNReal.toReal_ofReal hDb] at h
  have hT := (shiftedTrial_spectral_trace_taylor hs E t R hRne e he hscale' r
    hLip h0 hd hLip').2
  change |(∑' i : CompactEigenIndex A,f i.1.re)-
    (∑' j : CompactEigenIndex S,f j.1.re)-T| ≤
      (L:ℝ)/2*(hilbertSchmidtEnergy D b).toReal at hT
  have hC := shiftedTrial_sqrt_cfc_linear_trace_error hs E t R hRne e he hscale' r hLip' h0' b
  change |T-G| ≤ Real.sqrt (9*(L:ℝ)^2*(hilbertSchmidtEnergy J b).toReal)*
    Real.sqrt (hilbertSchmidtEnergy D b).toReal at hC
  have hG := shiftedTrial_test_multiplier_linear_trace_uniform hn hK t R hR hscale hdim
    e he r hr hs hp hf hLip' h0' hB hbound b
  change |∑' i,Complex.re ⟪b i,((boundedMultiplier (angularFrequencyMeasure (n+K))
    (shiftedTestLpTop E t R e r hLip' h0')).comp (domainFourierProjection hs)).comp D (b i)⟫_ℂ| ≤
    B*(liftedLinearTraceConstant t/(K:ℝ)*weylTerm Ω E*heatDeficit Ω E) at hG
  have htrace := (shiftedTrial_test_multiplier_linear_trace hs E t R hRne e he hscale'
    r hLip' h0' b).2.2.2
  rw [htrace] at hG
  change |G| ≤ B*(liftedLinearTraceConstant t/(K:ℝ)*weylTerm Ω E*heatDeficit Ω E) at hG
  have hTb := hT.trans (mul_le_mul_of_nonneg_left hDr (by positivity : (0:ℝ) ≤ (L:ℝ)/2))
  have hCb := hC.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDr)
    (Real.sqrt_nonneg _))
  have hTG : |T| ≤ Real.sqrt (9*(L:ℝ)^2*(hilbertSchmidtEnergy J b).toReal)*
      Real.sqrt Dbound + B*liftedLinearTraceConstant t/(K:ℝ)*Wα := by
    have hh := (abs_add_le (T-G) G).trans (add_le_add hCb hG)
    rw [sub_add_cancel] at hh
    convert hh using 1; dsimp [Wα]; ring
  change |(∑' i : CompactEigenIndex A,f i.1.re)-
    (∑' j : CompactEigenIndex S,f j.1.re)| ≤ _
  have hall := (abs_add_le
    ((∑' i : CompactEigenIndex A,f i.1.re)-(∑' j : CompactEigenIndex S,f j.1.re)-T) T).trans
      (add_le_add hTb hTG)
  rw [sub_add_cancel] at hall
  convert hall using 1; ring

end HighDimPolya

end
end

/-! ## Cutoff spectral traces of the two factor products

Nonzero eigenspaces are identified by the factor and its adjoint. The
threshold equivalence preserves multiplicity and equality at the threshold.
Kernel contributions vanish because the supplied test vanishes near zero.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Set
open scoped InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

lemma positive_compactEigenIndex_nonneg (A : H →L[ℂ] H) (hc : IsCompactOperator A)
    (hA : A.IsPositive) (i : CompactEigenIndex A) : 0 ≤ i.1.re := by
  let a := compactEigenbasis A hc hA.isSelfAdjoint
  have hh := hA.re_inner_nonneg_right (a i)
  have he : A (a i)=i.1 • a i := compactEigenbasis_eigen A hc hA.isSelfAdjoint i
  change 0 ≤ Complex.re ⟪a i,A (a i)⟫_ℂ at hh
  rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K,a.orthonormal.norm_eq_one] at hh
  change 0 ≤ (i.1*(1:ℂ)^2).re at hh
  simpa only [one_pow,mul_one] using hh

set_option maxHeartbeats 800000 in
theorem compact_cutoff_trace_adjoint_products (T : H →L[ℂ] G) (hc : IsCompactOperator T)
    {f : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hzero : ∀ x,|x| < s → f x=0) :
    (∑' i : CompactEigenIndex ((adjoint T).comp T),f i.1.re)=
      ∑' i : CompactEigenIndex (T.comp (adjoint T)),f i.1.re := by
  let A := (adjoint T).comp T
  let B := T.comp (adjoint T)
  have hsA : Function.support (fun i : CompactEigenIndex A => f i.1.re) ⊆
      {i | s ≤ i.1.re} := by
    intro i hi
    by_contra hh
    have hn := positive_compactEigenIndex_nonneg A (hc.clm_comp _)
      (isPositive_adjoint_comp_self T) i
    exact hi (hzero i.1.re (by rw [abs_of_nonneg hn]; exact lt_of_not_ge hh))
  have hsB : Function.support (fun i : CompactEigenIndex B => f i.1.re) ⊆
      {i | s ≤ i.1.re} := by
    intro i hi
    by_contra hh
    have hn := positive_compactEigenIndex_nonneg B (hc.comp_clm _)
      (isPositive_self_comp_adjoint T) i
    exact hi (hzero i.1.re (by rw [abs_of_nonneg hn]; exact lt_of_not_ge hh))
  rw [← tsum_subtype_eq_of_support_subset hsA,← tsum_subtype_eq_of_support_subset hsB]
  exact (adjointProductThresholdEquiv T hc hs).tsum_eq (fun i => f i.val.1.re)

end HighDimPolya

end
end

/-! ## The lifted trace versus the scalar interpolated endpoint

The q_B commutator is bounded by the interpolation at u=1.
The square-root factor products have the same nonzero spectral traces,
with multiplicities. The remaining lifted Taylor error is therefore
controlled by explicit constants depending only on t, K and the test.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped InnerProductSpace ENNReal NNReal ContDiff SchwartzMap

lemma liftedInterpolationSymbol_one {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r x : Ambient d) :
    liftedInterpolationSymbol E t R e r 1 x=liftedTrialSymbol E t R e r x := by
  rw [liftedInterpolationSymbol_eq]
  ring

lemma liftedInterpolationSymbolTop_one {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    liftedInterpolationSymbolTop E t R e r 1=shiftedTrialSymbolTop E t R e r := by
  apply Lp.ext
  filter_upwards [liftedInterpolationSymbolTop_coeFn E t R e r 1,
    shiftedTrialSymbolTop_coeFn E t R e r] with x hG hq
  rw [hG,hq,liftedInterpolationSymbol_one]

theorem shiftedTrial_commutator_upper_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(8/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K)))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs
      (shiftedTrialSymbolTop (((n+K:ℕ):ℝ)/2) t R e r)) b ≤
      ENNReal.ofReal (liftedInterpolationTranslationConstant t*
        weylTerm Ω (((n+K:ℕ):ℝ)/2)*heatDeficit Ω (((n+K:ℕ):ℝ)/2)) := by
  have ht := liftedInterpolation_commutator_upper_uniform hn hK t R hR hscale hdim
    e he r hr 1 (by norm_num) (by norm_num) hs hp hf b
  dsimp only at ht
  rw [liftedInterpolationSymbolTop_one] at ht
  exact ht

set_option maxHeartbeats 800000 in
/-- The sqrt(q)P sqrt(q) and PqP trace equality. The proof uses
the square-root Fourier factor, not a selected spectral family. -/
theorem shiftedTrial_squareRoot_spectral_trace {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2*profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {s : ℝ} (hs0 : 0 < s) (hzero : ∀ x,|x| < s → f x=0) :
    (∑' i : CompactEigenIndex (shiftedTrialProjectionCompression hs E t R e r),f i.1.re)=
    ∑' i : CompactEigenIndex (domainFourierProjection hs*
      boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSymbolTop E t R e r)*
        domainFourierProjection hs),f i.1.re := by
  let P := domainFourierProjection hs
  let M := boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSqrtLp E t R e r)
  let Q := boundedMultiplier (angularFrequencyMeasure d) (shiftedTrialSymbolTop E t R e r)
  let F := M.comp P
  have hP : adjoint P=P := (isSelfAdjoint_iff').mp (domainFourierProjection_isSelfAdjoint hs)
  have hM : adjoint M=M := by
    rw [boundedMultiplier_adjoint,shiftedTrialSqrtLp_star]
  have hPP : P.comp P=P := domainFourierProjection_idempotent hs
  have hF : IsCompactOperator F := by
    have ht := (shiftedTrialProjectionFactor_compact hs E t R e he hscale r).comp_clm
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap)
    change IsCompactOperator ((M.comp (domainFourierIsometry hs).toContinuousLinearMap).comp
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap)) at ht
    dsimp only [F,P,domainFourierProjection]
    simpa only [comp_assoc] using ht
  have hleft : F.comp (adjoint F)=shiftedTrialProjectionCompression hs E t R e r := by
    rw [show adjoint F=P.comp M by rw [adjoint_comp,hP,hM]]
    change (M.comp P).comp (P.comp M)=M.comp (P.comp M)
    rw [comp_assoc,← comp_assoc P P M,hPP]
  have hright : (adjoint F).comp F=P*Q*P := by
    rw [show adjoint F=P.comp M by rw [adjoint_comp,hP,hM]]
    change (P.comp M).comp (M.comp P)=(P.comp Q).comp P
    rw [comp_assoc,← comp_assoc M M P,shiftedTrialSqrtMultiplier_sq,comp_assoc]
  have ht := compact_cutoff_trace_adjoint_products F hF hs0 hzero
  rw [hleft,hright] at ht
  exact ht.symm

def liftedSmoothTraceCoefficient (t : ℝ) (K : ℕ) (L : ℝ≥0) (B : ℝ) : ℝ :=
  B*liftedLinearTraceConstant t/(K:ℝ)+
    Real.sqrt (9*(L:ℝ)^2*liftedInterpolationTranslationConstant t)*
      Real.sqrt (liftedDifferenceEnergyConstant t/(K:ℝ)^2)+
    (L:ℝ)/2*(liftedDifferenceEnergyConstant t/(K:ℝ)^2)

set_option maxHeartbeats 1200000 in
/-- The lifted/sqrt scalar spectral Taylor error, with no
unbounded analytic quantity or commutator premise remaining. -/
theorem shiftedTrial_smooth_spectral_trace_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2) (hRne : R ≠ 0)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {f f' : ℝ → ℝ} {M L : ℝ≥0} (hLip : LipschitzWith M f) (h0 : f 0=0)
    (hd : ∀ x,HasDerivAt f (f' x) x) (hLip' : LipschitzWith L f') (h0' : f' 0=0)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x,|f' x| ≤ B) :
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    let E : ℝ := ((n+K:ℕ):ℝ)/2
    let hscale' : 2 ≤ R^2*profileRatio t := by
      have hlarge : 128 ≤ (K:ℝ)*profileRatio t := (div_le_iff₀ (profileRatio_pos t)).mp
        (by rw [show 128/profileRatio t=8*(16/profileRatio t) by ring]; linarith only [hscale])
      rw [hR]; nlinarith only [hlarge]
    let A := shiftedTrialScalarCompression Ω E t R hRne e he hscale' r
    let S := shiftedTrialProjectionCompression hs E t R e r
    |(∑' i : CompactEigenIndex A,f i.1.re)-(∑' j : CompactEigenIndex S,f j.1.re)| ≤
      liftedSmoothTraceCoefficient t K L B*(weylTerm Ω E*heatDeficit Ω E) := by
  dsimp only
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let E : ℝ := ((n+K:ℕ):ℝ)/2
  have hlarge : 128 ≤ (K:ℝ)*profileRatio t := (div_le_iff₀ (profileRatio_pos t)).mp
    (by rw [show 128/profileRatio t=8*(16/profileRatio t) by ring]; linarith only [hscale])
  have h64 : 64 ≤ (K:ℝ)*profileRatio t := by linarith only [hlarge]
  have hscale' : 2 ≤ R^2*profileRatio t := by rw [hR]; nlinarith only [h64]
  have hscale8 : 8*(8/profileRatio t+1) ≤ (K:ℝ) := by
    have hh := div_le_div_of_nonneg_right (by norm_num : (8:ℝ) ≤ 16) (profileRatio_pos t).le
    nlinarith only [hscale,hh]
  let S := shiftedTrialProjectionCompression hs E t R e r
  let b := compactEigenbasis S (shiftedTrialProjectionCompression_compact hs E t R e he hscale' r)
    (shiftedTrialProjectionCompression_positive hs E t R e r).isSelfAdjoint
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : Countable (CompactEigenIndex S) := hilbertBasis_countable_of_separable b
  let Wα := weylTerm Ω E*heatDeficit Ω E
  have hd0 : 0 < n+K := by omega
  have hW : 0 ≤ Wα := by
    have hα := (heatDeficit_bounds hd0 hs hp hf
      (half_pos (show (0:ℝ) < (n+K:ℕ) by exact_mod_cast hd0))).1.le
    have hweyl : 0 ≤ weylTerm Ω E := by
      change 0 ≤ weylTerm Ω (((n+K:ℕ):ℝ)/2)
      convert mul_nonneg (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)
        (radialWeylDensity_pos hd0).le using 1
      unfold weylTerm radialWeylDensity
      ring
    exact mul_nonneg hweyl hα
  have hJ := shiftedTrial_commutator_upper_uniform hn hK t R hR hscale8 hdim e he r hr hs hp hf b
  have hJr : (hilbertSchmidtEnergy (fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)) b).toReal ≤
      liftedInterpolationTranslationConstant t*Wα := by
    have heq : liftedInterpolationTranslationConstant t*weylTerm Ω E*heatDeficit Ω E=
        liftedInterpolationTranslationConstant t*Wα := by dsimp [Wα]; ring
    change hilbertSchmidtEnergy (fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)) b ≤
      ENNReal.ofReal (liftedInterpolationTranslationConstant t*weylTerm Ω E*heatDeficit Ω E) at hJ
    rw [heq] at hJ
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ
    rwa [ENNReal.toReal_ofReal (mul_nonneg (liftedInterpolationTranslationConstant_nonneg t) hW)] at hh
  have ht := shiftedTrial_smooth_spectral_trace_bound hn hK t R hR hRne h64 hdim
    e he r hr hs hp hf hLip h0 hd hLip' h0' hB hbound
  dsimp only at ht
  apply ht.trans
  have hdrop := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hJr (by positivity : 0 ≤ 9*(L:ℝ)^2)))
      (Real.sqrt_nonneg (liftedDifferenceEnergyConstant t/(K:ℝ)^2*Wα))
  have heq : Real.sqrt (9*(L:ℝ)^2*(liftedInterpolationTranslationConstant t*Wα))*
      Real.sqrt (liftedDifferenceEnergyConstant t/(K:ℝ)^2*Wα)=
      Real.sqrt (9*(L:ℝ)^2*liftedInterpolationTranslationConstant t)*
        Real.sqrt (liftedDifferenceEnergyConstant t/(K:ℝ)^2)*Wα := by
    rw [← mul_assoc,Real.sqrt_mul (mul_nonneg (by positivity : 0 ≤ 9*(L:ℝ)^2)
        (liftedInterpolationTranslationConstant_nonneg t)),
      Real.sqrt_mul (div_nonneg (liftedDifferenceEnergyConstant_nonneg t) (sq_nonneg _))]
    calc _ = Real.sqrt (9*(L:ℝ)^2*liftedInterpolationTranslationConstant t)*
        Real.sqrt (liftedDifferenceEnergyConstant t/(K:ℝ)^2)*(Real.sqrt Wα)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hW]
  rw [heq] at hdrop
  change B*liftedLinearTraceConstant t/(K:ℝ)*Wα+
    Real.sqrt (9*(L:ℝ)^2*(hilbertSchmidtEnergy
      (fourierMultiplierCommutator hs (shiftedTrialSymbolTop E t R e r)) b).toReal)*
      Real.sqrt (liftedDifferenceEnergyConstant t/(K:ℝ)^2*Wα)+
    (L:ℝ)/2*(liftedDifferenceEnergyConstant t/(K:ℝ)^2*Wα) ≤
      liftedSmoothTraceCoefficient t K L B*Wα
  dsimp [liftedSmoothTraceCoefficient]
  nlinarith only [hdrop]

set_option maxHeartbeats 1400000 in
/-- Comparing the lifted relative trace to the shifted scalar q₁
trace using the two endpoint replacements. The smooth test supplies the
Lipschitz and derivative bounds. -/
theorem actual_lifted_to_shifted_scalar_relative_trace {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K))))
    (f : ℝ → ℝ) (hc : HasCompactSupport (deriv f)) (hd : ContDiff ℝ ∞ f)
    {s : ℝ} (hs0 : 0 < s) (hzero : ∀ x,|x| < s → f x=0) :
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    let E : ℝ := ((n+K:ℕ):ℝ)/2
    let hscale' : 2 ≤ R^2*profileRatio t := by
      have hlarge : 128 ≤ (K:ℝ)*profileRatio t := (div_le_iff₀ (profileRatio_pos t)).mp
        (by rw [show 128/profileRatio t=8*(16/profileRatio t) by ring]; linarith only [hscale])
      rw [hR]; nlinarith only [hlarge]
    let hRne : R ≠ 0 := by
      intro hz
      rw [hz,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hR
      have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
      linarith only [hR,hk]
    let A := shiftedTrialScalarCompression Ω E t R hRne e he hscale' r
    ∃ (L : ℝ≥0) (B : ℝ),LipschitzWith L (deriv f) ∧ 0 ≤ B ∧
      Summable (fun i : CompactEigenIndex A => f i.1.re) ∧
      Integrable (fun x => f (liftedTrialSymbol E t R e r x)) (angularFrequencyMeasure (n+K)) ∧
      |((∑' i : CompactEigenIndex A,f i.1.re)-
          realVolume Ω*(∫ x,f (liftedTrialSymbol E t R e r x) ∂angularFrequencyMeasure (n+K)))-
        actualInterpolationRelativeTrace hs E t R e r f 0| ≤
        (liftedSmoothTraceCoefficient t K L B+
          scalarReplacementTraceCoefficient t K
            (realCompactSchwartzTest (deriv f) hc (contDiff_infty_iff_deriv.mp hd).2) L)*
          (weylTerm Ω E*heatDeficit Ω E) := by
  dsimp only
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let E : ℝ := ((n+K:ℕ):ℝ)/2
  have hlarge : 128 ≤ (K:ℝ)*profileRatio t := (div_le_iff₀ (profileRatio_pos t)).mp
    (by rw [show 128/profileRatio t=8*(16/profileRatio t) by ring]; linarith only [hscale])
  have hscale' : 2 ≤ R^2*profileRatio t := by rw [hR]; nlinarith only [hlarge]
  have hRne : R ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hR
    have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
    linarith only [hR,hk]
  let A := shiftedTrialScalarCompression Ω E t R hRne e he hscale' r
  let S := shiftedTrialProjectionCompression hs E t R e r
  obtain ⟨M,hM⟩ := realSmooth_compactDerivative_lipschitz f hc hd
  obtain ⟨L,hL,hreplacement⟩ := lifted_scalarReplacement_endpoint hn hK t R hR hscale hdim
    e he r hr hs hp hf b f hc hd hs0 hzero
  have hcder : Continuous (deriv f) := hd.continuous_deriv (by simp)
  obtain ⟨x,hx⟩ := hcder.norm.exists_forall_ge_of_hasCompactSupport hc.norm
  let B := ‖deriv f x‖
  have hB : 0 ≤ B := norm_nonneg _
  have hbound (y : ℝ) : |deriv f y| ≤ B := by
    set_option backward.isDefEq.respectTransparency false in
      simpa only [B,Real.norm_eq_abs] using hx y
  have h0 : f 0=0 := hzero 0 (by simpa using hs0)
  have hder (y : ℝ) : HasDerivAt f (deriv f y) y := ((hd.differentiable (by simp)) y).hasDerivAt
  have h0' : deriv f 0=0 := cutoff_derivative_zero hder hzero 0 (by simpa using hs0)
  have hsum := shiftedTrialScalar_test_summable Ω E t R hRne e he hscale' r hM h0
  have hi := integrable_liftedInterpolation_test E t R e he hscale' r 1 hM h0
  simp_rw [liftedInterpolationSymbol_one] at hi
  refine ⟨L,B,hL,hB,hsum,hi,?_⟩
  have hmain := shiftedTrial_smooth_spectral_trace_uniform hn hK t R hR hRne hscale hdim
    e he r hr hs hp hf hM h0 hder hL h0' hB hbound
  dsimp only at hmain
  have hrel : actualInterpolationRelativeTrace hs E t R e r f 1=
      (∑' i : CompactEigenIndex S,f i.1.re)-
        realVolume Ω*(∫ x,f (liftedTrialSymbol E t R e r x) ∂angularFrequencyMeasure (n+K)) := by
    have hspec := shiftedTrial_squareRoot_spectral_trace hs E t R e he hscale' r hs0 hzero
    dsimp only [actualInterpolationRelativeTrace]
    rw [liftedInterpolationSymbolTop_one,← hspec]
    simp_rw [liftedInterpolationSymbol_one]
    rfl
  have hall := (abs_add_le
    ((∑' i : CompactEigenIndex A,f i.1.re)-(∑' j : CompactEigenIndex S,f j.1.re))
    (actualInterpolationRelativeTrace hs E t R e r f 1-
      actualInterpolationRelativeTrace hs E t R e r f 0)).trans (add_le_add hmain hreplacement)
  rw [hrel] at hall
  change |((∑' i : CompactEigenIndex A,f i.1.re)-
      realVolume Ω*(∫ x,f (liftedTrialSymbol E t R e r x) ∂angularFrequencyMeasure (n+K)))-
      actualInterpolationRelativeTrace hs E t R e r f 0| ≤
    (liftedSmoothTraceCoefficient t K L B+
      scalarReplacementTraceCoefficient t K
        (realCompactSchwartzTest (deriv f) hc (contDiff_infty_iff_deriv.mp hd).2) L)*
      (weylTerm Ω E*heatDeficit Ω E)
  change |(∑' i : CompactEigenIndex A,f i.1.re)-(∑' j : CompactEigenIndex S,f j.1.re)+
      ((∑' i : CompactEigenIndex S,f i.1.re)-
        realVolume Ω*(∫ x,f (liftedTrialSymbol E t R e r x) ∂angularFrequencyMeasure (n+K))-
        actualInterpolationRelativeTrace hs E t R e r f 0)| ≤
    liftedSmoothTraceCoefficient t K L B*(weylTerm Ω E*heatDeficit Ω E)+
      scalarReplacementTraceCoefficient t K
        (realCompactSchwartzTest (deriv f) hc (contDiff_infty_iff_deriv.mp hd).2) L*
          (weylTerm Ω E*heatDeficit Ω E) at hall
  convert hall using 1 <;> ring_nf

end HighDimPolya

end
end

/-! ## Full nonzero spectral traces under an isometric inclusion

The maps on eigenspaces are the inclusion and its adjoint. The extra
kernel in the ambient Hilbert space contributes zero for the supplied
test. Multiplicity is retained through finite-dimensional eigenspaces.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Module.End Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def isometricExtensionEigenspaceEquiv (U : H →ₗᵢ[ℂ] G) (A : H →L[ℂ] H)
    (μ : ℂ) (hμ : μ≠0) :
    eigenspace A.toLinearMap μ ≃ₗ[ℂ]
      eigenspace (U.toContinuousLinearMap.comp
        (A.comp (adjoint U.toContinuousLinearMap))).toLinearMap μ := by
  let B := U.toContinuousLinearMap.comp (A.comp (adjoint U.toContinuousLinearMap))
  have hU (x : H) : adjoint U.toContinuousLinearMap (U x)=x :=
    isometric_inclusion_adjoint_left_inverse U x
  let F : eigenspace A.toLinearMap μ →ₗ[ℂ] eigenspace B.toLinearMap μ :=
    { toFun := fun x => ⟨U x,by
        apply mem_eigenspace_iff.mpr
        have hx := mem_eigenspace_iff.mp x.property
        change A (x:H)=μ • (x:H) at hx
        change U (A (adjoint U.toContinuousLinearMap (U (x:H))))=μ • U (x:H)
        rw [hU,hx,map_smul]⟩
      map_add' := by intro x y; apply Subtype.ext; exact map_add U (x:H) (y:H)
      map_smul' := by intro z x; apply Subtype.ext; exact map_smul U z (x:H) }
  apply LinearEquiv.ofBijective F
  constructor
  · intro x y hxy
    apply Subtype.ext
    exact U.injective (congrArg Subtype.val hxy)
  · intro y
    have hy := mem_eigenspace_iff.mp y.property
    change U (A (adjoint U.toContinuousLinearMap (y:G)))=μ • (y:G) at hy
    have hA : A (adjoint U.toContinuousLinearMap (y:G))=
        μ • adjoint U.toContinuousLinearMap (y:G) := by
      have he := congrArg (adjoint U.toContinuousLinearMap) hy
      rw [hU,map_smul] at he
      exact he
    have hPy : U (adjoint U.toContinuousLinearMap (y:G))=(y:G) := by
      have he := congrArg (fun z : G => U (adjoint U.toContinuousLinearMap z)) hy
      rw [hU,map_smul,map_smul] at he
      exact (smul_right_injective G hμ) (he.symm.trans hy)
    refine ⟨⟨adjoint U.toContinuousLinearMap y,mem_eigenspace_iff.mpr hA⟩,?_⟩
    exact Subtype.ext hPy

set_option maxHeartbeats 1200000 in
/-- The complete cutoff spectral trace of A equals that of U A U*.
Only the extra zero eigenspace is discarded by the test. -/
theorem compact_cutoff_trace_isometric_extension (U : H →ₗᵢ[ℂ] G)
    (A : H →L[ℂ] H) (hcA : IsCompactOperator A) (hA : A.IsPositive)
    {f : ℝ → ℝ} {s : ℝ} (hs : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    (∑' i : CompactEigenIndex A,f i.1.re)=
      ∑' i : CompactEigenIndex (U.toContinuousLinearMap.comp
        (A.comp (adjoint U.toContinuousLinearMap))),f i.1.re := by
  let B := U.toContinuousLinearMap.comp (A.comp (adjoint U.toContinuousLinearMap))
  have hcB : IsCompactOperator B := (hcA.comp_clm _).clm_comp _
  have hB : B.IsPositive := hA.conj_adjoint U.toContinuousLinearMap
  have hne (μ : ℂ) (hμ : s≤μ.re) : μ≠0 := by
    intro hz
    rw [hz,Complex.zero_re] at hμ
    exact (not_le_of_gt hs) hμ
  let e (μ : ℂ) (hμ : s≤μ.re) : compactEigenspaceIndex A μ ≃ compactEigenspaceIndex B μ :=
    compactEigenspaceIndexEquiv A B hcA hA.isSelfAdjoint hcB hB.isSelfAdjoint hs μ hμ
      (isometricExtensionEigenspaceEquiv U A μ (hne μ hμ))
  let E : {i : CompactEigenIndex A | s ≤ i.1.re} ≃
      {i : CompactEigenIndex B | s ≤ i.1.re} :=
    { toFun := fun i => ⟨⟨i.val.1,e i.val.1 i.property i.val.2⟩,i.property⟩
      invFun := fun i => ⟨⟨i.val.1,(e i.val.1 i.property).symm i.val.2⟩,i.property⟩
      left_inv := by
        intro i
        apply Subtype.ext
        simp only [Equiv.symm_apply_apply]
        exact Sigma.eta i.val
      right_inv := by
        intro i
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply]
        exact Sigma.eta i.val }
  have hsA : Function.support (fun i : CompactEigenIndex A => f i.1.re) ⊆
      {i | s ≤ i.1.re} := by
    intro i hi
    by_contra hh
    have hn := positive_compactEigenIndex_nonneg A hcA hA i
    exact hi (hzero i.1.re (by rw [abs_of_nonneg hn]; exact lt_of_not_ge hh))
  have hsB : Function.support (fun i : CompactEigenIndex B => f i.1.re) ⊆
      {i | s ≤ i.1.re} := by
    intro i hi
    by_contra hh
    have hn := positive_compactEigenIndex_nonneg B hcB hB i
    exact hi (hzero i.1.re (by rw [abs_of_nonneg hn]; exact lt_of_not_ge hh))
  rw [← tsum_subtype_eq_of_support_subset hsA,← tsum_subtype_eq_of_support_subset hsB]
  exact E.tsum_eq (fun i => f i.val.1.re)

theorem compact_cutoff_trace_unitary_conjugation (U : H ≃ₗᵢ[ℂ] G)
    (A : H →L[ℂ] H) (hcA : IsCompactOperator A) (hA : A.IsPositive)
    {f : ℝ → ℝ} {s : ℝ} (hs : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    (∑' i : CompactEigenIndex A,f i.1.re)=
      ∑' i : CompactEigenIndex (U.conjStarAlgEquiv A),f i.1.re := by
  have he := compact_cutoff_trace_isometric_extension U.toLinearIsometry A hcA hA hs hzero
  have hB : U.toLinearIsometry.toContinuousLinearMap.comp
      (A.comp (adjoint U.toLinearIsometry.toContinuousLinearMap))=U.conjStarAlgEquiv A := by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply,← U.adjoint_eq_symm]
    rfl
  rw [hB] at he
  exact he

end HighDimPolya

end
end
