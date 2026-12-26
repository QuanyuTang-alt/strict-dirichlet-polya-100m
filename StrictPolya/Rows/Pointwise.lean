/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.Fields
public import StrictPolya.Rows.Shares
import Mathlib.Tactic

/-! # The trial inequality before averaging -/

/-! ## Integral cost of each derivative field on the central trial -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ} {Ω : Set (Ambient d)}

private theorem two_le_of_sq_le_mul {x A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : x^2 ≤ A*B) : 2*x ≤ A+B := by
  have he : (2*x)^2 ≤ (A+B)^2 := by nlinarith only [h,sq_nonneg (A-B)]
  exact le_of_sq_le_sq he (add_nonneg hA hB)

theorem weighted_young {q r l γ b w : ℝ} (h : q^2 = r*l) (hr : 0 ≤ r)
    (hγ : 0 ≤ γ) (hb : l*w^2 ≤ γ*b^2) (u z : ℂ) :
    2 * (⟪(q:ℂ) * ((w:ℂ) * u),z⟫_ℂ).re ≤ γ * (r*‖u‖^2) + b^2 * ‖z‖^2 := by
  apply le_trans (mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm _).trans (norm_inner_le_norm ((q:ℂ) * ((w:ℂ) * u)) z)) (by norm_num : (0:ℝ) ≤ 2))
  apply two_le_of_sq_le_mul (by positivity) (by positivity)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,h]
  convert mul_le_mul_of_nonneg_right hb (show 0 ≤ r*‖u‖^2*‖z‖^2 by positivity) using 1 <;> ring

namespace Shift
variable (a : Shift d)

theorem weighted_young_ae {u φ : Frequency d} (hu : IsLift u φ) {γ : ℝ} (hγ : 0 ≤ γ)
    (b : RealSymbol d) (hb : ∀ ξ, a.Λ ξ * jetWeight ξ ^ 2 ≤ γ * b ξ ^ 2) (z : Frequency d) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d,
      2 * (⟪(a.q.op u - u : Frequency d) ξ,z ξ⟫_ℂ).re ≤
        γ * (a.slack ξ * ‖φ ξ‖^2) + b ξ^2 * ‖z ξ‖^2 := by
  filter_upwards [hu,a.q.coeFn u,Lp.coeFn_sub (a.q.op u) u] with ξ hl hq hu'
  rw [hu',Pi.sub_apply,hq,← sub_one_mul,hl]
  simpa only [Complex.ofReal_sub,Complex.ofReal_one] using
    weighted_young (a.q_sq ξ) (a.slack_nonneg ξ) hγ (hb ξ) (φ ξ) (z ξ)

theorem weighted_young_integral {u φ : Frequency d} (hu : IsLift u φ)
    (hi : Integrable (fun ξ => a.gap ξ * ‖φ ξ‖^2) (angularFrequencyMeasure d))
    {γ : ℝ} (hγ : 0 ≤ γ) (b : RealSymbol d)
    (hb : ∀ ξ, a.Λ ξ * jetWeight ξ ^ 2 ≤ γ * b ξ ^ 2) (z : Frequency d) :
    2 * (⟪a.q.op u - u,z⟫_ℂ).re ≤ γ * a.gain φ + ‖b.op z‖^2 := by
  have h₁ := L2.integrable_inner (𝕜 := ℂ) (a.q.op u - u) z
  have h₂ := (a.slack_integral φ hi).1.const_mul γ
  have h₃ := op_norm_integrable b z
  rw [L2.inner_def,← RCLike.re_eq_complex_re,← integral_re h₁,gain,op_norm_sq,← integral_const_mul,← integral_const_mul,
    ← integral_add h₂ h₃]
  exact integral_mono_ae (h₁.re.const_mul 2) (h₂.add h₃) (a.weighted_young_ae hu hγ b hb z)

end Shift

end StrictPolya.Rows
end
end

/-! ## Comparison at the inclusive level on the corrected trial space -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ} {Ω : Set (Ambient d)}

theorem weightedRow_jet (ho : IsOpen Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d)
    (ρ : Ambient d) (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf ((d:ℝ)/2))
    (f : Field d) (i : Step) :
    weightedRow ho.measurableSet hd f i (weightedJet ho hf ρ v hv) = 0 := by
  rw [weightedRow,sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [ContinuousLinearMap.mul_def,comp_apply,weightedSkew_jet,map_zero]

theorem skewRow_of_lift (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) (f : Field d) (i : Step)
    (u v : Frequency d) (he : (reciprocal d).op u = (majorant hd).root.op v) :
    skewRow hs hd f i v = weightedRow hs hd f i u := by
  rw [skewRow,weightedRow,sum_apply,sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [ContinuousLinearMap.mul_def,ContinuousLinearMap.mul_def,comp_apply,comp_apply,
    skew_of_lift hs hd j u v he]

namespace Shift
variable (a : Shift d) (ho : IsOpen Ω) (hf : volume Ω < ⊤)

theorem row_cost (f : Field d) (i : Step)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf ((d:ℝ)/2))
    (x y : Frequency d) (he : (majorant a.hd).root.op x = a.q.op (jet ho.measurableSet a.ρ v))
    {γ : ℝ} (hγ : 0 ≤ γ) (b : RealSymbol d)
    (hb : ∀ ξ, a.Λ ξ * jetWeight ξ ^ 2 ≤ γ * b ξ ^ 2) :
    2 * (⟪skewRow ho.measurableSet a.hd f i x,y⟫_ℂ).re ≤
      γ * a.gain (jet ho.measurableSet a.ρ v) +
        ‖b.op (adjoint (weightedRow ho.measurableSet a.hd f i) y)‖^2 := by
  let u := weightedJet ho hf a.ρ v hv
  have hu := weightedJet_lift ho hf a.ρ v hv
  have he' := (hu.mul a.q).recover.trans he.symm
  have heq : skewRow ho.measurableSet a.hd f i x =
      weightedRow ho.measurableSet a.hd f i (a.q.op u - u) := by
    rw [map_sub,weightedRow_jet,sub_zero]
    exact skewRow_of_lift ho.measurableSet a.hd f i _ _ he'
  rw [heq,← adjoint_inner_right]
  exact a.weighted_young_integral hu (jet_energy ho hf a.ρ v hv).1 hγ b hb _

theorem trial_cost (f : Field d) (γ : Step → ℝ) (b : Step → RealSymbol d)
    (hγ : ∀ i, 0 ≤ γ i) (hγs : ∑ i, γ i = 1)
    (hb : ∀ i ξ, a.Λ ξ * jetWeight ξ ^ 2 ≤ γ i * b i ξ ^ 2)
    (A : AuxTrials a.weights (masks d).system ho.measurableSet)
    (v : a.TrialInput ho hf (masks d) A) :
    let y := a.trialMap ho hf (masks d) A v
    let z := a.weights.T (masks d).system y
    (⟪(base ho.measurableSet a.weights.Γ (masks d).system -
      (corrected ho.measurableSet a.hd f + positiveCorrection ho.measurableSet a.hd f b)) z,z⟫_ℂ).re
        ≤ a.gain (jet ho.measurableSet a.ρ v.1) := by
  intro y z
  rw [a.weights_majorant,show base ho.measurableSet (majorant a.hd) (masks d).system =
      base ho.measurableSet (majorant a.hd) (system d) from rfl,corrected_form,sub_le_iff_le_add]
  have hs : ∑ i, γ i * a.gain (jet ho.measurableSet a.ρ v.1) =
      a.gain (jet ho.measurableSet a.ρ v.1) := by rw [← Finset.sum_mul,hγs,one_mul]
  rw [← hs, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  refine a.row_cost ho hf f i v.1 v.1.property (wStar (system d) z) (z (row a.hd i))
    ?_ (hγ i) (b i) (hb i)
  exact a.trial_central ho hf (masks d) A v

/-- Every choice of fields and diagonal cost satisfying the scalar domination
gives the inclusive trial dimension bound for the actual Dirichlet Laplacian. -/
theorem trial_space_comparison (f : Field d) (γ : Step → ℝ) (b : Step → RealSymbol d)
    (hγ : ∀ i, 0 ≤ γ i) (hγs : ∑ i, γ i = 1)
    (hb : ∀ i ξ, a.Λ ξ * jetWeight ξ ^ 2 ≤ γ i * b i ξ ^ 2) :
    realDirichletCount ho hf ((d:ℝ)/2) +
      ∑ i : Fin (4*d), compactInclusiveCount
        (a.weights.inputCompression (system d) ho.measurableSet (some i)) 1 ≤
      a.weights.count (system d) (corrected ho.measurableSet a.hd f +
        positiveCorrection ho.measurableSet a.hd f b) 1 := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp only [Measure.restrict_apply_univ]; exact hf⟩
  let A := auxTrials a.weights (masks d).system ho.measurableSet
  have hc := (corrected_compact ho.measurableSet a.hd f).add
    (positiveCorrection_compact ho.measurableSet a.hd f b)
  have ha := (corrected_selfAdjoint ho.measurableSet a.hd f).add
    (positiveCorrection_positive ho.measurableSet a.hd f b).isSelfAdjoint
  refine a.trial_comparison ho hf (masks d) A
    (corrected ho.measurableSet a.hd f + positiveCorrection ho.measurableSet a.hd f b) hc ha ?_
  exact a.trial_cost ho hf f γ b hγ hγs hb A

end Shift

end StrictPolya.Rows
end
end

/-! ## The deterministic spectral reduction for each realization -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

variable {d n : ℕ} {Ω : Set (Ambient d)} {z u : Ambient d} {z₀ : ℝ}
  (hs : MeasurableSet Ω) (hd : 100000000 ≤ d)
  (hz : ∀ j : Fin d, |z j| ≤ 1)
  (hu : ∀ j : Fin d, j.val < 1500 → u j ∈ Set.Icc (0:ℝ) 1)
  (hz₀ : |z₀| ≤ 1)

/-- The realized frequency shift, with the parameter bounds built in. -/
def Shift.ofParams : Shift d :=
  ⟨hd,frequencyShift z u,z₀,frequencyShift_bound hz hu,hz₀⟩

def originalDiagonal : Operator d (4*d) :=
  diagonal (base hs (majorant hd) (system d))

def derivativeBase : Operator d (4*d) :=
  corrected hs hd (fields hd)

def derivativeDiagonal : Operator d (4*d) :=
  diagonal (derivativeBase hs hd)

def derivativeOffDiag : Operator d (4*d) :=
  derivativeBase hs hd - derivativeDiagonal hs hd

def derivativeCost : Operator d (4*d) :=
  positiveCorrection hs hd (fields hd) (costSymbol hd hz)

def trialOperator : Operator d (4*d) :=
  derivativeBase hs hd + derivativeCost hs hd hz

theorem derivativeBase_eq :
    derivativeBase hs hd = derivativeDiagonal hs hd + derivativeOffDiag hs hd :=
  (add_sub_cancel _ _).symm

theorem derivativeCost_positive : (derivativeCost hs hd hz).IsPositive :=
  positiveCorrection_positive _ _ _ _

theorem trialOperator_selfAdjoint : IsSelfAdjoint (trialOperator hs hd hz) :=
  (corrected_selfAdjoint hs hd (fields hd)).add (derivativeCost_positive hs hd hz).isSelfAdjoint

theorem trialOperator_compact [IsFiniteMeasure (volume.restrict Ω)] :
    IsCompactOperator (trialOperator hs hd hz) :=
  (corrected_compact hs hd (fields hd)).add (positiveCorrection_compact hs hd (fields hd)
    (costSymbol hd hz))

variable (a : Shift d) (ha : a.ρ = frequencyShift z u)

include ha hu in
theorem realized_cost (i : Step) (ξ : Ambient d) :
    a.Λ ξ * jetWeight ξ ^ 2 ≤ inputShare i * costSymbol a.hd hz i ξ ^ 2 := by
  rw [costSymbol_sq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply le_trans (a.lambda_upper ξ)
  apply lambdaBound_monotone
  rw [Shift.gap,ha]
  exact le_maxGap _ hz hu ξ

variable (ho : IsOpen Ω) (hf : volume Ω < ⊤)

include ha hu in
/-- The inclusive trial-space comparison with the concrete masks, derivative fields,
signs, rowwise maxima and diagonal shares. -/
theorem realized_trial :
    realDirichletCount ho hf ((d:ℝ)/2) +
      ∑ i : Fin (4*d), compactInclusiveCount
        (a.weights.inputCompression (system d) ho.measurableSet (some i)) 1 ≤
      a.weights.count (system d) (trialOperator ho.measurableSet a.hd hz) 1 := by
  rw [trialOperator,derivativeBase,derivativeCost]
  apply a.trial_space_comparison ho hf (fields a.hd) inputShare (costSymbol a.hd hz)
    (fun i => (inputShare_pos i).le) inputShare_sum
  exact realized_cost hz hu a ha

theorem Weights.count_mono (W : Weights d) (S : System d n) {B D : Operator d n}
    (hcB : IsCompactOperator B) (haB : IsSelfAdjoint B)
    (hcD : IsCompactOperator D) (haD : IsSelfAdjoint D)
    (h : ∀ y, (⟪B y,y⟫_ℂ).re ≤ (⟪D y,y⟫_ℂ).re) {t : ℝ} (ht : 0 < t) :
    W.count S B t ≤ W.count S D t := by
  obtain ⟨V,hV,hr,hq⟩ := exists_pairedCompactCountAbove_trial true (W.T S * B * W.T S)
    (W.weighted_compact S hcB) (W.weighted_selfAdjoint S haB) ht
  change Module.finrank ℂ V = W.count S B t at hr
  rw [← hr]
  refine finrank_le_compactInclusiveCount _ (W.weighted_compact S hcD)
    (W.weighted_selfAdjoint S haD) ht _ ?_
  intro y hy
  by_cases he : y = 0
  · simp [he]
  · have h₀ : t * ‖y‖^2 ≤ (⟪(W.T S * B * W.T S) y,y⟫_ℂ).re := hq y hy he
    rw [W.weighted_form] at h₀ ⊢
    exact h₀.trans (h _)

private theorem cancel_inputs {N A B : ℕ} {W S C : ℝ}
    (h : N + A ≤ B) (he : S - C = -W - (A:ℝ)) :
    (N:ℝ)-W ≤ S + (B:ℝ) - C := by
  have h' : (N:ℝ) + A ≤ (B:ℝ) := by exact_mod_cast h
  linarith only [h',he]

include ha hu in
/-- Deterministic comparison before any spectral averaging. -/
theorem deterministic_bound :
    (realDirichletCount ho hf ((d:ℝ)/2) : ℝ) - weylTerm Ω ((d:ℝ)/2) ≤
      a.weights.separated (system d) ho.measurableSet 1 +
        (a.weights.count (system d) (trialOperator ho.measurableSet a.hd hz) 1 : ℝ) -
        (a.weights.count (system d) (originalDiagonal ho.measurableSet a.hd) 1 : ℝ) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  have he := a.weights.separated_sub_count (masks d) ho.measurableSet zero_lt_one
  rw [a.freeCount_eq,← Nat.cast_sum] at he
  dsimp only [originalDiagonal,system]
  rw [a.weights_majorant] at he
  apply cancel_inputs (realized_trial hz hu a ha ho hf)
  exact he

include ha hu in
theorem deterministic_bound_of_majorant (D : Operator d (4*d))
    (hcD : IsCompactOperator D) (haD : IsSelfAdjoint D)
    (h : ∀ y, (⟪trialOperator ho.measurableSet a.hd hz y,y⟫_ℂ).re ≤ (⟪D y,y⟫_ℂ).re) :
    (realDirichletCount ho hf ((d:ℝ)/2) : ℝ) - weylTerm Ω ((d:ℝ)/2) ≤
      a.weights.separated (system d) ho.measurableSet 1 + (a.weights.count (system d) D 1 : ℝ) -
        (a.weights.count (system d) (originalDiagonal ho.measurableSet a.hd) 1 : ℝ) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  apply le_trans (deterministic_bound hz hu a ha ho hf)
  refine sub_le_sub ?_ le_rfl
  exact add_le_add_right (Nat.cast_le.mpr (a.weights.count_mono (system d)
    (trialOperator_compact ho.measurableSet a.hd hz)
    (trialOperator_selfAdjoint ho.measurableSet a.hd hz) hcD haD h zero_lt_one)) _

end StrictPolya.Rows
end
end
