/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.Energy
public import StrictPolya.Rows.Shift
import Mathlib.Tactic

/-! # Trial maps and the correction fields -/

/-! ## The central trial gains the integral of the scalar slack -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 180000

variable {d n : ℕ} {Ω : Set (Ambient d)}

theorem two_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : 2 * (⟪u,v⟫_ℂ).re - ‖v‖^2 ≤ ‖u‖^2 := by
  have h := sq_nonneg ‖u-v‖
  rw [norm_sub_sq (𝕜 := ℂ)] at h
  change 0 ≤ ‖u‖^2 - 2 * (⟪u,v⟫_ℂ).re + ‖v‖^2 at h
  linarith only [h]

theorem op_norm_sq (f : RealSymbol d) (v : Frequency d) :
    ‖f.op v‖^2 = ∫ ξ, f ξ ^ 2 * ‖v ξ‖^2 ∂angularFrequencyMeasure d := by
  rw [sq_norm_L2_eq_integral]
  apply integral_congr_ae
  filter_upwards [f.coeFn v] with ξ he
  rw [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem op_norm_integrable (f : RealSymbol d) (v : Frequency d) :
    Integrable (fun ξ => f ξ ^ 2 * ‖v ξ‖^2) (angularFrequencyMeasure d) := by
  simpa only [RealSymbol.mul_apply, sq] using integrable_quadratic (f*f) v

theorem norm_integrable (v : Frequency d) :
    Integrable (fun ξ => ‖v ξ‖^2) (angularFrequencyMeasure d) := by
  simpa only [RealSymbol.one_apply, one_mul] using integrable_quadratic 1 v

namespace Shift

variable (a : Shift d)

/-- Gain in the uncorrected quadratic form of a central trial. -/
def gain (φ : Frequency d) : ℝ :=
  ∫ ξ, a.slack ξ * ‖φ ξ‖^2 ∂angularFrequencyMeasure d

theorem gain_nonneg (φ : Frequency d) : 0 ≤ a.gain φ :=
  integral_nonneg (fun ξ => mul_nonneg (a.slack_nonneg ξ) (sq_nonneg _))

theorem slack_integral (φ : Frequency d)
    (hi : Integrable (fun ξ => a.gap ξ * ‖φ ξ‖^2) (angularFrequencyMeasure d)) :
    Integrable (fun ξ => a.slack ξ * ‖φ ξ‖^2) (angularFrequencyMeasure d) ∧
    a.gain φ = (2 * (⟪a.q.op φ,φ⟫_ℂ).re - ‖a.ratio.op φ‖^2) -
      (‖φ‖^2 + 0.4523 * ∫ ξ, a.gap ξ * ‖φ ξ‖^2 ∂angularFrequencyMeasure d) := by
  have eq (ξ : Ambient d) :
      a.slack ξ * ‖φ ξ‖^2 = (2 * (a.q ξ * ‖φ ξ‖^2) - a.ratio ξ^2 * ‖φ ξ‖^2) -
        (‖φ ξ‖^2 + 0.4523 * (a.gap ξ * ‖φ ξ‖^2)) := by rw [slack_eq]; ring
  have h₁ := (integrable_quadratic a.q φ).const_mul (2:ℝ)
  have h₂ := op_norm_integrable a.ratio φ
  have h₃ := norm_integrable φ
  have h₄ := hi.const_mul (0.4523:ℝ)
  have h₃₄ : Integrable (fun ξ => ‖φ ξ‖^2 + 0.4523 * (a.gap ξ * ‖φ ξ‖^2))
      (angularFrequencyMeasure d) := h₃.add h₄
  unfold gain
  simp_rw [eq]
  refine ⟨(h₁.sub h₂).sub (h₃.add h₄), ?_⟩
  rw [integral_sub (h₁.sub' h₂) h₃₄, integral_sub h₁ h₂, integral_add h₃ h₄,
    integral_const_mul, integral_const_mul, op_quadratic, op_norm_sq, sq_norm_L2_eq_integral]

theorem central_gain (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf ((d:ℝ)/2)) :
    let φ := jet ho.measurableSet a.ρ v
    ‖a.ratio.op φ‖^2 + a.gain φ ≤ 2 * (⟪a.q.op φ,φ⟫_ℂ).re - ‖φ‖^2 := by
  obtain ⟨hi,he⟩ := jet_energy ho hf a.ρ v hv
  change 0 ≤ ∫ ξ, a.gap ξ * ‖jet ho.measurableSet a.ρ v ξ‖^2 ∂angularFrequencyMeasure d at he
  dsimp only
  rw [(a.slack_integral _ hi).2]
  linarith only [he]

theorem central_injective (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf ((d:ℝ)/2))
    (h : a.ratio.op (jet ho.measurableSet a.ρ v) = 0) : v = 0 := by
  have hq : a.q.op (jet ho.measurableSet a.ρ v) = 0 := by
    rw [q, RealSymbol.op_mul, ContinuousLinearMap.mul_def, comp_apply, h, map_zero]
  have hg := a.central_gain ho hf v hv
  dsimp only at hg
  rw [hq,inner_zero_left,Complex.zero_re,h,norm_zero,jet_norm] at hg
  apply norm_eq_zero.mp
  nlinarith only [hg,a.gain_nonneg (jet ho.measurableSet a.ρ v)]

theorem central_form (ho : IsOpen Ω) (hf : volume Ω < ⊤) (m : Masks d n)
    (v : ComplexDomainL2 Ω) (hv : v ∈ complexDirichletLowSpace ho hf ((d:ℝ)/2)) :
    let φ := jet ho.measurableSet a.ρ v
    ‖a.ratio.op φ‖^2 + a.gain φ ≤
      ‖adjoint (a.weights.inputFactor m.system ho.measurableSet none) (a.ratio.op φ)‖^2 := by
  intro φ
  refine (a.central_gain ho hf v hv).trans ?_
  let U := (domainFourierIsometry ho.measurableSet).toContinuousLinearMap
  have he : adjoint (a.weights.inputFactor m.system ho.measurableSet none) (a.ratio.op φ) =
      adjoint U (a.q.op φ) := by
    rw [Weights.inputFactor, Weights.inputSymbol_none, factor, adjoint_comp,
      RealSymbol.adjoint_op, comp_apply, q, RealSymbol.op_mul, ContinuousLinearMap.mul_def, comp_apply]
  rw [he]
  have h := two_inner_le (adjoint U (a.q.op φ)) (domainModulation Ω a.ρ v)
  rw [adjoint_inner_left,domainModulation_norm] at h
  change 2 * (⟪a.q.op φ,φ⟫_ℂ).re - ‖φ‖^2 ≤ _
  rw [show ‖φ‖ = ‖v‖ from jet_norm _ _ _]
  exact h

end Shift

end StrictPolya.Rows
end
end

/-! ## Injectivity and energy of the trial space before correction -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

variable {d n : ℕ} {Ω : Set (Ambient d)}

/-- The auxiliary finite-dimensional trials at the inclusive level one. -/
structure AuxTrials (W : Weights d) (S : System d n) (hs : MeasurableSet Ω) where
  V : Fin n → Submodule ℂ (ComplexDomainL2 Ω)
  finite : ∀ i, FiniteDimensional ℂ (V i)
  rank : ∀ i, Module.finrank ℂ (V i) = compactInclusiveCount (W.inputCompression S hs (some i)) 1
  lower : ∀ i, ∀ ψ ∈ V i, ‖ψ‖^2 ≤ (⟪W.inputCompression S hs (some i) ψ,ψ⟫_ℂ).re

def auxTrials (W : Weights d) (S : System d n) (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : AuxTrials W S hs := by
  choose V hV hr hl using fun i : Fin n =>
    exists_pairedCompactCountAbove_trial true (W.inputCompression S hs (some i))
      (W.inputCompression_compact S hs (some i))
      (W.inputCompression_positive S hs (some i)).isSelfAdjoint zero_lt_one
  refine ⟨V,hV,hr,fun i ψ hψ => ?_⟩
  by_cases h0 : ψ = 0
  · simp [h0]
  · have hw : 1 * ‖ψ‖^2 ≤ (⟪W.inputCompression S hs (some i) ψ,ψ⟫_ℂ).re :=
      hl i ψ hψ h0
    rwa [one_mul] at hw

namespace AuxTrials
variable {W : Weights d} {S : System d n} {hs : MeasurableSet Ω} (A : AuxTrials W S hs)

theorem bounds (i : Fin n) (ψ : A.V i) :
    let F := W.inputFactor S hs (some i)
    ‖(ψ : ComplexDomainL2 Ω)‖^2 ≤ ‖F ψ‖^2 ∧ ‖F ψ‖^2 ≤ ‖adjoint F (F ψ)‖^2 := by
  intro F
  have h := A.lower i ψ ψ.property
  rw [← W.inputFactor_gram,comp_apply,adjoint_inner_left,← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq] at h
  have hp := two_inner_le (adjoint F (F ψ)) (ψ : ComplexDomainL2 Ω)
  rw [adjoint_inner_left,← RCLike.re_eq_complex_re,inner_self_eq_norm_sq] at hp
  exact ⟨h, by linarith only [h,hp]⟩

theorem ker (i : Fin n) (ψ : A.V i) (h : W.inputFactor S hs (some i) ψ = 0) : ψ = 0 := by
  have hw := (A.bounds i ψ).1
  rw [h,norm_zero] at hw
  exact Subtype.ext (norm_eq_zero.mp (by nlinarith only [hw]))

end AuxTrials

namespace Shift
variable (a : Shift d) (ho : IsOpen Ω) (hf : volume Ω < ⊤) (m : Masks d n)
  (A : AuxTrials a.weights m.system ho.measurableSet)

abbrev TrialInput :=
  (complexDirichletLowSpace ho hf ((d:ℝ)/2)) × (∀ i : Fin n, A.V i)

def source : a.TrialInput ho hf m A →ₗ[ℂ] RowSpace d n where
  toFun v := WithLp.toLp 2 (fun i : Index n => match i with
    | none => a.ratio.op (jet ho.measurableSet a.ρ v.1)
    | some j => a.weights.inputFactor m.system ho.measurableSet (some j) (v.2 j))
  map_add' := by
    intro u v
    apply PiLp.ext
    intro i
    cases i <;> simp
  map_smul' := by
    intro c v
    apply PiLp.ext
    intro i
    cases i <;> simp

def trialMap : a.TrialInput ho hf m A →ₗ[ℂ] RowSpace d n :=
  (rotate m.system).toLinearMap.comp (a.source ho hf m A)

theorem source_none (v : a.TrialInput ho hf m A) :
    a.source ho hf m A v none = a.ratio.op (jet ho.measurableSet a.ρ v.1) := rfl

theorem source_some (v : a.TrialInput ho hf m A) (i : Fin n) :
    a.source ho hf m A v (some i) =
      a.weights.inputFactor m.system ho.measurableSet (some i) (v.2 i) := rfl

theorem trialMap_apply (v : a.TrialInput ho hf m A) :
    a.trialMap ho hf m A v = rotate m.system (a.source ho hf m A v) := rfl

theorem trialMap_injective : Function.Injective (a.trialMap ho hf m A) := by
  apply (rotate_injective m.system).comp
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v h
  apply Prod.ext
  · apply Subtype.ext
    exact a.central_injective ho hf v.1 v.1.property
      (congrArg (fun u : RowSpace d n => u none) h)
  · funext i
    exact A.ker i (v.2 i) (congrArg (fun u : RowSpace d n => u (some i)) h)

theorem trialInput_finite : FiniteDimensional ℂ (a.TrialInput ho hf m A) := by
  let := complexDirichletLowSpace_finiteDimensional ho hf ((d:ℝ)/2)
  let : ∀ i, FiniteDimensional ℂ (A.V i) := A.finite
  unfold TrialInput
  infer_instance

theorem trialMap_rank :
    Module.finrank ℂ (LinearMap.range (a.trialMap ho hf m A)) =
      realDirichletCount ho hf ((d:ℝ)/2) +
        ∑ i : Fin n, compactInclusiveCount
          (a.weights.inputCompression m.system ho.measurableSet (some i)) 1 := by
  let := complexDirichletLowSpace_finiteDimensional ho hf ((d:ℝ)/2)
  let : ∀ i, FiniteDimensional ℂ (A.V i) := A.finite
  rw [LinearMap.finrank_range_of_inj (a.trialMap_injective ho hf m A),
    Module.finrank_prod, Module.finrank_pi_fintype, complexDirichletLowSpace_finrank]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => A.rank i)

end Shift

end StrictPolya.Rows
end
end

/-! ## The uncorrected form and central component of the trial vector -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

variable {d n : ℕ} {Ω : Set (Ambient d)}

/-- The central component in the incoming frame. -/
def wStar (S : System d n) : RowSpace d n →L[ℂ] Frequency d :=
  (PiLp.proj 2 _ none).comp (adjoint (rotate S))

theorem adjoint_rotate_apply (S : System d n) (v : RowSpace d n) :
    adjoint (rotate S) (rotate S v) = v :=
  DFunLike.congr_fun (adjoint_mul_rotate S) v

theorem wStar_rotate (S : System d n) (v : RowSpace d n) :
    wStar S (rotate S v) = v none := by
  rw [wStar, comp_apply, adjoint_rotate_apply, PiLp.proj_apply]

theorem adjoint_scalarDiagonal (f : Index n → RealSymbol d) :
    adjoint (pairedFiniteBlockDiagonal (fun i => (f i).op)) =
      pairedFiniteBlockDiagonal (fun i => (f i).op) :=
  isSelfAdjoint_iff'.mp (pairedFiniteBlockDiagonal_isSelfAdjoint _
    (fun i => (f i).selfAdjoint))

namespace Weights
variable (W : Weights d) (S : System d n)

/-- Pointwise interchange after reintroducing the common weight. -/
theorem rotated_root :
    W.T S * rotate S * pairedFiniteBlockDiagonal (fun _ : Index n => W.Γ.root.op) =
      rotate S * pairedFiniteBlockDiagonal (fun i => (W.inputSymbol S i).root.op) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp only [ContinuousLinearMap.mul_def,comp_apply,T,pairedFiniteBlockDiagonal_apply,rotate,
    blockMatrix_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (W.weighted_entry S i j) (v j)

theorem central_component (v : RowSpace d n) :
    W.Γ.root.op (wStar S (W.T S (rotate S v))) = (W.inputSymbol S none).root.op (v none) := by
  have he := congrArg (fun A : Operator d n => adjoint A (rotate S v) none) (W.rotated_root S)
  simp only [ContinuousLinearMap.mul_def, adjoint_comp, W.adjoint_T,
    adjoint_scalarDiagonal,comp_apply,adjoint_rotate_apply,
    pairedFiniteBlockDiagonal_apply] at he
  exact he

theorem weighted_form (D : Operator d n) (y : RowSpace d n) :
    ⟪(W.T S * D * W.T S) y,y⟫_ℂ = ⟪D (W.T S y),W.T S y⟫_ℂ := by
  simp only [ContinuousLinearMap.mul_def,comp_apply]
  rw [← adjoint_inner_right,W.adjoint_T]

theorem base_form (hs : MeasurableSet Ω) (v : RowSpace d n) :
    let z := W.T S (rotate S v)
    (⟪base hs W.Γ S z,z⟫_ℂ).re = ∑ i, ‖adjoint (W.inputFactor S hs i) (v i)‖^2 := by
  dsimp only
  rw [← W.weighted_form, ← W.fullFactor_product,comp_apply,← adjoint_inner_right,
    ← RCLike.re_eq_complex_re,inner_self_eq_norm_sq, W.fullFactor_eq,adjoint_comp,comp_apply,
    adjoint_rotate_apply,adjoint_pairedFiniteBlockMap,PiLp.norm_sq_eq_of_L2]
  simp only [pairedFiniteBlockMap_apply]

end Weights

namespace Shift
variable (a : Shift d) (ho : IsOpen Ω) (hf : volume Ω < ⊤) (m : Masks d n)
  (A : AuxTrials a.weights m.system ho.measurableSet)

theorem trial_central (v : a.TrialInput ho hf m A) :
    let z := a.weights.T m.system (a.trialMap ho hf m A v)
    a.weights.Γ.root.op (wStar m.system z) =
      a.q.op (jet ho.measurableSet a.ρ v.1) := by
  dsimp only
  rw [trialMap_apply, a.weights.central_component, Weights.inputSymbol_none, source_none,
    q, RealSymbol.op_mul, ContinuousLinearMap.mul_def, comp_apply]

theorem trial_uncorrected (v : a.TrialInput ho hf m A) :
    let y := a.trialMap ho hf m A v
    let z := a.weights.T m.system y
    ‖y‖^2 + a.gain (jet ho.measurableSet a.ρ v.1) ≤
      (⟪base ho.measurableSet a.weights.Γ m.system z,z⟫_ℂ).re := by
  dsimp only
  rw [trialMap_apply, rotate_norm, a.weights.base_form m.system ho.measurableSet,
    PiLp.norm_sq_eq_of_L2, Fintype.sum_option,Fintype.sum_option, add_right_comm]
  refine add_le_add (a.central_form ho hf m v.1 v.1.property) ?_
  exact Finset.sum_le_sum fun i _ => (A.bounds i (v.2 i)).2

theorem trial_comparison (D : Operator d n) (hc : IsCompactOperator D) (ha : IsSelfAdjoint D)
    (h : ∀ v : a.TrialInput ho hf m A,
      let y := a.trialMap ho hf m A v
      let z := a.weights.T m.system y
      (⟪(base ho.measurableSet a.weights.Γ m.system - D) z,z⟫_ℂ).re ≤
        a.gain (jet ho.measurableSet a.ρ v.1)) :
    realDirichletCount ho hf ((d:ℝ)/2) + ∑ i : Fin n,
      compactInclusiveCount (a.weights.inputCompression m.system ho.measurableSet (some i)) 1 ≤
        a.weights.count m.system D 1 := by
  let := a.trialInput_finite ho hf m A
  let := LinearMap.finiteDimensional_range (a.trialMap ho hf m A)
  rw [← a.trialMap_rank ho hf m A]
  refine finrank_le_compactInclusiveCount _ (a.weights.weighted_compact m.system hc)
    (a.weights.weighted_selfAdjoint m.system ha) zero_lt_one _ ?_
  rintro _ ⟨v,rfl⟩
  rw [one_mul, a.weights.weighted_form]
  have hv := h v
  dsimp only at hv
  rw [sub_apply,inner_sub_left,Complex.sub_re] at hv
  have hu := a.trial_uncorrected ho hf m A v
  dsimp only at hu
  linarith only [hu,hv]

end Shift

end StrictPolya.Rows
end
end

/-! ## Bounded coordinate commutators for the first fifty axes -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ} {Ω : Set (Ambient d)}

/-- Both signs of the first fifty axes. -/
abbrev Step := Fin 100

def step (hd : 100000000 ≤ d) (j : Step) : Fin (4*d) :=
  ⟨j.val, by have := j.isLt; omega⟩

def row (hd : 100000000 ≤ d) (i : Step) : Index (4*d) := some (step hd i)

theorem step_injective (hd : 100000000 ≤ d) : Function.Injective (step hd) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val (4*d)) h)

theorem row_injective (hd : 100000000 ≤ d) : Function.Injective (row hd) :=
  fun _ _ h => step_injective hd (Option.some.inj h)

@[simp] theorem step_first (hd : 100000000 ≤ d) (j : Step) : firstList (step hd j) = true := by
  unfold firstList step
  simp only [decide_eq_true_eq]
  have := j.isLt
  omega

@[simp] theorem step_axis (hd : 100000000 ≤ d) (j : Step) :
    (axis (step hd j)).val = j.val / 2 :=
  Nat.mod_eq_of_lt (by change j.val / 2 < d; have := j.isLt; omega)

theorem step_axis_lt (hd : 100000000 ≤ d) (j : Step) :
    (axis (step hd j)).val < 50 := by rw [step_axis]; have := j.isLt; omega

theorem abs_signedCoord (j : Fin (4*d)) (ξ : Ambient d) : |signedCoord j ξ| = |ξ (axis j)| := by
  rw [signedCoord,abs_mul,sign]
  split <;> simp

theorem signedCoord_bound (j : Fin (4*d)) (ξ : Ambient d) : |signedCoord j ξ| ≤ ‖ξ‖ := by
  rw [abs_signedCoord,← Real.norm_eq_abs]
  exact PiLp.norm_apply_le ξ _

theorem compact_sum {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {ι : Type*} [Fintype ι]
    (L : ι → H →L[ℂ] G) (hL : ∀ i, IsCompactOperator (L i)) :
    IsCompactOperator ((∑ i, L i) : H →L[ℂ] G) :=
  Finset.sum_induction L (fun T => IsCompactOperator T) (fun _ _ h k => h.add k)
    isCompactOperator_zero (fun i _ => hL i)

/-- The bounded inverse of the Sobolev weight. -/
def reciprocal (d : ℕ) : RealSymbol d where
  val ξ := (jetWeight ξ)⁻¹
  meas := by unfold jetWeight; fun_prop
  bound := ⟨1,fun ξ => by
    rw [abs_of_pos (inv_pos.mpr (jetWeight_pos ξ))]
    exact inv_le_one_of_one_le₀ (jetWeight_ge_one ξ)⟩

/-- The signed coordinate times the inverse Sobolev weight is bounded everywhere. -/
def coordinateRatio (j : Fin (4*d)) : RealSymbol d where
  val ξ := signedCoord j ξ / jetWeight ξ
  meas := (signedCoord_measurable _).div (by unfold jetWeight; fun_prop)
  bound := ⟨1,fun ξ => by
    rw [abs_div,abs_of_pos (jetWeight_pos ξ)]
    exact (div_le_one (jetWeight_pos ξ)).mpr ((signedCoord_bound _ _).trans (jetWeight_ge_norm _))⟩

variable (hs : MeasurableSet Ω) (hd : 100000000 ≤ d)

/-- Any bounded extension from the support of Γ gives the same operators. -/
def coordinateCut (j : Fin (4*d)) : RealSymbol d where
  val ξ := if ‖ξ‖ ≤ 0.708 * Real.sqrt d then signedCoord j ξ else 0
  meas := Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (signedCoord_measurable j) measurable_const
  bound := by
    refine ⟨0.708 * Real.sqrt d,fun ξ => ?_⟩
    split
    · rename_i h
      exact (signedCoord_bound _ _).trans h
    · rw [abs_zero]; positivity

def weightedCoordinate (j : Fin (4*d)) : RealSymbol d :=
  coordinateCut hd j * (majorant hd).root

theorem weightedCoordinate_apply (j : Fin (4*d)) (ξ : Ambient d) :
    weightedCoordinate hd j ξ = signedCoord j ξ * (majorant hd).root ξ := by
  rw [weightedCoordinate,RealSymbol.mul_apply]
  by_cases h : rowMajorant ξ = 0
  · have hz : (majorant hd).root ξ = 0 := by
      change Real.sqrt (rowMajorant ξ) = 0
      rw [h,Real.sqrt_zero]
    rw [hz,mul_zero,mul_zero]
  · have hb := rowMajorant_support hd (show ξ ∈ Function.support _ from h)
    rw [Metric.mem_closedBall,dist_zero_right] at hb
    change (if ‖ξ‖ ≤ _ then _ else _) * _ = _
    rw [ite_eq_left hb]

/-- The commutator with both endpoints multiplied by √Γ. -/
def skew (j : Step) : ScalarOp d :=
  (weightedCoordinate hd (step hd j)).op * domainFourierProjection hs * (majorant hd).root.op -
    (majorant hd).root.op * domainFourierProjection hs * (weightedCoordinate hd (step hd j)).op

/-- The commutator from the Sobolev domain, with only the output multiplied by √Γ. -/
def weightedSkew (j : Step) : ScalarOp d :=
  (weightedCoordinate hd (step hd j)).op * domainFourierProjection hs * (reciprocal d).op -
    (majorant hd).root.op * domainFourierProjection hs * (coordinateRatio (step hd j)).op

theorem adjoint_skew (j : Step) : adjoint (skew hs hd j) = -skew hs hd j := by
  rw [skew,map_sub,neg_sub]
  simp only [ContinuousLinearMap.mul_def,adjoint_comp,RealSymbol.adjoint_op,
    isSelfAdjoint_iff'.mp (domainFourierProjection_isSelfAdjoint hs),comp_assoc]

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem majorantProjection_compact :
    IsCompactOperator ((majorant hd).root.op * domainFourierProjection hs) := by
  have h := factor_compact hs (majorant hd) rowMajorant_nonneg (rowMajorant_integrable hd)
  exact h.comp_clm (adjoint (domainFourierIsometry hs).toContinuousLinearMap)

theorem weightedProjection_compact (j : Fin (4*d)) :
    IsCompactOperator ((weightedCoordinate hd j).op * domainFourierProjection hs) := by
  rw [weightedCoordinate,RealSymbol.op_mul,mul_assoc]
  exact (majorantProjection_compact hs hd).clm_comp (coordinateCut hd j).op

theorem skew_compact (j : Step) : IsCompactOperator (skew hs hd j) :=
  ((weightedProjection_compact hs hd (step hd j)).comp_clm (majorant hd).root.op).sub
    ((majorantProjection_compact hs hd).comp_clm (weightedCoordinate hd (step hd j)).op)

theorem weightedSkew_compact (j : Step) : IsCompactOperator (weightedSkew hs hd j) :=
  ((weightedProjection_compact hs hd (step hd j)).comp_clm (reciprocal d).op).sub
    ((majorantProjection_compact hs hd).comp_clm (coordinateRatio (step hd j)).op)

end StrictPolya.Rows
end
end

/-! ## Intertwining the local commutator on the Sobolev domain -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ} {Ω : Set (Ambient d)}

/-- A vector in ordinary frequency L² representing a function in the
first order Sobolev domain of the trial correction. -/
def IsLift (u φ : Frequency d) : Prop :=
  (u : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (jetWeight ξ : ℂ) * φ ξ

variable {u φ : Frequency d}

theorem IsLift.recover (h : IsLift u φ) : (reciprocal d).op u = φ := by
  apply Lp.ext
  filter_upwards [h, (reciprocal d).coeFn u] with ξ hu hm
  rw [hm,hu]
  change ((jetWeight ξ)⁻¹ : ℝ) * ((jetWeight ξ : ℂ) * φ ξ) = φ ξ
  rw [Complex.ofReal_inv,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (jetWeight_pos ξ).ne')]

theorem IsLift.mul (h : IsLift u φ) (f : RealSymbol d) : IsLift (f.op u) (f.op φ) := by
  filter_upwards [h,f.coeFn u,f.coeFn φ] with ξ hu h₁ h₂
  rw [h₁,h₂,hu,mul_left_comm]

theorem coordinateRatio_coeFn (j : Fin (4*d)) (u : Frequency d) :
    ((coordinateRatio j).op u : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (signedCoord j ξ : ℂ) * (reciprocal d).op u ξ := by
  filter_upwards [(coordinateRatio j).coeFn u,(reciprocal d).coeFn u] with ξ h₁ h₂
  rw [h₁,h₂]
  change ((signedCoord j ξ / jetWeight ξ : ℝ) : ℂ) * u ξ =
    (signedCoord j ξ : ℂ) * (((jetWeight ξ)⁻¹ : ℝ) * (u ξ : ℂ))
  rw [div_eq_mul_inv, Complex.ofReal_mul,mul_assoc]

theorem weightedCoordinate_coeFn (hd : 100000000 ≤ d) (j : Fin (4*d)) (v : Frequency d) :
    ((weightedCoordinate hd j).op v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (signedCoord j ξ : ℂ) * (majorant hd).root.op v ξ := by
  filter_upwards [(weightedCoordinate hd j).coeFn v,(majorant hd).root.coeFn v] with ξ h₁ h₂
  rw [h₁,h₂,weightedCoordinate_apply,Complex.ofReal_mul,mul_assoc]

theorem coordinateRatio_weighted (hd : 100000000 ≤ d) (j : Fin (4*d)) (u v : Frequency d)
    (he : (reciprocal d).op u = (majorant hd).root.op v) :
    (coordinateRatio j).op u = (weightedCoordinate hd j).op v := by
  apply Lp.ext
  apply (coordinateRatio_coeFn j u).trans
  rw [he]
  exact (weightedCoordinate_coeFn hd j v).symm

theorem skew_of_lift (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) (j : Step) (u v : Frequency d)
    (he : (reciprocal d).op u = (majorant hd).root.op v) :
    skew hs hd j v = weightedSkew hs hd j u := by
  simp only [skew,weightedSkew,ContinuousLinearMap.mul_def,comp_apply,sub_apply,he,
    coordinateRatio_weighted hd (step hd j) u v he]

theorem weightedSkew_zero (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) (j : Step) (u : Frequency d)
    (hp : domainFourierProjection hs ((reciprocal d).op u) = (reciprocal d).op u)
    (hq : domainFourierProjection hs ((coordinateRatio (step hd j)).op u) =
      (coordinateRatio (step hd j)).op u) :
    weightedSkew hs hd j u = 0 := by
  simp only [weightedSkew,ContinuousLinearMap.mul_def,comp_apply,sub_apply,hp,hq,sub_eq_zero]
  apply Lp.ext
  filter_upwards [(weightedCoordinate hd (step hd j)).coeFn ((reciprocal d).op u),
    (majorant hd).root.coeFn ((coordinateRatio (step hd j)).op u),
    coordinateRatio_coeFn (step hd j) u] with ξ h₁ h₂ h₃
  rw [h₁,h₂,h₃,weightedCoordinate_apply,Complex.ofReal_mul,mul_assoc,mul_left_comm]

variable (ho : IsOpen Ω) (hf : volume Ω < ⊤) (ρ : Ambient d) (v : ComplexDomainL2 Ω)
  (hv : v ∈ complexDirichletLowSpace ho hf ((d:ℝ)/2))

def weightedJet (hv : v ∈ complexDirichletLowSpace ho hf ((d:ℝ)/2)) : Frequency d :=
  (jetWeight_integrable ho hf _ ρ v hv).toLp _

theorem weightedJet_lift :
    IsLift (weightedJet ho hf ρ v hv) (jet ho.measurableSet ρ v) :=
  (jetWeight_integrable ho hf _ ρ v hv).coeFn_toLp

theorem weightedJet_coordinate (j : Fin (4*d)) :
    (coordinateRatio j).op (weightedJet ho hf ρ v hv) =
      (sign j : ℂ) • jetDerivative ho hf ((d:ℝ)/2) ρ (axis j) v := by
  apply Lp.ext
  apply (coordinateRatio_coeFn _ _).trans
  rw [(weightedJet_lift ho hf ρ v hv).recover]
  filter_upwards [jetDerivative_coeFn ho hf _ ρ (axis j) v hv,
    Lp.coeFn_smul (sign j : ℂ) (jetDerivative ho hf ((d:ℝ)/2) ρ (axis j) v)] with ξ h₁ h₂
  rw [h₂,Pi.smul_apply,smul_eq_mul,h₁,signedCoord,Complex.ofReal_mul,mul_assoc]

theorem weightedSkew_jet (hd : 100000000 ≤ d) (j : Step) :
    weightedSkew ho.measurableSet hd j (weightedJet ho hf ρ v hv) = 0 := by
  apply weightedSkew_zero
  · rw [(weightedJet_lift ho hf ρ v hv).recover,projection_jet]
  · rw [weightedJet_coordinate, map_smul, projection_jetDerivative]

end StrictPolya.Rows
end
end

/-! ## The derivative correction and its positive diagonal cost -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ} {Ω : Set (Ambient d)}
  (hs : MeasurableSet Ω) (hd : 100000000 ≤ d)

/-- Indices are the signed differentiating step followed by the signed output row. -/
abbrev Field (d : ℕ) := Step → Step → RealSymbol d

def rowProj (i : Step) : RowSpace d (4*d) →L[ℂ] Frequency d :=
  PiLp.proj 2 _ (row hd i)

theorem rowProj_apply (i : Step) (z : RowSpace d (4*d)) : rowProj hd i z = z (row hd i) := rfl

theorem compact_sandwich {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (L : G →L[ℂ] H) {B : F →L[ℂ] G} (R : E →L[ℂ] F) (h : IsCompactOperator B) :
    IsCompactOperator (L.comp (B.comp R)) := (h.comp_clm R).clm_comp L

theorem compact_sq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {L : E →L[ℂ] F} (h : IsCompactOperator L) :
    IsCompactOperator (L.comp (adjoint L)) := h.comp_clm (adjoint L)

variable (f : Field d)

def skewRow (i : Step) : ScalarOp d := ∑ j, (f j i).op * skew hs hd j

def weightedRow (i : Step) : ScalarOp d := ∑ j, (f j i).op * weightedSkew hs hd j

def crossTerm : Operator d (4*d) :=
  ∑ i, (adjoint (rowProj hd i)).comp ((skewRow hs hd f i).comp (wStar (system d)))

/-- The self-adjoint B′, independent of the realization of the frequency shift. -/
def corrected : Operator d (4*d) :=
  base hs (majorant hd) (system d) - (crossTerm hs hd f + adjoint (crossTerm hs hd f))

/-- Positive factor on a single row. The input symbol b includes the Sobolev weight. -/
def costFactor (b : RealSymbol d) (i : Step) : Frequency d →L[ℂ] RowSpace d (4*d) :=
  (adjoint (rowProj hd i)).comp (weightedRow hs hd f i * b.op)

def positiveCorrection (b : Step → RealSymbol d) : Operator d (4*d) :=
  ∑ i, (costFactor hs hd f (b i) i).comp (adjoint (costFactor hs hd f (b i) i))

theorem corrected_selfAdjoint : IsSelfAdjoint (corrected hs hd f) := by
  refine (base_positive hs (majorant hd) (system d)).isSelfAdjoint.sub ?_
  rw [isSelfAdjoint_iff', map_add, adjoint_adjoint, add_comm]

theorem positiveCorrection_positive (b : Step → RealSymbol d) :
    (positiveCorrection hs hd f b).IsPositive :=
  Finset.sum_induction _ (fun A : Operator d (4*d) => A.IsPositive)
    (fun _ _ h k => h.add k) isPositive_zero (fun _ _ => isPositive_self_comp_adjoint _)

theorem crossTerm_form (z : RowSpace d (4*d)) :
    (⟪crossTerm hs hd f z,z⟫_ℂ).re =
      ∑ i, (⟪skewRow hs hd f i (wStar (system d) z),z (row hd i)⟫_ℂ).re := by
  rw [crossTerm,sum_apply,sum_inner,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [comp_apply,comp_apply,adjoint_inner_left,rowProj_apply]

theorem correction_form (b : Step → RealSymbol d) (z : RowSpace d (4*d)) :
    (⟪positiveCorrection hs hd f b z,z⟫_ℂ).re =
      ∑ i, ‖(b i).op (adjoint (weightedRow hs hd f i) (z (row hd i)))‖^2 := by
  rw [positiveCorrection,sum_apply,sum_inner,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [comp_apply, ← adjoint_inner_right, ← RCLike.re_eq_complex_re,inner_self_eq_norm_sq]
  simp only [costFactor,ContinuousLinearMap.mul_def,adjoint_comp,adjoint_adjoint,
    RealSymbol.adjoint_op,comp_apply,rowProj,PiLp.proj_apply]

theorem corrected_form (b : Step → RealSymbol d) (z : RowSpace d (4*d)) :
    (⟪(base hs (majorant hd) (system d) -
      (corrected hs hd f + positiveCorrection hs hd f b)) z,z⟫_ℂ).re =
      (∑ i, 2 * (⟪skewRow hs hd f i (wStar (system d) z),z (row hd i)⟫_ℂ).re) -
        ∑ i, ‖(b i).op (adjoint (weightedRow hs hd f i) (z (row hd i)))‖^2 := by
  rw [corrected, ← sub_sub, sub_sub_cancel, sub_apply, add_apply, inner_sub_left,
    inner_add_left, adjoint_inner_left, ← inner_conj_symm (z) (crossTerm hs hd f z),
    Complex.sub_re,Complex.add_re,Complex.conj_re,← two_mul,crossTerm_form,
    correction_form,Finset.mul_sum]

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem skewRow_compact (i : Step) : IsCompactOperator (skewRow hs hd f i) := by
  unfold skewRow
  apply compact_sum
  intro j
  exact (skew_compact hs hd j).clm_comp (f j i).op

theorem adjoint_skewRow_compact (i : Step) : IsCompactOperator (adjoint (skewRow hs hd f i)) := by
  rw [skewRow,map_sum]
  apply compact_sum
  intro j
  rw [ContinuousLinearMap.mul_def,adjoint_comp,adjoint_skew,RealSymbol.adjoint_op]
  exact (skew_compact hs hd j).neg.comp_clm (f j i).op

theorem weightedRow_compact (i : Step) : IsCompactOperator (weightedRow hs hd f i) := by
  unfold weightedRow
  apply compact_sum
  intro j
  exact (weightedSkew_compact hs hd j).clm_comp (f j i).op

theorem crossTerm_compact : IsCompactOperator (crossTerm hs hd f) := by
  unfold crossTerm
  apply compact_sum
  intro i
  apply compact_sandwich
  exact skewRow_compact hs hd f i

theorem adjoint_crossTerm_compact : IsCompactOperator (adjoint (crossTerm hs hd f)) := by
  rw [crossTerm,map_sum]
  apply compact_sum
  intro i
  rw [adjoint_comp,adjoint_comp,adjoint_adjoint]
  exact ((adjoint_skewRow_compact hs hd f i).clm_comp (adjoint (wStar (system d)))).comp_clm
    (rowProj hd i)

theorem corrected_compact : IsCompactOperator (corrected hs hd f) :=
  (base_compact hs (majorant hd) rowMajorant_nonneg (rowMajorant_integrable hd) (system d)).sub
    ((crossTerm_compact hs hd f).add (adjoint_crossTerm_compact hs hd f))

theorem costFactor_compact (b : RealSymbol d) (i : Step) :
    IsCompactOperator (costFactor hs hd f b i) := by
  rw [costFactor,ContinuousLinearMap.mul_def]
  apply compact_sandwich
  exact weightedRow_compact hs hd f i

theorem positiveCorrection_compact (b : Step → RealSymbol d) :
    IsCompactOperator (positiveCorrection hs hd f b) := by
  unfold positiveCorrection
  apply compact_sum
  intro i
  apply compact_sq
  exact costFactor_compact hs hd f (b i) i

end StrictPolya.Rows
end
end

/-! ## Gates on previous axes and disjoint signed steps -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ}

def gateScalar (x : ℝ) : ℝ := clipUnit ((0.8135-x)/0.002)

theorem gateScalar_bounds (x : ℝ) : 0 ≤ gateScalar x ∧ gateScalar x ≤ 1 := clipUnit_bounds _

theorem gateScalar_pos {x : ℝ} : 0 < gateScalar x ↔ x < 0.8135 := by
  rw [gateScalar,clipUnit_pos,lt_div_iff₀ (by norm_num),zero_mul,sub_pos]

theorem gateScalar_one {x : ℝ} (hx : x ≤ 0.8115) : gateScalar x = 1 :=
  clipUnit_one ((le_div_iff₀ (by norm_num)).mpr (by linarith only [hx]))

theorem gateScalar_continuous : Continuous gateScalar :=
  clipUnit_continuous.comp ((continuous_const.sub continuous_id').div_const _)

/-- The value 1 stands for an empty minimum. -/
def gateEntry (k : Fin d) : Option (Fin d) → Ambient d → ℝ
  | none, _ => 1
  | some j, ξ => if j < k then gateScalar |ξ j| else 1

def gate (k : Fin d) : Ambient d → ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (gateEntry k)

theorem gate_continuous (k : Fin d) : Continuous (gate k) := by
  apply Continuous.finset_inf'
  intro j _
  cases j with
  | none => exact continuous_const
  | some j =>
    change Continuous (fun ξ : Ambient d => if j < k then gateScalar |ξ j| else 1)
    by_cases h : j < k
    · simp only [ite_eq_left h]
      exact gateScalar_continuous.comp (PiLp.continuous_apply 2 _ j).abs
    · simp only [ite_eq_right h]
      exact continuous_const

theorem gate_bounds (k : Fin d) (ξ : Ambient d) : 0 ≤ gate k ξ ∧ gate k ξ ≤ 1 := by
  rw [gate,Finset.inf'_apply]
  refine ⟨Finset.le_inf' _ _ (fun j _ => ?_), Finset.inf'_le _ (Finset.mem_univ none)⟩
  cases j with
  | none => exact zero_le_one
  | some j =>
    rw [gateEntry]
    split
    · exact (gateScalar_bounds _).1
    · exact zero_le_one

theorem gate_le {j k : Fin d} (h : j < k) (ξ : Ambient d) :
    gate k ξ ≤ gateScalar |ξ j| := by
  rw [gate,Finset.inf'_apply]
  have h₀ := Finset.inf'_le (s := Finset.univ) (fun i => gateEntry k i ξ)
    (Finset.mem_univ (some j))
  rwa [gateEntry,ite_eq_left h] at h₀

theorem gate_pos {k : Fin d} {ξ : Ambient d} :
    0 < gate k ξ ↔ ∀ j < k, |ξ j| < 0.8135 := by
  constructor
  · exact fun h _ hj => gateScalar_pos.mp (h.trans_le (gate_le hj ξ))
  intro h
  rw [gate,Finset.inf'_apply,Finset.lt_inf'_iff]
  intro j _
  cases j with
  | none => exact zero_lt_one
  | some j =>
    rw [gateEntry]
    split
    · exact gateScalar_pos.mpr (h _ ‹_›)
    · exact zero_lt_one

theorem gate_one {k : Fin d} {ξ : Ambient d} (h : ∀ j < k, |ξ j| ≤ 0.8115) :
    gate k ξ = 1 := by
  rw [gate,Finset.inf'_apply]
  apply Finset.inf'_eq_of_forall
  intro j _
  cases j with
  | none => rfl
  | some j =>
    rw [gateEntry]
    split
    · exact gateScalar_one (h _ ‹_›)
    · rfl

variable (hd : 100000000 ≤ d)

theorem step_same_axis {i j : Step} (ha : axis (step hd i) = axis (step hd j)) (hne : i ≠ j) :
    sign (step hd i) = -sign (step hd j) := by
  have hv := congrArg Fin.val ha
  rw [step_axis,step_axis] at hv
  have hn := mt Fin.ext hne
  change (if i.val % 2 = 0 then (1:ℝ) else -1) = -(if j.val % 2 = 0 then 1 else -1)
  split_ifs <;> norm_num <;> omega

theorem step_coord_opposite {i j : Step} (ha : axis (step hd i) = axis (step hd j))
    (hne : i ≠ j) (ξ : Ambient d) :
    signedCoord (step hd i) ξ = -signedCoord (step hd j) ξ := by
  rw [signedCoord,signedCoord,step_same_axis hd ha hne,ha,neg_mul]

theorem step_theta_zero {i : Step} {ξ : Ambient d} (h : signedCoord (step hd i) ξ ≤ 0.83) :
    (masks d).θ (step hd i) ξ = 0 := by
  by_contra hn
  have hp := maskH_eq_one_of_maskTheta_ne_zero (show maskTheta _ _ _ ≠ 0 from hn)
  have hx := (maskH_pos (zero_lt_one.trans_eq hp.symm)).1
  rw [lowerEdge,ite_eq_left (step_axis_lt hd i)] at hx
  exact h.not_gt hx

/-- A step on which a correction field can be nonzero. -/
def Active (j : Step) (ξ : Ambient d) : Prop :=
  0 < gate (axis (step hd j)) ξ ∧ 0.83 ≤ signedCoord (step hd j) ξ

theorem active_unique {i j : Step} {ξ : Ambient d} (hi : Active hd i ξ) (hj : Active hd j ξ) :
    i = j := by
  rcases lt_trichotomy (axis (step hd i)) (axis (step hd j)) with h|h|h
  · have hp := gate_pos.mp hj.1 _ h
    rw [← abs_signedCoord] at hp
    linarith only [hi.2,hp,le_abs_self (signedCoord (step hd i) ξ)]
  · by_contra hn
    linarith only [hi.2,hj.2,step_coord_opposite hd h hn ξ]
  · have hp := gate_pos.mp hi.1 _ h
    rw [← abs_signedCoord] at hp
    linarith only [hj.2,hp,le_abs_self (signedCoord (step hd j) ξ)]

end StrictPolya.Rows
end
end

/-! ## Signed derivative fields and their disjoint supports -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

open Real Set

def turnRate : ℝ := π / (2 * 0.09)
theorem turnRate_pos : 0 < turnRate := by unfold turnRate; positivity

variable {d : ℕ} (hd : 100000000 ≤ d)

def after (j i : Step) (ξ : Ambient d) : ℝ :=
  (masks d).outgoing ξ (j.val+1) (row hd i)

theorem after_measurable (j i : Step) : Measurable (after hd j i) :=
  (masks d).outgoing_meas (step hd j).isLt (row hd i)

theorem after_zero {j i : Step} (h : i ≤ j) (ξ : Ambient d) : after hd j i ξ = 0 :=
  (masks d).outgoing_zero ξ (step hd j).isLt (step hd i) (Nat.lt_succ_of_le h)

theorem after_step {j i : Step} (h : j < i) (ξ : Ambient d) :
    after hd j i ξ = sin ((masks d).θ (step hd i) ξ) *
      (masks d).between ξ (j.val+1) i.val none none :=
  (masks d).outgoing_step ξ (step hd i) h

theorem after_sum_sq (j : Step) (ξ : Ambient d) :
    ∑ i, (after hd j i ξ)^2 ≤ 1 := by
  let f := fun k => ((masks d).outgoing ξ (j.val+1) k)^2
  have h := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image (row hd)) (f := f)
    (fun _ => sq_nonneg _)
  rw [Finset.sum_image (row_injective hd).injOn] at h
  exact h.trans_eq ((masks d).outgoing_sum_sq ξ (step hd j).isLt)

theorem after_bound (j i : Step) (ξ : Ambient d) : |after hd j i ξ| ≤ 1 :=
  (masks d).outgoing_bound ξ (step hd j).isLt _

/-- The lower band includes the tiny entry ramp. -/
def lowerCos (j : Step) (ξ : Ambient d) : ℝ :=
  if signedCoord (step hd j) ξ ∈ Icc 0.83 0.920001 then cos ((masks d).θ (step hd j) ξ) else 0

/-- The upper end of the lower band includes the tiny exit ramp. -/
def lowerSin (j : Step) (ξ : Ambient d) : ℝ :=
  if signedCoord (step hd j) ξ ∈ Icc 0.830001 0.920002 then sin ((masks d).θ (step hd j) ξ) else 0

theorem lowerCos_measurable (j : Step) : Measurable (lowerCos hd j) :=
  Measurable.ite ((signedCoord_measurable (step hd j)) measurableSet_Icc)
    ((masks d).θ_meas (step hd j)).cos measurable_const

theorem lowerSin_measurable (j : Step) : Measurable (lowerSin hd j) :=
  Measurable.ite ((signedCoord_measurable (step hd j)) measurableSet_Icc)
    ((masks d).θ_meas (step hd j)).sin measurable_const

theorem lower_squared (j : Step) (ξ : Ambient d) :
    lowerCos hd j ξ ^ 2 + lowerSin hd j ξ ^ 2 ≤ 1 := by
  rw [← Real.cos_sq_add_sin_sq ((masks d).θ (step hd j) ξ)]
  apply add_le_add
  · unfold lowerCos
    split
    · exact le_rfl
    · simp only [zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  · unfold lowerSin
    split
    · exact le_rfl
    · simp only [zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _

def fieldEntry (j i : Step) (ξ : Ambient d) : ℝ :=
  turnRate * gate (axis (step hd j)) ξ *
    ((if i = j then lowerCos hd j ξ else 0) - lowerSin hd j ξ * after hd j i ξ)

theorem fieldEntry_measurable (j i : Step) : Measurable (fieldEntry hd j i) := by
  unfold fieldEntry
  apply Measurable.mul (measurable_const.mul (gate_continuous _).measurable)
  apply Measurable.sub _ ((lowerSin_measurable hd j).mul (after_measurable hd j i))
  by_cases h : i = j
  · simp only [ite_eq_left h]
    exact lowerCos_measurable hd j
  · simp only [ite_eq_right h]
    exact measurable_const

theorem fieldEntry_sq (j i : Step) (ξ : Ambient d) :
    (fieldEntry hd j i ξ)^2 = (turnRate * gate (axis (step hd j)) ξ)^2 *
      ((if i = j then (lowerCos hd j ξ)^2 else 0) +
        (lowerSin hd j ξ)^2 * (after hd j i ξ)^2) := by
  rw [fieldEntry,mul_pow]
  by_cases h : i = j
  · subst i
    simp [after_zero hd le_rfl]
  · simp only [ite_eq_right h,zero_sub,neg_sq,mul_pow,zero_add]

theorem fieldEntry_sum_sq (j : Step) (ξ : Ambient d) :
    ∑ i, (fieldEntry hd j i ξ)^2 ≤ turnRate ^ 2 := by
  simp_rw [fieldEntry_sq]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
    ← Finset.mul_sum]
  have h := gate_bounds (axis (step hd j)) ξ
  apply le_trans (mul_le_of_le_one_right (sq_nonneg _) _)
  · rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h.1 h.2)
  · apply le_trans _ (lower_squared hd j ξ)
    exact add_le_add_right (mul_le_of_le_one_right (sq_nonneg _) (after_sum_sq hd j ξ)) _

theorem fieldEntry_bound (j i : Step) (ξ : Ambient d) : |fieldEntry hd j i ξ| ≤ turnRate := by
  have h := (Finset.single_le_sum (s := Finset.univ) (f := fun i => (fieldEntry hd j i ξ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (fieldEntry_sum_sq hd j ξ)
  exact le_of_sq_le_sq ((sq_abs _).le.trans h) turnRate_pos.le

/-- The corrected rows are truncated to the first one hundred signed positions. -/
def fields : Field d := fun j i =>
  ⟨fieldEntry hd j i,fieldEntry_measurable hd j i,⟨turnRate,fieldEntry_bound hd j i⟩⟩

@[simp] theorem fields_apply (j i : Step) (ξ : Ambient d) :
    fields hd j i ξ = fieldEntry hd j i ξ := rfl

theorem fieldEntry_active {j i : Step} {ξ : Ambient d} (h : fieldEntry hd j i ξ ≠ 0) :
    Active hd j ξ := by
  rw [fieldEntry] at h
  have hg := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2
  refine ⟨lt_of_le_of_ne (gate_bounds _ _).1 hg.symm,?_⟩
  by_contra! hx
  have h₁ : signedCoord (step hd j) ξ ∉ Icc 0.83 0.920001 := fun hm => hx.not_ge hm.1
  have h₂ : signedCoord (step hd j) ξ ∉ Icc 0.830001 0.920002 := fun hm =>
    hx.not_ge (le_trans (by norm_num) hm.1)
  simp [lowerCos,lowerSin,h₁,h₂] at h

theorem fieldEntry_disjoint {j k i l : Step} {ξ : Ambient d}
    (h : fieldEntry hd j i ξ ≠ 0) (h' : fieldEntry hd k l ξ ≠ 0) : j = k :=
  active_unique hd (fieldEntry_active hd h) (fieldEntry_active hd h')

theorem fieldEntry_order {j i : Step} {ξ : Ambient d} (h : fieldEntry hd j i ξ ≠ 0) :
    axis (step hd j) < axis (step hd i) ∨ j = i := by
  by_cases he : i = j
  · exact Or.inr he.symm
  have ha := fieldEntry_active hd h
  have hn : after hd j i ξ ≠ 0 := by
    intro hn
    simp [fieldEntry,he,hn] at h
  have hlt : j < i := lt_of_not_ge fun hl => hn (after_zero hd hl ξ)
  have hle : axis (step hd j) ≤ axis (step hd i) := by
    rw [Fin.le_def,step_axis,step_axis]
    exact Nat.div_le_div_right hlt.le
  refine Or.inl (hle.lt_of_ne ?_)
  intro heq
  have hx := step_coord_opposite hd heq.symm he ξ
  have ht := step_theta_zero hd (i := i) (ξ := ξ) (by linarith only [hx,ha.2])
  rw [after_step hd hlt,ht,Real.sin_zero,zero_mul] at hn
  exact hn rfl

end StrictPolya.Rows
end
end
