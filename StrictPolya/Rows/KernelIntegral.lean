/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.LinearTrace
public import StrictPolya.Rows.Energy
import Mathlib.Tactic

/-! # Exact displacement integrals of Hilbert–Schmidt energy and weighted traces -/

/-! ## Hilbert-space rows and measurable scalar kernels for angular frequency operators -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ}

abbrev Kernel (d : ℕ) := Ambient d → Ambient d → ℂ

/-- The Hilbert row realizes the conjugate kernel and acts on every L² vector. -/
def HasKernel (L : ScalarOp d) (k : Kernel d) : Prop :=
  ∃ r : Ambient d → Frequency d,
    AEStronglyMeasurable r (angularFrequencyMeasure d) ∧
    (∀ v, (L v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => ⟪r ξ,v⟫_ℂ) ∧
    ∀ ξ, (r ξ : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun η => conj (k ξ η)

namespace HasKernel
variable {A B : ScalarOp d} {k l : Kernel d}

theorem congr (h : HasKernel A k) (he : ∀ ξ η, k ξ η = l ξ η) : HasKernel A l := by
  rw [← show k = l from funext fun ξ => funext (he ξ)]
  exact h

theorem zero : HasKernel (0 : ScalarOp d) (fun _ _ => 0) := by
  refine ⟨fun _ => 0,aestronglyMeasurable_const,fun v => ?_,fun ξ => ?_⟩
  · simp only [zero_apply,inner_zero_left]
    exact Lp.coeFn_zero ℂ 2 (angularFrequencyMeasure d)
  · simp only [map_zero]
    exact Lp.coeFn_zero ℂ 2 (angularFrequencyMeasure d)

theorem add (h : HasKernel A k) (g : HasKernel B l) :
    HasKernel (A+B) (fun ξ η => k ξ η + l ξ η) := by
  obtain ⟨r,hr,hu,hk⟩ := h
  obtain ⟨s,hs,hv,hl⟩ := g
  refine ⟨fun ξ => r ξ + s ξ,hr.add hs,fun v => ?_,fun ξ => ?_⟩
  · filter_upwards [Lp.coeFn_add (A v) (B v),hu v,hv v] with ξ he h₁ h₂
    rw [add_apply,he,Pi.add_apply,h₁,h₂,inner_add_left]
  · filter_upwards [Lp.coeFn_add (r ξ) (s ξ),hk ξ,hl ξ] with η he h₁ h₂
    rw [he,Pi.add_apply,h₁,h₂,map_add]

theorem sub (h : HasKernel A k) (g : HasKernel B l) :
    HasKernel (A-B) (fun ξ η => k ξ η - l ξ η) := by
  obtain ⟨r,hr,hu,hk⟩ := h
  obtain ⟨s,hs,hv,hl⟩ := g
  refine ⟨fun ξ => r ξ - s ξ,hr.sub hs,fun v => ?_,fun ξ => ?_⟩
  · filter_upwards [Lp.coeFn_sub (A v) (B v),hu v,hv v] with ξ he h₁ h₂
    rw [sub_apply,he,Pi.sub_apply,h₁,h₂,inner_sub_left]
  · filter_upwards [Lp.coeFn_sub (r ξ) (s ξ),hk ξ,hl ξ] with η he h₁ h₂
    rw [he,Pi.sub_apply,h₁,h₂,map_sub]

theorem sum {ι : Type*} [Fintype ι] {L : ι → ScalarOp d} {K : ι → Kernel d}
    (h : ∀ i, HasKernel (L i) (K i)) :
    HasKernel (∑ i, L i) (fun ξ η => ∑ i, K i ξ η) := by
  let s : Finset ι := Finset.univ
  change HasKernel (∑ i ∈ s, L i) (fun ξ η => ∑ i ∈ s, K i ξ η)
  clear_value s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (d := d))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem mul_left (h : HasKernel A k) (f : RealSymbol d) :
    HasKernel (f.op * A) (fun ξ η => (f ξ : ℂ) * k ξ η) := by
  obtain ⟨r,hr,hu,hk⟩ := h
  refine ⟨fun ξ => (f ξ : ℂ) • r ξ,
    (Complex.measurable_ofReal.comp f.meas).aestronglyMeasurable.smul hr,fun v => ?_,fun ξ => ?_⟩
  · filter_upwards [f.coeFn (A v),hu v] with ξ h₁ h₂
    rw [ContinuousLinearMap.mul_def,comp_apply,h₁,h₂,inner_smul_left,Complex.conj_ofReal]
  · filter_upwards [Lp.coeFn_smul (f ξ : ℂ) (r ξ),hk ξ] with η he h₀
    rw [he,Pi.smul_apply,smul_eq_mul,h₀,map_mul,Complex.conj_ofReal]

theorem mul_right (h : HasKernel A k) (f : RealSymbol d) :
    HasKernel (A * f.op) (fun ξ η => k ξ η * (f η : ℂ)) := by
  obtain ⟨r,hr,hu,hk⟩ := h
  refine ⟨fun ξ => f.op (r ξ), f.op.continuous.comp_aestronglyMeasurable hr,fun v => ?_,fun ξ => ?_⟩
  · filter_upwards [hu (f.op v)] with ξ he
    rw [ContinuousLinearMap.mul_def,comp_apply,he,← adjoint_inner_left,RealSymbol.adjoint_op]
  · filter_upwards [f.coeFn (r ξ),hk ξ] with η he h₀
    rw [he,h₀,map_mul,Complex.conj_ofReal,mul_comm]

theorem projection {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    HasKernel (domainFourierProjection hs) (fun ξ η => domainFourierIndicator Ω (ξ-η)) := by
  let U := (domainFourierIsometry hs).toContinuousLinearMap
  refine ⟨fun ξ => U (planeWaveVector Ω ξ),
    (U.continuous.comp (continuous_planeWaveVector Ω)).aestronglyMeasurable,fun v => ?_,fun ξ => ?_⟩
  · filter_upwards [angularFourierL2_zeroExtend_coeFn hs (adjoint U v)] with ξ he
    rw [← adjoint_inner_right]
    exact he
  · filter_upwards [angularFourierL2_zeroExtend_coeFn hs (planeWaveVector Ω ξ)] with η he
    change U (planeWaveVector Ω ξ) η = ⟪planeWaveVector Ω η,planeWaveVector Ω ξ⟫_ℂ at he
    rw [he,← inner_conj_symm,planeWaveVector_inner]

end HasKernel

end StrictPolya.Rows
end
end

/-! ## Kernel Integral -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ}

theorem angular_negInvariant (d : ℕ) : (angularFrequencyMeasure d).IsNegInvariant := by
  constructor
  change Measure.map (fun ξ : Ambient d => -ξ)
    (ENNReal.ofReal (((2*Real.pi:ℝ)^d)⁻¹) • volume) = _
  rw [Measure.map_smul _ measurable_neg.aemeasurable]
  have he : Measure.map (fun ξ : Ambient d => -ξ) volume = volume := by simp
  rw [he]
  rfl

theorem frequency_basis_countable (d : ℕ) :
    Countable (exists_hilbertBasis ℂ (Frequency d)).choose := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact hilbertBasis_countable_of_separable (referenceBasis (Frequency d))

theorem trace_weighted_square {A : ScalarOp d} (ha : FiniteEnergy A) (f : RealSymbol d)
    (hf : ∀ ξ, 0 ≤ f ξ) :
    tr (f.op * (A * adjoint A)) =
      ((hilbertSchmidtEnergy (f.root.op * A) (referenceBasis (Frequency d))).toReal : ℂ) := by
  have he : f.root.op * f.root.op = f.op := by
    rw [← RealSymbol.op_mul,f.root_mul_self hf]
  have hh : Nuclear (f.root.op * (A * adjoint A)) := ha.gram.mul_left f.root.op
  have ht := tr_mul_comm hh f.root.op
  rw [← mul_assoc,he] at ht
  rw [ht]
  have h := (ha.comp_left f.root.op).gram_trace
  rw [adjoint_comp,RealSymbol.adjoint_op] at h
  exact h

namespace HasKernel
variable {A : ScalarOp d} {k : Kernel d}

theorem integral (h : HasKernel A k) (v : Frequency d) :
    (A v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ =>
      ∫ η, k ξ η * v η ∂angularFrequencyMeasure d := by
  obtain ⟨r,_,ha,hk⟩ := h
  refine (ha v).trans (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk ξ] with η he
  rw [RCLike.inner_apply',he,Complex.conj_conj]

theorem integrable_mul (h : HasKernel A k) (v : Frequency d) (ξ : Ambient d) :
    Integrable (fun η => k ξ η * v η) (angularFrequencyMeasure d) := by
  obtain ⟨r,_,_,hk⟩ := h
  apply (L2.integrable_inner (𝕜 := ℂ) (r ξ) v).congr
  filter_upwards [hk ξ] with η he
  rw [RCLike.inner_apply',he,Complex.conj_conj]

theorem integrable_sq (h : HasKernel A k) (ξ : Ambient d) :
    Integrable (fun η => ‖k ξ η‖^2) (angularFrequencyMeasure d) := by
  obtain ⟨r,_,_,hk⟩ := h
  have hp := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (r ξ))).mp (Lp.memLp _)
  apply hp.congr
  filter_upwards [hk ξ] with η he
  rw [he,Complex.norm_conj]

theorem energy (h : HasKernel A k) (ha : FiniteEnergy A) :
    Integrable (fun ξ => ∫ η, ‖k ξ η‖^2 ∂angularFrequencyMeasure d) (angularFrequencyMeasure d) ∧
    (hilbertSchmidtEnergy A (referenceBasis (Frequency d))).toReal =
      ∫ ξ, ∫ η, ‖k ξ η‖^2 ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  let := frequency_basis_countable d
  obtain ⟨r,hr,he,hk⟩ := h
  have hm := kernel_memLp_of_hilbertSchmidtEnergy_lt_top (angularFrequencyMeasure d) A
    (referenceBasis (Frequency d)) r hr he ha
  have hi := hm.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have eq (ξ : Ambient d) : (∫ η, ‖k ξ η‖^2 ∂angularFrequencyMeasure d) = ‖r ξ‖^2 := by
    rw [sq_norm_L2_eq_integral]
    apply integral_congr_ae
    filter_upwards [hk ξ] with η he'
    rw [he',Complex.norm_conj]
  simp_rw [eq]
  refine ⟨hi,?_⟩
  have hn : ∀ᵐ ξ ∂angularFrequencyMeasure d, 0 ≤ ‖r ξ‖^2 :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  rw [hilbertSchmidtEnergy_eq_lintegral_kernel _ _ _ r hr he,
    ← ofReal_integral_eq_lintegral_ofReal hi hn,ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]

theorem product_integrable (h : HasKernel A k) (ha : FiniteEnergy A)
    (hm : Measurable (Function.uncurry k)) :
    Integrable (fun p : Ambient d × Ambient d => ‖k p.1 p.2‖^2)
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) := by
  apply (integrable_prod_iff ((hm.norm.pow_const (2:ℕ)).aestronglyMeasurable)).mpr
  refine ⟨Filter.Eventually.of_forall h.integrable_sq,?_⟩
  simp only [Function.uncurry,Real.norm_of_nonneg (sq_nonneg _)]
  exact (h.energy ha).1

theorem displacement_integrable (h : HasKernel A k) (ha : FiniteEnergy A)
    (hm : Measurable (Function.uncurry k)) :
    Integrable (fun p : Ambient d × Ambient d => ‖k p.1 (p.1-p.2)‖^2)
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) := by
  let := angular_negInvariant d
  have h₀ : Measurable (fun p : Ambient d × Ambient d => k p.1 (p.1-p.2)) :=
    hm.comp (measurable_fst.prodMk (measurable_fst.sub measurable_snd))
  apply (integrable_prod_iff ((h₀.norm.pow_const (2:ℕ)).aestronglyMeasurable)).mpr
  refine ⟨Filter.Eventually.of_forall (fun ξ => (h.integrable_sq ξ).comp_sub_left ξ),?_⟩
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  have he (ξ : Ambient d) :
      (∫ v, ‖k ξ (ξ-v)‖^2 ∂angularFrequencyMeasure d) =
        ∫ η, ‖k ξ η‖^2 ∂angularFrequencyMeasure d :=
    integral_sub_left_eq_self (fun η => ‖k ξ η‖^2) _ ξ
  simp_rw [he]
  exact (h.energy ha).1

theorem displacement_energy (h : HasKernel A k) (ha : FiniteEnergy A)
    (hm : Measurable (Function.uncurry k)) :
    (hilbertSchmidtEnergy A (referenceBasis (Frequency d))).toReal =
      ∫ v, ∫ ξ, ‖k ξ (ξ-v)‖^2 ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  let := angular_negInvariant d
  rw [(h.energy ha).2]
  apply Eq.trans _ (integral_integral_swap (f := fun ξ v => ‖k ξ (ξ-v)‖^2)
    (h.displacement_integrable ha hm))
  apply integral_congr_ae
  filter_upwards with ξ
  exact (integral_sub_left_eq_self (fun η => ‖k ξ η‖^2) _ ξ).symm

theorem weighted_trace (h : HasKernel A k) (ha : FiniteEnergy A)
    (hm : Measurable (Function.uncurry k)) (f : RealSymbol d) (hf : ∀ ξ, 0 ≤ f ξ) :
    (tr (f.op * (A * adjoint A))).re =
      ∫ v, ∫ ξ, f ξ * ‖k ξ (ξ-v)‖^2 ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  have h₁ := h.mul_left f.root
  have h₂ : Measurable (Function.uncurry (fun ξ η => (f.root ξ : ℂ) * k ξ η)) :=
    (Complex.measurable_ofReal.comp (f.root.meas.comp measurable_fst)).mul hm
  rw [trace_weighted_square ha f hf,Complex.ofReal_re,
    h₁.displacement_energy (ha.comp_left f.root.op) h₂]
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    RealSymbol.root_apply,Real.sq_sqrt (hf _)]

end HasKernel

end StrictPolya.Rows
end
end
