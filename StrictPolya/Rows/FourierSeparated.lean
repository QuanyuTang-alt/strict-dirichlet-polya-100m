/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Operators.Fourier
public import HighDimPolya.Operators.Heat
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Tactic

/-! # Plane-wave factorization by the physical total variation measure -/

/-! ## Separated kernels and squared endpoint envelopes -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open TensorProduct Set

variable {X Y X' Y' : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace X'] [MeasurableSpace Y']

/-- A separated representation by Hilbert inner products with pointwise squared
    envelope bounds. A continuous parameter integral is a special case via L². -/
def Separated (K : X → Y → ℂ) (p : X → ℝ) (q : Y → ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (a : X → H) (b : Y → H),
    StronglyMeasurable a ∧ StronglyMeasurable b ∧
    (∀ x, ‖a x‖^2 ≤ p x) ∧ (∀ y, ‖b y‖^2 ≤ q y) ∧
    ∀ x y, ⟪a x,b y⟫_ℂ = K x y

namespace Separated

variable {K L : X → Y → ℂ} {p r : X → ℝ} {q s : Y → ℝ}

theorem left_nonneg (h : Separated K p q) (x : X) : 0 ≤ p x := by
  obtain ⟨_,_,_,_,_,_,_,h,_,_⟩ := h
  exact (sq_nonneg _).trans (h x)

theorem right_nonneg (h : Separated K p q) (y : Y) : 0 ≤ q y := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := h
  exact (sq_nonneg _).trans (h y)

theorem congr (h : Separated K p q) (he : ∀ x y, K x y = L x y) : Separated L p q :=
  (show K = L from funext fun x => funext (he x)) ▸ h

theorem mono (h : Separated K p q) (hp : ∀ x, p x ≤ r x) (hq : ∀ y, q y ≤ s y) :
    Separated K r s := by
  obtain ⟨H,n,t,a,b,ha,hb,hl,hr,he⟩ := h
  exact ⟨H,n,t,a,b,ha,hb,fun x => (hl x).trans (hp x),fun y => (hr y).trans (hq y),he⟩

theorem complete (h : Separated K p q) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (a : X → H) (b : Y → H),
      StronglyMeasurable a ∧ StronglyMeasurable b ∧
      (∀ x, ‖a x‖^2 ≤ p x) ∧ (∀ y, ‖b y‖^2 ≤ q y) ∧
      ∀ x y, ⟪a x,b y⟫_ℂ = K x y := by
  obtain ⟨H,n,t,a,b,ha,hb,hl,hr,he⟩ := h
  let co := UniformSpace.Completion.continuous_coe H
  refine ⟨UniformSpace.Completion H,inferInstance,inferInstance,inferInstance,
    _,_,co.comp_stronglyMeasurable ha,co.comp_stronglyMeasurable hb,?_,?_,?_⟩
  · simpa only [UniformSpace.Completion.norm_coe] using hl
  · simpa only [UniformSpace.Completion.norm_coe] using hr
  · simpa only [UniformSpace.Completion.inner_coe] using he

theorem flip (h : Separated K p q) : Separated (fun y x => conj (K x y)) q p := by
  obtain ⟨H,n,t,a,b,ha,hb,hl,hr,he⟩ := h
  refine ⟨H,n,t,b,a,hb,ha,hr,hl,fun y x => ?_⟩
  dsimp only
  rw [← he,inner_conj_symm]

theorem comp (h : Separated K p q) {f : X' → X} {g : Y' → Y} (hf : Measurable f)
    (hg : Measurable g) : Separated (fun x y => K (f x) (g y)) (p ∘ f) (q ∘ g) := by
  obtain ⟨H,n,t,a,b,ha,hb,hl,hr,he⟩ := h
  exact ⟨H,n,t,a ∘ f,b ∘ g,ha.comp_measurable hf,hb.comp_measurable hg,
    fun x => hl _,fun y => hr _,fun x y => he _ _⟩

theorem mul (h : Separated K p q) (g : Separated L r s) :
    Separated (fun x y => K x y * L x y) (fun x => p x * r x) (fun y => q y * s y) := by
  obtain ⟨H,n,t,a,b,ha,hb,hl,hr,he⟩ := h
  obtain ⟨G,m,u,c,d,hc,hd,hc',hd',hg⟩ := g
  refine ⟨H ⊗[ℂ] G,inferInstance,inferInstance,fun x => a x ⊗ₜ[ℂ] c x,fun y => b y ⊗ₜ[ℂ] d y,
    continuous_tmul.comp_stronglyMeasurable (ha.prodMk hc),
    continuous_tmul.comp_stronglyMeasurable (hb.prodMk hd),fun x => ?_,fun y => ?_,fun x y => ?_⟩
  · rw [norm_tmul,mul_pow]
    exact mul_le_mul (hl _) (hc' _) (sq_nonneg _) ((sq_nonneg _).trans (hl x))
  · rw [norm_tmul,mul_pow]
    exact mul_le_mul (hr _) (hd' _) (sq_nonneg _) ((sq_nonneg _).trans (hr y))
  · rw [inner_tmul,he,hg]

theorem add (h : Separated K p q) (g : Separated L r s) :
    Separated (fun x y => K x y + L x y) (fun x => p x + r x) (fun y => q y + s y) := by
  obtain ⟨H,n,t,a,b,ha,hb,hl,hr,he⟩ := h
  obtain ⟨G,m,u,c,d,hc,hd,hc',hd',hg⟩ := g
  let ht := WithLp.prod_continuous_toLp 2 H G
  refine ⟨WithLp 2 (H × G),inferInstance,inferInstance,_,_,
    ht.comp_stronglyMeasurable (ha.prodMk hc),ht.comp_stronglyMeasurable (hb.prodMk hd),
    fun x => ?_,fun y => ?_,fun x y => ?_⟩
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add (hl x) (hc' x)
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add (hr y) (hd' y)
  · rw [WithLp.prod_inner_apply]
    exact congrArg₂ (·+·) (he x y) (hg x y)

theorem simple {a : X → ℂ} {b : Y → ℂ} (ha : Measurable a) (hb : Measurable b) :
    Separated (fun x y => a x * b y) (fun x => ‖a x‖^2) (fun y => ‖b y‖^2) := by
  refine ⟨ℂ,inferInstance,inferInstance,fun x => conj (a x),b,
    (Complex.continuous_conj.comp_stronglyMeasurable ha.stronglyMeasurable),hb.stronglyMeasurable,?_,fun _ => le_rfl,?_⟩
  · simp
  · simp [RCLike.inner_apply,mul_comm]

theorem scalar {a : X → ℝ} {b : Y → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Separated (fun x y => ((a x * b y : ℝ):ℂ)) (fun x => a x^2) (fun y => b y^2) := by
  simpa only [Function.comp_apply,Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    using simple (Complex.measurable_ofReal.comp ha) (Complex.measurable_ofReal.comp hb)

end Separated

end StrictPolya.Rows
end
end

/-! ## Finite combinations and restrictions of separated kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set

namespace Separated

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {K L : X → Y → ℂ} {p r : X → ℝ} {q s : Y → ℝ}

theorem zero : Separated (fun _ : X => fun _ : Y => 0) (fun _ => 0) (fun _ => 0) := by
  simpa using (simple (a := fun _ : X => 0) (b := fun _ : Y => 0)
    measurable_const measurable_const)

theorem one : Separated (fun _ : X => fun _ : Y => 1) (fun _ => 1) (fun _ => 1) := by
  simpa using (simple (a := fun _ : X => 1) (b := fun _ : Y => 1)
    measurable_const measurable_const)

theorem neg (h : Separated K p q) : Separated (fun x y => -K x y) p q := by
  obtain ⟨H,n,t,a,b,ha,hb,hl,hr,he⟩ := h
  refine ⟨H,n,t,a,-b,ha,hb.neg,hl,?_,?_⟩
  · simpa only [Pi.neg_apply,norm_neg] using hr
  · simp only [Pi.neg_apply,inner_neg_right,he,implies_true]

theorem sub (h : Separated K p q) (g : Separated L r s) :
    Separated (fun x y => K x y - L x y) (fun x => p x + r x) (fun y => q y + s y) :=
  (h.add g.neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)

theorem weighted (h : Separated K p q) {a : X → ℝ} {b : Y → ℝ}
    (ha : Measurable a) (hb : Measurable b) :
    Separated (fun x y => ((a x * b y:ℝ):ℂ) * K x y)
      (fun x => a x^2 * p x) (fun y => b y^2 * q y) :=
  (scalar ha hb).mul h

theorem balance (h : Separated K p q) {t : ℝ} (ht : 0 < t) :
    Separated K (fun x => t * p x) (fun y => t⁻¹ * q y) := by
  have he : Real.sqrt t * Real.sqrt (t⁻¹) = 1 := by
    rw [Real.sqrt_inv,mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne']
  have hw := h.weighted (a := fun _ => Real.sqrt t) (b := fun _ => Real.sqrt (t⁻¹))
    measurable_const measurable_const
  simpa only [he,Complex.ofReal_one,one_mul,Real.sq_sqrt ht.le,
    Real.sq_sqrt (inv_nonneg.mpr ht.le)] using hw

theorem restrict (h : Separated K p q) {A : Set X} {B : Set Y}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Separated (fun x y => if x ∈ A ∧ y ∈ B then K x y else 0) (A.indicator p) (B.indicator q) := by
  obtain ⟨H,n,t,a,b,ha',hb',hl,hr,he⟩ := h
  refine ⟨H,n,t,A.indicator a,B.indicator b,ha'.indicator ha,hb'.indicator hb,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ A
    · simpa only [indicator_of_mem hx] using hl x
    · simp [hx]
  · intro y
    by_cases hy : y ∈ B
    · simpa only [indicator_of_mem hy] using hr y
    · simp [hy]
  · intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx,hy,he]

theorem sum {ι : Type*} {F : ι → X → Y → ℂ} {P : ι → X → ℝ} {Q : ι → Y → ℝ}
    (t : Finset ι) (h : ∀ i ∈ t, Separated (F i) (P i) (Q i)) :
    Separated (fun x y => ∑ i ∈ t, F i x y) (fun x => ∑ i ∈ t, P i x)
      (fun y => ∑ i ∈ t, Q i y) := by
  induction t using Finset.induction_on with
  | empty => simpa using (zero (X := X) (Y := Y))
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem prod {ι : Type*} {F : ι → X → Y → ℂ} {P : ι → X → ℝ} {Q : ι → Y → ℝ}
    (t : Finset ι) (h : ∀ i ∈ t, Separated (F i) (P i) (Q i)) :
    Separated (fun x y => ∏ i ∈ t, F i x y) (fun x => ∏ i ∈ t, P i x)
      (fun y => ∏ i ∈ t, Q i y) := by
  induction t using Finset.induction_on with
  | empty => simpa using (one (X := X) (Y := Y))
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Separated

end StrictPolya.Rows
end
end

/-! ## Separated kernels represented by measurable parameter integrals -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

variable {X Y T : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T]

namespace Separated

theorem integral {μ : Measure T} {a : X → T → ℂ} {b : Y → T → ℂ}
    (ha : ∀ x, MemLp (a x) 2 μ) (hb : ∀ y, MemLp (b y) 2 μ)
    (hma : StronglyMeasurable fun x => (ha x).toLp (a x))
    (hmb : StronglyMeasurable fun y => (hb y).toLp (b y)) :
    Separated (fun x y => ∫ t, conj (a x t) * b y t ∂μ)
      (fun x => ∫ t, ‖a x t‖^2 ∂μ) (fun y => ∫ t, ‖b y t‖^2 ∂μ) := by
  refine ⟨Lp ℂ 2 μ,inferInstance,inferInstance,_,_,hma,hmb,fun x => ?_,fun y => ?_,fun x y => ?_⟩
  · rw [sq_norm_L2_eq_integral]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [(ha x).coeFn_toLp] with t h
    rw [h]
  · rw [sq_norm_L2_eq_integral]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [(hb y).coeFn_toLp] with t h
    rw [h]
  · rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(ha x).coeFn_toLp,(hb y).coeFn_toLp] with t h k
    rw [h,k,RCLike.inner_apply,mul_comm]

theorem integral_continuous [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    (μ : Measure T) [IsFiniteMeasure μ] {a : X → T → ℂ} {b : Y → T → ℂ}
    (hma : ∀ x, AEStronglyMeasurable (a x) μ) (hmb : ∀ y, AEStronglyMeasurable (b y) μ)
    (hca : ∀ t, Continuous fun x => a x t) (hcb : ∀ t, Continuous fun y => b y t)
    {A B : ℝ} (ha : ∀ x t, ‖a x t‖ ≤ A) (hb : ∀ y t, ‖b y t‖ ≤ B) :
    Separated (fun x y => ∫ t, conj (a x t) * b y t ∂μ)
      (fun x => ∫ t, ‖a x t‖^2 ∂μ) (fun y => ∫ t, ‖b y t‖^2 ∂μ) :=
  integral (fun x => MemLp.of_bound (hma x) A (Filter.Eventually.of_forall (ha x)))
    (fun y => MemLp.of_bound (hmb y) B (Filter.Eventually.of_forall (hb y)))
    (continuous_boundedL2Sections μ a A hma hca ha).stronglyMeasurable
    (continuous_boundedL2Sections μ b B hmb hcb hb).stronglyMeasurable

theorem unit_norm_bound (μ : Measure T) [IsFiniteMeasure μ] {f : T → ℂ}
    (hf : ∀ t, ‖f t‖ ≤ 1) :
    (∫ t, ‖f t‖^2 ∂μ) ≤ (μ Set.univ).toReal := by
  calc
    _ ≤ ∫ _ : T, (1:ℝ) ∂μ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (integrable_const _)
      filter_upwards with t
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hf t) 2
    _ = _ := by rw [integral_const,smul_eq_mul,mul_one,Measure.real]

end Separated

end StrictPolya.Rows
end
end

/-! ## Strong measurability of square-integrable kernel sections -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Metric TopologicalSpace

variable {X T : Type} [MeasurableSpace X] [MeasurableSpace T]

/-- Distances to fixed vectors suffice for strong measurability in a separable metric space. -/
theorem stronglyMeasurable_of_dist {H : Type} [MetricSpace H] [SecondCountableTopology H]
    {F : X → H} (h : ∀ v : H, Measurable (fun x => dist (F x) v)) : StronglyMeasurable F := by
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  suffices Measurable F from this.stronglyMeasurable
  apply measurable_of_isOpen
  intro s hs
  choose r hr hp using (Metric.isOpen_iff.mp hs)
  have hl : IsLindelof s := HereditarilyLindelofSpace.isLindelof _
  obtain ⟨t,ht,ht'⟩ := hl.elim_nhds_subcover' (fun v hv => ball v (r v hv))
    (fun v hv => ball_mem_nhds _ (hr v hv))
  have he : s = ⋃ v ∈ t, ball (v : H) (r v v.property) :=
    ht'.antisymm (iUnion₂_subset (fun v _ => hp v v.property))
  rw [he,preimage_iUnion₂]
  apply MeasurableSet.biUnion ht
  exact fun v _ => measurableSet_lt (h v) measurable_const

theorem stronglyMeasurable_sections {μ : Measure T} [SFinite μ]
    [SecondCountableTopology (Lp ℂ 2 μ)] {a : X → T → ℂ}
    (ha : ∀ x, MemLp (a x) 2 μ) (hm : Measurable (Function.uncurry a)) :
    StronglyMeasurable fun x => (ha x).toLp (a x) := by
  apply stronglyMeasurable_of_dist
  intro v
  have h : StronglyMeasurable (Function.uncurry (fun x t => ‖a x t-v t‖^2)) :=
    ((hm.sub ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)).norm.pow_const 2).stronglyMeasurable
  have he (x : X) : dist ((ha x).toLp (a x)) v = Real.sqrt (∫ t, ‖a x t-v t‖^2 ∂μ) := by
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),sq_norm_L2_eq_integral]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((ha x).toLp (a x)) v,(ha x).coeFn_toLp] with t h₁ h₂
    rw [h₁,Pi.sub_apply,h₂]
  simp_rw [he]
  exact h.integral_prod_right.measurable.sqrt

theorem Separated.integral_measurable {Y : Type} [MeasurableSpace Y] {μ : Measure T} [SFinite μ]
    [SecondCountableTopology (Lp ℂ 2 μ)] {a : X → T → ℂ} {b : Y → T → ℂ}
    (ha : ∀ x, MemLp (a x) 2 μ) (hb : ∀ y, MemLp (b y) 2 μ)
    (hma : Measurable (Function.uncurry a)) (hmb : Measurable (Function.uncurry b)) :
    Separated (fun x y => ∫ t, conj (a x t) * b y t ∂μ)
      (fun x => ∫ t, ‖a x t‖^2 ∂μ) (fun y => ∫ t, ‖b y t‖^2 ∂μ) :=
  Separated.integral ha hb (stronglyMeasurable_sections ha hma) (stronglyMeasurable_sections hb hmb)

end StrictPolya.Rows
end
end

/-! ## Fourier transforms with controlled physical L¹ norm -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Complex

variable {d : ℕ}

/-- A pointwise representative of a Fourier multiplier and a physical L¹ bound. -/
def FourierCost (K : Ambient d → ℂ) (b : ℝ) : Prop :=
  ∃ f : Ambient d → ℂ, Integrable f ∧ (∀ v, angularFourier f v = K v) ∧ ∫ x, ‖f x‖ ≤ b

theorem fourier_integrable {f : Ambient d → ℂ} (hf : Integrable f) (v : Ambient d) :
    Integrable (fun x => exp (-(↑⟪x,v⟫_ℝ * I)) * f x) := by
  apply hf.mono
  · apply AEStronglyMeasurable.mul _ hf.aestronglyMeasurable
    apply Continuous.aestronglyMeasurable
    fun_prop
  apply Filter.Eventually.of_forall
  intro x
  rw [norm_mul,← planeWave_conj,RCLike.norm_conj,planeWave_norm,one_mul]

theorem integrable_summable_norm {ι : Type*} [Countable ι] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ι → α → ℂ} (hf : ∀ i, Integrable (f i) μ)
    (hs : Summable (fun i => ∫ x, ‖f i x‖ ∂μ)) :
    Integrable (fun x => ∑' i, f i x) μ ∧
    (∫ x, ‖∑' i, f i x‖ ∂μ) ≤ ∑' i, ∫ x, ‖f i x‖ ∂μ := by
  have hp : ∀ i, 0 ≤ ∫ x, ‖f i x‖ ∂μ := fun i => integral_nonneg (fun _ => norm_nonneg _)
  have hle : (∫⁻ x, ‖∑' i, f i x‖ₑ ∂μ) ≤ ENNReal.ofReal (∑' i, ∫ x, ‖f i x‖ ∂μ) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hp hs]
    simp_rw [ofReal_integral_norm_eq_lintegral_eNorm (hf _)]
    rw [← lintegral_tsum (fun i => (hf i).aestronglyMeasurable.eNorm)]
    exact lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm
  have hi : Integrable (fun x => ∑' i, f i x) μ :=
    ⟨AEStronglyMeasurable.tsum (fun i => (hf i).1),hle.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi,?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hp),
    ofReal_integral_norm_eq_lintegral_eNorm hi]
  exact hle

namespace FourierCost

variable {K L : Ambient d → ℂ} {b c : ℝ}

theorem nonneg (h : FourierCost K b) : 0 ≤ b := by
  obtain ⟨f,_,_,hf⟩ := h
  exact (integral_nonneg (fun _ => norm_nonneg _)).trans hf

theorem mono (h : FourierCost K b) (hbc : b ≤ c) : FourierCost K c := by
  obtain ⟨f,hf,he,hb⟩ := h
  exact ⟨f,hf,he,hb.trans hbc⟩

theorem congr (h : FourierCost K b) (he : ∀ v, K v = L v) : FourierCost L b :=
  (funext he : K = L) ▸ h

theorem of_function {f : Ambient d → ℂ} (hf : Integrable f) :
    FourierCost (angularFourier f) (∫ x, ‖f x‖) := ⟨f,hf,fun _ => rfl,le_rfl⟩

theorem scale (h : FourierCost K b) (u : ℂ) :
    FourierCost (fun v => u * K v) (‖u‖ * b) := by
  obtain ⟨f,hf,he,hb⟩ := h
  refine ⟨fun x => u * f x,hf.const_mul _,fun v => ?_,?_⟩
  · dsimp only
    rw [← he,angularFourier,angularFourier,← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => mul_left_comm _ _ _))
  · simp only [norm_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

theorem translate (h : FourierCost K b) (q : Ambient d) :
    FourierCost (fun v => exp (↑⟪q,v⟫_ℝ * I) * K v) b := by
  obtain ⟨f,hf,he,hb⟩ := h
  refine ⟨fun x => f (x+q),hf.comp_add_right q,fun v => ?_,?_⟩
  · dsimp only
    rw [← he,angularFourier,angularFourier,← integral_add_right_eq_self
      (fun x => exp (-(↑⟪x,v⟫_ℝ * I)) * f x) q,← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only
    rw [← mul_assoc,← exp_add,inner_add_left,ofReal_add,
      show ↑⟪q,v⟫_ℝ * I + -((↑⟪x,v⟫_ℝ + ↑⟪q,v⟫_ℝ) * I) = -(↑⟪x,v⟫_ℝ * I) by ring]
  · rw [integral_add_right_eq_self (fun x => ‖f x‖)]
    exact hb

theorem series {ι : Type*} [Countable ι] {K : ι → Ambient d → ℂ} {p : ι → ℝ}
    (h : ∀ i, FourierCost (K i) (p i)) (hs : HasSum p b) :
    FourierCost (fun v => ∑' i, K i v) b := by
  choose f hf he hb using h
  have hn : Summable (fun i => ∫ x, ‖f i x‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hb hs.summable
  obtain ⟨hi,hle⟩ := integrable_summable_norm hf hn
  refine ⟨_,hi,fun v => ?_,hle.trans ((hn.tsum_le_tsum hb hs.summable).trans_eq hs.tsum_eq)⟩
  have ht := integral_tsum_of_summable_integral_norm (fun i => fourier_integrable (hf i) v)
  have hh : Summable (fun i => ∫ x, ‖exp (-(↑⟪x,v⟫_ℝ * I)) * f i x‖) := by
    simp only [norm_mul,← planeWave_conj,RCLike.norm_conj,planeWave_norm,one_mul]
    exact hn
  simp_rw [← he,angularFourier]
  rw [ht hh]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => tsum_mul_left.symm)

end FourierCost

end StrictPolya.Rows
end
end

/-! ## Fourier Separated -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Complex

def complexSign (z : ℂ) : ℂ := z / ‖z‖

theorem complexSign_mul_norm (z : ℂ) : complexSign z * (‖z‖:ℂ) = z := by
  by_cases hz : z = 0
  · simp [hz]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

theorem complexSign_norm (z : ℂ) : ‖complexSign z‖ ≤ 1 := by
  rw [complexSign,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

variable {d : ℕ}

theorem planeWave_pair (ξ η x : Ambient d) :
    conj (planeWave ξ x) * planeWave η x = exp (-(↑⟪x,ξ-η⟫_ℝ * I)) := by
  rw [planeWave_conj,planeWave,← exp_add,inner_sub_right,ofReal_sub]
  congr 1
  ring

theorem phase_separated (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (g : Ambient d → ℂ) (hg : AEStronglyMeasurable g μ) (hng : ∀ x, ‖g x‖ ≤ 1) :
    Separated (fun ξ η => ∫ x, conj (planeWave ξ x) * (planeWave η x * g x) ∂μ)
      (fun _ => (μ Set.univ).toReal) (fun _ => (μ Set.univ).toReal) := by
  let c := fun (η x : Ambient d) => planeWave η x * g x
  have ha (ξ : Ambient d) : AEStronglyMeasurable (planeWave ξ) μ := by
    apply Continuous.aestronglyMeasurable
    unfold planeWave
    fun_prop
  have hc (η : Ambient d) : AEStronglyMeasurable (c η) μ := (ha η).mul hg
  have ha' (ξ x : Ambient d) : ‖planeWave ξ x‖ ≤ 1 := (planeWave_norm ξ x).le
  have hc' (η x : Ambient d) : ‖c η x‖ ≤ 1 := by
    unfold c
    rw [norm_mul,planeWave_norm,one_mul]
    exact hng _
  have h₁ := Separated.integral_continuous μ ha hc
    (by intro x; unfold planeWave; fun_prop)
    (by intro x; unfold c planeWave; fun_prop) ha' hc'
  exact h₁.mono (fun ξ => Separated.unit_norm_bound μ (ha' ξ))
    (fun η => Separated.unit_norm_bound μ (hc' η))

theorem FourierCost.separated {K : Ambient d → ℂ} {b : ℝ} (h : FourierCost K b) :
    Separated (fun ξ η => K (ξ-η)) (fun _ => b) (fun _ => b) := by
  obtain ⟨f,hf,he,hb⟩ := h
  let μ : Measure (Ambient d) := volume.withDensity (fun x => ‖f x‖ₑ)
  have hu : μ Set.univ = ENNReal.ofReal (∫ x, ‖f x‖) := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hf]
    exact (withDensity_apply _ MeasurableSet.univ).trans (by rw [Measure.restrict_univ])
  let : IsFiniteMeasure μ := ⟨hu.trans_lt ENNReal.ofReal_lt_top⟩
  have hm : (μ Set.univ).toReal ≤ b := by
    rw [hu,ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _))]
    exact hb
  have hg : AEStronglyMeasurable f μ :=
    AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous volume
      (fun x => ‖f x‖ₑ)) hf.aestronglyMeasurable
  have hsg : AEStronglyMeasurable (fun x => complexSign (f x)) μ :=
    hg.div₀ (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.norm)
  have h₁ := phase_separated μ (fun x => complexSign (f x)) hsg (fun x => complexSign_norm _)
  apply Separated.congr (h₁.mono (r := fun _ => b) (s := fun _ => b) (fun _ => hm) (fun _ => hm))
  intro ξ η
  rw [← he,angularFourier]
  unfold μ
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aestronglyMeasurable.eNorm
    (Filter.Eventually.of_forall (fun x => by exact eNorm_lt_top))]
  apply integral_congr_ae
  filter_upwards with x
  rw [toReal_eNorm,Complex.real_smul,← mul_assoc (conj _),planeWave_pair,
    mul_comm (‖f x‖:ℂ),mul_assoc,complexSign_mul_norm]

end StrictPolya.Rows
end
end
