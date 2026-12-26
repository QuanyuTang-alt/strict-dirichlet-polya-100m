/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Random.Correction
public import StrictPolya.Rows.FourierSeparated
public import StrictPolya.Rows.KernelIntegral
public import StrictPolya.Rows.Unitary
import Mathlib.Tactic

/-! # Hilbert space kernels and their scalar envelopes -/

/-! ## Evaluation against square-integrable Hilbert rows without a separability assumption -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Bessel on each finite subset is enough to obtain an upper bound even for
    nonseparable coefficient spaces. -/
theorem row_energy_le {X : Type} [MeasurableSpace X] {ι : Type}
    (μ : Measure X) (T : H →L[ℂ] Lp ℂ 2 μ) (b : HilbertBasis ι ℂ H)
    (p : X → H) (hp : AEStronglyMeasurable p μ)
    (hT : ∀ u : H, (T u : X → ℂ) =ᵐ[μ] fun x => ⟪p x,u⟫_ℂ) :
    hilbertSchmidtEnergy T b ≤ ∫⁻ x, ENNReal.ofReal (‖p x‖^2) ∂μ := by
  unfold hilbertSchmidtEnergy
  simp_rw [ofReal_sq_norm_L2]
  have he (i : ι) : (fun x => ENNReal.ofReal (‖T (b i) x‖ ^ 2)) =ᵐ[μ]
      fun x => ENNReal.ofReal (‖⟪p x,b i⟫_ℂ‖ ^ 2) := by
    filter_upwards [hT (b i)] with x h
    rw [h]
  simp_rw [lintegral_congr_ae (he _)]
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  rw [← lintegral_finsetSum' s (fun i _ =>
    (hp.inner aestronglyMeasurable_const).norm.aemeasurable.pow_const 2 |>.ennreal_ofReal)]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← tsum_ofReal_norm_sq_inner b (p x)]
  simp_rw [norm_inner_symm (p x)]
  exact sum_le_tsum _

variable {d : ℕ} {p q : Ambient d → H}

def rowEvaluation (hp : MemLp p 2 (angularFrequencyMeasure d)) : H →L[ℂ] Frequency d :=
  l2KernelEvaluation _ p hp

omit [CompleteSpace H] in
theorem rowEvaluation_coeFn (hp : MemLp p 2 (angularFrequencyMeasure d)) (u : H) :
    (rowEvaluation hp u : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => ⟪p ξ,u⟫_ℂ :=
  l2KernelEvaluation_coeFn _ _ _ _

theorem rowEvaluation_energy (hp : MemLp p 2 (angularFrequencyMeasure d)) :
    FiniteEnergy (rowEvaluation hp) := by
  apply lt_of_le_of_lt (row_energy_le _ _ (referenceBasis H) p hp.aestronglyMeasurable (rowEvaluation_coeFn hp))
  rw [← ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

theorem rowEvaluation_kernel (hp : MemLp p 2 (angularFrequencyMeasure d))
    (hq : MemLp q 2 (angularFrequencyMeasure d)) :
    HasKernel ((rowEvaluation hp).comp (adjoint (rowEvaluation hq)))
      (fun ξ η => ⟪p ξ,q η⟫_ℂ) := by
  refine ⟨fun ξ => rowEvaluation hq (p ξ),
    (rowEvaluation hq).continuous.comp_aestronglyMeasurable hp.aestronglyMeasurable,fun u => ?_,fun ξ => ?_⟩
  · rw [comp_apply]
    filter_upwards [rowEvaluation_coeFn hp (adjoint (rowEvaluation hq) u)] with ξ h
    rw [h,adjoint_inner_right]
  · filter_upwards [rowEvaluation_coeFn hq (p ξ)] with η h
    rw [h,inner_conj_symm]

theorem rowEvaluation_price (hp : MemLp p 2 (angularFrequencyMeasure d))
    (w : RealSymbol d) (hw : ∀ ξ, 0 ≤ w ξ) :
    (tr (w.op * (rowEvaluation hp).comp (adjoint (rowEvaluation hp)))).re ≤
      ∫ ξ, w ξ * ‖p ξ‖^2 ∂angularFrequencyMeasure d := by
  have hb : w.root.op * w.root.op = w.op := by rw [← RealSymbol.op_mul,w.root_mul_self hw]
  have ha := rowEvaluation_energy hp
  have hn := ha.gram.mul_left w.root.op
  have ht := tr_mul_comm hn w.root.op
  rw [← mul_assoc,hb] at ht
  rw [ht]
  have he := (ha.comp_left w.root.op).gram_trace
  rw [adjoint_comp,RealSymbol.adjoint_op] at he
  let L := w.root.op.comp (rowEvaluation hp)
  have htr : tr (w.root.op * (rowEvaluation hp).comp (adjoint (rowEvaluation hp)) *
      w.root.op) = ((hilbertSchmidtEnergy L (referenceBasis H)).toReal : ℂ) := he
  rw [htr,Complex.ofReal_re]
  let a := fun ξ => (w.root ξ : ℂ) • p ξ
  have hm : AEStronglyMeasurable a (angularFrequencyMeasure d) :=
    (Complex.measurable_ofReal.comp w.root.meas).aestronglyMeasurable.smul hp.aestronglyMeasurable
  have hc (u : H) :
      (L u : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => ⟪a ξ,u⟫_ℂ := by
    filter_upwards [w.root.coeFn (rowEvaluation hp u),rowEvaluation_coeFn hp u] with ξ h₁ h₂
    simp only [L,a,comp_apply,h₁,h₂,inner_smul_left,Complex.conj_ofReal]
  have hle := row_energy_le _ _ (referenceBasis H) a hm hc
  have hh (ξ : Ambient d) : ‖a ξ‖^2 = w ξ * ‖p ξ‖^2 := by
    unfold a
    rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,RealSymbol.root_apply,Real.sq_sqrt (hw ξ)]
  simp_rw [hh] at hle
  have hi : Integrable (fun ξ => w ξ * ‖p ξ‖^2) (angularFrequencyMeasure d) := by
    obtain ⟨c,hc⟩ := w.bound
    apply (((memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp).const_mul c).mono'
      (w.meas.aestronglyMeasurable.mul ((hp.aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable))
    filter_upwards with ξ
    simp only [Pi.mul_apply]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖p ξ‖)]
    exact mul_le_mul_of_nonneg_right (hc ξ) (sq_nonneg _)
  have hpos : ∀ ξ, 0 ≤ w ξ * ‖p ξ‖^2 := fun ξ => mul_nonneg (hw ξ) (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hpos)] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg hpos))

end StrictPolya.Rows
end
end

/-! ## Diagonal positive majorants for Hermitian parts of row operators -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open StrictPolya.Random

variable {d : ℕ} {hd : 100000000 ≤ d}

/-- The positive majorant is a fixed operator on the row space. The price
    already uses the averaged row multipliers, so no sample variable occurs. -/
def OrderBound (hd : 100000000 ≤ d) (A : Big d) (c : ℝ) : Prop :=
  Nuclear A ∧ ∃ B : Big d, Nuclear B ∧ B.IsPositive ∧ diagonal B = B ∧
    (∀ u, |(⟪A u,u⟫_ℂ).re| ≤ (⟪B u,u⟫_ℂ).re) ∧ totalPrice hd B ≤ c

namespace OrderBound

variable {A D : Big d} {b c : ℝ}

theorem nuclear (h : OrderBound hd A b) : Nuclear A := h.1

theorem mono (h : OrderBound hd A b) (hbc : b ≤ c) : OrderBound hd A c := by
  obtain ⟨ha,B,hb,hp,hdg,ho,hc⟩ := h
  exact ⟨ha,B,hb,hp,hdg,ho,hc.trans hbc⟩

theorem add (h : OrderBound hd A b) (h' : OrderBound hd D c) :
    OrderBound hd (A+D) (b+c) := by
  obtain ⟨ha,B,hb,hp,hdg,ho,hc⟩ := h
  obtain ⟨ha',C,hb',hp',hdg',ho',hc'⟩ := h'
  refine ⟨ha.add ha',B+C,hb.add hb',hp.add hp',?_,?_,?_⟩
  · rw [diagonal_add,hdg,hdg']
  · intro u
    rw [add_apply,add_apply,inner_add_left,inner_add_left,Complex.add_re,Complex.add_re]
    exact (abs_add_le _ _).trans (add_le_add (ho u) (ho' u))
  · rw [totalPrice_add hd hb hb']
    exact add_le_add hc hc'

theorem neg (h : OrderBound hd A c) : OrderBound hd (-A) c := by
  obtain ⟨ha,B,hb,hp,hdg,ho,hc⟩ := h
  refine ⟨ha.neg,B,hb,hp,hdg,fun u => ?_,hc⟩
  rw [neg_apply,inner_neg_left,Complex.neg_re,abs_neg]
  exact ho u

theorem sub (h : OrderBound hd A b) (h' : OrderBound hd D c) :
    OrderBound hd (A-D) (b+c) := by rw [sub_eq_add_neg]; exact h.add h'.neg

theorem adj (h : OrderBound hd A c) : OrderBound hd (adjoint A) c := by
  obtain ⟨ha,B,hb,hp,hdg,ho,hc⟩ := h
  refine ⟨ha.adj,B,hb,hp,hdg,fun u => ?_,hc⟩
  rw [adjoint_inner_left,← inner_conj_symm u (A u),Complex.conj_re]
  exact ho u

theorem plus_adjoint (h : OrderBound hd A c) :
    OrderBound hd (A + adjoint A) (2*c) := by rw [two_mul]; exact h.add h.adj

theorem zero : OrderBound hd (0 : Big d) 0 := by
  refine ⟨Nuclear.zero,0,Nuclear.zero,isPositive_zero,?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    rw [diagonal,pairedFiniteBlockDiagonal_apply,pairedFiniteBlockEntry_apply,zero_apply,zero_apply]
  · simp
  · have he (i : Index (4*d)) : pairedFiniteBlockEntry (0 : Big d) i i = 0 := by
      rw [pairedFiniteBlockEntry,zero_comp,comp_zero]
    simp [totalPrice,he,tr_zero]

theorem sum {ι : Type*} {L : ι → Big d} {p : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, OrderBound hd (L i) (p i)) :
    OrderBound hd (∑ i ∈ s, L i) (∑ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (hd := hd))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end OrderBound

end StrictPolya.Rows
end
end

/-! ## Single-block extensions and their averaged trace prices -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open StrictPolya.Random

variable {d n : ℕ}

/-- Extend a block from input l to output i by zero on all other components. -/
def place (i l : Index n) (A : ScalarOp d) : Operator d n :=
  (pairedFiniteBlockInclusion i).comp (A.comp (PiLp.proj 2 _ l))

theorem place_apply (i l : Index n) (A : ScalarOp d) (x : RowSpace d n) (j : Index n) :
    place i l A x j = if j = i then A (x l) else 0 := by
  rw [place,comp_apply,comp_apply,pairedFiniteBlockInclusion_apply,PiLp.proj_apply,PiLp.single_apply]
  by_cases h : j = i <;> simp [h]

theorem place_inner (i l : Index n) (A : ScalarOp d) (x y : RowSpace d n) :
    ⟪place i l A x,y⟫_ℂ = ⟪A (x l),y i⟫_ℂ := by
  rw [place,comp_apply,← adjoint_proj,adjoint_inner_left,comp_apply,PiLp.proj_apply,PiLp.proj_apply]

theorem place_adj (i l : Index n) (A : ScalarOp d) :
    adjoint (place i l A) = place l i (adjoint A) := by
  rw [place,place,adjoint_comp,adjoint_comp,adjoint_proj,← adjoint_proj i,adjoint_adjoint,comp_assoc]

theorem place_nuclear (i l : Index n) {A : ScalarOp d} (ha : Nuclear A) :
    Nuclear (place i l A) :=
  (ha.comp_right (PiLp.proj 2 (fun _ : Index n => Frequency d) l)).comp_left
    (pairedFiniteBlockInclusion (blocks := fun _ : Index n => Frequency d) i)

theorem place_positive (i : Index n) {A : ScalarOp d} (ha : A.IsPositive) :
    (place i i A).IsPositive := by
  have h := ha.conj_adjoint
    (pairedFiniteBlockInclusion (blocks := fun _ : Index n => Frequency d) i)
  rw [← adjoint_proj i,adjoint_adjoint,adjoint_proj] at h
  exact h

@[simp] theorem place_zero (i l : Index n) : place i l (0 : ScalarOp d) = 0 := by
  rw [place,zero_comp,comp_zero]

theorem place_add (i l : Index n) (A B : ScalarOp d) :
    place i l (A+B) = place i l A + place i l B := by
  rw [place,place,place,add_comp,comp_add]

theorem place_sub (i l : Index n) (A B : ScalarOp d) :
    place i l (A-B) = place i l A - place i l B := by
  rw [place,place,place,sub_comp,comp_sub]

theorem entry_place (i l j k : Index n) (A : ScalarOp d) :
    pairedFiniteBlockEntry (place i l A) j k = if j = i ∧ k = l then A else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [pairedFiniteBlockEntry,comp_apply,comp_apply,PiLp.proj_apply,place_apply,
    pairedFiniteBlockInclusion_apply,PiLp.single_apply]
  by_cases h : j = i
  · by_cases g : k = l
    · simp [h,g]
    · simp [g,Ne.symm g]
  · simp [h]

theorem place_diagonal (i : Index n) (A : ScalarOp d) : diagonal (place i i A) = place i i A := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro j
  rw [diagonal,pairedFiniteBlockDiagonal_apply,entry_place,place_apply]
  by_cases h : j = i <;> simp [h]

theorem place_price (hd : 100000000 ≤ d) (i : Index (4*d)) (A : ScalarOp d) :
    totalPrice hd (place i i A) = (tr ((wbar hd i).op * A)).re := by
  unfold totalPrice
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [entry_place,ite_eq_left ⟨rfl,rfl⟩]
  · intro j _ hj
    simp [entry_place,hj,tr_zero]

theorem sum_places (D : Operator d n) :
    (∑ i, ∑ l, place i l (pairedFiniteBlockEntry D i l)) = D := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro j
  have he : ∑ l, pairedFiniteBlockInclusion (blocks := fun _ : Index n => Frequency d) l (v l) = v := by
    apply PiLp.ext
    intro i
    rw [WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [pairedFiniteBlockInclusion_apply,PiLp.single_eq_same]
    · intro l _ hl
      rw [pairedFiniteBlockInclusion_apply,PiLp.single_apply,ite_eq_right (Ne.symm hl)]
  simp only [sum_apply,WithLp.ofLp_sum,Finset.sum_apply,place_apply]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq,pairedFiniteBlockEntry,comp_apply]
  rw [← map_sum,← map_sum,he,PiLp.proj_apply]

end StrictPolya.Rows
end
end

/-! ## The Hermitian majorant of a pair of Hilbert–Schmidt factors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open StrictPolya.Random
open scoped ComplexOrder

variable {H G D : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]

theorem FiniteEnergy.cross {A : H →L[ℂ] G} {C : H →L[ℂ] D}
    (ha : FiniteEnergy A) (hc : FiniteEnergy C) :
    Nuclear (A.comp (adjoint C)) := by
  let b := referenceBasis H
  have he : Expansion (A.comp (adjoint C)) (C ∘ b) (A ∘ b) := by
    constructor
    · apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _
        ((hs_summable_columns C b hc).add (hs_summable_columns A b ha))
      intro i
      dsimp only [Function.comp_apply]
      nlinarith only [sq_nonneg (‖C (b i)‖ - ‖A (b i)‖),sq_nonneg ‖C (b i)‖,sq_nonneg ‖A (b i)‖]
    · intro x y
      rw [comp_apply,← adjoint_inner_left]
      have hf := b.hasSum_inner_mul_inner (adjoint A y) (adjoint C x)
      simp only [adjoint_inner_left,adjoint_inner_right] at hf
      simpa only [Function.comp_apply,mul_comm,adjoint_inner_right] using hf
  exact he.nuclear

theorem real_cross_le (A : H →L[ℂ] G) (C : H →L[ℂ] D) (x : G) (y : D) :
    |(⟪(A.comp (adjoint C)) y,x⟫_ℂ).re| ≤
      (⟪((1/2:ℂ) • A.comp (adjoint A)) x,x⟫_ℂ).re +
      (⟪((1/2:ℂ) • C.comp (adjoint C)) y,y⟫_ℂ).re := by
  rw [comp_apply,← adjoint_inner_right,smul_apply,smul_apply,inner_smul_left,inner_smul_left,
    comp_apply,comp_apply,← adjoint_inner_right A,← adjoint_inner_right C,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  norm_num [Complex.mul_re,← Complex.ofReal_pow]
  nlinarith only [sq_nonneg (‖adjoint C y‖ - ‖adjoint A x‖)]

variable {d : ℕ}

theorem half_gram_positive (A : H →L[ℂ] G) :
    ((1/2:ℂ) • A.comp (adjoint A)).IsPositive :=
  (isPositive_self_comp_adjoint A).smul_of_nonneg
    (by rw [Complex.nonneg_iff]; norm_num)

theorem place_half_price (hd : 100000000 ≤ d) (i : Index (4*d)) (A : ScalarOp d) :
    totalPrice hd (place i i ((1/2:ℂ) • A)) =
      (tr ((wbar hd i).op * A)).re/2 := by
  rw [place_price,mul_smul_comm,tr_smul,Complex.mul_re]
  norm_num
  ring

theorem orderBound_cross (hd : 100000000 ≤ d) (i l : Index (4*d))
    {A C : H →L[ℂ] Frequency d} (ha : FiniteEnergy A) (hc : FiniteEnergy C) :
    OrderBound hd (place i l (A.comp (adjoint C)))
      ((tr ((wbar hd i).op * A.comp (adjoint A))).re/2 +
       (tr ((wbar hd l).op * C.comp (adjoint C))).re/2) := by
  have hb := place_nuclear i i (ha.gram.smul (1/2:ℂ))
  have hd' := place_nuclear l l (hc.gram.smul (1/2:ℂ))
  refine ⟨place_nuclear i l (ha.cross hc),_,hb.add hd',
    (place_positive i (half_gram_positive A)).add (place_positive l (half_gram_positive C)),
    ?_,?_,?_⟩
  · rw [diagonal_add,place_diagonal,place_diagonal]
  · intro u
    rw [add_apply,inner_add_left,Complex.add_re,place_inner,place_inner,place_inner]
    exact real_cross_le A C (u i) (u l)
  · rw [totalPrice_add hd hb hd',place_half_price,place_half_price]

end StrictPolya.Rows
end
end

/-! ## Kernel-level calculus for single row blocks -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open StrictPolya.Random

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)}
  {K L : Kernel d} {b c : ℝ}

theorem HasKernel.unique {A B : ScalarOp d} (ha : HasKernel A K) (hb : HasKernel B K) :
    A = B := by
  apply ContinuousLinearMap.ext
  intro v
  exact Lp.ext ((ha.integral v).trans (hb.integral v).symm)

theorem HasKernel.unique_ae {A B : ScalarOp d} (ha : HasKernel A K) (hb : HasKernel B L)
    (he : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      ∀ᵐ η ∂angularFrequencyMeasure d, K ξ η = L ξ η) : A = B := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  refine (ha.integral v).trans (Filter.EventuallyEq.trans ?_ (hb.integral v).symm)
  filter_upwards [he] with ξ h
  apply integral_congr_ae
  filter_upwards [h] with η h'
  rw [h']

/-- A row pair with an actual operator and a positive block-diagonal cost witness. -/
def KernelBound (hd : 100000000 ≤ d) (i l : Index (4*d)) (K : Kernel d) (c : ℝ) : Prop :=
  ∃ A : ScalarOp d, HasKernel A K ∧ OrderBound hd (place i l A) c

namespace KernelBound

theorem apply {A : ScalarOp d} (h : KernelBound hd i l K c) (ha : HasKernel A K) :
    OrderBound hd (place i l A) c := by
  obtain ⟨B,hb,hc⟩ := h
  rw [ha.unique hb]
  exact hc

theorem apply_ae {A : ScalarOp d} (h : KernelBound hd i l K c) (ha : HasKernel A L)
    (he : ∀ᵐ ξ ∂angularFrequencyMeasure d, ∀ᵐ η ∂angularFrequencyMeasure d, K ξ η = L ξ η) :
    OrderBound hd (place i l A) c := by
  obtain ⟨B,hb,hc⟩ := h
  rw [← hb.unique_ae ha he]
  exact hc

theorem congr (h : KernelBound hd i l K c) (he : ∀ ξ η, K ξ η = L ξ η) :
    KernelBound hd i l L c := (show K = L from funext fun ξ => funext (he ξ)) ▸ h

theorem mono (h : KernelBound hd i l K b) (hbc : b ≤ c) : KernelBound hd i l K c := by
  obtain ⟨A,ha,h⟩ := h
  exact ⟨A,ha,h.mono hbc⟩

theorem zero : KernelBound hd i l (fun _ _ => 0) 0 := by
  refine ⟨0,HasKernel.zero,?_⟩
  rw [place_zero]
  exact OrderBound.zero

theorem add (h : KernelBound hd i l K b) (g : KernelBound hd i l L c) :
    KernelBound hd i l (fun ξ η => K ξ η + L ξ η) (b+c) := by
  obtain ⟨A,ha,h⟩ := h
  obtain ⟨B,hb,g⟩ := g
  refine ⟨A+B,ha.add hb,?_⟩
  rw [place_add]
  exact h.add g

theorem sub (h : KernelBound hd i l K b) (g : KernelBound hd i l L c) :
    KernelBound hd i l (fun ξ η => K ξ η - L ξ η) (b+c) := by
  obtain ⟨A,ha,h⟩ := h
  obtain ⟨B,hb,g⟩ := g
  refine ⟨A-B,ha.sub hb,?_⟩
  rw [place_sub]
  exact h.sub g

theorem sum {ι : Type*} (s : Finset ι) {W : ι → Kernel d} {p : ι → ℝ}
    (h : ∀ j ∈ s, KernelBound hd i l (W j) (p j)) :
    KernelBound hd i l (fun ξ η => ∑ j ∈ s, W j ξ η) (∑ j ∈ s, p j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (hd := hd) (i := i) (l := l))
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

end KernelBound

end StrictPolya.Rows
end
end

/-! ## Weighted endpoint integrals and Hilbert-row bounds on active supports -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 180000

open StrictPolya.Random

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)} {p q : Ambient d → ℝ}
  {b c : ℝ}

theorem wbar_lower (hd : 100000000 ≤ d) (i : Index (4*d)) :
    ∃ m : ℝ, 0 < m ∧ ∀ ξ ∈ support i, m ≤ wbar hd i ξ := by
  obtain ⟨m,hm,h⟩ := cost_minimum hd i
  refine ⟨m,hm,?_⟩
  intro ξ hξ
  let x : Multipliers.carrier hd i := ⟨ξ,Multipliers.in_carrier hd hξ⟩
  rw [wbar_support,dite_eq_left hξ,meanMap_apply]
  have hi := (ContinuousMap.evalCLM ℝ x).integrable_comp (cost_integrable hd i)
  simpa using integral_mono (integrable_const m) hi (fun ω => h ω x)

/-- Squared feature mass before normalization by phase volume. -/
def Envelope (hd : 100000000 ≤ d) (i : Index (4*d)) (p : Ambient d → ℝ) (b : ℝ) : Prop :=
  Integrable (fun ξ => wbar hd i ξ * p ξ) (angularFrequencyMeasure d) ∧
  (∫ ξ, wbar hd i ξ * p ξ ∂angularFrequencyMeasure d) ≤ b

namespace Envelope

theorem mono (h : Envelope hd i p b) (hbc : b ≤ c) : Envelope hd i p c :=
  ⟨h.1,h.2.trans hbc⟩

theorem scale (h : Envelope hd i p b) {t : ℝ} (ht : 0 ≤ t) :
    Envelope hd i (fun ξ => t * p ξ) (t*b) := by
  unfold Envelope
  simp_rw [mul_left_comm (wbar hd i _) t,integral_const_mul]
  exact ⟨h.1.const_mul t,mul_le_mul_of_nonneg_left h.2 ht⟩

theorem add (h : Envelope hd i p b) (g : Envelope hd i q c) :
    Envelope hd i (fun ξ => p ξ + q ξ) (b+c) := by
  unfold Envelope
  simp_rw [mul_add]
  exact ⟨h.1.add g.1,(integral_add h.1 g.1).trans_le (add_le_add h.2 g.2)⟩

theorem dominated (h : Envelope hd i p b) (hm : Measurable q) (hp : ∀ ξ, 0 ≤ q ξ)
    (hle : ∀ ξ ∈ support i, q ξ ≤ p ξ) : Envelope hd i q b := by
  have hc (ξ : Ambient d) : wbar hd i ξ * q ξ ≤ wbar hd i ξ * p ξ := by
    by_cases hξ : ξ ∈ support i
    · exact mul_le_mul_of_nonneg_left (hle ξ hξ) (wbar_nonneg hd i ξ)
    · simp [wbar_support,hξ]
  have hq : Integrable (fun ξ => wbar hd i ξ * q ξ) (angularFrequencyMeasure d) := by
    apply h.1.mono' (((wbar hd i).meas.mul hm).aestronglyMeasurable)
    filter_upwards with ξ
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (wbar_nonneg hd i ξ) (hp ξ))]
    exact hc _
  exact ⟨hq,(integral_mono hq h.1 hc).trans h.2⟩

theorem memLp {H : Type} [NormedAddCommGroup H] {a : Ambient d → H}
    (h : Envelope hd i p b) (hm : StronglyMeasurable a) (ha : ∀ ξ, ‖a ξ‖^2 ≤ p ξ) :
    MemLp ((support i).indicator a) 2 (angularFrequencyMeasure d) := by
  obtain ⟨m,hm',hl⟩ := wbar_lower hd i
  have hsm := (hm.indicator (support_measurableSet i)).aestronglyMeasurable
    (μ := angularFrequencyMeasure d)
  apply (memLp_two_iff_integrable_sq_norm hsm).mpr
  apply (h.1.div_const m).mono' (hsm.norm.aemeasurable.pow_const 2).aestronglyMeasurable
  filter_upwards with ξ
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),le_div_iff₀ hm',mul_comm _ m]
  by_cases hξ : ξ ∈ support i
  · rw [Set.indicator_of_mem hξ]
    exact mul_le_mul (hl ξ hξ) (ha ξ) (sq_nonneg _) (wbar_nonneg hd i ξ)
  · simp [hξ,wbar_support]

theorem price {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a : Ambient d → H} (h : Envelope hd i p b) (hm : StronglyMeasurable a)
    (ha : ∀ ξ, ‖a ξ‖^2 ≤ p ξ) :
    let A := rowEvaluation (h.memLp hm ha)
    (tr ((wbar hd i).op * A.comp (adjoint A))).re ≤ b := by
  refine (rowEvaluation_price (h.memLp hm ha) _ (wbar_nonneg hd i)).trans ?_
  apply le_trans _ h.2
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ =>
    mul_nonneg (wbar_nonneg hd i ξ) (sq_nonneg _)) h.1 ?_
  filter_upwards with ξ
  by_cases hξ : ξ ∈ support i
  · rw [Set.indicator_of_mem hξ]
    exact mul_le_mul_of_nonneg_left (ha ξ) (wbar_nonneg hd i ξ)
  · simp [hξ,wbar_support]

end Envelope

theorem Separated.kernelBound_additive {K : Kernel d} (h : Separated K p q)
    (hp : Envelope hd i p b) (hq : Envelope hd l q c) :
    KernelBound hd i l (restrictKernel (support i) (support l) K) (b/2+c/2) := by
  obtain ⟨H,n,t,u,a,e,ha,he,ha',he',hv⟩ := h.complete
  have hl := hp.memLp ha ha'
  have hr := hq.memLp he he'
  refine ⟨_,(rowEvaluation_kernel hl hr).congr ?_,
    (orderBound_cross hd i l (rowEvaluation_energy hl) (rowEvaluation_energy hr)).mono ?_⟩
  · intro ξ η
    by_cases hξ : ξ ∈ support i <;> by_cases hη : η ∈ support l <;>
      simp [restrictKernel,hξ,hη,hv]
  · exact add_le_add (div_le_div_of_nonneg_right (hp.price ha ha') (by norm_num))
      (div_le_div_of_nonneg_right (hq.price he he') (by norm_num))

theorem Separated.kernelBound {K : Kernel d} (h : Separated K p q)
    (hp : Envelope hd i p (b^2)) (hq : Envelope hd l q (c^2))
    (hb : 0 < b) (hc : 0 < c) :
    KernelBound hd i l (restrictKernel (support i) (support l) K) (b*c) := by
  have ht := div_pos hc hb
  apply ((h.balance ht).kernelBound_additive (hp.scale ht.le)
    (hq.scale (inv_nonneg.mpr ht.le))).mono
  apply le_of_eq
  field_simp
  ring

end StrictPolya.Rows
end
end
