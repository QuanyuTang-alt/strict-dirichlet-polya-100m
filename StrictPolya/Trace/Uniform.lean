/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Average.Order
public import StrictPolya.Rows.Energy

/-! # Uniform nuclear bounds for a family of operators -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {X : Type*}

/-- A common bound for the sums of products in nuclear expansions.
No measurability of the witnessing expansions is required. -/
def UniformNuclear (A : X → H →L[ℂ] G) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∃ (ι : Type) (u : ι → H) (v : ι → G),
    Expansion (A x) u v ∧ ∑' i, ‖u i‖ * ‖v i‖ ≤ C

namespace UniformNuclear
variable {A B : X → H →L[ℂ] G}

section Algebra
omit [CompleteSpace H] [CompleteSpace G]

theorem atPoint (ha : UniformNuclear A) (x : X) : Nuclear (A x) := by
  obtain ⟨_,_,h⟩ := ha
  obtain ⟨ι,u,v,he,_⟩ := h x
  exact he.nuclear

theorem bounded (ha : UniformNuclear A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (extendedTraceNorm (A x)).toReal ≤ C := by
  obtain ⟨C,hC,h⟩ := ha
  refine ⟨C,hC,fun x => ?_⟩
  obtain ⟨ι,u,v,he,hl⟩ := h x
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (he.trace_norm_le.trans (ENNReal.ofReal_le_ofReal hl))).trans_eq (ENNReal.toReal_ofReal hC)

theorem const {D : H →L[ℂ] G} (h : Nuclear D) : UniformNuclear (fun _ : X => D) := by
  obtain ⟨ι,u,v,he⟩ := h
  exact ⟨∑' i, ‖u i‖ * ‖v i‖,tsum_nonneg (fun _ => by positivity),fun _ =>
    ⟨ι,u,v,he,le_rfl⟩⟩

theorem zero : UniformNuclear (0 : X → H →L[ℂ] G) := const Nuclear.zero

theorem add (ha : UniformNuclear A) (hb : UniformNuclear B) : UniformNuclear (A+B) := by
  obtain ⟨C,hC,h⟩ := ha
  obtain ⟨D,hD,k⟩ := hb
  refine ⟨C+D,add_nonneg hC hD,fun x => ?_⟩
  obtain ⟨ι,u,v,he,hl⟩ := h x
  obtain ⟨κ,p,q,hf,hm⟩ := k x
  refine ⟨_,_,_,he.add hf,?_⟩
  rw [Summable.tsum_sum he.summable hf.summable]
  exact add_le_add hl hm

theorem sum {ι : Type*} [Fintype ι] {S : ι → X → H →L[ℂ] G}
    (h : ∀ i, UniformNuclear (S i)) : UniformNuclear (fun x => ∑ i, S i x) := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction _ UniformNuclear (fun _ _ ha hb => ha.add hb)
    zero (fun i _ => h i)

end Algebra

omit [CompleteSpace H] in
theorem post (ha : UniformNuclear A) {S : X → G →L[ℂ] K} {M : ℝ}
    (hM : 0 ≤ M) (hs : ∀ x, ‖S x‖ ≤ M) :
    UniformNuclear (fun x => (S x).comp (A x)) := by
  obtain ⟨C,hC,h⟩ := ha
  refine ⟨M*C,mul_nonneg hM hC,fun x => ?_⟩
  obtain ⟨ι,u,v,he,hl⟩ := h x
  refine ⟨_,_,_,he.comp_left (S x),le_trans ?_ (mul_le_mul_of_nonneg_left hl hM)⟩
  rw [← tsum_mul_left]
  apply (he.comp_left (S x)).summable.tsum_le_tsum _ (he.summable.mul_left M)
  intro i
  rw [Function.comp_apply,mul_left_comm M]
  exact mul_le_mul_of_nonneg_left ((S x).le_of_opNorm_le (hs x) _) (norm_nonneg _)

omit [CompleteSpace G] in
theorem pre (ha : UniformNuclear A) {S : X → K →L[ℂ] H} {M : ℝ}
    (hM : 0 ≤ M) (hs : ∀ x, ‖S x‖ ≤ M) :
    UniformNuclear (fun x => (A x).comp (S x)) := by
  obtain ⟨C,hC,h⟩ := ha
  refine ⟨M*C,mul_nonneg hM hC,fun x => ?_⟩
  obtain ⟨ι,u,v,he,hl⟩ := h x
  refine ⟨_,_,_,he.comp_right (S x),le_trans ?_ (mul_le_mul_of_nonneg_left hl hM)⟩
  rw [← tsum_mul_left]
  apply (he.comp_right (S x)).summable.tsum_le_tsum _ (he.summable.mul_left M)
  intro i
  rw [Function.comp_apply,← mul_assoc]
  have ht : ‖adjoint (S x)‖ ≤ M := by simpa only [adjoint.norm_map] using hs x
  exact mul_le_mul_of_nonneg_right ((adjoint (S x)).le_of_opNorm_le ht _) (norm_nonneg _)

theorem gram {L : H →L[ℂ] G} (h : Rows.FiniteEnergy L) {S : X → K →L[ℂ] H}
    {M : ℝ} (hs : ∀ x, ‖S x‖ ≤ M) :
    UniformNuclear (fun x => (L.comp (S x)).comp (adjoint (L.comp (S x)))) := by
  refine ⟨(hilbertSchmidtEnergy L (referenceBasis H)).toReal * M^2,by positivity,fun x => ?_⟩
  have he := h.comp_right (S x)
  refine ⟨_,_,_,he.expansion,?_⟩
  have ht := hs_summable_columns _ _ he
  have hg := hilbertSchmidtEnergy_comp_right L (S x) (referenceBasis K) (referenceBasis H)
  have hh := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ne_of_lt h) ENNReal.ofReal_ne_top) hg
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  apply le_trans _ (hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hs x) 2)
    ENNReal.toReal_nonneg))
  unfold hilbertSchmidtEnergy
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) ht, ENNReal.toReal_ofReal
    (tsum_nonneg (fun _ => sq_nonneg _))]
  simp only [Function.comp_apply,sq,le_refl]

end UniformNuclear
end StrictPolya
end
end
