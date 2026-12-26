/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Trial
public import StrictPolya.Endpoint.Weak
import Mathlib.Tactic

/-! # The complex Dirichlet Laplacian and its eigenspaces -/

/-! ## The natural embedding of the complex closed form into the domain L² space -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Dirichlet
open DirichletPolya.Complexification
variable {d : ℕ} {Ω : Set (Space d)}

/-- Complex domain L² with Lebesgue measure restricted to the given set. -/
abbrev State (Ω : Set (Space d)) := Lp ℂ 2 (volume.restrict Ω)

/-- The complex graph as a closed linear subspace. -/
def form (Ω : Set (Space d)) : Submodule ℂ (Jet d) :=
  extension (dirichletGraph Ω)

theorem mem_form (u : Jet d) : u ∈ form Ω ↔ u ∈ formDomain Ω :=
  (Weak.formDomain_iff u).symm

instance form_complete (Ω : Set (Space d)) : CompleteSpace (form Ω) := by
  have h : IsClosed ((form Ω : Submodule ℂ (Jet d)) : Set (Jet d)) := by
    rw [show (form Ω : Set (Jet d)) = formDomain Ω from Set.ext mem_form]
    exact isClosed_closure
  exact @IsClosed.completeSpace_coe _ _ _ _ h

/-- Restriction of the value component to Ω. -/
def value (Ω : Set (Space d)) : Jet d →L[ℂ] State Ω :=
  (LpToLpRestrictCLM (Space d) ℂ ℂ volume 2 Ω).comp
    (PiLp.proj 2 (fun _ : Fin (d+1) => Lp ℂ 2 (volume : Measure (Space d))) 0)

def embedding (Ω : Set (Space d)) : form Ω →L[ℂ] State Ω :=
  (value Ω).comp (form Ω).subtypeL

def realJet (Ω : Set (Space d)) : form Ω →L[ℝ] dirichletGraph Ω :=
  (reJet.comp ((form Ω).subtypeL.restrictScalars ℝ)).codRestrict _ fun u => u.property.1

def imagJet (Ω : Set (Space d)) : form Ω →L[ℝ] dirichletGraph Ω :=
  (imJet.comp ((form Ω).subtypeL.restrictScalars ℝ)).codRestrict _ fun u => u.property.2

theorem liftValue (u : form Ω) : (u : Jet d) 0 =
    complexifyL2 volume (graphValue Ω (realJet Ω u)) +
      Complex.I • complexifyL2 volume (graphValue Ω (imagJet Ω u)) :=
  (complexL2_decomposition volume ((u : Jet d) 0)).symm

theorem embedding_eq (u : form Ω) :
    embedding Ω u =
      complexifyL2 (volume.restrict Ω) (domainEmbedding Ω (realJet Ω u)) +
      Complex.I • complexifyL2 (volume.restrict Ω) (domainEmbedding Ω (imagJet Ω u)) := by
  change LpToLpRestrictCLM (Space d) ℂ ℂ volume 2 Ω ((u : Jet d) 0) = _
  rw [liftValue,map_add,map_smul]
  simp only [domainEmbedding,comp_apply,complexify_restrictL2]

theorem embedding_compact (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    IsCompactOperator (embedding Ω) := by
  have h := (domainEmbedding_isCompactOperator hs hf).clm_comp (complexifyL2 (volume.restrict Ω))
  rw [show ⇑(embedding Ω) = _ from funext (@embedding_eq d Ω)]
  exact (h.comp_clm (realJet Ω)).add ((h.comp_clm (imagJet Ω)).smul Complex.I)

theorem inner_embedding (hs : MeasurableSet Ω) (u v : form Ω) :
    ⟪embedding Ω u,embedding Ω v⟫_ℂ = ⟪(u : Jet d) 0,(v : Jet d) 0⟫_ℂ := by
  rw [embedding_eq,embedding_eq,liftValue,liftValue]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    complexifyL2_inner,graphValue_inner_eq_domain hs]

theorem embedding_injective (hs : MeasurableSet Ω) : Function.Injective (embedding Ω) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  by_contra h
  have h0 := inner_embedding hs u u
  rw [hu,inner_zero_left,eq_comm,inner_self_eq_zero] at h0
  exact Weak.value_ne _ ((mem_form _).mp u.property) (fun he => h (Subtype.ext he)) h0

end Dirichlet
end StrictPolya
end
end

/-! ## The compact Riesz solution operator for the shifted Dirichlet form -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Dirichlet
open DirichletPolya.Complexification
variable {d : ℕ} {Ω : Set (Space d)}

theorem real_value (u : dirichletGraph Ω) :
    complexifyL2 (volume.restrict Ω) (domainEmbedding Ω u) ∈ (embedding Ω).range := by
  have hu : combine u 0 ∈ form Ω := by
    rw [mem_form,Weak.formDomain_iff,re_combine,im_combine]
    exact ⟨u.property,Submodule.zero_mem _⟩
  refine ⟨⟨combine u 0,hu⟩,?_⟩
  change value Ω (combine u 0) = _
  rw [combine,map_zero,add_zero,domainEmbedding,comp_apply,complexify_restrictL2]
  rfl

theorem embedding_dense (ho : IsOpen Ω) : DenseRange (embedding Ω) := by
  let S := (embedding Ω).range.topologicalClosure
  let c := complexifyL2 (volume.restrict Ω)
  have hr (f : DomainL2 Ω) : c f ∈ S := by
    refine (domainEmbedding_denseRange ho).induction_on (p:=fun x => c x ∈ S) f ?_ ?_
    · exact (embedding Ω).range.isClosed_topologicalClosure.preimage c.continuous
    · exact fun u => (embedding Ω).range.le_topologicalClosure (real_value u)
  intro v
  change v ∈ S
  rw [← complexL2_decomposition (volume.restrict Ω) v]
  exact S.add_mem (hr _) (S.smul_mem _ (hr _))

def inverseShift (Ω : Set (Space d)) : State Ω →L[ℂ] State Ω :=
  (embedding Ω).comp (adjoint (embedding Ω))

theorem inverse_compact (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    IsCompactOperator (inverseShift Ω) :=
  (embedding_compact hs hf).comp_clm (adjoint (embedding Ω))

theorem inverse_selfAdjoint (Ω : Set (Space d)) : IsSelfAdjoint (inverseShift Ω) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  simp only [inverseShift,adjoint_comp,adjoint_adjoint]

theorem inverse_injective (ho : IsOpen Ω) : Function.Injective (inverseShift Ω) := by
  have hd : Dense ((embedding Ω).range : Set (State Ω)) := embedding_dense ho
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff,ContinuousLinearMap.orthogonal_range,
    LinearMap.ker_eq_bot] at hd
  exact (self_comp_adjoint_injective_iff _).mpr hd

theorem graph_pair (hs : MeasurableSet Ω) (u v : form Ω) :
    ⟪v,u⟫_ℂ = ⟪embedding Ω v,embedding Ω u⟫_ℂ +
      ∑ i : Fin d, ⟪(v : Jet d) i.succ,(u : Jet d) i.succ⟫_ℂ := by
  rw [inner_embedding hs]
  change ⟪(v : Jet d),(u : Jet d)⟫_ℂ = _
  rw [PiLp.inner_apply,Fin.sum_univ_succ]

theorem form_iff (hs : MeasurableSet Ω) (u : form Ω) (g : State Ω) :
    adjoint (embedding Ω) (embedding Ω u + g) = u ↔
      ∀ v : form Ω, (∑ i : Fin d, ⟪(v : Jet d) i.succ,(u : Jet d) i.succ⟫_ℂ) =
        ⟪embedding Ω v,g⟫_ℂ := by
  constructor
  · intro h v
    have he := adjoint_inner_right (embedding Ω) v (embedding Ω u + g)
    rw [h,graph_pair hs,inner_add_right] at he
    exact add_left_cancel he
  intro h
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right,inner_add_right,graph_pair hs,h]

end Dirichlet
end StrictPolya
end
end

/-! ## Self-adjoint inverse on the range of the shifted solution operator -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Dirichlet
open DirichletPolya.Complexification
variable {d : ℕ} {Ω : Set (Space d)}

section Inverse

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (R : H →L[ℂ] H) (hi : Function.Injective R)

/-- Invert a bounded injective resolvent on its actual range and undo the shift. -/
def unshift : H →ₗ.[ℂ] H where
  domain := R.range
  toFun := (LinearEquiv.ofInjective R.toLinearMap hi).symm.toLinearMap -
    (R.range : Submodule ℂ H).subtype

def solution (f : H) : (unshift R hi).domain := ⟨R f,f,rfl⟩

theorem unshift_solution (f : H) :
    unshift R hi (solution R hi f) = f - R f := by
  let e := LinearEquiv.ofInjective R.toLinearMap hi
  change e.symm (e f) - R f = _
  rw [LinearEquiv.symm_apply_apply]

theorem solution_onto : Function.Surjective (solution R hi) := by
  rintro ⟨x,f,hf⟩
  exact ⟨f,Subtype.ext hf⟩

variable [CompleteSpace H]

theorem dense_unshift (ha : IsSelfAdjoint R) : Dense ((unshift R hi).domain : Set H) := by
  change Dense (R.range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff,ContinuousLinearMap.orthogonal_range,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp ha,LinearMap.ker_eq_bot]
  exact hi

theorem selfAdjoint_unshift (ha : IsSelfAdjoint R) : IsSelfAdjoint (unshift R hi) := by
  let A := unshift R hi
  have hR : ∀ f g : H, ⟪R f,g⟫_ℂ = ⟪f,R g⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha
  have hd : Dense (A.domain : Set H) := dense_unshift R hi ha
  have happ (f : H) : A (solution R hi f) = f - R f := unshift_solution R hi f
  have hsym : A.IsFormalAdjoint A := by
    intro u v
    obtain ⟨f,rfl⟩ := solution_onto R hi u
    obtain ⟨g,rfl⟩ := solution_onto R hi v
    change ⟪A (solution R hi f),R g⟫_ℂ = ⟪R f,A (solution R hi g)⟫_ℂ
    rw [happ,happ,inner_sub_left,inner_sub_right,hR f g]
  have hrec (u : A.adjoint.domain) : R ((u : H) + A.adjoint u) = (u : H) := by
    apply ext_inner_right ℂ
    intro f
    have h := LinearPMap.adjoint_isFormalAdjoint (hT:=hd) u (solution R hi f)
    change ⟪A.adjoint u,R f⟫_ℂ = ⟪(u : H),A (solution R hi f)⟫_ℂ at h
    rw [happ,inner_sub_right] at h
    rw [hR,inner_add_left,h,add_sub_cancel]
  change A.adjoint = A
  apply le_antisymm
  swap
  · exact LinearPMap.IsFormalAdjoint.le_adjoint hd hsym
  refine ⟨?_,?_⟩
  · intro x hx
    exact ⟨x + A.adjoint ⟨x,hx⟩,hrec ⟨x,hx⟩⟩
  intro u v huv
  let f := (u : H) + A.adjoint u
  have hv : v = solution R hi f := Subtype.ext (huv.symm.trans (hrec u).symm)
  rw [hv,happ]
  change A.adjoint u = f - R f
  rw [show R f = (u : H) from hrec u]
  exact (add_sub_cancel_left _ _).symm

end Inverse

end Dirichlet
end StrictPolya
end
end

/-! ## The complex Dirichlet Laplacian and its weak graph -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Dirichlet
open DirichletPolya.Complexification
variable {d : ℕ} {Ω : Set (Space d)}

variable (ho : IsOpen Ω)

/-- The positive Dirichlet Laplacian on the domain L² space. -/
def laplacian : State Ω →ₗ.[ℂ] State Ω :=
  unshift (inverseShift Ω) (inverse_injective ho)

theorem selfAdjoint : IsSelfAdjoint (laplacian ho) :=
  selfAdjoint_unshift _ _ (inverse_selfAdjoint _)

theorem dense : Dense ((laplacian ho).domain : Set (State Ω)) :=
  dense_unshift _ _ (inverse_selfAdjoint _)

def graph (x g : State Ω) :=
  ∃ v : (laplacian ho).domain, (v : State Ω) = x ∧ laplacian ho v = g

theorem graph_iff (x g : State Ω) :
    graph ho x g ↔ inverseShift Ω (x + g) = x := by
  constructor
  · rintro ⟨v,rfl,rfl⟩
    obtain ⟨f,rfl⟩ := solution_onto (inverseShift Ω) (inverse_injective ho) v
    unfold laplacian
    rw [unshift_solution]
    change inverseShift Ω (inverseShift Ω f + (f - inverseShift Ω f)) = inverseShift Ω f
    rw [add_sub_cancel]
  intro h
  refine ⟨solution (inverseShift Ω) (inverse_injective ho) (x+g),h,?_⟩
  unfold laplacian
  rw [unshift_solution,h,add_sub_cancel_left]

theorem weak_eq (u : form Ω) (g : State Ω) :
    graph ho (embedding Ω u) g ↔
      ∀ v : form Ω, (∑ i : Fin d, ⟪(v : Jet d) i.succ,(u : Jet d) i.succ⟫_ℂ) =
        ⟪embedding Ω v,g⟫_ℂ := by
  rw [graph_iff,← form_iff ho.measurableSet,inverseShift,comp_apply,
    (embedding_injective ho.measurableSet).eq_iff]

theorem graph_description (x g : State Ω) :
    graph ho x g ↔ ∃ u ∈ formDomain Ω, value Ω u = x ∧
      ∀ v ∈ formDomain Ω, (∑ i : Fin d, ⟪v i.succ,u i.succ⟫_ℂ) = ⟪value Ω v,g⟫_ℂ := by
  constructor
  · intro h
    let u := adjoint (embedding Ω) (x + g)
    have he : embedding Ω u = x := (graph_iff ho x g).mp h
    refine ⟨u,(mem_form _).mp u.property,he,fun v hv => ?_⟩
    exact (weak_eq ho u g).mp (he.symm ▸ h) ⟨v,(mem_form v).mpr hv⟩
  rintro ⟨u,hu,rfl,h⟩
  exact (weak_eq ho ⟨u,(mem_form _).mpr hu⟩ g).mpr fun v => h (v : Jet d) ((mem_form (Ω:=Ω) (v : Jet d)).mp v.property)

theorem modes_eq (u : form Ω) (s : ℝ) :
    (u : Jet d) ∈ Weak.modes Ω s ↔ graph ho (embedding Ω u) ((s : ℂ) • embedding Ω u) := by
  rw [Weak.modes_iff ho,weak_eq]
  constructor
  · rintro ⟨_,h⟩ v
    rw [inner_smul_right,inner_embedding ho.measurableSet]
    simpa only [inner_smul_right] using h (v : Jet d) ((mem_form (Ω:=Ω) (v : Jet d)).mp v.property)
  intro h
  refine ⟨(mem_form _).mp u.property,fun v hv => ?_⟩
  have he := h ⟨v,(mem_form _).mpr hv⟩
  rw [inner_smul_right,inner_embedding ho.measurableSet] at he
  rw [inner_smul_right]
  exact he

end Dirichlet
end StrictPolya
end
end

/-! ## The complex dimension of each operator eigenspace -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Dirichlet
open DirichletPolya.Complexification
variable {d : ℕ} {Ω : Set (Space d)}

variable (ho : IsOpen Ω)

def modeValue (Ω : Set (Space d)) (s : ℝ) : Weak.modes Ω s →ₗ[ℂ] State Ω :=
  (value Ω).toLinearMap.comp (Weak.modes Ω s).subtype

include ho

theorem mode_injective (s : ℝ) : Function.Injective (modeValue Ω s) := by
  have h (u : Weak.modes Ω s) : (u : Jet d) ∈ form Ω :=
    (mem_form _).mpr (((Weak.modes_iff ho _).mp u.property).1)
  intro u v he
  have hv : (⟨u,h u⟩ : form Ω) = ⟨v,h v⟩ := embedding_injective ho.measurableSet he
  exact Subtype.ext (congrArg (fun z : form Ω => (z : Jet d)) hv)

theorem mode_range (s : ℝ) (x : State Ω) :
    x ∈ (modeValue Ω s).range ↔ graph ho x ((s : ℂ) • x) := by
  constructor
  · rintro ⟨u,rfl⟩
    have hu : (u : Jet d) ∈ form Ω :=
      (mem_form _).mpr (((Weak.modes_iff ho _).mp u.property).1)
    exact (modes_eq ho ⟨u,hu⟩ s).mp u.property
  intro h
  obtain ⟨u,hu,he,_⟩ := (graph_description ho x _).mp h
  let v : form Ω := ⟨u,(mem_form _).mpr hu⟩
  have hx : embedding Ω v = x := he
  have hm := (modes_eq ho v s).mpr (by rw [hx];exact h)
  exact ⟨⟨u,hm⟩,he⟩

theorem mode_multiplicity (hd : 0 < d) (hne : Ω.Nonempty) (hf : volume Ω < ⊤)
    (s : ℝ) : FiniteDimensional ℂ (modeValue Ω s).range ∧
      {n : ℕ | eigenvalue Ω (n+1) = s}.Finite ∧
      {n : ℕ | eigenvalue Ω (n+1) = s}.ncard = Module.finrank ℂ (modeValue Ω s).range := by
  obtain ⟨hV,hfin,hm⟩ := Weak.multiplicity hd ho hne hf s
  rw [LinearMap.finrank_range_of_inj (mode_injective ho s)]
  exact ⟨Module.Finite.range _,hfin,hm.symm⟩

theorem resolvent_graph (hf : volume Ω < ⊤) :
    ∃ R : State Ω →L[ℂ] State Ω, IsCompactOperator R ∧
      ∀ f g : State Ω, graph ho f g ↔ R (f+g) = f :=
  ⟨inverseShift Ω,inverse_compact ho.measurableSet hf,graph_iff ho⟩

end Dirichlet
end StrictPolya
end
end
