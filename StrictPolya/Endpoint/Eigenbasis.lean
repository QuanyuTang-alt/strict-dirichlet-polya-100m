/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Endpoint.Operator
import Mathlib.Tactic

/-! # Ordered orthonormal eigenbasis of the complex Dirichlet Laplacian -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

namespace Dirichlet
open DirichletPolya.Complexification
variable {d : ℕ} {Ω : Set (Space d)}


variable (ho : IsOpen Ω) (hf : volume Ω < ⊤)

theorem basis_graph (i : DirichletMode Ω) :
    graph ho (complexDirichletEigenbasis ho hf i)
      ((i.energy : ℂ) • complexDirichletEigenbasis ho hf i) := by
  rw [← mode_range,complexDirichletEigenbasis_apply]
  let u := dirichletModeFormVector ho hf i
  have hu : u ∈ Weak.graphModes Ω i.energy := by
    rw [Weak.graphModes_iff ho]
    intro v
    rw [domainEmbedding_dirichletModeFormVector,graphEnergy_dirichletModeFormVector]
  have hv : combine u.val 0 ∈ Weak.modes Ω i.energy := by
    refine (show reJet (combine u.val 0) ∈ Weak.realJets Ω i.energy ∧
      imJet (combine u.val 0) ∈ Weak.realJets Ω i.energy from ?_)
    rw [re_combine,im_combine]
    exact ⟨⟨u,hu,rfl⟩,Submodule.zero_mem _⟩
  refine ⟨⟨combine u.val 0,hv⟩,?_⟩
  change value Ω (combine u.val 0) = complexDirichletModeVector ho hf i
  rw [complexDirichletModeVector,← domainEmbedding_dirichletModeFormVector ho hf i,
    combine,map_zero,add_zero,domainEmbedding,comp_apply,complexify_restrictL2]
  rfl

include hf in
theorem ordered_basis (hd : 0 < d) (hne : Ω.Nonempty) :
    Monotone (fun n : ℕ => eigenvalue Ω (n + 1)) ∧
    Tendsto (fun n : ℕ => eigenvalue Ω (n + 1)) atTop atTop ∧
    ∃ b : HilbertBasis ℕ ℂ (State Ω), ∀ n : ℕ,
      graph ho (b n) ((eigenvalue Ω (n + 1) : ℂ) • b n) := by
  have h : (fun n : ℕ => eigenvalue Ω (n + 1)) = realDirichletEigenvalue hd ho hne hf :=
    funext (eigenvalue_eq hd ho hne hf)
  refine ⟨h.symm ▸ realDirichletEigenvalue_monotone hd ho hne hf,
    h.symm ▸ realDirichletEigenvalue_tendsto hd ho hne hf,?_⟩
  let e := (dirichletModeEnumeration hd ho hne hf).toEquiv
  refine ⟨(complexDirichletEigenbasis ho hf).reindex e.symm,fun n => ?_⟩
  rw [HilbertBasis.reindex_apply,eigenvalue_eq hd ho hne hf]
  exact basis_graph ho hf (e n)

end Dirichlet
end StrictPolya
end
end
