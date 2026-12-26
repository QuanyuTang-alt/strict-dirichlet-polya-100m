/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
Modified for the explicit bound. This module now imports Forms.Order and
Forms.Similarity directly in place of HighDimPolya.HighDimension.
-/
module

public import HighDimPolya.Forms.Order
public import HighDimPolya.Forms.Similarity
public import HighDimPolya.Statement
import Mathlib.Tactic

/-! # Agreement of the statement with the Dirichlet operator

The zero-extended form domain has the same graph in both constructions.
The low-energy eigenspace gives one min–max inequality. Projection onto the
low modes is injective on every admissible trial space and gives the other.
This identifies the infimum, including every repeated eigenvalue. -/

@[expose] public section
noncomputable section
namespace DirichletPolya
open HighDimPolya MeasureTheory Set
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ} {Ω : Set (Space d)}

theorem formDomain_eq (Ω : Set (Space d)) :
    formDomain Ω = (dirichletGraph Ω : Set (Jet d)) := by
  unfold formDomain
  change closure _ = closure ((smoothJet Ω).range : Set (Jet d))
  congr 1
  ext u
  constructor
  · rintro ⟨f,hf,hc,hs,h0,hD⟩
    let w : smoothCore Ω := ⟨f,hf,hc,hs⟩
    refine ⟨w,?_⟩
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change smoothValue Ω w = u 0
      exact Lp.ext ((smoothCore_memLp w).coeFn_toLp.trans h0.symm)
    simp only [smoothJet,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,Fin.cases_succ]
    exact Lp.ext ((smoothCore_deriv_memLp w (coordinate j)).coeFn_toLp.trans (hD j).symm)
  · rintro ⟨w,rfl⟩
    refine ⟨w.val,w.property.1,w.property.2.1,w.property.2.2,
      (smoothCore_memLp w).coeFn_toLp,fun i => ?_⟩
    simp only [smoothJet,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,Fin.cases_succ]
    exact (smoothCore_deriv_memLp w (coordinate i)).coeFn_toLp

lemma jet_inequality_iff (hs : MeasurableSet Ω) (u : dirichletGraph Ω) (E : ℝ) :
    ((∑ i : Fin d, ‖u.val i.succ‖^2) ≤ E * ‖u.val 0‖^2) ↔
      graphEnergy Ω u u ≤ E * ‖domainEmbedding Ω u‖^2 := by
  change ((∑ i : Fin d, ‖graphDeriv Ω i u‖^2) ≤ E * ‖graphValue Ω u‖^2) ↔ _
  rw [← real_inner_self_eq_norm_sq (graphValue Ω u),graphValue_inner_eq_domain hs,
    real_inner_self_eq_norm_sq]
  simp only [graphEnergy,real_inner_self_eq_norm_sq]

theorem mem_trialLevels_iff (ho : IsOpen Ω) (hf : volume Ω < ⊤) (j : ℕ) (E : ℝ) :
    E ∈ trialLevels Ω j ↔ j ≤ realDirichletCount ho hf E := by
  constructor
  · rintro ⟨V,hV,_,hj,h⟩
    rw [formDomain_eq] at hV
    have hsub : V ≤ dirichletGraph Ω := hV
    refine hj.trans (finrank_le_realDirichletCount ho hf (Submodule.inclusion hsub)
      (Submodule.inclusion_injective hsub) ?_)
    intro u
    exact (jet_inequality_iff ho.measurableSet _ _).mp (h u.val u.property)
  intro hj
  obtain ⟨V,hV,he,h⟩ := exists_realDirichlet_inclusive_trial_space ho hf E
  let W := V.map (dirichletGraph Ω).subtype
  refine ⟨W,?_,Module.Finite.map _ _,?_,?_⟩
  · rw [formDomain_eq]
    rintro _ ⟨u,_,rfl⟩
    exact u.property
  · rw [show Module.finrank ℝ W = Module.finrank ℝ V from
      Submodule.finrank_map_subtype_eq _ _,he]
    exact hj
  · rintro _ ⟨u,hu,rfl⟩
    exact (jet_inequality_iff ho.measurableSet u E).mpr (h u hu)

theorem trialLevels_eq_Ici (hd : 0 < d) (ho : IsOpen Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) (n : ℕ) :
    trialLevels Ω (n+1) =
      Ici (realDirichletEigenvalue hd ho (nonempty_of_measure_ne_zero hp.ne') hf n) := by
  ext E
  rw [mem_trialLevels_iff ho hf,realDirichletCount_ge_iff hd ho
    (nonempty_of_measure_ne_zero hp.ne') hf,mem_Ici]

/-- Exact identification with the increasing enumeration of all Dirichlet
operator modes. The left side uses one-based indexing. -/
theorem eigenvalue_eq (hd : 0 < d) (ho : IsOpen Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) (n : ℕ) :
    eigenvalue Ω (n+1) =
      realDirichletEigenvalue hd ho (nonempty_of_measure_ne_zero hp.ne') hf n := by
  rw [eigenvalue,trialLevels_eq_Ici hd ho hp hf]
  exact isLeast_Ici.csInf_eq

theorem counted_indices (hd : 0 < d) (ho : IsOpen Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) (E : ℝ) :
    {n : ℕ | eigenvalue Ω (n+1) ≤ E} = Iio (realDirichletCount ho hf E) := by
  ext n
  rw [mem_ofPred_eq,eigenvalue_eq hd ho hp hf,
    ← realDirichletCount_ge_iff hd ho (nonempty_of_measure_ne_zero hp.ne') hf,mem_Iio]
  exact Iff.rfl

theorem countingFunction_eq (hd : 0 < d) (ho : IsOpen Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) (E : ℝ) :
    countingFunction Ω E = realDirichletCount ho hf E := by
  rw [countingFunction,counted_indices hd ho hp hf,ncard_Iio_nat]

end DirichletPolya

end
end
