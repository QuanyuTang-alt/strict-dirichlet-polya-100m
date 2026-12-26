/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Endpoint.Spectrum
import Mathlib.Tactic

/-! # Complex Dirichlet eigenspaces and spectral multiplicities -/

@[expose] public section
noncomputable section
namespace StrictPolya.Weak
open HighDimPolya MeasureTheory Filter Set ContinuousLinearMap
open DirichletPolya.Complexification
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {Ω : Set (Space d)} {s : ℝ}

def graphModes (Ω : Set (Space d)) (s : ℝ) : Submodule ℝ (dirichletGraph Ω) :=
  (realDirichletEigenspace Ω s).comap (domainEmbedding Ω).toLinearMap

def realJets (Ω : Set (Space d)) (s : ℝ) : Submodule ℝ (JetL2 d) :=
  (graphModes Ω s).map (dirichletGraph Ω).subtype

def modes (Ω : Set (Space d)) (s : ℝ) : Submodule ℂ (Jet d) :=
  extension (realJets Ω s)

lemma graphModes_iff (ho : IsOpen Ω) (u : dirichletGraph Ω) :
    u ∈ graphModes Ω s ↔
      ∀ v : dirichletGraph Ω,
        graphEnergy Ω u v = s * ⟪domainEmbedding Ω u,domainEmbedding Ω v⟫_ℝ := by
  rw [← realDirichletOperator_weakEigen_iff ho]
  change domainEmbedding Ω u ∈ realDirichletEigenspace Ω s ↔ _
  rw [mem_realDirichletEigenspace]
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨v,hv,h.trans (congrArg (s • ·) hv.symm)⟩
  rintro ⟨v,hv,h⟩
  exact ⟨v,hv,h.trans (congrArg (s • ·) hv)⟩

lemma realJets_iff (ho : IsOpen Ω) (u : JetL2 d) :
    u ∈ realJets Ω s ↔ u ∈ dirichletGraph Ω ∧
      ∀ v ∈ dirichletGraph Ω, (∑ i : Fin d, ⟪v i.succ,u i.succ⟫_ℝ) =
          s * ⟪v 0,u 0⟫_ℝ := by
  have he (a b : dirichletGraph Ω) : graphEnergy Ω a b =
      ∑ i : Fin d, ⟪b.val i.succ,a.val i.succ⟫_ℝ :=
    Finset.sum_congr rfl (fun _ _ => real_inner_comm _ _)
  have hm (a b : dirichletGraph Ω) :
      ⟪domainEmbedding Ω a,domainEmbedding Ω b⟫_ℝ =
        ⟪b.val 0,a.val 0⟫_ℝ :=
    (graphValue_inner_eq_domain ho.measurableSet a b).symm.trans (real_inner_comm _ _)
  rw [realJets,Submodule.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨a.property,fun v hv => ?_⟩
    have h := (graphModes_iff ho a).mp ha ⟨v,hv⟩
    rw [he,hm] at h
    exact h
  rintro ⟨hu,h⟩
  refine ⟨⟨u,hu⟩,(graphModes_iff ho _).mpr ?_,rfl⟩
  intro b
  rw [he,hm]
  exact h _ b.property


lemma jet_re (u v : Jet d) (i : Fin (d+1)) :
    (⟪u i,v i⟫_ℂ).re = ⟪reJet u i,reJet v i⟫_ℝ + ⟪imJet u i,imJet v i⟫_ℝ := by
  have h := sq_norm (u+v) i
  rw [map_add,map_add,PiLp.add_apply,PiLp.add_apply,PiLp.add_apply,
    norm_add_sq (𝕜:=ℂ),norm_add_sq_real,norm_add_sq_real,
    sq_norm u i,sq_norm v i] at h
  change RCLike.re ⟪u i,v i⟫_ℂ = _
  linarith only [h]

lemma jet_im (u v : Jet d) (i : Fin (d+1)) :
    (⟪u i,v i⟫_ℂ).im = ⟪reJet u i,imJet v i⟫_ℝ - ⟪imJet u i,reJet v i⟫_ℝ := by
  have h := jet_re u (Complex.I • v) i
  rw [re_I,im_I,PiLp.neg_apply,inner_neg_right,PiLp.smul_apply,inner_smul_right,
    Complex.I_mul_re] at h
  linarith only [h]


lemma formDomain_iff (u : Jet d) :
    u ∈ formDomain Ω ↔ reJet u ∈ dirichletGraph Ω ∧ imJet u ∈ dirichletGraph Ω := by
  change u ∈ DirichletPolya.complexFormDomain Ω ↔ _
  rw [DirichletPolya.Complexification.mem_iff,DirichletPolya.formDomain_eq]
  rfl

/-- The eigenspace of the weak Dirichlet form, on complex zero-extension jets. -/
theorem modes_iff (ho : IsOpen Ω) (u : Jet d) :
    u ∈ modes Ω s ↔ u ∈ formDomain Ω ∧
      ∀ v ∈ formDomain Ω, (∑ i : Fin d, ⟪v i.succ,u i.succ⟫_ℂ) =
          ⟪v 0,(s : ℂ) • (u 0)⟫_ℂ := by
  change reJet u ∈ realJets Ω s ∧ imJet u ∈ realJets Ω s ↔ _
  rw [realJets_iff ho,realJets_iff ho,formDomain_iff]
  constructor
  · rintro ⟨⟨hr,hR⟩,⟨hi,hI⟩⟩
    refine ⟨⟨hr,hi⟩,fun v hv => ?_⟩
    obtain ⟨hvr,hvi⟩ := (formDomain_iff v).mp hv
    rw [inner_smul_right]
    apply Complex.ext
    · rw [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero]
      simp_rw [jet_re]
      rw [Finset.sum_add_distrib,hR _ hvr,hI _ hvi,mul_add]
    rw [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero]
    simp_rw [jet_im]
    rw [Finset.sum_sub_distrib,hI _ hvr,hR _ hvi,mul_sub]
  rintro ⟨⟨hr,hi⟩,hu⟩
  have he (v : JetL2 d) (hv : v ∈ dirichletGraph Ω) :=
    hu (combine v 0) ((formDomain_iff _).mpr
      (by rw [re_combine,im_combine]; exact ⟨hv,Submodule.zero_mem _⟩))
  refine ⟨⟨hr,fun v hv => ?_⟩,⟨hi,fun v hv => ?_⟩⟩
  · have h := congrArg Complex.re (he v hv)
    simp only [inner_smul_right,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,jet_re,re_combine,im_combine,PiLp.zero_apply,
      inner_zero_left,add_zero] at h
    exact h
  have h := congrArg Complex.im (he v hv)
  simp only [inner_smul_right,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,jet_im,re_combine,im_combine,PiLp.zero_apply,
    inner_zero_left,sub_zero] at h
  exact h


lemma image_graphModes (Ω : Set (Space d)) (s : ℝ) :
    Submodule.map (domainEmbedding Ω).toLinearMap (graphModes Ω s) =
      realDirichletEigenspace Ω s := by
  apply Submodule.map_comap_eq_of_le
  intro v hv
  obtain ⟨u,rfl,_⟩ := (mem_realDirichletEigenspace s v).mp hv
  exact realDirichletOperator_representative Ω u

def equivalence (ho : IsOpen Ω) (s : ℝ) :
    realJets Ω s ≃ₗ[ℝ] realDirichletEigenspace Ω s :=
  ((dirichletGraph Ω).equivSubtypeMap (graphModes Ω s)).symm.trans
    (((graphModes Ω s).equivMapOfInjective (domainEmbedding Ω).toLinearMap
      (domainEmbedding_injective ho.measurableSet)).trans
        (LinearEquiv.ofEq _ _ (image_graphModes Ω s)))

lemma real_multiplicity (hd : 0 < d) (ho : IsOpen Ω) (hf : volume Ω < ⊤) (s : ℝ) :
    FiniteDimensional ℝ (realDirichletEigenspace Ω s) ∧
      Module.finrank ℝ (realDirichletEigenspace Ω s) =
        {i : DirichletMode Ω | i.energy = s}.ncard := by
  by_cases h : ∃ i : DirichletMode Ω, i.energy = s
  · obtain ⟨i,rfl⟩ := h
    refine ⟨?_,?_⟩
    · have hp := dirichletMode_energy_pos hd ho hf i
      have he : i.energy + 1 ≠ 0 := by positivity
      rw [realDirichletEigenspace_eq_resolvent ho _ he]
      exact dirichletResolvent_finiteDimensional_eigenspace ho hf (inv_ne_zero he)
    rw [← Nat.card_coe_set_eq]
    exact (dirichletMode_energy_fibre_eq_dirichlet_finrank ho i.1).symm
  have hb : realDirichletEigenspace Ω s = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨u,rfl,he⟩ := (mem_realDirichletEigenspace s x).mp hx
    by_contra hu
    exact h (exists_dirichletMode_of_eigenvector hd ho hf s u
      (fun he' => hu (congrArg Subtype.val he')) he)
  have hz : {i : DirichletMode Ω | i.energy = s} = ∅ :=
    eq_empty_of_forall_notMem (fun i hi => h ⟨i,hi⟩)
  rw [hb,hz]
  exact ⟨inferInstance,by simp⟩


/-- Every finite-energy complex mode is counted with exactly its complex eigenspace dimension. -/
theorem multiplicity (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hf : volume Ω < ⊤) (s : ℝ) :
    FiniteDimensional ℂ (modes Ω s) ∧ {n : ℕ | eigenvalue Ω (n+1) = s}.Finite ∧
      Module.finrank ℂ (modes Ω s) = {n : ℕ | eigenvalue Ω (n+1) = s}.ncard := by
  have hfin := ((minmax_data d hd Ω ho hne hf).2 s).1
  have hn : {n : ℕ | eigenvalue Ω (n+1) = s}.Finite :=
    hfin.subset (fun _ he => le_of_eq he)
  obtain ⟨hf₀,hR⟩ := real_multiplicity hd ho hf s
  let e := equivalence ho s
  have : FiniteDimensional ℝ (realJets Ω s) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  obtain ⟨hf',he'⟩ := extension_dim (realJets Ω s)
  refine ⟨hf',hn,he'.trans (e.finrank_eq.trans (hR.trans ?_))⟩
  let m := dirichletModeEnumeration hd ho hne hf
  symm
  apply ncard_congr (fun n _ => m n)
  · intro n hn
    rw [mem_ofPred_eq,eigenvalue_eq hd ho hne hf] at hn
    exact hn
  · exact fun a b _ _ h => m.injective h
  · intro i hi
    obtain ⟨n,rfl⟩ := m.surjective i
    refine ⟨n,?_,rfl⟩
    rw [mem_ofPred_eq,eigenvalue_eq hd ho hne hf]
    exact hi

lemma value_ne (u : Jet d) (hu : u ∈ formDomain Ω) (hne : u ≠ 0) : u 0 ≠ 0 := by
  obtain ⟨hr,hi⟩ := (formDomain_iff u).mp hu
  intro hz
  have hs := sq_norm u 0
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hs
  have h₁ : reJet u 0 = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp
    (by linarith only [sq_nonneg ‖imJet u 0‖,sq_nonneg ‖reJet u 0‖,hs])
  have h₂ : imJet u 0 = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp
    (by linarith only [sq_nonneg ‖imJet u 0‖,sq_nonneg ‖reJet u 0‖,hs])
  have h₃ : reJet u = 0 := congrArg Subtype.val (graphValue_eq_zero_imp Ω ⟨_,hr⟩ h₁)
  have h₄ : imJet u = 0 := congrArg Subtype.val (graphValue_eq_zero_imp Ω ⟨_,hi⟩ h₂)
  apply hne
  rw [← combine_parts u,h₃,h₄]
  simp [combine]


/-- The positive indices enumerate exactly the weak Dirichlet eigenvalues
of the complex form, with complex multiplicity. -/
theorem weak_spectrum (d : ℕ) (hd : 0 < d) (Ω : Set (Space d))
    (ho : IsOpen Ω) (hne : Ω.Nonempty) (hf : volume Ω < ⊤) (s : ℝ) :
    ∃ V : Submodule ℂ (Jet d), FiniteDimensional ℂ V ∧
      (∀ u, u ∈ V ↔ u ∈ formDomain Ω ∧
        ∀ v ∈ formDomain Ω, (∑ i : Fin d, ⟪v i.succ,u i.succ⟫_ℂ) =
          ⟪v 0,(s : ℂ) • (u 0)⟫_ℂ) ∧
      (∀ u ∈ V, u ≠ 0 → u 0 ≠ 0) ∧
      {n : ℕ | eigenvalue Ω (n+1) = s}.Finite ∧
      {n : ℕ | eigenvalue Ω (n+1) = s}.ncard = Module.finrank ℂ V ∧
      ((∃ n : ℕ, eigenvalue Ω (n+1) = s) ↔ ∃ u ∈ V, u 0 ≠ 0) := by
  obtain ⟨hfin,hn,hR⟩ := multiplicity hd ho hne hf s
  have hval : ∀ u ∈ modes Ω s, u ≠ 0 → u 0 ≠ 0 :=
    fun u hu => value_ne u ((modes_iff ho u).mp hu).1
  refine ⟨modes Ω s,hfin,modes_iff ho,hval,hn,hR.symm,?_⟩
  have hx : (∃ n : ℕ, eigenvalue Ω (n+1) = s) ↔ 0 < Module.finrank ℂ (modes Ω s) := by
    rw [hR,ncard_pos hn]
    rfl
  rw [hx,Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,u.property,hval _ u.property (fun he => hu (Subtype.ext he))⟩
  rintro ⟨u,hu,he⟩
  refine ⟨⟨u,hu⟩,fun h => he ?_⟩
  have hh : u = 0 := congrArg Subtype.val h
  rw [hh]
  rfl

end StrictPolya.Weak
end
end
