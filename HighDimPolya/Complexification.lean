/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.StatementBridge
import Mathlib.Tactic

/-! # Independence of the scalar field

We close the graph of complex smooth functions in the product of complex L²
spaces and take complex dimensions in the variational principle. The resulting
levels agree, index by index, with those from the real Dirichlet form.
-/

@[expose] public section
noncomputable section
namespace DirichletPolya
open HighDimPolya MeasureTheory Set
open scoped Classical InnerProductSpace ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {d : ℕ} {Ω : Set (Space d)}

namespace Complexification

variable (K : Type) [NormedAddCommGroup K] [NormedSpace ℝ K]

abbrev FieldJet (d : ℕ) :=
  PiLp 2 (fun _ : Fin (d+1) => Lp K 2 (volume : Measure (Space d)))

def testJets (Ω : Set (Space d)) : Set (FieldJet K d) :=
  {u | ∃ f : Space d → K,
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
    (⇑(u 0) =ᵐ[volume] f) ∧
    ∀ i : Fin d, ⇑(u i.succ) =ᵐ[volume] fun x =>
      fderiv ℝ f x (EuclideanSpace.single i 1)}

variable {K} {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]

def mapJet (T : K →L[ℝ] L) : FieldJet K d →L[ℝ] FieldJet L d :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (T.compLpL 2 volume).comp (PiLp.proj 2 _ i))

lemma mapJet_ae (T : K →L[ℝ] L) (u : FieldJet K d) (i : Fin (d+1)) :
    ⇑(mapJet T u i) =ᵐ[volume] fun x => T (u i x) :=
  T.coeFn_compLpL (u i)

lemma mapJet_mem (T : K →L[ℝ] L) {u : FieldJet K d} (h : u ∈ closure (testJets K Ω)) :
    mapJet T u ∈ closure (testJets L Ω) := by
  apply map_mem_closure (mapJet T).continuous h
  rintro v ⟨f,hf,hc,hs,hv,hd⟩
  refine ⟨T ∘ f,T.contDiff.comp hf,hc.comp_left (map_zero T),
    (tsupport_comp_subset (map_zero T) f).trans hs,?_,?_⟩
  · filter_upwards [mapJet_ae T v 0,hv] with x hx hy
    rw [hx,hy]
    rfl
  · intro i
    filter_upwards [mapJet_ae T v i.succ,hd i] with x hx hy
    rw [hx,hy,(T.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl

lemma add_mem {u v : FieldJet K d} (hu : u ∈ closure (testJets K Ω))
    (hv : v ∈ closure (testJets K Ω)) : u + v ∈ closure (testJets K Ω) := by
  have h : (u,v) ∈ closure ((testJets K Ω) ×ˢ (testJets K Ω)) := by
    rw [closure_prod_eq]
    exact ⟨hu,hv⟩
  apply map_mem_closure (f := fun p : FieldJet K d × FieldJet K d => p.1 + p.2)
    (continuous_fst.add continuous_snd) h
  rintro ⟨a,b⟩ ⟨⟨f,hf,hc,hs,ha,hda⟩,⟨g,hg,hk,ht,hb,hdb⟩⟩
  refine ⟨f + g,hf.add hg,hc.add hk,(tsupport_add f g).trans
    (union_subset hs ht),?_,?_⟩
  · filter_upwards [Lp.coeFn_add (a 0) (b 0),ha,hb] with x hx hy hz
    exact hx.trans (congrArg₂ (· + ·) hy hz)
  · intro i
    filter_upwards [Lp.coeFn_add (a i.succ) (b i.succ),hda i,hdb i] with x hx hy hz
    rw [((hf.differentiable (by simp) x).hasFDerivAt.add
      (hg.differentiable (by simp) x).hasFDerivAt).fderiv]
    exact hx.trans (congrArg₂ (· + ·) hy hz)

end Complexification

open Complexification

abbrev ComplexJet (d : ℕ) := FieldJet ℂ d

/-- Graph closure of complex-valued smooth functions with compact support in Ω. -/
def complexFormDomain (Ω : Set (Space d)) : Set (ComplexJet d) := closure (testJets ℂ Ω)

/-- Rayleigh trial spaces with complex coefficients and complex dimension. -/
def complexTrialLevels (Ω : Set (Space d)) (j : ℕ) : Set ℝ :=
  {E | ∃ V : Submodule ℂ (ComplexJet d), (V : Set (ComplexJet d)) ⊆ complexFormDomain Ω ∧
    FiniteDimensional ℂ V ∧ j ≤ Module.finrank ℂ V ∧
    ∀ u ∈ V, (∑ i : Fin d, ‖u i.succ‖ ^ 2) ≤ E * ‖u 0‖ ^ 2}

namespace Complexification

abbrev reJet : ComplexJet d →L[ℝ] Jet d := mapJet Complex.reCLM
abbrev imJet : ComplexJet d →L[ℝ] Jet d := mapJet Complex.imCLM

def combine (a b : Jet d) : ComplexJet d :=
  mapJet Complex.ofRealCLM a + mapJet (Complex.I • Complex.ofRealCLM) b

lemma combine_ae (a b : Jet d) (i : Fin (d+1)) :
    ⇑(combine a b i) =ᵐ[volume] fun x => (a i x : ℂ) + (b i x : ℂ) * Complex.I := by
  rw [combine, PiLp.add_apply]
  filter_upwards [Lp.coeFn_add (mapJet Complex.ofRealCLM a i)
    (mapJet (Complex.I • Complex.ofRealCLM) b i),mapJet_ae Complex.ofRealCLM a i,
    mapJet_ae (Complex.I • Complex.ofRealCLM) b i] with x hx ha hb
  rw [hx]
  change mapJet Complex.ofRealCLM a i x +
    mapJet (Complex.I • Complex.ofRealCLM) b i x = _
  rw [ha,hb]
  change (a i x : ℂ) + Complex.I * (b i x : ℂ) = _
  rw [mul_comm]

lemma combine_parts (z : ComplexJet d) : combine (reJet z) (imJet z) = z := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [combine_ae (reJet z) (imJet z) i,mapJet_ae Complex.reCLM z i,
    mapJet_ae Complex.imCLM z i] with x h hr hi
  exact h.trans (by rw [show reJet z i x = (z i x).re from hr,
    show imJet z i x = (z i x).im from hi,Complex.re_add_im])

lemma re_combine (a b : Jet d) : reJet (combine a b) = a := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [mapJet_ae Complex.reCLM (combine a b) i,combine_ae a b i] with x h h'
  exact h.trans (by rw [h']; simp)

lemma im_combine (a b : Jet d) : imJet (combine a b) = b := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [mapJet_ae Complex.imCLM (combine a b) i,combine_ae a b i] with x h h'
  exact h.trans (by rw [h']; simp)

theorem mem_iff (z : ComplexJet d) :
    z ∈ complexFormDomain Ω ↔ reJet z ∈ formDomain Ω ∧ imJet z ∈ formDomain Ω := by
  constructor
  · exact fun h => ⟨mapJet_mem Complex.reCLM h,mapJet_mem Complex.imCLM h⟩
  rintro ⟨ha,hb⟩
  rw [← combine_parts z]
  exact add_mem (mapJet_mem Complex.ofRealCLM ha) (mapJet_mem (Complex.I • Complex.ofRealCLM) hb)

lemma sq_norm (z : ComplexJet d) (i : Fin (d+1)) :
    ‖z i‖ ^ 2 = ‖reJet z i‖ ^ 2 + ‖imJet z i‖ ^ 2 := by
  rw [complexL2_norm_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [mapJet_ae Complex.reCLM z i,mapJet_ae Complex.imCLM z i] with x hr hi
  rw [show reJet z i x = (z i x).re from hr,show imJet z i x = (z i x).im from hi,
    Complex.sq_norm,Complex.normSq_apply,Real.inner_apply,Real.inner_apply]

lemma re_I (z : ComplexJet d) : reJet (Complex.I • z) = -imJet z := by
  apply PiLp.ext
  intro i
  rw [PiLp.neg_apply]
  apply Lp.ext
  filter_upwards [mapJet_ae Complex.reCLM (Complex.I • z) i,Lp.coeFn_smul Complex.I (z i),
    mapJet_ae Complex.imCLM z i,Lp.coeFn_neg (imJet z i)] with x h hs hi hn
  apply h.trans
  symm
  apply hn.trans
  change -imJet z i x = ((Complex.I • z i) x).re
  rw [show imJet z i x = (z i x).im from hi,hs]
  exact (Complex.I_mul_re _).symm

lemma im_I (z : ComplexJet d) : imJet (Complex.I • z) = reJet z := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [mapJet_ae Complex.imCLM (Complex.I • z) i,Lp.coeFn_smul Complex.I (z i),
    mapJet_ae Complex.reCLM z i] with x h hs hr
  apply h.trans
  change ((Complex.I • z i) x).im = _
  rw [hs]
  exact (Complex.I_mul_im _).trans hr.symm

/-- Extension of a real trial space by taking both real and imaginary parts in it. -/
def extension (V : Submodule ℝ (Jet d)) : Submodule ℂ (ComplexJet d) where
  carrier := {z | reJet z ∈ V ∧ imJet z ∈ V}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    change reJet (u+v) ∈ V ∧ imJet (u+v) ∈ V
    rw [map_add,map_add]
    exact ⟨V.add_mem hu hv,V.add_mem hu' hv'⟩
  smul_mem' := by
    rintro c z ⟨hr,hi⟩
    have h : c • z = c.re • z + c.im • (Complex.I • z) := by
      rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]
    change reJet (c • z) ∈ V ∧ imJet (c • z) ∈ V
    rw [h,map_add,map_add,map_smul reJet c.re,map_smul reJet c.im,
      map_smul imJet c.re,map_smul imJet c.im,re_I,im_I]
    exact ⟨V.add_mem (V.smul_mem _ hr) (V.smul_mem _ (V.neg_mem hi)),
      V.add_mem (V.smul_mem _ hi) (V.smul_mem _ hr)⟩

def split (V : Submodule ℝ (Jet d)) : extension V →ₗ[ℝ] (V × V) where
  toFun z := (⟨reJet z.val,z.property.1⟩,⟨imJet z.val,z.property.2⟩)
  map_add' a b := by
    apply Prod.ext <;> apply Subtype.ext
    · exact map_add reJet a.val b.val
    · exact map_add imJet a.val b.val
  map_smul' t a := by
    apply Prod.ext <;> apply Subtype.ext
    · exact map_smul reJet t a.val
    · exact map_smul imJet t a.val

lemma split_bijective (V : Submodule ℝ (Jet d)) : Function.Bijective (split V) := by
  constructor
  · intro a b h
    apply Subtype.ext
    have hr : reJet a.val = reJet b.val := congrArg (fun p => p.1.val) h
    have hi : imJet a.val = imJet b.val := congrArg (fun p => p.2.val) h
    rw [← combine_parts a.val,hr,hi,combine_parts]
  · rintro ⟨a,b⟩
    have h : combine a.val b.val ∈ extension V := by
      change reJet (combine a.val b.val) ∈ V ∧ imJet (combine a.val b.val) ∈ V
      rw [re_combine,im_combine]
      exact ⟨a.property,b.property⟩
    exact ⟨⟨_,h⟩,Prod.ext (Subtype.ext (re_combine a.val b.val))
      (Subtype.ext (im_combine a.val b.val))⟩

lemma extension_dim (V : Submodule ℝ (Jet d)) [FiniteDimensional ℝ V] :
    FiniteDimensional ℂ (extension V) ∧
      Module.finrank ℂ (extension V) = Module.finrank ℝ V := by
  let e := LinearEquiv.ofBijective (split V) (split_bijective V)
  have h : FiniteDimensional ℝ (extension V) := FiniteDimensional.of_injective (split V) e.injective
  refine ⟨Module.Finite.of_restrictScalars_finite ℝ ℂ _,?_⟩
  have he := e.finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,Module.finrank_prod] at he
  omega

variable {E : ℝ}

/-- If a real form vector has no low modes, its excess over the Rayleigh
threshold is nonnegative. Equality can occur only for the zero vector. -/
lemma excess (ho : IsOpen Ω) (hf : volume Ω < ⊤) (u : dirichletGraph Ω)
    (hz : ∀ i : DirichletMode Ω, i.energy ≤ E →
      ⟪dirichletModeVector ho hf i,domainEmbedding Ω u⟫_ℝ = 0) :
    E * ‖u.val 0‖ ^ 2 ≤ ∑ i : Fin d, ‖u.val i.succ‖ ^ 2 ∧
      ((∑ i : Fin d, ‖u.val i.succ‖ ^ 2) ≤ E * ‖u.val 0‖ ^ 2 → u = 0) := by
  have h : (∑ i : Fin d, ‖u.val i.succ‖ ^ 2) ≤ E * ‖u.val 0‖ ^ 2 → u = 0 :=
    fun he => dirichletTrial_eq_zero ho hf u ((jet_inequality_iff ho.measurableSet u E).mp he) hz
  refine ⟨?_,h⟩
  by_contra! hlt
  have hu := h hlt.le
  subst u
  simp at hlt

def component (W : Submodule ℂ (ComplexJet d)) (hW : (W : Set (ComplexJet d)) ⊆ complexFormDomain Ω)
    (T : ℂ →L[ℝ] ℝ) : W →ₗ[ℝ] dirichletGraph Ω where
  toFun z := ⟨mapJet T z.val,by
    change mapJet T z.val ∈ (dirichletGraph Ω : Set (Jet d))
    rw [← formDomain_eq]
    exact mapJet_mem T (hW z.property)⟩
  map_add' a b := Subtype.ext (map_add (mapJet T) a.val b.val)
  map_smul' c a := Subtype.ext (map_smul (mapJet T) c a.val)

/-- Projection of the real and imaginary components onto the real low modes
is injective on any complex trial space. Each component's excess is
nonnegative in the kernel, while the sum is nonpositive. -/
lemma dim_le_count (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    (W : Submodule ℂ (ComplexJet d)) (hW : (W : Set (ComplexJet d)) ⊆ complexFormDomain Ω)
    (he : ∀ u ∈ W, (∑ i : Fin d, ‖u i.succ‖ ^ 2) ≤ E * ‖u 0‖ ^ 2) :
    Module.finrank ℂ W ≤ realDirichletCount ho hf E := by
  let S := {i : DirichletMode Ω | i.energy ≤ E}
  let : Fintype S := (finite_dirichletMode_le ho hf E).fintype
  let P : dirichletGraph Ω →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun u i => ⟪dirichletModeVector ho hf i.val,domainEmbedding Ω u⟫_ℝ
      map_add' := by intro x y; ext i; simp only [map_add,inner_add_right,Pi.add_apply]
      map_smul' := by intro a x; ext i; simp only [map_smul,real_inner_smul_right,
        RingHom.id_apply,Pi.smul_apply,smul_eq_mul] }
  let R := component W hW Complex.reCLM
  let I := component W hW Complex.imCLM
  let F := (P.comp R).prod (P.comp I)
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have hr := excess (E := E) ho hf (R z) (fun i hi => congrFun (congrArg Prod.fst hz) ⟨i,hi⟩)
    have hi := excess (E := E) ho hf (I z) (fun i hi => congrFun (congrArg Prod.snd hz) ⟨i,hi⟩)
    have h := he z.val z.property
    simp_rw [sq_norm,Finset.sum_add_distrib,mul_add] at h
    change (∑ i : Fin d, ‖(R z).val i.succ‖ ^ 2) + (∑ i : Fin d, ‖(I z).val i.succ‖ ^ 2) ≤
      E * ‖(R z).val 0‖ ^ 2 + E * ‖(I z).val 0‖ ^ 2 at h
    have hr0 : R z = 0 := hr.2 (by linarith only [h,hi.1])
    have hi0 : I z = 0 := hi.2 (by linarith only [h,hr.1])
    have ha : reJet z.val = 0 := congrArg Subtype.val hr0
    have hb : imJet z.val = 0 := congrArg Subtype.val hi0
    apply Subtype.ext
    change z.val = 0
    rw [← combine_parts z.val,ha,hb]
    simp [combine]
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,Module.finrank_prod,
    Module.finrank_pi,Set.fintypeCard_eq_ncard] at h
  change Module.finrank ℂ W ≤ S.ncard
  omega

end Complexification

/-- Complex min–max with complex dimension gives exactly the same admissible
levels as real min–max, also at every multiple eigenvalue. -/
theorem complexTrialLevels_eq (ho : IsOpen Ω) (hf : volume Ω < ⊤) (j : ℕ) :
    complexTrialLevels Ω j = trialLevels Ω j := by
  ext E
  constructor
  · rintro ⟨W,hW,_,hj,he⟩
    exact (mem_trialLevels_iff ho hf j E).mpr (hj.trans (dim_le_count ho hf W hW he))
  rintro ⟨V,hV,hfV,hj,he⟩
  obtain ⟨hfin,hdim⟩ := extension_dim V
  refine ⟨extension V,?_,hfin,hj.trans_eq hdim.symm,?_⟩
  · intro z hz
    exact (mem_iff z).mpr ⟨hV hz.1,hV hz.2⟩
  · intro z hz
    simp_rw [sq_norm,Finset.sum_add_distrib,mul_add]
    exact add_le_add (he _ hz.1) (he _ hz.2)

/-- The variational spectra agree with repetitions, with real or complex scalars. -/
theorem complex_eigenvalue_eq (ho : IsOpen Ω) (hf : volume Ω < ⊤) (j : ℕ) :
    sInf (complexTrialLevels Ω j) = eigenvalue Ω j := by
  rw [complexTrialLevels_eq ho hf,eigenvalue]

/-- Thus real and complex min–max count the same indices at every threshold. -/
theorem complex_counted_indices_eq (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) :
    {n : ℕ | sInf (complexTrialLevels Ω (n+1)) ≤ E} =
      {n : ℕ | eigenvalue Ω (n+1) ≤ E} := by
  simp_rw [complex_eigenvalue_eq ho hf]

end DirichletPolya

end
end
