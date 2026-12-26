/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Forms.Similarity
public import StrictPolya.Endpoint.Spectrum
public import StrictPolya.Frames.Integration
public import StrictPolya.Times

/-! # Frame invariance of mass, count, Fourier integrals, and heat loss -/

/-! ## Orthogonality identities and the pullback of first jets -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Frames
open TopologicalSpace
variable {d : ℕ}

variable (U : Frame d)


def coeff (i j : Fin d) := iso U (coordinate i) j

theorem coeff_transpose (i j : Fin d) : coeff U i j = coeff U⁻¹ j i := by
  have h := (iso U).inner_map_map (coordinate i) ((iso U).symm (coordinate j))
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  simpa [coeff,coordinate,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] using h

theorem orthogonal (i j : Fin d) :
    ∑ k, coeff U i k * coeff U j k = if i = j then 1 else 0 := by
  have h := (iso U).inner_map_map (coordinate i) (coordinate j)
  rw [PiLp.inner_apply] at h
  simp only [coeff]
  rw [show (∑ k, iso U (coordinate i) k * iso U (coordinate j) k) =
    ⟪coordinate i, coordinate j⟫_ℝ by simpa only [Real.inner_apply] using h]
  simp [coordinate,EuclideanSpace.inner_single_left,EuclideanSpace.single,PiLp.single_apply]

theorem orthogonal' (i j : Fin d) :
    ∑ k, coeff U k i * coeff U k j = if i = j then 1 else 0 := by
  simp_rw [coeff_transpose U]
  exact orthogonal U⁻¹ _ _

theorem expand (v : Ambient d) : (∑ k, v k • coordinate k) = v := by
  ext j
  simp [coordinate,EuclideanSpace.single,Pi.single_apply]

theorem coeff_sum (i : Fin d) : (∑ k, coeff U i k • coordinate k) = iso U (coordinate i) :=
  expand _

theorem energy_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin d → E) :
    ∑ i, ⟪∑ j, coeff U i j • v j,∑ k, coeff U i k • v k⟫_ℝ = ∑ j, ⟪v j,v j⟫_ℝ := by
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,orthogonal']
  simp

def pull : WholeL2 d →ₗᵢ[ℝ] WholeL2 d :=
  Lp.compMeasurePreservingₗᵢ ℝ (iso U) (iso U).measurePreserving

lemma pull_ae (u : WholeL2 d) : ⇑(pull U u) =ᵐ[volume] u ∘ iso U :=
  Lp.coeFn_compMeasurePreserving u (iso U).measurePreserving

def jet : JetL2 d →ₗ[ℝ] JetL2 d where
  toFun u := WithLp.toLp 2 (Fin.cases (pull U (u 0))
    (fun i => pull U (∑ j, coeff U i j • u j.succ)))
  map_add' u v := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [map_add,smul_add,Finset.sum_add_distrib]
  map_smul' c u := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [map_smul,smul_comm (coeff U _ _) c,Finset.smul_sum]

theorem jet_zero (u : JetL2 d) : jet U u 0 = pull U (u 0) := rfl

theorem jet_succ (u : JetL2 d) (i : Fin d) :
    jet U u i.succ = pull U (∑ j, coeff U i j • u j.succ) := by
  simp only [jet,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,Fin.cases_succ]

theorem jet_cont : Continuous (jet U) := by
  have h : Continuous (fun u : JetL2 d => (jet U u).ofLp) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (pull U).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin (d+1) => WholeL2 d) 0)
    simp_rw [jet_succ]
    exact (pull U).continuous.comp (continuous_finsetSum _ (fun k _ =>
      (continuous_const (y := coeff U j k)).smul (PiLp.continuous_apply 2 (fun _ : Fin (d+1) => WholeL2 d) k.succ)))
  exact (PiLp.continuous_toLp 2 _).comp h

end Frames
end StrictPolya
end
end

/-! ## Orbit averages for a fixed displacement -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 180000

namespace Frames
open TopologicalSpace
variable {d : ℕ}

open scoped RealInnerProductSpace

/-- The displacement in frame coordinates. -/
def dir (v : Ambient d) (U : Frame d) := (iso U).symm v

variable (v : Ambient d)

theorem dir_cont : Continuous (dir v) := by
  have h : Continuous (fun U : Frame d => (U,v)) := continuous_id.prodMk continuous_const
  have he := iso_symm_cont.comp h
  exact he

theorem coord_cont (i : Fin d) : Continuous (fun U => dir v U i) :=
  (PiLp.continuous_apply 2 _ i).comp (dir_cont v)

@[simp] theorem dir_norm (U : Frame d) : ‖dir v U‖ = ‖v‖ := (iso U).symm.norm_map _

theorem coord_bound (U : Frame d) (i : Fin d) : |dir v U i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact ((dir v U).norm_apply_le i).trans_eq (dir_norm v U)

theorem squares (U : Frame d) : ∑ i, (dir v U i)^2 = ‖v‖^2 := by
  simpa only [Real.norm_eq_abs,sq_abs,dir_norm] using (EuclideanSpace.norm_sq_eq (dir v U)).symm

theorem dir_mul (U V : Frame d) : dir v (U*V) = (iso V).symm (dir v U) := by
  change (iso (U*V)).symm v = _
  apply (iso (U*V)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,iso_mul,LinearIsometryEquiv.apply_symm_apply]
  exact ((iso U).apply_symm_apply _).symm

theorem transitive {v w : Ambient d} (h : ‖v‖ = ‖w‖) : ∃ U : Frame d, iso U v = w := by
  refine ⟨ofIso (Submodule.reflection (ℝ ∙ (v-w))ᗮ),?_⟩
  rw [iso_ofIso]
  exact Submodule.reflection_sub h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mean (g : Ambient d → E) := ∫ U, g (dir v U) ∂law d

theorem mean_isometry (R : Ambient d ≃ₗᵢ[ℝ] Ambient d) (g : Ambient d → E) :
    mean v (fun u => g (R u)) = mean v g := by
  have he := integral_right (ofIso R.symm) (fun U => g (dir v U))
  simpa only [mean,dir_mul,iso_ofIso,LinearIsometryEquiv.symm_symm] using he

theorem mean_eq {v w : Ambient d} (h : ‖v‖ = ‖w‖) (g : Ambient d → E) :
    mean v g = mean w g := by
  obtain ⟨U,rfl⟩ := transitive h
  have he := integral_left U (fun V => g (dir (iso U v) V))
  simp only [dir_mul] at he
  simpa only [mean,dir,LinearIsometryEquiv.symm_apply_apply] using he

theorem forget (g : Ambient d → E) :
    (∫ U, g (iso U v) ∂law d) = mean v g := by
  have hinv : MeasurePreserving (fun U : Frame d => U⁻¹) (law d) (law d) := by
    have : (law d).IsInvInvariant := by
      constructor
      have he : Measure.inv (law d) = law d := by
        apply Eq.symm
        refine (Measure.haarMeasure_eq_iff _ _).mpr ?_
        change Measure.inv (law d) univ = 1
        change Measure.map Inv.inv (law d) univ = 1
        rw [Measure.map_apply measurable_inv MeasurableSet.univ,preimage_univ,measure_univ]
      exact he
    exact Measure.measurePreserving_inv _
  simpa only [mean,dir,iso_inv] using hinv.integral_comp (MeasurableEquiv.inv (Frame d)).measurableEmbedding
    (fun U => g (iso U v)) |>.symm

theorem mean_inner {a b : Ambient d} (h : ‖a‖ = ‖b‖) (g : ℝ → E) :
    mean v (fun w => g ⟪a,w⟫_ℝ) = mean v (fun w => g ⟪b,w⟫_ℝ) := by
  obtain ⟨U,rfl⟩ := transitive h
  rw [← mean_isometry v (iso U) (fun w => g ⟪iso U a,w⟫_ℝ)]
  simp only [LinearIsometryEquiv.inner_map_map]

theorem coord_inner (i : Fin d) (x : Ambient d) : ⟪coordinate i,x⟫_ℝ = x i := by
  simp [coordinate,EuclideanSpace.inner_single_left]

theorem coord_norm (i : Fin d) : ‖coordinate i‖ = 1 := by
  simp [coordinate,EuclideanSpace.single]

theorem mean_coord (i j : Fin d) (g : ℝ → E) :
    (∫ U, g (dir v U i) ∂law d) = ∫ U, g (dir v U j) ∂law d := by
  have h := mean_inner v ((coord_norm i).trans (coord_norm j).symm) g
  simpa only [mean,coord_inner] using h

end Frames
end StrictPolya
end
end

/-! ## Pulling back the closed Dirichlet graph by an arbitrary frame -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Frames
open TopologicalSpace
variable {d : ℕ}

variable (U : Frame d)


variable (Ω : Set (Ambient d))

abbrev domain := iso U ⁻¹' Ω

def core (u : smoothCore Ω) : smoothCore (domain U Ω) :=
  ⟨u.val ∘ iso U,u.property.1.comp (iso U).contDiff,
    u.property.2.1.comp_homeomorph (iso U).toHomeomorph,
    (tsupport_comp_subset_preimage u.val (iso U).continuous).trans (preimage_mono u.property.2.2)⟩

theorem deriv_direction (u : smoothCore Ω) (v : Ambient d) :
    (∑ j, v j • smoothDeriv Ω (coordinate j) u) = smoothDeriv Ω v u := by
  let g (j : Fin d) := v j • smoothDeriv Ω (coordinate j) u
  have he : ∀ᵐ x ∂volume, ∀ j : Fin d, g j x =
      v j • fderiv ℝ u.val x (coordinate j) := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [Lp.coeFn_smul (v j) (smoothDeriv Ω (coordinate j) u),
      (smoothCore_deriv_memLp u (coordinate j)).coeFn_toLp] with x hx hu
    dsimp only [g]
    rw [hx,Pi.smul_apply]
    exact congrArg (fun t : ℝ => v j • t) hu
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ g,he,
    (smoothCore_deriv_memLp u v).coeFn_toLp] with x hx h hu
  refine hx.trans (Eq.trans ?_ hu.symm)
  rw [Finset.sum_apply]
  simp_rw [h,← map_smul,← map_sum,expand]

theorem jet_core (u : smoothCore Ω) :
    jet U (smoothJet Ω u) = smoothJet (domain U Ω) (core U Ω u) := by
  have hp := (iso U).measurePreserving.quasiMeasurePreserving
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change pull U (smoothValue Ω u) = smoothValue _ (core U Ω u)
    apply Lp.ext
    refine (pull_ae U _).trans (EventuallyEq.trans ?_
      (smoothCore_memLp (core U Ω u)).coeFn_toLp.symm)
    exact hp.ae (smoothCore_memLp u).coeFn_toLp
  rw [jet_succ]
  change pull U (∑ k, iso U (coordinate j) k • smoothDeriv Ω (coordinate k) u) =
    smoothDeriv _ (coordinate j) (core U Ω u)
  rw [deriv_direction]
  apply Lp.ext
  refine (pull_ae U _).trans ?_
  filter_upwards [hp.ae (smoothCore_deriv_memLp u (iso U (coordinate j))).coeFn_toLp,
    (smoothCore_deriv_memLp (core U Ω u) (coordinate j)).coeFn_toLp] with x hx hx'
  refine hx.trans (Eq.trans ?_ hx'.symm)
  change _ = fderiv ℝ (u.val ∘ iso U) x (coordinate j)
  rw [fderiv_comp x (u.property.1.differentiable (by simp) _) ((iso U).differentiable x),
    (iso U).fderiv,comp_apply]
  rfl

def graph : dirichletGraph Ω →ₗ[ℝ] dirichletGraph (domain U Ω) :=
  ((jet U).comp (dirichletGraph Ω).subtype).codRestrict _ (fun u => by
    apply map_mem_closure (jet_cont U) u.property
    rintro _ ⟨v,rfl⟩
    exact ⟨core U Ω v,(jet_core U Ω v).symm⟩)

variable {Ω}

theorem mass (hs : MeasurableSet Ω) (u : dirichletGraph Ω) :
    ‖domainEmbedding _ (graph U Ω u)‖^2 = ‖domainEmbedding Ω u‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    ← graphValue_inner_eq_domain (hs.preimage (iso U).continuous.measurable),
    ← graphValue_inner_eq_domain hs]
  exact (pull U).inner_map_map _ _

theorem energy (u : dirichletGraph Ω) :
    graphEnergy _ (graph U Ω u) (graph U Ω u) = graphEnergy Ω u u := by
  have he (i : Fin d) : graphDeriv _ i (graph U Ω u) =
      pull U (∑ j, coeff U i j • graphDeriv Ω j u) := jet_succ _ _ _
  unfold graphEnergy
  simp_rw [he,(pull U).inner_map_map]
  exact energy_sum U (fun j => graphDeriv Ω j u)

theorem graph_injective (hs : MeasurableSet Ω) : Function.Injective (graph U Ω) := by
  intro u v h
  apply domainEmbedding_injective hs
  have he := mass U hs (u-v)
  rw [map_sub,h,sub_self,map_zero,norm_zero,zero_pow (by decide : 2≠0)] at he
  rw [map_sub] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm))

theorem volume_domain (hs : MeasurableSet Ω) : volume (domain U Ω) = volume Ω :=
  (iso U).measurePreserving.measure_preimage hs.nullMeasurableSet

theorem open_domain (ho : IsOpen Ω) : IsOpen (domain U Ω) := ho.preimage (iso U).continuous

theorem finite_domain (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    volume (domain U Ω) < ⊤ := (volume_domain U hs).trans_lt hf

theorem bounded_domain (hb : Bornology.IsBounded Ω) : Bornology.IsBounded (domain U Ω) :=
  (iso U).antilipschitzWith.isBounded_preimage hb

theorem count_le (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) :
    realDirichletCount ho hf E ≤
      realDirichletCount (open_domain U ho) (finite_domain U ho.measurableSet hf) E := by
  rw [← realDirichletLowSpace_finrank ho hf E]
  apply finrank_le_realDirichletCount _ _ ((graph U Ω).comp (realDirichletLowSpace ho hf E).subtype)
    ((graph_injective U ho.measurableSet).comp Subtype.val_injective)
  intro u
  simp only [LinearMap.comp_apply,Submodule.subtype_apply,energy,mass U ho.measurableSet]
  exact realDirichletLowSpace_energy_le ho hf E u.val u.property

end Frames
end StrictPolya
end
end

/-! ## Invariant -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Frames
open TopologicalSpace
variable {d : ℕ}

variable (U : Frame d)


theorem domain_inverse (Ω : Set (Ambient d)) : domain U⁻¹ (domain U Ω) = Ω := by
  ext ξ; simp [domain]

variable {Ω : Set (Ambient d)}

theorem count_preserved (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) :
    count (domain U Ω) E = count Ω E := by
  have hl (V : Frame d) {Δ : Set (Ambient d)} (ho : IsOpen Δ) (hf : volume Δ < ⊤) :
      count Δ E ≤ count (domain V Δ) E := by
    rw [count_eq ho hf,count_eq (open_domain V ho) (finite_domain V ho.measurableSet hf)]
    exact count_le V ho hf E
  refine le_antisymm ?_ (hl U ho hf)
  simpa only [domain_inverse] using hl U⁻¹ (open_domain U ho) (finite_domain U ho.measurableSet hf)

theorem count_real (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) :
    realDirichletCount (open_domain U ho) (finite_domain U ho.measurableSet hf) E =
      realDirichletCount ho hf E := by
  rw [← count_eq (open_domain U ho),← count_eq ho]
  exact count_preserved U ho hf E

theorem weyl_preserved (hs : MeasurableSet Ω) (E : ℝ) :
    weylTerm (domain U Ω) E = weylTerm Ω E := by
  unfold weylTerm realVolume domainVolume
  rw [volume_domain U hs]

theorem angular_preserving :
    MeasurePreserving (iso U) (angularFrequencyMeasure d) (angularFrequencyMeasure d) :=
  (iso U).measurePreserving.smul_measure _

theorem fourier (Ω : Set (Ambient d)) (v : Ambient d) :
    domainFourierIndicator (domain U Ω) v = domainFourierIndicator Ω (iso U v) := by
  unfold domainFourierIndicator
  refine Eq.trans ?_ ((iso U).measurePreserving.setIntegral_preimage_emb
    (iso U).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y => conj (planeWave (iso U v) y)) Ω)
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only [planeWave,
    LinearIsometryEquiv.inner_map_map])

/-- Move frame dependence from the Fourier transform to a scalar displacement weight. -/
theorem transfer (Ω : Set (Ambient d)) (g : Ambient d → ℝ) :
    (∫ v, ‖domainFourierIndicator (domain U Ω) v‖^2 * g v ∂angularFrequencyMeasure d) =
      ∫ v, ‖domainFourierIndicator Ω v‖^2 * g ((iso U).symm v) ∂angularFrequencyMeasure d := by
  rw [← (angular_preserving U).integral_comp
    (iso U).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun v => ‖domainFourierIndicator Ω v‖^2 * g ((iso U).symm v))]
  simp only [fourier,LinearIsometryEquiv.symm_apply_apply]

theorem loss_preserved (Ω : Set (Ambient d)) (a : ℝ) :
    heatLoss (domain U Ω) a = heatLoss Ω a := by
  unfold heatLoss
  rw [transfer U Ω (fun v => 1 - Real.exp (-a * ‖v‖^2))]
  simp only [LinearIsometryEquiv.norm_map]

theorem upper_preserved (Ω : Set (Ambient d)) :
    upperLoss (domain U Ω) = upperLoss Ω := by
  simp only [upperLoss,loss_preserved]

end Frames
end StrictPolya
end
end
