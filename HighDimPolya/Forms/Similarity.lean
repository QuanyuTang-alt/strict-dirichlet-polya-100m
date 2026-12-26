/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Forms.Spectrum
import Mathlib.Tactic

/-! # Upper min–max and similarity transformations -/

/-! The upper half of the inclusive variational principle on the closed Dirichlet
form. In particular the test vectors need not belong to the operator domain. -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000

variable {d : ℕ} {Ω : Set (Ambient d)} {E : ℝ}

lemma dirichletResolvent_strict_of_low_zero (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    (v : DomainL2 Ω) (hv : v ≠ 0) (hz : ∀ i : DirichletMode Ω, i.energy ≤ E →
      ⟪dirichletModeVector ho hf i,v⟫_ℝ = 0) :
    (E+1)*‖adjoint (domainEmbedding Ω) v‖^2 < ‖v‖^2 := by
  let b := realDirichletEigenbasis ho hf
  let R := dirichletResolvent Ω
  have hcoef (i : DirichletMode Ω) : ⟪b i, R v⟫_ℝ = i.shiftedValue * ⟪b i,v⟫_ℝ := by
    rw [← (isSelfAdjoint_iff_isSymmetric.mp (dirichletResolvent_isSelfAdjoint Ω)).apply_clm,
      realDirichletEigenbasis_apply,dirichletModeVector_eigen,real_inner_smul_left]
  have hstrict (i : DirichletMode Ω) (hi : ⟪b i,v⟫_ℝ ≠ 0) :
      (E+1)*(⟪v,b i⟫_ℝ * ⟪b i,R v⟫_ℝ) < ⟪v,b i⟫_ℝ * ⟪b i,v⟫_ℝ := by
    have hgt : E < i.energy := lt_of_not_ge fun h => hi (by
      rw [realDirichletEigenbasis_apply]; exact hz i h)
    have hl : (E+1)*i.shiftedValue < 1 := by
      rw [← lt_div_iff₀ (dirichletMode_shiftedValue_pos ho hf i),one_div]
      exact lt_sub_iff_add_lt.mp hgt
    rw [hcoef,real_inner_comm (b i) v]
    nlinarith only [mul_pos (sub_pos.mpr hl) (sq_pos_of_ne_zero hi)]
  obtain ⟨j,hj⟩ : ∃ j, ⟪b j,v⟫_ℝ ≠ 0 := by
    by_contra! h
    apply hv
    apply b.repr.injective
    ext i
    simp only [b.repr_apply_apply, map_zero, FunLike.coe_zero, Pi.zero_apply, h i]
  rw [← dirichletResolvent_inner_self, ← real_inner_self_eq_norm_sq]
  refine hasSum_lt ?_ (hstrict j hj) ((b.hasSum_inner_mul_inner v (R v)).mul_left _)
    (b.hasSum_inner_mul_inner v v)
  intro i
  dsimp only
  by_cases hi : ⟪b i,v⟫_ℝ = 0
  · rw [hcoef,hi]; simp
  · exact (hstrict i hi).le

lemma dirichletTrial_eq_zero (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    (u : dirichletGraph Ω) (he : graphEnergy Ω u u ≤ E * ‖domainEmbedding Ω u‖^2)
    (hz : ∀ i : DirichletMode Ω, i.energy ≤ E →
      ⟪dirichletModeVector ho hf i, domainEmbedding Ω u⟫_ℝ = 0) : u = 0 := by
  let v := domainEmbedding Ω u
  let w := adjoint (domainEmbedding Ω) v
  by_contra h
  have hv : v ≠ 0 := fun hv => h (domainEmbedding_injective ho.measurableSet
    (hv.trans (map_zero (domainEmbedding Ω)).symm))
  have h1 : (E+1)*‖w‖^2 < ‖v‖^2 := dirichletResolvent_strict_of_low_zero ho hf v hv hz
  have h2 : ‖u‖^2 ≤ (E+1)*‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,graph_inner_sum,
      graphValue_inner_eq_domain ho.measurableSet,real_inner_self_eq_norm_sq]
    change ‖v‖^2 + graphEnergy Ω u u ≤ _
    change graphEnergy Ω u u ≤ E*‖v‖^2 at he
    linarith
  have h3 : ‖v‖^2 ≤ ‖w‖*‖u‖ := by
    rw [← real_inner_self_eq_norm_sq]
    have heq : ⟪w,u⟫_ℝ = ⟪v,v⟫_ℝ := shiftedFormIdentity Ω v u
    rw [← heq]
    exact (le_abs_self _).trans (abs_real_inner_le_norm w u)
  have h4 := pow_le_pow_left₀ (sq_nonneg _) h3 2
  rw [mul_pow] at h4
  nlinarith only [h4, mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖w‖),
    mul_lt_mul_of_pos_right h1 (pow_pos (norm_pos_iff.mpr hv) 2)]

theorem finrank_le_realDirichletCount (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] dirichletGraph Ω)
    (hi : Function.Injective T)
    (he : ∀ u, graphEnergy Ω (T u) (T u) ≤ E * ‖domainEmbedding Ω (T u)‖^2) :
    Module.finrank ℝ V ≤ realDirichletCount ho hf E := by
  let S := {i : DirichletMode Ω | i.energy ≤ E}
  let : Fintype S := (finite_dirichletMode_le ho hf E).fintype
  let P : V →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun v i => ⟪dirichletModeVector ho hf i.val, domainEmbedding Ω (T v)⟫_ℝ
      map_add' := by intro x y; ext i; simp only [map_add,inner_add_right,Pi.add_apply]
      map_smul' := by intro a x; ext i; simp only [map_smul,real_inner_smul_right,
        RingHom.id_apply,Pi.smul_apply,smul_eq_mul] }
  have hinj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    apply hi
    rw [map_zero]
    exact dirichletTrial_eq_zero ho hf (T u) (he u) (fun i h => congrFun hu ⟨i,h⟩)
  calc
    _ ≤ Module.finrank ℝ (S → ℝ) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = Fintype.card S := Module.finrank_pi ℝ
    _ = _ := Set.fintypeCard_eq_ncard S

end HighDimPolya

end
end

/-! Pullback of first jets under a dilation and a coordinate permutation.
The calculation is made on the core, then passed to its graph closure. -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 190000

structure AxisSimilarity (d : ℕ) where
  P : Ambient d ≃L[ℝ] Ambient d
  σ : Equiv.Perm (Fin d)
  b : ℝ
  hb : 0 < b
  axes : ∀ i, P (coordinate i) = b • coordinate (σ i)
  k : ℝ≥0∞
  hk : 0 < k
  hfin : k ≠ ⊤
  jac : Measure.map P volume = k • volume

namespace AxisSimilarity
variable {d : ℕ} (A : AxisSimilarity d)

lemma nonsingular : QuasiMeasurePreserving A.P volume volume :=
  ⟨A.P.continuous.aemeasurable,by rw [A.jac]; exact Measure.smul_absolutelyContinuous⟩

lemma pull_mem (u : WholeL2 d) : MemLp (u ∘ A.P) 2 volume := by
  apply MemLp.comp_of_map _ A.P.continuous.aemeasurable
  rw [A.jac]
  exact (Lp.memLp u).smul_measure A.hfin

def pull : WholeL2 d →ₗ[ℝ] WholeL2 d where
  toFun u := (A.pull_mem u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(A.pull_mem (u+v)).coeFn_toLp,
      Lp.coeFn_add ((A.pull_mem u).toLp _) ((A.pull_mem v).toLp _),
      (A.pull_mem u).coeFn_toLp,(A.pull_mem v).coeFn_toLp,
      QuasiMeasurePreserving.ae A.nonsingular (Lp.coeFn_add u v)] with x h h' hu hv ha
    rw [h,h']
    simp only [Pi.add_apply,Function.comp_apply,hu,hv,ha]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(A.pull_mem (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((A.pull_mem u).toLp _),(A.pull_mem u).coeFn_toLp,
      QuasiMeasurePreserving.ae A.nonsingular (Lp.coeFn_smul c u)] with x h h' hu ha
    simp only [RingHom.id_apply,h,h',Pi.smul_apply,Function.comp_apply,hu,ha]

lemma pull_ae (u : WholeL2 d) : ⇑(A.pull u) =ᵐ[volume] u ∘ A.P :=
  (A.pull_mem u).coeFn_toLp

lemma pull_norm_sq (u : WholeL2 d) : ‖A.pull u‖^2 = A.k.toReal * ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_wholeL2,inner_wholeL2]
  have hm := (Lp.memLp u).aestronglyMeasurable
  have hi := ((hm.mul hm).mono_ac (QuasiMeasurePreserving.absolutelyContinuous A.nonsingular))
  rw [← smul_eq_mul,← integral_smul_measure,← A.jac,integral_map (f:=fun x => u x * u x) A.P.continuous.aemeasurable hi]
  apply integral_congr_ae
  filter_upwards [A.pull_ae u] with x hx
  rw [hx]
  rfl

lemma continuous_pull : Continuous A.pull := by
  have h (u : WholeL2 d) : ‖A.pull u‖ ≤ Real.sqrt A.k.toReal * ‖u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (A.pull u)), A.pull_norm_sq,Real.sqrt_mul
      ENNReal.toReal_nonneg,Real.sqrt_sq (norm_nonneg _)]
  exact (A.pull.mkContinuous _ h).continuous

def jet : JetL2 d →ₗ[ℝ] JetL2 d where
  toFun u := WithLp.toLp 2 (Fin.cases (A.pull (u 0))
    (fun i => A.b • A.pull (u (A.σ i).succ)))
  map_add' u v := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [map_add,smul_add]
  map_smul' c u := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [map_smul,smul_comm A.b c]

lemma continuous_jet : Continuous A.jet := by
  simp only [jet,LinearMap.coe_mk,AddHom.coe_mk]
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact A.continuous_pull.comp (PiLp.continuous_apply 2 (fun _ : Fin (d+1) => WholeL2 d) 0)
  · simp only [Fin.cases_succ]
    exact (continuous_const (y:=A.b)).smul (A.continuous_pull.comp (PiLp.continuous_apply 2 (fun _ : Fin (d+1) => WholeL2 d) (A.σ j).succ))

variable (Ω : Set (Ambient d))

def core (u : smoothCore Ω) : smoothCore (A.P ⁻¹' Ω) :=
  ⟨u.val ∘ A.P,u.property.1.comp A.P.contDiff,u.property.2.1.comp_homeomorph A.P.toHomeomorph,
    (tsupport_comp_subset_preimage u.val A.P.continuous).trans (preimage_mono u.property.2.2)⟩

lemma jet_core (u : smoothCore Ω) :
    A.jet (smoothJet Ω u) = smoothJet (A.P ⁻¹' Ω) (A.core Ω u) := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change A.pull (smoothValue Ω u) = smoothValue _ (A.core Ω u)
    apply Lp.ext
    refine (A.pull_ae _).trans (Filter.EventuallyEq.trans ?_
      (smoothCore_memLp (A.core Ω u)).coeFn_toLp.symm)
    exact QuasiMeasurePreserving.ae A.nonsingular (smoothCore_memLp u).coeFn_toLp
  · simp only [jet,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,Fin.cases_succ]
    change A.b • A.pull (smoothDeriv Ω (coordinate (A.σ j)) u) =
      smoothDeriv _ (coordinate j) (A.core Ω u)
    apply Lp.ext
    let g := smoothDeriv Ω (coordinate (A.σ j)) u
    filter_upwards [Lp.coeFn_smul A.b (A.pull g),A.pull_ae g,
      QuasiMeasurePreserving.ae A.nonsingular (smoothCore_deriv_memLp u (coordinate (A.σ j))).coeFn_toLp,
      (smoothCore_deriv_memLp (A.core Ω u) (coordinate j)).coeFn_toLp] with x h hg hu hv
    rw [h,Pi.smul_apply,hg,Function.comp_apply]
    change A.b • ((smoothCore_deriv_memLp u (coordinate (A.σ j))).toLp _ (A.P x)) =
      ((smoothCore_deriv_memLp (A.core Ω u) (coordinate j)).toLp _ x)
    rw [hu,hv]
    change _ = fderiv ℝ (u.val ∘ A.P) x (coordinate j)
    rw [fderiv_comp x (u.property.1.differentiable (by simp) _) (A.P.differentiable x),
      A.P.fderiv,comp_apply,ContinuousLinearEquiv.coe_coe,A.axes,map_smul]

def graph : dirichletGraph Ω →ₗ[ℝ] dirichletGraph (A.P ⁻¹' Ω) :=
  (A.jet.comp (dirichletGraph Ω).subtype).codRestrict _ (fun u => by
    apply map_mem_closure A.continuous_jet u.property
    rintro _ ⟨v,rfl⟩
    exact ⟨A.core Ω v,(A.jet_core Ω v).symm⟩)

end AxisSimilarity
end HighDimPolya

end
end

/-! Transformation of the inclusive counting function by pulling back the
entire low-energy subspace. Only one direction of comparison is needed. -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 190000

namespace AxisSimilarity
variable {d : ℕ} (A : AxisSimilarity d) {Ω : Set (Ambient d)}

lemma mass (hs : MeasurableSet Ω) (u : dirichletGraph Ω) :
    ‖domainEmbedding _ (A.graph Ω u)‖^2 = A.k.toReal * ‖domainEmbedding Ω u‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    ← graphValue_inner_eq_domain (hs.preimage A.P.continuous.measurable),
    ← graphValue_inner_eq_domain hs,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  exact A.pull_norm_sq (graphValue Ω u)

lemma energy (u : dirichletGraph Ω) :
    graphEnergy _ (A.graph Ω u) (A.graph Ω u) = A.b^2 * A.k.toReal * graphEnergy Ω u u := by
  have hd (i : Fin d) : graphDeriv _ i (A.graph Ω u) =
      A.b • A.pull (graphDeriv Ω (A.σ i) u) := by
    change A.jet (u : JetL2 d) i.succ = A.b • A.pull (u.val (A.σ i).succ)
    simp only [jet,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,Fin.cases_succ]
  unfold graphEnergy
  rw [← Equiv.sum_comp A.σ (fun i => ⟪graphDeriv Ω i u,graphDeriv Ω i u⟫_ℝ),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_smul,Real.norm_of_nonneg A.hb.le,
    mul_pow,A.pull_norm_sq,mul_assoc]

lemma graph_injective (hs : MeasurableSet Ω) : Function.Injective (A.graph Ω) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  have h := A.mass hs u
  rw [hu,map_zero,norm_zero,zero_pow (by decide : 2≠0)] at h
  have hz := (mul_eq_zero.mp h.symm).resolve_left (ENNReal.toReal_pos A.hk.ne' A.hfin).ne'
  apply domainEmbedding_injective hs
  rw [map_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

theorem count_le (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    (hf' : volume (A.P ⁻¹' Ω) < ⊤) (E : ℝ) :
    realDirichletCount ho hf E ≤
      realDirichletCount (ho.preimage A.P.continuous) hf' (A.b^2*E) := by
  rw [← realDirichletLowSpace_finrank ho hf E]
  apply finrank_le_realDirichletCount _ _ ((A.graph Ω).comp (realDirichletLowSpace ho hf E).subtype)
    ((A.graph_injective ho.measurableSet).comp Subtype.val_injective)
  intro u
  simp only [LinearMap.comp_apply,Submodule.subtype_apply,A.energy,A.mass ho.measurableSet]
  calc
    _ ≤ A.b^2 * A.k.toReal * (E * ‖domainEmbedding Ω u.val‖^2) :=
      mul_le_mul_of_nonneg_left (realDirichletLowSpace_energy_le ho hf E u.val u.property)
        (by positivity)
    _ = _ := by ring

def permute (U : Ambient d ≃ₗᵢ[ℝ] Ambient d) (σ : Equiv.Perm (Fin d))
    (h : ∀ i, U (coordinate i) = coordinate (σ i)) : AxisSimilarity d :=
  ⟨U.toContinuousLinearEquiv,σ,1,one_pos,fun i => (h i).trans (one_smul _ _).symm,
    1,one_pos,ENNReal.one_ne_top,by rw [one_smul]; exact U.measurePreserving.map_eq⟩

theorem count_permute (U : Ambient d ≃ₗᵢ[ℝ] Ambient d) (σ : Equiv.Perm (Fin d))
    (h : ∀ i, U (coordinate i) = coordinate (σ i))
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (hf' : volume (U ⁻¹' Ω) < ⊤) (E : ℝ) :
    realDirichletCount ho hf E ≤ realDirichletCount (ho.preimage U.continuous) hf' E := by
  have hle := (permute U σ h).count_le ho hf hf' E
  change realDirichletCount ho hf E ≤ realDirichletCount (ho.preimage U.continuous) hf' (1^2*E) at hle
  simpa only [one_pow,one_mul] using hle

end AxisSimilarity
end HighDimPolya

end
end

/-! Exact dilation identities in the angular Fourier normalization. We use the
preimage of the domain, so positive energies are multiplied by the square of
the factor and heat times are divided by that square. -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 180000

namespace AxisSimilarity
variable {d : ℕ} {b : ℝ}

def dilation (d : ℕ) (hb : 0 < b) : AxisSimilarity d where
  P := (LinearEquiv.smulOfNeZero ℝ (Ambient d) b hb.ne').toContinuousLinearEquiv
  σ := Equiv.refl _
  b := b
  hb := hb
  axes _ := rfl
  k := ENNReal.ofReal (b^d)⁻¹
  hk := ENNReal.ofReal_pos.mpr (by positivity)
  hfin := ENNReal.ofReal_ne_top
  jac := by
    change Measure.map (fun x : Ambient d => b • x) volume = _
    rw [Measure.map_addHaar_smul volume hb.ne',finrank_euclideanSpace_fin,abs_of_pos (by positivity)]

lemma volume_preimage (A : AxisSimilarity d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) :
    volume (A.P ⁻¹' Ω) = A.k * volume Ω := by
  rw [← Measure.map_apply A.P.continuous.measurable hs,A.jac,smul_apply,smul_eq_mul]

lemma integral_dilation (hb : 0 < b) (Ω : Set (Ambient d)) (g : Ambient d → ℝ) :
    ∫ x in (fun y : Ambient d => b • y) ⁻¹' Ω, g (b • x) = (b^d)⁻¹ * ∫ y in Ω, g y := by
  let A := dilation d hb
  have hm : MeasurePreserving A.P volume (A.k • volume) := ⟨A.P.continuous.measurable,A.jac⟩
  have he := hm.setIntegral_preimage_emb A.P.toHomeomorph.toMeasurableEquiv.measurableEmbedding g Ω
  rw [Measure.restrict_smul,integral_smul_measure,smul_eq_mul] at he
  have hk : A.k.toReal = (b^d)⁻¹ := ENNReal.toReal_ofReal (by positivity)
  rw [hk] at he
  exact he

lemma dilation_volume (hb : 0 < b) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) :
    realVolume ((fun y : Ambient d => b • y) ⁻¹' Ω) = (b^d)⁻¹ * realVolume Ω := by
  unfold realVolume domainVolume
  change (volume ((dilation d hb).P ⁻¹' Ω)).toReal = _
  rw [(dilation d hb).volume_preimage hs,ENNReal.toReal_mul]
  exact congrArg (· * (volume Ω).toReal) (ENNReal.toReal_ofReal (by positivity))

lemma dilation_power (hb : 0 < b) (d : ℕ) : (b^2 : ℝ)^((d:ℝ)/2) = b^d := by
  rw [← Real.rpow_natCast_mul hb.le,show (↑(2:ℕ):ℝ) * ((d:ℝ)/2) = (d:ℝ) by norm_num; ring,
    Real.rpow_natCast]

lemma dilation_weyl (hb : 0 < b) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    {E : ℝ} (he : 0 < E) :
    weylTerm ((fun y : Ambient d => b • y) ⁻¹' Ω) (b^2*E) = weylTerm Ω E := by
  unfold weylTerm
  rw [dilation_volume hb hs,Real.mul_rpow (sq_nonneg b) he.le,dilation_power hb]
  field_simp

lemma dilation_kernel (hb : 0 < b) {t : ℝ} (ht : 0 < t) (x : Ambient d) :
    freeHeatKernel d (t/b^2) x = b^d * freeHeatKernel d t (b • x) := by
  have hpow : (b^2 : ℝ)^(-(d:ℝ)/2) = (b^d)⁻¹ := by
    rw [neg_div,Real.rpow_neg (sq_nonneg _),dilation_power hb]
  have hex : -‖x‖^2 / (4*(t/b^2)) = -‖b • x‖^2 / (4*t) := by
    rw [norm_smul,Real.norm_of_nonneg hb.le,mul_pow]
    field_simp
  unfold freeHeatKernel
  rw [hex,← mul_div_assoc,Real.div_rpow (by positivity) (by positivity),hpow,div_inv_eq_mul]
  ring

lemma dilation_content (hb : 0 < b) (Ω : Set (Ambient d)) {t : ℝ} (ht : 0 < t) :
    freeHeatContent ((fun y : Ambient d => b • y) ⁻¹' Ω) (t/b^2) =
      (b^d)⁻¹ * freeHeatContent Ω t := by
  have hi (x : Ambient d) :
      (∫ y in (fun y : Ambient d => b • y) ⁻¹' Ω,freeHeatKernel d (t/b^2) (x-y)) =
        ∫ y in Ω,freeHeatKernel d t (b • x-y) := by
    simp_rw [dilation_kernel hb ht,smul_sub]
    rw [integral_const_mul,integral_dilation hb Ω (fun y => freeHeatKernel d t (b • x-y)),
      ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  unfold freeHeatContent
  simp_rw [hi]
  exact integral_dilation hb Ω (fun x => ∫ y in Ω,freeHeatKernel d t (x-y))

lemma dilation_deficit (hd : 0 < d) (hb : 0 < b) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    {E : ℝ} (he : 0 < E) :
    heatDeficit ((fun y : Ambient d => b • y) ⁻¹' Ω) (b^2*E) = heatDeficit Ω E := by
  have ht : (d:ℝ) / (8 * (b^2 * E)) = (d:ℝ)/(8*E)/b^2 := by field_simp
  unfold heatDeficit
  rw [ht,dilation_content hb Ω (by positivity),dilation_volume hb hs,
    mul_div_mul_left _ _ (by positivity : (b^d)⁻¹ ≠ 0)]

end AxisSimilarity
end HighDimPolya

end
end
