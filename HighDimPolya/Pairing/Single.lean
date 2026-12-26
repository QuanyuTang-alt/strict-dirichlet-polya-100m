/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Budgets
import Mathlib.Tactic

/-! # Single-coordinate counts and probabilities -/

/-! ## Paired Single Filter Trace -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

theorem star_pairedDampedResponse_positiveSign {a : ℝ} (ha : 0≤a) (Z : H →L[ℂ] H)
    (hZ : IsSelfAdjoint Z) :
    star (pairedDampedResponse 1 a Z)=pairedDampedResponse (-1) a Z := by
  let D := pairedDamping (-1) a Z
  have hd : star (pairedDamping 1 a Z)=D := by
    simp only [D,pairedDamping,star_add,star_one,star_smul,hZ.star_eq]
    change (1 : H →L[ℂ] H)+conj ((1:ℂ)*Complex.I*(a:ℂ)) • Z=
      1+(((-1:ℝ):ℂ)*Complex.I*(a:ℂ)) • Z
    simp only [one_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg,
      Complex.ofReal_one,neg_one_mul]
  have hZD : Z*D=D*Z := by
    unfold D pairedDamping
    rw [mul_add,add_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc]
  have hunit : IsUnit D :=
    (pairedDamping_inverse_contraction (-1) ha Z (fun v => by
      rw [selfAdjoint_im_inner_zero Z hZ,mul_zero])).1
  have hcomm : Ring.inverse D*Z=Z*Ring.inverse D := calc
    _ = Ring.inverse D*((Z*D)*Ring.inverse D) := by
      rw [mul_assoc Z,Ring.mul_inverse_cancel D hunit,mul_one]
    _ = _ := by rw [hZD,← mul_assoc (Ring.inverse D),← mul_assoc (Ring.inverse D),
      Ring.inverse_mul_cancel D hunit,one_mul]
  dsimp only [pairedDampedResponse]
  rw [star_smul,star_mul,← Ring.inverse_star,hd,hZ.star_eq,hcomm]
  change conj (a:ℂ) • (Z*Ring.inverse D)=(a:ℂ) • (Z*Ring.inverse D)
  rw [Complex.conj_ofReal]

theorem finiteOperatorTraceCLM_star (A : H →L[ℂ] H) :
    finiteOperatorTraceCLM (star A)=conj (finiteOperatorTraceCLM A) := by
  rw [finiteOperatorTraceCLM_sum,finiteOperatorTraceCLM_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let vi := (stdOrthonormalBasis ℂ H) i
  change ⟪vi,star A vi⟫_ℂ=conj ⟪vi,A vi⟫_ℂ
  rw [star_eq_adjoint,adjoint_inner_right]
  exact (inner_conj_symm (𝕜 := ℂ) (A vi) vi).symm

theorem pairedRealFilter_trace_re_eq_neg_im {a : ℝ} (ha : 0≤a) (Z : H →L[ℂ] H)
    (hZ : IsSelfAdjoint Z) :
    (finiteOperatorTraceCLM (pairedRealFilter a Z)).re =
      -(finiteOperatorTraceCLM (pairedDampedResponse 1 a Z)).im := by
  rw [← pairedRealFilter_eq_damped_difference ha Z hZ,
    ← star_pairedDampedResponse_positiveSign ha Z hZ,map_smul,map_sub,finiteOperatorTraceCLM_star,smul_eq_mul]
  have hre : (((2:ℂ)*Complex.I)⁻¹).re=0 := by
    norm_num [Complex.inv_re,Complex.mul_re,Complex.normSq_apply]
  have him : (((2:ℂ)*Complex.I)⁻¹).im= -(1:ℝ)/2 := by
    norm_num [Complex.inv_im,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,hre,him]
  ring

end
end HighDimPolya

end
end

/-! ## Paired Single Probability Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Metric
open scoped Classical Complex ContDiff InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

def HasFrozenSinglePath {d K : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (active : Set (Fin d)) (embed : X →ₗᵢ[ℝ] Ambient d) (center v : X)
    (support : Set (Ambient d)) (sign : Bool)
    (E t R threshold γ : ℝ) (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ)
    (ε u₀ rate : ℝ) : Prop :=
  ∀ frozen : Ambient d, AdmissibleFrozenShift active width frozen →
    ∀ offset : X, ‖offset‖≤ε →
      let r := frozen+embed (center+offset)
      let f := fun z ξ => actualDirectionalNormalizedProfile E t R threshold γ e M width r ξ (embed v) z
      ∃ T : Set ℂ, IsOpen T ∧ Icc (-ε) ε ×ℂ Icc 0 u₀ ⊆ T ∧
        Nonempty (SupportedDirectionalMultiplierPath support f T sign rate)

theorem HasFrozenPairPaths.left_path {d K : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {active : Set (Fin d)} {embed : X →ₗᵢ[ℝ] Ambient d} {center v : X}
    {left right : Set (Ambient d)} {sl sr : Bool} {E t R threshold γ : ℝ}
    {e : Fin K → Fin d} {M : ℕ} {width : Fin d → ℝ} {ε u₀ rate : ℝ}
    (path : HasFrozenPairPaths active embed center v left right sl sr E t R threshold γ e M width ε u₀ rate) :
    HasFrozenSinglePath active embed center v left sl E t R threshold γ e M width ε u₀ rate := by
  intro frozen hf offset hoff
  obtain ⟨T,hT,hrect,hleft,_⟩ := path frozen hf.1 hf.2 offset hoff
  exact ⟨T,hT,hrect,hleft⟩

theorem HasFrozenPairPaths.right_path {d K : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {active : Set (Fin d)} {embed : X →ₗᵢ[ℝ] Ambient d} {center v : X}
    {left right : Set (Ambient d)} {sl sr : Bool} {E t R threshold γ : ℝ}
    {e : Fin K → Fin d} {M : ℕ} {width : Fin d → ℝ} {ε u₀ rate : ℝ}
    (path : HasFrozenPairPaths active embed center v left right sl sr E t R threshold γ e M width ε u₀ rate) :
    HasFrozenSinglePath active embed center v right sr E t R threshold γ e M width ε u₀ rate := by
  intro frozen hf offset hoff
  obtain ⟨T,hT,hrect,_,hright⟩ := path frozen hf.1 hf.2 offset hoff
  exact ⟨T,hT,hrect,hright⟩

private theorem paired_single_trace_density_slice_bound {d K : ℕ} {support : Set (Ambient d)}
    {X H G ι : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (L : G →L[ℂ] H) (basis : HilbertBasis ι ℂ G)
    (active : Set (Fin d)) (embed : X →ₗᵢ[ℝ] Ambient d)
    (E t R threshold γ : ℝ) (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ)
    (center v : X) (hv : ‖v‖=1) (y : (ℝ ∙ v)ᗮ)
    {ε u₀ rate l a : ℝ} (hε : 0<ε) (hu : 0<u₀) (hu₁ : u₀≤1) (hy : ‖y‖≤ε)
    (hrate : 0<rate) (hl : 0<l) (ha : 0≤a)
    (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ ball center (ε/2))
    {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hCb : ∀ (r : X) (k : ℕ), k≤6 → ∀ x : ℝ,
      |iteratedDeriv k (fun x : ℝ => φ (r+x • v)) x|≤C)
    (hDb : ∀ x, |deriv (densityVerticalBump : ℝ → ℝ) x|≤D)
    (path : HasFrozenSinglePath active embed center v support true E t R threshold γ e M width ε u₀ rate)
    (frozen : Ambient d) (hf : AdmissibleFrozenShift active width frozen) :
    let U := physicalShiftSection V E t R threshold γ e M width
    let F := fun r => finiteOperatorTraceCLM (pairedDampedResponse 1 a (pairedPhysicalZ S L l (U r)))
    ‖∫ x in Icc (-ε) ε,(φ (center+(y:X)+x • v):ℂ)*F (frozen+embed (center+(y:X)+x • v))‖≤
      (a*(hilbertSchmidtEnergy L basis).toReal/(l*rate))*(C+192*C*D/u₀^6)*(2*ε)*u₀ := by
  let r := frozen+embed (center+(y:X))
  let U := physicalShiftSection V E t R threshold γ e M width
  let F := fun s => finiteOperatorTraceCLM (pairedDampedResponse 1 a (pairedPhysicalZ S L l (U s)))
  obtain ⟨T,hT,hrect,⟨p⟩⟩ := path frozen hf (y:X) hy
  obtain ⟨hψ,hlft,hrgt⟩ := unit_line_fiber_data φ hφ center v hv y hε hsupp
  have hxx : -ε≤ε := by linarith only [hε]
  have hb := (p.sectionY_trace_average_bound hT V S hS L basis hl hrate ha hψ hC hD
    (hCb (center+(y:X))) hDb hxx hu hu₁ hlft hrgt hrect).2
  have he : (∫ x in Icc (-ε) ε,(φ (center+(y:X)+x • v):ℂ)*F (frozen+embed (center+(y:X)+x • v))) =
      ∫ x in Icc (-ε) ε,(φ (center+(y:X)+x • v):ℂ)*finiteOperatorTraceCLM (p.sectionY V S L l a (x:ℂ)) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hreal : (x:ℂ)∈T := hrect (Complex.mem_reProdIm.mpr (by
      simpa only [Complex.ofReal_re,Complex.ofReal_im] using
        (show x∈Icc (-ε) ε ∧ (0:ℝ)∈Icc 0 u₀ from ⟨hx,le_rfl,hu.le⟩)))
    have hm : r+x • embed v=frozen+embed (center+(y:X)+x • v) := by
      rw [embed.map_add,embed.map_smul]
      exact add_assoc _ _ _
    have hY := p.sectionY_eq_physicalShift V S L E t R threshold γ e M width r (embed v) l a hreal
    rw [hm] at hY
    exact (congrArg (fun W => (φ (center+(y:X)+x • v):ℂ)*finiteOperatorTraceCLM W) hY).symm
  change ‖∫ x in Icc (-ε) ε,(φ (center+(y:X)+x • v):ℂ)*F (frozen+embed (center+(y:X)+x • v))‖≤_
  rw [he]
  simpa only [finiteOperatorTraceCLM_apply,show ε-(-ε)=2*ε by ring] using hb

theorem exists_physical_single_filter_probability_average_bound {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hn : ∀ x,0≤φ x) (hmass : ∫ x,φ x=1)
    {ε u₀ : ℝ} (hε : 0<ε) (hu₀ : 0<u₀) (hu₁ : u₀≤1) :
    ∃ C ≥ 0, ∀ {d K : ℕ} {support : Set (Ambient d)}
      (active : Set (Fin d)) (embed : X →ₗᵢ[ℝ] Ambient d)
      (E t R threshold γ : ℝ) (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ)
      (_ : ∀ k,0≤width k) {rate : ℝ}, 0<rate →
      (∀ center ∈ tsupport φ, ∃ v : X, ‖v‖=1 ∧
        HasFrozenSinglePath active embed center v support true E t R threshold γ e M width ε u₀ rate) →
      ∀ (ν : Measure (Ambient d)) [IsProbabilityMeasure ν],
        (∀ᵐ r ∂ν, AdmissibleFrozenShift active width r) →
        ∀ {H G ι : Type*}
          [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
          [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G],
          ∀ (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
            (S : H →L[ℂ] H), IsSelfAdjoint S →
            ∀ (L : G →L[ℂ] H) (basis : HilbertBasis ι ℂ G) {l a : ℝ}, 0<l → 0≤a →
              let law := pairedShiftProbabilityLaw φ embed ν
              let U := physicalShiftSection V E t R threshold γ e M width
              let Z := fun r => pairedPhysicalZ S L l (U r)
              let value := fun r => (finiteOperatorTraceCLM (pairedRealFilter a (Z r))).re
              Integrable value law ∧ 0≤∫ r,value r ∂law ∧
                (∫ r,value r ∂law)≤(a*(hilbertSchmidtEnergy L basis).toReal/(l*rate))*C := by
  let patch := fun center : ↥(tsupport φ) => ball (center:X) (ε/2)
  have hcover : tsupport φ ⊆ ⋃ center,patch center := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos hε)⟩
  obtain ⟨indices,piece,hpiece,hsum⟩ :=
    exists_finite_smooth_density_pieces φ hφ hc hn patch (fun _ => isOpen_ball) hcover
  have hderiv (i : ↥indices) := compact_smooth_unit_line_derivatives_bounded
    (piece i) (hpiece i).1 (hpiece i).2.1
  choose B hB hderivB using hderiv
  obtain ⟨D,hD,hderivD⟩ := densityVerticalBump_derivative_bounded
  let μball := volume.real (closedBall (0:X) (2*ε))
  let patchCost := fun i : ↥indices => (B i+192*B i*D/u₀^6)*u₀*μball
  have hμ : 0≤μball := ENNReal.toReal_nonneg
  have hpc (i : ↥indices) : 0≤patchCost i := by
    have hi := hB i
    dsimp only [patchCost]
    positivity
  refine ⟨∑ i,patchCost i,Finset.sum_nonneg (fun i _ => hpc i),?_⟩
  intro d K support active embed E t R threshold γ e M width hwidth rate hrate hpaths ν _ hν
    H G ι _ _ _ _ _ _ _ _ V S hS L basis l a hl ha
  let law := pairedShiftProbabilityLaw φ embed ν
  have : IsProbabilityMeasure law := pairedShiftProbabilityLaw_isProbability φ embed ν
    (hφ.continuous.integrable_of_hasCompactSupport hc) hn hmass
  let U := physicalShiftSection V E t R threshold γ e M width
  let Z := fun r => pairedPhysicalZ S L l (U r)
  let F := fun r => finiteOperatorTraceCLM (pairedDampedResponse 1 a (Z r))
  let cost := a*(hilbertSchmidtEnergy L basis).toReal/(l*rate)
  let N := (Module.finrank ℂ G:ℝ)*2
  have hcost : 0≤cost := by dsimp only [cost]; positivity
  have hU : StronglyMeasurable U := physicalShiftSection_stronglyMeasurable V E t R threshold γ e M width hwidth
  have hself (r : Ambient d) : IsSelfAdjoint (U r) :=
    physicalShiftSection_isSelfAdjoint V E t R threshold γ e M width r
  have hZ (r : Ambient d) : IsSelfAdjoint (Z r) := pairedPhysicalZ_isSelfAdjoint S (U r) hS (hself r) L l
  have hF : Measurable F := (finiteOperatorTraceCLM.continuous.comp_stronglyMeasurable
    (pairedDampedResponse_stronglyMeasurable (pairedPhysicalZ_stronglyMeasurable hU S L l) 1 a)).measurable
  have hN (r : Ambient d) : ‖F r‖≤N := by
    exact (finiteOperatorTrace_norm_le_dim_mul _).trans (mul_le_mul_of_nonneg_left
      (pairedPhysicalZ_response_norm_le S (U r) hS (hself r) L l true ha) (Nat.cast_nonneg _))
  have hint : Integrable F law :=
    (integrable_const N).mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall hN)
  have hs (frozen : Ambient d) (hf : AdmissibleFrozenShift active width frozen) :
      ‖∫ x,(φ x:ℂ)*F (frozen+embed x)‖≤cost*(∑ i,patchCost i) := by
    let Ff := fun x => F (frozen+embed x)
    have hm : Measurable Ff := hF.comp ((continuous_const.add embed.continuous).measurable)
    have hi (i : ↥indices) : Integrable (fun x => (piece i x:ℂ)*Ff x) volume := by
      have hv := ((hpiece i).1.continuous.integrable_of_hasCompactSupport (μ := volume) (hpiece i).2.1).norm
      apply (hv.const_mul N).mono'
      · exact ((Complex.continuous_ofReal.measurable.comp (hpiece i).1.continuous.measurable).mul hm).aestronglyMeasurable
      · filter_upwards with x
        rw [norm_mul,Complex.norm_real,mul_comm N]
        exact mul_le_mul_of_nonneg_left (hN (frozen+embed x)) (norm_nonneg _)
    have hlocal (i : ↥indices) : ‖∫ x,(piece i x:ℂ)*Ff x‖≤cost*patchCost i := by
      let center : X := i.1.1
      obtain ⟨v,hv,hpath⟩ := hpaths center i.1.2
      have hsub : tsupport (piece i) ⊆ ball center (ε/2) := (hpiece i).2.2.1.trans inter_subset_right
      have hb := integral_density_le_of_unitLine_bounds center v hv hε hsub Ff (hi i) (fun y hy =>
        paired_single_trace_density_slice_bound V S hS L basis active embed E t R threshold γ e M width
          center v hv y hε hu₀ hu₁ hy hrate hl ha (piece i) (hpiece i).1 hsub
          (hB i) hD (hderivB i v hv) hderivD hpath frozen hf)
      have hvol := transverse_ball_volume_mul_le v hv hε.le
      calc
        _ ≤ cost*(B i+192*B i*D/u₀^6)*(2*ε)*u₀*volume.real (closedBall (0:(ℝ ∙ v)ᗮ) ε) := hb
        _ = cost*((B i+192*B i*D/u₀^6)*u₀)*((2*ε)*volume.real (closedBall (0:(ℝ ∙ v)ᗮ) ε)) := by ring
        _ ≤ cost*((B i+192*B i*D/u₀^6)*u₀)*μball := by
          have hi := hB i
          exact mul_le_mul_of_nonneg_left hvol (by positivity)
        _ = cost*patchCost i := by dsimp only [patchCost]; ring
    have hsplit := (integral_density_split volume φ piece hsum Ff hi).2
    change ‖∫ x,(φ x:ℂ)*Ff x‖≤_
    rw [hsplit,Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hlocal i))
  have hb : ‖∫ r,F r ∂law‖≤cost*(∑ i,patchCost i) := by
    rw [show law=pairedShiftProbabilityLaw φ embed ν from rfl,
      integral_pairedShiftProbabilityLaw φ hφ.continuous.measurable hn embed ν F hint]
    have hi : ∀ᵐ frozen ∂ν, ‖∫ x : X,φ x • F (frozen+embed x)‖≤cost*(∑ i,patchCost i) := by
      filter_upwards [hν] with f hf using (by simpa only [Complex.real_smul] using hs f hf)
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hi
  let value := fun r => (finiteOperatorTraceCLM (pairedRealFilter a (Z r))).re
  have he : value=fun r => -(F r).im := funext fun r => pairedRealFilter_trace_re_eq_neg_im ha (Z r) (hZ r)
  have hnonneg (r : Ambient d) : 0≤value r :=
    finiteOperatorTrace_re_nonneg_of_positive _ (pairedRealFilter_positive ha (Z r) (hZ r))
  have hInt : Integrable value law := he ▸ hint.im.neg
  refine ⟨hInt,integral_nonneg hnonneg,?_⟩
  change (∫ r,value r ∂law)≤_
  have hm : (∫ r,(F r).im ∂law)=(∫ r,F r ∂law).im := integral_im (𝕜 := ℂ) hint
  rw [he,integral_neg,hm]
  exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans hb)

end HighDimPolya

end
end

/-! ## Physical Single Count Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace MeasureTheory Filter Set Metric
open scoped Classical InnerProductSpace ContDiff ENNReal Complex ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

private theorem singleLine_ball_bounds {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (center direction : X) (hv : ‖direction‖ = 1) (side : (ℝ ∙ direction)ᗮ) (time : ℝ)
    {radius : ℝ} (hr : 0 < radius)
    (hball : center+(side:X)+time • direction ∈ ball center (radius/2)) :
    ‖side‖ ≤ radius ∧ time ∈ Icc (-radius) radius := by
  have hb := mem_ball_iff_norm.mp hball
  rw [show center+(side:X)+time • direction-center=(side:X)+time • direction by abel] at hb
  have hnorm : ‖(side:X)+time • direction‖ ≤ radius := by linarith only [hb,hr]
  have ho : ⟪(side:X),direction⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp side.property
  have htime : ⟪(side:X),time • direction⟫_ℝ = 0 := by rw [inner_smul_right,ho,mul_zero]
  have he : ‖(side:X)+time • direction‖^2 = ‖(side:X)‖^2 + time^2 := by
    simpa only [← pow_two,norm_smul,Real.norm_eq_abs,hv,mul_one,sq_abs] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (side:X) _ htime
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [he] at hsq
  have hs : ‖(side:X)‖ ≤ radius :=
    (sq_le_sq₀ (norm_nonneg _) hr.le).mp (by linarith only [hsq,sq_nonneg time])
  have ht : |time| ≤ radius :=
    (sq_le_sq₀ (abs_nonneg _) hr.le).mp (by rw [sq_abs]; linarith only [hsq,sq_nonneg ‖(side:X)‖])
  exact ⟨hs,abs_le.mp ht⟩

theorem physicalSingle_probability_regular {d K : ℕ} {X work : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    {support : Set (Ambient d)} (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (reference : work →L[ℂ] work) (href : IsSelfAdjoint reference)
    (active : Set (Fin d)) (embed : X →ₗᵢ[ℝ] Ambient d)
    (E t R threshold γ : ℝ) (retained : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ)
    (hwidth : ∀ coord, 0 ≤ width coord) (φ : X → ℝ) (hφ : Measurable φ) (hc : HasCompactSupport φ)
    {radius height rate level : ℝ} (hr : 0 < radius) (hheight : 0 < height)
    (hrate : 0 < rate) (hl : 0 < level)
    (hpaths : ∀ center ∈ tsupport φ, ∃ direction : X, ‖direction‖=1 ∧
      HasFrozenSinglePath active embed center direction support true E t R threshold γ retained M width radius height rate)
    (ν : Measure (Ambient d)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ frozen ∂ν, AdmissibleFrozenShift active width frozen) :
    let weight := physicalShiftSection V E t R threshold γ retained M width
    ∀ᵐ point ∂pairedShiftProbabilityLaw φ embed ν, (weight point).IsPositive ∧ IsUnit (weight point) ∧
      IsUnit (pairedPhysicalPencil reference level (weight point)) := by
  intro weight
  let : MeasurableSpace (work →L[ℂ] work) := borel _
  let : BorelSpace (work →L[ℂ] work) := ⟨rfl⟩
  let regular := {point | (weight point).IsPositive ∧ IsUnit (weight point) ∧
    IsUnit (pairedPhysicalPencil reference level (weight point))}
  have hU : StronglyMeasurable weight :=
    physicalShiftSection_stronglyMeasurable V E t R threshold γ retained M width hwidth
  have hposUnit : MeasurableSet {point | (weight point).IsPositive ∧ IsUnit (weight point)} := by
    have hpos : MeasurableSet {value : work →L[ℂ] work | 0 ≤ value} := CStarAlgebra.isClosed_nonneg.measurableSet
    have hu : MeasurableSet {value : work →L[ℂ] work | IsUnit value} := Units.isOpen.measurableSet
    have he : weight ⁻¹' ({value | 0 ≤ value} ∩ {value | IsUnit value}) =
        {point | (weight point).IsPositive ∧ IsUnit (weight point)} := by
      ext point
      simp only [mem_preimage,mem_inter_iff,mem_ofPred_eq,ContinuousLinearMap.nonneg_iff_isPositive]
    rw [← he]
    exact hU.measurable (hpos.inter hu)
  have hreg : MeasurableSet regular := by
    have hP := pairedPhysicalPencil_measurableSet_regular hU reference level
    simpa only [regular,Set.ofPred_and,Set.inter_assoc] using hposUnit.inter hP
  change ∀ᵐ point ∂pairedShiftProbabilityLaw φ embed ν, point ∈ regular
  apply ae_pairedShiftProbabilityLaw_of_frozen φ hφ embed ν regular hreg
  filter_upwards [hν] with frozen hf
  let patch := fun center : ↥(tsupport φ) => ball (center:X) (radius/2)
  have hcover : tsupport φ ⊆ ⋃ center, patch center := by
    intro point hp
    exact mem_iUnion.mpr ⟨⟨point,hp⟩,mem_ball_self (half_pos hr)⟩
  obtain ⟨indices,hindices⟩ := hc.elim_finite_subcover patch (fun _ => isOpen_ball) hcover
  have hpatch (tag : ↥indices) :
      ∀ᵐ point ∂(volume : Measure X), point ∈ patch tag.val → frozen+embed point ∈ regular := by
    let center : X := tag.val.val
    obtain ⟨direction,hv,hpath⟩ := hpaths center tag.val.property
    let gate := (patch tag.val)ᶜ ∪ (fun point : X => frozen+embed point) ⁻¹' regular
    have hgate : MeasurableSet gate := measurableSet_ball.compl.union
      ((continuous_const.add embed.continuous).measurable hreg)
    have hevent : ∀ᵐ point ∂(volume : Measure X), point ∈ gate := ae_of_unitLine_slices center direction hv gate hgate (by
      intro side
      by_cases hside : ‖side‖ ≤ radius
      · obtain ⟨T,hT,hrect,⟨path⟩⟩ := hpath frozen hf (side:X) hside
        let anchor := frozen+embed (center+(side:X))
        have hreal (time : ℝ) (htime : time ∈ Icc (-radius) radius) : (time:ℂ) ∈ T :=
          hrect (Complex.mem_reProdIm.mpr (by
            simpa only [Complex.ofReal_re,Complex.ofReal_im] using
              (show time ∈ Icc (-radius) radius ∧ (0:ℝ) ∈ Icc 0 height from ⟨htime,le_rfl,hheight.le⟩)))
        have hpencil := path.sectionPencil_real_ae_regular_on_compact V hT reference href hl hrate isCompact_Icc hreal
        filter_upwards [hpencil] with time htime
        by_cases hball : center+(side:X)+time • direction ∈ patch tag.val
        · have hinterval := (singleLine_ball_bounds center direction hv side time hr hball).2
          have hz := hreal time hinterval
          have hm : anchor+time • embed direction=frozen+embed (center+(side:X)+time • direction) := by
            simp only [anchor,embed.map_add,embed.map_smul,add_assoc]
          have hsection := path.sectionOperator_eq_physicalShift V E t R threshold γ retained M width
            anchor (embed direction) hz
          rw [hm] at hsection
          have hdata := path.finite_pencil_real V reference href (0:work →L[ℂ] work) level hz (Complex.ofReal_im _)
          have hw : IsUnit (path.sectionOperator V (time:ℂ)) ∧ (path.sectionOperator V (time:ℂ)).IsPositive :=
            ⟨hdata.1,hdata.2.1⟩
          have hA := htime hinterval
          rw [hsection] at hw
          rw [SupportedDirectionalMultiplierPath.sectionPencil,hsection] at hA
          exact Or.inr ⟨hw.2,hw.1,hA⟩
        · exact Or.inl hball
      · filter_upwards with time
        exact Or.inl (fun hball => hside (singleLine_ball_bounds center direction hv side time hr hball).1))
    filter_upwards [hevent] with point hp hmem
    exact hp.resolve_left (fun hno => hno hmem)
  have hall : ∀ᵐ point ∂(volume : Measure X), ∀ tag : ↥indices,
      point ∈ patch tag.val → frozen+embed point ∈ regular := ae_all_iff.mpr hpatch
  filter_upwards [hall] with point hp hnonzero
  obtain ⟨tag,htag,hmem⟩ := mem_iUnion₂.mp (hindices (subset_tsupport φ hnonzero))
  exact hp ⟨tag,htag⟩ hmem

theorem exists_physical_single_count_probability_average_bound {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [FiniteDimensional ℝ X]
    (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hn : ∀ x,0≤φ x) (hmass : ∫ x,φ x=1)
    {radius height : ℝ} (hr : 0 < radius) (hh : 0 < height) (hh' : height ≤ 1) :
    ∃ C ≥ 0, ∀ {d K : ℕ} {support : Set (Ambient d)}
      (active : Set (Fin d)) (embed : X →ₗᵢ[ℝ] Ambient d)
      (E t R threshold γ : ℝ) (retained : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ)
      (_ : ∀ coord, 0 ≤ width coord) {rate : ℝ}, 0 < rate →
      (∀ center ∈ tsupport φ, ∃ direction : X, ‖direction‖=1 ∧
        HasFrozenSinglePath active embed center direction support true E t R threshold γ retained M width radius height rate) →
      ∀ (ν : Measure (Ambient d)) [IsProbabilityMeasure ν],
        (∀ᵐ frozen ∂ν, AdmissibleFrozenShift active width frozen) →
        ∀ {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
          [FiniteDimensional ℂ work],
          ∀ (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
            (reference : work →L[ℂ] work) (href : IsSelfAdjoint reference)
            (changeOp : work →L[ℂ] work) (hchange : IsSelfAdjoint changeOp) (inclusive : Bool)
            {level : ℝ}, 0 < level →
              let law := pairedShiftProbabilityLaw φ embed ν
              let weight := physicalShiftSection V E t R threshold γ retained M width
              let hweight := physicalShiftSection_isSelfAdjoint V E t R threshold γ retained M width
              let loss := fun point =>
                |(pairedFinitePencilCount inclusive (reference+changeOp) (href.add hchange)
                    level (weight point) (hweight point):ℝ) -
                  pairedFinitePencilCount inclusive reference href level (weight point) (hweight point)|
              Integrable loss law ∧ (∫ point, loss point ∂law) ≤
                (4*(extendedTraceNorm changeOp).toReal/(level*rate))*C := by
  obtain ⟨C,hC,havg⟩ := exists_physical_single_filter_probability_average_bound φ hφ hc hn hmass hr hh hh'
  refine ⟨C,hC,?_⟩
  intro d K support active embed E t R threshold γ retained M width hwidth rate hrate hpaths ν _ hν
    work _ _ _ _ V reference href changeOp hchange inclusive level hl law weight hweight loss
  let : IsProbabilityMeasure law := pairedShiftProbabilityLaw_isProbability φ embed ν
    (hφ.continuous.integrable_of_hasCompactSupport hc) hn hmass
  have hregular := physicalSingle_probability_regular V reference href active embed E t R threshold γ retained M width
    hwidth φ hφ.continuous.measurable hc hr hh hrate hl hpaths ν hν
  let column := pairedHermitianColumn changeOp hchange
  let basis := (stdOrthonormalBasis ℂ work).toHilbertBasis
  let single := fun point => (finiteOperatorTraceCLM
    (pairedRealFilter 2 (pairedPhysicalZ reference column level (weight point)))).re
  have hfilt := havg active embed E t R threshold γ retained M width hwidth hrate hpaths ν hν V reference href
    column basis hl (show (0:ℝ) ≤ 2 by norm_num)
  have hcount := integral_abs_pairedFinitePencilCount_le_single_filter law inclusive weight
    (physicalShiftSection_stronglyMeasurable V E t R threshold γ retained M width hwidth)
    hweight reference changeOp href hchange level hregular hfilt.1
  refine ⟨hcount.1,hcount.2.trans ?_⟩
  have henergy := pairedHermitianColumn_energy_le_traceNorm changeOp hchange basis
  calc
    2 * (∫ point,single point ∂law) ≤ 2 * ((2*(hilbertSchmidtEnergy column basis).toReal/(level*rate))*C) :=
      mul_le_mul_of_nonneg_left hfilt.2.2 (by norm_num)
    _ = (4*(hilbertSchmidtEnergy column basis).toReal/(level*rate))*C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left henergy (by norm_num)) (mul_nonneg hl.le hrate.le)) hC

end HighDimPolya

end
end

/-! ## Physical Single Coordinate Path -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set InnerProductSpace
open scoped Classical Complex InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6600000

def physicalSingleCoordinateDirection {d : ℕ} (axis : Fin d) (sign : Bool) (width : ℝ) : Ambient d :=
  (width*primaryLabelSign sign) • coordinate axis

theorem physicalSingleCoordinateDirection_apply_axis {d : ℕ} (axis : Fin d) (sign : Bool) (width : ℝ) :
    physicalSingleCoordinateDirection axis sign width axis = width*primaryLabelSign sign := by
  simp only [physicalSingleCoordinateDirection, PiLp.smul_apply, coordinate, EuclideanSpace.single,
    PiLp.single_eq_same, smul_eq_mul, mul_one]

theorem physicalSingleCoordinateDirection_apply_off {d : ℕ} {axis other : Fin d}
    (sign : Bool) (width : ℝ) (hne : other≠axis) :
    physicalSingleCoordinateDirection axis sign width other = 0 := by
  simp only [physicalSingleCoordinateDirection, PiLp.smul_apply, coordinate, EuclideanSpace.single,
    PiLp.single_eq_of_ne 2 hne, smul_zero]

theorem norm_physicalSingleCoordinateDirection {d : ℕ} (axis : Fin d) (sign : Bool) {width : ℝ}
    (hw : 0≤width) : ‖physicalSingleCoordinateDirection axis sign width‖ = width := by
  have hn : ‖coordinate axis‖=1 := EuclideanSpace.orthonormal_single.norm_eq_one axis
  have hsign : |primaryLabelSign sign|=1 := by cases sign <;> simp [primaryLabelSign]
  rw [physicalSingleCoordinateDirection, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, hsign, hn,
    mul_one, mul_one]

theorem inner_physicalSingleCoordinateDirection {d : ℕ} (axis : Fin d) (sign : Bool)
    (width : ℝ) (point : Ambient d) :
    ⟪point,physicalSingleCoordinateDirection axis sign width⟫_ℝ =
      width*(primaryLabelSign sign*point axis) := by
  rw [physicalSingleCoordinateDirection, real_inner_smul_right, inner_primary_axis, mul_assoc]

theorem physicalSingleCoordinate_holomorphic_path {d K : ℕ} {support : Set (Ambient d)}
    (hs : MeasurableSet support) (axis : Fin d) (sign : Bool) (width : Fin d → ℝ)
    (hwidth : ∀ coord, 0<width coord) {lower upper : ℝ} (hlo : width axis<lower)
    (hband : ∀ ξ∈support, lower≤primaryLabelSign sign*ξ axis ∧ primaryLabelSign sign*ξ axis≤upper)
    (frozen : Ambient d) (hfrozen : AdmissibleFrozenShift {axis} width frozen)
    (E t R : ℝ) {threshold : ℝ} (ht : 0<threshold) (γ : ℝ) (hγ : |γ| * (1+4/threshold)≤1/2)
    (retained : Fin K → Fin d) {M : ℕ} (hM : 2≤M) :
    let w := width axis
    let direction := physicalSingleCoordinateDirection axis sign w
    let vertical := directionalStripHeight direction (w*(upper+w))/2
    ∃ region : Set ℂ, IsOpen region ∧
      Icc (-(3/4):ℝ) (3/4) ×ℂ Icc 0 vertical ⊆ region ∧
      Nonempty (SupportedDirectionalMultiplierPath support
        (fun z ξ => actualDirectionalNormalizedProfile E t R threshold γ retained M width frozen ξ direction z)
        region true (directionalSectorRate t (w*(lower-w)))) := by
  intro w direction vertical
  let region := directionalParameterStrip width frozen frozen direction (w^2) (w*(upper+w))
  have hw : 0<w := hwidth axis
  have hzero : frozen axis=0 := hfrozen.1 axis (mem_singleton axis)
  have hsign : |primaryLabelSign sign|=1 := by cases sign <;> simp [primaryLabelSign]
  have hnorm : ‖direction‖=w := norm_physicalSingleCoordinateDirection axis sign hw.le
  have hmargin : 0<w*(lower-w) := mul_pos hw (sub_pos.mpr hlo)
  have hv : 0<vertical := half_pos (directionalStripHeight_pos _ _)
  have hsupport (shift : Ambient d) (hshift : |⟪shift-frozen,direction⟫_ℝ|≤w^2) :
      SignedDirectionMargin ((fun ξ => ξ+shift) '' support) true direction (w*(lower-w)) (w*(upper+w)) := by
    rintro _ ⟨ξ,hξ,rfl⟩
    have hproj : ⟪ξ+shift,direction⟫_ℝ =
        w*(primaryLabelSign sign*ξ axis) + ⟪shift-frozen,direction⟫_ℝ := by
      rw [inner_add_left, inner_sub_left, show ⟪frozen,direction⟫_ℝ=0 by
        rw [show direction=physicalSingleCoordinateDirection axis sign w from rfl,
          inner_physicalSingleCoordinateDirection,hzero,mul_zero,mul_zero], sub_zero]
      rw [show direction=physicalSingleCoordinateDirection axis sign w from rfl,
        inner_physicalSingleCoordinateDirection]
    obtain ⟨hmin,hmax⟩ := hband ξ hξ
    have hh := abs_le.mp hshift
    have hlow : w*(lower-w) ≤ ⟪ξ+shift,direction⟫_ℝ := by
      rw [hproj]
      nlinarith only [mul_le_mul_of_nonneg_left hmin hw.le,hh.1]
    refine ⟨by simpa [primaryLabelSign] using hlow,?_⟩
    rw [abs_of_nonneg (hmargin.le.trans hlow),hproj]
    nlinarith only [mul_le_mul_of_nonneg_left hmax hw.le,hh.2]
  have hrect : Icc (-(3/4):ℝ) (3/4) ×ℂ Icc 0 vertical ⊆ region := by
    intro z hz
    have hreal : |z.re|≤(3:ℝ)/4 := abs_le.mpr hz.1
    refine ⟨?_, ?_, ?_⟩
    · intro coord
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases he : coord=axis
      · subst coord
        rw [hzero,zero_add,show direction axis=w*primaryLabelSign sign from
          physicalSingleCoordinateDirection_apply_axis axis sign w,abs_mul,abs_mul,abs_of_pos hw,hsign,mul_one]
        exact (mul_le_mul_of_nonneg_right hreal hw.le).trans_lt (by change 3/4*w<w; linarith only [hw])
      · rw [show direction coord=0 from physicalSingleCoordinateDirection_apply_off sign w he,mul_zero,add_zero]
        exact hfrozen.2 coord (fun hm => he (mem_singleton_iff.mp hm))
    · rw [show frozen+z.re • direction-frozen=z.re • direction by abel]
      have hb := norm_inner_le_norm (𝕜 := ℝ) (z.re • direction) direction
      rw [Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,hnorm] at hb
      exact hb.trans_lt (by nlinarith only
        [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hreal hw.le) hw.le, pow_pos hw 2])
    · rw [abs_of_nonneg hz.2.1]
      exact hz.2.2.trans_lt (by
        change directionalStripHeight direction (w*(upper+w))/2 < directionalStripHeight direction (w*(upper+w))
        linarith only [directionalStripHeight_pos direction (w*(upper+w))])
  have hbase : (0:ℂ)∈region := hrect (Complex.mem_reProdIm.mpr (by
    simpa only [Complex.zero_re,Complex.zero_im] using
      (show (0:ℝ)∈Icc (-(3/4)) (3/4) ∧ (0:ℝ)∈Icc 0 vertical from ⟨⟨by norm_num,by norm_num⟩,le_rfl,hv.le⟩)))
  exact ⟨region,directionalParameterStrip_isOpen _ _ _ _ _ _,hrect,
    actualDirectionalNormalizedProfile_holomorphicMultiplier E t R ht γ hγ retained hM width
      (fun coord => (hwidth coord).le) frozen frozen direction hs true hmargin hsupport hbase⟩

theorem primaryGlobalRegular_signedBand {d : ℕ} (coords : List (Fin d)) (count : ℕ) (ρ : ℝ)
    (hρ : 0<ρ) (hr : ρ≤1/200)
    (leaf : (primaryGlobalFlatTree coords count ρ hρ).Leaf) (label : PrimaryGlobalLabel)
    (hcode : primaryGlobalLeafCode coords count ρ hρ 0 leaf=some label) (hn : label.2.1<count) :
    ∃ (pre : List (Fin d)) (axis : Fin d) (suffix : List (Fin d)),
      coords=pre++axis::suffix ∧ label.1.1=pre.length ∧
      ∀ ξ : Ambient d,
        (primaryGlobalFlatTree coords count ρ hρ).fromOne.program.evaluate.output ξ
          ((primaryGlobalFlatTree coords count ρ hρ).fromOne.leaves leaf)≠0 →
        (label.2.1:ℝ)+1/20≤primaryLabelSign label.1.2*ξ axis ∧
          primaryLabelSign label.1.2*ξ axis≤(label.2.1:ℝ)+2 := by
  cases hkind : label.2.2
  · obtain ⟨pre,axis,suffix,hshape,hindex,hgeo⟩ :=
      primaryGlobalBuffer_support coords count ρ hρ leaf label hcode hkind
    refine ⟨pre,axis,suffix,hshape,hindex,?_⟩
    intro ξ hξ
    obtain ⟨_,hlo,hhi⟩ := hgeo ξ hξ
    exact ⟨by linarith only [hlo,hr],by linarith only [hhi,hr]⟩
  · obtain ⟨pre,axis,suffix,hshape,hindex,_,hgeo⟩ :=
      primaryGlobalMain_support coords count ρ hρ leaf label hcode hkind
    refine ⟨pre,axis,suffix,hshape,hindex,?_⟩
    intro ξ hξ
    obtain ⟨_,hlo,hhi⟩ := hgeo ξ hξ
    exact ⟨by linarith only [hlo,hρ],by linarith only [hhi hn,hρ]⟩

theorem primaryCoordinate_yWidth_bounds {d K : ℕ} (coords pre suffix : List (Fin d))
    (axis : Fin d) (hshape : coords=pre++axis::suffix) (hnd : coords.Nodup)
    (retained : Fin K → Fin d) (haxis : axis∉range retained) (az : ℝ) :
    sourceYShiftWidth pre.length ≤ primaryPairedManuscriptWidths coords retained az axis ∧
      primaryPairedManuscriptWidths coords retained az axis ≤ 1/1000 := by
  let predicate := fun coord : Fin d => decide (coord∉range retained)
  have hnd' : (pre++axis::suffix).Nodup := hshape ▸ hnd
  have hpre : axis∉pre := fun hmem => (List.disjoint_of_nodup_append hnd') hmem (List.mem_cons_self)
  have hfpre : axis∉pre.filter predicate := fun hm => hpre (List.mem_filter.mp hm).1
  have hf : primaryPairedOrderedYAxes coords retained = pre.filter predicate ++ axis::suffix.filter predicate := by
    change coords.filter predicate = _
    rw [hshape,List.filter_append,List.filter_cons,show predicate axis=true from decide_eq_true haxis]; simp
  have he : (primaryPairedOrderedYAxes coords retained).idxOf axis = (pre.filter predicate).length := by
    rw [hf, List.idxOf_append_of_notMem hfpre]
    simp
  rw [primaryPairedManuscriptWidths, ite_eq_right haxis, he]
  exact ⟨sourceYShiftWidth_antitone (List.filter_sublist.length_le),sourceYShiftWidth_le_default _⟩

end HighDimPolya

end
end

/-! ## Physical Single Coordinate Law -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Filter Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6600000

def physicalSingleAxisModel {d : ℕ} (axis : Fin d) : Fin 1 ↪ Fin d :=
  ⟨fun _ => axis, fun _ _ _ => Subsingleton.elim _ _⟩

theorem physicalSingleAxisModel_range {d : ℕ} (axis : Fin d) :
    range (physicalSingleAxisModel axis) = {axis} := by
  ext coord
  constructor
  · rintro ⟨idx,hidx⟩
    exact mem_singleton_iff.mpr hidx.symm
  · intro hm
    exact ⟨0,(mem_singleton_iff.mp hm).symm⟩

theorem selectedDirectionIsometry_physicalSingleAxisModel_linePoint {d : ℕ} (axis : Fin d) (x : ℝ) :
    selectedDirectionIsometry (physicalSingleAxisModel axis) (linePoint x) = x • coordinate axis := by
  let model := physicalSingleAxisModel axis
  apply PiLp.ext
  intro coord
  rw [selectedDirectionIsometry_apply]
  by_cases he : coord=axis
  · subst coord
    change selectedDirection model (linePoint x) (model 0) = _
    rw [selectedDirection_apply_selected model model.injective]
    simp [linePoint,coordinate,EuclideanSpace.single,PiLp.smul_apply]
  · rw [selectedDirection_apply_notMem model _ (by
      rw [show range model={axis} from physicalSingleAxisModel_range axis]
      exact fun hm => he (mem_singleton_iff.mp hm))]
    simp [coordinate,EuclideanSpace.single,PiLp.smul_apply,he]

theorem integral_pairedCoordinateDensity_signed_scale {width : ℝ} (hw : 0<width) (sign : Bool)
    (function : ℝ → ℂ) :
    (∫ x,pairedCoordinateDensity width x • function x) =
      ∫ x,pairedCoordinateDensity 1 x • function ((width*primaryLabelSign sign)*x) := by
  let gain := width*primaryLabelSign sign
  let weighted := fun x => pairedCoordinateDensity width x • function x
  have hsign : |primaryLabelSign sign|=1 := by cases sign <;> simp [primaryLabelSign]
  have hgain : |gain|=width := by dsimp only [gain]; rw [abs_mul,abs_of_pos hw,hsign,mul_one]
  have hscale (x : ℝ) : pairedCoordinateDensity width (gain*x) = pairedCoordinateDensity 1 x /width := by
    have he : gain*x/width = primaryLabelSign sign*x := by
      dsimp only [gain]
      field_simp [hw.ne']
    unfold pairedCoordinateDensity
    rw [he,div_one,div_one]
    cases sign <;> simp [primaryLabelSign,pairedCoordinateBaseBump.normed_neg]
  calc
    _ = width • ∫ x, weighted (gain*x) := by
      rw [Measure.integral_comp_mul_left weighted gain,abs_inv,hgain,smul_smul,
        mul_inv_cancel₀ hw.ne',one_smul]
    _ = _ := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with x
      change width • (pairedCoordinateDensity width (gain*x) • function (gain*x)) = _
      rw [hscale,smul_smul,show width*(pairedCoordinateDensity 1 x/width)=pairedCoordinateDensity 1 x by
        field_simp [hw.ne']]

theorem integral_pairedCoordinateIndependentLaw_single_axis {d : ℕ} (axis : Fin d) (sign : Bool)
    (width : Fin d → ℝ) (hw : ∀ coord,0<width coord)
    (function : Ambient d → ℂ) (hint : Integrable function (pairedCoordinateIndependentLaw width)) :
    (∫ point,function point ∂pairedCoordinateIndependentLaw width) =
      ∫ frozen, (∫ x,pairedCoordinateDensity 1 x •
        function (frozen+x • physicalSingleCoordinateDirection axis sign (width axis)))
          ∂pairedFrozenCoordinateLaw (physicalSingleAxisModel axis) width := by
  let model := physicalSingleAxisModel axis
  let φ := pairedCoordinateProductDensity (width ∘ model)
  let frozenLaw := pairedFrozenCoordinateLaw model width
  let : IsProbabilityMeasure frozenLaw := pairedFrozenCoordinateLaw_isProbability model width hw
  rw [← pairedShiftProbabilityLaw_eq_independent model width hw] at hint ⊢
  rw [integral_pairedShiftProbabilityLaw φ (pairedCoordinateProductDensity_contDiff _).continuous.measurable
    (pairedCoordinateProductDensity_nonneg _ (fun coord => hw (model coord)))
    (selectedDirectionIsometry model) frozenLaw function hint]
  apply integral_congr_ae
  filter_upwards with frozen
  have hφ (x : ℝ) : φ (linePoint x)=pairedCoordinateDensity (width axis) x := by
    simp only [φ,pairedCoordinateProductDensity,Fin.prod_univ_one]
    rfl
  calc
    (∫ x : Ambient 1,φ x • function (frozen+selectedDirectionIsometry model x)) =
        ∫ x : ℝ, φ (linePoint x) • function (frozen+selectedDirectionIsometry model (linePoint x)) :=
      (integral_linePoint _).symm
    _ = ∫ x : ℝ, pairedCoordinateDensity (width axis) x • function (frozen+x • coordinate axis) := by
      simp only [hφ,show model=physicalSingleAxisModel axis from rfl,
        selectedDirectionIsometry_physicalSingleAxisModel_linePoint]
    _ = ∫ x : ℝ, pairedCoordinateDensity 1 x •
          function (frozen+((width axis*primaryLabelSign sign)*x) • coordinate axis) :=
      integral_pairedCoordinateDensity_signed_scale (hw axis) sign _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [physicalSingleCoordinateDirection,smul_smul,mul_comm x (width axis*primaryLabelSign sign)]

end HighDimPolya

end
end

/-! ## Physical Single Coordinate Regular -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Filter Set
open scoped Classical Complex ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000

private theorem measurableSet_coordinatePencilRegular {parameter work : Type*} [MeasurableSpace parameter]
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    (weight : parameter → work →L[ℂ] work) (hm : StronglyMeasurable weight)
    (reference : work →L[ℂ] work) (level : ℝ) :
    MeasurableSet {point | (weight point).IsPositive ∧ IsUnit (weight point) ∧
      IsUnit (pairedPhysicalPencil reference level (weight point))} := by
  let : MeasurableSpace (work →L[ℂ] work) := borel _
  let : BorelSpace (work →L[ℂ] work) := ⟨rfl⟩
  have hpos : MeasurableSet {point | (weight point).IsPositive} := by
    change MeasurableSet (weight ⁻¹' {op | op.IsPositive})
    simp_rw [← ContinuousLinearMap.nonneg_iff_isPositive]
    exact hm.measurable CStarAlgebra.isClosed_nonneg.measurableSet
  have hunit : MeasurableSet {point | IsUnit (weight point)} := hm.measurable Units.isOpen.measurableSet
  have hpencil := pairedPhysicalPencil_measurableSet_regular hm reference level
  simpa only [Set.ofPred_and,Set.inter_assoc] using hpos.inter (hunit.inter hpencil)

theorem physicalSingleCoordinate_pencil_regular {d K : ℕ} {support : Set (Ambient d)}
    (hs : MeasurableSet support) (axis : Fin d) (sign : Bool) (width : Fin d → ℝ)
    (hwidth : ∀ coord,0<width coord) {lower upper : ℝ} (hlo : width axis<lower)
    (hband : ∀ ξ∈support, lower≤primaryLabelSign sign*ξ axis ∧ primaryLabelSign sign*ξ axis≤upper)
    (E t R : ℝ) {threshold : ℝ} (ht : 0<threshold) (γ : ℝ) (hγ : |γ| * (1+4/threshold)≤1/2)
    (retained : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
    {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (reference : work →L[ℂ] work) (href : IsSelfAdjoint reference) {level : ℝ} (hl : 0<level) :
    let U := physicalShiftSection V E t R threshold γ retained M width
    ∀ᵐ point ∂pairedCoordinateIndependentLaw width, (U point).IsPositive ∧ IsUnit (U point) ∧
      IsUnit (pairedPhysicalPencil reference level (U point)) := by
  intro U
  let model := physicalSingleAxisModel axis
  let embed := selectedDirectionIsometry model
  let frozenLaw := pairedFrozenCoordinateLaw model width
  let φ := pairedCoordinateProductDensity (width ∘ model)
  let regular := {point | (U point).IsPositive ∧ IsUnit (U point) ∧
    IsUnit (pairedPhysicalPencil reference level (U point))}
  let w := width axis
  let gain := w*primaryLabelSign sign
  let direction := physicalSingleCoordinateDirection axis sign w
  let vertical := directionalStripHeight direction (w*(upper+w))/2
  let interval := Icc (-(3/4):ℝ) (3/4)
  have hw : 0<w := hwidth axis
  have hg : |gain|=w := by dsimp only [gain]; cases sign <;> simp [primaryLabelSign,abs_of_pos hw]
  have hgne : gain≠0 := abs_pos.mp (hg ▸ hw)
  have hvertical : 0<vertical := half_pos (directionalStripHeight_pos direction _)
  have hrate : 0<directionalSectorRate t (w*(lower-w)) := directionalSectorRate_pos t (mul_pos hw (sub_pos.mpr hlo))
  have hU : StronglyMeasurable U := physicalShiftSection_stronglyMeasurable V E t R threshold γ retained M width
    (fun coord => (hwidth coord).le)
  have hreg : MeasurableSet regular := measurableSet_coordinatePencilRegular U hU reference level
  let : IsProbabilityMeasure frozenLaw := pairedFrozenCoordinateLaw_isProbability model width hwidth
  change ∀ᵐ point ∂pairedCoordinateIndependentLaw width, point∈regular
  rw [← pairedShiftProbabilityLaw_eq_independent model width hwidth]
  apply ae_pairedShiftProbabilityLaw_of_frozen φ (pairedCoordinateProductDensity_contDiff _).continuous.measurable
    embed frozenLaw regular hreg
  filter_upwards [ae_pairedFrozenCoordinateLaw_admissible model width hwidth] with frozen hfrozen
  have hf : AdmissibleFrozenShift {axis} width frozen := by
    simpa only [show range model={axis} from physicalSingleAxisModel_range axis] using hfrozen
  obtain ⟨region,hregion,hrect,⟨path⟩⟩ :=
    physicalSingleCoordinate_holomorphic_path hs axis sign width hwidth hlo hband frozen hf E t R ht γ hγ retained hM
  have hreal (x : ℝ) (hx : x∈interval) : (x:ℂ)∈region :=
    hrect (Complex.mem_reProdIm.mpr (by
      simpa only [Complex.ofReal_re,Complex.ofReal_im] using
        (show x∈interval ∧ (0:ℝ)∈Icc 0 vertical from ⟨hx,le_rfl,hvertical.le⟩)))
  let singular := {x∈interval | ¬IsUnit (path.sectionPencil V reference level (x:ℂ))}
  have hfinite : singular.Finite :=
    path.sectionPencil_real_singularities_finite V hregion reference href hl hrate isCompact_Icc hreal
  have hfiniteActive := hfinite.image (fun x : ℝ => linePoint (gain*x))
  filter_upwards [hfiniteActive.countable.ae_notMem (volume : Measure (Ambient 1))] with active hnot hφ
  have hd : pairedCoordinateDensity w (active 0)≠0 := by
    simpa only [φ,pairedCoordinateProductDensity,Fin.prod_univ_one,Function.comp_apply,
      show model 0=axis from rfl] using hφ
  let x := active 0/gain
  have hxAbs : |x|<1/2 := by
    dsimp only [x]
    rw [abs_div,hg]
    exact (div_lt_iff₀ hw).2 (by linarith only [pairedCoordinateDensity_support hw hd])
  have hx : x∈interval := by
    have hb := abs_lt.mp hxAbs
    exact ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  have hline : linePoint (gain*x)=active := by
    have he : gain*x=active 0 := by dsimp only [x]; field_simp [hgne]
    rw [he,linePoint_coordinate]
  have hpencil : IsUnit (path.sectionPencil V reference level (x:ℂ)) := by
    by_contra hn
    exact hnot ⟨x,⟨hx,hn⟩,hline⟩
  have hshift : frozen+x • direction=frozen+embed active := by
    rw [← hline]
    change frozen+x • direction=frozen+selectedDirectionIsometry (physicalSingleAxisModel axis) (linePoint (gain*x))
    rw [selectedDirectionIsometry_physicalSingleAxisModel_linePoint]
    simp only [direction,physicalSingleCoordinateDirection,smul_smul,mul_comm x gain,gain]
  have hz := hreal x hx
  have hsection := path.sectionOperator_eq_physicalShift V E t R threshold γ retained M width frozen direction hz
  rw [hshift] at hsection
  have hdata := path.finite_pencil_real V reference href (0:work →L[ℂ] work) level hz (Complex.ofReal_im _)
  have hunit := hdata.1
  have hpos := hdata.2.1
  change IsUnit (path.sectionOperator V (x:ℂ)) at hunit
  change (path.sectionOperator V (x:ℂ)).IsPositive at hpos
  rw [hsection] at hunit hpos
  rw [SupportedDirectionalMultiplierPath.sectionPencil,hsection] at hpencil
  exact ⟨hpos,hunit,hpencil⟩

end HighDimPolya

end
end

/-! ## Physical Single Coordinate Count Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Filter Set
open scoped Classical Complex ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8800000

def physicalSingleCoordinateRectangleCost (B D height : ℝ) : ℝ :=
  (B+192*B*D/height^6)*(3/2)*height

theorem exists_physical_single_coordinate_count_average_bound :
    ∃ B D : ℝ, 0≤B ∧ 0≤D ∧
      ∀ {d K : ℕ} {support : Set (Ambient d)}
        (_hs : MeasurableSet support) (axis : Fin d) (sign : Bool) (width : Fin d → ℝ)
        (_hwidth : ∀ coord,0<width coord) {lower upper : ℝ},
        width axis<lower →
        (∀ ξ∈support, lower≤primaryLabelSign sign*ξ axis ∧ primaryLabelSign sign*ξ axis≤upper) →
        ∀ (E t R : ℝ) {threshold : ℝ}, 0<threshold → ∀ γ : ℝ, |γ| * (1+4/threshold)≤1/2 →
        ∀ (retained : Fin K → Fin d) {M : ℕ}, 2≤M →
        ∀ {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work]
          [CompleteSpace work] [FiniteDimensional ℂ work]
          (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
          (reference : work →L[ℂ] work) (href : IsSelfAdjoint reference)
          (changeOp : work →L[ℂ] work) (hchange : IsSelfAdjoint changeOp) (inclusive : Bool)
          {level : ℝ}, 0<level →
          let law := pairedCoordinateIndependentLaw width
          let w := width axis
          let direction := physicalSingleCoordinateDirection axis sign w
          let height := directionalStripHeight direction (w*(upper+w))/2
          let rate := directionalSectorRate t (w*(lower-w))
          let weight := physicalShiftSection V E t R threshold γ retained M width
          let hweight := physicalShiftSection_isSelfAdjoint V E t R threshold γ retained M width
          let loss := fun point => pairedFinitePencilAbsDifference inclusive (reference+changeOp) reference
            (href.add hchange) href level (weight point) (hweight point)
          Integrable loss law ∧ (∫ point, loss point ∂law) ≤
            (4*(extendedTraceNorm changeOp).toReal/(level*rate))*physicalSingleCoordinateRectangleCost B D height := by
  let φ := pairedCoordinateDensity 1
  have hφ : ContDiff ℝ ∞ φ := pairedCoordinateDensity_contDiff 1
  have hφc : HasCompactSupport φ := pairedCoordinateDensity_compactSupport (by norm_num : (0:ℝ)<1)
  have hφsupp : tsupport φ ⊆ {x : ℝ | |x|≤1/2} :=
    closure_minimal (fun x hx => (pairedCoordinateDensity_support (by norm_num : (0:ℝ)<1) hx).le)
      (isClosed_le continuous_abs continuous_const)
  obtain ⟨B,hB,hBd⟩ := density_derivatives_bounded hφ hφc
  obtain ⟨D,hD,hDd⟩ := densityVerticalBump_derivative_bounded
  refine ⟨B,D,hB,hD,?_⟩
  intro d K support hs axis sign width hwidth lower upper hlo hband E t R threshold ht γ hγ
    retained M hM work _ _ _ _ V reference href changeOp hchange inclusive level hl law w direction height rate U hUself loss
  let : IsProbabilityMeasure law := pairedCoordinateIndependentLaw_isProbability width hwidth
  let model := physicalSingleAxisModel axis
  let frozenLaw := pairedFrozenCoordinateLaw model width
  let : IsProbabilityMeasure frozenLaw := pairedFrozenCoordinateLaw_isProbability model width hwidth
  let interval := Icc (-(3/4):ℝ) (3/4)
  let column := pairedHermitianColumn changeOp hchange
  let basis := (stdOrthonormalBasis ℂ work).toHilbertBasis
  let Z := fun point => pairedPhysicalZ reference column level (U point)
  let F := fun point => finiteOperatorTraceCLM (pairedDampedResponse 1 2 (Z point))
  let rectangle := physicalSingleCoordinateRectangleCost B D height
  let cost := (2*(hilbertSchmidtEnergy column basis).toReal/(level*rate))*rectangle
  have hheight : 0<height := half_pos (directionalStripHeight_pos direction _)
  have hheight' : height≤1 := by
    change directionalStripHeight direction (w*(upper+w))/2≤1
    unfold directionalStripHeight
    have hb : min (1/(‖direction‖+1)) (Real.pi/(48*(|w*(upper+w)|+1))) ≤ 1 :=
      (min_le_left _ _).trans (div_le_self zero_le_one (by linarith only [norm_nonneg direction]))
    linarith only [hb]
  have hrate : 0<rate := directionalSectorRate_pos t (mul_pos (hwidth axis) (sub_pos.mpr hlo))
  have hrectangle : 0≤rectangle := by dsimp only [rectangle,physicalSingleCoordinateRectangleCost]; positivity
  have hU : StronglyMeasurable U := physicalShiftSection_stronglyMeasurable V E t R threshold γ retained M width
    (fun coord => (hwidth coord).le)
  have hZ (point : Ambient d) : IsSelfAdjoint (Z point) :=
    pairedPhysicalZ_isSelfAdjoint reference (U point) href (hUself point) column level
  have hF : Measurable F := (finiteOperatorTraceCLM.continuous.comp_stronglyMeasurable
    (pairedDampedResponse_stronglyMeasurable (pairedPhysicalZ_stronglyMeasurable hU reference column level) 1 2)).measurable
  have hFbound (point : Ambient d) : ‖F point‖ ≤ (Module.finrank ℂ work:ℝ)*2 :=
    (finiteOperatorTrace_norm_le_dim_mul _).trans (mul_le_mul_of_nonneg_left
      (pairedPhysicalZ_response_norm_le reference (U point) href (hUself point) column level true (by norm_num))
      (Nat.cast_nonneg _))
  have hFint : Integrable F law :=
    (integrable_const ((Module.finrank ℂ work:ℝ)*2)).mono' hF.aestronglyMeasurable (Eventually.of_forall hFbound)
  have hfrozen (frozen : Ambient d) (hf : AdmissibleFrozenShift {axis} width frozen) :
      ‖∫ x,φ x • F (frozen+x • direction)‖≤cost := by
    obtain ⟨region,hregion,hrect,⟨path⟩⟩ :=
      physicalSingleCoordinate_holomorphic_path hs axis sign width hwidth hlo hband frozen hf E t R ht γ hγ retained hM
    have hleft : (-(3/4):ℝ)∉tsupport φ := fun hm => by have hn := hφsupp hm; norm_num at hn
    have hright : (3/4:ℝ)∉tsupport φ := fun hm => by have hn := hφsupp hm; norm_num at hn
    have hlim := (path.sectionY_trace_average_bound hregion V reference href column basis hl hrate
      (by norm_num : (0:ℝ)≤2) hφ hB hD hBd hDd (by norm_num) hheight hheight' hleft hright hrect).2
    have he : (∫ x in interval,φ x • F (frozen+x • direction)) =
        ∫ x in interval,(φ x:ℂ)*LinearMap.trace ℂ work (path.sectionY V reference column level 2 (x:ℂ)).toLinearMap := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hz : (x:ℂ)∈region := hrect (Complex.mem_reProdIm.mpr (by
        simpa only [Complex.ofReal_re,Complex.ofReal_im] using
          (show x∈interval ∧ (0:ℝ)∈Icc 0 height from ⟨hx,le_rfl,hheight.le⟩)))
      have hY := path.sectionY_eq_physicalShift V reference column E t R threshold γ retained M width frozen
        direction level 2 hz
      change φ x • F (frozen+x • direction) =
        (φ x:ℂ)*LinearMap.trace ℂ work (path.sectionY V reference column level 2 (x:ℂ)).toLinearMap
      rw [hY]
      simp only [F,Z,U,primaryLabelSign,ite_true,Complex.real_smul,finiteOperatorTraceCLM_apply]
    have hc : ∫ x in interval,φ x • F (frozen+x • direction) =
        ∫ x,φ x • F (frozen+x • direction) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hout
      have hzero : φ x=0 := by
        by_contra hne
        have hnear : |x|≤1/2 := hφsupp (subset_tsupport φ hne)
        have hh := abs_le.mp hnear
        exact hout ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
      rw [hzero,zero_smul]
    rw [← hc,he]
    simpa only [cost,rectangle,physicalSingleCoordinateRectangleCost,show (3/4:ℝ)-(-(3/4))=3/2 by norm_num,
      mul_assoc] using hlim
  have hbound : ‖∫ point,F point ∂law‖≤cost := by
    rw [show law=pairedCoordinateIndependentLaw width from rfl,
      integral_pairedCoordinateIndependentLaw_single_axis axis sign width hwidth F hFint]
    have he : ∀ᵐ frozen ∂frozenLaw, ‖∫ x,φ x • F (frozen+x • direction)‖≤cost := by
      filter_upwards [ae_pairedFrozenCoordinateLaw_admissible model width hwidth] with frozen hf
      exact hfrozen frozen (by simpa only [show range model={axis} from physicalSingleAxisModel_range axis] using hf)
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const he
  let value := fun point => (finiteOperatorTraceCLM (pairedRealFilter 2 (Z point))).re
  have he : value=fun point => -(F point).im := funext fun point =>
    pairedRealFilter_trace_re_eq_neg_im (by norm_num) (Z point) (hZ point)
  have hvalue : Integrable value law := he ▸ hFint.im.neg
  have hvalueBound : (∫ point,value point ∂law)≤cost := by
    have hm : (∫ point,(F point).im ∂law)=(∫ point,F point ∂law).im := integral_im (𝕜 := ℂ) hFint
    rw [he,integral_neg,hm]
    exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans hbound)
  have hregular := physicalSingleCoordinate_pencil_regular hs axis sign width hwidth hlo hband
    E t R ht γ hγ retained hM V reference href hl
  have hcount := integral_abs_pairedFinitePencilCount_le_single_filter law inclusive U hU hUself
    reference changeOp href hchange level hregular hvalue
  refine ⟨hcount.1,hcount.2.trans ?_⟩
  calc
    _ ≤ 2*cost := mul_le_mul_of_nonneg_left hvalueBound (by norm_num)
    _ = (4*(hilbertSchmidtEnergy column basis).toReal/(level*rate))*rectangle := by dsimp only [cost]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pairedHermitianColumn_energy_le_traceNorm changeOp hchange basis) (by norm_num))
      (mul_nonneg hl.le hrate.le)) hrectangle

end HighDimPolya

end
end

/-! ## Primary YCoordinate Count Cost -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

private theorem singleCoordinate_height_bounds {d : ℕ} (axis : Fin d) (sign : Bool) {w upper : ℝ}
    (hw : 0<w) (hsmall : w≤1) (hu : 0≤upper) :
    let base := min (1/2:ℝ) (Real.pi/48)
    let vertical := directionalStripHeight (physicalSingleCoordinateDirection axis sign w) (w*(upper+w))/2
    (base/2)/(upper+2) ≤ vertical ∧ vertical≤1 := by
  intro base vertical
  have hbase : 0≤base := le_min (by norm_num) (by positivity)
  have htotal : w*(upper+w)+1≤upper+2 := by
    have h := mul_le_mul_of_nonneg_right hsmall (add_nonneg hu hw.le)
    linarith only [h,hsmall]
  have hfirst : base/(upper+2)≤1/(w+1) := by
    apply (div_le_div_of_nonneg_right (show base≤1 from (min_le_left _ _).trans (by norm_num))
      (show 0≤upper+2 by positivity)).trans
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hsmall,hu])
  have hsecond : base/(upper+2)≤Real.pi/(48*(w*(upper+w)+1)) := by
    calc
      _ ≤ (Real.pi/48)/(upper+2) :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (Real.pi/48)/(w*(upper+w)+1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) htotal
      _ = _ := by rw [div_div]
  have he : vertical = min (1/(w+1)) (Real.pi/(48*(w*(upper+w)+1)))/2 := by
    dsimp only [vertical,directionalStripHeight]
    rw [norm_physicalSingleCoordinateDirection axis sign hw.le,abs_of_nonneg (by positivity)]
  rw [he]
  constructor
  · rw [div_right_comm base]
    exact div_le_div_of_nonneg_right (le_min hfirst hsecond) (by norm_num)
  · have h := (min_le_left (1/(w+1)) (Real.pi/(48*(w*(upper+w)+1)))).trans
      (div_le_self zero_le_one (by linarith only [hw]) : 1/(w+1)≤1)
    linarith only [h]

theorem exists_primaryCoordinate_rectangleCost_invWidth_bound (t : ℝ) {B D : ℝ} (hB : 0≤B) (hD : 0≤D) :
    ∃ C ≥ 0, ∀ {d : ℕ} (axis : Fin d) (sign : Bool) (bandIndex : ℕ) (w : ℝ),
      0<w → w≤1/1000 →
      let height := directionalStripHeight (physicalSingleCoordinateDirection axis sign w) (w*((bandIndex:ℝ)+2+w))/2
      let rate := directionalSectorRate t (w*((bandIndex:ℝ)+1/20-w))
      physicalSingleCoordinateRectangleCost B D height/rate≤C*(1+(bandIndex:ℝ))^6/w := by
  let inscribed := min (1/2:ℝ) (Real.pi/48)/2
  let slope := directionalSectorRate t (1/25)
  let stripCost := (B+192*B*D*(4/inscribed)^6)*(3/2)
  have hinscribed : 0 < inscribed := half_pos (lt_min (by norm_num) (by positivity))
  have hslope : 0 < slope := directionalSectorRate_pos t (by norm_num)
  have hstripCost : 0 ≤ stripCost := by dsimp only [stripCost]; positivity
  refine ⟨stripCost/slope,by positivity,?_⟩
  intro d axis sign bandIndex w hw hsmall height rate
  let size := 1+(bandIndex:ℝ)
  have hsize1 : 1 ≤ size := by
    dsimp only [size]
    linarith only [Nat.cast_nonneg (α := ℝ) bandIndex]
  have hsize : 0 ≤ size := zero_le_one.trans hsize1
  have hw1 : w≤1 := hsmall.trans (by norm_num)
  have hheight : 0<height := half_pos (directionalStripHeight_pos _ _)
  obtain ⟨hheightLower,hheightUpper⟩ :=
    singleCoordinate_height_bounds axis sign hw hw1 (show 0≤(bandIndex:ℝ)+2 by positivity)
  change inscribed/((bandIndex:ℝ)+2+2)≤height at hheightLower
  have hheightInv : 1/height≤(4/inscribed)*size := by
    calc
      _ ≤ 1/(inscribed/((bandIndex:ℝ)+2+2)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hheightLower
      _ = ((bandIndex:ℝ)+2+2)/inscribed := by rw [one_div_div]
      _ ≤ (4*size)/inscribed := div_le_div_of_nonneg_right
        (by dsimp only [size]; linarith [Nat.cast_nonneg (α := ℝ) bandIndex])
        hinscribed.le
      _ = _ := by ring
  have hsizePow : 1 ≤ size^6 := by simpa using pow_le_pow_left₀ zero_le_one hsize1 6
  have hjet : B+192*B*D/height^6 ≤ (B+192*B*D*(4/inscribed)^6)*size^6 := by
    calc
      _ = B*1 + (192*B*D)*(1/height)^6 := by rw [div_pow (1:ℝ) height 6,one_pow,mul_one,mul_one_div]
      _ ≤ B*size^6 + (192*B*D)*((4/inscribed)*size)^6 :=
        add_le_add (mul_le_mul_of_nonneg_left hsizePow hB)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hheightInv 6) (by positivity))
      _ = _ := by ring
  have hrectangle : physicalSingleCoordinateRectangleCost B D height ≤ stripCost*size^6 := by
    unfold physicalSingleCoordinateRectangleCost
    calc
      _ ≤ (B+192*B*D/height^6)*(3/2) := mul_le_of_le_one_right (by positivity) hheightUpper
      _ ≤ ((B+192*B*D*(4/inscribed)^6)*size^6)*(3/2) :=
        mul_le_mul_of_nonneg_right hjet (by norm_num)
      _ = _ := by dsimp only [stripCost]; ring
  have hgap : (1/25:ℝ)≤(bandIndex:ℝ)+1/20-w := by
    linarith only [Nat.cast_nonneg (α := ℝ) bandIndex,hsmall]
  have hrateLower : slope*w≤rate := by
    change directionalSectorRate t (1/25)*w≤directionalSectorRate t (w*((bandIndex:ℝ)+1/20-w))
    unfold directionalSectorRate
    rw [show profileSlope t*(1/25)/(72*(Real.exp 8)^2)*w =
      profileSlope t*(w*(1/25))/(72*(Real.exp 8)^2) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap hw.le) (profileSlope_pos t).le) (by positivity)
  have hrate : 0<rate := (mul_pos hslope hw).trans_le hrateLower
  calc
    _ = physicalSingleCoordinateRectangleCost B D height*(1/rate) := by rw [mul_one_div]
    _ ≤ (stripCost*size^6)*(1/(slope*w)) :=
      mul_le_mul hrectangle (div_le_div_of_nonneg_left zero_le_one (mul_pos hslope hw) hrateLower)
        (by positivity) (mul_nonneg hstripCost (pow_nonneg hsize _))
    _ = _ := by
      change (stripCost*size^6)*(1/(slope*w)) = stripCost/slope*size^6/w
      ring

theorem exists_primaryY_rectangleCost_polynomial_bound (t : ℝ) {B D : ℝ} (hB : 0≤B) (hD : 0≤D) :
    ∃ C ≥ 0, ∀ {d : ℕ} (axis : Fin d) (sign : Bool) (rowIndex bandIndex : ℕ) (w : ℝ),
      sourceYShiftWidth rowIndex≤w → w≤1/1000 →
      let height := directionalStripHeight (physicalSingleCoordinateDirection axis sign w) (w*((bandIndex:ℝ)+2+w))/2
      let rate := directionalSectorRate t (w*((bandIndex:ℝ)+1/20-w))
      physicalSingleCoordinateRectangleCost B D height/rate≤C*(1+(rowIndex:ℝ)+bandIndex)^8 := by
  obtain ⟨base,hbase,hbound⟩ := exists_primaryCoordinate_rectangleCost_invWidth_bound t hB hD
  refine ⟨base*4000,by positivity,?_⟩
  intro d axis sign rowIndex bandIndex w hwidth hsmall height rate
  let size := 1+(rowIndex:ℝ)+bandIndex
  have hsize : 0 ≤ size := by dsimp only [size]; positivity
  have hw := (sourceYShiftWidth_pos rowIndex).trans_le hwidth
  have hwInv : 1/w≤4000*size^2 := by
    calc
      _ ≤ 1/sourceYShiftWidth rowIndex := div_le_div_of_nonneg_left zero_le_one
        (sourceYShiftWidth_pos rowIndex) hwidth
      _ = 1000*((rowIndex:ℝ)+2)^2 := by unfold sourceYShiftWidth; rw [one_div_div]; ring
      _ ≤ 1000*(2*size)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (by dsimp only [size]; linarith [Nat.cast_nonneg (α := ℝ) rowIndex,Nat.cast_nonneg (α := ℝ) bandIndex]) 2)
        (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ base*(1+(bandIndex:ℝ))^6/w := hbound axis sign bandIndex w hw hsmall
    _ = (base*(1+(bandIndex:ℝ))^6)*(1/w) := by rw [mul_one_div]
    _ ≤ (base*size^6)*(4000*size^2) := by
      apply mul_le_mul _ hwInv (by positivity) (mul_nonneg hbase (pow_nonneg hsize _))
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by dsimp only [size]; linarith [Nat.cast_nonneg (α := ℝ) rowIndex]) 6) hbase
    _ = _ := by
      change (base*size^6)*(4000*size^2) = base*4000*size^8
      ring

theorem primaryGraftedRegular_signedBand {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hr : ρ≤1/200) (retained : Fin K → Fin d) (masks : List (SourceCellMask K))
    (leaf : PrimaryGraftedLeaf coords count J₂ ρ hρ retained masks) (label : PrimaryGlobalLabel)
    (hcode : primaryGlobalLeafCode coords count ρ hρ 0 leaf.1=some label) (hn : label.2.1<count) :
    ∃ (pre : List (Fin d)) (axis : Fin d) (suffix : List (Fin d)),
      coords=pre++axis::suffix ∧ label.1.1=pre.length ∧
      ∀ ξ∈primaryGraftedOutputSupport coords count J₂ ρ hρ retained masks leaf,
        (label.2.1:ℝ)+1/20≤primaryLabelSign label.1.2*ξ axis ∧
          primaryLabelSign label.1.2*ξ axis≤(label.2.1:ℝ)+2 := by
  obtain ⟨pre,axis,suffix,hshape,hindex,hgeo⟩ :=
    primaryGlobalRegular_signedBand coords count ρ hρ hr leaf.1 label hcode hn
  refine ⟨pre,axis,suffix,hshape,hindex,?_⟩
  intro ξ hξ
  let T := primaryGlobalFlatTree coords count ρ hρ
  let G := primaryCellGraft coords count J₂ ρ hρ retained masks
  change (T.bind G).fromOne.program.evaluate.output ξ (T.graftOutputEquiv G leaf)≠0 at hξ
  rw [T.graftOutputEquiv_weight G leaf.1 leaf.2] at hξ
  exact hgeo ξ (mul_ne_zero_iff.mp hξ).1

theorem exists_primaryGrafted_regular_y_count_average (t : ℝ) :
    ∃ C ≥ 0, ∀ {d K : ℕ} (coords : List (Fin d)) (_ : coords.Nodup) (count J₂ : ℕ) (ρ : ℝ)
      (hρ : 0<ρ) (_ : ρ≤1/200) (retained : Fin K → Fin d) (masks : List (SourceCellMask K))
      (leaf : PrimaryGraftedLeaf coords count J₂ ρ hρ retained masks) (label : PrimaryGlobalLabel)
      (_ : primaryGlobalLeafCode coords count ρ hρ 0 leaf.1=some label) (_ : label.2.1<count)
      (_ : ∀ (pre suffix : List (Fin d)) (axis : Fin d), coords=pre++axis::suffix →
         label.1.1=pre.length → axis∉range retained)
      (az : ℝ), 0<az →
      let support := primaryGraftedOutputSupport coords count J₂ ρ hρ retained masks leaf
      let width := primaryPairedManuscriptWidths coords retained az
      ∀ (E R : ℝ) {threshold : ℝ}, 0<threshold → ∀ γ : ℝ, |γ| * (1+4/threshold)≤1/2 →
        ∀ {M : ℕ}, 2≤M →
        ∀ {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work]
          [CompleteSpace work] [FiniteDimensional ℂ work]
          (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
          (reference : work →L[ℂ] work) (href : IsSelfAdjoint reference)
          (changeOp : work →L[ℂ] work) (hchange : IsSelfAdjoint changeOp) (inclusive : Bool)
          {level : ℝ}, 0<level →
          let law := pairedCoordinateIndependentLaw width
          let weight := physicalShiftSection V E t R threshold γ retained M width
          let hweight := physicalShiftSection_isSelfAdjoint V E t R threshold γ retained M width
          let loss := fun point => pairedFinitePencilAbsDifference inclusive (reference+changeOp) reference
            (href.add hchange) href level (weight point) (hweight point)
          Integrable loss law ∧
            (∫ point,loss point ∂law) ≤ C*(1+(label.1.1:ℝ)+label.2.1)^8*(extendedTraceNorm changeOp).toReal/level := by
  obtain ⟨B,D,hB,hD,hbound⟩ := exists_physical_single_coordinate_count_average_bound
  obtain ⟨P,hP,hpolynomial⟩ := exists_primaryY_rectangleCost_polynomial_bound t hB hD
  refine ⟨4*P,by positivity,?_⟩
  intro d K coords hnd count J₂ ρ hρ hρsmall retained masks leaf label hcode hn hy az haz support width
    E R threshold ht γ hγ M hM work _ _ _ _ V reference href changeOp hchange inclusive level hl law weight hweight loss
  obtain ⟨pre,axis,suffix,hshape,hindex,hband⟩ :=
    primaryGraftedRegular_signedBand coords count J₂ ρ hρ hρsmall retained masks leaf label hcode hn
  have hw (coord : Fin d) : 0<width coord := primaryPairedManuscriptWidths_pos coords retained (az := az) haz coord
  obtain ⟨hwidthLower,hwidthUpper⟩ :=
    primaryCoordinate_yWidth_bounds coords pre suffix axis hshape hnd retained (hy pre suffix axis hshape hindex) az
  have hlo : width axis < (label.2.1:ℝ)+1/20 := by
    linarith only [hwidthUpper,Nat.cast_nonneg (α := ℝ) label.2.1]
  have hs := primaryGraftedOutputSupport_measurable coords count J₂ ρ hρ retained masks leaf
  let height := directionalStripHeight (physicalSingleCoordinateDirection axis label.1.2 (width axis))
    (width axis*((label.2.1:ℝ)+2+width axis))/2
  let rate := directionalSectorRate t (width axis*((label.2.1:ℝ)+1/20-width axis))
  have hp := hpolynomial axis label.1.2 label.1.1 label.2.1 (width axis)
    (by rw [hindex]; exact hwidthLower) hwidthUpper
  obtain ⟨hi,havg⟩ := hbound hs axis label.1.2 width hw hlo hband E t R ht γ hγ retained hM
    V reference href changeOp hchange inclusive hl
  refine ⟨hi,havg.trans ?_⟩
  calc
    _ = (4*(extendedTraceNorm changeOp).toReal/level) *
        (physicalSingleCoordinateRectangleCost B D height/rate) := by
      change (4*(extendedTraceNorm changeOp).toReal/(level*rate))*physicalSingleCoordinateRectangleCost B D height = _
      ring
    _ ≤ (4*(extendedTraceNorm changeOp).toReal/level)*(P*(1+(label.1.1:ℝ)+label.2.1)^8) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

end HighDimPolya

end
end
