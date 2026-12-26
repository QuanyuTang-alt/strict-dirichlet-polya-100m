/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Inertia
import Mathlib.Tactic

/-! # Averaging along active directions -/

/-! ## Paired Coordinate Density -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Metric
open scoped ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

def pairedCoordinateBaseBump : ContDiffBump (0:ℝ) :=
  ⟨1/4,1/2,by norm_num,by norm_num⟩

def pairedCoordinateDensity (width x : ℝ) : ℝ :=
  pairedCoordinateBaseBump.normed volume (x/width)/width

theorem pairedCoordinateDensity_even (width x : ℝ) :
    pairedCoordinateDensity width (-x)=pairedCoordinateDensity width x := by
  simp only [pairedCoordinateDensity,neg_div,pairedCoordinateBaseBump.normed_neg]

theorem pairedCoordinateDensity_nonneg {width : ℝ} (hw : 0<width) (x : ℝ) :
    0≤pairedCoordinateDensity width x :=
  div_nonneg (pairedCoordinateBaseBump.nonneg_normed _) hw.le

theorem pairedCoordinateDensity_contDiff (width : ℝ) : ContDiff ℝ ∞ (pairedCoordinateDensity width) := by
  exact (pairedCoordinateBaseBump.contDiff_normed.comp (contDiff_id.div_const width)).div_const width

theorem pairedCoordinateDensity_support {width x : ℝ} (hw : 0<width)
    (hx : pairedCoordinateDensity width x≠0) : |x|<width/2 := by
  have hbase : x/width∈Function.support (pairedCoordinateBaseBump.normed volume) :=
    fun hz => hx (div_eq_zero_iff.mpr (Or.inl hz))
  rw [pairedCoordinateBaseBump.support_normed_eq,mem_ball_zero_iff,Real.norm_eq_abs,
    abs_div,abs_of_pos hw] at hbase
  change |x|/width<(1:ℝ)/2 at hbase
  have h := (div_lt_iff₀ hw).mp hbase
  linarith only [h]

theorem pairedCoordinateDensity_compactSupport {width : ℝ} (hw : 0<width) :
    HasCompactSupport (pairedCoordinateDensity width) := by
  apply (isCompact_closedBall (0:ℝ) (width/2)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall_zero_iff,Real.norm_eq_abs]
  exact (pairedCoordinateDensity_support hw hx).le

theorem integral_pairedCoordinateDensity {width : ℝ} (hw : 0<width) :
    (∫ x,pairedCoordinateDensity width x)=1 := by
  unfold pairedCoordinateDensity
  rw [integral_div,Measure.integral_comp_div,pairedCoordinateBaseBump.integral_normed,
    smul_eq_mul,mul_one,abs_of_pos hw,div_self hw.ne']

def pairedCoordinateLaw (width : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (pairedCoordinateDensity width x))

theorem pairedCoordinateLaw_isProbability {width : ℝ} (hw : 0<width) :
    IsProbabilityMeasure (pairedCoordinateLaw width) := by
  have hi := (pairedCoordinateDensity_contDiff width).continuous.integrable_of_hasCompactSupport (μ := volume)
    (pairedCoordinateDensity_compactSupport hw)
  refine ⟨?_⟩
  rw [pairedCoordinateLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (pairedCoordinateDensity_nonneg hw)),
    integral_pairedCoordinateDensity hw,ENNReal.ofReal_one]

theorem ae_pairedCoordinateLaw_abs_lt {width : ℝ} (hw : 0<width) :
    ∀ᵐ x ∂pairedCoordinateLaw width, |x|<width := by
  apply (ae_withDensity_iff (pairedCoordinateDensity_contDiff width).continuous.measurable.ennreal_ofReal).2
  filter_upwards with x hx
  have hne : pairedCoordinateDensity width x≠0 := fun h => hx (by rw [h,ENNReal.ofReal_zero])
  exact (pairedCoordinateDensity_support hw hne).trans (by linarith only [hw])

section Product
variable {ι : Type*} [Fintype ι]

def pairedCoordinateProductDensity (width : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i,pairedCoordinateDensity (width i) (x i)

theorem pairedCoordinateProductDensity_nonneg (width : ι → ℝ) (hw : ∀ i,0<width i) (x : EuclideanSpace ℝ ι) :
    0≤pairedCoordinateProductDensity width x :=
  Finset.prod_nonneg fun i _ => pairedCoordinateDensity_nonneg (hw i) _

theorem pairedCoordinateProductDensity_contDiff (width : ι → ℝ) :
    ContDiff ℝ ∞ (pairedCoordinateProductDensity width) := by
  unfold pairedCoordinateProductDensity
  exact contDiff_prod fun i _ => (pairedCoordinateDensity_contDiff (width i)).comp
    (show ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ ι => x i) from
      (show EuclideanSpace ℝ ι →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff)

private theorem pairedCoordinateProductDensity_support (width : ι → ℝ) (hw : ∀ i,0<width i)
    {x : EuclideanSpace ℝ ι} (hx : x∈Function.support (pairedCoordinateProductDensity width)) (i : ι) :
    |x i|<width i/2 := by
  classical
  apply pairedCoordinateDensity_support (hw i)
  intro hz
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hz)

theorem pairedCoordinateProductDensity_tsupport (width : ι → ℝ) (hw : ∀ i,0<width i)
    {x : EuclideanSpace ℝ ι} (hx : x∈tsupport (pairedCoordinateProductDensity width)) (i : ι) :
    |x i|≤width i/2 := by
  have hs : Function.support (pairedCoordinateProductDensity width) ⊆
      {x : EuclideanSpace ℝ ι | |x i|≤width i/2} :=
    fun y hy => (pairedCoordinateProductDensity_support width hw hy i).le
  exact (closure_minimal hs (isClosed_le ((EuclideanSpace.proj i).continuous.abs) continuous_const)) hx

theorem pairedCoordinateProductDensity_compactSupport (width : ι → ℝ) (hw : ∀ i,0<width i) :
    HasCompactSupport (pairedCoordinateProductDensity width) := by
  let box := Set.pi univ (fun i => Icc (-(width i/2)) (width i/2))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  apply (hbox.image (PiLp.continuous_toLp 2 (fun _ : ι => ℝ))).of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  refine ⟨WithLp.ofLp x,?_ ,rfl⟩
  intro i _
  exact abs_le.mp (pairedCoordinateProductDensity_tsupport width hw hx i)

theorem integral_pairedCoordinateProductDensity (width : ι → ℝ) (hw : ∀ i,0<width i) :
    (∫ x,pairedCoordinateProductDensity width x)=1 := by
  rw [← (PiLp.volume_preserving_toLp ι).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  change (∫ x : ι → ℝ,∏ i,pairedCoordinateDensity (width i) (x i))=1
  rw [integral_fintype_prod_volume_eq_prod]
  simp only [integral_pairedCoordinateDensity (hw _),Finset.prod_const_one]

theorem pairedCoordinatePiLaw_eq_density (width : ι → ℝ) (hw : ∀ i,0<width i) :
    Measure.pi (fun i => pairedCoordinateLaw (width i)) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i,pairedCoordinateDensity (width i) (x i))) := by
  have : ∀ i, IsProbabilityMeasure (pairedCoordinateLaw (width i)) :=
    fun i => pairedCoordinateLaw_isProbability (hw i)
  let density := fun x : ι → ℝ => ∏ i,pairedCoordinateDensity (width i) (x i)
  have hint : Integrable density volume :=
    (PiLp.volume_preserving_toLp ι).integrable_comp_of_integrable
      ((pairedCoordinateProductDensity_contDiff width).continuous.integrable_of_hasCompactSupport
        (μ := volume) (pairedCoordinateProductDensity_compactSupport width hw))
  have hn (x : ι → ℝ) : 0≤density x :=
    Finset.prod_nonneg (fun i _ => pairedCoordinateDensity_nonneg (hw i) _)
  apply Measure.pi_eq
  intro s hs
  have hbox : MeasurableSet (Set.pi univ s) := MeasurableSet.univ_pi hs
  have hv : (volume : Measure (ι → ℝ)).restrict (Set.pi univ s) =
      Measure.pi (fun i => (volume : Measure ℝ).restrict (s i)) :=
    Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) s
  change ((volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (density x))) (Set.pi univ s)=_
  rw [withDensity_apply _ hbox,← ofReal_integral_eq_lintegral_ofReal (hint.mono_measure Measure.restrict_le_self)
    (Filter.Eventually.of_forall hn),hv]
  have he : (∫ x,density x ∂Measure.pi (fun i => (volume : Measure ℝ).restrict (s i))) =
      ∏ i,∫ y in s i,pairedCoordinateDensity (width i) y :=
    integral_fintype_prod_eq_prod (fun i => pairedCoordinateDensity (width i))
  rw [he,ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg (pairedCoordinateDensity_nonneg (hw i)))]
  apply Finset.prod_congr rfl
  intro i _
  have hi : Integrable (pairedCoordinateDensity (width i)) volume :=
    (pairedCoordinateDensity_contDiff _).continuous.integrable_of_hasCompactSupport
      (pairedCoordinateDensity_compactSupport (hw i))
  rw [pairedCoordinateLaw,withDensity_apply _ (hs i),ofReal_integral_eq_lintegral_ofReal
    (hi.mono_measure Measure.restrict_le_self) (Filter.Eventually.of_forall (pairedCoordinateDensity_nonneg (hw i)))]

def pairedCoordinateIndependentLaw (width : ι → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  (Measure.pi (fun i => pairedCoordinateLaw (width i))).map (WithLp.toLp 2)

theorem pairedCoordinateIndependentLaw_eq_density (width : ι → ℝ) (hw : ∀ i,0<width i) :
    pairedCoordinateIndependentLaw width =
      volume.withDensity (fun x => ENNReal.ofReal (pairedCoordinateProductDensity width x)) := by
  let T := MeasurableEquiv.toLp 2 (ι → ℝ)
  have hT : MeasurePreserving T volume volume := PiLp.volume_preserving_toLp ι
  unfold pairedCoordinateIndependentLaw
  rw [pairedCoordinatePiLaw_eq_density width hw]
  ext s hs
  change (Measure.map T (volume.withDensity (fun x =>
    ENNReal.ofReal (∏ i,pairedCoordinateDensity (width i) (x i))))) s = _
  rw [Measure.map_apply T.measurable hs,withDensity_apply _ (T.measurable hs),withDensity_apply _ hs]
  exact hT.setLIntegral_comp_preimage_emb T.measurableEmbedding
    (fun x => ENNReal.ofReal (pairedCoordinateProductDensity width x)) s

end Product
end HighDimPolya

end
end

/-! ## Paired Line Fubini -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section Fubini
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (center v : E) (hv : ‖v‖=1)
  {ε : ℝ} (hε : 0<ε) {φ : E → ℝ} (hφ : tsupport φ ⊆ ball center (ε/2))

include hε hφ

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem unit_line_density_eq_zero_of_offset_norm
    (y : (ℝ ∙ v)ᗮ) (hy : ε<‖y‖) (x : ℝ) :
    φ (center+(y:E)+x • v)=0 := by
  by_contra hn
  have hball := mem_ball_iff_norm.mp (hφ (subset_tsupport φ hn))
  have ho : ⟪(y:E),v⟫_ℝ=0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
  have hox : ⟪(y:E),x • v⟫_ℝ=0 := by rw [inner_smul_right,ho,mul_zero]
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (y:E) (x • v) hox
  rw [show center+(y:E)+x • v-center=(y:E)+x • v by abel] at hball
  change ε<‖(y:E)‖ at hy
  nlinarith [norm_nonneg ((y:E)+x • v),sq_nonneg ‖x • v‖]

include hv in
theorem integral_density_le_of_unitLine_bounds (F : E → ℂ)
    (hF : Integrable (fun r => (φ r:ℂ)*F r) volume) {B : ℝ}
    (hslices : ∀ y : (ℝ ∙ v)ᗮ, ‖y‖≤ε →
      ‖∫ x in Icc (-ε) ε,
        (φ (center+(y:E)+x • v):ℂ)*F (center+(y:E)+x • v)‖≤B) :
    ‖∫ r,(φ r:ℂ)*F r‖ ≤ B * volume.real (closedBall (0 : (ℝ ∙ v)ᗮ) ε) := by
  let G : E → ℂ := fun r => (φ r:ℂ)*F r
  let Q := fun y : (ℝ ∙ v)ᗮ => ∫ x in Icc (-ε) ε,G (center+(y:E)+x • v)
  let C := closedBall (0 : (ℝ ∙ v)ᗮ) ε
  change ‖∫ r,G r‖≤B*volume.real C
  have hI (y : (ℝ ∙ v)ᗮ) : Q y=∫ x : ℝ,G (center+(y:E)+x • v) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hzero : φ (center+(y:E)+x • v)=0 := by
      by_contra hn
      have hh := unit_line_tsupport_subset_of_ball φ center v hv y hφ
        (subset_tsupport _ hn)
      exact hx ⟨by linarith only [hh.1,hε],by linarith only [hh.2,hε]⟩
    simp [G,hzero]
  have hC (y : (ℝ ∙ v)ᗮ) (hy : y∉C) : Q y=0 := by
    have hy' : ε<‖y‖ := lt_of_not_ge (fun h => hy (by simpa [C,mem_closedBall_zero_iff] using h))
    simp only [Q,G,unit_line_density_eq_zero_of_offset_norm center v hε hφ y hy',
      Complex.ofReal_zero,zero_mul,integral_zero]
  have he : (∫ r,G r) = ∫ y in C,Q y := by
    rw [← integral_add_left_eq_self G center,integral_unitLineCoordinates v hv _
      (hF.comp_add_left center),setIntegral_eq_integral_of_forall_compl_eq_zero hC]
    apply integral_congr_ae
    filter_upwards with y
    rw [hI]
    apply integral_congr_ae
    filter_upwards with x
    rw [add_comm (x • v) (y:E),← add_assoc]
  rw [he]
  let : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hb : ∀ᵐ y ∂volume.restrict C, ‖Q y‖≤B := by
    filter_upwards [ae_restrict_mem (isClosed_closedBall.measurableSet : MeasurableSet C)] with y hy
    exact hslices y (mem_closedBall_zero_iff.mp hy)
  simpa only [Measure.real,Measure.restrict_apply_univ] using norm_integral_le_of_norm_le_const hb

omit hε hφ in
include hv in
theorem ae_of_unitLine_slices (s : Set E) (hs : MeasurableSet s)
    (hfib : ∀ y : (ℝ ∙ v)ᗮ, ∀ᵐ x : ℝ ∂volume, center+(y:E)+x • v∈s) :
    ∀ᵐ r ∂volume, r∈s := by
  let P := fun p : ℝ × (ℝ ∙ v)ᗮ => center+unitLineCoordinates v hv p
  have hp : MeasurePreserving P volume volume := (measurePreserving_add_left volume center).comp
    (unitLineCoordinates_measurePreserving v hv)
  have hpre : MeasurableSet (P ⁻¹' s) := hp.measurable hs
  rw [← hp.map_eq]
  refine (ae_map_iff (μ := (volume : Measure (ℝ × (ℝ ∙ v)ᗮ))) (f := P)
    (p := fun r : E => r∈s) hp.measurable.aemeasurable hs).2 ?_
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (p := fun q => P q∈s) hpre).2
  apply (Measure.ae_ae_comm (p := fun x y => P (x,y)∈s) hpre).2
  filter_upwards with y
  filter_upwards [hfib y] with x hx
  simpa only [P,unitLineCoordinates_apply,add_comm (x • v) (y:E),← add_assoc] using hx

end Fubini
end HighDimPolya

end
end

/-! ## Paired Physical Local Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal InnerProductSpace Complex
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

theorem paired_physical_trace_local_average {d K : ℕ} {left right : Set (Ambient d)}
    {sl sr : Bool} {X H₁ H₂ G₁ G₂ ι₁ ι₂ : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ X]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁] [FiniteDimensional ℂ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂] [FiniteDimensional ℂ G₂]
    (V₁ : H₁ →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict left))
    (V₂ : H₂ →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict right))
    (S₁ : H₁ →L[ℂ] H₁) (hS₁ : IsSelfAdjoint S₁) (L₁ : G₁ →L[ℂ] H₁) (b₁ : HilbertBasis ι₁ ℂ G₁)
    (S₂ : H₂ →L[ℂ] H₂) (hS₂ : IsSelfAdjoint S₂) (L₂ : G₂ →L[ℂ] H₂) (b₂ : HilbertBasis ι₂ ℂ G₂)
    (J : G₂ →L[ℂ] G₁) (E t R threshold γ : ℝ) (e : Fin K → Fin d)
    (M : ℕ) (width : Fin d → ℝ) (hwidth : ∀ k,0≤width k)
    (frozen : Ambient d) (embed : X →ₗᵢ[ℝ] Ambient d)
    (center v : X) (hv : ‖v‖=1) {ε u₀ rate₁ rate₂ l a : ℝ}
    (hε : 0<ε) (hu₀ : 0<u₀) (hu₁ : u₀≤1) (hr₁ : 0<rate₁) (hr₂ : 0<rate₂)
    (hl : 0<l) (ha : 0≤a)
    (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ ball center (ε/2))
    {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hCb : ∀ (r : X) (k : ℕ), k≤6 → ∀ x : ℝ,
      |iteratedDeriv k (fun x : ℝ => φ (r+x • v)) x|≤C)
    (hDb : ∀ x, |deriv (densityVerticalBump : ℝ → ℝ) x|≤D)
    (hpatch : ∀ y : (ℝ ∙ v)ᗮ, ‖y‖≤ε →
      let r := frozen+embed (center+(y:X))
      let f := fun z ξ =>
        actualDirectionalNormalizedProfile E t R threshold γ e M width r ξ (embed v) z
      ∃ T : Set ℂ, IsOpen T ∧ Icc (-ε) ε ×ℂ Icc 0 u₀ ⊆ T ∧
        Nonempty (SupportedDirectionalMultiplierPath left f T sl rate₁) ∧
        Nonempty (SupportedDirectionalMultiplierPath right f T sr rate₂)) :
    let U₁ := fun x => physicalShiftSection V₁ E t R threshold γ e M width (frozen+embed x)
    let U₂ := fun x => physicalShiftSection V₂ E t R threshold γ e M width (frozen+embed x)
    let P := fun x => pairedDampedResponse (primaryLabelSign sl) a (pairedPhysicalZ S₁ L₁ l (U₁ x))
    let Q := fun x => pairedDampedResponse (primaryLabelSign sr) a (pairedPhysicalZ S₂ L₂ l (U₂ x))
    let F := fun x => pairedBlockTrace J (P x) (Q x)
    let cost := a^2*‖L₁‖^2*(hilbertSchmidtEnergy L₂ b₂).toReal*‖J‖^2/(l^2*rate₁*rate₂)
    Integrable (fun x => (φ x:ℂ)*F x) volume ∧
      ‖∫ x,(φ x:ℂ)*F x‖ ≤
        cost*(C+192*C*D/u₀^6)*(2*ε)*u₀*volume.real (closedBall (0 : (ℝ ∙ v)ᗮ) ε) ∧
      ∀ᵐ x ∂volume, φ x≠0 → IsUnit (pairedPhysicalPencil S₁ l (U₁ x)) ∧
        IsUnit (pairedPhysicalPencil S₂ l (U₂ x)) := by
  let U₁ := fun x => physicalShiftSection V₁ E t R threshold γ e M width (frozen+embed x)
  let U₂ := fun x => physicalShiftSection V₂ E t R threshold γ e M width (frozen+embed x)
  let P := fun x => pairedDampedResponse (primaryLabelSign sl) a (pairedPhysicalZ S₁ L₁ l (U₁ x))
  let Q := fun x => pairedDampedResponse (primaryLabelSign sr) a (pairedPhysicalZ S₂ L₂ l (U₂ x))
  let F := fun x => pairedBlockTrace J (P x) (Q x)
  let cost := a^2*‖L₁‖^2*(hilbertSchmidtEnergy L₂ b₂).toReal*‖J‖^2/(l^2*rate₁*rate₂)
  let bound := cost*(C+192*C*D/u₀^6)*(2*ε)*u₀
  have hm : Measurable (fun x => frozen+embed x) := (continuous_const.add embed.continuous).measurable
  have hU₁ : StronglyMeasurable U₁ :=
    (physicalShiftSection_stronglyMeasurable V₁ E t R threshold γ e M width hwidth).comp_measurable hm
  have hU₂ : StronglyMeasurable U₂ :=
    (physicalShiftSection_stronglyMeasurable V₂ E t R threshold γ e M width hwidth).comp_measurable hm
  have hP : StronglyMeasurable P :=
    pairedDampedResponse_stronglyMeasurable (pairedPhysicalZ_stronglyMeasurable hU₁ S₁ L₁ l) _ a
  have hQ : StronglyMeasurable Q :=
    pairedDampedResponse_stronglyMeasurable (pairedPhysicalZ_stronglyMeasurable hU₂ S₂ L₂ l) _ a
  let N := (Module.finrank ℂ G₁:ℝ)*4*‖J‖^2
  have hN (x : X) : ‖F x‖≤N := by
    have h₁ := physicalShiftSection_isSelfAdjoint V₁ E t R threshold γ e M width (frozen+embed x)
    have h₂ := physicalShiftSection_isSelfAdjoint V₂ E t R threshold γ e M width (frozen+embed x)
    exact pairedBlockTrace_norm_le_of_responses J (P x) (Q x)
      (pairedPhysicalZ_response_norm_le S₁ (U₁ x) hS₁ h₁ L₁ l sl ha)
      (pairedPhysicalZ_response_norm_le S₂ (U₂ x) hS₂ h₂ L₂ l sr ha)
  have hF : Integrable (fun x => (φ x:ℂ)*F x) volume := by
    have hi := ((hφ.continuous.integrable_of_hasCompactSupport (μ := volume) hc).norm).const_mul N
    apply hi.mono'
    · exact ((Complex.continuous_ofReal.measurable.comp hφ.continuous.measurable).mul
        (pairedBlockTrace_measurable J hP hQ)).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul,Complex.norm_real,mul_comm N]
      exact mul_le_mul_of_nonneg_left (hN x) (norm_nonneg _)
  have hslices (y : (ℝ ∙ v)ᗮ) (hy : ‖y‖≤ε) :
      (‖∫ x in Icc (-ε) ε,(φ (center+(y:X)+x • v):ℂ)*F (center+(y:X)+x • v)‖ ≤ bound) ∧
      ∀ᵐ x : ℝ ∂volume, x∈Icc (-ε) ε →
        IsUnit (pairedPhysicalPencil S₁ l (U₁ (center+(y:X)+x • v))) ∧
        IsUnit (pairedPhysicalPencil S₂ l (U₂ (center+(y:X)+x • v))) := by
    obtain ⟨T,hT,hrect,⟨p₁⟩,⟨p₂⟩⟩ := hpatch y hy
    let r := frozen+embed (center+(y:X))
    have hreal (x : ℝ) (hx : x∈Icc (-ε) ε) : (x:ℂ)∈T :=
      hrect (Complex.mem_reProdIm.mpr
        (by simpa only [Complex.ofReal_re,Complex.ofReal_im] using
          (show x∈Icc (-ε) ε ∧ (0:ℝ)∈Icc 0 u₀ from ⟨hx,le_rfl,hu₀.le⟩)))
    have hmove (x : ℝ) : r+x • embed v=frozen+embed (center+(y:X)+x • v) := by
      rw [embed.map_add,embed.map_smul]
      exact add_assoc _ _ _
    have hxx : -ε≤ε := by linarith only [hε]
    obtain ⟨hψ,hlft,hrgt⟩ := unit_line_fiber_data φ hφ center v hv y hε hsupp
    have hb := (paired_sectionY_product_trace_average_bound p₁ p₂ hT V₁ V₂ S₁ hS₁ L₁ b₁
      S₂ hS₂ L₂ b₂ J hl hr₁ hr₂ ha hψ hC hD (hCb (center+(y:X))) hDb
      hxx hu₀ hu₁ hlft hrgt hrect).2
    have he : (∫ x in Icc (-ε) ε,(φ (center+(y:X)+x • v):ℂ)*F (center+(y:X)+x • v)) =
        ∫ x in Icc (-ε) ε,(φ (center+(y:X)+x • v):ℂ)*
          pairedBlockTrace J (p₁.sectionY V₁ S₁ L₁ l a (x:ℂ)) (p₂.sectionY V₂ S₂ L₂ l a (x:ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      have he₁ := p₁.sectionY_eq_physicalShift V₁ S₁ L₁ E t R threshold γ e M width r (embed v) l a (hreal x hx)
      have he₂ := p₂.sectionY_eq_physicalShift V₂ S₂ L₂ E t R threshold γ e M width r (embed v) l a (hreal x hx)
      rw [hmove] at he₁ he₂
      exact (congrArg (fun z : ℂ => (φ (center+(y:X)+x • v):ℂ)*z)
        (congrArg₂ (pairedBlockTrace J) he₁ he₂)).symm
    refine ⟨?_,?_⟩
    · rw [he]
      simpa only [pairedBlockTrace,finiteOperatorTraceCLM_apply,bound,cost,
        show ε-(-ε)=2*ε by ring] using hb
    · filter_upwards [p₁.sectionPencil_real_ae_regular_on_compact V₁ hT S₁ hS₁ hl hr₁ isCompact_Icc hreal,
        p₂.sectionPencil_real_ae_regular_on_compact V₂ hT S₂ hS₂ hl hr₂ isCompact_Icc hreal] with x h₁ h₂ hx
      have he₁ := p₁.sectionOperator_eq_physicalShift V₁ E t R threshold γ e M width r (embed v) (hreal x hx)
      have he₂ := p₂.sectionOperator_eq_physicalShift V₂ E t R threshold γ e M width r (embed v) (hreal x hx)
      have hh₁ := h₁ hx
      have hh₂ := h₂ hx
      rw [SupportedDirectionalMultiplierPath.sectionPencil,he₁,hmove] at hh₁
      rw [SupportedDirectionalMultiplierPath.sectionPencil,he₂,hmove] at hh₂
      exact ⟨hh₁,hh₂⟩
  refine ⟨hF,integral_density_le_of_unitLine_bounds center v hv hε hsupp F hF
    (fun y hy => (hslices y hy).1),?_⟩
  let s₁ := {x | IsUnit (pairedPhysicalPencil S₁ l (U₁ x))}
  let s₂ := {x | IsUnit (pairedPhysicalPencil S₂ l (U₂ x))}
  let s := {x | φ x=0} ∪ (s₁∩s₂)
  have hs : MeasurableSet s := (hφ.continuous.measurable (measurableSet_singleton (0:ℝ))).union
    ((pairedPhysicalPencil_measurableSet_regular hU₁ S₁ l).inter
      (pairedPhysicalPencil_measurableSet_regular hU₂ S₂ l))
  have hae : ∀ᵐ x ∂volume, x∈s := ae_of_unitLine_slices center v hv s hs (by
    intro y
    by_cases hy : ‖y‖≤ε
    · filter_upwards [(hslices y hy).2] with x hx
      by_cases hz : φ (center+(y:X)+x • v)=0
      · exact Or.inl hz
      · have hb := unit_line_tsupport_subset_of_ball φ center v hv y hsupp (subset_tsupport _ hz)
        exact Or.inr (hx ⟨by linarith only [hb.1,hε],by linarith only [hb.2,hε]⟩)
    · filter_upwards with x
      exact Or.inl (unit_line_density_eq_zero_of_offset_norm center v hε hsupp y (lt_of_not_ge hy) x))
  filter_upwards [hae] with x hx hn
  exact hx.resolve_left hn

end HighDimPolya

end
end

/-! ## Active Pair Line Patch -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace Complex
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

theorem strictFrequencyShiftBox_of_active_clearance {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (active : Set (Fin d)) (embed : X →ₗᵢ[ℝ] Ambient d)
    (hembed : ∀ x k, k∉active → embed x k=0) (width : Fin d → ℝ) (center : X)
    {δ : ℝ} (hclear : ∀ k∈active, |embed center k|+δ<width k)
    (frozen : Ambient d) (hzero : ∀ k∈active, frozen k=0)
    (hout : ∀ k∉active, |frozen k|<width k) (offset : X) (hoff : ‖offset‖≤δ) :
    frozen+embed (center+offset)∈strictFrequencyShiftBox width := by
  intro k
  by_cases hk : k∈active
  · rw [embed.map_add,PiLp.add_apply,PiLp.add_apply,hzero k hk,zero_add]
    have hb : |embed offset k|≤δ := by
      have hn := PiLp.norm_apply_le (p := 2) (embed offset) k
      rw [embed.norm_map,Real.norm_eq_abs] at hn
      exact hn.trans hoff
    exact (abs_add_le _ _).trans_lt ((add_le_add (le_refl |embed center k|) hb).trans_lt (hclear k hk))
  · rw [PiLp.add_apply,hembed _ k hk,add_zero]
    exact hout k hk

theorem inactiveShift_inner_active_eq_zero {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (active : Set (Fin d)) (embed : X →ₗᵢ[ℝ] Ambient d)
    (hembed : ∀ x k, k∉active → embed x k=0)
    (frozen : Ambient d) (hzero : ∀ k∈active, frozen k=0) (v : X) :
    ⟪frozen,embed v⟫_ℝ=0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k∈active
  · rw [hzero k hk,inner_zero_left]
  · rw [hembed v k hk,inner_zero_right]

theorem LocalSignedPairDirection.frozen_holomorphic_line_patch_at {d K : ℕ}
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {left right : Set (Ambient d)} {sl sr : Bool}
    (active : Set (Fin d)) (embed : X →ₗᵢ[ℝ] Ambient d)
    (hembed : ∀ x k, k∉active → embed x k=0)
    (center v : X) (dir : LocalSignedPairDirection left right sl sr (embed center))
    (hV : embed v=dir.normalized.direction)
    (hlmeas : MeasurableSet left) (hrmeas : MeasurableSet right)
    (width : Fin d → ℝ) (hwidth : ∀ k,0≤width k)
    {δ ε u₀ : ℝ} (hclear : ∀ k∈active, |embed center k|+δ<width k)
    (hε : 0<ε) (hδ : 2*ε≤δ) (hrad : 2*ε<dir.normalized.radius)
    (hu₀ : 0<u₀) (hheight : u₀<directionalStripHeight dir.normalized.direction dir.normalized.upper) :
    ∀ (E t R : ℝ) {threshold : ℝ} (_ht : 0<threshold)
        (γ : ℝ) (_hγ : |γ| * (1+4/threshold)≤1/2)
        (e : Fin K → Fin d) {M : ℕ} (_hM : 2≤M),
        ∀ frozen : Ambient d, (∀ k∈active, frozen k=0) →
          (∀ k∉active, |frozen k|<width k) →
          ∀ offset : X, ‖offset‖≤ε →
            let r := frozen+embed (center+offset)
            let f := fun z ξ =>
              actualDirectionalNormalizedProfile E t R threshold γ e M width r ξ (embed v) z
            let rate := directionalSectorRate t dir.normalized.margin
            ∃ T : Set ℂ, IsOpen T ∧ Icc (-ε) ε ×ℂ Icc 0 u₀ ⊆ T ∧
              Nonempty (SupportedDirectionalMultiplierPath left f T sl rate) ∧
              Nonempty (SupportedDirectionalMultiplierPath right f T sr rate) := by
  let q := dir.normalized
  have hv : ‖v‖=1 := by rw [← embed.norm_map,hV,dir.normalized_norm]
  intro E t R threshold ht γ hγ e M hM frozen hzero hout offset hoff
  let r := frozen+embed (center+offset)
  let T := directionalParameterStrip width r (embed center) q.direction q.radius q.upper
  have horth : ⟪frozen,q.direction⟫_ℝ=0 := by
    rw [show q.direction=embed v from hV.symm]
    exact inactiveShift_inner_active_eq_zero active embed hembed frozen hzero v
  have hrect : Icc (-ε) ε ×ℂ Icc 0 u₀ ⊆ T := by
    intro z hz
    have hx : |z.re|≤ε := abs_le.mpr hz.1
    have hn : ‖offset+z.re • v‖≤2*ε := by
      have hh := norm_add_le offset (z.re • v)
      rw [norm_smul,Real.norm_eq_abs,hv,mul_one] at hh
      linarith only [hh,hoff,hx]
    have hm : r+z.re • q.direction=frozen+embed (center+(offset+z.re • v)) := by
      dsimp only [r]
      rw [show q.direction=embed v from hV.symm,← embed.map_smul,add_assoc frozen,
        ← embed.map_add,add_assoc center]
    have hshift : r+z.re • q.direction∈strictFrequencyShiftBox width := by
      rw [hm]
      exact strictFrequencyShiftBox_of_active_clearance active embed hembed width center hclear
        frozen hzero hout (offset+z.re • v) (hn.trans hδ)
    have he : r+z.re • q.direction-embed center=frozen+embed (offset+z.re • v) := by
      rw [hm,embed.map_add]
      abel
    have hloc : |⟪r+z.re • q.direction-embed center,q.direction⟫_ℝ|<q.radius := by
      rw [he,inner_add_left,horth,zero_add]
      have hh := norm_inner_le_norm (𝕜 := ℝ) (embed (offset+z.re • v)) q.direction
      rw [Real.norm_eq_abs,embed.norm_map,show ‖q.direction‖=1 from dir.normalized_norm,mul_one] at hh
      exact (hh.trans hn).trans_lt hrad
    have hvertical : |z.im|<directionalStripHeight q.direction q.upper := by
      rw [abs_of_nonneg hz.2.1]
      exact hz.2.2.trans_lt hheight
    exact ⟨hshift,hloc,hvertical⟩
  have hbase : (0:ℂ)∈T := hrect (Complex.mem_reProdIm.mpr (by
    simpa only [Complex.zero_re,Complex.zero_im] using
      (show (0:ℝ)∈Icc (-ε) ε ∧ (0:ℝ)∈Icc 0 u₀ from ⟨⟨by linarith,hε.le⟩,le_rfl,hu₀.le⟩)))
  refine ⟨T,directionalParameterStrip_isOpen _ _ _ _ _ _,hrect,?_,?_⟩
  · rw [hV]
    exact actualDirectionalNormalizedProfile_holomorphicMultiplier E t R ht γ hγ e hM
      width hwidth r (embed center) q.direction hlmeas sl q.margin_pos q.left_margin hbase
  · rw [hV]
    exact actualDirectionalNormalizedProfile_holomorphicMultiplier E t R ht γ hγ e hM
      width hwidth r (embed center) q.direction hrmeas sr q.margin_pos q.right_margin hbase

theorem LocalSignedPairDirection.exists_frozen_holomorphic_line_patch {d K : ℕ}
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {left right : Set (Ambient d)} {sl sr : Bool}
    (active : Set (Fin d)) (embed : X →ₗᵢ[ℝ] Ambient d)
    (hembed : ∀ x k, k∉active → embed x k=0)
    (center v : X) (dir : LocalSignedPairDirection left right sl sr (embed center))
    (hV : embed v=dir.normalized.direction)
    (hlmeas : MeasurableSet left) (hrmeas : MeasurableSet right)
    (width : Fin d → ℝ) (hwidth : ∀ k,0≤width k)
    {δ : ℝ} (hδ : 0<δ) (hclear : ∀ k∈active, |embed center k|+δ<width k) :
    ∃ ε > 0, ∃ u₀ > 0, u₀≤1 ∧ ‖v‖=1 ∧
      ∀ (E t R : ℝ) {threshold : ℝ} (_ht : 0<threshold)
        (γ : ℝ) (_hγ : |γ| * (1+4/threshold)≤1/2)
        (e : Fin K → Fin d) {M : ℕ} (_hM : 2≤M),
        0<directionalSectorRate t dir.normalized.margin ∧
        ∀ frozen : Ambient d, (∀ k∈active, frozen k=0) →
          (∀ k∉active, |frozen k|<width k) →
          ∀ offset : X, ‖offset‖≤ε →
            let r := frozen+embed (center+offset)
            let f := fun z ξ =>
              actualDirectionalNormalizedProfile E t R threshold γ e M width r ξ (embed v) z
            let rate := directionalSectorRate t dir.normalized.margin
            ∃ T : Set ℂ, IsOpen T ∧ Icc (-ε) ε ×ℂ Icc 0 u₀ ⊆ T ∧
              Nonempty (SupportedDirectionalMultiplierPath left f T sl rate) ∧
              Nonempty (SupportedDirectionalMultiplierPath right f T sr rate) := by
  let q := dir.normalized
  have hv : ‖v‖=1 := by rw [← embed.norm_map,hV,dir.normalized_norm]
  let ε := min (δ/4) (q.radius/4)
  let height := directionalStripHeight q.direction q.upper
  let u₀ := min (1/2:ℝ) (height/2)
  have hε : 0<ε := lt_min (by positivity) (by positivity [q.radius_pos])
  have hheight : 0<height := directionalStripHeight_pos _ _
  have hu₀ : 0<u₀ := lt_min (by norm_num) (half_pos hheight)
  have hclear' : 2*ε≤δ := by
    have h := show ε≤δ/4 from min_le_left _ _
    linarith only [h,hδ]
  have hrad : 2*ε<q.radius := by
    have h := show ε≤q.radius/4 from min_le_right _ _
    linarith only [h,q.radius_pos]
  have hstrip : u₀<height := (min_le_right _ _).trans_lt (by linarith only [hheight])
  refine ⟨ε,hε,u₀,hu₀,(min_le_left _ _).trans (by norm_num),hv,?_⟩
  intro E t R threshold ht γ hγ e M hM
  exact ⟨directionalSectorRate_pos t q.margin_pos,
    dir.frozen_holomorphic_line_patch_at active embed hembed center v hV hlmeas hrmeas width hwidth
      hclear hε hclear' hrad hu₀ hstrip E t R ht γ hγ e hM⟩

end HighDimPolya

end
end

/-! ## Uniform Active Pair Paths -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Complex InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

theorem LocalSignedPairDirection.UniformBounds.normalized_quantitative {d : ℕ}
    {left right : Set (Ambient d)} {sl sr : Bool} {center : Ambient d}
    {dir : LocalSignedPairDirection left right sl sr center} {lo hi : ℝ}
    (h : dir.UniformBounds lo hi) (hlo : 0<lo) :
    lo/hi≤dir.normalized.radius ∧ lo/hi≤dir.normalized.margin ∧
      |dir.normalized.upper|≤hi/lo := by
  have hn : 0<‖dir.direction‖ := hlo.trans_le h.norm_lower
  have hb (bound : ℝ) (hb : lo≤bound) : lo/hi≤‖dir.direction‖⁻¹*bound := by
    rw [← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_left hlo.le hn h.norm_upper).trans
      (div_le_div_of_nonneg_right hb hn.le)
  refine ⟨hb _ h.radius_lower,hb _ h.margin_lower,?_⟩
  change |‖dir.direction‖⁻¹*dir.upper|≤hi/lo
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hn.le),← div_eq_inv_mul]
  exact (div_le_div_of_nonneg_right h.upper_abs_le hn.le).trans
    (div_le_div_of_nonneg_left (hn.le.trans h.norm_upper) hlo h.norm_lower)

def SupportedDirectionalMultiplierPath.lowerRate {d : ℕ} {support : Set (Ambient d)}
    {f : ℂ → Ambient d → ℂ} {T : Set ℂ} {sign : Bool} {rate lower : ℝ}
    (path : SupportedDirectionalMultiplierPath support f T sign rate) (h : lower≤rate) :
    SupportedDirectionalMultiplierPath support f T sign lower where
  symbol := path.symbol
  agrees := path.agrees
  holomorphic := path.holomorphic
  norm_le := path.norm_le
  real_axis := path.real_axis
  upper_axis z hz hu := by
    obtain ⟨hb,hs⟩ := path.upper_axis z hz hu
    refine ⟨fun u => le_trans ?_ (hb u),hs⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hu.le) (sq_nonneg _)

def uniformActivePairHalfWidth (clearance lo hi : ℝ) : ℝ :=
  min (clearance/4) ((lo/hi)/4)

def uniformActivePairHeight (lo hi : ℝ) : ℝ :=
  (min (1/2:ℝ) (Real.pi/(48*(hi/lo+1))))/2

def HasFrozenPairPaths {d K : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (active : Set (Fin d)) (embed : X →ₗᵢ[ℝ] Ambient d) (center v : X)
    (left right : Set (Ambient d)) (sl sr : Bool)
    (E t R threshold γ : ℝ) (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ)
    (ε u₀ rate : ℝ) : Prop :=
  ∀ frozen : Ambient d, (∀ k∈active, frozen k=0) →
    (∀ k∉active, |frozen k|<width k) →
    ∀ offset : X, ‖offset‖≤ε →
      let r := frozen+embed (center+offset)
      let f := fun z ξ =>
        actualDirectionalNormalizedProfile E t R threshold γ e M width r ξ (embed v) z
      ∃ T : Set ℂ, IsOpen T ∧ Icc (-ε) ε ×ℂ Icc 0 u₀ ⊆ T ∧
        Nonempty (SupportedDirectionalMultiplierPath left f T sl rate) ∧
        Nonempty (SupportedDirectionalMultiplierPath right f T sr rate)

theorem uniformActivePair_dimensions_pos {clearance lo hi : ℝ}
    (hδ : 0<clearance) (hlo : 0<lo) (hhi : 0<hi) :
    0<uniformActivePairHalfWidth clearance lo hi ∧ 0<uniformActivePairHeight lo hi ∧
      uniformActivePairHeight lo hi≤1 := by
  have hmin : 0 < min (1/2:ℝ) (Real.pi/(48*(hi/lo+1))) :=
    lt_min (by norm_num) (div_pos Real.pi_pos (by positivity))
  refine ⟨lt_min (by positivity) (by positivity),half_pos hmin,?_⟩
  have hh := min_le_left (1/2:ℝ) (Real.pi/(48*(hi/lo+1)))
  unfold uniformActivePairHeight
  linarith only [hh]

theorem LocalSignedPairDirection.uniform_frozen_holomorphic_line_patch {d K : ℕ}
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {left right : Set (Ambient d)} {sl sr : Bool}
    (active : Set (Fin d)) (embed : X →ₗᵢ[ℝ] Ambient d)
    (hembed : ∀ x k, k∉active → embed x k=0)
    (center v : X) (dir : LocalSignedPairDirection left right sl sr (embed center))
    (hV : embed v=dir.normalized.direction)
    (hlmeas : MeasurableSet left) (hrmeas : MeasurableSet right)
    (width : Fin d → ℝ) (hwidth : ∀ k,0≤width k)
    {δ lo hi : ℝ} (hδ : 0<δ) (hlo : 0<lo) (hhi : 0<hi) (hbound : dir.UniformBounds lo hi)
    (hclear : ∀ k∈active, |embed center k|+δ<width k)
    (E t R : ℝ) {threshold : ℝ} (ht : 0<threshold) (γ : ℝ) (hγ : |γ| * (1+4/threshold)≤1/2)
    (e : Fin K → Fin d) {M : ℕ} (hM : 2≤M) :
    HasFrozenPairPaths active embed center v left right sl sr E t R threshold γ e M width
      (uniformActivePairHalfWidth δ lo hi) (uniformActivePairHeight lo hi) (directionalSectorRate t (lo/hi)) := by
  let ε := uniformActivePairHalfWidth δ lo hi
  let u₀ := uniformActivePairHeight lo hi
  obtain ⟨hε,hu₀,_⟩ := uniformActivePair_dimensions_pos hδ hlo hhi
  obtain ⟨hrad,hmar,hup⟩ := hbound.normalized_quantitative hlo
  have hεclear : 2*ε≤δ := by
    have h := show ε≤δ/4 from min_le_left _ _
    linarith only [h,hδ]
  have hεrad : 2*ε<dir.normalized.radius := by
    have h := show ε≤lo/hi/4 from min_le_right _ _
    have hp : 0<lo/hi := div_pos hlo hhi
    linarith only [h,hp,hrad]
  let H := min (1/2:ℝ) (Real.pi/(48*(hi/lo+1)))
  have hH : H≤directionalStripHeight dir.normalized.direction dir.normalized.upper := by
    rw [directionalStripHeight,dir.normalized_norm,show (1:ℝ)/(1+1)=1/2 by norm_num]
    apply min_le_min le_rfl
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith only [hup])
  have huHeight : u₀<directionalStripHeight dir.normalized.direction dir.normalized.upper := by
    apply LT.lt.trans_le _ hH
    change H/2<H
    have hh : 0<H/2 := hu₀
    linarith only [hh]
  have hr : directionalSectorRate t (lo/hi)≤directionalSectorRate t dir.normalized.margin := by
    unfold directionalSectorRate
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmar (profileSlope_pos t).le) (by positivity)
  intro frozen hzero hout offset hoff
  obtain ⟨T,hT,hrect,⟨pL⟩,⟨pR⟩⟩ :=
    dir.frozen_holomorphic_line_patch_at active embed hembed center v hV hlmeas hrmeas width hwidth
      hclear hε hεclear hεrad hu₀ huHeight E t R ht γ hγ e hM frozen hzero hout offset hoff
  exact ⟨T,hT,hrect,⟨pL.lowerRate hr⟩,⟨pR.lowerRate hr⟩⟩

theorem exists_primaryGoodPair_active_model {d K J : ℕ} (coords : List (Fin d))
    (hnd : coords.Nodup) (hlen : J+1≤coords.length) (e : Fin K → Fin d)
    (he : Function.Injective e) (hY : ∀ k∈coords.take (J+1), ∀ j,e j≠k) :
    ∃ model : Fin ((J+1)+K) ↪ Fin d, range model = {k | k∈coords.take (J+1)} ∪ range e := by
  let earlyAxes := coords.take (J+1)
  have hpLen : earlyAxes.length=J+1 := by
    rw [show earlyAxes=coords.take (J+1) from rfl,List.length_take,min_eq_left hlen]
  have hpNd : earlyAxes.Nodup := hnd.sublist (List.take_sublist _ _)
  let reindex : Fin (J+1) ≃ Fin earlyAxes.length := finCongr hpLen.symm
  let early := fun j : Fin (J+1) => earlyAxes.get (reindex j)
  have hinj : Function.Injective early := fun _ _ h => reindex.injective (hpNd.get_inj_iff.mp h)
  have hmem (j : Fin (J+1)) : early j∈earlyAxes := List.mem_iff_get.mpr ⟨reindex j,rfl⟩
  have hsum : Function.Injective (Sum.elim early e) := by
    intro lhs rhs h
    rcases lhs with left | left <;> rcases rhs with right | right
    · exact congrArg Sum.inl (hinj h)
    · exact (hY _ (hmem left) right h.symm).elim
    · exact (hY _ (hmem right) left h).elim
    · exact congrArg Sum.inr (he h)
  let join : Fin (J+1) ⊕ Fin K ↪ Fin d := ⟨Sum.elim early e,hsum⟩
  let model := finSumFinEquiv.symm.toEmbedding.trans join
  have hrange : range early = {k | k∈earlyAxes} := by
    ext k
    constructor
    · rintro ⟨j,rfl⟩
      exact hmem j
    · intro hk
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hk
      exact ⟨reindex.symm j,by simpa only [early,Equiv.apply_symm_apply] using hj⟩
  refine ⟨model,?_⟩
  change range (Sum.elim early e ∘ finSumFinEquiv.symm) = _
  rw [range_comp,Equiv.range_eq_univ,image_univ,Set.Sum.elim_range,hrange]

theorem primaryGoodPair_uniform_model_paths {K A : ℕ} {ρ τ R S : ℝ}
    (J : ℕ) (hρ : 0<ρ) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R) (hS : 0≤S)
    (hTau : ((J:ℝ)+2+S)*(2*τ)≤ρ/8) (P : SourceAngularNet K (τ/2))
    (m : ↥P.sites × SourceRadialBand → SourceCellMask K)
    (hm : ∀ q, tsupport (m q).mask ⊆ P.conical ((1-τ)*R) ((1+τ)*R) q) :
    ∃ az > 0, ∃ lo > 0, ∃ hi > 0,
      ∀ {d : ℕ} (coords : List (Fin d)) (count J₂ : ℕ) (_hcut : J<count)
        (e : Fin K → Fin d) (_he : Function.Injective e) (_hY : ∀ k∈coords.take (J+1),∀ l,e l≠k)
        (i j : PrimaryGraftedLeaf coords count J₂ ρ hρ e (SourceCellMask.familyList m)),
        primaryGraftedGoodPair coords count J₂ ρ hρ e m P.opposite
          (fun p => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ p)) i j →
        ∀ (model : Fin A ↪ Fin d), (∀ k∈coords.take (J+1), k∈range model) →
          range e ⊆ range model →
          ∀ (sl sr : Bool) (center : Ambient A),
            (∀ k, |selectedDirectionIsometry model center k|≤S) →
            ‖selectedCoordinates e (selectedDirectionIsometry model center)‖≤az →
            ∀ (width : Fin d → ℝ) (_ : ∀ k,0≤width k) {δ : ℝ}, 0<δ →
              (∀ a, |center a|+δ<width (model a)) →
              ∀ (E t : ℝ) {threshold : ℝ}, 0<threshold →
                ∀ (γ : ℝ), |γ| * (1+4/threshold)≤1/2 →
                  ∀ {M : ℕ}, 2≤M →
                    ∃ v : Ambient A, ‖v‖=1 ∧
                      HasFrozenPairPaths (range model) (selectedDirectionIsometry model) center v
                        (primaryGraftedOutputSupport coords count J₂ ρ hρ e (SourceCellMask.familyList m) i)
                        (primaryGraftedOutputSupport coords count J₂ ρ hρ e (SourceCellMask.familyList m) j)
                        sl sr E t R threshold γ e M width (uniformActivePairHalfWidth δ lo hi)
                        (uniformActivePairHeight lo hi) (directionalSectorRate t (lo/hi)) := by
  obtain ⟨az,haz,lo,hlo,hi,hhi,hgoodDir⟩ :=
    primaryGoodPair_local_directions_quantitative J hρ hτ hτ' hR hS hTau P m hm
  refine ⟨az,haz,lo,hlo,hi,hhi,?_⟩
  intro d coords count J₂ hcut e he hY i j hg model hyearly hretained sl sr center hc hz
    width hwidth δ hδ hclear E t threshold ht γ hγ M hM
  let embed := selectedDirectionIsometry model
  obtain ⟨dir,hsparse,hbounds⟩ := hgoodDir coords count J₂ hcut e he hY i j hg sl sr (embed center) hc hz
  have hnzero (k : Fin d) (hk : k∉range model) : dir.normalized.direction k=0 := by
    rw [LocalSignedPairDirection.normalized_direction,PiLp.smul_apply,
      hsparse k (fun h => hk (hyearly k h)) (fun h => hk (hretained h)),smul_zero]
  let v := selectedCoordinates model dir.normalized.direction
  have hV : embed v=dir.normalized.direction := selectedDirectionIsometry_reconstruct model _ hnzero
  have hv : ‖v‖=1 := by rw [← embed.norm_map,hV,dir.normalized_norm]
  have hwidth' (k : Fin d) (hk : k∈range model) : |embed center k|+δ<width k := by
    obtain ⟨a,rfl⟩ := hk
    rw [selectedDirectionIsometry_apply,selectedDirection_apply_selected model model.injective]
    exact hclear a
  exact ⟨v,hv,dir.uniform_frozen_holomorphic_line_patch (range model) embed
    (fun x _ hk => selectedDirection_apply_notMem model x hk) center v hV
    (primaryGraftedOutputSupport_measurable coords count J₂ ρ hρ e _ i)
    (primaryGraftedOutputSupport_measurable coords count J₂ ρ hρ e _ j)
    width hwidth hδ hlo hhi hbounds hwidth' E t R ht γ hγ e hM⟩

end HighDimPolya

end
end

/-! ## Active Density Pair Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Metric Filter
open scoped Classical Complex ContDiff InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

theorem transverse_ball_volume_mul_le {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ X] (v : X) (hv : ‖v‖=1) {ε : ℝ} (hε : 0≤ε) :
    (2*ε)*volume.real (closedBall (0 : (ℝ ∙ v)ᗮ) ε)≤volume.real (closedBall (0:X) (2*ε)) := by
  let C := closedBall (0 : (ℝ ∙ v)ᗮ) ε
  let B := closedBall (0:X) (2*ε)
  let P := unitLineCoordinates v hv
  have hp : MeasurePreserving P volume volume := unitLineCoordinates_measurePreserving v hv
  have he : (volume : Measure (ℝ × (ℝ ∙ v)ᗮ)) (P ⁻¹' B)=volume B := by
    rw [← Measure.map_apply hp.measurable (isClosed_closedBall.measurableSet : MeasurableSet B),
      hp.map_eq]
  have hne : (volume : Measure (ℝ × (ℝ ∙ v)ᗮ)) (P ⁻¹' B)≠⊤ := by
    rw [he]
    exact (isCompact_closedBall _ _).measure_lt_top.ne
  have hs : Icc (-ε) ε ×ˢ C ⊆ P ⁻¹' B := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change P (x,y)∈B
    apply mem_closedBall_zero_iff.mpr
    rw [show P (x,y)=x • v+(y:X) from unitLineCoordinates_apply v hv x y]
    have hn := norm_add_le (x • v) (y:X)
    rw [norm_smul,Real.norm_eq_abs,hv,mul_one] at hn
    exact hn.trans ((add_le_add (abs_le.mpr hx) (mem_closedBall_zero_iff.mp hy)).trans_eq (by ring))
  have hm := measureReal_mono (μ := (volume : Measure (ℝ × (ℝ ∙ v)ᗮ))) hs hne
  have hI : (volume : Measure ℝ).real (Icc (-ε) ε)=2*ε := by
    rw [measureReal_def,Real.volume_Icc,show ε-(-ε)=2*ε by ring,ENNReal.toReal_ofReal (by positivity)]
  conv at hm =>
    lhs
    rw [Measure.volume_eq_prod,measureReal_prod_prod,hI]
  change (2*ε)*volume.real C≤volume.real B
  simpa only [measureReal_def,he] using hm

theorem exists_active_density_pair_average_bound {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ X]
    (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hn : ∀ x,0≤φ x)
    {ε u₀ : ℝ} (hε : 0<ε) (hu₀ : 0<u₀) (hu₁ : u₀≤1) :
    ∃ C ≥ 0, ∀ {d K : ℕ} {left right : Set (Ambient d)} {sl sr : Bool}
      (active : Set (Fin d)) (embed : X →ₗᵢ[ℝ] Ambient d)
      (E t R threshold γ : ℝ) (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ)
      (_ : ∀ k,0≤width k) {rate : ℝ}, 0<rate →
      (∀ center ∈ tsupport φ, ∃ v : X, ‖v‖=1 ∧
        HasFrozenPairPaths active embed center v left right sl sr E t R threshold γ e M width ε u₀ rate) →
      ∀ {H₁ H₂ G₁ G₂ ι₁ ι₂ : Type*}
        [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [FiniteDimensional ℂ H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [FiniteDimensional ℂ H₂]
        [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁] [FiniteDimensional ℂ G₁]
        [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂] [FiniteDimensional ℂ G₂],
        ∀ (V₁ : H₁ →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict left))
          (V₂ : H₂ →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict right))
          (S₁ : H₁ →L[ℂ] H₁), IsSelfAdjoint S₁ → ∀ (L₁ : G₁ →L[ℂ] H₁) (_b₁ : HilbertBasis ι₁ ℂ G₁)
          (S₂ : H₂ →L[ℂ] H₂), IsSelfAdjoint S₂ → ∀ (L₂ : G₂ →L[ℂ] H₂) (b₂ : HilbertBasis ι₂ ℂ G₂)
          (J : G₂ →L[ℂ] G₁) {l a : ℝ}, 0<l → 0≤a →
          ∀ frozen : Ambient d, (∀ k∈active, frozen k=0) → (∀ k∉active, |frozen k|<width k) →
            let U₁ := fun x => physicalShiftSection V₁ E t R threshold γ e M width (frozen+embed x)
            let U₂ := fun x => physicalShiftSection V₂ E t R threshold γ e M width (frozen+embed x)
            let P := fun x =>
              pairedDampedResponse (primaryLabelSign sl) a (pairedPhysicalZ S₁ L₁ l (U₁ x))
            let Q := fun x =>
              pairedDampedResponse (primaryLabelSign sr) a (pairedPhysicalZ S₂ L₂ l (U₂ x))
            let F := fun x => pairedBlockTrace J (P x) (Q x)
            let cost := a^2*‖L₁‖^2*(hilbertSchmidtEnergy L₂ b₂).toReal*‖J‖^2/(l^2*rate*rate)
            Integrable (fun x => (φ x:ℂ)*F x) volume ∧
              ‖∫ x,(φ x:ℂ)*F x‖≤cost*C ∧
              ∀ᵐ x ∂volume, φ x≠0 → IsUnit (pairedPhysicalPencil S₁ l (U₁ x)) ∧
                IsUnit (pairedPhysicalPencil S₂ l (U₂ x)) := by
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
  intro d K left right sl sr active embed E t R threshold γ e M width hwidth rate hrate hlocal
    H₁ H₂ G₁ G₂ ι₁ ι₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    V₁ V₂ S₁ hS₁ L₁ b₁ S₂ hS₂ L₂ b₂ J l a hl ha frozen hzero hout
  let U₁ := fun x => physicalShiftSection V₁ E t R threshold γ e M width (frozen+embed x)
  let U₂ := fun x => physicalShiftSection V₂ E t R threshold γ e M width (frozen+embed x)
  let P := fun x => pairedDampedResponse (primaryLabelSign sl) a (pairedPhysicalZ S₁ L₁ l (U₁ x))
  let Q := fun x => pairedDampedResponse (primaryLabelSign sr) a (pairedPhysicalZ S₂ L₂ l (U₂ x))
  let F := fun x => pairedBlockTrace J (P x) (Q x)
  let cost := a^2*‖L₁‖^2*(hilbertSchmidtEnergy L₂ b₂).toReal*‖J‖^2/(l^2*rate*rate)
  let Good := fun x => IsUnit (pairedPhysicalPencil S₁ l (U₁ x)) ∧ IsUnit (pairedPhysicalPencil S₂ l (U₂ x))
  have hcost : 0≤cost := by dsimp only [cost]; positivity
  have hlocalBound (i : ↥indices) :
      Integrable (fun x => (piece i x:ℂ)*F x) volume ∧
        ‖∫ x,(piece i x:ℂ)*F x‖≤cost*patchCost i ∧
        ∀ᵐ x ∂volume, piece i x≠0 → Good x := by
    let center : X := i.1.1
    obtain ⟨v,hv,hpath⟩ := hlocal center i.1.2
    have hsub : tsupport (piece i) ⊆ ball center (ε/2) := (hpiece i).2.2.1.trans inter_subset_right
    obtain ⟨hint,hbound,hgood⟩ := paired_physical_trace_local_average V₁ V₂ S₁ hS₁ L₁ b₁
      S₂ hS₂ L₂ b₂ J E t R threshold γ e M width hwidth frozen embed center v hv
      hε hu₀ hu₁ hrate hrate hl ha (piece i) (hpiece i).1 (hpiece i).2.1 hsub
      (hB i) hD (hderivB i v hv) hderivD
      (fun y hy => hpath frozen hzero hout (y:X) hy)
    refine ⟨hint,?_ ,hgood⟩
    have hvol := transverse_ball_volume_mul_le v hv hε.le
    calc
      ‖∫ x,(piece i x:ℂ)*F x‖ ≤
          cost*(B i+192*B i*D/u₀^6)*(2*ε)*u₀*volume.real (closedBall (0:(ℝ ∙ v)ᗮ) ε) := hbound
      _ = cost*((B i+192*B i*D/u₀^6)*u₀)*((2*ε)*volume.real (closedBall (0:(ℝ ∙ v)ᗮ) ε)) := by ring
      _ ≤ cost*((B i+192*B i*D/u₀^6)*u₀)*μball := by
        have hi := hB i
        exact mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = cost*patchCost i := by dsimp only [patchCost]; ring
  obtain ⟨hint,hsplit⟩ := integral_density_split volume φ piece hsum F (fun i => (hlocalBound i).1)
  change Integrable (fun x => (φ x:ℂ)*F x) volume ∧
    ‖∫ x,(φ x:ℂ)*F x‖≤cost*(∑ i,patchCost i) ∧ (∀ᵐ x ∂volume,φ x≠0 → Good x)
  refine ⟨hint,?_,?_⟩
  · rw [hsplit,Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => (hlocalBound i).2.1))
  · have hae : ∀ᵐ x ∂volume, ∀ i, piece i x≠0 → Good x :=
      Filter.eventually_all.mpr (fun i => (hlocalBound i).2.2)
    filter_upwards [hae] with x hx hne
    by_contra hbad
    have hz (i : ↥indices) : piece i x=0 := not_not.mp (fun h => hbad (hx i h))
    exact hne ((hsum x).symm.trans (by simp only [hz,Finset.sum_const_zero]))

end HighDimPolya

end
end

/-! ## Paired Shift Probability Law -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

section Law
variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

def pairedShiftProbabilityLaw (φ : X → ℝ) (embed : X →ₗᵢ[ℝ] Ambient d)
    (ν : Measure (Ambient d)) : Measure (Ambient d) :=
  ((volume.withDensity (fun x => ENNReal.ofReal (φ x))).prod ν).map
    (fun p : X × Ambient d => p.2+embed p.1)

omit [FiniteDimensional ℝ X] in
private theorem pairedShiftMap_measurable (embed : X →ₗᵢ[ℝ] Ambient d) :
    Measurable (fun p : X × Ambient d => p.2+embed p.1) :=
  measurable_snd.add (embed.continuous.measurable.comp measurable_fst)

theorem pairedShiftProbabilityLaw_isProbability (φ : X → ℝ) (embed : X →ₗᵢ[ℝ] Ambient d)
    (ν : Measure (Ambient d)) [IsProbabilityMeasure ν]
    (hφ : Integrable φ volume) (hn : ∀ x,0≤φ x) (hmass : ∫ x,φ x=1) :
    IsProbabilityMeasure (pairedShiftProbabilityLaw φ embed ν) := by
  have : IsProbabilityMeasure ((volume : Measure X).withDensity (fun x => ENNReal.ofReal (φ x))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hφ (Eventually.of_forall hn),hmass,ENNReal.ofReal_one]⟩
  unfold pairedShiftProbabilityLaw
  exact (Measure.isProbabilityMeasure_map_iff (pairedShiftMap_measurable embed).aemeasurable).2 inferInstance

theorem integral_pairedShiftProbabilityLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : X → ℝ) (hφ : Measurable φ) (hn : ∀ x,0≤φ x)
    (embed : X →ₗᵢ[ℝ] Ambient d) (ν : Measure (Ambient d)) [IsProbabilityMeasure ν]
    (F : Ambient d → E) (hF : Integrable F (pairedShiftProbabilityLaw φ embed ν)) :
    (∫ r,F r ∂pairedShiftProbabilityLaw φ embed ν) =
      ∫ frozen,(∫ x : X,φ x • F (frozen+embed x)) ∂ν := by
  let μ := (volume : Measure X).withDensity (fun x => ENNReal.ofReal (φ x))
  let shift := fun p : X × Ambient d => p.2+embed p.1
  have hshift : Measurable shift := pairedShiftMap_measurable embed
  change Integrable F ((μ.prod ν).map shift) at hF
  have hi : Integrable (fun p => F (shift p)) (μ.prod ν) :=
    (integrable_map_measure hF.aestronglyMeasurable hshift.aemeasurable).1 hF
  change (∫ r,F r ∂(μ.prod ν).map shift) = _
  rw [integral_map hshift.aemeasurable hF.aestronglyMeasurable,integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with frozen
  rw [show μ=volume.withDensity (fun x => ENNReal.ofReal (φ x)) from rfl,
    integral_withDensity_eq_integral_toReal_smul (hφ.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun x => F (shift (x,frozen)))]
  simp only [ENNReal.toReal_ofReal (hn _),shift]

theorem ae_pairedShiftProbabilityLaw_of_frozen (φ : X → ℝ) (hφ : Measurable φ)
    (embed : X →ₗᵢ[ℝ] Ambient d) (ν : Measure (Ambient d)) [IsProbabilityMeasure ν]
    (regular : Set (Ambient d)) (hregular : MeasurableSet regular)
    (hfrozen : ∀ᵐ frozen ∂ν, ∀ᵐ x ∂volume, φ x≠0 → frozen+embed x∈regular) :
    ∀ᵐ r ∂pairedShiftProbabilityLaw φ embed ν,r∈regular := by
  let μ := (volume : Measure X).withDensity (fun x => ENNReal.ofReal (φ x))
  let shift := fun p : X × Ambient d => p.2+embed p.1
  have hshift : Measurable shift := pairedShiftMap_measurable embed
  have hreg : MeasurableSet {p : X × Ambient d | shift p∈regular} := hshift hregular
  change ∀ᵐ r ∂(μ.prod ν).map shift,r∈regular
  apply (ae_map_iff (μ := μ.prod ν) (p := fun r => r∈regular) hshift.aemeasurable hregular).2
  apply (Measure.ae_prod_iff_ae_ae hreg).2
  apply (Measure.ae_ae_comm hreg).2
  filter_upwards [hfrozen] with frozen hf
  apply (ae_withDensity_iff hφ.ennreal_ofReal).2
  exact hf.mono fun x hx hne => hx (fun hz => hne (by rw [hz,ENNReal.ofReal_zero]))

end Law

theorem pairedRealFilter_integral_of_four_signs {X G₁ G₂ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁] [FiniteDimensional ℂ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂] [FiniteDimensional ℂ G₂]
    (μ : Measure X) (J : G₂ →L[ℂ] G₁) (Z₁ : X → G₁ →L[ℂ] G₁) (Z₂ : X → G₂ →L[ℂ] G₂)
    (hZ₁ : ∀ x,IsSelfAdjoint (Z₁ x)) (hZ₂ : ∀ x,IsSelfAdjoint (Z₂ x)) {a bound : ℝ} (ha : 0≤a)
    (h : ∀ sl sr : Bool,
      let value := fun x => pairedBlockTrace J
        (pairedDampedResponse (primaryLabelSign sl) a (Z₁ x))
        (pairedDampedResponse (primaryLabelSign sr) a (Z₂ x))
      Integrable value μ ∧ ‖∫ x,value x ∂μ‖≤bound) :
    let value := fun x => (pairedBlockTrace J (pairedRealFilter a (Z₁ x)) (pairedRealFilter a (Z₂ x))).re
    Integrable value μ ∧ 0≤∫ x,value x ∂μ ∧ (∫ x,value x ∂μ)≤bound := by
  let signed := fun sl sr : Bool => fun x => pairedBlockTrace J
    (pairedDampedResponse (primaryLabelSign sl) a (Z₁ x))
    (pairedDampedResponse (primaryLabelSign sr) a (Z₂ x))
  let value := fun x => pairedBlockTrace J (pairedRealFilter a (Z₁ x)) (pairedRealFilter a (Z₂ x))
  let scale := (((2:ℂ)*Complex.I)⁻¹)^2
  let mix := fun x => signed false false x-signed false true x-signed true false x+signed true true x
  have hEq : value=fun x => scale*mix x := by
    funext x
    exact pairedRealFilter_trace_four_signs ha J (Z₁ x) (Z₂ x) (hZ₁ x) (hZ₂ x)
  have hmix : Integrable mix μ :=
    ((((h false false).1.sub (h false true).1).sub (h true false).1).add (h true true).1)
  have hval : Integrable value μ := hEq ▸ hmix.const_mul scale
  change Integrable (fun x => (value x).re) μ ∧
    0≤∫ x,(value x).re ∂μ ∧ (∫ x,(value x).re ∂μ)≤bound
  refine ⟨hval.re,integral_nonneg fun x => pairedRealFilter_trace_nonneg ha J (Z₁ x) (Z₂ x) (hZ₁ x) (hZ₂ x),?_⟩
  have hnorm : ‖scale‖=(1:ℝ)/4 := by
    norm_num [scale,norm_pow,norm_inv,norm_mul,Complex.norm_I]
  have he : (∫ x,(value x).re ∂μ) = (∫ x,value x ∂μ).re :=
    integral_re (𝕜 := ℂ) hval
  rw [he]
  apply (Complex.re_le_norm _).trans
  rw [hEq,integral_const_mul,norm_mul,hnorm]
  have hmixI : (∫ x,mix x ∂μ) = (∫ x,signed false false x ∂μ) -
      (∫ x,signed false true x ∂μ) - (∫ x,signed true false x ∂μ) + (∫ x,signed true true x ∂μ) := by
    have hff : Integrable (signed false false) μ := (h false false).1
    have hft : Integrable (signed false true) μ := (h false true).1
    have htf : Integrable (signed true false) μ := (h true false).1
    have htt : Integrable (signed true true) μ := (h true true).1
    calc
      _ = (∫ x,signed false false x-signed false true x-signed true false x ∂μ)+
          (∫ x,signed true true x ∂μ) :=
        integral_add ((hff.sub hft).sub htf) htt
      _ = (∫ x,signed false false x-signed false true x ∂μ)-(∫ x,signed true false x ∂μ)+
          (∫ x,signed true true x ∂μ) :=
        congrArg (fun z => z+(∫ x,signed true true x ∂μ)) (integral_sub (hff.sub hft) htf)
      _ = _ := congrArg (fun z => z-(∫ x,signed true false x ∂μ)+(∫ x,signed true true x ∂μ))
        (integral_sub hff hft)
  have hsum : ‖∫ x,mix x ∂μ‖≤4*bound := by
    rw [hmixI]
    have hh := norm_add_le
      ((∫ x,signed false false x ∂μ)-(∫ x,signed false true x ∂μ)-(∫ x,signed true false x ∂μ))
      (∫ x,signed true true x ∂μ)
    have hsub₁ := norm_sub_le (∫ x,signed false false x ∂μ) (∫ x,signed false true x ∂μ)
    have hsub₂ := norm_sub_le ((∫ x,signed false false x ∂μ)-(∫ x,signed false true x ∂μ))
      (∫ x,signed true false x ∂μ)
    have hff : ‖∫ x,signed false false x ∂μ‖≤bound := (h false false).2
    have hft : ‖∫ x,signed false true x ∂μ‖≤bound := (h false true).2
    have htf : ‖∫ x,signed true false x ∂μ‖≤bound := (h true false).2
    have htt : ‖∫ x,signed true true x ∂μ‖≤bound := (h true true).2
    linarith only [hh,hsub₁,hsub₂,hff,hft,htf,htt]
  linarith only [hsum]

end HighDimPolya

end
end

/-! ## Physical Paired Probability Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

def AdmissibleFrozenShift {d : ℕ} (active : Set (Fin d)) (width : Fin d → ℝ)
    (r : Ambient d) : Prop :=
  (∀ k∈active,r k=0) ∧ (∀ k∉active, |r k|<width k)

theorem exists_physical_paired_probability_average_bound {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ X]
    (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hn : ∀ x,0≤φ x) (hmass : ∫ x,φ x=1)
    {ε u₀ : ℝ} (hε : 0<ε) (hu₀ : 0<u₀) (hu₁ : u₀≤1) :
    ∃ C ≥ 0, ∀ {d K : ℕ} {left right : Set (Ambient d)}
      (active : Set (Fin d)) (embed : X →ₗᵢ[ℝ] Ambient d)
      (E t R threshold γ : ℝ) (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ)
      (_ : ∀ k,0≤width k) {rate : ℝ}, 0<rate →
      (∀ (sl sr : Bool) (center : X), center∈tsupport φ → ∃ v : X, ‖v‖=1 ∧
        HasFrozenPairPaths active embed center v left right sl sr E t R threshold γ e M width ε u₀ rate) →
      ∀ (ν : Measure (Ambient d)) [IsProbabilityMeasure ν],
        (∀ᵐ r ∂ν, AdmissibleFrozenShift active width r) →
        ∀ {H₁ H₂ G₁ G₂ ι₁ ι₂ : Type*}
          [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [FiniteDimensional ℂ H₁]
          [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [FiniteDimensional ℂ H₂]
          [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁] [FiniteDimensional ℂ G₁]
          [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂] [FiniteDimensional ℂ G₂],
          ∀ (V₁ : H₁ →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict left))
            (V₂ : H₂ →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict right))
            (S₁ : H₁ →L[ℂ] H₁), IsSelfAdjoint S₁ → ∀ (L₁ : G₁ →L[ℂ] H₁) (_b₁ : HilbertBasis ι₁ ℂ G₁)
            (S₂ : H₂ →L[ℂ] H₂), IsSelfAdjoint S₂ → ∀ (L₂ : G₂ →L[ℂ] H₂) (b₂ : HilbertBasis ι₂ ℂ G₂)
            (J : G₂ →L[ℂ] G₁) {l a : ℝ}, 0<l → 0≤a →
            let law := pairedShiftProbabilityLaw φ embed ν
            let U₁ := physicalShiftSection V₁ E t R threshold γ e M width
            let U₂ := physicalShiftSection V₂ E t R threshold γ e M width
            let Z₁ := fun r => pairedPhysicalZ S₁ L₁ l (U₁ r)
            let Z₂ := fun r => pairedPhysicalZ S₂ L₂ l (U₂ r)
            let F := fun r => (pairedBlockTrace J (pairedRealFilter a (Z₁ r)) (pairedRealFilter a (Z₂ r))).re
            let cost := a^2*‖L₁‖^2*(hilbertSchmidtEnergy L₂ b₂).toReal*‖J‖^2/(l^2*rate*rate)
            Integrable F law ∧ 0≤∫ r,F r ∂law ∧ (∫ r,F r ∂law)≤cost*C ∧
              ∀ᵐ r ∂law, IsUnit (pairedPhysicalPencil S₁ l (U₁ r)) ∧ IsUnit (pairedPhysicalPencil S₂ l (U₂ r)) := by
  obtain ⟨C,hC,hactive⟩ := exists_active_density_pair_average_bound φ hφ hc hn hε hu₀ hu₁
  refine ⟨C,hC,?_⟩
  intro d K left right active embed E t R threshold γ e M width hwidth rate hrate hpaths ν _ hν
    H₁ H₂ G₁ G₂ ι₁ ι₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    V₁ V₂ S₁ hS₁ L₁ b₁ S₂ hS₂ L₂ b₂ J l a hl ha
  let law := pairedShiftProbabilityLaw φ embed ν
  have : IsProbabilityMeasure law := pairedShiftProbabilityLaw_isProbability φ embed ν
    (hφ.continuous.integrable_of_hasCompactSupport hc) hn hmass
  let U₁ := physicalShiftSection V₁ E t R threshold γ e M width
  let U₂ := physicalShiftSection V₂ E t R threshold γ e M width
  let Z₁ := fun r => pairedPhysicalZ S₁ L₁ l (U₁ r)
  let Z₂ := fun r => pairedPhysicalZ S₂ L₂ l (U₂ r)
  let F := fun r => (pairedBlockTrace J (pairedRealFilter a (Z₁ r)) (pairedRealFilter a (Z₂ r))).re
  let cost := a^2*‖L₁‖^2*(hilbertSchmidtEnergy L₂ b₂).toReal*‖J‖^2/(l^2*rate*rate)
  let good := {r | IsUnit (pairedPhysicalPencil S₁ l (U₁ r)) ∧ IsUnit (pairedPhysicalPencil S₂ l (U₂ r))}
  let signed := fun sl sr : Bool => fun r => pairedBlockTrace J
    (pairedDampedResponse (primaryLabelSign sl) a (Z₁ r))
    (pairedDampedResponse (primaryLabelSign sr) a (Z₂ r))
  have hU₁ : StronglyMeasurable U₁ :=
    physicalShiftSection_stronglyMeasurable V₁ E t R threshold γ e M width hwidth
  have hU₂ : StronglyMeasurable U₂ :=
    physicalShiftSection_stronglyMeasurable V₂ E t R threshold γ e M width hwidth
  have hself₁ (r : Ambient d) : IsSelfAdjoint (U₁ r) :=
    physicalShiftSection_isSelfAdjoint V₁ E t R threshold γ e M width r
  have hself₂ (r : Ambient d) : IsSelfAdjoint (U₂ r) :=
    physicalShiftSection_isSelfAdjoint V₂ E t R threshold γ e M width r
  have hZ₁ (r : Ambient d) : IsSelfAdjoint (Z₁ r) :=
    pairedPhysicalZ_isSelfAdjoint S₁ (U₁ r) hS₁ (hself₁ r) L₁ l
  have hZ₂ (r : Ambient d) : IsSelfAdjoint (Z₂ r) :=
    pairedPhysicalZ_isSelfAdjoint S₂ (U₂ r) hS₂ (hself₂ r) L₂ l
  have hm (sl sr : Bool) : Measurable (signed sl sr) := pairedBlockTrace_measurable J
    (pairedDampedResponse_stronglyMeasurable (pairedPhysicalZ_stronglyMeasurable hU₁ S₁ L₁ l) _ a)
    (pairedDampedResponse_stronglyMeasurable (pairedPhysicalZ_stronglyMeasurable hU₂ S₂ L₂ l) _ a)
  have hsliced (sl sr : Bool) (frozen : Ambient d) (hf : AdmissibleFrozenShift active width frozen) :
      ‖∫ x,(φ x:ℂ)*signed sl sr (frozen+embed x)‖≤cost*C ∧
        ∀ᵐ x ∂volume, φ x≠0 → frozen+embed x∈good :=
    (hactive (sl := sl) (sr := sr) active embed E t R threshold γ e M width hwidth hrate
      (hpaths sl sr) V₁ V₂ S₁ hS₁ L₁ b₁ S₂ hS₂ L₂ b₂ J hl ha frozen hf.1 hf.2).2
  have hsign (sl sr : Bool) : Integrable (signed sl sr) law ∧ ‖∫ r,signed sl sr r ∂law‖≤cost*C := by
    have hi : Integrable (signed sl sr) law :=
      (integrable_const ((Module.finrank ℂ G₁:ℝ)*4*‖J‖^2)).mono' (hm sl sr).aestronglyMeasurable
        (Eventually.of_forall fun r => pairedBlockTrace_norm_le_of_responses J _ _
          (pairedPhysicalZ_response_norm_le S₁ (U₁ r) hS₁ (hself₁ r) L₁ l sl ha)
          (pairedPhysicalZ_response_norm_le S₂ (U₂ r) hS₂ (hself₂ r) L₂ l sr ha))
    refine ⟨hi,?_⟩
    rw [show law=pairedShiftProbabilityLaw φ embed ν from rfl,
      integral_pairedShiftProbabilityLaw φ hφ.continuous.measurable hn embed ν _ hi]
    have hb : ∀ᵐ frozen ∂ν, ‖∫ x : X,φ x • signed sl sr (frozen+embed x)‖≤cost*C := by
      filter_upwards [hν] with frozen hf
      simpa only [Complex.real_smul] using (hsliced sl sr frozen hf).1
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hb
  have hmeas : MeasurableSet good :=
    (pairedPhysicalPencil_measurableSet_regular hU₁ S₁ l).inter
      (pairedPhysicalPencil_measurableSet_regular hU₂ S₂ l)
  have hregular : ∀ᵐ r ∂law, r∈good := ae_pairedShiftProbabilityLaw_of_frozen φ hφ.continuous.measurable
    embed ν good hmeas (by filter_upwards [hν] with frozen hf using (hsliced false false frozen hf).2)
  obtain ⟨hint,hnonneg,hbound⟩ := pairedRealFilter_integral_of_four_signs law J Z₁ Z₂ hZ₁ hZ₂ ha hsign
  exact ⟨hint,hnonneg,hbound,hregular⟩

end HighDimPolya

end
end
