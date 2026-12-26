/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Frame.Comparison
import Mathlib.Tactic

/-! # Center, axis and mask parameters -/

/-! ## Quantum Center Parameters -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {d K : ℕ} (width : Fin d → ℝ) (hw : ∀ i,0<width i)

def boundedFrequency (r : Ambient d) : Ambient d :=
  WithLp.toLp 2 (fun i => max (-width i) (min (width i) (r i)))

theorem continuous_boundedFrequency : Continuous (boundedFrequency width) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (continuous_pi fun i =>
    continuous_const.max (continuous_const.min (PiLp.continuous_apply 2 _ i)))

include hw in
theorem boundedFrequency_mem (r : Ambient d) : boundedFrequency width r ∈ allowedFrequencyShifts width := by
  intro i
  exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self (hw i).le) (min_le_left _ _)⟩

theorem boundedFrequency_eq {r : Ambient d} (hr : r ∈ allowedFrequencyShifts width) :
    boundedFrequency width r = r := by
  ext i
  exact (congrArg (max (-width i)) (min_eq_right (abs_le.mp (hr i)).2)).trans
    (max_eq_right (abs_le.mp (hr i)).1)

def boundedCenter (x : ℝ) := max (-(1/2)) (min (1/2) x)

theorem continuous_boundedCenter : Continuous boundedCenter :=
  continuous_const.max (continuous_const.min continuous_id)

theorem boundedCenter_abs (x : ℝ) : |boundedCenter x|≤1/2 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem boundedCenter_eq {x : ℝ} (hx : |x|≤1/2) : boundedCenter x=x := by
  rw [boundedCenter,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

def quantumCenterLaw := (pairedCoordinateIndependentLaw width).prod (pairedCoordinateLaw 1)

include hw in
theorem quantumCenterLaw_prob : IsProbabilityMeasure (quantumCenterLaw width) := by
  let := pairedCoordinateIndependentLaw_isProbability width hw
  let := pairedCoordinateLaw_isProbability (by norm_num : (0:ℝ)<1)
  unfold quantumCenterLaw
  infer_instance

include hw in
theorem ae_quantumCenterLaw :
    ∀ᵐ p ∂quantumCenterLaw width, p.1∈allowedFrequencyShifts width ∧ |p.2|≤1/2 := by
  let μ := pairedCoordinateIndependentLaw width
  let ν := pairedCoordinateLaw 1
  let : IsProbabilityMeasure μ := pairedCoordinateIndependentLaw_isProbability width hw
  let : IsProbabilityMeasure ν := pairedCoordinateLaw_isProbability (by norm_num : (0:ℝ)<1)
  have hX : ∀ᵐ x ∂ν, |x|≤1/2 := by
    apply (ae_withDensity_iff (pairedCoordinateDensity_contDiff 1).continuous.measurable.ennreal_ofReal).2
    filter_upwards with x hx
    exact (pairedCoordinateDensity_support (by norm_num : (0:ℝ)<1)
      (fun he => hx (by rw [he,ENNReal.ofReal_zero]))).le
  exact ((measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae
    (ae_pairedCoordinateIndependentLaw_allowed width hw)).and
      ((measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hX)

theorem physicalCenterGamma_bounds (hd : 0<d) (sign : Bool) {x : ℝ} (hx : |x|≤1/2) :
    |physicalCenterRealGamma d sign x| ≤ 2/(d:ℝ) ∧
      (sign=true → 0≤physicalCenterRealGamma d sign x) ∧
      (sign=false → physicalCenterRealGamma d sign x≤0) := by
  have h : 0<(d:ℝ) := by exact_mod_cast hd
  have he : physicalCenterRealGamma d sign x=(primaryLabelSign sign*3/2-x)/(d:ℝ) := by
    unfold physicalCenterRealGamma
    field_simp

  rw [he,abs_div,abs_of_pos h]
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  constructor
  · apply div_le_div_of_nonneg_right _ h.le
    cases sign <;> norm_num [primaryLabelSign,abs_le] <;> constructor <;> linarith
  constructor
  · rintro rfl
    exact div_nonneg (by norm_num [primaryLabelSign]; linarith) h.le
  · rintro rfl
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num [primaryLabelSign]; linarith) h.le

theorem boundedCenter_small (hd : 0<d) {l : ℝ} (hl : 0<l) (hdim : 4*(1+4/l)≤(d:ℝ))
    (sign : Bool) (x : ℝ) :
    |physicalCenterRealGamma d sign (boundedCenter x)| * (1+4/l)≤1/2 :=
  correctedProfile_smallness_of_dimension hl le_rfl hd hdim
    (physicalCenterGamma_bounds hd sign (boundedCenter_abs x)).1

end HighDimPolya

end
end

/-! ## Quantum Axis Split -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 180000

theorem sum_abs_average_pair {P ι : Type*} [MeasurableSpace P] (μ : Measure P) [IsProbabilityMeasure μ]
    (s : Finset ι) (f g : ι → P → ℝ) (hf : ∀ i,Integrable (f i) μ) (hg : ∀ i,Integrable (g i) μ)
    {B : ℝ} (h : ∀ᵐ p ∂μ,(∑ i ∈ s,|f i p-g i p|)≤B) :
    (∑ i ∈ s,abs ((∫ p,f i p ∂μ)-(∫ p,g i p ∂μ)))≤B := by
  have hi (i) : Integrable (fun p => |f i p-g i p|) μ := ((hf i).sub (hg i)).abs
  have hh := integral_mono_ae (integrable_finsetSum s (fun i _ => hi i)) (integrable_const B) h
  rw [integral_finsetSum _ (fun i _ => hi i),integral_const,probReal_univ,one_smul] at hh
  refine le_trans (Finset.sum_le_sum ?_) hh
  intro i _
  rw [← integral_sub (hf i) (hg i)]
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := μ) (fun p => f i p-g i p)

variable {d : ℕ} (k : Fin d) {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
  (width : Fin d → ℝ) (hw : ∀ i,0<width i)

def axisAverage (k : Fin d) (σ w : ℝ) (f : Ambient d → ℝ) (r : Ambient d) :=
  ∫ x,pairedCoordinateDensity w x*f (r+(σ*x) • coordinate k)

include hw hσ in
theorem axisAverage_split (f : Ambient d → ℝ) (hi : Integrable f (pairedCoordinateIndependentLaw width)) :
    let ν := pairedFrozenCoordinateLaw (physicalSingleAxisModel k) width
    Integrable (axisAverage k σ (width k) f) ν ∧
    (∫ r,f r ∂pairedCoordinateIndependentLaw width) =
      ∫ r,axisAverage k σ (width k) f r ∂ν := by
  intro ν
  let model := physicalSingleAxisModel k
  let φ := pairedCoordinateProductDensity (width ∘ model)
  let μ := (volume : Measure (Ambient 1)).withDensity (fun x => ENNReal.ofReal (φ x))
  let U := selectedDirectionIsometry model
  let T := fun p : Ambient 1 × Ambient d => p.2+U p.1
  have hm : Measurable T := measurable_snd.add (U.continuous.measurable.comp measurable_fst)
  let : IsProbabilityMeasure ν := pairedFrozenCoordinateLaw_isProbability model width hw
  have hμ : μ=pairedCoordinateIndependentLaw (width ∘ model) :=
    (pairedCoordinateIndependentLaw_eq_density _ (fun i => hw (model i))).symm
  let : IsProbabilityMeasure μ := by
    rw [hμ]
    exact pairedCoordinateIndependentLaw_isProbability _ (fun i => hw (model i))
  have hlaw : (μ.prod ν).map T=pairedCoordinateIndependentLaw width :=
    pairedShiftProbabilityLaw_eq_independent model width hw
  rw [← hlaw] at hi ⊢
  have hint : Integrable (fun p => f (T p)) (μ.prod ν) :=
    (integrable_map_measure hi.aestronglyMeasurable hm.aemeasurable).1 hi
  have hfun : axisAverage k σ (width k) f = fun r => ∫ x,f (T (x,r)) ∂μ := by
    funext r
    have hφ := (pairedCoordinateProductDensity_contDiff (width ∘ model)).continuous.measurable
    have hpos := pairedCoordinateProductDensity_nonneg (width ∘ model) (fun i => hw (model i))
    unfold μ
    rw [integral_withDensity_eq_integral_toReal_smul hφ.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hp (x : ℝ) : φ (linePoint x)=pairedCoordinateDensity (width k) x := by
      simp only [φ,pairedCoordinateProductDensity,Fin.prod_univ_one]
      rfl
    simp only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul]
    have hLine (g : Ambient 1 → ℝ) : (∫ y : ℝ,g (linePoint y))=∫ y,g y :=
      lineCoordinate.symm.measurePreserving.integral_comp
        lineCoordinate.symm.toHomeomorph.measurableEmbedding g
    refine Eq.trans ?_ (hLine (fun y => φ y*f (T (y,r))))
    simp only [hp,T,U,show model=physicalSingleAxisModel k from rfl,
      selectedDirectionIsometry_physicalSingleAxisModel_linePoint]
    unfold axisAverage
    rcases hσ with rfl|rfl
    · simp only [one_mul]
    · have hneg := integral_neg_eq_self (fun x => pairedCoordinateDensity (width k) x*f (r+x • coordinate k)) volume
      simpa only [pairedCoordinateDensity_even,neg_one_mul] using hneg
  rw [hfun,integral_map hm.aemeasurable hi.aestronglyMeasurable,integral_prod_symm _ hint]
  exact ⟨hint.integral_prod_right,rfl⟩

end HighDimPolya

end
end

/-! ## Continuous Kernel Parameter -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Classical InnerProductSpace ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem continuous_l2KernelEvaluation_of_dominated {X P H : Type*} [MeasurableSpace X]
    [TopologicalSpace P] [FirstCountableTopology P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure X) (k : P → X → H) (hk : ∀ p,MemLp (k p) 2 μ)
    (hc : ∀ x,Continuous (fun p => k p x))
    (bound : X → ℝ) (hi : Integrable bound μ) (hb : ∀ p x,‖k p x‖^2 ≤ bound x) :
    Continuous (fun p => l2KernelEvaluation μ (k p) (hk p)) := by
  let T := fun p => l2KernelEvaluation μ (k p) (hk p)
  apply continuous_iff_continuousAt.mpr
  intro p
  let D := fun q => fun x => ‖k q x-k p x‖^2
  have hD : Continuous (fun q => ∫ x,D q x ∂μ) := by
    refine continuous_of_dominated (bound := fun x => 4*bound x) (fun q =>
      ((hk q).aestronglyMeasurable.sub (hk p).aestronglyMeasurable).norm.pow 2) ?_
      (hi.const_mul 4) (Eventually.of_forall fun x => ((hc x).sub continuous_const).norm.pow 2)
    intro q
    filter_upwards with x
    unfold D
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (k q x) (k p x)) 2
    nlinarith only [h,hb p x,hb q x,sq_nonneg (‖k q x‖-‖k p x‖)]
  have hbound (q : P) : ‖T q-T p‖ ≤ Real.sqrt (∫ x,D q x ∂μ) := by
    have hsub := (hk q).sub (hk p)
    have he : T q-T p = l2KernelEvaluation μ (k q-k p) hsub := by
      apply ContinuousLinearMap.ext
      intro v
      rw [sub_apply]
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (T q v) (T p v),l2KernelEvaluation_coeFn μ (k q) (hk q) v,
        l2KernelEvaluation_coeFn μ (k p) (hk p) v,l2KernelEvaluation_coeFn μ (k q-k p) hsub v]
        with x h1 h2 h3 h4
      unfold T at h1 ⊢
      rw [h1,Pi.sub_apply,h2,h3,h4,Pi.sub_apply,inner_sub_left]
    have hn : ‖hsub.toLp (k q-k p)‖=Real.sqrt (∫ x,D q x ∂μ) := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner _ _)]
      congr 1
      apply integral_congr_ae
      filter_upwards [hsub.coeFn_toLp] with x hx
      rw [inner_self_eq_norm_sq,hx]
      rfl
    rw [he,← hn,Lp.norm_toLp]
    exact opNorm_le_bound _ ENNReal.toReal_nonneg (l2KernelEvaluationLin_bound μ _ hsub)
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) hbound
  simpa only [D,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),integral_zero,Real.sqrt_zero]
    using (hD.tendsto p).sqrt

end HighDimPolya

end
end

/-! ## Quantum Parameter Family -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

variable {d K : ℕ} {P : Type*} [TopologicalSpace P] [MeasurableSpace P]

structure QuantumParameterFamily (d : ℕ) (P : Type*) [TopologicalSpace P] [MeasurableSpace P] where
  sym : P → IntegrableQuantumSymbol d
  bound : IntegrableQuantumSymbol d
  le : ∀ p ξ,(sym p).val ξ≤bound.val ξ
  cont : ∀ ξ,Continuous (fun p => (sym p).val ξ)
  joint : Measurable (fun x : P × Ambient d => (sym x.1).val x.2)

namespace QuantumParameterFamily
variable (F : QuantumParameterFamily d P) [FirstCountableTopology P] [OpensMeasurableSpace P]
  (ν : Measure P) [IsFiniteMeasure ν] (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
  (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) {l : ℝ} (hl : 0<l)

omit [OpensMeasurableSpace P] in
theorem continuous_unitFactor : Continuous (fun p => (F.sym p).unitFactor Ω R hR e) := by
  let a := gradientLiftDirection R e
  let k := fun p => rankOneMultiplierKernel Ω a (fun _ => 1) (F.sym p).val
  have hk (p) : MemLp (k p) 2 (angularFrequencyMeasure d) :=
    rankOneMultiplierKernel_memLp Ω a (continuous_gradientLiftDirection R e)
      (gradientLiftDirection_norm_sq R hR e) (fun _ => 1) _ measurable_const (by intro ξ; norm_num)
      (F.sym p).meas (F.sym p).nonneg (F.sym p).integrable
  refine continuous_l2KernelEvaluation_of_dominated _ k hk ?_ _
    (F.bound.integrable.const_mul (realVolume Ω)) ?_
  · intro ξ
    unfold k rankOneMultiplierKernel
    exact (Complex.continuous_ofReal.comp (continuous_const.mul (F.cont ξ).sqrt)).smul continuous_const
  · intro p ξ
    unfold k
    rw [rankOneMultiplierKernel_norm_sq Ω a (gradientLiftDirection_norm_sq R hR e) _ _
      (F.sym p).nonneg,one_pow,one_mul]
    exact mul_le_mul_of_nonneg_left (F.le p ξ) ENNReal.toReal_nonneg

include hl in
theorem integrable_unitCount : Integrable (fun p => (F.sym p).unitCount Ω R hR e l) ν := by
  let A := fun p => (F.sym p).unitFactor Ω R hR e
  have hc : Continuous A := F.continuous_unitFactor Ω R hR e
  have hm := measurable_pairedCompactCountAbove_of_continuous true
    (fun p => (adjoint (A p)).comp (A p)) (fun _ => l)
    ((adjoint.continuous.comp hc).clm_comp hc) continuous_const
    (fun p => ((F.sym p).unitFactor_compact Ω R hR e).clm_comp (adjoint (A p)))
    (fun p => (isPositive_adjoint_comp_self (A p)).isSelfAdjoint) (fun _ => hl)
  refine (integrable_const (F.bound.unitCount Ω R hR e l)).mono' ?_ ?_
  · exact ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hm).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (show 0 ≤ (F.sym p).unitCount Ω R hR e l from Nat.cast_nonneg _)]
  exact (F.sym p).unitCount_mono Ω R hR e _ (F.le p) hl

include hl in
omit [FirstCountableTopology P] [OpensMeasurableSpace P] [IsFiniteMeasure (volume.restrict Ω)] in
theorem integrable_freeCount :
    Integrable (fun p => (F.sym p).freeCount Ω (fun _ => 1) l) ν := by
  let f := fun x : P × Ambient d => (F.sym x.1).freeIndicator (fun _ => 1) l x.2
  have hm : Measurable f := by
    unfold f IntegrableQuantumSymbol.freeIndicator
    simp only [one_pow,mul_one]
    exact measurable_const.ite (measurableSet_le measurable_const F.joint) measurable_const
  let m := angularFrequencyMeasure d
  have hi (q : IntegrableQuantumSymbol d) := q.freeIndicator_integrable (fun _ => 1)
    measurable_const (by intro ξ; norm_num) hl
  have hn (p : P) : Integrable (fun ξ => f (p,ξ)) m := hi (F.sym p)
  apply Integrable.const_mul
  refine (integrable_const (∫ ξ,F.bound.freeIndicator (fun _ => 1) l ξ ∂m)).mono'
    (hm.stronglyMeasurable.integral_prod_right' (ν := m)).aestronglyMeasurable ?_
  filter_upwards with p
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hn p).norm (hi F.bound)
  intro ξ
  simp only [f,IntegrableQuantumSymbol.freeIndicator,one_pow,mul_one]
  split_ifs <;> norm_num
  linarith [F.le p ξ]

include hl in
theorem integrable_unitRelative :
    Integrable (fun p => (F.sym p).unitRelative Ω R hR e l) ν :=
  (F.integrable_unitCount ν Ω R hR e hl).sub (F.integrable_freeCount ν Ω hl)

end QuantumParameterFamily
end HighDimPolya

end
end

/-! ## Quantum Parameter Mask -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {d K : ℕ} {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
  (b : Ambient d → ℝ) (hm : Measurable b) (hb : ∀ ξ,|b ξ|≤1)

def IntegrableQuantumSymbol.mask (q : IntegrableQuantumSymbol d)
    (b : Ambient d → ℝ) (hm : Measurable b) (hb : ∀ ξ,|b ξ|≤1) : IntegrableQuantumSymbol d where
  val ξ := q.val ξ * b ξ^2
  meas := q.meas.mul (hm.pow_const 2)
  nonneg ξ := mul_nonneg (q.nonneg ξ) (sq_nonneg _)
  integrable := by
    apply q.integrable.mono' (q.meas.mul (hm.pow_const 2)).aestronglyMeasurable
    filter_upwards with ξ
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (q.nonneg ξ) (sq_nonneg _))]
    apply mul_le_of_le_one_right (q.nonneg ξ)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hb ξ)

def QuantumParameterFamily.mask (F : QuantumParameterFamily d P)
    (b : Ambient d → ℝ) (hm : Measurable b) (hb : ∀ ξ,|b ξ|≤1) : QuantumParameterFamily d P where
  sym p := (F.sym p).mask b hm hb
  bound := F.bound.mask b hm hb
  le p ξ := mul_le_mul_of_nonneg_right (F.le p ξ) (sq_nonneg (b ξ))
  cont ξ := (F.cont ξ).mul continuous_const
  joint := F.joint.mul ((hm.comp measurable_snd).pow_const 2)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : FlatPartitionSystem d ι)
  (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
  (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)
  (q : IntegrableQuantumSymbol d) (side : Bool) (i : ι)

theorem FlatPartitionSystem.sideWeight_nonneg (ξ : Ambient d) : 0≤S.sideWeight side i ξ := by
  cases side
  · exact (S.output_bounds ξ i).1
  · exact (S.input_bounds ξ i).1

theorem FlatPartitionSystem.partitionQuantumFactor_mask :
    S.partitionQuantumFactor Ω R hR e q side i =
    (q.mask _ (S.sideWeight_measurable side i) (S.sideWeight_bound side i)).unitFactor Ω R hR e := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [S.partitionQuantumFactor_coeFn Ω R hR e q side i v,
    (q.mask _ (S.sideWeight_measurable side i) (S.sideWeight_bound side i)).unitFactor_coeFn Ω R hR e v]
      with ξ h h'
  rw [h,h']
  simp only [IntegrableQuantumSymbol.mask,Real.sqrt_mul (q.nonneg ξ),
    Real.sqrt_sq (S.sideWeight_nonneg side i ξ),mul_comm (S.sideWeight side i ξ)]

theorem FlatPartitionSystem.sideRelative_mask (l : ℝ) :
    S.sideRelative Ω R hR e q side i l =
    (q.mask _ (S.sideWeight_measurable side i) (S.sideWeight_bound side i)).unitRelative Ω R hR e l := by
  unfold FlatPartitionSystem.sideRelative FlatPartitionSystem.sideCount IntegrableQuantumSymbol.unitRelative
  rw [S.partitionQuantumFactor_mask]
  simp only [IntegrableQuantumSymbol.unitCount,IntegrableQuantumSymbol.freeCount,
    IntegrableQuantumSymbol.freeIndicator,IntegrableQuantumSymbol.mask,one_pow,mul_one]

namespace QuantumParameterFamily
variable (F : QuantumParameterFamily d P) [FirstCountableTopology P] [OpensMeasurableSpace P]
  (ν : Measure P) [IsFiniteMeasure ν] {l : ℝ} (hl : 0<l)
include hl

theorem integrable_sideRelative :
    Integrable (fun p => S.sideRelative Ω R hR e (F.sym p) side i l) ν := by
  simp_rw [S.sideRelative_mask]
  exact (F.mask _ (S.sideWeight_measurable side i) (S.sideWeight_bound side i)).integrable_unitRelative
    ν Ω R hR e hl

theorem integrable_signedRelative (T : FlatCutTree d) :
    Integrable (fun p => T.signedRelative Ω R hR e (F.sym p) l) ν := by
  let S' := T.fromOne.program.evaluate
  exact (integrable_finsetSum _ (fun i _ => F.integrable_sideRelative S' Ω R hR e false i ν hl)).sub
    (integrable_finsetSum _ (fun i _ => F.integrable_sideRelative S' Ω R hR e true
      (T.runInput .initial () i) ν hl))
end QuantumParameterFamily
end HighDimPolya

end
end
