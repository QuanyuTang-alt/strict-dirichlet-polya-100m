/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Compact
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import StrictPolya.Random.Continuity
public import StrictPolya.Rows.BaseKernel
public import StrictPolya.Rows.Pointwise
public import StrictPolya.Trace.Uniform

/-! # Conditioning and the cost of the correction -/

/-! ## Joint continuity of the parabolic head weight -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Random
open Rows Multipliers
variable {d : ℕ}


theorem cont_Icc_integral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → ℝ → ℝ}
    (h : Continuous (fun p : X × Main => f p.1 p.2.val)) :
    Continuous (fun x => ∫ b in Icc (-1:ℝ) 1, f x b) := by
  let r := projIcc (-1:ℝ) 1 (by norm_num)
  have hr : Continuous r := continuous_projIcc
  let g (x : X) (b : ℝ) := f x (r b).val
  have hg : Continuous (Function.uncurry g) := h.comp (continuous_fst.prodMk (hr.comp continuous_snd))
  have hc := continuous_parametric_integral_of_continuous (μ := volume) hg
    (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  refine hc.congr fun x => setIntegral_congr_fun measurableSet_Icc (fun b hb => ?_)
  simp only [g,r,projIcc_of_mem _ hb]

theorem profile_cont {X : Type*} [TopologicalSpace X] {t T c : ℝ} (hd : HeadData t T c)
    {x b s : X → ℝ} (hx : Continuous x) (hb : Continuous b) (hs : Continuous s)
    (hx' : ∀ p, x p ∈ Icc c 2.4) (hb' : ∀ p, b p ∈ Icc (-1:ℝ) 1) :
    Continuous (fun p => parabolicProfile t (b p) (x p) (s p)) := by
  have hu := continuousOn_univ.mp (parabolicCoeff_continuous 0.35 t hb.continuousOn hx.continuousOn)
  have hv := continuousOn_univ.mp (parabolicCoeff_continuous 2 t hb.continuousOn hx.continuousOn)
  have hf (k : ℝ) := Real.continuous_exp.comp ((continuous_const (y := k)).mul hs)
  have h1 := ((continuous_const (y := (0.938:ℝ))).mul hu).mul (hf (-0.35))
  have h2 := ((continuous_const (y := (0.062:ℝ))).mul hv).mul (hf (-2))
  refine (h1.add h2).inv₀ ?_
  intro p
  dsimp only [Pi.mul_apply,Pi.add_apply,Function.comp_apply]
  have h1 := hd.coeff_slow (hx' p) (hb' p)
  have h2 := hd.coeff_fast (hx' p) (hb' p)
  positivity

theorem head_cont {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {t T c : ℝ} (hd : HeadData t T c)
    {x e M : X → ℝ} {s : X → ℝ → ℝ} (hx : Continuous x) (he : Continuous e)
    (hm : Continuous M) (hs : Continuous (fun p : X × Main => s p.1 p.2.val))
    (hx' : ∀ p, x p ∈ Icc c 2.4) (he' : ∀ p, -0.00025 ≤ e p) (hm' : ∀ p, 0 < M p) :
    Continuous (fun p => headWeight t (x p) (e p) (M p) (s p)) := by
  unfold headWeight
  apply continuous_const.mul
  apply cont_Icc_integral
  have hb : Continuous (fun p : X × Main => p.2.val) := continuous_subtypeVal.comp continuous_snd
  have hp := profile_cont hd (hx.comp continuous_fst) hb hs (fun p => hx' p.1)
    (fun p => p.2.property)
  exact ((parabolicWeight_continuous.comp hb).mul hp).div
    ((((hx.comp continuous_fst).add (continuous_const.mul hb)).add
      (he.comp continuous_fst)).mul (hm.comp continuous_fst))
    (fun p => (mul_pos (hd.translated_pos (hx' p.1).1 p.2.property (he' p.1)) (hm' p.1)).ne')

end Random
end StrictPolya
end
end

/-! ## The shift-dependent cost and its expectation -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 180000

namespace Random
open Rows Multipliers
variable {d : ℕ}


variable (hd : 100000000 ≤ d) (i : Index (4*d))

def cost (ω : Sample d) : C(carrier hd i,ℝ) := (line hd i ω).costMap

theorem cost_head {k : Fin (4*d)} (hk : firstList k = true) (hj : (axis k).val < 1500)
    (ω : Sample d) (ξ : carrier hd (some k)) :
    cost hd (some k) ω ξ = headWeight (shiftWidth d (axis k)) (signedCoord k ξ.val)
      (signedCoord k (line hd (some k) ω).ρ) (gamma hd (some k) ξ)
      (fun b => (line hd (some k) ω).raw b ξ.val) := by
  simp only [cost,Line.costMap,dite_eq_left hk,dite_eq_left hj]
  exact ((line hd (some k) ω).head hk hj).weight_apply _

theorem cost_cont : Continuous (cost hd i) := by
  cases i with
  | none =>
    exact continuous_const (X := Sample d)
      (y := ContinuousMap.const (carrier hd none) (lateWeight d))
  | some k =>
    by_cases hk : firstList k = true
    · by_cases hj : (axis k).val < 1500
      · apply ContinuousMap.continuous_of_continuous_uncurry
        simp only [cost_head hd hk hj]
        refine head_cont (headData_of_index d hj)
          ((signed_cont k).comp (continuous_subtypeVal.comp continuous_snd))
          ((signed_cont k).comp ((line_cont hd _).comp continuous_fst))
          ((gamma hd _).continuous.comp continuous_snd) ?_
          (fun p => carrier_first hk p.2.property)
          (fun p => (line hd (some k) p.1).residual_le.1)
          (fun p => gamma_pos (hd := hd) (i := some k) p.2)
        have hl := (line_cont hd (some k)).comp
          (continuous_fst (X := Sample d) (Y := carrier hd (some k)))
        exact (radialGap_continuous d).comp
          ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).add
            ((hl.comp continuous_fst).add
            ((delta_cont (some k)).comp (continuous_subtypeVal.comp continuous_snd))))
      · unfold cost
        simp only [Line.costMap,dite_eq_left hk,dite_eq_right hj]
        exact continuous_const (X := Sample d)
          (y := ContinuousMap.const (carrier hd (some k)) (if (axis k).val < earlyLength d then
            earlyWeight (axis k) else lateWeight d))
    · unfold cost
      simp only [Line.costMap,dite_eq_right hk]
      exact continuous_const (X := Sample d)
        (y := ContinuousMap.const (carrier hd (some k)) (lateWeight d))

theorem cost_pos (ω : Sample d) (ξ : carrier hd i) : 0 < cost hd i ω ξ :=
  (line hd i ω).costMap_pos ξ

theorem cost_integrable : Integrable (cost hd i) (law d) :=
  (cost_cont hd i).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem cost_minimum :
    ∃ a : ℝ, 0 < a ∧ ∀ (ω : Sample d) (ξ : carrier hd i), a ≤ cost hd i ω ξ := by
  have hc : Continuous (fun p : Sample d × carrier hd i => cost hd i p.1 p.2) :=
    ((cost_cont hd i).comp continuous_fst).eval continuous_snd
  obtain ⟨a,ha,h⟩ := isCompact_univ.exists_forall_le' hc.continuousOn
    (fun p _ => cost_pos hd i p.1 p.2)
  exact ⟨a,ha,fun ω ξ => h (ω,ξ) trivial⟩

theorem w_apply (ω : Sample d) (ξ : Ambient d) : w hd i ω ξ =
    if h : ξ ∈ Rows.support i then cost hd i ω ⟨ξ,in_carrier hd h⟩ else 0 :=
  (line hd i ω).weight_apply ξ

theorem w_op (ω : Sample d) :
    (w hd i ω).op = (Line.mask i).op * actR _ (cost hd i ω) * (Line.mask i).op := by
  rw [w,Line.weight,RealSymbol.op_mul,RealSymbol.op_mul,actR_eq]; rfl

theorem w_cont : Continuous (fun ω => (w hd i ω).op) := by
  simp_rw [w_op]
  exact (continuous_const.mul ((actR _).continuous.comp (cost_cont hd i))).mul continuous_const

def meanMap : C(carrier hd i,ℝ) := ∫ ω, cost hd i ω ∂law d

theorem meanMap_apply (ξ : carrier hd i) :
    meanMap hd i ξ = ∫ ω, cost hd i ω ξ ∂law d :=
  ((ContinuousMap.evalCLM ℝ ξ).integral_comp_comm (cost_integrable hd i)).symm

theorem meanMap_pos (ξ : carrier hd i) : 0 < meanMap hd i ξ := by
  obtain ⟨a,ha,h⟩ := cost_minimum hd i
  rw [meanMap_apply]
  have hi := (ContinuousMap.evalCLM ℝ ξ).integrable_comp (cost_integrable hd i)
  exact lt_of_lt_of_le ha (by
    simpa using integral_mono (integrable_const a) hi (fun ω => h ω ξ))

def wbar : RealSymbol d :=
  Line.mask i * realSymbol (meanMap hd i) * Line.mask i

theorem wbar_apply (ξ : Ambient d) : wbar hd i ξ = ∫ ω, w hd i ω ξ ∂law d := by
  simp_rw [w_apply]
  change (if ξ ∈ Rows.support i then (1:ℝ) else 0) * Multipliers.extend (meanMap hd i) ξ *
    (if ξ ∈ Rows.support i then 1 else 0) = _
  by_cases h : ξ ∈ Rows.support i
  · simp only [ite_eq_left h,dite_eq_left h,one_mul,mul_one,
      extend_mem _ (in_carrier hd h),meanMap_apply]
  · simp [h]

theorem wbar_support (ξ : Ambient d) : wbar hd i ξ =
    if h : ξ ∈ Rows.support i then meanMap hd i ⟨ξ,in_carrier hd h⟩ else 0 := by
  rw [wbar_apply]
  simp_rw [w_apply]
  by_cases h : ξ ∈ Rows.support i <;> simp [h,meanMap_apply]

theorem wbar_nonneg (ξ : Ambient d) : 0 ≤ wbar hd i ξ := by
  rw [wbar_apply]
  exact integral_nonneg fun ω => w_nonneg _ _ _ _

theorem wbar_pos {ξ : Ambient d} (h : ξ ∈ Rows.support i) : 0 < wbar hd i ξ := by
  rw [wbar_support,dite_eq_left h]; exact meanMap_pos _ _ _

theorem wbar_op : (wbar hd i).op = ∫ ω, (w hd i ω).op ∂law d := by
  simp_rw [w_op]
  have hf : Integrable (fun ω => actR _ (cost hd i ω)) (law d) :=
    (actR _).integrable_comp (cost_integrable hd i)
  rw [wbar,RealSymbol.op_mul,RealSymbol.op_mul,← actR_eq,
    integral_mul_const_of_integrable (hf.const_mul (Line.mask i).op),
    integral_const_mul_of_integrable hf, (actR _).integral_comp_comm (cost_integrable hd i)]
  rfl

end Random
end StrictPolya
end
end

/-! ## Integrability of the inclusive count on compact parameter spaces -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000
set_option synthInstance.maxHeartbeats 180000

namespace Random
open Rows Multipliers
variable {d : ℕ}


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type*} [TopologicalSpace X] {A : X → H →L[ℂ] H} {l : X → ℝ}

theorem count_upperSemi (h : Continuous A) (hl : Continuous l) (hc : ∀ x, IsCompactOperator (A x))
    (hs : ∀ x, IsSelfAdjoint (A x)) (hp : ∀ x, 0 < l x) :
    UpperSemicontinuous (fun x => compactInclusiveCount (A x) (l x)) := by
  intro x m hm
  obtain ⟨r,hr,hsr,he,_⟩ := exists_pairedCompactCountAbove_oneSided (A x) (hc x) (hs x) (hp x)
  have hf : ∀ᶠ y in 𝓝 x, ‖A y - A x‖ < r/2 :=
    (((h.sub continuous_const).norm.continuousAt (x := x)).eventually_lt continuousAt_const)
      (by change ‖A x-A x‖ < r/2; rw [sub_self,norm_zero]; exact half_pos hr)
  have hg : ∀ᶠ y in 𝓝 x, l x-r/2 < l y :=
    continuousAt_const.eventually_lt hl.continuousAt (by linarith)
  filter_upwards [hf,hg] with y hy hy'
  have t := pairedCompactCountAbove_le_of_norm_sub_le true (A y) (A x)
    (hc y) (hc x) (hs y) (hs x) (hp y) (sub_pos.mpr hsr) hy.le (by linarith)
  rw [he _ ⟨le_rfl,sub_le_self _ hr.le⟩] at t
  exact t.trans_lt hm

theorem count_bounded [CompactSpace X] (h : Continuous A) (hl : Continuous l)
    (hc : ∀ x, IsCompactOperator (A x)) (hs : ∀ x, IsSelfAdjoint (A x)) (hp : ∀ x, 0 < l x) :
    ∃ n : ℕ, ∀ x, compactInclusiveCount (A x) (l x) < n := by
  let f (x : X) := compactInclusiveCount (A x) (l x)
  have ho := (count_upperSemi h hl hc hs hp).isOpen_preimage
  obtain ⟨n,hn⟩ := isCompact_univ.elim_directed_cover (fun n => f ⁻¹' Iio n) ho
    (fun x _ => mem_iUnion.mpr ⟨(f x).succ,Nat.lt_succ_self _⟩)
    (fun a b => ⟨max a b,preimage_mono (Iio_subset_Iio (le_max_left _ _)),
      preimage_mono (Iio_subset_Iio (le_max_right _ _))⟩)
  exact ⟨n,fun x => hn (mem_univ x)⟩

theorem count_integrable [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (h : Continuous A) (hl : Continuous l)
    (hc : ∀ x, IsCompactOperator (A x)) (hs : ∀ x, IsSelfAdjoint (A x)) (hp : ∀ x, 0 < l x) :
    Integrable (fun x => (compactInclusiveCount (A x) (l x) : ℝ)) μ := by
  have hm := measurable_pairedCompactCountAbove_of_continuous true A l h hl hc hs hp
  obtain ⟨n,hn⟩ := count_bounded h hl hc hs hp
  refine (integrable_const (n:ℝ)).mono'
    (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hm).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (hn x).le

end Random
end StrictPolya
end
end

/-! ## Conditional average on the full shift space -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Random
open Rows Multipliers
variable {d : ℕ}

open Average

def Indep {X : Type*} (i : Index (4*d)) (f : Sample d → X) : Prop :=
  ∀ ω b, f (set i ω b) = f ω

theorem indep_const {X : Type*} (i : Index (4*d)) (x : X) : Indep i (fun _ => x) :=
  fun _ _ => rfl

variable (hd : 100000000 ≤ d) (i : Index (4*d)) {A B : Sample d → ScalarOp d}

def mat (A : Sample d → ScalarOp d) (ω : Sample d) :=
  T hd i ω * A ω * T hd i ω

def n (A : Sample d → ScalarOp d) (y : ℝ) (ω : Sample d) : ℝ :=
  compactInclusiveCount (mat hd i A ω) y

theorem mat_set (h : Indep i A) (ω : Sample d) (b : Main) :
    mat hd i A (set i ω b) = (line hd i ω).family.mat (A ω) b.val := by
  rw [mat,T,top_eq,← (line hd i ω).family_apply,h ω b]
  rfl

theorem mat_cont (h : Continuous A) : Continuous (mat hd i A) :=
  ((T_cont hd i).mul h).mul (T_cont hd i)

theorem n_integrable (h : Continuous A) (ha : ∀ ω, Nuclear (A ω))
    (hs : ∀ ω, IsSelfAdjoint (A ω)) {y : ℝ} (hy : 0 < y) :
    Integrable (n hd i A y) (law d) :=
  count_integrable (mat_cont hd i h) continuous_const
    (fun ω => (((ha ω).mul_left _).mul_right _).compact)
    (fun ω => sandwich_sa (T_sa hd i ω) (hs ω)) (fun _ => hy)

def price (B : Sample d → ScalarOp d) (ω : Sample d) :=
  (tr ((w hd i ω).op * B ω)).re

theorem conditional_order (hA : Indep i A) (hB : Indep i B)
    (ha : ∀ ω, Nuclear (A ω)) (hb : ∀ ω, Nuclear (B ω))
    (hs : ∀ ω, IsSelfAdjoint (A ω)) (hp : ∀ ω, (B ω).IsPositive) (ω : Sample d) :
    (∫ b, (n hd i (A+B) 1 (set i ω b) - n hd i A 1 (set i ω b)) ∂mainLaw) ≤
    price hd i B ω := by
  have h : Indep i (A+B) := fun ω b => by simp only [Pi.add_apply,hA ω b,hB ω b]
  have he := (line hd i ω).family.order (line hd i ω).criterion.1
    (ha ω) (hb ω) (hs ω) (hp ω)
  rw [← main_integral] at he
  simp only [n,mat_set hd i h,mat_set hd i hA,Pi.add_apply]
  exact he

theorem order (hA : Indep i A) (hB : Indep i B)
    (ha : ∀ ω, Nuclear (A ω)) (hb : ∀ ω, Nuclear (B ω))
    (hs : ∀ ω, IsSelfAdjoint (A ω)) (hp : ∀ ω, (B ω).IsPositive)
    (hi : Integrable (n hd i (A+B) 1 - n hd i A 1) (law d))
    (hw : Integrable (price hd i B) (law d)) :
    (∫ ω, (n hd i (A+B) 1 ω - n hd i A 1 ω) ∂law d) ≤
      ∫ ω, price hd i B ω ∂law d := by
  exact (condition hi i).trans_le (integral_mono (condition_integrable hi i) hw
    (conditional_order hd i hA hB ha hb hs hp))

variable {D E : ScalarOp d}

theorem price_integrable (he : Nuclear E) :
    Integrable (price hd i (fun _ => E)) (law d) :=
  (((traceFun he).continuous.comp (w_cont hd i)).re).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem integral_price (he : Nuclear E) :
    (∫ ω, price hd i (fun _ => E) ω ∂law d) = (tr ((wbar hd i).op * E)).re := by
  rw [wbar_op]
  exact (Complex.reCLM.comp ((traceFun he).restrictScalars ℝ)).integral_comp_comm
    ((w_cont hd i).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem order_const (ha : Nuclear D) (hb : Nuclear E) (hs : IsSelfAdjoint D) (hp : E.IsPositive) :
    (∫ ω, (n hd i (fun _ => D+E) 1 ω - n hd i (fun _ => D) 1 ω) ∂law d) ≤
      (tr ((wbar hd i).op * E)).re := by
  rw [← integral_price hd i hb]
  refine order hd i (indep_const i D) (indep_const i E)
    (fun _ => ha) (fun _ => hb) (fun _ => hs) (fun _ => hp) ?_ (price_integrable hd i hb)
  exact (n_integrable hd i continuous_const (fun _ => ha.add hb)
    (fun _ => hs.add hp.isSelfAdjoint) zero_lt_one).sub
    (n_integrable hd i continuous_const (fun _ => ha) (fun _ => hs) zero_lt_one)

def testOp (g : ℝ → ℝ) (D : ScalarOp d) (ω : Sample d) :=
  T hd i ω * cfc (p := IsSelfAdjoint) g (mat hd i (fun _ => D) ω) * T hd i ω

theorem testOp_cont {g : ℝ → ℝ} (hs : IsSelfAdjoint D) (hg : Continuous g) :
    Continuous (testOp hd i g D) := by
  have hf : Continuous (fun ω => cfc (p := IsSelfAdjoint) g (mat hd i (fun _ => D) ω)) :=
    continuousOn_univ.mp (ContinuousOn.cfc_of_mem_nhdsSet g Filter.univ_mem
      (mat_cont hd i continuous_const).continuousOn
      (fun ω _ => sandwich_sa (T_sa hd i ω) hs) hg.continuousOn)
  exact ((T_cont hd i).mul hf).mul (T_cont hd i)

theorem spectral_trace {g : ℝ → ℝ} {C a : ℝ} (ha : Nuclear D) (hs : IsSelfAdjoint D)
    (hg : Test g C) (ha' : 0 < a) (hzero : ∀ y, y < a → g y = 0)
    (hb : Nuclear E) (hp : E.IsPositive) (ω : Sample d) :
    (∫ b, (tr (testOp hd i g D (set i ω b) * E)).re ∂mainLaw) ≤
      (∫ y, g y / y) * (tr ((w hd i ω).op*E)).re := by
  have he := (line hd i ω).family.spectral_trace (line hd i ω).criterion
    ha hs hg ha' hzero hb hp
  rw [← main_integral] at he
  have h (b : Main) :
      testOp hd i g D (set i ω b) = (line hd i ω).family.testOp g D b.val := by
    rw [testOp,mat_set hd i (indep_const i D),T,top_eq,← (line hd i ω).family_apply]
    rfl
  simp_rw [h]
  exact he

end Random
end StrictPolya
end
end

/-! ## Weighted counts on the orthogonal sum -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Random
open Rows Multipliers
variable {d : ℕ}


variable {m : ℕ} {X : Type*} [TopologicalSpace X]

theorem block_sum (B : Index m → ScalarOp d) :
    pairedFiniteBlockDiagonal B = ∑ i,
      (pairedFiniteBlockInclusion (blocks := fun _ : Index m => Frequency d) i).comp
        ((B i).comp (PiLp.proj 2 _ i)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp [-Fintype.sum_option]

theorem continuous_block {B : X → Index m → ScalarOp d} (h : ∀ i, Continuous (fun x => B x i)) :
    Continuous (fun x => pairedFiniteBlockDiagonal (B x)) := by
  simp_rw [block_sum]
  apply continuous_finsetSum
  intro i _
  exact continuous_const.clm_comp ((h i).clm_comp continuous_const)

theorem continuous_entry {A : X → Operator d m} (hc : Continuous A) (i j : Index m) :
    Continuous (fun x => pairedFiniteBlockEntry (A x) i j) :=
  continuous_const.clm_comp (hc.clm_comp continuous_const)

theorem positive_entry {A : Operator d m} (h : A.IsPositive) (i : Index m) :
    (pairedFiniteBlockEntry A i i).IsPositive := by
  have hp := h.conj_adjoint (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Index m => Frequency d) i)
  rw [adjoint_proj] at hp
  exact hp

theorem entry_weighted (B : Index m → ScalarOp d) (A : Operator d m) (i j : Index m) :
    pairedFiniteBlockEntry (pairedFiniteBlockDiagonal B * A * pairedFiniteBlockDiagonal B) i j =
      B i * pairedFiniteBlockEntry A i j * B j := by
  apply ContinuousLinearMap.ext
  intro x
  have he : pairedFiniteBlockDiagonal B (pairedFiniteBlockInclusion j x) =
      pairedFiniteBlockInclusion j (B j x) := by
    apply PiLp.ext
    intro k
    rw [pairedFiniteBlockDiagonal_apply,pairedFiniteBlockInclusion_apply,
      pairedFiniteBlockInclusion_apply,PiLp.single_apply,PiLp.single_apply]
    split
    · subst k; rfl
    · rw [map_zero]
  simp only [pairedFiniteBlockInclusion_apply] at he
  rw [pairedFiniteBlockEntry_apply]
  simp only [ContinuousLinearMap.mul_def,comp_apply,he,pairedFiniteBlockDiagonal_apply,
    pairedFiniteBlockEntry_apply]

abbrev Big (d : ℕ) := Operator d (4*d)

def diag (i : Index (4*d)) (D : Sample d → Big d) (ω : Sample d) :=
  pairedFiniteBlockEntry (D ω) i i

def sumT (hd : 100000000 ≤ d) (ω : Sample d) :=
  (realized hd ω).weights.T (system d)

variable (hd : 100000000 ≤ d) {D E : Sample d → Big d}

theorem sumT_cont : Continuous (sumT hd) :=
  continuous_block (B := fun ω i => T hd i ω) (T_cont hd)

def N (D : Sample d → Big d) (y : ℝ) (ω : Sample d) : ℝ :=
  (realized hd ω).weights.count (system d) (D ω) y

theorem N_integrable (h : Continuous D) (hc : ∀ ω, IsCompactOperator (D ω))
    (hs : ∀ ω, IsSelfAdjoint (D ω)) {y : ℝ} (hy : 0 < y) :
    Integrable (N hd D y) (law d) :=
  count_integrable (((sumT_cont hd).mul h).mul (sumT_cont hd)) continuous_const
    (fun ω => (realized hd ω).weights.weighted_compact _ (hc ω))
    (fun ω => (realized hd ω).weights.weighted_selfAdjoint _ (hs ω)) (fun _ => hy)

theorem N_diagonal (hc : ∀ ω, IsCompactOperator (D ω))
    (hs : ∀ ω, IsSelfAdjoint (D ω)) (h : ∀ ω, diagonal (D ω) = D ω) {y : ℝ}
    (hy : 0 < y) (ω : Sample d) :
    N hd D y ω = ∑ i, n hd i (diag i D) y ω := by
  unfold N
  conv_lhs => rw [← h ω,(realized hd ω).weights.count_diagonal _ (hc ω) (hs ω) hy]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Weights.T,entry_weighted]
  rfl

theorem diag_add (i : Index (4*d)) (D E : Sample d → Big d) :
    diag i (D+E) = diag i D + diag i E := by
  ext1 ω
  simp only [diag,Pi.add_apply,entry_add]

theorem diagonal_add (A B : Operator d m) : diagonal (A+B) = diagonal A + diagonal B := by
  simp only [Rows.diagonal,entry_add,← map_add]; rfl

theorem diagonal_idem (A : Operator d m) : diagonal (diagonal A) = diagonal A := by
  unfold Rows.diagonal
  congr 1
  funext i
  exact (entry_diagonal A i i).trans (ite_eq_left rfl)

def totalPrice (B : Big d) : ℝ :=
  ∑ i, (tr ((wbar hd i).op * pairedFiniteBlockEntry B i i)).re

end Random
end StrictPolya
end
end

/-! ## Cost of adding a positive diagonal increment -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Random
open Rows Multipliers
variable {d : ℕ}


variable (hd : 100000000 ≤ d) {D E : Sample d → Big d}

def expenditure (E : Sample d → Big d) (ω : Sample d) :=
  ∑ i, price hd i (diag i E) ω

theorem N_difference (hD : ∀ ω, Rows.diagonal (D ω) = D ω)
    (hE : ∀ ω, Rows.diagonal (E ω) = E ω)
    (ha : ∀ ω, Nuclear (D ω)) (hb : ∀ ω, Nuclear (E ω))
    (hs : ∀ ω, IsSelfAdjoint (D ω)) (hp : ∀ ω, (E ω).IsPositive) (ω : Sample d) :
    N hd (D+E) 1 ω - N hd D 1 ω =
      ∑ i, (n hd i (diag i D + diag i E) 1 ω - n hd i (diag i D) 1 ω) := by
  have hsum (ω : Sample d) : Rows.diagonal ((D+E) ω) = (D+E) ω := by
    rw [Pi.add_apply,diagonal_add,hD,hE]
  rw [N_diagonal hd (D := D+E) (fun ω => ((ha ω).add (hb ω)).compact)
      (fun ω => (hs ω).add (hp ω).isSelfAdjoint) hsum zero_lt_one,
    N_diagonal hd (fun ω => (ha ω).compact) hs hD zero_lt_one,← Finset.sum_sub_distrib]
  simp only [diag_add]

theorem increase (hD : ∀ ω, Rows.diagonal (D ω) = D ω)
    (hE : ∀ ω, Rows.diagonal (E ω) = E ω)
    (ha : ∀ ω, Nuclear (D ω)) (hb : ∀ ω, Nuclear (E ω))
    (hs : ∀ ω, IsSelfAdjoint (D ω)) (hp : ∀ ω, (E ω).IsPositive)
    (hA : ∀ i, Indep i (diag i D)) (hB : ∀ i, Indep i (diag i E))
    (hi : ∀ i, Integrable (n hd i (diag i D + diag i E) 1 - n hd i (diag i D) 1) (law d))
    (hw : ∀ i, Integrable (price hd i (diag i E)) (law d)) :
    (∫ ω, N hd (D+E) 1 ω - N hd D 1 ω ∂law d) ≤ ∫ ω, expenditure hd E ω ∂law d := by
  simp_rw [N_difference hd hD hE ha hb hs hp,expenditure]
  rw [integral_finsetSum (f := fun i ω => n hd i (diag i D + diag i E) 1 ω -
    n hd i (diag i D) 1 ω) _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hw i)]
  exact Finset.sum_le_sum fun i _ => order hd i (hA i) (hB i)
    (fun ω => entry_nuclear (ha ω) i i) (fun ω => entry_nuclear (hb ω) i i)
    (fun ω => entry_selfAdjoint (hs ω) i) (fun ω => positive_entry (hp ω) i)
    (hi i) (hw i)

variable {A B : Big d}

theorem integral_expenditure (hb : Nuclear B) :
    (∫ ω, expenditure hd (fun _ => B) ω ∂law d) = totalPrice hd B := by
  unfold expenditure totalPrice diag
  rw [integral_finsetSum _ (fun i _ => price_integrable hd i (entry_nuclear hb i i))]
  exact Finset.sum_congr rfl fun i _ => integral_price hd i (entry_nuclear hb i i)

theorem increase_const (hD : Rows.diagonal A = A) (hE : Rows.diagonal B = B)
    (ha : Nuclear A) (hb : Nuclear B) (hs : IsSelfAdjoint A) (hp : B.IsPositive) :
    (∫ ω, N hd (fun _ => A+B) 1 ω - N hd (fun _ => A) 1 ω ∂law d) ≤ totalPrice hd B := by
  rw [← integral_expenditure hd hb]
  apply increase hd (D := fun _ => A) (E := fun _ => B) (fun _ => hD) (fun _ => hE)
    (fun _ => ha) (fun _ => hb) (fun _ => hs) (fun _ => hp)
    (fun i => indep_const i _) (fun i => indep_const i _)
  · intro i
    have sa := entry_selfAdjoint hs i
    have sb := (positive_entry hp i).isSelfAdjoint
    have ea := entry_nuclear ha i i
    have eb := entry_nuclear hb i i
    exact (n_integrable hd i continuous_const (fun _ => ea.add eb)
      (fun _ => sa.add sb) zero_lt_one).sub
      (n_integrable hd i continuous_const (fun _ => ea) (fun _ => sa) zero_lt_one)
  · exact fun i => price_integrable hd i (entry_nuclear hb i i)

theorem totalPrice_add (ha : Nuclear A) (hb : Nuclear B) :
    totalPrice hd (A+B) = totalPrice hd A + totalPrice hd B := by
  unfold totalPrice
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry_add,mul_add,tr_add ((entry_nuclear ha i i).mul_left _)
    ((entry_nuclear hb i i).mul_left _),Complex.add_re]

end Random
end StrictPolya
end
end

/-! ## Measurability of trace-class families, traces and inclusive counts -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000
set_option synthInstance.maxHeartbeats 180000

namespace Random
open Rows Multipliers
variable {d : ℕ}

open TopologicalSpace InnerProductSpace

theorem frequency_second : SecondCountableTopology (Frequency d) := by
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact Lp.SecondCountableTopology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] {ι : Type} {A : X → H →L[ℂ] H}

theorem on_subset {Y : Type*} [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    {p : Y → Prop} {f : X → Y} (h : StronglyMeasurable f) (hp : ∀ x, p (f x))
    {g : Subtype p → ℕ} (hg : UpperSemicontinuous g) :
    Measurable (fun x => g ⟨f x,hp x⟩) := by
  let : MeasurableSpace Y := borel _
  let : BorelSpace Y := ⟨rfl⟩
  have h' : Measurable (fun x => (⟨f x,hp x⟩ : Subtype p)) := h.measurable.subtype_mk
  exact hg.measurable.comp h'

theorem measurable_count (h : StronglyMeasurable A) (hc : ∀ x, IsCompactOperator (A x))
    (hs : ∀ x, IsSelfAdjoint (A x)) {y : ℝ} (hp : 0 < y) :
    Measurable (fun x => (compactInclusiveCount (A x) y : ℝ)) := by
  let S := {B : H →L[ℂ] H // IsCompactOperator B ∧ IsSelfAdjoint B}
  have hm : UpperSemicontinuous (fun B : S => compactInclusiveCount B.val y) :=
    count_upperSemi continuous_subtypeVal continuous_const
      (fun B => B.2.1) (fun B => B.2.2) (fun _ => hp)
  have hn := on_subset (p := fun B : H →L[ℂ] H => IsCompactOperator B ∧ IsSelfAdjoint B)
    h (fun x => ⟨hc x,hs x⟩) hm
  exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hn

omit [CompleteSpace H] in
theorem basis_countable [SecondCountableTopology H] (b : HilbertBasis ι ℂ H) : Countable ι := by
  obtain ⟨f,hf⟩ := exists_dense_seq H
  choose g hg using fun i => Metric.denseRange_iff.mp hf (b i) (1/2) (by norm_num)
  apply Function.Injective.countable (f := g)
  intro i j he
  by_contra hne
  have h := dist_triangle_right (b i) (b j) (f (g j))
  have hi := hg i
  rw [he] at hi
  have hd : dist (b i) (b j) < 1 := by linarith [hg j]
  rw [dist_eq_norm] at hd
  have hs := norm_sub_sq (𝕜 := ℂ) (b i) (b j)
  rw [b.orthonormal.inner_eq_zero hne,b.orthonormal.norm_eq_one,b.orthonormal.norm_eq_one,
    map_zero] at hs
  nlinarith [norm_nonneg (b i - b j)]

omit [CompleteSpace H] in
theorem rank_sandwich (x y : H) (B : H →L[ℂ] H) :
    rankOne ℂ x x * B * rankOne ℂ y y = ⟪x,B y⟫_ℂ • rankOne ℂ x y := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.mul_def,comp_apply,rankOne_apply,smul_apply,map_smul,
    smul_smul]
  rw [mul_comm]

theorem section_measurable (b : HilbertBasis ι ℂ H)
    (h : ∀ v u, Measurable (fun x => ⟪v,A x u⟫_ℂ)) (s : Finset ι) :
    StronglyMeasurable (fun x =>
      pairedBasisProjection b s * A x * pairedBasisProjection b s) := by
  simp_rw [pairedBasisProjection_eq_rankOne_sum,Finset.sum_mul,Finset.mul_sum,rank_sandwich]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ => Finset.stronglyMeasurable_fun_sum _ fun j _ =>
    (h (b i) (b j)).stronglyMeasurable.smul stronglyMeasurable_const

theorem of_elements [SecondCountableTopology H] (ha : ∀ x, Nuclear (A x))
    (h : ∀ v u, Measurable (fun x => ⟪v,A x u⟫_ℂ)) : StronglyMeasurable A := by
  obtain ⟨ι,b⟩ : ∃ ι : Type, Nonempty (HilbertBasis ι ℂ H) := ⟨_,⟨referenceBasis H⟩⟩
  let a := Classical.choice b
  let := basis_countable a
  let c := pairedCountableSection ι
  refine stronglyMeasurable_of_tendsto atTop (fun n => section_measurable a h (c n)) ?_
  apply tendsto_pi_nhds.mpr
  intro x
  exact tendsto_pairedBasisProjection_double_of_trace (A x) a a (ha x).traceClass c c
    (tendsto_pairedCountableSection _) (tendsto_pairedCountableSection _)

theorem measurable_tr [SecondCountableTopology H] (h : StronglyMeasurable A)
    (ha : ∀ x, Nuclear (A x)) : Measurable (fun x => tr (A x)) := by
  obtain ⟨ι,b⟩ : ∃ ι : Type, Nonempty (HilbertBasis ι ℂ H) := ⟨_,⟨referenceBasis H⟩⟩
  let a := Classical.choice b
  let := basis_countable a
  let g (n : ℕ) (x : X) := ∑ i ∈ pairedCountableSection ι n, ⟪a i,A x (a i)⟫_ℂ
  refine measurable_of_tendsto_metrizable (f := g) (fun n => ?_) ?_
  · apply Finset.measurable_fun_sum
    intro i _
    have hc : Continuous (fun L : H →L[ℂ] H => ⟪a i,L (a i)⟫_ℂ) := by fun_prop
    exact (hc.comp_stronglyMeasurable h).measurable
  apply tendsto_pi_nhds.mpr
  exact fun x => (hasSum_tr (ha x) a).comp (tendsto_pairedCountableSection ι)

end Random
end StrictPolya
end
end

/-! ## Measurability and uniform bounds needed for finite-dimensional averaging -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Random
open Rows Multipliers
variable {d : ℕ}

variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {X : Type*} [MeasurableSpace X]

structure Controlled (A : X → H →L[ℂ] G) : Prop where
  meas : StronglyMeasurable A
  uniform : UniformNuclear A

namespace Controlled
variable {A B : X → H →L[ℂ] G}

section Algebra
omit [CompleteSpace H] [CompleteSpace G]

theorem nuclear (h : Controlled A) (x : X) : Nuclear (A x) := h.uniform.atPoint x

theorem const {D : H →L[ℂ] G} (h : Nuclear D) : Controlled (fun _ : X => D) :=
  ⟨stronglyMeasurable_const,.const h⟩

theorem zero : Controlled (0 : X → H →L[ℂ] G) := const Nuclear.zero

theorem add (ha : Controlled A) (hb : Controlled B) : Controlled (A+B) :=
  ⟨ha.meas.add hb.meas,ha.uniform.add hb.uniform⟩

theorem sum {ι : Type*} [Fintype ι] {S : ι → X → H →L[ℂ] G}
    (h : ∀ i, Controlled (S i)) : Controlled (fun x => ∑ i, S i x) :=
  ⟨Finset.stronglyMeasurable_fun_sum _ fun i _ => (h i).meas, .sum fun i => (h i).uniform⟩

end Algebra

omit [CompleteSpace H] in
theorem post (ha : Controlled A) {S : X → G →L[ℂ] K} {M : ℝ}
    (hm : StronglyMeasurable S) (hM : 0 ≤ M) (hs : ∀ x, ‖S x‖ ≤ M) :
    Controlled (fun x => (S x).comp (A x)) :=
  ⟨(continuous_fst.clm_comp continuous_snd).comp_stronglyMeasurable (hm.prodMk ha.meas),
    ha.uniform.post hM hs⟩

omit [CompleteSpace G] in
theorem pre (ha : Controlled A) {S : X → K →L[ℂ] H} {M : ℝ}
    (hm : StronglyMeasurable S) (hM : 0 ≤ M) (hs : ∀ x, ‖S x‖ ≤ M) :
    Controlled (fun x => (A x).comp (S x)) :=
  ⟨(continuous_fst.clm_comp continuous_snd).comp_stronglyMeasurable (ha.meas.prodMk hm),
    ha.uniform.pre hM hs⟩

omit [CompleteSpace H] in
theorem post_const (ha : Controlled A) (S : G →L[ℂ] K) :
    Controlled (fun x => S.comp (A x)) :=
  ha.post stronglyMeasurable_const (norm_nonneg S) (fun _ => le_rfl)

omit [CompleteSpace G] in
theorem pre_const (ha : Controlled A) (S : K →L[ℂ] H) :
    Controlled (fun x => (A x).comp S) :=
  ha.pre stronglyMeasurable_const (norm_nonneg S) (fun _ => le_rfl)

section Square
open Average

variable {D : X → H →L[ℂ] H}

theorem count (h : Controlled D) {μ : Measure X} [IsFiniteMeasure μ]
    (hs : ∀ x, IsSelfAdjoint (D x)) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x => (compactInclusiveCount (D x) y : ℝ)) μ := by
  obtain ⟨C,_,hc⟩ := h.uniform.bounded
  have hm := measurable_count h.meas (fun x => (h.nuclear x).compact) hs hy
  refine (integrable_const ((y/4)⁻¹*C)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_natCast]
  refine le_of_tendsto (tendsto_regularized (h.nuclear x) (hs x) hy) ?_
  filter_upwards [Family.edge_small hy] with r hr
  exact (le_abs_self _).trans ((regularized_abs_le (h.nuclear x) (hs x) (edge_upper y hr.1)
    (by positivity) hr.2).trans (mul_le_mul_of_nonneg_left (hc x) (by positivity)))

theorem trace [SecondCountableTopology H] (h : Controlled D) {μ : Measure X} [IsFiniteMeasure μ] :
    Integrable (fun x => tr (D x)) μ := by
  obtain ⟨C,_,hc⟩ := h.uniform.bounded
  refine (integrable_const C).mono' ((measurable_tr h.meas h.nuclear).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => (norm_tr_le (h.nuclear x)).trans (hc x)

end Square

section Sample
variable (hd : 100000000 ≤ d) {B : Sample d → Big d} {D : Sample d → ScalarOp d}

theorem entry (h : Controlled B) (i : Index (4*d)) : Controlled (diag i B) :=
  (h.pre_const (pairedFiniteBlockInclusion i)).post_const (PiLp.proj 2 _ i)

theorem N_int (h : Controlled B) (hs : ∀ x, IsSelfAdjoint (B x)) {y : ℝ} (hy : 0 < y) :
    Integrable (N hd B y) (law d) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (sumT_cont hd).continuousOn
  have ht : ∀ x, ‖sumT hd x‖ ≤ max C 0 := fun x => (hC x trivial).trans (le_max_left _ _)
  have hu := (sumT_cont hd).stronglyMeasurable
  exact ((h.post hu (le_max_right _ _) ht).pre hu (le_max_right _ _) ht).count
    (fun x => (realized hd x).weights.weighted_selfAdjoint _ (hs x)) hy

theorem n_int (h : Controlled D) (i : Index (4*d))
    (hs : ∀ x, IsSelfAdjoint (D x)) {y : ℝ} (hy : 0 < y) :
    Integrable (n hd i D y) (law d) := by
  have hu := (T_cont hd i).stronglyMeasurable
  exact ((h.post hu zero_le_one (T_norm hd i)).pre hu zero_le_one (T_norm hd i)).count
    (fun x => Average.sandwich_sa (T_sa hd i x) (hs x)) hy

theorem price_int (h : Controlled D) (i : Index (4*d)) :
    Integrable (price hd i D) (law d) := by
  let := frequency_second (d := d)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (w_cont hd i).continuousOn
  have ht : ∀ x, ‖(w hd i x).op‖ ≤ max C 0 := fun x => (hC x trivial).trans (le_max_left _ _)
  exact (h.post (w_cont hd i).stronglyMeasurable (le_max_right _ _) ht).trace.re

end Sample

end Controlled
end Random
end StrictPolya
end
end

/-! ## Measurability under multiplication by a bounded Borel family -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 155000
set_option synthInstance.maxHeartbeats 180000

namespace Random
open Rows Multipliers
variable {d : ℕ}


variable {X : Type*} [MeasurableSpace X] {B : X → RealSymbol d}

theorem symbol_elements (h : Measurable (fun p : X × Ambient d => B p.1 p.2))
    (u v : Frequency d) : Measurable (fun x => ⟪u,(B x).op v⟫_ℂ) := by
  let f (x : X) (ξ : Ambient d) := ⟪u ξ,(B x ξ : ℂ) * v ξ⟫_ℂ
  have hm : StronglyMeasurable (Function.uncurry f) := by
    have hu : Measurable (fun p : X × Ambient d => u p.2) :=
      (Lp.stronglyMeasurable u).measurable.comp measurable_snd
    have hv : Measurable (fun p : X × Ambient d => v p.2) :=
      (Lp.stronglyMeasurable v).measurable.comp measurable_snd
    exact (hu.inner (𝕜 := ℂ) ((Complex.measurable_ofReal.comp h).mul hv)).stronglyMeasurable
  have he (x : X) : ⟪u,(B x).op v⟫_ℂ = ∫ ξ, f x ξ ∂angularFrequencyMeasure d := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(B x).coeFn v] with ξ hξ
    simp only [hξ,f]
  simp_rw [he]
  exact hm.integral_prod_right.measurable

theorem symbol_controlled {L : ScalarOp d} (hL : FiniteEnergy L)
    (h : Measurable (fun p : X × Ambient d => B p.1 p.2)) {C : ℝ} (hc : ∀ x, ‖(B x).op‖ ≤ C) :
    Controlled (fun x => (L * (B x).op) * adjoint (L * (B x).op)) := by
  let := frequency_second (d := d)
  have hu : UniformNuclear (fun x => (L * (B x).op) * adjoint (L * (B x).op)) :=
    UniformNuclear.gram hL hc
  refine ⟨of_elements hu.atPoint (fun v u => ?_),hu⟩
  have hm : Measurable (fun p : X × Ambient d => (B p.1 * B p.1) p.2) := h.mul h
  have he (x : X) : ⟪v,(L * (B x).op * adjoint (L * (B x).op)) u⟫_ℂ =
      ⟪adjoint L v,(B x * B x).op (adjoint L u)⟫_ℂ := by
    rw [RealSymbol.op_mul,adjoint_inner_left,ContinuousLinearMap.mul_def L,adjoint_comp,
      RealSymbol.adjoint_op]
    rfl
  simp_rw [he]
  exact symbol_elements hm _ _

variable (hd : 100000000 ≤ d) (j : Step)
def inputCost (ω : Sample d) : RealSymbol d := costSymbol hd (hz ω) j

theorem inputCost_measurable :
    Measurable (fun p : Sample d × Ambient d => inputCost hd j p.1 p.2) := by
  have hp : Measurable (fun p : Sample d × Ambient d => (z p.1,p.2)) :=
    (z_cont.measurable.comp measurable_fst).prodMk measurable_snd
  have hg := (rowLambda_measurable hd j).comp hp
  have hw : Measurable (fun p : Sample d × Ambient d => jetWeight p.2) := by
    unfold jetWeight; fun_prop
  have h := ((hg.mul (hw.pow_const (2:ℕ))).div (measurable_const (a := inputShare j))).sqrt
  exact h

theorem inputCost_indep : Indep (row hd j) (inputCost hd j) := by
  intro ω b
  exact costSymbol_independent hd (hz _) (hz ω) j fun _ h => z_other _ _ _ h

end Random
end StrictPolya
end
end

/-! ## The derivative correction as a random operator -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000
set_option synthInstance.maxHeartbeats 180000

namespace Random
open Rows Multipliers
variable {d : ℕ}


variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hd : 100000000 ≤ d)

theorem inputCost_bound (j : Step) :
    ∃ C : ℝ, ∀ ω, ‖(inputCost hd j ω).op‖ ≤ C := by
  refine ⟨Real.sqrt (((lambdaBound ((d:ℝ)/2) + 10) * ((d:ℝ)+67)) / inputShare j),fun ω => ?_⟩
  apply RealSymbol.op_norm_le _ (Real.sqrt_nonneg _)
  intro ξ
  change |Real.sqrt ((rowLambda hd (z ω) j ξ * jetWeight ξ ^ 2) / inputShare j)| ≤ _
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (lambda_weight_bound (Nat.cast_nonneg d) (sq_nonneg (jetWeight ξ))
      (maxGap_le_energy (axis (step hd j)) (z ω) ξ) (maxGap_weight hd (hz ω) _ ξ))
    (inputShare_pos j).le)

def correction (ω : Sample d) : Big d := derivativeCost hs hd (hz ω)

def subcost (j : Step) (ω : Sample d) :=
  positiveBlock hs hd (fields hd) (inputCost hd j ω) j

theorem correction_diagonal (ω : Sample d) :
    Rows.diagonal (correction hs hd ω) = correction hs hd ω :=
  positiveCorrection_diagonal hs hd (fields hd) (costSymbol hd (hz ω))

theorem correction_positive (ω : Sample d) : (correction hs hd ω).IsPositive :=
  derivativeCost_positive hs hd (hz ω)

theorem diag_correction (j : Step) :
    diag (row hd j) (correction hs hd) = subcost hs hd j := by
  funext ω; exact positiveCorrection_entry hs hd (fields hd) (costSymbol hd (hz ω)) j

theorem diag_correction_other {i : Index (4*d)} (hi : i ∉ range (row hd)) :
    diag i (correction hs hd) = 0 := by
  funext ω
  apply ContinuousLinearMap.ext
  intro x
  rw [diag,pairedFiniteBlockEntry_apply]
  exact positiveCorrection_other hs hd (fields hd) (costSymbol hd (hz ω)) _ hi

theorem correction_indep (i : Index (4*d)) : Indep i (diag i (correction hs hd)) := by
  by_cases hi : i ∈ range (row hd)
  · obtain ⟨j,rfl⟩ := hi
    rw [diag_correction]
    intro ω b
    rw [subcost,subcost,inputCost_indep hd j ω b]
  rw [diag_correction_other hs hd hi]
  exact indep_const i 0

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem subcost_controlled (j : Step) : Controlled (subcost hs hd j) := by
  obtain ⟨C,hC⟩ := inputCost_bound hd j
  exact symbol_controlled (weightedRow_energy hs hd (fields hd) j) (inputCost_measurable hd j) hC

theorem controlled : Controlled (correction hs hd) := by
  have he : correction hs hd = fun ω =>
      ∑ j : Step, (adjoint (rowProj hd j)).comp ((subcost hs hd j ω).comp (rowProj hd j)) := by
    funext ω
    exact positiveCorrection_eq hs hd (fields hd) (costSymbol hd (hz ω))
  rw [he]
  exact Controlled.sum fun j => ((subcost_controlled hs hd j).pre_const _).post_const _

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem correction_expenditure (ω : Sample d) :
    expenditure hd (correction hs hd) ω = ∑ j : Step,
      (tr ((w hd (row hd j) ω).op * subcost hs hd j ω)).re := by
  rw [expenditure,← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image (row hd))) (fun i _ hi => ?_)]
  · rw [Finset.sum_image (row_injective hd).injOn]
    exact Finset.sum_congr rfl fun j _ => by rw [price,diag_correction]
  have hn : i ∉ range (row hd) := by simpa using hi
  rw [price,diag_correction_other hs hd hn,Pi.zero_apply,mul_zero]
  simp [tr]

theorem correction_integrable : Integrable (expenditure hd (correction hs hd)) (law d) :=
  integrable_finsetSum _ fun i _ => ((controlled hs hd).entry i).price_int hd i

theorem correction_increase {D : Big d} (hD : Rows.diagonal D = D)
    (ha : Nuclear D) (hsD : IsSelfAdjoint D) :
    (∫ ω, N hd (fun x => D + correction hs hd x) 1 ω -
      N hd (fun _ => D) 1 ω ∂law d) ≤ ∫ ω, expenditure hd (correction hs hd) ω ∂law d := by
  have he := controlled hs hd
  apply increase hd (D := fun _ => D) (E := correction hs hd) (fun _ => hD)
    (correction_diagonal hs hd) (fun _ => ha) he.nuclear (fun _ => hsD)
    (correction_positive hs hd) (fun i => indep_const i _) (correction_indep hs hd)
  · intro i
    have h₁ := Controlled.const (X := Sample d) (entry_nuclear ha i i)
    have s₁ := entry_selfAdjoint hsD i
    exact ((h₁.add (he.entry i)).n_int hd i
      (fun ω => s₁.add (positive_entry (correction_positive hs hd ω) i).isSelfAdjoint)
      zero_lt_one).sub (h₁.n_int hd i (fun _ => s₁) zero_lt_one)
  exact fun i => (he.entry i).price_int hd i

end Random
end StrictPolya
end
end
