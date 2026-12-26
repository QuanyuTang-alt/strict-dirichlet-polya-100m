/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Frames.Integration
public import StrictPolya.Geometry.Levels
public import StrictPolya.Random.Continuity
public import StrictPolya.Times
import Mathlib.Tactic

/-! # Two regularizations of the inclusive count -/

/-! ## The triangular probability on the counting levels -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Level
open Real


def radius := 0.45 * levelWidth
def band := Icc (1-radius) (1+radius)
def law : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (levelWeight levelWidth y)

theorem width_pos : 0 < levelWidth := by norm_num [levelWidth]
theorem radius_pos : 0 < radius := by norm_num [radius,levelWidth]
theorem mem_band {y : ℝ} : y ∈ band ↔ |y-1| ≤ radius := by
  rw [band,mem_Icc,abs_le]
  constructor <;> intro h <;> constructor <;> linarith

theorem mem_one : 1 ∈ band := mem_band.mpr (by simpa using radius_pos.le)

theorem lower {y : ℝ} (hy : y ∈ band) : 0.999 ≤ y := by
  exact le_trans (by norm_num [radius,levelWidth] : 0.999 ≤ 1 - radius) hy.1

theorem pos {y : ℝ} (hy : y ∈ band) : 0 < y := lt_of_lt_of_le (by norm_num) (lower hy)

theorem lower_edge {y r : ℝ} (hy : y ∈ band) (hr : r ≤ 0.0001) : 0.9988 ≤ y-r := by
  linarith [lower hy]

instance : IsProbabilityMeasure law := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (levelWeight_integrable width_pos)
      (ae_of_all _ (levelWeight_nonneg width_pos.le)),integral_levelWeight width_pos,
    ENNReal.ofReal_one]

theorem ae_law : ∀ᵐ y ∂law, y ∈ band := by
  apply (ae_withDensity_iff (levelWeight_continuous levelWidth).measurable.ennreal_ofReal).mpr
  filter_upwards with y hy
  exact mem_band.mpr (levelWeight_ne_zero width_pos (fun h => hy (by simp [h]))).le

theorem restrict_law : law.restrict band = law := Measure.restrict_eq_self_of_ae_mem ae_law

theorem integral_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ y, f y ∂law) = ∫ y, levelWeight levelWidth y • f y := by
  rw [law,integral_withDensity_eq_integral_toReal_smul
    (levelWeight_continuous levelWidth).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (levelWeight_nonneg width_pos.le _)]

theorem avg_eq (f : ℝ → ℝ → ℝ) :
    levelAverage levelWidth f = ∫ y, f y (levelInverse y) ∂law := by
  simp only [levelAverage,integral_law,smul_eq_mul]

theorem int_cont {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (h : ContinuousOn f band) : Integrable f law := by
  rw [← restrict_law]
  exact h.integrableOn_compact isCompact_Icc

theorem mean : (∫ y, y-1 ∂law) = 0 := by
  rw [integral_law,← integral_add_right_eq_self _ 1]
  simp only [levelWeight,add_sub_cancel_right,smul_eq_mul]
  let f (x : ℝ) := max 0 (1 - |x| / radius) / radius * x
  have ht := integral_neg_eq_self f volume
  have h (x) : f (-x) = -f x := by simp [f]
  simp_rw [h, integral_neg] at ht
  change (∫ x, f x) = 0
  linarith

theorem variance : (∫ y, (y-1)^2 ∂law) = radius^2/6 := by
  rw [integral_law,← integral_add_right_eq_self _ 1]
  simp only [levelWeight,add_sub_cancel_right,smul_eq_mul]
  let a := radius
  have ha : 0 < a := radius_pos
  let f (x : ℝ) := max 0 (1 - |x|/a) / a * x^2
  have hc : Continuous f := by unfold f; fun_prop
  have hz (x) (hx : x ∉ Ioc (-a) a) : f x = 0 := by
    have h : a ≤ |x| := le_of_not_gt (fun h => hx ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩)
    unfold f
    rw [max_eq_left (sub_nonpos.mpr ((one_le_div ha).mpr h)),zero_div,zero_mul]
  have hsymm : (∫ x in (-a)..0, f x) = ∫ x in (0:ℝ)..a, f x := by
    have he := intervalIntegral.integral_comp_neg (a:=0) (b:=a) f
    simpa [f] using he.symm
  have hr : (∫ x in (0:ℝ)..a, f x) = a^2/12 := by
    have he : (∫ x in (0:ℝ)..a, f x) = ∫ x in (0:ℝ)..a, x^2/a - x^3/a^2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le ha.le] at hx
      unfold f
      rw [abs_of_nonneg hx.1,max_eq_right (sub_nonneg.mpr ((div_le_one ha).mpr hx.2))]
      ring
    rw [he,intervalIntegral.integral_sub
      ((show Continuous (fun x : ℝ => x^2/a) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x^3/a^2) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_div,intervalIntegral.integral_div,integral_pow,integral_pow]
    norm_num
    field_simp
    ring
  change (∫ x, f x) = a^2/6
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← intervalIntegral.integral_of_le (neg_le_self ha.le),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _),hsymm,hr]
  ring

end Level
end StrictPolya
end
end

/-! ## Taylor estimates averaged over an arbitrary parameter -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Level
open Real


def interpolate (y t : ℝ) := 1 + t * (y-1)

theorem interpolate_mem {y t : ℝ} (hy : y ∈ band) (ht : t ∈ Icc (0:ℝ) 1) :
    interpolate y t ∈ band := by
  rw [mem_band,interpolate,add_sub_cancel_left,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (mem_band.mp hy)

def remainder (f : ℝ → ℝ) (a y : ℝ) := f y - (f 1 + (y-1)*a)

theorem taylor {f g k : ℝ → ℝ} (hf : ∀ y ∈ band, HasDerivAt f (g y) y)
    (hg : ∀ y ∈ band, HasDerivAt g (k y) y) (hk : ContinuousOn k band)
    {y : ℝ} (hy : y ∈ band) :
    remainder f (g 1) y = ∫ t in Icc (0:ℝ) 1, (1-t)*(y-1)^2 * k (interpolate y t) := by
  let H (t : ℝ) := f (interpolate y t) + ((1-t)*(y-1)) * g (interpolate y t)
  have hh (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt H ((1-t)*(y-1)^2 * k (interpolate y t)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hd : HasDerivAt (interpolate y) (y-1) t := by
      simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const (y-1)).const_add 1
    have hm := interpolate_mem hy ht
    have h₁ := (hf _ hm).comp t hd
    have h₂ := (hg _ hm).comp t hd
    have hd' := ((hasDerivAt_id' t).const_sub 1).mul_const (y-1)
    convert h₁.add (hd'.mul h₂) using 1
    · rfl
    · simp only [Function.comp_apply]; ring
  have hc : ContinuousOn (fun t => (1-t)*(y-1)^2 * k (interpolate y t)) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (show ContinuousOn (fun t : ℝ => (1-t)*(y-1)^2) _ by fun_prop).mul
      (hk.comp (by unfold interpolate; fun_prop) (fun _ => interpolate_mem hy))
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hh hc.intervalIntegrable]
  simp only [H,interpolate,one_mul,add_sub_cancel,sub_self,zero_mul,add_zero,sub_zero,remainder]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g k : X → ℝ → ℝ} {c : ℝ}

theorem taylor_expected (hf : ∀ x y, y ∈ band → HasDerivAt (f x) (g x y) y)
    (hg : ∀ x y, y ∈ band → HasDerivAt (g x) (k x y) y)
    (hk : ∀ x, ContinuousOn (k x) band)
    (hb : ∀ y ∈ band, Expected μ (fun x => |k x y|) c)
    {y : ℝ} (hy : y ∈ band) :
    Expected μ (fun x => |remainder (f x) (g x 1) y|) ((y-1)^2/2*c) := by
  let F (x : X) (t : ℝ) := (1-t)*(y-1)^2 * |k x (interpolate y t)|
  let w (t : ℝ) := (1-t)*(y-1)^2*c
  have hw : Continuous w := by unfold w; fun_prop
  have hl (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ (1-t)*(y-1)^2 :=
    mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)
  have h : Expected μ (fun x => ∫ t in Icc (0:ℝ) 1, F x t)
      (∫ t in Icc (0:ℝ) 1, w t) := by
    refine Expected.continuousOn_integral isCompact_Icc (ae_restrict_mem measurableSet_Icc)
      (fun x t ht => mul_nonneg (hl t ht) (abs_nonneg _)) ?_ hw.integrableOn_Icc ?_
    · intro x
      exact (show ContinuousOn (fun t : ℝ => (1-t)*(y-1)^2) _ by fun_prop).mul
        (((hk x).comp (by unfold interpolate; fun_prop) (fun _ => interpolate_mem hy)).abs)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hb _ (interpolate_mem hy ht)).scale (hl _ ht)
  have he : (∫ t in Icc (0:ℝ) 1, w t) = (y-1)^2/2*c := by
    unfold w
    erw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..)
        (continuous_id.intervalIntegrable ..),intervalIntegral.integral_const,integral_id,
      smul_eq_mul]
    ring
  rw [← he]
  apply h.mono
  intro x
  rw [taylor (hf x) (hg x) (hk x) hy,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul,Real.norm_of_nonneg (hl _ ht),Real.norm_eq_abs]

theorem taylor_average (hf : ∀ x y, y ∈ band → HasDerivAt (f x) (g x y) y)
    (hg : ∀ x y, y ∈ band → HasDerivAt (g x) (k x y) y)
    (hk : ∀ x, ContinuousOn (k x) band)
    (hb : ∀ y ∈ band, Expected μ (fun x => |k x y|) c) :
    Expected μ (fun x => |f x 1 - ∫ y, f x y ∂law|) (radius^2/12*c) := by
  have hF (x) : ContinuousOn (f x) band :=
    fun y hy => (hf x y hy).continuousAt.continuousWithinAt
  have hR (x) : ContinuousOn (remainder (f x) (g x 1)) band :=
    (hF x).sub (continuousOn_const.add
      ((continuousOn_id.sub continuousOn_const).mul continuousOn_const))
  have he (x) : ∫ y, remainder (f x) (g x 1) y ∂law =
      (∫ y, f x y ∂law) - f x 1 := by
    have hi : Integrable (fun y : ℝ => y-1) law := int_cont (by fun_prop)
    unfold remainder
    erw [integral_sub (int_cont (hF x))
      ((integrable_const _).add (hi.mul_const (g x 1))),
      integral_add (integrable_const _) (hi.mul_const (g x 1)),
      integral_mul_const,mean,zero_mul,add_zero,integral_const,probReal_univ,one_smul]
  have hi : Integrable (fun y : ℝ => (y-1)^2/2*c) law := int_cont (by fun_prop)
  have h := Expected.continuousOn_integral (F := fun x y => |remainder (f x) (g x 1) y|)
    isCompact_Icc ae_law (fun _ _ _ => abs_nonneg _) (fun x => (hR x).abs) hi
    (ae_law.mono fun _ hy => taylor_expected hf hg hk hb hy)
  rw [integral_mul_const,integral_div,variance,show radius^2/6/2 = radius^2/12 by ring] at h
  apply h.mono
  intro x
  rw [abs_sub_comm,← he,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp only [Real.norm_eq_abs])

end Level
end StrictPolya
end
end

/-! ## Differentiation of compactly parameterized averages -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Level
open Real

variable {X Y E : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  {μ : Measure X} [IsFiniteMeasure μ]

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
theorem integrable (μ : Measure X) [IsFiniteMeasure μ] {f : X → E}
    (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_average [TopologicalSpace Y] [FirstCountableTopology Y] [LocallyCompactSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] {f : Y → X → E}
    (h : Continuous (Function.uncurry f)) :
    Continuous (fun y => ∫ x, f y x ∂μ) := by
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ:=μ) h isCompact_univ

omit [SecondCountableTopology E] in
theorem diff_average (μ : Measure X) [IsFiniteMeasure μ] {f g : ℝ → X → E}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hd : ∀ y x, HasDerivAt (fun t => f t x) (g y x) y) (y : ℝ) :
    HasDerivAt (fun t => ∫ x, f t x ∂μ) (∫ x, g y x ∂μ) y := by
  have hi (t) : Integrable (f t) μ := integrable μ (hf.comp (continuous_const.prodMk continuous_id))
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=y-1) (b:=y+1)).prod
    (isCompact_univ (X:=X))).exists_bound_of_continuousOn hg.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=g)
    (Icc_mem_nhds (show y-1 < y by linarith) (show y < y+1 by linarith))
    (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi y) ?_ ?_
    (integrable_const C) (Eventually.of_forall fun x t _ => hd t x)).2
  · exact (integrable μ (f:=g y) (hg.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun x t ht => hC (t,x) ⟨ht, trivial⟩

end Level
end StrictPolya
end
end

/-! ## Second derivative majorants and their level averages -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Level
open Real

def Bend (f b : ℝ → ℝ) : Prop :=
  ∃ g k : ℝ → ℝ, (∀ y, HasDerivAt f (g y) y) ∧ (∀ y, HasDerivAt g (k y) y) ∧
    Continuous k ∧ ∀ y ∈ band, |k y| ≤ b y

theorem Bend.continuous {f b} (h : Bend f b) : Continuous f := by
  obtain ⟨_,_,hf,_⟩ := h
  exact continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt

theorem Bend.sub {f b f' b'} (h : Bend f b) (h' : Bend f' b') :
    Bend (fun y => f y - f' y) (fun y => b y + b' y) := by
  obtain ⟨g,k,hf,hg,hk,hb⟩ := h
  obtain ⟨g',k',hf',hg',hk',hb'⟩ := h'
  exact ⟨fun y => g y - g' y,fun y => k y - k' y,fun y => (hf y).sub (hf' y),
    fun y => (hg y).sub (hg' y),hk.sub hk',fun y hy =>
      (abs_sub _ _).trans (add_le_add (hb _ hy) (hb' _ hy))⟩

theorem Bend.sum {ι : Type*} {f b : ι → ℝ → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Bend (f i) (b i)) :
    Bend (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, b i y) := by
  choose! g k hf hg hk hb using h
  refine ⟨fun y => ∑ i ∈ s, g i y,fun y => ∑ i ∈ s, k i y,?_,?_,?_,fun y hy => ?_⟩
  · exact fun y => HasDerivAt.fun_sum (fun i hi => hf i hi y)
  · exact fun y => HasDerivAt.fun_sum (fun i hi => hg i hi y)
  · exact continuous_finsetSum _ fun i hi => hk i hi
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => hb i hi y hy)

def deviation (f : ℝ → ℝ) := f 1 - ∫ y, f y ∂law

theorem Bend.average {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f b : X → ℝ → ℝ} (h : ∀ x, Bend (f x) (b x)) {c : ℝ}
    (hc : ∀ y ∈ band, Expected μ (fun x => b x y) c) :
    Expected μ (fun x => |deviation (f x)|) (radius^2/12*c) := by
  choose g k hf hg hk hb using h
  exact taylor_average (f:=f) (g:=g) (k:=k)
    (fun x y _ => hf x y) (fun x y _ => hg x y) (fun x => (hk x).continuousOn)
    (fun y hy => (hc y hy).mono fun x => hb x y hy)

end Level
end StrictPolya
end
end

/-! ## Integrating a curvature bound over the arc and the real parameters -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Level
open Real

open StrictPolya.Random
variable {d : ℕ}


abbrev Angles := Icc (0:ℝ) π
abbrev Charge (d : ℕ) := ℝ → ℝ → Sample d → ℝ

def total (b : Charge d) (y : ℝ) : ℝ :=
  ∫ t in Angles, ∫ ω, b y t ω ∂Random.law d

def Regular (b : Charge d) : Prop :=
  ∀ y ∈ band, ContinuousOn (Function.uncurry (b y)) (Angles ×ˢ univ)

def Account (f : ℝ → ℝ) (b : Charge d) :=
  Regular b ∧ Bend f (total b)

variable {b b' : Charge d} {y t : ℝ}

theorem Regular.on_sample (h : Regular b) (hy : y ∈ band) (ht : t ∈ Angles) :
    Continuous (b y t) :=
  (h y hy).comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht,trivial⟩

theorem Regular.on_arc (h : Regular b) (hy : y ∈ band) :
    ContinuousOn (fun t => ∫ ω, b y t ω ∂Random.law d) Angles := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_average (Random.law d) (f:=fun t : Angles => b y t.val)
  exact (h y hy).comp_continuous
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
    fun p => ⟨p.1.property,trivial⟩

theorem Regular.int (h : Regular b) (hy : y ∈ band) :
    Integrable (Function.uncurry (b y)) ((volume.restrict Angles).prod (Random.law d)) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (h y hy).integrableOn_compact (isCompact_Icc.prod isCompact_univ)

theorem Regular.add (h : Regular b) (h' : Regular b') : Regular (b + b') :=
  fun y hy => (h y hy).add (h' y hy)

theorem Regular.total_add (h : Regular b) (h' : Regular b') (hy : y ∈ band) :
    total (b+b') y = total b y + total b' y := by
  unfold total
  erw [← integral_add (h.int hy).integral_prod_left (h'.int hy).integral_prod_left]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact integral_add (integrable _ (h.on_sample hy ht)) (integrable _ (h'.on_sample hy ht))

theorem Account.sub {f f'} (h : Account f b) (h' : Account f' b') :
    Account (fun y => f y - f' y) (b + b') := by
  obtain ⟨g,k,hg,hk,hc,hb⟩ := h.2.sub h'.2
  exact ⟨h.1.add h'.1,g,k,hg,hk,hc,fun y hy => by
    rw [h.1.total_add h'.1 hy]; exact hb y hy⟩


theorem Account.sum {ι : Type*} {f : ι → ℝ → ℝ} {q : ι → Charge d} (s : Finset ι)
    (h : ∀ i ∈ s, Account (f i) (q i)) :
    Account (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, q i) := by
  obtain ⟨g,k,hg,hk,hc,hb⟩ := Bend.sum s (f:=f) (b:=fun i => total (q i))
    fun i hi => (h i hi).2
  have hh : Regular (∑ i ∈ s, q i) := by
    intro y hy
    change ContinuousOn (fun p : ℝ × Sample d => (∑ i ∈ s, q i) y p.1 p.2) _
    simp only [Finset.sum_apply]
    exact continuousOn_finsetSum _ fun i hi => (h i hi).1 _ hy
  refine ⟨hh,g,k,hg,hk,hc,fun y hy => (hb y hy).trans_eq ?_⟩
  unfold total
  dsimp only
  erw [← integral_finsetSum s fun i hi => ((h i hi).1.int hy).integral_prod_left]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [Finset.sum_apply]
  exact (integral_finsetSum s fun i hi => integrable _ ((h i hi).1.on_sample hy ht)).symm

theorem Account.zero : Account (fun _ => 0) (0 : Charge d) :=
  ⟨fun _ _ => continuousOn_const,fun _ => 0,fun _ => 0,
   fun _ => hasDerivAt_const _ _,fun _ => hasDerivAt_const _ _,continuous_const,
   fun _ _ => by simp [total]⟩


end Level
end StrictPolya
end
end

/-! ## Passing to the inclusive count under two compact averages -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Level
open Real

open StrictPolya.Random
variable {d : ℕ}


def small := Ioc (0:ℝ) 0.0001

theorem eventually_small : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ small := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (show (0:ℝ) < 0.0001 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with r h k
  exact ⟨h,k⟩

theorem small_seq : ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝[>] 0) ∧ ∀ i, s i ∈ small :=
  exists_seq_forall_of_frequently eventually_small.frequently

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {F : ℝ → X → ℝ} {f : X → ℝ}

theorem dominated {C : ℝ} (hm : ∀ r ∈ small, AEStronglyMeasurable (F r) μ)
    (hb : ∀ r ∈ small, ∀ᵐ x ∂μ, ‖F r x‖ ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun r => F r x) (𝓝[>] 0) (𝓝 (f x))) :
    Integrable f μ ∧ Tendsto (fun r => ∫ x, F r x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ)) := by
  refine ⟨?_,tendsto_integral_filter_of_dominated_convergence _ (eventually_small.mono hm)
    (eventually_small.mono hb) (integrable_const C) ht⟩
  obtain ⟨s,hs,he⟩ := small_seq
  have h := ht.mono fun x hx => hx.comp hs
  refine (integrable_const C).mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (f:=fun i => F (s i)) (fun i => hm (s i) (he i)) h) ?_
  filter_upwards [h,ae_all_iff.mpr fun i => hb (s i) (he i)] with x hx hb
  exact le_of_tendsto hx.norm (Eventually.of_forall hb)
end

structure Limit (F : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  cont : ∀ r ∈ small, ContinuousOn (F r) band
  bound : ∃ C, ∀ r ∈ small, ∀ y ∈ band, ‖F r y‖ ≤ C
  point : ∀ y ∈ band, Tendsto (fun r => F r y) (𝓝[>] 0) (𝓝 (f y))

namespace Limit

variable {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}

theorem integral (h : Limit F f) :
    Integrable f law ∧ Tendsto (fun r => ∫ y, F r y ∂law) (𝓝[>] 0) (𝓝 (∫ y, f y ∂law)) := by
  obtain ⟨C,hC⟩ := h.bound
  exact dominated (fun r hr => (int_cont (h.cont r hr)).aestronglyMeasurable)
    (fun r hr => ae_law.mono (hC r hr)) (ae_law.mono h.point)

theorem dev (h : Limit F f) :
    Tendsto (fun r => deviation (F r)) (𝓝[>] 0) (𝓝 (deviation f)) :=
  (h.point 1 mem_one).sub h.integral.2

theorem sub (h : Limit F f) (k : Limit G g) :
    Limit (fun r y => F r y - G r y) (fun y => f y - g y) := by
  obtain ⟨A,hA⟩ := h.bound
  obtain ⟨B,hB⟩ := k.bound
  exact ⟨fun r hr => (h.cont r hr).sub (k.cont r hr),⟨A+B,fun r hr y hy =>
    (norm_sub_le _ _).trans (add_le_add (hA r hr y hy) (hB r hr y hy))⟩,
    fun y hy => (h.point y hy).sub (k.point y hy)⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ → ℝ} {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Limit (F i) (f i)) :
    Limit (fun r y => ∑ i ∈ s, F i r y) (fun y => ∑ i ∈ s, f i y) := by
  choose! C hC using fun i hi => (h i hi).bound
  exact ⟨fun r hr => continuousOn_finsetSum _ fun i hi => (h i hi).cont r hr,⟨∑ i ∈ s, C i,
    fun r hr y hy => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i hi => hC i hi r hr y hy)⟩,
    fun y hy => tendsto_finsetSum _ fun i hi => (h i hi).point y hy⟩

theorem zero : Limit (fun _ _ => 0) (fun _ => 0) :=
  ⟨fun _ _ => continuousOn_const,⟨0, fun _ _ _ _ => by simp⟩,fun _ _ => tendsto_const_nhds⟩

theorem expected {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ → ℝ → ℝ}
    {f : X → ℝ → ℝ} (h : ∀ x, Limit (F x) (f x)) {c : ℝ}
    (he : ∀ r ∈ small, Expected μ (fun x => |deviation (F x r)|) c) :
    Expected μ (fun x => |deviation (f x)|) c := by
  obtain ⟨s,hs,hr⟩ := small_seq
  exact Expected.limit_const (F:=fun i x => |deviation (F x (s i))|)
    (fun i => he _ (hr i)) (fun _ _ => abs_nonneg _) (fun x => (h x).dev.abs.comp hs)

end Limit
end Level
end StrictPolya
end
end
