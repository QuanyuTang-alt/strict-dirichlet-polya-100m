/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.AxisMass
public import StrictPolya.Geometry.MissBounds
public import StrictPolya.Rows.SampleLaw
public import StrictPolya.Rows.Unitary
import Mathlib.Tactic

/-! # The squared sine and cosine factors in the field estimate -/

/-! ## Endpoint bounds from the conditional product density -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set StrictPolya.Random Multipliers
variable {d : ℕ} {i : Fin (4*d)} {u : Index (4*d)} {c : ℝ}

theorem lintegral_inner_mean {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] (μ : Measure A) (ν : Measure B) (m : Measure X)
    [SFinite ν] [SFinite m] {F : A × B → X → ℝ≥0∞}
    (hm : Measurable (Function.uncurry F)) :
    (∫⁻ ω, ∫⁻ z, F ω z ∂m ∂(μ.prod ν)) =
      ∫⁻ a, ∫⁻ z, ∫⁻ y, F (a,y) z ∂ν ∂m ∂μ := by
  rw [lintegral_prod _]
  swap
  · exact hm.lintegral_prod_right.aemeasurable
  apply lintegral_congr
  intro a
  have hg' : Measurable (fun p : B × X => ((a,p.1),p.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hm' : Measurable (Function.uncurry (fun y z => F (a,y) z)) := hm.comp hg'
  exact lintegral_lintegral_swap hm'.aemeasurable

theorem rowMeasure_joint (hd : 100000000 ≤ d) (hi : head (some i))
    {p : Ambient d → ℝ} {g : HeadPoint → ℝ} (hp : Measurable p) (hg : Measurable g)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ g (headCoords hd ξ)) :
    (∫⁻ ξ, ENNReal.ofReal (p ξ) ∂rowMeasure hd (some i)) ≤
      ∫⁻ a : Triples d, ∫⁻ z, ENNReal.ofReal (joint hd hi (residuals hd a) z * g z)
        ∂volume ∂volume := by
  refine (rowMeasure_head hd hi hp hg hle).trans ?_
  let F (ω : Sample d) (z : HeadPoint) :=
    ENNReal.ofReal (sampleDensity hd hi ω z) * ENNReal.ofReal (g z)
  have hm : Measurable (Function.uncurry F) :=
    (sampleDensity_measurable hd hi).ennreal_ofReal.mul (hg.comp measurable_snd).ennreal_ofReal
  change (∫⁻ ω, ∫⁻ z, F ω z ∂volume ∂law d) ≤ _
  rw [law,lintegral_inner_mean _ _ _ hm]
  apply lintegral_mono
  intro a
  apply lintegral_mono
  intro z
  dsimp only [F]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,sampleDensity_mean,
    ENNReal.ofReal_mul (joint_nonneg hd hi _ _)]

theorem Mass.of_lintegral {hd : 100000000 ≤ d} {p : Ambient d → ℝ} (hp : Measurable p)
    (hpn : ∀ ξ, 0 ≤ p ξ) (hc : 0 ≤ c)
    (hle : (∫⁻ ξ, ENNReal.ofReal (p ξ) ∂rowMeasure hd u) ≤ ENNReal.ofReal c) :
    Mass hd u p c := by
  have hn : 0 ≤ᵐ[rowMeasure hd u] p := Filter.Eventually.of_forall hpn
  have hi : Integrable p (rowMeasure hd u) :=
    ⟨hp.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
      (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hle
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hc).mp hle⟩

theorem Mass.of_head (hd : 100000000 ≤ d) (hi : head (some i))
    {p : Ambient d → ℝ} {g : HeadPoint → ℝ}
    (hp : Measurable p) (hpn : ∀ ξ, 0 ≤ p ξ) (hg : Measurable g) (hgn : ∀ z, 0 ≤ g z)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ g (headCoords hd ξ))
    (hb : ∀ δ : HeadIndex → ℝ, (∀ j, |δ j| ≤ 0.00025) →
      Integrable (fun z => joint hd hi δ z * g z) ∧ (∫ z, joint hd hi δ z * g z) ≤ c) :
    Mass hd (some i) p c := by
  have hn (δ : HeadIndex → ℝ) (z : HeadPoint) : 0 ≤ joint hd hi δ z * g z :=
    mul_nonneg (joint_nonneg hd hi δ z) (hgn z)
  have hc : 0 ≤ c := (integral_nonneg (hn 0)).trans (hb 0 (by intro j; simp; norm_num)).2
  apply Mass.of_lintegral hp hpn hc
  apply (rowMeasure_joint hd hi hp hg hle).trans
  have he : (∫⁻ _ : Triples d, ENNReal.ofReal c) = ENNReal.ofReal c := by simp
  rw [← he]
  apply lintegral_mono
  intro a
  dsimp only
  obtain ⟨hint,hb'⟩ := hb (residuals hd a) (residuals_bound hd a)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (hn _))]
  exact ENNReal.ofReal_le_ofReal hb'


end StrictPolya.Rows
end
end

/-! ## Restricting all coordinates before an output row to the miss sets -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set StrictPolya.Random Multipliers
variable {d : ℕ} {i : Fin (4*d)} {c : ℝ}

def priorMask (a j : HeadIndex) (x : ℝ) : ℝ :=
  if j < a then (enlargedMiss j 0).indicator (fun _ => 1) x else 1

theorem priorMask_measurable (a j : HeadIndex) : Measurable (priorMask a j) := by
  unfold priorMask
  by_cases h : j < a
  · simp only [h,ite_true]
    exact measurable_const.indicator (measurableSet_enlargedMiss _ _)
  · simp only [h,ite_false]
    exact measurable_const

theorem priorMask_bounds (a j : HeadIndex) (x : ℝ) :
    0 ≤ priorMask a j x ∧ priorMask a j x ≤ 1 := by
  unfold priorMask indicator
  split_ifs <;> simp

theorem priorMask_of_support (hd : 100000000 ≤ d) (hi : head (some i))
    {ξ : Ambient d} (hξ : ξ ∈ support (some i)) (j : HeadIndex) :
    priorMask (ownIndex hd hi) j (headCoords hd ξ j) = 1 := by
  unfold priorMask
  split
  next hj =>
    rw [enlargedMiss_zero]
    exact indicator_of_mem (show headCoords hd ξ j ∈ {x | axisMiss j x} from
      firstList_miss hξ (head_first hd hi) (headEmbed hd j) hj) _
  · rfl

def effective (hd : 100000000 ≤ d) (hi : head (some i)) (δ : HeadIndex → ℝ)
    (j : HeadIndex) (x : ℝ) : ℝ :=
  marginal hd hi δ j x * priorMask (ownIndex hd hi) j x

theorem effective_nonneg (hd : 100000000 ≤ d) (hi : head (some i)) (δ : HeadIndex → ℝ)
    (j : HeadIndex) (x : ℝ) : 0 ≤ effective hd hi δ j x :=
  mul_nonneg (marginal_nonneg hd hi _ _ _) (priorMask_bounds _ _ _).1

theorem effective_le (hd : 100000000 ≤ d) (hi : head (some i)) (δ : HeadIndex → ℝ)
    (j : HeadIndex) (x : ℝ) : effective hd hi δ j x ≤ marginal hd hi δ j x :=
  mul_le_of_le_one_right (marginal_nonneg hd hi _ _ _) (priorMask_bounds _ _ _).2

theorem effective_own (hd : 100000000 ≤ d) (hi : head (some i)) (δ : HeadIndex → ℝ) :
    effective hd hi δ (ownIndex hd hi) = ownDensity i := by
  ext x
  simp only [effective,marginal,priorMask,ite_true,lt_self_iff_false,ite_false,mul_one]

theorem effective_other (hd : 100000000 ≤ d) (hi : head (some i)) (δ : HeadIndex → ℝ)
    {j : HeadIndex} (hj : j ≠ ownIndex hd hi) (x : ℝ) :
    effective hd hi δ j x ≤ shiftedGauss (shiftWidth d j) (δ j) x :=
  (effective_le hd hi δ j x).trans_eq (ite_eq_right hj)

theorem effective_after (hd : 100000000 ≤ d) (hi : head (some i)) (δ : HeadIndex → ℝ)
    {j : HeadIndex} (hj : ownIndex hd hi < j) :
    effective hd hi δ j = shiftedGauss (shiftWidth d j) (δ j) := by
  ext x
  simp only [effective,marginal,hj.ne',ite_false,priorMask,not_lt.mpr hj.le,mul_one]

theorem effective_prior (hd : 100000000 ≤ d) (hi : head (some i)) (δ : HeadIndex → ℝ)
    {j : HeadIndex} (hj : j < ownIndex hd hi) :
    effective hd hi δ j = (enlargedMiss j 0).indicator (shiftedGauss (shiftWidth d j) (δ j)) := by
  ext x
  simp only [effective,marginal,hj.ne,ite_false,priorMask,hj,ite_true]
  unfold indicator
  split <;> simp

def productTest (f : HeadIndex → ℝ → ℝ) (z : HeadPoint) : ℝ := ∏ j, f j (z j)

theorem productTest_measurable {f : HeadIndex → ℝ → ℝ} (hf : ∀ j, Measurable (f j)) :
    Measurable (productTest f) := by
  refine Finset.measurable_fun_prod (f := fun j (z : HeadPoint) => f j (z j)) _ fun j _ => ?_
  exact (hf j).comp (PiLp.continuous_apply 2 (fun _ : HeadIndex => ℝ) j).measurable

theorem productTest_nonneg {f : HeadIndex → ℝ → ℝ} (hf : ∀ j x, 0 ≤ f j x) (z : HeadPoint) :
    0 ≤ productTest f z := Finset.prod_nonneg fun _ _ => hf _ _

theorem Mass.of_effective (hd : 100000000 ≤ d) (hi : head (some i))
    {p : Ambient d → ℝ} {g : HeadPoint → ℝ}
    (hp : Measurable p) (hpn : ∀ ξ, 0 ≤ p ξ) (hg : Measurable g) (hgn : ∀ z, 0 ≤ g z)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ g (headCoords hd ξ))
    (hb : ∀ δ : HeadIndex → ℝ, (∀ j, |δ j| ≤ 0.00025) →
      Integrable (fun z => productTest (effective hd hi δ) z * g z) ∧
      (∫ z, productTest (effective hd hi δ) z * g z) ≤ c) :
    Mass hd (some i) p c := by
  let a := ownIndex hd hi
  refine Mass.of_head hd hi (g := fun z => productTest (priorMask a) z * g z) hp hpn
    ((productTest_measurable (priorMask_measurable a)).mul hg)
    (fun z => mul_nonneg (productTest_nonneg (fun j x => (priorMask_bounds a j x).1) z)
      (hgn z)) ?_ ?_
  · intro ξ hξ
    have h : productTest (priorMask a) (headCoords hd ξ) = 1 :=
      Finset.prod_eq_one (fun j _ => priorMask_of_support hd hi hξ j)
    rw [h,one_mul]
    exact hle ξ hξ
  · intro δ hδ
    have h (z : HeadPoint) : joint hd hi δ z * (productTest (priorMask a) z * g z) =
        productTest (effective hd hi δ) z * g z := by
      unfold joint productTest effective
      rw [Finset.prod_mul_distrib,mul_assoc]
    simp_rw [h]
    exact hb δ hδ


end StrictPolya.Rows
end
end

/-! ## Endpoint bounds from one-dimensional integrals -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set StrictPolya.Random Multipliers

def AxisCost (r f : ℝ → ℝ) (b : ℝ) : Prop :=
  Integrable (fun x => r x * f x) ∧ ∫ x, r x * f x ≤ b

namespace AxisCost

variable {r s f g : ℝ → ℝ} {b c : ℝ}

theorem mono (h : AxisCost r f b) (hbc : b ≤ c) : AxisCost r f c :=
  ⟨h.1,h.2.trans hbc⟩

theorem dominated (h : AxisCost r f b) (hm : Measurable s) (hg : Measurable g)
    (hn : ∀ x, 0 ≤ s x * g x) (hle : ∀ x, s x * g x ≤ r x * f x) :
    AxisCost s g b := by
  have hi : Integrable (fun x => s x * g x) := h.1.mono'
    (hm.mul hg).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]
      exact hle x)
  exact ⟨hi,(integral_mono hi h.1 hle).trans h.2⟩

theorem scale (h : AxisCost r f b) (hc : 0 ≤ c) : AxisCost r (fun x => c * f x) (c*b) := by
  unfold AxisCost
  simp_rw [mul_left_comm _ c]
  refine ⟨h.1.const_mul c,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 hc

theorem add (h : AxisCost r f b) (h' : AxisCost r g c) :
    AxisCost r (fun x => f x + g x) (b+c) := by
  unfold AxisCost
  simp_rw [mul_add]
  exact ⟨h.1.add h'.1,(integral_add h.1 h'.1).trans_le (add_le_add h.2 h'.2)⟩

theorem one (hi : Integrable r) (hle : ∫ x, r x ≤ b) : AxisCost r (fun _ => 1) b := by
  simpa only [AxisCost,mul_one] using And.intro hi hle

theorem indicator (hi : IntegrableOn r (s := {x | g x = 1}))
    (hg : ∀ x, g x = 0 ∨ g x = 1) (hm : Measurable g)
    (hle : ∫ x in {x | g x = 1}, r x ≤ b) : AxisCost r g b := by
  have hs : MeasurableSet {x | g x = 1} := measurableSet_eq_fun hm measurable_const
  have he (x : ℝ) : r x * g x = {x | g x = 1}.indicator r x := by
    rcases hg x with h|h <;> simp [Set.indicator,h]
  unfold AxisCost
  simp_rw [he]
  exact ⟨(integrable_indicator_iff hs).mpr hi,(integral_indicator hs).trans_le hle⟩

theorem restricted {t : Set ℝ} (ht : MeasurableSet t) (hi : IntegrableOn r t)
    (hle : ∫ x in t, r x ≤ b) : AxisCost r (t.indicator (fun _ => 1)) b := by
  have he (x : ℝ) : r x * t.indicator (fun _ => (1:ℝ)) x = t.indicator r x := by
    unfold Set.indicator
    split <;> simp
  unfold AxisCost
  simp_rw [he]
  exact ⟨(integrable_indicator_iff ht).mpr hi,(integral_indicator ht).trans_le hle⟩

theorem signed (h : AxisCost r f b) {σ : ℝ} (hσ : |σ| = 1) :
    AxisCost (fun x => r (σ*x)) (fun x => f (σ*x)) b := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl | rfl
  · simpa only [one_mul] using h
  simp only [AxisCost,neg_mul,one_mul]
  exact ⟨h.1.comp_neg,(integral_neg_eq_self (fun x => r x * f x) volume).trans_le h.2⟩

theorem product {k : ℕ} {ρ F : Fin k → ℝ → ℝ} {B : Fin k → ℝ}
    (hr : ∀ j x, 0 ≤ ρ j x) (hf : ∀ j x, 0 ≤ F j x)
    (h : ∀ j, AxisCost (ρ j) (F j) (B j)) :
    Integrable (fun z : Ambient k => (∏ j, ρ j (z j)) * ∏ j, F j (z j)) ∧
      (∫ z : Ambient k, (∏ j, ρ j (z j)) * ∏ j, F j (z j)) ≤ ∏ j, B j := by
  let p (j : Fin k) (x : ℝ) := ρ j x * F j x
  have he (z : Ambient k) :
      (∏ j, ρ j (z j)) * (∏ j, F j (z j)) = ∏ j, p j (z j) :=
    Finset.prod_mul_distrib.symm
  simp_rw [he]
  refine ⟨ambient_integrable_prod (f := p) (fun j => (h j).1),?_⟩
  rw [ambient_integral_prod p]
  exact Finset.prod_le_prod₀
    (fun j _ => integral_nonneg (fun x => mul_nonneg (hr j x) (hf j x)))
    (fun j _ => (h j).2)

end AxisCost

variable {d : ℕ} {i : Fin (4*d)} {c : ℝ}

theorem Mass.of_product (hd : 100000000 ≤ d) (hi : head (some i))
    {p : Ambient d → ℝ} {f : HeadIndex → ℝ → ℝ} {b : HeadIndex → ℝ}
    (hp : Measurable p) (hpn : ∀ ξ, 0 ≤ p ξ)
    (hf : ∀ j, Measurable (f j)) (hfn : ∀ j x, 0 ≤ f j x)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ productTest f (headCoords hd ξ))
    (h : ∀ δ : HeadIndex → ℝ, (∀ j, |δ j| ≤ 0.00025) →
      ∀ j, AxisCost (effective hd hi δ j) (f j) (b j))
    (hb : ∏ j, b j ≤ c) :
    Mass hd (some i) p c := by
  refine Mass.of_effective hd hi hp hpn (productTest_measurable hf)
    (productTest_nonneg hfn) hle ?_
  intro δ hδ
  have ha := AxisCost.product (effective_nonneg hd hi δ) hfn (h δ hδ)
  exact ⟨ha.1,ha.2.trans hb⟩


end StrictPolya.Rows
end
end

/-! ## The conditional one-dimensional Gaussian density and its mass -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set StrictPolya.Random Multipliers

def gaussSample (t e z x : ℝ) := shiftDensity z * gaussDensity (x + (t*z + e))

theorem gaussSample_continuous (t e : ℝ) :
    Continuous (Function.uncurry (gaussSample t e)) :=
  (shiftDensity_continuous.comp continuous_fst).mul
    (gaussDensity_continuous.comp
      (continuous_snd.add ((continuous_const.mul continuous_fst).add continuous_const)))

theorem gaussSample_integrable (t e : ℝ) (s : Set ℝ) :
    Integrable (Function.uncurry (gaussSample t e))
      ((volume.restrict (Icc (-1:ℝ) 1)).prod (volume.restrict s)) := by
  rw [integrable_prod_iff (gaussSample_continuous t e).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun z =>
    (gaussDensity_integrable.comp_add_right (t*z+e)).integrableOn.const_mul (shiftDensity z),?_⟩
  have he (z x : ℝ) : ‖Function.uncurry (gaussSample t e) (z,x)‖ =
      shiftDensity z * gaussDensity (x + (t*z + e)) :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg
      (mul_nonneg (shiftDensity_nonneg _) (gaussDensity_pos _).le))
  simp_rw [he,integral_const_mul]
  exact averagedProbability_integrable t e s

theorem shiftedGauss_eq (t e x : ℝ) : shiftedGauss t e x =
    ∫ z in Icc (-1:ℝ) 1, gaussSample t e z x := by
  unfold shiftedGauss shiftAverage gaussSample
  simp_rw [add_assoc x e,add_comm e]

theorem shiftedGauss_measurable (t e : ℝ) : Measurable (shiftedGauss t e) := by
  rw [funext (shiftedGauss_eq t e)]
  exact (gaussSample_continuous t e).stronglyMeasurable.integral_prod_left.measurable

theorem shiftedGauss_integrable (t e : ℝ) : Integrable (shiftedGauss t e) := by
  have h := gaussSample_integrable t e univ
  rw [Measure.restrict_univ] at h
  rw [funext (shiftedGauss_eq t e)]
  exact h.integral_prod_right

theorem shiftedGauss_setIntegral (t e : ℝ) (s : Set ℝ) :
    ∫ x in s, shiftedGauss t e x = averagedProbability t e s := by
  simp_rw [shiftedGauss_eq]
  rw [← integral_integral_swap (gaussSample_integrable t e s)]
  unfold averagedProbability gaussSample
  simp_rw [integral_const_mul]

theorem shiftedGauss_integral (t e : ℝ) : ∫ x, shiftedGauss t e x = 1 := by
  have he := shiftedGauss_setIntegral t e univ
  simp only [Measure.restrict_univ,averagedProbability,integral_add_right_eq_self,
    gaussDensity_integral,mul_one,shiftDensity_integral_Icc] at he
  exact he

theorem shiftedGauss_neg (t e x : ℝ) : shiftedGauss t e (-x) = shiftedGauss t (-e) x := by
  unfold shiftedGauss
  rw [← shiftAverage_neg_width t gaussDensity (x + -e)]
  unfold shiftAverage
  have he (z : ℝ) : -x + e + t * z = -(x + -e + -t * z) := by ring
  simp_rw [he,gaussDensity_neg]

theorem shiftedGauss_signed (t e x : ℝ) {σ : ℝ} (hσ : |σ| = 1) :
    shiftedGauss t (σ*e) (σ*x) = shiftedGauss t e x := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl | rfl
  · simp
  · simp [shiftedGauss_neg]

theorem shiftedGauss_miss {d : ℕ} (hd : 100000000 ≤ d) (j : ℕ) {e : ℝ}
    (he : |e| ≤ 0.00025) :
    ∫ x in enlargedMiss j 0, shiftedGauss (shiftWidth d j) e x ≤ missProb j := by
  rw [shiftedGauss_setIntegral]
  exact averaged_miss_initial hd j he


end StrictPolya.Rows
end
end

/-! ## Marginal mass at the selected output axis -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set StrictPolya.Random Multipliers
variable {d : ℕ} {i : Fin (4*d)} {t T c : ℝ}

def ownWeight (t c : ℝ) :=
  (Icc c 2.4).indicator (fun y => axisDensity t y / widthRatio t)

theorem ownWeight_integrable (h : HeadData t T c) : Integrable (ownWeight t c) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (h.axisDensity_continuous.div_const _).integrableOn_Icc

theorem ownWeight_integral (t c : ℝ) : (∫ x, ownWeight t c x) =
    (∫ x in Icc c 2.4, axisDensity t x) / widthRatio t := by
  rw [ownWeight,integral_indicator measurableSet_Icc,integral_div]

theorem ownWeight_nonneg (h : HeadData t T c) (x : ℝ) : 0 ≤ ownWeight t c x := by
  unfold ownWeight indicator
  split
  next hx => exact div_nonneg (h.axisDensity_nonneg hx) h.widthRatio_pos.le
  · exact le_rfl

theorem ownWeight_measurable (h : HeadData t T c) : Measurable (ownWeight t c) :=
  continuousOn_indicator_measurable (h.axisDensity_continuous.div_const _) measurableSet_Icc

theorem ownWeight_signed (i : Fin (4*d)) (x : ℝ) :
    ownWeight (shiftWidth d (axis i)) (lowerEdge (axis i)) (Rows.sign i*x) =
      ownDensity i x := rfl

def ownMass (d j : ℕ) : ℝ :=
  if j < 50 then 1.40 else 2.69 / widthRatio (shiftWidth d j)

theorem ownMass_pos (d j : ℕ) : 0 < ownMass d j := by
  have h := shiftWidth_pos d j
  unfold ownMass widthRatio
  split <;> positivity

theorem ownWeight_cost (d : ℕ) {j : ℕ} (hj : j < 1500) :
    AxisCost (ownWeight (shiftWidth d j) (lowerEdge j)) (fun _ => 1) (ownMass d j) := by
  have h := headData_of_index d hj
  apply AxisCost.one (ownWeight_integrable h)
  rw [ownWeight_integral,ownMass]
  by_cases hk : j < 50
  · simp only [groupWidth,lowerEdge,shiftWidth,hk,ite_true] at h ⊢
    simpa only [widthRatio,div_self (by norm_num : (0.72:ℝ) ≠ 0),div_one] using
      axisDensity_first_mass h
  · simp only [groupWidth,lowerEdge,hk,ite_false] at h ⊢
    exact div_le_div_of_nonneg_right (axisDensity_second_mass h) h.widthRatio_pos.le

theorem ownDensity_cost (hd : 100000000 ≤ d) (hi : head (some i)) :
    AxisCost (ownDensity i) (fun _ => 1) (ownMass d (axis i)) :=
  (ownWeight_cost d (head_axis hd hi)).signed (sign_abs i)

theorem marginal_measurable (hd : 100000000 ≤ d) (hi : head (some i)) (δ : HeadIndex → ℝ)
    (j : HeadIndex) : Measurable (marginal hd hi δ j) := by
  unfold marginal
  by_cases hj : j = ownIndex hd hi
  · simp only [hj,ite_true]
    exact ownDensity_measurable hd hi
  · simp only [hj,ite_false]
    exact shiftedGauss_measurable _ _

theorem effective_measurable (hd : 100000000 ≤ d) (hi : head (some i)) (δ : HeadIndex → ℝ)
    (j : HeadIndex) : Measurable (effective hd hi δ j) :=
  (marginal_measurable hd hi δ j).mul (priorMask_measurable _ _)


end StrictPolya.Rows
end
end

/-! ## Total head-row prices with all preceding misses retained -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set StrictPolya.Random Multipliers

def axisBase (d : ℕ) (a j : HeadIndex) : ℝ :=
  (if j < a then missProb j else 1) * (if j = a then ownMass d a else 1)

def baseMass (d j : ℕ) := preMissProb j * ownMass d j

theorem missProb_pos (j : ℕ) : 0 < missProb j := by
  unfold missProb
  split <;> norm_num

theorem axisBase_pos (d : ℕ) (a j : HeadIndex) : 0 < axisBase d a j := by
  unfold axisBase
  have hp := missProb_pos j
  have hq := ownMass_pos d a
  split_ifs <;> positivity

theorem baseMass_pos (d j : ℕ) : 0 < baseMass d j :=
  mul_pos (Finset.prod_pos fun _ _ => missProb_pos _) (ownMass_pos d j)

theorem product_fin_prefix {n : ℕ} (a : Fin n) (f : ℕ → ℝ) :
    (∏ j : Fin n, if j < a then f j else 1) = ∏ k ∈ Finset.range a.val, f k := by
  rw [← Finset.prod_filter]
  refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun j hj => Finset.mem_range.mpr (show j < a from (Finset.mem_filter.mp hj).2)
  · exact fun _ _ _ _ h => Fin.ext h
  · intro k hk
    have h := Finset.mem_range.mp hk
    exact ⟨⟨k,h.trans a.isLt⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem product_axisBase (d : ℕ) (a : HeadIndex) :
    (∏ j, axisBase d a j) = baseMass d a := by
  unfold axisBase baseMass preMissProb
  rw [Finset.prod_mul_distrib,product_fin_prefix,
    Finset.prod_ite_eq' _ _ (fun _ => ownMass d a),ite_eq_left (Finset.mem_univ _)]

theorem axisBase_prior (d : ℕ) {a j : HeadIndex} (h : j < a) :
    axisBase d a j = missProb j := by
  simp [axisBase,h,h.ne]

theorem axisBase_after (d : ℕ) {a j : HeadIndex} (h : a < j) :
    axisBase d a j = 1 := by
  simp [axisBase,h.ne',not_lt.mpr h.le]

theorem axisBase_own (d : ℕ) (a : HeadIndex) :
    axisBase d a a = ownMass d a := by
  simp [axisBase]

variable {d : ℕ} {i : Fin (4*d)} {δ : HeadIndex → ℝ}

theorem axisCost_base (hd : 100000000 ≤ d) (hi : head (some i))
    (hδ : ∀ j, |δ j| ≤ 0.00025) (j : HeadIndex) :
    AxisCost (effective hd hi δ j) (fun _ => 1) (axisBase d (ownIndex hd hi) j) := by
  rcases lt_trichotomy j (ownIndex hd hi) with h|rfl|h
  · rw [effective_prior hd hi δ h,axisBase_prior d h]
    apply AxisCost.one ((shiftedGauss_integrable _ _).indicator
      (measurableSet_enlargedMiss _ _))
    rw [integral_indicator (measurableSet_enlargedMiss _ _)]
    exact shiftedGauss_miss hd j (hδ j)
  · rw [effective_own,axisBase_own]
    exact ownDensity_cost hd hi
  · rw [effective_after hd hi δ h,axisBase_after d h]
    exact AxisCost.one (shiftedGauss_integrable _ _) (shiftedGauss_integral _ _).le

theorem effective_integrable (hd : 100000000 ≤ d) (hi : head (some i))
    (hδ : ∀ j, |δ j| ≤ 0.00025) (j : HeadIndex) :
    Integrable (effective hd hi δ j) := by
  simpa only [mul_one] using (axisCost_base hd hi hδ j).1

theorem effective_mass (hd : 100000000 ≤ d) (hi : head (some i))
    (hδ : ∀ j, |δ j| ≤ 0.00025) (j : HeadIndex) :
    ∫ x, effective hd hi δ j x ≤ axisBase d (ownIndex hd hi) j := by
  simpa only [mul_one] using (axisCost_base hd hi hδ j).2

theorem head_mass (hd : 100000000 ≤ d) (hi : head (some i)) :
    Mass hd (some i) (fun _ => 1) (baseMass d (axis i)) := by
  refine Mass.of_product hd hi (f := fun _ _ => 1) (b := axisBase d (ownIndex hd hi))
    measurable_const (fun _ => zero_le_one) (fun _ => measurable_const)
    (fun _ _ => zero_le_one) ?_ (fun _ hδ => axisCost_base hd hi hδ)
    (product_axisBase d (ownIndex hd hi)).le
  intro ξ _
  unfold productTest
  rw [Finset.prod_const_one]


end StrictPolya.Rows
end
end

/-! ## Moments of a translated Gaussian and the shift law -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

theorem gaussDensity_second_integrable :
    Integrable (fun x => gaussDensity x * x^2) := by
  have he (x : ℝ) : gaussDensity x * x^2 = |x|^2 * exp (-x^2) / √π := by
    rw [sq_abs,gaussDensity]
    ring
  simp_rw [he]
  exact (gaussian_abs_moment_integrable 2).div_const _

theorem gaussDensity_second :
    ∫ x, gaussDensity x * x^2 = 1/2 := by
  have he (x : ℝ) : gaussDensity x * x^2 = |x|^2 * exp (-x^2) / √π := by
    rw [sq_abs,gaussDensity]
    ring
  simp_rw [he]
  rw [integral_div,gaussian_abs_moment,
    show (((2:ℕ):ℝ)+1)/2 = 1/2 + 1 by norm_num,
    Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),Gamma_one_half_eq]
  field_simp

theorem gaussDensity_bias_integrable (a : ℝ) :
    Integrable (fun x => gaussDensity x * (x-a)^2) := by
  have h := (gaussDensity_second_integrable.add (gaussDensity_integrable.mul_const (a^2))).const_mul
    (2:ℝ)
  have hc : Continuous (fun x => gaussDensity x * (x-a)^2) :=
    gaussDensity_continuous.mul ((continuous_id.sub continuous_const).pow 2)
  apply h.mono' hc.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gaussDensity_pos _).le (sq_nonneg _))]
  simp only [Pi.add_apply]
  rw [← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (x+a)]) (gaussDensity_pos _).le

theorem gaussDensity_bias (a : ℝ) :
    ∫ x, gaussDensity x * (x-a)^2 = 1/2 + a^2 := by
  have h := gaussDensity_bias_integrable a
  have he (x : ℝ) : gaussDensity x * (x-a)^2 + gaussDensity (-x) * (-x-a)^2 =
      2 * (gaussDensity x * x^2 + gaussDensity x * a^2) := by
    rw [gaussDensity_neg]
    ring
  have hs := integral_add h h.comp_neg
  simp_rw [he] at hs
  rw [integral_neg_eq_self (fun x => gaussDensity x * (x-a)^2),integral_const_mul,
    integral_add gaussDensity_second_integrable (gaussDensity_integrable.mul_const _),
    integral_mul_const,gaussDensity_integral,gaussDensity_second] at hs
  linarith only [hs]

theorem gaussDensity_translated_integrable (a : ℝ) :
    Integrable (fun x => gaussDensity (x+a) * x^2) := by
  simpa only [add_sub_cancel_right] using (gaussDensity_bias_integrable a).comp_add_right a

theorem gaussDensity_translated (a : ℝ) : ∫ x, gaussDensity (x+a) * x^2 = 1/2 + a^2 := by
  simpa only [add_sub_cancel_right] using
    (integral_add_right_eq_self (μ := volume) (fun x => gaussDensity x * (x-a)^2) a).trans
      (gaussDensity_bias a)

theorem shifted_second (t e : ℝ) :
    ∫ z in Icc (-1:ℝ) 1, shiftDensity z * (1/2 + (t*z + e)^2) = 1/2 + t^2/15 + e^2 := by
  have h₀ := shiftDensity_continuous.integrableOn_Icc (a := -1) (b := 1) (μ := volume)
  have h₁ : IntegrableOn (fun z => shiftDensity z * z) (Icc (-1:ℝ) 1) :=
    (shiftDensity_continuous.mul continuous_id).integrableOn_Icc
  have h₂ : IntegrableOn (fun z => shiftDensity z * z^2) (Icc (-1:ℝ) 1) :=
    (shiftDensity_continuous.mul (continuous_id.pow 2)).integrableOn_Icc
  have h₁' : (∫ z in Icc (-1:ℝ) 1, shiftDensity z * z) = 0 := by
    simpa using shiftDensity_odd_moment 0
  have h₂' : (∫ z in Icc (-1:ℝ) 1, shiftDensity z * z^2) = 1/15 := by
    simpa using shiftDensity_even_moment 1
  have he (z : ℝ) : shiftDensity z * (1/2 + (t*z + e)^2) =
      (1/2 + e^2) * shiftDensity z + (2*t*e)*(shiftDensity z*z) +
        t^2*(shiftDensity z*z^2) := by ring
  simp_rw [he]
  rw [integral_add (show Integrable (fun z => (1/2 + e^2) * shiftDensity z + (2*t*e)*(shiftDensity z*z))
    (volume.restrict (Icc (-1:ℝ) 1)) from
    (h₀.const_mul (1/2+e^2)).add (h₁.const_mul (2*t*e))) (h₂.const_mul _),
    integral_add (h₀.const_mul _) (h₁.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,
    shiftDensity_integral_Icc,h₁',h₂']
  ring


end StrictPolya.Rows
end
end

/-! ## Exact integral identities on the angular transition interval -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

theorem ramp_cos_integral :
    ∫ x in (0:ℝ)..0.09, cos (ramp x) = 0.09 * (2 / π) := by
  have he : EqOn (fun x => cos (ramp x)) (fun x => cos (turnRate*x)) (uIcc 0 0.09) := by
    rw [uIcc_of_le (by norm_num)]
    intro x hx
    simp only [ramp_middle hx]
  apply mul_left_cancel₀ turnRate_pos.ne'
  rw [intervalIntegral.integral_congr he,intervalIntegral.mul_integral_comp_mul_left,
    integral_cos,mul_zero,show turnRate * 0.09 = π/2 by unfold turnRate;ring,
    sin_zero,sin_pi_div_two,turnRate]
  field_simp
  ring

theorem ramp_sin_integral :
    ∫ x in (0:ℝ)..0.09, sin (ramp x) = 0.09 * (2 / π) := by
  have h := intervalIntegral.integral_comp_sub_left
    (a:=0) (b:=0.09) (fun x => cos (ramp x)) 0.09
  simp only [ramp_flip,cos_pi_div_two_sub,sub_self,sub_zero,ramp_cos_integral] at h
  exact h

theorem ramp_sq_cos_cont : Continuous (fun x => cos (ramp x)^2) :=
  (Real.continuous_cos.comp ramp_continuous).pow 2

theorem ramp_sq_sin_cont : Continuous (fun x => sin (ramp x)^2) :=
  (Real.continuous_sin.comp ramp_continuous).pow 2

theorem ramp_sq_integrals :
    (∫ x in (0:ℝ)..0.09, cos (ramp x)^2) = 0.045 ∧
    (∫ x in (0:ℝ)..0.09, sin (ramp x)^2) = 0.045 := by
  have h := intervalIntegral.integral_comp_sub_left
    (a:=0) (b:=0.09) (fun x => cos (ramp x)^2) 0.09
  simp only [ramp_flip,cos_pi_div_two_sub,sub_self,sub_zero] at h
  have h' := intervalIntegral.integral_add
    ((ramp_sq_sin_cont).intervalIntegrable (μ := volume) 0 0.09)
    ((ramp_sq_cos_cont).intervalIntegrable (μ := volume) 0 0.09)
  simp only [sin_sq_add_cos_sq,intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at h'
  constructor <;> linarith only [h,h']

theorem ramp_cos_sq_integral (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ x in Icc (a-δ) (a+0.09), cos (ramp (x-a))^2 = 0.045 + δ := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith only [hδ]),
    intervalIntegral.integral_comp_sub_right (fun x => cos (ramp x)^2),
    sub_right_comm,sub_self,zero_sub,add_sub_cancel_left]
  have hc := ramp_sq_cos_cont
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
    (hc.intervalIntegrable _ _),ramp_sq_integrals.1]
  have he : EqOn (fun x => cos (ramp x)^2) (fun _ => (1:ℝ)) (uIcc (-δ) 0) := by
    rw [uIcc_of_le (neg_nonpos.mpr hδ)]
    intro x hx
    simp [ramp_zero hx.2]
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem ramp_sin_sq_integral (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ x in Icc a (a+0.09+δ), sin (ramp (x-a))^2 = 0.045 + δ := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith only [hδ]),
    intervalIntegral.integral_comp_sub_right (fun x => sin (ramp x)^2),
    sub_self,add_sub_right_comm,add_sub_cancel_left]
  have hc := ramp_sq_sin_cont
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0.09)
    (hc.intervalIntegrable _ _),ramp_sq_integrals.2]
  have he : EqOn (fun x => sin (ramp x)^2) (fun _ => (1:ℝ)) (uIcc 0.09 (0.09+δ)) := by
    rw [uIcc_of_le (le_add_of_nonneg_right hδ)]
    intro x hx
    simp [ramp_full hx.1]
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul]
  ring


end StrictPolya.Rows
end
end

/-! ## Bounds for one-dimensional costs on transitions and gates -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real

variable {r s f : ℝ → ℝ} {a b c m t e : ℝ}

theorem AxisCost.of_density {u : Set ℝ} (hu : MeasurableSet u)
    (hr : Measurable r) (hrn : ∀ x, 0 ≤ r x)
    (hρ : ∀ x ∈ u, r x ≤ m) (hf : IntegrableOn f u)
    (hfn : ∀ x ∈ u, 0 ≤ f x) (hb : m * (∫ x in u, f x) ≤ b) :
    AxisCost r (u.indicator f) b := by
  have h : IntegrableOn (fun x => r x * f x) u := hf.bdd_mul hr.aestronglyMeasurable
    ((ae_restrict_mem hu).mono fun x hx => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hrn x)]
      exact hρ x hx)
  unfold AxisCost
  simp_rw [← indicator_mul_right]
  refine ⟨(integrable_indicator_iff hu).mpr h,?_⟩
  rw [integral_indicator hu]
  refine le_trans ?_ hb
  rw [← integral_const_mul]
  exact setIntegral_mono_on h (hf.const_mul _) hu
    (fun x hx => mul_le_mul_of_nonneg_right (hρ x hx) (hfn x hx))

theorem AxisCost.smaller (h : AxisCost r f b) (hs : Measurable s) (hsn : ∀ x, 0 ≤ s x)
    (hle : ∀ x, s x ≤ r x) (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x) :
    AxisCost s f b :=
  h.dominated hs hf (fun x => mul_nonneg (hsn x) (hfn x))
    (fun x => mul_le_mul_of_nonneg_right (hle x) (hfn x))

theorem AxisCost.shifted_signed (h : AxisCost (shiftedGauss t (a*e)) f b) (ha : |a| = 1) :
    AxisCost (shiftedGauss t e) (fun x => f (a*x)) b := by
  have h' := h.signed ha
  simp_rw [shiftedGauss_signed _ _ _ ha] at h'
  exact h'

theorem AxisCost.ramp_cos (hr : Measurable r) (hrn : ∀ x, 0 ≤ r x)
    (hδ : 0 ≤ c) (hρ : ∀ x ∈ Icc (a-c) (a+0.09), r x ≤ m) :
    AxisCost r ((Icc (a-c) (a+0.09)).indicator (fun x => cos (ramp (x-a))^2))
      (m * (0.045+c)) :=
  AxisCost.of_density measurableSet_Icc hr hrn hρ
    (ramp_sq_cos_cont.comp (continuous_id.sub continuous_const)).integrableOn_Icc
    (fun _ _ => sq_nonneg _) (by rw [ramp_cos_sq_integral a hδ])

theorem AxisCost.ramp_sin (hr : Measurable r) (hrn : ∀ x, 0 ≤ r x)
    (hδ : 0 ≤ c) (hρ : ∀ x ∈ Icc a (a+0.09+c), r x ≤ m) :
    AxisCost r ((Icc a (a+0.09+c)).indicator (fun x => sin (ramp (x-a))^2))
      (m * (0.045+c)) :=
  AxisCost.of_density measurableSet_Icc hr hrn hρ
    (ramp_sq_sin_cont.comp (continuous_id.sub continuous_const)).integrableOn_Icc
    (fun _ _ => sq_nonneg _) (by rw [ramp_sin_sq_integral a hδ])

theorem ownWeight_bound {T A : ℝ} (h : HeadData t T c)
    (hA : axisDensity t c ≤ A) (x : ℝ) : ownWeight t c x ≤ A / widthRatio t := by
  have hc := h.c_bounds
  have hp : 0 ≤ A := (h.axisDensity_nonneg ⟨le_rfl,by linarith only [hc.2]⟩).trans hA
  unfold ownWeight indicator
  split
  next hx =>
    exact div_le_div_of_nonneg_right ((h.axisDensity_decay_le le_rfl hx hA).trans
      (mul_le_of_le_one_right hp (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hx.1)))))
      h.widthRatio_pos.le
  · exact div_nonneg hp h.widthRatio_pos.le

theorem first_data : HeadData 0.72 0.72 0.83 :=
  ⟨by norm_num,le_rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem ownWeight_first_bound (x : ℝ) : ownWeight 0.72 0.83 x ≤ 4 := by
  simpa only [widthRatio,div_self (by norm_num : (0.72:ℝ) ≠ 0),div_one] using
    ownWeight_bound first_data (axisDensity_first first_data) x

theorem shiftedGauss_first_le (he : |e| ≤ 0.00025) (h : 0.72 ≤ a-0.00025)
    {x : ℝ} (hx : a ≤ x) : shiftedGauss 0.72 e x ≤ avgDensity (a-0.00025) := by
  have h' : a-0.00025 ≤ x+e := by linarith only [hx,(abs_le.mp he).1]
  exact avgDensity_antitone h (h.trans h') h'

theorem shiftedGauss_first_ge (he : |e| ≤ 0.00025) {x : ℝ} (hx : 0.72 ≤ x-0.00025)
    (h : x ≤ a) : avgDensity (a+0.00025) ≤ shiftedGauss 0.72 e x := by
  have h₁ : 0.72 ≤ x+e := by linarith only [hx,(abs_le.mp he).1]
  have h₂ : x+e ≤ a+0.00025 := by linarith only [h,(abs_le.mp he).2]
  exact avgDensity_antitone h₁ (h₁.trans h₂) h₂

theorem shiftedGauss_first_field (he : |e| ≤ 0.00025) {x : ℝ} (hx : 0.83 ≤ x) :
    shiftedGauss 0.72 e x ≤ 0.287 := by
  apply (shiftedGauss_first_le he (by norm_num) hx).trans
  have h := (abs_le.mp (gaussian_local_0_83 (s := -0.00025) (by norm_num)).1).2
  rw [sub_eq_add_neg]
  linarith only [h]

theorem shiftedGauss_gate (he : |e| ≤ 0.00025) :
    ∫ x in Icc (-0.8135:ℝ) 0.8135, shiftedGauss 0.72 e x ≤ 0.7343 := by
  rw [shiftedGauss_setIntegral]
  apply (residual_probability_bounds (by norm_num) he).2.1.trans
  have h := (abs_le.mp (gaussian_local_0_83 (s := -0.01625) (by norm_num)).2).2
  rw [show (0.8135:ℝ) + 0.00025 = 0.83 + -0.01625 by norm_num]
  norm_num at h
  linarith only [h]


end StrictPolya.Rows
end
end

/-! ## Products with one or two distinguished coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {n : ℕ}

def before (a : Fin n) (p : ℝ) (j : Fin n) : ℝ := if j < a then p else 1
def atAxis (a : Fin n) (p : ℝ) (j : Fin n) : ℝ := if j = a then p else 1
def between (a b : Fin n) (p : ℝ) (j : Fin n) : ℝ := if a < j ∧ j < b then p else 1

theorem prod_before (a : Fin n) (p : ℝ) : ∏ j, before a p j = p ^ a.val := by
  unfold before
  rw [← Finset.prod_filter,Finset.prod_const]
  rw [show Finset.univ.filter (fun j => j < a) = Finset.Iio a from by ext; simp,
    Fin.card_Iio]

theorem prod_atAxis (a : Fin n) (p : ℝ) : ∏ j, atAxis a p j = p := by
  unfold atAxis
  rw [Finset.prod_ite_eq' _ _ (fun _ => p),ite_eq_left (Finset.mem_univ _)]

theorem prod_between (a b : Fin n) (p : ℝ) :
    ∏ j, between a b p j = p ^ (b.val-a.val-1) := by
  unfold between
  rw [← Finset.prod_filter,Finset.prod_const]
  rw [show Finset.univ.filter (fun j => a < j ∧ j < b) = Finset.Ioo a b from by ext; simp,
    Fin.card_Ioo]

def firstCost (a : Fin n) (p c : ℝ) (j : Fin n) := before a p j * atAxis a c j

theorem prod_firstCost (a : Fin n) (p c : ℝ) :
    ∏ j, firstCost a p c j = p ^ a.val * c := by
  unfold firstCost
  rw [Finset.prod_mul_distrib,prod_before,prod_atAxis]

def doubleCost (a b : Fin n) (p c q u : ℝ) (j : Fin n) :=
  firstCost a p c j * between a b q j * atAxis b u j

theorem prod_doubleCost (a b : Fin n) (p c q u : ℝ) :
    ∏ j, doubleCost a b p c q u j = p ^ a.val * c * q ^ (b.val-a.val-1) * u := by
  unfold doubleCost
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,prod_firstCost,prod_between,prod_atAxis]

theorem firstCost_cases {a : Fin n} {p c : ℝ} {r f : Fin n → ℝ → ℝ}
    (h₁ : ∀ j, j < a → AxisCost (r j) (f j) p)
    (h₂ : AxisCost (r a) (f a) c)
    (h₃ : ∀ j, a < j → AxisCost (r j) (f j) 1)
    (j : Fin n) : AxisCost (r j) (f j) (firstCost a p c j) := by
  rcases lt_trichotomy j a with h|rfl|h
  · simpa only [firstCost,before,atAxis,h,h.ne,ite_true,ite_false,mul_one] using h₁ j h
  · simpa only [firstCost,before,atAxis,lt_self_iff_false,ite_false,ite_true,one_mul] using h₂
  · simpa only [firstCost,before,atAxis,not_lt.mpr h.le,h.ne',ite_false,mul_one] using h₃ j h

theorem doubleCost_cases {a b : Fin n} (hab : a < b) {p c q u : ℝ} {r f : Fin n → ℝ → ℝ}
    (h₁ : ∀ j, j < a → AxisCost (r j) (f j) p)
    (h₂ : AxisCost (r a) (f a) c)
    (h₃ : ∀ j, a < j → j < b → AxisCost (r j) (f j) q)
    (h₄ : AxisCost (r b) (f b) u)
    (h₅ : ∀ j, b < j → AxisCost (r j) (f j) 1)
    (j : Fin n) : AxisCost (r j) (f j) (doubleCost a b p c q u j) := by
  unfold doubleCost firstCost before between atAxis
  rcases lt_trichotomy j a with h|rfl|h
  · simpa [h,h.ne,(h.trans hab).ne,not_lt.mpr h.le] using h₁ j h
  · simpa [hab.ne] using h₂
  rcases lt_trichotomy j b with h'|rfl|h'
  · simpa [h,h.ne',h',h'.ne,not_lt.mpr h.le] using h₃ j h h'
  · simpa [h.ne',not_lt.mpr h.le] using h₄
  · simpa [not_lt.mpr h.le,h.ne',not_lt.mpr h'.le,h'.ne'] using h₅ j h'


end StrictPolya.Rows
end
end

/-! ## Tensor product estimate with an active lower gate -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set StrictPolya.Random Multipliers
variable {d : ℕ} {i : Fin (4*d)} {δ : HeadIndex → ℝ}

theorem step_head (hd : 100000000 ≤ d) (j : Step) : head (some (step hd j)) :=
  show j.val < 3000 from lt_trans j.isLt (by decide)

def stepHead (j : Step) : HeadIndex := ⟨j.val/2,by have := j.isLt; omega⟩

theorem stepHead_lt (j : Step) : (stepHead j).val < 50 := by
  have h : j.val < 100 := j.isLt
  change j.val/2 < 50
  omega

theorem stepHead_own (hd : 100000000 ≤ d) (j : Step) :
    stepHead j = ownIndex hd (step_head hd j) := Fin.ext (step_axis hd j).symm

theorem stepHead_axis (hd : 100000000 ≤ d) (j : Step) :
    headEmbed hd (stepHead j) = axis (step hd j) := Fin.ext (step_axis hd j).symm

theorem stepHead_shift (d : ℕ) (j : Step) : shiftWidth d (stepHead j) = 0.72 :=
  ite_eq_left (stepHead_lt j)

theorem effective_axis_first (hd : 100000000 ≤ d) (hi : head (some i))
    (δ : HeadIndex → ℝ) {j : HeadIndex} (hj : j < ownIndex hd hi) (hj' : j.val < 50)
    (x : ℝ) : effective hd hi δ j x ≤ shiftedGauss 0.72 (δ j) x := by
  have h := effective_other hd hi δ hj.ne x
  rwa [shiftWidth,ite_eq_left hj'] at h

def centered (a : ℝ) := (Icc (-a) a).indicator (fun _ => (1:ℝ))

theorem centered_measurable (a : ℝ) : Measurable (centered a) :=
  measurable_const.indicator measurableSet_Icc

theorem centered_nonneg (a x : ℝ) : 0 ≤ centered a x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem axisCost_centered (hd : 100000000 ≤ d) (hi : head (some i))
    (hδ : ∀ j, |δ j| ≤ 0.00025) {j : HeadIndex} (hj : j < ownIndex hd hi)
    (hj' : j.val < 50) :
    AxisCost (effective hd hi δ j) (centered 0.8135) 0.7343 := by
  have h := AxisCost.restricted measurableSet_Icc
    (shiftedGauss_integrable 0.72 (δ j)).integrableOn (shiftedGauss_gate (hδ j))
  exact h.smaller (effective_measurable hd hi δ j) (effective_nonneg hd hi δ j)
    (effective_axis_first hd hi δ hj hj') (centered_measurable _) (centered_nonneg _)

def gateTest (a : HeadIndex) (f : ℝ → ℝ) (j : HeadIndex) : ℝ → ℝ :=
  if j < a then centered 0.8135 else if j = a then f else fun _ => 1

theorem gateTest_measurable (a : HeadIndex) {f : ℝ → ℝ} (hf : Measurable f)
    (j : HeadIndex) : Measurable (gateTest a f j) := by
  unfold gateTest
  split_ifs
  · exact centered_measurable _
  · exact hf
  · exact measurable_const

theorem gateTest_nonneg (a : HeadIndex) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (j : HeadIndex) (x : ℝ) : 0 ≤ gateTest a f j x := by
  unfold gateTest
  split_ifs
  · exact centered_nonneg _ _
  · exact hf _
  · exact zero_le_one

theorem gateTest_eq (hd : 100000000 ≤ d) (a : HeadIndex) (f : ℝ → ℝ)
    {ξ : Ambient d} (h : 0 < gate (headEmbed hd a) ξ) :
    productTest (gateTest a f) (headCoords hd ξ) = f (ξ (headEmbed hd a)) := by
  unfold productTest
  rw [Finset.prod_eq_single_of_mem a (Finset.mem_univ _)]
  · simp only [gateTest,lt_self_iff_false,ite_false,ite_true,headCoords_apply]
  intro j _ hj
  unfold gateTest
  split
  next hj' =>
    have h' := gate_pos.mp h (headEmbed hd j) hj'
    exact indicator_of_mem (show headCoords hd ξ j ∈ Icc (-0.8135:ℝ) 0.8135 from abs_le.mp h'.le) _
  · rfl

theorem Mass.gated (hd : 100000000 ≤ d) (hi : head (some i))
    (a : HeadIndex) {p : Ambient d → ℝ} {f : ℝ → ℝ} {b : HeadIndex → ℝ}
    (hp : Measurable p) (hpn : ∀ ξ, 0 ≤ p ξ)
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hgate : ∀ ξ, p ξ ≠ 0 → 0 < gate (headEmbed hd a) ξ)
    (hle : ∀ ξ, p ξ ≤ f (ξ (headEmbed hd a)))
    (hb : ∀ δ : HeadIndex → ℝ, (∀ j, |δ j| ≤ 0.00025) →
      ∀ j, AxisCost (effective hd hi δ j) (gateTest a f j) (b j)) :
    Mass hd (some i) p (∏ j, b j) := by
  have hn := gateTest_nonneg a hfn
  refine Mass.of_product hd hi hp hpn (gateTest_measurable a hf) hn ?_ hb le_rfl
  intro ξ _
  by_cases h : p ξ = 0
  · exact h.trans_le (productTest_nonneg hn _)
  rw [gateTest_eq hd a f (hgate ξ h)]
  exact hle ξ


end StrictPolya.Rows
end
end

/-! ## Mass estimates for one selected and one intervening axis -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set StrictPolya.Random Multipliers
variable {d : ℕ} {p : Ambient d → ℝ} {f : ℝ → ℝ} {c : ℝ}

theorem Mass.gated_current (hd : 100000000 ≤ d) (i : Step)
    (hp : Measurable p) (hpn : ∀ ξ, 0 ≤ p ξ)
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hgate : ∀ ξ, p ξ ≠ 0 → 0 < gate (axis (step hd i)) ξ)
    (hle : ∀ ξ, p ξ ≤ f (ξ (axis (step hd i))))
    (hf' : AxisCost (ownDensity (step hd i)) f c) :
    Mass hd (row hd i) p (0.7343^(i.val/2) * c) := by
  let a := stepHead i
  have ha : a = ownIndex hd (step_head hd i) := stepHead_own hd i
  have h' : headEmbed hd a = axis (step hd i) := stepHead_axis hd i
  rw [← h'] at hgate hle
  change Mass hd (some (step hd i)) p (0.7343^a.val * c)
  rw [← prod_firstCost a]
  refine Mass.gated hd (step_head hd i) a hp hpn hf hfn hgate hle ?_
  intro δ hδ
  apply firstCost_cases
  · intro j hj
    rw [gateTest,ite_eq_left hj]
    exact axisCost_centered hd _ hδ (hj.trans_eq ha)
      (Nat.lt_trans hj (stepHead_lt i))
  · rw [gateTest,ite_eq_right (lt_irrefl _),ite_eq_left rfl,ha,effective_own]
    exact hf'
  · intro j hj
    rw [gateTest,ite_eq_right (not_lt.mpr hj.le),ite_eq_right hj.ne']
    have h := axisCost_base hd (step_head hd i) hδ j
    rwa [axisBase_after d (ha.symm.trans_lt hj)] at h

theorem Mass.gated_earlier (hd : 100000000 ≤ d) {j i : Step} (hji : stepHead j < stepHead i)
    (hp : Measurable p) (hpn : ∀ ξ, 0 ≤ p ξ)
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hgate : ∀ ξ, p ξ ≠ 0 → 0 < gate (axis (step hd j)) ξ)
    (hle : ∀ ξ, p ξ ≤ f (ξ (axis (step hd j))))
    (hf' : ∀ e : ℝ, |e| ≤ 0.00025 → AxisCost (shiftedGauss 0.72 e) f c) :
    Mass hd (row hd i) p
      (0.7343 ^ (j.val/2) * c * 0.7935 ^ (i.val/2-j.val/2-1) * 1.40) := by
  let a := stepHead j
  let b := stepHead i
  have hab : a < b := hji
  have hb : b = ownIndex hd (step_head hd i) := stepHead_own hd i
  have hb' : b.val < 50 := stepHead_lt i
  have h' : headEmbed hd a = axis (step hd j) := stepHead_axis hd j
  rw [← h'] at hgate hle
  change Mass hd (some (step hd i)) p (0.7343 ^ a.val * c * 0.7935 ^ (b.val-a.val-1) * 1.40)
  rw [← prod_doubleCost a b]
  refine Mass.gated hd (step_head hd i) a hp hpn hf hfn hgate hle ?_
  intro δ hδ
  apply doubleCost_cases hab
  · intro k hk
    rw [gateTest,ite_eq_left hk]
    exact axisCost_centered hd _ hδ ((hk.trans hab).trans_eq hb)
      (Nat.lt_trans hk (stepHead_lt j))
  · rw [gateTest,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    exact (hf' _ (hδ a)).smaller (effective_measurable hd _ _ _)
      (effective_nonneg hd _ _ _) (effective_axis_first hd _ _ (hab.trans_eq hb) (stepHead_lt j)) hf hfn
  · intro k hk hk'
    rw [gateTest,ite_eq_right (not_lt.mpr hk.le),ite_eq_right hk.ne']
    have h := axisCost_base hd (step_head hd i) hδ k
    rwa [axisBase_prior d (hk'.trans_eq hb),missProb,ite_eq_left (Nat.lt_trans hk' hb')] at h
  · rw [gateTest,ite_eq_right (not_lt.mpr hab.le),ite_eq_right hab.ne']
    have h := axisCost_base hd (step_head hd i) hδ b
    rwa [← hb,axisBase_own,ownMass,ite_eq_left hb'] at h
  · intro k hk
    have hk' := hab.trans hk
    rw [gateTest,ite_eq_right (not_lt.mpr hk'.le),ite_eq_right hk'.ne']
    have h := axisCost_base hd (step_head hd i) hδ k
    rwa [axisBase_after d (hb.symm.trans_lt hk)] at h


end StrictPolya.Rows
end
end

/-! ## Field Band -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real Multipliers

def currentBand := (Icc (0.83:ℝ) 0.920001).indicator
  (fun x => cos (ramp (x-0.830001))^2)
def earlierBand := (Icc (0.830001:ℝ) 0.920002).indicator
  (fun x => sin (ramp (x-0.830001))^2)

theorem currentBand_nonneg (x : ℝ) : 0 ≤ currentBand x :=
  indicator_nonneg (fun _ _ => sq_nonneg _) _
theorem earlierBand_nonneg (x : ℝ) : 0 ≤ earlierBand x :=
  indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem currentBand_measurable : Measurable currentBand :=
  (ramp_sq_cos_cont.comp (continuous_id.sub continuous_const)).measurable.indicator measurableSet_Icc
theorem earlierBand_measurable : Measurable earlierBand :=
  (ramp_sq_sin_cont.comp (continuous_id.sub continuous_const)).measurable.indicator measurableSet_Icc

theorem currentBand_cost :
    AxisCost (ownWeight 0.72 0.83) currentBand (4.04 * 0.045001) := by
  have h := AxisCost.ramp_cos (a := 0.830001) (ownWeight_measurable first_data)
    (ownWeight_nonneg first_data) (c := 0.000001) (by norm_num)
    (fun x _ => ownWeight_first_bound x)
  rw [show (0.830001:ℝ)-0.000001 = 0.83 by norm_num,
    show (0.830001:ℝ)+0.09 = 0.920001 by norm_num] at h
  exact h.mono (by norm_num)

theorem earlierBand_cost {e : ℝ} (he : |e| ≤ 0.00025) :
    AxisCost (shiftedGauss 0.72 e) earlierBand (0.287 * 0.045001) := by
  have h := AxisCost.ramp_sin (a := 0.830001) (shiftedGauss_measurable 0.72 e)
    (shiftedGauss_nonneg _ _) (c := 0.000001) (by norm_num)
    (fun x hx => shiftedGauss_first_field he ((show (0.83:ℝ) ≤ 0.830001 by norm_num).trans hx.1))
  rw [show (0.830001:ℝ)+0.09+0.000001 = 0.920002 by norm_num] at h
  exact h.mono (by norm_num)

variable {d : ℕ} (hd : 100000000 ≤ d)

theorem ownDensity_step (i : Step) :
    ownDensity (step hd i) = fun x =>
      ownWeight 0.72 0.83 (Rows.sign (step hd i)*x) := by
  have hi : (axis (step hd i)).val < 50 := by rw [step_axis]; exact stepHead_lt i
  funext x
  rw [← ownWeight_signed,shiftWidth,lowerEdge,ite_eq_left hi,ite_eq_left hi]

theorem lowerCos_sq (j : Step) (ξ : Ambient d) :
    lowerCos hd j ξ ^ 2 = currentBand (signedCoord (step hd j) ξ) := by
  unfold lowerCos currentBand indicator
  split
  next h =>
    have he := angle_low (j := step hd j) (ξ := ξ)
      (h.2.trans (by norm_num : (0.920001:ℝ) ≤ 1.6))
    rw [lowStart_small hd (show (step hd j).val < 100 from j.isLt)] at he
    exact congrArg (fun x => cos x ^ 2) he
  · norm_num

theorem lowerSin_sq (j : Step) (ξ : Ambient d) :
    lowerSin hd j ξ ^ 2 = earlierBand (signedCoord (step hd j) ξ) := by
  unfold lowerSin earlierBand indicator
  split
  next h =>
    have he := angle_low (j := step hd j) (ξ := ξ)
      (h.2.trans (by norm_num : (0.920002:ℝ) ≤ 1.6))
    rw [lowStart_small hd (show (step hd j).val < 100 from j.isLt)] at he
    exact congrArg (fun x => sin x ^ 2) he
  · norm_num

theorem gate_sq_le (k : Fin d) (ξ : Ambient d) :
    (turnRate * gate k ξ)^2 ≤ turnRate^2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (gate_bounds _ _).1 (gate_bounds _ _).2)

theorem field_current_bound (i : Step) (ξ : Ambient d) :
    fieldEntry hd i i ξ ^ 2 ≤ turnRate^2 * currentBand (signedCoord (step hd i) ξ) := by
  rw [fieldEntry_sq,ite_eq_left rfl,after_zero hd le_rfl,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero,lowerCos_sq]
  exact mul_le_mul_of_nonneg_right (gate_sq_le _ _) (currentBand_nonneg _)

theorem field_earlier_bound {j i : Step} (hji : stepHead j < stepHead i) (ξ : Ambient d) :
    fieldEntry hd j i ξ ^ 2 ≤ turnRate^2 * earlierBand (signedCoord (step hd j) ξ) := by
  have hne : i ≠ j := fun h => hji.ne (congrArg stepHead h.symm)
  rw [fieldEntry_sq,ite_eq_right hne,zero_add,lowerSin_sq]
  exact mul_le_mul (gate_sq_le _ _)
    (mul_le_of_le_one_right (earlierBand_nonneg _) (by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (after_bound hd j i ξ)))
    (mul_nonneg (earlierBand_nonneg _) (sq_nonneg _)) (sq_nonneg _)


end StrictPolya.Rows
end
end
