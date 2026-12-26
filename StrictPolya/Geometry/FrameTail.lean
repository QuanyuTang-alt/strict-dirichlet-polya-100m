/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Channel.Phase
public import StrictPolya.Frames.Cosine
public import StrictPolya.Frames.Integration
public import StrictPolya.Frames.Invariant
public import StrictPolya.Frames.Tilt
public import StrictPolya.Geometry.AxisDomination
public import StrictPolya.Geometry.EarlyBounds
public import StrictPolya.Geometry.EllipseIntegrals
public import StrictPolya.Geometry.EndpointValues
public import StrictPolya.Geometry.PairDomination
public import StrictPolya.Geometry.RowIntegral
public import StrictPolya.Random.Continuity
public import StrictPolya.Rows.Energy
public import StrictPolya.Rows.KernelIntegral
public import StrictPolya.Rows.RampBounds
public import StrictPolya.Rows.SampleLaw
public import StrictPolya.Rows.Unitary
public import StrictPolya.Times
import Mathlib.Tactic

/-! # A Gaussian moment estimate for the large-displacement event -/

/-! ## Conditioned second-endpoint multiplier and diagonal price -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers


namespace Random
variable {d : ℕ} (hd : 100000000 ≤ d) (i : Index (4*d))

/-- The maximizing profile at the second endpoint of a conditioned row. -/
def maxProfile (ω : Sample d) (ξ : Ambient d) : ℝ :=
  sSup ((fun b => levelProfile ((line hd i ω).raw b ξ)) '' Icc (-1:ℝ) 1)

theorem maxProfile_cont : Continuous (Function.uncurry (maxProfile hd i)) := by
  let f (p : Sample d × Ambient d) (b : ℝ) := levelProfile ((line hd i p.1).raw b p.2)
  refine IsCompact.continuous_sSup (f := f) isCompact_Icc ?_
  exact continuous_levelProfile.comp ((radialGap_continuous d).comp
    ((continuous_snd.comp continuous_fst).add
      (((line_cont hd i).comp (continuous_fst.comp continuous_fst)).add
        ((delta_cont i).comp continuous_snd))))

theorem maxProfile_max (ω : Sample d) (ξ : Ambient d) :
    ∃ b : Main, maxProfile hd i ω ξ = levelProfile ((line hd i ω).raw b.val ξ) := by
  have hc : Continuous (fun b => levelProfile ((line hd i ω).raw b ξ)) :=
    continuous_levelProfile.comp ((radialGap_continuous d).comp
      (continuous_const.add (continuous_const.add (delta_cont i))))
  obtain ⟨b,hb,h⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-1:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) hc.continuousOn
  refine ⟨⟨b,hb⟩,IsGreatest.csSup_eq ⟨⟨b,hb,rfl⟩,?_⟩⟩
  rintro _ ⟨a,ha,rfl⟩
  exact h ha

theorem le_maxProfile (ω : Sample d) (ξ : Ambient d) (b : Main) :
    levelProfile ((line hd i ω).raw b.val ξ) ≤ maxProfile hd i ω ξ := by
  have hc : Continuous (fun a => levelProfile ((line hd i ω).raw a ξ)) :=
    continuous_levelProfile.comp ((radialGap_continuous d).comp
      (continuous_const.add (continuous_const.add (delta_cont i))))
  exact le_csSup (isCompact_Icc.image hc).bddAbove ⟨b.val,b.property,rfl⟩

theorem maxProfile_pos (ω : Sample d) (ξ : Ambient d) : 0 < maxProfile hd i ω ξ :=
  (levelProfile_pos _).trans_le (le_maxProfile hd i ω ξ origin)

/-- The common majorant of all squared row multipliers, independent of the main shift. -/
def U (ω : Sample d) : RealSymbol d where
  val ξ := min 1 (maxProfile hd i ω ξ / rowMajorant ξ)
  meas := measurable_const.min (((maxProfile_cont hd i).comp
    (continuous_const.prodMk continuous_id')).measurable.div (rowMajorant_measurable d))
  bound := by
    refine ⟨1,fun ξ => ?_⟩
    rw [abs_of_nonneg (le_min zero_le_one
      (div_nonneg (maxProfile_pos hd i ω ξ).le (rowMajorant_nonneg ξ)))]
    exact min_le_left _ _

theorem U_measurable : Measurable (fun p : Ambient d × Sample d => U hd i p.2 p.1) :=
  measurable_const.min (((maxProfile_cont hd i).comp continuous_swap).measurable.div
    ((rowMajorant_measurable d).comp measurable_fst))

theorem U_bounds (ω : Sample d) (ξ : Ambient d) :
    0 ≤ U hd i ω ξ ∧ U hd i ω ξ ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (maxProfile_pos hd i ω ξ).le (rowMajorant_nonneg ξ)),
    min_le_left _ _⟩

theorem U_set (ω : Sample d) (b : Main) : U hd i (set i ω b) = U hd i ω := by
  have h : line hd i (set i ω b) = line hd i ω := by
    unfold line
    simp only [set_set]
  apply RealSymbol.ext
  intro ξ
  simp only [U,maxProfile,h]

theorem U_le_maxProfile (ω : Sample d) (ξ : Ambient d) :
    rowMajorant ξ * U hd i ω ξ ≤ maxProfile hd i ω ξ := by
  rcases (rowMajorant_nonneg ξ).eq_or_lt with h | h
  · rw [← h,zero_mul]
    exact (maxProfile_pos hd i ω ξ).le
  rw [mul_comm,← le_div_iff₀ h]
  exact min_le_right _ _

theorem top_sq_le_U (ω : Sample d) (l : Index (4*d)) (ξ : Ambient d) :
    (top hd l ω ξ)^2 ≤ U hd i ω ξ := by
  have hw := (realized hd ω).weights.ratio_bounds ξ
  have ho := (system d).output_bounds ξ l
  rw [top,Weights.rootWeight,mul_pow,Real.sq_sqrt hw.1]
  refine le_trans (mul_le_of_le_one_left hw.1 (by nlinarith [ho.1,ho.2])) (le_min hw.2 ?_)
  refine div_le_div_of_nonneg_right ?_ (rowMajorant_nonneg ξ)
  obtain ⟨b,hb⟩ := signed_main i ω
  refine le_trans ?_ (le_maxProfile hd i ω ξ b)
  conv_lhs => rw [← hb,realized_set]
  exact rowMultiplier_le_profile ((line hd i ω).center_bound b.property) ξ

end Random

namespace DiagonalPrice
variable {d : ℕ}

def variance (i : Index (4*d)) (ξ η : Ambient d) : ℝ :=
  ∑ l, ((system d).rotation ξ i l - (system d).rotation η i l)^2

def price (Ω : Set (Ambient d)) (i : Index (4*d)) (w u : RealSymbol d) : ℝ :=
  ∫ ξ, ∫ η, w ξ * rowMajorant ξ * rowMajorant η * u η *
    ‖domainFourierIndicator Ω (ξ-η)‖^2 * variance i ξ η
    ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d

def cost (hd : 100000000 ≤ d) (Ω : Set (Ambient d)) (i : Index (4*d)) : ℝ :=
  if head i then
    (∫ ω, price Ω i (Random.w hd i ω) (Random.U hd i ω) ∂Random.law d) * (2.78/levelWidth)
  else
    price Ω i (maskOn (support_measurableSet i)) 1 * (3/levelWidth^2)


end DiagonalPrice

end StrictPolya
end
end

/-! ## The row price as an integral over displacements -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

theorem variance_nonneg (i : Index (4*d)) (ξ η : Ambient d) : 0 ≤ variance i ξ η :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem rotation_norm (i : Index (4*d)) (ξ : Ambient d) :
    ∑ l, (system d).rotation ξ i l ^ 2 = 1 := by
  have h := congrArg (fun M => M i i) ((system d).orthogonal ξ)
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,sq] using h

theorem variance_le (i : Index (4*d)) (ξ η : Ambient d) : variance i ξ η ≤ 4 := by
  calc
    _ ≤ ∑ l, (2 * (system d).rotation ξ i l ^ 2 + 2 * (system d).rotation η i l ^ 2) := by
      apply Finset.sum_le_sum
      intro l _
      linarith only [sq_nonneg ((system d).rotation ξ i l + (system d).rotation η i l)]
    _ = 4 := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      rotation_norm,rotation_norm]; norm_num

theorem variance_measurable {X : Type*} [MeasurableSpace X] {f g : X → Ambient d}
    (i : Index (4*d)) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => variance i (f x) (g x)) := by
  exact Finset.measurable_sum _ fun j _ =>
    ((((system d).rotation_measurable i j).comp hf).sub
      (((system d).rotation_measurable i j).comp hg)).pow_const 2

def density (i : Index (4*d)) (w u : RealSymbol d) (v ξ : Ambient d) : ℝ :=
  w ξ * rowMajorant ξ * rowMajorant (ξ-v) * u (ξ-v) * variance i ξ (ξ-v)

def core (i : Index (4*d)) (w u : RealSymbol d) (v : Ambient d) : ℝ :=
  ∫ ξ, density i w u v ξ ∂angularFrequencyMeasure d

theorem density_nonneg (i : Index (4*d)) {w u : RealSymbol d}
    (hw : ∀ ξ, 0 ≤ w ξ) (hu : ∀ ξ, 0 ≤ u ξ) (v ξ : Ambient d) : 0 ≤ density i w u v ξ :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw ξ) (rowMajorant_nonneg _))
    (rowMajorant_nonneg _)) (hu _)) (variance_nonneg _ _ _)

theorem density_measurable {X : Type*} [MeasurableSpace X] {f g : X → Ambient d}
    (i : Index (4*d)) {w u : X → RealSymbol d}
    (hf : Measurable f) (hg : Measurable g) (hw : Measurable (fun x => w x (g x)))
    (hu : Measurable (fun x => u x (g x-f x))) :
    Measurable (fun x => density i (w x) (u x) (f x) (g x)) :=
  (((hw.mul ((rowMajorant_measurable d).comp hg)).mul
    ((rowMajorant_measurable d).comp (hg.sub hf))).mul hu).mul
      (variance_measurable i hg (hg.sub hf))

theorem density_bound {w u : RealSymbol d} {W U B : ℝ}
    (hw : ∀ ξ, |w ξ| ≤ W) (hu : ∀ ξ, |u ξ| ≤ U) (hb : ∀ ξ : Ambient d, |rowMajorant ξ| ≤ B)
    (i : Index (4*d)) (v ξ : Ambient d) :
    ‖density i w u v ξ‖ ≤ (W * B * U * 4) * rowMajorant ξ := by
  have hp := rowMajorant_nonneg ξ
  have hw' : 0 ≤ W := (abs_nonneg _).trans (hw ξ)
  have hu' : 0 ≤ U := (abs_nonneg _).trans (hu ξ)
  have hb' : 0 ≤ B := (abs_nonneg _).trans (hb ξ)
  rw [density,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hp,
    abs_of_nonneg (variance_nonneg _ _ _)]
  calc
    _ ≤ W * rowMajorant ξ * B * U * 4 := by
      gcongr
      · exact variance_nonneg _ _ _
      · exact hw _
      · exact hb _
      · exact hu _
      · exact variance_le _ _ _
    _ = _ := by ring

theorem density_integrable (hd : 100000000 ≤ d) (i : Index (4*d)) (w u : RealSymbol d)
    (v : Ambient d) : Integrable (density i w u v) (angularFrequencyMeasure d) := by
  obtain ⟨W,hw⟩ := w.bound
  obtain ⟨U,hu⟩ := u.bound
  obtain ⟨B,hb⟩ := rowMajorant_bounded hd
  have hm := density_measurable (w := fun _ => w) (u := fun _ => u) (f := fun _ => v)
    i measurable_const measurable_id' w.meas (u.meas.comp (measurable_id'.sub measurable_const))
  exact ((rowMajorant_integrable hd).const_mul (W*B*U*4)).mono' hm.aestronglyMeasurable
    (ae_of_all _ (density_bound hw hu hb i v))

theorem core_nonneg (i : Index (4*d)) {w u : RealSymbol d}
    (hw : ∀ ξ, 0 ≤ w ξ) (hu : ∀ ξ, 0 ≤ u ξ) (v : Ambient d) : 0 ≤ core i w u v :=
  integral_nonneg (density_nonneg i hw hu v)

theorem price_eq (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i : Index (4*d)) (w u : RealSymbol d) :
    price Ω i w u = ∫ v, ‖domainFourierIndicator Ω v‖^2 * core i w u v
      ∂angularFrequencyMeasure d := by
  let μ := angularFrequencyMeasure d
  let f (ξ v : Ambient d) := ‖domainFourierIndicator Ω v‖^2 * density i w u v ξ
  have h (ξ : Ambient d) : (∫ η, w ξ * rowMajorant ξ * rowMajorant η * u η *
      ‖domainFourierIndicator Ω (ξ-η)‖^2 * variance i ξ η ∂μ) = ∫ v, f ξ v ∂μ := by
    let := angular_negInvariant d
    rw [← integral_sub_left_eq_self (f ξ) μ ξ]
    apply integral_congr_ae
    filter_upwards with η
    simp only [f,density,sub_sub_cancel]
    ring
  have hi : Integrable (Function.uncurry f) (μ.prod μ) := by
    obtain ⟨W,hw⟩ := w.bound
    obtain ⟨U,hu⟩ := u.bound
    obtain ⟨B,hb⟩ := rowMajorant_bounded hd
    have hm : Measurable (Function.uncurry f) :=
      ((((domainFourierIndicator_continuous hs hf).measurable.comp measurable_snd).norm).pow_const
        2).mul (density_measurable (w := fun _ => w) (u := fun _ => u) i measurable_snd
          measurable_fst (w.meas.comp measurable_fst) (u.meas.comp (measurable_fst.sub measurable_snd)))
    refine (((rowMajorant_integrable hd).const_mul (W*B*U*4)).mul_prod
      (integrable_domainFourierIndicator_sq hs hf)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp only [Function.uncurry,f]
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right (density_bound hw hu hb i _ _) (sq_nonneg _)
  have he : price Ω i w u = ∫ ξ, ∫ v, f ξ v ∂μ ∂μ :=
    integral_congr_ae (ae_of_all _ h)
  rw [he]
  rw [integral_integral_swap hi]
  simp only [f,core,integral_const_mul,μ]


end DiagonalPrice

end StrictPolya
end
end

/-! ## Measurability and random averaging in the displacement integral -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

def sampled (hd : 100000000 ≤ d) (i : Index (4*d)) (ω : Random.Sample d) (v : Ambient d) :=
  core i (Random.w hd i ω) (Random.U hd i ω) v

def expectation (hd : 100000000 ≤ d) (i : Index (4*d)) (v : Ambient d) :=
  ∫ ω, sampled hd i ω v ∂Random.law d

def charge (hd : 100000000 ≤ d) (i : Index (4*d)) (v : Ambient d) :=
  if head i then expectation hd i v * (2.78/levelWidth)
  else core i (maskOn (support_measurableSet i)) 1 v * (3/levelWidth^2)

theorem core_measurable (i : Index (4*d)) (w u : RealSymbol d) : Measurable (core i w u) := by
  have hm : Measurable (Function.uncurry (density i w u)) :=
    density_measurable (w := fun _ => w) (u := fun _ => u) i measurable_fst
      measurable_snd (w.meas.comp measurable_snd) (u.meas.comp (measurable_snd.sub measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem sampled_measurable (hd : 100000000 ≤ d) (i : Index (4*d)) :
    Measurable (Function.uncurry (sampled hd i)) := by
  let f (p : (Random.Sample d × Ambient d) × Ambient d) :=
    density i (Random.w hd i p.1.1) (Random.U hd i p.1.1) p.1.2 p.2
  have hw : Measurable (fun p : (Random.Sample d × Ambient d) × Ambient d => (p.2,p.1.1)) :=
    measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  have hu : Measurable (fun p : (Random.Sample d × Ambient d) × Ambient d =>
      (p.2 - p.1.2,p.1.1)) :=
    (measurable_snd.sub (measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_fst)
  have hm : Measurable f :=
    density_measurable (X := (Random.Sample d × Ambient d) × Ambient d)
      (f := fun p => p.1.2) (g := Prod.snd) (w := fun p => Random.w hd i p.1.1)
      (u := fun p => Random.U hd i p.1.1) i (measurable_snd.comp measurable_fst)
      measurable_snd (by simpa only [Function.comp_def] using! (w_sample_measurable hd i).comp hw)
      (by simpa only [Function.comp_def] using! (Random.U_measurable hd i).comp hu)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem sampled_nonneg (hd : 100000000 ≤ d) (i : Index (4*d))
    (ω : Random.Sample d) (v : Ambient d) : 0 ≤ sampled hd i ω v :=
  core_nonneg i (Random.w_nonneg _ _ _) (fun ξ => (Random.U_bounds hd i ω ξ).1) v

theorem expectation_nonneg (hd : 100000000 ≤ d) (i : Index (4*d)) (v : Ambient d) :
    0 ≤ expectation hd i v := integral_nonneg fun ω => sampled_nonneg hd i ω v

theorem w_bound (hd : 100000000 ≤ d) (i : Index (4*d)) :
    ∃ W, ∀ (ω : Random.Sample d) (ξ : Ambient d), |Random.w hd i ω ξ| ≤ W := by
  obtain ⟨W,hW⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Random.cost_cont hd i).continuousOn
  refine ⟨max W 0,fun ω ξ => ?_⟩
  rw [Random.w_apply]
  split
  · rw [← Real.norm_eq_abs]
    exact ((ContinuousMap.norm_coe_le_norm _ _).trans (hW ω trivial)).trans (le_max_left _ _)
  · rw [abs_zero]
    exact le_max_right _ _

theorem sampled_bound (hd : 100000000 ≤ d) (i : Index (4*d)) :
    ∃ C, ∀ (ω : Random.Sample d) (v : Ambient d), ‖sampled hd i ω v‖ ≤ C := by
  obtain ⟨W,hw⟩ := w_bound hd i
  obtain ⟨B,hb⟩ := rowMajorant_bounded hd
  have hu (ω : Random.Sample d) (ξ : Ambient d) : |Random.U hd i ω ξ| ≤ 1 := by
    rw [abs_of_nonneg (Random.U_bounds hd i ω ξ).1]
    exact (Random.U_bounds hd i ω ξ).2
  refine ⟨_,fun ω v => norm_integral_le_of_norm_le
    ((rowMajorant_integrable hd).const_mul (W*B*1*4))
    (ae_of_all _ (density_bound (hw ω) (hu ω) hb i v))⟩

theorem sampled_integrable (hd : 100000000 ≤ d) (i : Index (4*d)) (v : Ambient d) :
    Integrable (fun ω => sampled hd i ω v) (Random.law d) := by
  obtain ⟨C,hc⟩ := sampled_bound hd i
  exact (integrable_const C).mono'
    ((sampled_measurable hd i).comp (measurable_id'.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun ω => hc ω v)

theorem price_integrable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i : Index (4*d)) :
    Integrable (Function.uncurry (fun ω v => ‖domainFourierIndicator Ω v‖^2 * sampled hd i ω v))
      ((Random.law d).prod (angularFrequencyMeasure d)) := by
  obtain ⟨C,hc⟩ := sampled_bound hd i
  refine ((integrable_const C).mul_prod (integrable_domainFourierIndicator_sq hs hf)).mono'
    (((((domainFourierIndicator_continuous hs hf).measurable.comp measurable_snd).norm).pow_const
      2).mul (sampled_measurable hd i)).aestronglyMeasurable ?_
  filter_upwards with p
  dsimp only [Function.uncurry]
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (hc _ _) (sq_nonneg _)

theorem integrable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i : Index (4*d)) :
    Integrable (fun ω => price Ω i (Random.w hd i ω) (Random.U hd i ω)) (Random.law d) := by
  simp_rw [price_eq hd hs hf]
  exact (price_integrable hd hs hf i).integral_prod_left

theorem charge_measurable (hd : 100000000 ≤ d) (i : Index (4*d)) : Measurable (charge hd i) := by
  unfold charge
  by_cases hi : head i
  · simp only [ite_eq_left hi]
    exact ((sampled_measurable hd i).comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable.mul_const _
  · simp only [ite_eq_right hi]
    exact (core_measurable _ _ _).mul_const _

theorem charge_nonneg (hd : 100000000 ≤ d) (i : Index (4*d)) (v : Ambient d) :
    0 ≤ charge hd i v := by
  unfold charge
  split
  · exact mul_nonneg (expectation_nonneg _ _ _) (by norm_num [levelWidth])
  exact mul_nonneg (core_nonneg _ (fun ξ => by simp; split <;> simp) (fun ξ => by simp) _)
    (by norm_num [levelWidth])

theorem cost_eq (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i : Index (4*d)) :
    cost hd Ω i = ∫ v, ‖domainFourierIndicator Ω v‖^2 * charge hd i v
      ∂angularFrequencyMeasure d := by
  by_cases hi : head i
  · simp only [cost,charge,ite_eq_left hi,price_eq hd hs hf]
    change (∫ ω, ∫ v, ‖domainFourierIndicator Ω v‖^2 * sampled hd i ω v
      ∂angularFrequencyMeasure d ∂Random.law d) * _ = _
    rw [integral_integral_swap (price_integrable hd hs hf i)]
    simp only [expectation,integral_const_mul,← integral_mul_const,mul_assoc]
  · simp only [cost,charge,ite_eq_right hi,price_eq hd hs hf,← integral_mul_const,mul_assoc]


end DiagonalPrice

end StrictPolya
end
end

/-! ## Heat weights and transfer of diagonal costs to the original frame -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

def low (v : Ambient d) := phaseDensity d * (1 - exp (-(1/4) * ‖v‖^2))

def high (v : Ambient d) := phaseDensity d * (exp (-shortTime d * ‖v‖^2) -
  exp (-(1/4) * ‖v‖^2))

theorem low_nonneg (v : Ambient d) : 0 ≤ low v :=
  mul_nonneg (phaseDensity_nonneg d) (sub_nonneg.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))))

theorem high_nonneg (hd : 100000000 ≤ d) (v : Ambient d) : 0 ≤ high v :=
  mul_nonneg (phaseDensity_nonneg d) (sub_nonneg.mpr (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith [shortTime_lt hd]) (sq_nonneg _))))

theorem compare_low (v : Ambient d) :
    phaseDensity d * min 1 (‖v‖^2) ≤ 5 * low v := by
  let y := ‖v‖^2
  have hy : 0 ≤ y := sq_nonneg _
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (y/4)) (exp_pos (-(1/4)*y)).le
  rw [← exp_add,show y/4 + -(1/4)*y = 0 by ring,exp_zero] at h
  have hm : min 1 y ≤ 5 * (1 - exp (-(1/4)*y)) := by
    rcases le_total 1 y with h₁ | h₁
    · rw [min_eq_left h₁]
      linarith [mul_le_mul_of_nonneg_right h₁ (exp_pos (-(1/4)*y)).le]
    rw [min_eq_right h₁]
    have ha : 0 ≤ 1 - exp (-(1/4)*y) :=
      sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hy))
    linarith [mul_le_mul_of_nonneg_right h₁ ha]
  exact (mul_le_mul_of_nonneg_left hm (phaseDensity_nonneg d)).trans_eq (mul_left_comm _ _ _)

theorem compare_high (hd : 100000000 ≤ d) (v : Ambient d) :
    phaseDensity d * (‖v‖^2 * exp (-‖v‖^2/4)) ≤ 4.005 * high v := by
  let y := ‖v‖^2
  have hy : 0 ≤ y := sq_nonneg _
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp ((1/4-shortTime d) * y))
    (exp_pos (-(1/4)*y)).le
  rw [← exp_add,show (1/4-shortTime d)*y + -(1/4)*y = -shortTime d*y by ring] at h
  have hm : y * exp (-y/4) ≤ 4.005*(exp (-shortTime d * y)-exp (-(1/4)*y)) := by
    rw [show -y/4 = -(1/4)*y by ring]
    have h₁ : 1 ≤ 4.005*(1/4-shortTime d) := by linarith [shortTime_lt hd]
    linarith only [h,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hy (exp_pos (-(1/4)*y)).le)]
  exact (mul_le_mul_of_nonneg_left hm (phaseDensity_nonneg d)).trans_eq (mul_left_comm _ _ _)

theorem low_integral (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Integrable (fun v => ‖domainFourierIndicator Ω v‖^2 * low v) (angularFrequencyMeasure d) ∧
    (∫ v, ‖domainFourierIndicator Ω v‖^2 * low v ∂angularFrequencyMeasure d) = heatLoss Ω (1/4) := by
  simp only [low,mul_left_comm _ (phaseDensity d)]
  exact ⟨(integrable_heatLoss hs hf (by norm_num)).const_mul _,integral_const_mul _ _⟩

theorem high_integral (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Integrable (fun v => ‖domainFourierIndicator Ω v‖^2 * high v) (angularFrequencyMeasure d) ∧
    (∫ v, ‖domainFourierIndicator Ω v‖^2 * high v ∂angularFrequencyMeasure d) = upperLoss Ω := by
  have he (v : Ambient d) : ‖domainFourierIndicator Ω v‖^2 * high v =
      ‖domainFourierIndicator Ω v‖^2 * low v -
      phaseDensity d * (‖domainFourierIndicator Ω v‖^2 * (1-exp (-shortTime d * ‖v‖^2))) := by
    unfold high low
    ring
  simp_rw [he]
  have hi := (integrable_heatLoss hs hf (shortTime_pos hd).le).const_mul (phaseDensity d)
  exact ⟨(low_integral hs hf).1.sub hi,by
    rw [integral_sub (low_integral hs hf).1 hi,(low_integral hs hf).2,integral_const_mul]
    rfl⟩

theorem cost_bound (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i : Index (4*d)) (A B : ℝ)
    (h : ∀ v : Ambient d, Expected (Frames.law d)
      (fun U => charge hd i (Frames.dir v U)) (A * high v + B * low v)) :
    Expected (Frames.law d) (fun U => cost hd (Frames.domain U Ω) i)
      (A * upperLoss Ω + B * heatLoss Ω (1/4)) := by
  let H (v : Ambient d) := ‖domainFourierIndicator Ω v‖^2
  let F (U : Frames.Frame d) (v : Ambient d) := H v * charge hd i (Frames.dir v U)
  let c (v : Ambient d) := H v * (A * high v + B * low v)
  have hm : Measurable (Function.uncurry F) :=
    ((((domainFourierIndicator_continuous hs hf).measurable.comp measurable_snd).norm).pow_const
      2).mul ((charge_measurable hd i).comp Frames.iso_symm_cont.measurable)
  have hp (U : Frames.Frame d) (v : Ambient d) : 0 ≤ F U v :=
    mul_nonneg (sq_nonneg _) (charge_nonneg _ _ _)
  have hi := (high_integral hd hs hf).1.const_mul A
  have hj := (low_integral hs hf).1.const_mul B
  have he (v : Ambient d) : c v = A * (H v * high v) + B * (H v * low v) := by
    unfold c
    ring
  have hc : Integrable c (angularFrequencyMeasure d) := (hi.add hj).congr
    (ae_of_all _ fun v => (he v).symm)
  have ht : (∫ v, c v ∂angularFrequencyMeasure d) = A * upperLoss Ω + B * heatLoss Ω (1/4) := by
    simp_rw [he]
    rw [integral_add hi hj,integral_const_mul,integral_const_mul]
    rw [(high_integral hd hs hf).2,(low_integral hs hf).2]
  rw [← ht]
  refine (Expected.integrate hm.aestronglyMeasurable hp hc
    (ae_of_all _ fun v => (h v).scale (sq_nonneg _))).mono ?_
  intro U
  rw [cost_eq (Ω := Frames.domain U Ω) hd (hs.preimage (Frames.iso U).continuous.measurable) (Frames.finite_domain U hs hf),
    Frames.transfer]
  exact le_rfl


end DiagonalPrice

end StrictPolya
end
end

/-! ## Coordinate variation of the two lists of signed masks -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false

namespace Late
open Rows Multipliers Translation
variable {d : ℕ} {k : Fin (4*d)} {i : Index (4*d)}

theorem maskH_lip (first : Bool) (j : ℕ) : LipschitzWith 1000000 (maskH first j) := by
  cases first
  · have he : maskH false j = fun x => clipUnit ((x-lowerEdge j)/0.000001) := by
      funext x
      rw [maskH,ite_eq_right (by decide : false ≠ true),min_eq_left (clipUnit_bounds _).2]
    rw [he]
    exact Early.clip_left_lip _
  · exact Early.maskH_lip _

theorem maskG_lip (first : Bool) (j : ℕ) : LipschitzWith 1000000 (maskG first j) := by
  cases first
  · have h := (LipschitzWith.const (1:ℝ)).sub (Early.clip_left_lip (lowerEdge j+0.090001))
    have he : maskG false j =
        fun x => 1 - clipUnit ((x-lowerEdge j-0.090001)/0.000001) := by
      funext x
      rw [maskG,ite_eq_right (by decide : false ≠ true),min_eq_left (clipUnit_bounds _).2]
    rw [he]
    simpa only [zero_add,sub_add_eq_sub_sub] using! h
  · exact Early.maskG_lip _

theorem axis_val (k : Fin (4*d)) :
    (axis k).val = if k.val < 2*d then k.val/2 else k.val/2-d := by
  have hk := k.isLt
  change (k.val/2)%d = _
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem axis_count (j : Fin d) :
    (Finset.univ.filter (fun k : Fin (4*d) => axis k = j)).card ≤ 4 := by
  let code (k : Fin (4*d)) := if k.val < 2*d then k.val%2 else k.val%2+2
  refine le_trans ?_ (Finset.card_range 4).le
  apply Finset.card_le_card_of_injOn code
  · intro k _
    apply Finset.mem_range.mpr
    unfold code
    split <;> omega
  · intro k hk l hl he
    have h₁ := (Finset.mem_filter.mp hk).2
    have h₂ := (Finset.mem_filter.mp hl).2
    have ha := congrArg Fin.val (h₁.trans h₂.symm)
    rw [axis_val,axis_val] at ha
    apply Fin.ext
    unfold code at he
    split_ifs at he ha <;> omega

theorem mul_variation {a b c e : ℝ} (ha : a ∈ Icc 0 1) (he : e ∈ Icc 0 1) :
    |a*b-c*e| ≤ |a-c|+|b-e| := by
  rw [show a*b-c*e = (a-c)*e + a*(b-e) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg he.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) he.2)
    (mul_le_of_le_one_left (abs_nonneg _) ha.2)

theorem prod_variation {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i, a i ∈ Icc 0 1) (hb : ∀ i, b i ∈ Icc 0 1) :
    |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| ≤ ∑ i ∈ s, |a i-b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp : (∏ j ∈ s, b j) ∈ Icc 0 1 :=
      ⟨Finset.prod_nonneg fun _ _ => (hb _).1,
        Finset.prod_le_one₀ (fun _ _ => (hb _).1) (fun _ _ => (hb _).2)⟩
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    exact (mul_variation (ha i) hp).trans (add_le_add le_rfl ih)

theorem mask_step (k : Fin (4*d)) (ξ : Ambient d) (j : Fin d) (t : ℝ)
    {f : ℝ → ℝ} (hf : LipschitzWith 1000000 f) :
    |f (signedCoord k (ξ+t • coordinate j)) - f (signedCoord k ξ)| ≤
      if axis k = j then 1000000*|t| else 0 := by
  have h := hf.dist_le_mul (signedCoord k (ξ+t • coordinate j)) (signedCoord k ξ)
  rw [Real.dist_eq,NNReal.coe_ofNat,Real.dist_eq,signedCoord,signedCoord,
    ← mul_sub,abs_mul,Early.sign_abs,one_mul,Early.line_coord,add_sub_cancel_left] at h
  rw [signedCoord,signedCoord,Early.line_coord]
  by_cases he : axis k = j
  · simp only [ite_eq_left he]
    rwa [ite_eq_left he] at h
  · simp only [ite_eq_right he]
    rwa [ite_eq_right he,abs_zero,mul_zero] at h

theorem remaining_step (n : ℕ) (ξ : Ambient d) (j : Fin d) (t : ℝ) :
    |(masks d).remaining n (ξ+t • coordinate j) - (masks d).remaining n ξ| ≤
      4000000*|t| := by
  let f (y : Ambient d) (k : Fin (4*d)) := if k.val < n then (masks d).g k y else 1
  have hm (y : Ambient d) (k : Fin (4*d)) : f y k ∈ Icc 0 1 := by
    unfold f
    split
    · exact (masks d).g_bounds _ _
    · exact ⟨zero_le_one,le_rfl⟩
  refine (prod_variation _ (hm (ξ+t • coordinate j)) (hm ξ)).trans ?_
  refine le_trans (Finset.sum_le_sum (g:=fun k =>
    if axis k = j then 1000000*|t| else 0) ?_) ?_
  · intro k _
    unfold f
    split
    · exact mask_step k ξ j t (maskG_lip _ _)
    · rw [sub_self,abs_zero]
      split <;> positivity
  · rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hc : (((Finset.univ.filter (fun k : Fin (4*d) => axis k = j)).card:ℕ):ℝ) ≤ 4 :=
      by exact_mod_cast axis_count j
    linarith only [mul_le_mul_of_nonneg_right hc (abs_nonneg t)]

end Late

end StrictPolya
end
end

/-! ## Squared differences of rows of the ordered rotation -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

private def center (n : ℕ) (ξ : Ambient d) (j : Index (4*d)) :=
  (masks d).partialRotation ξ n none j

private def fresh (k : Fin (4*d)) (j : Index (4*d)) : ℝ := if some k = j then 1 else 0

private theorem fresh_row (k : Fin (4*d)) (ξ : Ambient d) (j : Index (4*d)) :
    (masks d).partialRotation ξ k.val (some k) j = fresh k j := by
  rw [← Masks.between_zero]
  exact (masks d).between_fresh ξ (Nat.zero_le _) (Nat.le_of_lt k.isLt) k (.inr le_rfl) j

private theorem center_norm (ξ : Ambient d) {n : ℕ} (hn : n ≤ 4*d) :
    ∑ j, (center n ξ j)^2 = 1 := by
  have h := congrArg (fun M => M none none) ((masks d).partialRotation_spec ξ n hn).1
  simpa only [center,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,sq] using h

private theorem center_orthogonal (ξ : Ambient d) (k : Fin (4*d)) :
    ∑ j, center k.val ξ j * fresh k j = 0 := by
  have h := congrArg (fun M => M none (some k))
    ((masks d).partialRotation_spec ξ k.val (Nat.le_of_lt k.isLt)).1
  simpa only [center,Matrix.mul_apply,Matrix.transpose_apply,fresh_row,Matrix.one_apply_ne
    (show (none : Index (4*d)) ≠ some k by simp)] using h

private theorem angle_defect (x : ℝ) : 2*(1 - cos x) ≤ x^2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := x/2)) 2
  rw [sq_abs,sq_abs] at hs
  have he := cos_two_mul' (x/2)
  rw [show 2 * (x/2) = x by ring] at he
  linarith only [hs,he,sin_sq_add_cos_sq (x/2)]

private def centerDiff (n : ℕ) (ξ η : Ambient d) :=
  ∑ j, (center n ξ j - center n η j)^2

def increment (k : Fin (4*d)) (ξ η : Ambient d) := (angle k ξ - angle k η)^2

private theorem rotate_bound (k : Fin (4*d)) (ξ η : Ambient d) {a b c e : ℝ}
    (h₁ : a^2+b^2=1) (h₂ : c^2+e^2=1)
    (h₃ : a*c + b*e = cos (angle k ξ-angle k η)) (h₄ : a*c ≤ 1) :
    (∑ j, ((a * center k.val ξ j + b * fresh k j) -
      (c * center k.val η j + e * fresh k j))^2) ≤ increment k ξ η + centerDiff k.val ξ η := by
  have hf : ∑ j, fresh k j ^ 2 = 1 := by simp [fresh]
  have hp : 0 ≤ centerDiff k.val ξ η := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : (∑ j, ((a * center k.val ξ j + b * fresh k j) -
      (c * center k.val η j + e * fresh k j))^2) =
      2*(1 - cos (angle k ξ-angle k η)) + a*c * centerDiff k.val ξ η := by
    have ht (j) : ((a * center k.val ξ j + b * fresh k j) -
        (c * center k.val η j + e * fresh k j))^2 =
        (a^2-a*c) * center k.val ξ j ^ 2 + (c^2-a*c) * center k.val η j ^ 2 +
        (b-e)^2 * fresh k j ^ 2 +
        (2*a*(b-e)) * (center k.val ξ j * fresh k j) -
        (2*c*(b-e)) * (center k.val η j * fresh k j) +
        a*c * (center k.val ξ j - center k.val η j)^2 := by ring
    simp only [ht,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [hf,center_norm ξ k.isLt.le,center_norm η k.isLt.le,center_orthogonal ξ k,
      center_orthogonal η k]
    unfold centerDiff
    linarith only [h₁,h₂,h₃]
  rw [he]
  exact add_le_add (angle_defect _) (mul_le_of_le_one_left hp h₄)

private theorem center_step (k : Fin (4*d)) (ξ η : Ambient d) :
    centerDiff (k.val+1) ξ η ≤ increment k ξ η + centerDiff k.val ξ η := by
  have he (ζ : Ambient d) (j) : center (k.val+1) ζ j =
      cos (angle k ζ) * center k.val ζ j + -sin (angle k ζ) * fresh k j := by
    rw [center,Masks.partialRotation_succ,givens_central,fresh_row,neg_mul,← sub_eq_add_neg]
    rfl
  unfold centerDiff
  simp_rw [he]
  apply rotate_bound
  · linarith only [sin_sq_add_cos_sq (angle k ξ)]
  · linarith only [sin_sq_add_cos_sq (angle k η)]
  · rw [cos_sub]; ring
  · exact (mul_le_of_le_one_right (angle_cos_nonneg k ξ) (cos_le_one _)).trans (cos_le_one _)

private theorem variance_step (k : Fin (4*d)) (ξ η : Ambient d) :
    variance (some k) ξ η ≤ increment k ξ η + centerDiff k.val ξ η := by
  have he (ζ : Ambient d) (j) : (system d).rotation ζ (some k) j =
      sin (angle k ζ) * center k.val ζ j + cos (angle k ζ) * fresh k j := by
    change (masks d).partialRotation ζ (4*d) (some k) j = _
    rw [← Masks.between_zero,(masks d).between_other ζ k.isLt le_rfl k
      (.inl (Nat.lt_succ_self _)) j,Masks.between_zero,Masks.partialRotation_succ,
      givens_current,fresh_row]
    rfl
  unfold variance
  simp_rw [he]
  apply rotate_bound
  · exact sin_sq_add_cos_sq _
  · exact sin_sq_add_cos_sq _
  · rw [cos_sub]; ring
  · exact (mul_le_of_le_one_right (angle_sin_nonneg k ξ) (sin_le_one _)).trans (sin_le_one _)

private theorem center_le (ξ η : Ambient d) (n : ℕ) (hn : n ≤ 4*d) :
    centerDiff n ξ η ≤ ∑ j : Fin (4*d) with j.val < n, increment j ξ η := by
  induction n with
  | zero => simp [centerDiff,center,Masks.partialRotation]
  | succ n ih =>
    let j : Fin (4*d) := ⟨n,hn⟩
    have he : Finset.univ.filter (fun i : Fin (4*d) => i.val < n+1) =
        insert j (Finset.univ.filter (fun i : Fin (4*d) => i.val < n)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_univ,true_and,Fin.ext_iff,j]
      omega
    rw [he,Finset.sum_insert (by simp [j])]
    exact (center_step j ξ η).trans (add_le_add le_rfl (ih (by omega)))

theorem variance_prefix (k : Fin (4*d)) (ξ η : Ambient d) :
    variance (some k) ξ η ≤ increment k ξ η + ∑ j : Fin (4*d) with j < k, increment j ξ η :=
  (variance_step k ξ η).trans (add_le_add le_rfl (center_le ξ η k.val k.isLt.le))

theorem variance_total (i : Index (4*d)) (ξ η : Ambient d) :
    variance i ξ η ≤ ∑ k : Fin (4*d), increment k ξ η := by
  cases i with
  | none =>
    refine (center_le ξ η (4*d) le_rfl).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  | some k =>
    refine (variance_prefix k ξ η).trans ?_
    rw [← Finset.sum_insert (f := fun j => increment j ξ η) (by simp : k ∉ Finset.univ.filter (fun j => j < k))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)


end DiagonalPrice

end StrictPolya
end
end

/-! ## The displacement factor in all rotation rows -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

theorem signed_diff (k : Fin (4*d)) (ξ v : Ambient d) :
    |signedCoord k ξ - signedCoord k (ξ-v)| = |v (axis k)| := by
  rw [signedCoord,signedCoord,← mul_sub,PiLp.sub_apply,sub_sub_cancel,abs_mul,sign_abs,one_mul]

theorem angle_all (k : Fin (4*d)) (ξ η : Ambient d) :
    |angle k ξ - angle k η| ≤ turnRate * |signedCoord k ξ - signedCoord k η| := by
  by_cases hk : firstList k = true
  · exact angle_lipschitz hk ξ η
  have he (x : Ambient d) : angle k x =
      ramp (signedCoord k x - lowerEdge (axis k) - 0.000001) := by
    change maskTheta (firstList k) _ _ = _
    rw [maskTheta,ite_eq_right hk,min_eq_left (clipUnit_bounds _).2,ramp]
  rw [he,he]
  simpa only [sub_sub_sub_cancel_right] using ramp_lipschitz
    (signedCoord k ξ - lowerEdge (axis k) - 0.000001)
    (signedCoord k η - lowerEdge (axis k) - 0.000001)

theorem increment_le (k : Fin (4*d)) (ξ v : Ambient d) :
    increment k ξ (ξ-v) ≤ turnRate^2 * v (axis k)^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (angle_all k ξ (ξ-v)) 2
  rw [signed_diff,sq_abs,mul_pow,sq_abs] at h
  exact h

theorem variance_sq (i : Index (4*d)) (ξ v : Ambient d) :
    variance i ξ (ξ-v) ≤ 4 * turnRate^2 * ‖v‖^2 := by
  refine (variance_total i ξ (ξ-v)).trans ?_
  rw [← Finset.sum_fiberwise _ axis,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Real.norm_eq_abs,sq_abs]
  calc
    _ ≤ ∑ _k : Fin (4*d) with axis _k = j, turnRate^2 * v j ^ 2 := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [← (Finset.mem_filter.mp hk).2]
      exact increment_le k ξ v
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
      gcongr
      exact_mod_cast Late.axis_count j

theorem variance_bound (i : Index (4*d)) (ξ v : Ambient d) :
    variance i ξ (ξ-v) ≤ 5000 * min 1 (‖v‖^2) := by
  rcases le_total 1 (‖v‖^2) with h | h
  · rw [min_eq_left h]
    linarith only [variance_le i ξ (ξ-v)]
  rw [min_eq_right h]
  exact (variance_sq i ξ v).trans (mul_le_mul_of_nonneg_right
    (by nlinarith [turnRate_lt,turnRate_pos]) (sq_nonneg _))


end DiagonalPrice

end StrictPolya
end
end

/-! ## Profile midpoint bounds and translated radial integrals -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

theorem midpoint_profile (x y : ℝ) :
    levelProfile x * levelProfile y ≤ levelProfile ((x+y)/2)^2 := by
  change (profileDenom x)⁻¹ * (profileDenom y)⁻¹ ≤ (profileDenom ((x+y)/2))⁻¹ ^ 2
  rw [← mul_inv,inv_pow]
  apply inv_anti₀ (sq_pos_of_pos (profileDenom_pos _))
  let a := exp ((-0.35*x)/2)
  let b := exp ((-2*x)/2)
  let c := exp ((-0.35*y)/2)
  let e := exp ((-2*y)/2)
  have he (t s : ℝ) : exp (t*s) = exp (t*s/2)^2 := by
    rw [sq,← exp_add,add_halves]
  have hm (t : ℝ) : exp (t*((x+y)/2)) = exp (t*x/2)*exp (t*y/2) := by
    rw [← exp_add]; congr 1; ring
  unfold profileDenom
  rw [hm,hm,he (-0.35) x,he (-2) x,he (-0.35) y,he (-2) y]
  change (0.938 * (a*c)+0.062*(b*e))^2 ≤
    (0.938 * a^2 + 0.062 * b^2) * (0.938 * c^2 + 0.062 * e^2)
  linarith only [sq_nonneg (a*e-b*c)]

theorem profile_square_integral (hd : 100000000 ≤ d) (ρ : Ambient d) (c : ℝ) :
    Integrable (fun ξ => levelProfile (radialGap (ξ+ρ)+c)^2) (angularFrequencyMeasure d) ∧
    (∫ ξ, levelProfile (radialGap (ξ+ρ)+c)^2 ∂angularFrequencyMeasure d) ≤
      phaseDensity d * (6 * exp c) := by
  let g (s _t : ℝ) := levelProfile (s+c)^2
  let q (s : ℝ) := exp (-s) * levelProfile (s+c)^2
  let z (t : ℝ) := exp (-1*t^2)
  have gm : Measurable (Function.uncurry g) :=
    ((continuous_levelProfile.comp (continuous_fst.add continuous_const)).pow 2).measurable
  have gp (s t : ℝ) : 0 ≤ g s t := sq_nonneg _
  have he (u : ℝ × ℝ) : g u.1 u.2 * exp (-u.1-u.2^2) = q u.1 * z u.2 := by
    simp only [g,q,z,sub_eq_add_neg,exp_add,neg_mul,one_mul]
    ring
  have qi : Integrable q := mixedProfile_integrable_translate (.inr rfl)
    (by norm_num : (0:ℝ)<0.938) (by norm_num : (0:ℝ)<0.062) c
  have zi : Integrable z := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
  have gi : Integrable (fun u : ℝ × ℝ => g u.1 u.2 * exp (-u.1-u.2^2)) := by
    simp_rw [he]
    exact qi.mul_prod zi
  let j : Fin d := ⟨0,by omega⟩
  have hv := Frames.coord_norm j
  let f (ξ : Ambient d) := levelProfile (radialGap ξ+c)^2
  have fi : Integrable f (angularFrequencyMeasure d) :=
    radialGap_inner_integrable hd _ hv g gm gp gi
  have hm := (MeasurableEquiv.addRight ρ).measurableEmbedding
  refine ⟨((angular_add_right ρ).integrable_comp_emb (g := f) hm).2 fi,?_⟩
  refine ((angular_add_right ρ).integral_comp hm f).trans_le ?_
  refine le_trans (radialGap_inner_integral_le hd _ hv g gm gp gi) ?_
  have qh : (∫ s, q s) = exp c * profileIntegral 2 0.938 0.062 :=
    profileIntegral_translate 2 0.938 0.062 c
  have zh : (∫ t, z t) = √π := (integral_gaussian 1).trans (by rw [div_one])
  simp_rw [he]
  rw [show (∫ p : ℝ × ℝ, q p.1 * z p.2) = (∫ s, q s)*(∫ t, z t) from integral_prod_mul q z,qh,zh]
  have hπ := Real.sqrt_pos.mpr Real.pi_pos
  have hu : 1.000001 * profileIntegral 2 0.938 0.062 ≤ 6 := by
    linarith only [profileIntegral_standard_two.2]
  convert mul_le_mul_of_nonneg_left hu (mul_nonneg (phaseDensity_nonneg d) (exp_pos c).le)
    using 1 <;> field_simp


end DiagonalPrice

end StrictPolya
end
end

/-! ## Uniform envelope when the two shifts on the conditioned axis differ -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

variable {t T c δ b x σ : ℝ}

theorem width_inverse (d : ℕ) {j : ℕ} (hj : j < 1500) :
    1 / widthRatio (shiftWidth d j) ≤ 2880 := by
  have h : (0.00025 : ℝ) ≤ shiftWidth d j := by
    rw [shiftWidth]
    split
    · norm_num
    exact le_max_right _ _
  rw [div_le_iff₀ (headData_of_index d hj).widthRatio_pos,widthRatio]
  norm_num at h ⊢
  linarith

private theorem profile_shift (h : HeadData t T c) (hb : b ∈ Icc (-1:ℝ) 1)
    (hσ : |σ| = 1) (ρ ξ v : Ambient d) (j : Fin d)
    (hδ : σ*ρ j ∈ Icc (-0.00025:ℝ) 0.00025) (hx : σ*ξ j ∈ Icc c 2.4) :
    levelProfile (radialGap (ξ-v+axisShift ρ j σ t b)) ≤
      levelProfile (radialGap (ξ-v+ρ)+3.5+1.44*‖v‖) := by
  apply strictMono_levelProfile.monotone
  rw [axisShift_gap hσ,PiLp.sub_apply,mul_sub]
  have ht : |t*b| ≤ 0.72 := by
    rw [abs_mul,abs_of_pos h.pos]
    exact (mul_le_of_le_one_right h.pos.le (abs_le.mpr hb)).trans (h.le.trans h.T_le)
  have hv : |σ*v j| ≤ ‖v‖ := by
    rw [abs_mul,hσ,one_mul,← Real.norm_eq_abs]
    exact v.norm_apply_le _
  have he : |σ*ξ j - σ*v j + σ*ρ j| ≤ 2.401 + ‖v‖ := by
    obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
    exact abs_le.mpr ⟨by linarith [h.c_bounds.1,hx.1,hδ.1],by linarith [hx.2,hδ.2]⟩
  have hm := mul_le_mul ht he (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  linarith only [(abs_le.mp hm).1,sq_nonneg (t*b)]

private theorem mass_le :
    (∫ b in Icc (-1:ℝ) 1, parabolicWeight b) ≤ 1.04 := by
  have h := parabolicWeight_integral_le (f := fun _ => (1:ℝ)) continuousOn_const
    zero_le_one le_rfl le_rfl le_rfl (fun _ _ => by simp)
  simp only [mul_one] at h
  linarith

theorem head_peak (h : HeadData t T c) (ht : 1 / widthRatio t ≤ 2880)
    (hσ : |σ| = 1) (ρ ξ : Ambient d) (j : Fin d)
    (hδ : σ*ρ j ∈ Icc (-0.00025:ℝ) 0.00025) (hx : σ*ξ j ∈ Icc c 2.4) :
    headProfileMass ρ j σ t ξ ≤ 100000 * levelProfile (radialGap (ξ+ρ)+3.5) := by
  let P := levelProfile (radialGap (ξ+ρ)+3.5)
  have hp : 0 < P := levelProfile_pos _
  have hh (b) (hb : b ∈ Icc (-1:ℝ) 1) :
      axisKernel t (σ*ρ j) b (σ*ξ j) (radialGap (ξ+axisShift ρ j σ t b)) ≤
        parabolicWeight b * (90000 * P) := by
    have hf : levelProfile (radialGap (ξ+axisShift ρ j σ t b)) ≤ P := by
      simpa only [sub_zero,norm_zero,mul_zero,add_zero] using
        profile_shift h hb hσ ρ ξ 0 j hδ hx
    have hv := h.translated_lb hx.1 hb hδ.1
    have hm := parabolicWeight_nonneg hb
    have hk := (h.profile_bounds hx hb (radialGap (ξ+axisShift ρ j σ t b))).2.trans
      (mul_le_mul_of_nonneg_left hf (by norm_num))
    rw [axisKernel,← mul_div_assoc,div_le_iff₀ (by linarith : 0 < σ*ξ j + t*b + σ*ρ j)]
    calc
      _ ≤ 2880 * (parabolicWeight b * (3.1*P)) :=
        mul_le_mul ht (mul_le_mul_of_nonneg_left hk hm)
          (mul_nonneg hm (h.profile_pos hx hb _).le) (by norm_num)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hv.le (mul_nonneg hm hp.le),mul_nonneg hm hp.le]
  rw [headProfileMass_eq]
  refine le_trans (integral_mono_of_nonneg ?_
    (parabolicWeight_integrable.mul_const (90000*P)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
    exact h.axisKernel_nonneg hδ.1 hx hb _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
    exact hh b hb
  rw [integral_mul_const]
  change _ ≤ 100000 * P
  linarith only [mul_le_mul_of_nonneg_right mass_le hp.le,hp]

theorem conditioned_peak (hd : 100000000 ≤ d) (hi : head (some k)) (ω : Random.Sample d)
    (ξ v : Ambient d) :
    Random.w hd (some k) ω ξ * rowMajorant ξ * rowMajorant (ξ-v) *
      Random.U hd (some k) ω (ξ-v) ≤
    100000 * levelProfile (radialGap (ξ + ((Random.line hd (some k) ω).ρ - (1/2:ℝ) • v)) +
      (6.1 - ‖v‖^2/5)) ^ 2 := by
  by_cases hx : ξ ∈ support (some k)
  case neg =>
    rw [Random.w_apply,dite_eq_right hx,zero_mul,zero_mul,zero_mul]
    positivity
  let ρ := (Random.line hd (some k) ω).ρ
  let t := shiftWidth d (axis k)
  have he := support_signedCoord k ξ hx
  have hx' : Rows.sign k * ξ (axis k) ∈ Icc (lowerEdge (axis k)) 2.4 :=
    ⟨he.1.le,(he.2 (head_first hd hi)).le⟩
  have hρ : Rows.sign k * ρ (axis k) ∈ Icc (-0.00025:ℝ) 0.00025 :=
    (Random.line hd (some k) ω).residual_le
  have h := headData_of_index d (head_axis hd hi)
  have h₁ := head_peak h (width_inverse d (head_axis hd hi)) (sign_abs k) ρ ξ (axis k) hρ hx'
  have h₂ := Random.U_le_maxProfile hd (some k) ω (ξ-v)
  obtain ⟨b,hb⟩ := Random.maxProfile_max hd (some k) ω (ξ-v)
  rw [hb] at h₂
  have h₃ := h₂.trans (profile_shift h b.property (sign_abs k) ρ ξ v (axis k) hρ hx')
  rw [mul_assoc _ (rowMajorant (ξ-v)),headWeight_eq hd hi ω hx]
  refine (mul_le_mul h₁ h₃ (mul_nonneg (rowMajorant_nonneg _) (Random.U_bounds _ _ _ _).1)
    (mul_nonneg (by norm_num) (levelProfile_pos _).le)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((midpoint_profile _ _).trans
    (pow_le_pow_left₀ (levelProfile_pos _).le (strictMono_levelProfile.monotone ?_) _)) (by norm_num)
  rw [radialGap_midpoint_first ξ ρ v,radialGap_midpoint_second ξ ρ v]
  dsimp only [firstOffset,ρ]
  linarith only [sq_nonneg (‖v‖-7.2)]


end DiagonalPrice

end StrictPolya
end
end

/-! ## Uniform decay for the conditioned price at arbitrary displacements -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

private theorem peak_constant : exp 6.1 ≤ 1200 := by
  refine (exp_le_exp.mpr (by norm_num : (6.1:ℝ) ≤ (7:ℕ)*1)).trans ?_
  rw [exp_natCast_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 7).trans (by norm_num)

theorem sampled_large (hd : 100000000 ≤ d) (hi : head (some k))
    (ω : Random.Sample d) (v : Ambient d) :
    sampled hd (some k) ω v ≤ 2*10^13 * exp (-‖v‖^2/5) * low v := by
  let ρ := (Random.line hd (some k) ω).ρ - (1/2:ℝ) • v
  let c := 6.1 - ‖v‖^2/5
  let K := 5000 * min 1 (‖v‖^2)
  let g (ξ : Ambient d) := levelProfile (radialGap (ξ+ρ)+c)^2
  let f := density (some k) (Random.w hd (some k) ω) (Random.U hd (some k) ω) v
  have hk : 0 ≤ K := by unfold K; positivity
  have h (ξ : Ambient d) : f ξ ≤ 100000 * g ξ * K :=
    mul_le_mul (conditioned_peak hd hi ω ξ v) (variance_bound _ _ _)
      (variance_nonneg _ _ _) (by positivity)
  have he := profile_square_integral hd ρ c
  have hm := integral_mono (density_integrable hd _ _ _ _)
    ((he.1.const_mul 100000).mul_const K) h
  rw [integral_mul_const,integral_const_mul] at hm
  refine hm.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he.2
    (by norm_num : (0:ℝ) ≤ 100000)) hk).trans ?_)
  rw [show exp c = exp 6.1 * exp (-‖v‖^2/5) by
    unfold c; rw [← exp_add]; congr 1; ring]
  unfold K
  calc
    _ = (100000 * 6 * 5000 * exp 6.1 * exp (-‖v‖^2/5)) *
        (phaseDensity d * min 1 (‖v‖^2)) := by ring
    _ ≤ (100000 * 6 * 5000 * 1200 * exp (-‖v‖^2/5)) * (5 * low v) := by
      have := phaseDensity_nonneg d
      have := low_nonneg v
      exact mul_le_mul (by gcongr; exact peak_constant) (compare_low v)
        (by positivity) (by positivity)
    _ ≤ _ := by
      linarith only [mul_nonneg (exp_pos (-‖v‖^2/5)).le (low_nonneg v)]

theorem head_charge (hd : 100000000 ≤ d) (hi : head (some k)) (v : Ambient d) :
    charge hd (some k) v ≤ 4*10^16 * exp (-‖v‖^2/5) * low v := by
  have hm := integral_mono (sampled_integrable hd (some k) v)
    (integrable_const _) (fun ω => sampled_large hd hi ω v)
  rw [integral_const,probReal_univ,one_smul] at hm
  rw [charge,ite_eq_left hi]
  refine (mul_le_mul_of_nonneg_right hm (by norm_num [levelWidth] : 0 ≤ 2.78/levelWidth)).trans ?_
  norm_num [levelWidth]
  linarith only [mul_nonneg (exp_pos (-‖v‖^2/5)).le (low_nonneg v)]


end DiagonalPrice

end StrictPolya
end
end

/-! ## Frame Tail -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows Multipliers
namespace DiagonalPrice
variable {d : ℕ} {i : Index (4*d)} {k : Fin (4*d)} {Ω : Set (Ambient d)}

def Small (v : Ambient d) : Prop := ∀ j : Fin d, j.val < 1500 → |v j| ≤ 0.017

def tailCharge (hd : 100000000 ≤ d) (i : Index (4*d)) (v : Ambient d) :=
  if Small v then 0 else charge hd i v

def intensity (v : Ambient d) := 0.495 * d / ‖v‖^2

theorem intensity_nonneg (v : Ambient d) : 0 ≤ intensity v := by unfold intensity; positivity

theorem frame_moment (hd : 100000000 ≤ d) {v : Ambient d} (hv : v ≠ 0) (j : Fin d) :
    Expected (Frames.law d) (fun U => exp (intensity v * Frames.dir v U j ^ 2)) 11 := by
  let f (x : ℝ) := exp (intensity v * x^2)
  have hc : Continuous f := by unfold f; fun_prop
  have hp := norm_pos_iff.mpr hv
  have h₀ : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0<d)
  have he (x : ℝ) : f (‖v‖ / √((d:ℝ)/2) * x) * exp (-x^2) = exp (-0.01*x^2) := by
    unfold f
    rw [← exp_add,intensity,mul_pow,div_pow,sq_sqrt (by positivity)]
    congr 1
    field_simp
    ring
  have hi : Integrable (fun x : ℝ => f (‖v‖ / √((d:ℝ)/2) * x) * exp (-x^2)) := by
    simp_rw [he]
    exact integrable_exp_neg_mul_sq (by norm_num)
  have h := Frames.coordinate_gaussian (f := f) (by omega) j hv hc.measurable (fun _ => (exp_pos _).le) hi
  refine Expected.of_integral (Frames.int_cont (hc.comp (Frames.coord_cont v j))) (h.trans ?_)
  simp_rw [he]
  rw [integral_gaussian,show π / 0.01 = π * 10^2 by ring,sqrt_mul pi_pos.le,
    sqrt_sq (by norm_num),← mul_assoc,div_mul_cancel₀ _ (sqrt_pos.mpr pi_pos).ne']
  linarith only [exp_radialLoss_one hd]

private theorem frame_penalty (hd : 100000000 ≤ d) {v : Ambient d} (hv : v ≠ 0) :
    exp (-‖v‖^2/5 - intensity v * 0.017^2) ≤ 1/10^46 := by
  have hp := norm_pos_iff.mpr hv
  have hl : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have h : -‖v‖^2/5 - intensity v * 0.017^2 ≤ -106 := by
    rw [intensity,div_mul_eq_mul_div,sub_le_comm,le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (‖v‖^2-265),hl]
  refine (exp_le_exp.mpr h).trans ?_
  rw [exp_neg,← one_div,show (106:ℝ) = (106:ℕ)*1 by norm_num,exp_natCast_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (by linarith only [exp_one_gt_d9] : 2.718 ≤ exp 1) 106))

theorem large (hd : 100000000 ≤ d) (hi : head (some k)) (v : Ambient d) :
    Expected (Frames.law d) (fun U => tailCharge hd (some k) (Frames.dir v U))
      ((1/10^24) * low v) := by
  have hl := low_nonneg v
  by_cases hv : v = 0
  · refine (Expected.of_const _).mono fun U => ?_
    have hs : Small (Frames.dir v U) := by
      intro j _
      simpa only [hv,Frames.dir,map_zero,PiLp.zero_apply,abs_zero] using
        (by norm_num : (0:ℝ) ≤ 0.017)
    rw [tailCharge,ite_eq_left hs]
    positivity
  let f (j : HeadIndex) (U : Frames.Frame d) :=
    exp (intensity v * Frames.dir v U (headEmbed hd j) ^ 2)
  let C := 4*10^16 * low v * exp (-‖v‖^2/5 - intensity v * 0.017^2)
  have hc : 0 ≤ C := by unfold C; positivity
  have he := (Expected.sum Finset.univ f (fun _ => 11)
    (fun j _ => frame_moment hd hv (headEmbed hd j))).scale hc
  refine (he.le ?_).mono ?_
  · unfold C
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    linarith only [hl,mul_le_mul_of_nonneg_left (frame_penalty hd hv) hl]
  intro U
  have hf (j) : 0 ≤ f j U := (exp_pos _).le
  rw [tailCharge]
  split
  · exact mul_nonneg hc (Finset.sum_nonneg fun j _ => hf j)
  next hs =>
    unfold Small at hs
    push Not at hs
    obtain ⟨j,hj,ht⟩ := hs
    let j' : HeadIndex := ⟨j.val,hj⟩
    have h₁ : exp (intensity v * 0.017^2) ≤ f j' U := by
      have he' : headEmbed hd j' = j := Fin.ext rfl
      unfold f
      rw [he']
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by norm_num) ht.le 2).trans_eq (sq_abs _)) (intensity_nonneg _))
    have h₂ := h₁.trans (Finset.single_le_sum (f := fun l => f l U)
      (fun l _ => hf l) (Finset.mem_univ _))
    refine (head_charge hd hi _).trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h₂ hc))
    unfold C low
    rw [Frames.dir_norm, mul_assoc _ (exp _) (exp _),← exp_add,
      sub_add_cancel]
    ring


end DiagonalPrice

end StrictPolya
end
end
