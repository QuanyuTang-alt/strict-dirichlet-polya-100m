/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.FrameTail
public import StrictPolya.Geometry.PairDomination
public import StrictPolya.Geometry.SignedGradient
public import StrictPolya.Geometry.SignedPointwise
public import StrictPolya.Rows.KernelIntegral
import Mathlib.Tactic

/-! # The four weighted norm bounds on the ellipse -/

/-! ## Global growth and measurability of the four kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

structure Admissible (a : Ambient d → Ambient d → ℝ) : Prop where
  meas : Measurable (Function.uncurry a)
  nonneg : ∀ ξ η, 0 ≤ a ξ η
  bound : ∀ ξ η, a ξ η ≤ ‖ξ-η‖^2 + 4

theorem w_meas (hd : 100000000 ≤ d) (i : Step) : Measurable (w hd i) := by
  rw [show w hd i = rotation i ∘ proj hd from funext fun _ => (rotation_proj hd _ _).symm]
  exact (rotation_lip i).continuous.measurable.comp (proj_cont hd).measurable

theorem c_meas (hd : 100000000 ≤ d) (j i : Step) : Measurable (c hd j i) :=
  (fieldEntry_measurable hd j i).div_const _

theorem w_abs (hd : 100000000 ≤ d) (i : Step) (ξ : Ambient d) : |w hd i ξ| ≤ 1 := by
  rw [← rotation_proj]
  exact component_abs _ _ _

theorem c_abs (hd : 100000000 ≤ d) (j i : Step) (ξ : Ambient d) : |c hd j i ξ| ≤ 1 := by
  rw [c,abs_div,abs_of_pos turnRate_pos]
  exact div_le_one_of_le₀ (fieldEntry_bound hd j i ξ) turnRate_pos.le

theorem coord_bound (l : Fin d) {f : Ambient d → ℝ} (hf : ∀ ξ, |f ξ| ≤ 1)
    (ξ η : Ambient d) : (ξ l-η l)^2 * f η ^ 2 ≤ ‖ξ-η‖^2 := by
  apply le_trans (mul_le_of_le_one_right (sq_nonneg _)
    ((sq_le_sq.mpr ((hf η).trans_eq (abs_one (α:=ℝ)).symm)).trans_eq (one_pow _)))
  rw [sq_le_sq,abs_of_nonneg (norm_nonneg _),← PiLp.sub_apply,← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

theorem diff_bound {f : Ambient d → ℝ} (hf : ∀ ξ, |f ξ| ≤ 1) (ξ η : Ambient d) :
    (f ξ-f η)^2 ≤ 4 := by
  have h := (abs_sub _ _).trans (add_le_add (hf ξ) (hf η))
  exact (sq_le_sq.mpr (h.trans_eq (abs_of_pos (by norm_num : (0:ℝ)<1+1)).symm)).trans
    (by norm_num)

theorem coord_admissible (l : Fin d) {f : Ambient d → ℝ} (hm : Measurable f)
    (hf : ∀ ξ, |f ξ| ≤ 1) :
    Admissible (fun ξ η => (ξ l-η l)^2 * f η ^ 2) := by
  have h := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) l).measurable
  exact ⟨(((h.comp measurable_fst).sub (h.comp measurable_snd)).pow_const 2).mul
    ((hm.comp measurable_snd).pow_const 2),fun _ _ => by positivity,
    fun ξ η => (coord_bound l hf ξ η).trans (le_add_of_nonneg_right (by norm_num))⟩

theorem diff_admissible {f : Ambient d → ℝ} (hm : Measurable f) (hf : ∀ ξ, |f ξ| ≤ 1) :
    Admissible (fun ξ η => (f ξ-f η)^2) :=
  ⟨((hm.comp measurable_fst).sub (hm.comp measurable_snd)).pow_const 2,
    fun _ _ => sq_nonneg _,fun ξ η => (diff_bound hf ξ η).trans
      (le_add_of_nonneg_left (sq_nonneg _))⟩

theorem w_admissible (hd : 100000000 ≤ d) (j i : Step) : Admissible (wKernel hd j i) :=
  coord_admissible _ (w_meas hd i) (w_abs hd i)

theorem c_admissible (hd : 100000000 ≤ d) (j i : Step) : Admissible (cKernel hd j i) :=
  coord_admissible _ (c_meas hd j i) (c_abs hd j i)

theorem gw_admissible (hd : 100000000 ≤ d) (i : Step) : Admissible (gwKernel hd i) :=
  diff_admissible (w_meas hd i) (w_abs hd i)

theorem gc_admissible (hd : 100000000 ≤ d) (j i : Step) : Admissible (gcKernel hd j i) :=
  diff_admissible (c_meas hd j i) (c_abs hd j i)


end SignedPrice

end StrictPolya
end
end

/-! ## Uniformly integrable slices at fixed displacement -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)
open Multipliers
variable {a : Ambient d → Ambient d → ℝ}

def slice (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (a : Ambient d → Ambient d → ℝ)
    (ω : Sample d) (v ξ : Ambient d) :=
  if ξ ∈ support (row hd i) ∧ ξ-v ∈ support (row hd i) then
    symbol hd i ω θ ξ * symbol hd i ω θ (ξ-v) * a ξ (ξ-v) else 0

def core (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (a : Ambient d → Ambient d → ℝ)
    (ω : Sample d) (v : Ambient d) :=
  ∫ ξ, slice hd i θ a ω v ξ ∂angularFrequencyMeasure d

def response (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (a : Ambient d → Ambient d → ℝ)
    (v : Ambient d) := ∫ ω, core hd i θ a ω v ∂Random.law d

def crude (d : ℕ) := levelProfile (d/2) * ((2*(0.708*√(d:ℝ)))^2 + 4)

theorem crude_nonneg (d : ℕ) : 0 ≤ crude d :=
  mul_nonneg (levelProfile_pos _).le (by positivity)

theorem symbol_pos (hd : 100000000 ≤ d) (i : Step) (ω : Sample d) (θ : ℝ) (ξ : Ambient d) :
    0 < symbol hd i ω θ ξ := levelProfile_pos _

theorem symbol_meas (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) {X : Type*} [MeasurableSpace X]
    {w : X → Sample d} {ξ : X → Ambient d} (hw : Measurable w) (hx : Measurable ξ) :
    Measurable (fun x => symbol hd i (w x) θ (ξ x)) :=
  continuous_levelProfile.measurable.comp ((radialGap_continuous d).measurable.comp
    (hx.add ((Early.realShift_cont hd _ _).measurable.comp hw)))

theorem symbol_upper (hd : 100000000 ≤ d) (i : Step) (ω : Sample d) (θ : ℝ) (ξ : Ambient d) :
    symbol hd i ω θ ξ ≤ levelProfile (d/2) :=
  strictMono_levelProfile.monotone (sub_le_self _ (sq_nonneg _))

theorem symbol_le (hd : 100000000 ≤ d) (ω : Sample d) (θ : ℝ) {ξ : Ambient d}
    (hx : ξ ∈ support (row hd i)) : symbol hd i ω θ ξ ≤ rowMajorant ξ := by
  have h := (line hd (row hd i) ω).raw_le (cos θ) (cos_mem_Icc θ)
    ⟨ξ,in_carrier hd hx⟩
  rw [rowMajorant,ite_eq_left (carrier_envelope (in_carrier hd hx))]
  exact (strictMono_levelProfile.monotone h).trans
    (le_mul_of_one_le_left (levelProfile_pos _).le (by norm_num))

theorem slice_meas (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ha : Admissible a)
    {X : Type*} [MeasurableSpace X] {w : X → Sample d} {v ξ : X → Ambient d}
    (hw : Measurable w) (hv : Measurable v) (hx : Measurable ξ) :
    Measurable (fun x => slice hd i θ a (w x) (v x) (ξ x)) := by
  have hy := hx.sub hv
  have hs := support_measurableSet (row hd i)
  exact Measurable.ite ((hx hs).inter (hy hs))
    (((symbol_meas hd i θ hw hx).mul (symbol_meas hd i θ hw hy)).mul
      (ha.meas.comp (hx.prodMk hy))) measurable_const

theorem slice_nonneg (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ha : Admissible a)
    (ω : Sample d) (v ξ : Ambient d) : 0 ≤ slice hd i θ a ω v ξ := by
  unfold slice
  split
  · exact mul_nonneg (mul_nonneg (symbol_pos _ _ _ _ _).le (symbol_pos _ _ _ _ _).le)
      (ha.nonneg _ _)
  · exact le_rfl

theorem slice_bound (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ha : Admissible a)
    (ω : Sample d) (v ξ : Ambient d) :
    ‖slice hd i θ a ω v ξ‖ ≤ crude d * rowMajorant ξ := by
  rw [Real.norm_of_nonneg (slice_nonneg hd i θ ha ω v ξ),slice]
  split
  next h =>
    have h₁ := carrier_radius (in_carrier hd h.1)
    have h₂ := carrier_radius (in_carrier hd h.2)
    have h₃ : ‖ξ-(ξ-v)‖ ≤ 2*(0.708*√(d:ℝ)) :=
      (norm_sub_le _ _).trans (by linarith)
    unfold crude
    rw [mul_comm _ (rowMajorant ξ), mul_assoc]
    exact mul_le_mul (symbol_le hd ω θ h.1)
      (mul_le_mul (symbol_upper hd i ω θ _) ((ha.bound _ _).trans
        (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) h₃ 2) _)) (ha.nonneg _ _)
        (levelProfile_pos _).le)
      (mul_nonneg (symbol_pos _ _ _ _ _).le (ha.nonneg _ _)) (rowMajorant_nonneg _)
  · exact mul_nonneg (crude_nonneg _) (rowMajorant_nonneg _)

theorem slice_integrable (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ha : Admissible a)
    (ω : Sample d) (v : Ambient d) :
    Integrable (slice hd i θ a ω v) (angularFrequencyMeasure d) :=
  ((rowMajorant_integrable hd).const_mul _).mono'
    (slice_meas hd i θ ha measurable_const measurable_const measurable_id').aestronglyMeasurable
    (ae_of_all _ (slice_bound hd i θ ha ω v))


end SignedPrice

end StrictPolya
end
end

/-! ## Eliminating one frequency from the commutator price -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)
open Multipliers
variable {a : Ambient d → Ambient d → ℝ}

theorem core_meas (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ha : Admissible a) :
    Measurable (Function.uncurry (core hd i θ a)) := by
  have hm : Measurable (fun p : (Sample d × Ambient d) × Ambient d =>
      slice hd i θ a p.1.1 p.1.2 p.2) :=
    slice_meas hd i θ ha (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) measurable_snd
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem core_nonneg (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ha : Admissible a)
    (ω : Sample d) (v : Ambient d) : 0 ≤ core hd i θ a ω v :=
  integral_nonneg (slice_nonneg hd i θ ha ω v)

theorem core_bound (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ha : Admissible a)
    (ω : Sample d) (v : Ambient d) :
    ‖core hd i θ a ω v‖ ≤ ∫ ξ, crude d * rowMajorant ξ ∂angularFrequencyMeasure d := by
  apply norm_integral_le_integral_norm _ |>.trans
  exact integral_mono (slice_integrable hd i θ ha ω v).norm ((rowMajorant_integrable hd).const_mul _)
    (slice_bound hd i θ ha ω v)

theorem core_integrable (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ha : Admissible a)
    (v : Ambient d) : Integrable (fun ω => core hd i θ a ω v) (Random.law d) :=
  (integrable_const _).mono' ((core_meas hd i θ ha).comp
    (measurable_id'.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun ω => core_bound hd i θ ha ω v)

theorem response_meas (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ha : Admissible a) :
    Measurable (response hd i θ a) :=
  (core_meas hd i θ ha).stronglyMeasurable.integral_prod_left'.measurable

theorem response_nonneg (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ha : Admissible a)
    (v : Ambient d) : 0 ≤ response hd i θ a v :=
  integral_nonneg fun ω => core_nonneg hd i θ ha ω v

theorem price_eq (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i : Step) (θ : ℝ) (ha : Admissible a) (ω : Sample d) :
    price hd Ω i ω θ a = ∫ v,
      ‖domainFourierIndicator Ω v‖^2 * (core hd i θ a ω v / (ellipseGap θ)^2)
        ∂angularFrequencyMeasure d := by
  let μ := angularFrequencyMeasure d
  let f (ξ v : Ambient d) := ‖domainFourierIndicator Ω v‖^2 *
    (slice hd i θ a ω v ξ / (ellipseGap θ)^2)
  have he (ξ : Ambient d) :
      (∫ η, (if ξ ∈ support (row hd i) ∧ η ∈ support (row hd i) then
        symbol hd i ω θ ξ * symbol hd i ω θ η / (ellipseGap θ)^2 *
        ‖domainFourierIndicator Ω (ξ-η)‖^2 * a ξ η else 0) ∂μ) = ∫ v, f ξ v ∂μ := by
    let := angular_negInvariant d
    rw [← integral_sub_left_eq_self (f ξ) μ ξ]
    apply integral_congr_ae
    filter_upwards with η
    simp only [f,slice,sub_sub_cancel]
    split <;> ring
  have hi : Integrable (Function.uncurry f) (μ.prod μ) := by
    have hm : Measurable (Function.uncurry f) :=
      ((((domainFourierIndicator_continuous hs hf).measurable.comp measurable_snd).norm).pow_const
        2).mul ((slice_meas hd i θ ha measurable_const measurable_snd measurable_fst).div_const _)
    have hj := ((rowMajorant_integrable hd).const_mul (crude d)).div_const ((ellipseGap θ)^2)
    refine (hj.mul_prod (integrable_domainFourierIndicator_sq hs hf)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp only [Function.uncurry,f]
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),norm_div,Real.norm_of_nonneg (sq_nonneg _),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (slice_bound hd i θ ha _ _ _)
      (sq_nonneg _)) (sq_nonneg _)
  have hh : price hd Ω i ω θ a = ∫ ξ, ∫ v, f ξ v ∂μ ∂μ :=
    integral_congr_ae (ae_of_all _ he)
  rw [hh,integral_integral_swap hi]
  simp only [f,core,integral_const_mul,integral_div,μ]


end SignedPrice

end StrictPolya
end
end

/-! ## Integrability of signed prices and averaging over the shifts -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)
open Multipliers
variable {a : Ambient d → Ambient d → ℝ}

theorem priced_integrable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i : Step) (θ : ℝ) (ha : Admissible a) :
    Integrable (fun p : Sample d × Ambient d =>
      ‖domainFourierIndicator Ω p.2‖^2 * (core hd i θ a p.1 p.2 / (ellipseGap θ)^2))
      ((Random.law d).prod (angularFrequencyMeasure d)) := by
  let C := (∫ ξ, crude d * rowMajorant ξ ∂angularFrequencyMeasure d) / (ellipseGap θ)^2
  have hm : Measurable (fun p : Sample d × Ambient d =>
      ‖domainFourierIndicator Ω p.2‖^2 * (core hd i θ a p.1 p.2 / (ellipseGap θ)^2)) :=
    ((((domainFourierIndicator_continuous hs hf).measurable.comp measurable_snd).norm).pow_const
      2).mul ((core_meas hd i θ ha).div_const _)
  refine ((integrable_const C).mul_prod (integrable_domainFourierIndicator_sq hs hf)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),norm_div,Real.norm_of_nonneg (sq_nonneg _),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (core_bound hd i θ ha _ _)
    (sq_nonneg _)) (sq_nonneg _)

theorem price_integrable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i : Step) (θ : ℝ) (ha : Admissible a) :
    Integrable (fun ω => price hd Ω i ω θ a) (Random.law d) := by
  simp_rw [price_eq hd hs hf i θ ha]
  exact (priced_integrable hd hs hf i θ ha).integral_prod_left

theorem w_integrable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i j : Step) (θ : ℝ) :
    Integrable (fun ω => price hd Ω i ω θ (wKernel hd j i)) (Random.law d) :=
  price_integrable hd hs hf i θ (w_admissible hd j i)

theorem c_integrable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i j : Step) (θ : ℝ) :
    Integrable (fun ω => price hd Ω i ω θ (cKernel hd j i)) (Random.law d) :=
  price_integrable hd hs hf i θ (c_admissible hd j i)

theorem gc_integrable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i j : Step) (θ : ℝ) :
    Integrable (fun ω => price hd Ω i ω θ (gcKernel hd j i)) (Random.law d) :=
  price_integrable hd hs hf i θ (gc_admissible hd j i)

theorem gw_integrable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i : Step) (θ : ℝ) :
    Integrable (fun ω => price hd Ω i ω θ (gwKernel hd i)) (Random.law d) :=
  price_integrable hd hs hf i θ (gw_admissible hd i)

theorem mean_eq (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i : Step) (θ : ℝ) (ha : Admissible a) :
    mean hd Ω i θ a = ∫ v,
      ‖domainFourierIndicator Ω v‖^2 * (response hd i θ a v / (ellipseGap θ)^2)
        ∂angularFrequencyMeasure d := by
  let f (ω : Sample d) (v : Ambient d) :=
    ‖domainFourierIndicator Ω v‖^2 * (core hd i θ a ω v / (ellipseGap θ)^2)
  have hi : Integrable (Function.uncurry f) ((Random.law d).prod (angularFrequencyMeasure d)) :=
    priced_integrable hd hs hf i θ ha
  have hh : mean hd Ω i θ a = ∫ ω, ∫ v, f ω v ∂angularFrequencyMeasure d ∂Random.law d :=
    integral_congr_ae (ae_of_all _ (price_eq hd hs hf i θ ha))
  rw [hh,integral_integral_swap hi]
  simp only [f,response,integral_const_mul,integral_div]


end SignedPrice

end StrictPolya
end
end

/-! ## Transferring directionwise response bounds to weighted prices -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)
open Multipliers
variable {a : Ambient d → Ambient d → ℝ}

theorem table_of_response (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i : Step) (θ : ℝ) (ha : Admissible a) {A : ℝ}
    (h : ∀ v : Ambient d, Expected (Frames.law d)
      (fun U => response hd i θ a (Frames.dir v U))
      (1.006 * 5.37 * (4.005/d * DiagonalPrice.high v) * A)) :
    table hd Ω i θ a A := by
  let H (v : Ambient d) := ‖domainFourierIndicator Ω v‖^2
  let F (U : Frames.Frame d) (v : Ambient d) := H v *
    (response hd i θ a (Frames.dir v U) / ellipseGap θ ^ 2)
  let K := 1.006 * 5.37 / ellipseGap θ ^ 2 * (4.005/d) * A
  let c (v : Ambient d) := K * (H v * DiagonalPrice.high v)
  have hm : Measurable (Function.uncurry F) :=
    ((((domainFourierIndicator_continuous hs hf).measurable.comp measurable_snd).norm).pow_const
      2).mul (((response_meas hd i θ ha).comp Frames.iso_symm_cont.measurable).div_const _)
  have hp (U : Frames.Frame d) (v : Ambient d) : 0 ≤ F U v :=
    mul_nonneg (sq_nonneg _) (div_nonneg (response_nonneg hd i θ ha _) (sq_nonneg _))
  have hi : Integrable c (angularFrequencyMeasure d) :=
    (DiagonalPrice.high_integral hd hs hf).1.const_mul _
  have he (v : Ambient d) : Expected (Frames.law d) (fun U => F U v) (c v) := by
    have h' := (h v).scale (show 0 ≤ H v / (ellipseGap θ)^2 by unfold H; positivity)
    refine (h'.le ?_).mono ?_
    · unfold c K
      exact le_of_eq (by ring)
    · intro U
      unfold F
      exact le_of_eq (by ring)
  have ht : (∫ v, c v ∂angularFrequencyMeasure d) = common Ω θ * A := by
    unfold c H
    rw [integral_const_mul,(DiagonalPrice.high_integral hd hs hf).2]
    unfold K common
    ring
  unfold table
  rw [← ht]
  refine (Expected.integrate hm.aestronglyMeasurable hp hi (ae_of_all _ he)).mono ?_
  intro U
  rw [mean_eq hd (hs.preimage (Frames.iso U).continuous.measurable) (Frames.finite_domain U hs hf)
    i θ ha,Frames.transfer]
  exact le_rfl


end SignedPrice

end StrictPolya
end
end

/-! ## Translated midpoint inequality for signed row kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)
open Multipliers
variable {a : Ambient d → Ambient d → ℝ}

def gaussian (x : P) := ∏ l, gaussDensity (x l)

theorem gaussian_nonneg (x : P) : 0 ≤ gaussian x :=
  Finset.prod_nonneg fun _ _ => (gaussDensity_pos _).le

theorem gaussian_meas : Measurable gaussian :=
  Finset.measurable_prod _ fun l _ =>
    gaussDensity_continuous.measurable.comp (PiLp.continuous_apply _ _ l).measurable

theorem gaussian_integrable : Integrable gaussian :=
  ambient_integrable_prod (f:=fun _ => gaussDensity) fun _ => gaussDensity_integrable

theorem gaussian_mass : (∫ x, gaussian x) = 1 := by
  rw [show (∫ x, gaussian x) = ∏ _l : Fin 50, ∫ y, gaussDensity y from
    ambient_integral_prod (fun _ => gaussDensity)]
  simp only [gaussDensity_integral,Finset.prod_const_one]

theorem midpoint_gap (ρ v ξ : Ambient d) :
    (radialGap (ξ+ρ) + radialGap (ξ-v+ρ))/2 =
      radialGap (ξ+(ρ-(1/2:ℝ) • v)) + (-‖v‖^2/4) := by
  rw [radialGap_midpoint_first ξ ρ v,radialGap_midpoint_second ξ ρ v]
  unfold firstOffset
  ring

theorem midpoint_estimate (hd : 100000000 ≤ d) (ρ v : Ambient d)
    {f : Ambient d → ℝ} (fm : Measurable f) {g : P → ℝ}
    (gm : Measurable g) (gp : ∀ x, 0 ≤ g x) {B : ℝ} (gb : ∀ x, g x ≤ B)
    (hle : ∀ ξ, |f ξ| ≤ levelProfile (radialGap (ξ+(ρ-(1/2:ℝ) • v)) + (-‖v‖^2/4))^2 *
      g (proj hd (ξ-v))) :
    (∫ ξ, f ξ ∂angularFrequencyMeasure d) ≤ 1.006*5.37 * DiagonalPrice.energy v *
      ∫ x, g x * gaussian (x+(proj hd ρ+(1/2:ℝ) • proj hd v)) := by
  let b := proj hd ρ + (1/2:ℝ) • proj hd v
  let c := -‖v‖^2/4
  let G (s : ℝ) (y : P) := levelProfile (s+c)^2 * g (y-b)
  let H (y : P) := exp c * 5.37 * (g (y-b)*gaussian y)
  have hi : Integrable (fun y => g (y-b)*gaussian y) :=
    gaussian_integrable.bdd_mul (gm.comp (measurable_id'.sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (gp _)]; exact gb _)
  have hh : Integrable H := hi.const_mul _
  have hg : Measurable (Function.uncurry G) :=
    ((continuous_levelProfile.measurable.comp (measurable_fst.add_const _)).pow_const 2).mul
      (gm.comp (measurable_snd.sub measurable_const))
  have hp (s : ℝ) (y : P) : 0 ≤ G s y := mul_nonneg (sq_nonneg _) (gp _)
  have hq : Integrable (fun s => exp (-s) * levelProfile (s+c)^2) :=
    mixedProfile_integrable_translate (.inr rfl)
      (by norm_num : (0:ℝ)<0.938) (by norm_num : (0:ℝ)<0.062) c
  have hgi (y : P) : Integrable (fun s => exp (-s)*G s y) := by
    simp only [G,← mul_assoc]
    exact hq.mul_const _
  have hle' (y : P) :
      (∫ s, exp (-s)*G s y) * (∏ l, gaussDensity (y l)) ≤ H y := by
    have he : (∫ s, exp (-s) * levelProfile (s+c)^2) =
        exp c * profileIntegral 2 0.938 0.062 := profileIntegral_translate 2 0.938 0.062 c
    simp only [G,← mul_assoc,integral_mul_const,he]
    unfold H
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left profileIntegral_standard_two.2.le (exp_pos _).le) (gp _))
      (gaussian_nonneg _)
  have hu (ξ : Ambient d) : |f ξ| ≤ G (radialGap (ξ+(ρ-(1/2:ℝ) • v)))
      (proj hd (ξ+(ρ-(1/2:ℝ) • v))) := by
    apply (hle ξ).trans_eq
    have he : proj hd (ξ+(ρ-(1/2:ℝ) • v))-b = proj hd (ξ-v) := by
      unfold b
      rw [proj_add,proj_sub,proj_smul,proj_sub]
      module
    unfold G
    rw [he]
  apply (angular_cartesian_translate (by omega : 50+2<d) (embed hd) (embed_injective hd)
    (ρ-(1/2:ℝ) • v) G hg hp hgi hh hle' fm hu).2.trans
  have hz : (∫ y, g (y-b)*gaussian y) = ∫ x, g x*gaussian (x+b) := by
    rw [← integral_add_right_eq_self (fun y => g (y-b)*gaussian y) b]
    simp only [add_sub_cancel_right]
  unfold H
  rw [integral_const_mul,hz]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_radialLoss_head hd (by decide : 50 ≤ 1501)).le
      (phaseDensity_nonneg _)) (mul_nonneg (by positivity)
      (integral_nonneg fun _ => mul_nonneg (gp _) (gaussian_nonneg _))))
  unfold DiagonalPrice.energy c b
  exact le_of_eq (by ring)


end SignedPrice

end StrictPolya
end
end

/-! ## Midpoint estimates at fixed displacement -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)
open Multipliers
variable {a : Ambient d → Ambient d → ℝ}

theorem core_midpoint (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ha : Admissible a)
    (ω : Sample d) (v : Ambient d) {g : P → ℝ}
    (gm : Measurable g) (gp : ∀ x, 0 ≤ g x) {B : ℝ} (gb : ∀ x, g x ≤ B)
    (hle : ∀ ξ, ξ ∈ support (row hd i) → ξ-v ∈ support (row hd i) →
      a ξ (ξ-v) ≤ g (proj hd (ξ-v))) :
    core hd i θ a ω v ≤ 1.006*5.37 * DiagonalPrice.energy v *
      ∫ x, g x * gaussian (x+(shift hd i θ ω+(1/2:ℝ) • proj hd v)) := by
  let ρ := Early.realShift hd (step hd i) θ ω
  apply midpoint_estimate hd ρ v (slice_meas hd i θ ha measurable_const
    measurable_const measurable_id') gm gp gb
  intro ξ
  rw [abs_of_nonneg (slice_nonneg hd i θ ha ω v ξ),slice]
  split
  next h =>
    have hm := DiagonalPrice.midpoint_profile (radialGap (ξ+ρ)) (radialGap (ξ-v+ρ))
    rw [midpoint_gap] at hm
    exact mul_le_mul hm (hle ξ h.1 h.2) (ha.nonneg _ _) (sq_nonneg _)
  · exact mul_nonneg (sq_nonneg _) (gp _)

theorem core_uniform (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ha : Admissible a)
    (ω : Sample d) (v : Ambient d) {B : ℝ} (hb : 0 ≤ B)
    (ha' : ∀ ξ, a ξ (ξ-v) ≤ B) :
    core hd i θ a ω v ≤ 1.006*5.37 * DiagonalPrice.energy v * B := by
  have h := core_midpoint hd i θ ha ω v (g:=fun _ => B)
    measurable_const (fun _ => hb) (fun _ => le_rfl) (fun ξ _ _ => ha' ξ)
  rwa [integral_const_mul,integral_add_right_eq_self,gaussian_mass,mul_one] at h

theorem response_uniform (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ha : Admissible a)
    (v : Ambient d) {B : ℝ} (hb : 0 ≤ B) (ha' : ∀ ξ, a ξ (ξ-v) ≤ B) :
    response hd i θ a v ≤ 1.006*5.37 * DiagonalPrice.energy v * B := by
  refine (integral_mono (core_integrable hd i θ ha v) (integrable_const _)
    (fun ω => core_uniform hd i θ ha ω v hb ha')).trans_eq ?_
  simp

theorem midpoint_tilt {u : P} (hu : ∀ l, |u l| ≤ 0.012)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (a x : P) :
    gaussian (x-s • u + (a+(1/2:ℝ) • u)) ≤ density a x := by
  refine Finset.prod_le_prod₀ (fun _ _ => (gaussDensity_pos _).le) ?_
  intro l _
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  rw [show x l - s*u l + (a l + 1/2*u l) = (x l + a l) + (1/2-s)*u l by ring]
  apply tilt_upper
  rw [abs_mul]
  exact (mul_le_mul (show |1/2-s| ≤ 0.5 from abs_le.mpr
    ⟨by linarith only [hs.2],by linarith only [hs.1]⟩)
      (hu l) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem endpoint_tilt {u : P} (hu : ∀ l, |u l| ≤ 0.012) (a x : P) :
    gaussian (x+(a+(1/2:ℝ) • u)) ≤ density a x := by
  simpa only [zero_smul,sub_zero] using midpoint_tilt hu (s:=0) (by norm_num) a x

theorem proj_small (hd : 100000000 ≤ d) {v : Ambient d} (hv : Small v) (l : Fin 50) :
    |proj hd v l| ≤ 0.012 := hv (embed hd l) l.isLt


end SignedPrice

end StrictPolya
end
end

/-! ## Directional square tests for endpoint and gradient terms -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

structure VectorTest where
  val : P → P
  meas : Measurable val
  bound : ∃ C : ℝ, ∀ x, ‖val x‖ ≤ C

namespace VectorTest

instance : CoeFun VectorTest (fun _ => P → P) := ⟨val⟩

def directional (B : VectorTest) (i : Step) (u : P) :=
  restrict i (fun x => ⟪B x,u⟫_ℝ^2)

def squareNorm (B : VectorTest) (i : Step) :=
  restrict i (fun x => ‖B x‖^2)

theorem directional_nonneg (B : VectorTest) (i : Step) (u x : P) :
    0 ≤ B.directional i u x := restrict_nonneg _ (fun _ => sq_nonneg _) _

theorem directional_bound (B : VectorTest) (i : Step) (u : P) :
    ∃ C : ℝ, ∀ x, B.directional i u x ≤ C := by
  obtain ⟨C,hC⟩ := B.bound
  refine ⟨(C*‖u‖)^2,fun x => ?_⟩
  rw [directional,restrict]
  by_cases h : x ∈ allowed i
  · rw [indicator_of_mem h,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))) 2
  rw [indicator_of_notMem h]
  exact sq_nonneg _

theorem directional_meas (B : VectorTest) (i : Step)
    {X : Type*} [MeasurableSpace X] {u x : X → P} (hu : Measurable u) (hx : Measurable x) :
    Measurable (fun z => B.directional i (u z) (x z)) := by
  have hm := (((B.meas.comp hx).inner (𝕜:=ℝ) hu).pow_const 2)
  exact Measurable.ite (hx (allowed_meas i)) hm measurable_const

theorem directional_integrable (B : VectorTest) (i : Step) (u a : P) :
    Integrable (fun x => B.directional i u x * density a x) := by
  obtain ⟨C,hC⟩ := B.directional_bound i u
  refine (density_integrable a).bdd_mul (c:=C) (B.directional_meas i
    measurable_const measurable_id').aestronglyMeasurable (ae_of_all _ fun x => ?_)
  exact (Real.norm_of_nonneg (B.directional_nonneg _ _ x)).trans_le (hC x)

def of_coord (j : Step) (f : P → ℝ) (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    VectorTest where
  val x := f x • coordinate (ax j)
  meas := hm.smul_const _
  bound := ⟨1,fun x => by rw [norm_smul,Real.norm_eq_abs,Frames.coord_norm,mul_one]; exact hb x⟩

variable {f : P → ℝ} {K : ℝ≥0}

def of_grad (hf : LipschitzWith K f) : VectorTest where
  val := gradient f
  meas := grad_measurable f
  bound := ⟨K,grad_le hf⟩

theorem coord_sq (j i : Step) (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    (of_coord j f hm hb).squareNorm i = restrict i (fun x => f x^2) := by
  simp only [squareNorm,of_coord,norm_smul,Real.norm_eq_abs,Frames.coord_norm,mul_one,sq_abs]

theorem coord_direction (j : Step) (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (u : P) {x : P} (hx : x ∈ allowed i) :
    (of_coord j f hm hb).directional i u x = (u (ax j))^2 * f x ^ 2 := by
  rw [directional,restrict,indicator_of_mem hx]
  simp only [of_coord,real_inner_smul_left]
  rw [real_inner_comm u,inner_coordinate_real,mul_pow,mul_comm]

theorem grad_direction (hf : LipschitzWith K f) (u : P) {x : P} (hx : x ∈ allowed i) :
    (of_grad hf).directional i u x = ⟪gradient f x,u⟫_ℝ^2 := indicator_of_mem hx (fun y => ⟪gradient f y,u⟫_ℝ^2)

theorem endpoint (B : VectorTest) (i : Step) {u : P} (hu : ∀ l, |u l| ≤ 0.012) (a : P) :
    (∫ x, B.directional i u x * gaussian (x+(a+(1/2:ℝ) • u))) ≤
      ∫ x, B.directional i u x * density a x :=
  integral_mono_of_nonneg (ae_of_all _ fun _ =>
    mul_nonneg (B.directional_nonneg _ _ _) (gaussian_nonneg _)) (B.directional_integrable i u a)
      (ae_of_all _ fun _ => mul_le_mul_of_nonneg_left (endpoint_tilt hu _ _)
        (B.directional_nonneg _ _ _))

end VectorTest


end SignedPrice

end StrictPolya
end
end

/-! ## Transporting a squared endpoint difference to a directional integral -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

variable {f : P → ℝ} {K : ℝ≥0} {u : P}

def changeSq (i : Step) (f : P → ℝ) (u x : P) :=
  if x ∈ allowed i ∧ x+u ∈ allowed i then (f (x+u)-f x)^2 else 0

theorem changeSq_meas (i : Step) (hm : Measurable f) (u : P) : Measurable (changeSq i f u) :=
  Measurable.ite ((allowed_meas i).inter
    ((measurable_id'.add_const u) (allowed_meas i)))
    (((hm.comp (measurable_id'.add_const u)).sub hm).pow_const 2) measurable_const

theorem changeSq_nonneg (i : Step) (f : P → ℝ) (u x : P) : 0 ≤ changeSq i f u x := by
  unfold changeSq
  split <;> positivity

theorem changeSq_le (i : Step) (hb : ∀ x, |f x| ≤ 1) (u x : P) :
    changeSq i f u x ≤ 4 := by
  unfold changeSq
  split
  · exact diff_bound hb _ _
  · norm_num

theorem translate_majorant (u : P) {F G : P → ℝ} (hm : Measurable F) (hp : ∀ x, 0 ≤ F x)
    (hi : Integrable F) (hg : ∀ x, 0 ≤ G x)
    (h : ∀ᵐ x, G x ≤ ∫ t, F (x+t • u) ∂interval) : (∫ x, G x) ≤ ∫ x, F x := by
  let J (x : P) (t : ℝ) := F (x+t • u)
  have hj := integrable_prod_of_integral_le (μ:=volume) (ν:=interval) J
    (hm.comp (measurable_fst.add (measurable_snd.smul_const _)))
    (fun _ _ => hp _) (fun _ => hi.comp_add_right _)
    (integrable_const (∫ x, F x)) (fun t => (integral_add_right_eq_self F (t • u)).le)
  have he := hj.2
  rw [integral_prod _ hj.1,integral_const,interval_mass,one_smul] at he
  exact (integral_mono_of_nonneg (ae_of_all _ hg) hj.1.integral_prod_left h).trans he

theorem segment_slope_bound (hf : LipschitzWith K f) (u x : P) :
    Integrable (fun t : ℝ => ⟪gradient f (x+t • u),u⟫_ℝ^2) interval := by
  refine Integrable.of_bound ((slope_meas f x u).pow_const _).aestronglyMeasurable
    ((K*‖u‖)^2) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (slope_bound hf _ _) 2

theorem changeSq_shift (i : Step) (hf : LipschitzWith K f) (hu : ∀ l, |u l| ≤ 0.012)
    (a : P) :
    (∫ x, changeSq i f u x * gaussian (x+(a+(1/2:ℝ) • u))) ≤
      ∫ x, (VectorTest.of_grad hf).directional i u x * density a x := by
  let B := VectorTest.of_grad hf
  let F (x : P) := B.directional i u x * density a x
  have hm : Measurable F := (B.directional_meas i measurable_const measurable_id').mul
    (density_meas measurable_const measurable_id')
  have hp (x : P) : 0 ≤ F x := mul_nonneg (B.directional_nonneg _ _ _) (density_nonneg _ _)
  apply translate_majorant u hm hp (B.directional_integrable i u a)
    (fun _ => mul_nonneg (changeSq_nonneg _ _ _ _) (gaussian_nonneg _))
  filter_upwards [increment_sq hf u] with x hx
  rw [changeSq]
  split
  next h =>
    let C := gaussian (x+(a+(1/2:ℝ) • u))
    have hh := mul_le_mul_of_nonneg_right hx (show 0 ≤ C from gaussian_nonneg _)
    apply hh.trans
    rw [← integral_mul_const]
    by_cases hi : Integrable (fun t : ℝ => F (x+t • u)) interval
    · refine integral_mono_ae ((segment_slope_bound hf u x).mul_const _) hi ?_
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))]
        with t ht
      dsimp only [F,B]
      rw [VectorTest.grad_direction hf u (allowed_segment ht hu h.1 h.2)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have he := midpoint_tilt hu ht a (x+t • u)
      rw [add_sub_cancel_right] at he
      exact he
    · exfalso
      apply hi
      have hg : Integrable (fun t : ℝ => density a (x+t • u)) interval := by
        have hc : Continuous (fun t : ℝ => density a (x+t • u)) := by
          refine continuous_finsetProd _ fun l _ => tilt_cont.comp ?_
          exact ((PiLp.continuous_apply _ _ l).comp (line_lip x u).continuous).add continuous_const
        exact hc.integrableOn_Icc
      obtain ⟨D,hD⟩ := B.directional_bound i u
      exact hg.bdd_mul (B.directional_meas i measurable_const
        (line_lip x u).continuous.measurable).aestronglyMeasurable
          (ae_of_all _ fun t => (Real.norm_of_nonneg
            (B.directional_nonneg _ _ (x+t • u))).trans_le (hD _))
  · rw [zero_mul]
    exact integral_nonneg (fun _ => hp _)


end SignedPrice

end StrictPolya
end
end

/-! ## Directional averages of retained vector tests -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

namespace VectorTest

variable {hd : 100000000 ≤ d} {θ C : ℝ} {B : VectorTest}

theorem expected_inner (hd : 100000000 ≤ d) (v : Ambient d) (x : P) :
    Expected (Frames.law d)
      (fun U => ⟪x,proj hd (Frames.dir v U)⟫_ℝ^2) (‖v‖^2/d * ‖x‖^2) := by
  let l : Fin d := ⟨0,by omega⟩
  have he : ‖put hd x‖ = ‖‖x‖ • coordinate l‖ := by
    rw [norm_smul,Frames.coord_norm,mul_one,Real.norm_of_nonneg (norm_nonneg _),put_norm]
  have hh := Frames.mean_inner v he (fun a => a^2)
  simp only [Frames.mean,real_inner_smul_left,Frames.coord_inner,mul_pow,
    integral_const_mul,Frames.frame_second] at hh
  have hc : Continuous (fun U => ⟪x,proj hd (Frames.dir v U)⟫_ℝ^2) :=
    (continuous_const.inner ((proj_cont hd).comp (Frames.dir_cont v))).pow 2
  apply Expected.of_integral (Frames.int_cont hc)
  have h (U : Frames.Frame d) :
      ⟪x,proj hd (Frames.dir v U)⟫_ℝ = ⟪put hd x,Frames.dir v U⟫_ℝ := by
    rw [real_inner_comm,proj_inner,real_inner_comm]
  simp_rw [h]
  exact hh.le.trans_eq (mul_comm _ _)

theorem average (B : VectorTest) (hd : 100000000 ≤ d) (i : Step) (v : Ambient d) (x : P) :
    Expected (Frames.law d) (fun U => B.directional i (proj hd (Frames.dir v U)) x)
      (‖v‖^2/d * B.squareNorm i x) := by
  by_cases h : x ∈ allowed i
  · simp only [directional,squareNorm,restrict,indicator_of_mem h]
    exact expected_inner hd v (B x)
  simp only [directional,squareNorm,restrict,indicator_of_notMem h,mul_zero]
  exact Expected.of_const _

theorem directional_le (B : VectorTest) (i : Step) (u x : P) :
    B.directional i u x ≤ ‖u‖^2 * B.squareNorm i x := by
  by_cases h : x ∈ allowed i
  · rw [directional,squareNorm,restrict,restrict,indicator_of_mem h,indicator_of_mem h,
      mul_comm,← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  simp only [directional,squareNorm,restrict,indicator_of_notMem h,mul_zero,le_refl]

theorem directional_budget (hb : Budget hd i θ (B.squareNorm i) C) (u : P) :
    Budget hd i θ (B.directional i u) (‖u‖^2*C) :=
  (hb.scale (sq_nonneg _)).mono (B.directional_meas i measurable_const measurable_id')
    (B.directional_nonneg _ _) (ae_of_all _ (B.directional_le _ _))

def integrated (B : VectorTest) (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (v : Ambient d) :=
  ∫ p, B.directional i (proj hd v) p.1 * weight hd i θ p ∂joint d

theorem integrated_nonneg (B : VectorTest) (hd : 100000000 ≤ d) (i : Step)
    (θ : ℝ) (v : Ambient d) : 0 ≤ B.integrated hd i θ v :=
  integral_nonneg fun _ => mul_nonneg (B.directional_nonneg _ _ _) (weight_nonneg _ _ _ _)

theorem integrated_mean (hb : Budget hd i θ (B.squareNorm i) C) (v : Ambient d) :
    Expected (Frames.law d) (fun U => B.integrated hd i θ (Frames.dir v U)) (‖v‖^2/d * C) := by
  let F (U : Frames.Frame d) (p : P × Sample d) :=
    B.directional i (proj hd (Frames.dir v U)) p.1 * weight hd i θ p
  let g (p : P × Sample d) := ‖v‖^2/d * (B.squareNorm i p.1 * weight hd i θ p)
  have hm : Measurable (Function.uncurry F) :=
    (B.directional_meas i (((proj_cont hd).comp (Frames.dir_cont v)).measurable.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).mul ((weight_meas hd i θ).comp measurable_snd)
  have hp (U p) : 0 ≤ F U p :=
    mul_nonneg (B.directional_nonneg _ _ _) (weight_nonneg _ _ _ _)
  have he (p : P × Sample d) : Expected (Frames.law d) (fun U => F U p) (g p) := by
    have h := (B.average hd i v p.1).scale (weight_nonneg hd i θ p)
    refine (h.le (le_of_eq (by unfold g; ring))).mono fun _ => ?_
    exact (mul_comm _ _).le
  have hi := IntegralCap.const_mul hb (show 0 ≤ ‖v‖^2/d by positivity)
  exact (Expected.integrate hm.aestronglyMeasurable hp hi.integrable (ae_of_all _ he)).le hi.le

end VectorTest


end SignedPrice

end StrictPolya
end
end

/-! ## Putting the angular and tail estimates together at fixed displacement -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)
open Multipliers
variable {a : Ambient d → Ambient d → ℝ}

def LocalBound (hd : 100000000 ≤ d) (i : Step) (θ : ℝ)
    (a : Ambient d → Ambient d → ℝ) (B : VectorTest) :=
  ∀ (ω : Sample d) (v : Ambient d), Small v →
    core hd i θ a ω v ≤ 1.006*5.37 * DiagonalPrice.energy v *
      ∫ x, B.directional i (proj hd v) x * density (shift hd i θ ω) x

def UniformBound (a : Ambient d → Ambient d → ℝ) (L : ℝ) :=
  ∀ ξ v : Ambient d, a ξ (ξ-v) ≤ L * max 1 (‖v‖^2)

variable {hd : 100000000 ≤ d} {θ C L : ℝ} {B : VectorTest}

theorem response_local (ha : Admissible a) (hb : Budget hd i θ (B.squareNorm i) C)
    (h : LocalBound hd i θ a B) {v : Ambient d} (hv : Small v) :
    response hd i θ a v ≤ 1.006 * 5.37 * DiagonalPrice.energy v * B.integrated hd i θ v := by
  have hi := IntegralCap.integrable (VectorTest.directional_budget hb (proj hd v))
  rw [VectorTest.integrated,integral_prod_symm _ hi,← integral_const_mul]
  exact integral_mono (core_integrable hd i θ ha v) (hi.integral_prod_right.const_mul _)
    (fun ω => h ω v hv)

theorem response_bound (ha : Admissible a) (hb : Budget hd i θ (B.squareNorm i) C)
    (h : LocalBound hd i θ a B) (hL : 0 ≤ L) (hu : UniformBound a L) (v : Ambient d) :
    response hd i θ a v ≤ 1.006 * 5.37 *
      (DiagonalPrice.energy v * B.integrated hd i θ v + L * tailKernel v) := by
  by_cases hv : Small v
  · rw [tailKernel,ite_eq_left hv,mul_zero,add_zero,← mul_assoc]
    exact response_local ha hb h hv
  apply (response_uniform hd i θ ha v (mul_nonneg hL
    (le_max_of_le_left zero_le_one)) (fun ξ => hu ξ v)).trans
  rw [tailKernel,ite_eq_right hv,show 1.006 * 5.37 * DiagonalPrice.energy v *
    (L * max 1 (‖v‖^2)) = 1.006 * 5.37 * (L * (DiagonalPrice.energy v *
      max 1 (‖v‖^2))) by ring]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (DiagonalPrice.energy_nonneg _) (B.integrated_nonneg _ _ _ _))) (by norm_num)

theorem averaged_response (ha : Admissible a) (hb : Budget hd i θ (B.squareNorm i) C)
    (hc : 0 ≤ C) (h : LocalBound hd i θ a B) (hL : 0 ≤ L) (hu : UniformBound a L)
    (v : Ambient d) :
    Expected (Frames.law d) (fun U => response hd i θ a (Frames.dir v U))
      (1.006 * 5.37 * (4.005/d * DiagonalPrice.high v) * (C+L*tail)) := by
  have h₁ := (VectorTest.integrated_mean hb v).scale (DiagonalPrice.energy_nonneg v)
  have h₂ := (large hd v).scale hL
  refine (((h₁.add h₂).scale (show 0 ≤ (1.006:ℝ)*5.37 by norm_num)).le ?_).mono ?_
  · have he : DiagonalPrice.energy v * (‖v‖^2/d * C) ≤
        4.005/d * DiagonalPrice.high v * C := by
      calc
        _ = phaseDensity d * (‖v‖^2 * exp (-‖v‖^2/4)) / d * C := by
          unfold DiagonalPrice.energy; ring
        _ ≤ 4.005 * DiagonalPrice.high v / d * C :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (DiagonalPrice.compare_high hd v) (by positivity)) hc
        _ = _ := by ring
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by norm_num))
    exact le_of_eq (by ring)
  intro U
  have he := response_bound ha hb h hL hu (Frames.dir v U)
  rwa [show DiagonalPrice.energy (Frames.dir v U) = DiagonalPrice.energy v by
    simp only [DiagonalPrice.energy,Frames.dir_norm]] at he

theorem table_of_local (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (ha : Admissible a) (hb : Budget hd i θ (B.squareNorm i) C)
    (hc : 0 ≤ C) (h : LocalBound hd i θ a B) (hL : 0 ≤ L) (hu : UniformBound a L) :
    table hd Ω i θ a (C+L*tail) :=
  table_of_response hd hs hf i θ ha (averaged_response ha hb hc h hL hu)


end SignedPrice

end StrictPolya
end
end

/-! ## Endpoint and difference tests at small displacements -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)
open Multipliers
variable {a : Ambient d → Ambient d → ℝ}

variable {f : P → ℝ} {F : Ambient d → ℝ} {K : ℝ≥0} {C : ℝ}

def endpointKernel (l : Fin d) (F : Ambient d → ℝ) (ξ η : Ambient d) :=
  (ξ l-η l)^2 * F η ^ 2

def changeKernel (F : Ambient d → ℝ) (ξ η : Ambient d) := (F ξ-F η)^2

def agrees (hd : 100000000 ≤ d) (i : Step) (F : Ambient d → ℝ) (f : P → ℝ) :=
  ∀ ξ ∈ support (row hd i), f (proj hd ξ) = F ξ

theorem endpoint_local (hd : 100000000 ≤ d) (j i : Step) (θ : ℝ)
    (hF : Measurable F) (hF' : ∀ ξ, |F ξ| ≤ 1) (hf : Measurable f) (hf' : ∀ x, |f x| ≤ 1)
    (he : agrees hd i F f) : LocalBound hd i θ (endpointKernel (axis (step hd j)) F)
      (VectorTest.of_coord j f hf hf') := by
  intro ω v hv
  let B := VectorTest.of_coord j f hf hf'
  have ha : Admissible (endpointKernel (axis (step hd j)) F) := coord_admissible _ hF hF'
  have hp : 0 ≤ 1.006*5.37 * DiagonalPrice.energy v :=
    mul_nonneg (by norm_num) (DiagonalPrice.energy_nonneg _)
  obtain ⟨M,hM⟩ := B.directional_bound i (proj hd v)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (B.endpoint i (proj_small hd hv) (shift hd i θ ω)) hp)
  apply core_midpoint hd i θ ha ω v (B.directional_meas i measurable_const measurable_id')
    (B.directional_nonneg _ _) hM
  intro ξ _ h
  unfold B
  rw [VectorTest.coord_direction j hf hf' _ (allowed_proj hd h),he _ h,
    proj_apply,embed_ax,endpointKernel,PiLp.sub_apply,sub_sub_cancel]

theorem change_local (hd : 100000000 ≤ d) (i : Step) (θ : ℝ)
    (hF : Measurable F) (hF' : ∀ ξ, |F ξ| ≤ 1) (hf : LipschitzWith K f)
    (hf' : ∀ x, |f x| ≤ 1) (he : agrees hd i F f) :
    LocalBound hd i θ (changeKernel F) (VectorTest.of_grad hf) := by
  intro ω v hv
  have ha : Admissible (changeKernel F) := diff_admissible hF hF'
  have hp : 0 ≤ 1.006*5.37 * DiagonalPrice.energy v :=
    mul_nonneg (by norm_num) (DiagonalPrice.energy_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (changeSq_shift i hf (proj_small hd hv) (shift hd i θ ω)) hp)
  apply core_midpoint hd i θ ha ω v (changeSq_meas _ hf.continuous.measurable _)
    (changeSq_nonneg _ _ _) (changeSq_le _ hf' _)
  intro ξ h₁ h₂
  have h₃ : proj hd (ξ-v) + proj hd v = proj hd ξ := by rw [proj_sub,sub_add_cancel]
  rw [changeSq,h₃,ite_eq_left (And.intro (allowed_proj hd h₂) (allowed_proj hd h₁)),
    he _ h₁,he _ h₂,changeKernel]

theorem endpoint_table (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hm : volume Ω < ⊤)
    (j i : Step) (θ : ℝ) (hF : Measurable F) (hF' : ∀ ξ, |F ξ| ≤ 1)
    (hf : Measurable f) (hf' : ∀ x, |f x| ≤ 1) (he : agrees hd i F f)
    (hb : Budget hd i θ (restrict i (fun x => f x^2)) C) (hc : 0 ≤ C) :
    table hd Ω i θ (endpointKernel (axis (step hd j)) F) (C+tail) := by
  rw [← one_mul tail]
  have h := endpoint_local hd j i θ hF hF' hf hf' he
  refine table_of_local hs hm (coord_admissible _ hF hF') ?_ hc h zero_le_one ?_
  · rwa [VectorTest.coord_sq]
  intro ξ v
  rw [one_mul]
  apply (coord_bound _ hF' _ _).trans
  rw [sub_sub_cancel]
  exact le_max_right _ _

theorem change_table (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hm : volume Ω < ⊤)
    (i : Step) (θ : ℝ) (hF : Measurable F) (hF' : ∀ ξ, |F ξ| ≤ 1)
    (hf : LipschitzWith K f) (hf' : ∀ x, |f x| ≤ 1) (he : agrees hd i F f)
    (hb : Budget hd i θ (restrict i (fun x => ‖gradient f x‖^2)) C) (hc : 0 ≤ C) :
    table hd Ω i θ (changeKernel F) (C+4*tail) := by
  have h := change_local hd i θ hF hF' hf hf' he
  have hb' : Budget hd i θ ((VectorTest.of_grad hf).squareNorm i) C := hb
  have ha : Admissible (changeKernel F) := diff_admissible hF hF'
  refine table_of_local (B:=VectorTest.of_grad hf) (a:=changeKernel F) (L:=4)
    hs hm ha hb' hc h (by norm_num) ?_
  intro ξ v
  exact (diff_bound hF' ξ (ξ-v)).trans
    (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 4) (le_max_left 1 (‖v‖^2)))


end SignedPrice

end StrictPolya
end
end

/-! ## Signed Table -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)
open Multipliers
variable {a : Ambient d → Ambient d → ℝ}

variable {θ : ℝ}

theorem rotation_agrees (hd : 100000000 ≤ d) (i : Step) :
    agrees hd i (w hd i) (rotation i) := fun ξ _ => rotation_proj hd i ξ

theorem extension_agrees (hd : 100000000 ≤ d) (h : j ∈ pairs i) :
    agrees hd i (c hd j i) (extension j i) :=
  fun _ hx => extension_proj hd (mem_pairs.mp h) (allowed_proj hd hx)

theorem w_table (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (_hθ : θ ∈ Ioo (0:ℝ) π) (_hji : j ∈ pairs i) :
    table hd Ω i θ (wKernel hd j i) (wCost i) :=
  endpoint_table hd hs hf j i θ (w_meas hd i) (w_abs hd i)
    (rotation_lip i).continuous.measurable (component_abs _ _) (rotation_agrees hd i)
    (rotation_budget hd i θ) (mul_nonneg (by norm_num) (U_nonneg _))

theorem c_table (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (_hθ : θ ∈ Ioo (0:ℝ) π) (hji : j ∈ pairs i) :
    table hd Ω i θ (cKernel hd j i) (cCost j i) :=
  endpoint_table hd hs hf j i θ (c_meas hd j i) (c_abs hd j i)
    (extension_lip j i).continuous.measurable (extension_abs j i) (extension_agrees hd hji)
    (extension_budget hd (mem_pairs.mp hji) θ) (mul_nonneg (by norm_num) (V_nonneg _ _))

theorem gc_table (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (_hθ : θ ∈ Ioo (0:ℝ) π) (hji : j ∈ pairs i) :
    table hd Ω i θ (gcKernel hd j i) (gcCost j i) :=
  change_table hd hs hf i θ (c_meas hd j i) (c_abs hd j i)
    (extension_lip j i) (extension_abs j i) (extension_agrees hd hji)
    (extension_grad_budget hd (mem_pairs.mp hji) θ) (mul_nonneg (by norm_num) (G_nonneg _ _))

theorem gw_table (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (_hθ : θ ∈ Ioo (0:ℝ) π) (i : Step) :
    table hd Ω i θ (gwKernel hd i) (gwCost i) :=
  change_table hd hs hf i θ (w_meas hd i) (w_abs hd i)
    (rotation_lip i) (component_abs _ _) (rotation_agrees hd i)
    (rotation_grad_budget hd i θ) (mul_nonneg (by positivity) (U_nonneg _))


end SignedPrice

end StrictPolya
end
end
