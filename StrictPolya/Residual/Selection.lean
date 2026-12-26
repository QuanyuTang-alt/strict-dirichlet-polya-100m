/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Random.Continuity
public import StrictPolya.Residual.Plane
public import StrictPolya.Residual.Scale
public import StrictPolya.Times
import Mathlib.Tactic

/-! # Selection by determinant tests -/

/-! ## Nested dyadic cells of the closed unit interval -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set
namespace UnitCell
variable {m n k : ℕ} {x y : unitInterval}


def index (n : ℕ) (x : unitInterval) :=
  if x.val < 1 then ⌊x.val * (2:ℝ)^n⌋₊ else 2^n - 1

def edge (n k : ℕ) := dyadic n * (k:ℝ)

lemma dyadic_mul (n : ℕ) : dyadic n * (2:ℝ)^n = 1 := by
  rw [dyadic,← mul_pow]
  norm_num

lemma edge_last (n : ℕ) : edge n (2^n) = 1 := by
  simp [edge, dyadic_mul]

lemma edge_zero (n : ℕ) : edge n 0 = 0 := by simp [edge]

lemma edge_lt (n : ℕ) {i j : ℕ} (h : i < j) : edge n i < edge n j :=
  mul_lt_mul_of_pos_left (by exact_mod_cast h) (dyadic_pos _)

lemma edge_step (n k : ℕ) : edge n (k+1) = dyadic n + edge n k := by
  simp [edge]
  ring

lemma index_lt (n : ℕ) (x : unitInterval) : index n x < 2^n := by
  unfold index
  split
  · rename_i h
    rw [Nat.floor_lt' (by positivity)]
    push_cast
    exact mul_lt_of_lt_one_left (by positivity) h
  have : 0 < 2^n := by positivity
  omega

lemma mem (n : ℕ) (x : unitInterval) : x.val ∈ Icc (edge n (index n x)) (edge n (index n x+1)) := by
  unfold index
  split
  · rename_i h
    obtain ⟨hl,hr⟩ := (Nat.floor_eq_iff (a := x.val * (2:ℝ)^n)
      (mul_nonneg x.property.1 (by positivity))).mp rfl
    have hm : dyadic n * (x.val * (2:ℝ)^n) = x.val := by
      rw [mul_left_comm,dyadic_mul,mul_one]
    constructor
    · exact (mul_le_mul_of_nonneg_left hl (dyadic_pos _).le).trans_eq hm
    unfold edge
    push_cast
    exact hm.symm.trans_le (mul_le_mul_of_nonneg_left hr.le (dyadic_pos _).le)
  rename_i h
  have he : x.val = 1 := le_antisymm x.property.2 (le_of_not_gt h)
  have hi : 0 < 2^n := by positivity
  rw [he, Nat.sub_add_cancel hi,edge_last]
  exact ⟨((edge_lt n (show 2^n-1 < 2^n by omega)).trans_eq (edge_last n)).le, le_rfl⟩

lemma index_of_mem (hk : k < 2^n) (hx : x.val ∈ Ico (edge n k) (edge n (k+1))) :
    index n x = k := by
  have hx' : x.val < 1 := by
    apply hx.2.trans_le
    rw [← edge_last n]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (dyadic_pos _).le
  rw [index,ite_eq_left hx',Nat.floor_eq_iff (mul_nonneg x.property.1 (by positivity))]
  have he (i : ℕ) : edge n i * (2:ℝ)^n = (i:ℝ) := by
    rw [edge,mul_right_comm,dyadic_mul,one_mul]
  constructor
  · exact (he k).symm.trans_le (mul_le_mul_of_nonneg_right hx.1 (by positivity))
  have h := mul_lt_mul_of_pos_right hx.2 (by positivity : 0 < (2:ℝ)^n)
  rwa [he,Nat.cast_add,Nat.cast_one] at h

lemma parent (hm : m ≤ n) (x : unitInterval) : index n x / (2^(n-m)) = index m x := by
  unfold index
  split
  · rw [← Nat.floor_div_natCast]
    push_cast
    congr 1
    rw [div_eq_iff (by positivity),mul_assoc,
      show (2:ℝ)^m * 2^(n-m) = 2^n by rw [mul_comm,← pow_add,Nat.sub_add_cancel hm]]
  have he : 2^m * 2^(n-m) = (2:ℕ)^n := by rw [mul_comm,Nat.pow_sub_mul_pow _ hm]
  have h : 0 < (2:ℕ)^(n-m) := by positivity
  have h' : 0 < (2:ℕ)^m := by positivity
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul,one_mul,he]
    omega
  rw [Nat.sub_add_cancel h',he]
  exact Nat.sub_lt (by positivity) (by decide)

def draw (n : ℕ) (x y : unitInterval) : unitInterval :=
  ⟨dyadic n * y.val + edge n (index n x), by
    constructor
    · exact add_nonneg (mul_nonneg (dyadic_pos _).le y.property.1)
        (mul_nonneg (dyadic_pos _).le (by positivity))
    calc
      _ ≤ dyadic n + edge n (index n x) :=
        add_le_add_left (mul_le_of_le_one_right (dyadic_pos _).le y.property.2) _
      _ = edge n (index n x+1) := (edge_step _ _).symm
      _ ≤ edge n (2^n) := mul_le_mul_of_nonneg_left (by exact_mod_cast index_lt n x) (dyadic_pos _).le
      _ = 1 := edge_last n⟩

lemma stable (hm : m ≤ n) (x : unitInterval) (hy : y.val < 1) :
    index m (draw n x y) = index m x := by
  rw [← parent hm,← parent hm x]
  congr 1
  apply index_of_mem (index_lt n x)
  rw [edge_step]
  exact ⟨le_add_of_nonneg_left (mul_nonneg (dyadic_pos _).le y.property.1),
    add_lt_add_left (mul_lt_of_lt_one_right (dyadic_pos _) hy) _⟩

def mid (n : ℕ) (x : unitInterval) := draw n x ⟨1/2,by norm_num⟩

lemma error (n : ℕ) (x : unitInterval) : |(mid n x).val - x.val| ≤ dyadic n / 2 := by
  have ⟨h₁,h₂⟩ := mem n x
  rw [edge_step] at h₂
  change |dyadic n * (1/2) + edge n (index n x) - x.val| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

lemma index_meas (n : ℕ) : Measurable (index n) :=
  Measurable.ite (measurableSet_lt measurable_subtypeVal measurable_const)
    (measurable_subtypeVal.mul measurable_const).nat_floor measurable_const

lemma draw_meas (n : ℕ) : Measurable (Function.uncurry (draw n)) := by
  apply Measurable.subtype_mk
  exact (measurable_const.mul (measurable_subtypeVal.comp measurable_snd)).add
    ((measurable_of_countable (edge n)).comp ((index_meas n).comp measurable_fst))

lemma mid_meas (n : ℕ) : Measurable (mid n) := by
  apply Measurable.subtype_mk
  exact measurable_const.add ((measurable_of_countable (edge n)).comp (index_meas n))

end UnitCell

end StrictPolya.Residual
end
end

/-! ## Uniform disintegration into dyadic cells -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set
namespace UnitCell
variable {m n k : ℕ} {x y : unitInterval}


abbrev extend (f : unitInterval → ℝ) (t : ℝ) := f (projIcc 0 1 zero_le_one t)

lemma mean (f : unitInterval → ℝ) :
    (∫ x, f x) = ∫ x in (0:ℝ)..1, extend f x := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  rw [extend,projIcc_of_mem _ x.property]

lemma mean_draw (x : unitInterval) (f : unitInterval → ℝ) :
    (∫ y, f (draw n x y)) = (dyadic n)⁻¹ *
      ∫ t in edge n (index n x)..edge n (index n x+1), extend f t := by
  have he : (fun y => f (draw n x y)) =
      (fun y : unitInterval => extend f (dyadic n * y.val + edge n (index n x))) := by
    funext y
    change _ = extend f (draw n x y).val
    rw [extend,projIcc_of_mem _ (draw n x y).property]
  rw [he,integral_subtype measurableSet_Icc (fun t : ℝ => extend f (dyadic n * t + edge n (index n x))),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_add (extend f) (dyadic_pos n).ne']
  simp only [mul_zero,zero_add,mul_one,edge_step,smul_eq_mul]

lemma mean_on_cell (f : unitInterval → ℝ) (hk : k < 2^n) :
    (fun t => extend (fun x => ∫ y, f (draw n x y)) t) =ᵐ[volume.restrict
      (uIoc (edge n k) (edge n (k+1)))] fun _ =>
      (dyadic n)⁻¹ * ∫ t in edge n k..edge n (k+1), extend f t := by
  have h : ∀ᵐ t : ℝ, t ≠ edge n (k+1) := by
    rw [ae_iff]
    simp
  rw [uIoc_of_le (edge_lt n (Nat.lt_succ_self k)).le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae h] with t ht ht'
  have hi : t ∈ Icc (0:ℝ) 1 := by
    refine ⟨le_trans (mul_nonneg (dyadic_pos n).le (Nat.cast_nonneg k)) ht.1.le,ht.2.trans ?_⟩
    rw [← edge_last n]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (dyadic_pos _).le
  simp only [extend,projIcc_of_mem _ hi,mean_draw]
  rw [index_of_mem (x := ⟨t,hi⟩) hk ⟨ht.1.le,lt_of_le_of_ne ht.2 ht'⟩]

lemma mean_resample (n : ℕ) {f : unitInterval → ℝ} (hf : Continuous f) :
    (∫ x, ∫ y, f (draw n x y)) = ∫ x, f x := by
  have hf' : Continuous (extend f) := hf.comp continuous_projIcc
  let g := extend (fun x => ∫ y, f (draw n x y))
  have hi (k : ℕ) (hk : k < 2^n) : IntervalIntegrable g volume (edge n k) (edge n (k+1)) :=
    continuous_const.intervalIntegrable _ _ |>.congr_ae (mean_on_cell f hk).symm
  rw [mean, mean f,← edge_zero n,← edge_last n,
    ← intervalIntegral.sum_integral_adjacent_intervals hi,
    ← intervalIntegral.sum_integral_adjacent_intervals (f := extend f) (a := edge n)
      (fun k _ => hf'.intervalIntegrable _ _)]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have h := mean_on_cell f (Finset.mem_range.mp hk)
  rw [intervalIntegral.integral_congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mp h), intervalIntegral.integral_const,
    smul_eq_mul,edge_step,add_sub_cancel_right,← mul_assoc,
    mul_inv_cancel₀ (dyadic_pos n).ne',one_mul]

theorem preserving (n : ℕ) : MeasurePreserving (Function.uncurry (draw n)) volume volume := by
  refine ⟨draw_meas n, Measure.ext_of_integral_eq_on_compactlySupported (fun f => ?_)⟩
  have hc : Continuous (fun x => f x) := f.continuous
  rw [integral_map (draw_meas n).aemeasurable hc.aestronglyMeasurable]
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hm := (hc.measurable.comp (draw_meas n)).aestronglyMeasurable
    (μ := (volume : Measure (unitInterval × unitInterval)))
  exact (integral_prod _ (Integrable.of_bound hm C
    (Eventually.of_forall fun _ => hC _ (mem_univ _)))).trans (mean_resample n hc)

end UnitCell

end StrictPolya.Residual
end
end

/-! ## Independent resampling in a fixed two-coordinate plane -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set Box
open StrictPolya.Random (Sample realized law z main₀ u average3)
variable {d m n : ℕ}


def draws (n : ℕ) (x y : Triple) : Triple := fun i => UnitCell.draw n (x i) (y i)

lemma draws_preserving (n : ℕ) : MeasurePreserving (Function.uncurry (draws n)) volume volume := by
  have h := measurePreserving_pi (fun _ : Fin 3 => volume) (fun _ => volume)
    (f := fun _ => Function.uncurry (UnitCell.draw n)) (fun _ => UnitCell.preserving n)
  have hx := h.comp (volume_measurePreserving_arrowProdEquivProdArrow unitInterval unitInterval (Fin 3)).symm
  exact hx

def interiorDraw (p : Draw) := (∀ i, (p.1 i).val < 1) ∧ ∀ i, (p.2 i).val < 1

lemma ae_interiorDraw : ∀ᵐ p : Draw, interiorDraw p := by
  have h : ∀ᵐ x : unitInterval, x.val < 1 := by
    have hn : ∀ᵐ x : unitInterval, x ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hn] with x hx
    exact lt_of_le_of_ne x.property.2 (fun he => hx (Subtype.ext he))
  have h' : ∀ᵐ x : Triple, ∀ i, (x i).val < 1 := by
    apply ae_all_iff.mpr
    exact fun i => (measurePreserving_eval (fun _ : Fin 3 => (volume : Measure unitInterval)) i).quasiMeasurePreserving.ae h
  exact ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Triple))).ae h').and
    (Measure.quasiMeasurePreserving_snd.ae h')

def replace (j : Fin d) (ω : Sample d) (x : Triple) : Sample d :=
  (Function.update ω.1 j x,ω.2)

lemma replace_preserving (j : Fin d) :
    MeasurePreserving (Function.uncurry (replace j)) ((law d).prod volume) (law d) := by
  let μ := Measure.pi (fun _ : Rows.Index d => Random.mainLaw)
  have hi := Random.update_preserving (fun _ => (volume : Measure Triple)) j
  have ha := measurePreserving_prodAssoc (volume : Measure (Random.Triples d)) μ
    (volume : Measure Triple)
  have hb := measurePreserving_prodAssoc (volume : Measure (Random.Triples d))
    (volume : Measure Triple) μ
  exact (hi.prod (MeasurePreserving.id μ)).comp
    (hb.symm.comp (((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp ha))

def refresh (n : ℕ) (j : Fin d) (ω : Sample d) (y : Triple) :=
  replace j ω (draws n (ω.1 j) y)

lemma refresh_preserving (n : ℕ) (j : Fin d) :
    MeasurePreserving (Function.uncurry (refresh n j)) ((law d).prod volume) (law d) := by
  have hr := replace_preserving j
  have hd := draws_preserving n
  have hu := hr.prod (MeasurePreserving.id (volume : Measure Triple))
  have hm : Measurable (Function.uncurry (refresh n j)) := by
    have hc : Measurable (fun p : Sample d × Triple => (p.1.1 j,p.2)) :=
      ((measurable_pi_apply j).comp measurable_fst.fst).prodMk measurable_snd
    have hd' := hd.measurable.comp hc
    have ha : Measurable (fun p : Sample d × Triple => p.1) := measurable_fst
    have he := hr.measurable.comp (ha.prodMk hd')
    exact he
  refine ⟨hm,?_⟩
  rw [← hu.map_eq,Measure.map_map hm hu.measurable]
  have he : Function.uncurry (refresh n j) ∘ Prod.map (Function.uncurry (replace j)) id =
      Function.uncurry (replace j) ∘ Prod.map id (Function.uncurry (draws n)) ∘
        (MeasurableEquiv.prodAssoc : (Sample d × Triple) × Triple ≃ᵐ Sample d × Draw) := by
    funext ⟨⟨ω,x⟩,y⟩
    change refresh n j (replace j ω x) y = replace j ω (draws n x y)
    simp [refresh,replace]
  rw [he]
  exact (hr.comp (((MeasurePreserving.id (law d)).prod hd).comp
    (measurePreserving_prodAssoc (law d) (volume : Measure Triple) (volume : Measure Triple)))).map_eq

namespace Board
variable (I : Board) (hd : 100000000 ≤ d)

def renew (n : ℕ) (ω : Sample d) (p : Draw) :=
  refresh n (I.j hd) (refresh n (I.i hd) ω p.1) p.2

lemma renew_preserving (n : ℕ) :
    MeasurePreserving (Function.uncurry (I.renew hd n)) ((law d).prod volume) (law d) := by
    have hu := (refresh_preserving n (I.i hd)).prod (MeasurePreserving.id (volume : Measure Triple))
    have ha := measurePreserving_prodAssoc (law d) (volume : Measure Triple) (volume : Measure Triple)
    have hv := (refresh_preserving n (I.j hd)).comp (hu.comp ha.symm)
    exact hv

lemma conditioned (n : ℕ) {f : Sample d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ∂law d) = ∫⁻ ω, ∫⁻ p, f (I.renew hd n ω p) ∂volume ∂law d := by
  have h := I.renew_preserving hd n
  rw [← h.lintegral_comp hf]
  exact lintegral_prod _ (hf.comp h.measurable).aemeasurable

end Board

end StrictPolya.Residual
end
end

/-! ## Rounding the six coordinates and matching the moving shift -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set Box
open StrictPolya.Random (Sample realized law z main₀ u average3)
variable {d m n : ℕ}

def half : Triple := fun _ => ⟨1/2,by norm_num⟩

lemma draws_half (n : ℕ) (x : Triple) (j : Fin 3) :
    draws n x half j = UnitCell.mid n (x j) := rfl

lemma draws_stable (hn : m ≤ n) (x y : Triple) (hy : ∀ j, (y j).val < 1) :
    draws m (draws n x y) half = draws m x half := by
  funext j
  apply Subtype.ext
  change dyadic m * (half j).val + UnitCell.edge m
    (UnitCell.index m (UnitCell.draw n (x j) (y j))) =
    dyadic m * (half j).val + UnitCell.edge m (UnitCell.index m (x j))
  rw [UnitCell.stable hn _ (hy j)]

lemma draws_average (n : ℕ) (x y : Triple) :
    average3 (draws n x y) = average3 (draws n x half) + dyadic n * Box.center y := by
  simp only [average3,draws,half,UnitCell.draw,Box.center,Fin.sum_univ_three]
  ring

lemma draws_error (n : ℕ) (x : Triple) :
    |average3 (draws n x half) - average3 x| ≤ dyadic n / 2 := by
  have h (i : Fin 3) := abs_le.mp (UnitCell.error n (x i))
  simp only [average3,Fin.sum_univ_three,draws_half]
  rw [abs_le]
  constructor <;> linarith only [(h 0).1,(h 1).1,(h 2).1,(h 0).2,(h 1).2,(h 2).2]

def roundSample (n : ℕ) (ω : Sample d) : Sample d :=
  (fun j => draws n (ω.1 j) half,ω.2)

def rounded (hd : 100000000 ≤ d) (n : ℕ) (ω : Sample d) :=
  (realized hd (roundSample n ω)).ρ

lemma round_meas (n : ℕ) : Measurable (roundSample (d := d) n) := by
  refine Measurable.prodMk (Measurable.of_eval (fun i => ?_)) measurable_snd
  exact Measurable.of_eval (fun j => (UnitCell.mid_meas n).comp
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)))

lemma rounded_meas (hd : 100000000 ≤ d) (n : ℕ) :
    Measurable (rounded hd n) := (Random.ρ_cont hd).measurable.comp (round_meas n)

lemma rounded_error (hd : 100000000 ≤ d) (n : ℕ) (ω : Sample d) (j : Fin d) :
    |rounded hd n ω j - (realized hd ω).ρ j| ≤ 0.00025 * dyadic n := by
  simp only [rounded,realized,frequencyShift,z,u,WithLp.ofLp_toLp,roundSample]
  split
  · have h := abs_le.mp (draws_error n (ω.1 j))
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2]
  simp only [sub_self,abs_zero]
  exact mul_nonneg (by norm_num) (dyadic_pos _).le

lemma dyadic_limit : Tendsto dyadic atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

lemma rounded_limit (hd : 100000000 ≤ d) (ω : Sample d) (j : Fin d) :
    Tendsto (fun n => rounded hd n ω j) atTop (𝓝 ((realized hd ω).ρ j)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (g := fun n => 0.00025 * dyadic n) (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact rounded_error hd n ω j)
  simpa only [mul_zero] using dyadic_limit.const_mul (0.00025 : ℝ)

end StrictPolya.Residual
end
end

/-! ## Conditional center and invariance of all coarser tests -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set Box
open StrictPolya.Random (Sample realized law z main₀ u average3)
variable {d m n : ℕ}
namespace Board
variable (I : Board) (hd : 100000000 ≤ d)
  (n : ℕ) (ω : Sample d) (p : Draw)


lemma renewed_i : (I.renew hd n ω p).1 (I.i hd) = draws n (ω.1 (I.i hd)) p.1 := by
  simp [renew,refresh,replace,I.ne hd]

lemma renewed_j : (I.renew hd n ω p).1 (I.j hd) = draws n (ω.1 (I.j hd)) p.2 := by
  simp [renew,refresh,replace,(I.ne hd).symm]

lemma renewed_other (j : Fin d) (hi : j ≠ I.i hd) (hj : j ≠ I.j hd) :
    (I.renew hd n ω p).1 j = ω.1 j := by
  simp [renew,refresh,replace,hi,hj]

lemma renewed_main : (I.renew hd n ω p).2 = ω.2 := rfl

lemma coarse (hm : m ≤ n) (hp : interiorDraw p) :
    roundSample m (I.renew hd n ω p) = roundSample m ω := by
  refine Prod.ext ?_ rfl
  funext j
  change draws m ((I.renew hd n ω p).1 j) half = draws m (ω.1 j) half
  by_cases hi : j = I.i hd
  · rw [hi,renewed_i,draws_stable hm _ _ hp.1]
  by_cases hj : j = I.j hd
  · rw [hj,renewed_j,draws_stable hm _ _ hp.2]
  rw [renewed_other _ _ _ _ _ _ hi hj]

lemma rounded_stable (hm : m ≤ n) (hp : interiorDraw p) :
    rounded hd m (I.renew hd n ω p) = rounded hd m ω := by
  rw [rounded,I.coarse hd n ω p hm hp]
  rfl

def originShift := (realized hd (I.renew hd n ω (half,half))).ρ

lemma origin_cap (j : Fin d) : |I.originShift hd n ω j| ≤ shiftCap d j :=
  (realized hd (I.renew hd n ω (half,half))).hρ j

lemma renewed_shift (j : Fin d) : (realized hd (I.renew hd n ω p)).ρ j =
    shiftWidth d j * z ω j + if j.val < 1500 then
      0.0005 * (average3 ((I.renew hd n ω p).1 j) - 1/2) else 0 := rfl

lemma origin_project (ξ : Ambient d) :
    I.project hd (ξ+I.originShift hd n ω) = I.project hd (ξ+rounded hd n ω) := by
  have he (j : Fin d) : rounded hd n ω j =
      shiftWidth d j * z ω j + if j.val < 1500 then
        0.0005 * (average3 (draws n (ω.1 j) half) - 1/2) else 0 := rfl
  simp only [project,originShift,PiLp.add_apply,renewed_shift,renewed_i,renewed_j,he]

lemma origin_moves : I.moves hd n (I.originShift hd n ω)
    (realized hd (I.renew hd n ω p)).ρ p := by
  refine ⟨?_,?_,?_⟩
  · rw [originShift,renewed_shift,renewed_shift,renewed_i,renewed_i,ite_eq_left (I.i_lt hd),
      ite_eq_left (I.i_lt hd),draws_average,span]
    ring
  · rw [originShift,renewed_shift,renewed_shift,renewed_j,renewed_j,ite_eq_left (I.j_lt hd),
      ite_eq_left (I.j_lt hd),draws_average,span]
    ring
  intro j hi hj
  simp only [originShift,renewed_shift,I.renewed_other hd n ω _ j hi hj]

end Board

end StrictPolya.Residual
end
end

/-! ## First maximizing head coordinate for a long displacement -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set Box
open StrictPolya.Random (Sample realized law z main₀ u average3)
variable {d m n : ℕ}


lemma msAll {X : Type*} [MeasurableSpace X] {ι : Sort*} [Countable ι]
    {P : X → ι → Prop} (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∀ i, P x i} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter h

lemma exists_first {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] {P : ι → Prop}
    (h : ∃ i, P i) : ∃ i, P i ∧ ∀ j < i, ¬ P j := by
  obtain ⟨i,hi,hm⟩ := wellFounded_lt.has_min {i | P i} h
  exact ⟨i,hi,fun j hj hp => hm j hp hj⟩

def peak (hd : 100000000 ≤ d) (k : Key) (v : Ambient d) :=
  shortRadius < |v (key hd k)| ∧ ∀ i : Key, |v (key hd i)| ≤ |v (key hd k)|

def firstPeak (hd : 100000000 ≤ d) (k : Key) (v : Ambient d) :=
  peak hd k v ∧ ∀ i < k, ¬ peak hd i v

def long (hd : 100000000 ≤ d) (v : Ambient d) :=
  ∃ k : Key, shortRadius < |v (key hd k)|

lemma peak_exists (hd : 100000000 ≤ d) {v : Ambient d} (hv : long hd v) :
    ∃ k, firstPeak hd k v := by
  apply exists_first
  obtain ⟨i,hi⟩ := hv
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun k => |v (key hd k)|)
    ⟨i,Finset.mem_univ _⟩
  exact ⟨k,hi.trans_le (hk i (Finset.mem_univ _)),fun j => hk j (Finset.mem_univ _)⟩

lemma peak_unique (hd : 100000000 ≤ d) {v : Ambient d} {k k' : Key}
    (h : firstPeak hd k v) (h' : firstPeak hd k' v) : k = k' := by
  rcases lt_trichotomy k k' with hl|he|hg
  · exact (h'.2 k hl h.1).elim
  · exact he
  exact (h.2 k' hg h'.1).elim

lemma peak_meas (hd : 100000000 ≤ d) (k : Key) : MeasurableSet {v | firstPeak hd k v} := by
  have hx (j : Key) : Measurable (fun v : Ambient d => |v (key hd j)|) :=
    (PiLp.continuous_apply 2 _ _).measurable.abs
  have hp (j : Key) : MeasurableSet {v | peak hd j v} :=
    (measurableSet_lt (measurable_const (a := shortRadius)) (hx j)).inter
      (msAll fun i => measurableSet_le (hx i) (hx j))
  exact (hp k).inter (msAll fun i => (MeasurableSet.const (i < k)).imp (hp i).compl)

lemma long_meas (hd : 100000000 ≤ d) : MeasurableSet {v | long hd v} := by
  unfold long
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt (measurable_const (a := shortRadius))
    (PiLp.continuous_apply 2 _ _).measurable.abs


end StrictPolya.Residual
end
end

/-! ## Measurable first success in the ordered determinant tests -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set Box
open StrictPolya.Random (Sample realized law z main₀ u average3)
variable {d m n : ℕ}
lemma msAnd {X : Type*} [MeasurableSpace X] {P Q : X → Prop}
    (h : MeasurableSet {x | P x}) (h' : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x ∧ Q x} := h.inter h'

namespace Board
variable (I : Board) (hd : 100000000 ≤ d)
  (n : ℕ) (ω : Sample d) (p : Draw)


def passes (ξ η : Ambient d) :=
  assigned (ell n) (I.project hd (ξ + rounded hd n ω)) (I.project hd (η + rounded hd n ω))

def award (ξ η : Ambient d) :=
  firstPeak hd I.1 (ξ-η) ∧ I.passes hd n ω ξ η ∧
    (∀ m < n, ∀ j : Partner, ¬ Board.passes (I.1,j) hd m ω ξ η) ∧
    ∀ j < I.2, ¬ Board.passes (I.1,j) hd n ω ξ η

lemma passes_meas : MeasurableSet {z : Sample d × Ambient d × Ambient d |
    I.passes hd n z.1 z.2.1 z.2.2} := by
  have hr : Measurable (fun z : Sample d × Ambient d × Ambient d => rounded hd n z.1) :=
    (rounded_meas hd n).comp measurable_fst
  have hm := (I.project_cont hd).measurable
  have hx := hm.comp (measurable_snd.fst.add hr)
  have hy := hm.comp (measurable_snd.snd.add hr)
  have hc : Continuous radius := by unfold radius; fun_prop
  exact measurableSet_lt ((measurable_const (a := ell n)).mul
      ((hc.measurable.comp hx).add (hc.measurable.comp hy)))
    ((hx.fst.mul hy.snd).sub (hx.snd.mul hy.fst)).abs

lemma award_meas : MeasurableSet {z : Sample d × Ambient d × Ambient d |
    I.award hd n z.1 z.2.1 z.2.2} := by
  have ht : Measurable (fun z : Sample d × Ambient d × Ambient d => z.2.1 - z.2.2) :=
    measurable_snd.fst.sub measurable_snd.snd
  unfold award
  refine msAnd ?_ (msAnd (I.passes_meas hd n) (msAnd ?_ ?_))
  · exact ht (peak_meas hd I.1)
  · exact msAll fun m => (MeasurableSet.const (m < n)).imp (msAll fun j =>
      (Board.passes_meas (I.1,j) hd m).compl)
  exact msAll fun j => (MeasurableSet.const (j < I.2)).imp
    (Board.passes_meas (I.1,j) hd n).compl

lemma passes_stable {ξ η : Ambient d} {m : ℕ} (hm : m ≤ n) (hp : interiorDraw p) (J : Board) :
    J.passes hd m (I.renew hd n ω p) ξ η ↔ J.passes hd m ω ξ η := by
  simp only [passes,I.rounded_stable hd n ω p hm hp]

lemma award_stable (hp : interiorDraw p) (ξ η : Ambient d) :
    I.award hd n (I.renew hd n ω p) ξ η ↔ I.award hd n ω ξ η := by
  unfold award
  refine and_congr_right (fun _ => and_congr (I.passes_stable hd n ω p le_rfl hp I) ?_)
  refine and_congr (forall_congr' fun m => forall_congr' fun hm =>
    forall_congr' fun j => not_congr (I.passes_stable hd n ω p hm.le hp (I.1,j))) ?_
  exact forall_congr' fun j => forall_congr' fun _ => not_congr
    (I.passes_stable hd n ω p le_rfl hp (I.1,j))

variable {I hd n ω} {ξ η : Ambient d}

lemma award_unique {J : Board} {m : ℕ} (h : I.award hd n ω ξ η) (h' : J.award hd m ω ξ η) :
    n = m ∧ I = J := by
  obtain ⟨i,j⟩ := I
  obtain ⟨i',j'⟩ := J
  have hi : i = i' := peak_unique hd h.1 h'.1
  subst i'
  have hn : n = m := le_antisymm
    (le_of_not_gt fun hl => h.2.2.1 m hl j' h'.2.1)
    (le_of_not_gt fun hl => h'.2.2.1 n hl j h.2.1)
  subst m
  have hj : j = j' := le_antisymm
    (le_of_not_gt fun hl => h.2.2.2 j' hl h'.2.1)
    (le_of_not_gt fun hl => h'.2.2.2 j hl h.2.1)
  subst j'
  exact ⟨rfl,rfl⟩

lemma award_of_passes (hk : firstPeak hd I.1 (ξ-η)) (h : I.passes hd n ω ξ η) :
    ∃ m : ℕ, ∃ J : Board, J.award hd m ω ξ η := by
  obtain ⟨m,⟨j,hj⟩,hm⟩ := exists_first
    (P := fun m => ∃ j : Partner, Board.passes (I.1,j) hd m ω ξ η) ⟨n,I.2,h⟩
  obtain ⟨j',h',hj'⟩ := exists_first (P := fun j => Board.passes (I.1,j) hd m ω ξ η) ⟨j,hj⟩
  exact ⟨m,(I.1,j'),hk,h',fun l hl k hh => hm l hl ⟨k,hh⟩,hj'⟩

end Board

end StrictPolya.Residual
end
end
