/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.EarlyBounds
public import StrictPolya.Geometry.FixedGradient
public import StrictPolya.Geometry.FrameTail
public import StrictPolya.Geometry.PairDomination
public import StrictPolya.Rows.FieldBand
import Mathlib.Tactic

/-! # Products of prior-coordinate Gaussian tests under the independent shift law -/

/-! ## An exact transition-window formula for a clipped linear angle -/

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

def window (a u x : ℝ) := ∫ s in Icc (0:ℝ) 1, band a 0.09 (x - s*u)

theorem band_measurable (a w : ℝ) : Measurable (band a w) :=
  measurable_const.indicator measurableSet_Icc

theorem window_measurable (a u : ℝ) : Measurable (window a u) := by
  have h : Measurable (fun p : ℝ × ℝ => band a 0.09 (p.1-p.2*u)) :=
    (band_measurable _ _).comp (measurable_fst.sub (measurable_snd.mul_const _))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem window_nonneg (a u x : ℝ) : 0 ≤ window a u x :=
  integral_nonneg fun _ => band_nonneg _ _ _

theorem band_path_integrable (a u x : ℝ) :
    IntegrableOn (fun s => band a 0.09 (x-s*u)) (Icc 0 1) := by
  refine (integrableOn_const (C := (1:ℝ))).mono' ((band_measurable _ _).comp
    (measurable_const.sub (measurable_id'.mul_const _))).aestronglyMeasurable ?_
  filter_upwards with s
  unfold band indicator
  split <;> simp

theorem window_mass (a u : ℝ) :
    Integrable (window a u) ∧ (∫ x, window a u x) = 0.09 := by
  let f (s x : ℝ) := band a 0.09 (x-s*u)
  have he (s : ℝ) : (∫ x, f s x) = 0.09 := by
    rw [show (∫ x, f s x) = ∫ x, band a 0.09 x from
      integral_sub_right_eq_self (band a 0.09) (s*u)]
    exact band_integral _ (by norm_num)
  have hm : Measurable (Function.uncurry f) :=
    (band_measurable _ _).comp (measurable_snd.sub (measurable_fst.mul_const _))
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Icc 0 1)).prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2
      ⟨ae_of_all _ fun s => (band_integrable _ _).comp_sub_right (s*u),?_⟩
    simp only [Function.uncurry,show ∀ s x, ‖f s x‖ = f s x from
      fun s x => Real.norm_of_nonneg (band_nonneg _ _ _),he]
    exact integrableOn_const
  refine ⟨hi.integral_prod_right,?_⟩
  unfold window
  change (∫ x, ∫ s in Icc 0 1, f s x) = _
  rw [← integral_integral_swap hi]
  simp_rw [he]
  norm_num [setIntegral_const,Real.volume_real_Icc,smul_eq_mul]

theorem window_lower {a u x : ℝ} (h : window a u x ≠ 0) :
    a - |u|/2 ≤ x - u/2 := by
  by_contra! hx
  apply h
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  apply indicator_of_notMem
  intro hh
  have hc : (u-|u|)/2 ≤ s*u := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
      linarith only [mul_nonneg hs.1 hu]
    rw [abs_of_nonpos hu]
    linarith only [mul_le_mul_of_nonpos_right hs.2 hu]
  linarith only [hh.1,hx,hc]

private theorem ramp_primitive (a x : ℝ) :
    ramp (x-a) = turnRate * ∫ y in a..x, band a 0.09 y := by
  rcases le_total a x with h | h
  · rw [intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc]
    unfold band
    rw [setIntegral_indicator measurableSet_Icc,Icc_inter_Icc,sup_idem,
      setIntegral_const,Real.volume_real_Icc,smul_eq_mul,mul_one]
    rcases le_total x (a+0.09) with h' | h'
    · rw [min_eq_left h',max_eq_left (sub_nonneg.mpr h)]
      exact ramp_middle ⟨sub_nonneg.mpr h,by linarith⟩
    rw [min_eq_right h',add_sub_cancel_left,max_eq_left (by norm_num : (0:ℝ)≤0.09),
      ramp_full (by linarith),turnRate_width]
  rw [ramp_zero (sub_nonpos.mpr h),intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc]
  unfold band
  rw [setIntegral_indicator measurableSet_Icc,Icc_inter_Icc,
    max_eq_right h,min_eq_left (by linarith)]
  simp

theorem ramp_difference (a u x : ℝ) :
    ramp (x-a) - ramp (x-u-a) = turnRate * u * window a u x := by
  by_cases hu : u = 0
  · simp [hu]
  rw [ramp_primitive,ramp_primitive,← mul_sub,
    intervalIntegral.integral_interval_sub_left (band_integrable _ _).intervalIntegrable
      (band_integrable _ _).intervalIntegrable]
  rw [window,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [mul_comm _ u]
  rw [intervalIntegral.integral_comp_sub_mul _ hu,smul_eq_mul,mul_one,mul_zero,sub_zero]
  field_simp


end DiagonalPrice

end StrictPolya
end
end

/-! ## Contribution of a signed rotation across its two transition windows -/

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

def transition (j : ℕ) (u x : ℝ) :=
  window (lowerEdge j + 0.000001) u x + window 2.309999 u x

theorem transition_measurable (j : ℕ) (u : ℝ) : Measurable (transition j u) :=
  (window_measurable _ _).add (window_measurable _ _)

theorem transition_bounds (j : ℕ) (u x : ℝ) :
    transition j u x ∈ Icc (0:ℝ) 1 := by
  refine ⟨add_nonneg (window_nonneg _ _ _) (window_nonneg _ _ _),?_⟩
  let a := lowerEdge j + 0.000001
  have ha : a + 0.09 < 2.309999 := by unfold a lowerEdge; split <;> norm_num
  have he (y : ℝ) : band a 0.09 y + band 2.309999 0.09 y ≤ 1 := by
    by_cases hy : y ∈ Icc a (a+0.09)
    · have hz : y ∉ Icc (2.309999:ℝ) (2.309999+0.09) := fun h => (ha.not_ge (h.1.trans hy.2))
      simp [band,hy,hz]
    unfold band
    rw [indicator_of_notMem hy,zero_add]
    unfold indicator
    split <;> norm_num
  unfold transition window
  rw [← integral_add (band_path_integrable _ _ _) (band_path_integrable _ _ _)]
  refine (integral_mono ((band_path_integrable a u x).add
    (band_path_integrable 2.309999 u x)) (integrableOn_const (C := (1:ℝ)))
    (fun _ => he _)).trans ?_
  norm_num [setIntegral_const,Real.volume_real_Icc,smul_eq_mul]

theorem transition_lower {j : ℕ} {u x : ℝ} (h : transition j u x ≠ 0) :
    lowerEdge j + 0.000001 - |u|/2 ≤ x - u/2 := by
  by_cases he : window (lowerEdge j + 0.000001) u x = 0
  · have h' : window 2.309999 u x ≠ 0 := by simpa only [transition,he,zero_add] using h
    refine le_trans ?_ (window_lower h')
    unfold lowerEdge
    split <;> linarith
  exact window_lower he

private theorem angle_min (hk : firstList k = true) (ξ : Ambient d) :
    angle k ξ = min (ramp (signedCoord k ξ - (lowerEdge (axis k) + 0.000001)))
      (π/2 - ramp (signedCoord k ξ - 2.309999)) := by
  change maskTheta (firstList k) (axis k) (signedCoord k ξ) = _
  rw [maskTheta,ite_eq_left hk,mul_min_of_nonneg _ _ (by positivity),← ramp_flip,
    show 0.09 - (signedCoord k ξ - 2.309999) = 2.399999 - signedCoord k ξ by ring,
    sub_add_eq_sub_sub]
  rfl

theorem signed_sub (k : Fin (4*d)) (ξ v : Ambient d) :
    signedCoord k (ξ-v) = signedCoord k ξ - signedCoord k v := by
  rw [signedCoord,PiLp.sub_apply,mul_sub]
  rfl

theorem transition_increment (hk : firstList k = true) (ξ v : Ambient d) :
    increment k ξ (ξ-v) ≤ turnRate^2 * v (axis k)^2 *
      transition (axis k) (signedCoord k v) (signedCoord k ξ) := by
  let x := signedCoord k ξ
  let u := signedCoord k v
  let a := lowerEdge (axis k) + 0.000001
  let D := transition (axis k) u x
  have hr : 0 ≤ turnRate := turnRate_pos.le
  have h : |angle k ξ-angle k (ξ-v)| ≤ turnRate * |u| * D := by
    rw [angle_min hk,angle_min hk,signed_sub]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [ramp_difference,abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg (window_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (window_nonneg _ _ _)) (by positivity)
    rw [sub_sub_sub_cancel_left,abs_sub_comm,ramp_difference,abs_mul,abs_mul,abs_of_nonneg hr,
      abs_of_nonneg (window_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (window_nonneg _ _ _)) (by positivity)
  have hd : D ∈ Icc (0:ℝ) 1 := transition_bounds _ _ _
  have hu : |u| = |v (axis k)| := signed_abs k v
  have hm := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,hu,mul_pow,mul_pow,sq_abs] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (by nlinarith [hd.1,hd.2]) (by positivity))

theorem earlier_axis (hk : firstList k = true) {l : Fin (4*d)} (hl : l < k) :
    axis l ≤ axis k := by
  change (axis l).val ≤ (axis k).val
  rw [axes_per_list _ (firstList_mono hk hl.le),axes_per_list _ hk]
  exact Nat.div_le_div_right hl.le

theorem opposite (hk : firstList k = true) {l : Fin (4*d)} (hl : l < k)
    (he : axis l = axis k) (ξ : Ambient d) : signedCoord l ξ = -signedCoord k ξ := by
  have h := congrArg Fin.val he
  rw [axes_per_list _ (firstList_mono hk hl.le),axes_per_list _ hk] at h
  have hn : l.val < k.val := hl
  rw [signedCoord,signedCoord,he,Rows.sign,Rows.sign,ite_eq_left (by omega : l.val%2 = 0),
    ite_eq_right (by omega : k.val%2 ≠ 0)]
  ring

theorem increment_opposite (hd : 100000000 ≤ d) (hi : head (some k))
    {l : Fin (4*d)} (hl : l < k) (he : axis l = axis k)
    {ξ v : Ambient d} (hx : ξ ∈ support (some k)) (hv : Small v) :
    increment l ξ (ξ-v) = 0 := by
  have hk := head_first hd hi
  have ht := (support_signedCoord k ξ hx).1
  have hu : |signedCoord l v| ≤ 0.017 := by
    rw [signed_abs,he]; exact hv _ (head_axis hd hi)
  have hp : 0.58 ≤ lowerEdge (axis k) := by unfold lowerEdge; split <;> norm_num
  have hz : transition (axis l) (signedCoord l v) (signedCoord l ξ) = 0 := by
    by_contra h
    have h' := transition_lower h
    rw [he,opposite hk hl he ξ] at h'
    linarith only [h',ht,hu,hp,(abs_le.mp hu).1]
  have hm := transition_increment (firstList_mono hk hl.le) ξ v
  rw [hz,mul_zero] at hm
  exact le_antisymm hm (sq_nonneg _)


end DiagonalPrice

end StrictPolya
end
end

/-! ## Pair-density integrals on the current signed axis -/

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

def direct (d j : ℕ) : ℝ := pairWindowLimit (groupWidth j) / widthRatio (shiftWidth d j)
def through (d j : ℕ) : ℝ := pairMassLimit (groupWidth j) / widthRatio (shiftWidth d j)
def varying (j : ℕ) : ℝ := if j < 50 then 0.30 else 0.60

theorem direct_pos (d j : ℕ) : 0 < direct d j := by
  have := shiftWidth_pos d j
  unfold direct pairWindowLimit widthRatio
  split <;> positivity

theorem through_pos (d j : ℕ) : 0 < through d j := by
  have := shiftWidth_pos d j
  unfold through pairMassLimit widthRatio
  split <;> positivity

theorem varying_pos (j : ℕ) : 0 < varying j := by unfold varying; split <;> norm_num

theorem varying_mono : Monotone varying := by
  intro i j hij
  unfold varying
  split_ifs <;> norm_num
  omega

theorem transition_mass (d : ℕ) {j : ℕ} (hj : j < 1500) {u : ℝ} (hu : |u| ≤ 0.017) :
    (∫ x in Icc (lowerEdge j) 2.4, transition j u x *
      pairDensity (shiftWidth d j) (groupWidth j) x) ≤ 0.09 * direct d j := by
  let T := groupWidth j
  let t := shiftWidth d j
  let a := lowerEdge j + 0.000001
  let q := pairAnchor T / widthRatio t
  have h := headData_of_index d hj
  have hq : 0 < q := div_pos (pairAnchor_pos T) h.widthRatio_pos
  let f (x : ℝ) := q * window a u x + (q*0.02) * window 2.309999 u x
  have hi : Integrable f := ((window_mass _ _).1.const_mul _).add
    ((window_mass _ _).1.const_mul _)
  have hp (x : ℝ) : 0 ≤ f x := add_nonneg
    (mul_nonneg hq.le (window_nonneg _ _ _)) (mul_nonneg (by positivity) (window_nonneg _ _ _))
  refine le_trans (b := ∫ x in Icc (lowerEdge j) 2.4, f x) ?_
    ((setIntegral_le_integral hi (ae_of_all _ hp)).trans ?_)
  · refine integral_mono_of_nonneg ?_ hi.integrableOn ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact mul_nonneg (transition_bounds _ _ _).1 (h.pairDensity_nonneg hx.1)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    change transition j u x * pairDensity _ _ x ≤ f x
    rw [transition,mul_comm,mul_add]
    apply add_le_add (mul_le_mul_of_nonneg_right (h.pairDensity_le hx.1) (window_nonneg _ _ _))
    by_cases he : window 2.309999 u x = 0
    · rw [he,mul_zero,mul_zero]
    have hx' : 2.292 ≤ x := by
      linarith only [window_lower he,hu,(abs_le.mp hu).1]
    exact mul_le_mul_of_nonneg_right (h.pairDensity_tail hx') (window_nonneg _ _ _)
  unfold f
  rw [integral_add ((window_mass _ _).1.const_mul _) ((window_mass _ _).1.const_mul _),
    integral_const_mul,integral_const_mul,(window_mass _ _).2,(window_mass _ _).2]
  change q * 0.09 + q * 0.02 * 0.09 ≤ 0.09 * (pairWindowLimit T / widthRatio t)
  have he : pairAnchor T * 1.02 ≤ pairWindowLimit T := by
    unfold pairAnchor pairWindowLimit
    split <;> norm_num
  have ht : 0 < widthRatio t := h.widthRatio_pos
  unfold q
  field_simp
  linarith


end DiagonalPrice

end StrictPolya
end
end

/-! ## Bounded coordinate tests and averaging the Gaussian translation -/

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

/-- A measurable coordinate test taking values in the unit interval. -/
structure Test where
  val : ℝ → ℝ
  meas : Measurable val
  bounds : ∀ x, val x ∈ Icc (0:ℝ) 1

namespace Test
instance : CoeFun Test (fun _ => ℝ → ℝ) := ⟨val⟩

def full : Test := ⟨fun _ => 1,measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩

def own (j : ℕ) (u : ℝ) : Test :=
  ⟨transition j u,transition_measurable _ _,transition_bounds _ _⟩

def prior (j : ℕ) (σ u : ℝ) : Test where
  val x := transition j u (σ*x + u/2)
  meas := (transition_measurable _ _).comp ((measurable_const.mul measurable_id').add_const _)
  bounds _ := transition_bounds _ _ _

def misses (j : ℕ) : Test where
  val := (enlargedMiss j 0.0085).indicator (fun _ => (1:ℝ))
  meas := measurable_const.indicator (measurableSet_enlargedMiss _ _)
  bounds := by intro x; unfold indicator; split <;> simp

variable (F : Test)

theorem nonneg (x : ℝ) : 0 ≤ F x := (F.bounds _).1

theorem le_one (x : ℝ) : F x ≤ 1 := (F.bounds _).2

theorem norm_le (x : ℝ) : ‖F x‖ ≤ 1 := by rw [Real.norm_of_nonneg (F.nonneg x)]; exact F.le_one _

def gauss (a : ℝ) := ∫ x, F x * gaussDensity (x+a)

theorem gauss_meas : Measurable F.gauss := by
  have hm : Measurable (fun p : ℝ × ℝ => F p.2 * gaussDensity (p.2+p.1)) :=
    (F.meas.comp measurable_snd).mul
      (gaussDensity_continuous.measurable.comp (measurable_snd.add measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem gauss_nonneg (a : ℝ) : 0 ≤ F.gauss a :=
  integral_nonneg fun x => mul_nonneg (F.nonneg x) (gaussDensity_pos _).le

theorem gauss_le_one (a : ℝ) : F.gauss a ≤ 1 := by
  refine (integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (F.nonneg x) (gaussDensity_pos _).le) (gaussDensity_integrable.comp_add_right a)
    (ae_of_all _ fun x => mul_le_of_le_one_left (gaussDensity_pos _).le (F.le_one x))).trans_eq ?_
  rw [integral_add_right_eq_self,gaussDensity_integral]

theorem gauss_center (a v : ℝ) :
    (∫ x, F (x-v/2) * gaussDensity (x + (a-v/2))) = F.gauss a := by
  have e (x : ℝ) : x+(a-v/2) = x-v/2+a := by ring
  simp_rw [e]
  exact integral_sub_right_eq_self (fun y => F y * gaussDensity (y+a)) (v/2)

theorem gauss_averaged (t e : ℝ) :
    (∫ b : Random.Main, F.gauss (t*b.val+e) ∂Random.mainLaw) =
      ∫ x, F x * shiftedGauss t e x := by
  let f (z x : ℝ) := F x * gaussSample t e z x
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Icc (-1:ℝ) 1)).prod volume) := by
    have h := gaussSample_integrable t e univ
    rw [Measure.restrict_univ] at h
    exact h.bdd_mul (F.meas.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun p => F.norm_le p.2)
  rw [Random.main_integral (fun b => F.gauss (t*b+e)),integral_shiftLaw]
  have he (z : ℝ) : shiftDensity z • F.gauss (t*z+e) = ∫ x, f z x := by
    rw [gauss,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [f,gaussSample]
    ring
  simp_rw [he]
  rw [integral_integral_swap hi]
  simp only [f,integral_const_mul,shiftedGauss_eq]

theorem misses_value {j : ℕ} {x u : ℝ} (hx : axisMiss j x) (hu : |u| ≤ 0.017) :
    misses j (x-u/2) = 1 := by
  refine indicator_of_mem (s := enlargedMiss j 0.0085) (a := x-u/2) ?_ (fun _ => (1:ℝ))
  intro h
  have h₁ := abs_le.mp (abs_abs_sub_abs_le x (x-u/2))
  rw [sub_sub_cancel,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h₁
  exact hx ⟨by linarith [h.1,h₁.1], by linarith [h.2,h₁.2]⟩

theorem misses_mean (hd : 100000000 ≤ d) (j : ℕ) {e : ℝ} (he : |e| ≤ 0.00025) :
    (∫ b : Random.Main, (misses j).gauss (shiftWidth d j*b.val+e) ∂Random.mainLaw) ≤ 0.8 := by
  rw [gauss_averaged]
  simp only [misses,← indicator_mul_left _ _ (shiftedGauss _ _),one_mul,
    integral_indicator (measurableSet_enlargedMiss _ _),shiftedGauss_setIntegral]
  by_cases hj : j < 50
  · rw [shiftWidth,ite_eq_left hj,enlargedMiss,
      show missEdge j = 0.920002 by norm_num [missEdge,lowerEdge,hj]]
    exact (averaged_miss_le (by norm_num) (by norm_num) he).trans first_miss_half.le
  have ht : |shiftWidth d j| ≤ 0.4504 := by
    rw [abs_of_pos (shiftWidth_pos _ _)]
    exact (shiftWidth_le_cap d j).trans (shiftCap_later hd (not_lt.mp hj))
  exact (averaged_miss_second (not_lt.mp hj) (by norm_num) (by norm_num) ht he).trans
    (by norm_num)

end Test

end DiagonalPrice

end StrictPolya
end
end

/-! ## One-dimensional density costs for a varying earlier axis -/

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

namespace Test

private theorem gaussian_tail {x : ℝ} (hx : 1.85 ≤ x) : gaussDensity x ≤ 0.03 := by
  have he : exp (-x^2) ≤ 0.05 := by
    refine (exp_le_exp.mpr (by nlinarith : -x^2 ≤ -3)).trans ?_
    rw [exp_neg,show (3:ℝ) = (3:ℕ)*1 by norm_num,exp_natCast_mul]
    exact (inv_anti₀ (by norm_num : (0:ℝ) < 2.7182818283^3)
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3)).trans (by norm_num)
  have h₀ : 1/√π ≤ 0.565 := by simpa [gaussDensity] using Early.gaussDensity_le_max 0
  rw [gaussDensity,div_eq_mul_one_div]
  exact (mul_le_mul he h₀ (by positivity) (by norm_num)).trans (by norm_num)

private theorem gaussian_bound {C t e x : ℝ}
    (h : ∀ z ∈ Icc (-1:ℝ) 1, gaussDensity (x+e+t*z) ≤ C) :
    shiftedGauss t e x ≤ C := by
  have he : shiftedGauss t e x = ∫ z, gaussDensity (x+e+t*z) ∂shiftLaw := by
    rw [integral_shiftLaw]
    rfl
  rw [he]
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => (gaussDensity_pos _).le))
    (integrable_const C) ?_).trans_eq ?_
  · filter_upwards [ae_shiftLaw] with z hz
    exact h z hz
  simp

theorem point_bound (d : ℕ) {j : ℕ} (hj : j < 1500) {e : ℝ} (he : |e| ≤ 0.00025) :
    ∃ a b : ℝ, a+b ≤ varying j ∧
      (∀ x, lowerEdge j+0.000001-0.0085 ≤ x → shiftedGauss (shiftWidth d j) e x ≤ a) ∧
      (∀ x, 2.309999-0.0085 ≤ x → shiftedGauss (shiftWidth d j) e x ≤ b) := by
  by_cases h : j < 50
  · refine ⟨_,_,first_density_pair.le.trans ?_,?_,?_⟩
    · norm_num [varying,h]
    · intro x hx
      rw [lowerEdge,ite_eq_left h] at hx
      rw [shiftWidth,ite_eq_left h]
      change avgDensity (x+e) ≤ _
      exact avgDensity_antitone (by norm_num) (by rw [mem_Ici]; linarith [(abs_le.mp he).1])
        (by linarith [(abs_le.mp he).1])
    · intro x hx
      rw [shiftWidth,ite_eq_left h]
      change avgDensity (x+e) ≤ _
      exact avgDensity_antitone (by norm_num) (by rw [mem_Ici]; linarith [(abs_le.mp he).1])
        (by linarith [(abs_le.mp he).1])
  refine ⟨0.565,0.03,by norm_num [varying,h],fun _ _ =>
    gaussian_bound (fun _ _ => Early.gaussDensity_le_max _),?_⟩
  intro x hx
  apply gaussian_bound
  intro z hz
  have ht := headData_of_index d hj
  have hu : shiftWidth d j ≤ 0.45 := by
    simpa only [groupWidth,ite_eq_right h] using ht.le
  exact gaussian_tail (by linarith [(abs_le.mp he).1,mul_le_mul_of_nonneg_left hz.1 ht.pos.le])

private theorem window_charge (d : ℕ) {j : ℕ} (hj : j < 1500) {e u : ℝ}
    (he : |e| ≤ 0.00025) (hu : |u| ≤ 0.017) :
    (∫ x, transition j u (x+u/2) * shiftedGauss (shiftWidth d j) e x) ≤ 0.09 * varying j := by
  obtain ⟨a,b,hab,h₁,h₂⟩ := point_bound d hj he
  have hi (z : ℝ) : Integrable (fun x => window z u (x+u/2)) :=
    (window_mass z u).1.comp_add_right _
  have heq (z : ℝ) : (∫ x, window z u (x+u/2)) = 0.09 := by
    rw [integral_add_right_eq_self,(window_mass _ _).2]
  have hb (x z A : ℝ) (h : ∀ y, z-0.0085 ≤ y → shiftedGauss (shiftWidth d j) e y ≤ A) :
      window z u (x+u/2) * shiftedGauss (shiftWidth d j) e x ≤ window z u (x+u/2)*A := by
    by_cases hx : window z u (x+u/2) = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (h _ (by linarith [window_lower hx])) (window_nonneg _ _ _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg
    (transition_bounds _ _ _).1 (shiftedGauss_nonneg _ _ _))
    (((hi (lowerEdge j+0.000001)).mul_const a).add ((hi 2.309999).mul_const b)) ?_).trans ?_
  · filter_upwards with x
    simp only [transition,add_mul,Pi.add_apply]
    exact add_le_add (hb _ _ _ h₁) (hb _ _ _ h₂)
  simp only [Pi.add_apply]
  rw [integral_add ((hi _).mul_const _) ((hi _).mul_const _),
    integral_mul_const,integral_mul_const,heq,heq,← mul_add]
  exact mul_le_mul_of_nonneg_left hab (by norm_num)

theorem prior_mean (d : ℕ) {j : ℕ} (hj : j < 1500) {σ u e : ℝ} (hσ : |σ| = 1)
    (hu : |u| ≤ 0.017) (he : |e| ≤ 0.00025) :
    (∫ b : Random.Main, (prior j σ u).gauss (shiftWidth d j*b.val+e)
      ∂Random.mainLaw) ≤ 0.09 * varying j := by
  rw [gauss_averaged]
  have he' : |σ*e| ≤ 0.00025 := by rw [abs_mul,hσ,one_mul]; exact he
  refine le_trans (le_of_eq ?_) (window_charge d hj he' hu)
  rw [← integral_sign hσ
    (fun x => transition j u (x+u/2) * shiftedGauss (shiftWidth d j) (σ*e) x)]
  simp only [shiftedGauss_signed _ _ _ hσ]
  rfl

end Test

end DiagonalPrice

end StrictPolya
end
end

/-! ## Prior Product -/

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

open StrictPolya.Random Early
variable {l : Fin (4*d)}

def priorTest (l : Fin (4*d)) (v : Ambient d) (j : Fin d) : Test :=
  if j = axis l then Test.prior j (Rows.sign l) (signedCoord l v) else Test.misses j

def priorBudget (k l : Fin (4*d)) (j : Fin d) : ℝ :=
  if j = axis l then 0.09 * varying (axis k) else 0.8

def priorProduct (k l : Fin (4*d)) (v ρ : Ambient d) :=
  ∏ j ∈ Finset.Iio (axis k), (priorTest l v j).gauss (ρ j)

theorem prior_nonneg (k l : Fin (4*d)) (v ρ : Ambient d) : 0 ≤ priorProduct k l v ρ :=
  Finset.prod_nonneg fun _ _ => Test.gauss_nonneg _ _

theorem prior_le_one (k l : Fin (4*d)) (v ρ : Ambient d) : priorProduct k l v ρ ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => Test.gauss_nonneg _ _) (fun _ _ => Test.gauss_le_one _ _)

theorem prior_measurable (k l : Fin (4*d)) (v : Ambient d) :
    Measurable (priorProduct k l v) :=
  Finset.measurable_prod _ (f := fun (j : Fin d) (ρ : Ambient d) =>
    (priorTest l v j).gauss (ρ j)) fun j _ =>
      (Test.gauss_meas _).comp (coord_lip j).continuous.measurable

theorem prior_integrable (hd : 100000000 ≤ d) (k l : Fin (4*d)) (v : Ambient d) :
    Integrable (fun ω => priorProduct k l v (realized hd ω).ρ) (law d) := by
  refine Integrable.of_bound ((prior_measurable k l v).comp
    (ρ_cont hd).measurable).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (prior_nonneg _ _ _ _)]
  exact prior_le_one _ _ _ _

theorem prior_average (hd : 100000000 ≤ d) (hi : head (some k)) (l : Fin (4*d))
    {v : Ambient d} (hv : Small v) (a : Triples d) :
    (∫ y : Index d → Main, priorProduct k l v (realized hd (a,y)).ρ
      ∂Measure.pi (fun _ => mainLaw)) ≤ ∏ j ∈ Finset.Iio (axis k), priorBudget k l j := by
  let F (j : Fin d) (b : Main) := (priorTest l v j).gauss (shiftWidth d j * b.val + jitter a j)
  change (∫ y : Index d → Main, ∏ j ∈ Finset.Iio (axis k), F j (y (some j))
    ∂Measure.pi (fun _ => mainLaw)) ≤ _
  rw [independent_main _ F]
  refine Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => Test.gauss_nonneg _ _) ?_
  intro j hj
  have hj' : j.val < (axis k).val := show j < axis k from Finset.mem_Iio.mp hj
  have hJ := hj'.trans (head_axis hd hi)
  dsimp only [F,priorTest,priorBudget]
  by_cases he : j = axis l
  · simp only [ite_eq_left he]
    subst j
    have hu : |signedCoord l v| ≤ 0.017 := by rw [signed_abs]; exact hv _ hJ
    exact (Test.prior_mean d hJ (Early.sign_abs l) hu (jitter_le a (axis l))).trans
      (mul_le_mul_of_nonneg_left (varying_mono hj'.le) (by norm_num))
  simp only [ite_eq_right he]
  exact Test.misses_mean hd j (jitter_le a j)

theorem prior_cap (hd : 100000000 ≤ d) (hi : head (some k)) (l : Fin (4*d))
    {v : Ambient d} (hv : Small v) :
    IntegralCap (law d) (fun ω => priorProduct k l v (line hd (some k) ω).ρ)
      (∏ j ∈ Finset.Iio (axis k), priorBudget k l j) := by
  have he : (fun ω => priorProduct k l v (line hd (some k) ω).ρ) =
      (fun ω => priorProduct k l v (realized hd ω).ρ) := by
    funext ω
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_Iio.mp hj).ne
    have hh := realShift_other hd k 0 ω hj'
    rw [realShift,Line.shift,PiLp.add_apply,Line.delta_other _ hj',add_zero] at hh
    rw [hh]
  rw [he]
  have h := prior_integrable hd k l v
  refine ⟨h,ae_of_all _ fun _ => prior_nonneg _ _ _ _,?_⟩
  rw [law] at h ⊢
  rw [integral_prod _ h]
  refine (integral_mono h.integral_prod_left
    (integrable_const _) (prior_average hd hi l hv)).trans_eq ?_
  simp

theorem prior_current (k : Fin (4*d)) :
    (∏ j ∈ Finset.Iio (axis k), priorBudget k k j) = 0.8^(axis k).val := by
  have he : (∏ j ∈ Finset.Iio (axis k), priorBudget k k j) =
      ∏ _j ∈ Finset.Iio (axis k), (0.8:ℝ) :=
    Finset.prod_congr rfl fun _ hj => ite_eq_right (Finset.mem_Iio.mp hj).ne
  rw [he,Finset.prod_const,Fin.card_Iio]

theorem prior_earlier (h : axis l < axis k) :
    (∏ j ∈ Finset.Iio (axis k), priorBudget k l j) =
      0.09 * varying (axis k) * 0.8^((axis k).val-1) := by
  have he : (∏ j ∈ (Finset.Iio (axis k)).erase (axis l), priorBudget k l j) =
      ∏ _j ∈ (Finset.Iio (axis k)).erase (axis l), (0.8:ℝ) :=
    Finset.prod_congr rfl fun _ hj => ite_eq_right (Finset.mem_erase.mp hj).1
  rw [← Finset.mul_prod_erase _ (priorBudget k l) (Finset.mem_Iio.mpr h),he,
    Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_Iio.mpr h),Fin.card_Iio,
    priorBudget,ite_eq_left rfl]


end DiagonalPrice

end StrictPolya
end
end
