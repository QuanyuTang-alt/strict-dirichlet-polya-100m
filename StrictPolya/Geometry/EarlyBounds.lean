/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.FixedGradient
public import StrictPolya.Random.Continuity
import Mathlib.Tactic

/-! # Expected squared mass, resolvent mass and scalar gradient for each early row -/

/-! ## Bounds for the Gaussian rectangles in terms of the surviving earlier axes -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 330000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

def rowAllowance (out : Bool) : ℝ := if out then 0.44 else 0.11

def collarAllowance : ℝ := 0.565*4*0.000001

def survival (s : Finset (Fin d)) (a : Ambient d) :=
  ∏ i ∈ s, gaussProb (a i) {x | axisMiss i x}

theorem survival_nonneg (s : Finset (Fin d)) (a : Ambient d) :
    0 ≤ survival s a := Finset.prod_nonneg fun _ _ => gaussProb_nonneg _ _

theorem survival_le_one (s : Finset (Fin d)) (a : Ambient d) : survival s a ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => gaussProb_nonneg _ _) fun _ _ => gaussProb_le_one _ _

theorem rowAllowance_nonneg (out : Bool) : 0 ≤ rowAllowance out := by
  cases out <;> norm_num [rowAllowance]

theorem rowAllowance_sum : (∑ out : Bool, rowAllowance out) = 0.55 := by
  norm_num [Fintype.sum_bool,rowAllowance]

theorem rowBand_prob (out : Bool) (j : ℕ) {a : ℝ} (ha : 0.109 ≤ lowerEdge j + a) :
    gaussProb a (rowBand out j) ≤ rowAllowance out := by
  cases out
  · change gaussProb a (Icc (lowerEdge j) (missEdge j) ∪ Icc 2.309998 2.4) ≤ 0.11
    refine (gaussProb_union a measurableSet_Icc measurableSet_Icc).trans ?_
    rw [missEdge]
    refine (add_le_add (gaussProb_interval a (by linarith))
      (gaussProb_interval a (by norm_num))).trans ?_
    linarith
  · change gaussProb a (Icc (lowerEdge j) 2.4) ≤ 0.44
    exact ((gaussProb_mono a Icc_subset_Ici_self).trans (gaussProb_tail ha)).trans (by norm_num)

theorem signed_edge (k : Fin (4*d)) (hd : 100000000 ≤ d) {a : ℝ}
    (ha : |a| ≤ shiftCap d (axis k)) :
    0.109 ≤ lowerEdge (axis k) + Rows.sign k * a := by
  have h : |Rows.sign k*a| ≤ shiftCap d (axis k) := by rw [abs_mul,sign_abs,one_mul];exact ha
  have hl := (abs_le.mp h).1
  by_cases hj : (axis k).val < 50
  · rw [lowerEdge,ite_eq_left hj]
    linarith only [hl,shiftCap_le hd (axis k)]
  · linarith only [hl,shiftCap_later hd (not_lt.mp hj),(lowerEdge_bounds (axis k)).1]

theorem own_prob (hd : 100000000 ≤ d) (k : Fin (4*d)) (out : Bool)
    {a : ℝ} (ha : |a| ≤ shiftCap d (axis k)) :
    gaussProb a (primaryBox k out (axis k)) ≤ rowAllowance out := by
  rw [primaryBox,ite_eq_left rfl,gaussProb_sign _ (sign_abs k) (rowBand_meas _ _)]
  exact rowBand_prob _ _ (signed_edge _ hd ha)

theorem prior_product (k : Fin (4*d)) (out : Bool) (a : Ambient d)
    (s : Finset (Fin d)) (hs : s ⊆ Finset.Iio (axis k)) :
    (∏ i ∈ s, gaussProb (a i) (primaryBox k out i)) = survival s a := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [primaryBox,ite_eq_right (Finset.mem_Iio.mp (hs hi)).ne]

theorem primary_prob (hd : 100000000 ≤ d) (k : Fin (4*d)) (out : Bool)
    (a : Ambient d) (ha : |a (axis k)| ≤ shiftCap d (axis k)) :
    boxProb k a (primaryBox k out) ≤ rowAllowance out * survival (Finset.Iio (axis k)) a := by
  rw [boxProb,Finset.Iic_eq_cons_Iio,Finset.prod_cons,prior_product _ _ _ _ (by exact le_rfl)]
  exact mul_le_mul_of_nonneg_right (own_prob hd k out ha) (survival_nonneg _ _)

theorem current_collar_prob (k : Fin (4*d)) (out : Bool) (a : Ambient d) :
    boxProb k a (collarBox k out (axis k)) ≤
      collarAllowance * survival (Finset.Iio (axis k)) a := by
  rw [boxProb,Finset.Iic_eq_cons_Iio,Finset.prod_cons,collarBox,ite_eq_left rfl]
  apply mul_le_mul (axisCollar_prob _ _ _) _ (Finset.prod_nonneg fun _ _ => gaussProb_nonneg _ _)
    (by norm_num)
  apply le_of_eq
  rw [← prior_product k out a _ (by exact le_rfl)]
  apply Finset.prod_congr rfl
  intro i hi
  rw [collarBox,ite_eq_right (Finset.mem_Iio.mp hi).ne]

theorem earlier_collar_prob (hd : 100000000 ≤ d) (k : Fin (4*d)) (out : Bool)
    (a : Ambient d) (ha : |a (axis k)| ≤ shiftCap d (axis k))
    {i : Fin d} (hi : i ∈ Finset.Iio (axis k)) :
    boxProb k a (collarBox k out i) ≤
      rowAllowance out * (collarAllowance * survival ((Finset.Iio (axis k)).erase i) a) := by
  rw [boxProb,Finset.Iic_eq_cons_Iio,Finset.prod_cons,
    ← Finset.mul_prod_erase _ _ hi,collarBox,ite_eq_right (Finset.mem_Iio.mp hi).ne',
    collarBox,ite_eq_left rfl]
  apply mul_le_mul (own_prob hd k out ha) _
    (mul_nonneg (gaussProb_nonneg _ _) (Finset.prod_nonneg fun _ _ => gaussProb_nonneg _ _))
    (rowAllowance_nonneg _)
  apply mul_le_mul (axisCollar_prob _ _ _) _
    (Finset.prod_nonneg fun _ _ => gaussProb_nonneg _ _) (by norm_num)
  apply le_of_eq
  rw [← prior_product k out a _ (Finset.erase_subset _ _)]
  apply Finset.prod_congr rfl
  intro j hj
  rw [collarBox,ite_eq_right (Finset.ne_of_mem_erase hj)]

end Early

end StrictPolya
end
end

/-! ## Averaging the independent translated Gaussian misses -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

open StrictPolya.Random
theorem gaussProb_meas (s : Set ℝ) : Measurable (fun a => gaussProb a s) := by
  have hm : Continuous (Function.uncurry (fun a x : ℝ => gaussDensity (x+a))) :=
    gaussDensity_continuous.comp (continuous_snd.add continuous_fst)
  exact (hm.stronglyMeasurable.integral_prod_right (ν:=volume.restrict s)).measurable

theorem survival_meas (s : Finset (Fin d)) : Measurable (survival s) := by
  unfold survival
  exact Finset.measurable_prod _ (f:=fun (i : Fin d) (a : Ambient d) =>
    gaussProb (a i) {x | axisMiss i x}) fun i _ =>
      (gaussProb_meas _).comp (coord_lip i).continuous.measurable

theorem survival_integrable (hd : 100000000 ≤ d) (s : Finset (Fin d)) :
    Integrable (fun ω => survival s (realized hd ω).ρ) (law d) := by
  have hm := (survival_meas s).comp (ρ_cont hd).measurable
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards with ω
  rw [Function.comp_apply,Real.norm_of_nonneg (survival_nonneg _ _)]
  exact survival_le_one s _

theorem independent_main (s : Finset (Fin d)) (F : Fin d → Main → ℝ) :
    (∫ y : Index d → Main, ∏ i ∈ s, F i (y (some i))
      ∂Measure.pi (fun _ => mainLaw)) = ∏ i ∈ s, ∫ b, F i b ∂mainLaw := by
  let G (r : Index d) (b : Main) := r.elim 1 (fun i => if i ∈ s then F i b else 1)
  have h₁ (y : Index d → Main) : (∏ i ∈ s, F i (y (some i))) = ∏ r, G r (y r) := by
    rw [Fintype.prod_option]
    simp only [G,Option.elim_none,Option.elim_some,one_mul,Finset.prod_ite_mem,
      Finset.univ_inter]
  have h₂ (i : Fin d) : (∫ b, G (some i) b ∂mainLaw) =
      if i ∈ s then (∫ b, F i b ∂mainLaw) else 1 := by
    by_cases h : i ∈ s <;> simp [G,h]
  simp_rw [h₁]
  rw [integral_fintype_prod_eq_prod G,Fintype.prod_option]
  simp_rw [h₂]
  rw [Finset.prod_ite_mem,Finset.univ_inter]
  simp [G]

def jitter (u : Triples d) (i : Fin d) : ℝ :=
  if i.val < 1500 then 0.0005*(average3 (u i)-1/2) else 0

theorem jitter_le (u : Triples d) (i : Fin d) : |jitter u i| ≤ 0.00025 := by
  obtain ⟨h₁,h₂⟩ := average3_mem (u i)
  rw [abs_le,jitter]
  split <;> constructor <;> linarith

def singleSurvival (u : Triples d) (i : Fin d) (b : Main) :=
  gaussProb (shiftWidth d i*b.val+jitter u i) {x | axisMiss i x}

theorem singleSurvival_mean (hd : 100000000 ≤ d) (u : Triples d) (i : Fin d) :
    (∫ b, singleSurvival u i b ∂mainLaw) ≤ missProb i := by
  let f (x : ℝ) := gaussProb (shiftWidth d i*x+jitter u i) {y | axisMiss i y}
  change (∫ b : Main, f b.val ∂mainLaw) ≤ _
  rw [main_integral f,integral_shiftLaw]
  have hh := averaged_miss_initial hd i (jitter_le u i)
  rw [enlargedMiss_zero] at hh
  exact hh

theorem survival_mean (hd : 100000000 ≤ d) (s : Finset (Fin d)) (u : Triples d) :
    (∫ y : Index d → Main, survival s (realized hd (u,y)).ρ
      ∂Measure.pi (fun _ => mainLaw)) ≤ ∏ i ∈ s, missProb i := by
  change (∫ y : Index d → Main, ∏ i ∈ s, singleSurvival u i (y (some i))
    ∂Measure.pi (fun _ => mainLaw)) ≤ _
  rw [independent_main s (singleSurvival u)]
  exact Finset.prod_le_prod₀
    (fun _ _ => integral_nonneg fun _ => gaussProb_nonneg _ _)
    (fun i _ => singleSurvival_mean hd u i)

theorem survival_cap (hd : 100000000 ≤ d) (s : Finset (Fin d)) :
    IntegralCap (law d) (fun ω => survival s (realized hd ω).ρ)
      (∏ i ∈ s, missProb i) := by
  have hi := survival_integrable hd s
  refine ⟨hi,ae_of_all _ fun _ => survival_nonneg _ _,?_⟩
  rw [law] at hi ⊢
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left
    (integrable_const (∏ i ∈ s, missProb i)) (survival_mean hd s)).trans_eq ?_
  simp

end Early

end StrictPolya
end
end

/-! ## Earlier-axis products and the cost of omitting one miss -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

open StrictPolya.Random

def realShift (hd : 100000000 ≤ d) (k : Fin (4*d)) (θ : ℝ) (ω : Sample d) :=
  (line hd (some k) ω).shift (cos θ)

theorem realShift_cont (hd : 100000000 ≤ d) (k : Fin (4*d)) (θ : ℝ) :
    Continuous (realShift hd k θ) :=
  (line_cont hd (some k)).add continuous_const

theorem realShift_bound (hd : 100000000 ≤ d) (k : Fin (4*d)) (θ : ℝ)
    (ω : Sample d) (i : Fin d) : |realShift hd k θ ω i| ≤ shiftCap d i :=
  (line hd (some k) ω).shift_bound (cos_mem_Icc θ) i

theorem realShift_other (hd : 100000000 ≤ d) (k : Fin (4*d)) (θ : ℝ)
    (ω : Sample d) {i : Fin d} (hi : i ≠ axis k) :
    realShift hd k θ ω i = (realized hd ω).ρ i := by
  rw [realShift,Line.shift,PiLp.add_apply,Line.delta_other _ hi,add_zero]
  change frequencyShift (z (Random.set (some k) ω origin))
    (u (Random.set (some k) ω origin)) i = frequencyShift (z ω) (u ω) i
  simp only [frequencyShift,WithLp.ofLp_toLp,z_other k _ _ hi,u_set]

theorem survival_shifted (hd : 100000000 ≤ d) (k : Fin (4*d)) (θ : ℝ)
    {s : Finset (Fin d)} (hs : s ⊆ Finset.Iio (axis k)) :
    IntegralCap (law d) (fun ω => survival s (realShift hd k θ ω))
      (∏ i ∈ s, missProb i) := by
  have he : (fun ω => survival s (realShift hd k θ ω)) =
      fun ω => survival s (realized hd ω).ρ := by
    funext ω
    apply Finset.prod_congr rfl
    intro i hi
    rw [realShift_other hd k θ ω (Finset.mem_Iio.mp (hs hi)).ne]
  rw [he]
  exact survival_cap hd s

theorem missProb_min (i : ℕ) : 0.70 ≤ missProb i := by
  unfold missProb
  split <;> norm_num

theorem missProb_nonneg (i : ℕ) : 0 ≤ missProb i :=
  le_trans (by norm_num) (missProb_min _)

theorem preMissProb_nonneg (j : ℕ) : 0 ≤ preMissProb j :=
  Finset.prod_nonneg fun _ _ => missProb_nonneg _

theorem preMissProb_eq (j : Fin d) :
    (∏ i ∈ Finset.Iio j, missProb i) = preMissProb j := by
  apply Finset.prod_bij (fun i _ => i.val)
  · exact fun i h => Finset.mem_range.mpr (show i < j from Finset.mem_Iio.mp h)
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    have hh := Finset.mem_range.mp hi
    exact ⟨⟨i,hh.trans j.isLt⟩,Finset.mem_Iio.mpr hh,rfl⟩
  · exact fun _ _ => rfl

theorem preMissProb_omit (j : Fin d) {i : Fin d} (hi : i ∈ Finset.Iio j) :
    (∏ l ∈ (Finset.Iio j).erase i, missProb l) ≤ preMissProb j / 0.70 := by
  rw [le_div_iff₀ (by norm_num),← preMissProb_eq]
  exact (mul_le_mul_of_nonneg_left (missProb_min i)
    (Finset.prod_nonneg (s := (Finset.Iio j).erase i) (f := fun l : Fin d => missProb l) fun l _ => missProb_nonneg l)).trans_eq
      (Finset.prod_erase_mul _ (fun l : Fin d => missProb l) hi)

theorem survival_full (hd : 100000000 ≤ d) (k : Fin (4*d)) (θ : ℝ) :
    IntegralCap (law d) (fun ω => survival (Finset.Iio (axis k)) (realShift hd k θ ω))
      (preMissProb (axis k)) := by
  rw [← preMissProb_eq]
  exact survival_shifted hd k θ (by exact le_rfl)

theorem survival_except (hd : 100000000 ≤ d) (k : Fin (4*d)) (θ : ℝ)
    {i : Fin d} (hi : i ∈ Finset.Iio (axis k)) :
    IntegralCap (law d) (fun ω => survival ((Finset.Iio (axis k)).erase i)
      (realShift hd k θ ω)) (preMissProb (axis k) / 0.70) :=
  (survival_shifted hd k θ (Finset.erase_subset _ _)).mono (preMissProb_omit _ hi)

theorem boxProb_meas (k : Fin (4*d)) (A : Fin d → Set ℝ) :
    Measurable (fun a => boxProb k a A) :=
  Finset.measurable_prod _ (f:=fun (i : Fin d) (a : Ambient d) => gaussProb (a i) (A i))
    (fun i _ => (gaussProb_meas _).comp (coord_lip i).continuous.measurable)

end Early

end StrictPolya
end
end

/-! ## Expected support and collar probabilities after averaging the real shifts -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

open StrictPolya.Random
variable (hd : 100000000 ≤ d) (k : Fin (4*d)) (θ : ℝ) (out : Bool)

def collarBudget (j : ℕ) :=
  collarAllowance * (2*preMissProb j + 0.55*j*(preMissProb j/0.70))

theorem primary_one :
    IntegralCap (law d) (fun ω => boxProb k (realShift hd k θ ω) (primaryBox k out))
      (rowAllowance out * preMissProb (axis k)) := by
  apply ((survival_full hd k θ).const_mul (rowAllowance_nonneg out)).dominate
    ((boxProb_meas k _).comp (realShift_cont hd k θ).measurable).aestronglyMeasurable
    (ae_of_all _ fun _ => boxProb_nonneg _ _ _)
  exact ae_of_all _ fun ω => primary_prob hd k out _ (realShift_bound hd k θ ω _)

theorem primary_expected :
    IntegralCap (law d) (fun ω => ∑ out : Bool,
      boxProb k (realShift hd k θ ω) (primaryBox k out)) (allowance (axis k)) := by
  have hh := IntegralCap.sum Finset.univ (f:=fun out ω =>
    boxProb k (realShift hd k θ ω) (primaryBox k out))
    (b:=fun out => rowAllowance out * preMissProb (axis k))
    (fun out _ => primary_one hd k θ out)
  rw [← Finset.sum_mul,rowAllowance_sum] at hh
  exact hh

theorem current_collar_one :
    IntegralCap (law d)
      (fun ω => boxProb k (realShift hd k θ ω) (collarBox k out (axis k)))
      (collarAllowance * preMissProb (axis k)) := by
  apply ((survival_full hd k θ).const_mul
    (by unfold collarAllowance;positivity : 0 ≤ collarAllowance)).dominate
    ((boxProb_meas k _).comp (realShift_cont hd k θ).measurable).aestronglyMeasurable
    (ae_of_all _ fun _ => boxProb_nonneg _ _ _)
  exact ae_of_all _ fun _ => current_collar_prob _ _ _

theorem prior_collar_one {i : Fin d} (hi : i ∈ Finset.Iio (axis k)) :
    IntegralCap (law d) (fun ω => boxProb k (realShift hd k θ ω) (collarBox k out i))
      (rowAllowance out * (collarAllowance * (preMissProb (axis k)/0.70))) := by
  have hh := (survival_except hd k θ hi).const_mul
    (by unfold collarAllowance;positivity : 0 ≤ collarAllowance)
  apply (hh.const_mul (rowAllowance_nonneg out)).dominate
    ((boxProb_meas k _).comp (realShift_cont hd k θ).measurable).aestronglyMeasurable
    (ae_of_all _ fun _ => boxProb_nonneg _ _ _)
  exact ae_of_all _ fun ω =>
    earlier_collar_prob hd k out _ (realShift_bound hd k θ ω _) hi

def sideBudget (out : Bool) (j : ℕ) := collarAllowance * preMissProb j +
  j * (rowAllowance out * (collarAllowance * (preMissProb j/0.70)))

theorem collar_one :
    IntegralCap (law d) (fun ω => collarProb k (realShift hd k θ ω) out)
      (sideBudget out (axis k)) := by
  have hh := IntegralCap.sum (Finset.Iio (axis k))
    (f:=fun i ω => boxProb k (realShift hd k θ ω) (collarBox k out i))
    (b:=fun _ => rowAllowance out * (collarAllowance * (preMissProb (axis k)/0.70)))
    (fun _ hi => prior_collar_one hd k θ out hi)
  rw [Finset.sum_const,Fin.card_Iio,nsmul_eq_mul] at hh
  simp only [collarProb,Finset.Iic_eq_cons_Iio,Finset.sum_cons]
  exact (current_collar_one hd k θ out).add hh

theorem collar_expected :
    IntegralCap (law d) (fun ω => ∑ out : Bool, collarProb k (realShift hd k θ ω) out)
      (collarBudget (axis k)) := by
  have hh := IntegralCap.sum Finset.univ
    (f:=fun out ω => collarProb k (realShift hd k θ ω) out)
    (b:=fun out => sideBudget out (axis k)) (fun out _ => collar_one hd k θ out)
  apply hh.mono
  rw [Fintype.sum_bool]
  norm_num [sideBudget,rowAllowance,collarBudget]
  exact le_of_eq (by ring)

end Early

end StrictPolya
end
end

/-! ## Numerical constants for the normalized gradient estimate -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

theorem log_dimension_start : log 100000000 ≤ 18.422 := by
  have he : 10 ≤ exp 2.3027 :=
    (exp_bounds_scaled (n:=3) (u:=11) (by norm_num) (by norm_num)
      (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).1
  have ht := (log_le_iff_le_exp (by norm_num : (0:ℝ) < 10)).mpr he
  rw [show (100000000:ℝ) = 10^8 by norm_num,log_pow]
  norm_num
  linarith only [ht]

theorem earlyLength_ratio (hd : 100000000 ≤ d) :
    (earlyLength d : ℝ) ≤ (5528/100000000)*(d:ℝ) := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have h := log_le_sub_one_of_pos (show 0 < (d:ℝ)/100000000 by positivity)
  rw [log_div hp.ne' (by norm_num)] at h
  linarith only [h,log_dimension_start,earlyLength_upper hd,hd']

theorem rotationCost_le (j : ℕ) : rotationCost j ≤ 1220*((j:ℝ)+1) := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hp : π ≤ 3.142 := pi_lt_d20.le.trans (by norm_num)
  rw [div_pow]
  norm_num
  linarith only [pow_le_pow_left₀ pi_pos.le hp 2]

def collarRatio (j : ℕ) := collarAllowance * (2/0.55+(j:ℝ)/0.70)

theorem collarBudget_eq (j : ℕ) : collarBudget j = collarRatio j * allowance j := by
  rw [collarBudget,collarRatio,allowance]
  ring

theorem rate_bound (hd : 100000000 ≤ d) {j : ℕ} (hj : j < earlyLength d) :
    baseRate d j + collarRate j * collarRatio j ≤ d * gradCap j := by
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hj' : (j:ℝ) ≤ (5528/100000000)*(d:ℝ) :=
    (show (j:ℝ) ≤ earlyLength d by exact_mod_cast hj.le).trans (earlyLength_ratio hd)
  rw [baseRate]
  refine (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (rotationCost_le j) (massCap_pos _).le)) le_rfl).trans ?_
  by_cases he : j < 50
  · have he' : (j:ℝ) < 50 := by exact_mod_cast he
    norm_num [gradFactor,radialCap,derivCap,gradCap,massCap,collarRate,collarFactor,
      collarRatio,collarAllowance,he]
    linarith only [hd',he',Nat.cast_nonneg (α:=ℝ) j,
      mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg j)]
  · norm_num [gradFactor,radialCap,derivCap,gradCap,massCap,collarRate,collarFactor,
      collarRatio,collarAllowance,he]
    linarith only [hd',hj']

theorem allowance_nonneg (j : ℕ) : 0 ≤ allowance j :=
  mul_nonneg (by norm_num) (preMissProb_nonneg j)

theorem weighted_rate (hd : 100000000 ≤ d) {j : ℕ} (hj : j < earlyLength d) :
    phaseDensity d * (baseRate d j * allowance j + collarRate j * collarBudget j) ≤
      (d:ℝ) * phaseDensity d * allowance j * gradCap j := by
  rw [collarBudget_eq,← mul_assoc (collarRate _),← add_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (rate_bound hd hj) (allowance_nonneg _))
      (phaseDensity_nonneg d)).trans_eq ?_
  ring

end Early

end StrictPolya
end
end

/-! ## Joint measurability of the expected mass and gradient integrals -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

open StrictPolya.Random Translation
variable {θ : ℝ}

theorem random_lowered_cont (hd : 100000000 ≤ d) (k : Fin (4*d)) (θ : ℝ) :
    Continuous (fun u : Sample d × Ambient d => (line hd (some k) u.1).lowered (cos θ) u.2) := by
  have h₀ (ω : Sample d) : (line hd (some k) ω).centerShift (cos θ) = main₀ ω := by
    change (if some k = none then cos θ else main₀ (Random.set (some k) ω origin)) = _
    simp [main₀_axis]
  have hm := (main₀_cont (d:=d)).comp (@continuous_fst (Sample d) (Ambient d) _ _)
  have hu := (realShift_cont hd k θ).comp (@continuous_fst (Sample d) (Ambient d) _ _)
  have hr := (radialGap_continuous d).comp (continuous_snd.add hu)
  have hc := (centerTaper_continuous d).comp (@continuous_snd (Sample d) (Ambient d) _ _)
  simp only [Line.lowered,h₀]
  exact hr.sub ((continuous_const.mul (continuous_const.add hm)).mul hc)

theorem random_phase_cont (hd : 100000000 ≤ d) (k : Fin (4*d)) (θ : ℝ) :
    Continuous (fun u : Sample d × Ambient d => phase (line hd (some k) u.1) θ u.2) := by
  have hc := (signedCoord_lip k).continuous
  exact continuous_const.mul (((hc.comp continuous_snd).add continuous_const).add
    ((hc.comp (line_cont hd (some k))).comp continuous_fst))

theorem random_safeArg_cont (hd : 100000000 ≤ d) (k : Fin (4*d)) (θ : ℝ) :
    Continuous (fun u : Sample d × Ambient d => safeArg (line hd (some k) u.1) θ u.2) := by
  have hr := random_lowered_cont hd k θ
  have hp := random_phase_cont hd k θ
  have hc := clipUnit_continuous.comp (hp.div_const 0.903)
  exact (Complex.continuous_ofReal.comp (hr.add continuous_const)).sub
    ((Complex.continuous_ofReal.comp (continuous_const.mul hc)).mul continuous_const)

theorem random_scalar_cont (hd : 100000000 ≤ d) (hk : firstList k = true)
    (hθ : θ ∈ Ioo 0 π) (out : Bool) :
    Continuous (Function.uncurry (fun ω => scalar (line hd (some k) ω) out θ)) := by
  have h₁ := random_safeArg_cont hd k θ
  have h₂ : Continuous (fun u : Sample d × Ambient d =>
      continuedProfile (safeArg (line hd (some k) u.1) θ u.2)) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hp := safeArg_mem (line hd (some k) x.1) θ x.2
    exact (hasDerivAt_continuedProfile (ellipse_mixture_ne hp)).continuousAt.comp_of_eq
      (h₁.continuousAt (x:=x)) rfl
  have ha := lip_ofReal (lip_mul (angular_lip hk out) (taper_lip d))
  apply ((ha.continuous.comp continuous_snd).mul h₂).congr
  rintro ⟨ω,ξ⟩
  change ↑(angular k out ξ * taper ξ) * continuedProfile (safeArg (line hd (some k) ω) θ ξ) = _
  rcases (angular_bounds k out ξ).1.eq_or_lt with h|h
  · simp only [Function.uncurry_apply_pair,scalar,← h,zero_mul,Complex.ofReal_zero]
  · rw [safeArg_eq hk hθ _ h]
    rfl

theorem random_rescalar_meas (hd : 100000000 ≤ d) (hk : firstList k = true)
    (hθ : θ ∈ Ioo 0 π) (out : Bool) (z : ℂ) :
    Measurable (Function.uncurry (fun ω => rescalar (line hd (some k) ω) out θ z)) := by
  have hh := (random_scalar_cont hd hk hθ out).measurable
  exact (measurable_const.mul hh).div (measurable_const.mul (measurable_const.sub hh))

theorem random_gradDensity_meas (hd : 100000000 ≤ d) (hk : firstList k = true)
    (hθ : θ ∈ Ioo 0 π) (out : Bool) :
    Measurable (Function.uncurry (fun ω => gradDensity (line hd (some k) ω) out θ)) := by
  have hh := random_scalar_cont hd hk hθ out
  have hm : Measurable (fun u : Sample d × Ambient d =>
      gradMass (scalar (line hd (some k) u.1) out θ) u.2) :=
    Finset.measurable_sum _ (f:=fun i (u : Sample d × Ambient d) =>
      ‖partialD (scalar (line hd (some k) u.1) out θ) i u.2‖^2)
      (fun i _ => (measurable_fderiv_apply_const_with_param ℝ hh (coordinate i)).norm.pow_const 2)
  exact hm.add (measurable_const.mul (hh.measurable.norm.pow_const 2))

end Early

end StrictPolya
end
end

/-! ## Early Bounds -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

open StrictPolya.Random Translation

private theorem integrate_pair {F : Bool → Sample d → Ambient d → ℝ}
    (hm : ∀ out, Measurable (Function.uncurry (F out)))
    {c : Sample d → ℝ} {B : ℝ} (hc : IntegralCap (law d) c B)
    {b : Bool → Sample d → ℝ}
    (h : ∀ out ω, IntegralCap (angularFrequencyMeasure d) (F out ω) (b out ω))
    (hle : ∀ ω, (∑ out, b out ω) ≤ c ω) :
    IntegralCap (law d) (fun ω => ∑ out, ∫ ξ, F out ω ξ ∂angularFrequencyMeasure d) B := by
  have hs : Measurable (fun ω => ∑ out, ∫ ξ, F out ω ξ ∂angularFrequencyMeasure d) :=
    Finset.measurable_sum _ (f:=fun out ω => ∫ ξ, F out ω ξ ∂angularFrequencyMeasure d)
      (fun out _ => ((hm out).stronglyMeasurable.integral_prod_right).measurable)
  apply hc.dominate hs.aestronglyMeasurable
  · exact ae_of_all _ fun ω => Finset.sum_nonneg fun out _ =>
      integral_nonneg_of_ae (h out ω).nonneg
  · exact ae_of_all _ fun ω => (Finset.sum_le_sum fun out _ => (h out ω).le).trans (hle ω)

variable (hd : 100000000 ≤ d) (hk : firstList k = true)
  (hj : (axis k).val < earlyLength d) {θ : ℝ} (hθ : θ ∈ Ioo 0 π)

private theorem integrate_primary {F : Bool → Sample d → Ambient d → ℝ}
    (hm : ∀ out, Measurable (Function.uncurry (F out)))
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ out ω, IntegralCap (angularFrequencyMeasure d) (F out ω)
      (phaseDensity d * boxProb k (realShift hd k θ ω) (primaryBox k out) * C)) :
    IntegralCap (law d) (fun ω => ∑ out, ∫ ξ, F out ω ξ ∂angularFrequencyMeasure d)
      (phaseDensity d * allowance (axis k) * C) := by
  have hc := (primary_expected hd k θ).const_mul
    (mul_nonneg (phaseDensity_nonneg d) hC)
  refine (integrate_pair hm hc h ?_).mono (by exact le_of_eq (by ring))
  intro ω
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact le_of_eq (by ring)

include hk hj hθ in
/-- Squared mass bound with both incoming and outgoing masks at one sign. -/
theorem mass :
    Integrable (fun ω => ∑ out : Bool, ∫ ξ, ‖scalar (line hd (some k) ω) out θ ξ‖^2
      ∂angularFrequencyMeasure d) (law d) ∧
    (∫ ω, ∑ out : Bool, ∫ ξ, ‖scalar (line hd (some k) ω) out θ ξ‖^2
      ∂angularFrequencyMeasure d ∂law d) ≤
        phaseDensity d * allowance (axis k) * massCap (axis k) := by
  have h := integrate_primary hd (k:=k) (θ:=θ)
    (F:=fun out ω ξ => ‖scalar (line hd (some k) ω) out θ ξ‖^2)
    (fun out => (random_scalar_cont hd hk hθ out).measurable.norm.pow_const 2)
    (massCap_pos (axis k)).le (fun out ω => fixed_mass hk hj hθ (line hd (some k) ω) out)
  exact ⟨h.integrable,h.le⟩

include hk hj hθ in
/-- Squared mass of the scalar resolvent difference. -/
theorem resolvent_mass {z : ℂ} (hzr : 0.9988 ≤ z.re) (hzi : 0 ≤ z.im) :
    Integrable (fun ω => ∑ out : Bool, ∫ ξ, ‖rescalar (line hd (some k) ω) out θ z ξ‖^2
      ∂angularFrequencyMeasure d) (law d) ∧
    (∫ ω, ∑ out : Bool, ∫ ξ, ‖rescalar (line hd (some k) ω) out θ z ξ‖^2
      ∂angularFrequencyMeasure d ∂law d) ≤
        phaseDensity d * allowance (axis k) * (23*gap k θ^3) := by
  have hp := gap_pos hd k hθ
  have h := integrate_primary hd (k:=k) (θ:=θ)
    (F:=fun out ω ξ => ‖rescalar (line hd (some k) ω) out θ z ξ‖^2)
    (fun out => (random_rescalar_meas hd hk hθ out z).norm.pow_const 2)
    (by positivity : 0 ≤ 23*gap k θ^3)
    (fun out ω => fixed_resolvent_mass hk hj hθ (line hd (some k) ω) out hzr hzi)
  exact ⟨h.integrable,h.le⟩

include hk hj hθ in
/-- Gradient estimate including the cost of the rotation. -/
theorem grad :
    Integrable (fun ω => ∑ out : Bool, ∫ ξ, gradDensity (line hd (some k) ω) out θ ξ
      ∂angularFrequencyMeasure d) (law d) ∧
    (∫ ω, ∑ out : Bool, ∫ ξ, gradDensity (line hd (some k) ω) out θ ξ
      ∂angularFrequencyMeasure d ∂law d) ≤
        (d:ℝ) * phaseDensity d * allowance (axis k) * gradCap (axis k) := by
  have hc := (((primary_expected hd k θ).const_mul (baseRate_nonneg d (axis k))).add
    ((collar_expected hd k θ).const_mul (collarRate_nonneg (axis k)))).const_mul
      (phaseDensity_nonneg d)
  have h := integrate_pair (F:=fun out ω => gradDensity (line hd (some k) ω) out θ)
    (random_gradDensity_meas hd hk hθ) hc
    (b:=fun out ω => phaseDensity d *
      (baseRate d (axis k) * boxProb k (realShift hd k θ ω) (primaryBox k out) +
        collarRate (axis k) * collarProb k (realShift hd k θ ω) out))
    (fun out ω => fixed_grad hk hj hθ (line hd (some k) ω) out) (by
      intro ω
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum])
  exact ⟨h.integrable,h.le.trans (weighted_rate hd hj)⟩

end Early

end StrictPolya
end
end
