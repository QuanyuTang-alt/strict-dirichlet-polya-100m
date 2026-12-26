/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import StrictPolya.Rows.FourierSeparated
public import StrictPolya.Rows.TrigCost
import Mathlib.Tactic

/-! # Separated kernels and bounds for crossing integrals -/

/-! ## The quadratic weight for squared crossing kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real
namespace Laplace

variable {a s : ℝ}

def quadratic (a u : ℝ) := (u+a)^2

theorem quadratic_measurable (a : ℝ) : Measurable (quadratic a) :=
  (linear_measurable a).pow_const 2

theorem quadratic_ge_one (ha : 1 ≤ a) (u : ℝ) (hu : 0 < u) : 1 ≤ quadratic a u :=
  one_le_pow₀ (linear_ge_one ha u hu)

theorem quadratic_pos (ha : 0 < a) (u : ℝ) (hu : 0 < u) : 0 < quadratic a u :=
  sq_pos_of_pos (linear_pos ha u hu)

theorem left_quadratic (ha : 0 < a) (hs : 0 < s) :
    energy (left 1 (quadratic a)) s = 3/8 + a*s/2 + a^2*s^2/4 := by
  let r := 2*s
  have hr : 0 < r := by unfold r; positivity
  have he : ∀ u ∈ Ioi (0:ℝ), left 1 (quadratic a) s u ^ 2 =
      s^4 * (u^3 * exp (-(r*u)) + 2*a*(u^2*exp (-(r*u))) + a^2*(u^1*exp (-(r*u)))) := by
    intro u hu
    rw [left_sq hs hu (quadratic_pos ha u hu)]
    unfold quadratic r
    ring
  have h₀ := integrable_moment 3 hr
  have h₁ := Integrable.const_mul (integrable_moment 2 hr) (2*a)
  have h₂ := Integrable.const_mul (integrable_moment 1 hr) (a^2)
  have h₃ : Integrable (fun u : ℝ => u^3 * exp (-(r*u)) + 2*a*(u^2*exp (-(r*u))))
      (volume.restrict (Ioi 0)) := Integrable.add h₀ h₁
  rw [energy,setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,
    integral_add h₃ h₂,integral_add h₀ h₁,
    integral_const_mul,integral_const_mul,moment _ hr,moment _ hr,moment _ hr]
  unfold r
  norm_num
  field_simp
  ring

theorem separated_quadratic (ha : 1 ≤ a) :
    Separated (fun s t => (crossing 1 s t : ℂ))
      (energy (left 1 (quadratic a))) (energy (right 1 (quadratic a))) := by
  have hp := zero_lt_one.trans_le ha
  refine separated (Or.inr rfl) (quadratic_measurable _) (quadratic_pos hp)
    (left_integrable_of_energy ?_) (right_integrable (quadratic_measurable _)
      (quadratic_ge_one ha) _)
  intro s hs
  rw [left_quadratic hp hs]
  positivity

end Laplace


end StrictPolya.Rows
end
end

/-! ## Exact unit interval costs of the two left factors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set Real
namespace Laplace

theorem left_linear_unit :
    IntegrableOn (energy (left 0 (linear (3/2)))) (Ioc 0 1) ∧
    (∫ s in Ioc (0:ℝ) 1, energy (left 0 (linear (3/2))) s) = 5/8 := by
  have he : ∀ s ∈ Ioc (0:ℝ) 1, energy (left 0 (linear (3/2))) s = 1/4 + (3/4)*s := by
    intro s hs
    rw [left_linear (by norm_num) hs.1]
    ring
  have hc : Continuous (fun s : ℝ => 1/4 + (3/4)*s) := by fun_prop
  refine ⟨hc.integrableOn_Ioc.congr_fun (fun s hs => (he s hs).symm) measurableSet_Ioc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
  norm_num

theorem left_quadratic_unit :
    IntegrableOn (energy (left 1 (quadratic (3/2)))) (Ioc 0 1) ∧
    (∫ s in Ioc (0:ℝ) 1, energy (left 1 (quadratic (3/2))) s) = 15/16 := by
  have he : ∀ s ∈ Ioc (0:ℝ) 1, energy (left 1 (quadratic (3/2))) s =
      3/8 + (3/4)*s + (9/16)*s^2 := by
    intro s hs
    rw [left_quadratic (by norm_num) hs.1]
    ring
  have hc : Continuous (fun s : ℝ => 3/8 + (3/4)*s + (9/16)*s^2) := by fun_prop
  have hi : IntervalIntegrable (fun s : ℝ => 3/8 + (3/4)*s) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hj : IntervalIntegrable (fun s : ℝ => (9/16)*s^2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine ⟨hc.integrableOn_Ioc.congr_fun (fun s hs => (he s hs).symm) measurableSet_Ioc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,
    intervalIntegral.integral_const_mul,integral_pow]
  norm_num

end Laplace

end StrictPolya.Rows
end
end

/-! ## Slicing the Laplace factors on a unit interval -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set Real
namespace Laplace

variable {u : ℝ} {w : ℝ → ℝ}

theorem right_slice_exp (hu : 0 < u) :
    (∫ t in Ioc (0:ℝ) 1, exp (-(2*t*u))) = (1-exp (-(2*u)))/(2*u) := by
  have h : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => exp (-(2*t*u))/(-(2*u)))
      (exp (-(2*x*u))) x := by
    intro x _
    convert ((((hasDerivAt_id' x).const_mul 2).mul_const u).neg.exp).div_const (-(2*u))
      using 1
    simp only [Pi.neg_apply,mul_one]
    field_simp
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_one,mul_zero,zero_mul,neg_zero,exp_zero]
  ring

theorem right_slice (n : ℕ) (hu : 0 < u) (hw : 0 < w u) :
    IntegrableOn (fun t => right n w t u ^ 2) (Ioc 0 1) ∧
    (∫ t in Ioc (0:ℝ) 1, right n w t u ^ 2) =
      (1-exp (-(2*u)))/(2*u) * (u^n / w u) := by
  have he : ∀ t ∈ Ioc (0:ℝ) 1, right n w t u ^ 2 = exp (-(2*t*u)) * (u^n / w u) :=
    fun _ ht => right_sq ht.1 hu hw
  have hc : Continuous (fun t => exp (-(2*t*u)) * (u^n / w u)) := by fun_prop
  refine ⟨hc.integrableOn_Ioc.congr_fun (fun s hs => (he s hs).symm) measurableSet_Ioc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he,integral_mul_const,right_slice_exp hu]

end Laplace

end StrictPolya.Rows
end
end

/-! ## A rational lower bound for the exponential on a half line -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set Real
namespace Laplace

def ratio (u : ℝ) := (3/2) / (u + 3/2)

def poly (y : ℝ) := (-3)*y^3 + (21/2)*y^4 - 9*y^5 + (5/2)*y^6

variable {u : ℝ}

theorem ratio_pos (hu : 0 ≤ u) : 0 < ratio u := by unfold ratio; positivity

theorem ratio_deriv (hu : 0 ≤ u) : HasDerivAt ratio (-(2/3)*(ratio u)^2) u := by
  have hx : u + 3/2 ≠ 0 := by positivity
  have h := (hasDerivAt_const u ((3:ℝ)/2)).div ((hasDerivAt_id' u).add_const (3/2)) hx
  convert h using 1
  · rfl
  unfold ratio
  field_simp
  ring

theorem exp_poly_deriv (hu : 0 ≤ u) :
    HasDerivAt (fun t => exp (2*t)*poly (ratio t))
      (-(exp (2*u)) * ratio u ^ 3 * (ratio u - 1)^2 * (10*ratio u^2 - 15*ratio u + 6)) u := by
  have h := ratio_deriv hu
  have hp := ((((h.pow 3).const_mul (-3)).add ((h.pow 4).const_mul (21/2))).sub
    ((h.pow 5).const_mul 9)).add ((h.pow 6).const_mul (5/2))
  have he := ((hasDerivAt_id' u).const_mul 2).exp
  convert he.mul hp using 1
  · rfl
  norm_num [Pi.pow_apply]
  ring

theorem exp_poly_antitone : AntitoneOn (fun t => exp (2*t)*poly (ratio t)) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x hx => (exp_poly_deriv hx).continuousAt.continuousWithinAt)
    (fun x hx => (exp_poly_deriv (interior_subset hx : x ∈ Ici 0)).differentiableAt.differentiableWithinAt) ?_
  intro u hu
  have h : 0 ≤ u := interior_subset hu
  rw [(exp_poly_deriv h).deriv]
  have hy := ratio_pos h
  have ht : 0 ≤ 10*ratio u^2 - 15*ratio u + 6 := by nlinarith [sq_nonneg (4*ratio u - 3)]
  simp only [neg_mul, neg_nonpos]
  positivity

theorem poly_le_exp (hu : 0 ≤ u) : poly (ratio u) ≤ exp (-(2*u)) := by
  have h := exp_poly_antitone (le_refl (0:ℝ)) hu hu
  have h0 : exp (2*0)*poly (ratio 0) = 1 := by norm_num [ratio,poly]
  dsimp only at h
  rw [h0] at h
  rw [exp_neg,← one_div, le_div_iff₀ (exp_pos _), mul_comm]
  exact h

end Laplace

end StrictPolya.Rows
end
end

/-! ## Explicit integrable majorants for the right factors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

open Set Real
namespace Laplace

def majorant (b : Fin 7 → ℝ) (u : ℝ) := (∑ i, b i * (ratio u)^(i.val+2))/(9/2)

def linearTable : Fin 7 → ℝ := ![1,1,1,4,-13/2,5/2,0]

def squareTable : Fin 7 → ℝ := ![1,0,0,3,-21/2,9,-5/2]

theorem majorant_integrable (b : Fin 7 → ℝ) : IntegrableOn (majorant b) (Ioi 0) := by
  have ha : (0:ℝ) < 3/2 := by norm_num
  exact (integrable_finsetSum _ fun i _ =>
    Integrable.const_mul (cauchy_integrable ha i.val) (b i)).div_const _

theorem majorant_integral (b : Fin 7 → ℝ) :
    (∫ u in Ioi (0:ℝ), majorant b u) = (∑ i, b i * ((3/2)/(↑i.val+1)))/(9/2) := by
  have ha : (0:ℝ) < 3/2 := by norm_num
  unfold majorant ratio
  rw [integral_div,integral_finsetSum _ (fun i _ =>
    Integrable.const_mul (cauchy_integrable ha i.val) (b i))]
  simp_rw [integral_const_mul,cauchy_moment ha]

theorem majorant_linear_integral :
    (∫ u in Ioi (0:ℝ), majorant linearTable u) = 0.65 := by
  rw [majorant_integral]
  norm_num [Fin.sum_univ_succ,linearTable]

theorem majorant_square_integral :
    (∫ u in Ioi (0:ℝ), majorant squareTable u) = 37/140 := by
  rw [majorant_integral]
  norm_num [Fin.sum_univ_succ,squareTable]

variable {u : ℝ}

theorem majorant_linear_poly (hu : 0 < u) :
    (1-poly (ratio u))/(2*u)*(u^0 / (u+3/2)) = majorant linearTable u := by
  unfold majorant poly
  norm_num [Fin.sum_univ_succ,linearTable]
  unfold ratio
  field_simp
  ring

theorem majorant_square_poly (hu : 0 < u) :
    (1-poly (ratio u))/(2*u)*(u^1 / (u+3/2)^2) = majorant squareTable u := by
  unfold majorant poly
  norm_num [Fin.sum_univ_succ,squareTable]
  unfold ratio
  field_simp
  ring

end Laplace

end StrictPolya.Rows
end
end

/-! ## Unit interval estimates for the right factors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set Real
namespace Laplace

variable {w : ℝ → ℝ}

theorem right_unit (n : ℕ) (b : Fin 7 → ℝ) (hm : Measurable w)
    (hw : ∀ u, 0 < u → 0 < w u)
    (he : ∀ u, 0 < u → (1-poly (ratio u))/(2*u)*(u^n/w u) = majorant b u) :
    IntegrableOn (energy (right n w)) (Ioc 0 1) ∧
    (∫ t in Ioc (0:ℝ) 1, energy (right n w) t) ≤
      ∫ u in Ioi (0:ℝ), majorant b u := by
  refine energy_bound measurableSet_Ioc (right_measurable n hm)
    (fun u hu => (right_slice n hu (hw u hu)).1) (majorant_integrable _) ?_
  intro u hu
  rw [(right_slice n hu (hw u hu)).2, ← he u hu]
  have hp := hw u hu
  gcongr
  exact poly_le_exp hu.le

theorem right_linear_unit :
    IntegrableOn (energy (right 0 (linear (3/2)))) (Ioc 0 1) ∧
    (∫ t in Ioc (0:ℝ) 1, energy (right 0 (linear (3/2))) t) ≤ 0.65 := by
  rw [← majorant_linear_integral]
  exact right_unit 0 linearTable (linear_measurable _) (linear_pos (by norm_num))
    (fun _ hu => majorant_linear_poly hu)

theorem right_quadratic_unit :
    IntegrableOn (energy (right 1 (quadratic (3/2)))) (Ioc 0 1) ∧
    (∫ t in Ioc (0:ℝ) 1, energy (right 1 (quadratic (3/2))) t) ≤ 37/140 := by
  rw [← majorant_square_integral]
  exact right_unit 1 squareTable (quadratic_measurable _) (quadratic_pos (by norm_num))
    (fun _ hu => majorant_square_poly hu)

end Laplace

end StrictPolya.Rows
end
end

/-! ## An integrable piecewise envelope on the positive half line -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set Real
namespace Laplace

def envelope (n : ℕ) (a b u : ℝ) :=
  if u ≤ 1 then a*u^n else b*u^(-(3/2):ℝ)

theorem envelope_integral (n : ℕ) (a b : ℝ) :
    IntegrableOn (envelope n a b) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), envelope n a b u) = a/(n+1:ℝ) + 2*b := by
  have hs : ∀ u ∈ Ioc (0:ℝ) 1, envelope n a b u = a*u^n := by
    intro u hu
    rw [envelope, ite_eq_left hu.2]
  have ht : ∀ u ∈ Ioi (1:ℝ), envelope n a b u = b*u^(-(3/2):ℝ) := by
    intro u hu
    rw [envelope, ite_eq_right (not_le.mpr hu)]
  have h₁ : IntegrableOn (envelope n a b) (Ioc 0 1) :=
    Continuous.integrableOn_Ioc (f:=fun u : ℝ => a*u^n) (by fun_prop) |>.congr_fun
      (fun u hu => (hs u hu).symm) measurableSet_Ioc
  have ha : (-(3/2):ℝ) < -1 := by norm_num
  have h₂ : IntegrableOn (envelope n a b) (Ioi 1) :=
    IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_Ioi_rpow_of_lt ha zero_lt_one) b)
      (fun u hu => (ht u hu).symm) measurableSet_Ioi
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ h h' => not_lt.mpr h.2 h'
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union hd measurableSet_Ioi h₁ h₂,
    setIntegral_congr_fun measurableSet_Ioc hs,setIntegral_congr_fun measurableSet_Ioi ht,
    integral_const_mul,integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,
    integral_pow,integral_Ioi_rpow_of_lt ha zero_lt_one]
  refine ⟨h₁.union h₂,?_⟩
  norm_num
  ring

theorem decay_three_halves {u : ℝ} (hu : 0 < u) :
    u^(-(3/2):ℝ) = 1/(u * √u) := by
  rw [rpow_neg hu.le,one_div,sqrt_eq_rpow,
    show (3/2:ℝ) = 1 + 1/2 by norm_num, rpow_add hu, rpow_one]

end Laplace

end StrictPolya.Rows
end
end

/-! ## A two-piece weight for thin crossing rectangles -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set Real
namespace Laplace

def splitWeight (n : ℕ) (a b u : ℝ) := if u ≤ 1 then a else b*u^(n+1)*√u

variable {n : ℕ} {a b u : ℝ}

theorem split_measurable (n : ℕ) (a b : ℝ) :
    Measurable (splitWeight n a b) := by
  unfold splitWeight
  exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)

theorem split_ge_one (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) (u : ℝ) :
    1 ≤ splitWeight n a b u := by
  unfold splitWeight
  split_ifs with hu
  · exact ha
  · have hu' := (not_le.mp hu).le
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hu')) (one_le_sqrt.mpr hu')

theorem split_pos (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) (u : ℝ) :
    0 < splitWeight n a b u := zero_lt_one.trans_le (split_ge_one ha hb n u)

theorem split_le (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) (hu : 0 < u) :
    splitWeight n a b u ≤ a + b*u^(n+2) := by
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  unfold splitWeight
  split_ifs with hu'
  · exact le_add_of_nonneg_right (by positivity)
  · have hs : √u ≤ u := sqrt_le_iff.mpr ⟨hu.le, le_self_pow₀ (not_le.mp hu').le (by decide)⟩
    rw [pow_succ u (n+1),← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans (le_add_of_nonneg_left ha'.le)

theorem split_left_integrable (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) (s : ℝ) :
    IntegrableOn (fun u => left n (splitWeight n a b) s u ^ 2) (Ioi 0) := by
  by_cases hs : 0 < s
  · have hh : Measurable (left n (splitWeight n a b) s) :=
      (left_measurable n (split_measurable _ _ _)).comp (measurable_const.prodMk measurable_id)
    have hp : 0 < 2*s := by positivity
    have hi := (Integrable.add (Integrable.const_mul (integrable_moment n hp) a)
      (Integrable.const_mul (integrable_moment (n+(n+2)) hp) b)).const_mul ((s^(n+1))^2)
    apply Integrable.mono_nonneg hi (hh.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu
    have hu' : 0 < u := hu
    rw [left_sq hs hu' (split_pos ha hb _ _), Pi.add_apply,pow_add u n (n+2)]
    calc
      _ ≤ (s ^ (n+1))^2 * exp (-(2*s*u)) * (u^n * (a+b*u^(n+2))) := by
        gcongr
        exact split_le ha hb n hu'
      _ = _ := by ring
  · simp only [left,hs,ite_false,zero_pow (show 2 ≠ (0:ℕ) by decide)]
    exact integrable_zero _ _ _

theorem separated_split (hn : n = 0 ∨ n = 1) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Separated (fun s t => (crossing n s t : ℂ))
      (energy (left n (splitWeight n a b))) (energy (right n (splitWeight n a b))) :=
  separated hn (split_measurable _ _ _) (fun u _ => split_pos ha hb _ u)
    (split_left_integrable ha hb _)
    (right_integrable (split_measurable _ _ _) (fun u _ => split_ge_one ha hb _ u) _)

end Laplace

end StrictPolya.Rows
end
end

/-! ## A uniform endpoint bound on thin crossing rectangles -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set Real
namespace Laplace

variable {n : ℕ} {a b u : ℝ}

theorem split_right_envelope (a : ℝ) (hb : 1 ≤ b) (n : ℕ) (hu : 0 < u) :
    u^n/splitWeight n a b u = envelope n (1/a) (1/b) u := by
  have hb' := zero_lt_one.trans_le hb
  unfold splitWeight envelope
  split_ifs
  · ring
  · rw [decay_three_halves hu,pow_succ]
    field_simp

theorem split_right (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) (t : ℝ) :
    energy (right n (splitWeight n a b)) t ≤ 1/a / (n+1:ℝ) + 2*(1/b) := by
  by_cases ht : 0 < t
  · have he := envelope_integral n (1/a) (1/b)
    rw [← he.2]
    refine setIntegral_mono_on (right_integrable (split_measurable _ _ _)
      (fun u _ => split_ge_one ha hb _ u) n t) he.1 measurableSet_Ioi ?_
    intro u hu
    have hu' : 0 < u := hu
    have hp := split_pos ha hb n u
    rw [right_sq ht hu' hp,← split_right_envelope a hb _ hu']
    exact mul_le_of_le_one_left (by positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  · rw [right_energy_zero _ _ ht]
    have ha' := zero_lt_one.trans_le ha
    have hb' := zero_lt_one.trans_le hb
    positivity

end Laplace

end StrictPolya.Rows
end
end

/-! ## Uniform and decaying bounds for a truncated moment -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set Real
namespace Laplace

def slice (m : ℕ) (u : ℝ) := ∫ s in Ioc (0:ℝ) 1, s^m * exp (-(2*u*s))

variable {u : ℝ} {w : ℝ → ℝ}

theorem slice_uniform (m : ℕ) (hu : 0 < u) : slice m u ≤ 1/(m+1:ℝ) := by
  calc
    _ ≤ ∫ s in Ioc (0:ℝ) 1, s^m := by
      apply setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop))
        (Continuous.integrableOn_Ioc (by fun_prop)) measurableSet_Ioc
      intro s hs
      have hs' : 0 < s := hs.1
      exact mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    _ = _ := by
      rw [← intervalIntegral.integral_of_le zero_le_one,integral_pow]
      norm_num

theorem slice_decay (m : ℕ) (hu : 0 < u) :
    slice m u ≤ m.factorial/(2*u)^(m+1) := by
  have hp : 0 < 2*u := by positivity
  rw [← moment m hp]
  refine setIntegral_mono_set (integrable_moment m hp) ?_
    (Filter.Eventually.of_forall fun _ h => h.1)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with s hs
  have hs' : 0 < s := hs
  dsimp
  positivity

theorem left_slice (n : ℕ) (hu : 0 < u) (hw : 0 < w u) :
    IntegrableOn (fun s => left n w s u ^ 2) (Ioc 0 1) ∧
    (∫ s in Ioc (0:ℝ) 1, left n w s u ^ 2) =
      slice ((n+1)*2) u * (u^n * w u) := by
  have he : ∀ s ∈ Ioc (0:ℝ) 1, left n w s u ^ 2 =
      s^((n+1)*2) * exp (-(2*u*s)) * (u^n * w u) := by
    intro s hs
    rw [left_sq hs.1 hu hw, pow_mul, mul_right_comm (2:ℝ) u s]
  have hc : Continuous (fun s => s^((n+1)*2) * exp (-(2*u*s)) * (u^n * w u)) := by fun_prop
  refine ⟨hc.integrableOn_Ioc.congr_fun (fun s hs => (he s hs).symm) measurableSet_Ioc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he,integral_mul_const]
  rfl

end Laplace

end StrictPolya.Rows
end
end

/-! ## Averaging the broad side of a thin crossing rectangle -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set Real
namespace Laplace

def firstTerm (n : ℕ) (a : ℝ) := a/(((n+1)*2:ℕ)+1:ℝ)

def secondTerm (n : ℕ) (b : ℝ) :=
  b * ((n+1)*2).factorial / 2^((n+1)*2+1)

variable {n : ℕ} {a b u : ℝ}

theorem split_left_decay (hu : 0 < u) (n : ℕ) (b : ℝ) :
    (((n+1)*2).factorial/(2*u)^((n+1)*2+1)) * (u^n * (b*u^(n+1)*√u)) =
      secondTerm n b * u^(-(3/2):ℝ) := by
  rw [decay_three_halves hu,secondTerm,mul_pow,
    show (n+1)*2+1 = n+(n+1)+2 by omega,pow_add u,pow_add u n (n+1)]
  have hs := Real.sqrt_pos_of_pos hu
  field_simp
  rw [sq_sqrt hu.le,mul_comm]

theorem split_left_envelope (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) (hu : 0 < u) :
    slice ((n+1)*2) u * (u^n * splitWeight n a b u) ≤
      envelope n (firstTerm n a) (secondTerm n b) u := by
  have hp : 0 ≤ u^n * splitWeight n a b u := mul_nonneg
    (pow_nonneg hu.le _) (split_pos ha hb n u).le
  by_cases h : u ≤ 1
  · refine (mul_le_mul_of_nonneg_right (slice_uniform _ hu) hp).trans_eq ?_
    rw [envelope,splitWeight,ite_eq_left h,ite_eq_left h,firstTerm]
    ring
  · refine (mul_le_mul_of_nonneg_right (slice_decay _ hu) hp).trans_eq ?_
    rw [envelope,splitWeight,ite_eq_right h,ite_eq_right h,split_left_decay hu]

theorem split_left (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    IntegrableOn (energy (left n (splitWeight n a b))) (Ioc 0 1) ∧
    (∫ s in Ioc (0:ℝ) 1, energy (left n (splitWeight n a b)) s) ≤
      firstTerm n a / (n+1:ℝ) + 2*secondTerm n b := by
  have he := envelope_integral n (firstTerm n a) (secondTerm n b)
  rw [← he.2]
  refine energy_bound measurableSet_Ioc (left_measurable n (split_measurable _ _ _))
    (fun u hu => (left_slice n hu (split_pos ha hb n u)).1) he.1 ?_
  intro u hu
  rw [(left_slice n hu (split_pos ha hb n u)).2]
  exact split_left_envelope ha hb n hu

end Laplace

end StrictPolya.Rows
end
end

/-! ## Endpoint costs in one-dimensional Lebesgue measure -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set

structure FlatCost (S : Set ℝ) (p : ℝ → ℝ) (a : ℝ) : Prop where
  meas : Measurable p
  nonneg : ∀ x, 0 ≤ p x
  int : IntegrableOn p S
  le : (∫ x in S, p x) ≤ a

namespace FlatCost

variable {S T : Set ℝ} {p q : ℝ → ℝ} {a b c r : ℝ}

theorem mono (h : FlatCost S p a) (hab : a ≤ b) : FlatCost S p b :=
  ⟨h.meas,h.nonneg,h.int,h.le.trans hab⟩

theorem subset (h : FlatCost S p a) (ht : T ⊆ S) : FlatCost T p a :=
  ⟨h.meas,h.nonneg,h.int.mono_set ht,
    (setIntegral_mono_set h.int (Filter.Eventually.of_forall h.nonneg)
      (Filter.Eventually.of_forall fun _ hx => ht hx)).trans h.le⟩

theorem const_mul (h : FlatCost S p a) (hc : 0 ≤ c) :
    FlatCost S (fun x => c*p x) (c*a) := by
  refine ⟨measurable_const.mul h.meas,fun x => mul_nonneg hc (h.nonneg x),
    Integrable.const_mul h.int _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.le hc

theorem const (hr : 0 ≤ r) (hc : 0 ≤ c) :
    FlatCost (Icc 0 r) (fun _ => c) (r*c) := by
  refine ⟨measurable_const,fun _ => hc,continuous_const.integrableOn_Icc,?_⟩
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hr,smul_eq_mul]

theorem rescale (h : FlatCost (Ioc 0 1) p a) (hr : 0 < r) :
    FlatCost (Icc 0 r) (fun s => p (s/r)) (r*a) := by
  refine ⟨h.meas.comp (measurable_id.div_const _),fun s => h.nonneg _,?_,?_⟩
  · have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h.int
    have hj := hi.comp_mul_right (c := r⁻¹)
    simp only [zero_mul, div_inv_eq_mul,one_mul] at hj
    unfold IntegrableOn
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    simp only [div_eq_mul_inv]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hj
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_comp_div p hr.ne',zero_div,div_self hr.ne',
      intervalIntegral.integral_of_le zero_le_one,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h.le hr.le

end FlatCost

end StrictPolya.Rows
end
end

/-! ## Balancing separated factors on rectangles -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set

def RectCost (S T : Set ℝ) (K : ℝ → ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ p q, Separated (fun x y => (K x y : ℂ)) p q ∧ FlatCost S p a ∧ FlatCost T q a

namespace RectCost

variable {S T S' T' : Set ℝ} {K L : ℝ → ℝ → ℝ} {p q : ℝ → ℝ} {a b c : ℝ}

theorem of (h : Separated (fun x y => (K x y : ℂ)) p q) (hp : FlatCost S p a)
    (hq : FlatCost T q b) (ha : 0 < a) (hc : 0 < c) (hle : a*b ≤ c^2) :
    RectCost S T K c := by
  have ht := div_pos hc ha
  refine ⟨_,_,h.balance ht, (hp.const_mul ht.le).mono ?_,
    (hq.const_mul (inv_pos.mpr ht).le).mono ?_⟩
  · rw [div_mul_cancel₀ _ ha.ne']
  · rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ hc,← sq]
    exact hle

theorem flip (h : RectCost S T K a) : RectCost T S (fun x y => K y x) a := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  exact ⟨q,p,h.flip.congr (fun _ _ => Complex.conj_ofReal _),hq,hp⟩

theorem subset (h : RectCost S T K a) (hs : S' ⊆ S) (ht : T' ⊆ T) : RectCost S' T' K a := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  exact ⟨p,q,h,hp.subset hs,hq.subset ht⟩

theorem mono (h : RectCost S T K a) (he : a ≤ b) : RectCost S T K b := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  exact ⟨p,q,h,hp.mono he,hq.mono he⟩

theorem congr (h : RectCost S T K a) (he : ∀ x y, K x y = L x y) : RectCost S T L a := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  exact ⟨p,q,h.congr (fun x y => congrArg Complex.ofReal (he x y)),hp,hq⟩

end RectCost

end StrictPolya.Rows
end
end

/-! ## Translating and reflecting interval costs -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

variable {r p q f g : ℝ → ℝ} {a b c e h m t x : ℝ}
variable {u v : ℝ} {S T : Set ℝ} {K : ℝ → ℝ → ℝ}

theorem FlatCost.shift (h : FlatCost (Icc a b) f c) (hab : a ≤ b) (e : ℝ) :
    FlatCost (Icc (a+e) (b+e)) (fun x => f (x-e)) c := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr h.int
  have hab' := add_le_add_left hab e
  refine ⟨h.meas.comp (measurable_id.sub_const _),fun _ => h.nonneg _,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab').mp (hi.comp_sub_right e),?_⟩
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab',
    intervalIntegral.integral_comp_sub_right f,add_sub_cancel_right,add_sub_cancel_right,
    intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc]
  exact h.le

theorem FlatCost.reflect (h : FlatCost (Icc a b) f c) (hab : a ≤ b) (e : ℝ) :
    FlatCost (Icc (e-b) (e-a)) (fun x => f (e-x)) c := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr h.int
  have hab' := sub_le_sub_left hab e
  refine ⟨h.meas.comp (measurable_const.sub measurable_id),fun _ => h.nonneg _,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab').mp (hi.comp_sub_left e).symm,?_⟩
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab',
    intervalIntegral.integral_comp_sub_left f,sub_sub_cancel,sub_sub_cancel,
    intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc]
  exact h.le

theorem RectCost.shift (h : RectCost (Icc 0 b) T K c) (hb : 0 ≤ b) (e : ℝ) :
    RectCost (Icc e (b+e)) T (fun x y => K (x-e) y) c := by
  obtain ⟨p,q,hh,hp,hq⟩ := h
  have hm : Measurable (fun x : ℝ => x-e) := measurable_id.sub_const _
  exact ⟨_,_,hh.comp hm measurable_id,by simpa only [zero_add] using! hp.shift hb e,hq⟩

theorem RectCost.reflect (h : RectCost (Icc 0 b) T K c) (hb : 0 ≤ b) (e : ℝ) :
    RectCost (Icc (e-b) e) T (fun x y => K (e-x) y) c := by
  obtain ⟨p,q,hh,hp,hq⟩ := h
  have hm : Measurable (fun x : ℝ => e-x) := measurable_const.sub measurable_id
  exact ⟨_,_,hh.comp hm measurable_id,by simpa only [sub_zero] using! hp.reflect hb e,hq⟩

theorem RectCost.one (hab : a < b) (huv : u < v) :
    RectCost (Icc a b) (Icc u v) (fun _ _ => 1) (√((b-a)*(v-u))) := by
  have f {a b : ℝ} (h : a < b) : FlatCost (Icc a b) (fun _ => 1) (b-a) := by
    refine ⟨measurable_const,fun _ => zero_le_one,continuous_const.integrableOn_Icc,?_⟩
    rw [setIntegral_const,volume_real_Icc,max_eq_left (sub_pos.mpr h).le,smul_eq_mul,mul_one]
  have hp := mul_pos (sub_pos.mpr hab) (sub_pos.mpr huv)
  exact of (Separated.one.congr fun _ _ => Complex.ofReal_one.symm)
    (f hab) (f huv) (sub_pos.mpr hab) (sqrt_pos.mpr hp) (sq_sqrt hp.le).ge

end StrictPolya.Rows
end
end

/-! ## Rescaling homogeneous crossing kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set Real
namespace Laplace

variable {n : ℕ} {r z a b c : ℝ} {p q : ℝ → ℝ}

theorem crossing_rescale (hr : 0 < r) (n : ℕ) (s t : ℝ) :
    crossing n (s/r) (t/r) = crossing n s t := by
  unfold crossing
  simp only [div_pos_iff_of_pos_right hr, ← add_div,div_div_div_cancel_right₀ hr.ne']

theorem separated_rescale (h : Separated (fun s t => (crossing n s t : ℂ)) p q) (hr : 0 < r) :
    Separated (fun s t => (crossing n s t : ℂ)) (fun x => p (x/r)) (fun y => q (y/r)) := by
  have hm : Measurable (fun x : ℝ => x/r) := measurable_id.div_const _
  exact (h.comp hm hm).congr (fun _ _ => congrArg Complex.ofReal (crossing_rescale hr _ _ _))

theorem square (h : Separated (fun s t => (crossing n s t : ℂ)) p q)
    (hp : FlatCost (Ioc 0 1) p a) (hq : FlatCost (Ioc 0 1) q b)
    (ha : 0 < a) (hc : 0 < c) (hab : a*b ≤ c^2) (hr : 0 < r) :
    RectCost (Icc 0 r) (Icc 0 r) (crossing n) (c*r) := by
  refine RectCost.of (separated_rescale h hr) (hp.rescale hr) (hq.rescale hr)
    (by positivity) (by positivity) ?_
  nlinarith only [mul_le_mul_of_nonneg_left hab (sq_nonneg r)]

theorem thin (h : Separated (fun s t => (crossing n s t : ℂ)) p q)
    (hp : FlatCost (Ioc 0 1) p a) (hq : ∀ y, q y ≤ b)
    (ha : 0 < a) (hc : 0 < c) (hab : a*b ≤ c^2) (hr : 0 < r) (hz : 0 < z) :
    RectCost (Icc 0 r) (Icc 0 z) (crossing n) (c*√(r*z)) := by
  have hb := (h.right_nonneg 0).trans (hq 0)
  have he := (separated_rescale h hr).mono (fun _ => le_rfl) (fun y => hq (y/r))
  refine RectCost.of he (hp.rescale hr) (FlatCost.const hz.le hb)
    (by positivity) (by positivity) ?_
  rw [mul_pow,sq_sqrt (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hab (mul_pos hr hz).le]

end Laplace

end StrictPolya.Rows
end
end

/-! ## Verified separated costs on broad and thin crossings -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set Real
namespace Laplace

variable {r z : ℝ}

theorem crossing_linear (hr : 0 < r) :
    RectCost (Icc 0 r) (Icc 0 r) (crossing 0) (0.64*r) := by
  have ha : (1:ℝ) ≤ 3/2 := by norm_num
  have hm := linear_measurable (3/2)
  exact square (a:=5/8) (b:=0.65) (separated_linear ha)
    ⟨energy_measurable (left_measurable _ hm), energy_nonneg _,left_linear_unit.1,
      left_linear_unit.2.le⟩
    ⟨energy_measurable (right_measurable _ hm), energy_nonneg _,right_linear_unit.1,
      right_linear_unit.2⟩
    (by norm_num) (by norm_num) (by norm_num) hr

theorem crossing_quadratic (hr : 0 < r) :
    RectCost (Icc 0 r) (Icc 0 r) (crossing 1) (0.50*r) := by
  have ha : (1:ℝ) ≤ 3/2 := by norm_num
  have hm := quadratic_measurable (3/2)
  exact square (a:=15/16) (b:=37/140) (separated_quadratic ha)
    ⟨energy_measurable (left_measurable _ hm), energy_nonneg _,left_quadratic_unit.1,
      left_quadratic_unit.2.le⟩
    ⟨energy_measurable (right_measurable _ hm), energy_nonneg _,right_quadratic_unit.1,
      right_quadratic_unit.2⟩
    (by norm_num) (by norm_num) (by norm_num) hr

theorem crossing_thin_linear (hr : 0 < r) (hz : 0 < z) :
    RectCost (Icc 0 r) (Icc 0 z) (crossing 0) (1.58*√(r*z)) := by
  have ha : (1:ℝ) ≤ 7/4 := by norm_num
  have hb : (1:ℝ) ≤ 2 := by norm_num
  have hm := split_measurable 0 (7/4) 2
  have hl := split_left ha hb 0
  refine thin (separated_split (Or.inl rfl) ha hb)
    ⟨energy_measurable (left_measurable _ hm),energy_nonneg _,hl.1,hl.2⟩
    (split_right ha hb 0) ?_ (by norm_num) ?_ hr hz <;>
    norm_num [firstTerm,secondTerm,Nat.factorial]

theorem crossing_thin_quadratic (hr : 0 < r) (hz : 0 < z) :
    RectCost (Icc 0 r) (Icc 0 z) (crossing 1) (1.96*√(r*z)) := by
  have ha : (1:ℝ) ≤ 9/4 := by norm_num
  have hb : (1:ℝ) ≤ 7/6 := by norm_num
  have hm := split_measurable 1 (9/4) (7/6)
  have hl := split_left ha hb 1
  refine thin (separated_split (Or.inr rfl) ha hb)
    ⟨energy_measurable (left_measurable _ hm),energy_nonneg _,hl.1,hl.2⟩
    (split_right ha hb 1) ?_ (by norm_num) ?_ hr hz <;>
    norm_num [firstTerm,secondTerm,Nat.factorial]

end Laplace

end StrictPolya.Rows
end
end

/-! ## Including the edge of a reversed crossing rectangle -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set

variable {r p q f g : ℝ → ℝ} {a b c e h m t x : ℝ}

theorem RectCost.add {S T : Set ℝ} {F G : ℝ → ℝ → ℝ}
    (hf : RectCost S T F a) (hg : RectCost S T G b) :
    RectCost S T (fun x y => F x y + G x y) (a+b) := by
  have hc {A : Set ℝ} {p q : ℝ → ℝ} (h : FlatCost A p a) (k : FlatCost A q b) :
      FlatCost A (fun x => p x + q x) (a+b) :=
    ⟨h.meas.add k.meas,fun x => add_nonneg (h.nonneg x) (k.nonneg x),h.int.add k.int,
      (integral_add h.int k.int).trans_le (add_le_add h.le k.le)⟩
  obtain ⟨_,_,h,hp,hq⟩ := hf
  obtain ⟨_,_,k,hu,hv⟩ := hg
  exact ⟨_,_,(h.add k).congr (fun _ _ => (Complex.ofReal_add _ _).symm),hc hp hu,hc hq hv⟩

namespace Laplace

def edge (t : ℝ) := if t = 0 then (1:ℝ) else 0

def reverseRatio (s t : ℝ) := crossing 0 t s + edge s

theorem edge_measurable : Measurable edge :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const

theorem edge_flat (a : ℝ) : FlatCost (Icc 0 a) (fun t => edge t ^ 2) 0 := by
  have he : (fun t => edge t ^ 2) =ᵐ[volume.restrict (Icc 0 a)] (fun _ => (0:ℝ)) := by
    filter_upwards [(volume.restrict (Icc 0 a)).ae_ne 0] with t ht
    simp [edge,ht]
  refine ⟨edge_measurable.pow_const 2,fun _ => sq_nonneg _,
    (integrable_zero _ _ _).congr he.symm,?_⟩
  rw [integral_congr_ae he, integral_zero]

theorem crossing_linear_sharp (ha : 0 < a) :
    RectCost (Icc 0 a) (Icc 0 a) (crossing 0) (0.638*a) := by
  have hp : (1:ℝ) ≤ 3/2 := by norm_num
  have hm := linear_measurable (3/2)
  exact square (a:=5/8) (b:=0.65) (separated_linear hp)
    ⟨energy_measurable (left_measurable _ hm),energy_nonneg _,left_linear_unit.1,
      left_linear_unit.2.le⟩
    ⟨energy_measurable (right_measurable _ hm),energy_nonneg _,right_linear_unit.1,
      right_linear_unit.2⟩
    (by norm_num) (by norm_num) (by norm_num) ha

theorem reverse_cost (ha : 0 < a) :
    RectCost (Icc 0 a) (Icc 0 a) reverseRatio (0.64*a) := by
  have ht : RectCost (Icc 0 a) (Icc 0 a) (fun _ t => edge t) (0.002*a) := by
    have hp := FlatCost.const ha.le (show (0:ℝ) ≤ 1 by norm_num)
    have hs := Separated.scalar (show Measurable (fun _ : ℝ => (1:ℝ)) from measurable_const) edge_measurable
    simp only [one_mul,one_pow] at hs
    exact RectCost.of hs hp (edge_flat a) (by positivity) (by positivity)
      (by rw [mul_zero]; exact sq_nonneg _)
  exact (((crossing_linear_sharp ha).add ht).flip).mono (by linarith)

theorem reverse_eq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    reverseRatio s t = t/(s+t) := by
  rcases hs.eq_or_lt with h|h
  · subst s
    simp [reverseRatio,crossing,edge,ht.ne']
  · rw [reverseRatio,crossing,ite_eq_left ⟨ht,h⟩,edge,ite_eq_right h.ne',add_zero,add_comm t]
    norm_num

end Laplace

end StrictPolya.Rows
end
end
