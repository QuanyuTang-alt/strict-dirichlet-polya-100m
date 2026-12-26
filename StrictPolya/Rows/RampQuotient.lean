/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.CutPrice
public import StrictPolya.Rows.FourierSeparated
public import StrictPolya.Rows.SampleLaw
public import StrictPolya.Rows.TrigCost
public import StrictPolya.Rows.Unitary
import Mathlib.Tactic

/-! # Signed coordinate divided differences of all mask angles -/

/-! ## Separated divided differences of the positive part -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real Laplace

variable {a x y : ℝ}

def hinge (a x : ℝ) := max (x-a) 0

def hingeQuotient (a x y : ℝ) :=
  (if a ≤ x ∧ a ≤ y then (1:ℝ) else 0) +
    (crossing 0 (x-a) (a-y) + crossing 0 (y-a) (a-x))

def hingeEnergy (a x : ℝ) := 4.5 * 1 + 0.125 * x^2 + spike (a-x)

theorem hingeQuotient_comm (a x y : ℝ) : hingeQuotient a x y = hingeQuotient a y x := by
  unfold hingeQuotient
  rw [add_comm (crossing _ _ _)]
  simp only [and_comm]

theorem hingeQuotient_ordered (a : ℝ) (h : y ≤ x) :
    hinge a x - hinge a y = (x-y)*hingeQuotient a x y := by
  unfold hinge hingeQuotient crossing
  by_cases hy : a ≤ y
  · have hx := hy.trans h
    rw [max_eq_left (sub_nonneg.mpr hx),max_eq_left (sub_nonneg.mpr hy),
      ite_eq_left ⟨hx,hy⟩,ite_eq_right (not_and_of_not_right _ (not_lt.mpr (sub_nonpos.mpr hy))),
      ite_eq_right (not_and_of_not_right _ (not_lt.mpr (sub_nonpos.mpr hx)))]
    ring
  have hy' := lt_of_not_ge hy
  rw [max_eq_right (sub_nonpos.mpr hy'.le),ite_eq_right (not_and_of_not_right _ hy),
    ite_eq_right (not_and_of_not_left _ (not_lt.mpr (sub_nonpos.mpr hy'.le)))]
  rcases lt_or_ge a x with hx|hx
  · rw [max_eq_left (sub_nonneg.mpr hx.le),ite_eq_left
      ⟨sub_pos.mpr hx,sub_pos.mpr hy'⟩,show x-a+(a-y) = x-y by ring,zero_add,add_zero,
      pow_one,sub_zero,mul_div_cancel₀ _ (sub_pos.mpr (hy'.trans hx)).ne']
  · rw [max_eq_right (sub_nonpos.mpr hx),ite_eq_right
      (not_and_of_not_left _ (not_lt.mpr (sub_nonpos.mpr hx)))]
    ring

theorem hinge_difference (a x y : ℝ) :
    hinge a x - hinge a y = (x-y)*hingeQuotient a x y := by
  rcases le_total y x with h|h
  · exact hingeQuotient_ordered a h
  · rw [hingeQuotient_comm]
    linarith only [hingeQuotient_ordered a h]

theorem hingeEnergy_le (ha : |a| ≤ 2.4) (x : ℝ) :
    1 + (energy (left 0 (linear 1)) (x-a) + energy (right 0 (linear 1)) (a-x)) ≤
      hingeEnergy a x := by
  have hl : energy (left 0 (linear 1)) (x-a) ≤ 2.5 + 0.125*x^2 := by
    by_cases hx : 0 < x-a
    · rw [left_linear zero_lt_one hx]
      nlinarith only [sq_nonneg (x-2),(abs_le.mp ha).1]
    · rw [left_energy_zero _ _ hx]
      positivity
  unfold hingeEnergy
  linarith only [hl,right_linear_bound (a-x)]

theorem hinge_separated (ha : |a| ≤ 2.4) :
    Separated (fun x y => (hingeQuotient a x y : ℂ)) (hingeEnergy a) (hingeEnergy a) := by
  let c := fun x y : ℝ => if a ≤ x ∧ a ≤ y then (1:ℂ) else 0
  have hc : Separated c (fun _ => 1) (fun _ => 1) := by
    have h := (Separated.one (X := ℝ) (Y := ℝ)).restrict
      (measurableSet_Ici (a := a)) (measurableSet_Ici (a := a))
    exact h.mono (fun x => by simp [indicator]; split <;> norm_num)
      (fun x => by simp [indicator]; split <;> norm_num)
  let l := fun x : ℝ => x-a
  let r := fun x : ℝ => a-x
  have hl : Measurable l := measurable_id.sub_const _
  have hr : Measurable r := measurable_const.sub measurable_id
  have h := (separated_linear (a := 1) le_rfl).comp hl hr
  apply ((hc.add (h.add h.flip)).mono (hingeEnergy_le ha) (fun x => by
    change 1 + (energy (right 0 (linear 1)) (a-x) + energy (left 0 (linear 1)) (x-a))
      ≤ hingeEnergy a x
    rw [add_comm (energy _ _)]
    exact hingeEnergy_le ha x)).congr
  intro x y
  simp only [c,l,r,hingeQuotient,Complex.conj_ofReal,Complex.ofReal_add,
    apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]


end StrictPolya.Rows
end
end

/-! ## Integrated divided difference at a signed coordinate -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set Multipliers Laplace

variable {d n : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)}
    {j : Fin (4*d)} {Z T : Set (Ambient d)} {A B a : ℝ}

theorem RowBound.signed_density (h : RowBound hd i Z n A) (hj : (axis j).val < n)
    {f : ℝ → ℝ} (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (hi : Integrable f) :
    Mass hd i (Z.indicator fun ξ => f (signedCoord j ξ)) (3*A * ∫ x, f x) := by
  unfold signedCoord
  rcases (abs_eq zero_le_one).mp (sign_abs j) with hs|hs
  · simp_rw [hs,one_mul]
    exact h.density _ hj _ hm hn hi
  · simp_rw [hs,neg_one_mul]
    have hf := h.density _ hj (fun x => f (-x)) (hm.comp measurable_id.neg)
      (fun _ => hn _) hi.comp_neg
    rwa [integral_neg_eq_self] at hf

theorem RowBound.hinge_energy (h : RowBound hd i Z n A) (hj : (axis j).val < n)
    (a : ℝ) :
    Mass hd i (Z.indicator fun ξ => hingeEnergy a (signedCoord j ξ)) (7*A) := by
  have hs := h.signed_density hj (f := fun x => spike (a-x))
    (spike_measurable.comp (measurable_const.sub measurable_id)) (fun _ => spike_nonneg _)
    (spike_integrable.comp_sub_left a)
  rw [integral_sub_left_eq_self] at hs
  simp_rw [hingeEnergy,signedCoord_sq,indicator_add,funext (indicator_const_mul Z _ _)]
  exact (((h.one.scale (by norm_num : (0:ℝ) ≤ 4.5)).add
    ((h.second _ hj).scale (by norm_num : (0:ℝ) ≤ 0.125))).add hs).mono
      (by linarith only [mul_le_mul_of_nonneg_left spike_integral h.pos.le,h.pos])

theorem Separated.shared_cost {K : Kernel d} {p q : Ambient d → ℝ}
    (h : Separated K p q) (hp : Mass hd i p (a*A^2)) (hq : Mass hd l q (a*B^2))
    (hA : 0 < A) (hB : 0 < B) : SeparatedBound hd i l K (a*A*B) := by
  have ht := div_pos hB hA
  exact ⟨_,_,h.balance ht,(hp.scale ht.le).mono (le_of_eq (by field_simp)),
    (hq.scale (inv_nonneg.mpr ht.le)).mono (le_of_eq (by field_simp))⟩

theorem hinge_bound {m : ℕ} (hi : RowBound hd i Z n (A^2)) (hl : RowBound hd l T m (B^2))
    (hA : 0 < A) (hB : 0 < B) (hji : (axis j).val < n) (hjl : (axis j).val < m)
    (ha : |a| ≤ 2.4) :
    SeparatedBound hd i l (restrictKernel Z T
      (fun ξ η => (hingeQuotient a (signedCoord j ξ) (signedCoord j η) : ℂ))) (7*A*B) :=
  (((hinge_separated ha).comp (signed_cont j).measurable (signed_cont j).measurable).restrict
    hi.meas hl.meas).shared_cost (hi.hinge_energy hji a) (hl.hinge_energy hjl a) hA hB


end StrictPolya.Rows
end
end

/-! ## Linear operations on restricted separated bounds -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)} {K L : Kernel d}
    {a b c : ℝ} {Z T : Set (Ambient d)}

theorem SeparatedBound.scale (h : SeparatedBound hd i l K b) (ha : 0 ≤ a) :
    SeparatedBound hd i l (fun ξ η => (a : ℂ)*K ξ η) (a*b) := by
  obtain ⟨p,q,hh,hp,hq⟩ := h
  have hw := hh.weighted (a := fun _ => √a) (b := fun _ => √a) measurable_const measurable_const
  simp only [mul_self_sqrt ha,sq_sqrt ha] at hw
  exact ⟨_,_,hw,hp.scale ha,hq.scale ha⟩

theorem SeparatedBound.on_sub (h : SeparatedBound hd i l (restrictKernel Z T K) b)
    (g : SeparatedBound hd i l (restrictKernel Z T L) c) :
    SeparatedBound hd i l (restrictKernel Z T (fun ξ η => K ξ η - L ξ η)) (b+c) := by
  refine (h.sub g).congr ?_
  intro ξ η
  unfold restrictKernel
  split <;> simp

theorem SeparatedBound.on_mul (h : SeparatedBound hd i l (restrictKernel Z T K) b)
    (g : Separated L (fun _ => 1) (fun _ => 1)) :
    SeparatedBound hd i l (restrictKernel Z T (fun ξ η => K ξ η * L ξ η)) b := by
  refine (h.mul_unit g).congr ?_
  intro ξ η
  unfold restrictKernel
  split <;> simp

theorem SeparatedBound.on_scale (h : SeparatedBound hd i l (restrictKernel Z T K) b)
    (ha : 0 ≤ a) :
    SeparatedBound hd i l (restrictKernel Z T (fun ξ η => (a:ℂ) * K ξ η)) (a*b) := by
  refine (h.scale ha).congr ?_
  intro ξ η
  unfold restrictKernel
  split <;> simp

theorem SeparatedBound.on_zero :
    SeparatedBound hd i l (restrictKernel Z T (fun _ _ => 0)) 0 := by
  exact SeparatedBound.zero.congr (fun _ _ => by simp [restrictKernel])

theorem SeparatedBound.on_congr (h : SeparatedBound hd i l (restrictKernel Z T K) b)
    (he : ∀ ξ ∈ Z, ∀ η ∈ T, K ξ η = L ξ η) :
    SeparatedBound hd i l (restrictKernel Z T L) b := by
  refine h.congr ?_
  intro ξ η
  unfold restrictKernel
  split
  next h => exact he ξ h.1 η h.2
  · rfl

theorem Separated.unit_scalar {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {a : X → ℝ} {b : Y → ℝ} (ha : Measurable a) (hb : Measurable b)
    (h₁ : ∀ x, |a x| ≤ 1) (h₂ : ∀ y, |b y| ≤ 1) :
    Separated (fun x y => ((a x * b y:ℝ):ℂ)) (fun _ => 1) (fun _ => 1) :=
  (Separated.scalar ha hb).mono (fun x => by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h₁ x) 2)
    (fun y => by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h₂ y) 2)


end StrictPolya.Rows
end
end

/-! ## Ramp Quotient -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real Multipliers

variable {d n m : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)}
    {j : Fin (4*d)} {Z T : Set (Ambient d)} {A B a : ℝ}

theorem ramp_hinge (a x : ℝ) :
    ramp (x-a) = turnRate * (hinge a x - hinge (a+0.09) x) := by
  unfold hinge
  rcases le_total (x-a) 0 with h|h
  · rw [ramp_zero h,max_eq_right h,max_eq_right (by linarith only [h]),sub_zero,mul_zero]
  rw [max_eq_left h]
  rcases le_total (x-a) 0.09 with h'|h'
  · rw [ramp_middle ⟨h,h'⟩,max_eq_right (by linarith only [h']),sub_zero]
  · rw [ramp_full h',max_eq_left (by linarith only [h']),turnRate]
    ring

theorem angle_ramps (j : Fin (4*d)) (ξ : Ambient d) :
    angle j ξ = ramp (signedCoord j ξ - lowStart j) -
      if firstList j then ramp (signedCoord j ξ - 2.309999) else 0 := by
  cases hj : firstList j with
  | false =>
    change maskTheta (firstList j) _ _ = _
    rw [hj,maskTheta,ramp,lowStart,← sub_sub]
    simp [(clipUnit_bounds _).2]
  | true =>
    rw [ite_eq_left rfl]
    rcases le_total (signedCoord j ξ) 1.6 with h|h
    · rw [angle_low h,ramp_zero (x := signedCoord j ξ - 2.309999) (by linarith only [h]),
        sub_zero]
    · rw [angle_high hj (by linarith only [h]),
        ramp_full (x := signedCoord j ξ - lowStart j) (by
          unfold lowStart; linarith only [h,(lowerEdge_bounds (axis j)).2])]

def rampQuotient (a x y : ℝ) :=
  turnRate * (hingeQuotient a x y - hingeQuotient (a+0.09) x y)

theorem ramp_difference (a x y : ℝ) :
    ramp (x-a) - ramp (y-a) = (x-y) * rampQuotient a x y := by
  rw [ramp_hinge,ramp_hinge,rampQuotient,mul_left_comm,mul_sub (x-y),
    ← hinge_difference,← hinge_difference]
  ring

def angleQuotient (j : Fin (4*d)) (ξ η : Ambient d) :=
  rampQuotient (lowStart j) (signedCoord j ξ) (signedCoord j η) -
    if firstList j then rampQuotient 2.309999 (signedCoord j ξ) (signedCoord j η) else 0

theorem angle_difference (j : Fin (4*d)) (ξ η : Ambient d) :
    angle j ξ - angle j η = signedCoord j (ξ-η) * angleQuotient j ξ η := by
  rw [angle_ramps,angle_ramps,signedCoord_sub,angleQuotient,
    mul_sub (signedCoord j ξ - signedCoord j η),← ramp_difference]
  split
  · rw [← ramp_difference]
    ring
  · simp only [mul_zero,sub_zero]

theorem ramp_quotient_bound (hi : RowBound hd i Z n (A^2)) (hl : RowBound hd l T m (B^2))
    (hA : 0 < A) (hB : 0 < B) (hji : (axis j).val < n) (hjl : (axis j).val < m)
    (ha : 0 ≤ a) (ha' : a ≤ 2.31) :
    SeparatedBound hd i l (restrictKernel Z T (fun ξ η =>
      (rampQuotient a (signedCoord j ξ) (signedCoord j η) : ℂ))) (turnRate*(14*A*B)) := by
  have h := hinge_bound hi hl hA hB hji hjl (a := a)
    (by rw [abs_of_nonneg ha]; linarith only [ha'])
  have h' := hinge_bound hi hl hA hB hji hjl (a := a+0.09)
    (by rw [abs_of_nonneg (by positivity)]; linarith only [ha'])
  refine (((h.on_sub h').on_scale turnRate_pos.le).on_congr ?_).mono (le_of_eq (by ring))
  intro ξ _ η _
  rw [rampQuotient,Complex.ofReal_mul,Complex.ofReal_sub]

theorem angle_quotient_bound (hi : RowBound hd i Z n (A^2)) (hl : RowBound hd l T m (B^2))
    (hA : 0 < A) (hB : 0 < B) (hji : (axis j).val < n) (hjl : (axis j).val < m) :
    SeparatedBound hd i l (restrictKernel Z T (fun ξ η => (angleQuotient j ξ η : ℂ)))
      (28*turnRate*A*B) := by
  have h := ramp_quotient_bound hi hl hA hB hji hjl (a := lowStart j)
    (by unfold lowStart; linarith only [(lowerEdge_bounds (axis j)).1])
    (by unfold lowStart; linarith only [(lowerEdge_bounds (axis j)).2])
  by_cases hj : firstList j = true
  · have h' := ramp_quotient_bound hi hl hA hB hji hjl (a := 2.309999)
      (by norm_num) (by norm_num)
    refine ((h.on_sub h').on_congr ?_).mono (le_of_eq (by ring))
    intro ξ _ η _
    rw [angleQuotient,ite_eq_left hj,Complex.ofReal_sub]
  · refine (h.on_congr ?_).mono ?_
    · intro ξ _ η _
      rw [angleQuotient,ite_eq_right hj,sub_zero]
    · have hp := turnRate_pos
      linarith only [mul_pos (mul_pos hp hA) hB]


end StrictPolya.Rows
end
end
