/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.ChannelRates
public import StrictPolya.Rows.FieldBand
public import StrictPolya.Rows.GatePairs
public import StrictPolya.Rows.RampBounds
public import StrictPolya.Rows.StepPrice
public import StrictPolya.Rows.TrigCost
import Mathlib.Tactic

/-! # The cosine estimate on each varying axis -/

/-! ## A uniform separated estimate for the mixed cosine curvature -/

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

def mixedCurvature (m z : ℝ) := ∫ u in (0:ℝ)..1, (m-(1-u))*cos (u*z)

def mixedVector (f : ℝ → ℝ) (x : ℝ × ℝ) (u : ℝ) :=
  (x.2-(1-u))*f (u*x.1)

theorem mixedCurvature_eq (m z : ℝ) :
    (cos z - 1) + z*m*sin z = z^2*mixedCurvature m z := by
  have hc : IntervalIntegrable (fun u => m*cos (u*z)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hd : IntervalIntegrable (fun u : ℝ => (1-u)*cos (u*z)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [mixedCurvature,cosine_phase_integral z,sin_phase_integral z]
  simp_rw [sub_mul (a:=m)]
  rw [intervalIntegral.integral_sub hc hd,intervalIntegral.integral_const_mul]
  ring

theorem mixedVector_measurable (hf : Continuous f) :
    Measurable (Function.uncurry (mixedVector f)) := by
  unfold mixedVector Function.uncurry
  fun_prop

theorem mixedVector_sq (hf : Continuous f) (x : ℝ × ℝ) :
    IntegrableOn (fun u => mixedVector f x u ^ 2) (Ioc 0 1) := by
  apply Continuous.integrableOn_Ioc
  unfold mixedVector
  fun_prop

theorem mixedVector_energy (x : ℝ × ℝ) (hx : x.2 ∈ Icc (0:ℝ) 1) :
    (∫ u in Ioc (0:ℝ) 1, mixedVector cos x u ^ 2) +
    (∫ u in Ioc (0:ℝ) 1, mixedVector sin x u ^ 2) ≤ 1/3 := by
  rw [← integral_add (mixedVector_sq continuous_cos _) (mixedVector_sq continuous_sin _),
    ← intervalIntegral.integral_of_le zero_le_one]
  have he : ∀ u, mixedVector cos x u ^ 2 + mixedVector sin x u ^ 2 = (x.2-(1-u))^2 := by
    intro u
    rw [mixedVector,mixedVector,mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one]
  have h (u : ℝ) : HasDerivAt (fun t => (x.2-(1-t))^3/3) ((x.2-(1-u))^2) u := by
    convert! ((((hasDerivAt_id' u).const_sub 1).const_sub x.2).pow 3).div_const 3 using 1
    norm_num [Pi.pow_apply]
  simp_rw [he]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

theorem mixedVector_inner (x : ℝ × ℝ) (y : ℝ) :
    (∫ u in Ioc (0:ℝ) 1, mixedVector cos x u * cos (u*y)) +
    (∫ u in Ioc (0:ℝ) 1, mixedVector sin x u * sin (u*y)) =
      mixedCurvature x.2 (x.1-y) := by
  have h {f : ℝ → ℝ} (hf : Continuous f) :
      IntegrableOn (fun u => mixedVector f x u * f (u*y)) (Ioc 0 1) := by
    apply Continuous.integrableOn_Ioc
    unfold mixedVector
    fun_prop
  rw [← integral_add (h continuous_cos) (h continuous_sin),mixedCurvature,
    intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  dsimp only
  rw [mul_sub u,cos_sub,mixedVector,mixedVector,mul_assoc,mul_assoc,←mul_add]

theorem mixedVector_pair {f : ℝ → ℝ} (hf : Continuous f) :
    Separated (fun x y => ((∫ u in Ioc (0:ℝ) 1, mixedVector f x u * f (u*y) : ℝ) : ℂ))
      (fun x => ∫ u in Ioc (0:ℝ) 1, mixedVector f x u ^ 2)
      (fun y => ∫ u in Ioc (0:ℝ) 1, f (u*y)^2) := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  exact Separated.real_integral (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (a:=mixedVector f) (b:=fun y u => f (u*y)) (mixedVector_sq hf)
    (fun y => Continuous.integrableOn_Ioc (by fun_prop))
    (mixedVector_measurable hf) (by unfold Function.uncurry; fun_prop)

theorem mixedCurvature_separated {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {m P : X → ℝ} {Q : Y → ℝ} (hm : Measurable m) (hp : Measurable P) (hq : Measurable Q)
    (hb : ∀ x, m x ∈ Icc (0:ℝ) 1) :
    Separated (fun x y => (mixedCurvature (m x) (P x-Q y) : ℂ))
      (fun _ => 0.578) (fun _ => 0.578) := by
  have h := ((mixedVector_pair continuous_cos).add (mixedVector_pair continuous_sin)).comp
    (hp.prodMk hm) hq
  have he (y : ℝ) : (∫ u in Ioc (0:ℝ) 1, cos (u*y)^2) +
      (∫ u in Ioc (0:ℝ) 1, sin (u*y)^2) ≤ 1 := by
    rw [← integral_add (Continuous.integrableOn_Ioc (f:=fun u => cos (u*y)^2) (by fun_prop))
      (Continuous.integrableOn_Ioc (f:=fun u => sin (u*y)^2) (by fun_prop))]
    simp_rw [cos_sq_add_sin_sq]
    rw [setIntegral_const,Real.volume_real_Ioc]
    norm_num
  apply (h.const_bound (a:=1/3) (b:=1) (c:=0.578)
    (fun x => mixedVector_energy (P x,m x) (hb x)) (fun y => he (Q y))
    (by norm_num) (by norm_num) (by norm_num)).congr
  intro x y
  rw [← Complex.ofReal_add,mixedVector_inner]

end StrictPolya.Rows
end
end

/-! ## Gate correction on a crossing with one exterior point -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}

variable {thin : Bool} {P Q : Ambient d → ℝ}

theorem Zone.cosine_outer (h : z.Hit x y) (hz : z ≠ .square) (a b : ℝ) :
    a*sin (ramp x)*cos (ramp y) - b*cos (ramp x)*sin (ramp y) =
      (if z = .lowLong ∨ z = .highLong then a else b) * sin (ramp x-ramp y) := by
  rw [sin_sub]
  cases z with
  | square => exact False.elim (hz rfl)
  | lowLong => simp [ramp_zero h.2.2.le]
  | highLong => simp [ramp_full h.1.1.le]
  | lowShort => simp [ramp_zero h.1.2.le]
  | highShort => simp [ramp_full h.2.1.le]
  | flatLow => simp [ramp_zero h.1.2.le,ramp_zero h.2.2.le]
  | flatHigh => simp [ramp_full h.1.1.le,ramp_full h.2.1.le]

def cosineExtra (x y a b : ℝ) :=
  turnRate * (x-y) * (a*sin (ramp x)*cos (ramp y) - b*cos (ramp x)*sin (ramp y)) *
    triangleFilter shortRadius (x-y)^2

theorem Zone.extra_outer (h : z.Hit x y) (hz : z ≠ .square) (a b : ℝ) :
    cosineExtra x y a b =
      pulse x y ^ 2 *
        (1 * z.ratio x y * sinc (ramp x-ramp y) *
          (if z = .lowLong ∨ z = .highLong then a else b)) := by
  rw [cosineExtra,cosine_outer h hz,sin_sinc,phase h,pulse]
  ring

theorem PatchDensity.cosine_extra (h : PatchDensity hd hj hi hl e z thin r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c)
    (hp : UnitFactor P) (hq : UnitFactor Q) (hn : z ≠ .square) :
    FilteredPatch hd hj hi hl e z
      (fun ξ η => cosineExtra (offset j e ξ) (offset j e η) (P ξ) (Q η))
      (kr^2*(c*(r*z.linearCharge thin))) := by
  by_cases hz : z.flat
  · refine FilteredPatch.zero (fun ξ η hh => ?_) ?_
    · simp [cosineExtra,Zone.cosine_outer hh hn,Zone.flat_zero hz hh]
    · simp [Zone.flat_linear hz]
  have hf := h.rect g (Zone.ratio_flat thin hz) (Zone.linearCharge_pos hz thin)
  have ha := hf.times_unit (L := fun ξ η => sinc (ramp (offset j e ξ)-ramp (offset j e η)))
    (sinc_separated.comp (offset_phase j e) (offset_phase j e))
  by_cases hs : z = .lowLong ∨ z = .highLong
  · refine (ha.on_left hp).twice.congr ?_
    intro ξ η hh
    rw [Zone.extra_outer hh hn,ite_eq_left hs]
  · refine (ha.on_right hq).twice.congr ?_
    intro ξ η hh
    rw [Zone.extra_outer hh hn,ite_eq_right hs]

theorem PatchDensity.cosine_outer (h : PatchDensity hd hj hi hl e z thin r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c)
    (hp : UnitFactor P) (hq : UnitFactor Q) (hn : z ≠ .square) (both : Bool) :
    FilteredPatch hd hj hi hl e z (cosinePatch j e z both P Q)
      (kr^2*c*r*(z.linearCharge thin + z.quadraticCharge thin / 2)) := by
  refine ((h.quadratic g).add (h.cosine_extra g hp hq hn)).mono (le_of_eq (by ring)) |>.congr ?_
  intro ξ η _
  cases z <;> first | exact False.elim (hn rfl) | (
    simp only [cosinePatch,Zone.cosinePart,cosineLaw,basicCosine,cosineExtra,add_mul])

end StrictPolya.Rows
end
end

/-! ## The two orders of the corrected cosine on the lower square -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}

variable {thin : Bool} {P Q : Ambient d → ℝ}

theorem Zone.trig_square :
    RectCost (Icc 0 0.09) (Icc 0 0.09)
      (fun x y => cos (ramp x) * sin (ramp y)) 0.045 := by
  refine ⟨_,_,Separated.scalar (continuous_cos.comp ramp_continuous).measurable (continuous_sin.comp ramp_continuous).measurable,
    ⟨((continuous_cos.comp ramp_continuous).pow 2).measurable,fun _ => sq_nonneg _,
      ((continuous_cos.comp ramp_continuous).pow 2).integrableOn_Icc,?_⟩,
    ⟨((continuous_sin.comp ramp_continuous).pow 2).measurable,fun _ => sq_nonneg _,
      ((continuous_sin.comp ramp_continuous).pow 2).integrableOn_Icc,?_⟩⟩
  · rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num)]
    exact ramp_sq_integrals.1.le
  · rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num)]
    exact ramp_sq_integrals.2.le

theorem PatchDensity.cosine_square (h : PatchDensity hd hj hi hl e .square thin r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c)
    (gm : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (mismatch (axis j)) m)
    (Q : Ambient d → ℝ) :
    FilteredPatch hd hj hi hl e .square (cosinePatch j e .square true (gate (axis j)) Q)
      (kr^2*(0.578*(c*(r*0.09))) + kr*(m*(r*0.045))) := by
  have hb := h.rect g Zone.full_square (by norm_num)
  have hw := hb.times (L := fun ξ η => mixedCurvature (gate (axis j) ξ)
      (ramp (offset j e ξ)-ramp (offset j e η))) (y := 0.578)
    (mixedCurvature_separated (gate_continuous _).measurable
      (offset_phase j e) (offset_phase j e) (gate_bounds _)) (by norm_num)
  have hm := h.rect gm Zone.trig_square (by norm_num)
  refine (hw.twice.add hm.once).congr ?_
  intro ξ η hh
  simp only [cosinePatch,Zone.cosinePart,ite_true,mixedCurvature_eq,pulse,
    phase_eq _ _ hh.1 hh.2]
  ring

theorem PatchDensity.cosine_mixed_square (h : PatchDensity hd hj hi hl e .square thin r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c)
    (hp : UnitFactor P) :
    FilteredPatch hd hj hi hl e .square (cosinePatch j e .square false P (fun _ => 0))
      (kr^2*(1/2*(c*(r*0.09))) + kr*(c*(r*0.09))) := by
  have hb := h.rect g Zone.full_square (by norm_num)
  have hw := hb.product (hp.mul (UnitFactor.sine j e)) (UnitFactor.cosine j e)
  refine ((h.quadratic g).add hw.once).congr ?_
  intro ξ η _
  simp only [cosinePatch,Zone.cosinePart,Bool.false_eq_true,ite_false,pulse,basicCosine]
  ring

end StrictPolya.Rows
end
end

/-! ## Collecting the lower cosine square and its four crossings -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}

variable {thin : Bool} {P Q : Ambient d → ℝ}

def lowerCosinePrice (c r x : ℝ) (z : Zone) :=
  if z = .square then x else
    kr^2*c*r*(z.linearCharge z.lowerCosineThin + z.quadraticCharge z.lowerCosineThin / 2)

theorem lowerCosinePrice_sum (hc : 0 ≤ c) (hr : 0 ≤ r) (x : ℝ) :
    ∑ z, lowerCosinePrice c r x z ≤ x + kr^2*c*r*(1.40*0.01937) := by
  have hm := mul_le_mul_of_nonneg_left Zone.combined_sum
      (show 0 ≤ kr^2*c*r by positivity)
  rw [Zone.sum_all]
  simp [lowerCosinePrice,Zone.linearCharge,Zone.quadraticCharge,Zone.lowerCosineThin]
  linarith only [hm]

theorem corrected_cosine {both : Bool}
    (h : ∀ z : Zone, PatchDensity hd hj hi hl e z z.lowerCosineThin r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c)
    (hp : UnitFactor P) (hq : UnitFactor Q)
    (hs : FilteredPatch hd hj hi hl e .square (cosinePatch j e .square both P Q) x) :
    StepPrice hd hj hi hl (cosineLayer j e both P Q)
      (x + kr^2*c*r*(1.40*0.01937)) := by
  refine StepPrice.mono (collect_cosine (price:=lowerCosinePrice c r x) ?_)
    (lowerCosinePrice_sum g.nonneg (h .square).pos.le x)
  intro z
  by_cases hz : z = .square
  · subst z
    exact hs
  · rw [lowerCosinePrice,ite_eq_right hz]
    exact (h z).cosine_outer g hp hq hz both

theorem first_cosine
    (h : ∀ z : Zone, PatchDensity hd hj hi hl e z z.lowerCosineThin r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c)
    (gm : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (mismatch (axis j)) m)
    (hq : UnitFactor Q) :
    StepPrice hd hj hi hl (cosineLayer j e true (gate (axis j)) Q)
      (kr^2*(c*(r*(0.578*0.09+1.40*0.01937))) + kr*(m*(r*0.045))) :=
  StepPrice.mono (corrected_cosine h g (UnitFactor.gateValue _) hq
    ((h .square).cosine_square g gm Q)) (le_of_eq (by ring))

theorem mixed_cosine
    (h : ∀ z : Zone, PatchDensity hd hj hi hl e z z.lowerCosineThin r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c)
    (hp : UnitFactor P) :
    StepPrice hd hj hi hl (cosineLayer j e false P (fun _ => 0))
      (kr^2*(c*(r*(0.045+1.40*0.01937))) + kr*(c*(r*0.09))) :=
  StepPrice.mono (corrected_cosine h g hp UnitFactor.zero
    ((h .square).cosine_mixed_square g hp)) (le_of_eq (by ring))

end StrictPolya.Rows
end
end

/-! ## Conversion of the cosine costs to the uniform scalar envelopes -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real

theorem kr_mul {x : ℝ} (hx : 0 ≤ x) : kr*x ≤ 0.24784*x :=
  mul_le_mul_of_nonneg_right kr_upper hx

theorem kr_sq_mul {x : ℝ} (hx : 0 ≤ x) : kr^2*x ≤ 0.24784^2*x :=
  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ kr_pos.le kr_upper 2) hx

theorem kr_cube_mul {x : ℝ} (hx : 0 ≤ x) : kr^3*x ≤ 0.24784^3*x :=
  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ kr_pos.le kr_upper 3) hx

theorem cosine_price_first {n l : ℕ} (hl : l < 50) :
    kr^2*(0.7935^n*(0.2941*(0.578*0.09+1.40*0.01937))) +
      kr*(mismatchRate n*(0.2941*0.045)) +
      kr^2*(1/2*(0.7935^n*(0.0041*(0.09+0.01937)))) ≤ cosineStep n l := by
  have := mismatchRate_nonneg n
  rw [cosineStep,ite_eq_left hl,cosinePrefix]
  refine (add_le_add (add_le_add (kr_sq_mul ?_) (kr_mul ?_)) (kr_sq_mul ?_)).trans
    (le_of_eq ?_) <;> first | positivity | ring

theorem cosine_price_mixed {n l : ℕ} (hl : ¬ l < 50) :
    kr^2*(preMissProb n*(0.2941*(0.045+1.40*0.01937))) +
      kr*(preMissProb n*(0.2941*0.09)) +
      kr^2*(1/2*(preMissProb n*(0.0041*(0.09+0.01937)))) ≤ cosineStep n l := by
  have := prefixPrice_nonneg n
  rw [cosineStep,ite_eq_right hl]
  refine (add_le_add (add_le_add (kr_sq_mul ?_) (kr_mul ?_)) (kr_sq_mul ?_)).trans
    ?_ <;> first | positivity | linarith only [this]

theorem cosine_price_late {n l : ℕ} (hl : ¬ l < 50) :
    kr^2*(1/2*(preMissProb n*(0.57*(0.09+0.01937)))) +
      kr^2*(1/2*(preMissProb n*(0.03*(0.09+0.01937)))) ≤ cosineStep n l := by
  have := prefixPrice_nonneg n
  rw [cosineStep,ite_eq_right hl]
  refine (add_le_add (kr_sq_mul ?_) (kr_sq_mul ?_)).trans
    ?_ <;> first | positivity | linarith only [this]

end StrictPolya.Rows
end
end

/-! ## All orders of the short cosine symbol with the two output rows -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}

variable {thin : Bool} {P Q : Ambient d → ℝ}

theorem axis_first_iff (hd : 100000000 ≤ d) (hi : head (some i)) :
    (axis i).val < 50 ↔ i.val < 100 := by
  rw [axes_per_list i (head_first hd hi)]
  omega

theorem headGate_first (hd : 100000000 ≤ d) (hi : head (some i))
    (ha : (axis i).val < 50) (j : Fin (4*d)) :
    headGate j i = gate (axis j) :=
  funext fun _ => ite_eq_left ((axis_first_iff hd hi).mp ha)

theorem headGate_late (hd : 100000000 ≤ d) (hi : head (some i))
    (ha : ¬ (axis i).val < 50) (j : Fin (4*d)) :
    headGate j i = fun _ => 0 :=
  funext fun _ => ite_eq_right (mt (axis_first_iff hd hi).mpr ha)

theorem shortCosine_layers (j i l : Fin (4*d)) :
    shortCosine j i l = fun ξ η =>
      cosineLayer j (lowStart j) (decide (l.val < 100)) (headGate j i) (headGate j l) ξ η +
      cosineLayer j 2.309999 false (fun _ => 0) (fun _ => 0) ξ η := rfl

theorem StepPrice.cosine (hd : 100000000 ≤ d) (hj : head (some j)) (hi : head (some i))
    (hl : head (some l)) (hji : axis j < axis i) (hil : axis i < axis l) :
    StepPrice hd hj hi hl (shortCosine j i l) (cosineStep (axis j) (axis l)) := by
  have hji' : ownIndex hd hj ≤ ownIndex hd hi := hji.le
  have hjl' : ownIndex hd hj ≤ ownIndex hd hl := (hji.trans hil).le
  have hlow := PatchDensity.cosine_low hd hj hi hl hji (hji.trans hil)
  have hhigh := PatchDensity.cosine_high hd hj hi hl hji (hji.trans hil)
  rw [shortCosine_layers]
  by_cases hl' : (axis l).val < 50
  · have hi' : (axis i).val < 50 := Nat.lt_trans hil hl'
    have hj' : (axis j).val < 50 := Nat.lt_trans hji hi'
    have g := LocalPair.first hji' hjl' hj'
    have gm := LocalPair.mismatch_cost hji' hjl' hj'
    have h₁ := first_cosine hlow g gm (UnitFactor.headValue j l)
    have h₂ := plain_cosine hhigh g Zone.upperCosine_balanced
    simp only [ordinaryLow,ordinaryHigh,ite_eq_left hj'] at h₁ h₂
    rw [decide_eq_true ((axis_first_iff hd hl).mp hl'),headGate_first hd hi hi']
    exact (h₁.add h₂).mono (cosine_price_first hl')
  have g := LocalPair.prior hji' hjl'
  have h₂ := plain_cosine hhigh g Zone.upperCosine_balanced
  rw [decide_eq_false (mt (axis_first_iff hd hl).mpr hl'),headGate_late hd hl hl']
  by_cases hj' : (axis j).val < 50
  · have h₁ := mixed_cosine hlow g (UnitFactor.headValue j i)
    simp only [ordinaryLow,ordinaryHigh,ite_eq_left hj'] at h₁ h₂
    exact (h₁.add h₂).mono (cosine_price_mixed hl')
  have hi' : ¬ (axis i).val < 50 := fun ht => hj' (Nat.lt_trans hji ht)
  rw [headGate_late hd hi hi']
  have h₁ := plain_cosine hlow g Zone.lowerCosine_balanced
  simp only [ordinaryLow,ordinaryHigh,ite_eq_right hj'] at h₁ h₂
  exact (h₁.add h₂).mono (cosine_price_late hl')

end StrictPolya.Rows
end
end
