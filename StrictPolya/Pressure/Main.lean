/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.Levels
public import StrictPolya.Geometry.RowIntegral
public import StrictPolya.Pressure.Energy
public import StrictPolya.Pressure.Overlap
import Mathlib.Tactic

/-! # From the virial sum to the pressure inequality -/

/-! ## Change from the profile window to the exponential pressure scale -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

open Set Classical

def logLevel (q : ℝ) : ℝ := M * Real.log q
def window (h : ℝ) : Set ℝ := Icc (level (-h)) (level h)
def toProfile (q : ℝ) : ℝ := levelProfile (logLevel q)
def profileJac (q : ℝ) : ℝ := levelProfileDeriv (logLevel q) * (M/q)
def scaleWeight (h q : ℝ) : ℝ :=
  if q ∈ window h then levelWeight h (toProfile q) * profileJac q else 0

lemma level_logLevel {q : ℝ} (hq : 0 < q) : level (logLevel q) = q := by
  rw [level, logLevel, mul_div_cancel_left₀ _ M_pos.ne', exp_log hq]

lemma logLevel_level (ℓ : ℝ) : logLevel (level ℓ) = ℓ := by
  rw [logLevel, level, log_exp, mul_div_cancel₀ _ M_pos.ne']

lemma strictMono_level : StrictMono level :=
  fun _ _ h => exp_lt_exp.mpr (div_lt_div_of_pos_right h M_pos)

lemma mem_window {h ℓ : ℝ} : level ℓ ∈ window h ↔ |ℓ| ≤ h := by
  rw [window, mem_Icc, strictMono_level.le_iff_le, strictMono_level.le_iff_le, abs_le]

lemma window_pos {h q : ℝ} (hq : q ∈ window h) : 0 < q :=
  (level_pos _).trans_le hq.1

lemma window_logLevel {h q : ℝ} (hq : q ∈ window h) : |logLevel q| ≤ h :=
  mem_window.mp ((level_logLevel (window_pos hq)).symm ▸ hq : level (logLevel q) ∈ window h)

lemma window_lower {h q : ℝ} (hu : h ≤ 0.0022) (hq : q ∈ window h) : 0.999 ≤ q := by
  have h := level_window_lower ((window_logLevel hq).trans hu)
  rwa [level_logLevel (window_pos hq)] at h

lemma profileJac_pos {q : ℝ} (hq : 0 < q) : 0 < profileJac q :=
  mul_pos (levelProfileDeriv_pos _) (div_pos M_pos hq)

lemma hasDerivAt_logLevel {q : ℝ} (hq : 0 < q) :
    HasDerivAt logLevel (M/q) q := by
  rw [div_eq_mul_inv]
  exact (hasDerivAt_log hq.ne').const_mul M

lemma hasDerivAt_toProfile {q : ℝ} (hq : 0 < q) :
    HasDerivAt toProfile (profileJac q) q :=
  (hasDerivAt_levelProfile _).comp q (hasDerivAt_logLevel hq)

lemma injOn_toProfile (h : ℝ) : InjOn toProfile (window h) := by
  intro x hx y hy he
  have he' : logLevel x = logLevel y := strictMono_levelProfile.injective he
  simpa only [level_logLevel (window_pos hx), level_logLevel (window_pos hy)]
    using congrArg level he'

lemma scaleWeight_nonneg {h : ℝ} (hh : 0 < h) (q : ℝ) : 0 ≤ scaleWeight h q := by
  unfold scaleWeight
  split
  · exact mul_nonneg (levelWeight_nonneg hh.le _) (profileJac_pos (window_pos ‹_›)).le
  · exact le_rfl

lemma scaleWeight_eq_zero {h q : ℝ} (hq : q ∉ window h) : scaleWeight h q = 0 :=
  ite_eq_right hq

lemma scale_support {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) (f : ℝ → ℝ) :
    Function.support (fun y => levelWeight h y * f (levelInverse y)) ⊆
      toProfile '' window h := by
  intro y hy
  have hw : levelWeight h y ≠ 0 :=
    fun he => hy (mul_eq_zero_of_left he _)
  have hy' := (levelWeight_ne_zero hh hw).le
  refine ⟨level (levelInverse y), mem_window.mpr (levelInverse_window hh hu hy').le, ?_⟩
  rw [toProfile, logLevel_level, levelProfile_levelInverse (levelWindow_pos hu hy')]

lemma scaled_integrand (h : ℝ) (f : ℝ → ℝ) :
    (fun q => scaleWeight h q * f (logLevel q)) = (window h).indicator (fun q =>
      |profileJac q| • (levelWeight h (toProfile q) * f (levelInverse (toProfile q)))) := by
  funext q
  by_cases hq : q ∈ window h
  · rw [indicator_of_mem hq, scaleWeight, ite_eq_left hq,
      abs_of_pos (profileJac_pos (window_pos hq)), smul_eq_mul,
      toProfile, levelInverse_levelProfile]
    ring
  · rw [indicator_of_notMem hq, scaleWeight_eq_zero hq, zero_mul]

theorem scale_integrable_iff {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) (f : ℝ → ℝ) :
    Integrable (fun y => levelWeight h y * f (levelInverse y)) ↔
      Integrable (fun q => scaleWeight h q * f (logLevel q)) := by
  have hd : ∀ q ∈ window h, HasDerivWithinAt toProfile (profileJac q) (window h) q :=
    fun _ hq => (hasDerivAt_toProfile (window_pos hq)).hasDerivWithinAt
  rw [← integrableOn_iff_integrable_of_support_subset (scale_support hh hu f),
    scaled_integrand, integrable_indicator_iff (show MeasurableSet (window h) from measurableSet_Icc)]
  exact integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd (injOn_toProfile h) _

theorem scale_integral {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) (f : ℝ → ℝ) :
    (∫ y, levelWeight h y * f (levelInverse y)) =
      ∫ q, scaleWeight h q * f (logLevel q) := by
  have hd : ∀ q ∈ window h, HasDerivWithinAt toProfile (profileJac q) (window h) q :=
    fun _ hq => (hasDerivAt_toProfile (window_pos hq)).hasDerivWithinAt
  have hzero : ∀ y ∉ toProfile '' window h, levelWeight h y * f (levelInverse y) = 0 :=
    fun y hy => by_contra fun hn => hy (scale_support hh hu f hn)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    scaled_integrand, integral_indicator (show MeasurableSet (window h) from measurableSet_Icc)]
  exact integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd (injOn_toProfile h) _

lemma scaleWeight_integrable {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) :
    Integrable (scaleWeight h) := by
  simpa only [mul_one] using (scale_integrable_iff hh hu (fun _ => 1)).mp
    ((levelWeight_integrable hh).mul_const 1)

lemma integral_scaleWeight {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) :
    (∫ q, scaleWeight h q) = 1 := by
  simpa only [mul_one, integral_levelWeight hh] using (scale_integral hh hu (fun _ => 1)).symm

lemma scaleWeight_boundary {h q : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022)
    (hq : |logLevel q| = h) : scaleWeight h q = 0 := by
  unfold scaleWeight
  split
  · have he : levelWeight h (toProfile q) = 0 := by
      by_contra hn
      have h' := levelProfile_window hh hu (levelWeight_ne_zero hh hn).le
      exact hq.not_lt h'
    rw [he, zero_mul]
  · exact rfl

end StrictPolya.Pressure
end
end

/-! ## Quantitative Lipschitz control of the rescaled density -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

open Set

lemma product_diff_le {x x' y y' a b c d : ℝ}
    (hx : |x-x'| ≤ a) (hy : |y-y'| ≤ b) (hx' : |x'| ≤ c) (hy' : |y| ≤ d) :
    |x*y-x'*y'| ≤ a*d + c*b := by
  refine (abs_sub_le _ (x'*y) _).trans ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hx hy' (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hx' hy (abs_nonneg _) ((abs_nonneg _).trans hx'))

lemma levelWeight_lipschitz {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    |levelWeight h x - levelWeight h y| ≤ |x-y|/(0.45*h)^2 := by
  have hp : 0 < 0.45*h := by positivity
  rw [levelWeight, levelWeight, div_sub_div_same, abs_div, abs_of_pos hp,
    pow_two, ← div_div |x-y| (0.45*h) (0.45*h)]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, div_sub_div_same, abs_div, abs_of_pos hp]
  refine div_le_div_of_nonneg_right ?_ hp.le
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right, abs_sub_comm]

lemma profile_lipschitz {x y : ℝ} (hx : |x| ≤ 0.0022) (hy : |y| ≤ 0.0022) :
    |levelProfile x - levelProfile y| ≤ 0.453 * |x-y| := by
  have hb : ∀ z ∈ Icc (-0.0022 : ℝ) 0.0022, ‖deriv levelProfile z‖ ≤ 0.453 := by
    intro z hz
    rw [deriv_levelProfile, norm_of_nonneg (levelProfileDeriv_pos _).le]
    exact (levelProfileDeriv_window_bounds (abs_le.mpr hz)).2.le
  simpa only [norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hasDerivAt_levelProfile z).differentiableAt)
    hb (convex_Icc _ _) (abs_le.mp hy) (abs_le.mp hx)

def profileWeight (h x : ℝ) := levelWeight h (levelProfile x) * levelProfileDeriv x

lemma profileWeight_bound {h x : ℝ} (hh : 0 < h) (hx : |x| ≤ 0.0022) :
    |profileWeight h x| ≤ 1.007/h := by
  rw [profileWeight, abs_mul, abs_of_nonneg (levelWeight_nonneg hh.le _),
    abs_of_pos (levelProfileDeriv_pos _)]
  refine (mul_le_mul (levelWeight_le hh _) (levelProfileDeriv_window_bounds hx).2.le
    (levelProfileDeriv_pos _).le (by positivity)).trans ?_
  field_simp
  norm_num

lemma profileWeight_lipschitz {h x y : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022)
    (hx : |x| ≤ 0.0022) (hy : |y| ≤ 0.0022) :
    |profileWeight h x - profileWeight h y| ≤ 1.0137/h^2 * |x-y| := by
  have ha : |levelWeight h (levelProfile x) - levelWeight h (levelProfile y)| ≤
      0.453 * |x-y| / (0.45*h)^2 :=
    (levelWeight_lipschitz hh _ _).trans
      (div_le_div_of_nonneg_right (profile_lipschitz hx hy) (sq_nonneg _))
  have hb : |levelWeight h (levelProfile y)| ≤ 1/(0.45*h) := by
    rw [abs_of_nonneg (levelWeight_nonneg hh.le _)]
    exact levelWeight_le hh _
  have hc : |levelProfileDeriv x| ≤ 0.453 := by
    rw [abs_of_pos (levelProfileDeriv_pos _)]
    exact (levelProfileDeriv_window_bounds hx).2.le
  refine (product_diff_le ha (levelProfileDeriv_lipschitz hx hy) hb hc).trans ?_
  field_simp
  linarith [mul_le_mul_of_nonneg_right hu (abs_nonneg (x-y)), abs_nonneg (x-y)]

lemma ratio_bound {x : ℝ} (hx : 0.999 ≤ x) : 0 < M/x ∧ M/x ≤ 2.20221 := by
  have hp : 0 < x := by linarith
  rw [M, div_le_iff₀ hp]
  exact ⟨by positivity, by linarith⟩

lemma logLevel_lipschitz {x y : ℝ} (hx : 0.999 ≤ x) (hy : 0.999 ≤ y) :
    |logLevel x - logLevel y| ≤ 2.20221 * |x-y| := by
  have hb : ∀ z ∈ Ici (0.999:ℝ), ‖deriv logLevel z‖ ≤ 2.20221 := by
    intro z hz
    have hz' := mem_Ici.mp hz
    rw [(hasDerivAt_logLevel (by linarith : 0 < z)).deriv,
      norm_of_nonneg (ratio_bound hz').1.le]
    exact (ratio_bound hz').2
  simpa only [norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hasDerivAt_logLevel (lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.999) hz)).differentiableAt)
    hb (convex_Ici _) hy hx

lemma ratio_lipschitz {x y : ℝ} (hx : 0.999 ≤ x) (hy : 0.999 ≤ y) :
    |M/x - M/y| ≤ 2.2045 * |x-y| := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hxy : 0.999*0.999 ≤ x*y := mul_le_mul hx hy (by norm_num) hx'.le
  rw [show M/x - M/y = (M/(x*y)) * (y-x) by field_simp, abs_mul,
    abs_of_pos (div_pos M_pos (mul_pos hx' hy')), abs_sub_comm y x]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [M, div_le_iff₀ (mul_pos hx' hy')]
  linarith

lemma scaleWeight_eq {h q : ℝ} (hq : q ∈ window h) :
    scaleWeight h q = profileWeight h (logLevel q) * (M/q) := by
  rw [scaleWeight, ite_eq_left hq, toProfile, profileJac, profileWeight, mul_assoc]

lemma scaleWeight_bound {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) (q : ℝ) :
    |scaleWeight h q| ≤ 2.22/h := by
  by_cases hq : q ∈ window h
  · have hr := ratio_bound (window_lower hu hq)
    rw [scaleWeight_eq hq, abs_mul, abs_of_pos hr.1]
    refine (mul_le_mul (profileWeight_bound hh ((window_logLevel hq).trans hu))
      hr.2 hr.1.le (by positivity)).trans ?_
    field_simp
    norm_num
  · rw [scaleWeight_eq_zero hq, abs_zero]
    positivity

lemma scaleWeight_lipschitzOn {h x y : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022)
    (hx : x ∈ window h) (hy : y ∈ window h) :
    |scaleWeight h x - scaleWeight h y| ≤ 4.922/h^2 * |x-y| := by
  have h₁ := (window_logLevel hx).trans hu
  have h₂ := (window_logLevel hy).trans hu
  have x₀ := window_lower hu hx
  have y₀ := window_lower hu hy
  have hr : |M/x| ≤ 2.20221 := by
    rw [abs_of_pos (ratio_bound x₀).1]
    exact (ratio_bound x₀).2
  have h := (profileWeight_lipschitz hh hu h₁ h₂).trans
    (mul_le_mul_of_nonneg_left (logLevel_lipschitz x₀ y₀) (by positivity))
  rw [scaleWeight_eq hx, scaleWeight_eq hy]
  refine (product_diff_le h (ratio_lipschitz x₀ y₀) (profileWeight_bound hh h₂) hr).trans ?_
  field_simp
  linarith [mul_le_mul_of_nonneg_right hu (abs_nonneg (x-y)), abs_nonneg (x-y)]

lemma A_q_lipschitz {p h x y : ℝ} (hp : 50000000 ≤ p) (hu : h ≤ 0.0022)
    (hx : x ∈ window h) (hy : y ∈ window h) :
    |A p (logLevel x) - A p (logLevel y)| ≤ 0.000001 * |x-y| := by
  have h₁ := (window_logLevel hx).trans hu
  have h₂ := (window_logLevel hy).trans hu
  have h₃ := logLevel_lipschitz (window_lower hu hx) (window_lower hu hy)
  have hx' := (D_bound hp h₁).1
  have hy' := (D_bound hp h₂).1
  have hx₀ : 0 < D p (logLevel x) := by linarith
  have hy₀ : 0 < D p (logLevel y) := by linarith
  have hp' : 0 < p := by linarith
  have he : A p (logLevel x) - A p (logLevel y) =
      (logLevel x - logLevel y) / (D p (logLevel x) * D p (logLevel y) * p) := by
    unfold A
    field_simp
    unfold D
    field_simp
    ring
  have hD : 0.9 * 0.9 * 50000000 ≤ D p (logLevel x) * D p (logLevel y) * p :=
    mul_le_mul (mul_le_mul (by linarith) (by linarith) (by norm_num) hx₀.le)
      hp (by norm_num) (mul_pos hx₀ hy₀).le
  rw [he, abs_div, abs_of_pos (mul_pos (mul_pos hx₀ hy₀) hp'), div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hD (abs_nonneg (x-y)), abs_nonneg (x-y)]

end StrictPolya.Pressure
end
end

/-! ## The signed density extends by zero with no loss of slope -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

open Set

def signedWeight (p h q : ℝ) : ℝ := scaleWeight h q * A p (logLevel q)

lemma signedWeight_lipschitzOn {p h x y : ℝ} (hp : 50000000 ≤ p)
    (hh : 0 < h) (hu : h ≤ 0.0022) (hx : x ∈ window h) (hy : y ∈ window h) :
    |signedWeight p h x - signedWeight p h y| ≤ 4.923/h^2 * |x-y| := by
  have ha := A_bound hp ((window_logLevel hx).trans hu)
  have hax : |A p (logLevel x)| ≤ 1.000001 := by
    rw [abs_of_pos ha.1]
    exact ha.2
  refine (product_diff_le (scaleWeight_lipschitzOn hh hu hx hy)
    (A_q_lipschitz hp hu hx hy) (scaleWeight_bound hh hu _) hax).trans ?_
  field_simp
  linarith [mul_le_mul_of_nonneg_right hu (abs_nonneg (x-y)), abs_nonneg (x-y)]

lemma signedWeight_left {p h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) :
    signedWeight p h (level (-h)) = 0 := by
  rw [signedWeight, scaleWeight_boundary hh hu (by
    rw [logLevel_level, abs_neg, abs_of_pos hh]), zero_mul]

lemma signedWeight_right {p h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) :
    signedWeight p h (level h) = 0 := by
  rw [signedWeight, scaleWeight_boundary hh hu (by
    rw [logLevel_level, abs_of_pos hh]), zero_mul]

lemma signedWeight_zero {p h q : ℝ} (hq : q ∉ window h) : signedWeight p h q = 0 := by
  rw [signedWeight, scaleWeight_eq_zero hq, zero_mul]

lemma signedWeight_lipschitz_left {p h x : ℝ} (hp : 50000000 ≤ p)
    (hh : 0 < h) (hu : h ≤ 0.0022) (hx : x ∈ window h) (y : ℝ) :
    |signedWeight p h x - signedWeight p h y| ≤ 4.923/h^2 * |x-y| := by
  by_cases hy : y ∈ window h
  · exact signedWeight_lipschitzOn hp hh hu hx hy
  have h₀ : level (-h) ≤ level h := strictMono_level.monotone (by linarith)
  rw [signedWeight_zero hy]
  rcases lt_or_ge y (level (-h)) with hl|hl
  · have h' : level (-h) ∈ window h := ⟨le_rfl,h₀⟩
    rw [← signedWeight_left (p := p) hh hu]
    refine (signedWeight_lipschitzOn hp hh hu hx h').trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1),
      abs_of_nonneg (sub_nonneg.mpr (hl.le.trans hx.1))]
    exact sub_le_sub_left hl.le _
  · have h' : level h ∈ window h := ⟨h₀,le_rfl⟩
    have ht : level h ≤ y := le_of_not_ge (fun hy' => hy ⟨hl,hy'⟩)
    rw [← signedWeight_right (p := p) hh hu]
    refine (signedWeight_lipschitzOn hp hh hu hx h').trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2),
      abs_of_nonpos (sub_nonpos.mpr (hx.2.trans ht))]
    exact neg_le_neg (sub_le_sub_left ht _)

theorem signedWeight_lipschitz {p h : ℝ} (hp : 50000000 ≤ p)
    (hh : 0 < h) (hu : h ≤ 0.0022) (x y : ℝ) :
    |signedWeight p h x - signedWeight p h y| ≤ 4.923/h^2 * |x-y| := by
  by_cases hx : x ∈ window h
  · exact signedWeight_lipschitz_left hp hh hu hx y
  by_cases hy : y ∈ window h
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact signedWeight_lipschitz_left hp hh hu hy x
  rw [signedWeight_zero hx, signedWeight_zero hy, sub_zero, abs_zero]
  positivity

lemma signed_linear_bound {p h y z : ℝ} (hp : 50000000 ≤ p)
    (hh : 0 < h) (hu : h ≤ 0.0022) (hy : z < y) (q : ℝ) :
    signedWeight p h q * ((2*q-y-z)/(y-z)) ≤
      signedWeight p h ((y+z)/2) * ((2*q-y-z)/(y-z)) +
        (2*(4.923/h^2)/(y-z)) * (q-(y+z)/2)^2 := by
  let m := (y+z)/2
  have h₁ := signedWeight_lipschitz hp hh hu q m
  have h₂ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (q-m))
  have h₃ : (signedWeight p h q - signedWeight p h m) * (q-m) ≤
      (4.923/h^2) * (q-m)^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    simpa only [mul_assoc, ← pow_two, sq_abs] using h₂
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2/(y-z) from
    div_nonneg (by norm_num) (sub_pos.mpr hy).le)
  dsimp only [m] at h₄
  linear_combination h₄

end StrictPolya.Pressure
end
end

/-! ## Pointwise domination of spectral crossings -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

open Set

/-- Half of the coefficient for a pair occurring in two orientations. -/
def pairFactor (h : ℝ) : ℝ := 4.94 / (12*h^2)

lemma pairFactor_pos {h : ℝ} (hh : 0 < h) : 0 < pairFactor h := by
  unfold pairFactor
  positivity

lemma B_scaled {p h q : ℝ} (hp : 50000000 ≤ p)
    (hu : h ≤ 0.0022) (hq : q ∈ window h) :
    B p (logLevel q) / (2*q^2) ≤ 0.603 ∧ B p (logLevel q) / (4*q) ≤ 0.31 := by
  have hx := (B_bound hp ((window_logLevel hq).trans hu)).2
  have hl := window_lower hu hq
  have hp' := window_pos hq
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.999) hl 2]

lemma AB_scaled {p h q : ℝ} (hp : 50000000 ≤ p)
    (hh : 0 < h) (hu : h ≤ 0.0022) (hq : q ∈ window h) :
    scaleWeight h q * ((2*A p (logLevel q) + B p (logLevel q)) / q) ≤ 7.2/h := by
  have ha := A_bound hp ((window_logLevel hq).trans hu)
  have hb := B_bound hp ((window_logLevel hq).trans hu)
  have hl := window_lower hu hq
  have hp' := window_pos hq
  have h₁ : (2*A p (logLevel q) + B p (logLevel q)) / q ≤ 3.21 :=
    (div_le_iff₀ hp').mpr (by linarith)
  have h₂ := (le_abs_self _).trans (scaleWeight_bound hh hu q)
  refine (mul_le_mul h₂ h₁ (div_nonneg (by linarith) hp'.le) (by positivity)).trans ?_
  field_simp
  norm_num

lemma ordered_low {p h q y z : ℝ} (hp : 50000000 ≤ p) (hh : 0 < h)
    (hu : h ≤ 0.0022) (hq : q ∈ window h) (hz : 0 ≤ z) (hz' : z < 0.99) :
    ordered p (logLevel q) q y z ≤ pairFactor h * (y-z)^2 := by
  have hq' := window_pos hq
  rcases lt_or_ge y q with hy|hy
  · rw [ordered_of_lt hq' hy]
    exact mul_nonneg (pairFactor_pos hh).le (sq_nonneg _)
  have ha := A_bound hp ((window_logLevel hq).trans hu)
  have hb := B_bound hp ((window_logLevel hq).trans hu)
  have hl := window_lower hu hq
  have hzq : z < q := by linarith
  have hzy := hzq.trans_le hy
  rw [ordered_of_le hq' hy hzy.ne']
  have hs := mul_le_mul_of_nonneg_left (abs_le.mp (abs_signed_le_one hz hzq hy)).2 ha.1.le
  have hm := mul_le_mul_of_nonneg_left (moment_upper hq' hzq hy)
    (show 0 ≤ B p (logLevel q) by linarith)
  have h₁ := mul_le_mul_of_nonneg_right (B_scaled hp hu hq).1 (sq_nonneg (y-z))
  have h₂ := mul_le_mul_of_nonneg_right (B_scaled hp hu hq).2 (sub_pos.mpr hzy).le
  have hg : 0.009 ≤ y-z := by linarith
  have hc : 80000 ≤ pairFactor h := by
    rw [pairFactor, le_div_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ hh.le hu 2]
  have h₃ := mul_le_mul_of_nonneg_right hc (sq_nonneg (y-z))
  have h₄ := mul_le_mul_of_nonneg_right hg (sub_pos.mpr hzy).le
  have h₅ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.009) hg 2
  simp only [div_eq_mul_inv] at hm h₁ h₂
  linarith only [ha.2, hs, hm, h₁, h₂, h₃, h₄, h₅]

lemma crossing_le {p h q y z : ℝ} (hp : 50000000 ≤ p)
    (hu : h ≤ 0.0022) (hq : q ∈ window h) (hz : z < q) (hy : q ≤ y) :
    ordered p (logLevel q) q y z ≤
      0.603 * (y-z)^2 + A p (logLevel q) * ((2*q-y-z)/(y-z)) +
      ((2*A p (logLevel q) + B p (logLevel q))/q) * ((y-q)*(q-z)/(y-z)) := by
  have hq' := window_pos hq
  have hzy := hz.trans_le hy
  have hB : 0 ≤ B p (logLevel q) :=
    (by norm_num : (0:ℝ) ≤ 1.199999999).trans (B_bound hp ((window_logLevel hq).trans hu)).1
  have hm : moment q y z ≤ (y-z)^2 / (2*q^2) + (y-q)*(q-z)/(q*(y-z)) := by
    rw [moment_split hq' hzy]
    have := sub_nonneg.mpr hy
    have := sub_pos.mpr hzy
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
  rw [ordered_of_le hq' hy hzy.ne', signed_split hq' hzy]
  have h₁ := mul_le_mul_of_nonneg_left hm hB
  have h₂ := mul_le_mul_of_nonneg_right (B_scaled hp hu hq).1 (sq_nonneg (y-z))
  rw [← div_div _ q (y-z)] at h₁ ⊢
  linear_combination h₁ + h₂

def crossingMajorant (p h y z q : ℝ) :=
  signedWeight p h ((y+z)/2) * ((2*q-y-z)/(y-z)) +
    (2*(4.923/h^2)/(y-z)) * (q-(y+z)/2)^2 +
    (7.2/h)*((y-q)*(q-z)/(y-z))

lemma weighted_crossing_le {p h q y z : ℝ} (hp : 50000000 ≤ p)
    (hh : 0 < h) (hu : h ≤ 0.0022) (hz : z < q) (hy : q ≤ y) :
    scaleWeight h q * (ordered p (logLevel q) q y z + ordered p (logLevel q) q z y) ≤
      0.603 * (y-z)^2 * scaleWeight h q + crossingMajorant p h y z q := by
  have hzy := hz.trans_le hy
  have hg : 0 ≤ (y-q)*(q-z)/(y-z) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hy) (sub_pos.mpr hz).le) (sub_pos.mpr hzy).le
  have h₃ := signed_linear_bound hp hh hu hzy q
  unfold crossingMajorant
  by_cases hq : q ∈ window h
  · rw [ordered_of_lt (window_pos hq) hz, add_zero]
    have h₁ := mul_le_mul_of_nonneg_left (crossing_le hp hu hq hz hy) (scaleWeight_nonneg hh q)
    have h₂ := mul_le_mul_of_nonneg_right (AB_scaled hp hh hu hq) hg
    unfold signedWeight at *
    linear_combination h₁ + h₂ + h₃
  · rw [scaleWeight_eq_zero hq, zero_mul, mul_zero, zero_add]
    rw [signedWeight_zero hq, zero_mul] at h₃
    exact add_nonneg h₃ (mul_nonneg (by positivity) hg)

theorem weighted_pair_le {p h y z : ℝ} (hp : 50000000 ≤ p) (hh : 0 < h)
    (hu : h ≤ 0.0022) (hy : z < y) (q : ℝ) :
    scaleWeight h q * (ordered p (logLevel q) q y z + ordered p (logLevel q) q z y) ≤
      0.603 * (y-z)^2 * scaleWeight h q +
        (Ioc z y).indicator (crossingMajorant p h y z) q := by
  by_cases hc : q ∈ Ioc z y
  · rw [indicator_of_mem hc]
    exact weighted_crossing_le hp hh hu hc.1 hc.2
  rw [indicator_of_notMem hc, add_zero, mul_comm _ (scaleWeight h q)]
  by_cases hq : q ∈ window h
  · apply mul_le_mul_of_nonneg_left _ (scaleWeight_nonneg hh q)
    have hq' := window_pos hq
    rcases le_or_gt q z with hz|hz
    · rw [ordered_pair hq' hz hy]
      have h := mul_le_mul_of_nonneg_right (B_scaled hp hu hq).1 (sq_nonneg (y-z))
      convert h using 1
      ring
    · have h' : y < q := lt_of_not_ge (fun h => hc ⟨hz,h⟩)
      rw [ordered_of_lt hq' h', ordered_of_lt hq' hz, add_zero]
      positivity
  · rw [scaleWeight_eq_zero hq, zero_mul, zero_mul]

end StrictPolya.Pressure
end
end

/-! ## Exact polynomial integration across a spectral crossing -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

open Set

def crossPrimitive (p h y z q : ℝ) : ℝ :=
  let t := q - (y+z)/2
  signedWeight p h ((y+z)/2) * (t^2 / (y-z)) +
    (2*(4.923/h^2)/(y-z)) * (t^3/3) +
    (7.2/h) * (((y-z)^2/4*t - t^3/3) / (y-z))

lemma hasDerivAt_crossPrimitive (p h y z q : ℝ) :
    HasDerivAt (crossPrimitive p h y z) (crossingMajorant p h y z q) q := by
  have ht := (hasDerivAt_id' q).sub_const ((y+z)/2)
  have h₁ := ((ht.pow 2).div_const (y-z)).const_mul (signedWeight p h ((y+z)/2))
  have h₂ := ((ht.pow 3).div_const 3).const_mul (2*(4.923/h^2)/(y-z))
  have h₃ := (((ht.const_mul ((y-z)^2/4)).sub ((ht.pow 3).div_const 3)).div_const
    (y-z)).const_mul (7.2/h)
  convert (h₁.add h₂).add h₃ using 1
  · rfl
  unfold crossingMajorant
  norm_num
  ring

lemma crossingMajorant_continuous (p h y z : ℝ) : Continuous (crossingMajorant p h y z) := by
  unfold crossingMajorant
  fun_prop

lemma crossingMajorant_integral (p h : ℝ) {y z : ℝ} (hy : z < y) :
    (∫ q in Ioc z y, crossingMajorant p h y z q) =
      (4.923/h^2 + 7.2/h) * ((y-z)^2/6) := by
  rw [← intervalIntegral.integral_of_le hy.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun q _ => hasDerivAt_crossPrimitive p h y z q)
    ((crossingMajorant_continuous p h y z).intervalIntegrable _ _)]
  have hn : y-z ≠ 0 := sub_ne_zero.mpr hy.ne'
  unfold crossPrimitive
  dsimp only
  by_cases hh : h = 0
  · simp [hh]
    ring
  · field_simp
    ring

lemma averaged_crossing_constant {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) :
    0.603 + (4.923/h^2 + 7.2/h)/6 ≤ 2 * pairFactor h := by
  unfold pairFactor
  field_simp
  linarith [pow_le_pow_left₀ hh.le hu 2]

end StrictPolya.Pressure
end
end

/-! ## An integrable majorant for a pair after subtracting the quadratic budget -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

open Set

def pairResidual (p h y z q : ℝ) :=
  (0.603 - 2 * pairFactor h) * (y-z)^2 * scaleWeight h q +
    (Ioc z y).indicator (crossingMajorant p h y z) q

lemma pairResidual_integrable {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) (p y z : ℝ) :
    Integrable (pairResidual p h y z) :=
  ((scaleWeight_integrable hh hu).const_mul _).add
    (integrable_indicator_iff measurableSet_Ioc |>.mpr
      (crossingMajorant_continuous p h y z).integrableOn_Ioc)

lemma pairResidual_integral {h y z : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) (p : ℝ)
    (hy : z ≤ y) : (∫ q, pairResidual p h y z q) ≤ 0 := by
  rcases hy.eq_or_lt with he | he
  · subst z
    simp [pairResidual]
  unfold pairResidual
  rw [integral_add ((scaleWeight_integrable hh hu).const_mul _)
    (integrable_indicator_iff measurableSet_Ioc |>.mpr
      (crossingMajorant_continuous p h y z).integrableOn_Ioc), integral_const_mul,
    integral_scaleWeight hh hu, integral_indicator measurableSet_Ioc,
    crossingMajorant_integral p h he]
  linear_combination (y-z)^2 * averaged_crossing_constant hh hu

lemma le_pairResidual {p h y z : ℝ} (hp : 50000000 ≤ p) (hh : 0 < h)
    (hu : h ≤ 0.0022) (hy : z < y) (q : ℝ) :
    scaleWeight h q * (ordered p (logLevel q) q y z - pairFactor h * (y-z)^2) +
    scaleWeight h q * (ordered p (logLevel q) q z y - pairFactor h * (z-y)^2) ≤
      pairResidual p h y z q := by
  unfold pairResidual
  linear_combination weighted_pair_le hp hh hu hy q

lemma sum_tail_le {ι : Type*} {f : ι → ℝ} {a : ℝ} (s : Finset ι)
    (hf : HasSum f a) (hs : ∀ i ∉ s, f i ≤ 0) : a ≤ ∑ i ∈ s, f i := by
  classical
  have h : HasSum (fun i => if i ∈ s then f i else 0) (∑ i ∈ s, f i) := by
    have hh : (∑ i ∈ s, if i ∈ s then f i else 0) = (∑ i ∈ s, f i) :=
      Finset.sum_congr rfl fun i hi => ite_eq_left hi
    rw [← hh]
    exact hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right hi
  exact hasSum_le (fun i => by split <;> first | exact le_rfl | exact hs i ‹_›) hf h

lemma double_sum_pair {ι : Type*} (s : Finset ι) (f : ι → ι → ℝ) :
    ∑ i ∈ s, ∑ k ∈ s, f i k = (1/2:ℝ) * ∑ i ∈ s, ∑ k ∈ s, (f i k + f k i) := by
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i k => f k i)]
  ring

end StrictPolya.Pressure
end
end

/-! ## Elementary majorant for the beta integral in the commutator bound -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

open Set

/-- The endpoint-sensitive polynomial bound used on each half-axis. -/
lemma reciprocal_majorant {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1 / (1+x) ≤ 1 - 17/18*x + 2/3*x^2 - 2/9*x^3 := by
  rw [div_le_iff₀ (by positivity : 0 < 1+x)]
  have h := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hx')) (sq_nonneg (1-2*x))
  linarith

def betaModel (a x : ℝ) : ℝ := exp ((-a/M)*x) / (1 + exp ((-1/M)*x))

lemma beta_nonneg (a x : ℝ) : 0 ≤ betaModel a x := by
  unfold betaModel
  positivity

lemma beta_reflect (a x : ℝ) : betaModel a (-x) = betaModel (1-a) x := by
  have h₁ : (-a/M)*(-x) = (-(1-a)/M)*x + (1/M)*x := by ring
  have h₂ : (-1/M)*(-x) = (1/M)*x := by ring
  have h₃ : (-1/M)*x = -((1/M)*x) := by ring
  rw [betaModel, betaModel, h₁, h₂, h₃, exp_add, exp_neg]
  have h := exp_pos ((1/M)*x)
  field_simp
  exact add_comm _ _

lemma beta_le (a x : ℝ) : betaModel a x ≤ exp ((-a/M)*x) := by
  apply div_le_self (exp_pos _).le
  exact le_add_of_nonneg_right (exp_pos _).le

lemma beta_integrable {a : ℝ} (ha : 0 < a) (ha' : a < 1) : Integrable (betaModel a) := by
  have hM := M_pos
  have hc : Continuous (betaModel a) := by
    unfold betaModel
    fun_prop (disch := intros; positivity)
  have hl : IntegrableOn (betaModel a) (Iic 0) := by
    have h : 0 < (1-a)/M := div_pos (sub_pos.mpr ha') hM
    apply (integrableOn_exp_mul_Iic h 0).integrable.mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (beta_nonneg _ _), ← neg_neg x, beta_reflect, neg_neg]
      simpa only [neg_div, neg_mul_neg] using beta_le (1-a) (-x)
  have hr : IntegrableOn (betaModel a) (Ioi 0) := by
    have h : -a/M < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos ha) hM
    apply (integrableOn_exp_mul_Ioi h 0).integrable.mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (beta_nonneg _ _)]
      exact beta_le _ _
  simpa only [Iic_union_Ioi, integrableOn_univ] using hl.union hr

def betaExp (a x : ℝ) := exp ((-a/M)*x)

lemma betaExp_add (a b x : ℝ) : betaExp (a+b) x = betaExp a x * betaExp b x := by
  unfold betaExp
  rw [← exp_add]
  congr 1
  ring

lemma betaExp_integrable {a : ℝ} (ha : 0 < a) : IntegrableOn (betaExp a) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (div_neg_of_neg_of_pos (neg_neg_of_pos ha) M_pos) _

lemma betaExp_integral {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi 0, betaExp a x) = M/a := by
  unfold betaExp
  rw [integral_exp_mul_Ioi (div_neg_of_neg_of_pos (neg_neg_of_pos ha) M_pos) _,
    mul_zero, exp_zero, neg_div M a, neg_div_neg_eq, one_div_div]

lemma beta_pointwise (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    betaModel a x ≤ betaExp a x - 17/18*betaExp (a+1) x +
      2/3*betaExp (a+2) x - 2/9*betaExp (a+3) x := by
  have hp : 0 ≤ betaExp a x := (exp_pos _).le
  have he : betaExp 1 x ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) M_pos.le) hx)
  have hu := mul_le_mul_of_nonneg_left (reciprocal_majorant (show 0 ≤ betaExp 1 x from (exp_pos _).le) he) hp
  change betaExp a x / (1 + betaExp 1 x) ≤ _
  rw [show a+2=a+1+1 by ring, show a+3=a+1+1+1 by ring]
  simp only [betaExp_add]
  convert hu using 1 <;> ring

lemma beta_half_integral {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (∫ x in Ioi 0, betaModel a x) ≤ M/a - 17/18*(M/(a+1)) +
      2/3*(M/(a+2)) - 2/9*(M/(a+3)) := by
  have h1 : 0 < a+1 := by linarith
  have h2 : 0 < a+2 := by linarith
  have h3 : 0 < a+3 := by linarith
  have e0 := (betaExp_integrable ha).integrable
  have e1 := (betaExp_integrable h1).integrable.const_mul (17/18)
  have e2 := (betaExp_integrable h2).integrable.const_mul (2/3)
  have e3 := (betaExp_integrable h3).integrable.const_mul (2/9)
  have h := integral_mono_ae (beta_integrable ha ha').integrableOn.integrable
    (((e0.sub e1).add e2).sub e3)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => beta_pointwise a (le_of_lt hx))
  rw [integral_sub' ((e0.sub e1).add e2) e3, integral_add' (e0.sub e1) e2,
    integral_sub' e0 e1, integral_const_mul, integral_const_mul, integral_const_mul,
    betaExp_integral ha, betaExp_integral h1, betaExp_integral h2, betaExp_integral h3] at h
  exact h

theorem beta_integral_le : (∫ x, betaModel (1/5) x) ≤ M * 5.36 := by
  have hi := beta_integrable (show (0:ℝ) < 1/5 by norm_num) (by norm_num)
  have he := integral_comp_neg_Ioi 0 (betaModel (1/5))
  simp only [neg_zero, beta_reflect] at he
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hi, compl_Ioi, ← he]
  refine (add_le_add (beta_half_integral (by norm_num) (by norm_num))
    (beta_half_integral (by norm_num) (by norm_num))).trans ?_
  norm_num [M]

def betaCenter := M * Real.log (1/4)
def betaScale := exp (-(Real.log (1/4))/5)
def radialGaussian (s : ℝ) := level s ^ 3 / ((1/4:ℝ)+level s) * exp (-s)

lemma betaScale_pos : 0 < betaScale := exp_pos _

lemma betaScale_le : betaScale ≤ 1.32 := by
  have he : betaScale ^ 5 = 4 := by
    unfold betaScale
    rw [← exp_natCast_mul]
    norm_num
    rw [show (5:ℝ) * (-(log (1/4))/5) = -(log (1/4)) by ring,
      exp_neg, exp_log (by norm_num : (0:ℝ)<1/4)]
    norm_num
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by norm_num : (0:ℝ) ≤ 1.32)
  rw [he]
  norm_num

lemma shifted_gaussian (x : ℝ) : radialGaussian (x+betaCenter) = betaScale * betaModel (1/5) x := by
  have hs : exp ((-1/M)*x) * level (x+betaCenter) = 1/4 := by
    rw [level, ← exp_add, betaCenter,
      show (-1/M)*x + (x + M*log (1/4))/M = log (1/4) by unfold M; ring,
      exp_log (by norm_num : (0:ℝ)<1/4)]
  have ht : level (x+betaCenter)^2 * exp (-(x+betaCenter)) =
      betaScale * exp ((-(1/5)/M)*x) := by
    rw [level, betaScale, pow_two, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    unfold betaCenter M
    ring
  have hp := level_pos (x+betaCenter)
  unfold radialGaussian betaModel
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← ht]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (norm := ring) (level (x+betaCenter)^2 * exp (-(x+betaCenter))) * hs

lemma radialGaussian_integrable : Integrable radialGaussian := by
  have hc : Continuous radialGaussian := by
    unfold radialGaussian level
    fun_prop (disch := intros; positivity)
  apply ((measurePreserving_add_right volume betaCenter).integrable_comp
    hc.aestronglyMeasurable).mp
  simp only [Function.comp_def, shifted_gaussian]
  exact (beta_integrable (by norm_num : (0:ℝ) < 1/5) (by norm_num)).const_mul _

theorem radialGaussian_integral : (∫ s, radialGaussian s) ≤ M * 1.32 * 5.36 := by
  rw [← integral_add_right_eq_self radialGaussian betaCenter]
  simp_rw [shifted_gaussian, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left beta_integral_le betaScale_pos.le).trans ?_
  rw [mul_left_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left betaScale_le M_pos.le)
    (by norm_num)

end StrictPolya.Pressure
end
end

/-! ## Gaussian estimate in one distinguished direction -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

variable {d : ℕ} {Ω : Set (Ambient d)}

def shiftedNormal (r x : ℝ) : ℝ :=
  exp (-((2*x*r+r^2)/M)) * exp (-(x^2))

lemma shiftedNormal_eq (r x : ℝ) :
    shiftedNormal r x = exp (-(30/121) * r^2) * exp (-(1:ℝ) * (x+r/M)^2) := by
  rw [shiftedNormal, ← exp_add, ← exp_add]
  congr 1
  unfold M
  ring

lemma shiftedNormal_integrable (r : ℝ) : Integrable (shiftedNormal r) := by
  have hi := integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)
  have h := ((measurePreserving_add_right volume (r/M)).integrable_comp
    hi.aestronglyMeasurable).mpr hi
  exact (h.const_mul _).congr (Eventually.of_forall fun x => (shiftedNormal_eq r x).symm)

lemma shiftedNormal_integral (r : ℝ) :
    (∫ x, shiftedNormal r x) = exp (-(30/121)*r^2) * Real.sqrt π := by
  simp_rw [shiftedNormal_eq]
  rw [integral_const_mul, integral_add_right_eq_self
    (fun x : ℝ => exp (-(1:ℝ) * x^2)), integral_gaussian, div_one]

def directionalDensity (r s x : ℝ) : ℝ :=
  level s ^ 3 / ((1/4:ℝ) + level s) * exp (-((2*x*r+r^2)/M))

lemma directionalDensity_nonneg (r s x : ℝ) : 0 ≤ directionalDensity r s x := by
  have := level_pos s
  unfold directionalDensity
  positivity

lemma directionalDensity_measurable (r : ℝ) :
    Measurable (Function.uncurry (directionalDensity r)) := by
  unfold Function.uncurry directionalDensity level
  fun_prop

lemma directionalDensity_product (r : ℝ) (u : ℝ × ℝ) :
    directionalDensity r u.1 u.2 * exp (-u.1-u.2^2) =
      radialGaussian u.1 * shiftedNormal r u.2 := by
  rw [sub_eq_add_neg, exp_add]
  unfold directionalDensity radialGaussian shiftedNormal
  ring

lemma directionalDensity_integrable (r : ℝ) :
    Integrable (fun u : ℝ × ℝ => directionalDensity r u.1 u.2 * exp (-u.1-u.2^2)) := by
  simp_rw [directionalDensity_product]
  exact radialGaussian_integrable.mul_prod (shiftedNormal_integrable r)

lemma directionalDensity_integral (r : ℝ) :
    (∫ u : ℝ × ℝ, directionalDensity r u.1 u.2 * exp (-u.1-u.2^2)) ≤
      M * 1.32 * 5.36 * (exp (-(30/121)*r^2) * Real.sqrt π) := by
  simp_rw [directionalDensity_product]
  rw [MeasureTheory.Measure.volume_eq_prod, integral_prod_mul, shiftedNormal_integral]
  exact mul_le_mul_of_nonneg_right radialGaussian_integral (by positivity)

lemma directionalDensity_eq (η v : Ambient d) (hv : v ≠ 0) :
    directionalDensity ‖v‖ (radialGap η) ⟪η,(‖v‖:ℝ)⁻¹ • v⟫_ℝ =
      commutatorDensity (η+v) η := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have he : pressureSymbol (η+v) = pressureSymbol η *
      exp (-((2*⟪η,(‖v‖:ℝ)⁻¹ • v⟫_ℝ * ‖v‖+‖v‖^2)/M)) := by
    change exp (radialGap (η+v) / M) = exp (radialGap η / M) * _
    rw [← exp_add, radialGap, radialGap, norm_add_sq_real, real_inner_smul_right]
    congr 1
    field_simp
    ring
  rw [directionalDensity, commutatorDensity, he, show level (radialGap η) =
    pressureSymbol η from rfl]
  ring

theorem gaussian_density_lintegral (hd : 100000000 ≤ d) (v : Ambient d) (hv : v ≠ 0) :
    (∫⁻ η, ENNReal.ofReal (commutatorDensity (η+v) η) ∂angularFrequencyMeasure d) ≤
      ENNReal.ofReal (1.000001 * phaseDensity d * (M * 1.32 * 5.36) *
        exp (-(30/121)*‖v‖^2)) := by
  have hu : ‖(‖v‖:ℝ)⁻¹ • v‖ = 1 := by simpa using norm_smul_inv_norm (𝕜 := ℝ) hv
  have hi := radialGap_inner_integrable hd _ hu _ (directionalDensity_measurable ‖v‖)
    (directionalDensity_nonneg _) (directionalDensity_integrable _)
  have h := radialGap_inner_integral_le hd _ hu _ (directionalDensity_measurable ‖v‖)
    (directionalDensity_nonneg _) (directionalDensity_integrable _)
  simp_rw [fun η => directionalDensity_eq η v hv] at hi h
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun η => density_nonneg _ _)]
  apply ENNReal.ofReal_le_ofReal
  have hp := phaseDensity_nonneg d
  have hπ := Real.sqrt_pos.mpr pi_pos
  refine (h.trans (mul_le_mul_of_nonneg_left (directionalDensity_integral ‖v‖)
    (by positivity))).trans_eq ?_
  field_simp

end StrictPolya.Pressure
end
end

/-! ## Heat-loss control of the Gaussian commutator -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

variable {d : ℕ} {Ω : Set (Ambient d)}

def heatGap (τ : ℝ) (v : Ambient d) :=
  exp (-τ*‖v‖^2) - exp (-(1/4)*‖v‖^2)

lemma heatGap_nonneg {τ : ℝ} (ht : τ ≤ 0.0003) (v : Ambient d) : 0 ≤ heatGap τ v :=
  sub_nonneg.mpr (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))

lemma heatGap_comparison {τ y : ℝ} (ht : τ ≤ 0.0003) (hy : 0 ≤ y) :
    y * exp (-(30/121)*y) ≤ 4/0.9905 * (exp (-τ*y) - exp (-(1/4)*y)) := by
  have h₁ : exp (-(1/4)*y) ≤ exp (-(30/121)*y) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) hy)
  have h₂ := mul_le_mul_of_nonneg_right (add_one_le_exp ((30/121-τ)*y))
    (exp_pos (-(30/121)*y)).le
  rw [← exp_add, show (30/121-τ)*y+ -(30/121)*y = -τ*y by ring] at h₂
  have h₃ := mul_le_mul_of_nonneg_right
    (show (0.9905:ℝ)/4 ≤ 30/121-τ by linarith) (mul_nonneg hy
      (exp_pos (-(30/121)*y)).le)
  linarith

def commFactor : ℝ := 1.000001 * (M*1.32*5.36) * (4/0.9905)

lemma commFactor_pos : 0 < commFactor := by norm_num [commFactor,M]

lemma commFactor_le : (4.94:ℝ)/6 * 1.253 * commFactor ≤ 65 := by norm_num [commFactor,M]

lemma shifted_energy_le (hd : 100000000 ≤ d) {τ : ℝ} (ht : τ ≤ 0.0003) (v : Ambient d) :
    ENNReal.ofReal (‖v‖^2) *
      (∫⁻ η, ENNReal.ofReal (commutatorDensity (η+v) η) ∂angularFrequencyMeasure d) ≤
    ENNReal.ofReal (commFactor * phaseDensity d * heatGap τ v) := by
  by_cases hv : v = 0
  · simp [hv]
  refine (mul_le_mul_right (gaussian_density_lintegral hd v hv) _).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hp := phaseDensity_nonneg d
  have hm := M_pos
  have h := mul_le_mul_of_nonneg_left (heatGap_comparison ht (sq_nonneg ‖v‖))
    (show 0 ≤ 1.000001 * phaseDensity d * (M*1.32*5.36) by positivity)
  unfold commFactor heatGap
  convert h using 1 <;> ring

lemma heatGap_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    {τ : ℝ} (ht : 0 < τ) :
    Integrable (fun v => ‖domainFourierIndicator Ω v‖^2 * heatGap τ v)
      (angularFrequencyMeasure d) := by
  refine ((integrable_heatLoss hs hf (show (0:ℝ) ≤ 1/4 by norm_num)).sub
    (integrable_heatLoss hs hf ht.le)).congr (Eventually.of_forall fun v => ?_)
  simp only [heatGap,Pi.sub_apply]
  ring

lemma heatGap_integral (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    {τ : ℝ} (ht : 0 < τ) :
    phaseDensity d * (∫ v, ‖domainFourierIndicator Ω v‖^2 * heatGap τ v
      ∂angularFrequencyMeasure d) = heatLoss Ω (1/4) - heatLoss Ω τ := by
  rw [heatLoss, heatLoss, ← mul_sub,
    ← integral_sub (integrable_heatLoss hs hf (by norm_num)) (integrable_heatLoss hs hf ht.le)]
  apply congrArg
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by
    unfold heatGap
    ring

lemma heatGap_weighted_le (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 0.0003) :
    (∫⁻ v, ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2) *
      (ENNReal.ofReal (‖v‖^2) *
        ∫⁻ η, ENNReal.ofReal (commutatorDensity (η+v) η) ∂angularFrequencyMeasure d)
      ∂angularFrequencyMeasure d) ≤
    ENNReal.ofReal (commFactor * (heatLoss Ω (1/4) - heatLoss Ω τ)) := by
  have hp := mul_nonneg commFactor_pos.le (phaseDensity_nonneg d)
  rw [← heatGap_integral hs hf ht, ← mul_assoc, ENNReal.ofReal_mul hp,
    ofReal_integral_eq_lintegral_ofReal (heatGap_integrable hs hf ht)
      (Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (heatGap_nonneg ht' v)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  dsimp only
  rw [ENNReal.ofReal_mul (sq_nonneg _), mul_left_comm (ENNReal.ofReal (commFactor * phaseDensity d)),
    ← ENNReal.ofReal_mul hp]
  exact mul_le_mul_right (shifted_energy_le hd ht' v) _

/-- The commutator is bounded by the part of the heat loss above scale τ. -/
theorem commutator_energy_le (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 0.0003) :
    (4.94:ℝ)/6 * (∑ i ∈ high hs, commutatorEnergy i) ≤
      65 * (heatLoss Ω (1/4) - heatLoss Ω τ) := by
  have hf : volume Ω < ⊤ := by simpa using measure_lt_top (volume.restrict Ω) Set.univ
  have hn := sub_nonneg.mpr (heatLoss_mono hs hf ht.le
    (show τ ≤ 1/4 by linarith))
  have h := (commutator_translated hs).trans
    (mul_le_mul_right (heatGap_weighted_le hd hs hf ht ht') _)
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1.253),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
      (mul_nonneg commFactor_pos.le hn))] at h
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4.94/6)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right commFactor_le hn

end StrictPolya.Pressure
end
end

/-! ## Averaging the spectral commutators with multiplicity -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

variable {d : ℕ} {Ω : Set (Ambient d)}
variable [IsFiniteMeasure (volume.restrict Ω)] {hs : MeasurableSet Ω}

def oriented (h q : ℝ) (i k : Idx hs) :=
  scaleWeight h q *
    (ordered ((d:ℝ)/2) (logLevel q) q (eig i) (eig k) - pairFactor h * (eig i-eig k)^2) *
      entry i k

def residual (h : ℝ) (i k : Idx hs) (q : ℝ) :=
  pairResidual ((d:ℝ)/2) h (max (eig i) (eig k)) (min (eig i) (eig k)) q * entry i k

lemma oriented_sum (hb : Bornology.IsBounded Ω) {i : Idx hs} (hi : i ∈ high hs)
    (h q : ℝ) :
    HasSum (oriented h q i) (scaleWeight h q *
      (virialTerm ((d:ℝ)/2) (logLevel q) q i - pairFactor h * commutatorEnergy i)) := by
  have hp := high_pos _ hi
  refine (((entry_virial hb hp ((d:ℝ)/2) (logLevel q) q).sub
    ((commutator_sum hp).mul_left (pairFactor h))).mul_left (scaleWeight h q)).congr_fun ?_
  intro k
  unfold oriented
  ring

lemma oriented_tail (hd : 100000000 ≤ d) {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022)
    {i k : Idx hs} (hk : k ∉ high hs) (q : ℝ) : oriented h q i k ≤ 0 := by
  unfold oriented
  by_cases hq : q ∈ window h
  · have hz : eig k < 0.99 := lt_of_not_ge (mt mem_high.mpr hk)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (scaleWeight_nonneg hh q)
        (sub_nonpos.mpr (ordered_low (half_dimension hd) hh hu hq (eig_nonneg k) hz)))
      (entry_nonneg _ _)
  · rw [scaleWeight_eq_zero hq,zero_mul,zero_mul]

lemma oriented_pair_le (hd : 100000000 ≤ d) (hb : Bornology.IsBounded Ω)
    {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022)
    {i k : Idx hs} (hi : i ∈ high hs) (hk : k ∈ high hs) (q : ℝ) :
    oriented h q i k + oriented h q k i ≤ residual h i k q := by
  have hi' := high_pos _ hi
  have hk' := high_pos _ hk
  unfold oriented residual
  rw [entry_symm hk' hi', ← add_mul]
  rcases lt_trichotomy (eig k) (eig i) with h | he | h
  · rw [max_eq_left h.le,min_eq_right h.le]
    exact mul_le_mul_of_nonneg_right (le_pairResidual (half_dimension hd) hh hu h q)
      (entry_nonneg _ _)
  · rw [entry_zero_of_eq hb hi' he,mul_zero,mul_zero]
  · rw [max_eq_right h.le,min_eq_left h.le,add_comm]
    exact mul_le_mul_of_nonneg_right (le_pairResidual (half_dimension hd) hh hu h q)
      (entry_nonneg _ _)

def totalResidual (hs : MeasurableSet Ω) (h q : ℝ) :=
  (1/2:ℝ) * ∑ i ∈ high hs, ∑ k ∈ high hs, residual h i k q

lemma residual_integrable {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) (i k : Idx hs) :
    Integrable (residual h i k) :=
  (pairResidual_integrable hh hu _ _ _).mul_const _

lemma residual_integral {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) (i k : Idx hs) :
    (∫ q, residual h i k q) ≤ 0 := by
  unfold residual
  rw [integral_mul_const]
  apply mul_nonpos_of_nonpos_of_nonneg _ (entry_nonneg _ _)
  exact pairResidual_integral hh hu _ min_le_max

lemma totalResidual_integrable (hs : MeasurableSet Ω) {h : ℝ}
    (hh : 0 < h) (hu : h ≤ 0.0022) : Integrable (totalResidual hs h) :=
  (integrable_finsetSum (high hs) (fun i _ =>
    integrable_finsetSum (high hs) (fun k _ => residual_integrable hh hu i k))).const_mul _

lemma totalResidual_integral (hs : MeasurableSet Ω) {h : ℝ}
    (hh : 0 < h) (hu : h ≤ 0.0022) : (∫ q, totalResidual hs h q) ≤ 0 := by
  unfold totalResidual
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun k _ => residual_integrable hh hu i k))]
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
  apply Finset.sum_nonpos
  intro i _
  rw [integral_finsetSum _ (fun k _ => residual_integrable hh hu i k)]
  exact Finset.sum_nonpos fun k _ => residual_integral hh hu i k

theorem virial_sum_le (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) (q : ℝ) :
    scaleWeight h q * ((∑ i ∈ high hs, virialTerm ((d:ℝ)/2) (logLevel q) q i) -
      pairFactor h * ∑ i ∈ high hs, commutatorEnergy i) ≤ totalResidual hs h q := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have ht := Finset.sum_le_sum (s := high hs) (fun i hi =>
    sum_tail_le (high hs) (oriented_sum hb hi h q) (fun _ hk => oriented_tail hd hh hu hk q))
  refine ht.trans ?_
  rw [double_sum_pair]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk =>
    oriented_pair_le hd hb hh hu hi hk q

end StrictPolya.Pressure
end
end

/-! ## Averaged pressure for the compressed Gaussian multiplier -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

open Set
variable {d : ℕ} {Ω : Set (Ambient d)}

def countingError (hs : MeasurableSet Ω) (ℓ : ℝ) :=
  (compactInclusiveCount (domainMultiplierCompression hs (symbolTop d)) (level ℓ) : ℝ) -
    weylTerm Ω ((d:ℝ)/2 - ℓ)

lemma weighted_cut_integrable {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) (y : ℝ) :
    Integrable (fun q => scaleWeight h q * cut q y) := by
  refine ((scaleWeight_integrable hh hu).indicator (measurableSet_Iic (a := y))).congr
    (Eventually.of_forall fun q => ?_)
  dsimp only
  by_cases hq : q ≤ y
  · rw [indicator_of_mem (mem_Iic.mpr hq), cut_of_le hq, mul_one]
  · rw [indicator_of_notMem (mt mem_Iic.mp hq), cut_of_lt (lt_of_not_ge hq), mul_zero]

lemma weighted_count_integrable (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) :
    Integrable (fun q => scaleWeight h q *
      (compactInclusiveCount (domainMultiplierCompression hs (symbolTop d))
        (level (logLevel q)) : ℝ)) := by
  refine (integrable_finsetSum (high hs) (fun i _ => weighted_cut_integrable hh hu (eig i))).congr
    (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  by_cases hq : q ∈ window h
  · rw [level_logLevel (window_pos hq), count_eq_sum hs
      ((by norm_num : (0.99:ℝ) ≤ 0.999).trans (window_lower hu hq))]
  · rw [scaleWeight_eq_zero hq, zero_mul, zero_mul]

lemma weighted_weyl_integrable (Ω : Set (Ambient d)) {h : ℝ}
    (hh : 0 < h) (hu : h ≤ 0.0022) :
    Integrable (fun q => scaleWeight h q * weylTerm Ω ((d:ℝ)/2 - logLevel q)) := by
  have hl : ContinuousOn logLevel (window h) :=
    fun q hq => (hasDerivAt_logLevel (window_pos hq)).continuousAt.continuousWithinAt
  have hr := Real.continuous_rpow_const (show 0 ≤ (d:ℝ)/2 by positivity)
  have hw : ContinuousOn (fun q => weylTerm Ω ((d:ℝ)/2 - logLevel q)) (window h) := by
    unfold weylTerm
    exact (continuousOn_const.mul (hr.comp_continuousOn (continuousOn_const.sub hl))).div_const _
  apply ((scaleWeight_integrable hh hu).integrableOn.mul_continuousOn hw
    isCompact_Icc).integrable_of_forall_notMem_eq_zero
  intro q hq
  rw [scaleWeight_eq_zero hq, zero_mul]

lemma scaled_error_integrable (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {h : ℝ} (hh : 0 < h) (hu : h ≤ 0.0022) :
    Integrable (fun q => scaleWeight h q * countingError hs (logLevel q)) := by
  unfold countingError
  simp only [mul_sub]
  exact (weighted_count_integrable hs hh hu).sub (weighted_weyl_integrable Ω hh hu)

lemma quadratic_budget_le (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {h τ : ℝ}
    (hh : 0 < h) (ht : 0 < τ) (ht' : τ ≤ 0.0003) :
    (pairFactor h * ∑ i ∈ high hs, commutatorEnergy i) / ((d:ℝ)/2) ≤
      65 / ((d:ℝ)*h^2) * (heatLoss Ω (1/4) - heatLoss Ω τ) := by
  have hd' : 0 < d := by omega
  have hc := commutator_energy_le hd hs ht ht'
  refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right hc
    (show 0 ≤ (d:ℝ)*h^2 by positivity)) (le_of_eq ?_))
  · unfold pairFactor
    exact le_of_eq (by field_simp; ring)
  · ring

lemma weighted_counting_le (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (hb : Bornology.IsBounded Ω) {h τ : ℝ}
    (hh : 0 < h) (hu : h ≤ 0.0022) (ht : 0 < τ) (ht' : τ ≤ 0.0003) (q : ℝ) :
    scaleWeight h q * countingError hs (logLevel q) ≤ scaleWeight h q *
      (-0.9975 * heatLoss Ω (1/4) +
        65 / ((d:ℝ)*h^2) * (heatLoss Ω (1/4) - heatLoss Ω τ)) +
      totalResidual hs h q / ((d:ℝ)/2) := by
  have hp : 0 < (d:ℝ)/2 := by linarith [half_dimension hd]
  have ht₁ := div_le_div_of_nonneg_right (virial_sum_le hd hs hb hh hu q) hp.le
  have ht₂ := mul_le_mul_of_nonneg_left (quadratic_budget_le hd hs hh ht ht')
    (scaleWeight_nonneg hh q)
  by_cases hq : q ∈ window h
  · have hc := counting_le_virial hd hs ((window_logLevel hq).trans hu)
    dsimp only at hc
    unfold countingError
    rw [level_logLevel (window_pos hq)] at hc ⊢
    have ht₃ := mul_le_mul_of_nonneg_left hc (scaleWeight_nonneg hh q)
    linear_combination ht₁ + ht₂ + ht₃
  · rw [scaleWeight_eq_zero hq,zero_mul,zero_mul,zero_add]
    simpa only [scaleWeight_eq_zero hq,zero_mul,zero_div] using ht₁

/-- Integrability for the change of variables in the averaged pressure. -/
theorem averaged_pressure_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 0.0022) :
    Integrable (fun y => levelWeight h y *
      ((compactInclusiveCount (domainMultiplierCompression hs (symbolTop d))
        (level (levelInverse y)) : ℝ) - weylTerm Ω ((d:ℝ)/2 - levelInverse y))) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  exact (scale_integrable_iff hh hh' (countingError hs)).mpr (scaled_error_integrable hs hh hh')

/-- Averaged excess of the inclusive counting function of the compressed Gaussian multiplier. -/
theorem averaged_pressure (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) (hf : volume Ω < ⊤)
    {h τ : ℝ} (hh : 0 < h) (hh' : h ≤ 0.0022) (ht : 0 < τ) (ht' : τ ≤ 0.0003) :
    levelAverage h (fun _ ℓ =>
      (compactInclusiveCount (domainMultiplierCompression hs (symbolTop d)) (level ℓ) : ℝ)
        - weylTerm Ω ((d:ℝ)/2 - ℓ)) ≤
      -0.9975 * heatLoss Ω (1/4) +
        65 / ((d:ℝ)*h^2) * (heatLoss Ω (1/4) - heatLoss Ω τ) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let R := -0.9975 * heatLoss Ω (1/4) +
    65 / ((d:ℝ)*h^2) * (heatLoss Ω (1/4) - heatLoss Ω τ)
  have hw := (scaleWeight_integrable hh hh').mul_const R
  have hr := (totalResidual_integrable hs hh hh').div_const ((d:ℝ)/2)
  have he := integral_mono (scaled_error_integrable hs hh hh') (hw.add hr)
    (weighted_counting_le hd hs hb hh hh' ht ht')
  rw [integral_add' hw hr, integral_mul_const, integral_scaleWeight hh hh',
    one_mul, integral_div] at he
  change (∫ y, levelWeight h y * countingError hs (levelInverse y)) ≤ R
  rw [scale_integral hh hh' (countingError hs)]
  exact he.trans (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (totalResidual_integral hs hh hh') (by positivity)))

end StrictPolya.Pressure
end
end
