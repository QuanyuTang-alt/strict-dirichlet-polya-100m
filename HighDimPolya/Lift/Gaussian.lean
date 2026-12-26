/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Count
import Mathlib.Tactic

/-! # Retained directions and Gaussian shell estimates -/

/-! ## Radial envelope at the shifted lift midpoint

The constants in this pointwise envelope depend only on the profile
parameter. Integration over the retained coordinates is handled separately.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal

/-- The first q-size bound in the manuscript, uniform in the lift parameter. -/
lemma liftedProfile_size_le (t : ℝ) (B : {b : ℝ // 0 < b})
    (hB : (1:ℝ)/2 ≤ B.val) (s : ℝ) :
    liftedProfile t B s ≤ profile t + 2*max (-s) 0 := by
  by_cases hs : 0 ≤ s
  · have h := (strictAnti_liftedProfile t B).antitone hs
    rw [liftedProfile_zero] at h
    rw [max_eq_right (neg_nonpos.mpr hs),mul_zero,add_zero]
    exact h
  · have hs0 : 0 ≤ -s := neg_nonneg.mpr (le_of_not_ge hs)
    rw [max_eq_left hs0]
    unfold liftedProfile
    split
    · have ha : t-s/B.val ≤ t+2*(-s) := by
        have h := (div_le_iff₀ B.property).mpr
          (show -s ≤ 2*(-s)*B.val by nlinarith)
        rw [neg_div] at h
        linarith
      exact (strictMono_profile.monotone ha).trans (profile_add_nonneg_le t (by positivity))
    · rename_i hlarge
      let C : {b : ℝ // 1 ≤ b} := ⟨B.val,(lt_of_not_ge hlarge).le⟩
      have hpre : profile t ≤ profile (liftedParameter t C) :=
        strictMono_profile.monotone (liftedParameter_ge t C)
      have hq := profile_add_nonneg_le (liftedParameter t C) hs0
      rw [← sub_eq_add_neg] at hq
      have hmul := mul_le_mul_of_nonneg_left hq (profile_pos t).le
      have hsmall : largeLiftedProfile t C s ≤ profile t+(-s) := by
        unfold largeLiftedProfile
        apply (div_le_iff₀ (profile_pos _)).mpr
        nlinarith [hmul,mul_nonneg hs0 (sub_nonneg.mpr hpre)]
      change largeLiftedProfile t C s ≤ _
      linarith

lemma liftedProfile_positive_tail_le (t : ℝ) (B : {b : ℝ // 0 < b})
    {s : ℝ} (hs : 0 ≤ s) :
    liftedProfile t B s ≤ Real.exp (4*|t|+4*B.val/profileRatio t-4*s)/4 := by
  unfold liftedProfile
  split
  · rename_i hB
    have hsdiv : s ≤ s/B.val := by
      apply (le_div_iff₀ B.property).mpr
      exact mul_le_of_le_one_right hs hB
    have harg : t-s/B.val ≤ |t|-s := by linarith [le_abs_self t]
    apply ((strictMono_profile.monotone harg).trans (profile_le_exp_quarter _)).trans
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hpos : 0 ≤ 4*B.val/profileRatio t :=
      div_nonneg (mul_nonneg (by norm_num) B.property.le) (profileRatio_pos t).le
    exact Real.exp_le_exp.mpr (by linarith [hpos])
  · rename_i hB
    have h := largeLiftedProfile_le_exp t ⟨B.val,(lt_of_not_ge hB).le⟩ s
    apply h.trans
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.exp_le_exp.mpr (by
      dsimp only
      rw [mul_sub,← mul_div_assoc]
      linarith [abs_nonneg t])

def liftedEnvelopeConstant (t : ℝ) : ℝ := profile t+2+Real.exp (4*|t|)/4

lemma liftedEnvelopeConstant_pos (t : ℝ) : 0 < liftedEnvelopeConstant t := by
  have h := profile_pos t
  unfold liftedEnvelopeConstant
  positivity

def radialShellEnvelope (s : ℝ) : ℝ := (1+|s|)*Real.exp (-4*max s 0)

lemma radialShellEnvelope_pos (s : ℝ) : 0 < radialShellEnvelope s := by
  unfold radialShellEnvelope
  positivity

/-- A one-power version of the manuscript’s q-envelope, sufficient for the
literal q(ξ)q(η) perturbation moment. It is not the B-derivative estimate. -/
theorem liftedProfile_radial_envelope (t : ℝ) (B : {b : ℝ // 0 < b})
    (hB : (1:ℝ)/2 ≤ B.val) (s : ℝ) :
    liftedProfile t B s ≤ liftedEnvelopeConstant t *
      Real.exp (4*B.val/profileRatio t) * radialShellEnvelope s := by
  have he : 1 ≤ Real.exp (4*B.val/profileRatio t) :=
    Real.one_le_exp_iff.mpr
      (div_nonneg (mul_nonneg (by norm_num) B.property.le) (profileRatio_pos t).le)
  by_cases hs : s ≤ 0
  · rw [radialShellEnvelope,max_eq_right hs,mul_zero,Real.exp_zero,mul_one]
    have hq := liftedProfile_size_le t B hB s
    rw [max_eq_left (neg_nonneg.mpr hs)] at hq
    have hC : profile t+2*(-s) ≤ liftedEnvelopeConstant t*(1+|s|) := by
      rw [abs_of_nonpos hs]
      unfold liftedEnvelopeConstant
      nlinarith [profile_pos t,mul_nonneg (profile_pos t).le (neg_nonneg.mpr hs),
        Real.exp_pos (4*|t|),mul_nonneg (Real.exp_pos (4*|t|)).le (neg_nonneg.mpr hs)]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (liftedEnvelopeConstant_pos t).le)
      (show 0 ≤ 1+|s| by positivity)
    simp only [mul_one] at h
    exact hq.trans (hC.trans h)
  · have hs0 : 0 ≤ s := (lt_of_not_ge hs).le
    have hq := liftedProfile_positive_tail_le t B hs0
    have hC : Real.exp (4*|t|)/4 ≤ liftedEnvelopeConstant t := by
      unfold liftedEnvelopeConstant
      linarith [profile_pos t]
    have hq' : liftedProfile t B s ≤
        (Real.exp (4*|t|)/4)*Real.exp (4*B.val/profileRatio t)*Real.exp (-4*s) := by
      convert hq using 1
      rw [show 4*|t|+4*B.val/profileRatio t-4*s =
        (4*|t|+4*B.val/profileRatio t)+(-4*s) by ring,Real.exp_add,Real.exp_add]
      ring
    rw [radialShellEnvelope,max_eq_left hs0]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.exp_pos (4*B.val/profileRatio t)).le)
      (Real.exp_pos (-4*s)).le
    apply hq'.trans (h.trans _)
    have hb : 0 ≤ liftedEnvelopeConstant t*Real.exp (4*B.val/profileRatio t)*Real.exp (-4*s) :=
      mul_nonneg (mul_nonneg (liftedEnvelopeConstant_pos t).le
        (Real.exp_pos (4*B.val/profileRatio t)).le) (Real.exp_pos (-4*s)).le
    calc
      _ ≤ (liftedEnvelopeConstant t*Real.exp (4*B.val/profileRatio t)*Real.exp (-4*s)) *
          (1+|s|) := le_mul_of_one_le_right hb (by linarith [abs_nonneg s])
      _ = _ := by ring

lemma positive_parts_midpoint_le (x y : ℝ) :
    2*max ((x+y)/2) 0 ≤ max x 0+max y 0 := by
  by_cases h : (x+y)/2 ≤ 0
  · rw [max_eq_right h,mul_zero]
    positivity
  · rw [max_eq_left (le_of_not_ge h)]
    nlinarith [le_max_left x 0,le_max_left y 0]

/-- Polynomial factors at the two endpoints are absorbed by part of their
positive tails, leaving a genuine midpoint radial envelope. -/
theorem radialShellEnvelope_midpoint (x y : ℝ) :
    radialShellEnvelope x*radialShellEnvelope y ≤
      4*(1+|(x+y)/2|)^2*Real.exp (-4*max ((x+y)/2) 0) := by
  let S := (x+y)/2
  let P := max x 0+max y 0
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have habs : |x|+|y| = 2*P-2*S := by
    have he (z : ℝ) : |z| = 2*max z 0-z := by
      rcases le_total z 0 with hz | hz
      · rw [abs_of_nonpos hz,max_eq_right hz]
        ring
      · rw [abs_of_nonneg hz,max_eq_left hz]
        ring
    rw [he x,he y]
    dsimp [P,S]
    ring
  have hpoly : (1+|x|)*(1+|y|) ≤ 4*(1+|S|)^2*(1+P)^2 := by
    have hsum : 1+|x|+|y| ≤ 2*(1+|S|)*(1+P) := by
      nlinarith [habs,neg_le_abs S,mul_nonneg (abs_nonneg S) hP]
    have h1 : (1+|x|)*(1+|y|) ≤ (1+|x|+|y|)^2 := by
      nlinarith [abs_nonneg x,abs_nonneg y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|x|+|y|) hsum 2
    nlinarith only [h1,h2]
  have hexp : (1+P)^2*Real.exp (-4*P) ≤ Real.exp (-2*P) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+P)
      (show 1+P ≤ Real.exp P by simpa only [add_comm] using Real.add_one_le_exp P) 2
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-4*P)).le
    have he : Real.exp P^2*Real.exp (-4*P) = Real.exp (-2*P) := by
      rw [← Real.exp_natCast_mul,← Real.exp_add]
      congr 1
      ring
    exact h'.trans_eq he
  have hdecay : Real.exp (-2*P) ≤ Real.exp (-4*max S 0) :=
    Real.exp_le_exp.mpr (by nlinarith [positive_parts_midpoint_le x y])
  unfold radialShellEnvelope
  rw [mul_mul_mul_comm,← Real.exp_add]
  rw [show -4*max x 0+ -4*max y 0 = -4*P by dsimp [P]; ring]
  calc
    _ ≤ (4*(1+|S|)^2*(1+P)^2)*Real.exp (-4*P) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = (4*(1+|S|)^2)*((1+P)^2*Real.exp (-4*P)) := by ring
    _ ≤ (4*(1+|S|)^2)*Real.exp (-2*P) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hdecay (by positivity)

lemma gradientLiftWeight_midpoint {d K : ℕ} (R : ℝ)
    (e : Fin K → Fin d) (ξ v : Ambient d) :
    gradientLiftWeight R e ξ+gradientLiftWeight R e (ξ+v) =
      2*gradientLiftWeight R e (ξ+(1/2:ℝ) • v) +
        (∑ j : Fin K,⟪v,coordinate (e j)⟫_ℝ^2)/(4*R^2) := by
  have he : (∑ j : Fin K,⟪ξ,coordinate (e j)⟫_ℝ^2) +
      (∑ j : Fin K,⟪ξ+v,coordinate (e j)⟫_ℝ^2) =
      2*(∑ j : Fin K,⟪ξ+(1/2:ℝ) • v,coordinate (e j)⟫_ℝ^2) +
        (∑ j : Fin K,⟪v,coordinate (e j)⟫_ℝ^2)/2 := by
    simp only [← Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_add_left,inner_add_left,real_inner_smul_left]
    ring
  unfold gradientLiftWeight
  linear_combination he/(2*R^2)

def liftedMidpointMajorant {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (r ξ v : Ambient d) : ℝ :=
  let m := ξ+(1/2:ℝ) • v
  let S := ‖m+r‖^2-E+‖v‖^2/4
  4*(liftedEnvelopeConstant t)^2 *
    Real.exp (8*gradientLiftWeight R e m/profileRatio t+
      (∑ j : Fin K,⟪v,coordinate (e j)⟫_ℝ^2)/(R^2*profileRatio t)) *
    (1+|S|)^2*Real.exp (-4*max S 0)

set_option maxHeartbeats 800000 in
/-- Q_B endpoint product, with the midpoint B and the exact
projected displacement cost. No uniform integral estimate is assumed. -/
theorem liftedTrialSymbol_midpoint_product {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r ξ v : Ambient d) :
    liftedTrialSymbol E t R e r ξ*liftedTrialSymbol E t R e r (ξ+v) ≤
      liftedMidpointMajorant E t R e r ξ v := by
  let x := ‖ξ+r‖^2-E
  let y := ‖ξ+v+r‖^2-E
  have h1 := liftedProfile_radial_envelope t
    ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩
    (gradientLiftWeight_half_le R e ξ) x
  have h2 := liftedProfile_radial_envelope t
    ⟨gradientLiftWeight R e (ξ+v),gradientLiftWeight_pos R e (ξ+v)⟩
    (gradientLiftWeight_half_le R e (ξ+v)) y
  have hp := mul_le_mul h1 h2 (liftedProfile_pos t _ _).le
    (mul_nonneg (mul_nonneg (liftedEnvelopeConstant_pos t).le (Real.exp_pos _).le)
      (radialShellEnvelope_pos x).le)
  have hmid : (x+y)/2 = ‖ξ+(1/2:ℝ) • v+r‖^2-E+‖v‖^2/4 := by
    have h := norm_sq_midpoint_shift (ξ+r) v
    dsimp [x,y]
    rw [add_right_comm ξ v r]
    rw [add_right_comm ξ ((1/2:ℝ) • v) r]
    linarith only [h]
  have hB : 4*gradientLiftWeight R e ξ/profileRatio t+
      4*gradientLiftWeight R e (ξ+v)/profileRatio t =
      8*gradientLiftWeight R e (ξ+(1/2:ℝ) • v)/profileRatio t+
        (∑ j : Fin K,⟪v,coordinate (e j)⟫_ℝ^2)/(R^2*profileRatio t) := by
    have h := gradientLiftWeight_midpoint R e ξ v
    linear_combination 4*h/profileRatio t
  have h := mul_le_mul_of_nonneg_left (radialShellEnvelope_midpoint x y)
    (show 0 ≤ (liftedEnvelopeConstant t)^2 *
      Real.exp (4*gradientLiftWeight R e ξ/profileRatio t+
        4*gradientLiftWeight R e (ξ+v)/profileRatio t) by positivity)
  change liftedTrialSymbol E t R e r ξ*liftedTrialSymbol E t R e r (ξ+v) ≤ _
  apply hp.trans
  convert h using 1
  · rw [Real.exp_add]
    ring
  · rw [hmid,hB]
    unfold liftedMidpointMajorant
    dsimp only
    ring

set_option maxHeartbeats 800000 in
/-- The D energy uses the explicit midpoint bound. This is an
extended integral with no invented finite value or analytic estimate premise. -/
theorem shiftedTrialDifference_energy_le_midpoint {d K : ℕ}
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (r : Ambient d) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (shiftedTrialDifference hs E t R hR e r) b ≤
      ∫⁻ ξ,∫⁻ η, ENNReal.ofReal
        (liftedMidpointMajorant E t R e r ξ (η-ξ) *
          ‖ξ-η‖^4/(4*R^4)*‖domainFourierIndicator Ω (ξ-η)‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  apply (shiftedTrialDifference_energy_le_fourth_moment hs E t R hR e he r b).trans
  apply lintegral_mono
  intro ξ
  apply lintegral_mono
  intro η
  apply ENNReal.ofReal_le_ofReal
  have h := liftedTrialSymbol_midpoint_product E t R e r ξ (η-ξ)
  rw [add_sub_cancel] at h
  gcongr

end HighDimPolya

end
end

/-! ## Integration of the midpoint shell in the unretained coordinates

The integrals are proved integrable before using their Bochner values.
The common shell mass is independent of the dimension and the lift scale.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real

def midpointShell (s : ℝ) : ℝ := (1+|s|)^2*Real.exp (-4*max s 0)

lemma midpointShell_pos (s : ℝ) : 0 < midpointShell s := by
  unfold midpointShell
  positivity

lemma continuous_midpointShell : Continuous midpointShell := by
  unfold midpointShell
  fun_prop

lemma midpointShell_polynomial (s : ℝ) :
    (1+|s|)^2 ≤ 64*Real.exp (|s|/4) := by
  have h : 1+|s| ≤ 8*Real.exp (|s|/8) := by
    have := Real.add_one_le_exp (|s|/8)
    linarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|s|) h 2
  convert hp using 1
  rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
  congr 1 <;> ring_nf

/-- A Gaussian majorant for integrability only; no dimension-uniform
conclusion is inferred from its p-dependent prefactor. -/
lemma midpointShell_gaussian (s : ℝ) : midpointShell s ≤ 64*Real.exp (-s/4) := by
  have h := mul_le_mul_of_nonneg_right (midpointShell_polynomial s)
    (Real.exp_pos (-4*max s 0)).le
  unfold midpointShell
  apply h.trans
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  rcases le_total s 0 with hs | hs
  · rw [abs_of_nonpos hs, max_eq_right hs]
    linarith
  · rw [abs_of_nonneg hs, max_eq_left hs]
    linarith

def retainedShellEnvelope (s : ℝ) : ℝ :=
  if s ≤ 0 then 64*Real.exp (s/4) else 64*Real.exp (-s)

lemma retainedShellEnvelope_nonneg (s : ℝ) : 0 ≤ retainedShellEnvelope s := by
  unfold retainedShellEnvelope
  split <;> positivity

lemma integrable_retainedShellEnvelope : Integrable retainedShellEnvelope := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun s : ℝ => 64*Real.exp ((1/4)*s)) (Iic 0) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/4) 0).const_mul 64
    apply hi.congr_fun _ measurableSet_Iic
    intro s hs
    simp only [retainedShellEnvelope, ite_eq_left (show s ≤ 0 from hs)]
    congr 2
    ring
  · have hi : IntegrableOn (fun s : ℝ => 64*Real.exp (-s)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul 64
    apply hi.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [retainedShellEnvelope, ite_eq_right (not_le.mpr (show 0 < s from hs))]

def retainedShellMass : ℝ := ∫ s, retainedShellEnvelope s

lemma retainedShellMass_nonneg : 0 ≤ retainedShellMass :=
  integral_nonneg retainedShellEnvelope_nonneg

lemma exp_midpointShell_envelope {ρ : ℝ} (hlo : 1/2 ≤ ρ) (hhi : ρ ≤ 3/2) (s : ℝ) :
    Real.exp (ρ*s)*midpointShell s ≤ retainedShellEnvelope s := by
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (midpointShell_polynomial s)
      (Real.exp_pos (-4*max s 0)).le) (Real.exp_pos (ρ*s)).le
  unfold midpointShell
  apply h.trans
  rw [show Real.exp (ρ*s)*(64*Real.exp (|s|/4)*Real.exp (-4*max s 0)) =
      64*Real.exp (ρ*s+|s|/4-4*max s 0) by
        rw [show ρ*s+|s|/4-4*max s 0 = (ρ*s+|s|/4)+(-4*max s 0) by ring,
          Real.exp_add, Real.exp_add]; ring]
  unfold retainedShellEnvelope
  rcases le_total s 0 with hs | hs
  · rw [ite_eq_left hs, abs_of_nonpos hs, max_eq_right hs]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    nlinarith only [hs,hlo]
  · by_cases hz : s = 0
    · simp [hz]
    · have hspos : 0 < s := lt_of_le_of_ne hs (fun he => hz he.symm)
      rw [ite_eq_right (not_le.mpr hspos), abs_of_nonneg hs, max_eq_left hs]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      nlinarith only [hs,hhi]

lemma measurable_retainedRadialDensity (p : ℝ) (K : ℕ) :
    Measurable (retainedRadialDensity p K) := by
  unfold retainedRadialDensity
  exact measurable_const.mul (Measurable.ite measurableSet_Ioi
    ((measurable_id.div_const p).pow_const _) measurable_const)

lemma retainedDensity_midpointShell_le {p : ℝ} {K : ℕ}
    (h : (K:ℝ)/2+1 ≤ p) (hlo : 1/2 ≤ retainedRadialRate p K)
    (H u : ℝ) :
    retainedRadialDensity p K u*midpointShell (u-p+H) ≤
      Real.exp (-retainedRadialRate p K*H)*retainedShellEnvelope (u-p+H) := by
  have hρ := (retainedRadialDensity_envelope h u).2
  have hs := exp_midpointShell_envelope hlo
    (le_trans (retainedRadialRate_bounds h).2.le (by norm_num)) (u-p+H)
  apply (mul_le_mul_of_nonneg_right hρ (midpointShell_pos _).le).trans
  have he : Real.exp (retainedRadialRate p K*(u-p)) =
      Real.exp (-retainedRadialRate p K*H)*
        Real.exp (retainedRadialRate p K*(u-p+H)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

theorem retainedDensity_midpointShell_integral {p : ℝ} {K : ℕ}
    (h : (K:ℝ)/2+1 ≤ p) (hlo : 1/2 ≤ retainedRadialRate p K) (H : ℝ) :
    Integrable (fun u => retainedRadialDensity p K u*midpointShell (u-p+H)) ∧
    (∫ u, retainedRadialDensity p K u*midpointShell (u-p+H)) ≤
      Real.exp (-retainedRadialRate p K*H)*retainedShellMass := by
  have hi : Integrable (fun u : ℝ => retainedShellEnvelope (u-p+H)) := by
    simpa only [sub_eq_add_neg, add_assoc] using
      integrable_retainedShellEnvelope.comp_add_right (-p+H)
  have hm := hi.const_mul (Real.exp (-retainedRadialRate p K*H))
  have hactual : Integrable (fun u => retainedRadialDensity p K u*midpointShell (u-p+H)) := by
    apply hm.mono' (by
      exact ((measurable_retainedRadialDensity p K).mul
        (continuous_midpointShell.measurable.comp (by fun_prop))).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (mul_nonneg (retainedRadialDensity_envelope h u).1
        (midpointShell_pos _).le)]
      exact retainedDensity_midpointShell_le h hlo H u
  refine ⟨hactual, (integral_mono hactual hm (retainedDensity_midpointShell_le h hlo H)).trans_eq ?_⟩
  rw [integral_const_mul]
  have he := integral_add_right_eq_self retainedShellEnvelope (-p+H) (μ := volume)
  simpa only [retainedShellMass, sub_eq_add_neg, add_assoc] using congrArg
    (fun x : ℝ => Real.exp (-retainedRadialRate p K*H)*x) he

theorem integrable_angular_midpointShell {n : ℕ} (p H : ℝ) :
    Integrable (fun y : Ambient n => midpointShell (‖y‖^2-p+H))
      (angularFrequencyMeasure n) := by
  have hi := (integrable_angular_gaussian (d := n) (by norm_num : (0:ℝ) < 1/4)).const_mul
    (64*Real.exp ((p-H)/4))
  apply hi.mono' (continuous_midpointShell.comp (by fun_prop)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    change ‖midpointShell (‖y‖^2-p+H)‖ ≤
      64*Real.exp ((p-H)/4)*Real.exp (-(1/4:ℝ)*‖y‖^2)
    rw [Real.norm_of_nonneg (midpointShell_pos _).le]
    convert midpointShell_gaussian (‖y‖^2-p+H) using 1
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    ring_nf

/-- Unretained Euclidean integral, bounded by the full-dimensional
Weyl density and a fixed scalar mass. -/
theorem angular_midpointShell_retained_bound {n K : ℕ} (hn : 0 < n)
    (hlo : 1/2 ≤ retainedRadialRate (((n+K:ℕ):ℝ)/2) K) (H : ℝ) :
    (∫ y : Ambient n, midpointShell (‖y‖^2-((n+K:ℕ):ℝ)/2+H)
      ∂angularFrequencyMeasure n) ≤
      (radialWeylDensity (n+K)*(2*π)^K/Real.sqrt π^K)*
        (Real.exp (-retainedRadialRate (((n+K:ℕ):ℝ)/2) K*H)*retainedShellMass) := by
  have hp : 0 < ((n+K:ℕ):ℝ)/2 := by positivity
  have h : (K:ℝ)/2+1 ≤ ((n+K:ℕ):ℝ)/2 := by
    unfold retainedRadialRate at hlo
    have hh : ((K:ℝ)/2+1)/(((n+K:ℕ):ℝ)/2) ≤ 1 := by linarith
    exact (div_le_one hp).mp hh
  rw [angular_integral_retainedRadialDensity (K := K) hn
    (fun u => midpointShell (u-((n+K:ℕ):ℝ)/2+H))]
  have hw := (radialWeylDensity_pos (show 0 < n+K by omega)).le
  exact mul_le_mul_of_nonneg_left (retainedDensity_midpointShell_integral h hlo H).2
    (by positivity)

end HighDimPolya

end
end

/-! ## The retained Gaussian normalization, uniformly in its dimension -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real

theorem normalized_retainedGaussian_integral (K : ℕ) {β : ℝ} (hβ : 0 < β) :
    (∫ z : Ambient K, Real.exp (-β*‖z‖^2))/Real.sqrt π^K =
      β^(-(K:ℝ)/2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hβ, finrank_euclideanSpace_fin]
  have he : Real.sqrt π^K = π^((K:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    congr 1
    ring
  rw [he, Real.div_rpow Real.pi_nonneg hβ.le]
  rw [show -(K:ℝ)/2 = -((K:ℝ)/2) by ring, Real.rpow_neg hβ.le]
  have hπ := (Real.rpow_pos_of_pos Real.pi_pos ((K:ℝ)/2)).ne'
  have hb := (Real.rpow_pos_of_pos hβ ((K:ℝ)/2)).ne'
  field_simp

lemma retainedGaussian_rpow_le {β C : ℝ} {K : ℕ}
    (hhalf : 1/2 ≤ β) (hone : β ≤ 1) (hcap : (K:ℝ)*(1-β) ≤ C) :
    β^(-(K:ℝ)/2) ≤ Real.exp C := by
  have hβ : 0 < β := by linarith
  have hlog : -Real.log β ≤ 2*(1-β) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hβ)
    rw [Real.log_inv] at h
    have hbound : β⁻¹-1 ≤ 2*(1-β) := by
      rw [show β⁻¹-1=(1-β)/β by field_simp]
      apply (div_le_iff₀ hβ).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hone) (show 0 ≤ 2*β-1 by linarith)]
    exact h.trans hbound
  rw [Real.rpow_def_of_pos hβ]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_right hlog (show 0 ≤ (K:ℝ)/2 by positivity)
  nlinarith only [hm,hcap]

theorem normalized_retainedGaussian_le {β C : ℝ} {K : ℕ}
    (hhalf : 1/2 ≤ β) (hone : β ≤ 1) (hcap : (K:ℝ)*(1-β) ≤ C) :
    (∫ z : Ambient K, Real.exp (-β*‖z‖^2))/Real.sqrt π^K ≤ Real.exp C := by
  rw [normalized_retainedGaussian_integral K (show 0 < β by linarith)]
  exact retainedGaussian_rpow_le hhalf hone hcap

end HighDimPolya

end
end

/-! ## Gaussian moments of the retained Euclidean radius

The integrals use Lebesgue measure and the manuscript's pi^(-K/2)
normalization. Gamma integration proves the moments; no moment bound or
probabilistic substitute is a premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real

lemma integrable_retainedGaussian_radius_pow {K : ℕ} (hK : 0 < K)
    {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    Integrable (fun z : Ambient K => (‖z‖^2)^m*Real.exp (-β*‖z‖^2)) := by
  have hdim : 0 < Module.finrank ℝ (Ambient K) := by simpa [Ambient] using hK
  let : Nontrivial (Ambient K) := Module.nontrivial_of_finrank_pos hdim
  rw [integrable_fun_norm_addHaar volume
    (f := fun x : ℝ => (x^2)^m*Real.exp (-β*x^2))]
  have hi := integrableOn_rpow_mul_exp_neg_mul_sq hβ
    (show (-1:ℝ) < ((K-1+2*m:ℕ):ℝ) by
      have : (0:ℝ) ≤ ((K-1+2*m:ℕ):ℝ) := by positivity
      linarith)
  apply hi.congr_fun _ measurableSet_Ioi
  intro x hx
  simp only [finrank_euclideanSpace_fin,smul_eq_mul]
  rw [Real.rpow_natCast,← pow_mul,pow_add,mul_assoc]

set_option maxHeartbeats 800000 in
lemma volume_integral_squaredRadius {K : ℕ} (hK : 0 < K) (g : ℝ → ℝ) :
    (∫ z : Ambient K, g (‖z‖^2)) =
      (Real.sqrt π^K/Real.Gamma ((K:ℝ)/2))*
        ∫ u in Ioi 0, u^((K:ℝ)/2-1)*g u := by
  let q : ℝ := (K:ℝ)/2
  have hq : 0 < q := by dsimp [q]; positivity
  have h := volume_integral_retainedRadialDensity (K := 0) hK g
  dsimp only at h
  simp only [add_zero,pow_zero,div_one] at h
  rw [h,← integral_const_mul,← integral_const_mul]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    change (unitBallVolume K*q^q)*(retainedRadialDensity q 0 u*g u) =
      (Ioi (0:ℝ)).indicator
        (fun u => (Real.sqrt π^K/Real.Gamma q)*(u^(q-1)*g u)) u
    by_cases hu : 0 < u
    · rw [indicator_of_mem hu]
      unfold retainedRadialDensity retainedGammaFactor
      simp only [ite_eq_left hu,Nat.cast_zero,zero_div,add_zero,sub_zero,
        Real.rpow_one]
      rw [unitBallVolume_gamma hK]
      change (Real.sqrt π^K/Real.Gamma (q+1)*q^q)*
        (Real.Gamma (q+1)/(q*Real.Gamma q)*(u/q)^(q-1)*g u) = _
      rw [Real.div_rpow hu.le hq.le,Real.Gamma_add_one hq.ne']
      have hpow : q^q = q^(q-1)*q := by
        rw [← Real.rpow_add_one hq.ne']
        congr 1
        ring
      rw [hpow]
      have hG := (Real.Gamma_pos_of_pos hq).ne'
      have hp := (Real.rpow_pos_of_pos hq (q-1)).ne'
      field_simp
    · rw [indicator_of_notMem hu]
      unfold retainedRadialDensity
      simp only [ite_eq_right hu,mul_zero,zero_mul]

/-- This is the normalized Euclidean integral, not a chosen
distribution or an arbitrary object with matching moments. -/
def retainedGaussianMoment (K : ℕ) (β : ℝ) (m : ℕ) : ℝ :=
  (∫ z : Ambient K, (‖z‖^2)^m*Real.exp (-β*‖z‖^2))/Real.sqrt π^K

set_option maxHeartbeats 800000 in
theorem retainedGaussianMoment_gamma {K : ℕ} (hK : 0 < K)
    {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    retainedGaussianMoment K β m =
      β^(-((K:ℝ)/2+(m:ℝ)))*
        Real.Gamma ((K:ℝ)/2+(m:ℝ))/Real.Gamma ((K:ℝ)/2) := by
  let q : ℝ := (K:ℝ)/2
  have hq : 0 < q := by dsimp [q]; positivity
  unfold retainedGaussianMoment
  rw [volume_integral_squaredRadius hK (fun u => u^m*Real.exp (-β*u))]
  have he : (∫ u in Ioi 0, u^(q-1)*(u^m*Real.exp (-β*u))) =
      ∫ u in Ioi 0, u^(q+(m:ℝ)-1)*Real.exp (-(β*u)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only
    rw [neg_mul,← mul_assoc,← Real.rpow_natCast,← Real.rpow_add hu]
    congr 2
    ring
  change ((Real.sqrt π^K/Real.Gamma q)*
    ∫ u in Ioi 0, u^(q-1)*(u^m*Real.exp (-β*u)))/Real.sqrt π^K = _
  rw [he,Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < q+(m:ℝ) by positivity) hβ]
  rw [one_div,Real.inv_rpow hβ.le,← Real.rpow_neg hβ.le]
  have hπ : Real.sqrt π^K ≠ 0 := by positivity
  dsimp [q]
  field_simp

lemma retainedGaussianMoment_zero {K : ℕ} {β : ℝ} (hβ : 0 < β) :
    retainedGaussianMoment K β 0 = β^(-(K:ℝ)/2) := by
  simp only [retainedGaussianMoment,pow_zero,one_mul]
  exact normalized_retainedGaussian_integral K hβ

set_option maxHeartbeats 800000 in
theorem retainedGaussianMoment_recurrence {K : ℕ} (hK : 0 < K)
    {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    β*retainedGaussianMoment K β (m+1) =
      ((K:ℝ)/2+(m:ℝ))*retainedGaussianMoment K β m := by
  rw [retainedGaussianMoment_gamma hK hβ,retainedGaussianMoment_gamma hK hβ]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [← add_assoc ((K:ℝ)/2) (m:ℝ) 1]
  rw [Real.Gamma_add_one (show (K:ℝ)/2+(m:ℝ) ≠ 0 by positivity)]
  have he : β^(-(((K:ℝ)/2+(m:ℝ))+1)) =
      β^(-((K:ℝ)/2+(m:ℝ)))*β⁻¹ := by
    rw [← Real.rpow_neg_one,← Real.rpow_add hβ]
    congr 1
    ring
  rw [he]
  have hG : Real.Gamma ((K:ℝ)/2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp

lemma retainedGaussianMoment_succ_eq {K : ℕ} (hK : 0 < K)
    {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    retainedGaussianMoment K β (m+1) =
      (((K:ℝ)/2+(m:ℝ))/β)*retainedGaussianMoment K β m := by
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hβ.ne').mpr
  have h := retainedGaussianMoment_recurrence hK hβ m
  convert h using 1; ring

lemma integrable_retainedGaussian_centered_fourth {K : ℕ} (hK : 0 < K)
    {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    Integrable (fun z : Ambient K => (‖z‖^2-a)^4*Real.exp (-β*‖z‖^2)) := by
  have hi := integrable_retainedGaussian_radius_pow hK hβ
  have h := (((hi 4).sub ((hi 3).const_mul (4*a))).add
    ((hi 2).const_mul (6*a^2))).sub ((hi 1).const_mul (4*a^3)) |>.add
    ((hi 0).const_mul (a^4))
  convert h using 1
  funext z
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

set_option maxHeartbeats 800000 in
lemma retainedGaussian_centered_fourth_expansion {K : ℕ} (hK : 0 < K)
    {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    (∫ z : Ambient K, (‖z‖^2-a)^4*Real.exp (-β*‖z‖^2))/Real.sqrt π^K =
      retainedGaussianMoment K β 4-4*a*retainedGaussianMoment K β 3+
        6*a^2*retainedGaussianMoment K β 2-
        4*a^3*retainedGaussianMoment K β 1+a^4*retainedGaussianMoment K β 0 := by
  have hi := integrable_retainedGaussian_radius_pow hK hβ
  have he : (fun z : Ambient K => (‖z‖^2-a)^4*Real.exp (-β*‖z‖^2)) =
      fun z => (‖z‖^2)^4*Real.exp (-β*‖z‖^2)-
        4*a*((‖z‖^2)^3*Real.exp (-β*‖z‖^2))+
        6*a^2*((‖z‖^2)^2*Real.exp (-β*‖z‖^2))-
        4*a^3*((‖z‖^2)^1*Real.exp (-β*‖z‖^2))+
        a^4*((‖z‖^2)^0*Real.exp (-β*‖z‖^2)) := by
    funext z
    ring
  have h43 := (hi 4).sub ((hi 3).const_mul (4*a))
  have h432 := h43.add ((hi 2).const_mul (6*a^2))
  have h4321 := h432.sub ((hi 1).const_mul (4*a^3))
  change Integrable (fun z : Ambient K =>
    (‖z‖^2)^4*Real.exp (-β*‖z‖^2)-
      4*a*((‖z‖^2)^3*Real.exp (-β*‖z‖^2))) at h43
  change Integrable (fun z : Ambient K =>
    (‖z‖^2)^4*Real.exp (-β*‖z‖^2)-
      4*a*((‖z‖^2)^3*Real.exp (-β*‖z‖^2))+
      6*a^2*((‖z‖^2)^2*Real.exp (-β*‖z‖^2))) at h432
  change Integrable (fun z : Ambient K =>
    (‖z‖^2)^4*Real.exp (-β*‖z‖^2)-
      4*a*((‖z‖^2)^3*Real.exp (-β*‖z‖^2))+
      6*a^2*((‖z‖^2)^2*Real.exp (-β*‖z‖^2))-
      4*a^3*((‖z‖^2)^1*Real.exp (-β*‖z‖^2))) at h4321
  rw [he,integral_add h4321 ((hi 0).const_mul (a^4)),
    integral_sub h432 ((hi 1).const_mul (4*a^3)),
    integral_add h43 ((hi 2).const_mul (6*a^2)),
    integral_sub (hi 4) ((hi 3).const_mul (4*a))]
  simp only [integral_const_mul,retainedGaussianMoment]
  ring

set_option maxHeartbeats 800000 in
/-- The centered fourth moment at the tilted Gaussian mean. -/
theorem retainedGaussian_fourth_at_mean {K : ℕ} (hK : 0 < K)
    {β : ℝ} (hβ : 0 < β) :
    (∫ z : Ambient K, (‖z‖^2-(K:ℝ)/(2*β))^4*
      Real.exp (-β*‖z‖^2))/Real.sqrt π^K =
        (3*((K:ℝ)/2)^2+6*((K:ℝ)/2))/β^4*β^(-(K:ℝ)/2) := by
  let q : ℝ := (K:ℝ)/2
  have h1 : retainedGaussianMoment K β 1 =
      (q/β)*retainedGaussianMoment K β 0 := by
    simpa [q] using retainedGaussianMoment_succ_eq hK hβ 0
  have h2 : retainedGaussianMoment K β 2 =
      ((q+1)/β)*retainedGaussianMoment K β 1 := by
    simpa [q] using retainedGaussianMoment_succ_eq hK hβ 1
  have h3 : retainedGaussianMoment K β 3 =
      ((q+2)/β)*retainedGaussianMoment K β 2 := by
    simpa [q] using retainedGaussianMoment_succ_eq hK hβ 2
  have h4 : retainedGaussianMoment K β 4 =
      ((q+3)/β)*retainedGaussianMoment K β 3 := by
    simpa [q] using retainedGaussianMoment_succ_eq hK hβ 3
  rw [retainedGaussian_centered_fourth_expansion hK hβ,h4,h3,h2,h1,
    retainedGaussianMoment_zero hβ]
  dsimp [q]
  field_simp
  ring

lemma real_add_fourth_le (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  convert (show Even 4 by decide).add_pow_le (a := x) (b := y) using 1; norm_num

set_option maxHeartbeats 800000 in
/-- A bound about K/2, retaining the exact tilt error and normalization. -/
theorem retainedGaussian_fourth_about_half_dimension {K : ℕ} (hK : 0 < K)
    {β : ℝ} (hβ : 0 < β) :
    (∫ z : Ambient K, (‖z‖^2-(K:ℝ)/2)^4*
      Real.exp (-β*‖z‖^2))/Real.sqrt π^K ≤
        8*((3*((K:ℝ)/2)^2+6*((K:ℝ)/2))/β^4+
          ((K:ℝ)/(2*β)-(K:ℝ)/2)^4)*β^(-(K:ℝ)/2) := by
  have hc := integrable_retainedGaussian_centered_fourth hK hβ ((K:ℝ)/(2*β))
  have h0 := integrable_retainedGaussian_radius_pow hK hβ 0
  simp only [pow_zero,one_mul] at h0
  have hg := (hc.add (h0.const_mul (((K:ℝ)/(2*β)-(K:ℝ)/2)^4))).const_mul 8
  have hp (z : Ambient K) :
      (‖z‖^2-(K:ℝ)/2)^4*Real.exp (-β*‖z‖^2) ≤
        8*((‖z‖^2-(K:ℝ)/(2*β))^4+
          ((K:ℝ)/(2*β)-(K:ℝ)/2)^4)*Real.exp (-β*‖z‖^2) := by
    have h := real_add_fourth_le (‖z‖^2-(K:ℝ)/(2*β))
      ((K:ℝ)/(2*β)-(K:ℝ)/2)
    rw [sub_add_sub_cancel] at h
    exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  have hm := div_le_div_of_nonneg_right
    (integral_mono (integrable_retainedGaussian_centered_fourth hK hβ ((K:ℝ)/2))
      hg (fun z => by
        convert hp z using 1; dsimp only [Pi.add_apply]; ring))
    (show 0 ≤ Real.sqrt π^K by positivity)
  apply hm.trans_eq
  dsimp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hc
    (h0.const_mul (((K:ℝ)/(2*β)-(K:ℝ)/2)^4)),integral_const_mul]
  have hc' := retainedGaussian_fourth_at_mean hK hβ
  have h0' := normalized_retainedGaussian_integral K hβ
  calc
    _ = 8*((∫ z : Ambient K, (‖z‖^2-(K:ℝ)/(2*β))^4*
        Real.exp (-β*‖z‖^2))/Real.sqrt π^K+
        ((K:ℝ)/(2*β)-(K:ℝ)/2)^4*
          ((∫ z : Ambient K, Real.exp (-β*‖z‖^2))/Real.sqrt π^K)) := by ring
    _ = _ := by rw [hc',h0']; ring

end HighDimPolya

end
end

/-! ## Dimension-uniform concentration of the retained radius

The scalar cap K(1-beta) <= C controls the Gaussian normalization and the
shift of its mean. These conditions will be supplied by the actual
retained-density rate and exponential tilt.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace

lemma retainedGaussian_radius_fourth_eq {K : ℕ} (hK : 0 < K)
    {β : ℝ} (hβ : 0 < β) :
    retainedGaussianMoment K β 2 =
      ((K:ℝ)/2)*((K:ℝ)/2+1)/β^2*β^(-(K:ℝ)/2) := by
  rw [retainedGaussianMoment_succ_eq hK hβ 1,
    retainedGaussianMoment_succ_eq hK hβ 0,retainedGaussianMoment_zero hβ]
  simp only [Nat.cast_zero,Nat.cast_one,add_zero]
  ring

set_option maxHeartbeats 800000 in
lemma retainedGaussian_radius_fourth_le {K : ℕ} (hK : 1 ≤ K)
    {β C : ℝ} (hhalf : 1/2 ≤ β) (hone : β ≤ 1)
    (hcap : (K:ℝ)*(1-β) ≤ C) :
    retainedGaussianMoment K β 2 ≤ 3*(K:ℝ)^2*Real.exp C := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hβ : 0 < β := by linarith only [hhalf]
  rw [retainedGaussian_radius_fourth_eq (by omega) hβ]
  have hb : (1:ℝ)/4 ≤ β^2 := by nlinarith only [hhalf]
  have hcoef : ((K:ℝ)/2)*((K:ℝ)/2+1)/β^2 ≤ 3*(K:ℝ)^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hβ)).mpr
    have hm := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ 3*(K:ℝ)^2 by positivity)
    nlinarith only [hm,hk]
  exact mul_le_mul hcoef (retainedGaussian_rpow_le hhalf hone hcap)
    (Real.rpow_pos_of_pos hβ _).le (by positivity)

set_option maxHeartbeats 800000 in
theorem retainedGaussian_centered_fourth_le {K : ℕ} (hK : 1 ≤ K)
    {β C : ℝ} (hhalf : 1/2 ≤ β) (hone : β ≤ 1)
    (hcap : (K:ℝ)*(1-β) ≤ C) :
    (∫ z : Ambient K, (‖z‖^2-(K:ℝ)/2)^4*
      Real.exp (-β*‖z‖^2))/Real.sqrt π^K ≤
        8*(64+C^4)*Real.exp C*(K:ℝ)^2 := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hβ : 0 < β := by linarith only [hhalf]
  have hC : 0 ≤ C := (mul_nonneg (by positivity) (sub_nonneg.mpr hone)).trans hcap
  have hd0 : 0 ≤ (K:ℝ)/(2*β)-(K:ℝ)/2 := by
    have h := (div_le_div_of_nonneg_left (show 0 ≤ (K:ℝ) by positivity)
      (mul_pos (by norm_num) hβ) (show 2*β ≤ 2 by linarith only [hone]))
    linarith only [h]
  have hdeq : (K:ℝ)/(2*β)-(K:ℝ)/2 = (K:ℝ)*(1-β)/(2*β) := by
    field_simp
  have hdC : (K:ℝ)/(2*β)-(K:ℝ)/2 ≤ C := by
    rw [hdeq]
    apply (div_le_iff₀ (mul_pos (by norm_num) hβ)).mpr
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ 2*β by linarith only [hhalf]) hC
    linarith only [hm,hcap]
  have hd4 := pow_le_pow_left₀ hd0 hdC 4
  have hb4 : (1:ℝ)/16 ≤ β^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hhalf 4
    norm_num at h
    exact h
  have hcoef : (3*((K:ℝ)/2)^2+6*((K:ℝ)/2))/β^4 ≤ 64*(K:ℝ)^2 := by
    apply (div_le_iff₀ (pow_pos hβ 4)).mpr
    have hm := mul_le_mul_of_nonneg_left hb4
      (show 0 ≤ 64*(K:ℝ)^2 by positivity)
    nlinarith only [hm,hk]
  have hk2 : 1 ≤ (K:ℝ)^2 := by nlinarith only [hk]
  have hC4 := mul_le_mul_of_nonneg_left hk2 (pow_nonneg hC 4)
  have hsum : (3*((K:ℝ)/2)^2+6*((K:ℝ)/2))/β^4+
      ((K:ℝ)/(2*β)-(K:ℝ)/2)^4 ≤ (64+C^4)*(K:ℝ)^2 := by
    nlinarith only [hcoef,hd4,hC4]
  have hu := retainedGaussian_fourth_about_half_dimension (K := K) (by omega) hβ
  apply hu.trans
  have hm := mul_le_mul
    (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 8))
    (retainedGaussian_rpow_le hhalf hone hcap) (Real.rpow_pos_of_pos hβ _).le
    (show 0 ≤ 8*((64+C^4)*(K:ℝ)^2) by positivity)
  convert hm using 1; ring

lemma real_add_three_fourth_le (x y z : ℝ) :
    (x+y+z)^4 ≤ 64*(x^4+y^4+z^4) := by
  have h1 := real_add_fourth_le (x+y) z
  have h2 := real_add_fourth_le x y
  nlinarith only [h1,h2,pow_nonneg (abs_nonneg z) 4,show 0 ≤ z^4 by positivity]

lemma shifted_radius_fourth_bound {K : ℕ} (z r : Ambient K) (a : ℝ) :
    (‖z-r‖^2-a)^4 ≤
      64*((‖z‖^2-a)^4+16*(‖z‖^2)^2*(‖r‖^2)^2+(‖r‖^2)^4) := by
  have hc := norm_inner_le_norm (𝕜 := ℝ) z r
  rw [Real.norm_eq_abs] at hc
  have hc4 := pow_le_pow_left₀ (abs_nonneg _) hc 4
  rw [← abs_pow,abs_of_nonneg (show 0 ≤ ⟪z,r⟫_ℝ^4 by positivity),mul_pow] at hc4
  have h := real_add_three_fourth_le (‖z‖^2-a) (-2*⟪z,r⟫_ℝ) (‖r‖^2)
  rw [norm_sub_sq_real]
  nlinarith only [h,hc4]

def retainedGaussianShiftConstant (C : ℝ) : ℝ :=
  64*(8*(64+C^4)+49)*Real.exp C

lemma retainedGaussianShiftConstant_pos (C : ℝ) :
    0 < retainedGaussianShiftConstant C := by
  unfold retainedGaussianShiftConstant
  positivity

set_option maxHeartbeats 1000000 in
/-- Translated fourth moment, with a constant independent of K
and of the translation under its structural size bound. -/
theorem retainedGaussian_shifted_fourth_le {K : ℕ} (hK : 1 ≤ K)
    {β C : ℝ} (hhalf : 1/2 ≤ β) (hone : β ≤ 1)
    (hcap : (K:ℝ)*(1-β) ≤ C) (r : Ambient K) (hr : ‖r‖^2 ≤ 1/(K:ℝ)) :
    let F := fun z : Ambient K => (‖z-r‖^2-(K:ℝ)/2)^4*Real.exp (-β*‖z‖^2)
    Integrable F ∧ (∫ z,F z)/Real.sqrt π^K ≤
      retainedGaussianShiftConstant C*(K:ℝ)^2 := by
  dsimp only
  let k : ℝ := K
  let q := k/2
  let F := fun z : Ambient K => (‖z-r‖^2-q)^4*Real.exp (-β*‖z‖^2)
  let G := fun z : Ambient K => 64*((‖z‖^2-q)^4*Real.exp (-β*‖z‖^2)+
    (16*(‖r‖^2)^2)*((‖z‖^2)^2*Real.exp (-β*‖z‖^2))+
    (‖r‖^2)^4*Real.exp (-β*‖z‖^2))
  have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast hK
  have hk0 : 0 < k := by linarith only [hk]
  have hβ : 0 < β := by linarith only [hhalf]
  have hc := integrable_retainedGaussian_centered_fourth (K := K) (by omega) hβ q
  have h2 := (integrable_retainedGaussian_radius_pow (K := K) (by omega) hβ 2).const_mul
    (16*(‖r‖^2)^2)
  have h0 := (integrable_retainedGaussian_radius_pow (K := K) (by omega) hβ 0)
  simp only [pow_zero,one_mul] at h0
  have h0r := h0.const_mul ((‖r‖^2)^4)
  have hsum := hc.add h2
  change Integrable (fun z : Ambient K =>
    (‖z‖^2-q)^4*Real.exp (-β*‖z‖^2)+
      (16*(‖r‖^2)^2)*((‖z‖^2)^2*Real.exp (-β*‖z‖^2))) at hsum
  have hGi : Integrable G := (hsum.add h0r).const_mul 64
  have hFG (z : Ambient K) : F z ≤ G z := by
    have h := mul_le_mul_of_nonneg_right (shifted_radius_fourth_bound z r q)
      (Real.exp_pos (-β*‖z‖^2)).le
    convert h using 1; dsimp only [F,G]; ring
  have hFi : Integrable F := hGi.mono'
    ((by dsimp [F]; fun_prop : Continuous F).aestronglyMeasurable) <|
      Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (by dsimp [F]; positivity : 0 ≤ F z)]
        exact hFG z
  refine ⟨hFi, ?_⟩
  have hm := div_le_div_of_nonneg_right (integral_mono hFi hGi hFG)
    (show 0 ≤ Real.sqrt π^K by positivity)
  apply hm.trans
  have heq : (∫ z,G z)/Real.sqrt π^K =
      64*((∫ z : Ambient K, (‖z‖^2-q)^4*Real.exp (-β*‖z‖^2))/Real.sqrt π^K+
        16*(‖r‖^2)^2*retainedGaussianMoment K β 2+
        (‖r‖^2)^4*β^(-(K:ℝ)/2)) := by
    dsimp only [G]
    rw [integral_const_mul,integral_add hsum h0r,integral_add hc h2,
      integral_const_mul,integral_const_mul]
    have hmass := normalized_retainedGaussian_integral K hβ
    let I1 := ∫ z : Ambient K, (‖z‖^2-q)^4*Real.exp (-β*‖z‖^2)
    let I2 := ∫ z : Ambient K, (‖z‖^2)^2*Real.exp (-β*‖z‖^2)
    let I0 := ∫ z : Ambient K, Real.exp (-β*‖z‖^2)
    change 64*(I1+16*(‖r‖^2)^2*I2+(‖r‖^2)^4*I0)/Real.sqrt π^K =
      64*(I1/Real.sqrt π^K+16*(‖r‖^2)^2*(I2/Real.sqrt π^K)+
        (‖r‖^2)^4*β^(-(K:ℝ)/2))
    change I0/Real.sqrt π^K = β^(-(K:ℝ)/2) at hmass
    rw [← hmass]
    ring
  rw [heq]
  have hcenter := retainedGaussian_centered_fourth_le hK hhalf hone hcap
  have hradial := retainedGaussian_radius_fourth_le hK hhalf hone hcap
  have hmass := retainedGaussian_rpow_le hhalf hone hcap
  have hkr : k*‖r‖^2 ≤ 1 := by
    simpa only [mul_comm] using (le_div_iff₀ hk0).mp hr
  have hkr2 := pow_le_pow_left₀ (by positivity : 0 ≤ k*‖r‖^2) hkr 2
  have hr1 : ‖r‖^2 ≤ 1 := hr.trans ((div_le_one hk0).mpr hk)
  have hr8 := pow_le_pow_left₀ (sq_nonneg ‖r‖) hr1 4
  have hterm : 16*(‖r‖^2)^2*retainedGaussianMoment K β 2 ≤ 48*Real.exp C := by
    have h := mul_le_mul_of_nonneg_left hradial
      (show 0 ≤ 16*(‖r‖^2)^2 by positivity)
    have h' := mul_le_mul_of_nonneg_right hkr2
      (show 0 ≤ 48*Real.exp C by positivity)
    dsimp [k] at hkr2 h'
    nlinarith only [h,h']
  have hterm0 : (‖r‖^2)^4*β^(-(K:ℝ)/2) ≤ Real.exp C := by
    have h := mul_le_mul hr8 hmass (Real.rpow_pos_of_pos hβ _).le
      (show 0 ≤ (1:ℝ)^4 by positivity)
    simpa only [one_pow,one_mul] using h
  have hk2 : 1 ≤ k^2 := by nlinarith only [hk]
  have h49 := mul_le_mul_of_nonneg_left hk2 (show 0 ≤ 49*Real.exp C by positivity)
  change _ ≤ retainedGaussianShiftConstant C*k^2
  dsimp [retainedGaussianShiftConstant]
  change _ ≤ 64*(8*(64+C^4)+49)*Real.exp C*k^2
  change (∫ z : Ambient K, (‖z‖^2-q)^4*Real.exp (-β*‖z‖^2))/Real.sqrt π^K ≤
    8*(64+C^4)*Real.exp C*k^2 at hcenter
  nlinarith only [hcenter,hterm,hterm0,h49]

end HighDimPolya

end
end

/-! ## The normalized retained-coordinate midpoint integral

This combines the unretained Euclidean shell integral and the retained
Gaussian. The rate and its normalization cost are explicit scalar quantities,
not assumed analytic estimates.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real

lemma norm_sub_sq_le_twice {K : ℕ} (z r : Ambient K) :
    ‖z-r‖^2 ≤ 2*‖z‖^2+2*‖r‖^2 := by
  have h := norm_sub_le z r
  nlinarith [norm_nonneg (z-r),norm_nonneg z,norm_nonneg r,sq_nonneg (‖z‖-‖r‖)]

set_option maxHeartbeats 800000 in
theorem iterated_retained_midpoint_bound {n K : ℕ} (hn : 0 < n)
    (a C h : ℝ) (ha : 0 ≤ a) (r : Ambient K)
    (hρ : 1/2 ≤ retainedRadialRate (((n+K:ℕ):ℝ)/2) K)
    (hβ : 1/2 ≤ retainedRadialRate (((n+K:ℕ):ℝ)/2) K-2*a)
    (hcap : (K:ℝ)*(1-(retainedRadialRate (((n+K:ℕ):ℝ)/2) K-2*a)) ≤ C) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let ρ := retainedRadialRate p K
    let F := fun z : Ambient K => Real.exp (a*‖z-r‖^2)*
      ∫ y : Ambient n, midpointShell (‖y‖^2-p+‖z‖^2+h) ∂angularFrequencyMeasure n
    Integrable F (angularFrequencyMeasure K) ∧
    (∫ z,F z ∂angularFrequencyMeasure K) ≤
      radialWeylDensity (n+K)*retainedShellMass*
        Real.exp (2*a*‖r‖^2-ρ*h+C) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let ρ := retainedRadialRate p K
  let β := ρ-2*a
  let w := radialWeylDensity (n+K)
  let A := w*(2*π)^K/Real.sqrt π^K
  let F := fun z : Ambient K => Real.exp (a*‖z-r‖^2)*
    ∫ y : Ambient n, midpointShell (‖y‖^2-p+‖z‖^2+h) ∂angularFrequencyMeasure n
  let L := A*retainedShellMass*Real.exp (2*a*‖r‖^2-ρ*h)
  have hw : 0 < w := radialWeylDensity_pos (by omega)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hM := retainedShellMass_nonneg
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hβ0 : 0 < β := by change 0 < ρ-2*a; linarith
  have hp : 0 < p := by dsimp [p]; positivity
  have hρ1 : ρ < 1 := by
    dsimp [ρ,retainedRadialRate]
    have : 0 < ((K:ℝ)/2+1)/p := by positivity
    linarith
  have hβ1 : β ≤ 1 := by dsimp [β]; linarith
  have hF0 (z : Ambient K) : 0 ≤ F z := by
    dsimp [F]
    exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (midpointShell_pos _).le)
  have hFbound (z : Ambient K) : F z ≤ L*Real.exp (-β*‖z‖^2) := by
    have hinner := angular_midpointShell_retained_bound hn hρ (‖z‖^2+h)
    have hi : (∫ y : Ambient n, midpointShell (‖y‖^2-p+‖z‖^2+h)
        ∂angularFrequencyMeasure n) ≤ A*(Real.exp (-ρ*(‖z‖^2+h))*retainedShellMass) := by
      simpa only [p,ρ,A,w,add_assoc] using hinner
    have ht := mul_le_mul_of_nonneg_left hi (Real.exp_pos (a*‖z-r‖^2)).le
    change F z ≤ _
    apply ht.trans
    have he : a*‖z-r‖^2-ρ*(‖z‖^2+h) ≤
        2*a*‖r‖^2-ρ*h-β*‖z‖^2 := by
      have hsq := mul_le_mul_of_nonneg_left (norm_sub_sq_le_twice z r) ha
      dsimp [β]
      nlinarith only [hsq]
    have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (mul_nonneg hA retainedShellMass_nonneg)
    convert hm using 1
    · rw [show a*‖z-r‖^2-ρ*(‖z‖^2+h) =
        a*‖z-r‖^2+(-ρ*(‖z‖^2+h)) by ring, Real.exp_add]
      ring
    · dsimp [L]
      rw [show 2*a*‖r‖^2-ρ*h-β*‖z‖^2 =
        (2*a*‖r‖^2-ρ*h)+(-β*‖z‖^2) by ring,Real.exp_add]
      ring
  have hsm : StronglyMeasurable
      (fun zy : Ambient K × Ambient n => midpointShell (‖zy.2‖^2-p+‖zy.1‖^2+h)) :=
    (continuous_midpointShell.comp (by fun_prop)).stronglyMeasurable
  have hFsm : AEStronglyMeasurable F (angularFrequencyMeasure K) :=
    (((by fun_prop : Continuous (fun z : Ambient K => Real.exp (a*‖z-r‖^2))).stronglyMeasurable).mul
      (hsm.integral_prod_right' (ν := angularFrequencyMeasure n))).aestronglyMeasurable
  have hG := (integrable_angular_gaussian (d := K) hβ0).const_mul L
  have hFi : Integrable F (angularFrequencyMeasure K) := by
    apply hG.mono' hFsm
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hF0 z)]
      exact hFbound z
  refine ⟨hFi, (integral_mono hFi hG hFbound).trans ?_⟩
  rw [integral_const_mul,angularFrequencyMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  have hmass := normalized_retainedGaussian_le hβ hβ1 hcap
  have hmul := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ w*retainedShellMass*Real.exp (2*a*‖r‖^2-ρ*h) by positivity)
  have hπ : (2*π:ℝ)^K ≠ 0 := by positivity
  have hsπ : Real.sqrt π^K ≠ 0 := by positivity
  convert hmul using 1
  · dsimp [L,A,β,ρ,p]
    field_simp
  · change w*retainedShellMass*Real.exp (2*a*‖r‖^2-ρ*h+C) =
      w*retainedShellMass*Real.exp (2*a*‖r‖^2-ρ*h)*Real.exp C
    rw [Real.exp_add]
    ring

set_option maxHeartbeats 800000 in
/-- Structural dimension and lift-scale conditions supply every rate and
Gaussian-normalization condition. The final constant depends only on t. -/
theorem uniform_retained_midpoint_bound {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (t h : ℝ) (hh : 0 ≤ h)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t)
    (hdim : 4*K*(K+2) ≤ n+K) (r : Ambient K) (hr : ‖r‖^2 ≤ 1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let a := 8/((K:ℝ)*profileRatio t)
    let F := fun z : Ambient K => Real.exp (a*‖z-r‖^2)*
      ∫ y : Ambient n, midpointShell (‖y‖^2-p+‖z‖^2+h) ∂angularFrequencyMeasure n
    Integrable F (angularFrequencyMeasure K) ∧
    (∫ z,F z ∂angularFrequencyMeasure K) ≤
      radialWeylDensity (n+K)*retainedShellMass*
        Real.exp (1/2+16/profileRatio t)*Real.exp (-h/2) := by
  dsimp only
  let k : ℝ := K
  let d : ℝ := ((n+K:ℕ):ℝ)
  let p := d/2
  let ρ := retainedRadialRate p K
  let a := 8/(k*profileRatio t)
  let δ := (k+2)/d
  have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast hK
  have hk0 : 0 < k := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hrati := profileRatio_pos t
  have hdR : 4*k*(k+2) ≤ d := by dsimp [k,d]; exact_mod_cast hdim
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hkδ : k*δ ≤ 1/4 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    linarith only [hdR]
  have hδsmall : δ ≤ 1/4 := by
    have hm := mul_le_mul_of_nonneg_right hk hδ
    linarith only [hm,hkδ]
  have hρeq : ρ=1-δ := by
    dsimp [ρ,retainedRadialRate,p,δ,k]
    field_simp
  have hρ : 3/4 ≤ ρ := by rw [hρeq]; linarith only [hδsmall]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha2 : 2*a ≤ 1/4 := by
    have hden : 0 < k*profileRatio t := mul_pos hk0 hrati
    change 2*(8/(k*profileRatio t)) ≤ 1/4
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    change 64 ≤ k*profileRatio t at hscale
    linarith only [hscale]
  have hβ : 1/2 ≤ ρ-2*a := by linarith only [hρ,ha2]
  have hka : 2*k*a = 16/profileRatio t := by dsimp [a]; field_simp; ring
  have hcap : (K:ℝ)*(1-(ρ-2*a)) ≤ 1/4+16/profileRatio t := by
    change k*(1-(ρ-2*a)) ≤ _
    rw [hρeq]
    nlinarith only [hkδ,hka]
  have ht := iterated_retained_midpoint_bound hn a (1/4+16/profileRatio t) h ha r
    (show 1/2 ≤ ρ by linarith only [hρ]) hβ hcap
  have hr1 : ‖r‖^2 ≤ 1 := by
    have hi : 1/k ≤ 1 := (div_le_one hk0).mpr hk
    exact hr.trans hi
  have hcost : 2*a*‖r‖^2 ≤ 1/4 := by
    have hm := mul_le_mul_of_nonneg_left hr1 (show 0 ≤ 2*a by positivity)
    linarith only [hm,ha2]
  refine ⟨ht.1, ht.2.trans ?_⟩
  have hw := (radialWeylDensity_pos (show 0 < n+K by omega)).le
  have hM := retainedShellMass_nonneg
  have he : 2*a*‖r‖^2-ρ*h+(1/4+16/profileRatio t) ≤
      (1/2+16/profileRatio t)+(-h/2) := by
    nlinarith only [hcost,hρ,hh]
  have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (mul_nonneg hw hM)
  convert hm using 1
  simp only [Real.exp_add]
  ring

end HighDimPolya

end
end

/-! ## Measure-preserving retained-coordinate decompositions

The product is used only as a coordinate chart. Its supremum norm is never
substituted for the ambient Euclidean norm.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped InnerProductSpace

def retainedCoordinateSplit (n K : ℕ) :
    Ambient (n+K) ≃L[ℝ] Ambient K × Ambient n :=
  EuclideanSpace.finAddEquivProd.trans (ContinuousLinearEquiv.prodComm ℝ _ _)

lemma retainedCoordinateSplit_measurePreserving (n K : ℕ) :
    MeasurePreserving (retainedCoordinateSplit n K) volume volume := by
  have h₁ := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv.symm : Fin (n+K) ≃ Fin n ⊕ Fin K)).measurePreserving
  have h₂ := (PiLp.sumPiLpEquivProdLpPiLp 2
    (fun _ : Fin n ⊕ Fin K => ℝ)).measurePreserving
  have h₃ := WithLp.volume_preserving_ofLp (Ambient n) (Ambient K)
  have hswap : MeasurePreserving Prod.swap
      (volume : Measure (Ambient n × Ambient K))
      (volume : Measure (Ambient K × Ambient n)) := by
    simpa only [Measure.volume_eq_prod] using
      (Measure.measurePreserving_swap (μ := volume (α := Ambient n))
        (ν := volume (α := Ambient K)))
  exact hswap.comp (h₃.comp (h₂.comp h₁))

lemma retainedCoordinateSplit_fst (n K : ℕ) (x : Ambient (n+K)) (j : Fin K) :
    (retainedCoordinateSplit n K x).1 j = x (Fin.natAdd n j) := by
  rfl

lemma retainedCoordinateSplit_norm_sq (n K : ℕ) (x : Ambient (n+K)) :
    ‖x‖^2 = ‖(retainedCoordinateSplit n K x).1‖^2+
      ‖(retainedCoordinateSplit n K x).2‖^2 := by
  let L := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv.symm : Fin (n+K) ≃ Fin n ⊕ Fin K)).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin n ⊕ Fin K => ℝ))
  have h := WithLp.prod_norm_sq_eq_of_L2 (L x)
  rw [L.norm_map] at h
  exact h.trans (by change _ = ‖(L x).snd‖^2+‖(L x).fst‖^2; ring)

/-- The partial coordinate selection is extended by a permutation;
the complement is never chosen as an unrelated replacement for the space. -/
def retainedFramePermutation {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) : Equiv.Perm (Fin (n+K)) :=
  (Equiv.Perm.exists_extending_pair (Fin.natAdd n) e
    (Fin.natAdd_injective K n) he).choose

lemma retainedFramePermutation_apply {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) (j : Fin K) :
    retainedFramePermutation e he (Fin.natAdd n j) = e j :=
  (Equiv.Perm.exists_extending_pair (Fin.natAdd n) e
    (Fin.natAdd_injective K n) he).choose_spec j

def retainedFrameSplit {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) : Ambient (n+K) ≃L[ℝ] Ambient K × Ambient n :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (retainedFramePermutation e he).symm).toContinuousLinearEquiv.trans
      (retainedCoordinateSplit n K)

lemma retainedFrameSplit_fst {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) (x : Ambient (n+K)) (j : Fin K) :
    (retainedFrameSplit e he x).1 j = x (e j) := by
  change x (retainedFramePermutation e he (Fin.natAdd n j)) = _
  rw [retainedFramePermutation_apply]

lemma retainedFrameSplit_norm_sq {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) (x : Ambient (n+K)) :
    ‖x‖^2 = ‖(retainedFrameSplit e he x).1‖^2+
      ‖(retainedFrameSplit e he x).2‖^2 := by
  have h := retainedCoordinateSplit_norm_sq n K
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (retainedFramePermutation e he).symm x)
  rw [LinearIsometryEquiv.norm_map] at h
  exact h

lemma retainedFrameSplit_selection {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) (x : Ambient (n+K)) :
    (∑ j : Fin K,⟪x,coordinate (e j)⟫_ℝ^2) =
      ‖(retainedFrameSplit e he x).1‖^2 := by
  simp only [coordinate,EuclideanSpace.inner_single_right,one_mul,
    starRingEnd_apply,star_trivial,EuclideanSpace.real_norm_sq_eq,
    retainedFrameSplit_fst]

lemma retainedFrameSplit_measurePreserving {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) :
    MeasurePreserving (retainedFrameSplit e he) volume volume :=
  (retainedCoordinateSplit_measurePreserving n K).comp
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (retainedFramePermutation e he).symm).measurePreserving

lemma angularFrequencyMeasure_prod (n K : ℕ) :
    (angularFrequencyMeasure K).prod (angularFrequencyMeasure n) =
      ENNReal.ofReal (((2*Real.pi:ℝ)^(n+K))⁻¹) •
        (volume : Measure (Ambient K × Ambient n)) := by
  unfold angularFrequencyMeasure
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ← ENNReal.ofReal_mul (by positivity),← mul_inv,← pow_add,
    Nat.add_comm K n,← Measure.volume_eq_prod]

lemma retainedFrameSplit_angular_measurePreserving {n K : ℕ}
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) :
    MeasurePreserving (retainedFrameSplit e he) (angularFrequencyMeasure (n+K))
      ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) := by
  rw [angularFrequencyMeasure_prod]
  exact (retainedFrameSplit_measurePreserving e he).smul_measure
    (ENNReal.ofReal (((2*Real.pi:ℝ)^(n+K))⁻¹))

end HighDimPolya

end
end

/-! ## The small B-1 moments of the lift weight

The exponential tilt is absorbed into the retained Gaussian.
Both its concentration and its normalization are proved before using
the structural dimension and lift-scale conditions.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real

set_option maxHeartbeats 1000000 in
theorem retainedLiftGaussian_fourth_bound {K : ℕ} (hK : 1 ≤ K)
    (ρ A C : ℝ) (hA : 0 ≤ A)
    (hβ : 1/2 ≤ ρ-2*A/(K:ℝ)) (hβ1 : ρ-2*A/(K:ℝ) ≤ 1)
    (hcap : (K:ℝ)*(1-(ρ-2*A/(K:ℝ))) ≤ C)
    (r : Ambient K) (hr : ‖r‖^2 ≤ 1/(K:ℝ)) :
    let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
    let F := fun z => (B z-1)^4*Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
    Integrable F ∧ (∫ z,F z)/Real.sqrt π^K ≤
      Real.exp (A/2+2*A*‖r‖^2/(K:ℝ))*
        retainedGaussianShiftConstant C/(K:ℝ)^2 := by
  dsimp only
  let k : ℝ := K
  let β := ρ-2*A/k
  let B := fun z : Ambient K => 1/2+‖z-r‖^2/k
  let F := fun z : Ambient K => (B z-1)^4*Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
  let L := Real.exp (A/2+2*A*‖r‖^2/k)/k^4
  let H := fun z : Ambient K => (‖z-r‖^2-k/2)^4*Real.exp (-β*‖z‖^2)
  have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast hK
  have hk0 : 0 < k := by linarith only [hk]
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hu := retainedGaussian_shifted_fourth_le hK hβ hβ1 hcap r hr
  have hG := hu.1.const_mul L
  have hB (z : Ambient K) : B z-1=(‖z-r‖^2-k/2)/k := by
    dsimp [B]
    field_simp; ring
  have he (z : Ambient K) : A*B z-ρ*‖z‖^2 ≤
      (A/2+2*A*‖r‖^2/k)-β*‖z‖^2 := by
    have hm := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (norm_sub_sq_le_twice z r) hk0.le) hA
    calc
      _ = A/2+A*(‖z-r‖^2/k)-ρ*‖z‖^2 := by dsimp [B]; ring
      _ ≤ A/2+A*((2*‖z‖^2+2*‖r‖^2)/k)-ρ*‖z‖^2 := by linarith only [hm]
      _ = _ := by dsimp [β]; ring
  have hFG (z : Ambient K) : F z ≤ L*H z := by
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (he z))
      (show 0 ≤ (‖z-r‖^2-k/2)^4/k^4 by positivity)
    rw [show A*B z-ρ*‖z‖^2=A*B z+(-ρ*‖z‖^2) by ring,
      show (A/2+2*A*‖r‖^2/k)-β*‖z‖^2=
        (A/2+2*A*‖r‖^2/k)+(-β*‖z‖^2) by ring,Real.exp_add,Real.exp_add] at h
    dsimp [F,H,L]
    rw [hB,div_pow]
    convert h using 1 <;> ring
  have hFi : Integrable F := hG.mono'
    ((by dsimp [F,B]; fun_prop : Continuous F).aestronglyMeasurable) <|
      Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (by dsimp [F]; positivity : 0 ≤ F z)]
        exact hFG z
  refine ⟨hFi, ?_⟩
  have hm := div_le_div_of_nonneg_right (integral_mono hFi hG hFG)
    (show 0 ≤ Real.sqrt π^K by positivity)
  apply hm.trans
  rw [integral_const_mul,mul_div_assoc]
  have hb := mul_le_mul_of_nonneg_left hu.2 hL
  apply hb.trans_eq
  change L*(retainedGaussianShiftConstant C*k^2) =
    Real.exp (A/2+2*A*‖r‖^2/k)*retainedGaussianShiftConstant C/k^2
  dsimp [L]
  field_simp

lemma retainedLiftGaussian_structural_rates {n K : ℕ} (hK : 1 ≤ K)
    (A : ℝ) (hA : 0 ≤ A) (hscale : 8*A ≤ (K:ℝ))
    (hdim : 4*K*(K+2) ≤ n+K) :
    let ρ := retainedRadialRate (((n+K:ℕ):ℝ)/2) K
    let β := ρ-2*A/(K:ℝ)
    1/2 ≤ β ∧ β ≤ 1 ∧ (K:ℝ)*(1-β) ≤ 1/4+2*A := by
  dsimp only
  let k : ℝ := K
  let d : ℝ := ((n+K:ℕ):ℝ)
  let δ := (k+2)/d
  have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast hK
  have hk0 : 0 < k := by linarith only [hk]
  have hd : 0 < d := by dsimp [d]; positivity
  have hdimR : 4*k*(k+2) ≤ d := by dsimp [k,d]; exact_mod_cast hdim
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hkδ : k*δ ≤ 1/4 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    linarith only [hdimR]
  have hδ : δ ≤ 1/4 := by
    have hm := mul_le_mul_of_nonneg_right hk hδ0
    linarith only [hm,hkδ]
  have hρ : retainedRadialRate (((n+K:ℕ):ℝ)/2) K=1-δ := by
    dsimp [retainedRadialRate,δ,k,d]
    field_simp
  have htilt : 2*A/k ≤ 1/4 := by
    apply (div_le_iff₀ hk0).mpr
    change 8*A ≤ k at hscale
    linarith only [hscale]
  have htilt0 : 0 ≤ 2*A/k := by positivity
  rw [hρ]
  change 1/2 ≤ 1-δ-2*A/k ∧ 1-δ-2*A/k ≤ 1 ∧
    k*(1-(1-δ-2*A/k)) ≤ 1/4+2*A
  have heq : k*(2*A/k)=2*A := by field_simp
  constructor
  · linarith only [hδ,htilt]
  constructor
  · linarith only [hδ0,htilt0]
  · nlinarith only [hkδ,heq]

def retainedLiftFourthConstant (A : ℝ) : ℝ :=
  Real.exp (5*A/2)*retainedGaussianShiftConstant (1/4+2*A)

lemma retainedLiftFourthConstant_pos (A : ℝ) : 0 < retainedLiftFourthConstant A := by
  exact mul_pos (Real.exp_pos _) (retainedGaussianShiftConstant_pos _)

set_option maxHeartbeats 1000000 in
/-- All analytic-rate conditions are discharged from the source's
dimension and scale constraints. The fourth B-1 moment is O(K^-2). -/
theorem uniform_retainedLiftGaussian_fourth {n K : ℕ} (hK : 1 ≤ K)
    (A : ℝ) (hA : 0 ≤ A) (hscale : 8*A ≤ (K:ℝ))
    (hdim : 4*K*(K+2) ≤ n+K) (r : Ambient K) (hr : ‖r‖^2 ≤ 1/(K:ℝ)) :
    let ρ := retainedRadialRate (((n+K:ℕ):ℝ)/2) K
    let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
    let F := fun z => (B z-1)^4*Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
    Integrable F ∧ (∫ z,F z)/Real.sqrt π^K ≤
      retainedLiftFourthConstant A/(K:ℝ)^2 := by
  dsimp only
  have hrate := retainedLiftGaussian_structural_rates hK A hA hscale hdim
  have hu := retainedLiftGaussian_fourth_bound hK _ A (1/4+2*A) hA
    hrate.1 hrate.2.1 hrate.2.2 r hr
  refine ⟨hu.1,hu.2.trans ?_⟩
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hk0 : (0:ℝ) < K := by linarith only [hk]
  have hr1 : ‖r‖^2 ≤ 1 := hr.trans ((div_le_one hk0).mpr hk)
  have hdiv : ‖r‖^2/(K:ℝ) ≤ 1 :=
    (div_le_one hk0).mpr (hr1.trans hk)
  have hm := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 2*A by positivity)
  have he : A/2+2*A*‖r‖^2/(K:ℝ) ≤ 5*A/2 := by
    rw [← mul_div_assoc] at hm
    linarith only [hm]
  apply div_le_div_of_nonneg_right _ (sq_nonneg (K:ℝ))
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
    (retainedGaussianShiftConstant_pos _).le

def retainedLiftMassConstant (A : ℝ) : ℝ := Real.exp (1/4+9*A/2)

set_option maxHeartbeats 1000000 in
theorem uniform_retainedLiftGaussian_mass {n K : ℕ} (hK : 1 ≤ K)
    (A : ℝ) (hA : 0 ≤ A) (hscale : 8*A ≤ (K:ℝ))
    (hdim : 4*K*(K+2) ≤ n+K) (r : Ambient K) (hr : ‖r‖^2 ≤ 1/(K:ℝ)) :
    let ρ := retainedRadialRate (((n+K:ℕ):ℝ)/2) K
    let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
    let F := fun z => Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
    Integrable F ∧ (∫ z,F z)/Real.sqrt π^K ≤ retainedLiftMassConstant A := by
  dsimp only
  let k : ℝ := K
  let ρ := retainedRadialRate (((n+K:ℕ):ℝ)/2) K
  let β := ρ-2*A/k
  let B := fun z : Ambient K => 1/2+‖z-r‖^2/k
  let F := fun z : Ambient K => Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
  let L := Real.exp (A/2+2*A*‖r‖^2/k)
  have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast hK
  have hk0 : 0 < k := by linarith only [hk]
  have hrates := retainedLiftGaussian_structural_rates hK A hA hscale hdim
  have hβ : 0 < β := by change 0 < ρ-2*A/k; linarith only [hrates.1]
  have hi := integrable_retainedGaussian_radius_pow (K := K) (by omega) hβ 0
  simp only [pow_zero,one_mul] at hi
  have hGi := hi.const_mul L
  have hFG (z : Ambient K) : F z ≤ L*Real.exp (-β*‖z‖^2) := by
    have hm := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (norm_sub_sq_le_twice z r) hk0.le) hA
    have he : A*B z-ρ*‖z‖^2 ≤ A/2+2*A*‖r‖^2/k-β*‖z‖^2 := by
      calc
        _ = A/2+A*(‖z-r‖^2/k)-ρ*‖z‖^2 := by dsimp [B]; ring
        _ ≤ A/2+A*((2*‖z‖^2+2*‖r‖^2)/k)-ρ*‖z‖^2 := by linarith only [hm]
        _ = _ := by dsimp [β]; ring
    have h := Real.exp_le_exp.mpr he
    rw [show A*B z-ρ*‖z‖^2=A*B z+(-ρ*‖z‖^2) by ring,
      show A/2+2*A*‖r‖^2/k-β*‖z‖^2=
        (A/2+2*A*‖r‖^2/k)+(-β*‖z‖^2) by ring,Real.exp_add,Real.exp_add] at h
    exact h
  have hFi : Integrable F := hGi.mono'
    ((by dsimp [F,B]; fun_prop : Continuous F).aestronglyMeasurable) <|
      Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (by dsimp [F]; positivity : 0 ≤ F z)]
        exact hFG z
  refine ⟨hFi, ?_⟩
  have hm := div_le_div_of_nonneg_right (integral_mono hFi hGi hFG)
    (show 0 ≤ Real.sqrt π^K by positivity)
  apply hm.trans
  rw [integral_const_mul,mul_div_assoc]
  have hmass := normalized_retainedGaussian_le hrates.1 hrates.2.1 hrates.2.2
  have hb := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ L by dsimp [L]; positivity)
  apply hb.trans
  change Real.exp (A/2+2*A*‖r‖^2/k)*Real.exp (1/4+2*A) ≤ retainedLiftMassConstant A
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hr1 : ‖r‖^2 ≤ 1 := hr.trans ((div_le_one hk0).mpr hk)
  have hdiv : ‖r‖^2/k ≤ 1 := (div_le_one hk0).mpr (hr1.trans hk)
  have h := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 2*A by positivity)
  rw [← mul_div_assoc] at h
  linarith only [h]

lemma real_sq_le_scaled_fourth {k : ℝ} (hk : 0 < k) (x : ℝ) :
    x^2 ≤ k*x^4+1/k := by
  have h : k*x^2 ≤ k^2*x^4+1 := by
    nlinarith only [sq_nonneg (k*x^2-1),mul_nonneg hk.le (sq_nonneg x)]
  have hd := div_le_div_of_nonneg_right h hk.le
  convert hd using 1 <;> field_simp

def retainedLiftSecondConstant (A : ℝ) : ℝ :=
  retainedLiftFourthConstant A+retainedLiftMassConstant A

lemma retainedLiftSecondConstant_pos (A : ℝ) : 0 < retainedLiftSecondConstant A :=
  add_pos (retainedLiftFourthConstant_pos A) (Real.exp_pos _)

set_option maxHeartbeats 1000000 in
/-- The fourth moment and the mass give the second B-1 moment
without losing a power of K. No concentration estimate is assumed. -/
theorem uniform_retainedLiftGaussian_second {n K : ℕ} (hK : 1 ≤ K)
    (A : ℝ) (hA : 0 ≤ A) (hscale : 8*A ≤ (K:ℝ))
    (hdim : 4*K*(K+2) ≤ n+K) (r : Ambient K) (hr : ‖r‖^2 ≤ 1/(K:ℝ)) :
    let ρ := retainedRadialRate (((n+K:ℕ):ℝ)/2) K
    let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
    let F := fun z => (B z-1)^2*Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
    Integrable F ∧ (∫ z,F z)/Real.sqrt π^K ≤ retainedLiftSecondConstant A/(K:ℝ) := by
  dsimp only
  let k : ℝ := K
  let ρ := retainedRadialRate (((n+K:ℕ):ℝ)/2) K
  let B := fun z : Ambient K => 1/2+‖z-r‖^2/k
  let F := fun z : Ambient K => (B z-1)^2*Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
  let F4 := fun z : Ambient K => (B z-1)^4*Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
  let F0 := fun z : Ambient K => Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
  let G := fun z : Ambient K => k*F4 z+(1/k)*F0 z
  have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast hK
  have hk0 : 0 < k := by linarith only [hk]
  have h4 := uniform_retainedLiftGaussian_fourth hK A hA hscale hdim r hr
  have h0 := uniform_retainedLiftGaussian_mass hK A hA hscale hdim r hr
  have hGi : Integrable G := (h4.1.const_mul k).add (h0.1.const_mul (1/k))
  have hFG (z : Ambient K) : F z ≤ G z := by
    have h := mul_le_mul_of_nonneg_right (real_sq_le_scaled_fourth hk0 (B z-1))
      (show 0 ≤ Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2) by positivity)
    convert h using 1 <;> dsimp [F,G,F4,F0] <;> ring
  have hFi : Integrable F := hGi.mono'
    ((by dsimp [F,B]; fun_prop : Continuous F).aestronglyMeasurable) <|
      Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (by dsimp [F]; positivity : 0 ≤ F z)]
        exact hFG z
  refine ⟨hFi, ?_⟩
  have hm := div_le_div_of_nonneg_right (integral_mono hFi hGi hFG)
    (show 0 ≤ Real.sqrt π^K by positivity)
  apply hm.trans
  dsimp only [G]
  rw [integral_add (h4.1.const_mul k) (h0.1.const_mul (1/k)),
    integral_const_mul,integral_const_mul]
  have hb := add_le_add (mul_le_mul_of_nonneg_left h4.2 hk0.le)
    (mul_le_mul_of_nonneg_left h0.2 (by positivity : 0 ≤ 1/k))
  have heq : (k*(∫ z,F4 z)+(1/k)*(∫ z,F0 z))/Real.sqrt π^K =
      k*((∫ z,F4 z)/Real.sqrt π^K)+(1/k)*((∫ z,F0 z)/Real.sqrt π^K) := by ring
  rw [heq]
  apply hb.trans_eq
  change k*(retainedLiftFourthConstant A/k^2)+(1/k)*retainedLiftMassConstant A =
    retainedLiftSecondConstant A/k
  dsimp [retainedLiftSecondConstant]
  field_simp

end HighDimPolya

end
end

/-! ## The squared replacement envelope

The B difference has the shell (1+|s|)^2 exp(-4 s_+). Its
squared norm requires this fourth-degree shell, not the midpoint mass.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real

def replacementShell (s : ℝ) : ℝ := (1+|s|)^4*Real.exp (-8*max s 0)

lemma replacementShell_pos (s : ℝ) : 0 < replacementShell s := by
  unfold replacementShell
  positivity

lemma continuous_replacementShell : Continuous replacementShell := by
  unfold replacementShell
  fun_prop

lemma replacementShell_eq_square (s : ℝ) :
    replacementShell s = (midpointShell s)^2 := by
  unfold replacementShell midpointShell
  rw [mul_pow,← pow_mul,pow_two (Real.exp _),← Real.exp_add]
  congr 2; ring

lemma replacementShell_polynomial (s : ℝ) :
    (1+|s|)^4 ≤ 65536*Real.exp (|s|/4) := by
  have h : 1+|s| ≤ 16*Real.exp (|s|/16) := by
    have := Real.add_one_le_exp (|s|/16)
    linarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|s|) h 4
  have he : Real.exp (|s|/16)^4=Real.exp (|s|/4) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [mul_pow,he] at hp
  norm_num at hp ⊢
  exact hp

lemma replacementShell_gaussian (s : ℝ) :
    replacementShell s ≤ 65536*Real.exp (-s/4) := by
  have h := mul_le_mul_of_nonneg_right (replacementShell_polynomial s)
    (Real.exp_pos (-8*max s 0)).le
  unfold replacementShell
  apply h.trans
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  rcases le_total s 0 with hs | hs
  · rw [abs_of_nonpos hs,max_eq_right hs]
    linarith
  · rw [abs_of_nonneg hs,max_eq_left hs]
    linarith

lemma exp_replacementShell_envelope {ρ : ℝ}
    (hlo : 1/2 ≤ ρ) (hhi : ρ ≤ 3/2) (s : ℝ) :
    Real.exp (ρ*s)*replacementShell s ≤ 1024*retainedShellEnvelope s := by
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (replacementShell_polynomial s)
      (Real.exp_pos (-8*max s 0)).le) (Real.exp_pos (ρ*s)).le
  unfold replacementShell
  apply h.trans
  have he : Real.exp (ρ*s)*(65536*Real.exp (|s|/4)*Real.exp (-8*max s 0)) =
      65536*Real.exp (ρ*s+|s|/4-8*max s 0) := by
    rw [show ρ*s+|s|/4-8*max s 0=(ρ*s+|s|/4)+(-8*max s 0) by ring,
      Real.exp_add,Real.exp_add]
    ring
  rw [he]
  unfold retainedShellEnvelope
  rcases le_total s 0 with hs | hs
  · rw [ite_eq_left hs,abs_of_nonpos hs,max_eq_right hs]
    have h := Real.exp_le_exp.mpr (show ρ*s+|s|/4-8*max s 0 ≤ s/4 by
      rw [abs_of_nonpos hs,max_eq_right hs]
      nlinarith only [hlo,hs])
    rw [abs_of_nonpos hs,max_eq_right hs] at h
    nlinarith only [h]
  · by_cases hz : s=0
    · norm_num [hz]
    · have hspos : 0 < s := lt_of_le_of_ne hs (fun he => hz he.symm)
      rw [ite_eq_right (not_le.mpr hspos),abs_of_nonneg hs,max_eq_left hs]
      have h := Real.exp_le_exp.mpr (show ρ*s+s/4-8*s ≤ -s by nlinarith only [hhi,hs])
      nlinarith only [h]

set_option maxHeartbeats 800000 in
theorem retainedDensity_replacementShell_integral {p : ℝ} {K : ℕ}
    (h : (K:ℝ)/2+1 ≤ p) (hlo : 1/2 ≤ retainedRadialRate p K) (H : ℝ) :
    Integrable (fun u => retainedRadialDensity p K u*replacementShell (u-p+H)) ∧
    (∫ u,retainedRadialDensity p K u*replacementShell (u-p+H)) ≤
      Real.exp (-retainedRadialRate p K*H)*(1024*retainedShellMass) := by
  let L := 1024*Real.exp (-retainedRadialRate p K*H)
  have hi : Integrable (fun u : ℝ => retainedShellEnvelope (u-p+H)) := by
    simpa only [sub_eq_add_neg,add_assoc] using
      integrable_retainedShellEnvelope.comp_add_right (-p+H)
  have hg := hi.const_mul L
  have hbound (u : ℝ) :
      retainedRadialDensity p K u*replacementShell (u-p+H) ≤
        L*retainedShellEnvelope (u-p+H) := by
    have hd := (retainedRadialDensity_envelope h u).2
    have hs := exp_replacementShell_envelope hlo
      (le_trans (retainedRadialRate_bounds h).2.le (by norm_num)) (u-p+H)
    apply (mul_le_mul_of_nonneg_right hd (replacementShell_pos _).le).trans
    have he : Real.exp (retainedRadialRate p K*(u-p)) =
        Real.exp (-retainedRadialRate p K*H)*
          Real.exp (retainedRadialRate p K*(u-p+H)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he,mul_assoc]
    convert mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le using 1; dsimp [L]; ring
  have hactual : Integrable (fun u => retainedRadialDensity p K u*
      replacementShell (u-p+H)) := hg.mono'
    (((measurable_retainedRadialDensity p K).mul
      (continuous_replacementShell.measurable.comp (by fun_prop))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (mul_nonneg (retainedRadialDensity_envelope h u).1
        (replacementShell_pos _).le)]
      exact hbound u)
  refine ⟨hactual,(integral_mono hactual hg hbound).trans_eq ?_⟩
  rw [integral_const_mul]
  have ht := integral_add_right_eq_self retainedShellEnvelope (-p+H) (μ := volume)
  have ht' : (∫ u,retainedShellEnvelope (u-p+H))=retainedShellMass := by
    simpa only [retainedShellMass,sub_eq_add_neg,add_assoc] using ht
  rw [ht']
  dsimp [L]
  ring

theorem integrable_angular_replacementShell {n : ℕ} (p H : ℝ) :
    Integrable (fun y : Ambient n => replacementShell (‖y‖^2-p+H))
      (angularFrequencyMeasure n) := by
  have hi := (integrable_angular_gaussian (d := n) (by norm_num : (0:ℝ) < 1/4)).const_mul
    (65536*Real.exp ((p-H)/4))
  apply hi.mono' (continuous_replacementShell.comp (by fun_prop)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    dsimp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (replacementShell_pos _).le]
    convert replacementShell_gaussian (‖y‖^2-p+H) using 1
    rw [mul_assoc,← Real.exp_add]
    congr 1
    ring_nf

theorem angular_replacementShell_retained_bound {n K : ℕ} (hn : 0 < n)
    (hlo : 1/2 ≤ retainedRadialRate (((n+K:ℕ):ℝ)/2) K) (H : ℝ) :
    (∫ y : Ambient n,replacementShell (‖y‖^2-((n+K:ℕ):ℝ)/2+H)
      ∂angularFrequencyMeasure n) ≤
      (radialWeylDensity (n+K)*(2*π)^K/Real.sqrt π^K)*
        (Real.exp (-retainedRadialRate (((n+K:ℕ):ℝ)/2) K*H)*
          (1024*retainedShellMass)) := by
  have hp : 0 < ((n+K:ℕ):ℝ)/2 := by positivity
  have h : (K:ℝ)/2+1 ≤ ((n+K:ℕ):ℝ)/2 := by
    unfold retainedRadialRate at hlo
    have hh : ((K:ℝ)/2+1)/(((n+K:ℕ):ℝ)/2) ≤ 1 := by linarith only [hlo]
    exact (div_le_one hp).mp hh
  rw [angular_integral_retainedRadialDensity (K := K) hn
    (fun u => replacementShell (u-((n+K:ℕ):ℝ)/2+H))]
  have hw := (radialWeylDensity_pos (show 0 < n+K by omega)).le
  exact mul_le_mul_of_nonneg_left (retainedDensity_replacementShell_integral h hlo H).2
    (by positivity)

end HighDimPolya

end
end

/-! ## Directional fourth moments of the retained Gaussian

An orthogonal reflection reduces a direction to a genuine coordinate.
A measure-preserving product chart then evaluates that coordinate's
fourth moment. The full radius is used only to prove integrability.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace

lemma integrable_retainedGaussian_direction_fourth {K : ℕ} (hK : 0 < K)
    {β : ℝ} (hβ : 0 < β) (v : Ambient K) :
    Integrable (fun z : Ambient K => ⟪z,v⟫_ℝ^4*Real.exp (-β*‖z‖^2)) := by
  have hi := (integrable_retainedGaussian_radius_pow hK hβ 2).const_mul (‖v‖^4)
  apply hi.mono' ((by fun_prop :
    Continuous (fun z : Ambient K => ⟪z,v⟫_ℝ^4*Real.exp (-β*‖z‖^2))).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ (abs_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) z v) 4
    rw [Real.norm_eq_abs,← abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ ⟪z,v⟫_ℝ^4),mul_pow] at h
    convert mul_le_mul_of_nonneg_right h (Real.exp_pos _).le using 1; ring

lemma volume_radial_direction_fourth_eq_of_norm_eq {K : ℕ} (h : ℝ → ℝ)
    {v w : Ambient K} (hv : ‖v‖=‖w‖) :
    (∫ z : Ambient K,h (‖z‖^2)*⟪z,v⟫_ℝ^4) =
      ∫ z : Ambient K,h (‖z‖^2)*⟪z,w⟫_ℝ^4 := by
  let e : Ambient K ≃ₗᵢ[ℝ] Ambient K := (ℝ ∙ (v-w))ᗮ.reflection
  have he : e v=w := Submodule.reflection_sub hv
  have hi := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z : Ambient K => h (‖z‖^2)*⟪z,w⟫_ℝ^4)
  have hf : (fun z : Ambient K => h (‖e z‖^2)*⟪e z,w⟫_ℝ^4) =
      fun z => h (‖z‖^2)*⟪z,v⟫_ℝ^4 := by
    funext z
    rw [← he,e.inner_map_map,e.norm_map]
  rw [hf] at hi
  exact hi

set_option maxHeartbeats 1000000 in
lemma retainedGaussian_coordinate_fourth (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    (∫ z : Ambient (n+1),⟪z,coordinate (Fin.natAdd n (0 : Fin 1))⟫_ℝ^4*
      Real.exp (-β*‖z‖^2))/Real.sqrt π^(n+1) =
        (3/(4*β^2))*β^(-((n+1:ℕ):ℝ)/2) := by
  let Q := retainedCoordinateSplit n 1
  let F := fun zy : Ambient 1 × Ambient n =>
    ((‖zy.1‖^2)^2*Real.exp (-β*‖zy.1‖^2))*Real.exp (-β*‖zy.2‖^2)
  have hident (z : Ambient (n+1)) : F (Q z) =
      ⟪z,coordinate (Fin.natAdd n (0 : Fin 1))⟫_ℝ^4*Real.exp (-β*‖z‖^2) := by
    have hnorm := retainedCoordinateSplit_norm_sq n 1 z
    have hfst : ‖(Q z).1‖^2=z (Fin.natAdd n (0 : Fin 1))^2 := by
      simp [EuclideanSpace.real_norm_sq_eq,Q,retainedCoordinateSplit_fst]
    dsimp only [F]
    rw [mul_assoc,← Real.exp_add]
    have hexp : -β*‖(Q z).1‖^2+ -β*‖(Q z).2‖^2= -β*‖z‖^2 := by
      rw [hnorm]
      ring
    rw [hexp,hfst]
    simp only [coordinate,EuclideanSpace.inner_single_right,one_mul,
      starRingEnd_apply,star_trivial]
    ring
  have hi := (retainedCoordinateSplit_measurePreserving n 1).integral_comp
    Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding F
  have heq : (∫ z : Ambient (n+1),⟪z,coordinate (Fin.natAdd n (0 : Fin 1))⟫_ℝ^4*
      Real.exp (-β*‖z‖^2)) =
      (∫ a : Ambient 1,(‖a‖^2)^2*Real.exp (-β*‖a‖^2))*
        ∫ y : Ambient n,Real.exp (-β*‖y‖^2) := by
    rw [← integral_congr_ae (Filter.Eventually.of_forall hident),hi,
      Measure.volume_eq_prod]
    exact integral_prod_mul
      (fun a : Ambient 1 => (‖a‖^2)^2*Real.exp (-β*‖a‖^2))
      (fun y : Ambient n => Real.exp (-β*‖y‖^2))
  rw [heq]
  have hrec := retainedGaussian_radius_fourth_eq (K := 1) (by omega) hβ
  have hn := normalized_retainedGaussian_integral n hβ
  have hπ : Real.sqrt π ≠ 0 := by positivity
  have hπn : Real.sqrt π^n ≠ 0 := by positivity
  have hmn : Real.sqrt π^(n+1)≠0 := by positivity
  have h1' : (∫ a : Ambient 1,(‖a‖^2)^2*Real.exp (-β*‖a‖^2)) =
      Real.sqrt π*((3/(4*β^2))*β^(-(1:ℝ)/2)) := by
    simp only [retainedGaussianMoment,Nat.cast_one,pow_one] at hrec
    apply (div_eq_iff hπ).mp at hrec
    convert hrec using 1; ring
  have hn' := (div_eq_iff hπn).mp hn
  rw [h1',hn',pow_succ (Real.sqrt π) n]
  have hp : β^(-(1:ℝ)/2)*β^(-(n:ℝ)/2)=β^(-((n+1:ℕ):ℝ)/2) := by
    rw [← Real.rpow_add hβ]
    norm_num
    congr 1
    ring
  calc
    _ = (3/(4*β^2))*(β^(-(1:ℝ)/2)*β^(-(n:ℝ)/2)) := by field_simp
    _ = _ := by rw [hp]

set_option maxHeartbeats 1000000 in
/-- The exact actual moment, with a constant independent of K. -/
theorem retainedGaussian_direction_fourth_eq {K : ℕ} (hK : 0 < K)
    {β : ℝ} (hβ : 0 < β) (v : Ambient K) :
    (∫ z : Ambient K,⟪z,v⟫_ℝ^4*Real.exp (-β*‖z‖^2))/Real.sqrt π^K =
      ‖v‖^4*(3/(4*β^2))*β^(-(K:ℝ)/2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  let j : Fin (n+1) := Fin.natAdd n (0 : Fin 1)
  let b : Ambient (n+1) := coordinate j
  have hb : ‖b‖=1 := by simp [b,coordinate]
  have hv : ‖v‖=‖‖v‖ • b‖ := by
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),hb,mul_one]
  have heq := volume_radial_direction_fourth_eq_of_norm_eq
    (fun u : ℝ => Real.exp (-β*u)) hv
  have hactual : (∫ z : Ambient (n+1),⟪z,v⟫_ℝ^4*Real.exp (-β*‖z‖^2)) =
      ‖v‖^4*∫ z : Ambient (n+1),⟪z,b⟫_ℝ^4*Real.exp (-β*‖z‖^2) := by
    simp_rw [inner_smul_right,mul_pow] at heq
    rw [← integral_const_mul]
    convert heq using 1 <;> apply integral_congr_ae <;>
      exact Filter.Eventually.of_forall fun z => by ring
  rw [hactual,mul_div_assoc,retainedGaussian_coordinate_fourth n hβ]
  ring

lemma retainedGaussian_direction_fourth_le {K : ℕ} (hK : 0 < K)
    {β C : ℝ} (hhalf : 1/2 ≤ β) (hone : β ≤ 1)
    (hcap : (K:ℝ)*(1-β) ≤ C) (v : Ambient K) :
    (∫ z : Ambient K,⟪z,v⟫_ℝ^4*Real.exp (-β*‖z‖^2))/Real.sqrt π^K ≤
      3*‖v‖^4*Real.exp C := by
  have hβ : 0 < β := by linarith only [hhalf]
  rw [retainedGaussian_direction_fourth_eq hK hβ]
  have hc : 3/(4*β^2) ≤ (3:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 4*β^2)).mpr
    nlinarith only [hhalf]
  have hm := mul_le_mul
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ ‖v‖^4))
    (retainedGaussian_rpow_le hhalf hone hcap)
    (Real.rpow_pos_of_pos hβ _).le (by positivity : 0 ≤ ‖v‖^4*3)
  convert hm using 1; ring

def retainedLiftDirectionalFourthConstant (A : ℝ) : ℝ :=
  3*retainedLiftMassConstant A

lemma retainedLiftDirectionalFourthConstant_pos (A : ℝ) :
    0 < retainedLiftDirectionalFourthConstant A := by
  unfold retainedLiftDirectionalFourthConstant retainedLiftMassConstant
  positivity

set_option maxHeartbeats 1000000 in
theorem uniform_retainedLiftGaussian_direction_fourth {n K : ℕ} (hK : 1 ≤ K)
    (A : ℝ) (hA : 0 ≤ A) (hscale : 8*A ≤ (K:ℝ))
    (hdim : 4*K*(K+2) ≤ n+K) (r v : Ambient K)
    (hr : ‖r‖^2 ≤ 1/(K:ℝ)) (hv : ‖v‖ ≤ 1) :
    let ρ := retainedRadialRate (((n+K:ℕ):ℝ)/2) K
    let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
    let F := fun z => ⟪z,v⟫_ℝ^4*Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
    Integrable F ∧ (∫ z,F z)/Real.sqrt π^K ≤
      retainedLiftDirectionalFourthConstant A := by
  dsimp only
  let k : ℝ := K
  let ρ := retainedRadialRate (((n+K:ℕ):ℝ)/2) K
  let β := ρ-2*A/k
  let B := fun z : Ambient K => 1/2+‖z-r‖^2/k
  let F := fun z : Ambient K => ⟪z,v⟫_ℝ^4*Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
  let H := fun z : Ambient K => ⟪z,v⟫_ℝ^4*Real.exp (-β*‖z‖^2)
  let L := Real.exp (A/2+2*A*‖r‖^2/k)
  have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast hK
  have hk0 : 0 < k := by linarith only [hk]
  have hrates := retainedLiftGaussian_structural_rates hK A hA hscale hdim
  have hβ : 0 < β := by change 0 < ρ-2*A/k; linarith only [hrates.1]
  have hHi : Integrable H := integrable_retainedGaussian_direction_fourth (by omega) hβ v
  have hGi := hHi.const_mul L
  have hFG (z : Ambient K) : F z ≤ L*H z := by
    have hm := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (norm_sub_sq_le_twice z r) hk0.le) hA
    have he : A*B z-ρ*‖z‖^2 ≤ A/2+2*A*‖r‖^2/k-β*‖z‖^2 := by
      calc
        _ = A/2+A*(‖z-r‖^2/k)-ρ*‖z‖^2 := by dsimp [B]; ring
        _ ≤ A/2+A*((2*‖z‖^2+2*‖r‖^2)/k)-ρ*‖z‖^2 := by linarith only [hm]
        _ = _ := by dsimp [β]; ring
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (show 0 ≤ ⟪z,v⟫_ℝ^4 by positivity)
    rw [show A*B z-ρ*‖z‖^2=A*B z+(-ρ*‖z‖^2) by ring,
      show A/2+2*A*‖r‖^2/k-β*‖z‖^2=
        (A/2+2*A*‖r‖^2/k)+(-β*‖z‖^2) by ring,
      Real.exp_add,Real.exp_add] at h
    convert h using 1 <;> dsimp [F,H,L] <;> ring
  have hFi : Integrable F := hGi.mono'
    ((by dsimp [F,B]; fun_prop : Continuous F).aestronglyMeasurable) <|
      Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (by dsimp [F]; positivity : 0 ≤ F z)]
        exact hFG z
  refine ⟨hFi, ?_⟩
  have hm := div_le_div_of_nonneg_right (integral_mono hFi hGi hFG)
    (show 0 ≤ Real.sqrt π^K by positivity)
  apply hm.trans
  rw [integral_const_mul,mul_div_assoc]
  have hu := retainedGaussian_direction_fourth_le (by omega) hrates.1
    hrates.2.1 hrates.2.2 v
  have hb := mul_le_mul_of_nonneg_left hu (show 0 ≤ L by dsimp [L]; positivity)
  apply hb.trans
  have hv4 := pow_le_pow_left₀ (norm_nonneg v) hv 4
  simp only [one_pow] at hv4
  have hvb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv4 (by norm_num : (0:ℝ) ≤ 3))
    (Real.exp_pos (1/4+2*A)).le
  apply (mul_le_mul_of_nonneg_left hvb (show 0 ≤ L by dsimp [L]; positivity)).trans
  simp only [mul_one]
  change L*(3*Real.exp (1/4+2*A)) ≤ retainedLiftDirectionalFourthConstant A
  dsimp [L,retainedLiftDirectionalFourthConstant,retainedLiftMassConstant]
  rw [show Real.exp (A/2+2*A*‖r‖^2/k)*(3*Real.exp (1/4+2*A)) =
    3*Real.exp (A/2+2*A*‖r‖^2/k+(1/4+2*A)) by
      rw [Real.exp_add (A/2+2*A*‖r‖^2/k) (1/4+2*A)]; ring]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  have hr1 : ‖r‖^2 ≤ 1 := hr.trans ((div_le_one hk0).mpr hk)
  have hdiv : ‖r‖^2/k ≤ 1 := (div_le_one hk0).mpr (hr1.trans hk)
  have h := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 2*A by positivity)
  rw [← mul_div_assoc] at h
  linarith only [h]

lemma real_product_sq_le_scaled_fourth {k : ℝ} (hk : 0 < k) (x y : ℝ) :
    x^2*y^2 ≤ k*x^4+y^4/k := by
  have h : x^2*y^2*k ≤ (k*x^4)*k+y^4 := by
    nlinarith only [sq_nonneg (k*x^2-y^2),
      mul_nonneg hk.le (mul_nonneg (sq_nonneg x) (sq_nonneg y))]
  have hd := div_le_div_of_nonneg_right h hk.le
  convert hd using 1 <;> field_simp

def retainedLiftDirectionalSecondConstant (A : ℝ) : ℝ :=
  retainedLiftFourthConstant A+retainedLiftDirectionalFourthConstant A

lemma retainedLiftDirectionalSecondConstant_pos (A : ℝ) :
    0 < retainedLiftDirectionalSecondConstant A :=
  add_pos (retainedLiftFourthConstant_pos A) (retainedLiftDirectionalFourthConstant_pos A)

set_option maxHeartbeats 1000000 in
/-- The small directional second moment consumes both fourth
moments. All Gaussian-rate conditions are proved from the dimension. -/
theorem uniform_retainedLiftGaussian_direction_second {n K : ℕ} (hK : 1 ≤ K)
    (A : ℝ) (hA : 0 ≤ A) (hscale : 8*A ≤ (K:ℝ))
    (hdim : 4*K*(K+2) ≤ n+K) (r v : Ambient K)
    (hr : ‖r‖^2 ≤ 1/(K:ℝ)) (hv : ‖v‖ ≤ 1) :
    let ρ := retainedRadialRate (((n+K:ℕ):ℝ)/2) K
    let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
    let F := fun z => (B z-1)^2*⟪z,v⟫_ℝ^2*
      Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
    Integrable F ∧ (∫ z,F z)/Real.sqrt π^K ≤
      retainedLiftDirectionalSecondConstant A/(K:ℝ) := by
  dsimp only
  let k : ℝ := K
  let ρ := retainedRadialRate (((n+K:ℕ):ℝ)/2) K
  let B := fun z : Ambient K => 1/2+‖z-r‖^2/k
  let F := fun z : Ambient K => (B z-1)^2*⟪z,v⟫_ℝ^2*
    Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
  let H := fun z : Ambient K => (B z-1)^4*Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
  let J := fun z : Ambient K => ⟪z,v⟫_ℝ^4*Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
  have hk0 : 0 < k := by dsimp [k]; positivity
  have hu := uniform_retainedLiftGaussian_fourth hK A hA hscale hdim r hr
  have hvu := uniform_retainedLiftGaussian_direction_fourth hK A hA hscale hdim r v hr hv
  have hGi := (hu.1.const_mul k).add (hvu.1.const_mul (1/k))
  have hFG (z : Ambient K) : F z ≤ k*H z+(1/k)*J z := by
    have h := mul_le_mul_of_nonneg_right
      (real_product_sq_le_scaled_fourth hk0 (B z-1) ⟪z,v⟫_ℝ)
      (show 0 ≤ Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2) by positivity)
    convert h using 1 <;> dsimp [F,H,J] <;> ring
  have hFi : Integrable F := hGi.mono'
    ((by dsimp [F,B]; fun_prop : Continuous F).aestronglyMeasurable) <|
      Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (by dsimp [F]; positivity : 0 ≤ F z)]
        exact hFG z
  refine ⟨hFi, ?_⟩
  have hm := div_le_div_of_nonneg_right (integral_mono hFi hGi hFG)
    (show 0 ≤ Real.sqrt π^K by positivity)
  apply hm.trans
  change (∫ z : Ambient K,k*H z+(1/k)*J z)/Real.sqrt π^K ≤ _
  rw [integral_add (hu.1.const_mul k) (hvu.1.const_mul (1/k))]
  simp only [integral_const_mul]
  have hb := add_le_add
    (mul_le_mul_of_nonneg_left hu.2 hk0.le)
    (mul_le_mul_of_nonneg_left hvu.2 (show 0 ≤ 1/k by positivity))
  change k*((∫ z,H z)/Real.sqrt π^K)+(1/k)*((∫ z,J z)/Real.sqrt π^K) ≤
    k*(retainedLiftFourthConstant A/k^2)+(1/k)*retainedLiftDirectionalFourthConstant A at hb
  calc
    _ = k*((∫ z,H z)/Real.sqrt π^K)+(1/k)*((∫ z,J z)/Real.sqrt π^K) := by ring
    _ ≤ _ := hb
    _ = _ := by dsimp [retainedLiftDirectionalSecondConstant]; field_simp; ring

end HighDimPolya

end
end

/-! ## The unretained directional moment of the replacement shell

The exact spherical second moment supplies the factor 1/n. Keeping this
factor is essential: the full radius has size comparable to n.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace

def replacementShellFive (s : ℝ) : ℝ :=
  (1+|s|)^5*Real.exp (-8*max s 0)

lemma replacementShellFive_pos (s : ℝ) : 0 < replacementShellFive s := by
  unfold replacementShellFive
  positivity

lemma continuous_replacementShellFive : Continuous replacementShellFive := by
  unfold replacementShellFive
  fun_prop

lemma replacementShellFive_polynomial (s : ℝ) :
    (1+|s|)^5 ≤ 3200000*Real.exp (|s|/4) := by
  have h : 1+|s| ≤ 20*Real.exp (|s|/20) := by
    have := Real.add_one_le_exp (|s|/20)
    linarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|s|) h 5
  have he : Real.exp (|s|/20)^5=Real.exp (|s|/4) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [mul_pow,he] at hp
  norm_num at hp ⊢
  exact hp

lemma exp_replacementShellFive_envelope {ρ : ℝ}
    (hlo : 1/2 ≤ ρ) (hhi : ρ ≤ 3/2) (s : ℝ) :
    Real.exp (ρ*s)*replacementShellFive s ≤ 50000*retainedShellEnvelope s := by
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (replacementShellFive_polynomial s)
      (Real.exp_pos (-8*max s 0)).le) (Real.exp_pos (ρ*s)).le
  unfold replacementShellFive
  apply h.trans
  have he : Real.exp (ρ*s)*(3200000*Real.exp (|s|/4)*Real.exp (-8*max s 0)) =
      3200000*Real.exp (ρ*s+|s|/4-8*max s 0) := by
    rw [show ρ*s+|s|/4-8*max s 0=(ρ*s+|s|/4)+(-8*max s 0) by ring,
      Real.exp_add (ρ*s+|s|/4) (-8*max s 0),Real.exp_add (ρ*s) (|s|/4)]
    ring
  rw [he]
  unfold retainedShellEnvelope
  rcases le_total s 0 with hs | hs
  · rw [ite_eq_left hs,abs_of_nonpos hs,max_eq_right hs]
    have h := Real.exp_le_exp.mpr (show ρ*s+|s|/4-8*max s 0 ≤ s/4 by
      rw [abs_of_nonpos hs,max_eq_right hs]
      nlinarith only [hlo,hs])
    rw [abs_of_nonpos hs,max_eq_right hs] at h
    nlinarith only [h]
  · by_cases hz : s=0
    · norm_num [hz]
    · have hspos : 0 < s := lt_of_le_of_ne hs (fun he => hz he.symm)
      rw [ite_eq_right (not_le.mpr hspos),abs_of_nonneg hs,max_eq_left hs]
      have h := Real.exp_le_exp.mpr (show ρ*s+s/4-8*s ≤ -s by
        nlinarith only [hhi,hs])
      nlinarith only [h]

set_option maxHeartbeats 1000000 in
theorem retainedDensity_replacementShell_radius_integral {p : ℝ} {K : ℕ}
    (h : (K:ℝ)/2+1 ≤ p) (hlo : 1/2 ≤ retainedRadialRate p K)
    (H : ℝ) (hH : 0 ≤ H) :
    Integrable (fun u => retainedRadialDensity p K u*(replacementShell (u-p+H)*u)) ∧
    (∫ u,retainedRadialDensity p K u*(replacementShell (u-p+H)*u)) ≤
      Real.exp (-retainedRadialRate p K*H)*((p+1)*50000*retainedShellMass) := by
  let L := Real.exp (-retainedRadialRate p K*H)*((p+1)*50000)
  have hp : 0 ≤ p := by
    have : (0:ℝ) ≤ (K:ℝ)/2 := by positivity
    linarith only [h,this]
  have hi : Integrable (fun u : ℝ => retainedShellEnvelope (u-p+H)) := by
    simpa only [sub_eq_add_neg,add_assoc] using
      integrable_retainedShellEnvelope.comp_add_right (-p+H)
  have hg := hi.const_mul L
  have hnonneg (u : ℝ) : 0 ≤ retainedRadialDensity p K u*(replacementShell (u-p+H)*u) := by
    by_cases hu : 0 < u
    · exact mul_nonneg (retainedRadialDensity_envelope h u).1
        (mul_nonneg (replacementShell_pos _).le hu.le)
    · simp [retainedRadialDensity,hu]
  have hbound (u : ℝ) :
      retainedRadialDensity p K u*(replacementShell (u-p+H)*u) ≤
        L*retainedShellEnvelope (u-p+H) := by
    by_cases hu : 0 < u
    · have hs : u ≤ (p+1)*(1+|u-p+H|) := by
        have ha := le_abs_self (u-p+H)
        have hm := mul_nonneg hp (abs_nonneg (u-p+H))
        nlinarith only [ha,hm,hH]
      have hshell : replacementShell (u-p+H)*u ≤ (p+1)*replacementShellFive (u-p+H) := by
        have hm := mul_le_mul_of_nonneg_left hs (replacementShell_pos (u-p+H)).le
        convert hm using 1; dsimp [replacementShell,replacementShellFive]; ring
      have hd := (retainedRadialDensity_envelope h u).2
      have hs5 := exp_replacementShellFive_envelope hlo
        (le_trans (retainedRadialRate_bounds h).2.le (by norm_num)) (u-p+H)
      apply (mul_le_mul_of_nonneg_left hshell (retainedRadialDensity_envelope h u).1).trans
      apply (mul_le_mul_of_nonneg_right hd
        (mul_nonneg (by linarith only [hp] : 0 ≤ p+1) (replacementShellFive_pos _).le)).trans
      have he : Real.exp (retainedRadialRate p K*(u-p)) =
          Real.exp (-retainedRadialRate p K*H)*Real.exp (retainedRadialRate p K*(u-p+H)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      have hm := mul_le_mul_of_nonneg_left hs5
        (show 0 ≤ Real.exp (-retainedRadialRate p K*H)*(p+1) by positivity)
      dsimp only [L]
      convert hm using 1 <;> ring
    · simp only [retainedRadialDensity,ite_eq_right hu,mul_zero,zero_mul]
      exact mul_nonneg (by dsimp [L]; positivity) (retainedShellEnvelope_nonneg _)
  have hactual : Integrable (fun u => retainedRadialDensity p K u*(replacementShell (u-p+H)*u)) :=
    hg.mono' (((measurable_retainedRadialDensity p K).mul
      ((continuous_replacementShell.measurable.comp (by fun_prop)).mul measurable_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (hnonneg u)]
        exact hbound u)
  refine ⟨hactual,(integral_mono hactual hg hbound).trans_eq ?_⟩
  rw [integral_const_mul]
  have ht := integral_add_right_eq_self retainedShellEnvelope (-p+H) (μ := volume)
  have ht' : (∫ u,retainedShellEnvelope (u-p+H))=retainedShellMass := by
    simpa only [retainedShellMass,sub_eq_add_neg,add_assoc] using ht
  rw [ht']
  dsimp [L]
  ring

lemma integrable_angular_replacementShell_radius {n : ℕ} (hn : 0 < n) (p H : ℝ) :
    Integrable (fun y : Ambient n => replacementShell (‖y‖^2-p+H)*‖y‖^2)
      (angularFrequencyMeasure n) := by
  have hi := (integrable_retainedGaussian_radius_pow hn (by norm_num : (0:ℝ) < 1/4) 1).smul_measure
    (c := ENNReal.ofReal (((2*π:ℝ)^n)⁻¹)) ENNReal.ofReal_ne_top
  simp only [pow_one] at hi
  have hg := hi.const_mul (65536*Real.exp ((p-H)/4))
  apply hg.mono' (((continuous_replacementShell.comp (by fun_prop)).mul
    (continuous_norm.pow 2)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y => by
    change ‖replacementShell (‖y‖^2-p+H)*‖y‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (replacementShell_pos _).le (sq_nonneg ‖y‖))]
    have h := mul_le_mul_of_nonneg_right (replacementShell_gaussian (‖y‖^2-p+H))
      (sq_nonneg ‖y‖)
    convert h using 1
    have he : Real.exp ((p-H)/4)*Real.exp (-(1/4:ℝ)*‖y‖^2) =
        Real.exp (-(‖y‖^2-p+H)/4) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = 65536*(Real.exp ((p-H)/4)*Real.exp (-(1/4:ℝ)*‖y‖^2))*‖y‖^2 := by ring
      _ = _ := by rw [he]

set_option maxHeartbeats 1000000 in
theorem angular_replacementShell_direction_retained_bound {n K : ℕ} (hn : 0 < n)
    (hlo : 1/2 ≤ retainedRadialRate (((n+K:ℕ):ℝ)/2) K)
    (hsize : ((n+K:ℕ):ℝ)/2+1 ≤ 3*(n:ℝ)) (H : ℝ) (hH : 0 ≤ H)
    (v : Ambient n) (hv : ‖v‖ ≤ 1) :
    Integrable (fun y : Ambient n => replacementShell (‖y‖^2-((n+K:ℕ):ℝ)/2+H)*⟪y,v⟫_ℝ^2)
      (angularFrequencyMeasure n) ∧
    (∫ y : Ambient n,replacementShell (‖y‖^2-((n+K:ℕ):ℝ)/2+H)*⟪y,v⟫_ℝ^2
      ∂angularFrequencyMeasure n) ≤
      (radialWeylDensity (n+K)*(2*π)^K/Real.sqrt π^K)*
        (Real.exp (-retainedRadialRate (((n+K:ℕ):ℝ)/2) K*H)*(150000*retainedShellMass)) := by
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let h := fun u : ℝ => replacementShell (u-p+H)
  let T := radialWeylDensity (n+K)*(2*π)^K/Real.sqrt π^K
  let L := Real.exp (-retainedRadialRate p K*H)*50000*retainedShellMass
  have hp : 0 < p := by dsimp [p]; positivity
  have hbase : (K:ℝ)/2+1 ≤ p := by
    unfold retainedRadialRate at hlo
    have hh : ((K:ℝ)/2+1)/p ≤ 1 := by change 1/2 ≤ 1-((K:ℝ)/2+1)/p at hlo; linarith
    exact (div_le_one hp).mp hh
  have hi := integrable_angular_replacementShell_radius hn p H
  have hh : Measurable h := continuous_replacementShell.measurable.comp (by fun_prop)
  have hdi := integrable_radial_direction h hh hi v
  refine ⟨hdi, ?_⟩
  have heq := radial_direction_second_moment h hh hi v
  have hT : 0 ≤ T := by
    dsimp [T]
    exact div_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
      (by positivity)) (by positivity)
  have hradius : (∫ y : Ambient n,h (‖y‖^2)*‖y‖^2 ∂angularFrequencyMeasure n) ≤
      T*((p+1)*L) := by
    rw [angular_integral_retainedRadialDensity (K := K) hn
      (fun u : ℝ => h u*u)]
    have hb := mul_le_mul_of_nonneg_left
      (retainedDensity_replacementShell_radius_integral hbase hlo H hH).2
      hT
    convert hb using 1; dsimp [h,T,L]; ring
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hv2 : ‖v‖^2 ≤ 1 := by nlinarith only [hv,norm_nonneg v]
  have hL : 0 ≤ L := by dsimp [L]; exact mul_nonneg (by positivity) retainedShellMass_nonneg
  have hnonneg : 0 ≤ ∫ y : Ambient n,h (‖y‖^2)*‖y‖^2 ∂angularFrequencyMeasure n :=
    integral_nonneg fun y => mul_nonneg (replacementShell_pos _).le (sq_nonneg ‖y‖)
  have hmul := (mul_le_mul_of_nonneg_left hradius (sq_nonneg ‖v‖)).trans
    ((mul_le_mul_of_nonneg_right hv2 (mul_nonneg hT (mul_nonneg (by positivity) hL))).trans
      (by simpa only [one_mul,mul_assoc] using
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsize hL) hT))
  rw [← heq] at hmul
  have hmul' : (n:ℝ)*(∫ y : Ambient n,h (‖y‖^2)*⟪y,v⟫_ℝ^2
      ∂angularFrequencyMeasure n) ≤ (n:ℝ)*(T*(3*L)) := by
    convert hmul using 1; ring
  have hd := (mul_le_mul_iff_of_pos_left hn0).mp hmul'
  convert hd using 1; dsimp [T,L,p]; ring

end HighDimPolya

end
end
