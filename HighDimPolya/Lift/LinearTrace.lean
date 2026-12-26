/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Replacement
import Mathlib.Tactic

/-! # Linear trace term and midpoint integration -/

/-! ## The square-root midpoint shell

The weaker positive tail needed for sqrt(q) is integrated with its own
dimension-independent envelope. Integrability is established first.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real

def midpointHalfShell (s : ℝ) : ℝ := (1+|s|)*Real.exp (-2*max s 0)

lemma midpointHalfShell_pos (s : ℝ) : 0 < midpointHalfShell s := by
  unfold midpointHalfShell
  positivity

lemma continuous_midpointHalfShell : Continuous midpointHalfShell := by
  unfold midpointHalfShell
  fun_prop

lemma midpointHalfShell_sq (s : ℝ) : midpointHalfShell s^2 = midpointShell s := by
  unfold midpointHalfShell midpointShell
  rw [mul_pow, ← Real.exp_natCast_mul]
  norm_num only [Nat.cast_ofNat]
  congr 2
  ring

lemma halfShell_polynomial (s : ℝ) : 1+|s| ≤ 8*Real.exp (|s|/4) := by
  have h := Real.add_one_le_exp (|s|/4)
  linarith [Real.exp_pos (|s|/4)]

def retainedHalfShellEnvelope (s : ℝ) : ℝ :=
  if s ≤ 0 then 8*Real.exp (s/4) else 8*Real.exp (-s/2)

lemma retainedHalfShellEnvelope_nonneg (s : ℝ) :
    0 ≤ retainedHalfShellEnvelope s := by
  unfold retainedHalfShellEnvelope
  split <;> positivity

lemma integrable_retainedHalfShellEnvelope : Integrable retainedHalfShellEnvelope := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun s : ℝ => 8*Real.exp ((1/4)*s)) (Iic 0) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/4) 0).const_mul 8
    apply hi.congr_fun _ measurableSet_Iic
    intro s hs
    simp only [retainedHalfShellEnvelope, ite_eq_left (show s ≤ 0 from hs)]
    congr 2
    ring
  · have hi : IntegrableOn (fun s : ℝ => 8*Real.exp (-(1/2)*s)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0) 0).const_mul 8
    apply hi.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [retainedHalfShellEnvelope, ite_eq_right (not_le.mpr (show 0 < s from hs))]
    congr 2
    ring

def retainedHalfShellMass : ℝ := ∫ s, retainedHalfShellEnvelope s

lemma retainedHalfShellMass_nonneg : 0 ≤ retainedHalfShellMass :=
  integral_nonneg retainedHalfShellEnvelope_nonneg

lemma exp_midpointHalfShell_envelope {ρ : ℝ} (hlo : 1/2 ≤ ρ) (hhi : ρ ≤ 1) (s : ℝ) :
    Real.exp (ρ*s)*midpointHalfShell s ≤ retainedHalfShellEnvelope s := by
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (halfShell_polynomial s)
      (Real.exp_pos (-2*max s 0)).le) (Real.exp_pos (ρ*s)).le
  unfold midpointHalfShell
  apply hb.trans
  rw [show Real.exp (ρ*s)*(8*Real.exp (|s|/4)*Real.exp (-2*max s 0)) =
      8*Real.exp (ρ*s+|s|/4-2*max s 0) by
        rw [show ρ*s+|s|/4-2*max s 0 =
          (ρ*s+|s|/4)+(-2*max s 0) by ring,Real.exp_add,Real.exp_add]; ring]
  unfold retainedHalfShellEnvelope
  by_cases hs : s ≤ 0
  · rw [ite_eq_left hs,abs_of_nonpos hs,max_eq_right hs]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    nlinarith only [hs,hlo]
  · have hs0 : 0 ≤ s := (lt_of_not_ge hs).le
    rw [ite_eq_right hs,abs_of_nonneg hs0,max_eq_left hs0]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    nlinarith only [hs0,hhi]

lemma retainedDensity_midpointHalfShell_le {p : ℝ} {K : ℕ}
    (h : (K:ℝ)/2+1 ≤ p) (hlo : 1/2 ≤ retainedRadialRate p K) (H u : ℝ) :
    retainedRadialDensity p K u*midpointHalfShell (u-p+H) ≤
      Real.exp (-retainedRadialRate p K*H)*retainedHalfShellEnvelope (u-p+H) := by
  have hρ := (retainedRadialDensity_envelope h u).2
  have hs := exp_midpointHalfShell_envelope hlo (retainedRadialRate_bounds h).2.le (u-p+H)
  apply (mul_le_mul_of_nonneg_right hρ (midpointHalfShell_pos _).le).trans
  have he : Real.exp (retainedRadialRate p K*(u-p)) =
      Real.exp (-retainedRadialRate p K*H)*
        Real.exp (retainedRadialRate p K*(u-p+H)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

theorem retainedDensity_midpointHalfShell_integral {p : ℝ} {K : ℕ}
    (h : (K:ℝ)/2+1 ≤ p) (hlo : 1/2 ≤ retainedRadialRate p K) (H : ℝ) :
    Integrable (fun u => retainedRadialDensity p K u*midpointHalfShell (u-p+H)) ∧
    (∫ u,retainedRadialDensity p K u*midpointHalfShell (u-p+H)) ≤
      Real.exp (-retainedRadialRate p K*H)*retainedHalfShellMass := by
  have hi : Integrable (fun u : ℝ => retainedHalfShellEnvelope (u-p+H)) := by
    simpa only [sub_eq_add_neg,add_assoc] using
      integrable_retainedHalfShellEnvelope.comp_add_right (-p+H)
  have hm := hi.const_mul (Real.exp (-retainedRadialRate p K*H))
  have hactual : Integrable (fun u => retainedRadialDensity p K u*midpointHalfShell (u-p+H)) := by
    apply hm.mono' (by
      exact ((measurable_retainedRadialDensity p K).mul
        (continuous_midpointHalfShell.measurable.comp (by fun_prop))).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (mul_nonneg (retainedRadialDensity_envelope h u).1
        (midpointHalfShell_pos _).le)]
      exact retainedDensity_midpointHalfShell_le h hlo H u
  refine ⟨hactual,(integral_mono hactual hm
    (retainedDensity_midpointHalfShell_le h hlo H)).trans_eq ?_⟩
  rw [integral_const_mul]
  have he := integral_add_right_eq_self retainedHalfShellEnvelope (-p+H) (μ := volume)
  simpa only [retainedHalfShellMass,sub_eq_add_neg,add_assoc] using congrArg
    (fun x : ℝ => Real.exp (-retainedRadialRate p K*H)*x) he

lemma midpointHalfShell_gaussian (s : ℝ) :
    midpointHalfShell s ≤ 8*Real.exp (-s/4) := by
  have hb := mul_le_mul_of_nonneg_right (halfShell_polynomial s)
    (Real.exp_pos (-2*max s 0)).le
  unfold midpointHalfShell
  apply hb.trans
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  rcases le_total s 0 with hs | hs
  · rw [abs_of_nonpos hs,max_eq_right hs]
    linarith
  · rw [abs_of_nonneg hs,max_eq_left hs]
    linarith

theorem integrable_angular_midpointHalfShell {n : ℕ} (p H : ℝ) :
    Integrable (fun y : Ambient n => midpointHalfShell (‖y‖^2-p+H))
      (angularFrequencyMeasure n) := by
  have hi := (integrable_angular_gaussian (d := n) (by norm_num : (0:ℝ) < 1/4)).const_mul
    (8*Real.exp ((p-H)/4))
  apply hi.mono' (continuous_midpointHalfShell.comp (by fun_prop)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    change ‖midpointHalfShell (‖y‖^2-p+H)‖ ≤
      8*Real.exp ((p-H)/4)*Real.exp (-(1/4:ℝ)*‖y‖^2)
    rw [Real.norm_of_nonneg (midpointHalfShell_pos _).le]
    convert midpointHalfShell_gaussian (‖y‖^2-p+H) using 1
    rw [mul_assoc,← Real.exp_add]
    congr 1
    ring_nf

theorem angular_midpointHalfShell_retained_bound {n K : ℕ} (hn : 0 < n)
    (hlo : 1/2 ≤ retainedRadialRate (((n+K:ℕ):ℝ)/2) K) (H : ℝ) :
    (∫ y : Ambient n,midpointHalfShell (‖y‖^2-((n+K:ℕ):ℝ)/2+H)
      ∂angularFrequencyMeasure n) ≤
      (radialWeylDensity (n+K)*(2*π)^K/Real.sqrt π^K)*
        (Real.exp (-retainedRadialRate (((n+K:ℕ):ℝ)/2) K*H)*retainedHalfShellMass) := by
  have hp : 0 < ((n+K:ℕ):ℝ)/2 := by positivity
  have h : (K:ℝ)/2+1 ≤ ((n+K:ℕ):ℝ)/2 := by
    unfold retainedRadialRate at hlo
    have hh : ((K:ℝ)/2+1)/(((n+K:ℕ):ℝ)/2) ≤ 1 := by linarith
    exact (div_le_one hp).mp hh
  rw [angular_integral_retainedRadialDensity (K := K) hn
    (fun u => midpointHalfShell (u-((n+K:ℕ):ℝ)/2+H))]
  have hw := (radialWeylDensity_pos (show 0 < n+K by omega)).le
  exact mul_le_mul_of_nonneg_left (retainedDensity_midpointHalfShell_integral h hlo H).2
    (by positivity)

end HighDimPolya

end
end

/-! ## Full-frequency square-root midpoint integration

The same coordinate chart and translations used for D are used here.
This module supplies the weaker shell integral used by the linear trace.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace

set_option maxHeartbeats 800000 in
theorem iterated_retained_halfMidpoint_bound {n K : ℕ} (hn : 0 < n)
    (a C h : ℝ) (ha : 0 ≤ a) (r : Ambient K)
    (hρ : 1/2 ≤ retainedRadialRate (((n+K:ℕ):ℝ)/2) K)
    (hβ : 1/2 ≤ retainedRadialRate (((n+K:ℕ):ℝ)/2) K-2*a)
    (hcap : (K:ℝ)*(1-(retainedRadialRate (((n+K:ℕ):ℝ)/2) K-2*a)) ≤ C) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let ρ := retainedRadialRate p K
    let F := fun z : Ambient K => Real.exp (a*‖z-r‖^2)*
      ∫ y : Ambient n,midpointHalfShell (‖y‖^2-p+‖z‖^2+h) ∂angularFrequencyMeasure n
    Integrable F (angularFrequencyMeasure K) ∧
    (∫ z,F z ∂angularFrequencyMeasure K) ≤
      radialWeylDensity (n+K)*retainedHalfShellMass*
        Real.exp (2*a*‖r‖^2-ρ*h+C) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let ρ := retainedRadialRate p K
  let β := ρ-2*a
  let w := radialWeylDensity (n+K)
  let A := w*(2*π)^K/Real.sqrt π^K
  let F := fun z : Ambient K => Real.exp (a*‖z-r‖^2)*
    ∫ y : Ambient n,midpointHalfShell (‖y‖^2-p+‖z‖^2+h) ∂angularFrequencyMeasure n
  let L := A*retainedHalfShellMass*Real.exp (2*a*‖r‖^2-ρ*h)
  have hw : 0 < w := radialWeylDensity_pos (by omega)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hM := retainedHalfShellMass_nonneg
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
    exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (midpointHalfShell_pos _).le)
  have hFbound (z : Ambient K) : F z ≤ L*Real.exp (-β*‖z‖^2) := by
    have hinner := angular_midpointHalfShell_retained_bound hn hρ (‖z‖^2+h)
    have hi : (∫ y : Ambient n,midpointHalfShell (‖y‖^2-p+‖z‖^2+h)
        ∂angularFrequencyMeasure n) ≤ A*(Real.exp (-ρ*(‖z‖^2+h))*retainedHalfShellMass) := by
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
      (mul_nonneg hA retainedHalfShellMass_nonneg)
    convert hm using 1
    · rw [show a*‖z-r‖^2-ρ*(‖z‖^2+h) =
        a*‖z-r‖^2+(-ρ*(‖z‖^2+h)) by ring,Real.exp_add]
      ring
    · dsimp [L]
      rw [show 2*a*‖r‖^2-ρ*h-β*‖z‖^2 =
        (2*a*‖r‖^2-ρ*h)+(-β*‖z‖^2) by ring,Real.exp_add]
      ring
  have hsm : StronglyMeasurable
      (fun zy : Ambient K × Ambient n => midpointHalfShell (‖zy.2‖^2-p+‖zy.1‖^2+h)) :=
    (continuous_midpointHalfShell.comp (by fun_prop)).stronglyMeasurable
  have hFsm : AEStronglyMeasurable F (angularFrequencyMeasure K) :=
    (((by fun_prop : Continuous (fun z : Ambient K => Real.exp (a*‖z-r‖^2))).stronglyMeasurable).mul
      (hsm.integral_prod_right' (ν := angularFrequencyMeasure n))).aestronglyMeasurable
  have hG := (integrable_angular_gaussian (d := K) hβ0).const_mul L
  have hFi : Integrable F (angularFrequencyMeasure K) := by
    apply hG.mono' hFsm
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hF0 z)]
      exact hFbound z
  refine ⟨hFi,(integral_mono hFi hG hFbound).trans ?_⟩
  rw [integral_const_mul,angularFrequencyMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  have hmass := normalized_retainedGaussian_le hβ hβ1 hcap
  have hmul := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ w*retainedHalfShellMass*Real.exp (2*a*‖r‖^2-ρ*h) by positivity)
  have hπ : (2*π:ℝ)^K ≠ 0 := by positivity
  have hsπ : Real.sqrt π^K ≠ 0 := by positivity
  convert hmul using 1
  · dsimp [L,A,β,ρ,p]
    field_simp
  · change w*retainedHalfShellMass*Real.exp (2*a*‖r‖^2-ρ*h+C) =
      w*retainedHalfShellMass*Real.exp (2*a*‖r‖^2-ρ*h)*Real.exp C
    rw [Real.exp_add]
    ring

set_option maxHeartbeats 800000 in
theorem uniform_retained_halfMidpoint_bound {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (t h : ℝ) (hh : 0 ≤ h)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t)
    (hdim : 4*K*(K+2) ≤ n+K) (r : Ambient K) (hr : ‖r‖^2 ≤ 1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let a := 8/((K:ℝ)*profileRatio t)
    let F := fun z : Ambient K => Real.exp (a*‖z-r‖^2)*
      ∫ y : Ambient n,midpointHalfShell (‖y‖^2-p+‖z‖^2+h) ∂angularFrequencyMeasure n
    Integrable F (angularFrequencyMeasure K) ∧
    (∫ z,F z ∂angularFrequencyMeasure K) ≤
      radialWeylDensity (n+K)*retainedHalfShellMass*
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
  have ht := iterated_retained_halfMidpoint_bound hn a (1/4+16/profileRatio t) h ha r
    (show 1/2 ≤ ρ by linarith only [hρ]) hβ hcap
  have hr1 : ‖r‖^2 ≤ 1 := by
    have hi : 1/k ≤ 1 := (div_le_one hk0).mpr hk
    exact hr.trans hi
  have hcost : 2*a*‖r‖^2 ≤ 1/4 := by
    have hm := mul_le_mul_of_nonneg_left hr1 (show 0 ≤ 2*a by positivity)
    linarith only [hm,ha2]
  refine ⟨ht.1,ht.2.trans ?_⟩
  have hw := (radialWeylDensity_pos (show 0 < n+K by omega)).le
  have hM := retainedHalfShellMass_nonneg
  have he : 2*a*‖r‖^2-ρ*h+(1/4+16/profileRatio t) ≤
      (1/2+16/profileRatio t)+(-h/2) := by
    nlinarith only [hcost,hρ,hh]
  have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (mul_nonneg hw hM)
  convert hm using 1
  simp only [Real.exp_add]
  ring

set_option maxHeartbeats 800000 in
theorem angular_retainedFrame_halfMidpoint_bound {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (t h : ℝ) (hh : 0 ≤ h)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let a := 8/((K:ℝ)*profileRatio t)
    let F := fun x : Ambient (n+K) =>
      Real.exp (a*(∑ j : Fin K,⟪x,coordinate (e j)⟫_ℝ^2))*
        midpointHalfShell (‖x+r‖^2-p+h)
    Integrable F (angularFrequencyMeasure (n+K)) ∧
    (∫ x,F x ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*retainedHalfShellMass*
        Real.exp (1/2+16/profileRatio t)*Real.exp (-h/2) := by
  dsimp only
  let Q := retainedFrameSplit e he
  let rz := (Q r).1
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let a := 8/((K:ℝ)*profileRatio t)
  let G := fun zy : Ambient K × Ambient n =>
    Real.exp (a*‖zy.1-rz‖^2)*midpointHalfShell (‖zy.2‖^2-p+‖zy.1‖^2+h)
  have hrz : ‖rz‖^2 ≤ 1/(K:ℝ) :=
    (retainedFrameSplit_selection e he r).symm.trans_le hr
  have hu := uniform_retained_halfMidpoint_bound hn hK t h hh hscale hdim rz hrz
  have hGsm : AEStronglyMeasurable G
      ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) :=
    ((by dsimp [G,midpointHalfShell]; fun_prop : Continuous G).stronglyMeasurable).aestronglyMeasurable
  have hGi : Integrable G
      ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) := by
    apply (integrable_prod_iff hGsm).mpr
    constructor
    · exact Filter.Eventually.of_forall fun z =>
        (integrable_angular_midpointHalfShell p (‖z‖^2+h)).const_mul
          (Real.exp (a*‖z-rz‖^2)) |>.congr (Filter.Eventually.of_forall fun y => by
            dsimp [G]; congr 2; ring)
    · convert hu.1 using 1
      funext z
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change ‖G (z,y)‖ = G (z,y)
        exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (midpointHalfShell_pos _).le)
  have hQ := retainedFrameSplit_angular_measurePreserving e he
  have hQi := hQ.integrable_comp_of_integrable hGi
  have htransi := hQi.comp_add_right r
  have hident (x : Ambient (n+K)) :
      G (Q (x+r)) =
        Real.exp (a*(∑ j : Fin K,⟪x,coordinate (e j)⟫_ℝ^2))*
          midpointHalfShell (‖x+r‖^2-p+h) := by
    have hnorm := retainedFrameSplit_norm_sq e he (x+r)
    have hnorm' : ‖x+r‖^2 = ‖(Q x).1+(Q r).1‖^2+‖(Q x+Q r).2‖^2 := by
      simpa only [map_add,Prod.fst_add] using hnorm
    have hsel := retainedFrameSplit_selection e he x
    dsimp [G,rz]
    rw [map_add,Prod.fst_add,add_sub_cancel_right,← hsel]
    congr 2
    linarith only [hnorm']
  have hactuali := htransi.congr (Filter.Eventually.of_forall hident)
  refine ⟨hactuali,?_⟩
  have hme := Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have heq := hQ.integral_comp hme G
  have hshift := integral_add_right_eq_self (fun x => G (Q x)) r
    (μ := angularFrequencyMeasure (n+K))
  have hprod := integral_prod G hGi
  have heqactual : (∫ x : Ambient (n+K),
      Real.exp (a*(∑ j : Fin K,⟪x,coordinate (e j)⟫_ℝ^2))*
        midpointHalfShell (‖x+r‖^2-p+h) ∂angularFrequencyMeasure (n+K)) =
      ∫ z : Ambient K,Real.exp (a*‖z-rz‖^2)*
        (∫ y : Ambient n,midpointHalfShell (‖y‖^2-p+‖z‖^2+h)
          ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure K := by
    rw [← integral_congr_ae (Filter.Eventually.of_forall hident),hshift,heq,hprod]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      dsimp [G]
      rw [integral_const_mul]
  rw [heqactual]
  exact hu.2

def liftedMidpointHalfMajorant {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (r ξ v : Ambient d) : ℝ :=
  let m := ξ+(1/2:ℝ) • v
  let S := ‖m+r‖^2-E+‖v‖^2/4
  2*liftedEnvelopeConstant t*
    Real.exp (8*gradientLiftWeight R e m/profileRatio t+
      (∑ j : Fin K,⟪v,coordinate (e j)⟫_ℝ^2)/(R^2*profileRatio t))*
    midpointHalfShell S

lemma liftedMidpointHalfMajorant_nonneg {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r ξ v : Ambient d) :
    0 ≤ liftedMidpointHalfMajorant E t R e r ξ v := by
  unfold liftedMidpointHalfMajorant
  exact mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (liftedEnvelopeConstant_pos t).le) (Real.exp_pos _).le)
      (midpointHalfShell_pos _).le

set_option maxHeartbeats 800000 in
theorem liftedTrialSymbol_sqrt_midpoint_product {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r ξ v : Ambient d) :
    Real.sqrt (liftedTrialSymbol E t R e r ξ)*
      Real.sqrt (liftedTrialSymbol E t R e r (ξ+v)) ≤
      liftedMidpointHalfMajorant E t R e r ξ v := by
  let m := ξ+(1/2:ℝ) • v
  let S := ‖m+r‖^2-E+‖v‖^2/4
  let A := 8*gradientLiftWeight R e m/profileRatio t+
    (∑ j : Fin K,⟪v,coordinate (e j)⟫_ℝ^2)/(R^2*profileRatio t)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) (gradientLiftWeight_pos _ _ _).le)
      (profileRatio_pos t).le) (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (profileRatio_pos t).le))
  have hE : Real.exp A ≤ (Real.exp A)^2 := by
    have h := Real.one_le_exp_iff.mpr hA
    nlinarith [Real.exp_pos A]
  have hm : liftedMidpointMajorant E t R e r ξ v ≤
      (liftedMidpointHalfMajorant E t R e r ξ v)^2 := by
    have ht := mul_le_mul_of_nonneg_left hE
      (show 0 ≤ 4*(liftedEnvelopeConstant t)^2*(midpointHalfShell S)^2 by positivity)
    convert ht using 1
    · unfold liftedMidpointMajorant
      dsimp only
      rw [midpointHalfShell_sq]
      dsimp [midpointShell,m,S,A]
      ring
    · unfold liftedMidpointHalfMajorant
      dsimp [m,S,A]
      ring
  have hprod := (liftedTrialSymbol_midpoint_product E t R e r ξ v).trans hm
  have hq1 := (liftedTrialSymbol_pos E t R e r ξ).le
  have hq2 := (liftedTrialSymbol_pos E t R e r (ξ+v)).le
  have hs1 := Real.sq_sqrt hq1
  have hs2 := Real.sq_sqrt hq2
  have hsq : (Real.sqrt (liftedTrialSymbol E t R e r ξ)*
      Real.sqrt (liftedTrialSymbol E t R e r (ξ+v)))^2 ≤
      (liftedMidpointHalfMajorant E t R e r ξ v)^2 := by
    rw [mul_pow,hs1,hs2]
    exact hprod
  exact (sq_le_sq₀ (by positivity) (liftedMidpointHalfMajorant_nonneg E t R e r ξ v)).mp hsq

def liftedMidpointHalfIntegralConstant (t : ℝ) : ℝ :=
  2*liftedEnvelopeConstant t*retainedHalfShellMass*Real.exp (1/2+20/profileRatio t)

lemma liftedMidpointHalfIntegralConstant_nonneg (t : ℝ) :
    0 ≤ liftedMidpointHalfIntegralConstant t := by
  unfold liftedMidpointHalfIntegralConstant
  exact mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (liftedEnvelopeConstant_pos t).le) retainedHalfShellMass_nonneg)
      (Real.exp_pos _).le

set_option maxHeartbeats 800000 in
theorem liftedMidpointHalfMajorant_integral_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) :
    Integrable (fun ξ => liftedMidpointHalfMajorant (((n+K:ℕ):ℝ)/2) t R e r ξ v)
      (angularFrequencyMeasure (n+K)) ∧
    (∫ ξ,liftedMidpointHalfMajorant (((n+K:ℕ):ℝ)/2) t R e r ξ v
      ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*liftedMidpointHalfIntegralConstant t*
        Real.exp (-‖v‖^2/16) := by
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let a := 8/((K:ℝ)*profileRatio t)
  let S := ∑ j : Fin K,⟪v,coordinate (e j)⟫_ℝ^2
  let C := 2*liftedEnvelopeConstant t*
    Real.exp (4/profileRatio t+2*S/((K:ℝ)*profileRatio t))
  let F := fun x : Ambient (n+K) =>
    Real.exp (a*(∑ j : Fin K,⟪x,coordinate (e j)⟫_ℝ^2))*
      midpointHalfShell (‖x+r‖^2-p+‖v‖^2/4)
  have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hrat := profileRatio_pos t
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (liftedEnvelopeConstant_pos t).le) (Real.exp_pos _).le
  have hu := angular_retainedFrame_halfMidpoint_bound hn hK t (‖v‖^2/4)
    (by positivity) hscale hdim e he r hr
  have hident (ξ : Ambient (n+K)) :
      liftedMidpointHalfMajorant p t R e r ξ v = C*F (ξ+(1/2:ℝ) • v) := by
    unfold liftedMidpointHalfMajorant gradientLiftWeight
    dsimp only
    rw [hR]
    have heq (X : ℝ) :
        8*(1/2+X/(2*((K:ℝ)/2)))/profileRatio t+
          S/(((K:ℝ)/2)*profileRatio t) =
        (4/profileRatio t+2*S/((K:ℝ)*profileRatio t))+a*X := by
      dsimp [a]
      field_simp; ring
    rw [show (∑ j : Fin K,⟪v,coordinate (e j)⟫_ℝ^2) = S from rfl,heq,Real.exp_add]
    dsimp [C,F]
    ring
  have hi := (hu.1.const_mul C).comp_add_right ((1/2:ℝ) • v)
  have hactuali : Integrable (fun ξ => liftedMidpointHalfMajorant p t R e r ξ v)
      (angularFrequencyMeasure (n+K)) :=
    hi.congr (Filter.Eventually.of_forall fun ξ => (hident ξ).symm)
  refine ⟨hactuali,?_⟩
  change (∫ ξ,liftedMidpointHalfMajorant p t R e r ξ v
    ∂angularFrequencyMeasure (n+K)) ≤ _
  simp_rw [hident]
  rw [integral_const_mul,integral_add_right_eq_self]
  have hm := mul_le_mul_of_nonneg_left hu.2 hC
  apply hm.trans
  have hS := coordinateSelection_sq_le e he v
  have hcost : 2*S/((K:ℝ)*profileRatio t) ≤ ‖v‖^2/32 := by
    apply (div_le_iff₀ (mul_pos hk hrat)).mpr
    dsimp [S]
    nlinarith only [hS,mul_nonneg (sq_nonneg ‖v‖) (sub_nonneg.mpr hscale)]
  have hexp : (4/profileRatio t+2*S/((K:ℝ)*profileRatio t))+
      (1/2+16/profileRatio t)+(-((‖v‖^2/4)/2)) ≤
      (1/2+20/profileRatio t)+(-‖v‖^2/16) := by
    calc
      _ = (1/2+20/profileRatio t)+(2*S/((K:ℝ)*profileRatio t)-‖v‖^2/8) := by ring
      _ ≤ _ := by linarith only [hcost,sq_nonneg ‖v‖]
  have hb := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
    (show 0 ≤ radialWeylDensity (n+K)*2*liftedEnvelopeConstant t*retainedHalfShellMass from
      mul_nonneg (mul_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
        (by norm_num)) (liftedEnvelopeConstant_pos t).le) retainedHalfShellMass_nonneg)
  convert hb using 1
  · dsimp [C]
    simp only [Real.exp_add]
    ring_nf
  · dsimp [liftedMidpointHalfIntegralConstant]
    simp only [Real.exp_add]
    ring

end HighDimPolya

end
end

/-! ## Traces of bounded operators times positive HS factors

The two factors may have different source Hilbert spaces. The trace is
the absolutely convergent diagonal of the operator, and its
basis independence follows from the proved double Parseval identity.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal
variable {H G F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

lemma bounded_positive_factor_diagonal (T : H →L[ℂ] G) (K : G →L[ℂ] G) (v : G) :
    ⟪v,K.comp (T.comp (adjoint T)) v⟫_ℂ =
      ⟪(adjoint T).comp (adjoint K) v,adjoint T v⟫_ℂ := by
  simp only [comp_apply]
  rw [adjoint_inner_left T, adjoint_inner_left K]

lemma bounded_positive_factor_diagonal_summable {ι κ : Type*}
    (T : H →L[ℂ] G) (K : G →L[ℂ] G)
    (a : HilbertBasis ι ℂ H) (b : HilbertBasis κ ℂ G)
    (hT : hilbertSchmidtEnergy T a < ⊤) :
    Summable (fun j => ⟪b j,K.comp (T.comp (adjoint T)) (b j)⟫_ℂ) := by
  have hTa : hilbertSchmidtEnergy (adjoint T) b < ⊤ := by
    rwa [hilbertSchmidtEnergy_adjoint T a b]
  have hKT : hilbertSchmidtEnergy ((adjoint T).comp (adjoint K)) b < ⊤ :=
    (hilbertSchmidtEnergy_comp_right (adjoint T) (adjoint K) b b).trans_lt
      (ENNReal.mul_lt_top hTa ENNReal.ofReal_lt_top)
  simpa only [bounded_positive_factor_diagonal] using
    hs_summable_diagonal ((adjoint T).comp (adjoint K)) (adjoint T) b hKT hTa

theorem bounded_positive_factor_trace_basis_independent {ι κ ν : Type*}
    (T : H →L[ℂ] G) (K : G →L[ℂ] G)
    (a : HilbertBasis ι ℂ H) (b : HilbertBasis κ ℂ G) (c : HilbertBasis ν ℂ G)
    (hT : hilbertSchmidtEnergy T a < ⊤) :
    (∑' j, ⟪b j,K.comp (T.comp (adjoint T)) (b j)⟫_ℂ) =
      ∑' k, ⟪c k,K.comp (T.comp (adjoint T)) (c k)⟫_ℂ := by
  have hTa : hilbertSchmidtEnergy (adjoint T) b < ⊤ := by
    rwa [hilbertSchmidtEnergy_adjoint T a b]
  have hKT : hilbertSchmidtEnergy ((adjoint T).comp (adjoint K)) b < ⊤ :=
    (hilbertSchmidtEnergy_comp_right (adjoint T) (adjoint K) b b).trans_lt
      (ENNReal.mul_lt_top hTa ENNReal.ofReal_lt_top)
  simpa only [hsProductTrace, bounded_positive_factor_diagonal] using
    hsProductTrace_basis_independent ((adjoint T).comp (adjoint K))
      (adjoint T) b c hKT hTa

lemma bounded_factor_difference_diagonal_summable {ι κ ν : Type*}
    (T : H →L[ℂ] G) (S : F →L[ℂ] G) (K : G →L[ℂ] G)
    (a : HilbertBasis ι ℂ H) (a' : HilbertBasis κ ℂ F)
    (b : HilbertBasis ν ℂ G)
    (hT : hilbertSchmidtEnergy T a < ⊤)
    (hS : hilbertSchmidtEnergy S a' < ⊤) :
    Summable (fun j => ⟪b j,
      K.comp (T.comp (adjoint T) - S.comp (adjoint S)) (b j)⟫_ℂ) := by
  simpa only [comp_apply, sub_apply, map_sub, inner_sub_right] using
    (bounded_positive_factor_diagonal_summable T K a b hT).sub
      (bounded_positive_factor_diagonal_summable S K a' b hS)

theorem bounded_factor_difference_trace_basis_independent {ι κ ν ν' : Type*}
    (T : H →L[ℂ] G) (S : F →L[ℂ] G) (K : G →L[ℂ] G)
    (a : HilbertBasis ι ℂ H) (a' : HilbertBasis κ ℂ F)
    (b : HilbertBasis ν ℂ G) (c : HilbertBasis ν' ℂ G)
    (hT : hilbertSchmidtEnergy T a < ⊤)
    (hS : hilbertSchmidtEnergy S a' < ⊤) :
    (∑' j, ⟪b j,K.comp (T.comp (adjoint T) - S.comp (adjoint S)) (b j)⟫_ℂ) =
      ∑' k, ⟪c k,K.comp (T.comp (adjoint T) - S.comp (adjoint S)) (c k)⟫_ℂ := by
  simp only [comp_sub, sub_apply, inner_sub_right]
  rw [(bounded_positive_factor_diagonal_summable T K a b hT).tsum_sub
    (bounded_positive_factor_diagonal_summable S K a' b hS),
    (bounded_positive_factor_diagonal_summable T K a c hT).tsum_sub
    (bounded_positive_factor_diagonal_summable S K a' c hS)]
  rw [bounded_positive_factor_trace_basis_independent T K a b c hT,
    bounded_positive_factor_trace_basis_independent S K a' b c hS]

end HighDimPolya

end
end

/-! ## Basis-independent lifted linear trace

The linear Taylor term is the trace of K times the difference of
the two Fourier factors, whose source spaces are different. Its
convergence and basis independence are proved, not assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal

local instance frequencyL2_linearCfc (d : ℕ) :
    ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

lemma shiftedTrialDifference_diagonal_summable {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    (M : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    Summable (fun j => ⟪b j,M.comp (shiftedTrialDifference hs E t R hR e r) (b j)⟫_ℂ) := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ,a,_⟩ := exists_hilbertBasis ℂ (VectorDomainL2 Ω (K+1))
  obtain ⟨ν,c,_⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable κ := hilbertBasis_countable_of_separable a
  let : Countable ν := hilbertBasis_countable_of_separable c
  rw [shiftedTrialDifference_eq hs E t R hR e he hscale r]
  change Summable (fun j => ⟪b j,M.comp
    (shiftedTrialScalarCompression Ω E t R hR e he hscale r -
      shiftedTrialProjectionCompression hs E t R e r) (b j)⟫_ℂ)
  rw [shiftedTrialScalarCompression, shiftedTrialProjectionCompression_eq_product]
  exact bounded_factor_difference_diagonal_summable _ _ M a c b
    (shiftedTrialFactor_energy_lt_top Ω E t R hR e he hscale r a)
    (shiftedTrialProjectionFactor_energy_lt_top hs E t R e he hscale r c)

theorem shiftedTrialDifference_trace_basis_independent {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    (M : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    {ι κ : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    (∑' j, ⟪b j,M.comp (shiftedTrialDifference hs E t R hR e r) (b j)⟫_ℂ) =
      ∑' k, ⟪c k,M.comp (shiftedTrialDifference hs E t R hR e r) (c k)⟫_ℂ := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ν,a,_⟩ := exists_hilbertBasis ℂ (VectorDomainL2 Ω (K+1))
  obtain ⟨μ,a',_⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable ν := hilbertBasis_countable_of_separable a
  let : Countable μ := hilbertBasis_countable_of_separable a'
  rw [shiftedTrialDifference_eq hs E t R hR e he hscale r]
  change (∑' j, ⟪b j,M.comp
    (shiftedTrialScalarCompression Ω E t R hR e he hscale r -
      shiftedTrialProjectionCompression hs E t R e r) (b j)⟫_ℂ) =
    ∑' k, ⟪c k,M.comp
      (shiftedTrialScalarCompression Ω E t R hR e he hscale r -
        shiftedTrialProjectionCompression hs E t R e r) (c k)⟫_ℂ
  rw [shiftedTrialScalarCompression, shiftedTrialProjectionCompression_eq_product]
  exact bounded_factor_difference_trace_basis_independent _ _ M a a' b c
    (shiftedTrialFactor_energy_lt_top Ω E t R hR e he hscale r a)
    (shiftedTrialProjectionFactor_energy_lt_top hs E t R e he hscale r a')

lemma shiftedTrialDifference_real_diagonal_summable {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    (M : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    Summable (fun j => Complex.re ⟪b j,
      M.comp (shiftedTrialDifference hs E t R hR e r) (b j)⟫_ℂ) := by
  exact ((shiftedTrialDifference_diagonal_summable hs E t R hR e he hscale r M b).hasSum.mapL
    Complex.reCLM).summable

theorem shiftedTrialDifference_real_trace_basis_independent {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    (M : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    {ι κ : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    (∑' j, Complex.re ⟪b j,M.comp (shiftedTrialDifference hs E t R hR e r) (b j)⟫_ℂ) =
      ∑' k, Complex.re ⟪c k,M.comp (shiftedTrialDifference hs E t R hR e r) (c k)⟫_ℂ := by
  have hb := shiftedTrialDifference_diagonal_summable hs E t R hR e he hscale r M b
  have hc := shiftedTrialDifference_diagonal_summable hs E t R hR e he hscale r M c
  exact (hb.hasSum.mapL Complex.reCLM).tsum_eq.trans
    ((congrArg Complex.re
      (shiftedTrialDifference_trace_basis_independent hs E t R hR e he hscale r M b c)).trans
        (hc.hasSum.mapL Complex.reCLM).tsum_eq.symm)

set_option maxHeartbeats 800000 in
/-- The spectral Taylor estimate in any Hilbert basis. -/
theorem shiftedTrial_spectral_trace_taylor_in_basis {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    {f f' : ℝ → ℝ} {M L : ℝ≥0}
    (hf : LipschitzWith M f) (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hl : LipschitzWith L f')
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let A := shiftedTrialScalarCompression Ω E t R hR e he hscale r
    let B := shiftedTrialProjectionCompression hs E t R e r
    Summable (fun j => Complex.re ⟪b j,
      (cfc (p := IsSelfAdjoint) f' B).comp (shiftedTrialDifference hs E t R hR e r) (b j)⟫_ℂ) ∧
    |(∑' i : CompactEigenIndex A, f i.1.re) - (∑' j : CompactEigenIndex B, f j.1.re) -
      (∑' j, Complex.re ⟪b j,
        (cfc (p := IsSelfAdjoint) f' B).comp (shiftedTrialDifference hs E t R hR e r) (b j)⟫_ℂ)| ≤
      (L:ℝ)/2 * (hilbertSchmidtEnergy (shiftedTrialDifference hs E t R hR e r) b).toReal := by
  let B := shiftedTrialProjectionCompression hs E t R e r
  let a := compactEigenbasis B (shiftedTrialProjectionCompression_compact hs E t R e he hscale r)
    (shiftedTrialProjectionCompression_positive hs E t R e r).isSelfAdjoint
  refine ⟨shiftedTrialDifference_real_diagonal_summable hs E t R hR e he hscale r _ b, ?_⟩
  have ht := (shiftedTrial_spectral_trace_taylor hs E t R hR e he hscale r hf h0 hd hl).2
  have heq := shiftedTrialDifference_real_trace_basis_independent hs E t R hR e he hscale r
    (cfc (p := IsSelfAdjoint) f' B) a b
  have henergy := hilbertSchmidtEnergy_basis_independent
    (shiftedTrialDifference hs E t R hR e r) a b
  set_option backward.isDefEq.respectTransparency false in
    simpa only [heq, henergy, a, B] using ht

set_option maxHeartbeats 800000 in
/-- Replacing the CFC linear coefficient between the two compact
operators costs at most Lip(f) times the squared HS norm of D. -/
theorem shiftedTrial_cfc_linear_trace_change {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let A := shiftedTrialScalarCompression Ω E t R hR e he hscale r
    let B := shiftedTrialProjectionCompression hs E t R e r
    |(∑' j, Complex.re ⟪b j,
      (cfc (p := IsSelfAdjoint) f A).comp (shiftedTrialDifference hs E t R hR e r) (b j)⟫_ℂ) -
      (∑' j, Complex.re ⟪b j,
        (cfc (p := IsSelfAdjoint) f B).comp (shiftedTrialDifference hs E t R hR e r) (b j)⟫_ℂ)| ≤
      (L:ℝ) * (hilbertSchmidtEnergy (shiftedTrialDifference hs E t R hR e r) b).toReal := by
  let A := shiftedTrialScalarCompression Ω E t R hR e he hscale r
  let B := shiftedTrialProjectionCompression hs E t R e r
  let D := shiftedTrialDifference hs E t R hR e r
  let Δ := cfc (p := IsSelfAdjoint) f A - cfc (p := IsSelfAdjoint) f B
  have hD : hilbertSchmidtEnergy D b < ⊤ :=
    shiftedTrialDifference_energy_lt_top hs E t R hR e he hscale r b
  have hE : hilbertSchmidtEnergy Δ b ≤ ENNReal.ofReal ((L:ℝ)^2) *
      hilbertSchmidtEnergy D b :=
    shiftedTrial_cfc_difference_energy_le hs E t R hR e he hscale r hf b
  have hfinite : ENNReal.ofReal ((L:ℝ)^2) * hilbertSchmidtEnergy D b < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD
  have hΔ : hilbertSchmidtEnergy Δ b < ⊤ := hE.trans_lt hfinite
  have hEr : (hilbertSchmidtEnergy Δ b).toReal ≤
      (L:ℝ)^2 * (hilbertSchmidtEnergy D b).toReal := by
    have h := ENNReal.toReal_mono hfinite.ne hE
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h
  have hsq : Real.sqrt (hilbertSchmidtEnergy Δ b).toReal ≤
      (L:ℝ) * Real.sqrt (hilbertSchmidtEnergy D b).toReal := by
    have hx := Real.sq_sqrt (show 0 ≤ (hilbertSchmidtEnergy Δ b).toReal
      from ENNReal.toReal_nonneg)
    have hy := Real.sq_sqrt (show 0 ≤ (hilbertSchmidtEnergy D b).toReal
      from ENNReal.toReal_nonneg)
    have hp : ((L:ℝ) * Real.sqrt (hilbertSchmidtEnergy D b).toReal)^2 =
        (L:ℝ)^2 * (hilbertSchmidtEnergy D b).toReal := by rw [mul_pow, hy]
    have hn := mul_nonneg L.coe_nonneg
      (Real.sqrt_nonneg (hilbertSchmidtEnergy D b).toReal)
    nlinarith only [hx, hp, hEr, hn,
      (Real.sqrt_nonneg (hilbertSchmidtEnergy Δ b).toReal)]
  have hsA := shiftedTrialDifference_real_diagonal_summable hs E t R hR e he hscale r
    (cfc (p := IsSelfAdjoint) f A) b
  have hsB := shiftedTrialDifference_real_diagonal_summable hs E t R hR e he hscale r
    (cfc (p := IsSelfAdjoint) f B) b
  have hsum : (∑' j, Complex.re ⟪b j,Δ.comp D (b j)⟫_ℂ) =
      (∑' j, Complex.re ⟪b j,(cfc (p := IsSelfAdjoint) f A).comp D (b j)⟫_ℂ) -
        (∑' j, Complex.re ⟪b j,(cfc (p := IsSelfAdjoint) f B).comp D (b j)⟫_ℂ) := by
    simp only [Δ, sub_comp, sub_apply, inner_sub_right, Complex.sub_re]
    exact hsA.tsum_sub hsB
  change |_ - _| ≤ (L:ℝ) * (hilbertSchmidtEnergy D b).toReal
  rw [← hsum]
  apply (hilbertSchmidt_pair_real_trace_bound Δ D b hΔ hD).trans
  have h := mul_le_mul_of_nonneg_right hsq
    (Real.sqrt_nonneg (hilbertSchmidtEnergy D b).toReal)
  rwa [mul_assoc, ← sq, Real.sq_sqrt ENNReal.toReal_nonneg] at h

end HighDimPolya

end
end

/-! ## Recovery of a square-integrable kernel from finite HS energy -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped InnerProductSpace ENNReal

variable {X H ι : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Countable ι]

lemma memLp_integrable_inner {k l : X → H} (μ : Measure X)
    (hk : MemLp k 2 μ) (hl : MemLp l 2 μ) :
    Integrable (fun x => ⟪k x,l x⟫_ℂ) μ := by
  apply (L2.integrable_inner (hk.toLp k) (hl.toLp l)).congr
  filter_upwards [hk.coeFn_toLp, hl.coeFn_toLp] with x hx hy
  rw [hx,hy]

lemma kernel_memLp_of_hilbertSchmidtEnergy_lt_top
    (μ : Measure X) (T : H →L[ℂ] Lp ℂ 2 μ) (b : HilbertBasis ι ℂ H)
    (k : X → H) (hk : AEStronglyMeasurable k μ)
    (hT : ∀ u, (T u : X → ℂ) =ᵐ[μ] fun x => ⟪k x,u⟫_ℂ)
    (hfinite : hilbertSchmidtEnergy T b < ⊤) : MemLp k 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hk).2
  refine ⟨hk.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  rwa [← hilbertSchmidtEnergy_eq_lintegral_kernel μ T b k hk hT]

/-- Equality on every actual L² input, not just an integrable dense class. -/
lemma eq_l2KernelEvaluation_of_hilbertSchmidtEnergy_lt_top
    (μ : Measure X) (T : H →L[ℂ] Lp ℂ 2 μ) (b : HilbertBasis ι ℂ H)
    (k : X → H) (hk : AEStronglyMeasurable k μ)
    (hT : ∀ u, (T u : X → ℂ) =ᵐ[μ] fun x => ⟪k x,u⟫_ℂ)
    (hfinite : hilbertSchmidtEnergy T b < ⊤) :
    T = l2KernelEvaluation μ k
      (kernel_memLp_of_hilbertSchmidtEnergy_lt_top μ T b k hk hT hfinite) := by
  apply ContinuousLinearMap.ext
  intro u
  exact Lp.ext ((hT u).trans (l2KernelEvaluation_coeFn μ k _ u).symm)

end HighDimPolya

end
end

/-! ## Multiplier-projection linear kernel trace

The multiplier projection is the hP on full frequency L².
The difference D is the lifted-minus-scalar compression. Trace
cyclicity and square-integrable kernel recovery justify the integral.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

def weightedFourierProjectionRow {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ 2 (angularFrequencyMeasure d)) (ξ : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  domainFourierIsometry hs (conj (h ξ) • planeWaveVector Ω ξ)

lemma weightedFourierProjectionRow_memLp {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ 2 (angularFrequencyMeasure d)) :
    MemLp (weightedFourierProjectionRow hs h) 2 (angularFrequencyMeasure d) := by
  have hk := weightedPlaneWave_memLp Ω h
  apply (memLp_two_iff_integrable_sq_norm
    ((domainFourierIsometry hs).continuous.comp_aestronglyMeasurable hk.aestronglyMeasurable)).2
  simpa only [weightedFourierProjectionRow, LinearIsometry.norm_map] using
    hk.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)

lemma weightedFourierProjection_row_coeFn {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ 2 (angularFrequencyMeasure d))
    (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    (weightedFourierProjection hs h v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ⟪weightedFourierProjectionRow hs h ξ,v⟫_ℂ := by
  refine (weightedDomainFourier_coeFn Ω h
    (adjoint (domainFourierIsometry hs).toContinuousLinearMap v)).mono fun ξ hx => ?_
  change weightedFourierProjection hs h v ξ = _ at hx ⊢
  rw [hx]
  change h ξ * ⟪planeWaveVector Ω ξ,
    adjoint (domainFourierIsometry hs).toContinuousLinearMap v⟫_ℂ =
      ⟪(domainFourierIsometry hs).toContinuousLinearMap
        (conj (h ξ) • planeWaveVector Ω ξ),v⟫_ℂ
  rw [← adjoint_inner_right, inner_smul_left, Complex.conj_conj]

lemma weightedFourierProjection_eq_kernel {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ 2 (angularFrequencyMeasure d)) :
    weightedFourierProjection hs h =
      l2KernelEvaluation (angularFrequencyMeasure d) (weightedFourierProjectionRow hs h)
        (weightedFourierProjectionRow_memLp hs h) := by
  apply ContinuousLinearMap.ext
  intro v
  exact Lp.ext ((weightedFourierProjection_row_coeFn hs h v).trans
    (l2KernelEvaluation_coeFn _ _ _ v).symm)

lemma weightedFourierProjectionRow_coeFn {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (h : Lp ℂ 2 (angularFrequencyMeasure d)) (ξ : Ambient d) :
    (weightedFourierProjectionRow hs h ξ : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun η => conj (h ξ * domainFourierIndicator Ω (ξ-η)) := by
  refine (angularFourierL2_zeroExtend_coeFn hs
    (conj (h ξ) • planeWaveVector Ω ξ)).mono fun η hx => ?_
  change weightedFourierProjectionRow hs h ξ η = _ at hx ⊢
  rw [hx]
  change ⟪planeWaveVector Ω η,conj (h ξ) • planeWaveVector Ω ξ⟫_ℂ =
    conj (h ξ * domainFourierIndicator Ω (ξ-η))
  rw [inner_smul_right, ← inner_conj_symm, planeWaveVector_inner, map_mul]

lemma shiftedTrialDifference_isSelfAdjoint {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d) :
    IsSelfAdjoint (shiftedTrialDifference hs E t R hR e r) := by
  rw [shiftedTrialDifference_eq hs E t R hR e he hscale r]
  exact (shiftedTrialScalarCompression_positive Ω E t R hR e he hscale r).isSelfAdjoint.sub
    (shiftedTrialProjectionCompression_positive hs E t R e r).isSelfAdjoint

lemma shiftedTrialDifferenceRow_memLp {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d)
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    MemLp (weightedDirectionDifferenceRow hs
      (directionCoordinateLp (gradientLiftDirection R e)
        (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e))
      (shiftedTrialSqrtLp E t R e r)) 2 (angularFrequencyMeasure d) :=
  kernel_memLp_of_hilbertSchmidtEnergy_lt_top _ _ b _
    (weightedDirectionDifferenceRow_aestronglyMeasurable hs _ _)
    (weightedDirectionDifference_row_coeFn hs _ _)
    (shiftedTrialDifference_energy_lt_top hs E t R hR e he hscale r b)

set_option maxHeartbeats 800000 in
/-- The trace of the hPD equals the integrated inner product of
the two full-frequency kernel rows; convergence is proved. -/
theorem shiftedTrial_multiplier_linear_trace_rows {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d)
    (h : Lp ℂ 2 (angularFrequencyMeasure d))
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let D := shiftedTrialDifference hs E t R hR e r
    let k := weightedDirectionDifferenceRow hs
      (directionCoordinateLp (gradientLiftDirection R e)
        (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e))
      (shiftedTrialSqrtLp E t R e r)
    Summable (fun i => ⟪b i,(weightedFourierProjection hs h).comp D (b i)⟫_ℂ) ∧
    (∑' i, ⟪b i,(weightedFourierProjection hs h).comp D (b i)⟫_ℂ) =
      ∫ ξ, ⟪weightedFourierProjectionRow hs h ξ,k ξ⟫_ℂ ∂angularFrequencyMeasure d := by
  let D := shiftedTrialDifference hs E t R hR e r
  let M := weightedFourierProjection hs h
  let k := weightedDirectionDifferenceRow hs
    (directionCoordinateLp (gradientLiftDirection R e)
      (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e))
    (shiftedTrialSqrtLp E t R e r)
  have hk : MemLp k 2 (angularFrequencyMeasure d) :=
    shiftedTrialDifferenceRow_memLp hs E t R hR e he hscale r b
  have hD : hilbertSchmidtEnergy D b < ⊤ :=
    shiftedTrialDifference_energy_lt_top hs E t R hR e he hscale r b
  have hM : hilbertSchmidtEnergy M b < ⊤ := by
    dsimp only [M]
    rw [weightedFourierProjection_eq_kernel]
    exact l2KernelEvaluation_hilbertSchmidtEnergy_lt_top _ _ _ b
  have hMa : hilbertSchmidtEnergy (adjoint M) b < ⊤ := by
    rwa [hilbertSchmidtEnergy_adjoint M b b]
  have heD : D = l2KernelEvaluation (angularFrequencyMeasure d) k hk := by
    apply ContinuousLinearMap.ext
    intro v
    exact Lp.ext ((weightedDirectionDifference_row_coeFn hs _ _ v).trans
      (l2KernelEvaluation_coeFn _ k hk v).symm)
  have hDa : adjoint D = D :=
    (isSelfAdjoint_iff').mp (shiftedTrialDifference_isSelfAdjoint hs E t R hR e he hscale r)
  constructor
  · simpa only [hilbertSchmidt_pair_diagonal] using
      hs_summable_diagonal (adjoint M) D b hMa hD
  · change (∑' i, ⟪b i,M.comp D (b i)⟫_ℂ) = _
    simp_rw [hilbertSchmidt_pair_diagonal]
    change hsProductTrace (adjoint M) D b = _
    rw [hsProductTrace_adjoint (adjoint M) D b b hMa hD, adjoint_adjoint, hDa, heD]
    dsimp only [M]
    rw [weightedFourierProjection_eq_kernel]
    exact l2KernelEvaluation_product_trace _ _ _ _ _ b

set_option maxHeartbeats 800000 in
/-- The linear trace written with the Fourier indicator
kernel and frequency measure. Both iterated integrals are integrable. -/
theorem shiftedTrial_multiplier_linear_trace_kernel {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d)
    (h : Lp ℂ 2 (angularFrequencyMeasure d))
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let A := directionCoordinateLp (gradientLiftDirection R e)
      (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e)
    let w := shiftedTrialSqrtLp E t R e r
    let F := fun ξ η => h ξ * domainFourierIndicator Ω (ξ-η) *
      conj (w ξ * ((∑ k : Fin (K+1),conj (A k ξ) * A k η)-1) *
        w η * domainFourierIndicator Ω (ξ-η))
    (∀ ξ, Integrable (F ξ) (angularFrequencyMeasure d)) ∧
    Integrable (fun ξ => ∫ η,F ξ η ∂angularFrequencyMeasure d) (angularFrequencyMeasure d) ∧
    (∑' i, ⟪b i,(weightedFourierProjection hs h).comp
      (shiftedTrialDifference hs E t R hR e r) (b i)⟫_ℂ) =
      ∫ ξ,∫ η,F ξ η ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  let A := directionCoordinateLp (gradientLiftDirection R e)
    (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e)
  let w := shiftedTrialSqrtLp E t R e r
  let k := weightedDirectionDifferenceRow hs A w
  let l := weightedFourierProjectionRow hs h
  let F := fun ξ η => h ξ * domainFourierIndicator Ω (ξ-η) *
    conj (w ξ * ((∑ j : Fin (K+1),conj (A j ξ) * A j η)-1) *
      w η * domainFourierIndicator Ω (ξ-η))
  have hrow (ξ : Ambient d) : (fun η => ⟪l ξ η,k ξ η⟫_ℂ) =ᵐ[angularFrequencyMeasure d]
      F ξ := by
    filter_upwards [weightedFourierProjectionRow_coeFn hs h ξ,
      weightedDirectionDifferenceRow_coeFn hs A w ξ] with η hl hk
    rw [hl,hk,RCLike.inner_apply',Complex.conj_conj]
  have hFi (ξ : Ambient d) : Integrable (F ξ) (angularFrequencyMeasure d) :=
    (L2.integrable_inner (l ξ) (k ξ)).congr (hrow ξ)
  have heq (ξ : Ambient d) : ⟪l ξ,k ξ⟫_ℂ =
      ∫ η,F ξ η ∂angularFrequencyMeasure d := by
    rw [L2.inner_def,integral_congr_ae (hrow ξ)]
  have hout : Integrable (fun ξ => ⟪l ξ,k ξ⟫_ℂ) (angularFrequencyMeasure d) :=
    memLp_integrable_inner _ (weightedFourierProjectionRow_memLp hs h)
      (shiftedTrialDifferenceRow_memLp hs E t R hR e he hscale r b)
  refine ⟨hFi, ?_, ?_⟩
  · exact hout.congr (Filter.Eventually.of_forall heq)
  · rw [(shiftedTrial_multiplier_linear_trace_rows hs E t R hR e he hscale r h b).2]
    exact integral_congr_ae (Filter.Eventually.of_forall heq)

end HighDimPolya

end
end

/-! ## The manuscript's test-multiplier linear trace

The coefficient is the exact negative half squared chord distance of the
unit lift directions. The test multiplier is f(q), with the same q as in D.
No linear trace bound or kernel integrability is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

lemma real_chord_kernel_product (h w v s : ℝ) (z : ℂ) :
    (h:ℂ) * z * conj ((w:ℂ) * ((-s/2:ℝ):ℂ) * (v:ℂ) * z) =
      ((-h*w*v*s/2*‖z‖^2 : ℝ):ℂ) := by
  simp only [map_mul, Complex.conj_ofReal]
  calc (h:ℂ) * z * ((w:ℂ) * ((-s/2:ℝ):ℂ) * (v:ℂ) * conj z) =
      ((-h*w*v*s/2:ℝ):ℂ) * (z * conj z) := by push_cast; ring
    _ = _ := by rw [Complex.mul_conj']; push_cast; ring

def shiftedLinearTraceKernel {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    (f : ℝ → ℝ) (ξ η : Ambient d) (Ω : Set (Ambient d)) : ℝ :=
  -f (liftedTrialSymbol E t R e r ξ) *
    Real.sqrt (liftedTrialSymbol E t R e r ξ) *
    Real.sqrt (liftedTrialSymbol E t R e r η) *
    ‖gradientLiftDirection R e ξ - gradientLiftDirection R e η‖^2 / 2 *
    ‖domainFourierIndicator Ω (ξ-η)‖^2

set_option maxHeartbeats 1000000 in
/-- Actual Re Tr(f(q)PD), including its exact sign, chord factor, and
angular Fourier measure, on arbitrary finite-volume domains. -/
theorem shiftedTrial_test_multiplier_linear_trace {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (h0 : f 0 = 0)
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let M := (boundedMultiplier (angularFrequencyMeasure d) (shiftedTestLpTop E t R e r hf h0)).comp
      (domainFourierProjection hs)
    let D := shiftedTrialDifference hs E t R hR e r
    let G := fun ξ η => shiftedLinearTraceKernel E t R e r f ξ η Ω
    Summable (fun i => Complex.re ⟪b i,M.comp D (b i)⟫_ℂ) ∧
    (∀ᵐ ξ ∂angularFrequencyMeasure d,Integrable (G ξ) (angularFrequencyMeasure d)) ∧
    Integrable (fun ξ => ∫ η,G ξ η ∂angularFrequencyMeasure d) (angularFrequencyMeasure d) ∧
    (∑' i,Complex.re ⟪b i,M.comp D (b i)⟫_ℂ) =
      ∫ ξ,∫ η,G ξ η ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  let A := directionCoordinateLp (gradientLiftDirection R e)
    (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e)
  let w := shiftedTrialSqrtLp E t R e r
  let h := shiftedTestLpTwo E t R e he hscale r hf h0
  let M := (boundedMultiplier (angularFrequencyMeasure d) (shiftedTestLpTop E t R e r hf h0)).comp
    (domainFourierProjection hs)
  let D := shiftedTrialDifference hs E t R hR e r
  let F := fun ξ η => h ξ * domainFourierIndicator Ω (ξ-η) *
    conj (w ξ * ((∑ k : Fin (K+1),conj (A k ξ) * A k η)-1) *
      w η * domainFourierIndicator Ω (ξ-η))
  let G := fun ξ η => shiftedLinearTraceKernel E t R e r f ξ η Ω
  have hM : weightedFourierProjection hs h = M :=
    weightedFourierProjection_eq_bounded hs h _
      ((shiftedTestLpTwo_coeFn E t R e he hscale r hf h0).trans
        (shiftedTestLpTop_coeFn E t R e r hf h0).symm)
  have ha : ∀ᵐ ξ ∂angularFrequencyMeasure d,∀ k : Fin (K+1),
      A k ξ = gradientLiftDirection R e ξ k := by
    rw [ae_all_iff]
    intro k
    exact MemLp.coeFn_toLp _
  have hFG : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      F ξ =ᵐ[angularFrequencyMeasure d] fun η => (G ξ η:ℂ) := by
    filter_upwards [ha,shiftedTrialSqrtLp_coeFn E t R e r,
      shiftedTestLpTwo_coeFn E t R e he hscale r hf h0] with ξ haξ hwξ hhξ
    filter_upwards [ha,shiftedTrialSqrtLp_coeFn E t R e r] with η haη hwη
    change h ξ * domainFourierIndicator Ω (ξ-η) *
      conj (w ξ * ((∑ k : Fin (K+1),conj (A k ξ) * A k η)-1) *
        w η * domainFourierIndicator Ω (ξ-η)) = (G ξ η:ℂ)
    rw [hhξ,hwξ,hwη]
    simp_rw [haξ,haη]
    rw [gradientLiftDirection_kernel_coefficient R hR e ξ η]
    exact real_chord_kernel_product _ _ _ _ _
  have hkernel := shiftedTrial_multiplier_linear_trace_kernel hs E t R hR e he hscale r h b
  change (∀ ξ,Integrable (F ξ) _) ∧ Integrable (fun ξ => ∫ η,F ξ η ∂_) _ ∧
    (∑' i,⟪b i,(weightedFourierProjection hs h).comp D (b i)⟫_ℂ) =
      ∫ ξ,∫ η,F ξ η ∂_ ∂_ at hkernel
  have hGi : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      Integrable (fun η => (G ξ η:ℂ)) (angularFrequencyMeasure d) :=
    hFG.mono fun ξ hξ => (hkernel.1 ξ).congr hξ
  have hIntFG : (fun ξ => ∫ η,F ξ η ∂angularFrequencyMeasure d) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ∫ η,(G ξ η:ℂ) ∂angularFrequencyMeasure d :=
    hFG.mono fun ξ hξ => integral_congr_ae hξ
  have houter : Integrable (fun ξ => ∫ η,(G ξ η:ℂ) ∂angularFrequencyMeasure d)
      (angularFrequencyMeasure d) := hkernel.2.1.congr hIntFG
  have hRe : (fun ξ => (∫ η,(G ξ η:ℂ) ∂angularFrequencyMeasure d).re) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ∫ η,G ξ η ∂angularFrequencyMeasure d := by
    filter_upwards [hGi] with ξ hξ
    have hr : (∫ η,(G ξ η:ℂ) ∂angularFrequencyMeasure d).re =
        ∫ η,(G ξ η:ℂ).re ∂angularFrequencyMeasure d := (integral_re hξ).symm
    simpa only [Complex.ofReal_re] using hr
  have hsC : Summable (fun i => ⟪b i,M.comp D (b i)⟫_ℂ) := by
    simpa only [hM] using
      (shiftedTrial_multiplier_linear_trace_rows hs E t R hR e he hscale r h b).1
  refine ⟨(hsC.hasSum.mapL Complex.reCLM).summable, ?_, houter.re.congr hRe, ?_⟩
  · exact hGi.mono fun ξ hξ => hξ.re
  · have heq : (∑' i,Complex.re ⟪b i,M.comp D (b i)⟫_ℂ) =
        Complex.re (∑' i,⟪b i,M.comp D (b i)⟫_ℂ) :=
      (hsC.hasSum.mapL Complex.reCLM).tsum_eq
    rw [heq,← hM,hkernel.2.2,integral_congr_ae hIntFG]
    exact (integral_re houter).symm.trans (integral_congr_ae hRe)

end HighDimPolya

end
end

/-! ## Uniform integration of the lifted midpoint majorant

The arbitrary injected coordinate frame, actual translations, and angular
frequency measure are retained throughout.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped InnerProductSpace

set_option maxHeartbeats 800000 in
theorem angular_retainedFrame_midpoint_bound {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (t h : ℝ) (hh : 0 ≤ h)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let a := 8/((K:ℝ)*profileRatio t)
    let F := fun x : Ambient (n+K) =>
      Real.exp (a*(∑ j : Fin K,⟪x,coordinate (e j)⟫_ℝ^2))*
        midpointShell (‖x+r‖^2-p+h)
    Integrable F (angularFrequencyMeasure (n+K)) ∧
    (∫ x,F x ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*retainedShellMass*
        Real.exp (1/2+16/profileRatio t)*Real.exp (-h/2) := by
  dsimp only
  let Q := retainedFrameSplit e he
  let rz := (Q r).1
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let a := 8/((K:ℝ)*profileRatio t)
  let G := fun zy : Ambient K × Ambient n =>
    Real.exp (a*‖zy.1-rz‖^2)*midpointShell (‖zy.2‖^2-p+‖zy.1‖^2+h)
  have hrz : ‖rz‖^2 ≤ 1/(K:ℝ) := by
    exact (retainedFrameSplit_selection e he r).symm.trans_le hr
  have hu := uniform_retained_midpoint_bound hn hK t h hh hscale hdim rz hrz
  have hGsm : AEStronglyMeasurable G
      ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) :=
    ((by dsimp [G,midpointShell]; fun_prop : Continuous G).stronglyMeasurable).aestronglyMeasurable
  have hGi : Integrable G
      ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) := by
    apply (integrable_prod_iff hGsm).mpr
    constructor
    · exact Filter.Eventually.of_forall fun z =>
        (integrable_angular_midpointShell p (‖z‖^2+h)).const_mul
          (Real.exp (a*‖z-rz‖^2)) |>.congr (Filter.Eventually.of_forall fun y => by
            dsimp [G]; congr 2; ring)
    · convert hu.1 using 1
      funext z
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change ‖G (z,y)‖ = G (z,y)
        exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (midpointShell_pos _).le)
  have hQ := retainedFrameSplit_angular_measurePreserving e he
  have hQi := hQ.integrable_comp_of_integrable hGi
  have htransi := hQi.comp_add_right r
  have hident (x : Ambient (n+K)) :
      G (Q (x+r)) =
        Real.exp (a*(∑ j : Fin K,⟪x,coordinate (e j)⟫_ℝ^2))*
          midpointShell (‖x+r‖^2-p+h) := by
    have hnorm := retainedFrameSplit_norm_sq e he (x+r)
    have hnorm' : ‖x+r‖^2 = ‖(Q x).1+(Q r).1‖^2+‖(Q x+Q r).2‖^2 := by
      simpa only [map_add,Prod.fst_add] using hnorm
    have hsel := retainedFrameSplit_selection e he x
    dsimp [G,rz]
    rw [map_add,Prod.fst_add,add_sub_cancel_right,← hsel]
    congr 2
    linarith only [hnorm']
  have hactuali : Integrable (fun x : Ambient (n+K) =>
      Real.exp (a*(∑ j : Fin K,⟪x,coordinate (e j)⟫_ℝ^2))*
        midpointShell (‖x+r‖^2-p+h)) (angularFrequencyMeasure (n+K)) := by
    exact htransi.congr (Filter.Eventually.of_forall hident)
  refine ⟨hactuali, ?_⟩
  have hme := Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have heq := hQ.integral_comp hme G
  have hshift := integral_add_right_eq_self (fun x => G (Q x)) r
    (μ := angularFrequencyMeasure (n+K))
  have hprod := integral_prod G hGi
  have heqactual : (∫ x : Ambient (n+K),
      Real.exp (a*(∑ j : Fin K,⟪x,coordinate (e j)⟫_ℝ^2))*
        midpointShell (‖x+r‖^2-p+h) ∂angularFrequencyMeasure (n+K)) =
      ∫ z : Ambient K, Real.exp (a*‖z-rz‖^2)*
        (∫ y : Ambient n,midpointShell (‖y‖^2-p+‖z‖^2+h)
          ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure K := by
    rw [← integral_congr_ae (Filter.Eventually.of_forall hident),hshift,heq,hprod]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      dsimp [G]
      rw [integral_const_mul]
  rw [heqactual]
  exact hu.2

def liftedMidpointIntegralConstant (t : ℝ) : ℝ :=
  4*(liftedEnvelopeConstant t)^2*retainedShellMass*Real.exp (1/2+20/profileRatio t)

lemma liftedMidpointIntegralConstant_nonneg (t : ℝ) :
    0 ≤ liftedMidpointIntegralConstant t := by
  unfold liftedMidpointIntegralConstant
  exact mul_nonneg (mul_nonneg (by positivity) retainedShellMass_nonneg)
    (Real.exp_pos _).le

set_option maxHeartbeats 800000 in
/-- Full-frequency midpoint estimate. All analytic conditions have
been proved from the numerical scale and dimension constraints. -/
theorem liftedMidpointMajorant_integral_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) :
    Integrable (fun ξ => liftedMidpointMajorant (((n+K:ℕ):ℝ)/2) t R e r ξ v)
      (angularFrequencyMeasure (n+K)) ∧
    (∫ ξ,liftedMidpointMajorant (((n+K:ℕ):ℝ)/2) t R e r ξ v
      ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*liftedMidpointIntegralConstant t*
        Real.exp (-‖v‖^2/16) := by
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let a := 8/((K:ℝ)*profileRatio t)
  let S := ∑ j : Fin K,⟪v,coordinate (e j)⟫_ℝ^2
  let C := 4*(liftedEnvelopeConstant t)^2*
    Real.exp (4/profileRatio t+2*S/((K:ℝ)*profileRatio t))
  let F := fun x : Ambient (n+K) =>
    Real.exp (a*(∑ j : Fin K,⟪x,coordinate (e j)⟫_ℝ^2))*
      midpointShell (‖x+r‖^2-p+‖v‖^2/4)
  have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hrat := profileRatio_pos t
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hu := angular_retainedFrame_midpoint_bound hn hK t (‖v‖^2/4)
    (by positivity) hscale hdim e he r hr
  have hident (ξ : Ambient (n+K)) :
      liftedMidpointMajorant p t R e r ξ v = C*F (ξ+(1/2:ℝ) • v) := by
    unfold liftedMidpointMajorant gradientLiftWeight
    dsimp only
    rw [hR]
    have heq (X : ℝ) :
        8*(1/2+X/(2*((K:ℝ)/2)))/profileRatio t+
          S/(((K:ℝ)/2)*profileRatio t) =
        (4/profileRatio t+2*S/((K:ℝ)*profileRatio t))+a*X := by
      dsimp [a]
      field_simp
      ring
    rw [show (∑ j : Fin K,⟪v,coordinate (e j)⟫_ℝ^2) = S from rfl,heq,Real.exp_add]
    dsimp [C,F,midpointShell]
    ring
  have hi := (hu.1.const_mul C).comp_add_right ((1/2:ℝ) • v)
  have hactuali : Integrable (fun ξ => liftedMidpointMajorant p t R e r ξ v)
      (angularFrequencyMeasure (n+K)) :=
    hi.congr (Filter.Eventually.of_forall fun ξ => (hident ξ).symm)
  refine ⟨hactuali, ?_⟩
  change (∫ ξ,liftedMidpointMajorant p t R e r ξ v
    ∂angularFrequencyMeasure (n+K)) ≤ _
  simp_rw [hident]
  rw [integral_const_mul,integral_add_right_eq_self]
  have hm := mul_le_mul_of_nonneg_left hu.2 hC
  apply hm.trans
  have hS := coordinateSelection_sq_le e he v
  have hcost : 2*S/((K:ℝ)*profileRatio t) ≤ ‖v‖^2/32 := by
    apply (div_le_iff₀ (mul_pos hk hrat)).mpr
    dsimp [S]
    nlinarith only [hS,mul_nonneg (sq_nonneg ‖v‖) (sub_nonneg.mpr hscale)]
  have he : (4/profileRatio t+2*S/((K:ℝ)*profileRatio t))+
      (1/2+16/profileRatio t)+(-((‖v‖^2/4)/2)) ≤
      (1/2+20/profileRatio t)+(-‖v‖^2/16) := by
    calc
      _ = (1/2+20/profileRatio t)+(2*S/((K:ℝ)*profileRatio t)-‖v‖^2/8) := by ring
      _ ≤ _ := by linarith only [hcost,sq_nonneg ‖v‖]
  have hbound := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (show 0 ≤ radialWeylDensity (n+K)*4*(liftedEnvelopeConstant t)^2*
      retainedShellMass from mul_nonneg
        (mul_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le (by norm_num))
          (sq_nonneg _)) retainedShellMass_nonneg)
  convert hbound using 1
  · dsimp [C]
    simp only [Real.exp_add]
    ring_nf
  · dsimp [liftedMidpointIntegralConstant]
    simp only [Real.exp_add]
    ring

lemma liftedMidpointMajorant_nonneg {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r ξ v : Ambient d) :
    0 ≤ liftedMidpointMajorant E t R e r ξ v := by
  unfold liftedMidpointMajorant
  positivity

end HighDimPolya

end
end

/-! ## A uniform heat-loss bound for the lifted perturbation

The midpoint integral is consumed in the real kernel energy of D. Neither
the Hilbert--Schmidt estimate nor the translation integral is a hypothesis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace ENNReal

lemma square_gaussian_le_heatLoss {s : ℝ} (hs : 0 ≤ s) :
    s^2*Real.exp (-s/16) ≤ 5120*(1-Real.exp (-s/4)) := by
  have hglob : s^2*Real.exp (-s/16) ≤ 1024 := by
    have he : s ≤ 32*Real.exp (s/32) := by
      linarith only [Real.add_one_le_exp (s/32)]
    have hp := pow_le_pow_left₀ hs he 2
    have hm := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-s/16)).le
    have hx : Real.exp (s/32)^2*Real.exp (-s/16) = 1 := by
      rw [← Real.exp_natCast_mul,← Real.exp_add]
      norm_num only [Nat.cast_ofNat]
      rw [show (2:ℝ)*(s/32)+(-s/16)=0 by ring,Real.exp_zero]
    rw [mul_pow,mul_assoc,hx,mul_one] at hm
    norm_num at hm
    exact hm
  have hsmall : s^2*Real.exp (-s/16) ≤ 1024*min 1 s := by
    by_cases h : s ≤ 1
    · rw [min_eq_right h]
      have he := Real.exp_le_one_iff.mpr (show -s/16 ≤ 0 by linarith)
      have hm := mul_le_mul_of_nonneg_left he (sq_nonneg s)
      nlinarith only [hm,hs,h]
    · rw [min_eq_left (le_of_not_ge h),mul_one]
      exact hglob
  have hm := mul_le_mul_of_nonneg_left (min_one_le_gaussianLoss hs)
    (by norm_num : (0:ℝ) ≤ 1024)
  exact hsmall.trans (by convert hm using 1; ring)

set_option maxHeartbeats 800000 in
/-- Translation identity for the fourth moment as an extended
nonnegative integral. It also covers an infinite moment. -/
theorem liftedMidpoint_fourthMoment_translation {d K : ℕ}
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    (∫⁻ ξ,∫⁻ η, ENNReal.ofReal
      (liftedMidpointMajorant E t R e r ξ (η-ξ)*
        ‖ξ-η‖^4/(4*R^4)*‖domainFourierIndicator Ω (ξ-η)‖^2)
      ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d) =
      ∫⁻ v, ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)*
        ENNReal.ofReal (‖v‖^4/(4*R^4))*
        (∫⁻ ξ,ENNReal.ofReal (liftedMidpointMajorant E t R e r ξ v)
          ∂angularFrequencyMeasure d) ∂angularFrequencyMeasure d := by
  have hf : volume Ω < ⊤ := by simpa using measure_lt_top (volume.restrict Ω) univ
  have ht (ξ : Ambient d) :
      (∫⁻ η,ENNReal.ofReal
        (liftedMidpointMajorant E t R e r ξ (η-ξ)*
          ‖ξ-η‖^4/(4*R^4)*‖domainFourierIndicator Ω (ξ-η)‖^2)
        ∂angularFrequencyMeasure d) =
      ∫⁻ v,ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)*
        ENNReal.ofReal (‖v‖^4/(4*R^4))*
        ENNReal.ofReal (liftedMidpointMajorant E t R e r ξ v)
        ∂angularFrequencyMeasure d := by
    rw [← lintegral_add_left_eq_self (μ := angularFrequencyMeasure d) _ ξ]
    apply lintegral_congr
    intro v
    rw [add_sub_cancel_left,show ξ-(ξ+v) = -v by abel,norm_neg,
      domainFourierIndicator_norm_neg]
    rw [show liftedMidpointMajorant E t R e r ξ v*‖v‖^4/(4*R^4)*
        ‖domainFourierIndicator Ω v‖^2 =
      ‖domainFourierIndicator Ω v‖^2*(‖v‖^4/(4*R^4))*
        liftedMidpointMajorant E t R e r ξ v by ring,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  simp_rw [ht]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro v
    rw [lintegral_const_mul']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · apply Measurable.aemeasurable
    have hM : Continuous (fun q : Ambient d × Ambient d =>
        liftedMidpointMajorant E t R e r q.1 q.2) := by
      unfold liftedMidpointMajorant gradientLiftWeight
      fun_prop
    exact (((domainFourierIndicator_continuous hs hf).norm.pow 2).measurable.comp
      measurable_snd).ennreal_ofReal.mul
        ((by fun_prop : Measurable (fun q : Ambient d × Ambient d =>
          ‖q.2‖^4/(4*R^4))).ennreal_ofReal) |>.mul hM.measurable.ennreal_ofReal

def liftedDifferenceEnergyConstant (t : ℝ) : ℝ :=
  5120*liftedMidpointIntegralConstant t

lemma liftedDifferenceEnergyConstant_nonneg (t : ℝ) :
    0 ≤ liftedDifferenceEnergyConstant t :=
  mul_nonneg (by norm_num) (liftedMidpointIntegralConstant_nonneg t)

set_option maxHeartbeats 800000 in
theorem liftedMidpoint_fourthMoment_le_probability {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) [IsFiniteMeasure (volume.restrict Ω)] :
    (∫⁻ ξ,∫⁻ η, ENNReal.ofReal
      (liftedMidpointMajorant (((n+K:ℕ):ℝ)/2) t R e r ξ (η-ξ)*
        ‖ξ-η‖^4/(4*R^4)*‖domainFourierIndicator Ω (ξ-η)‖^2)
      ∂angularFrequencyMeasure (n+K) ∂angularFrequencyMeasure (n+K)) ≤
      volume Ω * (∫⁻ v,ENNReal.ofReal
        (radialWeylDensity (n+K)*liftedDifferenceEnergyConstant t/(K:ℝ)^2*
          (1-Real.exp (-‖v‖^2/4))) ∂fourierIntensityMeasure Ω) := by
  rw [liftedMidpoint_fourthMoment_translation hs]
  have hg : Measurable (fun v : Ambient (n+K) => ENNReal.ofReal
      (radialWeylDensity (n+K)*liftedDifferenceEnergyConstant t/(K:ℝ)^2*
        (1-Real.exp (-‖v‖^2/4)))) := by fun_prop
  rw [lintegral_fourierIntensityMeasure hs hp hf _ hg]
  apply lintegral_mono
  intro v
  have hu := liftedMidpointMajorant_integral_uniform hn hK t R hR
    hscale hdim e he r v hr
  have hInt := ofReal_integral_eq_lintegral_ofReal hu.1
    (Filter.Eventually.of_forall fun ξ =>
      liftedMidpointMajorant_nonneg (((n+K:ℕ):ℝ)/2) t R e r ξ v)
  change ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)*
      ENNReal.ofReal (‖v‖^4/(4*R^4))*
        (∫⁻ ξ,ENNReal.ofReal (liftedMidpointMajorant (((n+K:ℕ):ℝ)/2) t R e r ξ v)
          ∂angularFrequencyMeasure (n+K)) ≤
    ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)*
      ENNReal.ofReal (radialWeylDensity (n+K)*liftedDifferenceEnergyConstant t/(K:ℝ)^2*
        (1-Real.exp (-‖v‖^2/4)))
  rw [← hInt,mul_assoc]
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hm := mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ ‖v‖^4/(4*R^4) by positivity)
  apply hm.trans
  have hden : 4*R^4=(K:ℝ)^2 := by
    rw [show R^4=(R^2)^2 by ring,hR]
    ring
  rw [hden]
  have hb := square_gaussian_le_heatLoss (sq_nonneg ‖v‖)
  have hh := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ radialWeylDensity (n+K)*liftedMidpointIntegralConstant t/(K:ℝ)^2 from
      div_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
        (liftedMidpointIntegralConstant_nonneg t)) (sq_nonneg _))
  convert hh using 1
  · ring
  · unfold liftedDifferenceEnergyConstant
    ring

set_option maxHeartbeats 800000 in
/-- The manuscript’s actual D has squared Hilbert--Schmidt norm at most
C(t) W α/K², for every measurable finite-positive-volume domain, including
unbounded ones. The scale conditions do not contain an analytic estimate. -/
theorem shiftedTrialDifference_energy_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K)))) :
    let hRne : R ≠ 0 := by
      intro h
      have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      rw [h] at hR
      norm_num at hR
      linarith
    hilbertSchmidtEnergy
      (shiftedTrialDifference hs (((n+K:ℕ):ℝ)/2) t R hRne e r) b ≤
      ENNReal.ofReal (liftedDifferenceEnergyConstant t/(K:ℝ)^2*
        weylTerm Ω (((n+K:ℕ):ℝ)/2)*heatDeficit Ω (((n+K:ℕ):ℝ)/2)) := by
  dsimp only
  have hd : 0 < n+K := by omega
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) :=
    fourierIntensityMeasure_isProbability hs hp hf
  have hRne : R ≠ 0 := by
    intro h
    have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    rw [h] at hR
    norm_num at hR
    linarith
  have hb := (shiftedTrialDifference_energy_le_midpoint hs (((n+K:ℕ):ℝ)/2)
    t R hRne e he r b).trans
      (liftedMidpoint_fourthMoment_le_probability hn hK t R hR hscale hdim
        e he r hr hs hp hf)
  let C := radialWeylDensity (n+K)*liftedDifferenceEnergyConstant t/(K:ℝ)^2
  let L : Ambient (n+K) → ℝ := fun v => 1-Real.exp (-‖v‖^2/4)
  have hL (v : Ambient (n+K)) : 0 ≤ L v := by
    have he := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    dsimp [L]
    linarith only [he]
  have hC : 0 ≤ C := div_nonneg
    (mul_nonneg (radialWeylDensity_pos hd).le (liftedDifferenceEnergyConstant_nonneg t))
      (sq_nonneg _)
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by dsimp [L]; fun_prop) 1
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hL v)]
      dsimp [L]
      linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C*heatDeficit Ω (((n+K:ℕ):ℝ)/2)) =
      ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hd hs hp hf]
    change ENNReal.ofReal (C*∫ v,L v ∂fourierIntensityMeasure Ω) = _
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Filter.Eventually.of_forall fun v => mul_nonneg hC (hL v))
  change _ ≤ volume Ω * (∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω) at hb
  rw [← hInt] at hb
  have hV : ENNReal.ofReal (realVolume Ω) = volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  rw [← hV,← ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)] at hb
  have hnorm : realVolume Ω*(C*heatDeficit Ω (((n+K:ℕ):ℝ)/2)) =
      liftedDifferenceEnergyConstant t/(K:ℝ)^2*weylTerm Ω (((n+K:ℕ):ℝ)/2)*
        heatDeficit Ω (((n+K:ℕ):ℝ)/2) := by
    dsimp [C]
    unfold weylTerm radialWeylDensity
    ring
  rw [hnorm] at hb
  exact hb

end HighDimPolya

end
end

/-! ## The linear trace is O(W alpha/K)

This uses the test-multiplier trace identity and the actual
square-root midpoint integral. No trace or moment estimate is a hypothesis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal

lemma linear_gaussian_le_heatLoss {s : ℝ} (hs : 0 ≤ s) :
    s*Real.exp (-s/16) ≤ 80*(1-Real.exp (-s/4)) := by
  have hglob : s*Real.exp (-s/16) ≤ 16 := by
    have he : s ≤ 16*Real.exp (s/16) := by
      linarith only [Real.add_one_le_exp (s/16)]
    have hm := mul_le_mul_of_nonneg_right he (Real.exp_pos (-s/16)).le
    have hx : Real.exp (s/16)*Real.exp (-s/16) = 1 := by
      rw [← Real.exp_add,show s/16+(-s/16)=0 by ring,Real.exp_zero]
    rw [mul_assoc,hx,mul_one] at hm
    exact hm
  have hsmall : s*Real.exp (-s/16) ≤ 16*min 1 s := by
    by_cases h : s ≤ 1
    · rw [min_eq_right h]
      have he := Real.exp_le_one_iff.mpr (show -s/16 ≤ 0 by linarith)
      have hm := mul_le_mul_of_nonneg_left he hs
      nlinarith only [hm,hs]
    · rw [min_eq_left (le_of_not_ge h),mul_one]
      exact hglob
  have hm := mul_le_mul_of_nonneg_left (min_one_le_gaussianLoss hs)
    (by norm_num : (0:ℝ) ≤ 16)
  exact hsmall.trans (by convert hm using 1; ring)

def liftedLinearTraceConstant (t : ℝ) : ℝ := 80*liftedMidpointHalfIntegralConstant t

lemma liftedLinearTraceConstant_nonneg (t : ℝ) : 0 ≤ liftedLinearTraceConstant t :=
  mul_nonneg (by norm_num) (liftedMidpointHalfIntegralConstant_nonneg t)

set_option maxHeartbeats 800000 in
theorem liftedHalfMidpoint_secondMoment_translation {d K : ℕ}
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    (∫⁻ ξ,∫⁻ η,ENNReal.ofReal
      (liftedMidpointHalfMajorant E t R e r ξ (η-ξ)*
        ‖ξ-η‖^2/(2*R^2)*‖domainFourierIndicator Ω (ξ-η)‖^2)
      ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d) =
      ∫⁻ v,ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)*
        ENNReal.ofReal (‖v‖^2/(2*R^2))*
        (∫⁻ ξ,ENNReal.ofReal (liftedMidpointHalfMajorant E t R e r ξ v)
          ∂angularFrequencyMeasure d) ∂angularFrequencyMeasure d := by
  have hf : volume Ω < ⊤ := by simpa using measure_lt_top (volume.restrict Ω) univ
  have ht (ξ : Ambient d) :
      (∫⁻ η,ENNReal.ofReal
        (liftedMidpointHalfMajorant E t R e r ξ (η-ξ)*
          ‖ξ-η‖^2/(2*R^2)*‖domainFourierIndicator Ω (ξ-η)‖^2)
        ∂angularFrequencyMeasure d) =
      ∫⁻ v,ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)*
        ENNReal.ofReal (‖v‖^2/(2*R^2))*
        ENNReal.ofReal (liftedMidpointHalfMajorant E t R e r ξ v)
        ∂angularFrequencyMeasure d := by
    rw [← lintegral_add_left_eq_self (μ := angularFrequencyMeasure d) _ ξ]
    apply lintegral_congr
    intro v
    rw [add_sub_cancel_left,show ξ-(ξ+v) = -v by abel,norm_neg,
      domainFourierIndicator_norm_neg]
    rw [show liftedMidpointHalfMajorant E t R e r ξ v*‖v‖^2/(2*R^2)*
        ‖domainFourierIndicator Ω v‖^2 =
      ‖domainFourierIndicator Ω v‖^2*(‖v‖^2/(2*R^2))*
        liftedMidpointHalfMajorant E t R e r ξ v by ring,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  simp_rw [ht]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro v
    rw [lintegral_const_mul']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · apply Measurable.aemeasurable
    have hM : Continuous (fun q : Ambient d × Ambient d =>
        liftedMidpointHalfMajorant E t R e r q.1 q.2) := by
      unfold liftedMidpointHalfMajorant gradientLiftWeight midpointHalfShell
      fun_prop
    exact (((domainFourierIndicator_continuous hs hf).norm.pow 2).measurable.comp
      measurable_snd).ennreal_ofReal.mul
        ((by fun_prop : Measurable (fun q : Ambient d × Ambient d =>
          ‖q.2‖^2/(2*R^2))).ennreal_ofReal) |>.mul hM.measurable.ennreal_ofReal

set_option maxHeartbeats 800000 in
theorem liftedHalfMidpoint_secondMoment_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    (∫⁻ ξ,∫⁻ η,ENNReal.ofReal
      (liftedMidpointHalfMajorant (((n+K:ℕ):ℝ)/2) t R e r ξ (η-ξ)*
        ‖ξ-η‖^2/(2*R^2)*‖domainFourierIndicator Ω (ξ-η)‖^2)
      ∂angularFrequencyMeasure (n+K) ∂angularFrequencyMeasure (n+K)) ≤
      ENNReal.ofReal (liftedLinearTraceConstant t/(K:ℝ)*
        weylTerm Ω (((n+K:ℕ):ℝ)/2)*heatDeficit Ω (((n+K:ℕ):ℝ)/2)) := by
  have hd : 0 < n+K := by omega
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) :=
    fourierIntensityMeasure_isProbability hs hp hf
  rw [liftedHalfMidpoint_secondMoment_translation hs]
  let C := radialWeylDensity (n+K)*liftedLinearTraceConstant t/(K:ℝ)
  let L : Ambient (n+K) → ℝ := fun v => 1-Real.exp (-‖v‖^2/4)
  have hL (v : Ambient (n+K)) : 0 ≤ L v := by
    have he := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    dsimp [L]
    linarith only [he]
  have hC : 0 ≤ C := div_nonneg
    (mul_nonneg (radialWeylDensity_pos hd).le (liftedLinearTraceConstant_nonneg t))
      (by positivity)
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by dsimp [L]; fun_prop) 1
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hL v)]
      dsimp [L]
      linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C*heatDeficit Ω (((n+K:ℕ):ℝ)/2)) =
      ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hd hs hp hf]
    change ENNReal.ofReal (C*∫ v,L v ∂fourierIntensityMeasure Ω) = _
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Filter.Eventually.of_forall fun v => mul_nonneg hC (hL v))
  have hV : ENNReal.ofReal (realVolume Ω) = volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  have hnorm : realVolume Ω*(C*heatDeficit Ω (((n+K:ℕ):ℝ)/2)) =
      liftedLinearTraceConstant t/(K:ℝ)*weylTerm Ω (((n+K:ℕ):ℝ)/2)*
        heatDeficit Ω (((n+K:ℕ):ℝ)/2) := by
    dsimp [C]
    unfold weylTerm radialWeylDensity
    ring
  rw [← hnorm,ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg),
    hV,hInt,lintegral_fourierIntensityMeasure hs hp hf _
      (by dsimp [C,L]; fun_prop)]
  apply lintegral_mono
  intro v
  have hu := liftedMidpointHalfMajorant_integral_uniform hn hK t R hR hscale hdim e he r v hr
  have hactual := ofReal_integral_eq_lintegral_ofReal hu.1
    (Filter.Eventually.of_forall fun ξ =>
      liftedMidpointHalfMajorant_nonneg (((n+K:ℕ):ℝ)/2) t R e r ξ v)
  change ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)*
      ENNReal.ofReal (‖v‖^2/(2*R^2))*
        (∫⁻ ξ,ENNReal.ofReal (liftedMidpointHalfMajorant (((n+K:ℕ):ℝ)/2) t R e r ξ v)
          ∂angularFrequencyMeasure (n+K)) ≤
    ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)*ENNReal.ofReal (C*L v)
  rw [← hactual,mul_assoc]
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hm := mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ ‖v‖^2/(2*R^2) by positivity)
  apply hm.trans
  have hden : 2*R^2=(K:ℝ) := by rw [hR]; ring
  rw [hden]
  have hb := linear_gaussian_le_heatLoss (sq_nonneg ‖v‖)
  have hh := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ radialWeylDensity (n+K)*liftedMidpointHalfIntegralConstant t/(K:ℝ) from
      div_nonneg (mul_nonneg (radialWeylDensity_pos hd).le
        (liftedMidpointHalfIntegralConstant_nonneg t)) (by positivity))
  convert hh using 1
  · ring
  · dsimp [C,L,liftedLinearTraceConstant]
    ring

set_option maxHeartbeats 800000 in
lemma shiftedLinearTraceKernel_abs_le_midpoint {d K : ℕ}
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (r ξ η : Ambient d) (Ω : Set (Ambient d))
    {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ x,|f x| ≤ B) :
    |shiftedLinearTraceKernel E t R e r f ξ η Ω| ≤
      B*(liftedMidpointHalfMajorant E t R e r ξ (η-ξ)*
        ‖ξ-η‖^2/(2*R^2)*‖domainFourierIndicator Ω (ξ-η)‖^2) := by
  have hp := liftedTrialSymbol_sqrt_midpoint_product E t R e r ξ (η-ξ)
  rw [add_sub_cancel] at hp
  have hc := gradientLiftDirection_sub_norm_sq_le R hR e he ξ η
  have hm := mul_le_mul hp hc (sq_nonneg _) (liftedMidpointHalfMajorant_nonneg _ _ _ _ _ _ _)
  have ht := mul_le_mul_of_nonneg_left hm hB
  have hf := mul_le_mul_of_nonneg_right (hfB (liftedTrialSymbol E t R e r ξ))
    (show 0 ≤ (Real.sqrt (liftedTrialSymbol E t R e r ξ)*
      Real.sqrt (liftedTrialSymbol E t R e r η))*
        ‖gradientLiftDirection R e ξ-gradientLiftDirection R e η‖^2 by positivity)
  have hlast := mul_le_mul_of_nonneg_right (hf.trans ht)
    (sq_nonneg ‖domainFourierIndicator Ω (ξ-η)‖)
  have hd := div_le_div_of_nonneg_right hlast (by norm_num : (0:ℝ) ≤ 2)
  convert hd using 1
  · unfold shiftedLinearTraceKernel
    simp only [abs_mul,abs_div,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_sq,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  · ring

set_option maxHeartbeats 800000 in
/-- The real trace with any bounded Lipschitz test vanishing at zero.
For the manuscript, f is psi'. The entire analytic bound is proved here. -/
theorem shiftedTrial_test_multiplier_linear_trace_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {f : ℝ → ℝ} {L : ℝ≥0} (hfL : LipschitzWith L f) (h0 : f 0 = 0)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ x,|f x| ≤ B)
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K)))) :
    let hRne : R ≠ 0 := by
      intro h
      have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      rw [h] at hR
      norm_num at hR
      linarith
    let M := (boundedMultiplier (angularFrequencyMeasure (n+K))
      (shiftedTestLpTop (((n+K:ℕ):ℝ)/2) t R e r hfL h0)).comp (domainFourierProjection hs)
    |∑' i,Complex.re ⟪b i,M.comp
        (shiftedTrialDifference hs (((n+K:ℕ):ℝ)/2) t R hRne e r) (b i)⟫_ℂ| ≤
      B*(liftedLinearTraceConstant t/(K:ℝ)*weylTerm Ω (((n+K:ℕ):ℝ)/2)*
        heatDeficit Ω (((n+K:ℕ):ℝ)/2)) := by
  dsimp only
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hd : 0 < n+K := by omega
  have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hRne : R ≠ 0 := by
    intro h
    rw [h] at hR
    norm_num at hR
    linarith
  have hscale' : 2 ≤ R^2*profileRatio t := by
    rw [hR]
    nlinarith only [hscale]
  have htrace := shiftedTrial_test_multiplier_linear_trace hs (((n+K:ℕ):ℝ)/2)
    t R hRne e he hscale' r hfL h0 b
  rw [htrace.2.2.2]
  let G := fun ξ η => shiftedLinearTraceKernel (((n+K:ℕ):ℝ)/2) t R e r f ξ η Ω
  let H := fun ξ η => liftedMidpointHalfMajorant (((n+K:ℕ):ℝ)/2) t R e r ξ (η-ξ)*
    ‖ξ-η‖^2/(2*R^2)*‖domainFourierIndicator Ω (ξ-η)‖^2
  have hbound : ENNReal.ofReal |∫ ξ,∫ η,G ξ η ∂angularFrequencyMeasure (n+K)
      ∂angularFrequencyMeasure (n+K)| ≤
      ENNReal.ofReal B*(∫⁻ ξ,∫⁻ η,ENNReal.ofReal (H ξ η)
        ∂angularFrequencyMeasure (n+K) ∂angularFrequencyMeasure (n+K)) := by
    have hnorm := eNorm_integral_le_lintegral_eNorm
      (fun ξ => ∫ η,G ξ η ∂angularFrequencyMeasure (n+K))
      (μ := angularFrequencyMeasure (n+K))
    simp only [← ofReal_norm,Real.norm_eq_abs] at hnorm
    apply hnorm.trans
    calc
      _ ≤ ∫⁻ ξ,∫⁻ η,ENNReal.ofReal (B*H ξ η)
          ∂angularFrequencyMeasure (n+K) ∂angularFrequencyMeasure (n+K) := by
        apply lintegral_mono
        intro ξ
        have hinner := eNorm_integral_le_lintegral_eNorm (G ξ)
          (μ := angularFrequencyMeasure (n+K))
        simp only [← ofReal_norm,Real.norm_eq_abs] at hinner
        apply hinner.trans
        apply lintegral_mono
        intro η
        exact ENNReal.ofReal_le_ofReal
          (shiftedLinearTraceKernel_abs_le_midpoint _ t R hRne e he r ξ η Ω hB hfB)
      _ = _ := by
        simp_rw [ENNReal.ofReal_mul hB]
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm := liftedHalfMidpoint_secondMoment_uniform hn hK t R hR hscale hdim e he r hr hs hp hf
  have hext := hbound.trans (mul_le_mul_right hm (ENNReal.ofReal B))
  rw [← ENNReal.ofReal_mul hB] at hext
  apply (ENNReal.ofReal_le_ofReal_iff ?_).mp hext
  have hα := (heatDeficit_bounds hd hs hp hf
    (half_pos (show (0:ℝ) < (n+K:ℕ) by exact_mod_cast hd))).1.le
  have hW : 0 ≤ weylTerm Ω (((n+K:ℕ):ℝ)/2) := by
    convert mul_nonneg (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)
      (radialWeylDensity_pos hd).le using 1
    unfold weylTerm radialWeylDensity
    ring
  exact mul_nonneg hB (mul_nonneg
    (mul_nonneg (div_nonneg (liftedLinearTraceConstant_nonneg t) hk.le) hW) hα)

end HighDimPolya

end
end
