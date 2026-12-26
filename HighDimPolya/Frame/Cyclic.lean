/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Frame.Rows
import Mathlib.Tactic

/-! # Cyclic projection estimates -/

/-! ## Both endpoint fixed-power envelopes at their midpoint -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Real
set_option backward.isDefEq.respectTransparency false

def fixedPowerMidpointConstant (M : ℕ) : ℝ :=
  4^M*fixedPowerShellConstant (2*M)

lemma fixedPowerMidpointConstant_pos (M : ℕ) :
    0<fixedPowerMidpointConstant M := by
  unfold fixedPowerMidpointConstant
  positivity [fixedPowerShellConstant_pos (2*M)]

set_option maxHeartbeats 600000 in
/-- Endpoint polynomials are absorbed before reducing the exponential to the
midpoint. In particular the right-hand tail still has decay rate four. -/
theorem fixedPowerShell_midpoint (M : ℕ) (x y : ℝ) :
    fixedPowerShell M x*fixedPowerShell M y≤
      fixedPowerMidpointConstant M*fixedPowerShell (2*M) ((x+y)/2) := by
  let S := (x+y)/2
  let P := max x 0+max y 0
  have hP : 0≤P := by dsimp [P]; positivity
  have habs : |x|+|y|=2*P-2*S := by
    have he (z : ℝ) : |z|=2*max z 0-z := by
      rcases le_total z 0 with hz | hz
      · rw [abs_of_nonpos hz,max_eq_right hz]
        ring
      · rw [abs_of_nonneg hz,max_eq_left hz]
        ring
    rw [he x,he y]
    dsimp [P,S]
    ring
  have hpoly : (1+|x|)*(1+|y|)≤4*(1+|S|)^2*(1+P)^2 := by
    have hsum : 1+|x|+|y|≤2*(1+|S|)*(1+P) := by
      nlinarith [habs,neg_le_abs S,mul_nonneg (abs_nonneg S) hP]
    have h₁ : (1+|x|)*(1+|y|)≤(1+|x|+|y|)^2 := by
      nlinarith [abs_nonneg x,abs_nonneg y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]
    have h₂ := pow_le_pow_left₀ (by positivity : 0≤1+|x|+|y|) hsum 2
    nlinarith only [h₁,h₂]
  have hpolyp := pow_le_pow_left₀ (by positivity : 0≤(1+|x|)*(1+|y|)) hpoly M
  have hdec : Real.exp (P/4+ -4*P)≤Real.exp (-4*max S 0) :=
    Real.exp_le_exp.mpr (by
      have hm := positive_parts_midpoint_le x y
      change 2*max S 0≤P at hm
      nlinarith only [hm,hP])
  have hPpoly : (1+P)^(2*M)*Real.exp (-4*P)≤
      fixedPowerShellConstant (2*M)*Real.exp (-4*max S 0) := by
    have hh := mul_le_mul_of_nonneg_right (fixedPowerShell_polynomial (2*M) P)
      (Real.exp_pos (-4*P)).le
    rw [abs_of_nonneg hP,mul_assoc,← Real.exp_add] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hdec (fixedPowerShellConstant_pos _).le)
  have hleft : fixedPowerShell M x*fixedPowerShell M y=
      ((1+|x|)*(1+|y|))^M*Real.exp (-4*P) := by
    unfold fixedPowerShell
    rw [mul_pow,show -4*P=(-4*max x 0)+(-4*max y 0) by dsimp [P]; ring,
      Real.exp_add]
    ring
  rw [hleft]
  have hp := mul_le_mul_of_nonneg_right hpolyp (Real.exp_pos (-4*P)).le
  apply hp.trans
  have hh := mul_le_mul_of_nonneg_left hPpoly
    (show 0≤4^M*(1+|S|)^(2*M) by positivity)
  convert hh using 1 <;>
    (try dsimp only [fixedPowerMidpointConstant,fixedPowerShell]) <;>
    (try rw [mul_pow,mul_pow,← pow_mul,← pow_mul]) <;> ring

end HighDimPolya

end
end

/-! ## Fixed-power retained shell mass with the midpoint energy shift

The shift h supplies Gaussian decay after the radial integration.
Integrability is established before every use of the Bochner integral.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem iterated_retainedFixedPowerShift_bound {n K : ℕ} (hn : 0<n) (hK : 1≤K)
    (A : ℝ) (M : ℕ) (hA : 0≤A) (hscale : 8*A≤(K:ℝ))
    (hdim : 4*K*(K+2)≤n+K) (r : Ambient K) (hr : ‖r‖^2≤1/(K:ℝ))
    (h : ℝ) (hh : 0≤h) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
    let F := fun z => Real.exp (A*B z)*
      ∫ y : Ambient n,fixedPowerShell M (‖y‖^2-p+‖z‖^2+h) ∂angularFrequencyMeasure n
    Integrable F (angularFrequencyMeasure K) ∧
    (∫ z,F z ∂angularFrequencyMeasure K)≤
      radialWeylDensity (n+K)*retainedFixedPowerMassConstant A M*Real.exp (-h/2) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let ρ := retainedRadialRate p K
  let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
  let H := fun z : Ambient K => Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
  let F := fun z : Ambient K => Real.exp (A*B z)*
    ∫ y : Ambient n,fixedPowerShell M (‖y‖^2-p+‖z‖^2+h) ∂angularFrequencyMeasure n
  let L := (radialWeylDensity (n+K)*(2*π)^K/Real.sqrt π^K)*
    fixedPowerShellMass M*Real.exp (-h/2)
  have hL : 0≤L := by
    dsimp [L]
    exact mul_nonneg (mul_nonneg
      (div_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le (by positivity))
        (by positivity)) (fixedPowerShellMass_nonneg M)) (Real.exp_pos _).le
  have hu := uniform_retainedLiftGaussian_mass hK A hA hscale hdim r hr
  have hHi : Integrable H (angularFrequencyMeasure K) :=
    hu.1.smul_measure ENNReal.ofReal_ne_top
  have hGi := hHi.const_mul L
  have hrates := retainedLiftGaussian_structural_rates hK A hA hscale hdim
  have hlo : 1/2≤ρ := by
    have ht : 0≤2*A/(K:ℝ) := by positivity
    linarith only [hrates.1,ht]
  have hFG (z : Ambient K) : F z≤L*H z := by
    have ht := mul_le_mul_of_nonneg_left
      (angular_fixedPowerShell_retained_bound hn M hlo (‖z‖^2+h))
      (Real.exp_pos (A*B z)).le
    have he : Real.exp (-ρ*(‖z‖^2+h))≤Real.exp (-ρ*‖z‖^2)*Real.exp (-h/2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [hlo,hh])
    have hm := mul_le_mul_of_nonneg_left he
      (show 0≤Real.exp (A*B z)*
        (radialWeylDensity (n+K)*(2*π)^K/Real.sqrt π^K)*fixedPowerShellMass M by
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
            (div_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
              (by positivity)) (by positivity))) (fixedPowerShellMass_nonneg M))
    have ht' : F z≤Real.exp (A*B z)*
        (radialWeylDensity (n+K)*(2*π)^K/Real.sqrt π^K*
          (Real.exp (-ρ*(‖z‖^2+h))*fixedPowerShellMass M)) := by
      simpa only [F,p,ρ,add_assoc] using ht
    apply ht'.trans
    convert hm using 1 <;> dsimp only [L,H,ρ,p] <;> ring
  have hsm : StronglyMeasurable
      (fun zy : Ambient K × Ambient n =>
        fixedPowerShell M (‖zy.2‖^2-p+‖zy.1‖^2+h)) :=
    ((continuous_fixedPowerShell M).comp (by fun_prop)).stronglyMeasurable
  have hFsm : AEStronglyMeasurable F (angularFrequencyMeasure K) :=
    ((by dsimp [B]; fun_prop : Continuous (fun z : Ambient K => Real.exp (A*B z))).stronglyMeasurable.mul
      (hsm.integral_prod_right' (ν := angularFrequencyMeasure n))).aestronglyMeasurable
  have hFi : Integrable F (angularFrequencyMeasure K) := hGi.mono' hFsm <|
    Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (by
        dsimp [F]
        exact mul_nonneg (Real.exp_pos _).le
          (integral_nonneg fun y => (fixedPowerShell_pos M _).le))]
      exact hFG z
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  rw [integral_const_mul,angularFrequencyMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  have hm := mul_le_mul_of_nonneg_left hu.2
    (show 0≤radialWeylDensity (n+K)*fixedPowerShellMass M*Real.exp (-h/2) by
      exact mul_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
        (fixedPowerShellMass_nonneg M)) (Real.exp_pos _).le)
  change radialWeylDensity (n+K)*fixedPowerShellMass M*Real.exp (-h/2)*
    ((∫ z,H z)/Real.sqrt π^K)≤
      radialWeylDensity (n+K)*fixedPowerShellMass M*Real.exp (-h/2)*
        retainedLiftMassConstant A at hm
  convert hm using 1
  · dsimp [L]
    have hπ : (2*π:ℝ)^K≠0 := by positivity
    field_simp

  · dsimp [retainedFixedPowerMassConstant]
    ring

set_option maxHeartbeats 1500000 in
/-- Full-space fixed-power shell mass with nonnegative midpoint
shift. The complementary translation is unrestricted. -/
theorem angular_retainedFrame_fixedPowerShift_bound {d K : ℕ} (hK : 1≤K)
    (A R : ℝ) (M : ℕ) (hA : 0≤A) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*A≤(K:ℝ)) (hdim : 4*K*(K+2)≤d)
    (e : Fin K → Fin d) (he : Function.Injective e) (r : Ambient d)
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2)≤1/(K:ℝ))
    (h : ℝ) (hh : 0≤h) :
    let p : ℝ := (d:ℝ)/2
    let F := fun x : Ambient d => Real.exp (A*gradientLiftWeight R e x)*
      fixedPowerShell M (‖x+r‖^2-p+h)
    Integrable F (angularFrequencyMeasure d) ∧
    (∫ x,F x ∂angularFrequencyMeasure d)≤
      radialWeylDensity d*retainedFixedPowerMassConstant A M*Real.exp (-h/2) := by
  obtain ⟨n,hn,hd⟩ : ∃ n : ℕ,0<n ∧ d=n+K := by
    have hKd : K≤d := by nlinarith
    refine ⟨d-K,?_,?_⟩
    · have ht : K<4*K*(K+2) := by nlinarith
      omega
    · omega
  subst d
  dsimp only
  let Q := retainedFrameSplit e he
  let rz := (Q r).1
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let B := fun z : Ambient K => 1/2+‖z-rz‖^2/(K:ℝ)
  let G := fun zy : Ambient K × Ambient n => Real.exp (A*B zy.1)*
    fixedPowerShell M (‖zy.2‖^2-p+‖zy.1‖^2+h)
  have hrz : ‖rz‖^2≤1/(K:ℝ) :=
    (retainedFrameSplit_selection e he r).symm.trans_le hr
  have hu := iterated_retainedFixedPowerShift_bound hn hK A M hA hscale hdim rz hrz h hh
  have hGsm : AEStronglyMeasurable G
      ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) :=
    ((by dsimp [G,B,fixedPowerShell]; fun_prop : Continuous G).stronglyMeasurable).aestronglyMeasurable
  have hGi : Integrable G ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) := by
    apply (integrable_prod_iff hGsm).mpr
    constructor
    · exact Filter.Eventually.of_forall fun z =>
        (integrable_angular_fixedPowerShell (n := n) M p (‖z‖^2+h)).const_mul
          (Real.exp (A*B z)) |>.congr (Filter.Eventually.of_forall fun y => by
            dsimp only [G]; congr 2; ring)
    · convert hu.1 using 1
      funext z
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change ‖G (z,y)‖=G (z,y)
        exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos M _).le)
  have hQ := retainedFrameSplit_angular_measurePreserving e he
  have htransi := (hQ.integrable_comp_of_integrable hGi).comp_add_right r
  have hident (x : Ambient (n+K)) :
      G (Q (x+r))=Real.exp (A*gradientLiftWeight R e x)*
        fixedPowerShell M (‖x+r‖^2-p+h) := by
    have hnorm := retainedFrameSplit_norm_sq e he (x+r)
    have hsel := retainedFrameSplit_selection e he x
    have hb : B (Q (x+r)).1=gradientLiftWeight R e x := by
      dsimp [B,rz]
      rw [map_add,Prod.fst_add,add_sub_cancel_right]
      unfold gradientLiftWeight
      rw [hR,hsel]
      congr 2
      ring
    dsimp only [G]
    rw [hb]
    congr 2
    linarith only [hnorm]
  refine ⟨htransi.congr (Filter.Eventually.of_forall hident),?_⟩
  have heq := hQ.integral_comp Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding G
  have hshift := integral_add_right_eq_self (fun x => G (Q x)) r
    (μ := angularFrequencyMeasure (n+K))
  rw [← integral_congr_ae (Filter.Eventually.of_forall hident),hshift,heq,integral_prod G hGi]
  have hint : (∫ z : Ambient K,∫ y : Ambient n,G (z,y)
      ∂angularFrequencyMeasure n ∂angularFrequencyMeasure K)=
      ∫ z : Ambient K,Real.exp (A*B z)*
        (∫ y : Ambient n,fixedPowerShell M (‖y‖^2-p+‖z‖^2+h)
          ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure K := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by dsimp [G]; rw [integral_const_mul]
  rw [hint]
  exact hu.2

end HighDimPolya

end
end

/-! ## Shift Majorant Midpoint -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000

theorem angular_expCoordinate_fixedPowerShift_bound {d : ℕ} (hd : 12≤d)
    (i : Fin d) (T : ℝ) (m : ℕ) {h : ℝ} (hh : 0≤h) :
    let F := fun x : Ambient d => Real.exp (T*|x i|)*fixedPowerShell m (‖x‖^2-(d:ℝ)/2+h)
    Integrable F (angularFrequencyMeasure d) ∧
    (∫ x,F x ∂angularFrequencyMeasure d)≤
      radialWeylDensity d*(Real.exp (2*T^2)*retainedFixedPowerMassConstant (1/8) m)*Real.exp (-h/2) := by
  dsimp only
  let e : Fin 1 → Fin d := fun _ => i
  let R := Real.sqrt (1/2)
  have hR : R^2=(1:ℝ)/2 := Real.sq_sqrt (by norm_num)
  let G := fun x : Ambient d => Real.exp ((1/8)*gradientLiftWeight R e x)*
    fixedPowerShell m (‖x‖^2-(d:ℝ)/2+h)
  let F := fun x : Ambient d => Real.exp (T*|x i|)*fixedPowerShell m (‖x‖^2-(d:ℝ)/2+h)
  have hG : Integrable G (angularFrequencyMeasure d) ∧
      (∫ x,G x ∂angularFrequencyMeasure d)≤
        radialWeylDensity d*retainedFixedPowerMassConstant (1/8) m*Real.exp (-h/2) := by
    simpa only [G,add_zero] using angular_retainedFrame_fixedPowerShift_bound (K := 1)
      (by norm_num) (1/8) R m (by norm_num) (by simpa only [Nat.cast_one] using hR)
      (by norm_num) (by omega) e (fun _ _ _ => Subsingleton.elim _ _) 0 (by simp) h hh
  have hle (x : Ambient d) : F x ≤ Real.exp (2*T^2)*G x := by
    have hweight : gradientLiftWeight R e x=1/2+(x i)^2 := by
      unfold gradientLiftWeight
      rw [hR]
      simp only [Fin.sum_univ_one,e,coordinate,EuclideanSpace.inner_single_right,one_mul,
        starRingEnd_apply,star_trivial,show (2:ℝ)*(1/2)=1 by norm_num,div_one]
    dsimp only [F,G]
    rw [← mul_assoc,← Real.exp_add,hweight]
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (fixedPowerShell_pos _ _).le
    nlinarith only [sq_nonneg (|x i|-4*T),sq_abs (x i)]
  have hFi : Integrable F (angularFrequencyMeasure d) := by
    have hc : Continuous F := by
      dsimp only [F]
      exact (Real.continuous_exp.comp (continuous_const.mul
        (PiLp.continuous_apply 2 _ i).abs)).mul
        ((continuous_fixedPowerShell m).comp ((continuous_norm.pow 2).sub continuous_const |>.add continuous_const))
    refine (hG.1.const_mul (Real.exp (2*T^2))).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0≤F x from mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le)]
    exact hle x
  refine ⟨hFi,?_⟩
  have hm := integral_mono hFi (hG.1.const_mul (Real.exp (2*T^2))) hle
  rw [integral_const_mul] at hm
  exact (hm.trans (mul_le_mul_of_nonneg_left hG.2 (Real.exp_pos _).le)).trans_eq (by ring)

def sourceShiftMidpointShell {d K : ℕ} (t R : ℝ) (M : ℕ) (e : Fin K → Fin d)
    (a : Fin d → ℝ) (h : ℝ) (x : Ambient d) : ℝ :=
  Real.exp (2*shiftMajorantLiftExponent t M*gradientLiftWeight R e x+2*((M:ℝ)+4)*boxLinearLoss a x)*
    fixedPowerShell (2*M) (‖x‖^2-(d:ℝ)/2+h)

def sourceShiftMidpointShellConstant (t : ℝ) (M : ℕ) (S : ℝ) : ℝ :=
  2*retainedFixedPowerMassConstant (4*shiftMajorantLiftExponent t M) (2*M)+
    (Real.exp (2*(8*((M:ℝ)+4)*S)^2)*retainedFixedPowerMassConstant (1/8) (2*M))

theorem angular_sourceShiftMidpointShell_bound {d K : ℕ} (hK : 1≤K)
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2) (hscale : 32*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+2)≤d) (e : Fin K → Fin d) (he : Function.Injective e)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
    {h : ℝ} (hh : 0≤h) :
    Integrable (sourceShiftMidpointShell t R M e a h) (angularFrequencyMeasure d) ∧
    (∫ x,sourceShiftMidpointShell t R M e a h x ∂angularFrequencyMeasure d)≤
      radialWeylDensity d*sourceShiftMidpointShellConstant t M S*Real.exp (-h/2) := by
  let L := shiftMajorantLiftExponent t M
  let U := 8*((M:ℝ)+4)*S
  let w := fun i : Fin d => a i/S
  let μ := angularFrequencyMeasure d
  let P := fun x : Ambient d => fixedPowerShell (2*M) (‖x‖^2-(d:ℝ)/2+h)
  let H := fun x : Ambient d => Real.exp (4*L*gradientLiftWeight R e x)*P x
  let Z := fun i (x : Ambient d) => Real.exp (U*|x i|)*P x
  let G := fun x : Ambient d => 2*H x+∑ i,w i*Z i x
  have hL : 0≤L := shiftMajorantLiftExponent_nonneg _ _
  have hd12 : 12≤d := by nlinarith only [hd,hK]
  have hH : Integrable H μ ∧
      (∫ x,H x ∂μ)≤radialWeylDensity d*retainedFixedPowerMassConstant (4*L) (2*M)*Real.exp (-h/2) := by
    simpa only [H,P,add_zero] using angular_retainedFrame_fixedPowerShift_bound hK (4*L) R (2*M)
      (by positivity) hR (by dsimp only [L]; linarith only [hscale]) hd e he 0 (by simp) h hh
  have hZ := fun i => angular_expCoordinate_fixedPowerShift_bound hd12 i U (2*M) hh
  have hZi (i : Fin d) : Integrable (fun x => w i*Z i x) μ := (hZ i).1.const_mul (w i)
  have hSumI := integrable_finsetSum Finset.univ (fun i _ => hZi i)
  have hGi : Integrable G μ := (hH.1.const_mul 2).add hSumI
  have hw (i : Fin d) : 0≤w i := div_nonneg (ha i) hS.le
  have hws : ∑ i,w i≤1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact (div_le_one hS).mpr hsum
  have hle (x : Ambient d) : sourceShiftMidpointShell t R M e a h x ≤ G x := by
    have hlin :=
      exp_weighted_coordinates_le a ha S hS hsum (4*((M:ℝ)+4)) x
    have he :
        Real.exp (2*((M:ℝ)+4)*boxLinearLoss a x)≤
          1+∑ i,w i*Real.exp ((U/2)*|x i|) := by
      have hbox : 2*((M:ℝ)+4)*boxLinearLoss a x=(4*((M:ℝ)+4))*∑ i,a i*|x i| := by
        unfold boxLinearLoss
        ring
      have hU : U/2=4*((M:ℝ)+4)*S := by dsimp only [U]; ring
      rw [hbox,hU]
      exact hlin
    have hp := (mul_le_mul_of_nonneg_left he (Real.exp_pos (2*L*gradientLiftWeight R e x)).le).trans
      (exp_weighted_product_le w hw hws (2*L*gradientLiftWeight R e x)
        (by positivity [gradientLiftWeight_pos R e x]) (fun i => (U/2)*|x i|))
    rw [← Real.exp_add] at hp
    have ha₁ : (2:ℝ)*(2*L*gradientLiftWeight R e x)=4*L*gradientLiftWeight R e x := by ring
    have ha₂ (i : Fin d) : (2:ℝ)*((U/2)*|x i|)=U*|x i| := by ring
    simp only [ha₁,ha₂] at hp
    have hP : 0 ≤ P x := (fixedPowerShell_pos _ _).le
    have h := mul_le_mul_of_nonneg_right hp hP
    dsimp only [sourceShiftMidpointShell,G,H,Z,L,P]
    dsimp only [L,P] at h
    convert h using 1
    rw [add_mul,Finset.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  have hpos (x : Ambient d) : 0 ≤ sourceShiftMidpointShell t R M e a h x :=
    mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le
  have hFi : Integrable (sourceShiftMidpointShell t R M e a h) μ := by
    have hc : Continuous (sourceShiftMidpointShell t R M e a h) := by
      unfold sourceShiftMidpointShell boxLinearLoss fixedPowerShell gradientLiftWeight
      fun_prop
    refine hGi.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hpos x)]
    exact hle x
  refine ⟨hFi,(integral_mono hFi hGi hle).trans ?_⟩
  have hZm : (∫ x : Ambient d,∑ i,w i*Z i x ∂μ)≤
      radialWeylDensity d*(Real.exp (2*U^2)*retainedFixedPowerMassConstant (1/8) (2*M))*Real.exp (-h/2) := by
    rw [integral_finsetSum _ (fun i _ => hZi i)]
    simp only [integral_const_mul]
    have hm := Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (hZ i).2 (hw i)
    rw [← Finset.sum_mul] at hm
    have hconst : 0≤radialWeylDensity d*(Real.exp (2*U^2)*retainedFixedPowerMassConstant (1/8) (2*M))*Real.exp (-h/2) :=
      mul_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
        (mul_nonneg (Real.exp_pos _).le (retainedFixedPowerMassConstant_nonneg _ _))) (Real.exp_pos _).le
    exact hm.trans ((mul_le_mul_of_nonneg_right hws hconst).trans_eq (one_mul _))
  change (∫ x : Ambient d,2*H x+∑ i,w i*Z i x ∂μ)≤_
  rw [integral_add (hH.1.const_mul (2:ℝ)) hSumI,integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0:ℝ)≤2)) hZm).trans_eq
  dsimp only [sourceShiftMidpointShellConstant,L,U]
  ring

def sourceShiftMidpointConstant (t : ℝ) (M : ℕ) (S : ℝ) : ℝ :=
  shiftMajorantConstant t M^2*fixedPowerMidpointConstant M*
    Real.exp (16*(2*((M:ℝ)+4)*S)^2)*sourceShiftMidpointShellConstant t M S

theorem sourceShiftMidpointConstant_nonneg (t : ℝ) (M : ℕ) (S : ℝ) :
    0 ≤ sourceShiftMidpointConstant t M S := by
  unfold sourceShiftMidpointConstant sourceShiftMidpointShellConstant
  positivity [fixedPowerMidpointConstant_pos M,retainedFixedPowerMassConstant_nonneg
    (4*shiftMajorantLiftExponent t M) (2*M),retainedFixedPowerMassConstant_nonneg (1/8) (2*M)]

theorem sourceShiftMajorant_midpoint_product {d K : ℕ} (hK : 1≤K)
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2) (hscale : 32*shiftMajorantLiftExponent t M≤(K:ℝ))
    (e : Fin K → Fin d) (he : Function.Injective e)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (S : ℝ) (_hS : 0<S) (hsum : ∑ i,a i≤S)
    (ξ v : Ambient d) :
    let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
    Γ ξ*Γ (ξ+v)≤
      (shiftMajorantConstant t M^2*fixedPowerMidpointConstant M*
        Real.exp (16*(2*((M:ℝ)+4)*S)^2+‖v‖^2/32))*
        sourceShiftMidpointShell t R M e a (‖v‖^2/4) (ξ+(1/2:ℝ) • v) := by
  dsimp only
  let L := shiftMajorantLiftExponent t M
  let T := 2*((M:ℝ)+4)
  let U := T*S
  let mid := ξ+(1/2:ℝ) • v
  let B := gradientLiftWeight R e
  let F := fun x : Ambient d => L*B x+((M:ℝ)+4)*boxLinearLoss a x
  let l := fun x : Ambient d => ‖x‖^2-(d:ℝ)/2
  let Q := sourceShiftMajorant ((d:ℝ)/2) t R e M a
  have hL : 0≤L := shiftMajorantLiftExponent_nonneg _ _
  have hT : 0≤T := by dsimp only [T]; positivity
  have hSelected : (∑ j : Fin K,⟪v,coordinate (e j)⟫_ℝ^2)≤‖v‖^2 := by
    simp only [coordinate,EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,star_trivial]
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ = ∑ i ∈ Finset.univ.image e,(v i)^2 := by
        rw [Finset.sum_image (fun _ _ _ _ h => he h)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hK₀ : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hB : L*(B ξ+B (ξ+v))≤2*L*B mid+‖v‖^2/64 := by
    dsimp only [B,mid]
    rw [gradientLiftWeight_midpoint,hR,show 4*((K:ℝ)/2)=2*(K:ℝ) by ring,mul_add]
    rw [show L*(2*gradientLiftWeight R e (ξ+(1/2:ℝ) • v))=
      2*L*gradientLiftWeight R e (ξ+(1/2:ℝ) • v) by ring]
    apply add_le_add_right
    calc
      _ ≤ L*(‖v‖^2/(2*(K:ℝ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSelected (by positivity)) hL
      _ = (L/(2*(K:ℝ)))*‖v‖^2 := by ring
      _ ≤ _ := by
        rw [show ‖v‖^2/64=(1/64:ℝ)*‖v‖^2 by ring]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply (div_le_iff₀ (show 0<2*(K:ℝ) by positivity)).mpr
        exact (show 32*L≤(K:ℝ) from hscale) |> fun h => by linarith only [h]
  have hcoord (i : Fin d) : |ξ i|+|(ξ+v) i|≤2*|mid i|+‖v‖ := by
    have h₁ : ξ i=mid i-v i/2 := by
      simp only [mid,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
    have h₂ : (ξ+v) i=mid i+v i/2 := by
      simp only [mid,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
    have ha₁ : |ξ i|≤|mid i|+|v i|/2 := by
      rw [h₁,sub_eq_add_neg]
      simpa only [abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] using abs_add_le (mid i) (-(v i/2))
    have ha₂ : |(ξ+v) i|≤|mid i|+|v i|/2 := by
      rw [h₂]
      simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] using abs_add_le (mid i) (v i/2)
    have hv : |v i|≤‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    linarith only [ha₁,ha₂,hv]
  have hlin : ((M:ℝ)+4)*(boxLinearLoss a ξ+boxLinearLoss a (ξ+v))≤
      2*((M:ℝ)+4)*boxLinearLoss a mid+U*‖v‖ := by
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hcoord i) (ha i)
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
      show ∀ i, a i*(2*|mid i|)=2*(a i*|mid i|) by intro; ring,← Finset.mul_sum] at hs
    have hsum' := mul_le_mul_of_nonneg_right hsum (norm_nonneg v)
    have hh := mul_le_mul_of_nonneg_left (hs.trans (add_le_add_right hsum' _)) hT
    dsimp only [boxLinearLoss,U,T] at hh ⊢
    linarith only [hh]
  have habs : U*‖v‖≤‖v‖^2/64+16*U^2 := by nlinarith only [sq_nonneg (‖v‖/8-4*U)]
  have hexp : F ξ+F (ξ+v)≤16*U^2+‖v‖^2/32+(2*L*B mid+2*((M:ℝ)+4)*boxLinearLoss a mid) := by
    dsimp only [F]
    nlinarith only [hB,hlin,habs]
  have hrad : (l ξ+l (ξ+v))/2=l mid+‖v‖^2/4 := by
    dsimp only [l,mid]
    linarith only [norm_sq_midpoint_shift ξ v]
  have hQ (x : Ambient d) : Q x ≤ shiftMajorantConstant t M*Real.exp (F x)*fixedPowerShell M (l x) :=
    sourceShiftMajorant_common_bound _ _ _ _ _ _ ha _
  have hC : 0 ≤ shiftMajorantConstant t M := shiftMajorantConstant_nonneg _ _
  calc
    _ ≤ (shiftMajorantConstant t M*Real.exp (F ξ)*fixedPowerShell M (l ξ))*
        (shiftMajorantConstant t M*Real.exp (F (ξ+v))*fixedPowerShell M (l (ξ+v))) :=
      mul_le_mul (hQ ξ) (hQ (ξ+v)) (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _)
        (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (fixedPowerShell_pos _ _).le)
    _ = shiftMajorantConstant t M^2*(Real.exp (F ξ+F (ξ+v))*
        (fixedPowerShell M (l ξ)*fixedPowerShell M (l (ξ+v)))) := by
      rw [Real.exp_add (F ξ) (F (ξ+v))]
      ring
    _ ≤ shiftMajorantConstant t M^2*(Real.exp (16*U^2+‖v‖^2/32+(2*L*B mid+2*((M:ℝ)+4)*boxLinearLoss a mid))*
        (fixedPowerMidpointConstant M*fixedPowerShell (2*M) (l mid+‖v‖^2/4))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← hrad]
      exact mul_le_mul (Real.exp_le_exp.mpr hexp) (fixedPowerShell_midpoint _ _ _)
        (mul_nonneg (fixedPowerShell_pos _ _).le (fixedPowerShell_pos _ _).le) (Real.exp_pos _).le
    _ = _ := by
      rw [Real.exp_add (16*U^2+‖v‖^2/32) (2*L*B mid+2*((M:ℝ)+4)*boxLinearLoss a mid)]
      dsimp only [sourceShiftMidpointShell,U,T,L,B,l,mid]
      ring

theorem angular_sourceShiftMajorant_midpoint_product {d K : ℕ} (hK : 1≤K)
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2) (hscale : 32*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+2)≤d) (e : Fin K → Fin d) (he : Function.Injective e)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
    (v : Ambient d) :
    let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
    let F := fun ξ => Γ ξ*Γ (ξ+v)
    Integrable F (angularFrequencyMeasure d) ∧
      (∫ ξ,F ξ ∂angularFrequencyMeasure d)≤
        radialWeylDensity d*sourceShiftMidpointConstant t M S*Real.exp (-(3/32:ℝ)*‖v‖^2) := by
  dsimp only
  let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
  let F := fun ξ => Γ ξ*Γ (ξ+v)
  let G := sourceShiftMidpointShell t R M e a (‖v‖^2/4)
  let C := shiftMajorantConstant t M^2*fixedPowerMidpointConstant M*
    Real.exp (16*(2*((M:ℝ)+4)*S)^2+‖v‖^2/32)
  have hC : 0≤C := by dsimp only [C]; positivity [fixedPowerMidpointConstant_pos M]
  have hG := angular_sourceShiftMidpointShell_bound hK t R M hR hscale hd e he a ha S hS hsum
    (show 0≤‖v‖^2/4 by positivity)
  have hGi : Integrable G (angularFrequencyMeasure d) := hG.1
  have hGi' := (hGi.comp_add_right ((1/2:ℝ) • v)).const_mul C
  have hle (ξ) : F ξ≤C*G (ξ+(1/2:ℝ) • v) :=
    sourceShiftMajorant_midpoint_product hK t R M hR hscale e he a ha S hS hsum ξ v
  have hΓ₀ (ξ) : 0≤Γ ξ := sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _
  have hΓc : Continuous Γ := continuous_sourceShiftMajorant _ _ _ _ _ _ ha
  have hFi : Integrable F (angularFrequencyMeasure d) := by
    refine hGi'.mono' (hΓc.mul (hΓc.comp (continuous_id.add continuous_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    change ‖F ξ‖≤C*G (ξ+(1/2:ℝ) • v)
    rw [Real.norm_of_nonneg (mul_nonneg (hΓ₀ ξ) (hΓ₀ (ξ+v)))]
    exact hle ξ
  refine ⟨hFi,?_⟩
  have hh := integral_mono hFi hGi' hle
  rw [integral_const_mul,integral_add_right_eq_self] at hh
  apply (hh.trans (mul_le_mul_of_nonneg_left hG.2 hC)).trans_eq
  have he : Real.exp (16*(2*((M:ℝ)+4)*S)^2+‖v‖^2/32)*Real.exp (-(‖v‖^2/4)/2) =
      Real.exp (16*(2*((M:ℝ)+4)*S)^2)*Real.exp (-(3/32:ℝ)*‖v‖^2) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  dsimp only [C,sourceShiftMidpointConstant]
  linear_combination (shiftMajorantConstant t M^2*fixedPowerMidpointConstant M*
    radialWeylDensity d*sourceShiftMidpointShellConstant t M S)*he

end HighDimPolya

end
end

/-! ## Exact finite coordinate-frame averages

Cyclic coordinate permutations suffice for the projection second moment used
by the lift-mask remainder. The frame is an actual injected coordinate
frame, and the ambient Fourier-intensity measure is unchanged.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

def cyclicCoordinateFrame {d k : ℕ} [NeZero d]
    (e : Fin k → Fin d) (s : Fin d) : Fin k → Fin d :=
  fun i => s + e i

lemma cyclicCoordinateFrame_injective {d k : ℕ} [NeZero d]
    {e : Fin k → Fin d} (he : Function.Injective e) (s : Fin d) :
    Function.Injective (cyclicCoordinateFrame e s) := by
  intro i j hij
  exact he (add_left_cancel hij)

lemma cyclic_coordinate_sum {d : ℕ} [NeZero d]
    (a : Fin d) (f : Fin d → ℝ) :
    (∑ s : Fin d, f (s+a)) = ∑ j : Fin d, f j :=
  Fintype.sum_equiv (Equiv.addRight a) _ f (fun _ => rfl)

lemma cyclic_projection_sum {d k : ℕ} [NeZero d]
    (e : Fin k → Fin d) (v : Ambient d) :
    (∑ s : Fin d, ∑ i : Fin k, (v (cyclicCoordinateFrame e s i))^2) =
      (k:ℝ)*‖v‖^2 := by
  calc
    _ = ∑ i : Fin k, ∑ s : Fin d, (v (s+e i))^2 := by
      exact Finset.sum_comm
    _ = ∑ _i : Fin k, ∑ j : Fin d, (v j)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact cyclic_coordinate_sum (e i) (fun j => (v j)^2)
    _ = (k:ℝ)*‖v‖^2 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        EuclideanSpace.real_norm_sq_eq]

lemma cyclic_primary_lift_sum {n J K : ℕ} [NeZero (n+((J+1)+K))]
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (v : Ambient (n+((J+1)+K))) :
    (∑ s : Fin (n+((J+1)+K)),
      ‖(primarySupportFrame (cyclicCoordinateFrame e s)
        (cyclicCoordinateFrame_injective he s) v).1.1‖^2) =
      (K:ℝ)*‖v‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,primarySupportFrame_lift_coordinate]
  simpa only [EuclideanSpace.real_norm_sq_eq,cyclicCoordinateFrame] using
    cyclic_projection_sum (k := K) (fun i => e (Fin.natAdd (J+1) i)) v

lemma gaussian_radius_le_heat_loss {r : ℝ} (hr : 0≤r) :
    r*Real.exp (-r/16) ≤ 80*(1-Real.exp (-r/4)) := by
  have he : Real.exp (-r/16)≤1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hlarge : r*Real.exp (-r/16)≤16 := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r/16))
      (Real.exp_pos (-r/16)).le
    have hx : Real.exp (r/16)*Real.exp (-r/16)=1 := by
      rw [← Real.exp_add,show r/16+-r/16=0 by ring,Real.exp_zero]
    rw [hx] at hh
    nlinarith only [hh,(Real.exp_pos (-r/16)).le]
  have hm : r*Real.exp (-r/16)≤16*min 1 r := by
    by_cases h : r≤1
    · rw [min_eq_right h]
      have hh := mul_le_mul_of_nonneg_left he hr
      nlinarith only [hh,hr]
    · rw [min_eq_left (le_of_not_ge h)]
      simpa using hlarge
  have hl := mul_le_mul_of_nonneg_left (min_one_le_gaussianLoss hr)
    (by norm_num : (0:ℝ)≤16)
  exact hm.trans (by convert hl using 1; ring)

end HighDimPolya

end
end

/-! ## Gaussian lift cost under finite frame averaging

The cost is integrable for every actual finite-volume domain. Its finite
coordinate-frame sum and its heat-loss bound are proved before selecting
a frame. No angular symmetry of the domain is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

def primaryGaussianProjection {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (v : Ambient (n+((J+1)+K))) : ℝ :=
  ‖(primarySupportFrame e he v).1.1‖^2*Real.exp (-‖v‖^2/16)

lemma primaryGaussianProjection_nonneg {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (v : Ambient (n+((J+1)+K))) : 0≤primaryGaussianProjection e he v := by
  unfold primaryGaussianProjection
  positivity

lemma primaryGaussianProjection_le_radius {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (v : Ambient (n+((J+1)+K))) :
    primaryGaussianProjection e he v≤‖v‖^2*Real.exp (-‖v‖^2/16) := by
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hh := primarySupportFrame_norm_sq e he v
  nlinarith only [hh,sq_nonneg ‖(primarySupportFrame e he v).1.2‖,
    sq_nonneg ‖(primarySupportFrame e he v).2‖]

lemma primaryGaussianProjection_integrable {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    Integrable (primaryGaussianProjection e he) (fourierIntensityMeasure Ω) := by
  let := fourierIntensityMeasure_isProbability hs hp hf
  apply Integrable.of_bound (by unfold primaryGaussianProjection; fun_prop) 80
  exact Filter.Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (primaryGaussianProjection_nonneg e he v)]
    have hh := (primaryGaussianProjection_le_radius e he v).trans
      (gaussian_radius_le_heat_loss (sq_nonneg ‖v‖))
    nlinarith only [hh,(Real.exp_pos (-‖v‖^2/4)).le]

lemma gaussianRadius_integrable {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    Integrable (fun v : Ambient d => ‖v‖^2*Real.exp (-‖v‖^2/16))
      (fourierIntensityMeasure Ω) := by
  let := fourierIntensityMeasure_isProbability hs hp hf
  apply Integrable.of_bound (by fun_prop) 80
  exact Filter.Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (by positivity : 0≤‖v‖^2*Real.exp (-‖v‖^2/16))]
    have hh := gaussian_radius_le_heat_loss (sq_nonneg ‖v‖)
    nlinarith only [hh,(Real.exp_pos (-‖v‖^2/4)).le]

lemma gaussianRadius_integral_le_heatDeficit {d : ℕ} (hd : 0<d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω)
    (hf : volume Ω<⊤) :
    (∫ v,‖v‖^2*Real.exp (-‖v‖^2/16) ∂fourierIntensityMeasure Ω)≤
      80*heatDeficit Ω ((d:ℝ)/2) := by
  let := fourierIntensityMeasure_isProbability hs hp hf
  have hi : Integrable (fun v : Ambient d => 1-Real.exp (-‖v‖^2/4))
      (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    exact Filter.Eventually.of_forall fun v => by
      have he := Real.exp_le_one_iff.mpr (show -‖v‖^2/4≤0 by nlinarith)
      rw [Real.norm_of_nonneg (by linarith : 0≤1-Real.exp (-‖v‖^2/4))]
      linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  rw [heatDeficit_at_half_dimension hd hs hp hf,← integral_const_mul]
  exact integral_mono (gaussianRadius_integrable hs hp hf) (hi.const_mul 80)
    (fun v => gaussian_radius_le_heat_loss (sq_nonneg ‖v‖))

lemma cyclic_primaryGaussianProjection_sum {n J K : ℕ}
    [NeZero (n+((J+1)+K))]
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (v : Ambient (n+((J+1)+K))) :
    (∑ s : Fin (n+((J+1)+K)),primaryGaussianProjection
      (cyclicCoordinateFrame e s) (cyclicCoordinateFrame_injective he s) v) =
      (K:ℝ)*(‖v‖^2*Real.exp (-‖v‖^2/16)) := by
  simp only [primaryGaussianProjection,← Finset.sum_mul]
  rw [cyclic_primary_lift_sum e he v]
  ring

lemma cyclic_primaryGaussianProjection_integral_sum {n J K : ℕ}
    [NeZero (n+((J+1)+K))]
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    (∑ s : Fin (n+((J+1)+K)),∫ v,primaryGaussianProjection
      (cyclicCoordinateFrame e s) (cyclicCoordinateFrame_injective he s) v
        ∂fourierIntensityMeasure Ω) =
      (K:ℝ)*(∫ v,‖v‖^2*Real.exp (-‖v‖^2/16) ∂fourierIntensityMeasure Ω) := by
  rw [← integral_finsetSum _ (fun s _ =>
    primaryGaussianProjection_integrable _ (cyclicCoordinateFrame_injective he s) hs hp hf)]
  calc
    _ = ∫ v,(K:ℝ)*(‖v‖^2*Real.exp (-‖v‖^2/16)) ∂fourierIntensityMeasure Ω :=
      integral_congr_ae (Filter.Eventually.of_forall
        (cyclic_primaryGaussianProjection_sum e he))
    _ = _ := integral_const_mul _ _

/-- A real coordinate frame with the Gaussian projection remainder
at most `80 K alpha / d`, for the given actual domain. -/
theorem exists_cyclic_primaryGaussianProjection_le {n J K : ℕ}
    [NeZero (n+((J+1)+K))]
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    ∃ s : Fin (n+((J+1)+K)),
      (∫ v,primaryGaussianProjection (cyclicCoordinateFrame e s)
        (cyclicCoordinateFrame_injective he s) v ∂fourierIntensityMeasure Ω)≤
      80*(K:ℝ)/(n+((J+1)+K):ℕ)*
        heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2) := by
  have hd : 0<n+((J+1)+K) := by omega
  have hdR : (0:ℝ)<(n+((J+1)+K):ℕ) := by exact_mod_cast hd
  have hh := mul_le_mul_of_nonneg_left
    (gaussianRadius_integral_le_heatDeficit hd hs hp hf) (Nat.cast_nonneg K : (0:ℝ)≤K)
  rw [← cyclic_primaryGaussianProjection_integral_sum e he hs hp hf] at hh
  have hsum : (∑ s : Fin (n+((J+1)+K)),∫ v,primaryGaussianProjection
      (cyclicCoordinateFrame e s) (cyclicCoordinateFrame_injective he s) v
        ∂fourierIntensityMeasure Ω)≤
      ∑ _s : Fin (n+((J+1)+K)),80*(K:ℝ)/(n+((J+1)+K):ℕ)*
        heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2) := by
    convert hh using 1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  obtain ⟨s,_,hh⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n+((J+1)+K)))).Nonempty) hsum
  exact ⟨s,hh⟩

end HighDimPolya

end
end

/-! ## Directional first moments on the same finite coordinate frames

The vector field is integrated before frame selection. The weighted
directional cost uses actual coordinate components of that vector field.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

lemma coordinate_abs_sum_le {d : ℕ} (v : Ambient d) :
    (∑ i : Fin d,|v i|)≤Real.sqrt (d:ℝ)*‖v‖ := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1:ℝ)) (fun i => |v i|)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,sq_abs,← EuclideanSpace.real_norm_sq_eq] at hh
  have hs := Real.sq_sqrt (Nat.cast_nonneg d : (0:ℝ)≤d)
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,hs]
  exact hh

lemma integrable_coordinate_abs {α : Type*} [MeasurableSpace α] {d : ℕ}
    {μ : Measure α} {F : α → Ambient d} (hF : Integrable F μ) (i : Fin d) :
    Integrable (fun x => |F x i|) μ := by
  let P : Ambient d →L[ℝ] ℝ := EuclideanSpace.proj i
  simpa only [P,Real.norm_eq_abs,EuclideanSpace.coe_proj] using
    (P.integrable_comp hF).norm

lemma integral_coordinate_abs_sum_le {α : Type*} [MeasurableSpace α] {d : ℕ}
    {μ : Measure α} {F : α → Ambient d} (hF : Integrable F μ) :
    (∑ i : Fin d,∫ x,|F x i| ∂μ)≤
      Real.sqrt (d:ℝ)*(∫ x,‖F x‖ ∂μ) := by
  rw [← integral_finsetSum _ (fun i _ => integrable_coordinate_abs hF i),
    ← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ (fun i _ =>
    integrable_coordinate_abs hF i)) (hF.norm.const_mul _)
    (fun x => coordinate_abs_sum_le (F x))

def cyclicDirectionalCost {α : Type*} [MeasurableSpace α] {d : ℕ} [NeZero d]
    (μ : Measure α) (F : α → Ambient d) (β : Fin d → ℝ) (s : Fin d) : ℝ :=
  ∑ i : Fin d,β i*(∫ x,|F x (s+i)| ∂μ)

lemma cyclicDirectionalCost_nonneg {α : Type*} [MeasurableSpace α] {d : ℕ} [NeZero d]
    (μ : Measure α) (F : α → Ambient d) {β : Fin d → ℝ}
    (hβ : ∀ i,0≤β i) (s : Fin d) : 0≤cyclicDirectionalCost μ F β s := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hβ i) (integral_nonneg (fun _ => abs_nonneg _))

lemma cyclicDirectionalCost_sum {α : Type*} [MeasurableSpace α] {d : ℕ} [NeZero d]
    (μ : Measure α) (F : α → Ambient d) (β : Fin d → ℝ) :
    (∑ s : Fin d,cyclicDirectionalCost μ F β s) =
      (∑ i : Fin d,β i)*(∑ j : Fin d,∫ x,|F x j| ∂μ) := by
  unfold cyclicDirectionalCost
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum,cyclic_coordinate_sum i (fun j => ∫ x,|F x j| ∂μ)]

lemma cyclicDirectionalCost_sum_le {α : Type*} [MeasurableSpace α] {d : ℕ} [NeZero d]
    {μ : Measure α} {F : α → Ambient d} (hF : Integrable F μ)
    {β : Fin d → ℝ} (hβ : ∀ i,0≤β i) :
    (∑ s : Fin d,cyclicDirectionalCost μ F β s)≤
      (∑ i : Fin d,β i)*Real.sqrt (d:ℝ)*(∫ x,‖F x‖ ∂μ) := by
  rw [cyclicDirectionalCost_sum]
  have hW : 0≤∑ i : Fin d,β i := Finset.sum_nonneg (fun i _ => hβ i)
  have hh := mul_le_mul_of_nonneg_left (integral_coordinate_abs_sum_le hF)
    hW
  exact hh.trans_eq (by ring)

/-- The two costs are bounded on the same frame. `F` can be the
integrable Euclidean gradient of the smooth position multiplier. No
directional estimate is assumed; only vector-field integrability is used. -/
theorem exists_cyclic_joint_projection_directional_cost {n J K : ℕ}
    [NeZero (n+((J+1)+K))]
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → Ambient (n+((J+1)+K))} (hF : Integrable F μ)
    {β : Fin (n+((J+1)+K)) → ℝ} (hβ : ∀ i,0≤β i) :
    let d := n+((J+1)+K)
    let a := heatDeficit Ω ((d:ℝ)/2)
    let H := realVolume Ω*a
    let R := 80*(K:ℝ)+(∑ i,β i)*(∫ x,‖F x‖ ∂μ)/H
    ∃ s : Fin d,
      (∫ v,primaryGaussianProjection (cyclicCoordinateFrame e s)
        (cyclicCoordinateFrame_injective he s) v ∂fourierIntensityMeasure Ω)≤R*a/(d:ℝ) ∧
      cyclicDirectionalCost μ F β s≤R*H/Real.sqrt (d:ℝ) := by
  dsimp only
  let d := n+((J+1)+K)
  let a := heatDeficit Ω ((d:ℝ)/2)
  let H := realVolume Ω*a
  let A := fun s : Fin d => ∫ v,primaryGaussianProjection (cyclicCoordinateFrame e s)
    (cyclicCoordinateFrame_injective he s) v ∂fourierIntensityMeasure Ω
  let G := cyclicDirectionalCost μ F β
  let R := 80*(K:ℝ)+(∑ i,β i)*(∫ x,‖F x‖ ∂μ)/H
  have hd : 0<d := by dsimp [d]; omega
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have ha : 0<a := (heatDeficit_bounds hd hs hp hf (half_pos hdR)).1
  have hH : 0<H := mul_pos (realVolume_pos hp hf) ha
  have hsqrt : 0<Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr hdR
  have hsqrtSq : (Real.sqrt (d:ℝ))^2=(d:ℝ) := Real.sq_sqrt hdR.le
  have hA (s : Fin d) : 0≤A s :=
    integral_nonneg (primaryGaussianProjection_nonneg _ (cyclicCoordinateFrame_injective he s))
  have hG (s : Fin d) : 0≤G s := cyclicDirectionalCost_nonneg μ F hβ s
  have hsumA : (∑ s : Fin d,A s)≤80*(K:ℝ)*a := by
    dsimp [A]
    rw [cyclic_primaryGaussianProjection_integral_sum e he hs hp hf]
    have hh := mul_le_mul_of_nonneg_left
      (gaussianRadius_integral_le_heatDeficit hd hs hp hf) (Nat.cast_nonneg K : (0:ℝ)≤K)
    exact hh.trans_eq (by dsimp [a]; ring)
  have hsumG := cyclicDirectionalCost_sum_le hF hβ
  change (∑ s : Fin d,G s)≤(∑ i,β i)*Real.sqrt (d:ℝ)*(∫ x,‖F x‖ ∂μ) at hsumG
  have hsum : (∑ s : Fin d,((d:ℝ)*A s/a+Real.sqrt (d:ℝ)*G s/H))≤
      ∑ _s : Fin d,R := by
    rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div,
      ← Finset.mul_sum,← Finset.mul_sum]
    have h₁ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsumA hdR.le) ha.le
    have h₂ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsumG (Real.sqrt_nonneg (d:ℝ))) hH.le
    apply (add_le_add h₁ h₂).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [R]
    field_simp
    ring_nf
    rw [hsqrtSq]
  obtain ⟨s,_,hh⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty) hsum
  have h₁ : (d:ℝ)*A s/a≤R := by
    have hg : 0≤Real.sqrt (d:ℝ)*G s/H := div_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (hG s)) hH.le
    linarith only [hh,hg]
  have h₂ : Real.sqrt (d:ℝ)*G s/H≤R := by
    have ha' : 0≤(d:ℝ)*A s/a := div_nonneg (mul_nonneg hdR.le (hA s)) ha.le
    linarith only [hh,ha']
  refine ⟨s,?_,?_⟩
  · change A s≤R*a/(d:ℝ)
    apply (le_div_iff₀ hdR).mpr
    have ht := (div_le_iff₀ ha).mp h₁
    nlinarith only [ht]
  · change G s≤R*H/Real.sqrt (d:ℝ)
    apply (le_div_iff₀ hsqrt).mpr
    have ht := (div_le_iff₀ hH).mp h₂
    nlinarith only [ht]

end HighDimPolya

end
end

/-! ## Arbitrary fixed Gaussian rates and simultaneous coordinate costs

The projection is the squared norm on the selected coordinates.
The finite cyclic average suffices; no symmetry of the Fourier-intensity
measure or of the position vector field is imposed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

def gaussianRateLossConstant (a : ℝ) : ℝ := 5*(1+1/a)

lemma gaussianRateLossConstant_pos {a : ℝ} (ha : 0<a) :
    0<gaussianRateLossConstant a := by
  unfold gaussianRateLossConstant
  positivity

lemma gaussian_radius_rate_le_heat_loss {a r : ℝ} (ha : 0<a) (hr : 0≤r) :
    r*Real.exp (-a*r)≤gaussianRateLossConstant a*(1-Real.exp (-r/4)) := by
  have he : Real.exp (-a*r)≤1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hlarge : r*Real.exp (-a*r)≤1/a := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a*r))
      (Real.exp_pos (-a*r)).le
    have hx : Real.exp (a*r)*Real.exp (-a*r)=1 := by
      rw [← Real.exp_add,show a*r+-a*r=0 by ring,Real.exp_zero]
    rw [hx] at hh
    apply (le_div_iff₀ ha).mpr
    nlinarith only [hh,(Real.exp_pos (-a*r)).le]
  have hm : r*Real.exp (-a*r)≤(1+1/a)*min 1 r := by
    by_cases h : r≤1
    · rw [min_eq_right h]
      have hh := mul_le_mul_of_nonneg_left he hr
      have hq : 0≤1/a := by positivity
      nlinarith only [hh,mul_nonneg hq hr]
    · rw [min_eq_left (le_of_not_ge h),mul_one]
      linarith only [hlarge]
  have hl := mul_le_mul_of_nonneg_left (min_one_le_gaussianLoss hr)
    (show 0≤1+1/a by positivity)
  exact hm.trans (hl.trans_eq (by unfold gaussianRateLossConstant; ring))

def coordinateGaussianProjection {d k : ℕ} (a : ℝ) (e : Fin k → Fin d)
    (v : Ambient d) : ℝ :=
  (∑ i : Fin k,(v (e i))^2)*Real.exp (-a*‖v‖^2)

lemma coordinateGaussianProjection_nonneg {d k : ℕ} (a : ℝ)
    (e : Fin k → Fin d) (v : Ambient d) :
    0≤coordinateGaussianProjection a e v := by
  unfold coordinateGaussianProjection
  exact mul_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (Real.exp_pos _).le

lemma coordinateGaussianProjection_le_radius {d k : ℕ} (a : ℝ)
    (e : Fin k → Fin d) (he : Function.Injective e) (v : Ambient d) :
    coordinateGaussianProjection a e v≤‖v‖^2*Real.exp (-a*‖v‖^2) := by
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  simpa only [coordinate,EuclideanSpace.inner_single_right,one_mul,
    starRingEnd_apply,star_trivial] using coordinateSelection_sq_le e he v

lemma gaussianRadius_rate_integrable {d : ℕ} {a : ℝ} (ha : 0<a)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω)
    (hf : volume Ω<⊤) :
    Integrable (fun v : Ambient d => ‖v‖^2*Real.exp (-a*‖v‖^2))
      (fourierIntensityMeasure Ω) := by
  let := fourierIntensityMeasure_isProbability hs hp hf
  apply Integrable.of_bound (by fun_prop) (gaussianRateLossConstant a)
  exact Filter.Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (by positivity : 0≤‖v‖^2*Real.exp (-a*‖v‖^2))]
    have hh := gaussian_radius_rate_le_heat_loss ha (sq_nonneg ‖v‖)
    have hC := (gaussianRateLossConstant_pos ha).le
    nlinarith only [hh,mul_nonneg hC (Real.exp_pos (-‖v‖^2/4)).le]

lemma coordinateGaussianProjection_integrable {d k : ℕ} {a : ℝ} (ha : 0<a)
    (e : Fin k → Fin d) (he : Function.Injective e)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω)
    (hf : volume Ω<⊤) :
    Integrable (coordinateGaussianProjection a e) (fourierIntensityMeasure Ω) := by
  apply (gaussianRadius_rate_integrable ha hs hp hf).mono'
    (by unfold coordinateGaussianProjection; fun_prop)
  exact Filter.Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (coordinateGaussianProjection_nonneg a e v)]
    exact coordinateGaussianProjection_le_radius a e he v

lemma gaussianRadius_rate_integral_le_heatDeficit {d : ℕ} (hd : 0<d)
    {a : ℝ} (ha : 0<a) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    (∫ v,‖v‖^2*Real.exp (-a*‖v‖^2) ∂fourierIntensityMeasure Ω)≤
      gaussianRateLossConstant a*heatDeficit Ω ((d:ℝ)/2) := by
  let := fourierIntensityMeasure_isProbability hs hp hf
  have hi : Integrable (fun v : Ambient d => 1-Real.exp (-‖v‖^2/4))
      (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    exact Filter.Eventually.of_forall fun v => by
      have he := Real.exp_le_one_iff.mpr (show -‖v‖^2/4≤0 by nlinarith)
      rw [Real.norm_of_nonneg (by linarith : 0≤1-Real.exp (-‖v‖^2/4))]
      linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  rw [heatDeficit_at_half_dimension hd hs hp hf,← integral_const_mul]
  exact integral_mono (gaussianRadius_rate_integrable ha hs hp hf)
    (hi.const_mul _) (fun v => gaussian_radius_rate_le_heat_loss ha (sq_nonneg ‖v‖))

lemma cyclic_coordinateGaussianProjection_sum {d k : ℕ} [NeZero d]
    (a : ℝ) (e : Fin k → Fin d) (v : Ambient d) :
    (∑ s : Fin d,coordinateGaussianProjection a (cyclicCoordinateFrame e s) v)=
      (k:ℝ)*(‖v‖^2*Real.exp (-a*‖v‖^2)) := by
  simp only [coordinateGaussianProjection,← Finset.sum_mul]
  rw [cyclic_projection_sum e v]
  ring

lemma cyclic_coordinateGaussianProjection_integral_sum {d k : ℕ} [NeZero d]
    {a : ℝ} (ha : 0<a) (e : Fin k → Fin d) (he : Function.Injective e)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω)
    (hf : volume Ω<⊤) :
    (∑ s : Fin d,∫ v,coordinateGaussianProjection a (cyclicCoordinateFrame e s) v
      ∂fourierIntensityMeasure Ω)=
      (k:ℝ)*(∫ v,‖v‖^2*Real.exp (-a*‖v‖^2) ∂fourierIntensityMeasure Ω) := by
  rw [← integral_finsetSum _ (fun s _ => coordinateGaussianProjection_integrable
    ha _ (cyclicCoordinateFrame_injective he s) hs hp hf)]
  calc
    _ = ∫ v,(k:ℝ)*(‖v‖^2*Real.exp (-a*‖v‖^2)) ∂fourierIntensityMeasure Ω :=
      integral_congr_ae (Filter.Eventually.of_forall
        (cyclic_coordinateGaussianProjection_sum a e))
    _ = _ := integral_const_mul _ _

lemma primaryGaussianProjection_le_coordinateGaussianProjection {n J K : ℕ}
    {a : ℝ} (ha : a≤1/16)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (v : Ambient (n+((J+1)+K))) :
    primaryGaussianProjection e he v≤coordinateGaussianProjection a e v := by
  have hs : ‖(primarySupportFrame e he v).1.1‖^2≤
      ∑ i : Fin ((J+1)+K),(v (e i))^2 := by
    simp only [EuclideanSpace.real_norm_sq_eq,primarySupportFrame_lift_coordinate]
    rw [Fin.sum_univ_add]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have he : Real.exp (-‖v‖^2/16)≤Real.exp (-a*‖v‖^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v‖)]
  exact mul_le_mul hs he (Real.exp_pos _).le
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- A common frame for the finite projection and the weighted first moment
of the coordinates. The constants are uniform in the subsequent parameters. -/
theorem exists_cyclic_joint_gaussianRate_directional_cost {d k : ℕ} [NeZero d]
    {a : ℝ} (ha : 0<a) (e : Fin k → Fin d) (he : Function.Injective e)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω)
    (hf : volume Ω<⊤)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → Ambient d}
    (hF : Integrable F μ) {β : Fin d → ℝ} (hβ : ∀ i,0≤β i) :
    let loss := heatDeficit Ω ((d:ℝ)/2)
    let H := realVolume Ω*loss
    let R := gaussianRateLossConstant a*(k:ℝ)+(∑ i,β i)*(∫ x,‖F x‖ ∂μ)/H
    ∃ s : Fin d,
      (∫ v,coordinateGaussianProjection a (cyclicCoordinateFrame e s) v
        ∂fourierIntensityMeasure Ω)≤R*loss/(d:ℝ) ∧
      cyclicDirectionalCost μ F β s≤R*H/Real.sqrt (d:ℝ) := by
  dsimp only
  let loss := heatDeficit Ω ((d:ℝ)/2)
  let H := realVolume Ω*loss
  let A := fun s : Fin d => ∫ v,
    coordinateGaussianProjection a (cyclicCoordinateFrame e s) v ∂fourierIntensityMeasure Ω
  let G := cyclicDirectionalCost μ F β
  let R := gaussianRateLossConstant a*(k:ℝ)+(∑ i,β i)*(∫ x,‖F x‖ ∂μ)/H
  have hd : 0<d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hloss : 0<loss := (heatDeficit_bounds hd hs hp hf (half_pos hdR)).1
  have hH : 0<H := mul_pos (realVolume_pos hp hf) hloss
  have hsqrt : 0<Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr hdR
  have hsqrtSq : (Real.sqrt (d:ℝ))^2=(d:ℝ) := Real.sq_sqrt hdR.le
  have hA (s : Fin d) : 0≤A s :=
    integral_nonneg (coordinateGaussianProjection_nonneg a _)
  have hG (s : Fin d) : 0≤G s := cyclicDirectionalCost_nonneg μ F hβ s
  have hsumA : (∑ s : Fin d,A s)≤gaussianRateLossConstant a*(k:ℝ)*loss := by
    dsimp [A]
    rw [cyclic_coordinateGaussianProjection_integral_sum ha e he hs hp hf]
    exact (mul_le_mul_of_nonneg_left
      (gaussianRadius_rate_integral_le_heatDeficit hd ha hs hp hf)
      (Nat.cast_nonneg k : (0:ℝ)≤k)).trans_eq (by dsimp [loss]; ring)
  have hsumG := cyclicDirectionalCost_sum_le hF hβ
  change (∑ s : Fin d,G s)≤(∑ i,β i)*Real.sqrt (d:ℝ)*(∫ x,‖F x‖ ∂μ) at hsumG
  have hsum : (∑ s : Fin d,((d:ℝ)*A s/loss+Real.sqrt (d:ℝ)*G s/H))≤
      ∑ _s : Fin d,R := by
    rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div,
      ← Finset.mul_sum,← Finset.mul_sum]
    have h₁ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsumA hdR.le) hloss.le
    have h₂ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsumG (Real.sqrt_nonneg (d:ℝ))) hH.le
    apply (add_le_add h₁ h₂).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [R]
    field_simp
    ring_nf
    rw [hsqrtSq]
  obtain ⟨s,_,hh⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty) hsum
  have h₁ : (d:ℝ)*A s/loss≤R := by
    have hg : 0≤Real.sqrt (d:ℝ)*G s/H :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hG s)) hH.le
    linarith only [hh,hg]
  have h₂ : Real.sqrt (d:ℝ)*G s/H≤R := by
    have ha' : 0≤(d:ℝ)*A s/loss := div_nonneg (mul_nonneg hdR.le (hA s)) hloss.le
    linarith only [hh,ha']
  refine ⟨s,?_,?_⟩
  · change A s≤R*loss/(d:ℝ)
    apply (le_div_iff₀ hdR).mpr
    have ht := (div_le_iff₀ hloss).mp h₁
    nlinarith only [ht]
  · change G s≤R*H/Real.sqrt (d:ℝ)
    apply (le_div_iff₀ hsqrt).mpr
    have ht := (div_le_iff₀ hH).mp h₂
    nlinarith only [ht]

end HighDimPolya

end
end

/-! ## Shift Kernel Projection -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

theorem sourceShiftMajorant_weighted_kernel_probability_le {d K : ℕ} (hK : 1≤K)
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2) (hscale : 32*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+2)≤d) (e : Fin K → Fin d) (he : Function.Injective e)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
    {Ω : Set (Ambient d)} (hΩ : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (g : Ambient d → ℝ≥0∞) (hg : Measurable g) :
    let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
    let μ := angularFrequencyMeasure d
    (∫⁻ ξ,∫⁻ η,ENNReal.ofReal (Γ ξ*Γ η)*g (η-ξ)*
      ENNReal.ofReal (‖domainFourierIndicator Ω (ξ-η)‖^2) ∂μ ∂μ) ≤
      ENNReal.ofReal (radialWeylDensity d*sourceShiftMidpointConstant t M S)*volume Ω*
        (∫⁻ v,g v*ENNReal.ofReal (Real.exp (-(3/32:ℝ)*‖v‖^2)) ∂fourierIntensityMeasure Ω) := by
  dsimp only
  let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
  let μ := angularFrequencyMeasure d
  let q := fun v : Ambient d => ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)
  let C := radialWeylDensity d*sourceShiftMidpointConstant t M S
  let b := fun v : Ambient d => Real.exp (-(3/32:ℝ)*‖v‖^2)
  have hC : 0≤C := mul_nonneg (radialWeylDensity_pos (by nlinarith only [hK,hd])).le
    (sourceShiftMidpointConstant_nonneg _ _ _)
  have hΓ : Continuous Γ := continuous_sourceShiftMajorant _ _ _ _ _ _ ha
  have hq : Measurable q := ((domainFourierIndicator_continuous hΩ hf).norm.pow 2).measurable.ennreal_ofReal
  have hb : Measurable (fun v => ENNReal.ofReal (b v)) := (show Continuous b by dsimp only [b]; fun_prop).measurable.ennreal_ofReal
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hShift (ξ : Ambient d) :
      (∫⁻ η,ENNReal.ofReal (Γ ξ*Γ η)*g (η-ξ)*q (ξ-η) ∂μ) =
        ∫⁻ v,ENNReal.ofReal (Γ ξ*Γ (ξ+v))*(g v*q v) ∂μ := by
    rw [← lintegral_add_left_eq_self (μ := μ) _ ξ]
    apply lintegral_congr
    intro v
    dsimp only [q]
    rw [show ξ+v-ξ=v by abel,show ξ-(ξ+v)=-v by abel,domainFourierIndicator_norm_neg,mul_assoc]
  change (∫⁻ ξ,∫⁻ η,ENNReal.ofReal (Γ ξ*Γ η)*g (η-ξ)*q (ξ-η) ∂μ ∂μ) ≤ _
  simp_rw [hShift]
  rw [lintegral_lintegral_swap]
  · calc
      _ ≤ ∫⁻ v,ENNReal.ofReal (C*b v)*(g v*q v) ∂μ := by
        apply lintegral_mono
        intro v
        change (∫⁻ x,ENNReal.ofReal (Γ x*Γ (x+v))*(g v*q v) ∂μ) ≤ ENNReal.ofReal (C*b v)*(g v*q v)
        have hc : Measurable (fun x => ENNReal.ofReal (Γ x*Γ (x+v))) :=
          (hΓ.mul (hΓ.comp (continuous_id.add continuous_const))).measurable.ennreal_ofReal
        rw [lintegral_mul_const _ hc]
        have hh := angular_sourceShiftMajorant_midpoint_product hK t R M hR hscale hd e he a ha S hS hsum v
        have heq : (∫⁻ x,ENNReal.ofReal (Γ x*Γ (x+v)) ∂μ) =
            ENNReal.ofReal (∫ x,Γ x*Γ (x+v) ∂μ) := by
          apply (ofReal_integral_eq_lintegral_ofReal hh.1 _).symm
          exact Filter.Eventually.of_forall fun x =>
            mul_nonneg (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _)
              (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _)
        rw [heq]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hh.2) le_rfl
      _ = _ := by
        change _ = ENNReal.ofReal C*volume Ω*
          (∫⁻ v,g v*ENNReal.ofReal (b v) ∂fourierIntensityMeasure Ω)
        have hDens := lintegral_fourierIntensityMeasure hΩ hp hf _ (hg.mul hb)
        change volume Ω*(∫⁻ v,g v*ENNReal.ofReal (b v) ∂fourierIntensityMeasure Ω)=
          ∫⁻ v,q v*(g v*ENNReal.ofReal (b v)) ∂μ at hDens
        rw [mul_assoc,hDens,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_congr
        intro v
        rw [ENNReal.ofReal_mul hC]
        ac_rfl
  · exact ((((hΓ.measurable.comp measurable_fst).mul
      (hΓ.measurable.comp (measurable_fst.add measurable_snd))).ennreal_ofReal).mul
      ((hg.mul hq).comp measurable_snd)).aemeasurable

theorem sourceShiftMajorant_projected_kernel_probability_le {d K k : ℕ} (hK : 1≤K)
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2) (hscale : 32*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+2)≤d) (e : Fin K → Fin d) (he : Function.Injective e)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
    {Ω : Set (Ambient d)} (hΩ : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (proj : Fin k → Fin d) :
    let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
    let μ := angularFrequencyMeasure d
    (∫⁻ ξ,∫⁻ η,ENNReal.ofReal (Γ ξ*Γ η)*ENNReal.ofReal (∑ i,(η-ξ) (proj i)^2)*
      ENNReal.ofReal (‖domainFourierIndicator Ω (ξ-η)‖^2) ∂μ ∂μ) ≤
      ENNReal.ofReal (radialWeylDensity d*sourceShiftMidpointConstant t M S)*volume Ω*
        (∫⁻ v,ENNReal.ofReal (coordinateGaussianProjection (3/32) proj v) ∂fourierIntensityMeasure Ω) := by
  have hg : Measurable (fun v : Ambient d => ENNReal.ofReal (∑ i,(v (proj i))^2)) := by
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_sum _ (fun i _ => ((PiLp.continuous_apply 2 _ (proj i)).pow 2).measurable)
  have hh := sourceShiftMajorant_weighted_kernel_probability_le hK t R M hR hscale hd e he a ha S hS hsum
    hΩ hp hf _ hg
  simpa only [coordinateGaussianProjection,ENNReal.ofReal_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] using hh

theorem sourceShiftMajorant_projected_kernel_le {d K k : ℕ} (hK : 1≤K)
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2) (hscale : 32*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+2)≤d) (e : Fin K → Fin d) (he : Function.Injective e)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
    {Ω : Set (Ambient d)} (hΩ : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (proj : Fin k → Fin d) (hproj : Function.Injective proj) :
    let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
    let μ := angularFrequencyMeasure d
    (∫⁻ ξ,∫⁻ η,ENNReal.ofReal (Γ ξ*Γ η)*ENNReal.ofReal (∑ i,(η-ξ) (proj i)^2)*
      ENNReal.ofReal (‖domainFourierIndicator Ω (ξ-η)‖^2) ∂μ ∂μ) ≤
      ENNReal.ofReal (radialWeylDensity d*sourceShiftMidpointConstant t M S*realVolume Ω*
        (∫ v,coordinateGaussianProjection (3/32) proj v ∂fourierIntensityMeasure Ω)) := by
  have h := sourceShiftMajorant_projected_kernel_probability_le hK t R M hR hscale hd e he a ha S hS hsum
    hΩ hp hf proj
  dsimp only at h ⊢
  have hi := coordinateGaussianProjection_integrable (by norm_num : (0:ℝ)<3/32) proj hproj hΩ hp hf
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (coordinateGaussianProjection_nonneg (3/32) proj))] at h
  have hv : ENNReal.ofReal (realVolume Ω)=volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  have hC : 0≤radialWeylDensity d*sourceShiftMidpointConstant t M S :=
    mul_nonneg (radialWeylDensity_pos (by nlinarith only [hK,hd])).le (sourceShiftMidpointConstant_nonneg _ _ _)
  have hV : 0≤realVolume Ω := ENNReal.toReal_nonneg
  exact h.trans_eq (by rw [← hv,← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_mul (mul_nonneg hC hV)])

end HighDimPolya

end
end

/-! ## Shift Signed Kernel Bound -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

theorem sourceShift_domainSignedKernel_sq_integral_of_rowDistance {d K k : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (P : FlatPartitionSystem d ι) (i j : ι) (hK : 1≤K)
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2) (hscale : 32*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+2)≤d) (e : Fin K → Fin d) (he : Function.Injective e)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
    {Ω : Set (Ambient d)} (hΩ : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (proj : Fin k → Fin d) (hproj : Function.Injective proj) (B : ℝ) (hB : 0≤B)
    (hrow : ∀ ξ η,P.rowDistanceSq j ξ η≤B*(∑ l,(η-ξ) (proj l)^2)) :
    let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
    let μ := angularFrequencyMeasure d
    (∫⁻ ξ,∫⁻ η,ENNReal.ofReal (‖P.domainSignedKernel Ω (fun x => Real.sqrt (Γ x)) R e i j ξ η‖^2) ∂μ ∂μ) ≤
      ENNReal.ofReal (B*(radialWeylDensity d*sourceShiftMidpointConstant t M S*realVolume Ω*
        (∫ v,coordinateGaussianProjection (3/32) proj v ∂fourierIntensityMeasure Ω))) := by
  dsimp only
  let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
  let μ := angularFrequencyMeasure d
  let W := fun ξ η : Ambient d => ENNReal.ofReal (Γ ξ*Γ η)*ENNReal.ofReal (∑ l,(η-ξ) (proj l)^2)*
    ENNReal.ofReal (‖domainFourierIndicator Ω (ξ-η)‖^2)
  have hK₀ : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hR₀ : R≠0 := by
    intro hz
    rw [hz,zero_pow (by norm_num : (2:ℕ)≠0)] at hR
    linarith only [hR,hK₀]
  have hΓ (x : Ambient d) : 0≤Γ x := sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _
  have hdom (ξ η : Ambient d) :
      ENNReal.ofReal (‖P.domainSignedKernel Ω (fun x => Real.sqrt (Γ x)) R e i j ξ η‖^2) ≤ ENNReal.ofReal B*W ξ η := by
    have hh := P.domainSignedKernel_sq_le Ω (fun x => Real.sqrt (Γ x)) R hR₀ e i j ξ η
    simp only [Real.sq_sqrt (hΓ ξ),Real.sq_sqrt (hΓ η)] at hh
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hrow ξ η) (mul_nonneg (hΓ ξ) (hΓ η)))
      (sq_nonneg ‖domainFourierIndicator Ω (ξ-η)‖)
    apply (ENNReal.ofReal_le_ofReal (hh.trans hb)).trans_eq
    rw [show Γ ξ*Γ η*(B*∑ l,(η-ξ) (proj l)^2)*‖domainFourierIndicator Ω (ξ-η)‖^2 =
      B*(Γ ξ*Γ η)*(∑ l,(η-ξ) (proj l)^2)*‖domainFourierIndicator Ω (ξ-η)‖^2 by ring]
    rw [ENNReal.ofReal_mul (by positivity [hΓ ξ,hΓ η] : 0≤B*(Γ ξ*Γ η)*(∑ l,(η-ξ) (proj l)^2)),
      ENNReal.ofReal_mul (mul_nonneg hB (mul_nonneg (hΓ ξ) (hΓ η))),ENNReal.ofReal_mul hB]
    simp only [W,mul_assoc]
  calc
    _ ≤ ∫⁻ ξ,∫⁻ η,ENNReal.ofReal B*W ξ η ∂μ ∂μ :=
      lintegral_mono fun ξ => lintegral_mono (hdom ξ)
    _ = ENNReal.ofReal B*(∫⁻ ξ,∫⁻ η,W ξ η ∂μ ∂μ) := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hB]
      exact mul_le_mul' le_rfl
        (sourceShiftMajorant_projected_kernel_le hK t R M hR hscale hd e he a ha S hS hsum hΩ hp hf proj hproj)

end HighDimPolya

end
end

/-! ## Primary Grafted Row Projection -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

def primaryPrefixProjection {d K J : ℕ} (coords : List (Fin d))
    (hJ : J+1 ≤ coords.length) (e : Fin K → Fin d) : Fin (J+1+K) → Fin d :=
  Fin.addCases (fun i : Fin (J+1) => coords.get (i.castLE hJ)) e

theorem primaryPrefixProjection_injective {d K J : ℕ} (coords : List (Fin d))
    (hnd : coords.Nodup) (hJ : J+1 ≤ coords.length) (e : Fin K → Fin d)
    (he : Function.Injective e) (hdisj : ∀ i ∈ coords.take (J+1),∀ k,e k ≠ i) :
    Function.Injective (primaryPrefixProjection coords hJ e) := by
  have hmem (i : Fin (J+1)) : coords.get (i.castLE hJ) ∈ coords.take (J+1) := by
    rw [List.mem_take_iff_getElem]
    exact ⟨i,lt_min i.isLt (i.castLE hJ).isLt,rfl⟩
  intro lhs rhs
  induction lhs using Fin.addCases with
  | left i =>
    induction rhs using Fin.addCases with
    | left j =>
      simp only [primaryPrefixProjection,Fin.addCases_left]
      intro hh
      exact congrArg (Fin.castAdd K) (Fin.castLE_injective hJ (hnd.injective_get hh))
    | right j =>
      simp only [primaryPrefixProjection,Fin.addCases_left,Fin.addCases_right]
      exact fun hh => (hdisj _ (hmem i) j hh.symm).elim
  | right i =>
    induction rhs using Fin.addCases with
    | left j =>
      simp only [primaryPrefixProjection,Fin.addCases_left,Fin.addCases_right]
      exact fun hh => (hdisj _ (hmem j) i hh).elim
    | right j =>
      simp only [primaryPrefixProjection,Fin.addCases_right]
      exact fun hh => congrArg (Fin.natAdd (J+1)) (he hh)

def primaryGraftedRowDistanceConstant {K : ℕ} (J : ℕ) (ρ : ℝ)
    (ss : List (SourceCellMask K)) : ℝ :=
  ((4*J+4+ss.length : ℕ) : ℝ) *
    (2*(flatAngleSlope (ρ/8))^2 + (ss.map SourceCellMask.angleSqConstant).sum)

theorem primaryGraftedRowDistanceConstant_nonneg {K : ℕ} (J : ℕ) (ρ : ℝ)
    (ss : List (SourceCellMask K)) :
    0 ≤ primaryGraftedRowDistanceConstant J ρ ss := by
  unfold primaryGraftedRowDistanceConstant
  have hS : 0 ≤ (ss.map SourceCellMask.angleSqConstant).sum := List.sum_nonneg (by
    intro value hv
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hv
    exact s.angleSqConstant_nonneg)
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) hS)

section
variable {d K : ℕ} (coords : List (Fin d)) (e : Fin K → Fin d)
  (count J : ℕ) (hJ : J+1 ≤ coords.length) (ρ : ℝ) (hρ : 0 < ρ) (ss : List (SourceCellMask K))

local notation "proj" => primaryPrefixProjection coords hJ e
local notation "U" => primaryCellRefinedTree (coords) count J ρ hρ e ss
local notation "row" => primaryCellOutputEquiv (coords) count J ρ hρ e ss
local notation "I" => PrimaryGraftedLeaf (coords) count J ρ hρ e ss

theorem primaryGrafted_selected_rowDistanceSq_le (j : I) (p : PrimaryGlobalLabel)
    (hj : primaryGlobalLeafCode (coords) count ρ hρ 0 j.1 = some p)
    (hp : p.1.1 ≤ J ∧ p.2.1 ≤ J) (ξ η : Ambient d) :
    (U).fromOne.program.evaluate.rowDistanceSq (row j) ξ η ≤
      primaryGraftedRowDistanceConstant J ρ ss * (∑ l,((η-ξ) (proj l))^2) := by
  let T := primaryGlobalFlatTree (coords) count ρ hρ
  let G := primaryCellGraft (coords) count J ρ hρ e ss
  let cuts := (T.bind G).leafCuts (T.bindLeaf G j.1 j.2)
  let P := ∑ l,((η-ξ) (proj l))^2
  let C := 2*(flatAngleSlope (ρ/8))^2+(ss.map SourceCellMask.angleSqConstant).sum
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : 0 ≤ (ss.map SourceCellMask.angleSqConstant).sum := List.sum_nonneg (by
    intro value hv
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hv
    exact s.angleSqConstant_nonneg)
  have hC : 0 ≤ C := add_nonneg (by positivity) hS
  have hselected : primaryCellRefinementSelected J
      (primaryGlobalLeafCode (coords) count ρ hρ 0 j.1) := by
    rw [hj]
    exact hp
  have hdepth : cuts.length ≤ 4*J+4+ss.length := by
    have hprim := primaryGlobalLeafCode_depth (coords) count ρ hρ 0 j.1
    rw [hj] at hprim
    change (T.leafCuts j.1).length+2*0 ≤ 2*p.1.1+2*p.2.1+4 at hprim
    have hchild : ∀ child : (G j.1).Leaf, ((G j.1).leafCuts child).length ≤ ss.length := by
      dsimp only [G,primaryCellGraft]
      rw [ite_eq_left hselected]
      exact SourceCellMask.cutTree_leafCuts_length_le e ss
    dsimp only [cuts]
    rw [T.bindLeaf_cuts,List.length_append]
    have := hchild j.2
    omega
  have hcut (a : FlatPathCut d) (ha : a ∈ cuts) :
      a.angleDistanceSq ξ η ≤ C*P := by
    dsimp only [cuts] at ha
    rw [T.bindLeaf_cuts,List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨l,hl,hcut⟩ := primaryGlobalLeaf_cut_provenance (coords) count ρ hρ 0 j.1 p hj a ha
      let i : Fin (J+1) := ⟨l,by omega⟩
      have hcoord : (coords).get l = proj (Fin.castAdd K i) := by
        simpa only [primaryPrefixProjection,Fin.addCases_left] using
          (show (coords).get l = (coords).get (i.castLE hJ) from rfl)
      have hsingle : ((η-ξ) (proj (Fin.castAdd K i)))^2 ≤ P :=
        Finset.single_le_sum (fun l _ => sq_nonneg ((η-ξ) (proj l))) (Finset.mem_univ _)
      have h := primaryCutOn_angleDistanceSq_le hcut ξ η
      rw [hcoord] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hsingle (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS) hP))
    · have hmask : ∀ child : (G j.1).Leaf, a ∈ (G j.1).leafCuts child →
          ∃ s ∈ ss, ∃ high, a=s.split.pathCut e high := by
        dsimp only [G,primaryCellGraft]
        rw [ite_eq_left hselected]
        exact fun child hm => SourceCellMask.cutTree_leafCuts_mask e ss child a hm
      obtain ⟨s,hs,high,rfl⟩ := hmask j.2 ha
      have heP : (∑ l,((η-ξ) (e l))^2) ≤ P := by
        dsimp only [P]
        rw [Fin.sum_univ_add]
        simp only [primaryPrefixProjection,Fin.addCases_right]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hS' : s.angleSqConstant ≤ (ss.map SourceCellMask.angleSqConstant).sum :=
        List.single_le_sum (fun value hv => by
          obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
          exact u.angleSqConstant_nonneg) _ (List.mem_map.mpr ⟨s,hs,rfl⟩)
      exact (s.pathCut_angleDistanceSq_le e high ξ η).trans
        ((mul_le_mul_of_nonneg_left heP s.angleSqConstant_nonneg).trans
          (mul_le_mul_of_nonneg_right (hS'.trans (le_add_of_nonneg_left (by positivity))) hP))
  change (T.bind G).fromOne.program.evaluate.rowDistanceSq
    ((T.bind G).fromOne.leaves (T.bindLeaf G j.1 j.2)) ξ η ≤ _
  refine ((T.bind G).fromOne_leaf_rowDistanceSq_le (T.bindLeaf G j.1 j.2) ξ η).trans ?_
  change (cuts.map fun a => a.angleDistanceSq ξ η).sum ≤ _
  have hb := List.sum_le_length_nsmul (cuts.map fun a => a.angleDistanceSq ξ η) (C*P) (by
    intro value hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact hcut a ha)
  rw [List.length_map,nsmul_eq_mul] at hb
  refine hb.trans ?_
  change (cuts.length:ℝ)*(C*P) ≤ ((4*J+4+ss.length:ℕ):ℝ)*C*P
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdepth) (mul_nonneg hC hP)

end
end HighDimPolya

end
end
