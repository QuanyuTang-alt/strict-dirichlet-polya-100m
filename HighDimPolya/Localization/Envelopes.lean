/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Replacement
import Mathlib.Tactic

/-! # Support bounds and holomorphic profiles -/

/-! ## Fixed powers in the retained radial shell

The polynomial degree is arbitrary but fixed. The Gaussian bound is
used only for integrability. The sharp bound retains the genuine
full-dimensional Weyl density.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real
set_option backward.isDefEq.respectTransparency false

def fixedPowerShell (M : ℕ) (s : ℝ) : ℝ :=
  (1+|s|)^M*Real.exp (-4*max s 0)

def fixedPowerShellConstant (M : ℕ) : ℝ :=
  (4*((M:ℝ)+1))^M

lemma fixedPowerShellConstant_pos (M : ℕ) : 0 < fixedPowerShellConstant M := by
  unfold fixedPowerShellConstant
  positivity

lemma fixedPowerShell_pos (M : ℕ) (s : ℝ) : 0 < fixedPowerShell M s := by
  unfold fixedPowerShell
  positivity

lemma continuous_fixedPowerShell (M : ℕ) : Continuous (fixedPowerShell M) := by
  unfold fixedPowerShell
  fun_prop

lemma fixedPowerShell_polynomial (M : ℕ) (s : ℝ) :
    (1+|s|)^M ≤ fixedPowerShellConstant M*Real.exp (|s|/4) := by
  let a : ℝ := 4*((M:ℝ)+1)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : 1 ≤ a := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hb : 1+|s| ≤ a*Real.exp (|s|/a) := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (|s|/a)) ha.le
    have he : a*(|s|/a+1)=|s|+a := by field_simp
    rw [he] at hh
    linarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|s|) hb M
  rw [mul_pow,← Real.exp_natCast_mul] at hp
  have hex : (M:ℝ)*(|s|/a) ≤ |s|/4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ ha).mpr
    dsimp [a]
    nlinarith [abs_nonneg s]
  exact hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex)
    (by dsimp [a]; positivity))

lemma fixedPowerShell_gaussian (M : ℕ) (s : ℝ) :
    fixedPowerShell M s ≤ fixedPowerShellConstant M*Real.exp (-s/4) := by
  have hh := mul_le_mul_of_nonneg_right (fixedPowerShell_polynomial M s)
    (Real.exp_pos (-4*max s 0)).le
  unfold fixedPowerShell
  apply hh.trans
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (fixedPowerShellConstant_pos M).le
  rcases le_total s 0 with hs | hs
  · rw [abs_of_nonpos hs,max_eq_right hs]
    linarith
  · rw [abs_of_nonneg hs,max_eq_left hs]
    linarith

def fixedPowerShellMass (M : ℕ) : ℝ :=
  (fixedPowerShellConstant M/64)*retainedShellMass

lemma fixedPowerShellMass_nonneg (M : ℕ) : 0 ≤ fixedPowerShellMass M := by
  unfold fixedPowerShellMass
  exact mul_nonneg (div_nonneg (fixedPowerShellConstant_pos M).le (by norm_num))
    retainedShellMass_nonneg

lemma exp_fixedPowerShell_envelope (M : ℕ) {ρ : ℝ}
    (hlo : 1/2 ≤ ρ) (hhi : ρ ≤ 3/2) (s : ℝ) :
    Real.exp (ρ*s)*fixedPowerShell M s ≤
      (fixedPowerShellConstant M/64)*retainedShellEnvelope s := by
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (fixedPowerShell_polynomial M s)
      (Real.exp_pos (-4*max s 0)).le) (Real.exp_pos (ρ*s)).le
  unfold fixedPowerShell
  apply hh.trans
  have he : Real.exp (ρ*s)*(fixedPowerShellConstant M*Real.exp (|s|/4)*
      Real.exp (-4*max s 0)) =
      fixedPowerShellConstant M*Real.exp (ρ*s+|s|/4-4*max s 0) := by
    conv_rhs => rw [sub_eq_add_neg,Real.exp_add,Real.exp_add]
    ring_nf
  rw [he]
  unfold retainedShellEnvelope
  rcases le_total s 0 with hs | hs
  · rw [ite_eq_left hs,abs_of_nonpos hs,max_eq_right hs]
    have hx := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hs,hlo] :
        ρ*s+(-s)/4-4*0 ≤ s/4)) (fixedPowerShellConstant_pos M).le
    convert hx using 1; ring
  · by_cases hz : s=0
    · simp [hz]
    · have hs0 : 0<s := lt_of_le_of_ne hs (fun h => hz h.symm)
      rw [ite_eq_right (not_le.mpr hs0),abs_of_nonneg hs,max_eq_left hs]
      have hx := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith only [hs,hhi] :
          ρ*s+s/4-4*s ≤ -s)) (fixedPowerShellConstant_pos M).le
      convert hx using 1; ring

lemma retainedDensity_fixedPowerShell_le (M : ℕ) {p : ℝ} {K : ℕ}
    (h : (K:ℝ)/2+1 ≤ p) (hlo : 1/2 ≤ retainedRadialRate p K) (H u : ℝ) :
    retainedRadialDensity p K u*fixedPowerShell M (u-p+H) ≤
      (Real.exp (-retainedRadialRate p K*H)*(fixedPowerShellConstant M/64))*
        retainedShellEnvelope (u-p+H) := by
  have hd := (retainedRadialDensity_envelope h u).2
  have hs := exp_fixedPowerShell_envelope M hlo
    (le_trans (retainedRadialRate_bounds h).2.le (by norm_num)) (u-p+H)
  apply (mul_le_mul_of_nonneg_right hd (fixedPowerShell_pos M _).le).trans
  have he : Real.exp (retainedRadialRate p K*(u-p)) =
      Real.exp (-retainedRadialRate p K*H)*Real.exp (retainedRadialRate p K*(u-p+H)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq (by ring)

theorem retainedDensity_fixedPowerShell_integral (M : ℕ) {p : ℝ} {K : ℕ}
    (h : (K:ℝ)/2+1 ≤ p) (hlo : 1/2 ≤ retainedRadialRate p K) (H : ℝ) :
    Integrable (fun u => retainedRadialDensity p K u*fixedPowerShell M (u-p+H)) ∧
    (∫ u,retainedRadialDensity p K u*fixedPowerShell M (u-p+H)) ≤
      Real.exp (-retainedRadialRate p K*H)*fixedPowerShellMass M := by
  have hi : Integrable (fun u : ℝ => retainedShellEnvelope (u-p+H)) := by
    simpa only [sub_eq_add_neg,add_assoc] using
      integrable_retainedShellEnvelope.comp_add_right (-p+H)
  have hm := hi.const_mul (Real.exp (-retainedRadialRate p K*H)*(fixedPowerShellConstant M/64))
  have ha : Integrable (fun u => retainedRadialDensity p K u*fixedPowerShell M (u-p+H)) := by
    apply hm.mono' (((measurable_retainedRadialDensity p K).mul
      ((continuous_fixedPowerShell M).measurable.comp (by fun_prop))).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun u => by
      change ‖retainedRadialDensity p K u*fixedPowerShell M (u-p+H)‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (retainedRadialDensity_envelope h u).1
        (fixedPowerShell_pos M _).le)]
      exact retainedDensity_fixedPowerShell_le M h hlo H u
  refine ⟨ha,(integral_mono ha hm (retainedDensity_fixedPowerShell_le M h hlo H)).trans_eq ?_⟩
  rw [integral_const_mul]
  have he := integral_add_right_eq_self retainedShellEnvelope (-p+H) (μ := volume)
  simp only [sub_eq_add_neg,add_assoc] at he ⊢
  rw [he]
  unfold fixedPowerShellMass retainedShellMass
  ring

theorem integrable_angular_fixedPowerShell {n : ℕ} (M : ℕ) (p H : ℝ) :
    Integrable (fun y : Ambient n => fixedPowerShell M (‖y‖^2-p+H))
      (angularFrequencyMeasure n) := by
  have hi := (integrable_angular_gaussian (d := n) (by norm_num : (0:ℝ)<1/4)).const_mul
    (fixedPowerShellConstant M*Real.exp ((p-H)/4))
  apply hi.mono' ((continuous_fixedPowerShell M).comp (by fun_prop)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    change ‖fixedPowerShell M (‖y‖^2-p+H)‖ ≤ _
    rw [Real.norm_of_nonneg (fixedPowerShell_pos M _).le]
    convert fixedPowerShell_gaussian M (‖y‖^2-p+H) using 1
    rw [mul_assoc,← Real.exp_add]
    congr 1
    ring_nf

/-- Sharp full-dimensional radial normalization, for every fixed
polynomial degree and for odd as well as even dimensions. -/
theorem angular_fixedPowerShell_retained_bound {n K : ℕ} (hn : 0<n)
    (M : ℕ) (hlo : 1/2 ≤ retainedRadialRate (((n+K:ℕ):ℝ)/2) K) (H : ℝ) :
    (∫ y : Ambient n,fixedPowerShell M (‖y‖^2-((n+K:ℕ):ℝ)/2+H)
      ∂angularFrequencyMeasure n) ≤
      (radialWeylDensity (n+K)*(2*π)^K/Real.sqrt π^K)*
        (Real.exp (-retainedRadialRate (((n+K:ℕ):ℝ)/2) K*H)*fixedPowerShellMass M) := by
  have hp : 0<((n+K:ℕ):ℝ)/2 := by positivity
  have h : (K:ℝ)/2+1 ≤ ((n+K:ℕ):ℝ)/2 := by
    unfold retainedRadialRate at hlo
    have hh : ((K:ℝ)/2+1)/(((n+K:ℕ):ℝ)/2) ≤ 1 := by linarith
    exact (div_le_one hp).mp hh
  rw [angular_integral_retainedRadialDensity (K := K) hn
    (fun u => fixedPowerShell M (u-((n+K:ℕ):ℝ)/2+H))]
  exact mul_le_mul_of_nonneg_left (retainedDensity_fixedPowerShell_integral M h hlo H).2
    (by exact div_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
      (by positivity)) (by positivity))

end HighDimPolya

end
end

/-! ## Primary-support shell mass

The retained variables consist of bounded preceding coordinates, the
active band, and the lift coordinates. Their product chart keeps the
sum of squared Euclidean norms. The small box volume and active
Gaussian decay are derived, rather than supplied as mass estimates.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal
set_option backward.isDefEq.respectTransparency false

def euclideanBox {J : ℕ} (a b : Fin J → ℝ) : Set (Ambient J) :=
  WithLp.ofLp ⁻¹' Icc a b

lemma measurableSet_euclideanBox {J : ℕ} (a b : Fin J → ℝ) :
    MeasurableSet (euclideanBox a b) :=
  measurableSet_Icc.preimage (by fun_prop)

lemma volume_euclideanBox {J : ℕ} (a b : Fin J → ℝ) :
    volume (euclideanBox a b) = ∏ i,ENNReal.ofReal (b i-a i) := by
  rw [euclideanBox, (PiLp.volume_preserving_ofLp (Fin J)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]

lemma volume_euclideanBox_lt_top {J : ℕ} (a b : Fin J → ℝ) :
    volume (euclideanBox a b) < ⊤ := by
  rw [volume_euclideanBox]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

lemma euclideanBox_gaussian_mass {J : ℕ} (a b : Fin J → ℝ)
    {β h : ℝ} (hβ : 0 ≤ β)
    (hbound : ∀ u ∈ euclideanBox a b,h ≤ ‖u‖^2) :
    (∫ u in euclideanBox a b,Real.exp (-β*‖u‖^2)) ≤
      (volume (euclideanBox a b)).toReal*Real.exp (-β*h) := by
  let : IsFiniteMeasure (volume.restrict (euclideanBox a b)) :=
    ⟨by simpa using (volume_euclideanBox_lt_top a b)⟩
  have hi : IntegrableOn (fun u : Ambient J => Real.exp (-β*‖u‖^2))
      (euclideanBox a b) := by
    apply Integrable.of_bound (by fun_prop) (Real.exp (-β*h))
    filter_upwards [ae_restrict_mem (measurableSet_euclideanBox a b)] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by nlinarith only [hbound u hu,hβ])
  have hb := integral_mono_ae hi (integrable_const (Real.exp (-β*h)))
    (by
      filter_upwards [ae_restrict_mem (measurableSet_euclideanBox a b)] with u hu
      exact Real.exp_le_exp.mpr (by nlinarith only [hbound u hu,hβ]))
  simpa only [integral_const,smul_eq_mul,Measure.restrict_apply_univ,Measure.real] using hb

lemma euclideanBox_angular_gaussian_mass {J : ℕ} (a b : Fin J → ℝ)
    {β h : ℝ} (hβ : 0 ≤ β)
    (hbound : ∀ u ∈ euclideanBox a b,h ≤ ‖u‖^2) :
    (∫ u in euclideanBox a b,Real.exp (-β*‖u‖^2) ∂angularFrequencyMeasure J) ≤
      ((2*π)^J)⁻¹*(volume (euclideanBox a b)).toReal*Real.exp (-β*h) := by
  rw [angularFrequencyMeasure,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (euclideanBox_gaussian_mass a b hβ hbound)
    (by positivity : (0:ℝ) ≤ ((2*π)^J)⁻¹)).trans_eq (by ring)

set_option maxHeartbeats 1600000 in
/-- Iterated retained-coordinate shell integral. Only the
geometric box and a lower bound on its actual squared radius occur
as premises. All inner integrability and Gaussian mass are proved. -/
theorem primary_box_shell_mass {n J K : ℕ} (hn : 0 < n)
    (a b : Fin J → ℝ) (A h H : ℝ) (hA : 0 ≤ A)
    (hρ : 1/2 ≤ retainedRadialRate (((n+(J+K):ℕ):ℝ)/2) (J+K))
    (hβ : 0 < retainedRadialRate (((n+(J+K):ℕ):ℝ)/2) (J+K)-A)
    (hbound : ∀ u ∈ euclideanBox a b,h ≤ ‖u‖^2) :
    let p : ℝ := ((n+(J+K):ℕ):ℝ)/2
    let ρ := retainedRadialRate p (J+K)
    (∫ u in euclideanBox a b,∫ z : Ambient K,Real.exp (A*‖z‖^2)*
      (∫ y : Ambient n,midpointShell (‖y‖^2-p+‖u‖^2+‖z‖^2+H)
        ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure K ∂angularFrequencyMeasure J) ≤
      radialWeylDensity (n+(J+K))*retainedShellMass*
        ((volume (euclideanBox a b)).toReal/Real.sqrt π^J)*
          (ρ-A)^(-(K:ℝ)/2)*Real.exp (-ρ*(h+H)) := by
  dsimp only
  let p : ℝ := ((n+(J+K):ℕ):ℝ)/2
  let ρ := retainedRadialRate p (J+K)
  let β := ρ-A
  let C := radialWeylDensity (n+(J+K))*(2*π)^(J+K)/Real.sqrt π^(J+K)*
    retainedShellMass
  let F (u : Ambient J) (z : Ambient K) : ℝ :=
    Real.exp (A*‖z‖^2)*
      ∫ y : Ambient n,midpointShell (‖y‖^2-p+‖u‖^2+‖z‖^2+H)
        ∂angularFrequencyMeasure n
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (div_nonneg (mul_nonneg
      (radialWeylDensity_pos (by omega)).le (by positivity)) (by positivity))
        retainedShellMass_nonneg
  have hF0 (u : Ambient J) (z : Ambient K) : 0 ≤ F u z := by
    dsimp [F]
    exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (midpointShell_pos _).le)
  have hbF (u : Ambient J) (z : Ambient K) :
      F u z ≤ C*Real.exp (-ρ*(‖u‖^2+H))*Real.exp (-β*‖z‖^2) := by
    have hb := angular_midpointShell_retained_bound hn hρ (‖u‖^2+‖z‖^2+H)
    have hm := mul_le_mul_of_nonneg_left hb (Real.exp_pos (A*‖z‖^2)).le
    change F u z ≤ _
    convert hm using 1
    · dsimp [F]
      congr 2
      funext y
      congr 1
      dsimp [p]
      ring
    · let c := radialWeylDensity (n+(J+K))*(2*π)^(J+K)/Real.sqrt π^(J+K)
      change c*retainedShellMass*Real.exp (-ρ*(‖u‖^2+H))*
        Real.exp (-β*‖z‖^2) =
        Real.exp (A*‖z‖^2)*(c*(Real.exp (-ρ*(‖u‖^2+‖z‖^2+H))*retainedShellMass))
      calc
        _ = c*retainedShellMass*Real.exp ((-ρ*(‖u‖^2+H))+(-β*‖z‖^2)) := by
          rw [Real.exp_add]; ring
        _ = c*retainedShellMass*Real.exp (A*‖z‖^2+(-ρ*(‖u‖^2+‖z‖^2+H))) := by
          congr 1
          congr 1
          dsimp [β]
          ring
        _ = _ := by rw [Real.exp_add]; ring
  have hFi (u : Ambient J) : Integrable (F u) (angularFrequencyMeasure K) := by
    have hgi := (integrable_angular_gaussian (d := K) hβ).const_mul
      (C*Real.exp (-ρ*(‖u‖^2+H)))
    have hFsm : AEStronglyMeasurable (F u) (angularFrequencyMeasure K) := by
      have hsm : StronglyMeasurable (fun zy : Ambient K × Ambient n =>
        midpointShell (‖zy.2‖^2-p+‖u‖^2+‖zy.1‖^2+H)) :=
        (continuous_midpointShell.comp (by fun_prop)).stronglyMeasurable
      have hc : Continuous (fun z : Ambient K => Real.exp (A*‖z‖^2)) := by fun_prop
      exact (hc.stronglyMeasurable.mul
        (hsm.integral_prod_right' (ν := angularFrequencyMeasure n))).aestronglyMeasurable
    apply hgi.mono' hFsm
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hF0 u z)]
      exact hbF u z
  let T := (∫ z : Ambient K,Real.exp (-β*‖z‖^2) ∂angularFrequencyMeasure K)
  have hT : 0 ≤ T := integral_nonneg fun _ => (Real.exp_pos _).le
  have hbI (u : Ambient J) :
      (∫ z,F u z ∂angularFrequencyMeasure K) ≤
        C*T*Real.exp (-ρ*H)*Real.exp (-ρ*‖u‖^2) := by
    have hi := integral_mono (hFi u)
      ((integrable_angular_gaussian (d := K) hβ).const_mul
        (C*Real.exp (-ρ*(‖u‖^2+H)))) (hbF u)
    rw [integral_const_mul] at hi
    exact hi.trans_eq (by
      dsimp [T]
      rw [show -ρ*(‖u‖^2+H)=(-ρ*H)+(-ρ*‖u‖^2) by ring,Real.exp_add]
      ring)
  let : IsFiniteMeasure (volume.restrict (euclideanBox a b)) :=
    ⟨by simpa using (volume_euclideanBox_lt_top a b)⟩
  let : IsFiniteMeasure ((angularFrequencyMeasure J).restrict (euclideanBox a b)) := by
    rw [angularFrequencyMeasure,Measure.restrict_smul]
    refine ⟨?_⟩
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (measure_lt_top (volume.restrict (euclideanBox a b)) univ)
  have hρ0 : 0 < ρ := by change 0 < retainedRadialRate _ _; linarith
  have hgi : IntegrableOn (fun u : Ambient J =>
      C*T*Real.exp (-ρ*H)*Real.exp (-ρ*‖u‖^2)) (euclideanBox a b)
        (angularFrequencyMeasure J) := by
    apply Integrable.of_bound (by fun_prop) (C*T*Real.exp (-ρ*H))
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith only [hρ0.le,sq_nonneg ‖u‖]))
  have hsmI : StronglyMeasurable (fun u : Ambient J => ∫ z,F u z ∂angularFrequencyMeasure K) := by
    have hsm : StronglyMeasurable (fun uz : Ambient J × Ambient K => F uz.1 uz.2) := by
      have hsm' : StronglyMeasurable (fun q : (Ambient J × Ambient K) × Ambient n =>
          midpointShell (‖q.2‖^2-p+‖q.1.1‖^2+‖q.1.2‖^2+H)) :=
        (continuous_midpointShell.comp (by fun_prop)).stronglyMeasurable
      exact (by fun_prop : Continuous (fun q : Ambient J × Ambient K =>
          Real.exp (A*‖q.2‖^2))).stronglyMeasurable.mul
        (hsm'.integral_prod_right' (ν := angularFrequencyMeasure n))
    exact hsm.integral_prod_right' (ν := angularFrequencyMeasure K)
  have hIi : IntegrableOn (fun u : Ambient J => ∫ z,F u z ∂angularFrequencyMeasure K)
      (euclideanBox a b) (angularFrequencyMeasure J) := by
    apply hgi.mono' hsmI.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (integral_nonneg (hF0 u))]
      exact hbI u
  have hi := integral_mono hIi hgi hbI
  rw [integral_const_mul] at hi
  have hbbox := euclideanBox_angular_gaussian_mass a b hρ0.le hbound
  have hm := mul_le_mul_of_nonneg_left hbbox
    (mul_nonneg (mul_nonneg hC hT) (Real.exp_pos (-ρ*H)).le)
  change (∫ u in euclideanBox a b,∫ z,F u z ∂angularFrequencyMeasure K
    ∂angularFrequencyMeasure J) ≤ _
  apply hi.trans (hm.trans_eq ?_)
  dsimp [C,T,β,ρ,p]
  rw [angularFrequencyMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  rw [show -(retainedRadialRate (((n+(J+K):ℕ):ℝ)/2) (J+K))*(h+H) =
    (-retainedRadialRate (((n+(J+K):ℕ):ℝ)/2) (J+K)*H)+
      (-retainedRadialRate (((n+(J+K):ℕ):ℝ)/2) (J+K)*h) by ring,Real.exp_add]
  have he := normalized_retainedGaussian_integral K hβ
  rw [pow_add,pow_add]
  have hπ : (2*π:ℝ)^K ≠ 0 := by positivity
  have hπJ : (2*π:ℝ)^J ≠ 0 := by positivity
  have hsπ : Real.sqrt π^K ≠ 0 := by positivity
  have hsπJ : Real.sqrt π^J ≠ 0 := by positivity
  field_simp at he ⊢
  rw [he]

end HighDimPolya

end
end

/-! ## Primary band geometry supplies exponential shell-mass decay

Both signs and real shifts of the bounded preceding coordinates are
included. The active shift is at most 1/1000. All normalization
conditions follow from the displayed numerical dimension conditions.
This shell-envelope mass enters the weighted translation estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def primaryBandLower (J n : ℕ) (σ : ℝ) (r : Ambient (J+1)) (i : Fin (J+1)) : ℝ :=
  (if i.val=J then (if σ=1 then (n:ℝ)+1/40 else -(n:ℝ)-11/10) else -(1/10:ℝ))+r i

def primaryBandUpper (J n : ℕ) (σ : ℝ) (r : Ambient (J+1)) (i : Fin (J+1)) : ℝ :=
  (if i.val=J then (if σ=1 then (n:ℝ)+11/10 else -(n:ℝ)-1/40) else (1/10:ℝ))+r i

def primaryBandBox (J n : ℕ) (σ : ℝ) (r : Ambient (J+1)) : Set (Ambient (J+1)) :=
  euclideanBox (primaryBandLower J n σ r) (primaryBandUpper J n σ r)

lemma primaryBandBox_volume (J n : ℕ) (σ : ℝ) (r : Ambient (J+1)) :
    (volume (primaryBandBox J n σ r)).toReal = (1/5:ℝ)^J*(43/40:ℝ) := by
  rw [primaryBandBox,volume_euclideanBox,ENNReal.toReal_prod,Fin.prod_univ_castSucc]
  have hfirst (i : Fin J) :
      (ENNReal.ofReal (primaryBandUpper J n σ r i.castSucc-
        primaryBandLower J n σ r i.castSucc)).toReal=1/5 := by
    have hi : i.val≠J := by omega
    simp only [primaryBandUpper,primaryBandLower,Fin.val_castSucc,ite_eq_right hi]
    rw [show (1/10:ℝ)+r i.castSucc-(-(1/10:ℝ)+r i.castSucc)=1/5 by ring,
      ENNReal.toReal_ofReal (by norm_num)]
  have hlast :
      (ENNReal.ofReal (primaryBandUpper J n σ r (Fin.last J)-
        primaryBandLower J n σ r (Fin.last J))).toReal=43/40 := by
    have he : primaryBandUpper J n σ r (Fin.last J)-
        primaryBandLower J n σ r (Fin.last J)=(43/40:ℝ) := by
      by_cases hs : σ=1 <;> simp [primaryBandUpper,primaryBandLower,hs] <;> ring
    rw [he,ENNReal.toReal_ofReal (by norm_num)]
  simp only [hfirst,hlast,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma primaryBandBox_radius {J n : ℕ} {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1)) (hr : |r (Fin.last J)|≤1/1000)
    {u : Ambient (J+1)} (hu : u ∈ primaryBandBox J n σ r) :
    (n:ℝ)^2 ≤ ‖u‖^2 := by
  have hlo := hu.1 (Fin.last J)
  have hhi := hu.2 (Fin.last J)
  change primaryBandLower J n σ r (Fin.last J) ≤ u (Fin.last J) at hlo
  change u (Fin.last J) ≤ primaryBandUpper J n σ r (Fin.last J) at hhi
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have hcoord : (n:ℝ)^2 ≤ (u (Fin.last J))^2 := by
    rcases hσ with rfl | rfl
    · simp [primaryBandLower] at hlo
      nlinarith [(abs_le.mp hr).1]
    · norm_num [primaryBandUpper] at hhi
      nlinarith [(abs_le.mp hr).2]
  apply hcoord.trans
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ _)

lemma primaryBandBox_normalized_volume (J n : ℕ) (σ : ℝ) (r : Ambient (J+1)) :
    (volume (primaryBandBox J n σ r)).toReal/Real.sqrt π^(J+1) ≤
      2*(1/5:ℝ)^J := by
  rw [primaryBandBox_volume]
  have hπ : 1 ≤ Real.sqrt π := Real.one_le_sqrt.mpr
    (by linarith [Real.pi_gt_three])
  have hp : 1 ≤ Real.sqrt π^(J+1) := one_le_pow₀ hπ
  have hden : 0 < Real.sqrt π^(J+1) := by positivity
  apply (div_le_iff₀ hden).mpr
  have hm := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*(1/5:ℝ)^J)
  nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤1/5) J]

lemma fifth_pow_le_exp (J : ℕ) : (1/5:ℝ)^J ≤ Real.exp (-(J:ℝ)/2) := by
  have he : Real.exp (1/2:ℝ) ≤ 5 :=
    (Real.exp_le_exp.mpr (by norm_num : (1/2:ℝ)≤1)).trans
      (by linarith [Real.exp_one_lt_three])
  have hb : (1/5:ℝ) ≤ Real.exp (-(1/2:ℝ)) := by
    rw [Real.exp_neg,inv_eq_one_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    nlinarith only [he]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/5) hb J
  rw [← Real.exp_natCast_mul] at hp
  exact hp.trans_eq (by congr 1; ring)

set_option maxHeartbeats 1200000 in
lemma primary_support_structural_rates {n J K : ℕ} (hK : 1 ≤ K) (t : ℝ)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t)
    (hdim : 4*K*(K+3) ≤ n+((J+1)+K))
    (hretain : 4*(J+K+3) ≤ n+((J+1)+K)) :
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let ρ := retainedRadialRate p ((J+1)+K)
    let A := 8/((K:ℝ)*profileRatio t)
    1/2 ≤ ρ ∧ 1/2 ≤ ρ-A ∧ ρ-A ≤ 1 ∧
      (K:ℝ)*(1-(ρ-A)) ≤ (J:ℝ)/4+1/4+8/profileRatio t := by
  dsimp only
  let k : ℝ := K
  let j : ℝ := J
  let d : ℝ := ((n+((J+1)+K):ℕ):ℝ)
  let δ := (j+k+3)/d
  let ρ := retainedRadialRate (d/2) ((J+1)+K)
  let A := 8/(k*profileRatio t)
  have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast hK
  have hk0 : 0 < k := by linarith
  have hj : 0 ≤ j := Nat.cast_nonneg _
  have hd : 0 < d := by dsimp [d]; positivity
  have hdR : 4*k*(k+3) ≤ d := by dsimp [k,d]; exact_mod_cast hdim
  have hdRet : 4*(j+k+3) ≤ d := by dsimp [j,k,d]; exact_mod_cast hretain
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδsmall : δ ≤ 1/4 := by
    dsimp [δ]
    apply (div_le_iff₀ hd).mpr
    linarith
  have hρeq : ρ=1-δ := by
    dsimp [ρ,retainedRadialRate,δ,j,k]
    push_cast
    field_simp
    ring
  have hAj : 0 ≤ A := by dsimp [A]; positivity
  have hAsmall : A ≤ 1/8 := by
    dsimp [A]
    apply (div_le_iff₀ (mul_pos hk0 (profileRatio_pos t))).mpr
    change 64 ≤ k*profileRatio t at hscale
    linarith
  have hdK : 4*k ≤ d := by nlinarith only [hdR,hk]
  have hkj : k*j/d ≤ j/4 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hdK hj]
  have hkbulk : k*(k+3)/d ≤ 1/4 := by
    apply (div_le_iff₀ hd).mpr
    linarith only [hdR]
  have hkδ : k*δ ≤ j/4+1/4 := by
    dsimp [δ]
    calc
      _ = k*j/d+k*(k+3)/d := by ring
      _ ≤ _ := add_le_add hkj hkbulk
  have hkA : k*A=8/profileRatio t := by dsimp [A]; field_simp
  change 1/2 ≤ ρ ∧ 1/2 ≤ ρ-A ∧ ρ-A ≤ 1 ∧ k*(1-(ρ-A)) ≤ _
  rw [hρeq]
  exact ⟨by linarith,by linarith,by linarith,by nlinarith only [hkδ,hkA]⟩

def primarySupportShellConstant (t : ℝ) : ℝ :=
  2*retainedShellMass*Real.exp (1/4+8/profileRatio t)

set_option maxHeartbeats 1600000 in
/-- The primary-band shell envelope has uniform exponential
decay. The constant depends only on t; all dimensions are allowed.
The unrestricted preceding-coordinate shifts cost no volume factor. -/
theorem primaryBand_shell_mass_uniform {n J K m : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (t : ℝ) (hscale : 64 ≤ (K:ℝ)*profileRatio t)
    (hdim : 4*K*(K+3) ≤ n+((J+1)+K))
    (hretain : 4*(J+K+3) ≤ n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1))
    (hr : |r (Fin.last J)|≤1/1000) :
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let A := 8/((K:ℝ)*profileRatio t)
    (∫ u in primaryBandBox J m σ r,∫ z : Ambient K,Real.exp (A*‖z‖^2)*
      (∫ y : Ambient n,midpointShell (‖y‖^2-p+‖u‖^2+‖z‖^2)
        ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure K ∂angularFrequencyMeasure (J+1)) ≤
      radialWeylDensity (n+((J+1)+K))*primarySupportShellConstant t*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
  dsimp only
  let ρ := retainedRadialRate (((n+((J+1)+K):ℕ):ℝ)/2) ((J+1)+K)
  let A := 8/((K:ℝ)*profileRatio t)
  have hrates := primary_support_structural_rates hK t hscale hdim hretain
  dsimp only at hrates
  have hρ : 1/2 ≤ ρ := hrates.1
  have hβ : 1/2 ≤ ρ-A := hrates.2.1
  have hmass := primary_box_shell_mass hn
    (primaryBandLower J m σ r) (primaryBandUpper J m σ r)
    A ((m:ℝ)^2) 0 (by dsimp [A]; positivity)
    hρ (by linarith : 0 < ρ-A) (fun u hu => primaryBandBox_radius hσ r hr hu)
  dsimp only at hmass
  simp only [add_zero] at hmass
  apply hmass.trans
  have hvol := primaryBandBox_normalized_volume J m σ r
  have hgauss := retainedGaussian_rpow_le hβ hrates.2.2.1 hrates.2.2.2
  have hpow := fifth_pow_le_exp J
  have hdecay : Real.exp (-ρ*(m:ℝ)^2) ≤ Real.exp (-(m:ℝ)^2/2) :=
    Real.exp_le_exp.mpr (by nlinarith only [hρ,sq_nonneg (m:ℝ)])
  have hw : 0 ≤ radialWeylDensity (n+((J+1)+K)) :=
    (radialWeylDensity_pos (by omega)).le
  have hm := mul_le_mul hvol hgauss (Real.rpow_nonneg (by linarith : 0 ≤ ρ-A) _)
    (by positivity : (0:ℝ) ≤ 2*(1/5:ℝ)^J)
  have hh := mul_le_mul_of_nonneg_left hm (mul_nonneg hw retainedShellMass_nonneg)
  have hh' := mul_le_mul hh hdecay (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg hw retainedShellMass_nonneg)
      (mul_nonneg (by positivity : (0:ℝ)≤2*(1/5:ℝ)^J) (Real.exp_pos _).le))
  have hp := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ radialWeylDensity (n+((J+1)+K))*retainedShellMass*2*
      Real.exp ((J:ℝ)/4+1/4+8/profileRatio t)*Real.exp (-(m:ℝ)^2/2) from
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hw retainedShellMass_nonneg)
        (by norm_num)) (Real.exp_pos _).le) (Real.exp_pos _).le)
  let w := radialWeylDensity (n+((J+1)+K))
  have hfirst :
      radialWeylDensity (n+((J+1)+K))*retainedShellMass*
        ((volume (euclideanBox (primaryBandLower J m σ r)
          (primaryBandUpper J m σ r))).toReal/Real.sqrt π^(J+1))*
          (ρ-A)^(-(K:ℝ)/2)*Real.exp (-ρ*(m:ℝ)^2) ≤
      w*retainedShellMass*2*(1/5:ℝ)^J*Real.exp ((J:ℝ)/4+1/4+8/profileRatio t)*
        Real.exp (-(m:ℝ)^2/2) := by
    convert hh' using 1 <;> dsimp [w,primaryBandBox] <;> ring
  calc
    _ ≤ w*retainedShellMass*2*(1/5:ℝ)^J*Real.exp ((J:ℝ)/4+1/4+8/profileRatio t)*
        Real.exp (-(m:ℝ)^2/2) := hfirst
    _ ≤ w*retainedShellMass*2*Real.exp ((J:ℝ)/4+1/4+8/profileRatio t)*
        Real.exp (-(m:ℝ)^2/2)*Real.exp (-(J:ℝ)/2) := by
      convert hp using 1; dsimp [w]; ring
    _ = _ := by
      unfold primarySupportShellConstant
      calc
        _ = w*retainedShellMass*2*Real.exp (((J:ℝ)/4+1/4+8/profileRatio t)+
            (-(m:ℝ)^2/2)+(-(J:ℝ)/2)) := by
          conv_rhs => rw [Real.exp_add,Real.exp_add]
          ring
        _ = w*retainedShellMass*2*Real.exp ((1/4+8/profileRatio t)+
            (-(J:ℝ)/4-(m:ℝ)^2/2)) := by congr 1; congr 1; ring
        _ = _ := by
          conv_lhs => rw [Real.exp_add]
          dsimp [w]
          ring

end HighDimPolya

end
end

/-! ## The primary shell estimate on ambient frequencies

Transport the Euclidean space through the proved
measure-preserving coordinate chart. No product supremum norm is
used for the squared radius. Integrability is proved before Fubini.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

def primarySupportFrame {n J K : ℕ} (e : Fin ((J+1)+K) → Fin (n+((J+1)+K)))
    (he : Function.Injective e) :
    Ambient (n+((J+1)+K)) ≃L[ℝ] (Ambient K × Ambient (J+1)) × Ambient n :=
  (retainedFrameSplit e he).trans
    ((retainedCoordinateSplit (J+1) K).prodCongr (ContinuousLinearEquiv.refl ℝ (Ambient n)))

lemma primarySupportFrame_measurePreserving {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e) :
    MeasurePreserving (primarySupportFrame e he) (angularFrequencyMeasure (n+((J+1)+K)))
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) := by
  have hsplit : MeasurePreserving (retainedCoordinateSplit (J+1) K)
      (angularFrequencyMeasure ((J+1)+K))
      ((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))) := by
    rw [angularFrequencyMeasure_prod]
    exact (retainedCoordinateSplit_measurePreserving (J+1) K).smul_measure _
  exact (hsplit.prod (MeasurePreserving.id (angularFrequencyMeasure n))).comp
    (retainedFrameSplit_angular_measurePreserving e he)

lemma primarySupportFrame_norm_sq {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (ξ : Ambient (n+((J+1)+K))) :
    ‖ξ‖^2 = ‖(primarySupportFrame e he ξ).1.1‖^2+
      ‖(primarySupportFrame e he ξ).1.2‖^2+‖(primarySupportFrame e he ξ).2‖^2 := by
  have h₁ := retainedFrameSplit_norm_sq e he ξ
  have h₂ := retainedCoordinateSplit_norm_sq (J+1) K ((retainedFrameSplit e he ξ).1)
  change ‖ξ‖^2 =
    ‖(retainedCoordinateSplit (J+1) K ((retainedFrameSplit e he ξ).1)).1‖^2+
      ‖(retainedCoordinateSplit (J+1) K ((retainedFrameSplit e he ξ).1)).2‖^2+
        ‖(retainedFrameSplit e he ξ).2‖^2
  linarith only [h₁,h₂]

lemma primarySupportFrame_lift_coordinate {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (ξ : Ambient (n+((J+1)+K))) (i : Fin K) :
    (primarySupportFrame e he ξ).1.1 i = ξ (e (Fin.natAdd (J+1) i)) := by
  change (retainedCoordinateSplit (J+1) K ((retainedFrameSplit e he ξ).1)).1 i = _
  rw [retainedCoordinateSplit_fst,retainedFrameSplit_fst]

lemma primarySupportFrame_band_coordinate {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (ξ : Ambient (n+((J+1)+K))) (i : Fin (J+1)) :
    (primarySupportFrame e he ξ).1.2 i = ξ (e (Fin.castAdd K i)) := by
  change (retainedFrameSplit e he ξ).1 (Fin.castAdd K i) = _
  rw [retainedFrameSplit_fst]

lemma primarySupportFrame_lift_selection {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (ξ : Ambient (n+((J+1)+K))) :
    ‖(primarySupportFrame e he ξ).1.1‖^2 =
      ∑ i : Fin K,⟪ξ,coordinate (e (Fin.natAdd (J+1) i))⟫_ℝ^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,primarySupportFrame_lift_coordinate,
    coordinate,EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,star_trivial]

def primaryShellChartFunction {n J K : ℕ} (p A : ℝ)
    (S : Set (Ambient (J+1))) (q : (Ambient K × Ambient (J+1)) × Ambient n) : ℝ :=
  if q.1.2 ∈ S then Real.exp (A*‖q.1.1‖^2)*
    midpointShell (‖q.2‖^2-p+‖q.1.2‖^2+‖q.1.1‖^2) else 0

lemma primaryShellChartFunction_nonneg {n J K : ℕ} (p A : ℝ)
    (S : Set (Ambient (J+1))) (q : (Ambient K × Ambient (J+1)) × Ambient n) :
    0 ≤ primaryShellChartFunction p A S q := by
  unfold primaryShellChartFunction
  split
  · exact mul_nonneg (Real.exp_pos _).le (midpointShell_pos _).le
  · exact le_rfl

set_option maxHeartbeats 1200000 in
lemma primaryShellChartFunction_integrable {n J K : ℕ} (p : ℝ) {A : ℝ}
    (hA : A ≤ 1/8) {S : Set (Ambient (J+1))} (hS : MeasurableSet S) :
    Integrable (primaryShellChartFunction (n := n) (K := K) p A S)
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) := by
  let g (q : (Ambient K × Ambient (J+1)) × Ambient n) : ℝ :=
    64*Real.exp (p/4)*(Real.exp (-(1/8:ℝ)*‖q.1.1‖^2)*
      Real.exp (-(1/8:ℝ)*‖q.1.2‖^2)*Real.exp (-(1/8:ℝ)*‖q.2‖^2))
  have hi : Integrable g
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) :=
    (((integrable_angular_gaussian (d := K) (by norm_num : (0:ℝ)<1/8)).mul_prod
      (integrable_angular_gaussian (d := J+1) (by norm_num : (0:ℝ)<1/8))).mul_prod
        (integrable_angular_gaussian (d := n) (by norm_num : (0:ℝ)<1/8))).const_mul _
  apply hi.mono' (by
    unfold primaryShellChartFunction
    apply Measurable.aestronglyMeasurable
    have hc : Continuous (fun q : (Ambient K × Ambient (J+1)) × Ambient n =>
      Real.exp (A*‖q.1.1‖^2)*midpointShell (‖q.2‖^2-p+‖q.1.2‖^2+‖q.1.1‖^2)) :=
      (by fun_prop : Continuous (fun q : (Ambient K × Ambient (J+1)) × Ambient n =>
        Real.exp (A*‖q.1.1‖^2))).mul (continuous_midpointShell.comp (by fun_prop))
    exact hc.measurable.ite
      (hS.preimage (by fun_prop : Measurable
        (fun q : (Ambient K × Ambient (J+1)) × Ambient n => q.1.2))) measurable_const)
  exact Filter.Eventually.of_forall fun q => by
    rw [Real.norm_of_nonneg (primaryShellChartFunction_nonneg p A S q)]
    unfold primaryShellChartFunction
    split
    · have hb := mul_le_mul_of_nonneg_left
        (midpointShell_gaussian (‖q.2‖^2-p+‖q.1.2‖^2+‖q.1.1‖^2))
          (Real.exp_pos (A*‖q.1.1‖^2)).le
      apply hb.trans
      dsimp [g]
      have he : A*‖q.1.1‖^2-(‖q.2‖^2-p+‖q.1.2‖^2+‖q.1.1‖^2)/4 ≤
          p/4-(1/8:ℝ)*‖q.1.1‖^2-(1/8:ℝ)*‖q.1.2‖^2-(1/8:ℝ)*‖q.2‖^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg ‖q.1.1‖),
          sq_nonneg ‖q.1.2‖,sq_nonneg ‖q.2‖]
      have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
        (by norm_num : (0:ℝ)≤64)
      convert hh using 1
      · rw [show A*‖q.1.1‖^2-(‖q.2‖^2-p+‖q.1.2‖^2+‖q.1.1‖^2)/4 =
          A*‖q.1.1‖^2+(-(‖q.2‖^2-p+‖q.1.2‖^2+‖q.1.1‖^2)/4) by ring,
          Real.exp_add]
        ring
      · simp only [sub_eq_add_neg,Real.exp_add]
        ring_nf
    · dsimp [g]; positivity

set_option maxHeartbeats 1200000 in
/-- The coordinate identity consumes proven chart integrability.
The domain is the full-dimensional Euclidean space. -/
theorem primary_frame_shell_integral {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (p : ℝ) {A : ℝ} (hA : A ≤ 1/8) {S : Set (Ambient (J+1))} (hS : MeasurableSet S) :
    (∫ ξ : Ambient (n+((J+1)+K)),
      if (primarySupportFrame e he ξ).1.2 ∈ S
        then Real.exp (A*‖(primarySupportFrame e he ξ).1.1‖^2)*midpointShell (‖ξ‖^2-p)
        else 0 ∂angularFrequencyMeasure (n+((J+1)+K))) =
      ∫ u in S,∫ z : Ambient K,Real.exp (A*‖z‖^2)*
        (∫ y : Ambient n,midpointShell (‖y‖^2-p+‖u‖^2+‖z‖^2)
          ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure K ∂angularFrequencyMeasure (J+1) := by
  let Q := primarySupportFrame e he
  let G := primaryShellChartFunction (n := n) (K := K) p A S
  have hG := primaryShellChartFunction_integrable (n := n) (K := K) p hA hS
  have hmaps (ξ : Ambient (n+((J+1)+K))) :
      (if (Q ξ).1.2 ∈ S then Real.exp (A*‖(Q ξ).1.1‖^2)*midpointShell (‖ξ‖^2-p)
        else 0)=G (Q ξ) := by
    dsimp [G,primaryShellChartFunction]
    split
    · rw [primarySupportFrame_norm_sq e he]
      congr 2
      ring
    · rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall hmaps),
    (primarySupportFrame_measurePreserving e he).integral_comp
      Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding G,
    integral_prod G hG]
  have hFub := hG.integral_prod_left
  rw [integral_prod_symm _ hFub]
  rw [← integral_indicator hS]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    by_cases hu : u ∈ S
    · simp only [Set.indicator_of_mem hu]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        dsimp [G,primaryShellChartFunction]
        simp only [ite_eq_left hu]
        rw [integral_const_mul]
    · simp only [Set.indicator_of_notMem hu]
      dsimp [G,primaryShellChartFunction]
      simp only [ite_eq_right hu,integral_zero]

set_option maxHeartbeats 1200000 in
/-- Ambient primary-support shell mass, for any injected
coordinate frame, with no mass or comparison estimate premise. -/
theorem primary_frame_band_shell_mass_uniform {n J K m : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 64 ≤ (K:ℝ)*profileRatio t)
    (hdim : 4*K*(K+3) ≤ n+((J+1)+K))
    (hretain : 4*(J+K+3) ≤ n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1))
    (hr : |r (Fin.last J)|≤1/1000) :
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let A := 8/((K:ℝ)*profileRatio t)
    (∫ ξ : Ambient (n+((J+1)+K)),
      if (primarySupportFrame e he ξ).1.2 ∈ primaryBandBox J m σ r
        then Real.exp (A*‖(primarySupportFrame e he ξ).1.1‖^2)*midpointShell (‖ξ‖^2-p)
        else 0 ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primarySupportShellConstant t*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
  dsimp only
  have hA : 8/((K:ℝ)*profileRatio t) ≤ (1/8:ℝ) := by
    have hk : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
    apply (div_le_iff₀ (mul_pos hk (profileRatio_pos t))).mpr
    linarith only [hscale]
  rw [primary_frame_shell_integral (S := primaryBandBox J m σ r) e he
    (((n+((J+1)+K):ℕ):ℝ)/2) hA
    (measurableSet_euclideanBox (primaryBandLower J m σ r) (primaryBandUpper J m σ r))]
  exact primaryBand_shell_mass_uniform hn hK t hscale hdim hretain hσ r hr

set_option maxHeartbeats 1200000 in
/-- The preceding bound with the selected-coordinate
quadratic lift factor displayed, rather than a chart norm. -/
theorem primary_frame_band_selected_mass_uniform {n J K m : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 64 ≤ (K:ℝ)*profileRatio t)
    (hdim : 4*K*(K+3) ≤ n+((J+1)+K))
    (hretain : 4*(J+K+3) ≤ n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1))
    (hr : |r (Fin.last J)|≤1/1000) :
    (∫ ξ : Ambient (n+((J+1)+K)),
      if (primarySupportFrame e he ξ).1.2 ∈ primaryBandBox J m σ r
        then Real.exp ((8/((K:ℝ)*profileRatio t))*
          (∑ i : Fin K,⟪ξ,coordinate (e (Fin.natAdd (J+1) i))⟫_ℝ^2))*
            midpointShell (‖ξ‖^2-((n+((J+1)+K):ℕ):ℝ)/2)
        else 0 ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primarySupportShellConstant t*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
  have hb := primary_frame_band_shell_mass_uniform (m := m) hn hK e he t hscale hdim hretain hσ r hr
  dsimp only at hb
  simpa only [primarySupportFrame_lift_selection] using hb

end HighDimPolya

end
end

/-! ## Fixed polynomial powers on the primary support

The retained coordinates keep the Fourier normalization and the
Euclidean squared radius. All iterated integrals are shown
integrable before their values are compared.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000 in
theorem primary_box_fixedPowerShell_mass {n J K : ℕ} (hn : 0<n)
    (M : ℕ) (a b : Fin J → ℝ) (A h : ℝ)
    (hρ : 1/2 ≤ retainedRadialRate (((n+(J+K):ℕ):ℝ)/2) (J+K))
    (hβ : 0 < retainedRadialRate (((n+(J+K):ℕ):ℝ)/2) (J+K)-A)
    (hbound : ∀ u ∈ euclideanBox a b,h ≤ ‖u‖^2) :
    let p : ℝ := ((n+(J+K):ℕ):ℝ)/2
    let ρ := retainedRadialRate p (J+K)
    (∫ u in euclideanBox a b,∫ z : Ambient K,Real.exp (A*‖z‖^2)*
      (∫ y : Ambient n,fixedPowerShell M (‖y‖^2-p+‖u‖^2+‖z‖^2)
        ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure K ∂angularFrequencyMeasure J) ≤
      radialWeylDensity (n+(J+K))*fixedPowerShellMass M*
        ((volume (euclideanBox a b)).toReal/Real.sqrt π^J)*
          (ρ-A)^(-(K:ℝ)/2)*Real.exp (-ρ*h) := by
  dsimp only
  let p : ℝ := ((n+(J+K):ℕ):ℝ)/2
  let ρ := retainedRadialRate p (J+K)
  let β := ρ-A
  let C := radialWeylDensity (n+(J+K))*(2*π)^(J+K)/Real.sqrt π^(J+K)*
    fixedPowerShellMass M
  let F (u : Ambient J) (z : Ambient K) : ℝ :=
    Real.exp (A*‖z‖^2)*∫ y : Ambient n,
      fixedPowerShell M (‖y‖^2-p+‖u‖^2+‖z‖^2) ∂angularFrequencyMeasure n
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (div_nonneg (mul_nonneg
      (radialWeylDensity_pos (by omega)).le (by positivity)) (by positivity))
        (fixedPowerShellMass_nonneg M)
  have hF0 (u : Ambient J) (z : Ambient K) : 0 ≤ F u z := by
    dsimp [F]
    exact mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun _ => (fixedPowerShell_pos M _).le)
  have hbF (u : Ambient J) (z : Ambient K) :
      F u z ≤ C*Real.exp (-ρ*‖u‖^2)*Real.exp (-β*‖z‖^2) := by
    have hb := angular_fixedPowerShell_retained_bound hn M hρ (‖u‖^2+‖z‖^2)
    have hm := mul_le_mul_of_nonneg_left hb (Real.exp_pos (A*‖z‖^2)).le
    change F u z ≤ _
    convert hm using 1
    · dsimp [F]
      congr 2
      funext y
      congr 1
      dsimp [p]
      ring
    · dsimp [C]
      have he : -ρ*‖u‖^2+(-β*‖z‖^2)=A*‖z‖^2+(-ρ*(‖u‖^2+‖z‖^2)) := by
        dsimp [β]; ring
      calc
        _ = (radialWeylDensity (n+(J+K))*(2*π)^(J+K)/Real.sqrt π^(J+K)*
            fixedPowerShellMass M)*Real.exp (-ρ*‖u‖^2+(-β*‖z‖^2)) := by
          rw [Real.exp_add]; ring
        _ = _ := by rw [he,Real.exp_add]; dsimp [ρ,p]; ring
  have hFi (u : Ambient J) : Integrable (F u) (angularFrequencyMeasure K) := by
    have hgi := (integrable_angular_gaussian (d := K) hβ).const_mul
      (C*Real.exp (-ρ*‖u‖^2))
    have hsm : StronglyMeasurable (fun zy : Ambient K × Ambient n =>
        fixedPowerShell M (‖zy.2‖^2-p+‖u‖^2+‖zy.1‖^2)) :=
      ((continuous_fixedPowerShell M).comp (by fun_prop)).stronglyMeasurable
    have hc : Continuous (fun z : Ambient K => Real.exp (A*‖z‖^2)) := by fun_prop
    apply hgi.mono' (hc.stronglyMeasurable.mul
      (hsm.integral_prod_right' (ν := angularFrequencyMeasure n))).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      change ‖F u z‖ ≤ _
      rw [Real.norm_of_nonneg (hF0 u z)]
      exact hbF u z
  let T := ∫ z : Ambient K,Real.exp (-β*‖z‖^2) ∂angularFrequencyMeasure K
  have hT : 0 ≤ T := integral_nonneg fun _ => (Real.exp_pos _).le
  have hbI (u : Ambient J) :
      (∫ z,F u z ∂angularFrequencyMeasure K) ≤ C*T*Real.exp (-ρ*‖u‖^2) := by
    have hi := integral_mono (hFi u)
      ((integrable_angular_gaussian (d := K) hβ).const_mul (C*Real.exp (-ρ*‖u‖^2)))
        (hbF u)
    rw [integral_const_mul] at hi
    exact hi.trans_eq (by dsimp [T]; ring)
  let : IsFiniteMeasure (volume.restrict (euclideanBox a b)) :=
    ⟨by simpa using (volume_euclideanBox_lt_top a b)⟩
  let : IsFiniteMeasure ((angularFrequencyMeasure J).restrict (euclideanBox a b)) := by
    rw [angularFrequencyMeasure,Measure.restrict_smul]
    refine ⟨?_⟩
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (measure_lt_top (volume.restrict (euclideanBox a b)) univ)
  have hρ0 : 0<ρ := by change 0<retainedRadialRate _ _; linarith
  have hgi : IntegrableOn (fun u : Ambient J => C*T*Real.exp (-ρ*‖u‖^2))
      (euclideanBox a b) (angularFrequencyMeasure J) := by
    apply Integrable.of_bound (by fun_prop) (C*T)
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (mul_nonneg hC hT)
        (Real.exp_le_one_iff.mpr (by nlinarith only [hρ0.le,sq_nonneg ‖u‖]))
  have hsmI : StronglyMeasurable (fun u : Ambient J => ∫ z,F u z ∂angularFrequencyMeasure K) := by
    have hsm : StronglyMeasurable (fun uz : Ambient J × Ambient K => F uz.1 uz.2) := by
      have hsm' : StronglyMeasurable (fun q : (Ambient J × Ambient K) × Ambient n =>
          fixedPowerShell M (‖q.2‖^2-p+‖q.1.1‖^2+‖q.1.2‖^2)) :=
        ((continuous_fixedPowerShell M).comp (by fun_prop)).stronglyMeasurable
      have hc : Continuous (fun uz : Ambient J × Ambient K => Real.exp (A*‖uz.2‖^2)) := by
        fun_prop
      exact hc.stronglyMeasurable.mul (hsm'.integral_prod_right' (ν := angularFrequencyMeasure n))
    exact hsm.integral_prod_right' (ν := angularFrequencyMeasure K)
  have hactual : IntegrableOn (fun u : Ambient J => ∫ z,F u z ∂angularFrequencyMeasure K)
      (euclideanBox a b) (angularFrequencyMeasure J) := by
    apply hgi.mono' hsmI.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (integral_nonneg (hF0 u))]
      exact hbI u
  have hi := integral_mono hactual hgi hbI
  rw [integral_const_mul] at hi
  apply hi.trans
  have hbox := euclideanBox_angular_gaussian_mass a b hρ0.le hbound
  have hm := mul_le_mul_of_nonneg_left hbox (mul_nonneg hC hT)
  apply hm.trans_eq
  dsimp [C,T,β,ρ,p]
  rw [angularFrequencyMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  have he := normalized_retainedGaussian_integral K hβ
  have hπ : (2*π:ℝ)^K≠0 := by positivity
  have hπJ : (2*π:ℝ)^J≠0 := by positivity
  have hsπ : Real.sqrt π^K≠0 := by positivity
  have hsπJ : Real.sqrt π^J≠0 := by positivity
  rw [pow_add,pow_add]
  field_simp at he ⊢
  rw [he]

set_option maxHeartbeats 1600000 in
theorem primaryBand_fixedPowerShell_mass_uniform {n J K m : ℕ} (hn : 0<n) (hK : 1≤K)
    (M : ℕ) (t : ℝ) (hscale : 64≤(K:ℝ)*profileRatio t)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1)) (hr : |r (Fin.last J)|≤1/1000) :
    (∫ u in primaryBandBox J m σ r,∫ z : Ambient K,
      Real.exp ((8/((K:ℝ)*profileRatio t))*‖z‖^2)*
        (∫ y : Ambient n,fixedPowerShell M
          (‖y‖^2-((n+((J+1)+K):ℕ):ℝ)/2+‖u‖^2+‖z‖^2)
          ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure K ∂angularFrequencyMeasure (J+1)) ≤
      radialWeylDensity (n+((J+1)+K))*
        (2*fixedPowerShellMass M*Real.exp (1/4+8/profileRatio t))*
          Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
  let ρ := retainedRadialRate (((n+((J+1)+K):ℕ):ℝ)/2) ((J+1)+K)
  let A := 8/((K:ℝ)*profileRatio t)
  have hrates := primary_support_structural_rates hK t hscale hdim hretain
  dsimp only at hrates
  have hρ : 1/2≤ρ := hrates.1
  have hβ : 1/2≤ρ-A := hrates.2.1
  have hm := primary_box_fixedPowerShell_mass hn M
    (primaryBandLower J m σ r) (primaryBandUpper J m σ r) A ((m:ℝ)^2)
      hρ (by linarith : 0<ρ-A) (fun u hu => primaryBandBox_radius hσ r hr hu)
  dsimp only at hm
  apply hm.trans
  have hvol := primaryBandBox_normalized_volume J m σ r
  have hgauss := retainedGaussian_rpow_le hβ hrates.2.2.1 hrates.2.2.2
  have hdecay : Real.exp (-ρ*(m:ℝ)^2)≤Real.exp (-(m:ℝ)^2/2) :=
    Real.exp_le_exp.mpr (by nlinarith only [hρ,sq_nonneg (m:ℝ)])
  have hw : 0≤radialWeylDensity (n+((J+1)+K)) := (radialWeylDensity_pos (by omega)).le
  have hM := fixedPowerShellMass_nonneg M
  have hv := mul_le_mul hvol hgauss (Real.rpow_nonneg (by linarith : 0≤ρ-A) _)
    (by positivity : (0:ℝ)≤2*(1/5:ℝ)^J)
  have hv' := mul_le_mul_of_nonneg_left hv (mul_nonneg hw hM)
  have hv'' := mul_le_mul hv' hdecay (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg hw hM)
      (mul_nonneg (by positivity : (0:ℝ)≤2*(1/5:ℝ)^J) (Real.exp_pos _).le))
  have hp := mul_le_mul_of_nonneg_left (fifth_pow_le_exp J)
    (show 0≤radialWeylDensity (n+((J+1)+K))*fixedPowerShellMass M*2*
      Real.exp ((J:ℝ)/4+1/4+8/profileRatio t)*Real.exp (-(m:ℝ)^2/2) by positivity)
  calc
    _ ≤ radialWeylDensity (n+((J+1)+K))*fixedPowerShellMass M*2*(1/5:ℝ)^J*
        Real.exp ((J:ℝ)/4+1/4+8/profileRatio t)*Real.exp (-(m:ℝ)^2/2) := by
      convert hv'' using 1 <;> (try dsimp only [primaryBandBox,ρ]) <;> ring
    _ ≤ radialWeylDensity (n+((J+1)+K))*fixedPowerShellMass M*2*
        Real.exp ((J:ℝ)/4+1/4+8/profileRatio t)*Real.exp (-(m:ℝ)^2/2)*
          Real.exp (-(J:ℝ)/2) := by convert hp using 1; ring
    _ = _ := by
      calc
        _ = radialWeylDensity (n+((J+1)+K))*fixedPowerShellMass M*2*
            Real.exp (((J:ℝ)/4+1/4+8/profileRatio t)+(-(m:ℝ)^2/2)+(-(J:ℝ)/2)) := by
          conv_rhs => rw [Real.exp_add,Real.exp_add]
          ring
        _ = radialWeylDensity (n+((J+1)+K))*fixedPowerShellMass M*2*
            Real.exp ((1/4+8/profileRatio t)+(-(J:ℝ)/4-(m:ℝ)^2/2)) := by
          congr 1; congr 1; ring
        _ = _ := by conv_lhs => rw [Real.exp_add]
                    ring

set_option maxHeartbeats 1600000 in
/-- The exponential lift coefficient may be any fixed multiple of 1/K.
This permits high powers of the profile, without changing the profile parameter. -/
theorem primaryBand_fixedPowerShell_mass_coefficient {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K) (M : ℕ) {A L : ℝ} (hA0 : 0≤A) (hA : A≤1/8)
    (hL : (K:ℝ)*A≤L)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1)) (hr : |r (Fin.last J)|≤1/1000) :
    (∫ u in primaryBandBox J m σ r,∫ z : Ambient K,Real.exp (A*‖z‖^2)*
      (∫ y : Ambient n,fixedPowerShell M
        (‖y‖^2-((n+((J+1)+K):ℕ):ℝ)/2+‖u‖^2+‖z‖^2)
        ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure K ∂angularFrequencyMeasure (J+1)) ≤
      radialWeylDensity (n+((J+1)+K))*(2*fixedPowerShellMass M*Real.exp (1/4+L))*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
  let d : ℝ := ((n+((J+1)+K):ℕ):ℝ)
  let δ := ((J:ℝ)+(K:ℝ)+3)/d
  let ρ := retainedRadialRate (d/2) ((J+1)+K)
  have hk : (1:ℝ)≤K := by exact_mod_cast hK
  have hj : (0:ℝ)≤J := Nat.cast_nonneg _
  have hd : 0<d := by dsimp [d]; positivity
  have hdR : 4*(K:ℝ)*((K:ℝ)+3)≤d := by dsimp [d]; exact_mod_cast hdim
  have hdRet : 4*((J:ℝ)+(K:ℝ)+3)≤d := by dsimp [d]; exact_mod_cast hretain
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have hδsmall : δ≤1/4 := by
    dsimp [δ]; apply (div_le_iff₀ hd).mpr; linarith
  have hρeq : ρ=1-δ := by
    dsimp [ρ,retainedRadialRate,δ]; push_cast; field_simp; ring
  have hdK : 4*(K:ℝ)≤d := by nlinarith only [hdR,hk]
  have hkj : (K:ℝ)*(J:ℝ)/d≤(J:ℝ)/4 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hdK hj]
  have hkbulk : (K:ℝ)*((K:ℝ)+3)/d≤1/4 := by
    apply (div_le_iff₀ hd).mpr; linarith only [hdR]
  have hkδ : (K:ℝ)*δ≤(J:ℝ)/4+1/4 := by
    dsimp [δ]
    calc
      _ = (K:ℝ)*(J:ℝ)/d+(K:ℝ)*((K:ℝ)+3)/d := by ring
      _ ≤ _ := add_le_add hkj hkbulk
  have hρ : 1/2≤ρ := by rw [hρeq]; linarith
  have hβ : 1/2≤ρ-A := by rw [hρeq]; linarith
  have hβ1 : ρ-A≤1 := by rw [hρeq]; linarith
  have hgauss : (ρ-A)^(-(K:ℝ)/2)≤Real.exp ((J:ℝ)/4+1/4+L) := by
    apply retainedGaussian_rpow_le hβ hβ1
    rw [hρeq]
    nlinarith only [hkδ,hL]
  have hm := primary_box_fixedPowerShell_mass hn M
    (primaryBandLower J m σ r) (primaryBandUpper J m σ r) A ((m:ℝ)^2)
      hρ (by linarith : 0<ρ-A) (fun u hu => primaryBandBox_radius hσ r hr hu)
  dsimp only at hm
  apply hm.trans
  have hvol := primaryBandBox_normalized_volume J m σ r
  have hdecay : Real.exp (-ρ*(m:ℝ)^2)≤Real.exp (-(m:ℝ)^2/2) :=
    Real.exp_le_exp.mpr (by nlinarith only [hρ,sq_nonneg (m:ℝ)])
  have hw : 0≤radialWeylDensity (n+((J+1)+K)) := (radialWeylDensity_pos (by omega)).le
  have hM := fixedPowerShellMass_nonneg M
  have hv := mul_le_mul hvol hgauss (Real.rpow_nonneg (by linarith : 0≤ρ-A) _)
    (by positivity : (0:ℝ)≤2*(1/5:ℝ)^J)
  have hv' := mul_le_mul_of_nonneg_left hv (mul_nonneg hw hM)
  have hv'' := mul_le_mul hv' hdecay (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg hw hM)
      (mul_nonneg (by positivity : (0:ℝ)≤2*(1/5:ℝ)^J) (Real.exp_pos _).le))
  have hp := mul_le_mul_of_nonneg_left (fifth_pow_le_exp J)
    (show 0≤radialWeylDensity (n+((J+1)+K))*fixedPowerShellMass M*2*
      Real.exp ((J:ℝ)/4+1/4+L)*Real.exp (-(m:ℝ)^2/2) by positivity)
  calc
    _ ≤ radialWeylDensity (n+((J+1)+K))*fixedPowerShellMass M*2*(1/5:ℝ)^J*
        Real.exp ((J:ℝ)/4+1/4+L)*Real.exp (-(m:ℝ)^2/2) := by
      convert hv'' using 1 <;> (try dsimp only [primaryBandBox,ρ,d]) <;> ring
    _ ≤ radialWeylDensity (n+((J+1)+K))*fixedPowerShellMass M*2*
        Real.exp ((J:ℝ)/4+1/4+L)*Real.exp (-(m:ℝ)^2/2)*Real.exp (-(J:ℝ)/2) := by
      convert hp using 1; ring
    _ = _ := by
      calc
        _ = radialWeylDensity (n+((J+1)+K))*fixedPowerShellMass M*2*
            Real.exp (((J:ℝ)/4+1/4+L)+(-(m:ℝ)^2/2)+(-(J:ℝ)/2)) := by
          conv_rhs => rw [Real.exp_add,Real.exp_add]
          ring
        _ = radialWeylDensity (n+((J+1)+K))*fixedPowerShellMass M*2*
            Real.exp ((1/4+L)+(-(J:ℝ)/4-(m:ℝ)^2/2)) := by congr 1; congr 1; ring
        _ = _ := by conv_lhs => rw [Real.exp_add]
                    ring

end HighDimPolya

end
end

/-! ## The complex continuation of the lifted scalar profile

Only the radial offset is complexified. The real parameter B and the
uniquely constructed real t_B are unchanged. The logarithm is the
principal logarithm on its actual slit-plane domain.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def complexProfile (z : ℂ) : ℂ := Complex.log (1+Complex.exp (4*z))/4

def complexProfileSlope (z : ℂ) : ℂ :=
  Complex.exp (4*z)/(1+Complex.exp (4*z))

lemma complexProfile_ofReal (x : ℝ) : complexProfile (x:ℂ)=(profile x:ℂ) := by
  unfold complexProfile profile
  rw [Complex.ofReal_div,Complex.ofReal_log (by positivity)]
  congr 2
  push_cast
  rfl

lemma complexProfileSlope_ofReal (x : ℝ) :
    complexProfileSlope (x:ℂ)=(profileSlope x:ℂ) := by
  unfold complexProfileSlope profileSlope
  push_cast
  rfl

lemma profile_exp_argument_mem_slitPlane {z : ℂ}
    (hz : |z.im|<Real.pi/8) : 1+Complex.exp (4*z) ∈ Complex.slitPlane := by
  have hc : 0<Real.cos (4*z.im) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_lt.mp hz).1],by linarith [(abs_lt.mp hz).2]⟩
  apply Or.inl
  simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]
  positivity

lemma hasDerivAt_complexProfile {z : ℂ} (hz : |z.im|<Real.pi/8) :
    HasDerivAt complexProfile (complexProfileSlope z) z := by
  have he := (Complex.hasDerivAt_exp (4*z)).comp z
    ((hasDerivAt_id z).const_mul 4)
  have hl := (he.const_add 1).clog (profile_exp_argument_mem_slitPlane hz)
  convert hl.div_const 4 using 1
  · rfl
  · unfold complexProfileSlope
    dsimp only [Function.comp_apply]
    ring

theorem complexProfile_holomorphic :
    DifferentiableOn ℂ complexProfile {z | |z.im|<Real.pi/8} :=
  fun _ hz => (hasDerivAt_complexProfile hz).differentiableAt.differentiableWithinAt

lemma complexProfile_re_pos {z : ℂ} (hz : |z.im|<Real.pi/8) :
    0<(complexProfile z).re := by
  have hc : 0<Real.cos (4*z.im) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_lt.mp hz).1],by linarith [(abs_lt.mp hz).2]⟩
  have hr : 1<(1+Complex.exp (4*z)).re := by
    simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]
    exact mul_pos (Real.exp_pos _) hc
  have hn := hr.trans_le (Complex.re_le_norm (1+Complex.exp (4*z)))
  unfold complexProfile
  rw [Complex.div_ofNat_re,Complex.log_re]
  exact div_pos (Real.log_pos hn) (by norm_num)

lemma half_le_cos_four_im {z : ℂ} (hz : |z.im|≤Real.pi/12) :
    (1:ℝ)/2≤Real.cos (4*z.im) := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (4*z.im))
    (show Real.pi/3≤Real.pi by linarith [Real.pi_pos])
    (show |4*z.im|≤Real.pi/3 by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; linarith)
  simpa only [Real.cos_pi_div_three,Real.cos_abs] using h

/-- The real derivative remains bounded below in a fixed narrow strip.
The constant is independent of the real argument and of B. -/
theorem complexProfileSlope_re_lower {z : ℂ} (hz : |z.im|≤Real.pi/12) :
    profileSlope z.re/2≤(complexProfileSlope z).re := by
  let a := Real.exp (4*z.re)
  let w := Complex.exp (4*z)
  have ha : 0<a := Real.exp_pos _
  have hwre : w.re=a*Real.cos (4*z.im) := by
    simp [w,a,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  have hwn : Complex.normSq w=a^2 := by
    rw [Complex.normSq_eq_norm_sq,Complex.norm_exp]
    simp [a,Complex.mul_re]
  have hd : Complex.normSq (1+w)=1+2*w.re+a^2 := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im,zero_add] at *
    nlinarith
  have hc := half_le_cos_four_im hz
  have hc1 := Real.cos_le_one (4*z.im)
  have hwr : a/2≤w.re := by rw [hwre]; nlinarith
  have hwr1 : w.re≤a := by rw [hwre]; nlinarith
  have hdpos : 0<1+2*w.re+a^2 := by nlinarith [sq_nonneg a]
  have hdle : 1+2*w.re+a^2≤(1+a)^2 := by nlinarith
  change (a/(1+a))/2≤(w/(1+w)).re
  rw [Complex.div_re]
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,zero_add]
  rw [hd]
  have hnum : w.re*(1+w.re)+w.im*w.im=w.re+a^2 := by
    simp only [Complex.normSq_apply] at hwn
    nlinarith
  rw [← add_div,hnum]
  apply (le_div_iff₀ hdpos).mpr
  have hb : (a/(1+a))/2*(1+a)^2=a*(1+a)/2 := by
    field_simp
  have hm := mul_le_mul_of_nonneg_left hdle
    (show 0≤(a/(1+a))/2 by positivity)
  rw [hb] at hm
  nlinarith

lemma complexProfileSlope_norm_le {z : ℂ} (hz : |z.im|≤Real.pi/12) :
    ‖complexProfileSlope z‖≤2*profileSlope z.re := by
  let a := Real.exp (4*z.re)
  have ha : 0<a := Real.exp_pos _
  have hr : (1+a)/2≤(1+Complex.exp (4*z)).re := by
    simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]
    change (1+a)/2≤1+a*Real.cos (4*z.im)
    nlinarith only [mul_le_mul_of_nonneg_left (half_le_cos_four_im hz) ha.le]
  have hden := hr.trans (Complex.re_le_norm (1+Complex.exp (4*z)))
  unfold complexProfileSlope profileSlope
  rw [norm_div,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  change a/‖1+Complex.exp (4*z)‖≤2*(a/(1+a))
  have h := div_le_div_of_nonneg_left ha.le
    (by positivity : 0<(1+a)/2) hden
  convert h using 1; field_simp

/-- A decaying strip bound: the right side is the real profile at the
same real argument, so it can serve as an L² majorant. -/
theorem complexProfile_norm_le {z : ℂ} (hz : |z.im|≤Real.pi/12) :
    ‖complexProfile z‖≤(1+8*|z.im|)*profile z.re := by
  let f (r : ℂ) := complexProfile ((z.re:ℂ)+Complex.I*(z.im:ℂ)*r)
  let f' (r : ℝ) := complexProfileSlope ((z.re:ℂ)+Complex.I*(z.im:ℂ)*r)*
    (Complex.I*(z.im:ℂ))
  have hstrip (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
      |((z.re:ℂ)+Complex.I*(z.im:ℂ)*r).im|≤Real.pi/12 := by
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.mul_re,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_zero,sub_zero,
      zero_add,Complex.ofReal_re,abs_mul,abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right (abs_nonneg z.im) hr.2).trans hz
  have hd (r : ℝ) (hr : r ∈ Set.Icc 0 1) : HasDerivAt (fun r : ℝ => f r) (f' r) r := by
    have hs := (hstrip r hr).trans_lt
      (by linarith [Real.pi_pos] : Real.pi/12<Real.pi/8)
    simpa only [Function.comp_apply,id_eq,mul_one] using
      ((hasDerivAt_complexProfile hs).comp (r:ℂ)
      (((hasDerivAt_id (r:ℂ)).const_mul (Complex.I*(z.im:ℂ))).const_add
        (z.re:ℂ))).comp_ofReal
  have hb (r : ℝ) (hr : r ∈ Set.Ico 0 1) :
      ‖f' r‖≤2*profileSlope z.re*|z.im| := by
    dsimp only [f']
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_right
      (complexProfileSlope_norm_le (hstrip r ⟨hr.1,hr.2.le⟩)) (abs_nonneg z.im)
    simpa using h
  have hn := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun r hr => (hd r hr).hasDerivWithinAt) hb
  have he : f 1=complexProfile z := by
    dsimp [f]
    congr 1
    apply Complex.ext <;> simp
  have hzero : f 0=(profile z.re:ℂ) := by simp [f,complexProfile_ofReal]
  simp only [Complex.ofReal_one,Complex.ofReal_zero] at hn
  rw [he,hzero] at hn
  have ht := norm_le_norm_add_norm_sub (profile z.re:ℂ) (complexProfile z)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (profile_pos _),norm_sub_rev] at ht
  have hs := mul_le_mul_of_nonneg_right (profileSlope_le_four_profile z.re) (abs_nonneg z.im)
  nlinarith only [hn,ht,hs]

lemma complexProfile_norm_le_four {z : ℂ} (hz : |z.im|≤Real.pi/12) :
    ‖complexProfile z‖≤4*profile z.re := by
  have h := complexProfile_norm_le hz
  have hp := profile_pos z.re
  have hc : 1+8*|z.im|≤4 := by linarith [Real.pi_lt_four]
  exact h.trans (mul_le_mul_of_nonneg_right hc hp.le)

lemma complexProfile_re_lower {z : ℂ} (hz : |z.im|≤Real.pi/12) :
    profile z.re/2≤(complexProfile z).re := by
  let a := Real.exp (4*z.re)
  let w := Complex.exp (4*z)
  have ha : 0<a := Real.exp_pos _
  have hwre : w.re=a*Real.cos (4*z.im) := by
    simp [w,a,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  have hwn : Complex.normSq w=a^2 := by
    simp [w,a,Complex.normSq_eq_norm_sq,Complex.norm_exp,Complex.mul_re]
  have hd : ‖1+w‖^2=1+2*w.re+a^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im,zero_add] at *
    nlinarith
  have hwr : a/2≤w.re := by
    rw [hwre]
    nlinarith only [mul_le_mul_of_nonneg_left (half_le_cos_four_im hz) ha.le]
  have hden : 1+a≤‖1+w‖^2 := by rw [hd]; nlinarith [sq_nonneg a]
  have hn : 0<‖1+w‖ := by nlinarith [norm_nonneg (1+w)]
  have hl := Real.log_le_log (by positivity : 0<1+a) hden
  rw [Real.log_pow] at hl
  unfold profile complexProfile
  rw [Complex.div_ofNat_re,Complex.log_re]
  change Real.log (1+a)/4/2≤Real.log ‖1+w‖/4
  norm_num at hl
  linarith

lemma hasDerivAt_complexProfile_vertical (x y : ℝ) (hy : |y|<Real.pi/8) :
    HasDerivAt (fun v : ℝ => (complexProfile ((x:ℂ)+Complex.I*v)).im)
      (complexProfileSlope ((x:ℂ)+Complex.I*y)).re y := by
  have hz : |((x:ℂ)+Complex.I*(y:ℂ)).im|<Real.pi/8 := by simpa using hy
  have hd := ((hasDerivAt_complexProfile hz).comp (y:ℂ)
    (((hasDerivAt_id (y:ℂ)).const_mul Complex.I).const_add (x:ℂ))).const_mul
      (-Complex.I)
  simpa [Function.comp_apply,Complex.mul_re,Complex.mul_im] using hd.real_of_complex

/-- A literal lower bound for the imaginary part, proved by the real
mean value theorem along a vertical segment of the principal log. -/
theorem complexProfile_negative_im_lower (x : ℝ) {v : ℝ}
    (hv : 0≤v) (hvs : v≤Real.pi/12) :
    profileSlope x*v/2≤-(complexProfile ((x:ℂ)-Complex.I*v)).im := by
  let F (y : ℝ) := (complexProfile ((x:ℂ)+Complex.I*y)).im
  have hstrip (y : ℝ) (hy : y ∈ Set.Icc (-v) 0) : |y|≤Real.pi/12 := by
    rw [abs_of_nonpos hy.2]
    linarith [hy.1]
  have hd (y : ℝ) (hy : y ∈ Set.Icc (-v) 0) :=
    hasDerivAt_complexProfile_vertical x y
      ((hstrip y hy).trans_lt (by linarith [Real.pi_pos] : Real.pi/12<Real.pi/8))
  have hc : ContinuousOn F (Set.Icc (-v) 0) :=
    fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Set.Icc (-v) 0)) :=
    fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt
  have hl := (convex_Icc (-v) 0).mul_sub_le_image_sub_of_le_deriv hc hdiff
    (C := profileSlope x/2) (fun y hy => by
      rw [(hd y (interior_subset hy)).deriv]
      have h := complexProfileSlope_re_lower (z := (x:ℂ)+Complex.I*y)
        (by simpa using hstrip y (interior_subset hy))
      simpa using h)
    (-v) ⟨le_refl _,by linarith⟩ 0 ⟨by linarith,le_refl _⟩ (by linarith)
  have hzero : F 0=0 := by simp [F,complexProfile_ofReal]
  have hneg : F (-v)=(complexProfile ((x:ℂ)-Complex.I*v)).im := by
    simp [F,mul_neg,sub_eq_add_neg]
  rw [hzero,hneg] at hl
  nlinarith

def complexLiftedProfile (t : ℝ) (B : {b : ℝ // 0<b}) (s : ℂ) : ℂ :=
  if h : B.val≤1 then complexProfile ((t:ℂ)-s/(B.val:ℂ))
  else (profile t:ℂ)*complexProfile ((liftedParameter t
    ⟨B.val,(lt_of_not_ge h).le⟩:ℂ)-s)/
    (profile (liftedParameter t ⟨B.val,(lt_of_not_ge h).le⟩):ℂ)

lemma complexLiftedProfile_ofReal (t : ℝ) (B : {b : ℝ // 0<b}) (s : ℝ) :
    complexLiftedProfile t B (s:ℂ)=(liftedProfile t B s:ℂ) := by
  unfold complexLiftedProfile liftedProfile
  split
  · rw [← Complex.ofReal_div,← Complex.ofReal_sub,complexProfile_ofReal]
    rfl
  · rw [← Complex.ofReal_sub,complexProfile_ofReal]
    simp only [largeLiftedProfile,Complex.ofReal_div,Complex.ofReal_mul]

lemma complex_lifted_small_argument_strip (t : ℝ) (B : {b : ℝ // 0<b})
    {s : ℂ} (hstrip : |s.im|<Real.pi/8*min B.val 1) :
    |((t:ℂ)-s/(B.val:ℂ)).im|<Real.pi/8 := by
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.div_ofReal_im,zero_sub,abs_neg,
    abs_div,abs_of_pos B.property]
  apply (div_lt_iff₀ B.property).mpr
  exact hstrip.trans_le
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))

lemma complex_lifted_large_argument_strip (u : ℝ) (B : {b : ℝ // 0<b})
    {s : ℂ} (hstrip : |s.im|<Real.pi/8*min B.val 1) :
    |((u:ℂ)-s).im|<Real.pi/8 := by
  simp only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg]
  have h := hstrip.trans_le
    (mul_le_mul_of_nonneg_left (min_le_right B.val 1) (by positivity : 0≤Real.pi/8))
  simpa only [mul_one] using h

theorem complexLiftedProfile_holomorphic (t : ℝ) (B : {b : ℝ // 0<b}) :
    DifferentiableOn ℂ (complexLiftedProfile t B)
      {s | |s.im|<Real.pi/8*min B.val 1} := by
  intro s hs
  unfold complexLiftedProfile
  split
  · exact (((hasDerivAt_complexProfile (complex_lifted_small_argument_strip t B hs)).comp s
      (((hasDerivAt_id s).div_const (B.val:ℂ)).const_sub (t:ℂ))).differentiableAt).differentiableWithinAt
  · rename_i hb
    let C : {b : ℝ // 1≤b} := ⟨B.val,(lt_of_not_ge hb).le⟩
    exact (((((hasDerivAt_complexProfile
      (complex_lifted_large_argument_strip (liftedParameter t C) B hs)).comp s
      ((hasDerivAt_id s).const_sub (liftedParameter t C:ℂ))).const_mul (profile t:ℂ)).div_const
      (profile (liftedParameter t C):ℂ)).differentiableAt).differentiableWithinAt

theorem complexLiftedProfile_re_pos (t : ℝ) (B : {b : ℝ // 0<b})
    {s : ℂ} (hstrip : |s.im|<Real.pi/8*min B.val 1) :
    0<(complexLiftedProfile t B s).re := by
  unfold complexLiftedProfile
  split
  · exact complexProfile_re_pos (complex_lifted_small_argument_strip t B hstrip)
  · rename_i hb
    let C : {b : ℝ // 1≤b} := ⟨B.val,(lt_of_not_ge hb).le⟩
    have hr := complexProfile_re_pos
      (complex_lifted_large_argument_strip (liftedParameter t C) B hstrip)
    simp only [Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    exact div_pos (mul_pos (profile_pos t) hr) (profile_pos _)

lemma complex_lifted_argument_narrow_strip (t : ℝ) (B : {b : ℝ // 0<b})
    {s : ℂ} (hstrip : |s.im|≤Real.pi/12*min B.val 1) :
    |((t:ℂ)-s/(B.val:ℂ)).im|≤Real.pi/12 ∧
      |((t:ℂ)-s).im|≤Real.pi/12 := by
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.div_ofReal_im,zero_sub,abs_neg,
    abs_div,abs_of_pos B.property]
  constructor
  · apply (div_le_iff₀ B.property).mpr
    exact hstrip.trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  · have h := hstrip.trans
      (mul_le_mul_of_nonneg_left (min_le_right B.val 1) (by positivity : 0≤Real.pi/12))
    simpa only [mul_one] using h

/-- Scalar norm and real-part comparisons in the narrow strip,
on both branches. The bound retains decay in the radial variable. -/
theorem complexLiftedProfile_strip_comparison (t : ℝ) (B : {b : ℝ // 0<b})
    {s : ℂ} (hstrip : |s.im|≤Real.pi/12*min B.val 1) :
    ‖complexLiftedProfile t B s‖≤4*liftedProfile t B s.re ∧
      liftedProfile t B s.re/2≤(complexLiftedProfile t B s).re := by
  by_cases hb : B.val≤1
  · have hs := (complex_lifted_argument_narrow_strip t B hstrip).1
    have hn := complexProfile_norm_le_four hs
    have hr := complexProfile_re_lower hs
    rw [complexLiftedProfile,dite_eq_left hb,liftedProfile,dite_eq_left hb]
    simpa only [smallLiftedProfile,Complex.sub_re,Complex.ofReal_re,
      Complex.div_ofReal_re] using And.intro hn hr
  · let C : {b : ℝ // 1≤b} := ⟨B.val,(lt_of_not_ge hb).le⟩
    have hs := (complex_lifted_argument_narrow_strip (liftedParameter t C) B hstrip).2
    have hn := complexProfile_norm_le_four hs
    have hr := complexProfile_re_lower hs
    have hγ := div_pos (profile_pos t) (profile_pos (liftedParameter t C))
    have hnm := mul_le_mul_of_nonneg_left hn hγ.le
    have hrm := mul_le_mul_of_nonneg_left hr hγ.le
    simp only [Complex.sub_re,Complex.ofReal_re] at hnm hrm
    rw [complexLiftedProfile,dite_eq_right hb,liftedProfile,dite_eq_right hb]
    unfold largeLiftedProfile
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (profile_pos t),abs_of_pos (profile_pos _),
      Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    constructor
    · convert hnm using 1 <;> ring
    · convert hrm using 1 <;> ring

lemma liftedProfile_backward_shift_le (t : ℝ) (B : {b : ℝ // 0<b})
    (hB : (1:ℝ)/2≤B.val) (s : ℝ) {a : ℝ} (ha : 0≤a) :
    liftedProfile t B (s-a)≤Real.exp (8*a)*liftedProfile t B s := by
  unfold liftedProfile
  split
  · have he : t-(s-a)/B.val=t-s/B.val+a/B.val := by ring
    have h := profile_shift_le (t-s/B.val) (div_nonneg ha B.property.le)
    have hab : 4*(a/B.val)≤8*a := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ B.property).mpr
      nlinarith
    have hm := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab)
      (profile_pos (t-s/B.val)).le
    simp only [smallLiftedProfile,he]
    exact h.trans hm
  · rename_i hb
    let C : {b : ℝ // 1≤b} := ⟨B.val,(lt_of_not_ge hb).le⟩
    have he : liftedParameter t C-(s-a)=liftedParameter t C-s+a := by ring
    have h := profile_shift_le (liftedParameter t C-s) ha
    have hm := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith : 4*a≤8*a))
      (profile_pos (liftedParameter t C-s)).le
    have hγ := div_pos (profile_pos t) (profile_pos (liftedParameter t C))
    have hn := mul_le_mul_of_nonneg_left (h.trans hm) hγ.le
    unfold largeLiftedProfile
    change profile t*profile (liftedParameter t C-(s-a))/profile (liftedParameter t C)≤_
    rw [he]
    convert hn using 1 <;> ring

lemma liftedProfileSlope_neg (t : ℝ) (B : {b : ℝ // 0<b}) (s : ℝ) :
    liftedProfileSlope t B s<0 := by
  unfold liftedProfileSlope
  split
  · unfold smallLiftedProfileSlope
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (profileSlope_pos _)) B.property
  · unfold extendedLargeLiftedProfileSlope largeProfileSlopeArgument
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (profile_pos t)) (profileSlope_pos _))
      (profile_pos _)

lemma profile_le_slope_mul_one_add (x : ℝ) :
    profile x≤profileSlope x*(1+profile x) := by
  have hf : profile x≤Real.exp (4*x) := by
    unfold profile
    have he := Real.exp_pos (4*x)
    have hl := profile_log_lt_exp x
    linarith
  unfold profileSlope
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0<1+Real.exp (4*x))).mpr
  nlinarith

/-- The q/F₀ lower slope estimate, uniformly on both branches and for
all positive B. The real t_B identity supplies the large-branch scale. -/
theorem liftedProfile_slope_sector_coefficient (t : ℝ)
    (B : {b : ℝ // 0<b}) (s : ℝ) :
    profileSlope t*liftedProfile t B s≤
      (-liftedProfileSlope t B s)*(1+(1+B.val)*liftedProfile t B s) := by
  by_cases hb : B.val≤1
  · let q := profile (t-s/B.val)
    let a := profileSlope (t-s/B.val)
    have hqa : q≤a*(1+q) := profile_le_slope_mul_one_add _
    have ha : 0<a := profileSlope_pos _
    have hq : 0<q := profile_pos _
    have hscale : profileSlope t*B.val≤1 := by
      nlinarith [profileSlope_lt_one t,profileSlope_pos t,B.property]
    rw [liftedProfile,dite_eq_left hb,liftedProfileSlope,ite_eq_left hb,
      smallLiftedProfile,smallLiftedProfileSlope]
    change profileSlope t*q≤-(-a/B.val)*(1+(1+B.val)*q)
    rw [neg_div,neg_neg,div_mul_eq_mul_div]
    apply (le_div_iff₀ B.property).mpr
    have hm := mul_le_mul_of_nonneg_right hscale hq.le
    have hBaq : 0≤B.val*a*q :=
      mul_nonneg (mul_nonneg B.property.le ha.le) hq.le
    nlinarith
  · let C : {b : ℝ // 1≤b} := ⟨B.val,(lt_of_not_ge hb).le⟩
    let γ := profile t/profile (liftedParameter t C)
    let q := profile (liftedParameter t C-s)
    let a := profileSlope (liftedParameter t C-s)
    have hγ : 0<γ := div_pos (profile_pos t) (profile_pos _)
    have hq : 0<q := profile_pos _
    have ha : 0<a := profileSlope_pos _
    have hqa : q≤a*(1+q) := profile_le_slope_mul_one_add _
    have hscale : profileSlope t≤B.val*γ := by
      have hs := liftedParameter_slope t C
      have hu := profileSlope_lt_one (liftedParameter t C)
      dsimp only [C] at hs
      dsimp only [γ]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (profile_pos _)).mpr
      nlinarith [mul_nonneg (mul_nonneg B.property.le (profile_pos t).le)
        (sub_nonneg.mpr hu.le)]
    have hm := mul_le_mul_of_nonneg_left hqa (profileSlope_pos t).le
    have hn := mul_le_mul_of_nonneg_right hscale (mul_nonneg ha.le hq.le)
    have hz : 0≤γ*a*q := by positivity
    rw [liftedProfile,dite_eq_right hb,liftedProfileSlope,ite_eq_right hb]
    unfold largeLiftedProfile extendedLargeLiftedProfileSlope largeProfileSlopeArgument
    rw [extendedLiftedParameter_eq t C]
    change profileSlope t*(profile t*q/profile (liftedParameter t C))≤
      -(-profile t*a/profile (liftedParameter t C))*
        (1+(1+B.val)*(profile t*q/profile (liftedParameter t C)))
    have heq : profile t*q/profile (liftedParameter t C)=γ*q := by dsimp [γ]; ring
    have hea : -(-profile t*a/profile (liftedParameter t C))=γ*a := by dsimp [γ]; ring
    rw [heq,hea]
    have hh : profileSlope t*q≤a*(1+(1+B.val)*γ*q) := by
      nlinarith [profileSlope_lt_one t]
    have h := mul_le_mul_of_nonneg_left hh hγ.le
    convert h using 1 <;> ring

/-- Both source branches have the strict correct imaginary sign in
their strip. The coefficient is the already proved real
radial derivative, rather than an assumed sector estimate. -/
theorem complexLiftedProfile_negative_im_lower (t : ℝ)
    (B : {b : ℝ // 0<b}) {s : ℂ} (hs : 0 ≤ s.im)
    (hstrip : s.im ≤ Real.pi/12*min B.val 1) :
    (-liftedProfileSlope t B s.re)*s.im/2≤-(complexLiftedProfile t B s).im := by
  by_cases hb : B.val≤1
  · have hv : 0 ≤ s.im/B.val := div_nonneg hs B.property.le
    have hvstrip : s.im/B.val ≤ Real.pi/12 := by
      apply (div_le_iff₀ B.property).mpr
      simpa only [min_eq_left hb] using hstrip
    have hl := complexProfile_negative_im_lower (t-s.re/B.val) hv hvstrip
    have he : (t:ℂ)-s/(B.val:ℂ)=
        ((t-s.re/B.val:ℝ):ℂ)-Complex.I*(s.im/B.val:ℝ) := by
      apply Complex.ext <;> simp [Complex.div_re,Complex.div_im]
    rw [complexLiftedProfile,dite_eq_left hb,he,liftedProfileSlope,ite_eq_left hb,
      smallLiftedProfileSlope]
    convert hl using 1; ring
  · let C : {b : ℝ // 1≤b} := ⟨B.val,(lt_of_not_ge hb).le⟩
    have hvstrip : s.im ≤ Real.pi/12 := by
      simpa only [min_eq_right (lt_of_not_ge hb).le,mul_one] using hstrip
    have hl := complexProfile_negative_im_lower (liftedParameter t C-s.re) hs hvstrip
    have he : (liftedParameter t C:ℂ)-s=
        ((liftedParameter t C-s.re:ℝ):ℂ)-Complex.I*s.im := by
      apply Complex.ext <;> simp
    have hp := div_pos (profile_pos t) (profile_pos (liftedParameter t C))
    have hm := mul_le_mul_of_nonneg_left hl hp.le
    rw [complexLiftedProfile,dite_eq_right hb]
    change (-liftedProfileSlope t B s.re)*s.im/2≤
      -((profile t:ℂ)*complexProfile ((liftedParameter t C:ℂ)-s)/
        (profile (liftedParameter t C):ℂ)).im
    rw [he,liftedProfileSlope,ite_eq_right hb]
    unfold extendedLargeLiftedProfileSlope largeProfileSlopeArgument
    rw [extendedLiftedParameter_eq t C]
    simp only [Complex.div_ofReal_im,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,zero_mul]
    convert hm using 1 <;> ring

/-- An explicit version of the unperturbed scalar sector inequality
in the source. F₀ is used as a weight, without commuting it with P. -/
theorem complexLiftedProfile_weighted_sector (t : ℝ)
    (B : {b : ℝ // 0<b}) {s : ℂ} (hs : 0 ≤ s.im)
    (hstrip : s.im ≤ Real.pi/12*min B.val 1) :
    profileSlope t*liftedProfile t B s.re*s.im/2≤
      -(complexLiftedProfile t B s).im*
        (1+(1+B.val)*liftedProfile t B s.re) := by
  have h := complexLiftedProfile_negative_im_lower t B hs hstrip
  have hF : 0≤1+(1+B.val)*liftedProfile t B s.re := by
    have hq := liftedProfile_pos t B s.re
    exact add_nonneg zero_le_one
      (mul_nonneg (by linarith [B.property]) hq.le)
  have hm := mul_le_mul_of_nonneg_right h hF
  have hn := mul_le_mul_of_nonneg_right
    (liftedProfile_slope_sector_coefficient t B s.re) (div_nonneg hs (by norm_num : (0:ℝ)≤2))
  nlinarith only [hm,hn]

end HighDimPolya

end
end

/-! ## The primary translation parameter

We continue the squared radius as a complex polynomial to preserve
holomorphy. On the real axis it agrees with translation by σx in coordinate j.
The support bounds here concern the symbol q before the rational correction.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def primaryOffset (c h : ℝ) (ζ : ℂ) : ℂ := (c:ℂ)+2*(h:ℂ)*ζ+ζ^2

lemma primaryOffset_re (c h : ℝ) (ζ : ℂ) :
    (primaryOffset c h ζ).re=c+2*h*ζ.re+ζ.re^2-ζ.im^2 := by
  simp [primaryOffset,pow_two,Complex.mul_re,Complex.mul_im]
  ring

lemma primaryOffset_im (c h : ℝ) (ζ : ℂ) :
    (primaryOffset c h ζ).im=2*(h+ζ.re)*ζ.im := by
  simp [primaryOffset,pow_two,Complex.mul_re,Complex.mul_im]
  ring

def actualPrimaryOffset {d : ℕ} (E : ℝ) (r ξ : Ambient d)
    (j : Fin d) (σ : ℝ) : ℂ → ℂ :=
  primaryOffset (‖ξ+r‖^2-E) (σ*(ξ+r) j)

lemma actualPrimaryOffset_real {d : ℕ} (E x : ℝ) (r ξ : Ambient d)
    (j : Fin d) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    actualPrimaryOffset E r ξ j σ (x:ℂ)=
      ((‖ξ+(r+(σ*x) • EuclideanSpace.single j (1:ℝ))‖^2-E:ℝ):ℂ) := by
  have hs : σ^2=1 := by rcases hσ with rfl | rfl <;> norm_num
  have hu : ‖EuclideanSpace.single j (1:ℝ)‖=1 :=
    EuclideanSpace.orthonormal_single.norm_eq_one j
  rw [show ξ+(r+(σ*x) • EuclideanSpace.single j (1:ℝ))=
      (ξ+r)+(σ*x) • EuclideanSpace.single j (1:ℝ) by abel,
    norm_add_sq_real,inner_smul_right,EuclideanSpace.inner_single_right,
    norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
  unfold actualPrimaryOffset primaryOffset
  push_cast
  simp only [RCLike.conj_to_real,one_mul]
  have hs' : (σ:ℂ)^2=1 := by exact_mod_cast hs
  linear_combination -((x:ℂ)^2)*hs'

lemma primary_real_direction_bounds {n : ℕ} {h : ℝ}
    (hhlo : (1:ℝ)/40-1/1000≤h) (hhhi : h≤n+11/10+1/1000)
    {ζ : ℂ} (hζ : |ζ.re|≤1/1000) :
    (1:ℝ)/50≤h+ζ.re ∧ h+ζ.re≤n+2 := by
  constructor <;> linarith [(abs_le.mp hζ).1,(abs_le.mp hζ).2]

lemma primaryOffset_strip {n : ℕ} {c h : ℝ}
    (hhlo : (1:ℝ)/40-1/1000≤h) (hhhi : h≤n+11/10+1/1000)
    (B : {b : ℝ // 0<b}) (hB : (1:ℝ)/2≤B.val)
    {ζ : ℂ} (hζre : |ζ.re|≤1/1000)
    (hζim : |ζ.im|<Real.pi/(48*((n:ℝ)+2))) :
    |(primaryOffset c h ζ).im|<Real.pi/8*min B.val 1 := by
  have hdir := primary_real_direction_bounds hhlo hhhi hζre
  have hn : 0<(n:ℝ)+2 := by positivity
  have hmin : (1:ℝ)/2 ≤ min B.val 1 := le_min hB (by norm_num)
  rw [primaryOffset_im,abs_mul,abs_of_pos (by linarith [hdir.1] : 0<2*(h+ζ.re))]
  have hm := mul_lt_mul_of_pos_left hζim (by positivity : 0<2*((n:ℝ)+2))
  have he : 2*((n:ℝ)+2)*(Real.pi/(48*((n:ℝ)+2)))=Real.pi/24 := by
    field_simp
    ring
  rw [he] at hm
  have hb := mul_le_mul_of_nonneg_right
    (show 2*(h+ζ.re)≤2*((n:ℝ)+2) by linarith [hdir.2]) (abs_nonneg ζ.im)
  have hπ := Real.pi_pos
  nlinarith

/-- Holomorphy in the primary translation ζ. B is fixed and
real; the spectral threshold is not the variable in this theorem. -/
theorem primaryComplexProfile_holomorphic (t c h : ℝ) {n : ℕ}
    (hhlo : (1:ℝ)/40-1/1000≤h) (hhhi : h≤n+11/10+1/1000)
    (B : {b : ℝ // 0<b}) (hB : (1:ℝ)/2≤B.val) :
    DifferentiableOn ℂ (fun ζ => complexLiftedProfile t B (primaryOffset c h ζ))
      {ζ | |ζ.re|<1/1000 ∧ |ζ.im|<Real.pi/(48*((n:ℝ)+2))} := by
  intro ζ hζ
  have hs := primaryOffset_strip (c := c) hhlo hhhi B hB hζ.1.le hζ.2
  have hd : DifferentiableAt ℂ (primaryOffset c h) ζ := by
    unfold primaryOffset
    fun_prop
  have hl := (complexLiftedProfile_holomorphic t B) _ hs
  have hopen : IsOpen {s : ℂ | |s.im|<Real.pi/8*min B.val 1} :=
    isOpen_lt (Complex.continuous_im.abs) continuous_const
  exact ((hl.differentiableAt (hopen.mem_nhds hs)).comp ζ hd).differentiableWithinAt

lemma primaryOffset_sector_strip {n : ℕ} {c h : ℝ}
    (hhlo : (1:ℝ)/40-1/1000≤h) (hhhi : h≤n+11/10+1/1000)
    (B : {b : ℝ // 0<b}) (hB : (1:ℝ)/2≤B.val)
    {ζ : ℂ} (hζre : |ζ.re|≤1/1000) (hu : 0≤ζ.im)
    (hζim : ζ.im≤Real.pi/(48*((n:ℝ)+2))) :
    0 ≤ (primaryOffset c h ζ).im ∧
      (primaryOffset c h ζ).im≤Real.pi/12*min B.val 1 := by
  have hdir := primary_real_direction_bounds hhlo hhhi hζre
  have hn : 0<(n:ℝ)+2 := by positivity
  have hmin : (1:ℝ)/2 ≤ min B.val 1 := le_min hB (by norm_num)
  rw [primaryOffset_im]
  constructor
  · exact mul_nonneg (by linarith [hdir.1]) hu
  · have hm := mul_le_mul_of_nonneg_left hζim (by positivity : 0≤2*((n:ℝ)+2))
    have he : 2*((n:ℝ)+2)*(Real.pi/(48*((n:ℝ)+2)))=Real.pi/24 := by
      field_simp
      ring
    rw [he] at hm
    have hb := mul_le_mul_of_nonneg_right
      (show 2*(h+ζ.re)≤2*((n:ℝ)+2) by linarith [hdir.2]) hu
    nlinarith [Real.pi_pos]

/-- Unperturbed source-facing primary sector with an explicit
constant. There is no pointwise sign or trace estimate hypothesis. -/
theorem primaryComplexProfile_weighted_sector (t c h : ℝ) {n : ℕ}
    (hhlo : (1:ℝ)/40-1/1000≤h) (hhhi : h≤n+11/10+1/1000)
    (B : {b : ℝ // 0<b}) (hB : (1:ℝ)/2≤B.val)
    {ζ : ℂ} (hζre : |ζ.re|≤1/1000) (hu : 0≤ζ.im)
    (hζim : ζ.im≤Real.pi/(48*((n:ℝ)+2))) :
    profileSlope t*liftedProfile t B (primaryOffset c h ζ).re*ζ.im/50≤
      -(complexLiftedProfile t B (primaryOffset c h ζ)).im*
        (1+(1+B.val)*liftedProfile t B (primaryOffset c h ζ).re) := by
  have hstrip := primaryOffset_sector_strip (c := c) hhlo hhhi B hB hζre hu hζim
  have hl := complexLiftedProfile_weighted_sector t B hstrip.1 hstrip.2
  have hdir := primary_real_direction_bounds hhlo hhhi hζre
  have hi : ζ.im/25≤(primaryOffset c h ζ).im := by
    rw [primaryOffset_im]
    nlinarith only [mul_le_mul_of_nonneg_right hdir.1 hu]
  have hp := mul_nonneg (profileSlope_pos t).le
    (liftedProfile_pos t B (primaryOffset c h ζ).re).le
  have hm := mul_le_mul_of_nonneg_left hi hp
  nlinarith only [hm,hl]

def primaryRealOffset (c h x : ℝ) : ℝ := c+2*h*x+x^2

lemma primaryOffset_re_eq (c h : ℝ) (ζ : ℂ) :
    (primaryOffset c h ζ).re=primaryRealOffset c h ζ.re-ζ.im^2 := by
  rw [primaryOffset_re,primaryRealOffset]

/-- The unperturbed part of (sector), with exactly the source's
real-axis q_r and F₀=1+(1+B)q_r. In particular the -u² displacement
is not silently omitted from the real part of the complex radius. -/
theorem primaryComplexProfile_source_sector (t c h : ℝ) {n : ℕ}
    (hhlo : (1:ℝ)/40-1/1000≤h) (hhhi : h≤n+11/10+1/1000)
    (B : {b : ℝ // 0<b}) (hB : (1:ℝ)/2≤B.val)
    {ζ : ℂ} (hζre : |ζ.re|≤1/1000) (hu : 0≤ζ.im)
    (hζim : ζ.im≤Real.pi/(48*((n:ℝ)+2))) :
    let qᵣ := liftedProfile t B (primaryRealOffset c h ζ.re)
    let Q := complexLiftedProfile t B (primaryOffset c h ζ)
    ‖Q‖≤4*Real.exp 8*qᵣ ∧ qᵣ/2≤Q.re ∧
      profileSlope t*qᵣ*ζ.im/50≤Real.exp 8*(-Q.im)*(1+(1+B.val)*qᵣ) := by
  dsimp only
  let s := primaryOffset c h ζ
  let qᵣ := liftedProfile t B (primaryRealOffset c h ζ.re)
  let qₛ := liftedProfile t B s.re
  have hstrip := primaryOffset_sector_strip (c := c) hhlo hhhi B hB hζre hu hζim
  have hcomp := complexLiftedProfile_strip_comparison t B
    (show |s.im|≤Real.pi/12*min B.val 1 by rw [abs_of_nonneg hstrip.1]; exact hstrip.2)
  have hq : 0<qᵣ := liftedProfile_pos _ _ _
  have hqs : 0<qₛ := liftedProfile_pos _ _ _
  have hreal : qᵣ≤qₛ := by
    apply (strictAnti_liftedProfile t B).antitone
    dsimp only [s]
    rw [primaryOffset_re_eq]
    linarith [sq_nonneg ζ.im]
  have hu1 : ζ.im≤1 := by
    have hn : (0:ℝ)≤n := Nat.cast_nonneg _
    have hp : 0<48*((n:ℝ)+2) := by positivity
    have hb := (le_div_iff₀ hp).mp hζim
    nlinarith [Real.pi_lt_four]
  have hshift : qₛ≤Real.exp 8*qᵣ := by
    have hs := liftedProfile_backward_shift_le t B hB (primaryRealOffset c h ζ.re)
      (sq_nonneg ζ.im)
    have he := Real.exp_le_exp.mpr (show 8*ζ.im^2≤8 by nlinarith)
    have hm := mul_le_mul_of_nonneg_right he hq.le
    dsimp only [qₛ,s]
    rw [primaryOffset_re_eq]
    exact hs.trans hm
  have hsector := primaryComplexProfile_weighted_sector t c h hhlo hhhi B hB hζre hu hζim
  have hsign : 0≤-(complexLiftedProfile t B s).im := by
    have hs := complexLiftedProfile_negative_im_lower t B hstrip.1 hstrip.2
    exact le_trans (div_nonneg (mul_nonneg
      (neg_nonneg.mpr (liftedProfileSlope_neg t B s.re).le) hstrip.1) (by norm_num)) hs
  have hB0 : 0≤1+B.val := by linarith [B.property]
  have he1 : 1≤Real.exp 8 := by exact Real.one_le_exp (by norm_num)
  have hF : 1+(1+B.val)*qₛ≤Real.exp 8*(1+(1+B.val)*qᵣ) := by
    have hm := mul_le_mul_of_nonneg_left hshift hB0
    nlinarith only [he1,hm]
  have hm := mul_le_mul_of_nonneg_left hF hsign
  have hn := mul_le_mul_of_nonneg_left hreal (mul_nonneg (profileSlope_pos t).le hu)
  refine ⟨?_,?_,?_⟩
  · change ‖complexLiftedProfile t B s‖≤4*Real.exp 8*qᵣ
    exact hcomp.1.trans (by nlinarith only [hshift])
  · change qᵣ/2≤(complexLiftedProfile t B s).re
    nlinarith only [hreal,hcomp.2]
  · change profileSlope t*qᵣ*ζ.im/50≤
      Real.exp 8*(-(complexLiftedProfile t B s).im)*(1+(1+B.val)*qᵣ)
    change profileSlope t*qₛ*ζ.im/50≤
      -(complexLiftedProfile t B s).im*(1+(1+B.val)*qₛ) at hsector
    nlinarith only [hn,hsector,hm]

lemma actual_primary_direction_bounds {d n : ℕ} (r ξ : Ambient d)
    (j : Fin d) {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    (hslo : (n:ℝ)+1/40≤σ*ξ j) (hshi : σ*ξ j≤n+11/10)
    (hr : |r j|≤1/1000) :
    (1:ℝ)/40-1/1000≤σ*(ξ+r) j ∧ σ*(ξ+r) j≤n+11/10+1/1000 := by
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have he : |σ*r j|≤1/1000 := by
    rcases hσ with rfl | rfl <;> simpa using hr
  change (1:ℝ)/40-1/1000≤σ*(ξ j+r j) ∧ σ*(ξ j+r j)≤n+11/10+1/1000
  constructor <;> nlinarith [(abs_le.mp he).1,(abs_le.mp he).2]

/-- The same inequality for the d-dimensional translated
multiplier on a literal primary support, with either direction sign. -/
theorem actualPrimaryComplexProfile_weighted_sector {d n : ℕ}
    (E t : ℝ) (r ξ : Ambient d) (j : Fin d) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1)
    (hslo : (n:ℝ)+1/40≤σ*ξ j) (hshi : σ*ξ j≤n+11/10)
    (hr : |r j|≤1/1000) (B : {b : ℝ // 0<b}) (hB : (1:ℝ)/2≤B.val)
    {ζ : ℂ} (hζre : |ζ.re|≤1/1000) (hu : 0≤ζ.im)
    (hζim : ζ.im≤Real.pi/(48*((n:ℝ)+2))) :
    profileSlope t*liftedProfile t B (actualPrimaryOffset E r ξ j σ ζ).re*ζ.im/50≤
      -(complexLiftedProfile t B (actualPrimaryOffset E r ξ j σ ζ)).im*
        (1+(1+B.val)*liftedProfile t B (actualPrimaryOffset E r ξ j σ ζ).re) := by
  have hd := actual_primary_direction_bounds r ξ j hσ hslo hshi hr
  exact primaryComplexProfile_weighted_sector t _ _ hd.1 hd.2 B hB hζre hu hζim

theorem actualPrimaryComplexProfile_source_sector {d n : ℕ}
    (E t : ℝ) (r ξ : Ambient d) (j : Fin d) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1)
    (hslo : (n:ℝ)+1/40≤σ*ξ j) (hshi : σ*ξ j≤n+11/10)
    (hr : |r j|≤1/1000) (B : {b : ℝ // 0<b}) (hB : (1:ℝ)/2≤B.val)
    {ζ : ℂ} (hζre : |ζ.re|≤1/1000) (hu : 0≤ζ.im)
    (hζim : ζ.im≤Real.pi/(48*((n:ℝ)+2))) :
    let qᵣ := liftedProfile t B
      (‖ξ+(r+(σ*ζ.re) • EuclideanSpace.single j (1:ℝ))‖^2-E)
    let Q := complexLiftedProfile t B (actualPrimaryOffset E r ξ j σ ζ)
    ‖Q‖≤4*Real.exp 8*qᵣ ∧ qᵣ/2≤Q.re ∧
      profileSlope t*qᵣ*ζ.im/50≤Real.exp 8*(-Q.im)*(1+(1+B.val)*qᵣ) := by
  have hd := actual_primary_direction_bounds r ξ j hσ hslo hshi hr
  have hl := primaryComplexProfile_source_sector t (‖ξ+r‖^2-E) (σ*(ξ+r) j)
    hd.1 hd.2 B hB hζre hu hζim
  have he := congrArg Complex.re (actualPrimaryOffset_real E ζ.re r ξ j hσ)
  simp only [actualPrimaryOffset,primaryOffset_re,Complex.ofReal_re,
    Complex.ofReal_im] at he
  rw [show (0:ℝ)^2=0 by norm_num,sub_zero] at he
  dsimp only [primaryRealOffset] at hl
  rw [he] at hl
  exact hl

end HighDimPolya

end
end

/-! ## Complex derivative and measurable real-parameter branches -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
set_option backward.isDefEq.respectTransparency false

def complexLiftedProfileSlope (t : ℝ) (B : {b : ℝ // 0<b}) (s : ℂ) : ℂ :=
  if h : B.val≤1 then -complexProfileSlope ((t:ℂ)-s/(B.val:ℂ))/(B.val:ℂ)
  else -(profile t:ℂ)*complexProfileSlope ((liftedParameter t
    ⟨B.val,(lt_of_not_ge h).le⟩:ℂ)-s)/
      (profile (liftedParameter t ⟨B.val,(lt_of_not_ge h).le⟩):ℂ)

theorem hasDerivAt_complexLiftedProfile (t : ℝ) (B : {b : ℝ // 0<b})
    {s : ℂ} (hs : |s.im|<Real.pi/8*min B.val 1) :
    HasDerivAt (complexLiftedProfile t B) (complexLiftedProfileSlope t B s) s := by
  unfold complexLiftedProfile complexLiftedProfileSlope
  split
  · convert ((hasDerivAt_complexProfile
      (complex_lifted_small_argument_strip t B hs)).comp s
        (((hasDerivAt_id s).div_const (B.val:ℂ)).const_sub (t:ℂ))) using 1
    · rfl
    · ring
  · rename_i hb
    let C : {b : ℝ // 1≤b} := ⟨B.val,(lt_of_not_ge hb).le⟩
    convert ((((hasDerivAt_complexProfile
      (complex_lifted_large_argument_strip (liftedParameter t C) B hs)).comp s
        ((hasDerivAt_id s).const_sub (liftedParameter t C:ℂ))).const_mul
          (profile t:ℂ)).div_const (profile (liftedParameter t C):ℂ)) using 1
    · rfl
    · ring

lemma complexLiftedProfile_eq_piecewise (t : ℝ) (B : {b : ℝ // 0<b}) (s : ℂ) :
    complexLiftedProfile t B s=
      if B.val≤1 then complexProfile ((t:ℂ)-s/(B.val:ℂ))
      else (profile t:ℂ)*complexProfile ((extendedLiftedParameter t B.val:ℂ)-s)/
        (profile (extendedLiftedParameter t B.val):ℂ) := by
  unfold complexLiftedProfile
  split
  · rfl
  · rename_i hb
    rw [extendedLiftedParameter_eq t ⟨B.val,(lt_of_not_ge hb).le⟩]

lemma measurable_complexProfile : Measurable complexProfile := by
  unfold complexProfile
  exact (Complex.measurable_log.comp
    (measurable_const.add (Complex.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)))).div_const 4

lemma measurable_complexProfileSlope : Measurable complexProfileSlope := by
  unfold complexProfileSlope
  exact (Complex.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).div
    (measurable_const.add (Complex.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)))

lemma measurable_complexLiftedProfile {Y : Type*} [MeasurableSpace Y] (t : ℝ)
    (B : Y → {b : ℝ // 0<b}) (s : Y → ℂ)
    (hB : Measurable (fun x => (B x).val)) (hs : Measurable s) :
    Measurable (fun x => complexLiftedProfile t (B x) (s x)) := by
  simp_rw [complexLiftedProfile_eq_piecewise]
  have hBc := Complex.continuous_ofReal.measurable.comp hB
  have hu := Complex.continuous_ofReal.measurable.comp
    ((measurable_extendedLiftedParameter t).comp hB)
  have hp := Complex.continuous_ofReal.measurable.comp
    (continuous_profile.measurable.comp ((measurable_extendedLiftedParameter t).comp hB))
  exact (measurable_complexProfile.comp (measurable_const.sub (hs.div hBc))).ite
    (measurableSet_le hB measurable_const)
    ((measurable_const.mul (measurable_complexProfile.comp (hu.sub hs))).div hp)

lemma measurable_complexLiftedProfileSlope {Y : Type*} [MeasurableSpace Y] (t : ℝ)
    (B : Y → {b : ℝ // 0<b}) (s : Y → ℂ)
    (hB : Measurable (fun x => (B x).val)) (hs : Measurable s) :
    Measurable (fun x => complexLiftedProfileSlope t (B x) (s x)) := by
  have he (b : {b : ℝ // 0<b}) (z : ℂ) :
      complexLiftedProfileSlope t b z=
        if b.val≤1 then -complexProfileSlope ((t:ℂ)-z/(b.val:ℂ))/(b.val:ℂ)
        else -(profile t:ℂ)*complexProfileSlope ((extendedLiftedParameter t b.val:ℂ)-z)/
          (profile (extendedLiftedParameter t b.val):ℂ) := by
    unfold complexLiftedProfileSlope
    split
    · rfl
    · rename_i hb
      rw [extendedLiftedParameter_eq t ⟨b.val,(lt_of_not_ge hb).le⟩]
  simp_rw [he]
  have hBc := Complex.continuous_ofReal.measurable.comp hB
  have hu := Complex.continuous_ofReal.measurable.comp
    ((measurable_extendedLiftedParameter t).comp hB)
  have hp := Complex.continuous_ofReal.measurable.comp
    (continuous_profile.measurable.comp ((measurable_extendedLiftedParameter t).comp hB))
  exact ((measurable_complexProfileSlope.comp (measurable_const.sub (hs.div hBc))).neg.div hBc).ite
    (measurableSet_le hB measurable_const)
    ((measurable_const.mul (measurable_complexProfileSlope.comp (hu.sub hs))).div hp)

end HighDimPolya

end
end

/-! ## Passing locally dominated complex symbols to Lp paths

The quadratic remainder is proved from Cauchy's estimate, twice
using the mean value theorem on a real segment in the complex plane.
No differentiability of the Lp path is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Filter Metric Set
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false

lemma complex_taylor_of_local_bound {f : ℂ → ℂ} {u z : ℂ} {R G : ℝ}
    (hR : 0<R) (hd : DifferentiableOn ℂ f (ball u (4*R)))
    (hb : ∀ w ∈ ball u (4*R), ‖f w‖≤G) (hz : ‖z-u‖<R) :
    ‖f z-f u-(z-u)*deriv f u‖≤(2*G/R^2)*‖z-u‖^2 := by
  have hdu : u ∈ ball u (4*R) := mem_ball_self (by positivity)
  have hzR : z ∈ ball u R := mem_ball_iff_norm.mpr hz
  have huR : u ∈ ball u R := mem_ball_self hR
  have hseg : segment ℝ u z ⊆ ball u R := (convex_ball u R).segment_subset huR hzR
  have hlarge : ball u R ⊆ ball u (4*R) := ball_subset_ball (by linarith)
  have hder := hd.deriv isOpen_ball
  have hsecond (w : ℂ) (hw : w ∈ segment ℝ u z) :
      ‖deriv (deriv f) w‖≤2*G/R^2 := by
    have hwR : ‖w-u‖<R := mem_ball_iff_norm.mp (hseg hw)
    have hcl : closedBall w R ⊆ ball u (4*R) := by
      intro v hv
      have hvR : ‖v-w‖≤R := mem_closedBall_iff_norm.mp hv
      have hn := norm_add_le (v-w) (w-u)
      rw [sub_add_sub_cancel] at hn
      apply mem_ball_iff_norm.mpr
      linarith
    have hi := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      2 hR (hd.diffContOnCl_ball hcl)
      (fun v hv => hb v (hcl (sphere_subset_closedBall hv)))
    simpa [iteratedDeriv_succ,iteratedDeriv_zero] using hi
  have hfirst (w : ℂ) (hw : w ∈ segment ℝ u z) :
      ‖deriv f w-deriv f u‖≤(2*G/R^2)*‖z-u‖ := by
    have hm := (convex_segment u z).norm_image_sub_le_of_norm_deriv_le
      (fun v hv => (hder v (hlarge (hseg hv))).differentiableAt
        (isOpen_ball.mem_nhds (hlarge (hseg hv)))) hsecond
      (left_mem_segment ℝ u z) hw
    have hn := norm_sub_le_of_mem_segment hw
    have hG : 0≤G := (norm_nonneg (f u)).trans (hb u hdu)
    exact hm.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  let F (w : ℂ) := f w-f u-(w-u)*deriv f u
  have hF (w : ℂ) (hw : w ∈ segment ℝ u z) :
      HasDerivAt F (deriv f w-deriv f u) w := by
    have hf := ((hd w (hlarge (hseg hw))).differentiableAt
      (isOpen_ball.mem_nhds (hlarge (hseg hw)))).hasDerivAt
    convert (hf.sub_const (f u)).sub
      (((hasDerivAt_id w).sub_const u).mul_const (deriv f u)) using 1
    · rfl
    · simp
  have hm := (convex_segment u z).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hF w hw).hasDerivWithinAt) hfirst
    (left_mem_segment ℝ u z) (right_mem_segment ℝ u z)
  simpa [F,pow_two,mul_assoc] using hm

lemma complex_lp_hasDerivAt_of_local_taylor {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℂ → X → ℂ) (f' G : X → ℂ) (Q : ℂ → Lp ℂ p μ)
    (D B : Lp ℂ p μ) (u : ℂ) {R : ℝ} (hR : 0<R)
    (hQ : ∀ z,(Q z : X → ℂ)=ᵐ[μ] f z)
    (hD : (D : X → ℂ)=ᵐ[μ] f') (hB : (B : X → ℂ)=ᵐ[μ] G)
    (hb : ∀ z x, ‖z-u‖<R →
      ‖f z x-f u x-(z-u)*f' x‖≤‖G x‖*‖z-u‖^2) :
    HasDerivAt Q D u := by
  have hn (z : ℂ) (hz : ‖z-u‖<R) :
      ‖Q z-Q u-(z-u) • D‖≤‖z-u‖^2*‖B‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (Q z-Q u) ((z-u) • D),
      Lp.coeFn_sub (Q z) (Q u),Lp.coeFn_smul (z-u) D,hQ z,hQ u,hD,hB]
      with x hs ht hm hz' hu hd hg
    rw [hs,Pi.sub_apply,ht,Pi.sub_apply,hm,Pi.smul_apply,hz',hu,hd,hg,smul_eq_mul]
    simpa only [mul_comm] using hb z x hz
  apply HasDerivAt.of_isLittleO
  have hbig : (fun z => Q z-Q u-(z-u) • D) =O[𝓝 u]
      (fun z : ℂ => ‖z-u‖^2) := by
    apply Asymptotics.IsBigO.of_bound ‖B‖
    filter_upwards [ball_mem_nhds u hR] with z hz
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖z-u‖),mul_comm] using
      hn z (mem_ball_iff_norm.mp hz)
  exact hbig.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub u (by norm_num : 1<2))

theorem complex_lp_differentiableAt_of_local_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ℂ → X → ℂ) (f' G : X → ℂ) (Q : ℂ → Lp ℂ p μ)
    (u : ℂ) {R : ℝ} (hR : 0<R)
    (hQ : ∀ z,(Q z : X → ℂ)=ᵐ[μ] f z)
    (hG : MemLp G p μ) (hm : AEStronglyMeasurable f' μ)
    (hd : ∀ x,DifferentiableOn ℂ (fun z => f z x) (ball u (4*R)))
    (hdu : ∀ x,HasDerivAt (fun z => f z x) (f' x) u)
    (hb : ∀ z x,z ∈ ball u (4*R) → ‖f z x‖≤‖G x‖) :
    DifferentiableAt ℂ Q u := by
  have hcl : closedBall u R ⊆ ball u (4*R) :=
    fun z hz => mem_ball_iff_norm.mpr
      ((mem_closedBall_iff_norm.mp hz).trans_lt (by linarith))
  have hder (x : X) : ‖f' x‖≤R⁻¹*‖G x‖ := by
    rw [← (hdu x).deriv]
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
      ((hd x).diffContOnCl_ball hcl)
      (fun z hz => hb z x (hcl (sphere_subset_closedBall hz)))
    simpa only [div_eq_mul_inv,mul_comm] using h
  have hD : MemLp f' p μ := hG.of_le_mul hm (Eventually.of_forall hder)
  let D := hD.toLp f'
  let B := (2/R^2:ℂ) • hG.toLp G
  have hB : (B : X → ℂ)=ᵐ[μ] fun x => (2/R^2:ℂ)*G x := by
    filter_upwards [Lp.coeFn_smul (2/R^2:ℂ) (hG.toLp G),MemLp.coeFn_toLp hG]
      with x hx hy
    rw [hx,Pi.smul_apply,hy,smul_eq_mul]
  apply (complex_lp_hasDerivAt_of_local_taylor μ f f'
    (fun x => (2/R^2:ℂ)*G x) Q D B u hR hQ (MemLp.coeFn_toLp hD) hB ?_).differentiableAt
  intro z x hz
  have h := complex_taylor_of_local_bound hR (hd x) (fun w hw => hb w x hw) hz
  rw [(hdu x).deriv] at h
  have hc : ‖(2/R^2:ℂ)‖=2/R^2 := by
    rw [norm_div,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  rw [norm_mul,hc]
  convert h using 1; ring

end HighDimPolya

end
end

/-! ## The primary multiplier as a holomorphic L²/L∞ path

The real primary weight is squared, as in the manuscript. Only s is
complexified; B is the gradient lift weight. A canonical
coordinate clamp extends the path outside its analytic strip.
On the entire open strip the extension is exactly the raw symbol.
This module treats gamma=0; no rational perturbation is claimed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Filter Metric Set
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false

def primaryStripHeight (n : ℕ) : ℝ := Real.pi/(96*((n:ℝ)+2))

lemma primaryStripHeight_pos (n : ℕ) : 0<primaryStripHeight n := by
  unfold primaryStripHeight
  positivity

lemma primaryStripHeight_le_one (n : ℕ) : primaryStripHeight n≤1 := by
  unfold primaryStripHeight
  apply (div_le_iff₀ (by positivity : 0<96*((n:ℝ)+2))).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) n,Real.pi_lt_four]

def primaryStrip (n : ℕ) : Set ℂ :=
  {z | |z.re|<1/1000 ∧ |z.im|<primaryStripHeight n}

lemma primaryStrip_isOpen (n : ℕ) : IsOpen (primaryStrip n) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

def primaryClip (n : ℕ) (z : ℂ) : ℂ :=
  ⟨max (-(1/1000)) (min (1/1000) z.re),
    max (-primaryStripHeight n) (min (primaryStripHeight n) z.im)⟩

lemma primaryClip_bounds (n : ℕ) (z : ℂ) :
    |(primaryClip n z).re|≤1/1000 ∧
      |(primaryClip n z).im|≤primaryStripHeight n := by
  change |max (-(1/1000)) (min (1/1000) z.re)|≤1/1000 ∧
    |max (-primaryStripHeight n) (min (primaryStripHeight n) z.im)|≤primaryStripHeight n
  constructor <;> apply abs_le.mpr
  · exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _,max_le (by linarith [primaryStripHeight_pos n]) (min_le_left _ _)⟩

lemma primaryClip_eq {n : ℕ} {z : ℂ} (hz : z ∈ primaryStrip n) :
    primaryClip n z=z := by
  apply Complex.ext <;> dsimp [primaryClip]
  · rw [min_eq_right (abs_lt.mp hz.1).2.le,max_eq_right (abs_lt.mp hz.1).1.le]
  · rw [min_eq_right (abs_lt.mp hz.2).2.le,max_eq_right (abs_lt.mp hz.2).1.le]

structure PrimaryProfileData (d K n : ℕ) where
  E : ℝ
  t : ℝ
  R : ℝ
  e : Fin K → Fin d
  he : Function.Injective e
  hscale : 2 ≤ R^2*profileRatio t
  r : Ambient d
  j : Fin d
  σ : ℝ
  hσ : σ=1 ∨ σ=-1
  b : Ambient d → ℝ
  hb : Measurable b
  hb_bound : ∀ ξ,|b ξ|≤1
  hr : |r j|≤1/1000
  support : ∀ ξ,b ξ≠0 →
    (n:ℝ)+1/40≤σ*ξ j ∧ σ*ξ j≤n+11/10

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def B (ξ : Ambient d) : {b : ℝ // 0<b} :=
  ⟨gradientLiftWeight D.R D.e ξ,gradientLiftWeight_pos D.R D.e ξ⟩

def raw (z : ℂ) (ξ : Ambient d) : ℂ :=
  (D.b ξ:ℂ)^2*complexLiftedProfile D.t (D.B ξ)
    (actualPrimaryOffset D.E D.r ξ D.j D.σ z)

def extension (z : ℂ) (ξ : Ambient d) : ℂ := D.raw (primaryClip n z) ξ

def slope (z : ℂ) (ξ : Ambient d) : ℂ :=
  (D.b ξ:ℂ)^2*complexLiftedProfileSlope D.t (D.B ξ)
    (actualPrimaryOffset D.E D.r ξ D.j D.σ z)*
      (2*(D.σ*(ξ+D.r) D.j:ℝ)+2*z)

lemma raw_real (x : ℝ) (ξ : Ambient d) :
    D.raw (x:ℂ) ξ=(D.b ξ:ℂ)^2*
      (liftedTrialSymbol D.E D.t D.R D.e
        (D.r+(D.σ*x) • EuclideanSpace.single D.j (1:ℝ)) ξ:ℂ) := by
  unfold raw
  rw [actualPrimaryOffset_real _ _ _ _ _ D.hσ,complexLiftedProfile_ofReal]
  rfl

lemma extension_eq {z : ℂ} (hz : z ∈ primaryStrip n) :
    D.extension z=D.raw z := by
  change D.raw (primaryClip n z)=D.raw z
  rw [primaryClip_eq hz]

lemma measurable_offset (z : ℂ) :
    Measurable (fun ξ => actualPrimaryOffset D.E D.r ξ D.j D.σ z) := by
  unfold actualPrimaryOffset primaryOffset
  have hc : Measurable (fun ξ : Ambient d => (‖ξ+D.r‖^2-D.E:ℝ)) := by fun_prop
  have hh : Measurable (fun ξ : Ambient d => D.σ*(ξ+D.r) D.j) := by
    exact (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) D.j).comp
      (continuous_id.add continuous_const)).measurable)
  exact ((Complex.continuous_ofReal.measurable.comp hc).add
    ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hh)).mul
      measurable_const)).add measurable_const

lemma measurable_raw (z : ℂ) : Measurable (D.raw z) := by
  exact ((Complex.continuous_ofReal.measurable.comp D.hb).pow_const 2).mul
    (measurable_complexLiftedProfile D.t D.B _ (continuous_gradientLiftWeight D.R D.e).measurable
      (D.measurable_offset z))

lemma measurable_slope (z : ℂ) : Measurable (D.slope z) := by
  have hh : Measurable (fun ξ : Ambient d => D.σ*(ξ+D.r) D.j) := by
    exact measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) D.j).comp
      (continuous_id.add continuous_const)).measurable
  exact (((Complex.continuous_ofReal.measurable.comp D.hb).pow_const 2).mul
    (measurable_complexLiftedProfileSlope D.t D.B _ (continuous_gradientLiftWeight D.R D.e).measurable
      (D.measurable_offset z))).mul
    ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hh)).add measurable_const)

lemma offset_narrow_strip {ξ : Ambient d} (hb : D.b ξ≠0) {z : ℂ}
    (hzre : |z.re|≤1/1000) (hzim : |z.im|≤primaryStripHeight n) :
    |(actualPrimaryOffset D.E D.r ξ D.j D.σ z).im|≤Real.pi/12*min (D.B ξ).val 1 := by
  have hs := D.support ξ hb
  have hh := actual_primary_direction_bounds D.r ξ D.j D.hσ hs.1 hs.2 D.hr
  have hdir := primary_real_direction_bounds hh.1 hh.2 hzre
  have hm : (1:ℝ)/2 ≤ min (D.B ξ).val 1 :=
    le_min (gradientLiftWeight_half_le _ _ _) (by norm_num)
  change |(primaryOffset _ _ z).im|≤_
  rw [primaryOffset_im,abs_mul,abs_of_pos (by linarith [hdir.1] : 0<2*(D.σ*(ξ+D.r) D.j+z.re))]
  have hi := mul_le_mul_of_nonneg_left hzim (by positivity : 0≤2*((n:ℝ)+2))
  have he : 2*((n:ℝ)+2)*primaryStripHeight n=Real.pi/48 := by
    unfold primaryStripHeight
    field_simp
    ring
  rw [he] at hi
  have hh' := mul_le_mul_of_nonneg_right
    (show 2*(D.σ*(ξ+D.r) D.j+z.re)≤2*((n:ℝ)+2) by linarith [hdir.2]) (abs_nonneg z.im)
  nlinarith [Real.pi_pos]

lemma raw_hasDerivAt {ξ : Ambient d} {z : ℂ} (hz : z ∈ primaryStrip n) :
    HasDerivAt (fun w => D.raw w ξ) (D.slope z ξ) z := by
  by_cases hb : D.b ξ=0
  · simp only [raw,slope,hb,Complex.ofReal_zero,zero_pow (by norm_num : 2≠0),zero_mul]
    exact hasDerivAt_const z 0
  · have hs := D.offset_narrow_strip hb hz.1.le hz.2.le
    have hmin : 0 < min (D.B ξ).val 1 := lt_min (D.B ξ).property (by norm_num)
    have hs' := hs.trans_lt (mul_lt_mul_of_pos_right
      (by linarith [Real.pi_pos] : Real.pi/12<Real.pi/8) hmin)
    have ho : HasDerivAt (actualPrimaryOffset D.E D.r ξ D.j D.σ)
        (2*(D.σ*(ξ+D.r) D.j:ℝ)+2*z) z := by
      unfold actualPrimaryOffset primaryOffset
      convert (((hasDerivAt_id z).const_mul (2*((D.σ*(ξ+D.r) D.j:ℝ):ℂ))).add
        ((hasDerivAt_id z).pow 2)).const_add ((‖ξ+D.r‖^2-D.E:ℝ):ℂ) using 1
      · funext w
        simp only [Pi.add_apply,Pi.pow_apply,id_eq]
        ring
      · simp
    convert (((hasDerivAt_complexLiftedProfile D.t (D.B ξ) hs').comp z ho).const_mul
      ((D.b ξ:ℂ)^2)) using 1
    · rfl
    · unfold slope
      ring

lemma extension_hasDerivAt {ξ : Ambient d} {z : ℂ} (hz : z ∈ primaryStrip n) :
    HasDerivAt (fun w => D.extension w ξ) (D.slope z ξ) z := by
  apply (D.raw_hasDerivAt hz).congr_of_eventuallyEq
  filter_upwards [(primaryStrip_isOpen n).mem_nhds hz] with w hw
  exact congrFun (D.extension_eq hw) ξ

def boundConstant (_ : PrimaryProfileData d K n) : ℝ := 4*Real.exp (8*((n:ℝ)+3))

lemma extension_norm_bound (z : ℂ) (ξ : Ambient d) :
    ‖D.extension z ξ‖≤D.boundConstant*liftedTrialSymbol D.E D.t D.R D.e D.r ξ := by
  by_cases hb : D.b ξ=0
  · simp only [extension,raw,hb,Complex.ofReal_zero,zero_pow (by norm_num : 2≠0),zero_mul,norm_zero]
    exact mul_nonneg (by unfold boundConstant; positivity) (liftedTrialSymbol_pos _ _ _ _ _ _).le
  · let w := primaryClip n z
    let c := ‖ξ+D.r‖^2-D.E
    let h := D.σ*(ξ+D.r) D.j
    have hw := primaryClip_bounds n z
    have hs := D.offset_narrow_strip hb hw.1 hw.2
    have hn := (complexLiftedProfile_strip_comparison D.t (D.B ξ) hs).1
    have hh := D.support ξ hb
    have hh' := actual_primary_direction_bounds D.r ξ D.j D.hσ hh.1 hh.2 D.hr
    change (1:ℝ)/40-1/1000≤h ∧ h≤n+11/10+1/1000 at hh'
    have hdir := primary_real_direction_bounds hh'.1 hh'.2 hw.1
    have hreal : c-((n:ℝ)+3)≤(primaryOffset c h w).re := by
      have hu : |w.im|≤1 := hw.2.trans (primaryStripHeight_le_one n)
      have hx : |w.re|≤1/1000 := hw.1
      have hhpos : 0<h := by linarith [hh'.1]
      have hhhi : h≤(n:ℝ)+2 := by linarith [hh'.2]
      have hp := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hhpos.le
      have hp' := mul_le_mul_of_nonneg_right hhhi (by norm_num : (0:ℝ)≤1/1000)
      have hsq : w.im^2≤1 := by nlinarith [(abs_le.mp hu).1,(abs_le.mp hu).2]
      rw [primaryOffset_re]
      nlinarith [sq_nonneg w.re,Nat.cast_nonneg (α := ℝ) n]
    have hq := (strictAnti_liftedProfile D.t (D.B ξ)).antitone hreal
    have hshift := liftedProfile_backward_shift_le D.t (D.B ξ)
      (gradientLiftWeight_half_le _ _ _) c (by positivity : 0≤(n:ℝ)+3)
    have hb2 : ‖(D.b ξ:ℂ)^2‖≤1 := by
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
      nlinarith [D.hb_bound ξ,abs_nonneg (D.b ξ)]
    change ‖(D.b ξ:ℂ)^2*complexLiftedProfile D.t (D.B ξ) (primaryOffset c h w)‖≤_
    rw [norm_mul]
    have hm := mul_le_mul_of_nonneg_right hb2
      (norm_nonneg (complexLiftedProfile D.t (D.B ξ) (primaryOffset c h w)))
    change ‖complexLiftedProfile D.t (D.B ξ) (primaryOffset c h w)‖≤
      4*liftedProfile D.t (D.B ξ) (primaryOffset c h w).re at hn
    change liftedProfile D.t (D.B ξ) (primaryOffset c h w).re≤
      liftedProfile D.t (D.B ξ) (c-((n:ℝ)+3)) at hq
    change _≤4*Real.exp (8*((n:ℝ)+3))*liftedProfile D.t (D.B ξ) c
    nlinarith only [hm,hn,hq,hshift]

lemma base_memLp_two :
    MemLp (fun ξ => (liftedTrialSymbol D.E D.t D.R D.e D.r ξ:ℂ))
      2 (angularFrequencyMeasure d) :=
  shiftedTest_memLp_two D.E D.t D.R D.e D.he D.hscale D.r LipschitzWith.id rfl

lemma base_memLp_top :
    MemLp (fun ξ => (liftedTrialSymbol D.E D.t D.R D.e D.r ξ:ℂ))
      ⊤ (angularFrequencyMeasure d) :=
  shiftedTest_memLp_top D.E D.t D.R D.e D.r LipschitzWith.id rfl

lemma extension_memLp {p : ℝ≥0∞}
    (hbase : MemLp (fun ξ => (liftedTrialSymbol D.E D.t D.R D.e D.r ξ:ℂ))
      p (angularFrequencyMeasure d)) (z : ℂ) :
    MemLp (D.extension z) p (angularFrequencyMeasure d) := by
  apply hbase.of_le_mul (D.measurable_raw (primaryClip n z)).aestronglyMeasurable
    (c := D.boundConstant)
  apply Eventually.of_forall
  intro ξ
  simpa only [extension,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (liftedTrialSymbol_pos _ _ _ _ _ _)] using D.extension_norm_bound z ξ

def lp {p : ℝ≥0∞}
    (hbase : MemLp (fun ξ => (liftedTrialSymbol D.E D.t D.R D.e D.r ξ:ℂ))
      p (angularFrequencyMeasure d)) (z : ℂ) : Lp ℂ p (angularFrequencyMeasure d) :=
  (D.extension_memLp hbase z).toLp _

theorem lp_holomorphic {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hbase : MemLp (fun ξ => (liftedTrialSymbol D.E D.t D.R D.e D.r ξ:ℂ))
      p (angularFrequencyMeasure d)) :
    DifferentiableOn ℂ (D.lp hbase) (primaryStrip n) := by
  intro z hz
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (primaryStrip_isOpen n) z hz
  have hR : 0<ε/4 := by positivity
  have hball' : ball z (4*(ε/4)) ⊆ primaryStrip n := by
    rw [show 4*(ε/4)=ε by ring]
    exact hball
  let G (ξ : Ambient d) : ℂ := (D.boundConstant:ℂ)*
    (liftedTrialSymbol D.E D.t D.R D.e D.r ξ:ℂ)
  have hG : MemLp G p (angularFrequencyMeasure d) := hbase.const_mul _
  have hb (w : ℂ) (ξ : Ambient d) (_ : w ∈ ball z (4*(ε/4))) :
      ‖D.extension w ξ‖≤‖G ξ‖ := by
    have hc : 0<D.boundConstant := by unfold boundConstant; positivity
    simpa only [G,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,
      abs_of_pos (liftedTrialSymbol_pos _ _ _ _ _ _)] using D.extension_norm_bound w ξ
  exact (complex_lp_differentiableAt_of_local_bound (angularFrequencyMeasure d)
    D.extension (D.slope z) G (D.lp hbase) z hR (fun _ => MemLp.coeFn_toLp _)
    hG (D.measurable_slope z).aestronglyMeasurable
    (fun ξ w hw => (D.extension_hasDerivAt (hball' hw)).differentiableAt.differentiableWithinAt)
    (fun _ => D.extension_hasDerivAt hz) hb).differentiableWithinAt

theorem lp_two_holomorphic : DifferentiableOn ℂ (D.lp D.base_memLp_two) (primaryStrip n) :=
  D.lp_holomorphic D.base_memLp_two

theorem lp_top_holomorphic : DifferentiableOn ℂ (D.lp D.base_memLp_top) (primaryStrip n) :=
  D.lp_holomorphic D.base_memLp_top

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Higher weighted powers of the primary profile

The profile is the gradient-lifted q_B. Its fixed polynomial
weights and arbitrary positive integral powers have exponentially
small primary-band mass. This module does not assert the supremum
over real shifts or the matrix translation-difference estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

lemma liftedProfile_power_shell (t : ℝ) (B : {b : ℝ // 0<b})
    (hB : (1:ℝ)/2≤B.val) (s : ℝ) {k : ℕ} (hk : 1≤k) :
    liftedProfile t B s^k ≤ liftedEnvelopeConstant t^k*
      Real.exp ((4*(k:ℝ)/profileRatio t)*B.val)*fixedPowerShell k s := by
  have hp := pow_le_pow_left₀ (liftedProfile_pos t B s).le
    (liftedProfile_radial_envelope t B hB s) k
  rw [mul_pow,mul_pow,← Real.exp_natCast_mul] at hp
  have hs : radialShellEnvelope s^k ≤ fixedPowerShell k s := by
    unfold radialShellEnvelope fixedPowerShell
    rw [mul_pow,← Real.exp_natCast_mul]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    have hkR : (1:ℝ)≤k := by exact_mod_cast hk
    nlinarith only [hkR,le_max_right s 0]
  have hh := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (pow_nonneg (liftedEnvelopeConstant_pos t).le k)
      (Real.exp_pos ((k:ℝ)*(4*B.val/profileRatio t))).le)
  apply hp.trans
  convert hh using 1
  congr 2
  congr 1
  ring

lemma liftedProfile_weighted_power_shell (t : ℝ) (B : {b : ℝ // 0<b})
    (hB : (1:ℝ)/2≤B.val) (s : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k) :
    (1+B.val)^M*(1+|s|)^N*liftedProfile t B s^k ≤
      liftedEnvelopeConstant t^k*Real.exp (((M:ℝ)+4*(k:ℝ)/profileRatio t)*B.val)*
        fixedPowerShell (N+k) s := by
  have hBpow := pow_le_pow_left₀ (by positivity : 0≤1+B.val)
    (by simpa only [add_comm] using Real.add_one_le_exp B.val) M
  rw [← Real.exp_natCast_mul] at hBpow
  have hq := liftedProfile_power_shell t B hB s hk
  have hm := mul_le_mul (mul_le_mul_of_nonneg_right hBpow (by positivity : 0≤(1+|s|)^N))
    hq (pow_nonneg (liftedProfile_pos t B s).le k)
      (mul_nonneg (Real.exp_pos _).le (by positivity : 0≤(1+|s|)^N))
  apply hm.trans_eq
  unfold fixedPowerShell
  rw [pow_add]
  calc
    _ = liftedEnvelopeConstant t^k*
        Real.exp ((M:ℝ)*B.val+(4*(k:ℝ)/profileRatio t)*B.val)*
          ((1+|s|)^N*(1+|s|)^k*Real.exp (-4*max s 0)) := by
      rw [Real.exp_add]; ring
    _ = _ := by congr 2; congr 1; ring

def primaryPowerLift {K : ℕ} (hK : 1≤K) (z : Ambient K) : {b : ℝ // 0<b} :=
  ⟨1/2+‖z‖^2/(K:ℝ),by positivity⟩

lemma primaryPowerLift_half {K : ℕ} (hK : 1≤K) (z : Ambient K) :
    (1:ℝ)/2≤(primaryPowerLift hK z).val := by
  dsimp [primaryPowerLift]
  exact le_add_of_nonneg_right (by positivity)

/-- The chart lift is exactly the manuscript’s actual gradient lift at
R = sqrt(K/2), for the selected ambient coordinates. -/
lemma primaryPowerLift_eq_actual {n J K : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (ξ : Ambient (n+((J+1)+K))) :
    primaryPowerLift hK (primarySupportFrame e he ξ).1.1 =
      ⟨gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
        (fun i => e (Fin.natAdd (J+1) i)) ξ,
        gradientLiftWeight_pos _ _ ξ⟩ := by
  apply Subtype.ext
  change 1/2+‖(primarySupportFrame e he ξ).1.1‖^2/(K:ℝ) =
    gradientLiftWeight (Real.sqrt ((K:ℝ)/2)) (fun i => e (Fin.natAdd (J+1) i)) ξ
  rw [gradientLiftWeight_source (by omega : 0<K)]
  rw [primarySupportFrame_lift_selection]

/-- The profile inside the retained-coordinate integral is the
actual ambient trial symbol at zero real translation. -/
lemma primaryPowerProfile_eq_actual {n J K : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (p t : ℝ) (ξ : Ambient (n+((J+1)+K))) :
    liftedProfile t (primaryPowerLift hK (primarySupportFrame e he ξ).1.1)
      (‖(primarySupportFrame e he ξ).2‖^2-p+‖(primarySupportFrame e he ξ).1.2‖^2+
        ‖(primarySupportFrame e he ξ).1.1‖^2) =
      liftedTrialSymbol p t (Real.sqrt ((K:ℝ)/2))
        (fun i => e (Fin.natAdd (J+1) i)) 0 ξ := by
  rw [primaryPowerLift_eq_actual]
  unfold liftedTrialSymbol
  rw [add_zero]
  congr 1
  have hn := primarySupportFrame_norm_sq e he ξ
  linarith only [hn]

def primaryPowerMassConstant (t : ℝ) (M N k : ℕ) : ℝ :=
  liftedEnvelopeConstant t^k*Real.exp (((M:ℝ)+4*(k:ℝ)/profileRatio t)/2)*
    (2*fixedPowerShellMass (N+k)*Real.exp (1/4+(M:ℝ)+4*(k:ℝ)/profileRatio t))

lemma primaryPowerMassConstant_nonneg (t : ℝ) (M N k : ℕ) :
    0≤primaryPowerMassConstant t M N k := by
  unfold primaryPowerMassConstant
  exact mul_nonneg (mul_nonneg (pow_nonneg (liftedEnvelopeConstant_pos t).le k)
    (Real.exp_pos _).le) (mul_nonneg (mul_nonneg (by norm_num)
      (fixedPowerShellMass_nonneg _)) (Real.exp_pos _).le)

set_option maxHeartbeats 300000 in
/-- Q_B powers, with both fixed B and radial polynomial weights.
All constants depend only on t and the fixed exponents. -/
theorem primaryBand_profile_weighted_power_mass {n J K m : ℕ} (hn : 0<n) (hK : 1≤K)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1)) (hr : |r (Fin.last J)|≤1/1000) :
    (∫ u in primaryBandBox J m σ r,∫ z : Ambient K,∫ y : Ambient n,
      let s := ‖y‖^2-((n+((J+1)+K):ℕ):ℝ)/2+‖u‖^2+‖z‖^2
      (1+(primaryPowerLift hK z).val)^M*(1+|s|)^N*
        liftedProfile t (primaryPowerLift hK z) s^k
      ∂angularFrequencyMeasure n ∂angularFrequencyMeasure K ∂angularFrequencyMeasure (J+1)) ≤
      radialWeylDensity (n+((J+1)+K))*primaryPowerMassConstant t M N k*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
  let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
  let L : ℝ := (M:ℝ)+4*(k:ℝ)/profileRatio t
  let A : ℝ := L/(K:ℝ)
  let C := liftedEnvelopeConstant t^k*Real.exp (L/2)
  let F (u : Ambient (J+1)) (z : Ambient K) (y : Ambient n) : ℝ :=
    let s := ‖y‖^2-p+‖u‖^2+‖z‖^2
    (1+(primaryPowerLift hK z).val)^M*(1+|s|)^N*
      liftedProfile t (primaryPowerLift hK z) s^k
  let H (u : Ambient (J+1)) (z : Ambient K) : ℝ :=
    Real.exp (A*‖z‖^2)*∫ y : Ambient n,
      fixedPowerShell (N+k) (‖y‖^2-p+‖u‖^2+‖z‖^2) ∂angularFrequencyMeasure n
  have hH0 (u : Ambient (J+1)) (z : Ambient K) : 0≤H u z := by
    dsimp [H]
    exact mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun y => (fixedPowerShell_pos _ _).le)
  have hk0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hL0 : 0≤L := by
    dsimp [L]
    exact add_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) (profileRatio_pos t).le)
  have hC : 0≤C := by
    dsimp [C]
    exact mul_nonneg (pow_nonneg (liftedEnvelopeConstant_pos t).le _) (Real.exp_pos _).le
  have hA0 : 0≤A := div_nonneg hL0 hk0.le
  have hA : A≤1/8 := by
    dsimp [A]
    apply (div_le_iff₀ hk0).mpr
    change 8*L≤(K:ℝ) at hscale
    linarith
  have hKA : (K:ℝ)*A=L := by dsimp [A]; field_simp
  have hF0 (u : Ambient (J+1)) (z : Ambient K) (y : Ambient n) : 0≤F u z y := by
    dsimp [F]
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith [(primaryPowerLift hK z).property]) M)
      (by positivity))
      (pow_nonneg (liftedProfile_pos _ _ _).le k)
  have hbF (u : Ambient (J+1)) (z : Ambient K) (y : Ambient n) :
      F u z y ≤ C*(Real.exp (A*‖z‖^2)*
        fixedPowerShell (N+k) (‖y‖^2-p+‖u‖^2+‖z‖^2)) := by
    have hh := liftedProfile_weighted_power_shell t (primaryPowerLift hK z)
      (primaryPowerLift_half hK z) (‖y‖^2-p+‖u‖^2+‖z‖^2) M N hk
    apply hh.trans_eq
    dsimp [primaryPowerLift,C]
    have he : L*(1/2+‖z‖^2/(K:ℝ))=L/2+A*‖z‖^2 := by dsimp [A]; ring
    change liftedEnvelopeConstant t^k*Real.exp (L*(1/2+‖z‖^2/(K:ℝ)))*
      fixedPowerShell (N+k) _ = _
    rw [he,Real.exp_add]
    ring
  have hFi (u : Ambient (J+1)) (z : Ambient K) : Integrable (F u z)
      (angularFrequencyMeasure n) := by
    have hgi := (integrable_angular_fixedPowerShell (n := n) (N+k) p (‖u‖^2+‖z‖^2)).const_mul
      (C*Real.exp (A*‖z‖^2))
    have hsm : AEStronglyMeasurable (F u z) (angularFrequencyMeasure n) := by
      dsimp [F]
      have hq := (measurable_liftedProfile t (fun _ : Ambient n => primaryPowerLift hK z)
        (fun y => ‖y‖^2-p+‖u‖^2+‖z‖^2) measurable_const (by fun_prop)).pow_const k
      have hw : Measurable (fun y : Ambient n =>
          (1+(primaryPowerLift hK z).val)^M*(1+|‖y‖^2-p+‖u‖^2+‖z‖^2|)^N) := by fun_prop
      exact (hw.mul hq).aestronglyMeasurable
    apply hgi.mono' hsm
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hF0 u z y)]
      simpa only [← add_assoc,mul_assoc] using hbF u z y
  have hinner (u : Ambient (J+1)) (z : Ambient K) :
      (∫ y,F u z y ∂angularFrequencyMeasure n)≤C*H u z := by
    have hh := integral_mono (hFi u z)
      (((integrable_angular_fixedPowerShell (n := n) (N+k) p (‖u‖^2+‖z‖^2)).const_mul
        (Real.exp (A*‖z‖^2))).const_mul C)
        (fun y => by simpa only [← add_assoc] using hbF u z y)
    apply hh.trans_eq
    dsimp [H]
    rw [integral_const_mul,integral_const_mul]
    congr 2
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by ring_nf
  have hm := primaryBand_fixedPowerShell_mass_coefficient (m := m) hn hK (N+k) hA0 hA hKA.le
    hdim hretain hσ r hr
  /- The remaining outer integrability is supplied by the explicit
  retained Gaussian, not by an unverified Bochner value. -/
  have hHsm : StronglyMeasurable (fun uz : Ambient (J+1) × Ambient K => H uz.1 uz.2) := by
    have hs : StronglyMeasurable (fun q : (Ambient (J+1) × Ambient K) × Ambient n =>
        fixedPowerShell (N+k) (‖q.2‖^2-p+‖q.1.1‖^2+‖q.1.2‖^2)) :=
      ((continuous_fixedPowerShell _).comp (by fun_prop)).stronglyMeasurable
    exact (by fun_prop : Continuous (fun uz : Ambient (J+1) × Ambient K =>
      Real.exp (A*‖uz.2‖^2))).stronglyMeasurable.mul
        (hs.integral_prod_right' (ν := angularFrequencyMeasure n))
  have hFsm : StronglyMeasurable (fun q : (Ambient (J+1) × Ambient K) × Ambient n =>
      F q.1.1 q.1.2 q.2) := by
    dsimp only [F]
    have hB : Continuous (fun q : (Ambient (J+1) × Ambient K) × Ambient n =>
        (primaryPowerLift hK q.1.2).val) := by
      dsimp only [primaryPowerLift]
      fun_prop
    have hs : Continuous (fun q : (Ambient (J+1) × Ambient K) × Ambient n =>
        ‖q.2‖^2-p+‖q.1.1‖^2+‖q.1.2‖^2) := by fun_prop
    have hw : Continuous (fun q : (Ambient (J+1) × Ambient K) × Ambient n =>
        (1+(primaryPowerLift hK q.1.2).val)^M*
          (1+|‖q.2‖^2-p+‖q.1.1‖^2+‖q.1.2‖^2|)^N) :=
      ((continuous_const.add hB).pow M).mul ((continuous_const.add hs.abs).pow N)
    exact (hw.measurable.mul
      ((measurable_liftedProfile t
        (fun q : (Ambient (J+1) × Ambient K) × Ambient n => primaryPowerLift hK q.1.2)
        (fun q : (Ambient (J+1) × Ambient K) × Ambient n =>
          ‖q.2‖^2-p+‖q.1.1‖^2+‖q.1.2‖^2)
        hB.measurable hs.measurable).pow_const k)).stronglyMeasurable
  have hρ : 1/2≤retainedRadialRate p ((J+1)+K) := by
    have hb : (((J+1)+K:ℕ):ℝ)/2+1 ≤ p/2 := by
      dsimp [p]
      have hh : 4*((J:ℝ)+(K:ℝ)+3)≤((n+((J+1)+K):ℕ):ℝ) := by exact_mod_cast hretain
      push_cast at hh ⊢
      linarith
    have hd : 0<p := by dsimp [p]; positivity
    have hc : ((((J+1)+K:ℕ):ℝ)/2+1)/p ≤ 1/2 :=
      (div_le_iff₀ hd).mpr (by linarith only [hb])
    dsimp [retainedRadialRate]
    linarith only [hc]
  have hHbound (u : Ambient (J+1)) (z : Ambient K) :
      H u z ≤
        (radialWeylDensity (n+((J+1)+K))*(2*π)^((J+1)+K)/Real.sqrt π^((J+1)+K)*
          fixedPowerShellMass (N+k)*Real.exp (p/8))*
            (Real.exp (-(1/8:ℝ)*‖u‖^2)*Real.exp (-(1/8:ℝ)*‖z‖^2)) := by
    have hh := mul_le_mul_of_nonneg_left
      (angular_fixedPowerShell_retained_bound hn (N+k) hρ (‖u‖^2+‖z‖^2))
        (Real.exp_pos (A*‖z‖^2)).le
    have hh' : H u z ≤ Real.exp (A*‖z‖^2)*
        ((radialWeylDensity (n+((J+1)+K))*(2*π)^((J+1)+K)/Real.sqrt π^((J+1)+K))*
          (Real.exp (-retainedRadialRate p ((J+1)+K)*(‖u‖^2+‖z‖^2))*
            fixedPowerShellMass (N+k))) := by
      simpa only [H,p,← add_assoc] using hh
    apply hh'.trans
    have he : A*‖z‖^2-retainedRadialRate p ((J+1)+K)*(‖u‖^2+‖z‖^2) ≤
        p/8-(1/8:ℝ)*‖u‖^2-(1/8:ℝ)*‖z‖^2 := by
      have hp : 0≤p := by dsimp [p]; positivity
      nlinarith only [hA,hρ,sq_nonneg ‖u‖,sq_nonneg ‖z‖,hp,
        mul_le_mul_of_nonneg_right hA (sq_nonneg ‖z‖),
        mul_le_mul_of_nonneg_right hρ (sq_nonneg ‖u‖),
        mul_le_mul_of_nonneg_right hρ (sq_nonneg ‖z‖)]
    have hh' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (show 0≤radialWeylDensity (n+((J+1)+K))*(2*π)^((J+1)+K)/
        Real.sqrt π^((J+1)+K)*fixedPowerShellMass (N+k) from
          mul_nonneg (div_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
            (by positivity)) (by positivity)) (fixedPowerShellMass_nonneg _))
    convert hh' using 1
    · rw [sub_eq_add_neg,Real.exp_add]; ring_nf
    · simp only [sub_eq_add_neg,Real.exp_add]; ring_nf
  have hHi (u : Ambient (J+1)) : Integrable (H u) (angularFrequencyMeasure K) := by
    have hg := (integrable_angular_gaussian (d := K) (by norm_num : (0:ℝ)<1/8)).const_mul
      ((radialWeylDensity (n+((J+1)+K))*(2*π)^((J+1)+K)/Real.sqrt π^((J+1)+K)*
        fixedPowerShellMass (N+k)*Real.exp (p/8))*Real.exp (-(1/8:ℝ)*‖u‖^2))
    apply hg.mono' (hHsm.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      change ‖H u z‖ ≤ _
      rw [Real.norm_of_nonneg (hH0 u z)]
      convert hHbound u z using 1; ring
  have hzFi (u : Ambient (J+1)) : Integrable (fun z => ∫ y,F u z y ∂angularFrequencyMeasure n)
      (angularFrequencyMeasure K) := by
    apply (hHi u).const_mul C |>.mono'
      ((hFsm.integral_prod_right' (ν := angularFrequencyMeasure n)).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      change ‖∫ y,F u z y ∂angularFrequencyMeasure n‖ ≤ C*H u z
      rw [Real.norm_of_nonneg (integral_nonneg (hF0 u z))]
      exact hinner u z
  have hz (u : Ambient (J+1)) :
      (∫ z,∫ y,F u z y ∂angularFrequencyMeasure n ∂angularFrequencyMeasure K)≤
        C*∫ z,H u z ∂angularFrequencyMeasure K := by
    exact (integral_mono (hzFi u) ((hHi u).const_mul C) (hinner u)).trans_eq
      (integral_const_mul _ _)
  have hHprod : Integrable (fun uz : Ambient (J+1) × Ambient K => H uz.1 uz.2)
      ((angularFrequencyMeasure (J+1)).prod (angularFrequencyMeasure K)) := by
    have hg := ((integrable_angular_gaussian (d := J+1) (by norm_num : (0:ℝ)<1/8)).mul_prod
      (integrable_angular_gaussian (d := K) (by norm_num : (0:ℝ)<1/8))).const_mul
        (radialWeylDensity (n+((J+1)+K))*(2*π)^((J+1)+K)/Real.sqrt π^((J+1)+K)*
          fixedPowerShellMass (N+k)*Real.exp (p/8))
    apply hg.mono' hHsm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun uz => by
      rw [Real.norm_of_nonneg (hH0 uz.1 uz.2)]
      exact hHbound uz.1 uz.2
  have huH := hHprod.integral_prod_left.restrict (s := primaryBandBox J m σ r)
  have huF : IntegrableOn
      (fun u => ∫ z,∫ y,F u z y ∂angularFrequencyMeasure n ∂angularFrequencyMeasure K)
      (primaryBandBox J m σ r) (angularFrequencyMeasure (J+1)) := by
    apply (huH.const_mul C).mono'
      (((hFsm.integral_prod_right' (ν := angularFrequencyMeasure n)).integral_prod_right'
        (ν := angularFrequencyMeasure K)).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (integral_nonneg fun z => integral_nonneg (hF0 u z))]
      exact hz u
  have hh := integral_mono huF (huH.const_mul C) hz
  rw [integral_const_mul] at hh
  apply hh.trans
  have hm' := mul_le_mul_of_nonneg_left hm hC
  convert hm' using 1; dsimp [F,H,C,primaryPowerMassConstant,L,p]; ring_nf

end HighDimPolya

end
end
