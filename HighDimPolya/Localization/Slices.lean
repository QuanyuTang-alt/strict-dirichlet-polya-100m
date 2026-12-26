/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Localization.Envelopes
import Mathlib.Tactic

/-! # Translated envelopes and coordinate slices -/

/-! ## The shift supremum in the source majorant

The lift B is evaluated at the original frequency. Only the radial
argument is shifted. For a rectangular set of allowed shifts, the
maximum is attained by moving each coordinate towards zero. This
identifies the supremum, including its measurability, without
interchanging a supremum and an integral.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def allowedFrequencyShifts {d : ℕ} (a : Fin d → ℝ) : Set (Ambient d) :=
  {r | ∀ i, |r i|≤a i}

def nearestAllowedShift {d : ℕ} (a : Fin d → ℝ) (ξ : Ambient d) : Ambient d :=
  WithLp.toLp 2 fun i =>
    if ξ i < -a i then a i else if a i < ξ i then -a i else -ξ i

def boxMinimumRadiusSq {d : ℕ} (a : Fin d → ℝ) (ξ : Ambient d) : ℝ :=
  ∑ i, (max (|ξ i|-a i) 0)^2

lemma nearestAllowedShift_mem {d : ℕ} (a : Fin d → ℝ)
    (ha : ∀ i,0≤a i) (ξ : Ambient d) :
    nearestAllowedShift a ξ ∈ allowedFrequencyShifts a := by
  intro i
  simp only [nearestAllowedShift,PiLp.toLp_apply]
  split_ifs with hl hr
  · rw [abs_of_nonneg (ha i)]
  · rw [abs_neg,abs_of_nonneg (ha i)]
  · rw [abs_neg]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma nearestAllowedShift_radius {d : ℕ} (a : Fin d → ℝ)
    (ha : ∀ i,0≤a i) (ξ : Ambient d) :
    ‖ξ+nearestAllowedShift a ξ‖^2=boxMinimumRadiusSq a ξ := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp only [PiLp.add_apply,nearestAllowedShift]
  split_ifs with hl hr
  · rw [abs_of_nonpos (by linarith [ha i] : ξ i≤0),
      max_eq_left (by linarith : 0≤ -ξ i-a i)]
    ring
  · rw [abs_of_nonneg (by linarith : 0≤ξ i),
      max_eq_left (by linarith : 0≤ξ i-a i)]
    ring
  · rw [max_eq_right (by
      exact sub_nonpos.mpr (abs_le.mpr ⟨by linarith,by linarith⟩))]
    ring

lemma boxMinimumRadiusSq_le_shift {d : ℕ} (a : Fin d → ℝ)
    (ξ r : Ambient d) (hr : r∈allowedFrequencyShifts a) :
    boxMinimumRadiusSq a ξ≤‖ξ+r‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  change (max (|ξ i|-a i) 0)^2≤(ξ i+r i)^2
  have htri : |ξ i|≤|ξ i+r i|+|r i| := by
    simpa only [add_sub_cancel_right,abs_neg] using abs_sub (ξ i+r i) (r i)
  have hm : max (|ξ i|-a i) 0≤|ξ i+r i| :=
    max_le (by linarith [hr i]) (abs_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (le_max_right _ _) hm 2

lemma boxMinimumRadiusSq_nonneg {d : ℕ} (a : Fin d → ℝ) (ξ : Ambient d) :
    0≤boxMinimumRadiusSq a ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma continuous_boxMinimumRadiusSq {d : ℕ} (a : Fin d → ℝ) :
    Continuous (boxMinimumRadiusSq a) := by
  unfold boxMinimumRadiusSq
  fun_prop

def sourceShiftPowerSum {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (m : ℕ) (ξ r : Ambient d) : ℝ :=
  ∑ k∈Finset.Icc 1 m,liftedTrialSymbol E t R e r ξ^k

def sourceShiftMajorant {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (m : ℕ) (a : Fin d → ℝ) (ξ : Ambient d) : ℝ :=
  (1+gradientLiftWeight R e ξ)^m*
    sSup (sourceShiftPowerSum E t R e m ξ '' allowedFrequencyShifts a)

lemma sourceShiftPowerSum_maximum {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (m : ℕ) (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (ξ : Ambient d)
    (r : Ambient d) (hr : r∈allowedFrequencyShifts a) :
    sourceShiftPowerSum E t R e m ξ r≤
      sourceShiftPowerSum E t R e m ξ (nearestAllowedShift a ξ) := by
  apply Finset.sum_le_sum
  intro k _
  apply pow_le_pow_left₀ (liftedTrialSymbol_pos _ _ _ _ _ _).le
  apply (strictAnti_liftedProfile t
    ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos _ _ _⟩).antitone
  rw [nearestAllowedShift_radius a ha]
  exact sub_le_sub_right (boxMinimumRadiusSq_le_shift a ξ r hr) E

theorem sourceShiftMajorant_eq_minimum {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (m : ℕ) (a : Fin d → ℝ) (ha : ∀ i,0≤a i)
    (ξ : Ambient d) :
    sourceShiftMajorant E t R e m a ξ=
      (1+gradientLiftWeight R e ξ)^m*
        ∑ k∈Finset.Icc 1 m,
          liftedProfile t ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos _ _ _⟩
            (boxMinimumRadiusSq a ξ-E)^k := by
  have hmem : sourceShiftPowerSum E t R e m ξ (nearestAllowedShift a ξ)∈
      sourceShiftPowerSum E t R e m ξ '' allowedFrequencyShifts a :=
    mem_image_of_mem _ (nearestAllowedShift_mem a ha ξ)
  have hmax : ∀ z ∈ sourceShiftPowerSum E t R e m ξ '' allowedFrequencyShifts a,
      z ≤ sourceShiftPowerSum E t R e m ξ (nearestAllowedShift a ξ) := by
    rintro z ⟨r,hr,rfl⟩
    exact sourceShiftPowerSum_maximum E t R e m a ha ξ r hr
  have hs := csSup_le ⟨_,hmem⟩ hmax
  have hs' := le_csSup ⟨_,hmax⟩ hmem
  unfold sourceShiftMajorant
  rw [le_antisymm hs hs']
  simp only [sourceShiftPowerSum,liftedTrialSymbol,nearestAllowedShift_radius a ha]

theorem continuous_sourceShiftMajorant {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (m : ℕ) (a : Fin d → ℝ) (ha : ∀ i,0≤a i) :
    Continuous (sourceShiftMajorant E t R e m a) := by
  have heq := funext (sourceShiftMajorant_eq_minimum E t R e m a ha)
  rw [heq]
  apply Continuous.mul
  · exact (continuous_const.add (continuous_gradientLiftWeight _ _)).pow _
  · apply continuous_finsetSum
    intro k _
    exact ((continuous_liftedProfile_joint t).comp
      (((continuous_gradientLiftWeight R e).subtype_mk
        (fun ξ => gradientLiftWeight_pos R e ξ)).prodMk
          ((continuous_boxMinimumRadiusSq a).sub continuous_const))).pow k

theorem sourceShiftMajorant_nonneg {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (m : ℕ) (a : Fin d → ℝ) (ha : ∀ i,0≤a i)
    (ξ : Ambient d) :
    0 ≤ sourceShiftMajorant E t R e m a ξ := by
  rw [sourceShiftMajorant_eq_minimum E t R e m a ha]
  apply mul_nonneg (pow_nonneg (by linarith [gradientLiftWeight_pos R e ξ]) _)
  exact Finset.sum_nonneg fun k _ => pow_nonneg (liftedProfile_pos _ _ _).le _

theorem sourceShiftMajorant_dominates {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (m : ℕ) (a : Fin d → ℝ) (ha : ∀ i,0≤a i)
    (ξ r : Ambient d) (hr : r∈allowedFrequencyShifts a) :
    (1+gradientLiftWeight R e ξ)^m*sourceShiftPowerSum E t R e m ξ r≤
      sourceShiftMajorant E t R e m a ξ := by
  rw [sourceShiftMajorant_eq_minimum E t R e m a ha]
  have hh := sourceShiftPowerSum_maximum E t R e m a ha ξ r hr
  simp only [sourceShiftPowerSum,liftedTrialSymbol,nearestAllowedShift_radius a ha] at hh
  exact mul_le_mul_of_nonneg_left hh (pow_nonneg
    (by linarith [gradientLiftWeight_pos R e ξ]) _)

theorem sourceShiftMajorant_end_powers {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) {m : ℕ} (hm : 2 ≤ m) (a : Fin d → ℝ)
    (ha : ∀ i,0≤a i) (ξ r : Ambient d) (hr : r∈allowedFrequencyShifts a) :
    (1+gradientLiftWeight R e ξ)^m*
      (liftedTrialSymbol E t R e r ξ+liftedTrialSymbol E t R e r ξ^m)≤
        sourceShiftMajorant E t R e m a ξ := by
  let q := liftedTrialSymbol E t R e r ξ
  have hsubset : ({1,m} : Finset ℕ)⊆Finset.Icc 1 m := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp only [Finset.mem_Icc] <;> omega
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => q^k) hsubset
    (fun k _ _ => pow_nonneg (liftedTrialSymbol_pos _ _ _ _ _ _).le k)
  rw [Finset.sum_pair (by omega : 1≠m),pow_one] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (pow_nonneg
    (by linarith [gradientLiftWeight_pos R e ξ]) m)).trans
    (sourceShiftMajorant_dominates E t R e m a ha ξ r hr)

theorem sourceShiftMajorant_first_last {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) {m : ℕ} (hm : 2 ≤ m) (a : Fin d → ℝ)
    (ha : ∀ i,0≤a i) (ξ r : Ambient d) (hr : r∈allowedFrequencyShifts a) :
    (1+gradientLiftWeight R e ξ)*
      (liftedTrialSymbol E t R e r ξ+liftedTrialSymbol E t R e r ξ^m)≤
        sourceShiftMajorant E t R e m a ξ := by
  have hB : 1≤1+gradientLiftWeight R e ξ := by linarith [gradientLiftWeight_pos R e ξ]
  have hpow : 1+gradientLiftWeight R e ξ≤(1+gradientLiftWeight R e ξ)^m := by
    simpa only [pow_one] using pow_le_pow_right₀ hB (by omega : 1 ≤ m)
  exact (mul_le_mul_of_nonneg_right hpow
    (add_nonneg (liftedTrialSymbol_pos _ _ _ _ _ _).le
      (pow_nonneg (liftedTrialSymbol_pos _ _ _ _ _ _).le m))).trans
    (sourceShiftMajorant_end_powers E t R e hm a ha ξ r hr)

theorem sourceShiftMajorant_mono_degree {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) {m M : ℕ} (hm : m≤M)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (ξ : Ambient d) :
    sourceShiftMajorant E t R e m a ξ≤
      sourceShiftMajorant E t R e M a ξ := by
  rw [sourceShiftMajorant_eq_minimum E t R e m a ha,
    sourceShiftMajorant_eq_minimum E t R e M a ha]
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k => liftedProfile t
      ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos _ _ _⟩
        (boxMinimumRadiusSq a ξ-E)^k)
    (Finset.Icc_subset_Icc (le_refl 1) hm)
    (fun k _ _ => pow_nonneg (liftedProfile_pos _ _ _).le k)
  exact mul_le_mul (pow_le_pow_right₀
    (by linarith [gradientLiftWeight_pos R e ξ]) hm) hs
    (Finset.sum_nonneg fun k _ => pow_nonneg (liftedProfile_pos _ _ _).le k)
    (pow_nonneg (by linarith [gradientLiftWeight_pos R e ξ]) M)

end HighDimPolya

end
end

/-! ## A common bound for the source shift supremum

All constants are independent of the dimension and of the shift. The
remaining exponential in the weighted coordinates is displayed rather
than silently interchanged with an integral.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def boxRadiusLoss {d : ℕ} (a : Fin d → ℝ) (ξ : Ambient d) : ℝ :=
  ‖ξ‖^2-boxMinimumRadiusSq a ξ

def boxLinearLoss {d : ℕ} (a : Fin d → ℝ) (ξ : Ambient d) : ℝ :=
  2*∑ i,a i*|ξ i|

lemma boxRadiusLoss_nonneg {d : ℕ} (a : Fin d → ℝ) (ha : ∀ i,0≤a i)
    (ξ : Ambient d) : 0≤boxRadiusLoss a ξ := by
  apply sub_nonneg.mpr
  simpa only [add_zero] using boxMinimumRadiusSq_le_shift a ξ 0
    (fun i => by simpa using ha i)

lemma boxRadiusLoss_le_linear {d : ℕ} (a : Fin d → ℝ) (_ha : ∀ i,0≤a i)
    (ξ : Ambient d) : boxRadiusLoss a ξ≤boxLinearLoss a ξ := by
  unfold boxRadiusLoss boxMinimumRadiusSq boxLinearLoss
  rw [EuclideanSpace.real_norm_sq_eq,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hs : |ξ i|≤a i
  · rw [max_eq_right (sub_nonpos.mpr hs)]
    nlinarith only [sq_abs (ξ i),mul_le_mul_of_nonneg_left hs (abs_nonneg (ξ i)),
      sq_nonneg (ξ i)]
  · rw [max_eq_left (by linarith : 0≤|ξ i|-a i)]
    nlinarith only [sq_abs (ξ i),sq_nonneg (a i)]

lemma fixedPowerShell_backward_loss (m : ℕ) (s D : ℝ) (hD : 0≤D) :
    fixedPowerShell m (s-D)≤
      Real.exp (((m:ℝ)+4)*D)*fixedPowerShell m s := by
  have hp : 1+|s-D|≤(1+|s|)*(1+D) := by
    have ht := abs_sub s D
    rw [abs_of_nonneg hD] at ht
    nlinarith only [ht,mul_nonneg (abs_nonneg s) hD]
  have hpe := pow_le_pow_left₀ (by positivity : 0≤1+|s-D|) hp m
  have hDpow := pow_le_pow_left₀ (by linarith : 0≤1+D)
    (by simpa only [add_comm] using Real.add_one_le_exp D) m
  rw [← Real.exp_natCast_mul] at hDpow
  rw [mul_pow] at hpe
  have hpoly := hpe.trans (mul_le_mul_of_nonneg_left hDpow (by positivity))
  have hmax : max s 0 ≤ max (s-D) 0+D :=
    max_le (by linarith [le_max_left (s-D) 0])
      (by linarith [le_max_right (s-D) 0])
  have hex : Real.exp (-4*max (s-D) 0)≤
      Real.exp (4*D)*Real.exp (-4*max s 0) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hmax])
  have hh := mul_le_mul hpoly hex (Real.exp_pos _).le
    (mul_nonneg (by positivity) (Real.exp_pos _).le)
  apply hh.trans_eq
  unfold fixedPowerShell
  rw [show ((m:ℝ)+4)*D=(m:ℝ)*D+4*D by ring,Real.exp_add]
  ring

def shiftMajorantConstant (t : ℝ) (m : ℕ) : ℝ :=
  ∑ k∈Finset.Icc 1 m,liftedEnvelopeConstant t^k

lemma shiftMajorantConstant_nonneg (t : ℝ) (m : ℕ) :
    0 ≤ shiftMajorantConstant t m :=
  Finset.sum_nonneg fun k _ => pow_nonneg (liftedEnvelopeConstant_pos t).le k

set_option maxHeartbeats 600000 in
theorem sourceShiftMajorant_common_bound {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (m : ℕ) (a : Fin d → ℝ) (ha : ∀ i,0≤a i)
    (ξ : Ambient d) :
    sourceShiftMajorant E t R e m a ξ≤
      shiftMajorantConstant t m*
        Real.exp ((((m:ℝ)+4*(m:ℝ)/profileRatio t)*gradientLiftWeight R e ξ)+
          ((m:ℝ)+4)*boxLinearLoss a ξ)*fixedPowerShell m (‖ξ‖^2-E) := by
  rw [sourceShiftMajorant_eq_minimum E t R e m a ha,Finset.mul_sum]
  let B : {b : ℝ // 0<b} := ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos _ _ _⟩
  let L : ℝ := (m:ℝ)+4*(m:ℝ)/profileRatio t
  let s : ℝ := ‖ξ‖^2-E
  let D : ℝ := boxRadiusLoss a ξ
  have hD : 0≤D := boxRadiusLoss_nonneg a ha ξ
  have hDle : D≤boxLinearLoss a ξ := boxRadiusLoss_le_linear a ha ξ
  have hsum :
      (∑ k∈Finset.Icc 1 m,
        (1+B.val)^m*liftedProfile t B (boxMinimumRadiusSq a ξ-E)^k)≤
      ∑ k∈Finset.Icc 1 m,
        liftedEnvelopeConstant t^k*Real.exp (L*B.val)*
          (Real.exp (((m:ℝ)+4)*boxLinearLoss a ξ)*fixedPowerShell m s) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkm := (Finset.mem_Icc.mp hk).2
    have hq := liftedProfile_weighted_power_shell t B
      (gradientLiftWeight_half_le _ _ _) (boxMinimumRadiusSq a ξ-E) m 0 hk1
    simp only [pow_zero,mul_one,zero_add] at hq
    have he : (m:ℝ)+4*(k:ℝ)/profileRatio t≤L := by
      have hkr : (k:ℝ) ≤ m := by exact_mod_cast hkm
      dsimp [L]
      have hh := div_le_div_of_nonneg_right
        (by linarith only [hkr] : 4*(k:ℝ)≤4*(m:ℝ)) (profileRatio_pos t).le
      linarith only [hh]
    have hshell : fixedPowerShell k (boxMinimumRadiusSq a ξ-E)≤
        fixedPowerShell m (boxMinimumRadiusSq a ξ-E) := by
      unfold fixedPowerShell
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [abs_nonneg (boxMinimumRadiusSq a ξ-E)]) hkm)
        (Real.exp_pos _).le
    have hdident : boxMinimumRadiusSq a ξ-E=s-D := by dsimp [s,D,boxRadiusLoss]; ring
    rw [hdident] at hshell
    have hshell' := hshell.trans (fixedPowerShell_backward_loss m s D hD)
    have hsbound := hshell'.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hDle (by positivity)))
      (fixedPowerShell_pos m s).le)
    rw [← hdident] at hsbound
    exact hq.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right he B.property.le))
        (pow_nonneg (liftedEnvelopeConstant_pos t).le k))
      hsbound (fixedPowerShell_pos k _).le
      (mul_nonneg (pow_nonneg (liftedEnvelopeConstant_pos t).le k) (Real.exp_pos _).le))
  apply hsum.trans_eq
  rw [← Finset.sum_mul,← Finset.sum_mul]
  dsimp only [shiftMajorantConstant,B,L,s]
  rw [Real.exp_add]
  ring

end HighDimPolya

end
end

/-! ## The source widths and a one-coordinate dominating envelope

Finite Jensen replaces the exponential of a weighted sum by a weighted
sum of one-coordinate exponentials. The total weight is at most one,
independently of the dimension. The source widths are checked.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace
set_option backward.isDefEq.respectTransparency false

theorem exp_weighted_coordinates_le {d : ℕ} (a : Fin d → ℝ)
    (ha : ∀ i,0≤a i) (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
    (T : ℝ) (ξ : Ambient d) :
    Real.exp (T*∑ i,a i*|ξ i|)≤
      1+∑ i,(a i/S)*Real.exp (T*S*|ξ i|) := by
  let w := fun i : Fin d => a i/S
  let v := 1-∑ i,w i
  have hw : ∀ i,0≤w i := fun i => div_nonneg (ha i) hS.le
  have htotal : ∑ i,w i≤1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact (div_le_one hS).mpr hsum
  have hv : 0≤v := sub_nonneg.mpr htotal
  -- Scalar cancellation here is just left cancellation in ℝ.
  have : Module.IsTorsionFree ℝ ℝ := ⟨fun _ h => h.left⟩
  have hj := convexOn_exp.map_add_sum_le (t := Finset.univ)
    (w := w) (v := v) (p := fun i => T*S*|ξ i|) (q := 0)
    (fun i _ => hw i) (by dsimp [v]; ring)
    (fun _ _ => mem_univ _) hv (mem_univ _)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at hj
  have harg : (∑ i,w i*(T*S*|ξ i|))=T*∑ i,a i*|ξ i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w]
    field_simp
  rw [harg] at hj
  have hw0 : 0≤∑ i,w i := Finset.sum_nonneg fun i _ => hw i
  have hv1 : v≤1 := by
    dsimp [v]
    linarith only [hw0]
  exact hj.trans (by dsimp only [w]; linarith only [hv1])

set_option maxHeartbeats 600000 in
theorem sourceShiftMajorant_coordinate_bound {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (m : ℕ) (a : Fin d → ℝ) (ha : ∀ i,0≤a i)
    (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S) (ξ : Ambient d) :
    sourceShiftMajorant E t R e m a ξ≤
      (shiftMajorantConstant t m*
        Real.exp (((m:ℝ)+4*(m:ℝ)/profileRatio t)*gradientLiftWeight R e ξ)*
          fixedPowerShell m (‖ξ‖^2-E))*
        (1+∑ i,(a i/S)*Real.exp (2*((m:ℝ)+4)*S*|ξ i|)) := by
  have hh := sourceShiftMajorant_common_bound E t R e m a ha ξ
  have hj := exp_weighted_coordinates_le a ha S hS hsum (2*((m:ℝ)+4)) ξ
  have he : ((m:ℝ)+4)*boxLinearLoss a ξ=
      (2*((m:ℝ)+4))*∑ i,a i*|ξ i| := by unfold boxLinearLoss; ring
  rw [Real.exp_add,he] at hh
  have hm := mul_le_mul_of_nonneg_left hj (show
    0 ≤ shiftMajorantConstant t m*
      Real.exp (((m:ℝ)+4*(m:ℝ)/profileRatio t)*gradientLiftWeight R e ξ)*
        fixedPowerShell m (‖ξ‖^2-E) by
      exact mul_nonneg (mul_nonneg (shiftMajorantConstant_nonneg _ _) (Real.exp_pos _).le)
        (fixedPowerShell_pos _ _).le)
  exact hh.trans ((by convert hm using 1; ring))

/-- The manuscript numbers its y coordinates from one. -/
def sourceYShiftWidth (i : ℕ) : ℝ := (1/1000)/((i:ℝ)+2)^2

lemma sourceYShiftWidth_nonneg (i : ℕ) : 0 ≤ sourceYShiftWidth i := by
  unfold sourceYShiftWidth
  positivity

lemma reciprocal_square_step (i : ℕ) :
    1/((i:ℝ)+2)^2≤1/((i:ℝ)+1)-1/((i:ℝ)+2) := by
  have h1 : 0<(i:ℝ)+1 := by positivity
  have h2 : 0<(i:ℝ)+2 := by positivity
  have he : 1/((i:ℝ)+1)-1/((i:ℝ)+2)=
      1/(((i:ℝ)+1)*((i:ℝ)+2)) := by field_simp; ring
  rw [he]
  exact div_le_div_of_nonneg_left (by norm_num)
    (mul_pos h1 h2) (by nlinarith only [Nat.cast_nonneg (α := ℝ) i])

lemma sum_sourceYShiftWidth_le (n : ℕ) :
    (∑ i∈Finset.range n,sourceYShiftWidth i)≤1/1000 := by
  have hrec (n : ℕ) :
      (∑ i∈Finset.range n,1/((i:ℝ)+2)^2)≤1-1/((n:ℝ)+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hh := reciprocal_square_step n
      convert add_le_add ih hh using 1; push_cast; ring
  have hh := mul_le_mul_of_nonneg_left (hrec n) (by norm_num : (0:ℝ)≤1/1000)
  have hc : 1-1/((n:ℝ)+1)≤1 := sub_le_self _ (by positivity)
  have hh' := hh.trans (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤1/1000))
  simpa only [Finset.mul_sum,sourceYShiftWidth,mul_one,mul_one_div] using hh'

def sourceShiftWidths (n K : ℕ) (az : ℝ) : Fin (n+K) → ℝ :=
  Fin.addCases (fun i => sourceYShiftWidth i.val) (fun _ => az)

lemma sourceShiftWidths_nonneg (n K : ℕ) {az : ℝ} (haz : 0≤az)
    (i : Fin (n+K)) : 0 ≤ sourceShiftWidths n K az i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [sourceShiftWidths,Fin.addCases_left] using sourceYShiftWidth_nonneg j.val
  · simpa only [sourceShiftWidths,Fin.addCases_right] using haz

lemma sum_sourceShiftWidths_le (n : ℕ) {K : ℕ} (hK : 1≤K)
    {az : ℝ} (haz : az≤1/(K:ℝ)) :
    (∑ i,sourceShiftWidths n K az i)≤(1001/1000:ℝ) := by
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  rw [Fin.sum_univ_add]
  simp only [sourceShiftWidths,Fin.addCases_left,Fin.addCases_right,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hy : (∑ i : Fin n,sourceYShiftWidth i.val)≤1/1000 := by
    simpa only [Fin.sum_univ_eq_sum_range] using sum_sourceYShiftWidth_le n
  have hz := mul_le_mul_of_nonneg_left haz hK0.le
  have he : (K:ℝ)*(1/(K:ℝ))=1 := by field_simp
  rw [he] at hz
  linarith only [hy,hz]

end HighDimPolya

end
end

/-! ## A single linear exponential in the retained Gaussian

Completing the square translates the whole Euclidean Gaussian. It charges
one direction once, without weakening its rate in every coordinate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace
set_option backward.isDefEq.respectTransparency false

lemma integrable_volume_gaussian {L : ℕ} {β : ℝ} (hβ : 0 < β) :
    Integrable (fun z : Ambient L => Real.exp (-β*‖z‖^2)) := by
  have h := integrable_angular_gaussian (d := L) hβ
  rw [angularFrequencyMeasure] at h
  exact (integrable_smul_measure
    (by positivity : ENNReal.ofReal (((2*π:ℝ)^L)⁻¹) ≠ 0)
    ENNReal.ofReal_ne_top).mp h

lemma gaussian_linear_square {L : ℕ} {β : ℝ} (hβ : 0 < β)
    (T : ℝ) (v z : Ambient L) :
    T*⟪z,v⟫_ℝ-β*‖z‖^2 =
      T^2*‖v‖^2/(4*β)-β*‖z-(T/(2*β)) • v‖^2 := by
  rw [norm_sub_sq_real,inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp
  ring

lemma exp_abs_linear_le (T x : ℝ) :
    Real.exp (T*|x|) ≤ Real.exp (T*x)+Real.exp (-T*x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx]
    have he : T*(-x)= -T*x := by ring
    rw [he]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

set_option maxHeartbeats 500000 in
theorem retainedGaussian_linear_bound {L : ℕ} {β : ℝ} (hβ : 0 < β)
    (T : ℝ) (v : Ambient L) :
    let F := fun z : Ambient L => Real.exp (T*|⟪z,v⟫_ℝ|-β*‖z‖^2)
    Integrable F ∧
    (∫ z,F z)/Real.sqrt π^L ≤
      2*Real.exp (T^2*‖v‖^2/(4*β))*β^(-(L:ℝ)/2) := by
  dsimp only
  let H := fun z : Ambient L => Real.exp (-β*‖z‖^2)
  let c := (T/(2*β)) • v
  let A := Real.exp (T^2*‖v‖^2/(4*β))
  let G := fun z : Ambient L => A*(H (z-c)+H (z+c))
  let F := fun z : Ambient L => Real.exp (T*|⟪z,v⟫_ℝ|-β*‖z‖^2)
  have hHi : Integrable H := integrable_volume_gaussian hβ
  have hGi : Integrable G :=
    ((hHi.comp_sub_right c).add (hHi.comp_add_right c)).const_mul A
  have heq (s : ℝ) (z : Ambient L) :
      Real.exp (s*⟪z,v⟫_ℝ-β*‖z‖^2) =
        Real.exp (s^2*‖v‖^2/(4*β))*H (z-(s/(2*β)) • v) := by
    rw [gaussian_linear_square hβ]
    rw [show s^2*‖v‖^2/(4*β)-β*‖z-(s/(2*β)) • v‖^2 =
      s^2*‖v‖^2/(4*β)+(-β*‖z-(s/(2*β)) • v‖^2) by ring,Real.exp_add]
  have hFG (z : Ambient L) : F z ≤ G z := by
    have hh := mul_le_mul_of_nonneg_right (exp_abs_linear_le T ⟪z,v⟫_ℝ)
      (Real.exp_pos (-β*‖z‖^2)).le
    rw [add_mul] at hh
    simp_rw [← Real.exp_add] at hh
    rw [show T*|⟪z,v⟫_ℝ|+ -β*‖z‖^2=T*|⟪z,v⟫_ℝ|-β*‖z‖^2 by ring,
      show T*⟪z,v⟫_ℝ+ -β*‖z‖^2=T*⟪z,v⟫_ℝ-β*‖z‖^2 by ring,
      show -T*⟪z,v⟫_ℝ+ -β*‖z‖^2=(-T)*⟪z,v⟫_ℝ-β*‖z‖^2 by ring,
      heq T z,heq (-T) z] at hh
    simpa only [F,G,A,c,neg_sq,neg_div,neg_smul,sub_neg_eq_add,mul_add] using hh
  have hFi : Integrable F := hGi.mono'
    ((by dsimp [F]; fun_prop : Continuous F).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hFG z)
  refine ⟨hFi,?_⟩
  have hh := div_le_div_of_nonneg_right (integral_mono hFi hGi hFG)
    (show 0 ≤ Real.sqrt π^L by positivity)
  apply hh.trans_eq
  change (∫ z,A*(H (z-c)+H (z+c)))/Real.sqrt π^L=_
  rw [integral_const_mul,integral_add (hHi.comp_sub_right c) (hHi.comp_add_right c),
    integral_sub_right_eq_self H c,integral_add_right_eq_self H c]
  have hg := normalized_retainedGaussian_integral L hβ
  change (∫ z,H z)/Real.sqrt π^L=β^(-(L:ℝ)/2) at hg
  calc
    _ = 2*A*((∫ z,H z)/Real.sqrt π^L) := by ring
    _ = _ := by rw [hg]

theorem normalized_retainedGaussian_linear_le {L : ℕ} {β C : ℝ}
    (hhalf : 1/2 ≤ β) (hone : β ≤ 1) (hcap : (L:ℝ)*(1-β) ≤ C)
    (T : ℝ) (v : Ambient L) (hv : ‖v‖ ≤ 1) :
    (∫ z : Ambient L,Real.exp (T*|⟪z,v⟫_ℝ|-β*‖z‖^2))/Real.sqrt π^L ≤
      2*Real.exp (T^2/2+C) := by
  have hβ : 0 < β := by linarith only [hhalf]
  have hh := retainedGaussian_linear_bound hβ T v
  apply hh.2.trans
  have hcost : T^2*‖v‖^2/(4*β) ≤ T^2/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*β)).mpr
    have hnorm := pow_le_pow_left₀ (norm_nonneg v) hv 2
    simp only [one_pow] at hnorm
    nlinarith only [mul_le_mul_of_nonneg_left hnorm (sq_nonneg T),
      mul_le_mul_of_nonneg_left hhalf (sq_nonneg T)]
  have hm := mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcost) (by norm_num : (0:ℝ) ≤ 2))
    (retainedGaussian_rpow_le hhalf hone hcap)
    (Real.rpow_pos_of_pos hβ _).le (by positivity : 0 ≤ 2*Real.exp (T^2/2))
  exact hm.trans_eq (by rw [Real.exp_add]; ring)

end HighDimPolya

end
end

/-! ## A single coordinate and its transverse Fourier measure

This chart is a permutation of the original coordinates. Both factors
carry their angular-frequency measures, including in dimension zero.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
set_option backward.isDefEq.respectTransparency false

def coordinateFrequencySplit {n : ℕ} (i : Fin (n+1)) :
    Ambient (n+1) ≃L[ℝ] Ambient 1 × Ambient n :=
  retainedFrameSplit (fun _ : Fin 1 => i)
    (fun _ _ _ => Subsingleton.elim _ _)

lemma coordinateFrequencySplit_first {n : ℕ} (i : Fin (n+1))
    (ξ : Ambient (n+1)) :
    (coordinateFrequencySplit i ξ).1 0=ξ i :=
  retainedFrameSplit_fst _ _ ξ 0

lemma coordinateFrequencySplit_norm_sq {n : ℕ} (i : Fin (n+1))
    (ξ : Ambient (n+1)) :
    ‖ξ‖^2=(ξ i)^2+‖(coordinateFrequencySplit i ξ).2‖^2 := by
  rw [retainedFrameSplit_norm_sq (fun _ : Fin 1 => i)
    (fun _ _ _ => Subsingleton.elim _ _)]
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_one,
    retainedFrameSplit_fst]
  rfl

theorem coordinateFrequencySplit_measurePreserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (coordinateFrequencySplit i) (angularFrequencyMeasure (n+1))
      ((angularFrequencyMeasure 1).prod (angularFrequencyMeasure n)) :=
  retainedFrameSplit_angular_measurePreserving _ _

theorem integral_coordinateFrequencySplit {n : ℕ} (i : Fin (n+1))
    (f : Ambient (n+1) → ℝ) (hf : Integrable f (angularFrequencyMeasure (n+1))) :
    (∫ ξ,f ξ ∂angularFrequencyMeasure (n+1))=
      ∫ s : Ambient 1,∫ y : Ambient n,f ((coordinateFrequencySplit i).symm (s,y))
        ∂angularFrequencyMeasure n ∂angularFrequencyMeasure 1 := by
  let e := (coordinateFrequencySplit i).toHomeomorph.toMeasurableEquiv
  have hm := (coordinateFrequencySplit_measurePreserving i).symm e
  rw [← hm.integral_comp e.symm.measurableEmbedding f]
  exact integral_prod _ (hm.integrable_comp_of_integrable hf)

end HighDimPolya

end
end

/-! ## One-coordinate exponential mass in the original Fourier space

The radial integration retains precisely the chosen actual coordinate.
Its Fourier factor cancels to the full-dimensional Weyl density.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def coordinateExponentialMassConstant (T : ℝ) (M : ℕ) : ℝ :=
  2*fixedPowerShellMass M*Real.exp (T^2/2+1)

lemma coordinateExponentialMassConstant_nonneg (T : ℝ) (M : ℕ) :
    0 ≤ coordinateExponentialMassConstant T M :=
  mul_nonneg (mul_nonneg (by norm_num) (fixedPowerShellMass_nonneg M)) (Real.exp_pos _).le

lemma one_retained_rate {n : ℕ} (hd : 6 ≤ n+1) :
    1/2 ≤ retainedRadialRate (((n+1:ℕ):ℝ)/2) 1 ∧
    retainedRadialRate (((n+1:ℕ):ℝ)/2) 1 ≤ 1 ∧
    1-retainedRadialRate (((n+1:ℕ):ℝ)/2) 1 ≤ 1 := by
  have hdR : (6:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast hd
  have hd0 : (0:ℝ) < (n+1:ℕ) := by positivity
  have he : retainedRadialRate (((n+1:ℕ):ℝ)/2) 1 =
      1-3/((n+1:ℕ):ℝ) := by
    unfold retainedRadialRate
    norm_num
    field_simp

  have hdiv : 3/((n+1:ℕ):ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hd0).mpr
    linarith only [hdR]
  have hdiv0 : 0 ≤ 3/((n+1:ℕ):ℝ) := by positivity
  rw [he]
  constructor
  · linarith only [hdiv]
  constructor <;> linarith only [hdiv,hdiv0]

set_option maxHeartbeats 600000 in
theorem iterated_coordinateExponentialShell_mass {n : ℕ} (hd : 6 ≤ n+1)
    (T : ℝ) (M : ℕ) :
    let p : ℝ := ((n+1:ℕ):ℝ)/2
    let F := fun z : Ambient 1 => Real.exp (T*|z 0|)*
      ∫ y : Ambient n,fixedPowerShell M (‖y‖^2-p+‖z‖^2) ∂angularFrequencyMeasure n
    Integrable F (angularFrequencyMeasure 1) ∧
    (∫ z,F z ∂angularFrequencyMeasure 1) ≤
      radialWeylDensity (n+1)*coordinateExponentialMassConstant T M := by
  dsimp only
  let p : ℝ := ((n+1:ℕ):ℝ)/2
  let ρ := retainedRadialRate p 1
  let H := fun z : Ambient 1 => Real.exp (T*|z 0|-ρ*‖z‖^2)
  let F := fun z : Ambient 1 => Real.exp (T*|z 0|)*
    ∫ y : Ambient n,fixedPowerShell M (‖y‖^2-p+‖z‖^2) ∂angularFrequencyMeasure n
  let L := (radialWeylDensity (n+1)*(2*π)/Real.sqrt π)*fixedPowerShellMass M
  have hrates := one_retained_rate hd
  have hρ : 0 < ρ := by change 0 < retainedRadialRate _ 1; linarith only [hrates.1]
  have hid (z : Ambient 1) : ⟪z,coordinate (0 : Fin 1)⟫_ℝ=z 0 := by
    simp only [coordinate,EuclideanSpace.inner_single_right,one_mul,
      starRingEnd_apply,star_trivial]
  have hHi : Integrable H (angularFrequencyMeasure 1) := by
    have hh := (retainedGaussian_linear_bound hρ T (coordinate (0 : Fin 1))).1
    simp only [hid] at hh
    exact hh.smul_measure ENNReal.ofReal_ne_top
  have hHm : (∫ z : Ambient 1,H z)/Real.sqrt π ≤ 2*Real.exp (T^2/2+1) := by
    have hh := normalized_retainedGaussian_linear_le (L := 1) (C := 1) hrates.1 hrates.2.1
      (by simpa using hrates.2.2) T (coordinate (0 : Fin 1))
      (by simp [coordinate])
    simpa only [hid,pow_one,H,ρ,p] using hh
  have hL : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (div_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
      (by positivity)) (by positivity)) (fixedPowerShellMass_nonneg M)
  have hGi := hHi.const_mul L
  have hFG (z : Ambient 1) : F z ≤ L*H z := by
    have hh := mul_le_mul_of_nonneg_left
      (angular_fixedPowerShell_retained_bound (K := 1) (by omega) M hrates.1 (‖z‖^2))
      (Real.exp_pos (T*|z 0|)).le
    apply hh.trans_eq
    simp only [pow_one]
    dsimp [L,H,ρ,p]
    rw [show T*|z 0|-retainedRadialRate (((n+1:ℕ):ℝ)/2) 1*‖z‖^2 =
      T*|z 0|+(-retainedRadialRate (((n+1:ℕ):ℝ)/2) 1*‖z‖^2) by ring,Real.exp_add]
    ring
  have hsm : StronglyMeasurable
      (fun zy : Ambient 1 × Ambient n => fixedPowerShell M (‖zy.2‖^2-p+‖zy.1‖^2)) :=
    ((continuous_fixedPowerShell M).comp (by fun_prop)).stronglyMeasurable
  have hFsm : AEStronglyMeasurable F (angularFrequencyMeasure 1) :=
    (((by fun_prop : Continuous (fun z : Ambient 1 => Real.exp (T*|z 0|))).stronglyMeasurable).mul
      (hsm.integral_prod_right' (ν := angularFrequencyMeasure n))).aestronglyMeasurable
  have hFi : Integrable F (angularFrequencyMeasure 1) := hGi.mono' hFsm <|
    Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (show 0 ≤ F z by
        dsimp [F]
        exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun y => (fixedPowerShell_pos M _).le))]
      exact hFG z
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  rw [integral_const_mul,angularFrequencyMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul,pow_one]
  have hm := mul_le_mul_of_nonneg_left hHm
    (mul_nonneg (radialWeylDensity_pos (d := n+1) (by omega)).le
      (fixedPowerShellMass_nonneg M))
  convert hm using 1
  · dsimp [L]
    have hπ : (2*π:ℝ) ≠ 0 := by positivity
    field_simp
  · unfold coordinateExponentialMassConstant
    ring

set_option maxHeartbeats 600000 in
theorem angular_coordinateExponentialShell_mass {d : ℕ} (hd : 6 ≤ d)
    (T : ℝ) (M : ℕ) (i : Fin d) :
    Integrable (fun ξ : Ambient d => Real.exp (T*|ξ i|)*
      fixedPowerShell M (‖ξ‖^2-(d:ℝ)/2)) (angularFrequencyMeasure d) ∧
    (∫ ξ : Ambient d,Real.exp (T*|ξ i|)*fixedPowerShell M (‖ξ‖^2-(d:ℝ)/2)
      ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*coordinateExponentialMassConstant T M := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let Q := coordinateFrequencySplit i
  let p : ℝ := ((n+1:ℕ):ℝ)/2
  let G := fun zy : Ambient 1 × Ambient n => Real.exp (T*|zy.1 0|)*
    fixedPowerShell M (‖zy.2‖^2-p+‖zy.1‖^2)
  have hu := iterated_coordinateExponentialShell_mass hd T M
  have hGsm : AEStronglyMeasurable G
      ((angularFrequencyMeasure 1).prod (angularFrequencyMeasure n)) :=
    ((by dsimp [G,fixedPowerShell]; fun_prop : Continuous G).stronglyMeasurable).aestronglyMeasurable
  have hGi : Integrable G ((angularFrequencyMeasure 1).prod (angularFrequencyMeasure n)) := by
    apply (integrable_prod_iff hGsm).mpr
    constructor
    · exact Filter.Eventually.of_forall fun z =>
        (integrable_angular_fixedPowerShell M p (‖z‖^2)).const_mul (Real.exp (T*|z 0|))
    · convert hu.1 using 1
      funext z
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos M _).le)
  have hident (ξ : Ambient (n+1)) :
      G (Q ξ)=Real.exp (T*|ξ i|)*fixedPowerShell M (‖ξ‖^2-p) := by
    dsimp only [G]
    rw [coordinateFrequencySplit_first]
    have hn := coordinateFrequencySplit_norm_sq i ξ
    have hfirst : ‖(Q ξ).1‖^2=(ξ i)^2 := by
      simp [EuclideanSpace.real_norm_sq_eq,Q,coordinateFrequencySplit_first]
    rw [hfirst]
    congr 2
    linarith only [hn]
  have hQ := coordinateFrequencySplit_measurePreserving i
  refine ⟨(hQ.integrable_comp_of_integrable hGi).congr
    (Filter.Eventually.of_forall hident),?_⟩
  rw [← integral_congr_ae (Filter.Eventually.of_forall hident),
    hQ.integral_comp Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding G,
    integral_prod G hGi]
  have heq : (∫ z : Ambient 1,∫ y : Ambient n,G (z,y)
      ∂angularFrequencyMeasure n ∂angularFrequencyMeasure 1)=
      ∫ z : Ambient 1,Real.exp (T*|z 0|)*
        (∫ y : Ambient n,fixedPowerShell M (‖y‖^2-p+‖z‖^2)
          ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure 1 := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by dsimp [G]; rw [integral_const_mul]
  rw [heq]
  exact hu.2

end HighDimPolya

end
end

/-! ## Unrestricted fixed-power shell mass with the gradient lift

The full angular measure and full-dimensional Weyl density are retained.
Translations may be arbitrary in the complementary coordinates.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def retainedFixedPowerMassConstant (A : ℝ) (M : ℕ) : ℝ :=
  fixedPowerShellMass M*retainedLiftMassConstant A

lemma retainedFixedPowerMassConstant_nonneg (A : ℝ) (M : ℕ) :
    0≤retainedFixedPowerMassConstant A M :=
  mul_nonneg (fixedPowerShellMass_nonneg M) (Real.exp_pos _).le

set_option maxHeartbeats 1500000 in
theorem iterated_retainedFixedPowerMass_bound {n K : ℕ} (hn : 0<n) (hK : 1≤K)
    (A : ℝ) (M : ℕ) (hA : 0≤A) (hscale : 8*A≤(K:ℝ))
    (hdim : 4*K*(K+2)≤n+K) (r : Ambient K) (hr : ‖r‖^2≤1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
    let F := fun z => Real.exp (A*B z)*
      ∫ y : Ambient n,fixedPowerShell M (‖y‖^2-p+‖z‖^2) ∂angularFrequencyMeasure n
    Integrable F (angularFrequencyMeasure K) ∧
    (∫ z,F z ∂angularFrequencyMeasure K)≤
      radialWeylDensity (n+K)*retainedFixedPowerMassConstant A M := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let ρ := retainedRadialRate p K
  let B := fun z : Ambient K => 1/2+‖z-r‖^2/(K:ℝ)
  let H := fun z : Ambient K => Real.exp (A*B z)*Real.exp (-ρ*‖z‖^2)
  let F := fun z : Ambient K => Real.exp (A*B z)*
    ∫ y : Ambient n,fixedPowerShell M (‖y‖^2-p+‖z‖^2) ∂angularFrequencyMeasure n
  let L := (radialWeylDensity (n+K)*(2*π)^K/Real.sqrt π^K)*fixedPowerShellMass M
  have hL : 0≤L := by
    dsimp [L]
    exact mul_nonneg (div_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
      (by positivity)) (by positivity)) (fixedPowerShellMass_nonneg M)
  have hu := uniform_retainedLiftGaussian_mass hK A hA hscale hdim r hr
  have hHi : Integrable H (angularFrequencyMeasure K) :=
    hu.1.smul_measure ENNReal.ofReal_ne_top
  have hGi := hHi.const_mul L
  have hrates := retainedLiftGaussian_structural_rates hK A hA hscale hdim
  have hlo : 1/2≤ρ := by
    have ht : 0≤2*A/(K:ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) hA) (Nat.cast_nonneg K)
    linarith only [hrates.1,ht]
  have hFG (z : Ambient K) : F z≤L*H z := by
    have h := mul_le_mul_of_nonneg_left
      (angular_fixedPowerShell_retained_bound hn M hlo (‖z‖^2))
      (Real.exp_pos (A*B z)).le
    convert h using 1; dsimp [F,L,H,ρ,p]; ring
  have hsm : StronglyMeasurable
      (fun zy : Ambient K × Ambient n => fixedPowerShell M (‖zy.2‖^2-p+‖zy.1‖^2)) :=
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
    (show 0≤radialWeylDensity (n+K)*fixedPowerShellMass M from
      mul_nonneg (radialWeylDensity_pos (by omega)).le (fixedPowerShellMass_nonneg M))
  change radialWeylDensity (n+K)*fixedPowerShellMass M*
    ((∫ z,H z)/Real.sqrt π^K)≤
      radialWeylDensity (n+K)*fixedPowerShellMass M*retainedLiftMassConstant A at hm
  convert hm using 1
  · dsimp [L]
    have hπ : (2*π:ℝ)^K≠0 := by positivity
    field_simp
  · dsimp [retainedFixedPowerMassConstant]
    ring

set_option maxHeartbeats 1500000 in
/-- Full-space fixed-power shell mass. No integral bound is a
premise. The complementary translation has no size restriction. -/
theorem angular_retainedFrame_fixedPowerMass_bound {d K : ℕ} (hK : 1≤K)
    (A R : ℝ) (M : ℕ) (hA : 0≤A) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*A≤(K:ℝ)) (hdim : 4*K*(K+2)≤d)
    (e : Fin K → Fin d) (he : Function.Injective e) (r : Ambient d)
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2)≤1/(K:ℝ)) :
    let p : ℝ := (d:ℝ)/2
    let F := fun x : Ambient d => Real.exp (A*gradientLiftWeight R e x)*
      fixedPowerShell M (‖x+r‖^2-p)
    Integrable F (angularFrequencyMeasure d) ∧
    (∫ x,F x ∂angularFrequencyMeasure d)≤
      radialWeylDensity d*retainedFixedPowerMassConstant A M := by
  obtain ⟨n,hn,hd⟩ : ∃ n : ℕ,0<n ∧ d=n+K := by
    have hKd : K≤d := by nlinarith
    refine ⟨d-K,?_,?_⟩
    · have hh : K<4*K*(K+2) := by nlinarith
      omega
    · omega
  subst d
  dsimp only
  let Q := retainedFrameSplit e he
  let rz := (Q r).1
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let B := fun z : Ambient K => 1/2+‖z-rz‖^2/(K:ℝ)
  let G := fun zy : Ambient K × Ambient n => Real.exp (A*B zy.1)*
    fixedPowerShell M (‖zy.2‖^2-p+‖zy.1‖^2)
  have hrz : ‖rz‖^2≤1/(K:ℝ) :=
    (retainedFrameSplit_selection e he r).symm.trans_le hr
  have hu := iterated_retainedFixedPowerMass_bound hn hK A M hA hscale hdim rz hrz
  have hGsm : AEStronglyMeasurable G
      ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) :=
    ((by dsimp [G,B,fixedPowerShell]; fun_prop : Continuous G).stronglyMeasurable).aestronglyMeasurable
  have hGi : Integrable G ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) := by
    apply (integrable_prod_iff hGsm).mpr
    constructor
    · exact Filter.Eventually.of_forall fun z =>
        (integrable_angular_fixedPowerShell (n := n) M p (‖z‖^2)).const_mul (Real.exp (A*B z))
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
      G (Q (x+r))=Real.exp (A*gradientLiftWeight R e x)*fixedPowerShell M (‖x+r‖^2-p) := by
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
        (∫ y : Ambient n,fixedPowerShell M (‖y‖^2-p+‖z‖^2)
          ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure K := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by dsimp [G]; rw [integral_const_mul]
  rw [hint]
  exact hu.2

end HighDimPolya

end
end

/-! ## The all-shift majorant has dimension-uniform Fourier mass

Finite Jensen is followed by the elementary square inequality. The
gradient exponential and each coordinate exponential are integrated
against the same radial shell. No supremum is moved past an
integral.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def shiftMajorantLiftExponent (t : ℝ) (m : ℕ) : ℝ :=
  (m:ℝ)+4*(m:ℝ)/profileRatio t

lemma shiftMajorantLiftExponent_nonneg (t : ℝ) (m : ℕ) :
    0 ≤ shiftMajorantLiftExponent t m := by
  unfold shiftMajorantLiftExponent
  positivity [profileRatio_pos t]

lemma exp_product_le_double (x y : ℝ) :
    Real.exp x*Real.exp y ≤ Real.exp (2*x)+Real.exp (2*y) := by
  have h : Real.exp x*Real.exp y ≤ (Real.exp x)^2+(Real.exp y)^2 := by
    nlinarith only [sq_nonneg (Real.exp x-Real.exp y),
      sq_nonneg (Real.exp x),sq_nonneg (Real.exp y)]
  simpa only [← Real.exp_natCast_mul,Nat.cast_ofNat] using h

lemma exp_weighted_product_le {d : ℕ} (w : Fin d → ℝ)
    (hw : ∀ i,0 ≤ w i) (hsum : ∑ i,w i ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (y : Fin d → ℝ) :
    Real.exp x*(1+∑ i,w i*Real.exp (y i)) ≤
      2*Real.exp (2*x)+∑ i,w i*Real.exp (2*y i) := by
  have h₀ : Real.exp x ≤ Real.exp (2*x) :=
    Real.exp_le_exp.mpr (by linarith only [hx])
  have h₁ : (∑ i,w i*(Real.exp x*Real.exp (y i))) ≤
      Real.exp (2*x)+∑ i,w i*Real.exp (2*y i) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (exp_product_le_double x (y i)) (hw i)
    simp_rw [mul_add] at hh
    rw [Finset.sum_add_distrib,← Finset.sum_mul] at hh
    have hm := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (2*x)).le
    simp only [one_mul] at hm
    exact hh.trans (by linarith only [hm])
  have he : Real.exp x*(1+∑ i,w i*Real.exp (y i))=
      Real.exp x+∑ i,w i*(Real.exp x*Real.exp (y i)) := by
    rw [mul_add,mul_one,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  linarith only [add_le_add h₀ h₁]

def shiftMajorantMassConstant (t : ℝ) (m : ℕ) (S : ℝ) : ℝ :=
  shiftMajorantConstant t m*
    (2*retainedFixedPowerMassConstant (2*shiftMajorantLiftExponent t m) m+
      coordinateExponentialMassConstant (4*((m:ℝ)+4)*S) m)

lemma shiftMajorantMassConstant_nonneg (t : ℝ) (m : ℕ) (S : ℝ) :
    0 ≤ shiftMajorantMassConstant t m S :=
  mul_nonneg (shiftMajorantConstant_nonneg _ _) (add_nonneg
    (mul_nonneg (by norm_num) (retainedFixedPowerMassConstant_nonneg _ _))
    (coordinateExponentialMassConstant_nonneg _ _))

set_option maxHeartbeats 700000 in
theorem sourceShiftMajorant_separated_bound {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (m : ℕ) (a : Fin d → ℝ) (ha : ∀ i,0 ≤ a i)
    (S : ℝ) (hS : 0 < S) (hsum : ∑ i,a i ≤ S) (ξ : Ambient d) :
    sourceShiftMajorant E t R e m a ξ ≤
      shiftMajorantConstant t m*
        (2*(Real.exp (2*shiftMajorantLiftExponent t m*gradientLiftWeight R e ξ)*
          fixedPowerShell m (‖ξ‖^2-E))+
        ∑ i,(a i/S)*(Real.exp (4*((m:ℝ)+4)*S*|ξ i|)*
          fixedPowerShell m (‖ξ‖^2-E))) := by
  let w := fun i : Fin d => a i/S
  have hw : ∀ i,0 ≤ w i := fun i => div_nonneg (ha i) hS.le
  have htotal : ∑ i,w i ≤ 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact (div_le_one hS).mpr hsum
  have hp := exp_weighted_product_le w hw htotal
    (shiftMajorantLiftExponent t m*gradientLiftWeight R e ξ)
    (mul_nonneg (shiftMajorantLiftExponent_nonneg _ _) (gradientLiftWeight_pos _ _ _).le)
    (fun i => 2*((m:ℝ)+4)*S*|ξ i|)
  have hm := mul_le_mul_of_nonneg_left hp (mul_nonneg (shiftMajorantConstant_nonneg t m)
    (fixedPowerShell_pos m (‖ξ‖^2-E)).le)
  have he (i : Fin d) : 2*(2*((m:ℝ)+4)*S*|ξ i|)=4*((m:ℝ)+4)*S*|ξ i| := by ring
  simp_rw [he] at hm
  have hh := sourceShiftMajorant_coordinate_bound E t R e m a ha S hS hsum ξ
  apply hh.trans
  convert hm using 1
  · dsimp only [shiftMajorantLiftExponent]
    ring
  · have hs : (∑ i,(a i/S)*(Real.exp (4*((m:ℝ)+4)*S*|ξ i|)*
        fixedPowerShell m (‖ξ‖^2-E)))=
        (∑ i,(a i/S)*Real.exp (4*((m:ℝ)+4)*S*|ξ i|))*fixedPowerShell m (‖ξ‖^2-E) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hs]
    dsimp only [w]
    ring_nf
    simp only [mul_comm (S⁻¹)]

set_option maxHeartbeats 900000 in
/-- The all-shift sSup, with a constant depending only on t,m,S.
The premises are geometric scale and width conditions, not integral
estimates. -/
theorem angular_sourceShiftMajorant_mass {d K : ℕ} (hK : 1 ≤ K)
    (t R : ℝ) (m : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t m ≤ (K:ℝ))
    (hdim : 4*K*(K+2) ≤ d)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (a : Fin d → ℝ) (ha : ∀ i,0 ≤ a i)
    (S : ℝ) (hS : 0 < S) (hsum : ∑ i,a i ≤ S) :
    Integrable (sourceShiftMajorant ((d:ℝ)/2) t R e m a) (angularFrequencyMeasure d) ∧
    (∫ ξ,sourceShiftMajorant ((d:ℝ)/2) t R e m a ξ ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*shiftMajorantMassConstant t m S := by
  let L := shiftMajorantLiftExponent t m
  let U := 4*((m:ℝ)+4)*S
  let w := fun i : Fin d => a i/S
  let H := fun ξ : Ambient d => Real.exp (2*L*gradientLiftWeight R e ξ)*
    fixedPowerShell m (‖ξ‖^2-(d:ℝ)/2)
  let Z := fun i (ξ : Ambient d) => Real.exp (U*|ξ i|)*
    fixedPowerShell m (‖ξ‖^2-(d:ℝ)/2)
  let G := fun ξ : Ambient d => shiftMajorantConstant t m*(2*H ξ+∑ i,w i*Z i ξ)
  have hL : 0 ≤ 2*L := mul_nonneg (by norm_num) (shiftMajorantLiftExponent_nonneg _ _)
  have h6 : 6 ≤ d := by nlinarith
  have hscale' : 8*(2*L) ≤ (K:ℝ) := by dsimp [L]; linarith only [hscale]
  have hH := angular_retainedFrame_fixedPowerMass_bound hK (2*L) R m hL hR
    hscale' hdim e he 0 (by simp)
  simp only [add_zero] at hH
  have hZ := fun i : Fin d => angular_coordinateExponentialShell_mass h6 U m i
  have hZi : ∀ i,Integrable (fun ξ => w i*Z i ξ) (angularFrequencyMeasure d) :=
    fun i => (hZ i).1.const_mul (w i)
  have hsumI := integrable_finsetSum Finset.univ (fun i _ => hZi i)
  have hGi : Integrable G (angularFrequencyMeasure d) :=
    ((hH.1.const_mul (2:ℝ)).add hsumI).const_mul (shiftMajorantConstant t m)
  have hFG := sourceShiftMajorant_separated_bound ((d:ℝ)/2) t R e m a ha S hS hsum
  have hFi : Integrable (sourceShiftMajorant ((d:ℝ)/2) t R e m a)
      (angularFrequencyMeasure d) := hGi.mono'
    (continuous_sourceShiftMajorant _ _ _ _ _ _ ha).aestronglyMeasurable <|
      Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _)]
        exact hFG ξ
  have hw : ∀ i,0 ≤ w i := fun i => div_nonneg (ha i) hS.le
  have htotal : ∑ i,w i ≤ 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact (div_le_one hS).mpr hsum
  have hZmass : (∫ ξ : Ambient d,∑ i,w i*Z i ξ ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*coordinateExponentialMassConstant U m := by
    rw [integral_finsetSum Finset.univ (fun i _ => hZi i)]
    simp only [integral_const_mul]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hZ i).2 (hw i)
    rw [← Finset.sum_mul] at hh
    exact hh.trans (by
      have hm := mul_le_mul_of_nonneg_right htotal
        (mul_nonneg (radialWeylDensity_pos (d := d) (by omega)).le
          (coordinateExponentialMassConstant_nonneg U m))
      simpa only [one_mul] using hm)
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  change (∫ ξ : Ambient d,shiftMajorantConstant t m*(2*H ξ+∑ i,w i*Z i ξ)
    ∂angularFrequencyMeasure d) ≤ _
  rw [integral_const_mul,integral_add (hH.1.const_mul (2:ℝ)) hsumI,integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0:ℝ) ≤ 2)) hZmass)
    (shiftMajorantConstant_nonneg t m)
  apply hh.trans_eq
  dsimp [shiftMajorantMassConstant,L,U]
  ring

/-- Source widths; all their bounds have been proved by
telescoping, before applying the all-shift integral theorem. -/
theorem angular_sourceWidthMajorant_mass {n K : ℕ} (hK : 1 ≤ K)
    (t : ℝ) (m : ℕ)
    (hscale : 16*shiftMajorantLiftExponent t m ≤ (K:ℝ))
    (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    {az : ℝ} (haz0 : 0 ≤ az) (haz : az ≤ 1/(K:ℝ)) :
    Integrable (sourceShiftMajorant (((n+K:ℕ):ℝ)/2) t (Real.sqrt ((K:ℝ)/2)) e m
      (sourceShiftWidths n K az)) (angularFrequencyMeasure (n+K)) ∧
    (∫ ξ,sourceShiftMajorant (((n+K:ℕ):ℝ)/2) t (Real.sqrt ((K:ℝ)/2)) e m
      (sourceShiftWidths n K az) ξ ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*shiftMajorantMassConstant t m (1001/1000) := by
  exact angular_sourceShiftMajorant_mass hK t (Real.sqrt ((K:ℝ)/2)) m
    (Real.sq_sqrt (by positivity)) hscale hdim e he
    (sourceShiftWidths n K az) (sourceShiftWidths_nonneg n K haz0)
    (1001/1000) (by norm_num) (sum_sourceShiftWidths_le n hK haz)

end HighDimPolya

end
end

/-! ## The original gradient coordinates on a coordinate slice

The transverse frame contains every original lift coordinate except the
slice coordinate. Its completion is a subset of the coordinate
complement, not a replacement for the ambient space.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

def coordinateComplement {n : ℕ} (i : Fin (n+1)) (j : Fin n) : Fin (n+1) :=
  retainedFramePermutation (fun _ : Fin 1 => i)
    (fun _ _ _ => Subsingleton.elim _ _) (Fin.castAdd 1 j)

lemma coordinateComplement_injective {n : ℕ} (i : Fin (n+1)) :
    Function.Injective (coordinateComplement i) :=
  (retainedFramePermutation _ _).injective.comp (Fin.castAdd_injective n 1)

lemma coordinateFrequencySplit_second {n : ℕ} (i : Fin (n+1))
    (ξ : Ambient (n+1)) (j : Fin n) :
    (coordinateFrequencySplit i ξ).2 j=ξ (coordinateComplement i j) := by
  rfl

lemma coordinateComplement_ne {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    coordinateComplement i j ≠ i := by
  have hh := retainedFramePermutation_apply (fun _ : Fin 1 => i)
    (fun _ _ _ => Subsingleton.elim _ _) 0
  intro h
  have he := (retainedFramePermutation _ _).injective (h.trans hh.symm)
  have hv := congrArg Fin.val he
  simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero,Nat.add_zero] at hv
  omega

lemma coordinateComplement_exists {n : ℕ} (i j : Fin (n+1)) (hj : j ≠ i) :
    ∃ k : Fin n,coordinateComplement i k=j := by
  let p := retainedFramePermutation (fun _ : Fin 1 => i)
    (fun _ _ _ => Subsingleton.elim _ _)
  have hh : p (Fin.natAdd n (0 : Fin 1))=i := retainedFramePermutation_apply _ _ _
  have hlt : (p.symm j).val<n := by
    by_contra h
    have he : p.symm j=Fin.natAdd n (0 : Fin 1) := by
      apply Fin.ext
      simp only [Fin.val_natAdd,Fin.val_zero,Nat.add_zero]
      have hb := (p.symm j).isLt
      omega
    have hi : j=i := by
      calc
        j=p (p.symm j) := (p.apply_symm_apply j).symm
        _=i := he ▸ hh
    exact hj hi
  refine ⟨⟨(p.symm j).val,hlt⟩,?_⟩
  change p _=j
  rw [show Fin.castAdd 1 (⟨(p.symm j).val,hlt⟩ : Fin n)=p.symm j by rfl]
  exact p.apply_symm_apply j

set_option maxHeartbeats 600000 in
theorem exists_coordinateSliceFrame {n K : ℕ} (hKn : K ≤ n)
    (e : Fin K → Fin (n+1)) (he : Function.Injective e) (i : Fin (n+1)) :
    ∃ f : Fin K → Fin n,Function.Injective f ∧
      ∀ ξ : Ambient (n+1),
        (∑ j,(ξ (e j))^2) ≤
          (ξ i)^2+∑ j,((coordinateFrequencySplit i ξ).2 (f j))^2 := by
  let c := coordinateComplement i
  let S := Finset.univ.filter (fun j : Fin n => c j ∈ Finset.univ.image e)
  have hc : Function.Injective c := coordinateComplement_injective i
  have hSc : (S.image c).card=S.card := Finset.card_image_of_injective S hc
  have hsub : S.image c ⊆ Finset.univ.image e := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp hk).2
  have hSK : S.card ≤ K := by
    calc
      S.card=(S.image c).card := hSc.symm
      _ ≤ (Finset.univ.image e).card := Finset.card_le_card hsub
      _=K := by rw [Finset.card_image_of_injective _ he]; simp
  obtain ⟨T,hST,_,hT⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ S) hSK (by simpa using hKn)
  have hcard : Fintype.card T=K := by simpa using hT
  let b : Fin K ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin K → Fin n := fun j => (b j).val
  have hf : Function.Injective f := Subtype.val_injective.comp b.injective
  refine ⟨f,hf,fun ξ => ?_⟩
  have hcontains : Finset.univ.image e ⊆ insert i (T.image c) := by
    intro j hj
    by_cases hji : j=i
    · exact hji ▸ Finset.mem_insert_self _ _
    · obtain ⟨k,hk⟩ := coordinateComplement_exists i j hji
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨k,hST (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by simpa only [c,hk] using hj⟩),hk⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hcontains
    (fun j _ _ => sq_nonneg (ξ j))
  have hnot : i ∉ T.image c := by
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    exact coordinateComplement_ne i j hj
  rw [Finset.sum_insert hnot,Finset.sum_image (fun _ _ _ _ h => hc h),
    Finset.sum_image (fun _ _ _ _ h => he h)] at hsum
  have hTsum : (∑ j ∈ T,(ξ (c j))^2)=
      ∑ j : Fin K,((coordinateFrequencySplit i ξ).2 (f j))^2 := by
    rw [← Finset.sum_coe_sort T (fun j => (ξ (c j))^2)]
    rw [← Equiv.sum_comp b]
    simp only [f,coordinateFrequencySplit_second,c]
  rw [hTsum] at hsum
  exact hsum

end HighDimPolya

end
end

/-! ## Sharp transverse shell mass with the gradient lift

One additional retained coordinate is the fixed slice. The transverse
completion keeps at most K original coordinates, even when the slice
already belongs to the gradient frame.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

def retainedFixedPowerSliceConstant (A : ℝ) (M : ℕ) : ℝ :=
  fixedPowerShellMass M*Real.exp (3*A/2+1)

lemma retainedFixedPowerSliceConstant_nonneg (A : ℝ) (M : ℕ) :
    0 ≤ retainedFixedPowerSliceConstant A M :=
  mul_nonneg (fixedPowerShellMass_nonneg M) (Real.exp_pos _).le

def angularSliceDensity (d : ℕ) : ℝ :=
  radialWeylDensity d*(2*π)/Real.sqrt π

lemma angularSliceDensity_nonneg {d : ℕ} (hd : 0 < d) :
    0 ≤ angularSliceDensity d :=
  div_nonneg (mul_nonneg (radialWeylDensity_pos hd).le (by positivity)) (by positivity)

lemma retained_slice_rates {n K : ℕ} (hK : 1 ≤ K) {A : ℝ} (hA : 0 ≤ A)
    (hscale : 4*A ≤ (K:ℝ)) (hd : 4*K*(K+3) ≤ n+(K+1)) :
    let ρ := retainedRadialRate (((n+(K+1):ℕ):ℝ)/2) (K+1)
    3/4 ≤ ρ ∧ ρ ≤ 1 ∧
      1/2 ≤ ρ-A/(K:ℝ) ∧ ρ-A/(K:ℝ) ≤ 1 ∧
        (K:ℝ)*(1-(ρ-A/(K:ℝ))) ≤ A+1 := by
  dsimp only
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0:ℝ) < K := by linarith only [hKr]
  have hdr : 4*(K:ℝ)*((K:ℝ)+3) ≤ (n+(K+1):ℕ) := by exact_mod_cast hd
  have hd0 : (0:ℝ) < (n+(K+1):ℕ) := by positivity
  have he : retainedRadialRate (((n+(K+1):ℕ):ℝ)/2) (K+1)=
      1-((K:ℝ)+3)/((n+(K+1):ℕ):ℝ) := by
    unfold retainedRadialRate
    push_cast
    field_simp
    ring
  have hdiv : ((K:ℝ)+3)/((n+(K+1):ℕ):ℝ) ≤ 1/(4*(K:ℝ)) := by
    apply (div_le_div_iff₀ hd0 (by positivity : 0 < 4*(K:ℝ))).mpr
    nlinarith only [hdr]
  have hfour : 1/(4*(K:ℝ)) ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*(K:ℝ))).mpr
    linarith only [hKr]
  have hcost : (K:ℝ)*(((K:ℝ)+3)/((n+(K+1):ℕ):ℝ)) ≤ 1/4 := by
    have hh := mul_le_mul_of_nonneg_left hdiv hK0.le
    have hc : (K:ℝ)*(1/(4*(K:ℝ)))=1/4 := by field_simp
    rwa [hc] at hh
  have hAdiv : A/(K:ℝ) ≤ 1/4 := by
    apply (div_le_iff₀ hK0).mpr
    linarith only [hscale]
  have hA0 : 0 ≤ A/(K:ℝ) := div_nonneg hA hK0.le
  have hdv0 : 0 ≤ ((K:ℝ)+3)/((n+(K+1):ℕ):ℝ) := by positivity
  rw [he]
  refine ⟨by linarith only [hdiv,hfour],by linarith only [hdv0],
    by linarith only [hdiv,hfour,hAdiv],by linarith only [hdv0,hA0],?_⟩
  have heq : (K:ℝ)*(1-(1-((K:ℝ)+3)/((n+(K+1):ℕ):ℝ)-A/(K:ℝ))) =
      (K:ℝ)*(((K:ℝ)+3)/((n+(K+1):ℕ):ℝ))+A := by field_simp; ring
  rw [heq]
  linarith only [hcost]

set_option maxHeartbeats 1200000 in
theorem iterated_retainedFixedPowerSlice {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (A : ℝ) (M : ℕ) (hA : 0 ≤ A) (hscale : 4*A ≤ (K:ℝ))
    (hd : 4*K*(K+3) ≤ n+(K+1)) (x : ℝ) :
    let p : ℝ := ((n+(K+1):ℕ):ℝ)/2
    let F := fun z : Ambient K => Real.exp (A*(1/2+(x^2+‖z‖^2)/(K:ℝ)))*
      ∫ y : Ambient n,fixedPowerShell M (‖y‖^2-p+(x^2+‖z‖^2))
        ∂angularFrequencyMeasure n
    Integrable F (angularFrequencyMeasure K) ∧
      (∫ z,F z ∂angularFrequencyMeasure K) ≤
        angularSliceDensity (n+(K+1))*retainedFixedPowerSliceConstant A M*
          Real.exp (-x^2/2) := by
  dsimp only
  let p : ℝ := ((n+(K+1):ℕ):ℝ)/2
  let ρ := retainedRadialRate p (K+1)
  let β := ρ-A/(K:ℝ)
  let c := Real.exp (A/2+(A/(K:ℝ)-ρ)*x^2)
  let H := fun z : Ambient K => c*Real.exp (-β*‖z‖^2)
  let F := fun z : Ambient K => Real.exp (A*(1/2+(x^2+‖z‖^2)/(K:ℝ)))*
    ∫ y : Ambient n,fixedPowerShell M (‖y‖^2-p+(x^2+‖z‖^2))
      ∂angularFrequencyMeasure n
  let L := (radialWeylDensity (n+(K+1))*(2*π)^(K+1)/Real.sqrt π^(K+1))*
    fixedPowerShellMass M
  have hr := retained_slice_rates hK hA hscale hd
  have hρ : 1/2 ≤ ρ := by dsimp [ρ,p]; linarith only [hr.1]
  have hβ : 0 < β := by change 0 < ρ-A/(K:ℝ); linarith only [hr.2.2.1]
  have hHi : Integrable H (angularFrequencyMeasure K) :=
    (integrable_angular_gaussian hβ).const_mul c
  have hL : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (div_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
      (by positivity)) (by positivity)) (fixedPowerShellMass_nonneg M)
  have hFG (z : Ambient K) : F z ≤ L*H z := by
    have hh := mul_le_mul_of_nonneg_left
      (angular_fixedPowerShell_retained_bound (K := K+1) hn M hρ (x^2+‖z‖^2))
      (Real.exp_pos (A*(1/2+(x^2+‖z‖^2)/(K:ℝ)))).le
    apply hh.trans_eq
    have he : Real.exp (A*(1/2+(x^2+‖z‖^2)/(K:ℝ)))*
        Real.exp (-ρ*(x^2+‖z‖^2))=c*Real.exp (-β*‖z‖^2) := by
      dsimp only [c,β]
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    dsimp only [L,H]
    change Real.exp (A*(1/2+(x^2+‖z‖^2)/(K:ℝ)))*
      ((radialWeylDensity (n+(K+1))*(2*π)^(K+1)/Real.sqrt π^(K+1))*
        (Real.exp (-ρ*(x^2+‖z‖^2))*fixedPowerShellMass M))=_
    linear_combination
      (radialWeylDensity (n+(K+1))*(2*π)^(K+1)/Real.sqrt π^(K+1))*
        fixedPowerShellMass M*he
  have hsm : StronglyMeasurable
      (fun zy : Ambient K × Ambient n =>
        fixedPowerShell M (‖zy.2‖^2-p+(x^2+‖zy.1‖^2))) :=
    ((continuous_fixedPowerShell M).comp (by fun_prop)).stronglyMeasurable
  have hFsm : AEStronglyMeasurable F (angularFrequencyMeasure K) :=
    ((by fun_prop : Continuous (fun z : Ambient K =>
      Real.exp (A*(1/2+(x^2+‖z‖^2)/(K:ℝ))))).stronglyMeasurable.mul
        (hsm.integral_prod_right' (ν := angularFrequencyMeasure n))).aestronglyMeasurable
  have hFi : Integrable F (angularFrequencyMeasure K) := (hHi.const_mul L).mono' hFsm <|
    Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (show 0 ≤ F z by
        dsimp [F]
        exact mul_nonneg (Real.exp_pos _).le
          (integral_nonneg fun y => (fixedPowerShell_pos _ _).le))]
      exact hFG z
  have hHm := normalized_retainedGaussian_le (K := K) (C := A+1)
    hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
  change (∫ z : Ambient K,Real.exp (-β*‖z‖^2))/Real.sqrt π^K ≤ Real.exp (A+1) at hHm
  have hc : c ≤ Real.exp (A/2)*Real.exp (-x^2/2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hr.2.2.1 (sq_nonneg x)
    change A/2+(A/(K:ℝ)-ρ)*x^2 ≤ A/2+ -x^2/2
    linarith only [hh]
  refine ⟨hFi,(integral_mono hFi (hHi.const_mul L) hFG).trans ?_⟩
  rw [integral_const_mul]
  change L*(∫ z : Ambient K,c*Real.exp (-β*‖z‖^2)
    ∂angularFrequencyMeasure K) ≤ _
  rw [integral_const_mul,angularFrequencyMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  have hm := mul_le_mul hc hHm
    (div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) (by positivity))
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hh := mul_le_mul_of_nonneg_left hm (mul_nonneg
    (angularSliceDensity_nonneg (d := n+(K+1)) (by omega)) (fixedPowerShellMass_nonneg M))
  have heq : L*(c*(((2*π:ℝ)^K)⁻¹*∫ z : Ambient K,
      Real.exp (-β*‖z‖^2))) =
      angularSliceDensity (n+(K+1))*fixedPowerShellMass M*
        (c*((∫ z : Ambient K,Real.exp (-β*‖z‖^2))/Real.sqrt π^K)) := by
    dsimp [L,angularSliceDensity]
    rw [pow_succ,pow_succ]
    have hπ : (2*π:ℝ)^K ≠ 0 := by positivity
    have hsπ : Real.sqrt π ≠ 0 := by positivity
    field_simp

  rw [heq]
  apply hh.trans_eq
  · have hex : Real.exp (A/2)*Real.exp (A+1)=Real.exp (3*A/2+1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [retainedFixedPowerSliceConstant]
    linear_combination angularSliceDensity (n+(K+1))*fixedPowerShellMass M*
      Real.exp (-x^2/2)*hex

set_option maxHeartbeats 1200000 in
theorem angular_retainedFrame_fixedPowerSlice {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (A : ℝ) (M : ℕ) (hA : 0 ≤ A) (hscale : 4*A ≤ (K:ℝ))
    (hd : 4*K*(K+3) ≤ (n+K)+1)
    (f : Fin K → Fin (n+K)) (hf : Function.Injective f) (x : ℝ) :
    let p : ℝ := (((n+K)+1:ℕ):ℝ)/2
    let F := fun y : Ambient (n+K) =>
      Real.exp (A*(1/2+(x^2+∑ j,(y (f j))^2)/(K:ℝ)))*
        fixedPowerShell M (‖y‖^2-p+x^2)
    Integrable F (angularFrequencyMeasure (n+K)) ∧
      (∫ y,F y ∂angularFrequencyMeasure (n+K)) ≤
        angularSliceDensity ((n+K)+1)*retainedFixedPowerSliceConstant A M*
          Real.exp (-x^2/2) := by
  dsimp only
  let Q := retainedFrameSplit f hf
  let p : ℝ := (((n+K)+1:ℕ):ℝ)/2
  let G := fun zy : Ambient K × Ambient n =>
    Real.exp (A*(1/2+(x^2+‖zy.1‖^2)/(K:ℝ)))*
      fixedPowerShell M (‖zy.2‖^2-p+(x^2+‖zy.1‖^2))
  have hu := iterated_retainedFixedPowerSlice hn hK A M hA hscale hd x
  have hGsm : AEStronglyMeasurable G
      ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) :=
    ((by dsimp [G,fixedPowerShell]; fun_prop : Continuous G).stronglyMeasurable).aestronglyMeasurable
  have hGi : Integrable G ((angularFrequencyMeasure K).prod (angularFrequencyMeasure n)) := by
    apply (integrable_prod_iff hGsm).mpr
    constructor
    · exact Filter.Eventually.of_forall fun z =>
        (integrable_angular_fixedPowerShell (n := n) M p (x^2+‖z‖^2)).const_mul
          (Real.exp (A*(1/2+(x^2+‖z‖^2)/(K:ℝ))))
    · convert hu.1 using 1
      funext z
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y =>
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le)
  have hid (y : Ambient (n+K)) :
      G (Q y)=Real.exp (A*(1/2+(x^2+∑ j,(y (f j))^2)/(K:ℝ)))*
        fixedPowerShell M (‖y‖^2-p+x^2) := by
    dsimp only [G]
    have hnorm := retainedFrameSplit_norm_sq f hf y
    have hsel : ‖(Q y).1‖^2=∑ j,(y (f j))^2 := by
      simp only [EuclideanSpace.real_norm_sq_eq,Q,retainedFrameSplit_fst]
    change ‖y‖^2=‖(Q y).1‖^2+‖(Q y).2‖^2 at hnorm
    rw [hsel] at hnorm
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Q,retainedFrameSplit_fst]
    congr 2
    linarith only [hnorm]
  have hQ := retainedFrameSplit_angular_measurePreserving f hf
  refine ⟨(hQ.integrable_comp_of_integrable hGi).congr
    (Filter.Eventually.of_forall hid),?_⟩
  rw [← integral_congr_ae (Filter.Eventually.of_forall hid),
    hQ.integral_comp Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding G,
    integral_prod G hGi]
  have heq : (∫ z : Ambient K,∫ y : Ambient n,G (z,y)
      ∂angularFrequencyMeasure n ∂angularFrequencyMeasure K)=
      ∫ z : Ambient K,Real.exp (A*(1/2+(x^2+‖z‖^2)/(K:ℝ)))*
        (∫ y : Ambient n,fixedPowerShell M (‖y‖^2-p+(x^2+‖z‖^2))
          ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure K := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by dsimp [G]; rw [integral_const_mul]
  rw [heq]
  exact hu.2

set_option maxHeartbeats 1200000 in
/-- Transverse slice of the original gradient frame. Coincidence
of a lift coordinate with the slice coordinate is allowed. -/
theorem angular_actualLift_fixedPowerSlice {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (A R : ℝ) (M : ℕ) (hA : 0 ≤ A) (hR : R^2=(K:ℝ)/2)
    (hscale : 4*A ≤ (K:ℝ)) (hd : 4*K*(K+3) ≤ (n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (i : Fin ((n+K)+1)) (s : Ambient 1) :
    let Q := coordinateFrequencySplit i
    let p : ℝ := (((n+K)+1:ℕ):ℝ)/2
    let F := fun y : Ambient (n+K) =>
      Real.exp (A*gradientLiftWeight R e (Q.symm (s,y)))*
        fixedPowerShell M (‖Q.symm (s,y)‖^2-p)
    Integrable F (angularFrequencyMeasure (n+K)) ∧
      (∫ y,F y ∂angularFrequencyMeasure (n+K)) ≤
        angularSliceDensity ((n+K)+1)*retainedFixedPowerSliceConstant A M*
          Real.exp (-(s 0)^2/2) := by
  dsimp only
  let Q := coordinateFrequencySplit i
  let p : ℝ := (((n+K)+1:ℕ):ℝ)/2
  obtain ⟨f,hf,hframe⟩ := exists_coordinateSliceFrame
    (show K ≤ n+K by omega) e he i
  let G := fun y : Ambient (n+K) =>
    Real.exp (A*(1/2+((s 0)^2+∑ j,(y (f j))^2)/(K:ℝ)))*
      fixedPowerShell M (‖y‖^2-p+(s 0)^2)
  let F := fun y : Ambient (n+K) =>
    Real.exp (A*gradientLiftWeight R e (Q.symm (s,y)))*
      fixedPowerShell M (‖Q.symm (s,y)‖^2-p)
  have hu := angular_retainedFrame_fixedPowerSlice hn hK A M hA hscale hd f hf (s 0)
  have hi (y : Ambient (n+K)) : (Q.symm (s,y)) i=s 0 := by
    have hh := coordinateFrequencySplit_first i (Q.symm (s,y))
    simpa only [Q,Q.apply_symm_apply] using hh.symm
  have hy (y : Ambient (n+K)) : ‖Q.symm (s,y)‖^2=(s 0)^2+‖y‖^2 := by
    have hh := coordinateFrequencySplit_norm_sq i (Q.symm (s,y))
    simpa only [hi,Q,Q.apply_symm_apply] using hh
  have hb (y : Ambient (n+K)) :
      gradientLiftWeight R e (Q.symm (s,y)) ≤
        1/2+((s 0)^2+∑ j,(y (f j))^2)/(K:ℝ) := by
    have hh := hframe (Q.symm (s,y))
    have hq : coordinateFrequencySplit i (Q.symm (s,y))=(s,y) := Q.apply_symm_apply _
    simp only [hq,hi] at hh
    unfold gradientLiftWeight
    rw [hR]
    simp only [coordinate,EuclideanSpace.inner_single_right,one_mul,
      starRingEnd_apply,star_trivial]
    have hK0 : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hdv := div_le_div_of_nonneg_right hh hK0.le
    rw [show 2*((K:ℝ)/2)=(K:ℝ) by ring]
    exact add_le_add (le_refl _) hdv
  have hFG (y : Ambient (n+K)) : F y ≤ G y := by
    dsimp only [F,G]
    rw [hy]
    have hs : (s 0)^2+‖y‖^2-p=‖y‖^2-p+(s 0)^2 := by ring
    rw [hs]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb y) hA))
      (fixedPowerShell_pos _ _).le
  have hmap : Continuous (fun y : Ambient (n+K) => Q.symm (s,y)) :=
    Q.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hFc : Continuous F := by
    dsimp only [F]
    exact (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_gradientLiftWeight R e).comp hmap))).mul
        ((continuous_fixedPowerShell M).comp ((hmap.norm.pow 2).sub continuous_const))
  have hFi : Integrable F (angularFrequencyMeasure (n+K)) := hu.1.mono'
    hFc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (show 0 ≤ F y from
        mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le)]
      exact hFG y)
  exact ⟨hFi,(integral_mono hFi hu.1 hFG).trans hu.2⟩

end HighDimPolya

end
end

/-! ## A coordinate exponential on every Fourier slice

The rank-one case of the gradient slice theorem includes both
coincident and distinct coordinates. Completing the square costs only
one scalar exponential.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def coordinateExponentialSliceConstant (T : ℝ) (M : ℕ) : ℝ :=
  Real.exp (T^2)*retainedFixedPowerSliceConstant (1/4) M

lemma coordinateExponentialSliceConstant_nonneg (T : ℝ) (M : ℕ) :
    0 ≤ coordinateExponentialSliceConstant T M :=
  mul_nonneg (Real.exp_pos _).le (retainedFixedPowerSliceConstant_nonneg _ _)

lemma coordinate_linear_le_lift {d : ℕ} (T : ℝ) (j : Fin d) (ξ : Ambient d) :
    T*|ξ j| ≤ T^2+(1/4)*gradientLiftWeight (Real.sqrt (1/2))
      (fun _ : Fin 1 => j) ξ := by
  have hh := sq_nonneg (T-|ξ j|/2)
  unfold gradientLiftWeight
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  simp only [Fin.sum_univ_one,coordinate,EuclideanSpace.inner_single_right,
    one_mul,starRingEnd_apply,star_trivial]
  nlinarith only [hh,sq_abs (ξ j)]

set_option maxHeartbeats 900000 in
theorem angular_coordinateExponentialSlice {n : ℕ} (hd : 16 ≤ n+1)
    (T : ℝ) (M : ℕ) (i j : Fin (n+1)) (s : Ambient 1) :
    let Q := coordinateFrequencySplit i
    let p : ℝ := ((n+1:ℕ):ℝ)/2
    let F := fun y : Ambient n => Real.exp (T*|Q.symm (s,y) j|)*
      fixedPowerShell M (‖Q.symm (s,y)‖^2-p)
    Integrable F (angularFrequencyMeasure n) ∧
      (∫ y,F y ∂angularFrequencyMeasure n) ≤
        angularSliceDensity (n+1)*coordinateExponentialSliceConstant T M*
          Real.exp (-(s 0)^2/2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  dsimp only
  let Q := coordinateFrequencySplit i
  let p : ℝ := (((m+1)+1:ℕ):ℝ)/2
  let e := fun _ : Fin 1 => j
  let H := fun y : Ambient (m+1) =>
    Real.exp ((1/4)*gradientLiftWeight (Real.sqrt (1/2)) e (Q.symm (s,y)))*
      fixedPowerShell M (‖Q.symm (s,y)‖^2-p)
  let F := fun y : Ambient (m+1) => Real.exp (T*|Q.symm (s,y) j|)*
    fixedPowerShell M (‖Q.symm (s,y)‖^2-p)
  let G := fun y => Real.exp (T^2)*H y
  have hu := angular_actualLift_fixedPowerSlice (K := 1) (by omega : 0 < m)
    (by omega) (1/4) (Real.sqrt (1/2)) M (by norm_num)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
    (by simpa using hd) e (fun _ _ _ => Subsingleton.elim _ _) i s
  have hGi : Integrable G (angularFrequencyMeasure (m+1)) := hu.1.const_mul _
  have hFG (y : Ambient (m+1)) : F y ≤ G y := by
    have hh := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (coordinate_linear_le_lift T j (Q.symm (s,y))))
      (fixedPowerShell_pos M (‖Q.symm (s,y)‖^2-p)).le
    rw [Real.exp_add] at hh
    exact hh.trans_eq (by dsimp [F,G,H,e]; ring)
  have hmap : Continuous (fun y : Ambient (m+1) => Q.symm (s,y)) :=
    Q.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hFc : Continuous F := by
    dsimp only [F]
    exact (Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj j).continuous.comp hmap).abs)).mul
        ((continuous_fixedPowerShell M).comp ((hmap.norm.pow 2).sub continuous_const))
  have hFi : Integrable F (angularFrequencyMeasure (m+1)) :=
    hGi.mono' hFc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (show 0 ≤ F y from
        mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le)]
      exact hFG y)
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  change (∫ y : Ambient (m+1),Real.exp (T^2)*H y ∂angularFrequencyMeasure (m+1)) ≤ _
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hu.2 (Real.exp_pos _).le).trans_eq
    (by dsimp [coordinateExponentialSliceConstant]; ring)

end HighDimPolya

end
end

/-! ## The all-shift supremum on every coordinate slice

The supremum stays inside the transverse integral. The same actual
gradient weight and shell occur in all terms of the Jensen bound.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def shiftMajorantSliceConstant (t : ℝ) (M : ℕ) (S : ℝ) : ℝ :=
  shiftMajorantConstant t M*
    (2*retainedFixedPowerSliceConstant (2*shiftMajorantLiftExponent t M) M+
      coordinateExponentialSliceConstant (4*((M:ℝ)+4)*S) M)

lemma shiftMajorantSliceConstant_nonneg (t : ℝ) (M : ℕ) (S : ℝ) :
    0 ≤ shiftMajorantSliceConstant t M S :=
  mul_nonneg (shiftMajorantConstant_nonneg _ _) (add_nonneg
    (mul_nonneg (by norm_num) (retainedFixedPowerSliceConstant_nonneg _ _))
    (coordinateExponentialSliceConstant_nonneg _ _))

set_option maxHeartbeats 1500000 in
theorem angular_sourceShiftMajorant_slice {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*shiftMajorantLiftExponent t M ≤ (K:ℝ))
    (hd : 4*K*(K+3) ≤ (n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ i,0 ≤ a i)
    (S : ℝ) (hS : 0 < S) (hsum : ∑ i,a i ≤ S)
    (i : Fin ((n+K)+1)) (s : Ambient 1) :
    let Q := coordinateFrequencySplit i
    let p : ℝ := (((n+K)+1:ℕ):ℝ)/2
    let F := fun y : Ambient (n+K) => sourceShiftMajorant p t R e M a (Q.symm (s,y))
    Integrable F (angularFrequencyMeasure (n+K)) ∧
      (∫ y,F y ∂angularFrequencyMeasure (n+K)) ≤
        angularSliceDensity ((n+K)+1)*shiftMajorantSliceConstant t M S*
          Real.exp (-(s 0)^2/2) := by
  dsimp only
  let d := (n+K)+1
  let Q := coordinateFrequencySplit i
  let p : ℝ := (d:ℝ)/2
  let μ := angularFrequencyMeasure (n+K)
  let L := shiftMajorantLiftExponent t M
  let U := 4*((M:ℝ)+4)*S
  let w := fun j : Fin d => a j/S
  let H := fun y : Ambient (n+K) =>
    Real.exp (2*L*gradientLiftWeight R e (Q.symm (s,y)))*
      fixedPowerShell M (‖Q.symm (s,y)‖^2-p)
  let Z := fun j (y : Ambient (n+K)) =>
    Real.exp (U*|Q.symm (s,y) j|)*fixedPowerShell M (‖Q.symm (s,y)‖^2-p)
  let F := fun y : Ambient (n+K) => sourceShiftMajorant p t R e M a (Q.symm (s,y))
  let G := fun y : Ambient (n+K) => shiftMajorantConstant t M*(2*H y+∑ j,w j*Z j y)
  have hL : 0 ≤ 2*L := mul_nonneg (by norm_num) (shiftMajorantLiftExponent_nonneg _ _)
  have h16 : 16 ≤ (n+K)+1 := by nlinarith only [hd,hK]
  have hH := angular_actualLift_fixedPowerSlice hn hK (2*L) R M hL hR
    (by dsimp [L]; linarith only [hscale]) hd e he i s
  have hZ := fun j : Fin d => angular_coordinateExponentialSlice h16 U M i j s
  have hZi : ∀ j,Integrable (fun y => w j*Z j y) μ := fun j => (hZ j).1.const_mul (w j)
  have hsumI := integrable_finsetSum Finset.univ (fun j _ => hZi j)
  have hGi : Integrable G μ := ((hH.1.const_mul (2:ℝ)).add hsumI).const_mul _
  have hFG (y : Ambient (n+K)) : F y ≤ G y :=
    sourceShiftMajorant_separated_bound p t R e M a ha S hS hsum (Q.symm (s,y))
  have hmap : Continuous (fun y : Ambient (n+K) => Q.symm (s,y)) :=
    Q.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hFi : Integrable F μ := hGi.mono'
    ((continuous_sourceShiftMajorant p t R e M a ha).comp hmap).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _)]
      exact hFG y)
  have hw : ∀ j,0 ≤ w j := fun j => div_nonneg (ha j) hS.le
  have htotal : ∑ j,w j ≤ 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact (div_le_one hS).mpr hsum
  have hZmass : (∫ y : Ambient (n+K),∑ j,w j*Z j y ∂μ) ≤
      angularSliceDensity d*coordinateExponentialSliceConstant U M*Real.exp (-(s 0)^2/2) := by
    rw [integral_finsetSum Finset.univ (fun j _ => hZi j)]
    simp only [integral_const_mul]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_left (hZ j).2 (hw j)
    rw [← Finset.sum_mul] at hh
    exact hh.trans (by
      have hm := mul_le_mul_of_nonneg_right htotal (mul_nonneg
        (mul_nonneg (angularSliceDensity_nonneg (d := d) (by dsimp [d]; omega))
          (coordinateExponentialSliceConstant_nonneg U M)) (Real.exp_pos (-(s 0)^2/2)).le)
      simpa only [one_mul] using hm)
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  change (∫ y : Ambient (n+K),shiftMajorantConstant t M*(2*H y+∑ j,w j*Z j y) ∂μ) ≤ _
  rw [integral_const_mul,integral_add (f := fun y => 2*H y)
    (g := fun y => ∑ j,w j*Z j y) (hH.1.const_mul (2:ℝ)) hsumI,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0:ℝ) ≤ 2)) hZmass)
      (shiftMajorantConstant_nonneg _ _)).trans_eq
        (by dsimp [shiftMajorantSliceConstant,L,U,d]; ring)

set_option maxHeartbeats 1500000 in
/-- The same bound in arbitrary dimension; the transverse remainder is
chosen by arithmetic, with no parity restriction. -/
theorem angular_sourceShiftMajorant_slice_dimension {d K : ℕ} (hK : 1 ≤ K)
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*shiftMajorantLiftExponent t M ≤ (K:ℝ))
    (hd : 4*K*(K+3) ≤ d)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (a : Fin d → ℝ) (ha : ∀ i,0 ≤ a i)
    (S : ℝ) (hS : 0 < S) (hsum : ∑ i,a i ≤ S)
    (N : ℕ) (hdN : d=N+1) (i : Fin (N+1)) (s : Ambient 1) :
      let ed : Fin K → Fin (N+1) := fun j => Fin.cast hdN (e j)
      let ad : Fin (N+1) → ℝ := fun j => a (Fin.cast hdN.symm j)
      let F := fun y : Ambient N => sourceShiftMajorant (((N+1:ℕ):ℝ)/2)
        t R ed M ad ((coordinateFrequencySplit i).symm (s,y))
      Integrable F (angularFrequencyMeasure N) ∧
        (∫ y,F y ∂angularFrequencyMeasure N) ≤
          angularSliceDensity (N+1)*shiftMajorantSliceConstant t M S*
            Real.exp (-(s 0)^2/2) := by
  subst d
  obtain ⟨n,hn,rfl⟩ : ∃ n : ℕ,0 < n ∧ N=n+K := by
    have hKd : K+1 < N+1 := by nlinarith only [hd,hK]
    refine ⟨N-K,by omega,by omega⟩
  simpa only [Fin.cast_refl,id_eq] using angular_sourceShiftMajorant_slice hn hK t R M
    hR hscale hd e he a ha S hS hsum i s

/-- The y/z widths from the source, including their telescoping
sum. There is no assumed slice estimate. -/
theorem angular_sourceWidthMajorant_slice {n K : ℕ} (hK : 1 ≤ K)
    (t : ℝ) (M : ℕ)
    (hscale : 8*shiftMajorantLiftExponent t M ≤ (K:ℝ))
    (hd : 4*K*(K+3) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    {az : ℝ} (haz0 : 0 ≤ az) (haz : az ≤ 1/(K:ℝ))
    (N : ℕ) (hdN : n+K=N+1) (i : Fin (N+1)) (s : Ambient 1) :
    let ed : Fin K → Fin (N+1) := fun j => Fin.cast hdN (e j)
    let ad : Fin (N+1) → ℝ := fun j => sourceShiftWidths n K az (Fin.cast hdN.symm j)
    let F := fun y : Ambient N => sourceShiftMajorant (((N+1:ℕ):ℝ)/2)
      t (Real.sqrt ((K:ℝ)/2)) ed M ad ((coordinateFrequencySplit i).symm (s,y))
    Integrable F (angularFrequencyMeasure N) ∧
      (∫ y,F y ∂angularFrequencyMeasure N) ≤
        angularSliceDensity (N+1)*shiftMajorantSliceConstant t M (1001/1000)*
          Real.exp (-(s 0)^2/2) := by
  exact angular_sourceShiftMajorant_slice_dimension hK t (Real.sqrt ((K:ℝ)/2)) M
    (Real.sq_sqrt (by positivity)) hscale hd e he
    (sourceShiftWidths n K az) (sourceShiftWidths_nonneg n K haz0)
    (1001/1000) (by norm_num) (sum_sourceShiftWidths_le n hK haz) N hdN i s

end HighDimPolya

end
end
