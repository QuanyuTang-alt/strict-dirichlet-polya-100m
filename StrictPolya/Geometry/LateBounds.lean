/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.FrameTail
public import StrictPolya.Geometry.RowIntegral
import Mathlib.Tactic

/-! # Uniform mass and gradient at all late rows, including the central row -/

/-! ## Uniform Lipschitz and support properties of late amplitudes -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false

namespace Late
open Rows Multipliers Translation
variable {d : ℕ} {k : Fin (4*d)} {i : Index (4*d)}

def bareMask (i : Index (4*d)) (out : Bool) (ξ : Ambient d) : ℝ :=
  match i with
  | none => if out then (masks d).remaining (4*d) ξ else 0
  | some k => (masks d).remaining (if out then k.val else k.val+1) ξ * (masks d).h k ξ

theorem bareMask_eq (i : Index (4*d)) (out : Bool) (ξ : Ambient d) :
    Channel.mask i out ξ = bareMask i out ξ * taper ξ := by
  cases i with
  | none =>
    cases out
    · exact (zero_mul _).symm
    · rw [Channel.mask_out,system,Masks.output_sq_none]
      rfl
  | some k =>
    rw [Channel.mask_eq]
    cases out
    · rw [Early.angular_input];rfl
    · rw [Early.angular_output];rfl

theorem bareMask_mem (i : Index (4*d)) (out : Bool) (ξ : Ambient d) :
    bareMask i out ξ ∈ Icc 0 1 := by
  cases i with
  | none =>
    cases out
    · exact ⟨le_rfl,zero_le_one⟩
    · exact (masks d).remaining_bounds _ _
  | some k =>
    have hh := (masks d).remaining_bounds (if out then k.val else k.val+1) ξ
    have hg := (masks d).h_bounds k ξ
    exact ⟨mul_nonneg hh.1 hg.1,(mul_le_of_le_one_right hh.1 hg.2).trans hh.2⟩

theorem mask_mem (i : Index (4*d)) (out : Bool) (ξ : Ambient d) :
    Channel.mask i out ξ ∈ Icc 0 1 := by
  rw [bareMask_eq]
  obtain ⟨a,b⟩ := bareMask_mem i out ξ
  obtain ⟨u,v⟩ := taper_bounds ξ
  exact ⟨mul_nonneg a u,(mul_le_of_le_one_right a v).trans b⟩

theorem remaining_lip (d n : ℕ) : LocallyLipschitz ((masks d).remaining n) := by
  apply Early.lip_finprod Finset.univ
    (f:=fun (k : Fin (4*d)) (ξ : Ambient d) => if k.val < n then (masks d).g k ξ else 1)
  intro k
  by_cases h : k.val < n
  · simp only [ite_eq_left h]
    exact (maskG_lip _ _).locallyLipschitz.comp (Early.signedCoord_lip k)
  · simp only [ite_eq_right h]
    exact Early.lip_const _

theorem bareMask_lip (i : Index (4*d)) (out : Bool) :
    LocallyLipschitz (bareMask i out) := by
  cases i with
  | none =>
    cases out
    · exact Early.lip_const (0:ℝ)
    · exact remaining_lip d (4*d)
  | some k =>
    exact Early.lip_mul (remaining_lip d (if out then k.val else k.val+1))
      ((maskH_lip _ _).locallyLipschitz.comp (Early.signedCoord_lip k))

theorem mask_lip (i : Index (4*d)) (out : Bool) : LocallyLipschitz (Channel.mask i out) := by
  rw [show Channel.mask i out = fun ξ => bareMask i out ξ * taper ξ by
    funext ξ;exact bareMask_eq _ _ _]
  exact Early.lip_mul (bareMask_lip i out) (Early.taper_lip d)

theorem bareMask_step (i : Index (4*d)) (out : Bool) (ξ : Ambient d) (j : Fin d) (t : ℝ) :
    |bareMask i out (ξ+t • coordinate j) - bareMask i out ξ| ≤ 5000000*|t| := by
  cases i with
  | none =>
    cases out
    · simp only [bareMask,Bool.false_eq_true,ite_false,sub_self,abs_zero]
      positivity
    · exact (remaining_step (4*d) ξ j t).trans (by linarith only [abs_nonneg t])
  | some k =>
    let n := if out then k.val else k.val+1
    have hm : (masks d).remaining n (ξ+t • coordinate j) ∈ Icc 0 1 :=
      (masks d).remaining_bounds _ _
    have hn : (masks d).h k ξ ∈ Icc 0 1 := (masks d).h_bounds _ _
    have hh := mask_step k ξ j t (maskH_lip (firstList k) (axis k))
    apply (mul_variation hm hn).trans
    refine (add_le_add (remaining_step n ξ j t) hh).trans ?_
    split <;> linarith only [abs_nonneg t]

theorem mask_step_le (i : Index (4*d)) (out : Bool) (ξ : Ambient d) (j : Fin d) (t : ℝ) :
    |Channel.mask i out (ξ+t • coordinate j) - Channel.mask i out ξ| ≤
      1*|taper (ξ+t • coordinate j)-taper ξ| + 5000000*|t| := by
  rw [bareMask_eq,bareMask_eq,one_mul,add_comm _ (5000000*|t|)]
  exact (mul_variation (bareMask_mem _ _ _) (taper_bounds _)).trans
    (add_le_add (bareMask_step i out ξ j t) le_rfl)

theorem mask_partial {ξ : Ambient d} {out : Bool}
    (hm : DifferentiableAt ℝ (Channel.mask i out) ξ) (ht : DifferentiableAt ℝ taper ξ)
    (j : Fin d) :
    |Early.partialR (Channel.mask i out) j ξ| ≤ 5000000 + Early.slopeBound j ξ / 5.89 := by
  refine (Early.partialR_comparison hm (g:=taper) (Early.partialR_deriv ht j)
    (mask_step_le i out ξ j)).trans ?_
  rw [one_mul,add_comm]
  exact add_le_add le_rfl (Early.taper_partial_le ht j)

end Late

end StrictPolya
end
end

/-! ## Derivatives of the deformed late polynomial -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false

namespace Late
open Rows Multipliers Translation
variable {d : ℕ} {k : Fin (4*d)} {i : Index (4*d)}

open Early
variable {ξ : Ambient d}

theorem arc_norm_le (hd : 100000000 ≤ d) (i : Index (4*d)) (θ : ℝ) :
    ‖deformedArc (Channel.height i) θ‖ ≤ 2 := by
  apply (norm_add_le _ _).trans
  obtain ⟨ha,hb⟩ := Channel.height_bounds hd i
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg ha]
  linarith only [abs_cos_le_one θ,mul_le_mul hb (abs_sin_le_one θ) (abs_nonneg _) zero_le_one]

theorem constantPart_lip (p : Line i) : LocallyLipschitz p.constantPart := by
  have hr := (radialGap_lip d).comp
    ((LipschitzWith.id (α:=Ambient d)).locallyLipschitz.add (lip_const p.ρ))
  exact hr.sub (lip_mul (lip_const (0.1*(1+p.z₀))) (centerTaper_lip d))

theorem slope_lip (p : Line i) : LocallyLipschitz p.slope := by
  cases i with
  | none => exact lip_mul (lip_const (0.1:ℝ)) (centerTaper_lip d)
  | some k =>
    exact lip_mul (lip_const (2*shiftWidth d (axis k)))
      ((signedCoord_lip k).add (lip_const (signedCoord k p.ρ)))

theorem arg_lip (p : Line i) (w : ℂ) : LocallyLipschitz (Channel.arg p w) :=
  ((lip_ofReal (constantPart_lip p)).sub
    (lip_mul_complex (lip_const w) (lip_ofReal (slope_lip p)))).sub
      (lip_const (w^2 * (Line.curvature i:ℂ)))

def constantPartial (p : Line i) (j : Fin d) (ξ : Ambient d) :=
  -(2*(ξ j+p.ρ j)) - 0.1*(1+p.z₀)*partialR centerTaper j ξ

def slopePartial (i : Index (4*d)) (j : Fin d) (ξ : Ambient d) :=
  match i with
  | none => 0.1*partialR centerTaper j ξ
  | some k => if axis k = j then 2*shiftWidth d (axis k)*Rows.sign k else 0

def polynomialPartial (p : Line i) (w : ℂ) (j : Fin d) (ξ : Ambient d) : ℂ :=
  ↑(constantPartial p j ξ) - w*↑(slopePartial i j ξ)

theorem constantPartial_deriv (p : Line i) (j : Fin d)
    (hc : DifferentiableAt ℝ centerTaper ξ) :
    HasDerivAt (fun t : ℝ => p.constantPart (ξ+t • coordinate j)) (constantPartial p j ξ) 0 := by
  have hh := (line_radialGap_deriv (ξ+p.ρ) j).sub
    ((partialR_deriv hc j).const_mul (0.1*(1+p.z₀)))
  simpa only [Line.constantPart,constantPartial,add_right_comm ξ p.ρ,PiLp.add_apply] using! hh

theorem slopePartial_deriv (p : Line i) (j : Fin d)
    (hc : DifferentiableAt ℝ centerTaper ξ) :
    HasDerivAt (fun t : ℝ => p.slope (ξ+t • coordinate j)) (slopePartial i j ξ) 0 := by
  cases i with
  | none => exact (partialR_deriv hc j).const_mul (0.1:ℝ)
  | some k =>
    simp only [Line.slope,slopePartial,signedCoord,line_coord]
    by_cases h : axis k = j
    · simp only [ite_eq_left h]
      have hd := ((hasDerivAt_id' (0:ℝ)).const_add (ξ (axis k))).const_mul (Rows.sign k)
      have hh := (hd.add_const (Rows.sign k*p.ρ (axis k))).const_mul (2*shiftWidth d (axis k))
      exact hh.congr_deriv (by ring)
    · simp only [ite_eq_right h]
      exact hasDerivAt_const _ _

theorem polynomialPartial_deriv (p : Line i) (w : ℂ) (j : Fin d)
    (hc : DifferentiableAt ℝ centerTaper ξ) :
    HasDerivAt (fun t : ℝ => Channel.arg p w (ξ+t • coordinate j))
      (polynomialPartial p w j ξ) 0 :=
  ((constantPartial_deriv p j hc).ofReal_comp.sub
    ((slopePartial_deriv p j hc).ofReal_comp.const_mul w)).sub_const _

theorem center_le (hd : 100000000 ≤ d) (hc : DifferentiableAt ℝ centerTaper ξ)
    {b : ℝ} (hb : b ∈ Icc 0 0.2) (j : Fin d) :
    |b*partialR centerTaper j ξ| ≤ 0.000002*|ξ j| := by
  rw [abs_mul,abs_of_nonneg hb.1]
  refine (mul_le_mul hb.2 (centerTaper_partial hc j) (abs_nonneg _) (by norm_num)).trans ?_
  have he : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ) < d)]
  linarith only [mul_le_mul_of_nonneg_right he (abs_nonneg (ξ j))]

theorem constantPartial_le (p : Line i) (j : Fin d)
    (hc : DifferentiableAt ℝ centerTaper ξ) :
    |constantPartial p j ξ| ≤ slopeBound j ξ := by
  have hb : 0.1*(1+p.z₀) ∈ Icc 0 0.2 := by
    have hh := abs_le.mp p.hz
    constructor <;> linarith
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),slopeBound]
  linarith only [center_le p.hd hc hb j,p.hρ j,abs_add_le (ξ j) (p.ρ j),shiftCap_pos d j]

theorem slopePartial_le (hd : 100000000 ≤ d) (i : Index (4*d)) (j : Fin d)
    (hc : DifferentiableAt ℝ centerTaper ξ) :
    |slopePartial i j ξ| ≤ slopeBound j ξ := by
  cases i with
  | none =>
    refine (center_le hd hc (by norm_num : (0.1:ℝ) ∈ Icc 0 0.2) j).trans ?_
    rw [slopeBound]
    linarith only [abs_nonneg (ξ j),shiftCap_pos d j]
  | some k =>
    rw [slopePartial]
    split
    · next h =>
        subst j
        rw [abs_mul,Early.sign_abs,mul_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
          abs_of_pos (shiftWidth_pos _ _),slopeBound]
        linarith only [shiftWidth_le_cap d (axis k),shiftCap_pos d (axis k),
          abs_nonneg (ξ (axis k))]
    · rw [abs_zero]
      exact (slopeBound_pos j ξ).le

theorem polynomialPartial_le (p : Line i) (θ : ℝ) (j : Fin d)
    (hc : DifferentiableAt ℝ centerTaper ξ) :
    ‖polynomialPartial p (deformedArc (Channel.height i) θ) j ξ‖ ≤ 3*slopeBound j ξ := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [constantPartial_le p j hc,mul_le_mul (arc_norm_le p.hd i θ)
    (slopePartial_le p.hd i j hc) (abs_nonneg _) (by norm_num)]

end Late

end StrictPolya
end
end

/-! ## Local Lipschitz extension and regularity of the late symbols -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false

namespace Late
open Rows Multipliers Translation
variable {d : ℕ} {k : Fin (4*d)} {i : Index (4*d)}

open Early
variable {θ : ℝ} {ξ : Ambient d} {out : Bool}

def strip (w : ℂ) : ℂ :=
  ↑w.re - ↑(0.903*clipUnit ((-w.im)/0.903))*Complex.I

theorem strip_lip : LocallyLipschitz strip := by
  have hr : LocallyLipschitz Complex.re := Complex.reCLM.lipschitzWith.locallyLipschitz
  have hi : LocallyLipschitz Complex.im := Complex.imCLM.lipschitzWith.locallyLipschitz
  have ht := lip_mul (lip_const (0.903:ℝ))
    (clipUnit_lipschitz.locallyLipschitz.comp (lip_div hi.neg 0.903))
  exact (lip_ofReal hr).sub (lip_mul_complex (lip_ofReal ht) (lip_const Complex.I))

theorem strip_mem (w : ℂ) : -(strip w).im ∈ Icc 0 0.903 := by
  simp only [strip,Complex.sub_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,
    zero_sub,neg_neg]
  exact clip_region _

theorem strip_eq {w : ℂ} (hw : -w.im ∈ Icc 0 0.903) : strip w = w := by
  have hh : 0.903*clipUnit ((-w.im)/0.903) = -w.im := by
    rw [clipUnit,max_eq_right (div_nonneg hw.1 (by norm_num)),
      min_eq_right ((div_le_iff₀ (by norm_num)).mpr (by simpa using hw.2))]
    field_simp
  rw [strip,hh]
  apply Complex.ext <;> simp

theorem strip_profile_lip : LocallyLipschitz (fun w => continuedProfile (strip w)) := by
  intro w
  have hm := strip_mem w
  have hc := analytic_continuedProfile (w:=strip w) ⟨hm.1,hm.2.trans (by norm_num)⟩
  obtain ⟨K,S,hS,hs⟩ := (hc.contDiffAt (n:=1)).exists_lipschitzOnWith
  obtain ⟨D,U,hU,hu⟩ := strip_lip w
  exact ⟨K*D,U ∩ strip ⁻¹' S,
    inter_mem hU (strip_lip.continuous.continuousAt.preimage_mem_nhds hS),
    hs.comp (hu.mono inter_subset_left) (fun _ h => h.2)⟩

theorem support_of_mask (h : Channel.mask i out ξ ≠ 0) : ξ ∈ Rows.support i :=
  ((mask_mem i out ξ).1.lt_of_ne h.symm).trans_le (Channel.mask_bounds i out ξ).2

theorem arg_mem (hθ : θ ∈ Ioo 0 π) (p : Line i) (h : ξ ∈ Rows.support i) :
    -(Channel.arg p (deformedArc (Channel.height i) θ) ξ).im ∈ Icc 0 0.903 :=
  Channel.phase p (Defect.ellipse_mem _ (Ioo_subset_Icc_self hθ)) ⟨ξ,in_carrier p.hd h⟩

def extended (p : Line i) (w : ℂ) (ξ : Ambient d) :=
  continuedProfile (strip (Channel.arg p w ξ))

theorem extended_lip (p : Line i) (w : ℂ) : LocallyLipschitz (extended p w) :=
  strip_profile_lip.comp (arg_lip p w)

theorem scalar_eq (hθ : θ ∈ Ioo 0 π) (p : Line i) (out : Bool) :
    Channel.scalar p out (deformedArc (Channel.height i) θ) = fun ξ =>
      (Channel.mask i out ξ:ℂ) * extended p (deformedArc (Channel.height i) θ) ξ := by
  funext ξ
  by_cases hx : Channel.mask i out ξ = 0
  · simp only [Channel.scalar,hx,Complex.ofReal_zero,zero_mul]
  · rw [Channel.scalar,extended,strip_eq (arg_mem hθ p (support_of_mask hx))]

theorem scalar_lip (hθ : θ ∈ Ioo 0 π) (p : Line i) (out : Bool) :
    LocallyLipschitz (Channel.scalar p out (deformedArc (Channel.height i) θ)) := by
  rw [scalar_eq hθ]
  exact lip_mul_complex (lip_ofReal (mask_lip _ _)) (extended_lip _ _)

theorem scalar_compact (p : Line i) (out : Bool) (w : ℂ) :
    HasCompactSupport (Channel.scalar p out w) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (0.708 * √(d:ℝ)))
  intro ξ h
  have he : Channel.mask i out ξ ≠ 0 := by
    intro he
    exact h (by simp only [Channel.scalar,he,Complex.ofReal_zero,zero_mul])
  have ht := ((mem_support_iff _ ξ).mp (support_of_mask he)).2
  rw [Metric.mem_closedBall,dist_zero_right]
  exact support_radius p.hd ξ ((taper_pos_iff ξ).mp ht).le

theorem regular (_hi : ¬ Channel.early i) (hθ : θ ∈ Ioo 0 π) (p : Line i) (out : Bool) :
    Translation.Regular (Channel.scalar p out (deformedArc (Channel.height i) θ)) :=
  ⟨scalar_lip hθ _ _,scalar_compact _ _ _⟩

end Late

end StrictPolya
end
end

/-! ## Late radial bounds by the shift-independent majorant -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false

namespace Late
open Rows Multipliers Translation
variable {d : ℕ} {k : Fin (4*d)} {i : Index (4*d)}

variable {θ : ℝ} {ξ : Ambient d} {w : ℂ}

theorem profile_step {s t : ℝ} (hs : t ≤ s + 0.2) : levelProfile t ≤ 1.5 * levelProfile s := by
  have hh : levelSlope s*(t-s) ≤ 0.4 := by
    obtain ⟨h₁,h₂⟩ := levelSlope_bounds s
    have hu := mul_le_mul_of_nonneg_left (by linarith : t-s ≤ 0.2)
      (by linarith : 0 ≤ levelSlope s)
    linarith
  have he : exp 0.4 ≤ 1.5 :=
    (exp_bounds (l:=1) (by norm_num) (by norm_num [expSeries]) (by norm_num [expSeries])).2
  exact (div_le_iff₀ (levelProfile_pos _)).mp
    ((levelProfile_ratio_le_exp t s).trans ((exp_le_exp.mpr hh).trans he))

theorem derivative_norm (ht : -w.im ∈ Icc 0 0.903) :
    ‖continuedProfileDeriv w‖ ≤ 4*levelProfile w.re := by
  have hu := (profileNumerator_norm w).trans
    (mul_le_mul_of_nonneg_right (levelSlope_bounds w.re).2.le (profileDenom_pos _).le)
  rw [continuedProfileDeriv,norm_mul,norm_pow]
  refine (mul_le_mul hu (pow_le_pow_left₀ (norm_nonneg _) (ellipse_profile_norm ht) 2)
    (sq_nonneg _) (by have := profileDenom_pos w.re;positivity)).trans ?_
  have hp := profileDenom_pos w.re
  rw [levelProfile_eq_inv]
  field_simp
  norm_num

theorem majorant_eq (h : ξ ∈ Rows.support i) :
    rowMajorant ξ = 3*levelProfile (radialGap ξ+shiftEnvelope ξ) := by
  have ht := ((mem_support_iff i ξ).mp h).2
  rw [rowMajorant,ite_eq_left ((taper_pos_iff ξ).mp ht).le]

theorem real_majorant (hi : ¬ Channel.early i) (hθ : θ ∈ Ioo 0 π) (p : Line i)
    (h : ξ ∈ Rows.support i) :
    levelProfile (Channel.arg p (deformedArc (Channel.height i) θ) ξ).re ≤
      0.5*rowMajorant ξ := by
  let x : carrier p.hd i := ⟨ξ,in_carrier p.hd h⟩
  have he : deformedArc (Channel.height i) θ = ⟨cos θ,Channel.height i*sin θ⟩ := by
    apply Complex.ext <;> simp only [deformedArc,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,
      add_zero,zero_add,neg_zero]
  obtain ⟨s,hs,hu⟩ := ((Channel.outer p hi).gap (cos θ) (cos_mem_Icc θ)
    (sin θ) ⟨sin_nonneg_of_mem_Icc (Ioo_subset_Icc_self hθ),sin_le_one θ⟩ x).2.2
  rw [he]
  have hg : gamma p.hd i x = rowMajorant ξ := (majorant_eq h).symm
  rw [hg] at hu
  exact (profile_step hs).trans (by linarith only [hu])

theorem profile_le (hi : ¬ Channel.early i) (hθ : θ ∈ Ioo 0 π) (p : Line i)
    (h : ξ ∈ Rows.support i) :
    ‖continuedProfile (Channel.arg p (deformedArc (Channel.height i) θ) ξ)‖ ≤
      0.69*rowMajorant ξ := by
  refine (ellipse_profile_norm (arg_mem hθ p h)).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  linarith only [real_majorant hi hθ p h,rowMajorant_nonneg ξ]

theorem profileDeriv_le (hi : ¬ Channel.early i) (hθ : θ ∈ Ioo 0 π) (p : Line i)
    (h : ξ ∈ Rows.support i) :
    ‖continuedProfileDeriv (Channel.arg p (deformedArc (Channel.height i) θ) ξ)‖ ≤
      2*rowMajorant ξ := by
  exact (derivative_norm (arg_mem hθ p h)).trans (by linarith only [real_majorant hi hθ p h])

theorem scalar_norm (hi : ¬ Channel.early i) (hθ : θ ∈ Ioo 0 π)
    (p : Line i) (out : Bool) (ξ : Ambient d) :
    ‖Channel.scalar p out (deformedArc (Channel.height i) θ) ξ‖ ≤ rowMajorant ξ := by
  rw [Channel.scalar,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mask_mem _ _ _).1]
  by_cases hx : Channel.mask i out ξ = 0
  · rw [hx,zero_mul]
    exact rowMajorant_nonneg ξ
  · exact (mul_le_of_le_one_left (norm_nonneg _) (mask_mem _ _ _).2).trans
      ((profile_le hi hθ p (support_of_mask hx)).trans (by linarith only [rowMajorant_nonneg ξ]))

end Late

end StrictPolya
end
end

/-! ## Weak derivative bounds for late rows, including the central row -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false

namespace Late
open Rows Multipliers Translation
variable {d : ℕ} {k : Fin (4*d)} {i : Index (4*d)}

variable {p : Line i} {out : Bool} {θ : ℝ} {ξ : Ambient d}

structure Smooth (p : Line i) (out : Bool) (θ : ℝ) (ξ : Ambient d) : Prop where
  mask : DifferentiableAt ℝ (Channel.mask i out) ξ
  tap : DifferentiableAt ℝ taper ξ
  center : DifferentiableAt ℝ centerTaper ξ
  ext : DifferentiableAt ℝ (extended p (deformedArc (Channel.height i) θ)) ξ
  scalar : DifferentiableAt ℝ (Channel.scalar p out (deformedArc (Channel.height i) θ)) ξ

theorem smooth_ae (hθ : θ ∈ Ioo 0 π) (p : Line i) (out : Bool) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d, Smooth p out θ ξ := by
  have hm : angularFrequencyMeasure d ≪ volume := Measure.smul_absolutelyContinuous
  apply Filter.Eventually.filter_mono hm.ae_le
  filter_upwards [Early.lip_diff (mask_lip i out),Early.lip_diff (Early.taper_lip d),
    Early.lip_diff (Early.centerTaper_lip d),
    Early.lip_diff (extended_lip p (deformedArc (Channel.height i) θ)),
    Early.lip_diff (scalar_lip hθ p out)] with ξ h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem partial_zero (hθ : θ ∈ Ioo 0 π) (hs : Smooth p out θ ξ)
    (hm : Channel.mask i out ξ = 0) (j : Fin d) :
    partialD (Channel.scalar p out (deformedArc (Channel.height i) θ)) j ξ = 0 := by
  let w := deformedArc (Channel.height i) θ
  have hp := Early.partialR_zero hm (fun x => (mask_mem i out x).1) j
  have he : HasDerivAt (fun t : ℝ => extended p w (ξ+t • coordinate j))
      (partialD (extended p w) j ξ) 0 := hs.ext.hasFDerivAt.hasLineDerivAt _
  have hd := (Early.partialR_deriv hs.mask j).ofReal_comp.mul he
  apply HasLineDerivAt.unique (hs.scalar.hasFDerivAt.hasLineDerivAt _)
  rw [scalar_eq hθ]
  simpa only [hp,zero_smul,add_zero,hm,Complex.ofReal_zero,zero_mul] using! hd

theorem partial_formula (hθ : θ ∈ Ioo 0 π) (hs : Smooth p out θ ξ)
    (h : ξ ∈ Rows.support i) (j : Fin d) :
    let w := deformedArc (Channel.height i) θ
    partialD (Channel.scalar p out w) j ξ =
      ↑(Early.partialR (Channel.mask i out) j ξ) * continuedProfile (Channel.arg p w ξ) +
        ↑(Channel.mask i out ξ) *
          (continuedProfileDeriv (Channel.arg p w ξ) * polynomialPartial p w j ξ) := by
  let w := deformedArc (Channel.height i) θ
  have hh := hasDerivAt_continuedProfile (ellipse_mixture_ne (arg_mem hθ p h))
  have hf := hh.comp_of_eq (0:ℝ) (polynomialPartial_deriv p w j hs.center) (by simp [w])
  have hd := (Early.partialR_deriv hs.mask j).ofReal_comp.mul hf
  apply HasLineDerivAt.unique (hs.scalar.hasFDerivAt.hasLineDerivAt _)
  simpa only [Function.comp_def,zero_smul,add_zero] using! hd

theorem partial_bound (hi : ¬ Channel.early i) (hθ : θ ∈ Ioo 0 π) (hs : Smooth p out θ ξ)
    (h : ξ ∈ Rows.support i) (j : Fin d) :
    ‖partialD (Channel.scalar p out (deformedArc (Channel.height i) θ)) j ξ‖ ≤
      (3450000 + 7*Early.slopeBound j ξ)*rowMajorant ξ := by
  rw [partial_formula hθ hs h j]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_of_nonneg (mask_mem i out ξ).1]
  have hu := Early.slopeBound_pos j ξ
  have hm := rowMajorant_nonneg ξ
  have h₁ := mul_le_mul (mask_partial hs.mask hs.tap j) (profile_le hi hθ p h)
    (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul (profileDeriv_le hi hθ p h) (polynomialPartial_le p θ j hs.center)
    (norm_nonneg _) (by positivity)
  refine (add_le_add h₁ ((mul_le_of_le_one_left (by positivity)
    (mask_mem i out ξ).2).trans h₂)).trans ?_
  norm_num
  linarith only [mul_nonneg hu.le hm]

theorem partial_squared (hi : ¬ Channel.early i) (hθ : θ ∈ Ioo 0 π) (hs : Smooth p out θ ξ)
    (h : ξ ∈ Rows.support i) (j : Fin d) :
    ‖partialD (Channel.scalar p out (deformedArc (Channel.height i) θ)) j ξ‖^2 ≤
      (23805000000000 + 98*Early.slopeBound j ξ^2)*rowMajorant ξ^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (partial_bound hi hθ hs h j) 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [sq_nonneg (3450000-7*Early.slopeBound j ξ)]

theorem grad_bound (hi : ¬ Channel.early i) (hθ : θ ∈ Ioo 0 π) (hs : Smooth p out θ ξ)
    (h : ξ ∈ Rows.support i) :
    gradMass (Channel.scalar p out (deformedArc (Channel.height i) θ)) ξ ≤
      24000000000000 * d * rowMajorant ξ ^ 2 := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => partial_squared hi hθ hs h j)).trans ?_
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have ht := ((mem_support_iff i ξ).mp h).2
  linarith only [Early.slopeBound_sum p.hd ht,Nat.cast_nonneg (α:=ℝ) d]

end Late

end StrictPolya
end
end

/-! ## Late Bounds -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false

namespace Late
open Rows Multipliers Translation
variable {d : ℕ} {k : Fin (4*d)} {i : Index (4*d)}

variable {θ : ℝ} {ξ : Ambient d}

/-- The Gaussian miss allowance for the full prefix of early axes. -/
def budget (d : ℕ) := phaseDensity d * 10^50 * 0.70 ^ earlyLength d

theorem budget_nonneg (d : ℕ) : 0 ≤ budget d := by
  have hh := phaseDensity_nonneg d
  unfold budget
  positivity

theorem full_miss (hi : ¬ Channel.early i) (h : ξ ∈ Rows.support i)
    (j : Fin d) (hj : j.val < earlyLength d) : axisMiss j (ξ j) := by
  cases i with
  | none => exact central_miss h j
  | some k =>
    cases hk : firstList k with
    | false => exact secondList_miss h hk j
    | true =>
      have h₁ : earlyLength d ≤ (axis k).val := le_of_not_gt fun h' => hi ⟨hk,h'⟩
      exact firstList_miss h hk j (hj.trans_le h₁)

def allowanceDensity (i : Index (4*d)) :=
  (Rows.support i).indicator (fun ξ : Ambient d => rowMajorant ξ ^ 2)

theorem allowanceDensity_cap (hd : 100000000 ≤ d) (hi : ¬ Channel.early i) :
    IntegralCap (angularFrequencyMeasure d) (allowanceDensity i) (budget d) := by
  refine ⟨(rowMajorant_pow_integrable hd (Or.inr rfl)).indicator (support_measurableSet i),
    ae_of_all _ (indicator_nonneg (fun _ _ => sq_nonneg _)),?_⟩
  rw [allowanceDensity,integral_indicator (support_measurableSet i)]
  exact rowMajorant_misses hd (Or.inr rfl) le_rfl (fun _ h => full_miss hi h)

theorem mask_vanish (out : Bool) (hx : ξ ∉ Rows.support i) :
    Channel.mask i out ξ = 0 := by
  by_contra h
  exact hx (support_of_mask h)

theorem scalar_vanish (p : Line i) (out : Bool) (w : ℂ) (hx : ξ ∉ Rows.support i) :
    Channel.scalar p out w ξ = 0 := by
  rw [Channel.scalar,mask_vanish out hx,Complex.ofReal_zero,zero_mul]

theorem scalar_squared (hi : ¬ Channel.early i) (hθ : θ ∈ Ioo 0 π)
    (p : Line i) (out : Bool) (ξ : Ambient d) :
    ‖Channel.scalar p out (deformedArc (Channel.height i) θ) ξ‖^2 ≤ allowanceDensity i ξ := by
  by_cases h : ξ ∈ Rows.support i
  · rw [allowanceDensity,indicator_of_mem h]
    exact pow_le_pow_left₀ (norm_nonneg _) (scalar_norm hi hθ p out ξ) _
  · simp only [allowanceDensity,indicator_of_notMem h,scalar_vanish p out _ h,norm_zero,
      zero_pow (by decide : 2 ≠ (0:ℕ)),le_refl]

theorem mass (hi : ¬ Channel.early i) (hθ : θ ∈ Ioo 0 π)
    (p : Line i) (out : Bool) :
    (∫ ξ, ‖Channel.scalar p out (deformedArc (Channel.height i) θ) ξ‖^2
      ∂angularFrequencyMeasure d) ≤ budget d := by
  have hh := allowanceDensity_cap p.hd hi
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hh.integrable
    (ae_of_all _ (scalar_squared hi hθ p out))).trans hh.le

theorem rotation_bound (d : ℕ) :
    24000000000000 * d + 16*(d:ℝ)*(π/(2*0.09))^2 ≤ (d:ℝ)*5000000^2 := by
  have hh := Early.rotationCost_le 0
  norm_num [Early.rotationCost] at hh ⊢
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg d),Nat.cast_nonneg (α:=ℝ) d]

theorem grad_pointwise (hi : ¬ Channel.early i) (hθ : θ ∈ Ioo 0 π)
    {p : Line i} {out : Bool} (hs : Smooth p out θ ξ) :
    let f := Channel.scalar p out (deformedArc (Channel.height i) θ)
    gradMass f ξ + 16*(d:ℝ)*(π/(2*0.09))^2 * ‖f ξ‖^2 ≤
      (d:ℝ)*5000000^2 * allowanceDensity i ξ := by
  dsimp only
  by_cases hx : ξ ∈ Rows.support i
  · rw [allowanceDensity,indicator_of_mem hx]
    refine (add_le_add (grad_bound hi hθ hs hx)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (scalar_norm hi hθ p out ξ) 2) (by positivity))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (rotation_bound d) (sq_nonneg _)
  · simp only [gradMass,partial_zero hθ hs (mask_vanish out hx),
      scalar_vanish p out _ hx,allowanceDensity,indicator_of_notMem hx,norm_zero,
      zero_pow (by decide : 2 ≠ (0:ℕ)),Finset.sum_const_zero,mul_zero,add_zero,le_refl]

theorem grad (hi : ¬ Channel.early i) (hθ : θ ∈ Ioo 0 π)
    (p : Line i) (out : Bool) :
    (∫ ξ, gradMass (Channel.scalar p out (deformedArc (Channel.height i) θ)) ξ +
      16*(d:ℝ)*(π/(2*0.09))^2 * ‖Channel.scalar p out (deformedArc (Channel.height i) θ) ξ‖^2
      ∂angularFrequencyMeasure d) ≤ (d:ℝ) * budget d * (5000000:ℝ)^2 := by
  have hh := (allowanceDensity_cap p.hd hi).const_mul
    (by positivity : 0 ≤ (d:ℝ)*5000000^2)
  refine (integral_mono_of_nonneg (ae_of_all _ fun ξ =>
    add_nonneg (gradMass_nonneg _ _) (mul_nonneg (by positivity) (sq_nonneg _)))
    hh.integrable ((smooth_ae hθ p out).mono fun _ hs => grad_pointwise hi hθ hs)).trans ?_
  exact hh.le.trans_eq (by ring)

end Late

end StrictPolya
end
end
