/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.EllipseWeight
public import StrictPolya.Geometry.ResolventComparison
public import StrictPolya.Geometry.RowIntegral
public import StrictPolya.Translation.Price
import Mathlib.Tactic

/-! # Uniform bounds on the three radial test functions -/

/-! ## Partial derivatives from coordinate-line difference quotients -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

variable {ξ : Ambient d} {i : Fin d} {f g : Ambient d → ℝ}

def partialR (f : Ambient d → ℝ) (i : Fin d) (ξ : Ambient d) :=
  fderiv ℝ f ξ (coordinate i)

theorem partialR_deriv (hf : DifferentiableAt ℝ f ξ) (i : Fin d) :
    HasDerivAt (fun t : ℝ => f (ξ+t • coordinate i)) (partialR f i ξ) 0 :=
  hf.hasFDerivAt.hasLineDerivAt _

theorem partialR_zero (hs : f ξ = 0) (hp : ∀ x, 0 ≤ f x) (i : Fin d) :
    partialR f i ξ = 0 := by
  have h : IsLocalMin f ξ := Eventually.of_forall fun x => hs.trans_le (hp x)
  rw [partialR,h.fderiv_eq_zero]
  rfl

theorem partialR_flat (hf : DifferentiableAt ℝ f ξ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f (ξ+t • coordinate i) = f ξ) :
    partialR f i ξ = 0 :=
  (partialR_deriv hf i).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq h)

theorem partialR_bound (hf : DifferentiableAt ℝ f ξ) {K : ℝ}
    (h : ∀ t : ℝ, |f (ξ+t • coordinate i)-f ξ| ≤ K*|t|) :
    |partialR f i ξ| ≤ K := by
  have hh := (hf.hasFDerivAt.hasLineDerivAt (coordinate i)).tendsto_slope_zero.abs
  apply le_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [smul_eq_mul,abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr ht'),mul_comm]
  exact h t

theorem partialR_comparison (hf : DifferentiableAt ℝ f ξ) {L A B : ℝ}
    (hg : HasDerivAt (fun t : ℝ => g (ξ+t • coordinate i)) L 0)
    (h : ∀ t : ℝ, |f (ξ+t • coordinate i)-f ξ| ≤ A*|g (ξ+t • coordinate i)-g ξ| + B*|t|) :
    |partialR f i ξ| ≤ A*|L| + B := by
  have hf' := (hf.hasFDerivAt.hasLineDerivAt (coordinate i)).tendsto_slope_zero.abs
  have hg' := HasLineDerivAt.tendsto_slope_zero
    (show HasLineDerivAt ℝ g L ξ (coordinate i) from hg)
  apply le_of_tendsto_of_tendsto hf' ((tendsto_const_nhds.mul hg'.abs).add tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp only [smul_eq_mul,abs_mul,abs_inv]
  refine (mul_le_mul_of_nonneg_left (h t) (by positivity : 0 ≤ |t|⁻¹)).trans_eq ?_
  have ht'' := abs_pos.mpr ht'
  field_simp

theorem angular_partial_le (hk : firstList k = true) {out : Bool}
    (hf : DifferentiableAt ℝ (angular k out) ξ) (i : Fin d) :
    |partialR (angular k out) i ξ| ≤ 1000000 :=
  partialR_bound hf (angular_step_le hk _ ξ i)

theorem angular_partial_flat (hk : firstList k = true) {out : Bool}
    (hf : DifferentiableAt ℝ (angular k out) ξ)
    (h : ξ i ∉ axisCollar k i) : partialR (angular k out) i ξ = 0 :=
  partialR_flat hf (angular_step_flat hk _ h)

theorem line_norm_sq_deriv (ξ : Ambient d) (i : Fin d) :
    HasDerivAt (fun t : ℝ => ‖ξ+t • coordinate i‖^2) (2*ξ i) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).smul_const (coordinate i)).const_add ξ).norm_sq
  simpa only [zero_smul,add_zero,one_smul,inner_coordinate_real] using! h

theorem line_radialGap_deriv (ξ : Ambient d) (i : Fin d) :
    HasDerivAt (fun t : ℝ => radialGap (ξ+t • coordinate i)) (-(2*ξ i)) 0 :=
  (line_norm_sq_deriv ξ i).const_sub _

theorem line_raw_deriv (p : Line (some k)) (X : ℝ) (ξ : Ambient d) (i : Fin d) :
    HasDerivAt (fun t : ℝ => p.raw X (ξ+t • coordinate i))
      (-(2*(ξ i+p.shift X i))) 0 := by
  simpa only [Line.raw,add_right_comm ξ (p.shift X),PiLp.add_apply] using!
    line_radialGap_deriv (ξ+p.shift X) i

end Early

end StrictPolya
end
end

/-! ## Coordinate bounds for the argument and cutoff slopes -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

variable {ξ : Ambient d} {i : Fin d}

/-- Common component bound for the full complex argument and the unscaled taper. -/
def slopeBound (i : Fin d) (ξ : Ambient d) := 2.000002*|ξ i| + 2.5*shiftCap d i

theorem slopeBound_pos (i : Fin d) (ξ : Ambient d) : 0 < slopeBound i ξ :=
  add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by norm_num) (shiftCap_pos _ _))

theorem slopeBound_collar (hd : 100000000 ≤ d) (h : ξ i ∈ axisCollar k i) :
    slopeBound i ξ ≤ 7 := by
  unfold slopeBound
  linarith only [(axisCollar_range h).2,shiftCap_le hd i]

theorem slopeBound_sq (i : Fin d) (ξ : Ambient d) :
    slopeBound i ξ ^ 2 ≤ 4.01*(ξ i)^2 + 3000*shiftCap d i ^ 2 := by
  unfold slopeBound
  rw [← sq_abs (ξ i)]
  nlinarith only [sq_nonneg (0.099*|ξ i| - 51*shiftCap d i),
    mul_nonneg (abs_nonneg (ξ i)) (shiftCap_pos d i).le,
    sq_nonneg |ξ i|,sq_nonneg (shiftCap d i)]

theorem slopeBound_sum (hd : 100000000 ≤ d) (ht : 0 < taper ξ) :
    (∑ i : Fin d, slopeBound i ξ ^ 2) ≤ 1.42^2 * d := by
  have h := support_radius hd ξ ((taper_pos_iff _).mp ht).le
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)] at h₀
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => slopeBound_sq i ξ).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq]
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  linarith only [h₀,shiftCap_sq_sum hd,hd']

theorem shiftEnvelope_step (ξ : Ambient d) (i : Fin d) (t : ℝ) :
    |shiftEnvelope (ξ+t • coordinate i) - shiftEnvelope ξ| ≤ 2*shiftCap d i * |t| := by
  unfold shiftEnvelope
  rw [← mul_sub,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [line_coord,ite_eq_left rfl,← mul_sub,← mul_assoc,abs_mul,
      abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (shiftCap_pos d i).le)]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [add_sub_cancel_left] using abs_abs_sub_abs_le_abs_sub (ξ i+t) (ξ i))
        (mul_nonneg (by norm_num) (shiftCap_pos d i).le)
  · intro j _ hji
    rw [line_coord,ite_eq_right hji,add_zero,sub_self]
  · simp

theorem taper_step (ξ : Ambient d) (i : Fin d) (t : ℝ) :
    |taper (ξ+t • coordinate i) - taper ξ| ≤
      (1/5.89)*|radialGap (ξ+t • coordinate i) - radialGap ξ| +
        (2*shiftCap d i/5.89)*|t| := by
  apply (clipUnit_sub_le _ _).trans
  rw [← sub_div,add_sub_add_right_eq_sub,
    add_sub_add_comm,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5.89)]
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add le_rfl (shiftEnvelope_step ξ i t))) (by norm_num)).trans_eq ?_
  ring

theorem taper_partial_le (ht : DifferentiableAt ℝ taper ξ) (i : Fin d) :
    |partialR taper i ξ| ≤ slopeBound i ξ / 5.89 := by
  refine (partialR_comparison ht (g := radialGap) (line_radialGap_deriv ξ i)
    (taper_step ξ i)).trans ?_
  rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),slopeBound]
  norm_num
  linarith only [abs_nonneg (ξ i),shiftCap_pos d i]

theorem taper_partial_flat (h : taper ξ = 1) (i : Fin d) :
    partialR taper i ξ = 0 := by
  have hs : IsLocalMax taper ξ := Eventually.of_forall fun x => (taper_bounds x).2.trans_eq h.symm
  rw [partialR,hs.fderiv_eq_zero]
  rfl

theorem centerTaper_step (ξ : Ambient d) (i : Fin d) (t : ℝ) :
    |centerTaper (ξ+t • coordinate i) - centerTaper ξ| ≤
      (1/((d:ℝ)*0.002))*|‖ξ+t • coordinate i‖^2 - ‖ξ‖^2| + 0*|t| := by
  apply (clipUnit_sub_le _ _).trans
  rw [← sub_div,sub_sub_sub_cancel_left,← sub_div,abs_div,abs_div,
    abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.002),
    abs_sub_comm]
  exact le_of_eq (by ring)

theorem centerTaper_partial (ht : DifferentiableAt ℝ centerTaper ξ) (i : Fin d) :
    |partialR centerTaper i ξ| ≤ 1000*|ξ i|/d := by
  refine (partialR_comparison ht (g := fun y => ‖y‖^2) (line_norm_sq_deriv ξ i)
    (centerTaper_step ξ i)).trans_eq ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

end Early

end StrictPolya
end
end

/-! ## The real and imaginary components of the argument derivative -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

variable {ξ : Ambient d} {i : Fin d} {θ : ℝ}

def centerScale (p : Line (some k)) (θ : ℝ) := 0.1*(1+p.centerShift (cos θ))

theorem centerScale_mem (p : Line (some k)) (θ : ℝ) :
    centerScale p θ ∈ Icc 0 0.2 := by
  have h := abs_le.mp (p.center_bound (cos_mem_Icc θ))
  unfold centerScale
  constructor <;> linarith

theorem height_abs (k : Fin (4*d)) (θ : ℝ) :
    |height k θ| ≤ shiftWidth d (axis k) / 4 := by
  rw [height,abs_mul,abs_mul,abs_of_pos (shiftWidth_pos _ _),
    abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  linarith only [mul_le_mul_of_nonneg_left (abs_sin_le_one θ) (shiftWidth_pos d (axis k)).le]

theorem height_sq_le (hd : 100000000 ≤ d) (k : Fin (4*d)) (θ : ℝ) :
    height k θ ^ 2 ≤ 0.18^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [height_abs k θ,width_le hd (axis k)]) _

def phasePartial (k : Fin (4*d)) (θ : ℝ) (i : Fin d) :=
  if axis k = i then 2*height k θ*Rows.sign k else 0

def realPartial (p : Line (some k)) (θ : ℝ) (i : Fin d) (ξ : Ambient d) :=
  -(2*(ξ i + p.shift (cos θ) i)) - centerScale p θ * partialR centerTaper i ξ

def argPartial (p : Line (some k)) (θ : ℝ) (i : Fin d) (ξ : Ambient d) : ℂ :=
  ↑(realPartial p θ i ξ) - ↑(phasePartial k θ i)*Complex.I

theorem phasePartial_abs (k : Fin (4*d)) (θ : ℝ) (i : Fin d) :
    |phasePartial k θ i| ≤ 0.5*shiftCap d i := by
  unfold phasePartial
  split
  · next h =>
      subst i
      rw [abs_mul,sign_abs,mul_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith only [height_abs k θ,shiftWidth_le_cap d (axis k)]
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) (shiftCap_pos _ _).le

theorem phase_line_deriv (p : Line (some k)) (θ : ℝ) (i : Fin d) (ξ : Ambient d) :
    HasDerivAt (fun t : ℝ => phase p θ (ξ+t • coordinate i)) (phasePartial k θ i) 0 := by
  simp only [phase,phasePartial,signedCoord,line_coord]
  by_cases h : axis k = i
  · simp only [ite_eq_left h]
    have hd := ((hasDerivAt_id' (0:ℝ)).const_add (ξ (axis k))).const_mul (Rows.sign k)
    have hh := ((hd.add_const (shiftWidth d (axis k)*cos θ)).add_const
      (Rows.sign k*p.ρ (axis k))).const_mul (2*shiftWidth d (axis k)*((1/4)*sin θ))
    exact hh.congr_deriv (by rw [height];ring)
  · simp only [ite_eq_right h]
    exact hasDerivAt_const _ _

theorem argPartial_deriv (p : Line (some k)) (θ : ℝ) (i : Fin d)
    (hc : DifferentiableAt ℝ centerTaper ξ) :
    HasDerivAt (fun t : ℝ => argument p θ (ξ+t • coordinate i)) (argPartial p θ i ξ) 0 := by
  have hh := (line_raw_deriv p (cos θ) ξ i).sub
    ((partialR_deriv hc i).const_mul (centerScale p θ))
  exact (hh.add_const (height k θ ^ 2)).ofReal_comp.sub
    ((phase_line_deriv p θ i ξ).ofReal_comp.mul_const Complex.I)

theorem centerPartial_le (p : Line (some k)) (θ : ℝ) (i : Fin d)
    (hc : DifferentiableAt ℝ centerTaper ξ) :
    |centerScale p θ * partialR centerTaper i ξ| ≤ 0.000002 * |ξ i| := by
  obtain ⟨h₁,h₂⟩ := centerScale_mem p θ
  rw [abs_mul,abs_of_nonneg h₁]
  refine (mul_le_mul h₂ (centerTaper_partial hc i) (abs_nonneg _) (by norm_num)).trans ?_
  have hd : (100000000:ℝ) ≤ d := by exact_mod_cast p.hd
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ) < d)]
  linarith only [mul_le_mul_of_nonneg_left hd (abs_nonneg (ξ i))]

theorem argPartial_le (p : Line (some k)) (θ : ℝ) (i : Fin d)
    (hc : DifferentiableAt ℝ centerTaper ξ) :
    ‖argPartial p θ i ξ‖ ≤ slopeBound i ξ := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,realPartial,slopeBound]
  refine (add_le_add (abs_sub _ _) (phasePartial_abs _ _ _)).trans ?_
  rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [centerPartial_le p θ i hc, abs_add_le (ξ i) (p.shift (cos θ) i),
    p.shift_bound (cos_mem_Icc θ) i]

end Early

end StrictPolya
end
end

/-! ## The derivative of each scalar symbol on and off its support -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

open Translation
variable {ξ : Ambient d} {out : Bool} {θ : ℝ} {p : Line (some k)}

def active (k : Fin (4*d)) (out : Bool) (ξ : Ambient d) : Prop :=
  0 < angular k out ξ ∧ 0 < taper ξ

/-- Simultaneous differentiability of the real factors and the strip extension. -/
structure Smooth (p : Line (some k)) (out : Bool) (θ : ℝ) (ξ : Ambient d) : Prop where
  ang : DifferentiableAt ℝ (angular k out) ξ
  tap : DifferentiableAt ℝ taper ξ
  center : DifferentiableAt ℝ centerTaper ξ
  safe : DifferentiableAt ℝ (fun y => continuedProfile (safeArg p θ y)) ξ

theorem smooth_ae (hk : firstList k = true) (p : Line (some k)) (out : Bool) (θ : ℝ) :
    ∀ᵐ ξ, Smooth p out θ ξ := by
  filter_upwards [lip_diff (angular_lip hk out),lip_diff (taper_lip d),
    lip_diff (centerTaper_lip d),lip_diff (safe_profile_lip p θ)] with ξ ha hb hc he
  exact ⟨ha,hb,hc,he⟩

def amplitude (k : Fin (4*d)) (out : Bool) (ξ : Ambient d) :=
  angular k out ξ * taper ξ

def amplitudePartial (k : Fin (4*d)) (out : Bool) (i : Fin d) (ξ : Ambient d) :=
  partialR (angular k out) i ξ * taper ξ + angular k out ξ * partialR taper i ξ

theorem amplitude_bounds (k : Fin (4*d)) (out : Bool) (ξ : Ambient d) :
    amplitude k out ξ ∈ Icc 0 1 := by
  obtain ⟨a,b⟩ := angular_bounds k out ξ
  obtain ⟨c,e⟩ := taper_bounds ξ
  exact ⟨mul_nonneg a c,(mul_le_of_le_one_right a e).trans b⟩

theorem amplitude_inactive (h : ¬ active k out ξ) : amplitude k out ξ = 0 := by
  apply le_antisymm _ (amplitude_bounds _ _ _).1
  by_contra! hh
  exact h ⟨pos_of_mul_pos_left hh (taper_bounds ξ).1,
    pos_of_mul_pos_right hh (angular_bounds _ _ _).1⟩

theorem amplitude_deriv (hs : Smooth p out θ ξ) (i : Fin d) :
    HasDerivAt (fun t : ℝ => (amplitude k out (ξ+t • coordinate i):ℂ))
      ↑(amplitudePartial k out i ξ) 0 := by
  have h := (partialR_deriv hs.ang i).mul (partialR_deriv hs.tap i)
  simpa only [amplitude,amplitudePartial,zero_smul,add_zero] using! h.ofReal_comp

theorem amplitudePartial_le (k : Fin (4*d)) (out : Bool) (i : Fin d) (ξ : Ambient d) :
    |amplitudePartial k out i ξ| ≤ |partialR (angular k out) i ξ| + |partialR taper i ξ| := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (taper_bounds ξ).1,
    abs_of_nonneg (angular_bounds k out ξ).1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (taper_bounds ξ).2)
    (mul_le_of_le_one_left (abs_nonneg _) (angular_bounds _ _ _).2)

theorem scalar_inactive (p : Line (some k)) (θ : ℝ) (h : ¬ active k out ξ) :
    scalar p out θ ξ = 0 := by
  change (amplitude k out ξ:ℂ) * _ = _
  rw [amplitude_inactive h,Complex.ofReal_zero,zero_mul]

theorem partial_inactive (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (hs : Smooth p out θ ξ) (h : ¬ active k out ξ) (i : Fin d) :
    partialD (scalar p out θ) i ξ = 0 := by
  have ha := amplitude_inactive h
  have he : scalar p out θ = fun y => (amplitude k out y:ℂ) * continuedProfile (safeArg p θ y) := by
    funext y
    rcases (angular_bounds k out y).1.eq_or_lt with hy|hy
    · simp only [scalar,amplitude,← hy,zero_mul,Complex.ofReal_zero]
    · rw [scalar,safeArg_eq hk hθ p hy]; rfl
  have hp := partialR_zero ha (fun y => (amplitude_bounds k out y).1) i
  have hd : DifferentiableAt ℝ (amplitude k out) ξ := hs.ang.mul hs.tap
  have hh := (partialR_deriv hd i).ofReal_comp.mul
    (show HasDerivAt (fun t : ℝ => continuedProfile (safeArg p θ (ξ+t • coordinate i)))
      (fderiv ℝ (fun y => continuedProfile (safeArg p θ y)) ξ (coordinate i)) 0 from
        hs.safe.hasFDerivAt.hasLineDerivAt _)
  by_cases hdiff : DifferentiableAt ℝ (scalar p out θ) ξ
  · apply HasLineDerivAt.unique (hdiff.hasFDerivAt.hasLineDerivAt _)
    rw [he]
    simpa only [hp,zero_smul,add_zero,ha,Complex.ofReal_zero,zero_mul] using! hh
  · rw [partialD,fderiv_zero_of_not_differentiableAt hdiff]
    rfl

theorem partial_active (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (hs : Smooth p out θ ξ) (h : active k out ξ) (i : Fin d) :
    ‖partialD (scalar p out θ) i ξ‖ ≤
      (|partialR (angular k out) i ξ| + |partialR taper i ξ|) * ‖continuedProfile (argument p θ ξ)‖ +
      ‖continuedProfileDeriv (argument p θ ξ)‖ * slopeBound i ξ := by
  have hp := phase_mem p (Ioo_subset_Icc_self hθ)
    (Ioo_subset_Icc_self (angular_constraints hk h.1).1)
  have hh := hasDerivAt_continuedProfile
    (ellipse_mixture_ne (w:=argument p θ ξ) (by rwa [argument_im]))
  have hf := hh.comp_of_eq (0:ℝ) (argPartial_deriv p θ i hs.center) (by simp)
  have hd := (amplitude_deriv hs i).mul hf
  simp only [Function.comp_def,zero_smul,add_zero] at hd
  by_cases hdiff : DifferentiableAt ℝ (scalar p out θ) ξ
  · have he := HasDerivAt.unique
      (show HasDerivAt (fun t : ℝ => scalar p out θ (ξ+t • coordinate i))
        (partialD (scalar p out θ) i ξ) 0 from hdiff.hasFDerivAt.hasLineDerivAt _) hd
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_of_nonneg (amplitude_bounds k out ξ).1]
    exact add_le_add (mul_le_mul_of_nonneg_right (amplitudePartial_le _ _ _ _) (norm_nonneg _))
      ((mul_le_of_le_one_left (by positivity) (amplitude_bounds _ _ _).2).trans
        (mul_le_mul_of_nonneg_left (argPartial_le p θ i hs.center) (norm_nonneg _)))
  · simp [partialD,fderiv_zero_of_not_differentiableAt hdiff]
    have h₁ := slopeBound_pos i ξ
    positivity

end Early

end StrictPolya
end
end

/-! ## Density majorants for the early symbols and their gradients -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

open Translation
variable {ξ : Ambient d} {out : Bool} {θ : ℝ} {p : Line (some k)} {z : ℂ}

def profileCost (p : Line (some k)) (θ : ℝ) (ξ : Ambient d) :=
  ‖continuedProfile (argument p θ ξ)‖ ^ 2

def radialCost (p : Line (some k)) (θ : ℝ) (ξ : Ambient d) :=
  1.01 * ‖continuedProfileDeriv (argument p θ ξ)‖ ^ 2 +
    101/5.89^2 * tailProfile (p.raw (cos θ) ξ)

def resolventCost (p : Line (some k)) (out : Bool) (θ : ℝ) (z : ℂ) (ξ : Ambient d) :=
  resEnvelope z (gap k θ) (angular k out ξ) (phase p θ ξ) (argument p θ ξ).re

def gradFactor (d j : ℕ) : ℝ :=
  1.42^2 * d + 40*49*((j:ℝ)+1)

def rotationCost (j : ℕ) : ℝ := 4*(π/(2*0.09))^2*((j:ℝ)+1)

def collarFactor : ℝ := 1.025*1000000^2

def collarCost (p : Line (some k)) (θ : ℝ) (i : Fin d) (ξ : Ambient d) : ℝ :=
  (axisCollar k i).indicator (fun _ => profileCost p θ ξ) (ξ i)

def gradCost (p : Line (some k)) (θ : ℝ) (ξ : Ambient d) : ℝ :=
  gradFactor d (axis k) * radialCost p θ ξ +
    rotationCost (axis k) * profileCost p θ ξ + collarFactor * ∑ i, collarCost p θ i ξ

def gradDensity (p : Line (some k)) (out : Bool) (θ : ℝ) (ξ : Ambient d) : ℝ :=
  gradMass (scalar p out θ) ξ + rotationCost (axis k) * ‖scalar p out θ ξ‖^2

theorem radialCost_nonneg (p : Line (some k)) (θ : ℝ) (ξ : Ambient d) :
    0 ≤ radialCost p θ ξ := add_nonneg (by positivity)
      (mul_nonneg (by norm_num) (tailProfile_nonneg _))

theorem collarCost_nonneg (p : Line (some k)) (θ : ℝ) (i : Fin d) (ξ : Ambient d) :
    0 ≤ collarCost p θ i ξ := indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem gradCost_nonneg (p : Line (some k)) (θ : ℝ) (ξ : Ambient d) :
    0 ≤ gradCost p θ ξ :=
  add_nonneg (add_nonneg (mul_nonneg (by unfold gradFactor; positivity)
    (radialCost_nonneg _ _ _)) (mul_nonneg (by unfold rotationCost; positivity) (sq_nonneg _)))
    (mul_nonneg (by unfold collarFactor; positivity)
      (Finset.sum_nonneg fun i _ => collarCost_nonneg _ _ i _))

theorem gradDensity_nonneg (p : Line (some k)) (out : Bool) (θ : ℝ) (ξ : Ambient d) :
    0 ≤ gradDensity p out θ ξ := add_nonneg (gradMass_nonneg _ _)
      (mul_nonneg (by unfold rotationCost; positivity) (sq_nonneg _))

theorem scalar_cost (p : Line (some k)) (out : Bool) (θ : ℝ) (ξ : Ambient d) :
    ‖scalar p out θ ξ‖^2 ≤ profileCost p θ ξ := by
  change ‖(amplitude k out ξ:ℂ)*continuedProfile (argument p θ ξ)‖^2 ≤ _
  obtain ⟨h₁,h₂⟩ := amplitude_bounds k out ξ
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h₁]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) h₂) _

theorem argument_upper (p : Line (some k)) (θ : ℝ) (ξ : Ambient d) :
    (argument p θ ξ).re ≤ p.raw (cos θ) ξ + 0.18^2 := by
  rw [argument_re]
  exact add_le_add (p.lowered_le _ (cos_mem_Icc _) ξ) (height_sq_le p.hd k θ)

theorem taper_transition (p : Line (some k)) (θ : ℝ) (ht : taper ξ ≠ 1) :
    p.raw (cos θ) ξ ≤ -3.8 :=
  (radialGap_add_le (p.shift_bound (cos_mem_Icc θ)) ξ).trans
    (le_of_not_ge fun h => ht (taper_eq_one h))

theorem argument_strip (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (p : Line (some k)) (h : 0 < angular k out ξ) :
    -(argument p θ ξ).im ∈ Icc 0 0.903 := by
  rw [argument_im]
  exact phase_mem p (Ioo_subset_Icc_self hθ)
    (Ioo_subset_Icc_self (angular_constraints hk h).1)

theorem rescalar_cost (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (p : Line (some k)) (hzr : 0.9988 ≤ z.re) (hzi : 0 ≤ z.im)
    (h : active k out ξ) :
    ‖rescalar p out θ z ξ‖^2 ≤ resolventCost p out θ z ξ := by
  have hp := argument_strip hk hθ p h.1
  have hg := phase_gap p (Ioo_subset_Icc_self hθ)
    ((angular_constraints hk h.1).1.1.le)
  rw [← argument_im p θ ξ] at hg
  rw [resolventCost,← argument_im p θ ξ]
  exact resEnvelope_compare (gap_pos p.hd _ hθ) hzr hzi hp hg (angular_bounds _ _ ξ)
    (taper_bounds ξ) (fun ht => norm_profile_taper hp (argument_upper p θ ξ)
      (taper_transition p θ ht))

end Early

end StrictPolya
end
end

/-! ## Pointwise Young inequalities for overlapping derivative terms -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

open Translation
variable {ξ : Ambient d} {out : Bool} {θ : ℝ} {p : Line (some k)} {i : Fin d}

def taperSlope (p : Line (some k)) (θ : ℝ) (i : Fin d) (ξ : Ambient d) :=
  |partialR taper i ξ| * ‖continuedProfile (argument p θ ξ)‖

def radialSlope (p : Line (some k)) (θ : ℝ) (i : Fin d) (ξ : Ambient d) :=
  taperSlope p θ i ξ + ‖continuedProfileDeriv (argument p θ ξ)‖ * slopeBound i ξ

def angularSlope (p : Line (some k)) (out : Bool) (θ : ℝ) (i : Fin d) (ξ : Ambient d) :=
  |partialR (angular k out) i ξ| * ‖continuedProfile (argument p θ ξ)‖

theorem taperSlope_sq (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (hs : Smooth p out θ ξ) (h : active k out ξ) (i : Fin d) :
    taperSlope p θ i ξ ^ 2 ≤ (slopeBound i ξ / 5.89)^2 * tailProfile (p.raw (cos θ) ξ) := by
  rw [taperSlope,mul_pow]
  by_cases hu : taper ξ = 1
  · rw [taper_partial_flat hu,abs_zero,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_mul]
    exact mul_nonneg (sq_nonneg _) (tailProfile_nonneg _)
  · exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (taper_partial_le hs.tap i) 2)
      (norm_sq_le_tailProfile (argument_strip hk hθ p h.1) (argument_upper p θ ξ)
        (taper_transition p θ hu)) (sq_nonneg _) (sq_nonneg _)

theorem radialSlope_sq (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (hs : Smooth p out θ ξ) (h : active k out ξ) (i : Fin d) :
    radialSlope p θ i ξ ^ 2 ≤ slopeBound i ξ ^ 2 * radialCost p θ ξ := by
  have hy (a b : ℝ) : (a+b)^2 ≤ 101*a^2 + 1.01*b^2 := by
    linarith only [sq_nonneg (10*a-0.1*b)]
  refine (hy _ _).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (taperSlope_sq hk hθ hs h i) (by norm_num)) le_rfl).trans_eq ?_)
  rw [radialCost]
  ring

theorem angularSlope_sq (hk : firstList k = true) (hs : Smooth p out θ ξ) (i : Fin d) :
    angularSlope p out θ i ξ ^ 2 ≤ 1000000^2 * profileCost p θ ξ := by
  rw [angularSlope,mul_pow,profileCost]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (angular_partial_le hk hs.ang i) _) (sq_nonneg _)

theorem slopes_sum_sq (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (hs : Smooth p out θ ξ) (h : active k out ξ) (i : Fin d) :
    ‖partialD (scalar p out θ) i ξ‖^2 ≤
      (angularSlope p out θ i ξ + radialSlope p θ i ξ)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (partial_active hk hθ hs h i).trans_eq ?_
  rw [add_mul,add_assoc]
  rfl

theorem point_slope (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (hs : Smooth p out θ ξ) (h : active k out ξ) (i : Fin d) :
    ‖partialD (scalar p out θ) i ξ‖^2 ≤
      (slopeBound i ξ ^ 2 + (if i ≤ axis k then 40*49 else 0)) * radialCost p θ ξ +
      collarFactor * collarCost p θ i ξ := by
  apply (slopes_sum_sq hk hθ hs h i).trans
  have hr := radialSlope_sq hk hθ hs h i
  by_cases hi : ξ i ∈ axisCollar k i
  · have hy (a b : ℝ) : (a+b)^2 ≤ 1.025*a^2 + 41*b^2 := by
      linarith only [sq_nonneg (a-40*b)]
    have hu := (pow_le_pow_left₀ (slopeBound_pos i ξ).le (slopeBound_collar p.hd hi) 2)
    have hh := mul_le_mul_of_nonneg_right hu (radialCost_nonneg p θ ξ)
    rw [ite_eq_left (axisCollar_range hi).1,collarCost,indicator_of_mem hi,collarFactor]
    refine (hy _ _).trans ?_
    linarith only [hr,hh,angularSlope_sq hk hs i]
  · rw [angularSlope,angular_partial_flat hk hs.ang hi,abs_zero,zero_mul,zero_add,
      collarCost,indicator_of_notMem hi,mul_zero,add_zero]
    refine hr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ?_)
      (radialCost_nonneg _ _ _))
    split <;> norm_num

end Early

end StrictPolya
end
end

/-! ## Summing the derivative bounds over all coordinate directions -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

open Translation
variable {ξ : Ambient d} {out : Bool} {θ : ℝ} {p : Line (some k)} {z : ℂ}

theorem slope_sum (p : Line (some k)) (ht : 0 < taper ξ) :
    (∑ i : Fin d, (slopeBound i ξ ^ 2 +
      (if i ≤ axis k then 40*49 else 0))) ≤ gradFactor d (axis k) := by
  have hs : (Finset.univ.filter (fun i : Fin d => i ≤ axis k)) = Finset.Iic (axis k) := by
    ext i
    simp
  rw [Finset.sum_add_distrib,← Finset.sum_filter,hs,Finset.sum_const,Fin.card_Iic,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm _ (40*(49:ℝ))]
  exact add_le_add (slopeBound_sum p.hd ht) le_rfl

theorem gradMass_cost (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (hs : Smooth p out θ ξ) (h : active k out ξ) :
    gradMass (scalar p out θ) ξ ≤
      gradFactor d (axis k) * radialCost p θ ξ + collarFactor * ∑ i, collarCost p θ i ξ := by
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => point_slope hk hθ hs h i).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right (slope_sum p h.2)
    (radialCost_nonneg _ _ _)) le_rfl

theorem gradDensity_cost (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (hs : Smooth p out θ ξ) (h : active k out ξ) :
    gradDensity p out θ ξ ≤ gradCost p θ ξ := by
  rw [gradDensity,gradCost,add_right_comm _ (rotationCost _ * _)]
  exact add_le_add (gradMass_cost hk hθ hs h)
    (mul_le_mul_of_nonneg_left (scalar_cost p out θ ξ) (by unfold rotationCost;positivity))

theorem gradDensity_inactive (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (hs : Smooth p out θ ξ) (h : ¬ active k out ξ) :
    gradDensity p out θ ξ = 0 := by
  simp only [gradDensity,gradMass,partial_inactive hk hθ hs h,scalar_inactive p θ h,
    norm_zero,zero_pow (by decide : 2 ≠ (0:ℕ)),Finset.sum_const_zero,mul_zero,add_zero]

theorem gradDensity_ae (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (p : Line (some k)) (out : Bool) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d,
      (active k out ξ → gradDensity p out θ ξ ≤ gradCost p θ ξ) ∧
      (¬active k out ξ → gradDensity p out θ ξ = 0) := by
  have hh : angularFrequencyMeasure d ≪ volume := Measure.smul_absolutelyContinuous
  exact ((smooth_ae hk p out θ).filter_mono hh.ae_le).mono fun _ hs =>
    ⟨gradDensity_cost hk hθ hs,gradDensity_inactive hk hθ hs⟩

theorem rescalar_inactive (p : Line (some k)) (θ : ℝ) (z : ℂ) (h : ¬active k out ξ) :
    rescalar p out θ z ξ = 0 := by
  rw [rescalar,scalar_inactive p θ h,mul_zero,zero_div]

end Early

end StrictPolya
end
end

/-! ## Radial Tests -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

/-- Test on a complex argument, the untranslated radial parameter and an angular amplitude. -/
abbrev Test := ℂ → ℝ → ℝ → ℝ

structure RadialTest (d j : ℕ) (F : Test) (C : ℝ) : Prop where
  meas : Measurable (fun u : ℂ × ℝ × ℝ => F u.1 u.2.1 u.2.2)
  nonneg : ∀ w s A, 0 ≤ F w s A
  bound : ∀ {a b T A : ℝ}, a ≤ 0.18^2 → b ∈ Icc 0 0.2 → T ∈ Icc 0 0.903 → A ∈ Icc 0 1 →
    ∀ H : ℝ, IntegralCap volume (fun s => radialFactor j *
      (exp (-s) * F (horizontalArg (loweredRadius d a b H s) T) s A)) C

def profileTest : Test := fun w _ _ => ‖continuedProfile w‖^2

def gradientTest : Test := fun w s _ =>
  1.01*‖continuedProfileDeriv w‖^2 + 101/5.89^2 * tailProfile s

def resolventTest (z : ℂ) (Δ : ℝ) : Test := fun w _ A =>
  resEnvelope z Δ A (-w.im) w.re

def radialCap (j : ℕ) := 1.01*derivCap j + 101/5.89^2 * 0.01

theorem profileTest_bound (hd : 100000000 ≤ d) (j : ℕ) :
    RadialTest d j profileTest (massCap j) where
  meas := (measurable_continuedProfile.comp measurable_fst).norm.pow_const 2
  nonneg _ _ _ := sq_nonneg _
  bound ha hb ht _ H := profile_shifted_cap hd ha hb ht H j

theorem gradientTest_bound (hd : 100000000 ≤ d) (j : ℕ) :
    RadialTest d j gradientTest (radialCap j) where
  meas := (measurable_const.mul ((measurable_continuedProfileDeriv.comp measurable_fst).norm
    |>.pow_const 2)).add (measurable_const.mul
      (tailProfile_measurable.comp (measurable_fst.comp measurable_snd)))
  nonneg _ _ _ := add_nonneg (by positivity) (mul_nonneg (by norm_num) (tailProfile_nonneg _))
  bound := by
    intro a b T A ha hb ht _ H
    have hh := ((derivative_shifted_cap hd ha hb ht H j).const_mul
      (by norm_num : (0:ℝ) ≤ 1.01)).add
      ((tailProfile_cap j).const_mul (by norm_num : (0:ℝ) ≤ 101/5.89^2))
    convert hh using 1
    funext s
    unfold gradientTest
    ring
    rfl

theorem resolventTest_bound (hd : 100000000 ≤ d) (j : ℕ) (z : ℂ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    RadialTest d j (resolventTest z Δ) (23*Δ^3) where
  meas := by
    have hm := measurable_continuedProfile
    unfold resolventTest resEnvelope cauchyKernel horizontalModulus horizontalArg
    fun_prop
  nonneg _ _ _ := resEnvelope_nonneg _ _ _ _ _
  bound := by
    intro a b T A ha hb ht hA H
    simp only [resolventTest,horizontalArg_im,horizontalArg_re]
    exact resEnvelope_shifted_cap hd z hΔ ha hb ht hA H j

theorem RadialTest.cap {j : ℕ} {F : Test} {C : ℝ} (h : RadialTest d j F C)
    {a b T A : ℝ} (ha : a ≤ 0.18^2) (hb : b ∈ Icc 0 0.2) (ht : T ∈ Icc 0 0.903)
    (hA : A ∈ Icc 0 1) (H : ℝ) :
    IntegralCap volume (fun s => exp (-s) *
      F (horizontalArg (loweredRadius d a b H s) T) s A) (C/radialFactor j) := by
  have hh := (h.bound ha hb ht hA H).const_mul (inv_nonneg.mpr (radialFactor_pos j).le)
  simp only [inv_mul_cancel_left₀ (radialFactor_pos j).ne'] at hh
  rwa [div_eq_inv_mul]

end Early

end StrictPolya
end
end
