/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.Defs
public import StrictPolya.Geometry.EllipseIntegrals
public import StrictPolya.Geometry.OuterArc
public import StrictPolya.Multipliers.Polynomial
public import StrictPolya.Translation.Price
import Mathlib.Tactic

/-! # Reciprocal lower bound on the early ellipse -/

/-! ## Scalar symbols carried by the early rows -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

/-- Squared row mask, on the outgoing or the incoming side. -/
def angular (k : Fin (4*d)) (out : Bool) (ξ : Ambient d) : ℝ :=
  if out then ((system d).output ξ (some k))^2 else ((system d).input ξ (some k))^2

def height (k : Fin (4*d)) (θ : ℝ) := shiftWidth d (axis k) * ((1/4) * sin θ)

def phase (p : Line (some k)) (θ : ℝ) (ξ : Ambient d) :=
  2 * shiftWidth d (axis k) * ((1/4) * sin θ) *
    (signedCoord k ξ + shiftWidth d (axis k) * cos θ + signedCoord k p.ρ)

def argument (p : Line (some k)) (θ : ℝ) (ξ : Ambient d) : ℂ :=
  ↑(p.lowered (cos θ) ξ + height k θ ^ 2) - ↑(phase p θ ξ) * Complex.I

def scalar (p : Line (some k)) (out : Bool) (θ : ℝ) (ξ : Ambient d) : ℂ :=
  ↑(angular k out ξ * taper ξ) * continuedProfile (argument p θ ξ)

def allowance (j : ℕ) := 0.55 * preMissProb j

def massCap (j : ℕ) : ℝ := if j < 50 then 6.7 else 7.5

def gradCap (j : ℕ) : ℝ := if j < 50 then 10.5 + 0.3*j else 1400

def gap (k : Fin (4*d)) (θ : ℝ) :=
  ellipseGap θ * widthRatio (shiftWidth d (axis k)) / (if (axis k).val < 50 then 1 else 3)

/-- Scalar resolvent remainder at a fixed level. -/
def rescalar (p : Line (some k)) (out : Bool) (θ : ℝ) (z : ℂ) (ξ : Ambient d) : ℂ :=
  ↑(gap k θ ^ 2) * scalar p out θ ξ / (z * (z - scalar p out θ ξ))

theorem angular_output (k : Fin (4*d)) (ξ : Ambient d) :
    angular k true ξ = (masks d).remaining k.val ξ * (masks d).h k ξ :=
  (masks d).output_sq ξ k

theorem angular_input (k : Fin (4*d)) (ξ : Ambient d) :
    angular k false ξ = (masks d).remaining (k.val+1) ξ * (masks d).h k ξ :=
  (masks d).input_sq ξ k

theorem angular_input_eq (k : Fin (4*d)) (ξ : Ambient d) :
    angular k false ξ = angular k true ξ * (masks d).g k ξ := by
  rw [angular_input,angular_output,Masks.remaining_succ,mul_right_comm]

theorem argument_re (p : Line (some k)) (θ : ℝ) (ξ : Ambient d) :
    (argument p θ ξ).re = p.lowered (cos θ) ξ + height k θ ^ 2 := by
  simp only [argument,Complex.sub_re,Complex.mul_I_re,Complex.ofReal_im,Complex.ofReal_re,
    neg_zero,sub_zero]

theorem argument_im (p : Line (some k)) (θ : ℝ) (ξ : Ambient d) :
    -(argument p θ ξ).im = phase p θ ξ := by
  simp only [argument, Complex.sub_im,Complex.ofReal_im, Complex.mul_I_im,Complex.ofReal_re,
    zero_sub,neg_neg]

theorem argument_eq (p : Line (some k)) (θ : ℝ) (ξ : carrier p.hd (some k)) :
    argument p θ ξ = p.polynomial (deformedArc (1/4) θ) ξ := by
  have hr : (deformedArc (1/4) θ).re = cos θ := by
    simp only [deformedArc,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_I_re,neg_zero,add_zero]
  have hi : (deformedArc (1/4) θ).im = 1/4*sin θ := by
    simp only [deformedArc,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_I_im,zero_add]
  apply Complex.ext
  · rw [argument_re,Line.polynomial_re,hr,hi,Line.curvature,height,mul_pow]
  · apply neg_injective
    rw [argument_im,Line.polynomial_axis,hr,hi,phase]
    ring

end Early

end StrictPolya
end
end

/-! ## Phase ranges on the whole closed ellipse -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

variable {j : ℕ} {X Y x δ θ : ℝ}

theorem width_later (hd : 100000000 ≤ d) (hj : 50 ≤ j) : shiftWidth d j ≤ 0.45 := by
  by_cases h : j < 1500
  · simpa only [groupWidth,ite_eq_right (not_lt.mpr hj)] using (headData_of_index d h).le
  · exact (shiftWidth_beyond_head hd (le_of_not_gt h)).le.trans (by norm_num)

theorem width_le (hd : 100000000 ≤ d) (j : ℕ) : shiftWidth d j ≤ 0.72 := by
  by_cases h : j < 50
  · simp [shiftWidth,h]
  · exact (width_later hd (le_of_not_gt h)).trans (by norm_num)

theorem widthRatio_mem (hd : 100000000 ≤ d) (j : ℕ) :
    widthRatio (shiftWidth d j) ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos (shiftWidth_pos _ _) (by norm_num),
    (div_le_one (by norm_num)).mpr (width_le hd j)⟩

theorem height_mem (hd : 100000000 ≤ d) (k : Fin (4*d)) (hθ : θ ∈ Icc (0:ℝ) π) :
    height k θ ∈ Icc (0:ℝ) 0.18 := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have ht := shiftWidth_pos d (axis k)
  exact ⟨mul_nonneg ht.le (by positivity),
    (mul_le_mul (width_le hd _) (mul_le_mul_of_nonneg_left (sin_le_one θ)
      (by norm_num)) (by positivity) (by norm_num)).trans (by norm_num)⟩

theorem gap_pos (hd : 100000000 ≤ d) (k : Fin (4*d)) (hθ : θ ∈ Ioo (0:ℝ) π) :
    0 < gap k θ := by
  apply div_pos (mul_pos (ellipseGap_pos hθ) (widthRatio_mem hd _).1)
  split <;> norm_num

theorem gap_lt (hd : 100000000 ≤ d) (k : Fin (4*d)) (hθ : θ ∈ Icc (0:ℝ) π) :
    gap k θ < 0.20 := by
  have hp := widthRatio_mem hd (axis k)
  have he := ellipseGap_nonneg hθ
  have hq := (mul_le_of_le_one_right he hp.2).trans_lt (ellipseGap_lt θ)
  unfold gap
  split <;> linarith only [hq]

theorem axis_lower (hd : 100000000 ≤ d) (hx : lowerEdge j ≤ x)
    (hX : X ∈ Icc (-1:ℝ) 1) (he : -0.00025 ≤ δ) :
    0.109 < x + shiftWidth d j * X + δ := by
  have ha := mul_le_mul_of_nonneg_left hX.1 (shiftWidth_pos d j).le
  by_cases h : j < 50
  · rw [lowerEdge,ite_eq_left h] at hx
    linarith only [ha,hx,he,width_le hd j]
  · rw [lowerEdge,ite_eq_right h] at hx
    linarith only [ha,hx,he,width_later hd (le_of_not_gt h)]

theorem axis_gap (hd : 100000000 ≤ d) (hx : lowerEdge j ≤ x)
    (hX : X ∈ Icc (-1:ℝ) 1) (he : -0.00025 ≤ δ) :
    ellipseBase X / (if j < 50 then 1 else 3) ≤ x + shiftWidth d j * X + δ := by
  unfold ellipseBase
  by_cases h : j < 50
  · simp only [shiftWidth,h,↓reduceIte,div_one]
    simp only [lowerEdge,h,↓reduceIte] at hx
    linarith only [hx,he]
  · rw [ite_eq_right h]
    rw [lowerEdge,ite_eq_right h] at hx
    have h₁ : |shiftWidth d j - 0.24| ≤ 0.24 := by
      rw [abs_le]
      constructor <;> linarith only [width_later hd (le_of_not_gt h), shiftWidth_pos d j]
    have h₂ : |(shiftWidth d j - 0.24)*X| ≤ 0.24 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hX)).trans h₁
    linarith only [hx,he,(abs_le.mp h₂).1]

/-- The height Y is measured relative to the ellipse semiaxis 1/4. -/
theorem ellipse_phase (hd : 100000000 ≤ d) (hx : x ∈ Icc (lowerEdge j) 2.4)
    (he : δ ∈ Icc (-0.00025:ℝ) 0.00025) (hY : 0 ≤ Y) (hXY : X^2+Y^2 ≤ 1) :
    2*shiftWidth d j*(1/4*Y)*(x+shiftWidth d j*X+δ) ∈ Icc (0:ℝ) 0.903 := by
  have hX : X ∈ Icc (-1:ℝ) 1 := by constructor <;> nlinarith [sq_nonneg Y]
  have hc := axis_lower hd hx.1 hX he.1
  have ht := shiftWidth_pos d j
  have hy : Y ≤ 1 := by nlinarith [sq_nonneg X]
  have hy' : Y ≤ 1-X^2/2 := by nlinarith only [hXY,sq_nonneg (1-Y)]
  have h₁ : shiftWidth d j*X*Y ≤ 0.72*|X| := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (width_le hd j) (abs_nonneg X))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (le_abs_self X) hY).trans
        (mul_le_of_le_one_right (abs_nonneg _) hy)) ht.le
  have h₂ : 0.72*|X| ≤ 0.108 + 1.2*X^2 := by
    nlinarith only [sq_nonneg (|X|-0.3),sq_abs X]
  have h₃ := mul_le_mul_of_nonneg_right (add_le_add hx.2 he.2) hY
  have h₄ : Y*(x+shiftWidth d j*X+δ) ≤ 2.50825 := by
    linarith only [h₁,h₂,h₃,hy,hy']
  have hp : 0 ≤ x+shiftWidth d j*X+δ := by linarith only [hc]
  refine ⟨by positivity, ?_⟩
  linarith only [mul_le_mul (width_le hd j) h₄ (mul_nonneg hY hp) (by norm_num)]

theorem phase_mem (p : Line (some k)) (hθ : θ ∈ Icc (0:ℝ) π) {ξ : Ambient d}
    (hx : signedCoord k ξ ∈ Icc (lowerEdge (axis k)) 2.4) :
    phase p θ ξ ∈ Icc (0:ℝ) 0.903 :=
  ellipse_phase p.hd hx p.residual_le (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    (cos_sq_add_sin_sq θ).le

theorem phase_gap (p : Line (some k)) (hθ : θ ∈ Icc (0:ℝ) π) {ξ : Ambient d}
    (hx : lowerEdge (axis k) ≤ signedCoord k ξ) :
    2 * gap k θ ≤ 0.68 * phase p θ ξ := by
  have ht := shiftWidth_pos d (axis k)
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have ha := axis_gap p.hd hx ⟨neg_one_le_cos θ,cos_le_one θ⟩ p.residual_le.1
  have hb := mul_le_mul_of_nonneg_left ha (mul_nonneg ht.le hs)
  unfold gap ellipseGap ellipseD widthRatio phase
  split_ifs at * <;> norm_num at hb ⊢ <;> linarith only [hb]

end Early

end StrictPolya
end
end

/-! ## Factorization of the first-list masks by unsigned axis -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

theorem maskG_of_nonpos {x : ℝ} (hx : x ≤ 0) (j : ℕ) : maskG true j x = 1 := by
  have h₁ := clipUnit_zero (show (x-lowerEdge j-0.090001)/0.000001 ≤ 0 by
    apply div_nonpos_of_nonpos_of_nonneg (by linarith [(lowerEdge_bounds j).1]) (by norm_num))
  simp only [maskG,h₁,ite_true,min_eq_left (clipUnit_bounds _).1,sub_zero]

theorem maskG_pair (x : ℝ) (j : ℕ) :
    maskG true j x * maskG true j (-x) = maskG true j |x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,maskG_of_nonpos (neg_nonpos.mpr h),mul_one]
  · rw [abs_of_nonpos h,maskG_of_nonpos h,one_mul]

def previous (n : ℕ) (ξ : Ambient d) :=
  ∏ i : Fin d, if i.val < n then maskG true i |ξ i| else 1

theorem previous_succ (n : ℕ) (hn : n < d) (ξ : Ambient d) :
    previous (n+1) ξ = previous n ξ * maskG true n |ξ ⟨n,hn⟩| := by
  let i : Fin d := ⟨n,hn⟩
  have he : maskG true n |ξ i| =
      ∏ l : Fin d, if l = i then maskG true l |ξ l| else 1 := by
    rw [Finset.prod_ite_eq',ite_eq_left (Finset.mem_univ _)]
  rw [show n = i.val by rfl] at he
  unfold previous
  rw [he,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have h : j = i ↔ j.val = n := Fin.ext_iff
  simp only [h]
  split_ifs <;> first | omega | simp

theorem pos_step (n : ℕ) (hn : n < d) (ξ : Ambient d) :
    (masks d).g ⟨2*n,by omega⟩ ξ = maskG true n (ξ ⟨n,hn⟩) := by
  let r : Fin (4*d) := ⟨2*n,by omega⟩
  have ha : firstList r = true := decide_eq_true (by show r.val < 2*d; unfold r; simp; omega)
  have hb : axis r = ⟨n,hn⟩ := Fin.ext ((axes_per_list r ha).trans (by dsimp [r]; omega))
  have hs : Rows.sign r = 1 := by simp [Rows.sign,r]
  change (masks d).g r ξ = _
  simp only [masks,signedCoord,ha,hb,hs,one_mul]

theorem neg_step (n : ℕ) (hn : n < d) (ξ : Ambient d) :
    (masks d).g ⟨2*n+1,by omega⟩ ξ = maskG true n (-ξ ⟨n,hn⟩) := by
  let r : Fin (4*d) := ⟨2*n+1,by omega⟩
  have ha : firstList r = true := decide_eq_true (by show r.val < 2*d; unfold r; simp; omega)
  have hb : axis r = ⟨n,hn⟩ := Fin.ext ((axes_per_list r ha).trans (by dsimp [r]; omega))
  have hs : Rows.sign r = -1 := by simp [Rows.sign,r]
  change (masks d).g r ξ = _
  simp only [masks,signedCoord,ha,hb,hs,neg_one_mul]

theorem previous_eq (n : ℕ) (hn : n ≤ d) (ξ : Ambient d) :
    (masks d).remaining (2*n) ξ = previous n ξ := by
  induction n with
  | zero => simp [Masks.remaining,previous]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,
      (masks d).remaining_succ ⟨2*n+1,by omega⟩,
      (masks d).remaining_succ ⟨2*n,by omega⟩,
      ih (by omega),neg_step n hn,pos_step n hn,mul_assoc,maskG_pair,previous_succ n hn]

theorem first_output (hk : firstList k = true) (ξ : Ambient d) :
    angular k true ξ = previous (axis k) ξ * maskH true (axis k) (signedCoord k ξ) := by
  rw [angular_output]
  change (masks d).remaining k.val ξ * maskH (firstList k) _ _ = _
  rw [hk]
  have h := axes_per_list k hk
  have hn := (axis k).isLt
  by_cases he : k.val % 2 = 0
  · rw [show k.val = 2*(axis k).val by omega,previous_eq _ hn.le]
  rw [show k.val = 2*(axis k).val+1 by omega,
    (masks d).remaining_succ ⟨2*(axis k).val,by omega⟩,previous_eq _ hn.le,
    pos_step _ hn,mul_assoc]
  by_cases hx : ξ (axis k) ≤ 0
  · rw [maskG_of_nonpos hx,one_mul]
  have hs : signedCoord k ξ = -ξ (axis k) := by
    simp only [signedCoord,Rows.sign,ite_eq_right he,neg_one_mul]
  have hz : maskH true (axis k) (signedCoord k ξ) = 0 := by
    apply le_antisymm _ (maskH_bounds _ _ _).1
    by_contra! hh
    linarith only [(maskH_pos hh).1,hs,hx,(lowerEdge_bounds (axis k)).1]
  rw [hz,mul_zero]

/-- The row-axis factor. -/
def current (out : Bool) (j : ℕ) (x : ℝ) :=
  if out then maskH true j x else min (maskH true j x) (maskG true j x)

theorem current_false (j : ℕ) (x : ℝ) :
    current false j x = maskH true j x * maskG true j x := by
  simp only [current,Bool.false_eq_true,ite_false]
  rcases mask_cases true j x with h|h|h
  · rw [h.2,mul_one,min_eq_left (maskH_bounds _ _ _).2]
  · rw [h.1,one_mul,min_eq_right (maskG_bounds _ _ _).2]
  · rw [h.2,one_mul,min_eq_right (maskG_bounds _ _ _).2]

theorem first_angular (hk : firstList k = true) (out : Bool) (ξ : Ambient d) :
    angular k out ξ = previous (axis k) ξ * current out (axis k) (signedCoord k ξ) := by
  cases out
  · rw [angular_input_eq,first_output hk,mul_assoc,current_false]
    simp only [masks,hk]
  · exact first_output hk ξ

end Early

end StrictPolya
end
end

/-! ## Axis factors and support constraints for the first-list masks -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

variable {out : Bool} {ξ η : Ambient d}

theorem sign_abs (k : Fin (4*d)) : |Rows.sign k| = 1 := by
  unfold Rows.sign
  split <;> norm_num

theorem signedCoord_abs (k : Fin (4*d)) (ξ : Ambient d) :
    |signedCoord k ξ| = |ξ (axis k)| := by
  rw [signedCoord,abs_mul,sign_abs,one_mul]

theorem current_bounds (out : Bool) (j : ℕ) (x : ℝ) : current out j x ∈ Icc 0 1 := by
  obtain ⟨a,b⟩ := maskH_bounds true j x
  obtain ⟨c,e⟩ := maskG_bounds true j x
  cases out
  · exact ⟨le_min a c,(min_le_left _ _).trans b⟩
  · exact ⟨a,b⟩

theorem current_le (out : Bool) (j : ℕ) (x : ℝ) : current out j x ≤ maskH true j x := by
  cases out
  · exact min_le_left _ _
  · exact le_rfl

theorem angular_bounds (k : Fin (4*d)) (out : Bool) (ξ : Ambient d) :
    angular k out ξ ∈ Icc 0 1 := by
  rw [angular]
  split
  · exact ⟨sq_nonneg _,pow_le_one₀ ((system d).output_bounds ξ (some k)).1
      ((system d).output_bounds ξ (some k)).2⟩
  · exact ⟨sq_nonneg _,pow_le_one₀ ((system d).input_bounds ξ (some k)).1
      ((system d).input_bounds ξ (some k)).2⟩

theorem angular_output_le (k : Fin (4*d)) (out : Bool) (ξ : Ambient d) :
    angular k out ξ ≤ angular k true ξ := by
  cases out
  · rw [angular_input_eq]
    exact mul_le_of_le_one_right (angular_bounds _ _ _).1 ((masks d).g_bounds k ξ).2
  · exact le_rfl

theorem angular_constraints (hk : firstList k = true) (h : 0 < angular k out ξ) :
    signedCoord k ξ ∈ Ioo (lowerEdge (axis k)) 2.4 ∧
    (∀ i : Fin d, i < axis k → axisMiss i (ξ i)) ∧
    (out = false → signedCoord k ξ < missEdge (axis k) ∨ 2.309998 < signedCoord k ξ) := by
  have hh := h.trans_le (angular_output_le _ _ _)
  rw [angular_output] at hh
  have hx := maskH_pos (pos_of_mul_pos_right hh ((masks d).remaining_bounds _ _).1)
  refine ⟨⟨hx.1,hx.2 hk⟩,?_,?_⟩
  · intro i hi
    have ha := axes_per_list k hk
    exact earlier_miss (pos_of_mul_pos_left hh ((masks d).h_bounds _ _).1) i (by omega)
  · rintro rfl
    rw [angular_input_eq] at h
    by_contra! hx'
    have hg : (masks d).g k ξ = 0 := maskG_zero hx'.1 (fun _ => hx'.2)
    rw [hg,mul_zero] at h
    exact h.false

def axisFactor (k : Fin (4*d)) (out : Bool) (i : Fin d) (x : ℝ) : ℝ :=
  if i < axis k then maskG true i |x|
  else if i = axis k then current out (axis k) (Rows.sign k * x)
  else 1

theorem axisFactor_bounds (k : Fin (4*d)) (out : Bool) (i : Fin d) (x : ℝ) :
    axisFactor k out i x ∈ Icc 0 1 := by
  unfold axisFactor
  split_ifs
  · exact maskG_bounds _ _ _
  · exact current_bounds _ _ _
  · exact ⟨zero_le_one,le_rfl⟩

theorem angular_prod (hk : firstList k = true) (out : Bool) (ξ : Ambient d) :
    angular k out ξ = ∏ i, axisFactor k out i (ξ i) := by
  rw [first_angular hk,previous]
  have he : current out (axis k) (signedCoord k ξ) =
      ∏ i : Fin d, if i = axis k then current out (axis k) (Rows.sign k * ξ i) else 1 := by
    rw [Finset.prod_ite_eq',ite_eq_left (Finset.mem_univ _)]
    rfl
  rw [he,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  unfold axisFactor
  by_cases h : i < axis k
  · simp only [ite_eq_left h,ite_eq_left (show i.val < (axis k).val from h),
      ite_eq_right h.ne,mul_one]
  · simp only [ite_eq_right h,ite_eq_right (show ¬i.val < (axis k).val from h),one_mul]

theorem angular_congr (hk : firstList k = true) (out : Bool)
    (h : ∀ i : Fin d, i ≤ axis k → ξ i = η i) :
    angular k out ξ = angular k out η := by
  rw [angular_prod hk,angular_prod hk]
  apply Finset.prod_congr rfl
  intro i _
  rcases le_or_gt i (axis k) with h₁|h₁
  · rw [h i h₁]
  · simp only [axisFactor,ite_eq_right h₁.not_gt,ite_eq_right h₁.ne']

end Early

end StrictPolya
end
end

/-! ## Collars of the early mask factors -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

/-- The two positive collars of a transition that preserves the central row. -/
def priorCollar (j : ℕ) : Set ℝ :=
  Icc (lowerEdge j+0.090001) (missEdge j) ∪ Icc 2.309998 2.309999

def entryCollar (j : ℕ) : Set ℝ :=
  Icc (lowerEdge j) (lowerEdge j + 0.000001) ∪ Icc 2.399999 2.4

def ownCollar (j : ℕ) := priorCollar j ∪ entryCollar j

def axisCollar (k : Fin (4*d)) (i : Fin d) : Set ℝ :=
  if i < axis k then (fun x : ℝ => |x|) ⁻¹' priorCollar i
  else if i = axis k then (fun x : ℝ => Rows.sign k*x) ⁻¹' ownCollar (axis k)
  else ∅

theorem priorCollar_measurable (j : ℕ) : MeasurableSet (priorCollar j) :=
  measurableSet_Icc.union measurableSet_Icc

theorem ownCollar_measurable (j : ℕ) : MeasurableSet (ownCollar j) :=
  (priorCollar_measurable j).union (measurableSet_Icc.union measurableSet_Icc)

theorem axisCollar_measurable (k : Fin (4*d)) (i : Fin d) :
    MeasurableSet (axisCollar k i) := by
  unfold axisCollar
  split_ifs
  · exact (priorCollar_measurable i).preimage (by fun_prop)
  · exact (ownCollar_measurable _).preimage (by fun_prop)
  · exact MeasurableSet.empty

theorem ownCollar_range {x : ℝ} {j : ℕ} (h : x ∈ ownCollar j) : |x| ≤ 2.4 := by
  have h₁ := lowerEdge_bounds j
  simp only [ownCollar,entryCollar,priorCollar,missEdge,mem_union,mem_Icc] at h
  rcases h with (h|h)|(h|h) <;> rw [abs_le] <;> constructor <;> linarith

theorem axisCollar_range {i : Fin d} {x : ℝ} (h : x ∈ axisCollar k i) :
    i ≤ axis k ∧ |x| ≤ 2.4 := by
  unfold axisCollar at h
  split_ifs at h with hi hi'
  · have h₁ : |x| ∈ priorCollar i := h
    exact ⟨hi.le,by simpa using ownCollar_range (j:=i) (Or.inl h₁)⟩
  · have h₁ : Rows.sign k*x ∈ ownCollar (axis k) := h
    exact ⟨hi'.le,by simpa only [abs_mul,sign_abs,one_mul] using ownCollar_range h₁⟩
  · exact (notMem_empty _ h).elim

variable {x : ℝ} {j : ℕ}

theorem clipUnit_flat {f : ℝ → ℝ} (hf : ContinuousAt f x)
    (h : f x ∉ Icc 0 1) : ∀ᶠ y in 𝓝 x, clipUnit (f y) = clipUnit (f x) := by
  rcases not_and_or.mp h with h|h
  · have hh := lt_of_not_ge h
    filter_upwards [hf.eventually_lt continuousAt_const hh] with y hy
    rw [clipUnit_zero hy.le,clipUnit_zero hh.le]
  · have hh := lt_of_not_ge h
    filter_upwards [continuousAt_const.eventually_lt hf hh] with y hy
    rw [clipUnit_one hy.le,clipUnit_one hh.le]

theorem maskG_flat (h : x ∉ priorCollar j) :
    ∀ᶠ y in 𝓝 x, maskG true j y = maskG true j x := by
  have h₁ := clipUnit_flat (x:=x)
    (f:=fun y => (y-lowerEdge j-0.090001)/0.000001) (by fun_prop) (by
      rintro ⟨ha,hb⟩
      apply h
      left
      norm_num [div_le_iff₀] at ha hb
      rw [mem_Icc,missEdge]
      constructor <;> linarith)
  have h₂ := clipUnit_flat (x:=x)
    (f:=fun y => (2.309999-y)/0.000001) (by fun_prop) (by
      rintro ⟨ha,hb⟩
      apply h
      right
      norm_num [div_le_iff₀] at ha hb
      constructor <;> linarith)
  filter_upwards [h₁,h₂] with y hy hy'
  simp only [maskG,ite_true,hy,hy']

theorem maskH_flat (h : x ∉ entryCollar j) :
    ∀ᶠ y in 𝓝 x, maskH true j y = maskH true j x := by
  have h₁ := clipUnit_flat (x:=x)
    (f:=fun y => (y-lowerEdge j)/0.000001) (by fun_prop) (by
      rintro ⟨ha,hb⟩
      apply h
      left
      norm_num [div_le_iff₀] at ha hb
      constructor <;> linarith)
  have h₂ := clipUnit_flat (x:=x)
    (f:=fun y => (2.4-y)/0.000001) (by fun_prop) (by
      rintro ⟨ha,hb⟩
      apply h
      right
      norm_num [div_le_iff₀] at ha hb
      constructor <;> linarith)
  filter_upwards [h₁,h₂] with y hy hy'
  simp only [maskH,ite_true,hy,hy']

theorem current_flat (out : Bool) (h : x ∉ ownCollar j) :
    ∀ᶠ y in 𝓝 x, current out j y = current out j x := by
  filter_upwards [maskG_flat (j:=j) (x:=x) (fun hh => h (Or.inl hh)),
    maskH_flat (j:=j) (x:=x) (fun hh => h (Or.inr hh))] with y hy hy'
  simp only [current,hy,hy']

theorem axisFactor_flat (out : Bool) {i : Fin d} (h : x ∉ axisCollar k i) :
    ∀ᶠ y in 𝓝 x, axisFactor k out i y = axisFactor k out i x := by
  by_cases hi : i < axis k
  · simp only [axisCollar,axisFactor,ite_eq_left hi,mem_preimage] at h ⊢
    exact (continuous_abs.continuousAt (x:=x)).eventually (maskG_flat h)
  by_cases hi' : i = axis k
  · simp only [axisCollar,axisFactor,ite_eq_right hi,ite_eq_left hi',mem_preimage] at h ⊢
    exact (show ContinuousAt (fun y => Rows.sign k*y) x by fun_prop).eventually (current_flat out h)
  · simp only [axisFactor,ite_eq_right hi,ite_eq_right hi']
    exact Eventually.of_forall fun _ => trivial

end Early

end StrictPolya
end
end

/-! ## Directional variation of an angular mask -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

theorem clip_left_lip (a : ℝ) :
    LipschitzWith 1000000 (fun x => clipUnit ((x-a)/0.000001)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  apply (clipUnit_sub_le _ _).trans
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.000001)]
  norm_num
  exact le_of_eq (by ring)

theorem clip_right_lip (a : ℝ) :
    LipschitzWith 1000000 (fun x => clipUnit ((a-x)/0.000001)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  apply (clipUnit_sub_le _ _).trans
  rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.000001),abs_sub_comm]
  norm_num
  exact le_of_eq (by ring)

theorem maskH_lip (j : ℕ) : LipschitzWith 1000000 (maskH true j) := by
  simpa only [max_self] using! (clip_left_lip (lowerEdge j)).min (clip_right_lip 2.4)

theorem maskG_lip (j : ℕ) : LipschitzWith 1000000 (maskG true j) := by
  have h := (LipschitzWith.const (1:ℝ)).sub
    ((clip_left_lip (lowerEdge j+0.090001)).min (clip_right_lip 2.309999))
  simpa only [max_self,zero_add,sub_add_eq_sub_sub] using! h

theorem current_lip (out : Bool) (j : ℕ) : LipschitzWith 1000000 (current out j) := by
  cases out
  · simpa only [max_self] using! (maskH_lip j).min (maskG_lip j)
  · exact maskH_lip j

theorem axisFactor_lip (k : Fin (4*d)) (out : Bool) (i : Fin d) :
    LipschitzWith 1000000 (axisFactor k out i) := by
  unfold axisFactor
  by_cases hi : i < axis k
  · simp only [ite_eq_left hi]
    simpa only [mul_one,Real.norm_eq_abs] using!
      (maskG_lip i).comp (LipschitzWith.id (α:=ℝ)).norm
  by_cases hi' : i = axis k
  · simp only [ite_eq_right hi,ite_eq_left hi']
    have hh : LipschitzWith 1 (fun x => Rows.sign k * x) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq,← mul_sub,abs_mul,sign_abs,Real.dist_eq,NNReal.coe_one]
    simpa only [mul_one] using! (current_lip out (axis k)).comp hh
  simp only [ite_eq_right hi,ite_eq_right hi']
  exact (LipschitzWith.const _).weaken (by norm_num)

theorem line_coord (ξ : Ambient d) (i j : Fin d) (t : ℝ) :
    (ξ+t • coordinate i) j = ξ j + if j = i then t else 0 := by
  simp [coordinate,PiLp.single_apply]

theorem angular_step (hk : firstList k = true) (out : Bool)
    (ξ : Ambient d) (i : Fin d) (t : ℝ) :
    |angular k out (ξ+t • coordinate i) - angular k out ξ| ≤
      |axisFactor k out i (ξ i+t) - axisFactor k out i (ξ i)| := by
  rw [angular_prod hk,angular_prod hk,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => axisFactor k out j (ξ j)) (Finset.mem_univ i)]
  have ht : (∏ j ∈ Finset.univ.erase i, axisFactor k out j ((ξ+t • coordinate i) j)) =
      ∏ j ∈ Finset.univ.erase i, axisFactor k out j (ξ j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [line_coord,ite_eq_right (Finset.ne_of_mem_erase hj),add_zero]
  rw [ht,line_coord,ite_eq_left rfl,← sub_mul,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => by
    rw [abs_of_nonneg (axisFactor_bounds _ _ _ _).1]
    exact (axisFactor_bounds _ _ _ _).2

theorem angular_step_le (hk : firstList k = true) (out : Bool)
    (ξ : Ambient d) (i : Fin d) (t : ℝ) :
    |angular k out (ξ+t • coordinate i) - angular k out ξ| ≤ 1000000*|t| := by
  refine (angular_step hk out ξ i t).trans ?_
  simpa only [Real.dist_eq,add_sub_cancel_left,NNReal.coe_ofNat] using!
    (axisFactor_lip k out i).dist_le_mul (ξ i+t) (ξ i)

theorem angular_step_flat (hk : firstList k = true) (out : Bool)
    {ξ : Ambient d} {i : Fin d} (h : ξ i ∉ axisCollar k i) :
    ∀ᶠ t : ℝ in 𝓝 0, angular k out (ξ+t • coordinate i) = angular k out ξ := by
  have hh : Tendsto (fun t => ξ i + t) (𝓝 0) (𝓝 (ξ i)) := by
    simpa only [Pi.add_apply,id_eq,add_zero] using!
      ((continuousAt_const (y:=ξ i)).add (continuousAt_id (x:=(0:ℝ)))).tendsto
  filter_upwards [hh.eventually (axisFactor_flat out h)] with t ht
  have he := angular_step hk out ξ i t
  simp only [ht,sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at he
  exact he

end Early

end StrictPolya
end
end

/-! ## Local Lipschitz calculus for the masks and cutoffs -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

section
variable {X : Type*} [PseudoMetricSpace X]

theorem lip_mul {f g : X → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x * g x) :=
  (show ContDiff ℝ 1 (fun x : ℝ × ℝ => x.1*x.2) by fun_prop).locallyLipschitz.comp
    (hf.prodMk hg)

theorem lip_mul_complex {f g : X → ℂ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x * g x) := by
  have h : ContDiff ℝ 1 (fun x : ℂ × ℂ => x.1*x.2) := contDiff_fst.mul contDiff_snd
  simpa only [Function.comp_def] using! h.locallyLipschitz.comp (hf.prodMk hg)

theorem lip_const {Y : Type*} [PseudoMetricSpace Y] (c : Y) :
    LocallyLipschitz (fun _ : X => c) := (LipschitzWith.const c).locallyLipschitz

theorem lip_ofReal {f : X → ℝ} (hf : LocallyLipschitz f) :
    LocallyLipschitz (fun x => (f x:ℂ)) := Complex.ofRealCLM.lipschitzWith.locallyLipschitz.comp hf

theorem lip_div {f : X → ℝ} (hf : LocallyLipschitz f) (c : ℝ) :
    LocallyLipschitz (fun x => f x / c) := by
  simp only [div_eq_mul_inv]
  exact lip_mul hf (lip_const _)

theorem lip_finprod {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i, LocallyLipschitz (f i)) : LocallyLipschitz (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact lip_const _
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact lip_mul (hf a) ih

theorem lip_finsum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i, LocallyLipschitz (f i)) : LocallyLipschitz (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact lip_const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

end

open Metric

theorem lip_diff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {f : Ambient d → Y} (hf : LocallyLipschitz f) :
    ∀ᵐ ξ, DifferentiableAt ℝ f ξ := by
  have hh (n : ℕ) : ∀ᵐ ξ, ‖ξ‖ < (n:ℝ) → DifferentiableAt ℝ f ξ := by
    obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0:Ambient d) n) hf.locallyLipschitzOn
    filter_upwards [hK.ae_differentiableWithinAt_of_mem (μ:=volume)] with ξ hξ
    intro h
    have hs : closedBall (0:Ambient d) n ∈ 𝓝 ξ :=
      closedBall_mem_nhds_of_mem (mem_ball.mpr (by simpa only [dist_zero_right] using h))
    exact (hξ (mem_of_mem_nhds hs)).differentiableAt hs
  filter_upwards [ae_all_iff.mpr hh] with ξ hξ
  obtain ⟨n,hn⟩ := exists_nat_gt ‖ξ‖
  exact hξ n hn

theorem coord_lip (i : Fin d) : LocallyLipschitz (fun ξ : Ambient d => ξ i) :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin d => ℝ) i).lipschitzWith.locallyLipschitz

theorem signedCoord_lip (k : Fin (4*d)) : LocallyLipschitz (signedCoord k) :=
  lip_mul (lip_const (Rows.sign k)) (coord_lip (axis k))

theorem angular_lip (hk : firstList k = true) (out : Bool) :
    LocallyLipschitz (angular k out) := by
  rw [show angular k out = fun ξ => ∏ i, axisFactor k out i (ξ i) by
    funext ξ; exact angular_prod hk _ _]
  exact lip_finprod Finset.univ (f:=fun (i : Fin d) (ξ : Ambient d) => axisFactor k out i (ξ i)) fun i =>
    (axisFactor_lip k out i).locallyLipschitz.comp (coord_lip i)

theorem shiftEnvelope_lip (d : ℕ) : LocallyLipschitz (@shiftEnvelope d) := by
  have ha : LocallyLipschitz (fun x : ℝ => |x|) := by
    simpa only [Real.norm_eq_abs] using! (LipschitzWith.id (α:=ℝ)).norm.locallyLipschitz
  exact lip_mul (lip_const (2:ℝ)) (lip_finsum Finset.univ
    (f:=fun (i : Fin d) (ξ : Ambient d) => shiftCap d i * |ξ i|) fun i =>
      lip_mul (lip_const (shiftCap d i)) (ha.comp (coord_lip i)))

theorem norm_sq_lip (d : ℕ) : LocallyLipschitz (fun ξ : Ambient d => ‖ξ‖^2) := by
  simp only [sq]
  exact lip_mul lipschitzWith_one_norm.locallyLipschitz lipschitzWith_one_norm.locallyLipschitz

theorem radialGap_lip (d : ℕ) : LocallyLipschitz (@radialGap d) :=
  (lip_const ((d:ℝ)/2)).sub (norm_sq_lip d)

theorem centerTaper_lip (d : ℕ) : LocallyLipschitz (@centerTaper d) :=
  clipUnit_lipschitz.locallyLipschitz.comp
    (lip_div ((lip_const (0.495:ℝ)).sub (lip_div (norm_sq_lip d) (d:ℝ))) 0.002)

theorem taper_lip (d : ℕ) : LocallyLipschitz (@taper d) :=
  clipUnit_lipschitz.locallyLipschitz.comp
    (lip_div (((radialGap_lip d).add (shiftEnvelope_lip d)).add (lip_const (9.69:ℝ))) 5.89)

end Early

end StrictPolya
end
end

/-! ## Regularity of the early elliptical scalar multipliers -/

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

variable {θ : ℝ}

theorem raw_lip (p : Line (some k)) (X : ℝ) : LocallyLipschitz (p.raw X) := by
  have ht := (LipschitzWith.id (α:=Ambient d)).locallyLipschitz.add (lip_const (p.shift X))
  exact (radialGap_lip d).comp ht

theorem lowered_lip (p : Line (some k)) (X : ℝ) : LocallyLipschitz (p.lowered X) :=
  (raw_lip p X).sub (lip_mul (lip_const (0.1*(1+p.centerShift X))) (centerTaper_lip d))

theorem phase_lip (p : Line (some k)) (θ : ℝ) : LocallyLipschitz (phase p θ) :=
  lip_mul (lip_const (2*shiftWidth d (axis k)*((1/4)*sin θ)))
    (((signedCoord_lip k).add (lip_const (shiftWidth d (axis k)*cos θ))).add
      (lip_const (signedCoord k p.ρ)))

theorem argument_lip (p : Line (some k)) (θ : ℝ) : LocallyLipschitz (argument p θ) :=
  (lip_ofReal ((lowered_lip p (cos θ)).add (lip_const (height k θ ^ 2)))).sub
    (lip_mul_complex (lip_ofReal (phase_lip p θ)) (lip_const Complex.I))

theorem clip_region (x : ℝ) : 0.903*clipUnit (x/0.903) ∈ Icc (0:ℝ) 0.903 := by
  obtain ⟨ha,hb⟩ := clipUnit_bounds (x/0.903)
  exact ⟨by linarith,by linarith⟩

/-- Outside the support, extend the argument within the same horizontal strip. -/
def safeArg (p : Line (some k)) (θ : ℝ) (ξ : Ambient d) : ℂ :=
  ↑(p.lowered (cos θ) ξ + height k θ ^ 2) -
    ↑(0.903*clipUnit (phase p θ ξ / 0.903)) * Complex.I

theorem safeArg_lip (p : Line (some k)) (θ : ℝ) : LocallyLipschitz (safeArg p θ) := by
  have hc := clipUnit_lipschitz.locallyLipschitz.comp (lip_div (phase_lip p θ) 0.903)
  have ht := lip_mul (lip_const (0.903:ℝ)) hc
  exact (lip_ofReal ((lowered_lip p (cos θ)).add (lip_const (height k θ ^ 2)))).sub
    (lip_mul_complex (lip_ofReal ht) (lip_const Complex.I))

theorem safeArg_mem (p : Line (some k)) (θ : ℝ) (ξ : Ambient d) :
    -(safeArg p θ ξ).im ∈ Icc 0 0.903 := by
  simp only [safeArg,Complex.sub_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,
    zero_sub,neg_neg]
  exact clip_region _

theorem safeArg_eq (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (p : Line (some k)) {ξ : Ambient d} {out : Bool} (ha : 0 < angular k out ξ) :
    safeArg p θ ξ = argument p θ ξ := by
  obtain ⟨hl,hu⟩ := phase_mem p (Ioo_subset_Icc_self hθ)
    (Ioo_subset_Icc_self (angular_constraints hk ha).1)
  have hh : 0.903*clipUnit (phase p θ ξ / 0.903) = phase p θ ξ := by
    rw [clipUnit,max_eq_right (div_nonneg hl (by norm_num)),
      min_eq_right ((div_le_iff₀ (by norm_num)).mpr (by simpa))]
    field_simp
  rw [safeArg,hh,argument]

theorem safe_profile_lip (p : Line (some k)) (θ : ℝ) :
    LocallyLipschitz (fun ξ => continuedProfile (safeArg p θ ξ)) := by
  intro ξ
  have ht := safeArg_lip p θ
  have hm := safeArg_mem p θ ξ
  have hc := analytic_continuedProfile
    (w:=safeArg p θ ξ) ⟨hm.1,hm.2.trans (by norm_num)⟩
  obtain ⟨K,S,hS,hs⟩ := (hc.contDiffAt (n:=1)).exists_lipschitzOnWith
  obtain ⟨D,U,hU,hu⟩ := ht ξ
  exact ⟨K*D,U ∩ safeArg p θ ⁻¹' S,
    inter_mem hU (ht.continuous.continuousAt.preimage_mem_nhds hS),
    hs.comp (hu.mono inter_subset_left) (fun _ h => h.2)⟩

theorem scalar_lip (hk : firstList k = true) (hθ : θ ∈ Ioo 0 π)
    (p : Line (some k)) (out : Bool) : LocallyLipschitz (scalar p out θ) := by
  have he : scalar p out θ =
      fun ξ => ↑(angular k out ξ * taper ξ) * continuedProfile (safeArg p θ ξ) := by
    funext ξ
    rcases (angular_bounds k out ξ).1.eq_or_lt with h|h
    · simp only [scalar,← h,zero_mul,Complex.ofReal_zero]
    · rw [scalar,safeArg_eq hk hθ p h]
  rw [he]
  exact lip_mul_complex (lip_ofReal (lip_mul (angular_lip hk out) (taper_lip d)))
    (safe_profile_lip p θ)

theorem scalar_compact (p : Line (some k)) (out : Bool) (θ : ℝ) :
    HasCompactSupport (scalar p out θ) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (0.708 * √(d:ℝ)))
  intro ξ h
  have ht : taper ξ ≠ 0 := by
    intro he
    exact h (by simp only [scalar,he,mul_zero,Complex.ofReal_zero,zero_mul])
  rw [Metric.mem_closedBall,dist_zero_right]
  exact support_radius p.hd ξ ((taper_pos_iff ξ).mp
    ((taper_bounds ξ).1.lt_of_ne ht.symm)).le

theorem regular (hk : firstList k = true) (_hj : (axis k).val < earlyLength d)
    (hθ : θ ∈ Ioo 0 π) (p : Line (some k)) (out : Bool) :
    Translation.Regular (scalar p out θ) :=
  ⟨scalar_lip hk hθ p out,scalar_compact p out θ⟩

end Early

end StrictPolya
end
end

/-! ## Ellipse Weight -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Early
open Rows Multipliers
variable {d : ℕ} {k : Fin (4*d)}

variable {σ x T s Δ θ a M : ℝ} {w z : ℂ}

theorem reciprocal_coefficient (hσ : σ = 0.35 ∨ σ = 2) :
    0.34 ≤ 0.9999 * exp (-σ*0.18^2) * sinc (0.903*σ) * σ := by
  rcases hσ with rfl | rfl
  · have hs : 0.983 ≤ sinc (0.903 * 0.35) :=
      sinc_ge_rational (by norm_num) (by norm_num) (by norm_num [sinSeries])
    have he := add_one_le_exp (-0.35 * 0.18^2)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hs
        (by norm_num) (by positivity)) (by norm_num))
    norm_num
  · have hs : 0.5 ≤ sinc (0.903 * 2) :=
      sinc_ge_rational (by norm_num) (by norm_num) (by norm_num [sinSeries])
    have he := add_one_le_exp (-2 * 0.18^2)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hs
        (by norm_num) (by positivity)) (by norm_num))
    norm_num

theorem reciprocal_term (hσ : σ = 0.35 ∨ σ = 2)
    (hT : -w.im ∈ Icc (0:ℝ) 0.903) (hs : w.re ≤ s + 0.18^2)
    (hz : 0 ≤ z.im) (hz' : 0.9999 ≤ z.re-2*z.im) :
    0.34 * (-w.im) * exp (-σ*s) ≤ (z * continuedTerm σ w).im := by
  have ha : 0 < σ := by rcases hσ with rfl|rfl <;> norm_num
  have hb : 0.903*σ ≤ 2.357 := by rcases hσ with rfl|rfl <;> norm_num
  have hp : σ*(-w.im) ∈ Icc (0:ℝ) (0.903*σ) :=
    ⟨mul_nonneg ha.le hT.1, (mul_le_mul_of_nonneg_left hT.2 ha.le).trans_eq (mul_comm _ _)⟩
  have ht : 0 ≤ sinc (0.903*σ) := (phase_sinc_pos ⟨by positivity,hb⟩).le
  have hπ := hb.trans (by linarith only [pi_gt_d20] : (2.357:ℝ) ≤ π)
  have hl : sinc (0.903*σ) * (σ*(-w.im)) ≤ sin (σ*(-w.im)) := by
    rw [← sinc_mul_eq_sin]
    exact mul_le_mul_of_nonneg_right
      (sinc_antitone ⟨hp.1,hp.2.trans hπ⟩ ⟨by positivity,hπ⟩ hp.2) hp.1
  have hl' := (mul_le_mul hz' hl (mul_nonneg ht hp.1) (by linarith only [hz'])).trans
    (reciprocal_phase_lower ⟨hp.1,hp.2.trans hb⟩ hz)
  have he : exp (-σ*(s+0.18^2)) ≤ exp (-σ*w.re) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr ha.le))
  rw [continuedTerm_mul_im]
  apply le_trans _ (mul_le_mul he hl'
    (mul_nonneg (by norm_num) (mul_nonneg ht hp.1)) (exp_pos _).le)
  rw [mul_add (-σ),exp_add]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (reciprocal_coefficient hσ) hT.1) (exp_pos _).le) (le_of_eq (by ring))

theorem reciprocal_weight (hT : -w.im ∈ Icc (0:ℝ) 0.903) (hs : w.re ≤ s + 0.18^2)
    (hz : 0 ≤ z.im) (hz' : 0.9999 ≤ z.re-2*z.im)
    (ha : a ∈ Ioc (0:ℝ) 1) (hM : 0 < M) (hΔ : Δ ≤ 0.34*(-w.im)) :
    Δ * M / levelProfile s ≤ (z / continuedSymbol a M w).im := by
  have hu := reciprocal_term (.inl rfl) hT hs hz hz'
  have hv := reciprocal_term (.inr rfl) hT hs hz hz'
  have hh : 0 ≤ 0.34*(-w.im)/levelProfile s :=
    div_nonneg (mul_nonneg (by norm_num) hT.1) (levelProfile_pos s).le
  have hd : M ≤ M/a := (le_div_iff₀ ha.1).mpr (mul_le_of_le_one_right hM.le ha.2)
  rw [continuedSymbol_div_im,complexMixture_mul_im]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΔ hM.le)
    (levelProfile_pos s).le)
  rw [mul_comm _ M,mul_div_assoc]
  apply mul_le_mul hd _ hh (div_pos hM ha.1).le
  rw [levelProfile,div_inv_eq_mul]
  linarith only [hu,hv]

/-- Reciprocal estimate for an early row at a small regularizing parameter. -/
theorem diagweight (p : Line (some k)) (hθ : θ ∈ Icc (0:ℝ) π) {ξ : Ambient d}
    (hx : signedCoord k ξ ∈ Icc (lowerEdge (axis k)) 2.4)
    (hz : 0 ≤ z.im) (hz' : 0.9999 ≤ z.re-2*z.im)
    (ha : a ∈ Ioc (0:ℝ) 1) (hM : 0 < M) :
    gap k θ * M / levelProfile (p.raw (cos θ) ξ) ≤
      (z / continuedSymbol a M (argument p θ ξ)).im := by
  have hh := height_mem p.hd k hθ
  apply reciprocal_weight _ _ hz hz' ha hM
  · rw [argument_im]
    linarith only [phase_gap p hθ hx.1]
  · rw [argument_im]
    exact phase_mem p hθ hx
  · rw [argument_re]
    exact add_le_add (p.lowered_le _ ⟨neg_one_le_cos θ,cos_le_one θ⟩ ξ)
      (pow_le_pow_left₀ hh.1 hh.2 2)

theorem diagweight_first (p : Line (some k)) (hj : (axis k).val < 50)
    (hθ : θ ∈ Icc (0:ℝ) π) {ξ : Ambient d}
    (hx : signedCoord k ξ ∈ Icc (lowerEdge (axis k)) 2.4)
    (hz : 0 ≤ z.im) (hz' : 0.9999 ≤ z.re-2*z.im)
    (ha : a ∈ Ioc (0:ℝ) 1) (hM : 0 < M) :
    ellipseGap θ * M / levelProfile (p.raw (cos θ) ξ) ≤
      (z / continuedSymbol a M (argument p θ ξ)).im := by
  have h := diagweight p hθ hx hz hz' ha hM
  norm_num [gap,widthRatio,shiftWidth,hj] at h
  exact h

end Early

end StrictPolya
end
end
