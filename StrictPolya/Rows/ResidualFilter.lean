/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.ResidualCommon
public import StrictPolya.Rows.ShortOperator
import Mathlib.Tactic

/-! # The squared residual for one active axis, including losses at the strips -/

/-! ## Pointwise angular estimates on and outside a transition square -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

variable {x y a b : ℝ}

theorem sine_cubic_tight (hx : |x| ≤ π) : |sin x - x*cos x| ≤ |x|^3/3 := by
  rw [sin_sinc,← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cos_le_sinc hx))]
  exact (mul_le_mul_of_nonneg_left (sinc_sub_cos_upper x) (abs_nonneg _)).trans_eq
    (by rw [pow_succ |x| 2,sq_abs]; ring)

theorem cosine_square_tight (hx : |x| ≤ π) (ha : a ∈ Icc (0:ℝ) 1) :
    |(cos x - 1) + x*a*sin x| ≤ |x|^2/2 := by
  have hp : 0 ≤ x*sin x := by
    rw [sin_sinc,← mul_assoc,← sq]
    exact mul_nonneg (sq_nonneg _) (sinc_nonneg hx)
  have h₀ : 0 ≤ x*a*sin x := by
    rw [mul_right_comm x]
    exact mul_nonneg hp ha.1
  have h₁ : x*a*sin x ≤ x*sin x := by
    rw [mul_right_comm x]
    exact mul_le_of_le_one_right hp ha.2
  rw [sq_abs]
  apply abs_le.mpr
  constructor
  · linarith only [h₀,one_sub_sq_div_two_le_cos (x := x)]
  · nlinarith only [h₁,sin_sq_add_cos_sq x,sq_nonneg (x-sin x),sq_nonneg (1-cos x)]

theorem ramp_sine_mono (h : x ≤ y) : sin (ramp x) ≤ sin (ramp y) :=
  sin_le_sin_of_le_of_le_pi_div_two (le_trans (by linarith only [pi_pos]) (ramp_bounds _).1)
    (ramp_bounds _).2 (ramp_mono h)

theorem outside_cosine_product (hs : ¬Zone.square.Hit x y) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) :
    |a*sin (ramp x)*cos (ramp y) - b*cos (ramp x)*sin (ramp y)| ≤ |turnRate*(x-y)| := by
  rw [abs_phase]
  apply le_trans _ (ramp_sine_bound x y)
  rcases lt_or_ge x 0 with hx|hx
  · rw [ramp_zero hx.le,sin_zero,cos_zero,zero_sub,sin_neg,mul_zero,zero_mul,mul_one,zero_sub,
      abs_neg,abs_neg,abs_mul,abs_of_nonneg hb.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hb.2
  rcases lt_or_ge (0.09:ℝ) x with hx'|hx'
  · rw [ramp_full hx'.le,sin_pi_div_two,cos_pi_div_two,sin_pi_div_two_sub,mul_one,mul_zero,
      zero_mul,sub_zero,abs_mul,abs_of_nonneg ha.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ha.2
  rcases lt_or_ge y 0 with hy|hy
  · rw [ramp_zero hy.le,sin_zero,cos_zero,mul_one,mul_zero,sub_zero,sub_zero,abs_mul,
      abs_of_nonneg ha.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ha.2
  have hy' : 0.09 < y := lt_of_not_ge (fun he => hs ⟨⟨hx,hx'⟩,hy,he⟩)
  rw [ramp_full hy'.le,sin_pi_div_two,cos_pi_div_two,← neg_sub (π/2),sin_neg,
    sin_pi_div_two_sub,mul_zero,mul_one,zero_sub,abs_neg,abs_neg,abs_mul,abs_of_nonneg hb.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hb.2

theorem outside_cosine_bound (hs : ¬Zone.square.Hit x y) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) :
    |cosineLaw x y a b| ≤ 1.5 * |turnRate*(x-y)|^2 := by
  unfold cosineLaw
  apply (abs_add_le _ _).trans
  have h₁ := ramp_cosine_bound x y
  rw [← abs_phase] at h₁
  rw [abs_mul]
  have h₂ := mul_le_mul_of_nonneg_left (outside_cosine_product hs ha hb)
    (abs_nonneg (turnRate*(x-y)))
  linarith only [h₁,h₂]

theorem outside_cosine_error (hs : ¬Zone.square.Hit x y) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hv : |x-y| ≤ 0.0165) :
    |cosineLaw x y a b - cosineLaw x y a b * triangleFilter shortRadius (x-y)^2| ≤
      2*turnRate*max 0 (|x-y|-shortRadius)*(1+1.5*turnRate*0.0165) := by
  let c := cosineLaw x y a b
  have ht := filtered_square_error (a := c/3) (by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith only [outside_cosine_bound hs ha hb]) hv
  have hp := turnRate_pos
  have hu : 3*(turnRate*0.0165) ≤ 1+1.5*turnRate*0.0165 := by linarith only [turnRate_lt]
  rw [show c - c*triangleFilter shortRadius (x-y)^2 =
      3*(c/3 - c/3*triangleFilter shortRadius (x-y)^2) by ring,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 3)]
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end StrictPolya.Rows
end
end

/-! ## Filter errors on the complete transition rectangles -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set

def firstError (q : ℝ) : ℝ :=
  2*turnRate*max 0 (q-shortRadius)*(1+(turnRate*0.0165)^2)

def laterError (q : ℝ) : ℝ :=
  2*turnRate*max 0 (q-shortRadius)*(1+1.5*turnRate*0.0165)

theorem firstError_nonneg (q : ℝ) : 0 ≤ firstError q := by
  have := turnRate_pos
  unfold firstError
  positivity

theorem laterError_nonneg (q : ℝ) : 0 ≤ laterError q := by
  have := turnRate_pos
  unfold laterError
  positivity

variable {d : ℕ} {k : Fin d} {ξ η : Ambient d} {x y a b : ℝ} {z : Zone}

theorem linear_first_error (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hv : |x-y| ≤ 0.0165) :
    |sineLaw x y a b - sineLaw x y a b * triangleFilter shortRadius (x-y)| ≤ firstError |x-y| := by
  apply (filtered_linear_error (a := sineLaw x y a b)
    (by rw [abs_phase]; exact sineLaw_bound _ _ ha hb) hv).trans
  have := turnRate_pos
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _))

theorem square_first_error (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hz : Zone.square.Hit x y) (hv : |x-y| ≤ 0.0165) :
    |sineLaw x y a b - ((sin (turnRate*(x-y)) - turnRate*(x-y)*cos (turnRate*(x-y))) *
      triangleFilter shortRadius (x-y)^3 + turnRate*(x-y) *
      ((1-a)*cos (ramp x)*cos (ramp y)+(1-b)*sin (ramp x)*sin (ramp y)) *
        triangleFilter shortRadius (x-y))| ≤ firstError |x-y| := by
  let p := turnRate*(x-y)
  let t := triangleFilter shortRadius (x-y)
  let c := sin p - p*cos p
  let e := (1-a)*cos (ramp x)*cos (ramp y)+(1-b)*sin (ramp x)*sin (ramp y)
  have he : sineLaw x y a b = c + p*e := by
    unfold c p e
    rw [sineLaw,← phase_eq x y hz.1 hz.2,cos_sub]
    ring
  have he' : e ∈ Icc (0:ℝ) 1 := sine_weights x y
    ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩ ⟨sub_nonneg.mpr hb.2,sub_le_self _ hb.1⟩
  have h₁ := filtered_cubic_error (sine_cubic_tight
    (hz.phase.trans (by linarith only [pi_pos]))) hv
  have h₂ := filtered_linear_error (a := p*e) (by
    rw [abs_mul,abs_of_nonneg he'.1]
    exact mul_le_of_le_one_right (abs_nonneg _) he'.2) hv
  rw [he]
  change |c+p*e-(c*t^3 + p*e*t)| ≤ _
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold firstError; ring))

theorem Zone.sinePart_error (both : Bool)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hg : both = true → a = gate k ξ ∧ b = gate k η)
    (h : GateClose k ξ η) (hz : z.Hit x y) (hv : |x-y| ≤ 0.0165) :
    |sineLaw x y a b - z.sinePart both k x y a b ξ η| ≤ firstError |x-y| := by
  cases both with
  | false => exact linear_first_error ha hb hv
  | true =>
    obtain ⟨rfl,rfl⟩ := hg rfl
    cases z with
    | square =>
      simp only [sinePart,ite_true,h.failure,h.symm.failure]
      exact square_first_error ha hb hz hv
    | lowLong =>
      simp only [sinePart,ite_true,longSine_low h hz]
      exact linear_first_error ha hb hv
    | highLong =>
      simp only [sinePart,ite_true,longSine_high h hz]
      exact linear_first_error ha hb hv
    | _ => exact linear_first_error ha hb hv

theorem square_later_error {c r : ℝ} (hc : |c| ≤ |turnRate*(x-y)|^2/2) (hr : |r| ≤ 1)
    (hv : |x-y| ≤ 0.0165) :
    |c+turnRate*(x-y)*r - (c*triangleFilter shortRadius (x-y)^2 +
      turnRate*(x-y)*r*triangleFilter shortRadius (x-y))| ≤ laterError |x-y| := by
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  have h₁ := filtered_square_error hc hv
  have h₂ := filtered_linear_error (a := turnRate*(x-y)*r) (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hr) hv
  apply (add_le_add h₁ h₂).trans
  rw [← mul_add_one,laterError]
  have := turnRate_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [turnRate_pos]

theorem Zone.cosinePart_error (both : Bool)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hg : both = true → a = gate k ξ ∧ b = gate k η)
    (h : GateClose k ξ η) (hz : z.Hit x y) (hv : |x-y| ≤ 0.0165) :
    |cosineLaw x y a b - z.cosinePart both k x y a b ξ η| ≤ laterError |x-y| := by
  by_cases hs : z = square
  · subst z
    cases both with
    | false =>
      exact square_later_error (by rw [abs_phase]; exact ramp_cosine_bound x y)
        (cosine_weights x y ha hb) hv
    | true =>
      obtain ⟨rfl,rfl⟩ := hg rfl
      simp only [cosinePart,ite_true]
      let p := turnRate*(x-y)
      have he : cosineLaw x y (gate k ξ) (gate k η) =
          ((cos p - 1) + p*gate k ξ*sin p) + p*(mismatch k ξ η*cos (ramp x)*sin (ramp y)) := by
        unfold p
        rw [h.mismatch_eq,cosineLaw,← phase_eq x y hz.1 hz.2,sin_sub]
        ring
      rw [he,mul_assoc (turnRate*(x-y)) (mismatch k ξ η),
        mul_assoc (turnRate*(x-y)) (mismatch k ξ η * _)]
      exact square_later_error (cosine_square_tight (hz.phase.trans
        (by linarith only [pi_pos])) ha) (cosine_square_remainder x y (mismatch_bound k ξ η)) hv
  · have hn : ¬square.Hit x y := fun h' => hs (hz.unique h')
    have he := outside_cosine_error hn ha hb hv
    cases z <;> first | exact he | contradiction

end StrictPolya.Rows
end
end

/-! ## The three exceptional strips at each end of a transition -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set

/-- Pairs which can contribute before or after imposing the rectangular cutoffs. -/
def InScope (x y : ℝ) : Prop :=
  ((0 ≤ x ∨ 0 ≤ y) ∧ (x ≤ 0.09 ∨ y ≤ 0.09)) ∨
    (-0.000001 ≤ x ∧ x < 0 ∧ y < 0) ∨ (0.09 < x ∧ 0.09 < y ∧ y ≤ 0.090001)

variable {x y m q : ℝ} {j : ℕ} {u : Bool}

theorem Zone.Hit.inScope {z : Zone} (hz : z.Hit x y) : InScope x y := by
  cases z
  · exact .inl ⟨.inl hz.1.1,.inl hz.1.2⟩
  · exact .inl ⟨.inl hz.1.1,.inl (hz.1.2.trans (by norm_num))⟩
  · exact .inl ⟨.inl (le_trans (by norm_num : (0:ℝ) ≤ 0.09) hz.1.1.le),.inr hz.2.2⟩
  · exact .inl ⟨.inr hz.2.1,.inr (hz.2.2.trans (by norm_num))⟩
  · exact .inl ⟨.inr (le_trans (by norm_num : (0:ℝ) ≤ 0.09) hz.2.1.le),.inl hz.1.2⟩
  · exact .inr (.inl ⟨hz.1.1,hz.1.2,hz.2.2⟩)
  · exact .inr (.inr ⟨hz.1.1,hz.2⟩)

theorem outside_scope (h : ¬ InScope x y) (a b : ℝ)
    (hx : a ≠ 0 → -0.000001 ≤ x) (hy : b ≠ 0 → y ≤ 0.090001) :
    sineLaw x y a b = 0 ∧ cosineLaw x y a b = 0 := by
  have he : (x < 0 ∧ y < 0 ∧ a = 0) ∨ (0.09 < x ∧ 0.09 < y ∧ b = 0) := by
    unfold InScope at h
    grind
  rcases he with ⟨h₁,h₂,rfl⟩ | ⟨h₁,h₂,rfl⟩
  · simp [sineLaw,cosineLaw,ramp_zero h₁.le,ramp_zero h₂.le]
  · simp [sineLaw,cosineLaw,ramp_full h₁.le,ramp_full h₂.le]

theorem outside_scope_cosine (h : ¬ InScope x y) (a b : ℝ) : cosineLaw x y a b = 0 := by
  have he : (x < 0 ∧ y < 0) ∨ (0.09 < x ∧ 0.09 < y) := by unfold InScope at h; grind
  rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp [cosineLaw,ramp_zero h₁.le,ramp_zero h₂.le]
  · simp [cosineLaw,ramp_full h₁.le,ramp_full h₂.le]

theorem rampStart_lower (j : ℕ) (u : Bool) : 0.58 ≤ rampStart j u := by
  cases u
  · simp only [rampStart,Bool.false_eq_true,ite_false]
    linarith only [(lowerEdge_bounds j).1]
  · norm_num [rampStart]

theorem InScope.mid_range (h : InScope x y) (hv : |x-y| ≤ 0.0165) :
    (x+y)/2 ∈ Icc (-shortRadius) (0.09+shortRadius) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  unfold shortRadius
  rcases h with ⟨h|h,h'|h'⟩ | ⟨h,h',h''⟩ | ⟨h,h',h''⟩ <;>
    constructor <;> linarith

theorem InScope.active (h : InScope x y) (hv : |x-y| ≤ 0.0165)
    (hm : |m| = rampStart j u + (x+y)/2) : activeMid j m := by
  have ht := h.mid_range hv
  exact ⟨u,by linarith only [hm,ht.1],by linarith only [hm,ht.2]⟩

def NearStrip (j : ℕ) (u : Bool) (m q : ℝ) : Prop :=
  ∃ (endHigh : Bool) (b : Fin 3), |m| ∈ Icc (stripStart j u endHigh b q)
    (stripStart j u endHigh b q + max 0 (q-0.01475))

theorem crossing_strip (t : Bool) (h₁ : (if t then (0.09:ℝ) else 0) ≤ x)
    (h₂ : y ≤ (if t then (0.09:ℝ) else 0))
    (h₃ : 0.01475 < x - (if t then (0.09:ℝ) else 0) ∨
      0.01475 < (if t then (0.09:ℝ) else 0) - y)
    (hm : |m| = rampStart j u + (x+y)/2) : NearStrip j u m |x-y| := by
  have hv := h₂.trans h₁
  rw [abs_of_nonneg (sub_nonneg.mpr hv)]
  have hz := le_max_right 0 (x-y-0.01475)
  rcases h₃ with h|h
  · refine ⟨t,1,?_⟩
    simp only [stripStart,show (1:Fin 3) ≠ 0 by decide,ite_false,ite_true,mem_Icc]
    constructor <;> linarith only [hm,h,h₂,hz]
  · refine ⟨t,0,?_⟩
    simp only [stripStart,ite_true,mem_Icc]
    constructor <;> linarith only [hm,h,h₁,hz]

theorem omitted_strips (h : InScope x y) (hv : |x-y| ≤ 0.0165)
    (hm : |m| = rampStart j u + (x+y)/2) (hn : ¬∃ z : Zone, z.Hit x y) :
    omittedMid j m |x-y| := by
  refine ⟨h.active hv hm,u,?_⟩
  change NearStrip j u m |x-y|
  have hc (z : Zone) : ¬z.Hit x y := fun ht => hn ⟨z,ht⟩
  have hm' : |m| = rampStart j u + (y+x)/2 := by rw [add_comm y]; exact hm
  rcases h with h|h|h
  · have h₀ := hc .square
    simp only [Zone.Hit,Zone.left,Zone.right,mem_Icc] at h₀
    rcases lt_or_ge y 0 with hy|hy
    · have hx : 0 ≤ x := h.1.resolve_right hy.not_ge
      apply crossing_strip false hx hy.le _ hm
      have he := hc .lowLong
      simp only [Zone.Hit,Zone.left,Zone.right,mem_Icc,mem_Ico] at he
      simp only [Bool.false_eq_true,ite_false]
      by_contra! hf
      exact he ⟨⟨hx,by linarith only [hf.1]⟩,by linarith only [hf.2],hy⟩
    rcases lt_or_ge x 0 with hx|hx
    · rw [abs_sub_comm]
      apply crossing_strip false hy hx.le _ hm'
      have he := hc .lowShort
      simp only [Zone.Hit,Zone.left,Zone.right,mem_Icc,mem_Ico] at he
      simp only [Bool.false_eq_true,ite_false]
      by_contra! hf
      exact he ⟨⟨by linarith only [hf.2],hx⟩,hy,by linarith only [hf.1]⟩
    rcases lt_or_ge (0.09:ℝ) x with hx'|hx'
    · have hy' := h.2.resolve_left hx'.not_ge
      apply crossing_strip true hx'.le hy' _ hm
      have he := hc .highLong
      simp only [Zone.Hit,Zone.left,Zone.right,mem_Icc,mem_Ioc] at he
      simp only [ite_true]
      by_contra! hf
      exact he ⟨⟨hx',by linarith only [hf.1]⟩,by linarith only [hf.2],hy'⟩
    have hy' : 0.09 < y := lt_of_not_ge (fun he => h₀ ⟨⟨hx,hx'⟩,hy,he⟩)
    rw [abs_sub_comm]
    apply crossing_strip true hy'.le hx' _ hm'
    have he := hc .highShort
    simp only [Zone.Hit,Zone.left,Zone.right,mem_Icc,mem_Ioc] at he
    simp only [ite_true]
    by_contra! hf
    exact he ⟨⟨by linarith only [hf.2],hx'⟩,hy',by linarith only [hf.1]⟩
  · have hy : y < -0.014751 := lt_of_not_ge (fun he => hc .flatLow ⟨⟨h.1,h.2.1⟩,he,h.2.2⟩)
    rw [abs_of_nonneg (by linarith only [hy,h.1] : 0 ≤ x-y)]
    refine ⟨false,2,?_⟩
    norm_num [stripStart]
    constructor <;> linarith only [hy,h.1,hm,le_max_right 0 (x-y-0.01475)]
  · have hx : 0.104751 < x := lt_of_not_ge (fun he => hc .flatHigh ⟨⟨h.1,he⟩,h.2⟩)
    rw [abs_of_nonneg (by linarith only [hx,h.2.2] : 0 ≤ x-y)]
    refine ⟨true,2,?_⟩
    norm_num [stripStart]
    constructor <;> linarith only [hx,h.2.2,hm,le_max_right 0 (x-y-0.01475)]

end StrictPolya.Rows
end
end

/-! ## Separate squared allowances for filtered and omitted interactions -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {j : ℕ} {m q x y : ℝ} {u : Bool}

def firstAllowance (j : ℕ) (m q : ℝ) : ℝ :=
  firstError q ^ 2 * (if activeMid j m then 1 else 0) +
    (turnRate*0.0165)^2 * (if omittedMid j m q then 1 else 0)

def laterAllowance (j : ℕ) (m q : ℝ) : ℝ :=
  laterError q ^ 2 * (if activeMid j m then 1 else 0) +
    (1.5*(turnRate*0.0165)^2)^2 * (if omittedMid j m q then 1 else 0)

theorem firstAllowance_nonneg (j : ℕ) (m q : ℝ) : 0 ≤ firstAllowance j m q := by
  unfold firstAllowance
  split_ifs <;> positivity

theorem laterAllowance_nonneg (j : ℕ) (m q : ℝ) : 0 ≤ laterAllowance j m q := by
  unfold laterAllowance
  split_ifs <;> positivity

theorem filter_allowance (q : ℝ) :
    2*(firstError q)^2 + (laterError q)^2 ≤ 18*turnRate^2*(max 0 (q-shortRadius))^2 := by
  have hh : 8*(1+(turnRate*0.0165)^2)^2 + 4*(1+1.5*turnRate*0.0165)^2 ≤ 18 := by
    have h := turnRate_lt.le
    have hp := turnRate_pos
    apply le_trans (b := 8*(1+((17.454:ℝ)*0.0165)^2)^2 + 4*(1+1.5*17.454*0.0165)^2)
    · gcongr
    · norm_num
  unfold firstError laterError
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sq_nonneg turnRate)) (sq_nonneg (max 0 (q-shortRadius))))
  ring

theorem strip_allowance :
    2*(turnRate*0.0165)^2 + (1.5*(turnRate*0.0165)^2)^2 ≤ 2.2*(turnRate*0.0165)^2 := by
  have hh : 2+2.25*(turnRate*0.0165)^2 ≤ 2.2 := by
    have h := turnRate_lt.le
    have hp := turnRate_pos
    apply le_trans (b := 2+2.25*((17.454:ℝ)*0.0165)^2)
    · gcongr
    · norm_num
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hh (sq_nonneg (turnRate*0.0165)))

theorem local_allowance (j : ℕ) (m q : ℝ) :
    2*firstAllowance j m q + laterAllowance j m q ≤ localError j m q := by
  unfold firstAllowance laterAllowance localError
  rw [mul_add,add_add_add_comm,← mul_assoc,← mul_assoc,← add_mul,← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (filter_allowance q) (by split <;> norm_num))
    (mul_le_mul_of_nonneg_right strip_allowance (by split <;> norm_num))

theorem InScope.mid_eq (h : InScope x y) (hv : |x-y| ≤ 0.0165)
    (hm : |m| = |rampStart j u + (x+y)/2|) :
    |m| = rampStart j u + (x+y)/2 := by
  rw [hm,abs_of_nonneg]
  have h₁ := (h.mid_range hv).1
  unfold shortRadius at h₁
  linarith only [h₁,rampStart_lower j u]

theorem firstAllowance_active (h : activeMid j m) (q : ℝ) :
    firstError q ^ 2 ≤ firstAllowance j m q := by
  rw [firstAllowance,ite_eq_left h,mul_one]
  exact le_add_of_nonneg_right (by split <;> positivity)

theorem firstAllowance_omitted (h : omittedMid j m q) :
    (turnRate*0.0165)^2 ≤ firstAllowance j m q := by
  rw [firstAllowance,ite_eq_left h,mul_one]
  exact le_add_of_nonneg_left (by split <;> positivity)

theorem laterAllowance_active (h : activeMid j m) (q : ℝ) :
    laterError q ^ 2 ≤ laterAllowance j m q := by
  rw [laterAllowance,ite_eq_left h,mul_one]
  exact le_add_of_nonneg_right (by split <;> positivity)

theorem laterAllowance_omitted (h : omittedMid j m q) :
    (1.5*(turnRate*0.0165)^2)^2 ≤ laterAllowance j m q := by
  rw [laterAllowance,ite_eq_left h,mul_one]
  exact le_add_of_nonneg_left (by split <;> positivity)

open Set

variable {d : ℕ} {k : Fin d} {ξ η : Ambient d} {a b : ℝ}

theorem filteredSine_error (both : Bool) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hg : both = true → a = gate k ξ ∧ b = gate k η)
    (h : GateClose k ξ η) (hv : |x-y| ≤ 0.0165)
    (hx : a ≠ 0 → -0.000001 ≤ x) (hy : b ≠ 0 → y ≤ 0.090001)
    (hm : |m| = |rampStart j u + (x+y)/2|) :
    (sineLaw x y a b - filteredSine both k x y a b ξ η)^2 ≤ firstAllowance j m |x-y| := by
  unfold filteredSine
  by_cases hz : ∃ z : Zone, z.Hit x y
  · obtain ⟨z,hz⟩ := hz
    have he := hz.inScope.active hv (hz.inScope.mid_eq hv hm)
    rw [Zone.collect_at hz]
    exact (sq_le_sq.mpr ((Zone.sinePart_error both ha hb hg h hz hv).trans
      (le_abs_self _))).trans (firstAllowance_active he _)
  rw [Zone.collect_zero hz,sub_zero]
  by_cases he : InScope x y
  · have ho := omitted_strips he hv (he.mid_eq hv hm) hz
    exact (sq_le_sq.mpr (((sineLaw_bound x y ha hb).trans
      (mul_le_mul_of_nonneg_left hv turnRate_pos.le)).trans (le_abs_self _))).trans
      (firstAllowance_omitted ho)
  · rw [(outside_scope he a b hx hy).1,zero_pow (by norm_num : 2 ≠ 0)]
    exact firstAllowance_nonneg _ _ _

theorem filteredCosine_error (both : Bool) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hg : both = true → a = gate k ξ ∧ b = gate k η)
    (h : GateClose k ξ η) (hv : |x-y| ≤ 0.0165)
    (hm : |m| = |rampStart j u + (x+y)/2|) :
    (cosineLaw x y a b - filteredCosine both k x y a b ξ η)^2 ≤ laterAllowance j m |x-y| := by
  unfold filteredCosine
  by_cases hz : ∃ z : Zone, z.Hit x y
  · obtain ⟨z,hz⟩ := hz
    have he := hz.inScope.active hv (hz.inScope.mid_eq hv hm)
    rw [Zone.collect_at hz]
    exact (sq_le_sq.mpr ((Zone.cosinePart_error both ha hb hg h hz hv).trans
      (le_abs_self _))).trans (laterAllowance_active he _)
  rw [Zone.collect_zero hz,sub_zero]
  by_cases he : InScope x y
  · have ho := omitted_strips he hv (he.mid_eq hv hm) hz
    apply le_trans _ (laterAllowance_omitted ho)
    apply sq_le_sq.mpr
    apply le_trans _ (le_abs_self _)
    apply (outside_cosine_bound (fun h' => hz ⟨.square,h'⟩) ha hb).trans
    rw [abs_phase]
    have := turnRate_pos
    gcongr
  · rw [outside_scope_cosine he a b,zero_pow (by norm_num : 2 ≠ 0)]
    exact laterAllowance_nonneg _ _ _

end StrictPolya.Rows
end
end

/-! ## Exact errors per varying signed step -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} {i j l : Fin (4*d)} {ξ η : Ambient d}

theorem midpoint_relation (j : Fin (4*d)) (ξ η : Ambient d) (a : ℝ) :
    |(ξ (axis j) + η (axis j))/2| =
      |a + ((signedCoord j ξ - a) + (signedCoord j η - a))/2| := by
  rw [signedCoord,signedCoord,show a + (sign j * ξ (axis j) - a +
    (sign j * η (axis j) - a))/2 = sign j * ((ξ (axis j)+η (axis j))/2) by ring,
    abs_mul,show |sign j| = 1 by unfold sign; split <;> norm_num,one_mul]

theorem shortSine_error (hd : 100000000 ≤ d) (hil : i < l) (hl : firstList l = true)
    (hx : ξ ∈ support (some i)) (hy : η ∈ support (some l)) (h : Near l ξ η) :
    (sineEntry i l ξ η - shortSine i l ξ η)^2 ≤
      firstAllowance (axis i).val ((ξ (axis i)+η (axis i))/2) |ξ (axis i)-η (axis i)| := by
  have hg := h.gateClose hl hil.le
  have hv := (h.narrow hl).coord hil.le
  unfold shortSine
  rcases (h.narrow hl).split hil hy with ⟨hx',hy'⟩|⟨hx',hy'⟩
  · unfold missEdge at hy'
    rw [sine_low hd hil hx hy hx' (by linarith only [hy',(lowerEdge_bounds (axis i)).2])]
    have hz : filteredSine false (axis i) (signedCoord i ξ-2.309999)
        (signedCoord i η-2.309999) 0 0 ξ η = 0 := Zone.collect_zero (missing_high hx') _
    rw [hz,sub_zero]
    have he := filteredSine_error (u := false) (decide (l.val < 100))
      (headGate_bounds i i ξ) (headGate_bounds i l η) (by
        intro he
        have ha := of_decide_eq_true he
        simp only [headGate,ite_eq_left ha,ite_eq_left (show i.val < 100 from Nat.lt_trans hil ha),
          and_self]) hg (x := signedCoord i ξ-lowStart i) (y := signedCoord i η-lowStart i)
      (by rwa [sub_sub_sub_cancel_right]) (by
        intro _
        unfold lowStart
        linarith only [(support_signedCoord i ξ hx).1]) (by
        intro _
        unfold lowStart
        linarith only [hy']) (j := (axis i).val) (midpoint_relation i ξ η (lowStart i))
    rwa [sub_sub_sub_cancel_right,signedCoord_dist] at he
  · rw [sine_high (firstList_mono hl hil.le) hx' (by linarith only [hy'])]
    have hz : filteredSine (decide (l.val < 100)) (axis i) (signedCoord i ξ-lowStart i)
        (signedCoord i η-lowStart i) (headGate i i ξ) (headGate i l η) ξ η = 0 :=
      Zone.collect_zero (missing_low hx') _
    rw [hz,zero_sub,neg_sub_neg,← neg_sub (sineLaw _ _ _ _),neg_sq]
    have he := filteredSine_error (u := true) false (a := 0) (b := 0) (by simp)
      (by simp) (by simp) hg (x := signedCoord i ξ-2.309999) (y := signedCoord i η-2.309999)
      (by rwa [sub_sub_sub_cancel_right]) (by simp) (by simp) (j := (axis i).val)
      (midpoint_relation i ξ η 2.309999)
    rwa [sub_sub_sub_cancel_right,signedCoord_dist] at he

theorem shortCosine_error (hd : 100000000 ≤ d) (hji : j < i)
    (hil : i < l) (hl : firstList l = true)
    (hx : ξ ∈ support (some i)) (hy : η ∈ support (some l)) (h : Near l ξ η) :
    (cosineEntry j i l ξ η - shortCosine j i l ξ η)^2 ≤
      laterAllowance (axis j).val ((ξ (axis j)+η (axis j))/2) |ξ (axis j)-η (axis j)| := by
  have hg := h.gateClose hl (hji.trans hil).le
  have hv := (h.narrow hl).coord (hji.trans hil).le
  unfold shortCosine
  rcases (h.narrow hl).split (hji.trans hil) hy with ⟨hx',hy'⟩|⟨hx',hy'⟩
  · unfold missEdge at hy'
    rw [cosine_low hd hji hil hx hy hx' (by linarith only [hy',(lowerEdge_bounds (axis j)).2])]
    have hz : filteredCosine false (axis j) (signedCoord j ξ-2.309999)
        (signedCoord j η-2.309999) 0 0 ξ η = 0 := Zone.collect_zero (missing_high hx') _
    rw [hz,add_zero]
    have he := filteredCosine_error (u := false) (decide (l.val < 100))
      (headGate_bounds j i ξ) (headGate_bounds j l η) (by
        intro he
        have ha := of_decide_eq_true he
        simp only [headGate,ite_eq_left ha,ite_eq_left (show i.val < 100 from Nat.lt_trans hil ha),
          and_self]) hg (x := signedCoord j ξ-lowStart j) (y := signedCoord j η-lowStart j)
      (by rwa [sub_sub_sub_cancel_right]) (j := (axis j).val) (midpoint_relation j ξ η (lowStart j))
    rwa [sub_sub_sub_cancel_right,signedCoord_dist] at he
  · rw [cosine_high (firstList_mono hl (hji.trans hil).le) hx' (by linarith only [hy'])]
    have hz : filteredCosine (decide (l.val < 100)) (axis j) (signedCoord j ξ-lowStart j)
        (signedCoord j η-lowStart j) (headGate j i ξ) (headGate j l η) ξ η = 0 :=
      Zone.collect_zero (missing_low hx') _
    rw [hz,zero_add]
    have he := filteredCosine_error (u := true) false (a := 0) (b := 0) (by simp)
      (by simp) (by simp) hg (x := signedCoord j ξ-2.309999) (y := signedCoord j η-2.309999)
      (by rwa [sub_sub_sub_cancel_right]) (j := (axis j).val) (midpoint_relation j ξ η 2.309999)
    rwa [sub_sub_sub_cancel_right,signedCoord_dist] at he

theorem dead_cosine (hd : 100000000 ≤ d) (hji : j < i) (hil : i < l)
    (hx : ξ ∈ support (some i)) (hy : η ∈ support (some l))
    (hx' : signedCoord j ξ ≤ 0.05) (hy' : signedCoord j η ≤ 0.05) :
    cosineEntry j i l ξ η - shortCosine j i l ξ η = 0 := by
  have ht : ¬ TransitionHit j ξ η := fun h => by linarith only [hx',h.positive.1]
  have hlow : 0.05 ≤ lowStart j := by
    unfold lowStart
    linarith only [(lowerEdge_bounds (axis j)).1]
  rw [shortCosine_vanish ht,sub_zero,cosine_low hd hji hil hx hy
    (hx'.trans (by norm_num)) (hy'.trans (by norm_num)),cosineLaw,
    ramp_zero (sub_nonpos.mpr (hx'.trans hlow)),
    ramp_zero (sub_nonpos.mpr (hy'.trans hlow))]
  simp

end StrictPolya.Rows
end
end

/-! ## One exceptional axis and its contributing orientation -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} {k : Fin d} {j i l : Fin (4*d)} {ξ η : Ambient d}

structure SingleAxis (k : Fin d) (ξ η : Ambient d) : Prop where
  close : |ξ k - η k| ≤ 0.0165
  small : ∀ a : Fin d, a.val < 1500 → a ≠ k → |ξ a - η a| ≤ shortRadius

theorem SingleAxis.symm (h : SingleAxis k ξ η) : SingleAxis k η ξ :=
  ⟨by rw [abs_sub_comm]; exact h.close,
    fun a ha he => by rw [abs_sub_comm]; exact h.small a ha he⟩

theorem SingleAxis.near (h : SingleAxis k ξ η) (hd : 100000000 ≤ d)
    (hl : head (some l)) : Near l ξ η := by
  intro a ha
  by_cases he : a = k
  · exact he.symm ▸ h.close
  · exact (h.small a (Nat.lt_of_le_of_lt ha (head_axis hd hl)) he).trans
      (by norm_num [shortRadius])

structure ChosenStep (k : Fin d) (j : Fin (4*d)) (ξ η : Ambient d) : Prop where
  first : firstList j = true
  axis_eq : axis j = k
  positive : 0 ≤ signedCoord j ξ + signedCoord j η

theorem ChosenStep.symm (h : ChosenStep k j ξ η) : ChosenStep k j η ξ :=
  ⟨h.first,h.axis_eq,by rw [add_comm]; exact h.positive⟩

theorem chosenStep_exists (k : Fin d) (ξ η : Ambient d) :
    ∃ j, ChosenStep k j ξ η := by
  let j := matchingStep k (ξ+η) false
  refine ⟨j,matchingStep_first _ _ _,matchingStep_axis _ _ _,?_⟩
  have h : 0 ≤ signedCoord j (ξ+η) :=
    (abs_nonneg _).trans_eq (matchingStep_coord k (ξ+η) false).symm
  simpa only [signedCoord,PiLp.add_apply,mul_add] using h

theorem ChosenStep.other (h : ChosenStep k j ξ η) (hv : SingleAxis k ξ η)
    (hi : firstList i = true) (hne : i ≠ j) (ha : axis i = k) :
    signedCoord i ξ ≤ 0.05 ∧ signedCoord i η ≤ 0.05 := by
  have ht : signedCoord i ξ + signedCoord i η ≤ 0 := by
    have hp := h.positive
    rcases lt_or_gt_of_ne hne with h'|h'
    · rw [opposite_axis_coord h.first h' (ha.trans h.axis_eq.symm),
        opposite_axis_coord h.first h' (ha.trans h.axis_eq.symm)]
      linarith only [hp]
    · rw [opposite_axis_coord hi h' (h.axis_eq.trans ha.symm),
        opposite_axis_coord hi h' (h.axis_eq.trans ha.symm)] at hp
      linarith only [hp]
  have hc : |signedCoord i ξ - signedCoord i η| ≤ 0.0165 := by
    rw [signedCoord_dist,ha]
    exact hv.close
  constructor <;> linarith only [ht,abs_le.mp hc]

variable (hd : 100000000 ≤ d) (hv : SingleAxis k ξ η) (hj : ChosenStep k j ξ η)
  (hil : i < l) (hx : ξ ∈ fullHeadSupport (some i)) (hy : η ∈ fullHeadSupport (some l))

include hd hv hj hil hx hy in
theorem single_sine_zero (hne : i ≠ j) :
    sineEntry i l ξ η - shortSine i l ξ η = 0 := by
  have hn : axis i ≠ k := fun ha => by
    have h := (hj.other hv (head_first hd hx.2) hne ha).1
    linarith only [h,(lowerEdge_bounds (axis i)).1,(support_signedCoord i ξ hx.1).1]
  rw [shortSine_eq hd hil (head_first hd hy.2) hx.1 hy.1 (hv.near hd hy.2)
    (by rw [signedCoord_dist]; exact hv.small _ (head_axis hd hx.2) hn),sub_self]

include hd hv hj hil hx hy in
theorem single_cosine_zero {a : Fin (4*d)} (hai : a < i) (hne : a ≠ j) :
    cosineEntry a i l ξ η - shortCosine a i l ξ η = 0 := by
  have ha : head (some a) := Nat.lt_trans hai hx.2
  by_cases he : axis a = k
  · have h := hj.other hv (head_first hd ha) hne he
    exact dead_cosine hd hai hil hx.1 hy.1 h.1 h.2
  rw [shortCosine_eq hd hai hil (head_first hd hy.2) hx.1 hy.1 (hv.near hd hy.2)
    (by rw [signedCoord_dist]; exact hv.small _ (head_axis hd ha) he),sub_self]

include hd hil hx hy in
theorem residualAux_near (h : Near l ξ η) :
    residualAux hd ξ η (i,l) =
      (sineEntry i l ξ η - shortSine i l ξ η)*channel i l η +
        ∑ a with a < i ∧ axis a < axis i,
          (cosineEntry a i l ξ η - shortCosine a i l ξ η)*(channel a i ξ * channel a l η) := by
  have hl := head_first hd hy.2
  have hn := h.narrow hl
  have ho := narrow_outputs hn hil hl hx.1 hy.1
  have he : (∑ a with a < i, cosineEntry a i l ξ η * (channel a i ξ * channel a l η)) =
      ∑ a with a < i ∧ axis a < axis i,
        cosineEntry a i l ξ η * (channel a i ξ * channel a l η) := by
    rw [Finset.sum_filter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hai : a < i
    · rcases (axis_first_mono (head_first hd hx.2) hai.le).lt_or_eq with ha|ha
      · rw [ite_eq_left hai,ite_eq_left ⟨hai,ha⟩]
      · rw [ite_eq_left hai,ite_eq_right (fun ht => ht.2.ne ha),
          cosineEntry_opposite hd hai hil hl ha hx.1 hy.1 hn,zero_mul]
    · simp [hai]
  have hp : (i,l) ∈ livePairs ξ η Finset.univ :=
    mem_livePairs.mpr ⟨Finset.mem_univ _,hx,hy,hil.ne⟩
  rw [residualAux_eval hd hp]
  simp only [ite_eq_left hil,shortOrdered,ite_eq_left ho,correctedCoefficient_ordered hd hil hn,
    sineChannel_eq hil hl hn,he,sub_mul,Finset.sum_sub_distrib]
  have hc (a : Fin (4*d)) (ha : a < i) := cosineChannel_eq ha hil hl hn
  rw [add_sub_add_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro a ha
  rw [hc a (Finset.mem_filter.mp ha).2.1]

end StrictPolya.Rows
end
end

/-! ## Residual Filter -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} {k : Fin d} {j i l : Fin (4*d)} {ξ η : Ambient d}

theorem residual_one_step (hd : 100000000 ≤ d) (hv : SingleAxis k ξ η)
    (hj : ChosenStep k j ξ η) (hil : i < l)
    (hx : ξ ∈ fullHeadSupport (some i)) (hy : η ∈ fullHeadSupport (some l)) :
    residualAux hd ξ η (i,l) =
      (if i = j then (sineEntry i l ξ η - shortSine i l ξ η)*channel i l η else 0) +
      (if j < i ∧ axis j < axis i then
        (cosineEntry j i l ξ η - shortCosine j i l ξ η)*(channel j i ξ * channel j l η)
        else 0) := by
  rw [residualAux_near hd hil hx hy (hv.near hd hy.2)]
  congr 1
  · split
    · rfl
    · rw [single_sine_zero hd hv hj hil hx hy ‹_›,zero_mul]
  · rw [Finset.sum_filter,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    intro a _ ha
    split
    · rename_i h
      rw [single_cosine_zero hd hv hj hil hx hy h.1 ha,zero_mul]
    · rfl

theorem residual_one_step_sq (hd : 100000000 ≤ d) (hv : SingleAxis k ξ η)
    (hj : ChosenStep k j ξ η) (hil : i < l)
    (hx : ξ ∈ fullHeadSupport (some i)) (hy : η ∈ fullHeadSupport (some l)) :
    (residualAux hd ξ η (i,l))^2 ≤
      (if i = j then firstAllowance k.val ((ξ k+η k)/2) |ξ k-η k| else 0) * (channel i l η)^2 +
        laterAllowance k.val ((ξ k+η k)/2) |ξ k-η k| * (channel j i ξ * channel j l η)^2 := by
  rw [residual_one_step hd hv hj hil hx hy]
  have hm := mul_nonneg (laterAllowance_nonneg k.val ((ξ k+η k)/2) |ξ k-η k|)
    (sq_nonneg (channel j i ξ * channel j l η))
  by_cases he : i = j
  · have hn : ¬(j < i ∧ axis j < axis i) := fun h => h.1.ne he.symm
    rw [ite_eq_left he,ite_eq_left he,ite_eq_right hn,add_zero,mul_pow]
    apply le_trans _ (le_add_of_nonneg_right hm)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hs := shortSine_error hd hil (head_first hd hy.2) hx.1 hy.1 (hv.near hd hy.2)
    rwa [show axis i = k by rw [he,hj.axis_eq]] at hs
  rw [ite_eq_right he,ite_eq_right he,zero_mul,zero_add,zero_add]
  split
  · rename_i h
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hc := shortCosine_error hd h.1 hil (head_first hd hy.2) hx.1 hy.1 (hv.near hd hy.2)
    rwa [hj.axis_eq] at hc
  · simpa using hm

theorem residual_filter (hd : 100000000 ≤ d) (ξ η : Ambient d) (k : Fin d)
    (_hk : k.val < 1500) (hk' : |ξ k - η k| ≤ 0.0165)
    (hv : ∀ j : Fin d, j.val < 1500 → j ≠ k → |ξ j-η j| ≤ shortRadius)
    (s : Finset (Pair d)) :
    residualMass hd ξ η s ≤ localError k.val ((ξ k+η k)/2) |ξ k-η k| := by
  obtain ⟨j,hj⟩ := chosenStep_exists k ξ η
  have h : SingleAxis k ξ η := ⟨hk',hv⟩
  rw [residualMass_eq]
  apply le_trans _ (local_allowance _ _ _)
  apply sum_step (j := j) (ξ := ξ) (η := η)
    (firstAllowance_nonneg _ _ _) (laterAllowance_nonneg _ _ _)
  rintro ⟨i,l⟩ hp
  obtain ⟨_,hx,hy,hne⟩ := mem_livePairs.mp hp
  dsimp only at hx hy hne ⊢
  rcases lt_or_gt_of_ne hne with hil|hil
  · rw [channel_zero hil.le,sq (0:ℝ),zero_mul,mul_zero,add_zero]
    exact residual_one_step_sq hd h hj hil hx hy
  · have he := residual_one_step_sq hd h.symm hj.symm hil hy hx
    rw [add_comm (η k),abs_sub_comm,mul_comm (channel j l η)] at he
    rw [← residualAux_swap,channel_zero hil.le,sq (0:ℝ),zero_mul,mul_zero,zero_add]
    exact he

end StrictPolya.Rows
end
end
