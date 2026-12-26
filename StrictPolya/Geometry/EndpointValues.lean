/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.Defs
public import StrictPolya.Geometry.EllipseIntegrals
public import StrictPolya.Geometry.Multiplier
import Mathlib.Tactic

/-! # Endpoint mass certificates -/

/-! ## Positive parabolic density and its moments -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 1200000

/-- Polynomial in the squared contour parameter. -/
def parabolicPolynomial (q : ℝ) : ℝ :=
  18000000 - 69280000*q + 76927200*q^2 - 19413600*q^3 +
    1693400*q^4 - 39552*q^5 + 330*q^6 + 2*q^7

private theorem sixth_real (a b : ℝ) :
    (((↑a + ↑b * Complex.I) ^ 6 : ℂ) * (1 + ↑b * Complex.I)).re =
      a^6 - 15*a^4*b^2 + 15*a^2*b^4 - b^6 -
        (6*a^5*b - 20*a^3*b^3 + 6*a*b^5)*b := by
  simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, zero_add, add_zero, mul_zero, mul_one, one_mul,
    sub_zero]
  ring

private theorem parabolicWeight_numerator (b : ℝ) :
    parabolicModulus b + (shiftKernel (parabolicArc b) * parabolicVelocity b).re =
      (3003 / 2048) * (1-b^2)^6 * parabolicPolynomial (b^2) / 9^7 := by
  have hv : parabolicVelocity b = 1 + ↑(-2*b/3:ℝ) * Complex.I := by
    unfold parabolicVelocity
    push_cast
    ring
  rw [shiftKernel, parabolicArc_factor, mul_pow, ← mul_assoc, mul_assoc _ (_ ^ (6:ℕ)),
    hv, show (3003 / 2048 : ℂ) * ↑(1-b^2:ℝ) ^ 6 = ↑((3003 / 2048) * (1-b^2)^6:ℝ)
      by push_cast; rfl, Complex.re_ofReal_mul, sixth_real]
  unfold parabolicModulus parabolicPolynomial
  ring

theorem parabolicWeight_eq (b : ℝ) :
    parabolicWeight b =
      (3003 / 2048) * (1-b^2)^5 * parabolicPolynomial (b^2) /
        (4 * π * 0.9999 * 0.24 * 9^7) := by
  rw [parabolicWeight, parabolicWeight_numerator]
  by_cases hb : 1-b^2 = 0
  · rw [hb]; norm_num
  · field_simp

theorem parabolicWeight_continuous : Continuous parabolicWeight := by
  simp_rw [funext parabolicWeight_eq]
  unfold parabolicPolynomial
  fun_prop

theorem parabolicWeight_integrable :
    IntegrableOn parabolicWeight (Icc (-1 : ℝ) 1) :=
  parabolicWeight_continuous.continuousOn.integrableOn_Icc

@[simp] theorem parabolicWeight_neg (b : ℝ) : parabolicWeight (-b) = parabolicWeight b := by
  rw [parabolicWeight_eq, parabolicWeight_eq b, neg_sq]

@[simp] theorem parabolicWeight_one : parabolicWeight 1 = 0 := by
  rw [parabolicWeight_eq]; norm_num

theorem parabolicWeight_zero_pos : 0 < parabolicWeight 0 := by
  rw [parabolicWeight_eq]
  norm_num [parabolicPolynomial]
  positivity


private def parabolicCoeffList : ℕ → ℝ
  | 0 => 18000000
  | 1 => -69280000
  | 2 => 76927200
  | 3 => -19413600
  | 4 => 1693400
  | 5 => -39552
  | 6 => 330
  | _ => 2

private theorem parabolicMoment_eq (j : ℕ) :
    parabolicMoment j = (3003/2048) *
      (∑ k ∈ Finset.range 8, parabolicCoeffList k * unitMoment (2*(j+k)) 5) /
        (4 * π * 0.9999 * 0.24 * 9^7) := by
  let f := fun (k : ℕ) (b : ℝ) =>
    parabolicCoeffList k * (b ^ (2*(j+k)) * (1-b^2)^5)
  have hf (k : ℕ) : IntegrableOn (f k) (Icc (-1 : ℝ) 1) :=
    (show Continuous (f k) by unfold f; fun_prop).continuousOn.integrableOn_Icc
  have he : (∑ k ∈ Finset.range 8, parabolicCoeffList k * unitMoment (2*(j+k)) 5) =
      ∫ b in Icc (-1 : ℝ) 1, ∑ k ∈ Finset.range 8, f k b := by
    rw [integral_finsetSum _ (fun k _ => hf k)]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [f, unitMoment]
    rw [integral_const_mul]
  rw [parabolicMoment, he, ← integral_const_mul, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Icc
  intro b hb
  dsimp only
  rw [parabolicWeight_eq]
  norm_num [Finset.sum_range_succ, f, parabolicCoeffList, parabolicPolynomial, mul_add, pow_add]
  ring

private theorem unitMoment_five (j : ℕ) :
    unitMoment (2*j) 5 =
      (512 / 693) * ∏ i ∈ Finset.range j, (2*(i:ℝ)+1)/(2*i+13) := by
  rw [unitMoment_even, unitMoment_zero_five]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  push_cast
  ring

theorem parabolicMoment_zero : parabolicMoment 0 ≤ 1.0342 := by
  rw [parabolicMoment_eq, div_le_iff₀ (by positivity)]
  norm_num [Finset.sum_range_succ, parabolicCoeffList, unitMoment_five,
    Finset.prod_range_succ]
  linarith [pi_gt_d20]

theorem parabolicMoment_one : parabolicMoment 1 ≤ 0.0478 := by
  rw [parabolicMoment_eq, div_le_iff₀ (by positivity)]
  norm_num [Finset.sum_range_succ, parabolicCoeffList, unitMoment_five,
    Finset.prod_range_succ]
  linarith [pi_gt_d20]

theorem parabolicMoment_two : parabolicMoment 2 ≤ 0.0059 := by
  rw [parabolicMoment_eq, div_le_iff₀ (by positivity)]
  norm_num [Finset.sum_range_succ, parabolicCoeffList, unitMoment_five,
    Finset.prod_range_succ]
  linarith [pi_gt_d20]

theorem parabolicMoment_three : parabolicMoment 3 ≤ 0.0011 := by
  rw [parabolicMoment_eq, div_le_iff₀ (by positivity)]
  norm_num [Finset.sum_range_succ, parabolicCoeffList, unitMoment_five,
    Finset.prod_range_succ]
  linarith [pi_gt_d20]


end StrictPolya
end
end

/-! ## Phase bounds on the closed parabolic region -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 750000

/-- The scalar data of a head row. These inequalities follow from its axis index. -/
structure HeadData (t T c : ℝ) : Prop where
  pos : 0 < t
  le : t ≤ T
  group : (T = 0.72 ∧ c = 0.83) ∨ (T = 0.45 ∧ c = 0.58)

theorem headData_of_index (d : ℕ) {j : ℕ} (hj : j < 1500) :
    HeadData (shiftWidth d j) (groupWidth j) (lowerEdge j) := by
  refine ⟨shiftWidth_pos d j, ?_, ?_⟩
  · by_cases h : j < 50
    · simp [groupWidth, shiftWidth, h]
    · simp only [groupWidth, shiftWidth, ite_eq_right h, ite_eq_left hj]
      exact max_le (mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num)
  · by_cases h : j < 50 <;> simp [groupWidth,lowerEdge,h]

variable {t T c b x q e σ : ℝ}

namespace HeadData

theorem T_pos (h : HeadData t T c) : 0 < T := h.pos.trans_le h.le
theorem T_le (h : HeadData t T c) : T ≤ 0.72 := by
  rcases h.group with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num

theorem c_bounds (h : HeadData t T c) : 0.58 ≤ c ∧ c ≤ 0.83 := by
  rcases h.group with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num

theorem c_sub_T (h : HeadData t T c) : 0.11 ≤ c - T := by
  rcases h.group with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num

theorem translated_lb (h : HeadData t T c) (hx : c ≤ x) (hb : b ∈ Icc (-1:ℝ) 1)
    (he : -0.00025 ≤ e) : 0.109 < x + t*b + e := by
  linarith [h.c_sub_T, h.le, mul_le_mul_of_nonneg_left hb.1 h.pos.le]

theorem height (h : HeadData t T c) (hb : b ∈ Icc (-1:ℝ) 1) :
    parabolicHeight t b ∈ Icc 0 (T/3) := by
  have ht := h.pos
  have hs : 0 ≤ 1-b^2 := by nlinarith [hb.1,hb.2]
  rw [parabolicHeight]
  exact ⟨by positivity, by nlinarith [h.le, mul_nonneg ht.le (sq_nonneg b)]⟩

theorem phaseBound_nonneg (h : HeadData t T c) (hx : c ≤ x) :
    0 ≤ phaseBound T x := by
  have h' := h.T_pos
  have hx' : 0 < x := by linarith [h.c_bounds.1]
  unfold phaseBound
  positivity

theorem phaseBound_mono (h : HeadData t T c) (hq : c ≤ q) (hx : q ≤ x) :
    phaseBound T q ≤ phaseBound T x := by
  have h' := h.T_pos
  have hq' : 0 < q := by linarith [h.c_bounds.1]
  have hx' : 0 < x := hq'.trans_le hx
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 2*(T/3) by positivity)
  have hm : T^2 ≤ 4*(q+0.00025)*(x+0.00025) := by
    have h1 : T ≤ q + 0.00025 := by linarith [h.c_sub_T]
    have h2 := mul_le_mul h1 (show T ≤ x+0.00025 by linarith) h'.le (by positivity)
    nlinarith [sq_nonneg T]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hm)]

theorem phaseBound_le (h : HeadData t T c) (hx : x ∈ Icc c 2.4) :
    phaseBound T x ≤ 2.357 / 2 := by
  refine (h.phaseBound_mono hx.1 hx.2).trans ?_
  rcases h.group with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num [phaseBound]

theorem phase_le (h : HeadData t T c) (hx : c ≤ x) (hb : b ∈ Icc (-1:ℝ) 1) :
    parabolicPhase t b x ≤ phaseBound T x := by
  have ht := h.pos
  have ha : 0 < x+0.00025 := by linarith [h.c_bounds.1]
  have hy := h.translated_lb hx hb (le_of_lt (by norm_num : (-0.00025:ℝ) < 0.00025))
  have h1 : (1-b^2) * (t*b) ≤ T*|b| := by
    calc
      _ ≤ 1 * (t*|b|) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self _) ht.le)
        (show 0 ≤ 1-b^2 by nlinarith [hb.1,hb.2]) |>.trans
          (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right h.le (abs_nonneg _)
  have h2 : T*|b| - (x+0.00025)*b^2 ≤ T^2/(4*(x+0.00025)) := by
    rw [le_div_iff₀ (by positivity)]
    have hs := sq_nonneg (2*(x+0.00025)*|b| - T)
    rw [sub_sq, mul_pow, sq_abs] at hs
    linarith
  have h3 : (1-b^2)*(x+t*b+0.00025) ≤ x+0.00025 + T^2/(4*(x+0.00025)) :=
    by linarith only [h1,h2]
  rw [parabolicPhase, parabolicHeight, phaseBound]
  calc
    _ = 2*(t/3)*((1-b^2)*(x+t*b+0.00025)) := by ring
    _ ≤ _ := mul_le_mul (by linarith [h.le]) h3
      (mul_nonneg (by nlinarith [hb.1,hb.2]) (by linarith)) (by linarith [h.T_pos])


theorem phase_nonneg (h : HeadData t T c) (hx : c ≤ x) (hb : b ∈ Icc (-1:ℝ) 1) :
    0 ≤ parabolicPhase t b x := by
  exact mul_nonneg (mul_nonneg (by norm_num) (h.height hb).1)
    ((by norm_num : (0:ℝ) ≤ 0.109).trans
      (h.translated_lb hx hb (by norm_num : (-0.00025:ℝ) ≤ 0.00025)).le)

theorem phaseBound_sigma (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hσ : σ ∈ Icc (0:ℝ) 2) : σ * phaseBound T x ∈ Icc (0:ℝ) 2.357 :=
  ⟨mul_nonneg hσ.1 (h.phaseBound_nonneg hx.1),
    (mul_le_mul hσ.2 (h.phaseBound_le hx) (h.phaseBound_nonneg hx.1) (by norm_num)).trans
      (by norm_num)⟩

theorem phase_sigma (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 2) :
    σ * parabolicPhase t b x ∈ Icc (0:ℝ) 2.357 :=
  ⟨mul_nonneg hσ.1 (h.phase_nonneg hx.1 hb),
    (mul_le_mul_of_nonneg_left (h.phase_le hx.1 hb) hσ.1).trans
      (h.phaseBound_sigma hx hσ).2⟩

theorem phase_closed (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 2)
    (he : e ∈ Icc (-0.00025:ℝ) 0.00025) {y : ℝ} (hy : y ∈ Icc 0 (parabolicHeight t b)) :
    2 * σ * y * (x+t*b+e) ∈ Icc (0:ℝ) 2.357 := by
  have hp : 0 ≤ x+t*b+e := by linarith [h.translated_lb hx.1 hb he.1]
  have ha : 0 ≤ 2*σ := mul_nonneg (by norm_num) hσ.1
  refine ⟨mul_nonneg (mul_nonneg ha hy.1) hp, ?_⟩
  have hm := mul_le_mul (mul_le_mul_of_nonneg_left hy.2 ha)
    (add_le_add_right he.2 (x+t*b)) hp (mul_nonneg ha (h.height hb).1)
  linarith only [hm, (h.phase_sigma hx hb hσ).2, show σ * parabolicPhase t b x =
    σ * (2 * parabolicHeight t b * (x+t*b+0.00025)) by rfl]

theorem sine_lower (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 2)
    (he : e ∈ Icc (-0.00025:ℝ) 0.00025) :
    sinc (σ * parabolicPhase t b x) * (2*σ*parabolicHeight t b*(x+t*b+e)) ≤
      sin (2*σ*parabolicHeight t b*(x+t*b+e)) := by
  have h1 := h.phase_closed hx hb hσ he (right_mem_Icc.mpr (h.height hb).1)
  have h2 := h.phase_sigma hx hb hσ
  have hle : 2*σ*parabolicHeight t b*(x+t*b+e) ≤ σ * parabolicPhase t b x := by
    rw [parabolicPhase]
    linarith only [mul_le_mul_of_nonneg_left he.2 (mul_nonneg hσ.1 (h.height hb).1)]
  rw [← sinc_mul_eq_sin]
  exact mul_le_mul_of_nonneg_right (sinc_antitone
    ⟨h1.1,by linarith [h1.2,pi_gt_d20]⟩ ⟨h2.1,by linarith [h2.2,pi_gt_d20]⟩ hle) h1.1

end HeadData

theorem phase_sinc_pos {z : ℝ} (hz : z ∈ Icc (0:ℝ) 2.357) : 0 < sinc z := by
  apply sinc_pos
  rw [abs_of_nonneg hz.1]
  linarith [hz.2, pi_gt_d20]

namespace HeadData

theorem coeff_lower (h : HeadData t T c) (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1)
    (hσ : σ ∈ Icc (0:ℝ) 2) :
    σ * exp (-σ * (T/3)^2) * sinc (σ*phaseBound T x) ≤ parabolicCoeff σ t b x := by
  have hs := h.phase_sigma hx hb hσ
  have hp := h.phaseBound_sigma hx hσ
  apply mul_le_mul _ _ (phase_sinc_pos hp).le (mul_nonneg hσ.1 (exp_pos _).le)
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (h.height hb).1 (h.height hb).2 _)
        (neg_nonpos.mpr hσ.1))) hσ.1
  · exact sinc_antitone ⟨hs.1,by linarith [hs.2,pi_gt_d20]⟩
      ⟨hp.1,by linarith [hp.2,pi_gt_d20]⟩ (mul_le_mul_of_nonneg_left (h.phase_le hx.1 hb) hσ.1)

theorem coeff_pos (h : HeadData t T c) (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1)
    (hσ : σ ∈ Ioc (0:ℝ) 2) : 0 < parabolicCoeff σ t b x :=
  mul_pos (mul_pos hσ.1 (exp_pos _))
    (phase_sinc_pos (h.phase_sigma hx hb (Ioc_subset_Icc_self hσ)))

theorem coeff_bounded (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) (hσ : σ = 0.35 ∨ σ = 2) :
    1 / 3.1 ≤ parabolicCoeff σ t b x := by
  have hσ' : σ ∈ Icc (0:ℝ) 2 := by rcases hσ with rfl|rfl <;> norm_num
  have h1 : exp (-σ*0.24^2) ≤ exp (-σ*(T/3)^2) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ (by linarith [h.T_pos]) (by linarith [h.T_le]) _) (neg_nonpos.mpr hσ'.1))
  have h2 : sinc (σ*(2.357/2)) ≤ sinc (σ*phaseBound T x) :=
    sinc_antitone ⟨(h.phaseBound_sigma hx hσ').1,by linarith [(h.phaseBound_sigma hx hσ').2,pi_gt_d20]⟩
      ⟨by linarith [hσ'.1],by linarith [hσ'.2,pi_gt_d20]⟩
      (mul_le_mul_of_nonneg_left (h.phaseBound_le hx) hσ'.1)
  refine le_trans ?_ (h.coeff_lower hx hb hσ')
  rcases hσ with rfl|rfl
  · have he : 0.97 ≤ exp (-0.35*0.24^2) := by linarith [add_one_le_exp (-0.35*0.24^2)]
    have hs : 0.97 ≤ sinc (0.35*(2.357/2)) := by
      apply sinc_ge_rational <;> norm_num [sinSeries]
    exact le_trans (by norm_num) (mul_le_mul (mul_le_mul_of_nonneg_left (he.trans h1)
      (by norm_num : (0:ℝ) ≤ 0.35)) (hs.trans h2) (by norm_num) (by positivity))
  · have he : 0.88 ≤ exp (-2*0.24^2) := by linarith [add_one_le_exp (-2*0.24^2)]
    have hs : 0.29 ≤ sinc (2*(2.357/2)) := by
      apply sinc_ge_rational <;> norm_num [sinSeries]
    exact le_trans (by norm_num) (mul_le_mul (mul_le_mul_of_nonneg_left (he.trans h1)
      (by norm_num : (0:ℝ) ≤ 2)) (hs.trans h2) (by norm_num) (by positivity))

end HeadData


end StrictPolya
end
end

/-! ## Integration against the even weight and reciprocal masses -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 800000

theorem parabolicWeight_moment_integrable (j : ℕ) :
    IntegrableOn (fun b => b^(2*j) * parabolicWeight b) (Icc (-1 : ℝ) 1) := by
  have := parabolicWeight_continuous
  apply ContinuousOn.integrableOn_Icc
  fun_prop

theorem parabolicWeight_integral_le {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    {a₀ a₁ a₂ a₃ : ℝ} (h₀ : 0 ≤ a₀) (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃)
    (he : ∀ b ∈ Icc (-1:ℝ) 1, f b ≤ a₀ + a₁*b^2 + a₂*b^4 + a₃*b^6) :
    (∫ b in Icc (-1 : ℝ) 1, parabolicWeight b * f b) ≤
      a₀*1.0342 + a₁*0.0478 + a₂*0.0059 + a₃*0.0011 := by
  let g := fun (a : ℝ) (j : ℕ) (b : ℝ) => a * (b^(2*j) * parabolicWeight b)
  have hi (a : ℝ) (j : ℕ) : IntegrableOn (g a j) (Icc (-1 : ℝ) 1) :=
    (parabolicWeight_moment_integrable j).const_mul a
  have hh (a : ℝ) (j : ℕ) : (∫ b in Icc (-1 : ℝ) 1, g a j b) = a * parabolicMoment j :=
    integral_const_mul _ _
  have hi₁ : IntegrableOn (fun b => g a₀ 0 b + g a₁ 1 b) (Icc (-1:ℝ) 1) := (hi a₀ 0).add (hi a₁ 1)
  have hi₂ : IntegrableOn (fun b => g a₀ 0 b + g a₁ 1 b + g a₂ 2 b) (Icc (-1:ℝ) 1) := hi₁.add (hi a₂ 2)
  calc
    _ ≤ ∫ b in Icc (-1 : ℝ) 1, g a₀ 0 b + g a₁ 1 b + g a₂ 2 b + g a₃ 3 b := by
      apply setIntegral_mono_on
        (parabolicWeight_continuous.continuousOn.mul hf).integrableOn_Icc
        (hi₂.add (hi a₃ 3)) measurableSet_Icc
      intro b hb
      dsimp [g]
      linarith only [mul_le_mul_of_nonneg_left (he b hb) (parabolicWeight_nonneg hb)]
    _ ≤ _ := by
      rw [integral_add hi₂ (hi a₃ 3), integral_add hi₁ (hi a₂ 2),
        integral_add (hi a₀ 0) (hi a₁ 1), hh, hh, hh, hh]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left parabolicMoment_zero h₀)
        (mul_le_mul_of_nonneg_left parabolicMoment_one h₁))
        (mul_le_mul_of_nonneg_left parabolicMoment_two h₂))
        (mul_le_mul_of_nonneg_left parabolicMoment_three h₃)

theorem cubic_geometric_bound {p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : r ∈ Ico (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    (1+p*s+q*s^2)/(1-r*s) ≤ 1 + (p+r)*s + (q+r*(p+r))*s^2 +
      (q+r*(p+r))*r/(1-r)*s^3 := by
  have hr0 := hr.1
  have hs0 := hs.1
  have h1 : 0 < 1-r := sub_pos.mpr hr.2
  have h2 : 1-r ≤ 1-r*s := sub_le_sub_left (mul_le_of_le_one_right hr.1 hs.2) _
  have h3 : 0 < 1-r*s := h1.trans_le h2
  calc
    _ = 1 + (p+r)*s + (q+r*(p+r))*s^2 + (q+r*(p+r))*r/(1-r*s)*s^3 := by
      rw [div_eq_iff h3.ne', add_mul, mul_right_comm (_ / _) (s^3), div_mul_cancel₀ _ h3.ne']
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) h1 h2) (by positivity))

def contourMomentBound (p q r : ℝ) :=
  1.0342 + (p+r)*0.0478 + (q+r*(p+r))*0.0059 + (q+r*(p+r))*r/(1-r)*0.0011

theorem contourMomentBound_ge {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : r ∈ Ico (0:ℝ) 1)
    (he : ∀ b ∈ Icc (-1:ℝ) 1, (f b + f (-b))/2 ≤ (1+p*b^2+q*(b^2)^2)/(1-r*b^2)) :
    (∫ b in Icc (-1 : ℝ) 1, parabolicWeight b * f b) ≤ contourMomentBound p q r := by
  have hn : ContinuousOn (fun b => f (-b)) (Icc (-1 : ℝ) 1) :=
    hf.comp continuous_neg.continuousOn (by rintro x ⟨hx,hy⟩; exact ⟨by linarith, by linarith⟩)
  have h1 : 0 < 1-r := sub_pos.mpr hr.2
  have hr0 := hr.1
  rw [integral_symm_pair (f := fun b => parabolicWeight b * f b) (parabolicWeight_continuous.continuousOn.mul hf)]
  simp_rw [parabolicWeight_neg, ← mul_add, mul_div_assoc]
  unfold contourMomentBound
  rw [← one_mul (1.0342:ℝ)]
  apply parabolicWeight_integral_le ((hf.add hn).div_const 2) (by norm_num)
    (by positivity) (by positivity) (by positivity)
  intro b hb
  refine (he b hb).trans ?_
  have hb' : b^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _, by nlinarith [hb.1,hb.2]⟩
  simpa only [← pow_mul] using cubic_geometric_bound hp hq hr hb'


variable {t T c a b x : ℝ}

theorem ratio_sq_mem (h : HeadData t T c) (ha : T < a) :
    (T/a)^2 ∈ Ico (0:ℝ) 1 := by
  have ht := h.T_pos
  have ha' := ht.trans ha
  exact ⟨sq_nonneg _, pow_lt_one₀ (by positivity) ((div_lt_one ha').mpr ha) (by decide)⟩

theorem abs_scaled_le (h : HeadData t T c) (hb : b ∈ Icc (-1:ℝ) 1) :
    |t*b| ≤ T := by
  rw [abs_mul, abs_of_pos h.pos]
  exact (mul_le_of_le_one_right h.pos.le (abs_le.mpr hb)).trans h.le

theorem reciprocal_mass (h : HeadData t T c) (ha : T < a) :
    (∫ b in Icc (-1:ℝ) 1, parabolicWeight b / (a+t*b)) ≤
      contourMomentBound 0 0 ((T/a)^2) / a := by
  have ha' := h.T_pos.trans ha
  have h1 (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) : 0 < a+t*b := by
    linarith [(abs_le.mp (abs_scaled_le h hb)).1]
  have hf : ContinuousOn (fun b : ℝ => a/(a+t*b)) (Icc (-1:ℝ) 1) :=
    continuousOn_const.div (show ContinuousOn (fun b : ℝ => a+t*b) (Icc (-1:ℝ) 1) by fun_prop)
      (fun b hb => (h1 b hb).ne')
  have he : (∫ b in Icc (-1:ℝ) 1, parabolicWeight b / (a+t*b)) * a =
      ∫ b in Icc (-1:ℝ) 1, parabolicWeight b * (a/(a+t*b)) := by
    rw [← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Icc
    intro b hb
    dsimp only
    ring
  rw [le_div_iff₀ ha', he]
  apply contourMomentBound_ge hf le_rfl le_rfl (ratio_sq_mem h ha)
  intro b hb
  have h2 : 0 < a-t*b := by linarith [(abs_le.mp (abs_scaled_le h hb)).2]
  have h3 : (t/a)^2 * b^2 ≤ (T/a)^2 * b^2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg h.pos.le ha'.le)
      (div_le_div_of_nonneg_right h.le ha'.le) _) (sq_nonneg _)
  have h4 : 0 < 1 - (T/a)^2*b^2 := sub_pos.mpr
    ((mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [hb.1,hb.2])).trans_lt
      (ratio_sq_mem h ha).2)
  have h5 : 0 < 1 - (t/a)^2*b^2 := by linarith
  simp only [zero_mul, add_zero, mul_neg, ← sub_eq_add_neg]
  calc
    _ = 1 / (1 - (t/a)^2*b^2) := by
      rw [eq_div_iff h5.ne']
      have h6 := h1 b hb
      field_simp
      ring
    _ ≤ _ := one_div_le_one_div_of_le h4 (by linarith)

/-- The reciprocal mass bound for the two groups. -/
def reciprocalLimit (T : ℝ) : ℝ := if T = 0.72 then 1.30 else 1.85

theorem HeadData.reciprocal_mass_le (h : HeadData t T c) :
    (∫ b in Icc (-1:ℝ) 1, parabolicWeight b / (c + t*b - 0.00025)) ≤ reciprocalLimit T := by
  simp_rw [show ∀ b : ℝ, c + t*b - 0.00025 = c-0.00025 + t*b by intro b; ring]
  refine (reciprocal_mass h (show T < c-0.00025 by linarith [h.c_sub_T])).trans ?_
  rcases h.group with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [contourMomentBound, reciprocalLimit]

theorem HeadData.reciprocalLimit_le (h : HeadData t T c) : reciprocalLimit T ≤ 1.85 := by
  rcases h.group with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num [reciprocalLimit]


end StrictPolya
end
end

/-! ## Symmetric Gaussian integrals over a head contour -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 800000

variable {a z T t c b p q x : ℝ}

def endpointSample (a z : ℝ) := a * exp (a^2 - (a+z)^2) / (a+z)

theorem endpointSample_pair (ha : 0 < a) (hz : |z| < a) :
    (endpointSample a z + endpointSample a (-z))/2 =
      endpointNumerator a |z| / (1 - (|z|/a)^2) := by
  have h1 : 0 < a+z := by linarith [(abs_lt.mp hz).1]
  have h2 : 0 < a-z := by linarith [(abs_lt.mp hz).2]
  have h3 : 0 < 1 - (|z|/a)^2 := sub_pos.mpr
    (pow_lt_one₀ (by positivity) ((div_lt_one ha).mpr hz) (by decide))
  have he : endpointNumerator a |z| = endpointNumerator a z := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    simp only [endpointNumerator,endpointHyperbolic,neg_sq,mul_neg,cosh_neg,sinh_neg,neg_div,neg_mul,neg_neg]
  rw [eq_div_iff h3.ne',he,div_pow,sq_abs,endpointSample,endpointSample,
    show a^2-(a+z)^2 = -z^2 + -(2*a*z) by ring,
    show a^2-(a+ -z)^2 = -z^2 + 2*a*z by ring, exp_add,exp_add,← sub_eq_add_neg,
    endpointNumerator,endpointHyperbolic,cosh_eq,sinh_eq]
  field_simp
  ring

theorem endpointNumerator_bound (ha : 0 < a) (hT : 0 ≤ T) (hb : b ∈ Icc (0:ℝ) 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : endpointQuadratic a T ≤ p+T^2)
    (he : endpointHyperbolic a T - 1 - endpointQuadratic a T ≤ q+T^2*p) :
    endpointNumerator a (T*b) ≤ 1 + p*b^2 + q*b^4 := by
  rw [endpointNumerator,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  refine (endpointHyperbolic_upper ha hT hb).trans ?_
  have hp' : 0 ≤ 1+p*b^2+q*b^4 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp ((T*b)^2)) hp')
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg b),
    mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ b^4),
    show 0 ≤ T^2*q*b^6 by positivity]

theorem endpointSample_pair_le (h : HeadData t T c) (ha : T < a) (hb : b ∈ Icc (-1:ℝ) 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : endpointQuadratic a T ≤ p+T^2)
    (he : endpointHyperbolic a T - 1 - endpointQuadratic a T ≤ q+T^2*p) :
    (endpointSample a (t*b) + endpointSample a (t*(-b)))/2 ≤
      (1+p*b^2+q*(b^2)^2)/(1-(T/a)^2*b^2) := by
  have ha' := h.T_pos.trans ha
  have hab : |b| ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _,abs_le.mpr hb⟩
  have hz : |t*b| < a := (abs_scaled_le h hb).trans_lt ha
  have h1 : |t*b| ≤ T*|b| := by
    rw [abs_mul, abs_of_pos h.pos]
    exact mul_le_mul_of_nonneg_right h.le (abs_nonneg _)
  have h2 : T*|b| < a := (mul_le_of_le_one_right h.T_pos.le hab.2).trans_lt ha
  have h3 : 0 < 1 - (T/a)^2*b^2 := sub_pos.mpr
    ((mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [hb.1,hb.2])).trans_lt
      (ratio_sq_mem h ha).2)
  have h4 : (|t*b|/a)^2 ≤ (T/a)^2*b^2 := by
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right h1 ha'.le) _) ?_
    rw [div_pow,mul_pow,sq_abs,div_pow]
    exact le_of_eq (by ring)
  have h5 := endpointNumerator_mono ha' ⟨abs_nonneg _, hz.le⟩
    ⟨mul_nonneg h.T_pos.le hab.1,h2.le⟩ h1
  rw [mul_neg,endpointSample_pair ha' hz]
  apply div_le_div₀ (by positivity) _ h3 (sub_le_sub_left h4 _)
  refine h5.trans ?_
  have he' := endpointNumerator_bound ha' h.T_pos.le hab hp hq hd he
  rw [sq_abs,show |b|^4 = (b^2)^2 by rw [← pow_mul]; exact Even.pow_abs ⟨2,rfl⟩ b] at he'
  exact he'

theorem endpointSample_continuous (h : HeadData t T c) (ha : T < a) :
    ContinuousOn (fun b => endpointSample a (t*b)) (Icc (-1:ℝ) 1) := by
  have hn : ∀ b ∈ Icc (-1:ℝ) 1, a+t*b ≠ 0 := by
    intro b hb
    exact ne_of_gt (by linarith [(abs_le.mp (abs_scaled_le h hb)).1])
  unfold endpointSample
  fun_prop (disch := exact hn)

theorem endpointMass_le (h : HeadData t T c) (ha : T < x-0.00025)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : endpointQuadratic (x-0.00025) T ≤ p+T^2)
    (he : endpointHyperbolic (x-0.00025) T - 1 - endpointQuadratic (x-0.00025) T ≤ q+T^2*p) :
    endpointMass t x ≤ contourMomentBound p q ((T/(x-0.00025))^2) :=
  contourMomentBound_ge (endpointSample_continuous h ha) hp hq (ratio_sq_mem h ha)
    (fun _ hb => endpointSample_pair_le h ha hb hp hq hd he)


end StrictPolya
end
end

/-! ## Endpoint Values -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 500000

private theorem endpointHyperbolic_numeric {a T l u C : ℝ}
    (hT : 0 ≤ T) (ha : 0 < a) (hTa : T < a) (hl : 0 < l)
    (he : l ≤ exp (2*a*T) ∧ exp (2*a*T) ≤ u)
    (hc : (1+T/a)/2 * u + (1-T/a)/2 * (1/l) ≤ C + 1 + endpointQuadratic a T) :
    endpointHyperbolic a T - 1 - endpointQuadratic a T ≤ C := by
  have h1 := mul_le_mul_of_nonneg_left he.2 (by positivity : 0 ≤ (1+T/a)/2)
  have h2 := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hl he.1)
    (by exact div_nonneg (sub_nonneg.mpr ((div_le_one ha).mpr hTa.le)) (by norm_num)
      : 0 ≤ (1-T/a)/2)
  rw [endpointHyperbolic,cosh_eq,sinh_eq,exp_neg,← one_div]
  linarith only [h1,h2,hc]

theorem endpointMass_first {t : ℝ} (h : HeadData t 0.72 0.83) :
    endpointMass t 0.83 ≤ 1.143 := by
  refine (endpointMass_le h (p:=1.23223) (q:=0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [endpointQuadratic]) ?_).trans
      (by norm_num [contourMomentBound])
  apply endpointHyperbolic_numeric (l:=3.30301) (u:=3.30304) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ (by norm_num [endpointQuadratic])
  apply exp_bounds_scaled (n:=2) <;> norm_num [expSeries]

theorem endpointMass_first_mid {t : ℝ} (h : HeadData t 0.72 0.83) :
    endpointMass t 1.2 ≤ 1.154 := by
  refine (endpointMass_le h (p:=2.01077) (q:=0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [endpointQuadratic]) ?_).trans
      (by norm_num [contourMomentBound])
  apply endpointHyperbolic_numeric (l:=5.62734) (u:=5.62737) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ (by norm_num [endpointQuadratic])
  apply exp_bounds_scaled (n:=2) <;> norm_num [expSeries]

theorem endpointMass_first_far {t : ℝ} (h : HeadData t 0.72 0.83) :
    endpointMass t 1.6 ≤ 1.206 := by
  refine (endpointMass_le h (p:=3.17178) (q:=0.952) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [endpointQuadratic]) ?_).trans
      (by norm_num [contourMomentBound])
  apply endpointHyperbolic_numeric (l:=10.01054) (u:=10.01057) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ (by norm_num [endpointQuadratic])
  apply exp_bounds_scaled (n:=3) <;> norm_num [expSeries]

theorem endpointMass_first_last {t : ℝ} (h : HeadData t 0.72 0.83) :
    endpointMass t 2.293 ≤ 1.372 := by
  refine (endpointMass_le h (p:=5.96855) (q:=7.274) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [endpointQuadratic]) ?_).trans
      (by norm_num [contourMomentBound])
  apply endpointHyperbolic_numeric (l:=27.15495) (u:=27.15498) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ (by norm_num [endpointQuadratic])
  apply exp_bounds_scaled (n:=4) <;> norm_num [expSeries]

theorem endpointMass_second {t : ℝ} (h : HeadData t 0.45 0.58) :
    endpointMass t 0.58 ≤ 1.084 := by
  refine (endpointMass_le h (p:=0.33863) (q:=0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [endpointQuadratic]) ?_).trans
      (by norm_num [contourMomentBound])
  apply endpointHyperbolic_numeric (l:=1.685) (u:=1.68503) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) _ (by norm_num [endpointQuadratic])
  apply exp_bounds_scaled (n:=1) <;> norm_num [expSeries]


end StrictPolya
end
end
