/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.EndpointValues
public import StrictPolya.Geometry.Levels
import Mathlib.Tactic

/-! # Elliptic and semicircular phases off the head -/

/-! ## Pointwise and integral bounds for a head row -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 750000

/-- Continuous parameter dependence for integration over a compact real interval. -/
theorem continuousOn_compact_integral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {s : Set X} (hs : IsCompact s) {a b : ℝ} {f : X → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ y in Icc a b, f x y) s := by
  obtain ⟨C,hC⟩ := (hs.prod isCompact_Icc).exists_bound_of_continuousOn hf
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro x hx
    have h : ContinuousOn (f x) (Icc a b) := hf.comp
      (show ContinuousOn (fun y : ℝ => (x,y)) (Icc a b) by fun_prop) (fun y hy => ⟨hx,hy⟩)
    exact h.integrableOn_Icc.aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=a) (b:=b))] with y hy
    exact hC (x,y) ⟨hx,hy⟩
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=a) (b:=b))] with y hy
    exact hf.comp (show ContinuousOn (fun x : X => (x,y)) s by fun_prop)
      (fun x hx => ⟨hx,hy⟩)

variable {t T c b x e M : ℝ} {S : ℝ → ℝ}

theorem parabolicCoeff_continuous {X : Type*} [TopologicalSpace X] {s : Set X}
    (σ t : ℝ) {b x : X → ℝ} (hb : ContinuousOn b s) (hx : ContinuousOn x s) :
    ContinuousOn (fun u => parabolicCoeff σ t (b u) (x u)) s := by
  unfold parabolicCoeff parabolicPhase parabolicHeight
  have := continuous_sinc
  fun_prop

theorem parabolicCoeff_le {σ : ℝ} (hσ : σ ∈ Icc (0:ℝ) 2) (t b x : ℝ) :
    parabolicCoeff σ t b x ≤ 2 := by
  rw [parabolicCoeff]
  exact (mul_le_of_le_one_right (mul_nonneg hσ.1 (exp_pos _).le)
    (sinc_le_one _)).trans ((mul_le_of_le_one_right hσ.1
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.1)
        (sq_nonneg _)))).trans hσ.2)

namespace HeadData

theorem coeff_slow (h : HeadData t T c) (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1) :
    0 < parabolicCoeff 0.35 t b x := h.coeff_pos hx hb (by norm_num)

theorem coeff_fast (h : HeadData t T c) (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1) :
    0 < parabolicCoeff 2 t b x := h.coeff_pos hx hb (by norm_num)

theorem profile_pos (h : HeadData t T c) (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1)
    (s : ℝ) : 0 < parabolicProfile t b x s :=
  mixedProfile_pos (mul_pos (by norm_num) (h.coeff_slow hx hb))
    (mul_pos (by norm_num) (h.coeff_fast hx hb)) s

theorem profile_bounds (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) (s : ℝ) :
    levelProfile s / 2 ≤ parabolicProfile t b x s ∧
    parabolicProfile t b x s ≤ 3.1 * levelProfile s := by
  have hu := h.coeff_slow hx hb
  have hv := h.coeff_fast hx hb
  rw [parabolicProfile, mixedProfile, levelProfile]
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right
      (parabolicCoeff_le (σ:=0.35) (by norm_num) t b x) (exp_pos (-(0.35*s))).le,
      mul_le_mul_of_nonneg_right (parabolicCoeff_le (σ:=2) (by norm_num) t b x)
        (exp_pos (-(s*2))).le]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right
      (h.coeff_bounded hx hb (.inl rfl)) (exp_pos (-(0.35*s))).le,
      mul_le_mul_of_nonneg_right (h.coeff_bounded hx hb (.inr rfl)) (exp_pos (-(s*2))).le]

theorem profile_continuous (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hS : ContinuousOn S (Icc (-1 : ℝ) 1)) :
    ContinuousOn (fun b => parabolicProfile t b x (S b)) (Icc (-1:ℝ) 1) := by
  have hu := parabolicCoeff_continuous (x := fun _ : ℝ => x) (s := Icc (-1:ℝ) 1)
    0.35 t continuousOn_id continuousOn_const
  have hv := parabolicCoeff_continuous (x := fun _ : ℝ => x) (s := Icc (-1:ℝ) 1)
    2 t continuousOn_id continuousOn_const
  simp only [id_eq] at hu hv
  unfold parabolicProfile mixedProfile
  refine ContinuousOn.inv₀ (f := fun b => 0.938 * parabolicCoeff 0.35 t b x * exp (-0.35*S b) +
    0.062 * parabolicCoeff 2 t b x * exp (-2*S b)) (by fun_prop) ?_
  intro b hb
  have h1 := h.coeff_slow hx hb
  have h2 := h.coeff_fast hx hb
  positivity

end HeadData


end StrictPolya
end
end

/-! ## Uniform two-sided bounds for the averaging multiplier -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 450000


theorem parabolicMoment_zero_pos : 0 < parabolicMoment 0 := by
  simp only [parabolicMoment, mul_zero, pow_zero, one_mul]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact intervalIntegral.integral_pos (by norm_num) parabolicWeight_continuous.continuousOn
    (fun _ hb => parabolicWeight_nonneg (Ioc_subset_Icc_self hb))
    ⟨0, by norm_num, parabolicWeight_zero_pos⟩

theorem parabolicMoment_zero_eq :
    parabolicMoment 0 = ∫ b in Icc (-1:ℝ) 1, parabolicWeight b := by simp [parabolicMoment]

variable {t T c b x e M : ℝ} {S : ℝ → ℝ}

theorem HeadData.widthRatio_pos (h : HeadData t T c) : 0 < widthRatio t :=
  div_pos h.pos (by norm_num)

theorem HeadData.translated_pos (h : HeadData t T c)
    (hx : c ≤ x) (hb : b ∈ Icc (-1:ℝ) 1) (he : -0.00025 ≤ e) :
    0 < x+t*b+e := lt_trans (by norm_num) (h.translated_lb hx hb he)

theorem HeadData.weight_continuous (h : HeadData t T c)
    (hx : x ∈ Icc c 2.4) (he : -0.00025 ≤ e) (hM : 0 < M)
    (hS : ContinuousOn S (Icc (-1:ℝ) 1)) :
    ContinuousOn (fun b => parabolicWeight b * parabolicProfile t b x (S b) /
      ((x+t*b+e)*M)) (Icc (-1:ℝ) 1) := by
  have h1 : ContinuousOn (fun b : ℝ => (x+t*b+e)*M) (Icc (-1:ℝ) 1) := by fun_prop
  exact (parabolicWeight_continuous.continuousOn.mul (h.profile_continuous hx hS)).div h1
    (fun b hb => (mul_pos (h.translated_pos hx.1 hb he) hM).ne')

theorem HeadData.weight_positive (h : HeadData t T c)
    (hx : x ∈ Icc c 2.4) (he : -0.00025 ≤ e) (hM : 0 < M)
    (hS : ContinuousOn S (Icc (-1:ℝ) 1)) :
    0 < headWeight t x e M S := by
  apply mul_pos (one_div_pos.mpr h.widthRatio_pos)
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  apply intervalIntegral.integral_pos (by norm_num) (h.weight_continuous hx he hM hS)
  · intro b hb
    have hp := Ioc_subset_Icc_self hb
    exact div_nonneg (mul_nonneg (parabolicWeight_nonneg hp) (h.profile_pos hx hp _).le)
        (mul_pos (h.translated_pos hx.1 hp he) hM).le
  · have hz : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
    exact ⟨0,hz, div_pos (mul_pos parabolicWeight_zero_pos (h.profile_pos hx hz _))
      (mul_pos (h.translated_pos hx.1 hz he) hM)⟩

theorem HeadData.weight_upper (h : HeadData t T c)
    (hx : x ∈ Icc c 2.4) (he : -0.00025 ≤ e) (hM : 0 < M)
    (hS : ContinuousOn S (Icc (-1:ℝ) 1))
    (hMaj : ∀ b ∈ Icc (-1:ℝ) 1, 3 * levelProfile (S b) ≤ M) :
    headWeight t x e M S ≤ 2 / widthRatio t := by
  have hpos (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) : 0 < c+t*b-0.00025 := by
    rw [sub_eq_add_neg]
    exact h.translated_pos le_rfl hb le_rfl
  have h1 : ContinuousOn (fun b => parabolicWeight b / (c+t*b-0.00025)) (Icc (-1:ℝ) 1) :=
    parabolicWeight_continuous.continuousOn.div
      (show ContinuousOn (fun b : ℝ => c+t*b-0.00025) (Icc (-1:ℝ) 1) by fun_prop)
      (fun b hb => (hpos b hb).ne')
  rw [headWeight, one_div, inv_mul_le_iff₀ h.widthRatio_pos,
    mul_div_cancel₀ _ h.widthRatio_pos.ne']
  calc
    _ ≤ ∫ b in Icc (-1 : ℝ) 1, (3.1/3) * (parabolicWeight b / (c+t*b-0.00025)) := by
      apply setIntegral_mono_on (h.weight_continuous hx he hM hS).integrableOn_Icc
        (h1.integrableOn_Icc.const_mul _) measurableSet_Icc
      intro b hb
      have hp := h.translated_pos hx.1 hb he
      have hq := hpos b hb
      have hm : parabolicProfile t b x (S b) / M ≤ 3.1/3 :=
        (div_le_iff₀ hM).mpr (by linarith [(h.profile_bounds hx hb (S b)).2,hMaj b hb])
      calc
        _ = (parabolicProfile t b x (S b) / M) * (parabolicWeight b / (x+t*b+e)) := by
          field_simp
        _ ≤ _ := mul_le_mul hm
          (div_le_div_of_nonneg_left (parabolicWeight_nonneg hb) hq (by linarith [hx.1]))
          (div_nonneg (parabolicWeight_nonneg hb) hp.le) (by norm_num)
    _ ≤ _ := by
      rw [integral_const_mul]
      linarith [h.reciprocal_mass_le,h.reciprocalLimit_le]


/-- A positive lower bound that is uniform whenever the real arguments and the
common majorant lie in fixed bounded sets. -/
theorem HeadData.weight_lower (h : HeadData t T c)
    (hx : x ∈ Icc c 2.4) (he : e ∈ Icc (-0.00025:ℝ) 0.00025) (hM : 0 < M)
    (hS : ContinuousOn S (Icc (-1:ℝ) 1)) {L U : ℝ}
    (hL : ∀ b ∈ Icc (-1:ℝ) 1, L ≤ S b) (hU : M ≤ U) :
    1 / widthRatio t * (parabolicMoment 0 * (levelProfile L / 2 / (4*U))) ≤
      headWeight t x e M S := by
  rw [headWeight, parabolicMoment_zero_eq, ← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr h.widthRatio_pos).le
  apply setIntegral_mono_on (parabolicWeight_integrable.mul_const _)
    (h.weight_continuous hx he.1 hM hS).integrableOn_Icc measurableSet_Icc
  intro b hb
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (parabolicWeight_nonneg hb)
  have h1 : levelProfile L / 2 ≤ parabolicProfile t b x (S b) :=
    (div_le_div_of_nonneg_right (strictMono_levelProfile.monotone (hL b hb)) (by norm_num)).trans
      (h.profile_bounds hx hb (S b)).1
  have h2 : (x+t*b+e)*M ≤ 4*U :=
    mul_le_mul (by linarith [hx.2, (abs_le.mp (abs_scaled_le h hb)).2, h.T_le, he.2])
      hU hM.le (by norm_num)
  exact div_le_div₀ (h.profile_pos hx hb _).le h1 (mul_pos (h.translated_pos hx.1 hb he.1) hM) h2


end StrictPolya
end
end

/-! ## The continued multiplier and its reciprocal phases -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 550000

/-- A single summand of the continued reciprocal, without its coefficient. -/
def continuedTerm (σ : ℝ) (w : ℂ) := Complex.exp (-(σ:ℂ)*w)

/-- Entire denominator of the complexified reciprocal profile. -/
def complexMixture (w : ℂ) : ℂ :=
  ↑(0.938:ℝ) * continuedTerm 0.35 w + ↑(0.062:ℝ) * continuedTerm 2 w

def continuedProfile (w : ℂ) : ℂ := (complexMixture w)⁻¹

/-- Angular, cutoff and majorant factors are kept separate from the radial argument. -/
def continuedSymbol (a M : ℝ) (w : ℂ) : ℂ := ↑(a/M) * continuedProfile w

theorem continuedTerm_re (σ : ℝ) (w : ℂ) :
    (continuedTerm σ w).re = exp (-σ*w.re) * cos (σ*(-w.im)) := by
  rw [continuedTerm, Complex.exp_re]
  simp [Complex.mul_re,Complex.mul_im]

theorem continuedTerm_im (σ : ℝ) (w : ℂ) :
    (continuedTerm σ w).im = exp (-σ*w.re) * sin (σ*(-w.im)) := by
  rw [continuedTerm, Complex.exp_im]
  simp [Complex.mul_re,Complex.mul_im]

theorem continuedTerm_real (σ s : ℝ) :
    continuedTerm σ s = exp (-σ*s) := by
  rw [continuedTerm, Complex.ofReal_exp]
  push_cast
  rfl

theorem continuedProfile_real (s : ℝ) : continuedProfile s = levelProfile s := by
  rw [continuedProfile, complexMixture, continuedTerm_real, continuedTerm_real, levelProfile]
  push_cast
  rfl

theorem analytic_complexMixture (w : ℂ) : AnalyticAt ℂ complexMixture w := by
  unfold complexMixture continuedTerm
  fun_prop

variable {θ σ s : ℝ} {w z : ℂ}

theorem continuedTerm_rotate (σ θ : ℝ) (w : ℂ) :
    (continuedTerm σ w * Complex.exp (↑(-θ:ℝ) * Complex.I)).re =
      exp (-σ*w.re) * cos (σ*(-w.im)-θ) := by
  rw [Complex.mul_re, continuedTerm_re, continuedTerm_im,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, cos_neg, sin_neg, cos_sub]
  ring

theorem complexMixture_norm_lower (w : ℂ) :
    cos (0.825*(-w.im)) / levelProfile w.re ≤ ‖complexMixture w‖ := by
  have h := Complex.re_le_norm
    (complexMixture w * Complex.exp (↑(-(1.175*(-w.im)):ℝ) * Complex.I))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h
  refine le_trans ?_ h
  rw [complexMixture, add_mul, mul_assoc, mul_assoc, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, continuedTerm_rotate, continuedTerm_rotate,
    show 0.35 * -w.im - 1.175 * -w.im = -(0.825 * -w.im) by ring, cos_neg,
    show 2 * -w.im - 1.175 * -w.im = 0.825 * -w.im by ring,
    levelProfile, div_inv_eq_mul]
  exact le_of_eq (by ring)

theorem complexMixture_ne_zero (hθ : -w.im ∈ Icc (0:ℝ) (2.357/2)) :
    complexMixture w ≠ 0 := by
  have hc : 0 < cos (0.825 * -w.im) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,pi_pos],by linarith [hθ.2,pi_gt_d20]⟩
  exact norm_pos_iff.mp ((div_pos hc (levelProfile_pos w.re)).trans_le (complexMixture_norm_lower w))

theorem analytic_continuedProfile (hθ : -w.im ∈ Icc (0:ℝ) (2.357/2)) :
    AnalyticAt ℂ continuedProfile w :=
  (analytic_complexMixture w).inv (complexMixture_ne_zero hθ)

theorem reciprocal_phase_lower (hθ : θ ∈ Icc (0:ℝ) 2.357) (hz : 0 ≤ z.im) :
    (z.re - 2*z.im) * sin θ ≤ z.re * sin θ + z.im * cos θ := by
  have h := neg_cos_le_two_sin hθ
  linarith only [mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h) hz]

theorem reciprocal_phase_positive (hθ : θ ∈ Icc (0:ℝ) 2.357) (hz : 0 < z.im)
    (hz' : 2*z.im < z.re) :
    0 < z.re * sin θ + z.im * cos θ := by
  rcases hθ.1.eq_or_lt with h0|h0
  · simpa [← h0] using hz
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hz')
    (sin_pos_of_pos_of_lt_pi h0 (by linarith [hθ.2,pi_gt_d20])))
    (reciprocal_phase_lower hθ hz.le)

theorem continuedTerm_mul_im (z w : ℂ) (σ : ℝ) :
    (z * continuedTerm σ w).im = exp (-σ*w.re) *
      (z.re * sin (σ*(-w.im)) + z.im * cos (σ*(-w.im))) := by
  rw [Complex.mul_im, continuedTerm_re, continuedTerm_im]
  ring

theorem complexMixture_mul_im (z w : ℂ) :
    (z * complexMixture w).im = 0.938 * (z * continuedTerm 0.35 w).im +
      0.062 * (z * continuedTerm 2 w).im := by
  rw [complexMixture, mul_add, mul_left_comm z, mul_left_comm z, Complex.add_im,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul]

theorem complexMixture_mul_im_pos (hθ : -w.im ∈ Icc (0:ℝ) (2.357/2)) (hz : 0 < z.im)
    (hz' : 2*z.im < z.re) : 0 < (z * complexMixture w).im := by
  have h (σ : ℝ) (hσ : σ ∈ Icc (0:ℝ) 2) : 0 < (z * continuedTerm σ w).im := by
    rw [continuedTerm_mul_im]
    refine mul_pos (exp_pos _) (reciprocal_phase_positive ⟨mul_nonneg hσ.1 hθ.1, ?_⟩ hz hz')
    linarith only [mul_le_mul hσ.2 hθ.2 hθ.1 (by norm_num)]
  rw [complexMixture_mul_im]
  exact add_pos (mul_pos (by norm_num) (h _ (by norm_num))) (mul_pos (by norm_num) (h _ (by norm_num)))

theorem continuedSymbol_div_im (z w : ℂ) (a M : ℝ) :
    (z / continuedSymbol a M w).im = (M/a) * (z * complexMixture w).im := by
  rw [continuedSymbol, continuedProfile, div_eq_mul_inv, mul_inv, inv_inv, ← mul_assoc,
    ← Complex.ofReal_inv, inv_div, mul_comm z, mul_assoc, Complex.im_ofReal_mul]

theorem continuedSymbol_div_im_pos {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hθ : -w.im ∈ Icc (0:ℝ) (2.357/2)) (hz : 0 < z.im) (hz' : 2*z.im < z.re) :
    0 < (z / continuedSymbol a M w).im := by
  rw [continuedSymbol_div_im]
  exact mul_pos (div_pos hM ha) (complexMixture_mul_im_pos hθ hz hz')


end StrictPolya
end
end

/-! ## Reciprocal lower bound on the parabolic contour -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 600000

namespace HeadData

variable {t T c x e b s σ r a M : ℝ} {z w : ℂ}

theorem phase_range (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) (he : e ∈ Icc (-0.00025:ℝ) 0.00025)
    {y : ℝ} (hy : y ∈ Icc 0 (parabolicHeight t b))
    (hw : -w.im = 2*y*(x+t*b+e)) :
    -w.im ∈ Icc (0:ℝ) (2.357/2) := by
  have h1 := h.phase_closed hx hb (σ:=2) (by norm_num) he hy
  rw [hw]
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

theorem term_im_lower (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) (he : e ∈ Icc (-0.00025:ℝ) 0.00025)
    (hw : -w.im = 2*parabolicHeight t b*(x+t*b+e))
    (hs : w.re ≤ s + parabolicHeight t b ^ 2)
    (hz : 0 ≤ z.im) (hr : 0 ≤ r) (hrz : r ≤ z.re-2*z.im) (hσ : σ ∈ Icc (0:ℝ) 2) :
    r * (2*parabolicHeight t b*(x+t*b+e)) * (parabolicCoeff σ t b x * exp (-σ*s)) ≤
      (z * continuedTerm σ w).im := by
  let θ := 2*σ*parabolicHeight t b*(x+t*b+e)
  have heq : σ*(-w.im) = θ := by rw [hw]; unfold θ; ring
  have hp : θ ∈ Icc (0:ℝ) 2.357 := h.phase_closed hx hb hσ he (right_mem_Icc.mpr (h.height hb).1)
  have hl : 0 ≤ sinc (σ * parabolicPhase t b x) :=
    (phase_sinc_pos (h.phase_sigma hx hb hσ)).le
  have h1 : exp (-σ*(s+parabolicHeight t b ^ 2)) ≤ exp (-σ*w.re) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hσ.1))
  have h2 : sinc (σ * parabolicPhase t b x) * θ ≤ sin θ := h.sine_lower hx hb hσ he
  have h3 : r * (sinc (σ * parabolicPhase t b x) * θ) ≤
      z.re * sin θ + z.im * cos θ :=
    (mul_le_mul hrz h2 (mul_nonneg hl hp.1) (hr.trans hrz)).trans (reciprocal_phase_lower hp hz)
  rw [continuedTerm_mul_im, heq]
  refine le_trans ?_ (mul_le_mul h1 h3 (mul_nonneg hr (mul_nonneg hl hp.1)) (exp_pos _).le)
  rw [parabolicCoeff, mul_add (-σ), exp_add]
  unfold θ
  exact le_of_eq (by ring)

theorem symbol_im_lower (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Icc (-1:ℝ) 1) (he : e ∈ Icc (-0.00025:ℝ) 0.00025)
    (hw : -w.im = 2*parabolicHeight t b*(x+t*b+e))
    (hs : w.re ≤ s + parabolicHeight t b ^ 2)
    (hz : 0 ≤ z.im) (hr : 0 ≤ r) (hrz : r ≤ z.re-2*z.im)
    (ha : a ∈ Ioc (0:ℝ) 1) (hM : 0 < M) :
    r * (2*parabolicHeight t b*(x+t*b+e)) * M / parabolicProfile t b x s ≤
      (z / continuedSymbol a M w).im := by
  have hu := h.term_im_lower hx hb he hw hs hz hr hrz (σ:=0.35) (by norm_num)
  have hv := h.term_im_lower hx hb he hw hs hz hr hrz (σ:=2) (by norm_num)
  have hh : 0 ≤ r * (2*parabolicHeight t b*(x+t*b+e)) / parabolicProfile t b x s :=
    div_nonneg (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num) (h.height hb).1)
      (h.translated_pos hx.1 hb he.1).le)) (h.profile_pos hx hb s).le
  have hd : M ≤ M/a := (le_div_iff₀ ha.1).mpr (mul_le_of_le_one_right hM.le ha.2)
  rw [continuedSymbol_div_im, complexMixture_mul_im, mul_comm _ M, mul_div_assoc]
  apply mul_le_mul hd _ hh (div_pos hM ha.1).le
  rw [parabolicProfile, mixedProfile, div_inv_eq_mul]
  linarith only [hu,hv]

theorem parabolic_cost_bound (h : HeadData t T c) (hx : x ∈ Icc c 2.4)
    (hb : b ∈ Ioo (-1:ℝ) 1) (he : -0.00025 ≤ e) (hM : 0 < M) (s : ℝ) :
    let K := shiftKernel (parabolicArc b) * parabolicVelocity b
    ((‖K‖ + K.re)/2) / π /
      (0.9999 * (2*parabolicHeight t b*(x+t*b+e)) * M / parabolicProfile t b x s) ≤
      1 / widthRatio t * (parabolicWeight b * parabolicProfile t b x s / ((x+t*b+e)*M)) := by
  intro K
  have hbc := Ioo_subset_Icc_self hb
  have ht := h.pos
  have hf : 0 < 1-b^2 := by nlinarith [hb.1,hb.2]
  have hp := h.profile_pos hx hbc s
  have hy : 0 < parabolicHeight t b := by rw [parabolicHeight]; positivity
  have hu := h.translated_pos hx.1 hbc he
  calc
    _ ≤ ((parabolicModulus b + K.re)/2) / π /
      (0.9999 * (2*parabolicHeight t b*(x+t*b+e)) * M / parabolicProfile t b x s) := by
        gcongr
        exact parabolicArc_kernel_le b
    _ = _ := by
      dsimp [K]
      rw [parabolicWeight, widthRatio, parabolicHeight]
      field_simp
      ring

end HeadData

end StrictPolya
end
end

/-! ## Phase and modulus estimates off the head -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 600000

variable {s θ σ r a M : ℝ} {w z : ℂ}

theorem slope_exp_lower (hσ : σ ∈ Icc (0:ℝ) 2) (hs : w.re ≤ s+0.2) :
    0.6 * exp (-σ*s) ≤ exp (-σ*w.re) := by
  have h1 : 0.6 ≤ exp (-σ*0.2) := by linarith [hσ.2,add_one_le_exp (-σ*0.2)]
  calc
    _ ≤ exp (-σ*0.2) * exp (-σ*s) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      linarith only [mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hσ.1)]

theorem offHead_profile_lower (hs : w.re ≤ s+0.2) :
    0.6 / levelProfile s ≤ 1 / levelProfile w.re := by
  rw [levelProfile, levelProfile, div_inv_eq_mul, div_inv_eq_mul]
  linarith only [slope_exp_lower (σ:=0.35) (by norm_num) hs,
    slope_exp_lower (σ:=2) (by norm_num) hs]

theorem offHead_modulus (hθ : -w.im ∈ Icc (0:ℝ) 0.62) (hs : w.re ≤ s+0.2) :
    ‖continuedProfile w‖ ≤ 3 * levelProfile s := by
  have hc : 0.8 ≤ cos (0.825 * -w.im) := by
    apply le_trans _ one_sub_sq_div_two_le_cos
    nlinarith [hθ.1,hθ.2]
  have hf := levelProfile_pos s
  have hg := levelProfile_pos w.re
  have h1 : 1 / (3 * levelProfile s) ≤ 0.8 * (0.6 / levelProfile s) := by
    field_simp; norm_num
  have h2 : 0.8 * (0.6 / levelProfile s) ≤ cos (0.825*(-w.im)) / levelProfile w.re := by
    calc
      _ ≤ cos (0.825*(-w.im)) * (1 / levelProfile w.re) :=
        mul_le_mul hc (offHead_profile_lower hs) (by positivity) (by linarith)
      _ = _ := by ring
  have h3 := (h1.trans h2).trans (complexMixture_norm_lower w)
  have hp : 0 < ‖complexMixture w‖ := lt_of_lt_of_le (by positivity) h3
  rw [continuedProfile,norm_inv,inv_le_iff_one_le_mul₀ hp,mul_comm]
  exact (div_le_iff₀ (by positivity)).mp h3

theorem offHead_symbol_norm (hθ : -w.im ∈ Icc (0:ℝ) 0.62) (hs : w.re ≤ s+0.2)
    (hM : 3 * levelProfile s ≤ M) (ha : a ∈ Icc (0:ℝ) 1) :
    ‖continuedSymbol a M w‖ ≤ 1 := by
  have hf := levelProfile_pos s
  have hp : 0 < M := lt_of_lt_of_le (by positivity) hM
  rw [continuedSymbol,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ha.1 hp.le)]
  exact (mul_le_mul_of_nonneg_left ((offHead_modulus hθ hs).trans hM)
    (div_nonneg ha.1 hp.le)).trans (by rw [div_mul_cancel₀ _ hp.ne']; exact ha.2)

theorem offHead_mixture_re (hθ : -w.im ∈ Icc (0:ℝ) 0.62) :
    0 ≤ (complexMixture w).re := by
  have h1 (σ : ℝ) (hσ : σ ∈ Icc (0:ℝ) 2) : 0 ≤ (continuedTerm σ w).re := by
    rw [continuedTerm_re]
    refine mul_nonneg (exp_pos _).le (cos_nonneg_of_mem_Icc ⟨?_,?_⟩)
    · linarith [mul_nonneg hσ.1 hθ.1,pi_pos]
    · linarith [mul_le_mul hσ.2 hθ.2 hθ.1 (by norm_num),pi_gt_d20]
  rw [complexMixture, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact add_nonneg (mul_nonneg (by norm_num) (h1 _ (by norm_num)))
    (mul_nonneg (by norm_num) (h1 _ (by norm_num)))

theorem offHead_sine_lower (hθ : θ ∈ Icc (0:ℝ) 0.62) (hσ : σ ∈ Icc (0.35:ℝ) 2) :
    0.21 * θ ≤ sin (σ*θ) := by
  have hσ' : 0 ≤ σ := by linarith [hσ.1]
  have hq : σ*θ ∈ Icc (0:ℝ) 1.24 :=
    ⟨mul_nonneg hσ' hθ.1, (mul_le_mul hσ.2 hθ.2 hθ.1 (by norm_num)).trans (by norm_num)⟩
  have h1 : 0.6 ≤ sinc 1.24 := by apply sinc_ge_rational <;> norm_num [sinSeries]
  have h2 : sinc 1.24 ≤ sinc (σ*θ) :=
    sinc_antitone ⟨hq.1, by linarith [hq.2,pi_gt_d20]⟩
      ⟨by norm_num,by linarith [pi_gt_d20]⟩ hq.2
  rw [← sinc_mul_eq_sin]
  exact le_trans (by ring_nf; norm_num) (mul_le_mul (h1.trans h2)
    (mul_le_mul_of_nonneg_right hσ.1 hθ.1) (by linarith [hθ.1]) (by linarith))

theorem offHead_im_lower (hθ : -w.im ∈ Icc (0:ℝ) 0.62) :
    0.21*(-w.im) / levelProfile w.re ≤ (complexMixture w).im := by
  have h1 := mul_le_mul_of_nonneg_left
    (offHead_sine_lower hθ (σ:=0.35) (by norm_num)) (exp_pos (-0.35*w.re)).le
  have h2 := mul_le_mul_of_nonneg_left
    (offHead_sine_lower hθ (σ:=2) (by norm_num)) (exp_pos (-2*w.re)).le
  rw [levelProfile,div_inv_eq_mul,complexMixture,Complex.add_im,
    Complex.im_ofReal_mul,Complex.im_ofReal_mul,continuedTerm_im,continuedTerm_im]
  linarith only [h1,h2]


theorem offHead_symbol_div_re (hθ : -w.im ∈ Icc (0:ℝ) 0.62)
    (ha : 0 ≤ a) (hM : 0 ≤ M) :
    0 ≤ (1 / continuedSymbol a M w).re := by
  rw [one_div,continuedSymbol,continuedProfile,mul_inv,inv_inv,← Complex.ofReal_inv,
    Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (offHead_mixture_re hθ)

theorem offHead_symbol_div_im (hθ : -w.im ∈ Icc (0:ℝ) 0.62) (hs : w.re ≤ s+0.2)
    (hM : 3 * levelProfile s ≤ M) (ha : a ∈ Ioc (0:ℝ) 1)
    (hz : 0 ≤ z.im) (hz' : 0 ≤ z.re) :
    z.re * (0.21 * -w.im) ≤ (z / continuedSymbol a M w).im := by
  have hf := levelProfile_pos s
  have hg := levelProfile_pos w.re
  have hp : 0 < M := lt_of_lt_of_le (by positivity) hM
  have h1 : levelProfile w.re ≤ M / a := by
    have he := offHead_profile_lower hs
    rw [div_le_div_iff₀ hf hg] at he
    exact le_trans (by linarith only [he,hg,hM])
      ((le_div_iff₀ ha.1).mpr (mul_le_of_le_one_right hp.le ha.2))
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 0.21) hθ.1
  rw [continuedSymbol_div_im, Complex.mul_im]
  calc
    _ = levelProfile w.re * (z.re * (0.21 * -w.im / levelProfile w.re)) := by
      field_simp
    _ ≤ _ := mul_le_mul h1
      ((mul_le_mul_of_nonneg_left (offHead_im_lower hθ) hz').trans
        (le_add_of_nonneg_right (mul_nonneg hz (offHead_mixture_re hθ))))
      (mul_nonneg hz' (div_nonneg hn hg.le)) (div_pos hp ha.1).le


end StrictPolya
end
end

/-! ## Outer Arc -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 700000


def ellipseRatio (d : ℕ) : ℝ := 0.60 / √(d : ℝ)

def lateCoefficient (d : ℕ) : ℝ := 0.1 / (d:ℝ)^3

def lateWeight (d : ℕ) : ℝ := 10^5 * (d:ℝ)^3

def earlyWeight (j : ℕ) : ℝ := 10^5 / (0.94:ℝ)^j

variable {d j : ℕ} {x b e q : ℝ}

theorem real_dimension_ge (hd : 100000000 ≤ d) : (100000000:ℝ) ≤ d := by exact_mod_cast hd

theorem sqrt_dimension_ge (hd : 100000000 ≤ d) : (10000:ℝ) ≤ √(d:ℝ) := by
  rw [le_sqrt (by norm_num) (by positivity)]
  convert real_dimension_ge hd using 1
  norm_num

theorem ellipseRatio_mem (hd : 100000000 ≤ d) : ellipseRatio d ∈ Ioc (0:ℝ) 1 := by
  have h := sqrt_dimension_ge hd
  have h' : 0 < √(d:ℝ) := by linarith
  rw [ellipseRatio]
  exact ⟨by positivity, (div_le_iff₀ h').mpr (by linarith)⟩

theorem shiftWidth_beyond_head (hd : 100000000 ≤ d) (hj : 1500 ≤ j) :
    shiftWidth d j < 0.000000000001 := by
  rw [shiftWidth,ite_eq_right (by omega : ¬ j < 50),ite_eq_right (not_lt.mpr hj)]
  have hp : (0.94:ℝ)^(j-50) ≤ 0.94^500 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hs : (1:ℝ) / (d:ℝ)^2 ≤ 1/100000000^2 :=
    one_div_le_one_div_of_le (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (real_dimension_ge hd) _)
  have haux : (0.94:ℝ)^500 ≤ 0.046^10 := by
    rw [show (500:ℕ) = 50*10 by rfl,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left (hp.trans haux) (by norm_num)) hs)
    (by norm_num)

theorem shiftWidth_ge_geom (d j : ℕ) : 0.45 * 0.94^j ≤ shiftWidth d j := by
  have hp : (0.94:ℝ)^j ≤ 0.94^(j-50) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le _ _)
  unfold shiftWidth
  split_ifs
  · linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 0.94) (by norm_num : (0.94:ℝ) ≤ 1) (n:=j)]
  · exact le_trans (mul_le_mul_of_nonneg_left hp (by norm_num)) (le_max_left _ _)
  · exact le_trans (mul_le_mul_of_nonneg_left hp (by norm_num)) (le_add_of_nonneg_right (by positivity))

theorem shiftWidth_ge_dimension (hd : 100000000 ≤ d) (j : ℕ) :
    1 / (d:ℝ)^2 ≤ shiftWidth d j := by
  have hs : (1:ℝ) / (d:ℝ)^2 ≤ 1/100000000^2 :=
    one_div_le_one_div_of_le (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (real_dimension_ge hd) _)
  unfold shiftWidth
  split_ifs
  · exact hs.trans (by norm_num)
  · exact (hs.trans (by norm_num : (1:ℝ)/100000000^2 ≤ 0.00025)).trans (le_max_right _ _)
  · exact le_add_of_nonneg_left (by positivity)

theorem shiftWidth_axis_min (hd : 100000000 ≤ d) (j : ℕ) :
    0.109 < lowerEdge j - shiftWidth d j - 0.00025 := by
  by_cases hj : j < 1500
  · have h := headData_of_index d hj
    linarith [h.c_sub_T, h.le]
  · rw [lowerEdge, ite_eq_right (by omega : ¬ j < 50)]
    linarith [shiftWidth_beyond_head hd (by omega : 1500 ≤ j)]

theorem lateCoefficient_pos (hd : 100000000 ≤ d) : 0 < lateCoefficient d := by
  have hp : 0 < (d:ℝ) := by linarith [real_dimension_ge hd]
  rw [lateCoefficient]
  positivity

theorem lateCoefficient_le (hd : 100000000 ≤ d) : lateCoefficient d ≤ 0.02 := by
  have hp : 0 < (d:ℝ) := by linarith [real_dimension_ge hd]
  rw [lateCoefficient, div_le_iff₀ (by positivity)]
  linarith [pow_le_pow_left₀ (by norm_num) (real_dimension_ge hd) 3]

theorem lateCoefficient_first (hd : 100000000 ≤ d) (j : ℕ) :
    lateCoefficient d ≤ 0.2 * shiftWidth d j := by
  have hp : 0 < (d:ℝ) := by linarith [real_dimension_ge hd]
  rw [lateCoefficient]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shiftWidth_ge_dimension hd j) (by norm_num))
  field_simp
  linarith [real_dimension_ge hd]

theorem lateCoefficient_second (hd : 100000000 ≤ d) (j : ℕ) :
    lateCoefficient d ≤ 0.21 * 2 * shiftWidth d j * ellipseRatio d * 0.109 := by
  have hp : 0 < (d:ℝ) := by linarith [real_dimension_ge hd]
  have he := (ellipseRatio_mem hd).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shiftWidth_ge_dimension hd j) (by norm_num)) he.le) (by norm_num))
  rw [lateCoefficient,ellipseRatio]
  field_simp
  nlinarith [sqrt_dimension_ge hd, sq_sqrt hp.le]

/-- Semicircles on the first list off the head. The ordinate q may be any point below
the arc, so the first two bounds also hold in the interior. -/
theorem first_arc_bounds (hd : 100000000 ≤ d) (hj : 1500 ≤ j)
    (hx : x ∈ Icc (lowerEdge j) 2.4) (hb : b ∈ Icc (-1:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    let t := shiftWidth d j
    let y := t*q
    y^2 ≤ 0.2 ∧ 2*y*(x+t*b) ∈ Icc (0:ℝ) 0.62 ∧
      0.2*t*q ≤ 0.21*(2*y*(x+t*b)) := by
  intro t y
  have ht : 0 < t := shiftWidth_pos d j
  have htu : t < 0.000000000001 := shiftWidth_beyond_head hd hj
  have hy : 0 ≤ y := mul_nonneg ht.le hq.1
  have hy' : y ≤ t := mul_le_of_le_one_right ht.le hq.2
  have hx' : lowerEdge j = 0.58 := by rw [lowerEdge, ite_eq_right (by omega)]
  have hl : 0.57 ≤ x+t*b := by linarith [hx.1,mul_le_mul_of_nonneg_left hb.1 ht.le]
  have hu : x+t*b ≤ 2.41 := by linarith [hx.2,mul_le_mul_of_nonneg_left hb.2 ht.le]
  refine ⟨by nlinarith, ⟨by nlinarith [mul_le_mul_of_nonneg_left hl hy], ?_⟩, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hu hy]
  · change 0.2 * t * q ≤ 0.21 * (2 * (t*q) * (x+t*b))
    linarith only [show 0 ≤ t*q from hy,mul_le_mul_of_nonneg_left hl (show 0 ≤ t*q from hy)]


theorem second_arc_bounds (hd : 100000000 ≤ d) (hx : x ∈ Icc (lowerEdge j) (0.708*√(d:ℝ)))
    (hb : b ∈ Icc (-1:ℝ) 1) (he : e ∈ Icc (-0.00025:ℝ) 0.00025) (hq : q ∈ Icc (0:ℝ) 1) :
    let t := shiftWidth d j
    let y := t*ellipseRatio d*q
    y^2 ≤ 0.2 ∧ 2*y*(x+t*b+e) ∈ Icc (0:ℝ) 0.62 ∧
      lateCoefficient d*q ≤ 0.21*(2*y*(x+t*b+e)) := by
  intro t y
  have ht : 0 < t := shiftWidth_pos d j
  have htu : t ≤ 0.7204 := (shiftWidth_le_cap d j).trans (shiftCap_le hd j)
  have hp := sqrt_dimension_ge hd
  have hs : 0 < √(d:ℝ) := by linarith
  have he' := (ellipseRatio_mem hd).1
  have hy : 0 ≤ y := mul_nonneg (mul_nonneg ht.le he'.le) hq.1
  have hy' : y ≤ t*ellipseRatio d := mul_le_of_le_one_right (mul_nonneg ht.le he'.le) hq.2
  have hl : 0.109 ≤ x+t*b+e := by
    have hl' : 0.109 < lowerEdge j - t - 0.00025 := shiftWidth_axis_min hd j
    linarith [hx.1,he.1,mul_le_mul_of_nonneg_left hb.1 ht.le]
  have hu : x+t*b+e ≤ 0.709*√(d:ℝ) := by
    linarith [hx.2,he.2,mul_le_mul_of_nonneg_left hb.2 ht.le]
  have hyu : y*√(d:ℝ) ≤ 0.433 := by
    refine le_trans (mul_le_mul_of_nonneg_right hy' hs.le) ?_
    rw [ellipseRatio,mul_assoc,div_mul_cancel₀ _ hs.ne']
    linarith
  have hyb : y ≤ 0.433 := by nlinarith
  refine ⟨by nlinarith, ⟨by nlinarith [mul_le_mul_of_nonneg_left hl hy], ?_⟩, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hu hy]
  · have h1 : lateCoefficient d*q ≤ 0.21*2*y*0.109 := by
      simpa only [y,mul_assoc,mul_left_comm,mul_comm] using
        mul_le_mul_of_nonneg_right (lateCoefficient_second hd j) hq.1
    linarith only [h1, mul_le_mul_of_nonneg_left hl hy]

theorem central_arc_bounds (hd : 100000000 ≤ d) (hq : q ∈ Icc (0:ℝ) 1) :
    0.1*q ∈ Icc (0:ℝ) 0.62 ∧ lateCoefficient d*q ≤ 0.21*(0.1*q) := by
  exact ⟨⟨by linarith [hq.1],by linarith [hq.2]⟩,
    by linarith [mul_le_mul_of_nonneg_right (lateCoefficient_le hd) hq.1,hq.1]⟩

theorem earlyWeight_dominates (d j : ℕ) :
    100 / (0.9999 * (0.2 * shiftWidth d j)) ≤ earlyWeight j := by
  have h := shiftWidth_pos d j
  rw [earlyWeight,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [shiftWidth_ge_geom d j]

theorem lateWeight_dominates (hd : 100000000 ≤ d) :
    100 / (0.9999 * lateCoefficient d) ≤ lateWeight d := by
  have hp : 0 < (d:ℝ) := by linarith [real_dimension_ge hd]
  rw [lateWeight,lateCoefficient]
  field_simp
  norm_num

/-- The sixth power cancels the degeneracy of the imaginary part at the arc
endpoints. The constant bound on the resulting integrand suffices here. -/
theorem outer_cost_bound {a θ r : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hθ : θ ∈ Icc 0 π) (hr : 0 < r) :
    let K := shiftKernel (deformedArc a θ) * deformedVelocity a θ
    ((‖K‖ + K.re)/2) / (0.9999 * r * sin θ) ≤ 100 / (0.9999 * r) := by
  intro K
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hk : ‖K‖ ≤ 100 * sin θ ^ 6 := deformedArc_kernel_le ha hθ
  have ht : sin θ ^ 6 ≤ sin θ := pow_le_of_le_one hs (sin_le_one θ) (by decide)
  rcases hs.eq_or_lt with h0|h0
  · rw [← h0,mul_zero,div_zero]
    positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (‖K‖ + K.re) / 2 ≤ 100 * sin θ := by linarith [Complex.re_le_norm K]
    linarith only [mul_le_mul_of_nonneg_right h1 hr.le]


end StrictPolya
end
end
