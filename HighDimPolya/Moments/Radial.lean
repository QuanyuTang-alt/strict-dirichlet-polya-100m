/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Basics.RadialDensity
public import HighDimPolya.Operators.Commutators
import Mathlib.Tactic

/-! # Radial symbol, correlations and the variance lower bound -/

/-! ## Radial multiplier and its Gaussian integrability -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-- The scalar symbol g at t=0. -/
def radialSymbol (d : ℕ) (ξ : Ambient d) : ℝ := profile ((d:ℝ)/2 - ‖ξ‖^2)

lemma radialSymbol_pos (d : ℕ) (ξ : Ambient d) : 0 < radialSymbol d ξ := profile_pos _
lemma radialSymbol_continuous (d : ℕ) : Continuous (radialSymbol d) :=
  continuous_profile.comp (continuous_const.sub (continuous_norm.pow 2))

lemma radialSymbol_le (d : ℕ) (ξ : Ambient d) : radialSymbol d ξ ≤ profile ((d:ℝ)/2) :=
  strictMono_profile.monotone (sub_le_self _ (sq_nonneg _))

lemma integrable_gaussian_norm (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : Ambient d => Real.exp (-b * ‖ξ‖^2)) (angularFrequencyMeasure d) := by
  have hi : Integrable (fun ξ : Ambient d => Real.exp (-b * ‖ξ‖^2)) volume :=
    Integrable.of_integral_ne_zero (by rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]; positivity)
  rw [angularFrequencyMeasure]
  exact hi.smul_measure ENNReal.ofReal_ne_top

lemma integrable_radialSymbol (d : ℕ) : Integrable (radialSymbol d) (angularFrequencyMeasure d) := by
  refine ((integrable_gaussian_norm d (by norm_num : (0:ℝ) < 4)).const_mul
    (Real.exp (4*((d:ℝ)/2)))).mono' (radialSymbol_continuous d).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (radialSymbol_pos d ξ).le]
  have hh := profile_le_exp ((d:ℝ)/2-‖ξ‖^2)
  have he : Real.exp (4*((d:ℝ)/2-‖ξ‖^2)) =
      Real.exp (4*((d:ℝ)/2)) * Real.exp (-4*‖ξ‖^2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  exact hh.trans_eq he

lemma integrable_radialSymbol_sq (d : ℕ) :
    Integrable (fun ξ => radialSymbol d ξ ^ 2) (angularFrequencyMeasure d) := by
  refine ((integrable_gaussian_norm d (by norm_num : (0:ℝ) < 8)).const_mul
    (Real.exp (8*((d:ℝ)/2)))).mono' ((radialSymbol_continuous d).pow 2).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hh := pow_le_pow_left₀ (profile_pos _).le (profile_le_exp ((d:ℝ)/2-‖ξ‖^2)) 2
  have he : Real.exp (4*((d:ℝ)/2-‖ξ‖^2))^2 =
      Real.exp (8*((d:ℝ)/2)) * Real.exp (-8*‖ξ‖^2) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  exact hh.trans_eq he

lemma radialSymbol_complex_memLp_two (d : ℕ) :
    MemLp (fun ξ => (radialSymbol d ξ : ℂ)) 2 (angularFrequencyMeasure d) := by
  apply (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp (radialSymbol_continuous d)).aestronglyMeasurable).mpr
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] using integrable_radialSymbol_sq d

lemma radialSymbol_complex_memLp_top (d : ℕ) :
    MemLp (fun ξ => (radialSymbol d ξ : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound (Complex.continuous_ofReal.comp (radialSymbol_continuous d)).aestronglyMeasurable
    (profile ((d:ℝ)/2))
  apply Filter.Eventually.of_forall
  intro ξ
  change ‖(radialSymbol d ξ : ℂ)‖ ≤ profile ((d:ℝ)/2)
  rw [Complex.norm_real, Real.norm_of_nonneg (radialSymbol_pos d ξ).le]
  exact radialSymbol_le d ξ

/-- The radial symbol, as an actual bounded multiplier. -/
def radialSymbolTop (d : ℕ) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (radialSymbol_complex_memLp_top d).toLp (fun ξ => (radialSymbol d ξ : ℂ))

lemma radialSymbolTop_coeFn (d : ℕ) :
    (radialSymbolTop d : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (radialSymbol d ξ : ℂ) :=
  (radialSymbol_complex_memLp_top d).coeFn_toLp

/-- Exact free radial mass normalization in angular frequencies. -/
lemma integral_radialSymbol_sq {d : ℕ} (hd : 0 < d) :
    (∫ ξ, radialSymbol d ξ^2 ∂angularFrequencyMeasure d) =
      (unitBallVolume d * ((d:ℝ)/2)^((d:ℝ)/2) / (2*Real.pi)^d) *
        radialProfileSquare ((d:ℝ)/2) := by
  have he := angular_integral_radialDensity hd (fun s => profile (-s)^2)
  dsimp only at he
  change _ = _ at he
  have ht : (fun ξ : Ambient d => profile (-(‖ξ‖^2-(d:ℝ)/2))^2) =
      fun ξ => radialSymbol d ξ^2 := by
    funext ξ
    rw [neg_sub]
    rfl
  rw [ht] at he
  exact he

/-- The shifted radial square-profile remains genuinely integrable. -/
lemma integrable_shifted_radialSymbol_sq (d : ℕ) (a : ℝ) :
    Integrable (fun ξ : Ambient d => profile ((d:ℝ)/2 - ‖ξ‖^2-a)^2) (angularFrequencyMeasure d) := by
  refine ((integrable_gaussian_norm d (by norm_num : (0:ℝ) < 8)).const_mul
    (Real.exp (8*((d:ℝ)/2-a)))).mono'
    ((continuous_profile.comp ((continuous_const.sub (continuous_norm.pow 2)).sub continuous_const)).pow 2).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  change ‖profile ((d:ℝ)/2 - ‖ξ‖^2-a)^2‖ ≤ Real.exp (8*((d:ℝ)/2-a)) * Real.exp (-8*‖ξ‖^2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hh := pow_le_pow_left₀ (profile_pos _).le (profile_le_exp ((d:ℝ)/2-‖ξ‖^2-a)) 2
  have he : Real.exp (4*((d:ℝ)/2-‖ξ‖^2-a))^2 =
      Real.exp (8*((d:ℝ)/2-a)) * Real.exp (-8*‖ξ‖^2) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  exact hh.trans_eq he

lemma integral_shifted_radialSymbol_sq {d : ℕ} (hd : 0 < d) (a : ℝ) :
    (∫ ξ : Ambient d, profile ((d:ℝ)/2 - ‖ξ‖^2-a)^2 ∂angularFrequencyMeasure d) =
      (unitBallVolume d * ((d:ℝ)/2)^((d:ℝ)/2) / (2*Real.pi)^d) *
        radialProfileSquareShift ((d:ℝ)/2) a := by
  have he := angular_integral_radialDensity hd (fun s => profile (-s-a)^2)
  dsimp only at he
  have ht : (fun ξ : Ambient d => profile (-(‖ξ‖^2-(d:ℝ)/2)-a)^2) =
      fun ξ => profile ((d:ℝ)/2-‖ξ‖^2-a)^2 := by
    funext ξ
    rw [neg_sub]
  rw [ht] at he
  exact he

/-- The same symbol as an actual square-integrable class. -/
def radialSymbolTwo (d : ℕ) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  (radialSymbol_complex_memLp_two d).toLp (fun ξ => (radialSymbol d ξ : ℂ))

lemma radialSymbolTwo_coeFn (d : ℕ) :
    (radialSymbolTwo d : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (radialSymbol d ξ : ℂ) :=
  (radialSymbol_complex_memLp_two d).coeFn_toLp

lemma radialSymbolTwo_eq_top (d : ℕ) :
    (radialSymbolTwo d : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] radialSymbolTop d :=
  (radialSymbolTwo_coeFn d).trans (radialSymbolTop_coeFn d).symm

end HighDimPolya

end
end

/-! ## Dimension-independent radial envelopes for the profile derivative -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma profileSlope_le_exp (x : ℝ) : profileSlope x ≤ Real.exp (4*x) := by
  unfold profileSlope
  apply (div_le_iff₀ (by positivity : 0 < 1+Real.exp (4*x))).mpr
  nlinarith only [(Real.exp_pos (4*x)).le, sq_nonneg (Real.exp (4*x))]

lemma continuous_profileSlope : Continuous profileSlope :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_profileSlope x).continuousAt)

def slopeRadialEnvelope (s : ℝ) : ℝ :=
  if s ≤ 0 then Real.exp (s/2) else Real.exp (-7*s)

def slopeRadiusEnvelope (s : ℝ) : ℝ :=
  if s ≤ 0 then Real.exp (s/2) else 2*Real.exp (-6*s)

lemma slopeRadialEnvelope_nonneg (s : ℝ) : 0 ≤ slopeRadialEnvelope s := by
  unfold slopeRadialEnvelope
  split <;> positivity

lemma slopeRadiusEnvelope_nonneg (s : ℝ) : 0 ≤ slopeRadiusEnvelope s := by
  unfold slopeRadiusEnvelope
  split <;> positivity

lemma radialDensity_slope_sq_le {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    radialDensity p s * profileSlope (-s)^2 ≤ slopeRadialEnvelope s := by
  have hρ := (radialDensity_bounds hp s).2
  by_cases hs : s ≤ 0
  · rw [slopeRadialEnvelope, ite_eq_left hs]
    rw [ite_eq_left hs] at hρ
    have hf : profileSlope (-s)^2 ≤ 1 := by
      have hh := pow_le_pow_left₀ (profileSlope_pos _).le (profileSlope_lt_one (-s)).le 2
      simpa only [one_pow] using hh
    calc _ ≤ Real.exp (s/2) * 1 := mul_le_mul hρ hf (sq_nonneg _) (Real.exp_pos _).le
         _ = _ := mul_one _
  · rw [slopeRadialEnvelope, ite_eq_right hs]
    rw [ite_eq_right hs] at hρ
    have hf := pow_le_pow_left₀ (profileSlope_pos _).le (profileSlope_le_exp (-s)) 2
    calc _ ≤ Real.exp s * Real.exp (4*(-s))^2 := mul_le_mul hρ hf (sq_nonneg _) (Real.exp_pos _).le
         _ = _ := by rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma radialDensity_radius_slope_sq_le {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    radialDensity p s * ((p+s)*profileSlope (-s)^2) ≤ p*slopeRadiusEnvelope s := by
  have hp0 : 0 < p := by linarith only [hp]
  have hρ := (radialDensity_bounds hp s).1
  by_cases hs : s ≤ 0
  · rw [slopeRadiusEnvelope, ite_eq_left hs]
    have hh := radialDensity_slope_sq_le hp s
    rw [slopeRadialEnvelope, ite_eq_left hs] at hh
    calc _ = (p+s)*(radialDensity p s * profileSlope (-s)^2) := by ring
         _ ≤ p*(radialDensity p s * profileSlope (-s)^2) :=
           mul_le_mul_of_nonneg_right (by linarith only [hs]) (mul_nonneg hρ (sq_nonneg _))
         _ ≤ _ := mul_le_mul_of_nonneg_left hh hp0.le
  · have hs0 : 0 ≤ s := (lt_of_not_ge hs).le
    rw [slopeRadiusEnvelope, ite_eq_right hs]
    have hh := radialDensity_slope_sq_le hp s
    rw [slopeRadialEnvelope, ite_eq_right hs] at hh
    have he : p+s ≤ 2*p*Real.exp s := by
      have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) hp0.le
      have hsp : s ≤ p*s := by nlinarith only [hp, hs0]
      have hn := mul_nonneg hp0.le (Real.exp_pos s).le
      nlinarith only [hm, hsp, hn]
    calc _ = (p+s)*(radialDensity p s * profileSlope (-s)^2) := by ring
         _ ≤ (p+s)*Real.exp (-7*s) := mul_le_mul_of_nonneg_left hh (add_nonneg hp0.le hs0)
         _ ≤ (2*p*Real.exp s)*Real.exp (-7*s) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
         _ = (2*p)*(Real.exp s*Real.exp (-7*s)) := by ring
         _ = _ := by rw [← Real.exp_add, show s + -7*s = -6*s by ring]; ring

lemma integrable_slopeRadialEnvelope : Integrable slopeRadialEnvelope := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · have hi := integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/2) 0
    apply hi.congr_fun _ measurableSet_Iic
    intro s hs
    simp only [slopeRadialEnvelope, ite_eq_left (show s ≤ 0 from hs)]
    congr 1
    ring
  · have hi := integrableOn_exp_mul_Ioi (by norm_num : (-7:ℝ) < 0) 0
    apply hi.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [slopeRadialEnvelope, ite_eq_right (not_le.mpr (show 0 < s from hs))]

lemma integrable_slopeRadiusEnvelope : Integrable slopeRadiusEnvelope := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · have hi := integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/2) 0
    apply hi.congr_fun _ measurableSet_Iic
    intro s hs
    simp only [slopeRadiusEnvelope, ite_eq_left (show s ≤ 0 from hs)]
    congr 1
    ring
  · have hi : IntegrableOn (fun s : ℝ => 2*Real.exp (-6*s)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-6:ℝ) < 0) 0).const_mul 2
    apply hi.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [slopeRadiusEnvelope, ite_eq_right (not_le.mpr (show 0 < s from hs))]

end HighDimPolya

end
end

/-! ## Fractional profile derivative and its exponential control -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set

def fractionalProfile (θ x : ℝ) : ℝ := profile x^θ

def fractionalProfileSlope (θ x : ℝ) : ℝ := θ*profile x^(θ-1)*profileSlope x

lemma hasDerivAt_fractionalProfile (θ x : ℝ) :
    HasDerivAt (fractionalProfile θ) (fractionalProfileSlope θ x) x := by
  convert (hasDerivAt_profile x).rpow_const (Or.inl (profile_pos x).ne') using 1
  · rfl
  · unfold fractionalProfileSlope
    ring

lemma continuous_fractionalProfile (θ : ℝ) : Continuous (fractionalProfile θ) :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_fractionalProfile θ x).continuousAt)

lemma fractionalProfileSlope_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) : 0 ≤ fractionalProfileSlope θ x :=
  mul_nonneg (mul_nonneg hθ (Real.rpow_pos_of_pos (profile_pos x) _).le) (profileSlope_pos x).le

lemma fractionalProfileSlope_le_four {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) :
    fractionalProfileSlope θ x ≤ 4*θ*fractionalProfile θ x := by
  have hh := mul_le_mul_of_nonneg_left (profileSlope_le_four_profile x)
    (mul_nonneg hθ (Real.rpow_pos_of_pos (profile_pos x) (θ-1)).le)
  have he : profile x^(θ-1)*profile x=profile x^θ := by
    rw [← Real.rpow_add_one (profile_pos x).ne' (θ-1)]
    congr 1
    ring
  unfold fractionalProfileSlope fractionalProfile
  calc _ ≤ θ*profile x^(θ-1)*(4*profile x) := hh
       _ = 4*θ*(profile x^(θ-1)*profile x) := by ring
       _ = _ := by rw [he]

lemma fractionalProfileSlope_le_exp {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) :
    fractionalProfileSlope θ x ≤ 4*θ*Real.exp (4*θ*x) := by
  have hp := Real.rpow_le_rpow (profile_pos x).le (profile_le_exp x) hθ
  rw [← Real.exp_mul] at hp
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*θ by positivity)
  have he : (4*x)*θ=4*θ*x := by ring
  rw [he] at hh
  exact (fractionalProfileSlope_le_four hθ x).trans hh

lemma fractionalProfileSlope_le_one {θ : ℝ} (hθ : θ ∈ Icc 0 1) (x : ℝ) :
    fractionalProfileSlope θ x ≤ 4*θ := by
  by_cases hx : profile x ≤ 1
  · have hh := Real.rpow_le_rpow (profile_pos x).le hx hθ.1
    rw [Real.one_rpow] at hh
    have hm := mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hθ.1)
    exact (fractionalProfileSlope_le_four hθ.1 x).trans (by simpa only [fractionalProfile, mul_one] using hm)
  · have hh := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1)
      (le_of_not_ge hx) (show θ-1 ≤ 0 by linarith only [hθ.2])
    rw [Real.one_rpow] at hh
    have hm := mul_le_mul hh (profileSlope_lt_one x).le (profileSlope_pos x).le (by norm_num : (0:ℝ) ≤ 1)
    have hm' := mul_le_mul_of_nonneg_left hm hθ.1
    unfold fractionalProfileSlope
    nlinarith only [hm', hθ.1]

lemma fractionalProfileSlope_le_min {θ : ℝ} (hθ : θ ∈ Icc 0 1) (x : ℝ) :
    fractionalProfileSlope θ x ≤ 4*θ*min 1 (fractionalProfile θ x) := by
  by_cases hx : fractionalProfile θ x ≤ 1
  · rw [min_eq_right hx]
    exact fractionalProfileSlope_le_four hθ.1 x
  · rw [min_eq_left (le_of_not_ge hx), mul_one]
    exact fractionalProfileSlope_le_one hθ x

lemma fractionalProfile_monotone {θ : ℝ} (hθ : 0 ≤ θ) : Monotone (fractionalProfile θ) := by
  intro x y hxy
  exact Real.rpow_le_rpow (profile_pos x).le (strictMono_profile.monotone hxy) hθ

end HighDimPolya

end
end

/-! ## Exact radial directional second moments in angular frequencies

This supplies the rotation-invariant second-moment identity needed
for the small-translation scalar commutator estimate. -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace

lemma angular_integral_comp_isometry {d : ℕ} (e : Ambient d ≃ₗᵢ[ℝ] Ambient d)
    (f : Ambient d → ℝ) :
    (∫ ξ, f (e ξ) ∂angularFrequencyMeasure d) = ∫ ξ, f ξ ∂angularFrequencyMeasure d := by
  rw [angularFrequencyMeasure, integral_smul_measure, integral_smul_measure]
  congr 1
  exact e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding f

lemma radial_direction_integral_eq_of_norm_eq {d : ℕ} (h : ℝ → ℝ)
    {v w : Ambient d} (hv : ‖v‖ = ‖w‖) :
    (∫ ξ, h (‖ξ‖^2) * (⟪ξ,v⟫_ℝ)^2 ∂angularFrequencyMeasure d) =
      ∫ ξ, h (‖ξ‖^2) * (⟪ξ,w⟫_ℝ)^2 ∂angularFrequencyMeasure d := by
  let e : Ambient d ≃ₗᵢ[ℝ] Ambient d := (ℝ ∙ (v-w))ᗮ.reflection
  have he : e v = w := Submodule.reflection_sub hv
  have hi := angular_integral_comp_isometry e (fun ξ => h (‖ξ‖^2) * (⟪ξ,w⟫_ℝ)^2)
  have hf : (fun ξ => h (‖e ξ‖^2) * (⟪e ξ,w⟫_ℝ)^2) =
      fun ξ => h (‖ξ‖^2) * (⟪ξ,v⟫_ℝ)^2 := by
    funext ξ
    rw [← he, e.inner_map_map, e.norm_map]
  rw [hf] at hi
  exact hi

lemma integrable_radial_direction {d : ℕ} (h : ℝ → ℝ) (hh : Measurable h)
    (hi : Integrable (fun ξ : Ambient d => h (‖ξ‖^2) * ‖ξ‖^2) (angularFrequencyMeasure d))
    (v : Ambient d) :
    Integrable (fun ξ => h (‖ξ‖^2) * (⟪ξ,v⟫_ℝ)^2) (angularFrequencyMeasure d) := by
  refine (hi.norm.const_mul (‖v‖^2)).mono'
    ((hh.comp (continuous_norm.pow 2).measurable).mul
      ((continuous_id.inner continuous_const).pow 2).measurable).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_norm, sq_abs]
  have hc := norm_inner_le_norm (𝕜 := ℝ) ξ v
  rw [Real.norm_eq_abs] at hc
  have hb := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs, mul_pow] at hb
  calc
    |h (‖ξ‖^2)| * (⟪ξ,v⟫_ℝ)^2 ≤ |h (‖ξ‖^2)| * (‖ξ‖^2 * ‖v‖^2) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = ‖v‖^2 * (|h (‖ξ‖^2)| * ‖ξ‖^2) := by ring

/-- The exact spherical second moment, proved by orthogonal changes of
variables and a finite orthonormal-basis sum rather than assumed. -/
lemma radial_direction_second_moment {d : ℕ} (h : ℝ → ℝ) (hh : Measurable h)
    (hi : Integrable (fun ξ : Ambient d => h (‖ξ‖^2) * ‖ξ‖^2) (angularFrequencyMeasure d))
    (v : Ambient d) :
    (d:ℝ) * (∫ ξ, h (‖ξ‖^2) * (⟪ξ,v⟫_ℝ)^2 ∂angularFrequencyMeasure d) =
      ‖v‖^2 * ∫ ξ, h (‖ξ‖^2) * ‖ξ‖^2 ∂angularFrequencyMeasure d := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have he (j : Fin d) :
      (∫ ξ, h (‖ξ‖^2) * (⟪ξ,v⟫_ℝ)^2 ∂angularFrequencyMeasure d) =
        ‖v‖^2 * ∫ ξ, h (‖ξ‖^2) * (⟪ξ,b j⟫_ℝ)^2 ∂angularFrequencyMeasure d := by
    have hn : ‖v‖ = ‖‖v‖ • b j‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), b.orthonormal.norm_eq_one, mul_one]
    rw [radial_direction_integral_eq_of_norm_eq h hn]
    simp_rw [inner_smul_right, mul_pow]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun ξ => by ring)
  calc
    _ = ∑ j : Fin d, (∫ ξ, h (‖ξ‖^2) * (⟪ξ,v⟫_ℝ)^2 ∂angularFrequencyMeasure d) := by simp
    _ = ‖v‖^2 * ∑ j : Fin d, (∫ ξ, h (‖ξ‖^2) * (⟪ξ,b j⟫_ℝ)^2 ∂angularFrequencyMeasure d) := by
      calc
        _ = ∑ j : Fin d, ‖v‖^2 * ∫ ξ, h (‖ξ‖^2) * (⟪ξ,b j⟫_ℝ)^2 ∂angularFrequencyMeasure d :=
          Finset.sum_congr rfl (fun j _ => he j)
        _ = _ := (Finset.mul_sum _ _ _).symm
    _ = ‖v‖^2 * ∫ ξ, (∑ j : Fin d, h (‖ξ‖^2) * (⟪ξ,b j⟫_ℝ)^2) ∂angularFrequencyMeasure d := by
      rw [integral_finsetSum _ (fun j _ => integrable_radial_direction h hh hi (b j))]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro ξ
      change (∑ j : Fin d, h (‖ξ‖^2) * (⟪ξ,b j⟫_ℝ)^2) = h (‖ξ‖^2) * ‖ξ‖^2
      rw [← Finset.mul_sum, b.sum_sq_inner_left]

end HighDimPolya

end
end

/-! ## Endpoint estimates for the radial translation difference

Convexity replaces the line-integral proof for this particular scalar profile.
The statement retains both endpoint slopes and the Euclidean norm. -/

public section
noncomputable section
namespace HighDimPolya
open Set
open scoped InnerProductSpace

lemma profile_sub_le_slope {x y : ℝ} (hxy : x ≤ y) :
    profile y - profile x ≤ (y-x) * profileSlope y := by
  rcases hxy.eq_or_lt with he | hl
  · rw [he, sub_self, sub_self, zero_mul]
  · have hh := convexOn_profile.slope_le_of_hasDerivAt (mem_univ x) (mem_univ y) hl
      (hasDerivAt_profile y)
    rw [slope_def_field] at hh
    have hd : 0 < y-x := sub_pos.mpr hl
    have hm := (div_le_iff₀ hd).mp hh
    simpa only [mul_comm] using hm

lemma profile_difference_sq_le (x y : ℝ) :
    (profile x-profile y)^2 ≤ (x-y)^2 * (profileSlope x^2 + profileSlope y^2) := by
  wlog hxy : x ≤ y generalizing x y
  · have hh := this y x (le_of_not_ge hxy)
    have he : (profile y-profile x)^2 = (profile x-profile y)^2 := by ring
    have he' : (y-x)^2 = (x-y)^2 := by ring
    rw [he, he', add_comm] at hh
    exact hh
  have hn : 0 ≤ profile y-profile x := sub_nonneg.mpr (strictMono_profile.monotone hxy)
  have hh := profile_sub_le_slope hxy
  have hs := pow_le_pow_left₀ hn hh 2
  rw [mul_pow] at hs
  have he : (profile y-profile x)^2 = (profile x-profile y)^2 := by ring
  have he' : (y-x)^2 = (x-y)^2 := by ring
  rw [he, he'] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))

lemma norm_square_translation_difference {d : ℕ} (ξ v : Ambient d) :
    (‖ξ+v‖^2-‖ξ‖^2)^2 ≤ 8*(⟪ξ,v⟫_ℝ)^2 + 2*‖v‖^4 := by
  rw [norm_add_sq (𝕜 := ℝ)]
  simp only [RCLike.re_to_real]
  nlinarith only [sq_nonneg (2*⟪ξ,v⟫_ℝ-‖v‖^2)]

/-- Pointwise endpoint bound for the squared radial difference. -/
lemma radialSymbol_translation_difference_sq_le {d : ℕ} (ξ v : Ambient d) :
    (radialSymbol d (ξ+v)-radialSymbol d ξ)^2 ≤
      (8*(⟪ξ,v⟫_ℝ)^2+2*‖v‖^4) *
        (profileSlope ((d:ℝ)/2-‖ξ+v‖^2)^2+profileSlope ((d:ℝ)/2-‖ξ‖^2)^2) := by
  have hh := profile_difference_sq_le ((d:ℝ)/2-‖ξ+v‖^2) ((d:ℝ)/2-‖ξ‖^2)
  have he : (((d:ℝ)/2-‖ξ+v‖^2)-((d:ℝ)/2-‖ξ‖^2))^2 =
      (‖ξ+v‖^2-‖ξ‖^2)^2 := by ring
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (norm_square_translation_difference ξ v)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Symmetric endpoint estimate whose two terms have identical integrals
under translation. This avoids a loss of dimension in directional moments. -/
lemma radialSymbol_translation_difference_sq_le_symmetric {d : ℕ} (ξ v : Ambient d) :
    (radialSymbol d (ξ+v)-radialSymbol d ξ)^2 ≤
      (8*(⟪ξ,v⟫_ℝ)^2+2*‖v‖^4) * profileSlope ((d:ℝ)/2-‖ξ‖^2)^2 +
      (8*(⟪ξ+v,v⟫_ℝ)^2+2*‖v‖^4) * profileSlope ((d:ℝ)/2-‖ξ+v‖^2)^2 := by
  have hh := profile_difference_sq_le ((d:ℝ)/2-‖ξ‖^2) ((d:ℝ)/2-‖ξ+v‖^2)
  have he : (((d:ℝ)/2-‖ξ‖^2)-((d:ℝ)/2-‖ξ+v‖^2))^2 =
      (‖ξ+v‖^2-‖ξ‖^2)^2 := by ring
  rw [he, mul_add] at hh
  have hl := norm_square_translation_difference ξ v
  have hr := norm_square_translation_difference (ξ+v) (-v)
  simp only [add_neg_cancel_right, inner_neg_right, norm_neg, neg_sq] at hr
  have hrev : (‖ξ‖^2-‖ξ+v‖^2)^2 = (‖ξ+v‖^2-‖ξ‖^2)^2 := by ring
  rw [hrev] at hr
  have he' : (profile ((d:ℝ)/2-‖ξ‖^2)-profile ((d:ℝ)/2-‖ξ+v‖^2))^2 =
      (radialSymbol d (ξ+v)-radialSymbol d ξ)^2 := by unfold radialSymbol; ring
  rw [he'] at hh
  exact hh.trans (add_le_add
    (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hr (sq_nonneg _)))

end HighDimPolya

end
end

/-! ## Symmetric endpoint difference bound for the fractional profile -/

public section
noncomputable section
namespace HighDimPolya
open Set
open scoped InnerProductSpace

lemma fractionalProfile_difference_sq_le {θ : ℝ} (hθ : θ ∈ Icc 0 1) (x y : ℝ) :
    (fractionalProfile θ x-fractionalProfile θ y)^2 ≤
      (4*θ)^2*(x-y)^2*((min 1 (fractionalProfile θ x))^2+(min 1 (fractionalProfile θ y))^2) := by
  wlog hxy : x ≤ y generalizing x y
  · have hh := this y x (le_of_not_ge hxy)
    have he : (fractionalProfile θ y-fractionalProfile θ x)^2=(fractionalProfile θ x-fractionalProfile θ y)^2 := by ring
    have he' : (y-x)^2=(x-y)^2 := by ring
    rw [he, he', add_comm] at hh
    exact hh
  have hd (z : ℝ) (_ : z ∈ Icc x y) := (hasDerivAt_fractionalProfile θ z).hasDerivWithinAt (s := Icc x y)
  have hb (z : ℝ) (hz : z ∈ Ico x y) : ‖fractionalProfileSlope θ z‖ ≤
      4*θ*min 1 (fractionalProfile θ y) := by
    rw [Real.norm_of_nonneg (fractionalProfileSlope_nonneg hθ.1 z)]
    apply (fractionalProfileSlope_le_min hθ z).trans
    exact mul_le_mul_of_nonneg_left
      (min_le_min_left 1 (fractionalProfile_monotone hθ.1 hz.2.le))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hθ.1)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd hb y (right_mem_Icc.mpr hxy)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_pow] at hs
  have he : (fractionalProfile θ y-fractionalProfile θ x)^2=(fractionalProfile θ x-fractionalProfile θ y)^2 := by ring
  have he' : (y-x)^2=(x-y)^2 := by ring
  rw [he, he'] at hs
  have hlast := mul_le_mul_of_nonneg_left
    (show (min 1 (fractionalProfile θ y))^2 ≤ (min 1 (fractionalProfile θ x))^2+
      (min 1 (fractionalProfile θ y))^2 from le_add_of_nonneg_left (sq_nonneg _))
    (mul_nonneg (sq_nonneg (4*θ)) (sq_nonneg (x-y)))
  calc _ ≤ (4*θ)^2*(min 1 (fractionalProfile θ y))^2*(x-y)^2 := hs
       _ = (4*θ)^2*(x-y)^2*(min 1 (fractionalProfile θ y))^2 := by ring
       _ ≤ _ := hlast

lemma radialFractional_translation_difference_sq_le {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    {d : ℕ} (ξ v : Ambient d) :
    (fractionalProfile θ ((d:ℝ)/2-‖ξ+v‖^2)-fractionalProfile θ ((d:ℝ)/2-‖ξ‖^2))^2 ≤
      (4*θ)^2*((8*(⟪ξ,v⟫_ℝ)^2+2*‖v‖^4)*(min 1 (fractionalProfile θ ((d:ℝ)/2-‖ξ‖^2)))^2+
        (8*(⟪ξ+v,v⟫_ℝ)^2+2*‖v‖^4)*(min 1 (fractionalProfile θ ((d:ℝ)/2-‖ξ+v‖^2)))^2) := by
  have hh := fractionalProfile_difference_sq_le hθ ((d:ℝ)/2-‖ξ‖^2) ((d:ℝ)/2-‖ξ+v‖^2)
  have he : (((d:ℝ)/2-‖ξ‖^2)-((d:ℝ)/2-‖ξ+v‖^2))^2=(‖ξ+v‖^2-‖ξ‖^2)^2 := by ring
  have he' : (fractionalProfile θ ((d:ℝ)/2-‖ξ‖^2)-fractionalProfile θ ((d:ℝ)/2-‖ξ+v‖^2))^2 =
      (fractionalProfile θ ((d:ℝ)/2-‖ξ+v‖^2)-fractionalProfile θ ((d:ℝ)/2-‖ξ‖^2))^2 := by ring
  rw [he, he'] at hh
  have hl := norm_square_translation_difference ξ v
  have hr := norm_square_translation_difference (ξ+v) (-v)
  simp only [add_neg_cancel_right, inner_neg_right, norm_neg, neg_sq] at hr
  have hrev : (‖ξ‖^2-‖ξ+v‖^2)^2=(‖ξ+v‖^2-‖ξ‖^2)^2 := by ring
  rw [hrev] at hr
  have hm := add_le_add (mul_le_mul_of_nonneg_right hl
    (sq_nonneg (min 1 (fractionalProfile θ ((d:ℝ)/2-‖ξ‖^2)))))
    (mul_le_mul_of_nonneg_right hr (sq_nonneg (min 1 (fractionalProfile θ ((d:ℝ)/2-‖ξ+v‖^2)))))
  have hm' := mul_le_mul_of_nonneg_left hm (sq_nonneg (4*θ))
  apply hh.trans
  convert hm' using 1; ring

end HighDimPolya

end
end

/-! ## Radial correlation and translation-difference integrals -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

lemma radialSymbol_memLp_two (d : ℕ) : MemLp (radialSymbol d) 2 (angularFrequencyMeasure d) := by
  apply (memLp_two_iff_integrable_sq_norm (radialSymbol_continuous d).aestronglyMeasurable).mpr
  simpa only [Real.norm_eq_abs, sq_abs] using integrable_radialSymbol_sq d

lemma integrable_radialSymbol_correlation (d : ℕ) (v : Ambient d) :
    Integrable (fun ξ => radialSymbol d ξ * radialSymbol d (ξ+v)) (angularFrequencyMeasure d) := by
  have ht := (radialSymbol_memLp_two d).comp_measurePreserving
    (measurePreserving_add_right (angularFrequencyMeasure d) v)
  exact (radialSymbol_memLp_two d).integrable_mul ht

lemma radialSymbol_correlation_le {d : ℕ} (hd : 0 < d) (v : Ambient d) :
    (∫ ξ, radialSymbol d ξ * radialSymbol d (ξ+v) ∂angularFrequencyMeasure d) ≤
      (unitBallVolume d * ((d:ℝ)/2)^((d:ℝ)/2) / (2*Real.pi)^d) *
        radialProfileSquareShift ((d:ℝ)/2) (‖v‖^2/4) := by
  have hi := (integrable_shifted_radialSymbol_sq d (‖v‖^2/4)).comp_add_right ((1/2:ℝ) • v)
  have he := integral_add_right_eq_self
    (fun ξ : Ambient d => profile ((d:ℝ)/2-‖ξ‖^2-‖v‖^2/4)^2) ((1/2:ℝ) • v)
    (μ := angularFrequencyMeasure d)
  have hb := integral_mono (integrable_radialSymbol_correlation d v) hi
    (radial_profile_correlation_le ((d:ℝ)/2) · v)
  rw [he, integral_shifted_radialSymbol_sq hd] at hb
  exact hb

lemma integrable_radialSymbol_difference_sq (d : ℕ) (v : Ambient d) :
    Integrable (fun ξ => (radialSymbol d (ξ+v) - radialSymbol d ξ)^2) (angularFrequencyMeasure d) := by
  have ht := (radialSymbol_memLp_two d).comp_measurePreserving
    (measurePreserving_add_right (angularFrequencyMeasure d) v)
  have hh := ht.sub (radialSymbol_memLp_two d)
  simpa only [Function.comp_apply, Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hh.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)

lemma integral_radialSymbol_difference_sq (d : ℕ) (v : Ambient d) :
    (∫ ξ, (radialSymbol d (ξ+v)-radialSymbol d ξ)^2 ∂angularFrequencyMeasure d) =
      2 * ((∫ ξ, radialSymbol d ξ^2 ∂angularFrequencyMeasure d) -
        ∫ ξ, radialSymbol d ξ * radialSymbol d (ξ+v) ∂angularFrequencyMeasure d) := by
  have ht := (integrable_radialSymbol_sq d).comp_add_right v
  have hc := integrable_radialSymbol_correlation d v
  have he : (fun ξ => (radialSymbol d (ξ+v)-radialSymbol d ξ)^2) =
      fun ξ => radialSymbol d (ξ+v)^2 + radialSymbol d ξ^2 -
        2 * (radialSymbol d ξ * radialSymbol d (ξ+v)) := by
    funext ξ
    ring
  rw [he]
  have hsum : Integrable (fun ξ => radialSymbol d (ξ+v)^2 + radialSymbol d ξ^2) (angularFrequencyMeasure d) :=
    ht.add (integrable_radialSymbol_sq d)
  rw [integral_sub hsum (hc.const_mul 2),
    integral_add ht (integrable_radialSymbol_sq d), integral_const_mul,
    integral_add_right_eq_self (fun ξ => radialSymbol d ξ^2) v]
  ring

lemma radialSymbol_difference_lower {d : ℕ} (hd : 0 < d) (v : Ambient d) :
    2 * (unitBallVolume d * ((d:ℝ)/2)^((d:ℝ)/2) / (2*Real.pi)^d) *
      (radialProfileSquare ((d:ℝ)/2) - radialProfileSquareShift ((d:ℝ)/2) (‖v‖^2/4)) ≤
      ∫ ξ, (radialSymbol d (ξ+v)-radialSymbol d ξ)^2 ∂angularFrequencyMeasure d := by
  rw [integral_radialSymbol_difference_sq, integral_radialSymbol_sq hd]
  have hb := radialSymbol_correlation_le hd v
  nlinarith only [hb]

/-- The a.e. bounded representative gives exactly the same translation
integral as the radial profile, for every fixed displacement. -/
lemma radialSymbolTop_translation (d : ℕ) (v : Ambient d) :
    (∫⁻ ξ, ENNReal.ofReal (‖radialSymbolTop d (ξ+v) - radialSymbolTop d ξ‖^2)
      ∂angularFrequencyMeasure d) =
      ENNReal.ofReal (∫ ξ, (radialSymbol d (ξ+v)-radialSymbol d ξ)^2 ∂angularFrequencyMeasure d) := by
  have ht := (measurePreserving_add_right (angularFrequencyMeasure d) v).quasiMeasurePreserving.ae
    (radialSymbolTop_coeFn d)
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_radialSymbol_difference_sq d v)
    (Filter.Eventually.of_forall fun ξ => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [ht, radialSymbolTop_coeFn d] with ξ hshift hbase
  rw [hshift, hbase, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The radial commutator is genuinely Hilbert–Schmidt, without an
assumed commutator estimate. This finiteness is not the sharp CWα bound. -/
lemma radialSymbol_commutator_energy_lt_top {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι κ : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbolTop d)) c < ⊤ := by
  have hr : (star (radialSymbolTop d) : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] radialSymbolTop d := by
    filter_upwards [radialSymbolTop_coeFn d] with ξ hx
    change star (radialSymbolTop d ξ) = radialSymbolTop d ξ
    rw [hx]
    change conj (radialSymbol d ξ : ℂ) = (radialSymbol d ξ : ℂ)
    exact Complex.conj_ofReal _
  have hh := fourierMultiplierCommutator_energy_le hs (radialSymbolTwo d) (radialSymbolTop d)
    (radialSymbolTwo_eq_top d) hr b c
  apply hh.trans_lt
  have hf : volume Ω < ⊤ := by simpa using measure_lt_top (volume.restrict Ω) univ
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top hf ENNReal.ofReal_lt_top)

end HighDimPolya

end
end

/-!
## Inclusive counting, multiplicity, and the Weyl threshold

These are the last algebraic and counting steps of the manuscript. They apply
to a genuine indexed enumeration once its monotonicity, divergence, and
identification with a Dirichlet operator have been established. They do not
establish such an enumeration or a counting estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory Filter

/-- The set of indices counted at an inclusive threshold is finite for a
sequence that tends to infinity. Indices, not distinct values, are counted. -/
theorem finite_inclusiveIndexSet (eig : ℕ → ℝ) (heig : Tendsto eig atTop atTop) (E : ℝ) :
    {n : ℕ | eig n ≤ E}.Finite := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (heig.eventually_gt_atTop E)
  refine (Set.finite_lt_nat M).subset ?_
  intro n hn
  exact lt_of_not_ge (fun h => (not_lt_of_ge hn) (hM n h))

/-- Inclusive count of an ordered, divergent enumeration, counting each
index once. `eig 0` is the first eigenvalue when this is used for a spectrum. -/
def inclusiveIndexCount (eig : ℕ → ℝ) (heig : Tendsto eig atTop atTop) (E : ℝ) : ℕ :=
  (finite_inclusiveIndexSet eig heig E).toFinset.card

/-- The inclusive convention implies that the index of any eigenvalue at the
threshold is counted, even when multiple eigenvalues are equal there. -/
theorem succ_le_inclusiveIndexCount (eig : ℕ → ℝ) (heig : Tendsto eig atTop atTop)
    (hm : Monotone eig) {n : ℕ} {E : ℝ} (hn : eig n ≤ E) :
    n + 1 ≤ inclusiveIndexCount eig heig E := by
  have hsub : Finset.range (n + 1) ⊆ (finite_inclusiveIndexSet eig heig E).toFinset := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact (Set.Finite.mem_toFinset _).2 ((hm (Nat.le_of_lt_succ hi)).trans hn)
  simpa only [Finset.card_range, inclusiveIndexCount] using Finset.card_le_card hsub

/-- The converse counting implication, with the same endpoint convention. -/
theorem inclusiveIndexCount_ge_iff (eig : ℕ → ℝ) (heig : Tendsto eig atTop atTop)
    (hm : Monotone eig) (n : ℕ) (E : ℝ) :
    n + 1 ≤ inclusiveIndexCount eig heig E ↔ eig n ≤ E := by
  refine ⟨?_, succ_le_inclusiveIndexCount eig heig hm⟩
  intro hc
  by_contra hn
  have hsub : (finite_inclusiveIndexSet eig heig E).toFinset ⊆ Finset.range n := by
    intro i hi
    rw [Finset.mem_range]
    have he : eig i ≤ E := (Set.Finite.mem_toFinset _).1 hi
    exact lt_of_not_ge (fun h => hn ((hm h).trans he))
  have hu := Finset.card_le_card hsub
  simp only [Finset.card_range] at hu
  unfold inclusiveIndexCount at hc
  omega

/-- The Euclidean unit-ball constant in the Weyl term is positive. -/
theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  apply ENNReal.toReal_pos
  · exact (Metric.measure_ball_pos volume (0 : Ambient d) zero_lt_one).ne'
  · exact measure_ball_lt_top.ne

/-- The exact energy at which the manuscript's Weyl expression equals the
positive index `n + 1`. -/
def indexEnergy {d : ℕ} (Ω : Set (Ambient d)) (n : ℕ) : ℝ :=
  (2 * Real.pi) ^ 2 *
    (((n + 1 : ℕ) : ℝ) / (unitBallVolume d * realVolume Ω)) ^ (2 / (d : ℝ))

theorem indexEnergy_pos {d : ℕ} {Ω : Set (Ambient d)} (n : ℕ)
    (hpos : 0 < domainVolume Ω) (hfin : domainVolume Ω < ⊤) :
    0 < indexEnergy Ω n := by
  have hV := realVolume_pos hpos hfin
  have hw := unitBallVolume_pos d
  have hi : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  unfold indexEnergy
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos hi (mul_pos hw hV)) _)

theorem weylTerm_indexEnergy {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)} (n : ℕ)
    (hpos : 0 < domainVolume Ω) (hfin : domainVolume Ω < ⊤) :
    weylTerm Ω (indexEnergy Ω n) = ((n + 1 : ℕ) : ℝ) := by
  have hV := realVolume_pos hpos hfin
  have hw := unitBallVolume_pos d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : 0 < 2 * Real.pi := by positivity
  have hi : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  let q : ℝ := ((n + 1 : ℕ) : ℝ) / (unitBallVolume d * realVolume Ω)
  have hq : 0 ≤ q := (div_pos hi (mul_pos hw hV)).le
  have he : 2 / (d : ℝ) * ((d : ℝ) / 2) = 1 := by field_simp
  have ht : (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by ring
  unfold weylTerm indexEnergy
  change realVolume Ω * unitBallVolume d *
    (((2 * Real.pi) ^ (2 : ℕ)) * q ^ (2 / (d : ℝ))) ^ ((d : ℝ) / 2) /
    (2 * Real.pi) ^ d = ((n + 1 : ℕ) : ℝ)
  rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hq _), ← Real.rpow_mul hq, he,
    Real.rpow_one, ← Real.rpow_natCast_mul hp.le, show ((2 : ℕ) : ℝ) = 2 by norm_num,
    ht, Real.rpow_natCast]
  dsimp [q]
  field_simp

/-- Once a counting inequality and strict positivity of its heat loss are
proved for the operator, this is the manuscript's final endpoint
argument. The hypothesis is explicit here because this is only a reusable
implication, not the main theorem. -/
theorem indexEnergy_lt_of_inclusiveEstimate {d : ℕ} (hd : 0 < d)
    {Ω : Set (Ambient d)} (hpos : 0 < domainVolume Ω) (hfin : domainVolume Ω < ⊤)
    (eig : ℕ → ℝ) (heig : Tendsto eig atTop atTop) (hm : Monotone eig) (n : ℕ)
    {c : ℝ} (hc : 0 < c) (ha : 0 < heatDeficit Ω (indexEnergy Ω n))
    (hcount : (inclusiveIndexCount eig heig (indexEnergy Ω n) : ℝ) ≤
      (1 - c * heatDeficit Ω (indexEnergy Ω n)) * weylTerm Ω (indexEnergy Ω n)) :
    indexEnergy Ω n < eig n := by
  apply lt_of_not_ge
  intro he
  have hn := succ_le_inclusiveIndexCount eig heig hm he
  have hnR : (((n + 1 : ℕ) : ℝ)) ≤ (inclusiveIndexCount eig heig (indexEnergy Ω n) : ℝ) := by
    exact_mod_cast hn
  rw [weylTerm_indexEnergy hd n hpos hfin] at hcount
  have hi : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hstrict := sub_lt_self (1 : ℝ) (mul_pos hc ha)
  have hlt := mul_lt_mul_of_pos_right hstrict hi
  rw [one_mul] at hlt
  exact (not_lt_of_ge hnR) (hcount.trans_lt hlt)

end HighDimPolya

end
end

/-! ## Strict heat loss for finite-volume sets -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

/-- The shifted kernel has full-space mass one. -/
theorem integral_freeHeatKernel_sub (d : ℕ) {t : ℝ} (ht : 0 < t) (x : Ambient d) :
    ∫ y : Ambient d, freeHeatKernel d t (x - y) = 1 := by
  rw [integral_sub_left_eq_self, integral_freeHeatKernel d ht]

theorem integrable_freeHeatKernel_sub (d : ℕ) {t : ℝ} (ht : 0 < t) (x : Ambient d) :
    Integrable (fun y : Ambient d => freeHeatKernel d t (x - y)) :=
  Integrable.of_integral_ne_zero (by rw [integral_freeHeatKernel_sub d ht x]; exact one_ne_zero)

/-- Positive Gaussian mass on any measurable positive-volume set. -/
theorem setIntegral_freeHeatKernel_sub_pos {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Ambient d) {s : Set (Ambient d)} (_hs : MeasurableSet s) (hp : 0 < volume s) :
    0 < ∫ y in s, freeHeatKernel d t (x - y) := by
  apply (integral_pos_iff_support_of_nonneg (fun y => (freeHeatKernel_pos d ht (x-y)).le)
    (integrable_freeHeatKernel_sub d ht x).integrableOn).2
  have he : Function.support (fun y : Ambient d => freeHeatKernel d t (x-y)) = univ := by
    ext y
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (freeHeatKernel_pos d ht _).ne'
  rwa [he, Measure.restrict_apply_univ]

/-- Pointwise strict upper bound when the complement has positive volume. -/
theorem setIntegral_freeHeatKernel_sub_lt_one {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Ambient d) {s : Set (Ambient d)} (hs : MeasurableSet s) (hp : 0 < volume sᶜ) :
    (∫ y in s, freeHeatKernel d t (x - y)) < 1 := by
  have he := integral_add_compl hs (integrable_freeHeatKernel_sub d ht x)
  rw [integral_freeHeatKernel_sub d ht x] at he
  linarith [setIntegral_freeHeatKernel_sub_pos ht x hs.compl hp]

/-- The complement of a finite-volume set in positive dimension has positive volume. -/
theorem volume_compl_pos {d : ℕ} (hd : 0 < d) {s : Set (Ambient d)}
    (hs : MeasurableSet s) (hf : volume s < ⊤) : 0 < volume sᶜ := by
  have hdim : 0 < Module.finrank ℝ (Ambient d) := by simpa [Ambient] using hd
  let : Nontrivial (Ambient d) := Module.nontrivial_of_finrank_pos hdim
  have hu : (volume : Measure (Ambient d)) univ = ⊤ :=
    measure_univ_of_isAddLeftInvariant _
  by_contra! hn
  have hz : volume sᶜ = 0 := le_antisymm hn bot_le
  have h := (measure_add_measure_compl (μ := (volume : Measure (Ambient d))) hs).trans hu
  rw [hz, add_zero] at h
  exact hf.ne h

theorem aestronglyMeasurable_heatMass {d : ℕ} (t : ℝ) (s : Set (Ambient d)) :
    AEStronglyMeasurable (fun x : Ambient d => ∫ y in s, freeHeatKernel d t (x-y))
      (volume.restrict s) := by
  have hc : Continuous (fun z : Ambient d × Ambient d => freeHeatKernel d t (z.1-z.2)) := by
    unfold freeHeatKernel
    fun_prop
  exact hc.aestronglyMeasurable.integral_prod_right'

theorem freeHeatContent_bounds {d : ℕ} (hd : 0 < d) {s : Set (Ambient d)}
    (hs : MeasurableSet s) (hp : 0 < volume s) (hf : volume s < ⊤)
    {t : ℝ} (ht : 0 < t) : 0 < freeHeatContent s t ∧ freeHeatContent s t < realVolume s := by
  let μ : Measure (Ambient d) := volume.restrict s
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hf⟩
  let g : Ambient d → ℝ := fun x => ∫ y in s, freeHeatKernel d t (x-y)
  have hgp (x : Ambient d) : 0 < g x := setIntegral_freeHeatKernel_sub_pos ht x hs hp
  have hgl (x : Ambient d) : g x < 1 :=
    setIntegral_freeHeatKernel_sub_lt_one ht x hs (volume_compl_pos hd hs hf)
  have hgi : Integrable g μ := Integrable.of_bound (aestronglyMeasurable_heatMass t s) 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_pos (hgp x)]; exact (hgl x).le)
  have h1i : Integrable (fun _ : Ambient d => (1 : ℝ)) μ := integrable_const 1
  have hμpos : 0 < μ univ := by simpa [μ] using hp
  have hpos (f : Ambient d → ℝ) (hi : Integrable f μ) (h : ∀ x, 0 < f x) :
      0 < ∫ x, f x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (h x).le) hi).2
    have hsu : Function.support f = univ := by
      ext x
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (h x).ne'
    rwa [hsu]
  change 0 < (∫ x, g x ∂μ) ∧ (∫ x, g x ∂μ) < realVolume s
  refine ⟨hpos _ hgi hgp, ?_⟩
  have hsub := hpos (fun x => 1 - g x) (h1i.sub hgi) (fun x => sub_pos.2 (hgl x))
  rw [integral_sub h1i hgi] at hsub
  have hmass : (∫ _ : Ambient d, (1 : ℝ) ∂μ) = realVolume s := by
    simp [μ, realVolume, domainVolume, Measure.real]
  rw [hmass] at hsub
  linarith

/-- The exact manuscript heat deficit is strictly between zero and one. -/
theorem heatDeficit_bounds {d : ℕ} (hd : 0 < d) {s : Set (Ambient d)}
    (hs : MeasurableSet s) (hp : 0 < domainVolume s) (hf : domainVolume s < ⊤)
    {E : ℝ} (hE : 0 < E) : 0 < heatDeficit s E ∧ heatDeficit s E < 1 := by
  obtain ⟨hc₀, hc₁⟩ := freeHeatContent_bounds hd hs hp hf (heatTime_pos hd hE)
  have hV := realVolume_pos hp hf
  unfold heatDeficit
  constructor
  · exact sub_pos.2 ((div_lt_one hV).2 hc₁)
  · exact sub_lt_self _ (div_pos hc₀ hV)

end HighDimPolya

end
end

/-! ## Dimension-uniform lower bound for the radial translation energy -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-- The manuscript's normalized free count w at energy p=d/2. -/
@[expose] def radialWeylDensity (d : ℕ) : ℝ :=
  unitBallVolume d * ((d:ℝ)/2)^((d:ℝ)/2) / (2*Real.pi)^d

lemma radialWeylDensity_pos {d : ℕ} (hd : 0 < d) : 0 < radialWeylDensity d := by
  unfold radialWeylDensity
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  exact div_pos (mul_pos (unitBallVolume_pos d) (Real.rpow_pos_of_pos (half_pos hdR) _)) (by positivity)

/-- One dimension threshold works for every displacement. This is the
translation-energy part of the lower variance argument, not the main count. -/
lemma radial_translation_energy_lower_uniform {ε A : ℝ} (hε : 0 < ε) (hεJ : ε < profileSquareMass)
    (hA : 0 < A) : ∃ d₀ : ℕ, ∀ d ≥ d₀, 0 < d ∧ ∀ v : Ambient d,
      2 * radialWeylDensity d * (profileSquareMass-ε) * (1-Real.exp (-A)) *
        (1-Real.exp (-‖v‖^2/4)) ≤
        ∫ ξ, (radialSymbol d (ξ+v)-radialSymbol d ξ)^2 ∂angularFrequencyMeasure d := by
  obtain ⟨P, hP⟩ := radialProfileSquareShift_drop_uniform hε hεJ hA
  obtain ⟨D, hD⟩ := exists_nat_ge (2 * max P 2)
  refine ⟨D, fun d hd => ?_⟩
  have hcast : (D:ℝ) ≤ d := by exact_mod_cast hd
  have hp2 : (2:ℝ) ≤ (d:ℝ)/2 := by linarith only [hD, hcast, le_max_right P 2]
  have hdim : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith only [hp2])
  refine ⟨hdim, fun v => ?_⟩
  have hp : P ≤ (d:ℝ)/2 := by linarith only [hD, hcast, le_max_left P 2]
  have hh := hP ((d:ℝ)/2) hp (‖v‖^2/4) (by positivity)
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * radialWeylDensity d by
    exact mul_nonneg (by norm_num) (radialWeylDensity_pos hdim).le)
  have hraw := radialSymbol_difference_lower hdim v
  change 2 * radialWeylDensity d * (radialProfileSquare ((d:ℝ)/2) -
    radialProfileSquareShift ((d:ℝ)/2) (‖v‖^2/4)) ≤ _ at hraw
  calc _ = (2 * radialWeylDensity d) *
          ((profileSquareMass-ε) * (1-Real.exp (-A)) * (1-Real.exp (-(‖v‖^2/4)))) := by
            rw [neg_div]
            ring
       _ ≤ _ := hm.trans hraw

lemma heatDeficit_at_half_dimension {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    heatDeficit Ω ((d:ℝ)/2) = ∫ v, 1-Real.exp (-‖v‖^2/4) ∂fourierIntensityMeasure Ω := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  rw [heatDeficit_eq_fourierIntensity hd hs hp hf (half_pos hdR)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  have he : (d:ℝ)/(8*((d:ℝ)/2)) = (1:ℝ)/4 := by field_simp; ring
  rw [he]
  ring_nf

/-- Radial commutator energy formula with a real translation integral. -/
lemma radial_commutator_energy_integral {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] {κ : Type*} [Countable κ]
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbolTop d)) c =
      volume Ω * (∫⁻ v, ENNReal.ofReal (∫ ξ,
        (radialSymbol d (ξ+v)-radialSymbol d ξ)^2 ∂angularFrequencyMeasure d)
        ∂fourierIntensityMeasure Ω) := by
  rw [fourierMultiplierCommutator_energy_probability hs hp hf]
  congr 1
  apply lintegral_congr
  intro v
  exact radialSymbolTop_translation d v

/-- Domain-uniform integrated lower bound for the commutator. The
threshold is independent of the measurable finite-volume set and Hilbert basis. -/
lemma radial_commutator_lower_uniform {ε A : ℝ} (hε : 0 < ε) (hεJ : ε < profileSquareMass)
    (hA : 0 < A) : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d),
      ∀ hs : MeasurableSet Ω, ∀ _hp : 0 < volume Ω, ∀ _hf : volume Ω < ⊤,
      ∀ (κ : Type*) [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
      ENNReal.ofReal (2 * (profileSquareMass-ε) * (1-Real.exp (-A)) *
        weylTerm Ω ((d:ℝ)/2) * heatDeficit Ω ((d:ℝ)/2)) ≤
      hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbolTop d)) c := by
  obtain ⟨D, hD⟩ := radial_translation_energy_lower_uniform hε hεJ hA
  refine ⟨D, fun d hd Ω hs hp hf κ _ c => ?_⟩
  obtain ⟨hdim, hlower⟩ := hD d hd
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C : ℝ := 2 * radialWeylDensity d * (profileSquareMass-ε) * (1-Real.exp (-A))
  let L : Ambient d → ℝ := fun v => 1-Real.exp (-‖v‖^2/4)
  have hL0 (v : Ambient d) : 0 ≤ L v := by
    have hh := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    dsimp only [L]
    linarith only [hh]
  have hC : 0 ≤ C := by
    have hA0 : 0 ≤ 1-Real.exp (-A) := by
      have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA.le)
      linarith only [hh]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (radialWeylDensity_pos hdim).le)
      (sub_pos.mpr hεJ).le) hA0
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    apply Filter.Eventually.of_forall
    intro v
    rw [Real.norm_of_nonneg (hL0 v)]
    dsimp only [L]
    linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C * heatDeficit Ω ((d:ℝ)/2)) =
      ∫⁻ v, ENNReal.ofReal (C * L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hdim hs hp hf]
    change ENNReal.ofReal (C * ∫ v, L v ∂fourierIntensityMeasure Ω) = _
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Filter.Eventually.of_forall fun v => mul_nonneg hC (hL0 v))
  have hle := lintegral_mono (μ := fourierIntensityMeasure Ω) (fun v =>
    ENNReal.ofReal_le_ofReal (hlower v))
  change (∫⁻ v, ENNReal.ofReal (C * L v) ∂fourierIntensityMeasure Ω) ≤ _ at hle
  rw [← hInt] at hle
  have hm := mul_le_mul_right hle (volume Ω)
  rw [← radial_commutator_energy_integral hs hp hf c] at hm
  have hV : ENNReal.ofReal (realVolume Ω) = volume Ω := by
    rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf.ne]
  rw [← hV, ← ENNReal.ofReal_mul (realVolume_pos hp hf).le] at hm
  have he : realVolume Ω * (C * heatDeficit Ω ((d:ℝ)/2)) =
      2 * (profileSquareMass-ε) * (1-Real.exp (-A)) * weylTerm Ω ((d:ℝ)/2) *
        heatDeficit Ω ((d:ℝ)/2) := by
    dsimp only [C, radialWeylDensity, weylTerm]
    ring
  rwa [he] at hm

/-- Removing the compact-shift cutoff gives the sharp asymptotic lower
constant in the commutator energy, uniformly in the domain. -/
lemma radial_commutator_lower_sharp {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ < 1) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d),
      ∀ hs : MeasurableSet Ω, ∀ _hp : 0 < volume Ω, ∀ _hf : volume Ω < ⊤,
      ∀ (κ : Type*) [Countable κ] (b : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
      ENNReal.ofReal (2 * (1-c₀) * profileSquareMass * weylTerm Ω ((d:ℝ)/2) *
        heatDeficit Ω ((d:ℝ)/2)) ≤
        hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbolTop d)) b := by
  have hJ := profileSquareMass_pos
  have hε : 0 < c₀ * profileSquareMass / 4 := by positivity
  have hεJ : c₀ * profileSquareMass / 4 < profileSquareMass := by nlinarith only [hc₁, hJ, hc₀]
  have hex := Real.tendsto_exp_neg_atTop_nhds_zero
    (Iio_mem_nhds (show (0:ℝ) < c₀/4 by positivity))
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp hex
  let A : ℝ := max P 1
  have hA : 0 < A := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_max_right P 1)
  have he : Real.exp (-A) < c₀/4 := hP A (le_max_left P 1)
  obtain ⟨D, hD⟩ := radial_commutator_lower_uniform hε hεJ hA
  refine ⟨max D 1, fun d hd Ω hs hp hf κ _ b => ?_⟩
  have hdim : 0 < d := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right D 1).trans hd)
  have hW : 0 ≤ weylTerm Ω ((d:ℝ)/2) := by
    have he : weylTerm Ω ((d:ℝ)/2) = realVolume Ω * radialWeylDensity d := by
      unfold weylTerm radialWeylDensity
      ring
    rw [he]
    exact mul_nonneg (realVolume_pos hp hf).le (radialWeylDensity_pos hdim).le
  have hα : 0 ≤ heatDeficit Ω ((d:ℝ)/2) :=
    (heatDeficit_bounds hdim hs hp hf (half_pos (by exact_mod_cast hdim))).1.le
  have hcoef : 2 * (1-c₀) * profileSquareMass ≤
      2 * (profileSquareMass-c₀*profileSquareMass/4) * (1-Real.exp (-A)) := by
    have hnonneg : 0 ≤ profileSquareMass-c₀*profileSquareMass/4 := (sub_pos.mpr hεJ).le
    have hm := mul_le_mul_of_nonneg_left he.le hnonneg
    nlinarith only [hm, hJ, hc₀, hc₁, mul_nonneg hc₀.le hc₀.le]
  apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef hW) hα)).trans
  exact hD d ((le_max_left D 1).trans hd) Ω hs hp hf κ b

end HighDimPolya

end
end
