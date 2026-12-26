/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.AxisDomination
public import StrictPolya.Geometry.AxisMass
public import StrictPolya.Geometry.EllipseIntegrals
import Mathlib.Tactic

/-! # Two-profile domination with the midpoint Gaussian factors -/

/-! ## Endpoint bound for the two-profile coordinate density -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 750000


def pairExponent (t b x : ℝ) :=
  -(x+t*b-0.00025)^2/2 - (x-0.00025-t)^2/2 + 0.017*(x+t*b-0.00025)

def pairIntegrand (t b x : ℝ) :=
  parabolicWeight b * (exp (pairExponent t b x) / (√π * (x+t*b-0.00025)))

def pairFactor (T : ℝ) :=
  1.006 * √(profileIntegral 2 0.938 0.062 * contourBound 2 T 2.4)

def pairEndpointCap (T c : ℝ) :=
  let a := c-0.00025
  exp (0.034*(a+T)-(a-T)^2-a^2) / (π*a)

theorem pairDensity_eq (t T x : ℝ) :
    pairDensity t T x = pairFactor T / widthRatio t *
      ∫ b in Icc (-1:ℝ) 1, pairIntegrand t b x := rfl

theorem pairFactor_nonneg (T : ℝ) : 0 ≤ pairFactor T := by
  unfold pairFactor
  positivity

variable {t T c b x : ℝ}

theorem HeadData.pairIntegrand_continuous (h : HeadData t T c)
    {X : Type*} [TopologicalSpace X] {s : Set X} {x b : X → ℝ}
    (hx : ContinuousOn x s) (hb : ContinuousOn b s)
    (hx' : MapsTo x s (Ici c)) (hb' : MapsTo b s (Icc (-1:ℝ) 1)) :
    ContinuousOn (fun u => pairIntegrand t (b u) (x u)) s := by
  have h1 : ContinuousOn (fun u => exp (pairExponent t (b u) (x u))) s := by
    unfold pairExponent
    fun_prop
  have h2 : ContinuousOn (fun u => √π * (x u + t*b u - 0.00025)) s := by fun_prop
  exact (parabolicWeight_continuous.comp_continuousOn hb).mul
    (h1.div h2 (fun u hu => (mul_pos (sqrt_pos_of_pos pi_pos)
      (h.translated_pos (hx' hu) (hb' hu) (le_refl (-0.00025:ℝ)))).ne'))

theorem HeadData.pairIntegrand_integrable (h : HeadData t T c) (hx : c ≤ x) :
    IntegrableOn (fun b => pairIntegrand t b x) (Icc (-1:ℝ) 1) :=
  (h.pairIntegrand_continuous (x:=fun _ => x) (b:=id) (s:=Icc (-1:ℝ) 1)
    continuousOn_const continuousOn_id (fun _ _ => hx) (fun _ hb => hb)).integrableOn_Icc

theorem HeadData.pairIntegrand_nonneg (h : HeadData t T c) (hx : c ≤ x)
    (hb : b ∈ Icc (-1:ℝ) 1) : 0 ≤ pairIntegrand t b x :=
  mul_nonneg (parabolicWeight_nonneg hb) (div_nonneg (exp_pos _).le
    (mul_nonneg (sqrt_nonneg _) (h.translated_pos hx hb (le_refl (-0.00025:ℝ))).le))

theorem HeadData.pairDensity_nonneg (h : HeadData t T c) (hx : c ≤ x) :
    0 ≤ pairDensity t T x :=
  mul_nonneg (div_nonneg (pairFactor_nonneg T) h.widthRatio_pos.le)
    (setIntegral_nonneg measurableSet_Icc fun _ hb => h.pairIntegrand_nonneg hx hb)

theorem HeadData.pairDensity_continuous (h : HeadData t T c) :
    ContinuousOn (pairDensity t T) (Icc c 2.4) := by
  have hi : ContinuousOn (fun x => ∫ b in Icc (-1:ℝ) 1, pairIntegrand t b x) (Icc c 2.4) :=
    continuousOn_compact_integral (f := fun x b => pairIntegrand t b x) isCompact_Icc
      (h.pairIntegrand_continuous continuous_fst.continuousOn continuous_snd.continuousOn
        (fun _ hp => hp.1.1) (fun _ hp => hp.2))
  exact continuousOn_const.mul hi

theorem HeadData.pairEndpointCap_pos (h : HeadData t T c) : 0 < pairEndpointCap T c :=
  div_pos (exp_pos _) (mul_pos pi_pos (by linarith [h.c_bounds.1]))

theorem HeadData.pairIntegrand_endpoint_sq (h : HeadData t T c) (hb : b ∈ Icc (-1:ℝ) 1) :
    pairIntegrand t b c ^ 2 ≤ parabolicWeight b / (c+t*b-0.00025) *
      (pairEndpointCap T c * (parabolicWeight b * endpointSample (c-0.00025) (t*b))) := by
  let a := c-0.00025
  have ha : T < a := by dsimp [a]; linarith [h.c_sub_T]
  have ha' := h.T_pos.trans ha
  have he : exp (pairExponent t b c)^2 ≤
      exp (0.034*(a+T)-(a-T)^2-a^2) * exp (a^2-(a+t*b)^2) := by
    rw [← exp_add,← exp_natCast_mul, exp_le_exp]
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr ha.le) (sub_le_sub_left h.le a) 2
    dsimp [pairExponent]
    have heq : c+t*b-0.00025=a+t*b := by dsimp [a];ring
    rw [heq,show c-0.00025 = a by rfl]
    linarith only [hh,(abs_le.mp (abs_scaled_le h hb)).2]
  rw [pairIntegrand,mul_pow,div_pow,mul_pow,sq_sqrt pi_pos.le]
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he
    (by positivity : 0 ≤ π*(c+t*b-0.00025)^2)) (sq_nonneg (parabolicWeight b)))
  have h0 : 0 < c+t*b-0.00025 := h.translated_pos le_rfl hb (le_refl (-0.00025:ℝ))
  rw [pairEndpointCap, endpointSample]
  change _ ≤ _ / _ * (exp (0.034*(a+T)-(a-T)^2-a^2)/(π*a) *
    (_ * (a * exp (a^2-(a+t*b)^2)/(a+t*b))))
  rw [show a+t*b = c+t*b-0.00025 by dsimp [a];ring]
  exact le_of_eq (by field_simp)


theorem HeadData.pair_integral_at_lowerEdge (h : HeadData t T c) :
    (∫ b in Icc (-1:ℝ) 1, pairIntegrand t b c) ≤
      √(reciprocalLimit T * (pairEndpointCap T c * endpointMass t c)) := by
  have ha : T < c - 0.00025 := by linarith [h.c_sub_T]
  let f := fun b => parabolicWeight b / (c+t*b-0.00025)
  let g := fun b => parabolicWeight b * endpointSample (c-0.00025) (t*b)
  have hf : IntegrableOn f (Icc (-1:ℝ) 1) := by
    apply ContinuousOn.integrableOn_Icc
    exact parabolicWeight_continuous.continuousOn.div
      (show ContinuousOn (fun b => c+t*b-0.00025) (Icc (-1:ℝ) 1) by fun_prop)
      (fun _ hb => (h.translated_pos le_rfl hb (le_refl (-0.00025:ℝ))).ne')
  have hg : IntegrableOn g (Icc (-1:ℝ) 1) :=
    (parabolicWeight_continuous.continuousOn.mul
      (endpointSample_continuous h ha)).integrableOn_Icc
  have hm := integral_sq_le_product_sqrt hf (hg.const_mul (pairEndpointCap T c))
    (u:=fun b => pairIntegrand t b c)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
      exact div_nonneg (parabolicWeight_nonneg hb)
        (h.translated_pos le_rfl hb (le_refl (-0.00025:ℝ))).le)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
      have h1 : 0 < c-0.00025+t*b := by linarith [(abs_le.mp (abs_scaled_le h hb)).1]
      exact mul_nonneg h.pairEndpointCap_pos.le (mul_nonneg (parabolicWeight_nonneg hb)
        (div_nonneg (mul_pos (h.T_pos.trans ha) (exp_pos _)).le h1.le)))
    (h.pairIntegrand_integrable le_rfl).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
      exact h.pairIntegrand_endpoint_sq hb)
  refine hm.2.trans (sqrt_le_sqrt ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_right h.reciprocal_mass_le
    (mul_nonneg h.pairEndpointCap_pos.le (endpointMass_nonneg h le_rfl))

theorem HeadData.pairDensity_lowerEdge (h : HeadData t T c) :
    widthRatio t * pairDensity t T c ≤ pairFactor T *
      √(reciprocalLimit T * (pairEndpointCap T c * endpointMass t c)) := by
  rw [pairDensity_eq,← mul_assoc,mul_div_cancel₀ _ h.widthRatio_pos.ne']
  exact mul_le_mul_of_nonneg_left h.pair_integral_at_lowerEdge (pairFactor_nonneg T)


end StrictPolya
end
end

/-! ## Endpoint and midpoint identities for a translated pair of profiles -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
open scoped InnerProductSpace
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {σ t T c δ b x u : ℝ}

def firstOffset (D r : ℝ) := -r-D/4

def endpointOffset (t δ b x u D r : ℝ) :=
  r-D/4 + 2*(t+t*b)*(x+t*b+δ-u) - (t+t*b)^2

def midpointShift (ρ v : Ambient d) (j : Fin d) (σ t b : ℝ) :=
  axisShift ρ j σ t b - (1/2:ℝ) • v

def endpointProfile (ρ v : Ambient d) (j : Fin d) (σ t : ℝ) (ξ : Ambient d) :=
  levelProfile (radialGap (ξ-v + axisShift ρ j σ t (-1)))

theorem HeadData.endpoint_le (h : HeadData t T c) (hσ : |σ| = 1)
    (ρ v ξ : Ambient d) (j : Fin d) (hδ : -0.00025 ≤ σ*ρ j)
    (hx : c ≤ σ*ξ j) (hu : σ*v j ≤ 0.017) (hb : b ∈ Icc (-1:ℝ) 1) :
    levelProfile (radialGap (ξ-v + axisShift ρ j σ t b)) ≤ endpointProfile ρ v j σ t ξ := by
  apply strictMono_levelProfile.monotone
  rw [axisShift_gap hσ, axisShift_gap hσ, PiLp.sub_apply]
  have h₁ : 0 ≤ t + t*b := by nlinarith only [h.pos,hb.1]
  have h₂ : 0 ≤ 2*(σ*(ξ j-v j)+σ*ρ j) + t*b - t := by
    linarith only [h₁,hδ,hx,hu,h.c_sub_T,h.le]
  linarith only [mul_nonneg h₁ h₂]

theorem HeadData.endpoint_sup (h : HeadData t T c) (hσ : |σ| = 1)
    (ρ v ξ : Ambient d) (j : Fin d) (hδ : -0.00025 ≤ σ*ρ j)
    (hx : c ≤ σ*ξ j) (hu : σ*v j ≤ 0.017) :
    sSup ((fun b => levelProfile (radialGap (ξ-v + axisShift ρ j σ t b))) ''
      Icc (-1:ℝ) 1) = endpointProfile ρ v j σ t ξ := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨-1,by norm_num,rfl⟩,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  exact h.endpoint_le hσ ρ v ξ j hδ hx hu hb

theorem midpointShift_self (hσ : |σ| = 1) (ρ v : Ambient d) (j : Fin d) (t b : ℝ) :
    σ * midpointShift ρ v j σ t b j = t*b + σ*ρ j - σ*v j/2 := by
  rw [midpointShift,PiLp.sub_apply,mul_sub,axisShift_self hσ,PiLp.smul_apply,smul_eq_mul]
  ring

theorem midpointShift_other (ρ v : Ambient d) (j : Fin d) (σ t b : ℝ) {l : Fin d} (hl : l ≠ j) :
    midpointShift ρ v j σ t b l = (ρ - (1/2:ℝ) • v) l := by
  rw [midpointShift,PiLp.sub_apply,axisShift_other _ _ _ _ _ hl,PiLp.sub_apply]

theorem radialGap_midpoint_first (ξ a v : Ambient d) :
    let m := ξ + (a - (1/2:ℝ) • v)
    radialGap (ξ+a) = radialGap m + firstOffset (‖v‖^2) ⟪m,v⟫_ℝ := by
  intro m
  have he : ξ+a = m + (1/2:ℝ) • v := by unfold m; abel
  rw [he, radialGap,radialGap,norm_add_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), firstOffset]
  ring

theorem radialGap_midpoint_second (ξ a v : Ambient d) :
    let m := ξ + (a - (1/2:ℝ) • v)
    radialGap (ξ-v+a) = radialGap m + (⟪m,v⟫_ℝ-‖v‖^2/4) := by
  intro m
  have he : ξ-v+a = m - (1/2:ℝ) • v := by
    unfold m
    rw [show ξ+(a-(1/2:ℝ) • v)-(1/2:ℝ) • v =
      ξ+a-((1/2:ℝ) • v + (1/2:ℝ) • v) by abel,← add_smul]
    norm_num
    abel
  rw [he, radialGap,radialGap,norm_sub_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem radialGap_midpoint_endpoint (hσ : |σ| = 1) (ρ v ξ : Ambient d) (j : Fin d) (t b : ℝ) :
    let m := ξ + midpointShift ρ v j σ t b
    radialGap (ξ-v+axisShift ρ j σ t (-1)) = radialGap m +
      endpointOffset t (σ*ρ j) b (σ*ξ j) (σ*v j) (‖v‖^2) ⟪m,v⟫_ℝ := by
  intro m
  have h := radialGap_midpoint_second ξ (axisShift ρ j σ t b) v
  change radialGap (ξ-v+axisShift ρ j σ t b) = radialGap m + (⟪m,v⟫_ℝ-‖v‖^2/4) at h
  rw [axisShift_gap hσ,PiLp.sub_apply] at h
  rw [axisShift_gap hσ,PiLp.sub_apply,endpointOffset]
  linarith only [h]

/-- The gain from moving to the midpoint is uniform in the signed
component of the displacement and in the additional direction. -/
theorem HeadData.pairExponent_bound (h : HeadData t T c) (hδ : -0.00025 ≤ δ)
    (hx : c ≤ x) (hb : b ∈ Icc (-1:ℝ) 1) (hu : u ≤ 0.017) (D r : ℝ) :
    (firstOffset D r + endpointOffset t δ b x u D r)/2 - (x+t*b+δ-u/2)^2 ≤
      -D/4 + pairExponent t b x := by
  let y := x+t*b-0.00025
  let z := x+t*b+δ
  let l := t+t*b
  have hl : 0 ≤ l := by unfold l; nlinarith only [h.pos,hb.1]
  have hz : y ≤ z := by unfold y z; linarith only [hδ]
  have hy : 0.109 < y := h.translated_lb hx hb le_rfl
  have hyl : 0 ≤ y-l := by unfold y l; linarith only [h.c_sub_T,h.le,hx]
  have hzl : 0 ≤ z-l := hyl.trans (sub_le_sub_right hz _)
  have hv : u*(z-l) ≤ 0.017*z :=
    (mul_le_mul_of_nonneg_right hu hzl).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ hl) (by norm_num))
  have hsq := pow_le_pow_left₀ hyl (sub_le_sub_right hz l) 2
  have hq := mul_nonneg (sub_nonneg.mpr hz)
    (show 0 ≤ z+y - 2*0.017 by linarith only [hy,hz])
  have h1 : (firstOffset D r + endpointOffset t δ b x u D r)/2 - (x+t*b+δ-u/2)^2 =
      -D/4 - z^2/2 - (z-l)^2/2 + u*(z-l)-u^2/4 := by unfold z l firstOffset endpointOffset; ring
  have h2 : pairExponent t b x = -y^2/2 - (y-l)^2/2 + 0.017*y := by unfold pairExponent y l; ring
  rw [h1,h2]
  linarith only [hv,hsq,hq,sq_nonneg u]

end StrictPolya
end
end

/-! ## Gaussian decay with a second inserted profile -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 650000


variable {t T c x b : ℝ}

private theorem pairEndpointCap_numeric {e C : ℝ} (ha : 0 < c-0.00025)
    (he : exp (0.034*(c-0.00025+T)-(c-0.00025-T)^2-(c-0.00025)^2) ≤ e)
    (hc : 0 ≤ C) (hn : e ≤ C*(3.14159*(c-0.00025))) : pairEndpointCap T c ≤ C := by
  rw [pairEndpointCap]
  dsimp only
  rw [div_le_iff₀ (by positivity)]
  exact he.trans (hn.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (lt_trans (by norm_num) pi_gt_d20).le ha.le) hc))

def pairAnchor (T : ℝ) : ℝ := if T = 0.72 then 8.75 else 12.7

theorem HeadData.pairDensity_anchor (h : HeadData t T c) :
    widthRatio t * pairDensity t T c ≤ pairAnchor T := by
  have hp := endpointMass_nonneg h le_rfl
  apply h.pairDensity_lowerEdge.trans
  rcases h.group with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h1 : pairEndpointCap 0.72 0.83 ≤ 0.20071 := by
      apply pairEndpointCap_numeric (e:=0.523176) (by norm_num) _ (by norm_num) (by norm_num)
      exact (exp_bounds (l:=0) (by norm_num) (by norm_num [expSeries]) (by norm_num [expSeries])).2
    have h2 := mul_le_mul h1 (endpointMass_first h) hp (by norm_num)
    rw [show reciprocalLimit 0.72 = 1.3 by norm_num [reciprocalLimit],
      show pairAnchor 0.72 = 8.75 by norm_num [pairAnchor]]
    refine le_trans (mul_le_mul contour_first_pair_bound.le
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 (by norm_num))) (sqrt_nonneg _) (by norm_num)) ?_
    rw [← sq_le_sq₀ (by positivity) (by norm_num),mul_pow,sq_sqrt (by positivity)]
    norm_num
  · have h1 : pairEndpointCap 0.45 0.58 ≤ 0.39952 := by
      apply pairEndpointCap_numeric (e:=0.727652) (by norm_num) _ (by norm_num) (by norm_num)
      exact (exp_bounds (l:=0) (by norm_num) (by norm_num [expSeries]) (by norm_num [expSeries])).2
    have h2 := mul_le_mul h1 (endpointMass_second h) hp (by norm_num)
    rw [show reciprocalLimit 0.45 = 1.85 by norm_num [reciprocalLimit],
      show pairAnchor 0.45 = 12.7 by norm_num [pairAnchor]]
    refine le_trans (mul_le_mul contour_second_pair_bound.le
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 (by norm_num))) (sqrt_nonneg _) (by norm_num)) ?_
    rw [← sq_le_sq₀ (by positivity) (by norm_num),mul_pow,sq_sqrt (by positivity)]
    norm_num

theorem pairExponent_deriv (t b x : ℝ) :
    HasDerivAt (pairExponent t b)
      (-(x+t*b-0.00025) - (x-0.00025-t) + 0.017) x := by
  have hx := hasDerivAt_id' x
  have hy := (hx.add_const (t*b)).sub_const 0.00025
  have hz := (hx.sub_const 0.00025).sub_const t
  have hd := (((hy.pow 2).neg.div_const 2).sub ((hz.pow 2).div_const 2)).add
    (hy.const_mul 0.017)
  convert hd using 1
  · rfl
  · norm_num
    ring

theorem HeadData.pairIntegrand_deriv (h : HeadData t T c)
    (hx : c ≤ x) (hb : b ∈ Icc (-1:ℝ) 1) :
    let y := x+t*b-0.00025
    HasDerivAt (pairIntegrand t b)
      ((-y-(x-0.00025-t)+0.017-1/y)*pairIntegrand t b x) x := by
  intro y
  have hy : 0 < y := h.translated_pos hx hb (le_refl (-0.00025:ℝ))
  have h1 := ((hasDerivAt_id' x).add_const (t*b)).sub_const 0.00025
  have hd := h1.congr_deriv (div_mul_cancel₀ (1:ℝ) hy.ne').symm
  exact rate_const_mul (rate_div (rate_exp (pairExponent_deriv t b x))
    (rate_const_mul hd (√π)) (mul_pos (sqrt_pos_of_pos pi_pos) hy)) _

theorem HeadData.pairIntegrand_decay (h : HeadData t T c)
    (hx : c ≤ x) (hb : b ∈ Icc (-1:ℝ) 1) :
    pairIntegrand t b x ≤ pairIntegrand t b c * exp (-2.09*(x-c)-(x-c)^2/2) := by
  let φ := fun y => 2.09*(y-c)+(y-c)^2/2
  have hφ (y : ℝ) : HasDerivAt φ (2.09+(y-c)) y := by
    have hd := (hasDerivAt_id' y).sub_const c
    convert (hd.const_mul 2.09).add ((hd.pow 2).div_const 2) using 1
    norm_num
  rw [show -2.09*(x-c)-(x-c)^2/2 = φ c - φ x by unfold φ;ring]
  apply rate_decrease hx
    (h.pairIntegrand_continuous continuousOn_id (b:=fun _ => b) continuousOn_const
      (fun _ hy => hy.1) (fun _ _ => hb))
    (fun _ hy => h.pairIntegrand_nonneg hy.1.le hb) (by unfold φ;fun_prop) hφ
  intro u hu
  let y := u+t*b-0.00025
  have hy : 0 < y := h.translated_pos hu.1.le hb (le_refl (-0.00025:ℝ))
  have h1 : 2 ≤ y+1/y := by
    apply le_of_mul_le_mul_right _ hy
    rw [add_mul,div_mul_cancel₀ _ hy.ne']
    nlinarith [sq_nonneg (y-1)]
  refine ⟨_,?_,h.pairIntegrand_deriv hu.1.le hb⟩
  change -y-(u-0.00025-t)+0.017-1/y+(2.09+(u-c)) ≤ 0
  linarith [h.c_sub_T,h.le]

theorem HeadData.pairDensity_decay (h : HeadData t T c) (hx : c ≤ x) :
    pairDensity t T x ≤ pairAnchor T / widthRatio t * exp (-2.09*(x-c)-(x-c)^2/2) := by
  have h1 : pairDensity t T c ≤ pairAnchor T / widthRatio t :=
    (le_div_iff₀ h.widthRatio_pos).mpr (by rw [mul_comm];exact h.pairDensity_anchor)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (exp_pos _).le)
  rw [pairDensity_eq,pairDensity_eq,mul_assoc,← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (pairFactor_nonneg T) h.widthRatio_pos.le)
  exact setIntegral_mono_on (h.pairIntegrand_integrable hx)
    ((h.pairIntegrand_integrable le_rfl).mul_const _) measurableSet_Icc
      (fun _ hb => h.pairIntegrand_decay hx hb)


end StrictPolya
end
end

/-! ## Window and oscillation masses of the pair density -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 700000


def pairWindowLimit (T : ℝ) := if T = 0.72 then (9.2:ℝ) else 13.2
def pairMassLimit (T : ℝ) := if T = 0.72 then (3.9:ℝ) else 5.6

theorem pairAnchor_pos (T : ℝ) : 0 < pairAnchor T := by unfold pairAnchor; split <;> norm_num

variable {t T c x : ℝ}

theorem HeadData.pairDensity_le (h : HeadData t T c) (hx : c ≤ x) :
    pairDensity t T x ≤ pairAnchor T / widthRatio t :=
  (h.pairDensity_decay hx).trans (mul_le_of_le_one_right
    (div_pos (pairAnchor_pos T) h.widthRatio_pos).le
      (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x-c)])))

theorem HeadData.pairDensity_tail (h : HeadData t T c) (hx : 2.292 ≤ x) :
    pairDensity t T x ≤ pairAnchor T / widthRatio t * 0.02 := by
  refine (h.pairDensity_decay (by linarith [h.c_bounds.2])).trans
    (mul_le_mul_of_nonneg_left ?_ (div_pos (pairAnchor_pos T) h.widthRatio_pos).le)
  have h1 : 1.462 ≤ x-c := by linarith [h.c_bounds.2]
  have h2 : -2.09*(x-c)-(x-c)^2/2 ≤ -4 := by nlinarith
  refine (exp_le_exp.mpr h2).trans ?_
  exact (exp_bounds_scaled (n:=4) (l:=0) (by decide) (by norm_num)
    (by norm_num [expSeries]) (by norm_num [expSeries]) (by norm_num [expSeries])).2

theorem HeadData.pairDensity_mass (h : HeadData t T c) :
    (∫ x in Icc c 2.4, pairDensity t T x) ≤ pairMassLimit T / widthRatio t := by
  have hc : c ≤ 2.4 := by linarith [h.c_bounds.2]
  have ha := div_pos (pairAnchor_pos T) h.widthRatio_pos
  have he : exp (1/8) ≤ 1.134 :=
    (exp_bounds (l:=1) (by norm_num) (by norm_num [expSeries]) (by norm_num [expSeries])).2
  calc
    _ ≤ ∫ x in Icc c 2.4, pairAnchor T / widthRatio t * 1.134 * exp (-2.59*(x-c)) := by
      apply setIntegral_mono_on h.pairDensity_continuous.integrableOn_Icc
        ((show Continuous (fun x => pairAnchor T / widthRatio t * 1.134 * exp (-2.59*(x-c)))
          by fun_prop).continuousOn.integrableOn_Icc) measurableSet_Icc
      intro x hx
      refine (h.pairDensity_decay hx.1).trans ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ha.le
      refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
      rw [← exp_add,exp_le_exp]
      nlinarith [sq_nonneg (x-c-1/2)]
    _ ≤ _ := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hc, exp_decay_integral (by norm_num : (0:ℝ)<2.59)]
      refine le_trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self (1:ℝ) (exp_pos _).le) (by norm_num))
          (mul_nonneg ha.le (by norm_num))) ?_
      have ht := h.widthRatio_pos
      field_simp
      rcases h.group with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num [pairMassLimit,pairAnchor]

theorem HeadData.pairDensity_factor_mass (h : HeadData t T c) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc c 2.4, f x ∈ Icc (0:ℝ) 1) :
    (∫ x in Icc c 2.4, pairDensity t T x * f x) ≤ pairMassLimit T / widthRatio t := by
  apply le_trans _ h.pairDensity_mass
  refine integral_mono_of_nonneg ?_ h.pairDensity_continuous.integrableOn_Icc ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (h.pairDensity_nonneg hx.1) (hf x hx).1
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_le_of_le_one_right (h.pairDensity_nonneg hx.1) (hf x hx).2

/-- A translated closed interval of prescribed width. -/
def band (a w x : ℝ) : ℝ := (Icc a (a+w)).indicator (fun _ => (1:ℝ)) x

theorem band_nonneg (a w x : ℝ) : 0 ≤ band a w x := indicator_nonneg (fun _ _ => zero_le_one) _

theorem band_integrable (a w : ℝ) : Integrable (band a w) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const)

theorem band_integral (a : ℝ) {w : ℝ} (hw : 0 ≤ w) : (∫ x, band a w x) = w := by
  change (∫ x, (Icc a (a+w)).indicator (fun _ => (1:ℝ)) x) = w
  rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,smul_eq_mul,mul_one]
  rw [add_sub_cancel_left,max_eq_left hw]

theorem band_shift (a w x v : ℝ) : band a w (x-v) = band (a+v) w x := by
  have he : x-v ∈ Icc a (a+w) ↔ x ∈ Icc (a+v) (a+v+w) := by
    rw [mem_Icc,mem_Icc]
    constructor <;> rintro ⟨hx,hx'⟩ <;> constructor <;> linarith
  simp only [band, indicator, he]


theorem HeadData.pairDensity_windows (h : HeadData t T c) {w v a d : ℝ}
    (hw : 0 ≤ w) (hd : 2.292 ≤ d+v) :
    (∫ x in Icc c 2.4, pairDensity t T x * (band a w (x-v) + band d w (x-v))) ≤
      w * (pairWindowLimit T / widthRatio t) := by
  let K := pairAnchor T / widthRatio t
  have hk : 0 < K := div_pos (pairAnchor_pos T) h.widthRatio_pos
  let g := fun x => K * band (a+v) w x + K*0.02 * band (d+v) w x
  have hi : Integrable g := ((band_integrable _ _).const_mul _).add
    ((band_integrable _ _).const_mul _)
  have hp (x : ℝ) : 0 ≤ g x :=
    add_nonneg (mul_nonneg hk.le (band_nonneg _ _ _)) (mul_nonneg (by positivity)
      (band_nonneg _ _ _))
  simp_rw [band_shift a w _ v,band_shift d w _ v]
  refine le_trans ?_ (le_trans (setIntegral_le_integral (s:=Icc c 2.4) hi
    (Filter.Eventually.of_forall hp)) ?_)
  · refine integral_mono_of_nonneg ?_ hi.integrableOn ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact mul_nonneg (h.pairDensity_nonneg hx.1)
        (add_nonneg (band_nonneg _ _ _) (band_nonneg _ _ _))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_right (h.pairDensity_le hx.1)
        (band_nonneg _ _ _)) ?_
      by_cases he : x ∈ Icc (d+v) (d+v+w)
      · exact mul_le_mul_of_nonneg_right (h.pairDensity_tail (hd.trans he.1)) (band_nonneg _ _ _)
      · simp [band,he]
  · have hs : pairAnchor T * (1+0.02) ≤ pairWindowLimit T := by
      rcases h.group with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num [pairAnchor,pairWindowLimit]
    unfold g
    rw [integral_add ((band_integrable _ _).const_mul _) ((band_integrable _ _).const_mul _),
      integral_const_mul,integral_const_mul,band_integral _ hw,band_integral _ hw]
    dsimp [K]
    exact le_trans (le_of_eq (by ring : _ =
      w * ((pairAnchor T * (1+0.02))/widthRatio t)))
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs h.widthRatio_pos.le) hw)

theorem HeadData.pairDensity_translated_bands (h : HeadData t T c)
    {s v : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hv : |v| ≤ 0.017) :
    (∫ x in Icc c 2.4, pairDensity t T x * (band (c+0.000001) 0.09 (x-s*v) +
      band 2.309999 0.09 (x-s*v))) ≤ 0.09 * (pairWindowLimit T / widthRatio t) := by
  apply h.pairDensity_windows (by norm_num)
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hs.1,hs.2]

theorem HeadData.pairDensity_sine (h : HeadData t T c)
    (θ : ℝ → ℝ) (hθ : ∀ x, θ x ∈ Icc 0 π) (v : ℝ) :
    (∫ x in Icc c 2.4, pairDensity t T x * (sin (θ x) * sin (θ (x-v)))) ≤
      pairMassLimit T / widthRatio t := by
  apply h.pairDensity_factor_mass
  intro x hx
  have hs (y : ℝ) := sin_nonneg_of_nonneg_of_le_pi (hθ y).1 (hθ y).2
  exact ⟨mul_nonneg (hs _) (hs _),(mul_le_of_le_one_right (hs _) (sin_le_one _)).trans (sin_le_one _)⟩


end StrictPolya
end
end

/-! ## The translated two-profile radial estimate -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {t T c δ b x u : ℝ}

def pairKernel (t δ b x u D s r : ℝ) :=
  axisKernel t δ b x (s + firstOffset D r) *
    levelProfile (s + endpointOffset t δ b x u D r)

theorem pairKernel_measurable {X : Type*} [MeasurableSpace X] {b x s r : X → ℝ}
    (t δ u D : ℝ) (bm : Measurable b) (xm : Measurable x) (sm : Measurable s)
    (rm : Measurable r) : Measurable (fun z => pairKernel t δ (b z) (x z) u D (s z) (r z)) := by
  have h₁ : Measurable (fun z => s z + firstOffset D (r z)) := by
    unfold firstOffset
    fun_prop
  have h₂ : Measurable (fun z => s z + endpointOffset t δ (b z) (x z) u D (r z)) := by
    unfold endpointOffset
    fun_prop
  have h := (axisKernel_measurable t δ bm xm h₁).mul (continuous_levelProfile.measurable.comp h₂)
  simpa only [pairKernel,Function.comp_def,Pi.mul_def] using h

theorem HeadData.pairKernel_nonneg (h : HeadData t T c) (hδ : -0.00025 ≤ δ)
    (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1) (u D s r : ℝ) :
    0 ≤ pairKernel t δ b x u D s r :=
  mul_nonneg (h.axisKernel_nonneg hδ hx hb _) (levelProfile_pos _).le

theorem HeadData.pairKernel_product (h : HeadData t T c) (hδ : -0.00025 ≤ δ)
    (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1) (u D r : ℝ) :
    Integrable (fun s => exp (-s) * pairKernel t δ b x u D s r) ∧
    (∫ s, exp (-s) * pairKernel t δ b x u D s r) ≤
      (1 / widthRatio t * (parabolicWeight b / (x+t*b+δ))) *
        (exp ((firstOffset D r + endpointOffset t δ b x u D r)/2) *
          √(profileIntegral 2 0.938 0.062 * contourBound 2 T 2.4)) := by
  let α := firstOffset D r
  let β := endpointOffset t δ b x u D r
  let K := 1 / widthRatio t * (parabolicWeight b / (x+t*b+δ))
  let f (s : ℝ) := exp (-s) * parabolicProfile t b x (s+α) * levelProfile (s+β)
  have hi : Integrable f ∧ (∫ s, f s) ≤ exp ((α+β)/2) *
      √(parabolicIntegral 2 t b x * profileIntegral 2 0.938 0.062) :=
    mixedProfile_product (mul_pos (by norm_num) (h.coeff_slow hx hb))
      (mul_pos (by norm_num) (h.coeff_fast hx hb)) (by norm_num) (by norm_num) α β
  have he (s) : exp (-s) * pairKernel t δ b x u D s r = K * f s := by
    unfold pairKernel axisKernel K f α β
    ring
  have hK : 0 ≤ K := mul_nonneg (one_div_pos.mpr h.widthRatio_pos).le
    (div_nonneg (parabolicWeight_nonneg hb) (h.translated_pos hx.1 hb hδ).le)
  simp_rw [he]
  refine ⟨hi.1.const_mul _,?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hK
  have hp := (standard_profileIntegral (.inr rfl)).1
  have hc := (h.integral_le_contourBound (.inr rfl) hx hb).trans
    (h.contourBound_mono (.inr rfl) hx.1 ⟨hx.2,le_rfl⟩)
  apply hi.2.trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply sqrt_le_sqrt
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hc hp.le

theorem HeadData.pairKernel_bound (h : HeadData t T c) (hδ : -0.00025 ≤ δ)
    (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1) (hu : u ≤ 0.017) (D r : ℝ) :
    1.006 * (∫ s, exp (-s) * pairKernel t δ b x u D s r) * gaussDensity (x+t*b+δ-u/2) ≤
      exp (-D/4) * (pairFactor T / widthRatio t * pairIntegrand t b x) := by
  have hp := (h.pairKernel_product hδ hx hb u D r).2
  have he := exp_le_exp.mpr (h.pairExponent_bound hδ hx.1 hb hu D r)
  let y := x+t*b-0.00025
  let z := x+t*b+δ
  have hy : 0 < y := h.translated_pos hx.1 hb le_rfl
  have hz : y ≤ z := by unfold y z; linarith only [hδ]
  have hq := div_le_div₀ (exp_pos _).le he
    (mul_pos (sqrt_pos_of_pos pi_pos) hy) (mul_le_mul_of_nonneg_left hz (sqrt_nonneg _))
  let K := pairFactor T / widthRatio t * parabolicWeight b
  have hK : 0 ≤ K := mul_nonneg
    (div_nonneg (pairFactor_nonneg _) h.widthRatio_pos.le) (parabolicWeight_nonneg hb)
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by norm_num)) (gaussDensity_pos _).le)
  apply le_trans _ ((mul_le_mul_of_nonneg_left hq hK).trans ?_)
  · unfold gaussDensity K pairFactor z
    rw [sub_eq_add_neg _ ((x+t*b+δ-u/2)^2),exp_add,
      div_mul_eq_div_div _ (√π) (x+t*b+δ)]
    exact le_of_eq (by ring)
  · unfold K pairIntegrand y
    rw [exp_add]
    exact le_of_eq (by ring)

end StrictPolya
end
end

/-! ## Pair Domination -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
open scoped InnerProductSpace
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {d k : ℕ} {σ t T c : ℝ} {i : Fin k} {w : Ambient k → ℝ}

theorem otherGauss_midpoint (e : Fin k → Fin d) (he : Function.Injective e)
    (i : Fin k) (ρ v : Ambient d) (σ t b : ℝ) (z : Ambient k) :
    otherGauss i (retainCoords e (midpointShift ρ v (e i) σ t b)) z =
      otherGauss i (retainCoords e (ρ - (1/2:ℝ) • v)) z :=
  otherGauss_congr (i := i) (a := retainCoords e (midpointShift ρ v (e i) σ t b))
    (a' := retainCoords e (ρ - (1/2:ℝ) • v)) (fun l hl =>
      midpointShift_other ρ v (e i) σ t b (l := e l) (he.ne hl)) z

theorem headProfileMass_mul_endpoint (hσ : |σ| = 1) (ρ v ξ : Ambient d) (j : Fin d) (t : ℝ) :
    headProfileMass ρ j σ t ξ * endpointProfile ρ v j σ t ξ =
      ∫ b in Icc (-1:ℝ) 1, pairKernel t (σ*ρ j) b (σ*ξ j) (σ*v j) (‖v‖^2)
        (radialGap (ξ + midpointShift ρ v j σ t b)) ⟪ξ + midpointShift ρ v j σ t b,v⟫_ℝ := by
  rw [headProfileMass_eq,← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Icc (fun b _ => ?_)
  rw [endpointProfile,radialGap_midpoint_first ξ (axisShift ρ j σ t b) v,
    radialGap_midpoint_endpoint hσ ρ v ξ j t b]
  rfl

/-- The radial and parabolic integrations for the product of the head
profile and the displaced endpoint supremum. -/
theorem AxisTest.pair_domination (hw : AxisTest i σ c w) (h : HeadData t T c)
    (hd : 100000000 ≤ d) (hk : k ≤ 1500)
    (e : Fin k → Fin d) (he : Function.Injective e) (ρ v : Ambient d)
    (hδ : -0.00025 ≤ σ*ρ (e i)) (hu : σ*v (e i) ≤ 0.017) :
    let f (ξ : Ambient d) := w (retainCoords e ξ) *
      (headProfileMass ρ (e i) σ t ξ * endpointProfile ρ v (e i) σ t ξ)
    Integrable f (angularFrequencyMeasure d) ∧
    (∫ ξ, f ξ ∂angularFrequencyMeasure d) ≤ phaseDensity d * exp (-‖v‖^2/4) *
      ∫ z, w z * (pairDensity t T (σ*z i) * otherGauss i (retainCoords e (ρ-(1/2:ℝ) • v)) z) := by
  let j := e i
  let a := midpointShift ρ v j σ t
  let δ := σ*ρ j
  let u := σ*v j
  let D := ‖v‖^2
  let F (b : ℝ) (ξ : Ambient d) := w (retainCoords e ξ) *
    pairKernel t δ b (σ*ξ j) u D (radialGap (ξ+a b)) ⟪ξ+a b,v⟫_ℝ
  let A (b x : ℝ) := exp (-D/4) * (pairFactor T / widthRatio t * pairIntegrand t b x)
  have fm : Measurable (Function.uncurry F) := by
    have hc := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable
    have hm : Measurable (fun p : ℝ × Ambient d => σ*p.2 j) :=
      measurable_const.mul (hc.comp measurable_snd)
    have ha : Continuous a := (axisShift_continuous ρ j σ t).sub continuous_const
    have hm' : Continuous (fun p : ℝ × Ambient d => p.2+a p.1) :=
      continuous_snd.add (ha.comp continuous_fst)
    have hq := pairKernel_measurable t δ u D measurable_fst hm
      ((radialGap_continuous d).comp hm').measurable
      (hm'.inner (𝕜 := ℝ) (continuous_const (y := v))).measurable
    exact (hw.meas.comp ((retainCoords_continuous e).measurable.comp measurable_snd)).mul hq
  have fp (b) (hb : b ∈ Icc (-1:ℝ) 1) (ξ) : 0 ≤ F b ξ := by
    by_cases hz : w (retainCoords e ξ) = 0
    · simp [F,hz]
    · exact mul_nonneg (hw.bounds _).1
        (h.pairKernel_nonneg hδ (hw.support _ hz) hb u D _ _)
  have ac : ContinuousOn (Function.uncurry A) (Icc (-1:ℝ) 1 ×ˢ Icc c 2.4) := by
    have hf : ContinuousOn (fun p : ℝ × ℝ => pairIntegrand t p.1 p.2)
        (Icc (-1:ℝ) 1 ×ˢ Icc c 2.4) :=
      h.pairIntegrand_continuous continuous_snd.continuousOn continuous_fst.continuousOn
        (fun _ hp => hp.2.1) (fun _ hp => hp.1)
    exact continuousOn_const.mul (continuousOn_const.mul hf)
  have ap (b) (hb : b ∈ Icc (-1:ℝ) 1) (x) (hx : x ∈ Icc c 2.4) : 0 ≤ A b x :=
    mul_nonneg (exp_pos _).le (mul_nonneg (div_nonneg (pairFactor_nonneg _)
      h.widthRatio_pos.le) (h.pairIntegrand_nonneg hx.1 hb))
  have ha := hw.average (μ := angularFrequencyMeasure d) (C := phaseDensity d)
    (retainCoords e (ρ-(1/2:ℝ) • v)) F fm A ac ap (by
      intro b hb
      refine ⟨fp b hb, ?_⟩
      have hp : Measurable (fun z : ℝ × ℝ × ℝ => pairKernel t δ b z.1 u D z.2.1 z.2.2) :=
        pairKernel_measurable (X := ℝ × ℝ × ℝ) (b := fun _ => b) (x := Prod.fst)
          (s := fun p => p.2.1) (r := fun p => p.2.2) t δ u D measurable_const measurable_fst
          (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
      have hc : Continuous (fun x : ℝ => (b,x)) := continuous_const.prodMk continuous_id
      have hac := ac.comp hc.continuousOn
        (show MapsTo (fun x => (b,x)) (Icc c 2.4) _ from fun _ hx => ⟨hb,hx⟩)
      change ContinuousOn (A b) (Icc c 2.4) at hac
      have hr := hw.radial hd (by omega) e he (a b) v (fun x s r => pairKernel t δ b x u D s r)
        hp (fun _ hx s r => h.pairKernel_nonneg hδ hx hb u D s r) hac (fun x hx r => by
          refine ⟨(h.pairKernel_product hδ hx hb u D r).1, ?_⟩
          rw [show σ * a b (e i) = t*b + σ*ρ (e i) - σ*v (e i)/2
            from midpointShift_self hw.sign ρ v j t b,← add_sub_assoc,← add_assoc]
          exact h.pairKernel_bound hδ hx hb hu D r)
      dsimp only [a,j] at hr
      simp_rw [otherGauss_midpoint e he] at hr
      exact hr)
  have heq (ξ) : (∫ b in Icc (-1:ℝ) 1, F b ξ) = w (retainCoords e ξ) *
      (headProfileMass ρ (e i) σ t ξ * endpointProfile ρ v (e i) σ t ξ) := by
    rw [headProfileMass_mul_endpoint hw.sign, ← integral_const_mul]
  have heq' (x) : (∫ b in Icc (-1:ℝ) 1, A b x) =
      exp (-‖v‖^2/4) * pairDensity t T x := by
    unfold A
    rw [integral_const_mul, integral_const_mul, pairDensity_eq]
  simp_rw [heq,heq'] at ha
  refine ⟨ha.1,ha.2.trans_eq ?_⟩
  rw [mul_assoc,← integral_const_mul (exp (-‖v‖^2/4))]
  apply congrArg (fun t => phaseDensity d * t)
  apply integral_congr_ae
  filter_upwards with z
  ring

end StrictPolya
end
end
