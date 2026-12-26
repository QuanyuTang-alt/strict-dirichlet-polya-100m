/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Refinement.Momentum
public import HighDimPolya.Resolvent.Compression
import Mathlib.Tactic

/-! # Weighted range estimates -/

/-! ## Corrected Fourier operators and upper-strip compression

The compact compression is the same U† M U on L²(Ω). Its inverse
in the upper primary strip is proved from the corrected
symbol. No inverse, trace, count or averaging estimate is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

lemma profile_im_neg {ξ : Ambient d} (hb : D.b ξ≠0) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    (D.profile z ξ).im<0 := by
  have hs := D.support ξ hb
  have hheight : primaryStripHeight n≤Real.pi/(48*((n:ℝ)+2)) := by
    unfold primaryStripHeight
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hzi : z.im≤Real.pi/(48*((n:ℝ)+2)) :=
    (le_abs_self _).trans (hz.2.le.trans hheight)
  have h := actualPrimaryComplexProfile_weighted_sector D.E D.t D.r ξ D.j D.hσ
    hs.1 hs.2 D.hr (D.B ξ) (gradientLiftWeight_half_le _ _ _) hz.1.le hu.le hzi
  let q := liftedProfile D.t (D.B ξ) (actualPrimaryOffset D.E D.r ξ D.j D.σ z).re
  have hq : 0<q := liftedProfile_pos _ _ _
  have hnum : 0<profileSlope D.t*q*z.im/50 :=
    div_pos (mul_pos (mul_pos (profileSlope_pos _) hq) hu) (by norm_num)
  have hw : 0<1+(1+(D.B ξ).val)*q :=
    add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg
      (by linarith [(D.B ξ).property]) hq.le)
  change profileSlope D.t*q*z.im/50≤-(D.profile z ξ).im*(1+(1+(D.B ξ).val)*q) at h
  nlinarith

lemma correctedRaw_strict_sign {l : ℝ} (hl : 0<l) (γ : ℝ)
    (hγ : |γ| * (1+4/l)≤1/2) {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (ξ : Ambient d) :
    D.correctedRaw l (γ:ℂ) z ξ=0 ∨ (D.correctedRaw l (γ:ℂ) z ξ).im<0 := by
  by_cases hb : D.b ξ=0
  · left
    simp [correctedRaw,hb]
  · right
    have hi := D.profile_im_neg hb hz hu
    have hp := (D.profile_re_pos hb hz.1.le hz.2.le).le
    have hsmall : |γ| * (1+4/l)/(1+(D.B ξ).val)≤1/2 := by
      apply le_trans (div_le_self (mul_nonneg (abs_nonneg _) (by positivity))
        (by linarith [(D.B ξ).property])) hγ
    have h := correctedProfile_imaginary_sign hl (D.B ξ) γ hp hi.le hsmall
    have hc : (correctedProfile l (D.B ξ) (γ:ℂ) (D.profile z ξ)).im<0 := by linarith
    rw [correctedRaw,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hb) hc

def correctedMultiplier {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  boundedMultiplier _ (D.correctedLp hl γ D.base_memLp_top z)

lemma correctedMultiplier_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ) :
    DifferentiableOn ℂ (D.correctedMultiplier hl γ) (primaryStrip n) := by
  change DifferentiableOn ℂ (fun z =>
    boundedMultiplier _ (D.correctedLp hl γ D.base_memLp_top z)) _
  intro z hz
  exact (boundedMultiplierComplexMap (angularFrequencyMeasure d)).differentiableAt.comp_differentiableWithinAt
    z (D.correctedLp_holomorphic hl γ D.base_memLp_top z hz)

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

def correctedCompression {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  domainMultiplierCompression hs (D.correctedLp hl γ D.base_memLp_top z)

omit [IsFiniteMeasure (volume.restrict Ω)] in
lemma correctedCompression_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ) :
    DifferentiableOn ℂ (D.correctedCompression hs hl γ) (primaryStrip n) := by
  have hU : DifferentiableOn ℂ (fun _ : ℂ => (domainFourierIsometry hs).toContinuousLinearMap)
      (primaryStrip n) := differentiableOn_const _
  have hUs : DifferentiableOn ℂ (fun _ : ℂ => adjoint (domainFourierIsometry hs).toContinuousLinearMap)
      (primaryStrip n) := differentiableOn_const _
  change DifferentiableOn ℂ (fun z => (adjoint (domainFourierIsometry hs).toContinuousLinearMap).comp
    ((D.correctedMultiplier hl γ z).comp (domainFourierIsometry hs).toContinuousLinearMap)) _
  exact hUs.clm_comp ((D.correctedMultiplier_holomorphic hl γ).clm_comp hU)

def correctedRightColumns {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d)) :=
  weightedDomainFourierColumns Ω b (D.correctedLp hl γ D.base_memLp_two z)

lemma correctedRightColumns_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ) :
    DifferentiableOn ℂ (D.correctedRightColumns b hl γ) (primaryStrip n) := by
  change DifferentiableOn ℂ (fun z =>
    weightedDomainFourierColumns Ω b (D.correctedLp hl γ D.base_memLp_two z)) _
  intro z hz
  exact (weightedDomainFourierColumnMap Ω b).differentiableAt.comp_differentiableWithinAt
    z (D.correctedLp_holomorphic hl γ D.base_memLp_two z hz)

lemma correctedLp_representatives {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    (D.correctedLp hl γ D.base_memLp_two z : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      D.correctedLp hl γ D.base_memLp_top z :=
  (MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ D.base_memLp_two z)).trans
    (MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ D.base_memLp_top z)).symm

lemma correctedRightColumns_operator {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    columnOperator b (D.correctedRightColumns b hl γ z)=
      (D.correctedMultiplier hl γ z).comp (domainFourierIsometry hs).toContinuousLinearMap := by
  rw [correctedRightColumns,columnOperator_weightedDomainFourierColumns,
    weightedDomainFourier_eq_bounded hs _ _ (D.correctedLp_representatives hl γ z)]
  rfl

variable {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def correctedLeftColumns {l : ℝ} (hl : 0<l) (γ z : ℂ) : ℓ²(κ,ComplexDomainL2 Ω) :=
  weightedDomainFourierLeftColumns Ω b c (D.correctedLp hl γ D.base_memLp_two z)

lemma correctedLeftColumns_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ) :
    DifferentiableOn ℂ (D.correctedLeftColumns b c hl γ) (primaryStrip n) := by
  change DifferentiableOn ℂ (fun z =>
    weightedDomainFourierLeftColumns Ω b c (D.correctedLp hl γ D.base_memLp_two z)) _
  intro z hz
  exact (weightedDomainFourierLeftColumnMap Ω b c).differentiableAt.comp_differentiableWithinAt
    z (D.correctedLp_holomorphic hl γ D.base_memLp_two z hz)

set_option maxHeartbeats 1000000 in
lemma correctedLeftColumns_operator {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    columnOperator c (D.correctedLeftColumns b c hl γ z)=
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap).comp
        (D.correctedMultiplier hl γ z) := by
  have he :
      ((star (D.correctedLp hl γ D.base_memLp_two z) : Lp ℂ 2 (angularFrequencyMeasure d)) :
        Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
        ((star (D.correctedLp hl γ D.base_memLp_top z) : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
          Ambient d → ℂ) := by
    filter_upwards [Lp.coeFn_star (D.correctedLp hl γ D.base_memLp_two z),
      Lp.coeFn_star (D.correctedLp hl γ D.base_memLp_top z),
      D.correctedLp_representatives hl γ z] with ξ hq hQ h
    rw [hq,Pi.star_apply,hQ,Pi.star_apply,h]
  rw [correctedLeftColumns,columnOperator_weightedDomainFourierLeftColumns,
    weightedDomainFourier_eq_bounded hs _ _ he,adjoint_comp,
    boundedMultiplier_adjoint,star_star]
  rfl

include b in
lemma correctedCompression_isCompact {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    IsCompactOperator (D.correctedCompression hs hl γ z) := by
  apply domainMultiplierCompression_isCompact hs _ _ b
  exact (memLp_congr_ae (D.correctedLp_representatives hl γ z)).mp
    (Lp.memLp (D.correctedLp hl γ D.base_memLp_two z))

include b in
/-- Upper-strip invertibility with no pointwise sign or
compressed resolvent assumption supplied by the caller. -/
theorem correctedCompression_upper_resolvent {l : ℝ} (hl : 0<l) (γ : ℝ)
    (hγ : |γ| * (1+4/l)≤1/2) {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    {a : ℂ} (ha : a≠0) (haim : 0 ≤ a.im) :
    a ∈ resolventSet ℂ (D.correctedCompression hs hl (γ:ℂ) z) := by
  apply domainMultiplierCompression_mem_resolventSet_of_strict_sign hs _ _ b _ ha haim
  · exact (memLp_congr_ae (D.correctedLp_representatives hl (γ:ℂ) z)).mp
      (Lp.memLp (D.correctedLp hl (γ:ℂ) D.base_memLp_two z))
  · filter_upwards [MemLp.coeFn_toLp
      (D.correctedExtension_memLp hl (γ:ℂ) D.base_memLp_top z)] with ξ hξ
    change D.correctedLp hl (γ:ℂ) D.base_memLp_top z ξ=
      D.correctedExtension l (γ:ℂ) z ξ at hξ
    rw [hξ,congrFun (D.correctedExtension_eq hz l (γ:ℂ)) ξ]
    exact D.correctedRaw_strict_sign hl γ hγ hz hu ξ

include b in
/-- Consume the uniform scalar dimension bound for the source range
|gamma|≤2/d. The level in the resolvent conclusion may be different
from the fixed correction parameter l. -/
theorem correctedCompression_upper_resolvent_of_dimension {m l : ℝ}
    (hm : 0 < m) (hml : m ≤ l) (hd : 0<d) (hdim : 4*(1+4/m)≤(d:ℝ))
    (γ : ℝ) (hγ : |γ|≤2/(d:ℝ)) {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    {a : ℂ} (ha : a≠0) (haim : 0 ≤ a.im) :
    a ∈ resolventSet ℂ (D.correctedCompression hs (hm.trans_le hml) (γ:ℂ) z) :=
  D.correctedCompression_upper_resolvent hs b (hm.trans_le hml) γ
    (correctedProfile_smallness_of_dimension hm hml hd hdim hγ) hz hu ha haim

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The primary F₀ and reciprocal multiplier

The weight is the manuscript's real-axis `1+(1+B)q_r`.
Its global bound is used only to construct the inverse at
fixed data. The pointwise reciprocal estimate retains F₀, rather
than commuting it with the Fourier domain projection.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

lemma one_add_mul_exp_neg_two_le {y : ℝ} (hy : 0 ≤ y) :
    (1+y)*Real.exp (-2*y) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right
    (show 1+y ≤ Real.exp y by simpa only [add_comm] using Real.add_one_le_exp y)
    (Real.exp_pos (-2*y)).le
  have he : Real.exp y*Real.exp (-2*y)=Real.exp (-y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at h
  exact h.trans (Real.exp_le_one_iff.mpr (by linarith))

/-- A finite bound for the real-axis weight, including
unbounded frequency space. It is not the uniform averaged kernel bound. -/
theorem liftedTrialWeight_bound {d K : ℕ} (E t R : ℝ)
    (hscale : 2 ≤ R^2*profileRatio t) (e : Fin K → Fin d)
    (he : Function.Injective e) (r ξ : Ambient d) :
    1+(1+gradientLiftWeight R e ξ)*liftedTrialSymbol E t R e r ξ ≤
      1+(3/2+(‖r‖^2+1)/R^2)*
        (Real.exp (4*|t|+8*|E|+2/profileRatio t+2*‖r‖^2)/4) := by
  have hR : 0<R^2 := by
    by_contra hn
    have hz : R^2=0 := le_antisymm (le_of_not_gt hn) (sq_nonneg R)
    rw [hz,zero_mul] at hscale
    norm_num at hscale
  have hR0 : R≠0 := by intro hz; simp [hz] at hR
  let y := ‖ξ+r‖^2
  let C := 3/2+(‖r‖^2+1)/R^2
  let A := Real.exp (4*|t|+8*|E|+2/profileRatio t+2*‖r‖^2)/4
  have hy : 0 ≤ y := sq_nonneg _
  have hC : 0<C := by dsimp [C]; positivity
  have hA : 0<A := by dsimp [A]; positivity
  have hB := gradientLiftWeight_le_norm R e he ξ
  have hshift := norm_sq_le_shifted ξ r
  have hBw : 1+gradientLiftWeight R e ξ ≤ C*(1+y) := by
    dsimp only [C,y]
    apply (le_of_mul_le_mul_right _ hR)
    have hh := (le_div_iff₀ (by positivity : 0<2*R^2)).mp
      (show gradientLiftWeight R e ξ-1/2 ≤ ‖ξ‖^2/(2*R^2) by linarith)
    have hd : ((3/2+(‖r‖^2+1)/R^2)*(1+‖ξ+r‖^2))*R^2 =
        (3/2*R^2+‖r‖^2+1)*(1+‖ξ+r‖^2) := by
      field_simp [hR0]
      ring
    rw [hd]
    nlinarith [sq_nonneg ‖ξ+r‖,sq_nonneg ‖r‖,
      mul_nonneg (sq_nonneg ‖r‖) (sq_nonneg ‖ξ+r‖),
      mul_nonneg hR.le (sq_nonneg ‖ξ+r‖)]
  have hq : liftedTrialSymbol E t R e r ξ ≤ A*Real.exp (-2*y) := by
    have h := liftedTrialSymbol_gaussian_bound E t R hscale e he r ξ
    convert h using 1
    dsimp only [A,y]
    rw [show -2*‖ξ+r‖^2=-(2*‖ξ+r‖^2) by ring,Real.exp_neg,Real.exp_sub]
    ring
  have hp := mul_le_mul hBw hq (liftedTrialSymbol_pos _ _ _ _ _ _).le
    (mul_nonneg hC.le (by positivity : 0 ≤ 1+y))
  have ht := mul_le_mul_of_nonneg_left (one_add_mul_exp_neg_two_le hy)
    (mul_nonneg hC.le hA.le)
  change _ ≤ 1+C*A
  nlinarith only [hp,ht]

/-- Separation with the real weight kept on the same side of the
pointwise multiplier. Both cases include the level endpoint. -/
lemma complex_weighted_separation {q : ℂ} {η F l : ℝ}
    (hη : 0<η) (hF : 1 ≤ F) (hl : 0<l)
    (hsign : η*‖q‖ ≤ -q.im*F) :
    min (l/2) (η*l/2) ≤ F*‖(l:ℂ)-q‖ := by
  by_cases hq : ‖q‖ ≤ l/2
  · have ht := norm_le_norm_add_norm_sub q (l:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,norm_sub_rev] at ht
    have hd : l/2 ≤ ‖(l:ℂ)-q‖ := by linarith
    exact (min_le_left _ _).trans
      (hd.trans (le_mul_of_one_le_left (norm_nonneg _) hF))
  · have hq' : l/2 ≤ ‖q‖ := le_of_not_ge hq
    have hi : -q.im ≤ ‖(l:ℂ)-q‖ := by
      simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub] using
        Complex.im_le_norm ((l:ℂ)-q)
    have ha := mul_le_mul_of_nonneg_left hq' hη.le
    have hb := mul_le_mul_of_nonneg_right hi (by linarith : 0 ≤ F)
    exact (min_le_right _ _).trans (by nlinarith only [ha,hsign,hb])

lemma complex_weighted_reciprocal {q : ℂ} {η F l : ℝ}
    (hη : 0<η) (hF : 1 ≤ F) (hl : 0<l)
    (hsign : η*‖q‖ ≤ -q.im*F) :
    (l:ℂ)-q≠0 ∧
      ‖((l:ℂ)-q)⁻¹‖ ≤ F/(min (l/2) (η*l/2)) := by
  have h := complex_weighted_separation hη hF hl hsign
  have hδ : 0 < min (l/2) (η*l/2) := by positivity
  have hd : 0<‖(l:ℂ)-q‖ := by
    by_contra hn
    have hz : ‖(l:ℂ)-q‖=0 := le_antisymm (le_of_not_gt hn) (norm_nonneg _)
    rw [hz,mul_zero] at h
    linarith
  refine ⟨norm_pos_iff.mp hd,?_⟩
  rw [norm_inv,inv_eq_one_div]
  apply (div_le_div_iff₀ hd hδ).mpr
  simpa only [one_mul] using h

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def realTranslation (z : ℂ) : Ambient d :=
  D.r+(D.σ*z.re) • EuclideanSpace.single D.j (1:ℝ)

def realProfile (z : ℂ) (ξ : Ambient d) : ℝ :=
  liftedTrialSymbol D.E D.t D.R D.e (D.realTranslation z) ξ

def weight (z : ℂ) (ξ : Ambient d) : ℝ :=
  1+(1+(D.B ξ).val)*D.realProfile z ξ

def weightBound (z : ℂ) : ℝ :=
  1+(3/2+(‖D.realTranslation z‖^2+1)/D.R^2)*
    (Real.exp (4*|D.t|+8*|D.E|+2/profileRatio D.t+2*‖D.realTranslation z‖^2)/4)

lemma weight_one_le (z : ℂ) (ξ : Ambient d) : 1 ≤ D.weight z ξ := by
  unfold weight realProfile
  exact le_add_of_nonneg_right (mul_nonneg
    (by linarith [(D.B ξ).property]) (liftedTrialSymbol_pos _ _ _ _ _ _).le)

lemma weight_le_bound (z : ℂ) (ξ : Ambient d) :
    D.weight z ξ ≤ D.weightBound z :=
  liftedTrialWeight_bound D.E D.t D.R D.hscale D.e D.he (D.realTranslation z) ξ

lemma weightBound_pos (z : ℂ) : 0<D.weightBound z :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    ((D.weight_one_le z 0).trans (D.weight_le_bound z 0))

def sectorScale (z : ℂ) : ℝ :=
  profileSlope D.t*z.im/(600*(Real.exp 8)^2)

lemma sectorScale_pos {z : ℂ} (hu : 0<z.im) : 0<D.sectorScale z := by
  unfold sectorScale
  exact div_pos (mul_pos (profileSlope_pos _) hu) (by positivity)

lemma profile_source_sector {ξ : Ambient d} (hb : D.b ξ≠0) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im) :
    ‖D.profile z ξ‖ ≤ 4*Real.exp 8*D.realProfile z ξ ∧
      D.realProfile z ξ/2 ≤ (D.profile z ξ).re ∧
      profileSlope D.t*D.realProfile z ξ*z.im/50 ≤
        Real.exp 8*(-(D.profile z ξ).im)*D.weight z ξ := by
  have hheight : primaryStripHeight n ≤ Real.pi/(48*((n:ℝ)+2)) := by
    unfold primaryStripHeight
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact actualPrimaryComplexProfile_source_sector D.E D.t D.r ξ D.j D.hσ
    (D.support ξ hb).1 (D.support ξ hb).2 D.hr (D.B ξ)
    (gradientLiftWeight_half_le _ _ _) hz.1.le hu
    ((le_abs_self z.im).trans (hz.2.le.trans hheight))

/-- The source F₀ sector estimate for the corrected, weighted symbol.
No imaginary-part or inverse estimate is supplied by the caller. -/
theorem correctedRaw_weighted_sector {l : ℝ} (hl : 0<l) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im) (ξ : Ambient d) :
    D.sectorScale z*‖D.correctedRaw l (γ:ℂ) z ξ‖ ≤
      -(D.correctedRaw l (γ:ℂ) z ξ).im*D.weight z ξ := by
  by_cases hb : D.b ξ=0
  · simp [correctedRaw,hb]
  · have hs := D.profile_source_sector hb hz hu.le
    have hq : 0<D.realProfile z ξ := liftedTrialSymbol_pos _ _ _ _ _ _
    have him := (D.profile_im_neg hb hz hu).le
    have hsmall : |γ| * (1+4/l)/(1+(D.B ξ).val) ≤ 1/2 :=
      (div_le_self (by positivity) (by linarith [(D.B ξ).property])).trans hγ
    have hi := correctedProfile_imaginary_sign hl (D.B ξ) γ
      (D.profile_re_pos hb hz.1.le hz.2.le).le him hsmall
    have hga : |γ| ≤ 1/2 := by
      have hL : 1 ≤ 1+4/l := le_add_of_nonneg_right (by positivity)
      exact (le_mul_of_one_le_right (abs_nonneg γ) hL).trans hγ
    have hn : ‖correctedProfile l (D.B ξ) (γ:ℂ) (D.profile z ξ)‖ ≤
        6*Real.exp 8*D.realProfile z ξ := by
      have h := correctedProfile_norm_le hl (D.B ξ) (γ:ℂ)
        (D.profile_re_pos hb hz.1.le hz.2.le).le
      rw [Complex.norm_real,Real.norm_eq_abs] at h
      have h' := mul_le_mul_of_nonneg_left hs.1 (by positivity : 0 ≤ 1+|γ|)
      nlinarith only [h,h',mul_nonneg (sub_nonneg.mpr hga)
        (mul_nonneg (Real.exp_pos 8).le hq.le)]
    have hw : 0 ≤ D.weight z ξ := le_trans (by norm_num) (D.weight_one_le z ξ)
    have hwi := mul_le_mul_of_nonneg_right hi hw
    have hsector : D.sectorScale z*
        ‖correctedProfile l (D.B ξ) (γ:ℂ) (D.profile z ξ)‖ ≤
        -(correctedProfile l (D.B ξ) (γ:ℂ) (D.profile z ξ)).im*D.weight z ξ := by
      unfold sectorScale
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0<600*(Real.exp 8)^2)).mpr
      have he : 0<Real.exp 8 := Real.exp_pos 8
      have hnn := mul_le_mul_of_nonneg_left hn
        (mul_nonneg (profileSlope_pos D.t).le hu.le)
      have hss := mul_le_mul_of_nonneg_left hs.2.2
        (by positivity : 0 ≤ 300*Real.exp 8)
      have hww := mul_le_mul_of_nonneg_left hwi
        (by positivity : 0 ≤ 600*(Real.exp 8)^2)
      nlinarith only [hnn,hss,hww]
    unfold correctedRaw
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,zero_mul,add_zero]
    have h := mul_le_mul_of_nonneg_left hsector (sq_nonneg (D.b ξ))
    nlinarith only [h]

def resolventGap (a : ℝ) (z : ℂ) : ℝ :=
  min (a/2) (D.sectorScale z*a/2)/D.weightBound z

lemma resolventGap_pos {a : ℝ} (ha : 0<a) {z : ℂ} (hu : 0<z.im) :
    0<D.resolventGap a z := by
  unfold resolventGap
  exact div_pos (lt_min (by positivity) (by
    exact div_pos (mul_pos (D.sectorScale_pos hu) ha) (by norm_num)))
    (D.weightBound_pos z)

/-- Uniform separation is proved for the full multiplier,
including the zero part of the primary weight. -/
theorem correctedRaw_separated {l a : ℝ} (hl : 0<l) (ha : 0<a) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im) (ξ : Ambient d) :
    D.resolventGap a z ≤ ‖(a:ℂ)-D.correctedRaw l (γ:ℂ) z ξ‖ := by
  have h := complex_weighted_separation (D.sectorScale_pos hu)
    (D.weight_one_le z ξ) ha (D.correctedRaw_weighted_sector hl γ hγ hz hu ξ)
  unfold resolventGap
  apply (div_le_iff₀ (D.weightBound_pos z)).mpr
  exact h.trans (by
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_right (D.weight_le_bound z ξ) (norm_nonneg _))

theorem correctedRaw_reciprocal_weighted {l a : ℝ} (hl : 0<l) (ha : 0<a) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im) (ξ : Ambient d) :
    (a:ℂ)-D.correctedRaw l (γ:ℂ) z ξ≠0 ∧
      ‖((a:ℂ)-D.correctedRaw l (γ:ℂ) z ξ)⁻¹‖ ≤
        D.weight z ξ/(min (a/2) (D.sectorScale z*a/2)) :=
  complex_weighted_reciprocal (D.sectorScale_pos hu)
    (D.weight_one_le z ξ) ha (D.correctedRaw_weighted_sector hl γ hγ hz hu ξ)

lemma correctedLp_separated {l a : ℝ} (hl : 0<l) (ha : 0<a) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d,D.resolventGap a z ≤
      ‖(a:ℂ)-D.correctedLp hl (γ:ℂ) D.base_memLp_top z ξ‖ := by
  filter_upwards [MemLp.coeFn_toLp
    (D.correctedExtension_memLp hl (γ:ℂ) D.base_memLp_top z)] with ξ hξ
  change D.correctedLp hl (γ:ℂ) D.base_memLp_top z ξ=
    D.correctedExtension l (γ:ℂ) z ξ at hξ
  rw [hξ,congrFun (D.correctedExtension_eq hz l (γ:ℂ)) ξ]
  exact D.correctedRaw_separated hl ha γ hγ hz hu ξ

/-- This inverse is on the full frequency L² space. The compression
inverse is a different operator, proved in PrimaryCorrectedOperator. -/
theorem correctedMultiplier_upper_resolvent {l a : ℝ} (hl : 0<l) (ha : 0<a) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    (a:ℂ) ∈ resolventSet ℂ (D.correctedMultiplier hl (γ:ℂ) z) :=
  boundedMultiplier_mem_resolventSet _ _
    (a:ℂ) (D.resolventGap_pos ha hu) (D.correctedLp_separated hl ha γ hγ hz hu)

theorem correctedMultiplier_resolvent_eq {l a : ℝ} (hl : 0<l) (ha : 0<a) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    resolvent (D.correctedMultiplier hl (γ:ℂ) z) (a:ℂ)=
      boundedMultiplier _ (reciprocalMultiplierSymbol _
        (D.correctedLp hl (γ:ℂ) D.base_memLp_top z) (a:ℂ)
        (D.resolventGap_pos ha hu) (D.correctedLp_separated hl ha γ hγ hz hu)) :=
  boundedMultiplier_resolvent_eq _ _ (a:ℂ)
    (D.resolventGap_pos ha hu) (D.correctedLp_separated hl ha γ hγ hz hu)

theorem correctedMultiplier_resolvent_norm_le {l a : ℝ} (hl : 0<l) (ha : 0<a) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    ‖resolvent (D.correctedMultiplier hl (γ:ℂ) z) (a:ℂ)‖ ≤
      (D.resolventGap a z)⁻¹ :=
  boundedMultiplier_resolvent_norm_le _ _ (a:ℂ)
    (D.resolventGap_pos ha hu) (D.correctedLp_separated hl ha γ hγ hz hu)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Weighted inverses on the original compressed range

The sandwich is S U C U† S†. No weight is commuted through U U†.
The pointwise Fourier energy lemma is used by the actual
primary square-root weight in PrimaryWeightedCompression.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The range-form energy estimate, for a genuine compressed inverse. -/
theorem isometricCompression_weighted_resolvent_norm_le
    (U : H →ₗᵢ[ℂ] G) (M S : G →L[ℂ] G) {η l : ℝ}
    (hη : 0<η)
    (hsign : ∀ v : G,η*‖S v‖^2 ≤ -(⟪v,M v⟫_ℂ).im)
    (hC : (l:ℂ) ∈ resolventSet ℂ (isometricCompression U M)) :
    ‖(S.comp U.toContinuousLinearMap).comp
      ((resolvent (isometricCompression U M) (l:ℂ)).comp
        (adjoint (S.comp U.toContinuousLinearMap)))‖ ≤ η⁻¹ := by
  let B := S.comp U.toContinuousLinearMap
  let A := isometricCompression U M
  let C := resolvent A (l:ℂ)
  apply opNorm_le_bound _ (inv_nonneg.mpr hη.le)
  intro h
  let w := adjoint B h
  let v := C w
  have he : (l:ℂ) • v-A v=w :=
    congrArg (fun T : H →L[ℂ] H => T w) (operator_resolvent_right_inverse A hC)
  have hi : (⟪v,w⟫_ℂ).im=-(⟪U v,M (U v)⟫_ℂ).im := by
    rw [← he,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
      isometricCompression_inner]
    change (((l:ℂ)*(‖v‖:ℂ)^2)-⟪U v,M (U v)⟫_ℂ).im=_
    simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,
      Complex.sub_im,Complex.ofReal_im,zero_sub]
  have hh : ⟪v,w⟫_ℂ=⟪B v,h⟫_ℂ := by
    exact adjoint_inner_right B v h
  have hen : η*‖B v‖^2 ≤ ‖B v‖*‖h‖ := by
    calc
      _ ≤ -(⟪U v,M (U v)⟫_ℂ).im := hsign (U v)
      _ = (⟪v,w⟫_ℂ).im := hi.symm
      _ = (⟪B v,h⟫_ℂ).im := congrArg Complex.im hh
      _ ≤ ‖⟪B v,h⟫_ℂ‖ := Complex.im_le_norm _
      _ ≤ ‖B v‖*‖h‖ := norm_inner_le_norm _ _
  change ‖B v‖ ≤ η⁻¹*‖h‖
  apply (le_inv_mul_iff₀ hη).mpr
  by_cases hx : ‖B v‖=0
  · simp [hx]
  · have hx' : 0<‖B v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    exact (mul_le_mul_iff_right₀ hx').mp (by nlinarith only [hen])

variable {X : Type*} [MeasurableSpace X]

lemma boundedMultiplier_weighted_imaginary_energy (μ : Measure X)
    (Q s : Lp ℂ ⊤ μ) {η : ℝ}
    (hsign : ∀ᵐ x ∂μ,η*‖s x‖^2 ≤ -(Q x).im) (v : Lp ℂ 2 μ) :
    η*‖boundedMultiplier μ s v‖^2 ≤ -(⟪v,boundedMultiplier μ Q v⟫_ℂ).im := by
  let S := boundedMultiplier μ s
  let M := boundedMultiplier μ Q
  have hnorm : ‖S v‖^2=∫ x,‖S v x‖^2 ∂μ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,
      ← integral_re (L2.integrable_inner (S v) (S v))]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) _)
  have hnint : Integrable (fun x => ‖S v x‖^2) μ := by
    simpa only [inner_self_eq_norm_sq (𝕜 := ℂ)] using
      (L2.integrable_inner (𝕜 := ℂ) (S v) (S v)).re
  have hi := boundedMultiplier_imaginary_integral μ Q v
  change η*‖S v‖^2 ≤ -(⟪v,M v⟫_ℂ).im
  rw [hnorm,hi.2,← integral_const_mul,← integral_neg]
  apply integral_mono_ae (hnint.const_mul η) hi.1.neg
  filter_upwards [boundedMultiplier_coeFn μ s v,hsign] with x hS hx
  rw [hS,norm_mul,mul_pow]
  change η*(‖s x‖^2*‖v x‖^2) ≤ -((Q x).im*‖v x‖^2)
  nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg ‖v x‖)]

end HighDimPolya

end
end

/-! ## The primary square-root weight and compressed sandwich

Here S is multiplication by sqrt(|b² Q|/F₀). Its construction,
the energy inequality and compressed inverse are all proved from
the symbol. The range projection remains between the weights.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

lemma measurable_realProfile (z : ℂ) : Measurable (D.realProfile z) :=
  measurable_liftedTrialSymbol D.E D.t D.R D.e (D.realTranslation z)

lemma measurable_weight (z : ℂ) : Measurable (D.weight z) :=
  measurable_const.add ((measurable_const.add
    (continuous_gradientLiftWeight D.R D.e).measurable).mul (D.measurable_realProfile z))

def amplitudeBound (γ : ℂ) : ℝ :=
  (1+‖γ‖)*D.boundConstant*
    (HighDimPolya.profile (D.t+2*|D.E|)+HighDimPolya.profile D.t+|D.E|)

lemma amplitudeBound_pos (γ : ℂ) : 0<D.amplitudeBound γ := by
  unfold amplitudeBound boundConstant
  exact mul_pos (mul_pos (by positivity) (by positivity))
    (add_pos_of_pos_of_nonneg (add_pos (profile_pos _) (profile_pos _)) (abs_nonneg _))

lemma correctedRaw_norm_le_bound {l : ℝ} (hl : 0<l) (γ : ℂ)
    {z : ℂ} (hz : z ∈ primaryStrip n) (ξ : Ambient d) :
    ‖D.correctedRaw l γ z ξ‖ ≤ D.amplitudeBound γ := by
  rw [← congrFun (D.correctedExtension_eq hz l γ) ξ]
  apply (D.correctedExtension_norm_bound hl γ z ξ).trans
  exact mul_le_mul_of_nonneg_left (liftedTrialSymbol_bound D.E D.t D.R D.e D.r ξ)
    (by unfold boundConstant; positivity)

def rootRaw (l : ℝ) (γ z : ℂ) (ξ : Ambient d) : ℂ :=
  (Real.sqrt (‖D.correctedRaw l γ z ξ‖/D.weight z ξ):ℂ)

lemma measurable_rootRaw (l : ℝ) (γ z : ℂ) : Measurable (D.rootRaw l γ z) :=
  Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
    ((D.measurable_correctedRaw l γ z).norm.div (D.measurable_weight z)))

lemma rootRaw_norm_sq (l : ℝ) (γ z : ℂ) (ξ : Ambient d) :
    ‖D.rootRaw l γ z ξ‖^2=‖D.correctedRaw l γ z ξ‖/D.weight z ξ := by
  rw [rootRaw,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt]
  exact div_nonneg (norm_nonneg _)
    (le_trans (by norm_num) (D.weight_one_le z ξ))

lemma rootRaw_memLp {l : ℝ} (hl : 0<l) (γ : ℂ)
    {z : ℂ} (hz : z ∈ primaryStrip n) :
    MemLp (D.rootRaw l γ z) ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound (D.measurable_rootRaw l γ z).aestronglyMeasurable
    (Real.sqrt (D.amplitudeBound γ))
  apply Eventually.of_forall
  intro ξ
  rw [rootRaw,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  exact (div_le_self (norm_nonneg _) (D.weight_one_le z ξ)).trans
    (D.correctedRaw_norm_le_bound hl γ hz ξ)

def rootLp {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z ∈ primaryStrip n) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (D.rootRaw_memLp hl γ hz).toLp _

def rootMultiplier {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z ∈ primaryStrip n) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  boundedMultiplier _ (D.rootLp hl γ hz)

lemma rootMultiplier_energy {l : ℝ} (hl : 0<l) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im)
    (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    D.sectorScale z*‖D.rootMultiplier hl (γ:ℂ) hz v‖^2 ≤
      -(⟪v,D.correctedMultiplier hl (γ:ℂ) z v⟫_ℂ).im := by
  apply boundedMultiplier_weighted_imaginary_energy
  filter_upwards [MemLp.coeFn_toLp (D.rootRaw_memLp hl (γ:ℂ) hz),
    MemLp.coeFn_toLp (D.correctedExtension_memLp hl (γ:ℂ) D.base_memLp_top z)]
    with ξ hroot hQ
  change D.rootLp hl (γ:ℂ) hz ξ=D.rootRaw l (γ:ℂ) z ξ at hroot
  change D.correctedLp hl (γ:ℂ) D.base_memLp_top z ξ=
    D.correctedExtension l (γ:ℂ) z ξ at hQ
  rw [hroot,hQ,congrFun (D.correctedExtension_eq hz l (γ:ℂ)) ξ,
    D.rootRaw_norm_sq]
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    (D.weight_one_le z ξ))).mpr (D.correctedRaw_weighted_sector hl γ hγ hz hu ξ)

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

include b in
/-- Sqrt(A) P C P sqrt(A) bound from the manuscript,
on full frequency L². Neither the inverse nor its bound is a premise. -/
theorem correctedCompression_weighted_sandwich_norm_le {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    ‖((D.rootMultiplier hl (γ:ℂ) hz).comp
      (domainFourierIsometry hs).toContinuousLinearMap).comp
      ((resolvent (D.correctedCompression hs hl (γ:ℂ) z) (a:ℂ)).comp
        (adjoint ((D.rootMultiplier hl (γ:ℂ) hz).comp
          (domainFourierIsometry hs).toContinuousLinearMap)))‖ ≤ (D.sectorScale z)⁻¹ := by
  apply isometricCompression_weighted_resolvent_norm_le
    (domainFourierIsometry hs) (D.correctedMultiplier hl (γ:ℂ) z)
    (D.rootMultiplier hl (γ:ℂ) hz) (D.sectorScale_pos hu)
    (D.rootMultiplier_energy hl γ hγ hz hu)
  exact D.correctedCompression_upper_resolvent hs b hl γ hγ hz hu
    (Complex.ofReal_ne_zero.mpr ha.ne') (by simp)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The two-sided weighted range form

The expansion and factor order retain the original isometric inclusion.
The generic inequalities in this module are used by actual primary
symbols in PrimaryWeightedRange; they are not counting assumptions.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace H] in
lemma operator_resolvent_second_expansion (A : H →L[ℂ] H) {a : ℝ}
    (ha : 0<a) (hA : (a:ℂ) ∈ resolventSet ℂ A) (h : H) :
    resolvent A (a:ℂ) h =
      ((a:ℂ)⁻¹) • h+((a:ℂ)⁻¹)^2 • A h+
        ((a:ℂ)⁻¹)^2 • A (resolvent A (a:ℂ) (A h)) := by
  let C := resolvent A (a:ℂ)
  have hn : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hr (v : H) : (a:ℂ) • C v-A (C v)=v :=
    congrArg (fun T : H →L[ℂ] H => T v) (operator_resolvent_right_inverse A hA)
  have hl (v : H) : C (A v)=(a:ℂ) • C v-v := by
    have hh := congrArg (fun T : H →L[ℂ] H => T v)
      (operator_resolvent_left_inverse A hA)
    change C ((a:ℂ) • v-A v)=v at hh
    rw [map_sub,map_smul] at hh
    apply eq_sub_iff_add_eq.mpr
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hh).symm
  have hfirst (v : H) : C v=(a:ℂ)⁻¹ • (v+A (C v)) := by
    have hh : v+A (C v)=(a:ℂ) • C v := by
      have he := hr v
      exact (sub_eq_iff_eq_add.mp he).symm
    rw [hh,smul_smul,inv_mul_cancel₀ hn,one_smul]
  have hcomm : A (C h)=C (A h) := by
    rw [hl]
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
      (sub_eq_iff_eq_add.mp (hr h)).symm)
  calc
    _ = (a:ℂ)⁻¹ • (h+C (A h)) := by rw [hfirst h,hcomm]
    _ = _ := by
      nth_rw 1 [hfirst (A h)]
      simp only [smul_add,smul_smul]
      module

omit [CompleteSpace G] in
lemma inner_operator_norm_le (B : G →L[ℂ] G) (v h : G) :
    ‖⟪v,B h⟫_ℂ‖ ≤ ‖v‖*‖B‖*‖h‖ := by
  calc
    _ ≤ ‖v‖*‖B h‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖*(‖B‖*‖h‖) := mul_le_mul_of_nonneg_left (B.le_opNorm h) (norm_nonneg _)
    _ = _ := by ring

/-- This is a form bound on the original compressed range. The factor
order is exact even when the weight does not commute with U U†. -/
theorem isometricCompression_weighted_range_form
    (U : H →ₗᵢ[ℂ] G) (M S T W : G →L[ℂ] G)
    (hST : M=S.comp T) (hTS : M=T.comp S) (hS : adjoint S=S)
    {a η L J : ℝ} (ha : 0<a) (hη : 0<η) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hC : (a:ℂ) ∈ resolventSet ℂ (isometricCompression U M))
    (hW : ∀ v : G,‖v‖ ≤ ‖W v‖)
    (hT : ∀ v : G,‖T v‖ ≤ L*‖W v‖)
    (hTa : ∀ v : G,‖adjoint T v‖ ≤ L*‖W v‖)
    (hMa : ∀ v : G,‖adjoint M v‖ ≤ J*‖W v‖)
    (hB : ‖(S.comp U.toContinuousLinearMap).comp
      ((resolvent (isometricCompression U M) (a:ℂ)).comp
        (adjoint (S.comp U.toContinuousLinearMap)))‖ ≤ η⁻¹)
    (v h : H) :
    ‖⟪v,resolvent (isometricCompression U M) (a:ℂ) h⟫_ℂ‖ ≤
      (a⁻¹+J*(a⁻¹)^2+L^2*(a⁻¹)^2*η⁻¹)*‖W (U v)‖*‖W (U h)‖ := by
  let A := isometricCompression U M
  let C := resolvent A (a:ℂ)
  let B := (S.comp U.toContinuousLinearMap).comp
    (C.comp (adjoint (S.comp U.toContinuousLinearMap)))
  have h0 : ‖⟪v,h⟫_ℂ‖ ≤ ‖W (U v)‖*‖W (U h)‖ := by
    calc
      _ ≤ ‖v‖*‖h‖ := norm_inner_le_norm _ _
      _ = ‖U v‖*‖U h‖ := by rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
      _ ≤ _ := mul_le_mul (hW _) (hW _) (norm_nonneg _) (norm_nonneg _)
  have h1 : ‖⟪v,A h⟫_ℂ‖ ≤ J*‖W (U v)‖*‖W (U h)‖ := by
    have he : ⟪v,A h⟫_ℂ=⟪adjoint M (U v),U h⟫_ℂ := by
      change ⟪v,adjoint U.toContinuousLinearMap (M (U h))⟫_ℂ=_
      rw [adjoint_inner_right,adjoint_inner_left]
      rfl
    rw [he]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hMa _) (hW _) (norm_nonneg _) (by positivity))
  have h2 : ‖⟪v,A (C (A h))⟫_ℂ‖ ≤
      L^2*η⁻¹*‖W (U v)‖*‖W (U h)‖ := by
    have he : ⟪v,A (C (A h))⟫_ℂ=
        ⟪adjoint T (U v),B (T (U h))⟫_ℂ := by
      have hleft : adjoint M (U v)=S (adjoint T (U v)) := by
        rw [hTS,adjoint_comp,hS]
        rfl
      have hright : M (U h)=S (T (U h)) := by rw [hST]; rfl
      have hsinn (x y : G) : ⟪S x,y⟫_ℂ=⟪x,S y⟫_ℂ := by
        calc
          _ = ⟪adjoint S x,y⟫_ℂ := by rw [hS]
          _ = _ := adjoint_inner_left S y x
      change ⟪v,adjoint U.toContinuousLinearMap
        (M (U (C (adjoint U.toContinuousLinearMap (M (U h))))))⟫_ℂ=_
      rw [adjoint_inner_right,← adjoint_inner_left M]
      change ⟪adjoint M (U v),U (C
        (adjoint U.toContinuousLinearMap (M (U h))))⟫_ℂ=_
      rw [hleft,hright,hsinn]
      simp only [B,adjoint_comp,hS,comp_apply]
      rfl
    rw [he]
    calc
      _ ≤ ‖adjoint T (U v)‖*‖B‖*‖T (U h)‖ := inner_operator_norm_le B _ _
      _ ≤ (L*‖W (U v)‖)*η⁻¹*(L*‖W (U h)‖) := by gcongr; exact hTa _; exact hT _
      _ = _ := by ring
  have hinv : ‖(a:ℂ)⁻¹‖=a⁻¹ := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  rw [operator_resolvent_second_expansion A ha hC,
    inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,inner_smul_right]
  calc
    _ ≤ ‖(a:ℂ)⁻¹*⟪v,h⟫_ℂ‖+
        ‖((a:ℂ)⁻¹)^2*⟪v,A h⟫_ℂ‖+
        ‖((a:ℂ)⁻¹)^2*⟪v,A (C (A h))⟫_ℂ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ a⁻¹*(‖W (U v)‖*‖W (U h)‖)+
        (a⁻¹)^2*(J*‖W (U v)‖*‖W (U h)‖)+
        (a⁻¹)^2*(L^2*η⁻¹*‖W (U v)‖*‖W (U h)‖) := by
      simp only [norm_mul,norm_pow,hinv]
      gcongr
    _ = _ := by ring

variable {X : Type*} [MeasurableSpace X]

lemma boundedMultiplier_norm_le_weighted (μ : Measure X) (T W : Lp ℂ ⊤ μ)
    {L : ℝ} (h : ∀ᵐ x ∂μ,‖T x‖ ≤ L*‖W x‖) (v : Lp ℂ 2 μ) :
    ‖boundedMultiplier μ T v‖ ≤ L*‖boundedMultiplier μ W v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h,boundedMultiplier_coeFn μ T v,boundedMultiplier_coeFn μ W v]
    with x hx hT hW
  rw [hT,hW,norm_mul,norm_mul]
  nlinarith only [mul_le_mul_of_nonneg_right hx (norm_nonneg (v x))]

end HighDimPolya

end
end

/-! ## Primary factors and the two-sided F₀ range form

The remaining factor is the quotient M/sqrt(|M|/F₀),
including the zero part of M. Both adjoints are controlled by the
same real-axis weight. No inverse or estimate is a premise
of the final primary range-form theorem.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def weightRaw (z : ℂ) (ξ : Ambient d) : ℂ := (D.weight z ξ:ℂ)

lemma weight_memLp (z : ℂ) :
    MemLp (D.weightRaw z) ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp
    (D.measurable_weight z)).aestronglyMeasurable (D.weightBound z)
  apply Eventually.of_forall
  intro ξ
  change ‖(D.weight z ξ:ℂ)‖ ≤ D.weightBound z
  rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
  exact D.weight_le_bound z ξ

def weightLp (z : ℂ) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (D.weight_memLp z).toLp _

def weightMultiplier (z : ℂ) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  boundedMultiplier _ (D.weightLp z)

lemma weightMultiplier_norm_ge (z : ℂ) (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ‖v‖ ≤ ‖D.weightMultiplier z v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [boundedMultiplier_coeFn _ (D.weightLp z) v,
    MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hW hw
  change D.weightLp z ξ=D.weightRaw z ξ at hw
  change ‖v ξ‖ ≤ ‖boundedMultiplier _ (D.weightLp z) v ξ‖
  rw [hW,hw,weightRaw,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
  exact le_mul_of_one_le_left (norm_nonneg _) (D.weight_one_le z ξ)

lemma correctedRaw_norm_le_weight {l : ℝ} (hl : 0<l) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im) (ξ : Ambient d) :
    ‖D.correctedRaw l (γ:ℂ) z ξ‖ ≤ (6*Real.exp 8)*D.weight z ξ := by
  by_cases hb : D.b ξ=0
  · simp only [correctedRaw,hb,Complex.ofReal_zero,zero_pow (by norm_num : 2≠0),
      zero_mul,norm_zero]
    exact mul_nonneg (by positivity) (le_trans (by norm_num) (D.weight_one_le z ξ))
  · have hs := D.profile_source_sector hb hz hu
    have hq : 0<D.realProfile z ξ := liftedTrialSymbol_pos _ _ _ _ _ _
    have hga : |γ| ≤ 1/2 := by
      exact (le_mul_of_one_le_right (abs_nonneg γ)
        (le_add_of_nonneg_right (by positivity : 0 ≤ 4/l))).trans hγ
    have hn : ‖correctedProfile l (D.B ξ) (γ:ℂ) (D.profile z ξ)‖ ≤
        6*Real.exp 8*D.realProfile z ξ := by
      have h := correctedProfile_norm_le hl (D.B ξ) (γ:ℂ)
        (D.profile_re_pos hb hz.1.le hz.2.le).le
      rw [Complex.norm_real,Real.norm_eq_abs] at h
      have h' := mul_le_mul_of_nonneg_left hs.1 (by positivity : 0 ≤ 1+|γ|)
      nlinarith only [h,h',mul_nonneg (sub_nonneg.mpr hga)
        (mul_nonneg (Real.exp_pos 8).le hq.le)]
    have hb2 : ‖(D.b ξ:ℂ)^2‖ ≤ 1 := by
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (D.hb_bound ξ)
    have hqW : D.realProfile z ξ ≤ D.weight z ξ := by
      unfold weight
      nlinarith [(D.B ξ).property,mul_nonneg (D.B ξ).property.le hq.le]
    rw [correctedRaw,norm_mul]
    exact ((mul_le_mul_of_nonneg_right hb2 (norm_nonneg _)).trans_eq (one_mul _)).trans
      (hn.trans (mul_le_mul_of_nonneg_left hqW (by positivity : 0 ≤ 6*Real.exp 8)))

def remainderRaw (l : ℝ) (γ z : ℂ) (ξ : Ambient d) : ℂ :=
  D.correctedRaw l γ z ξ/D.rootRaw l γ z ξ

lemma rootRaw_remainderRaw (l : ℝ) (γ z : ℂ) (ξ : Ambient d) :
    D.rootRaw l γ z ξ*D.remainderRaw l γ z ξ=D.correctedRaw l γ z ξ := by
  by_cases hq : D.correctedRaw l γ z ξ=0
  · simp [remainderRaw,hq]
  · have hF : 0<D.weight z ξ := lt_of_lt_of_le (by norm_num) (D.weight_one_le z ξ)
    have hs : D.rootRaw l γ z ξ≠0 := by
      unfold rootRaw
      exact Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (div_pos (norm_pos_iff.mpr hq) hF)).ne'
    unfold remainderRaw
    field_simp

lemma remainderRaw_norm_sq (l : ℝ) (γ z : ℂ) (ξ : Ambient d) :
    ‖D.remainderRaw l γ z ξ‖^2=
      ‖D.correctedRaw l γ z ξ‖*D.weight z ξ := by
  by_cases hq : D.correctedRaw l γ z ξ=0
  · simp [remainderRaw,hq]
  · have hqn : ‖D.correctedRaw l γ z ξ‖≠0 := norm_ne_zero_iff.mpr hq
    have hF : D.weight z ξ≠0 :=
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (D.weight_one_le z ξ)).ne'
    rw [remainderRaw,norm_div,div_pow,D.rootRaw_norm_sq]
    field_simp

lemma measurable_remainderRaw (l : ℝ) (γ z : ℂ) :
    Measurable (D.remainderRaw l γ z) :=
  (D.measurable_correctedRaw l γ z).div (D.measurable_rootRaw l γ z)

lemma remainderRaw_norm_le_weight {l : ℝ} (hl : 0<l) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im) (ξ : Ambient d) :
    ‖D.remainderRaw l (γ:ℂ) z ξ‖ ≤
      Real.sqrt (6*Real.exp 8)*D.weight z ξ := by
  have hF : 0 ≤ D.weight z ξ := le_trans (by norm_num) (D.weight_one_le z ξ)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hF)).mp
  rw [D.remainderRaw_norm_sq,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 6*Real.exp 8)]
  exact (mul_le_mul_of_nonneg_right (D.correctedRaw_norm_le_weight hl γ hγ hz hu ξ) hF).trans_eq
    (by ring)

lemma remainder_memLp {l : ℝ} (hl : 0<l) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im) :
    MemLp (D.remainderRaw l (γ:ℂ) z) ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound (D.measurable_remainderRaw l (γ:ℂ) z).aestronglyMeasurable
    (Real.sqrt (6*Real.exp 8)*D.weightBound z)
  apply Eventually.of_forall
  intro ξ
  exact (D.remainderRaw_norm_le_weight hl γ hγ hz hu ξ).trans
    (mul_le_mul_of_nonneg_left (D.weight_le_bound z ξ) (Real.sqrt_nonneg _))

def remainderLp {l : ℝ} (hl : 0<l) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (D.remainder_memLp hl γ hγ hz hu).toLp _

def remainderMultiplier {l : ℝ} (hl : 0<l) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  boundedMultiplier _ (D.remainderLp hl γ hγ hz hu)

lemma correctedMultiplier_root_factor {l : ℝ} (hl : 0<l) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im) :
    D.correctedMultiplier hl (γ:ℂ) z=
      (D.rootMultiplier hl (γ:ℂ) hz).comp (D.remainderMultiplier hl γ hγ hz hu) ∧
    D.correctedMultiplier hl (γ:ℂ) z=
      (D.remainderMultiplier hl γ hγ hz hu).comp (D.rootMultiplier hl (γ:ℂ) hz) := by
  have he : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      D.correctedLp hl (γ:ℂ) D.base_memLp_top z ξ=
        D.rootLp hl (γ:ℂ) hz ξ*D.remainderLp hl γ hγ hz hu ξ := by
    filter_upwards [MemLp.coeFn_toLp
      (D.correctedExtension_memLp hl (γ:ℂ) D.base_memLp_top z),
      MemLp.coeFn_toLp (D.rootRaw_memLp hl (γ:ℂ) hz),
      MemLp.coeFn_toLp (D.remainder_memLp hl γ hγ hz hu)] with ξ hQ hS hT
    change D.correctedLp hl (γ:ℂ) D.base_memLp_top z ξ=D.correctedExtension l (γ:ℂ) z ξ at hQ
    change D.rootLp hl (γ:ℂ) hz ξ=D.rootRaw l (γ:ℂ) z ξ at hS
    change D.remainderLp hl γ hγ hz hu ξ=D.remainderRaw l (γ:ℂ) z ξ at hT
    rw [hQ,hS,hT,congrFun (D.correctedExtension_eq hz l (γ:ℂ)) ξ]
    exact (D.rootRaw_remainderRaw l (γ:ℂ) z ξ).symm
  exact ⟨boundedMultiplier_comp_of_ae _ _ _ _ he,
    boundedMultiplier_comp_of_ae _ _ _ _ (he.mono fun ξ h => h.trans (mul_comm _ _))⟩

lemma rootMultiplier_adjoint {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ}
    (hz : z ∈ primaryStrip n) :
    adjoint (D.rootMultiplier hl γ hz)=D.rootMultiplier hl γ hz := by
  rw [rootMultiplier,boundedMultiplier_adjoint]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (D.rootLp hl γ hz),
    MemLp.coeFn_toLp (D.rootRaw_memLp hl γ hz)] with ξ hstar hs
  change D.rootLp hl γ hz ξ=D.rootRaw l γ z ξ at hs
  rw [hstar,Pi.star_apply,hs,rootRaw]
  simp

lemma remainderMultiplier_norm_le_weight {l : ℝ} (hl : 0<l) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im)
    (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ‖D.remainderMultiplier hl γ hγ hz hu v‖ ≤
      Real.sqrt (6*Real.exp 8)*‖D.weightMultiplier z v‖ ∧
    ‖adjoint (D.remainderMultiplier hl γ hγ hz hu) v‖ ≤
      Real.sqrt (6*Real.exp 8)*‖D.weightMultiplier z v‖ := by
  have he : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      ‖D.remainderLp hl γ hγ hz hu ξ‖ ≤ Real.sqrt (6*Real.exp 8)*‖D.weightLp z ξ‖ := by
    filter_upwards [MemLp.coeFn_toLp (D.remainder_memLp hl γ hγ hz hu),
      MemLp.coeFn_toLp (D.weight_memLp z)] with ξ ht hw
    change D.remainderLp hl γ hγ hz hu ξ=D.remainderRaw l (γ:ℂ) z ξ at ht
    change D.weightLp z ξ=D.weightRaw z ξ at hw
    rw [ht,hw,weightRaw,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
    exact D.remainderRaw_norm_le_weight hl γ hγ hz hu ξ
  constructor
  · exact boundedMultiplier_norm_le_weighted _ _ _ he v
  · rw [remainderMultiplier,boundedMultiplier_adjoint]
    apply boundedMultiplier_norm_le_weighted
    filter_upwards [he,Lp.coeFn_star (D.remainderLp hl γ hγ hz hu)] with ξ h hstar
    rw [hstar,Pi.star_apply,norm_star]
    exact h

lemma correctedMultiplier_adjoint_norm_le_weight {l : ℝ} (hl : 0<l) (γ : ℝ)
    (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 ≤ z.im)
    (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ‖adjoint (D.correctedMultiplier hl (γ:ℂ) z) v‖ ≤
      (6*Real.exp 8)*‖D.weightMultiplier z v‖ := by
  rw [correctedMultiplier,boundedMultiplier_adjoint]
  apply boundedMultiplier_norm_le_weighted
  filter_upwards [Lp.coeFn_star (D.correctedLp hl (γ:ℂ) D.base_memLp_top z),
    MemLp.coeFn_toLp (D.correctedExtension_memLp hl (γ:ℂ) D.base_memLp_top z),
    MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hstar hQ hw
  change D.correctedLp hl (γ:ℂ) D.base_memLp_top z ξ=D.correctedExtension l (γ:ℂ) z ξ at hQ
  change D.weightLp z ξ=D.weightRaw z ξ at hw
  rw [hstar,Pi.star_apply,norm_star,hQ,congrFun (D.correctedExtension_eq hz l (γ:ℂ)) ξ,
    hw,weightRaw,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
  exact D.correctedRaw_norm_le_weight hl γ hγ hz hu ξ

def rangeFormConstant (a : ℝ) (z : ℂ) : ℝ :=
  a⁻¹+(6*Real.exp 8)*(a⁻¹)^2+
    (6*Real.exp 8)*(a⁻¹)^2*(D.sectorScale z)⁻¹

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

include b in
/-- Primary weighted range form from the manuscript.
The norms are F₀ Uv and F₀ Uh. There is no commutation with U U†. -/
theorem correctedCompression_weighted_range_form {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im) (v h : ComplexDomainL2 Ω) :
    ‖⟪v,resolvent (D.correctedCompression hs hl (γ:ℂ) z) (a:ℂ) h⟫_ℂ‖ ≤
      D.rangeFormConstant a z*
        ‖D.weightMultiplier z (domainFourierIsometry hs v)‖*
        ‖D.weightMultiplier z (domainFourierIsometry hs h)‖ := by
  have he := D.correctedMultiplier_root_factor hl γ hγ hz hu.le
  have ht := isometricCompression_weighted_range_form
    (domainFourierIsometry hs) (D.correctedMultiplier hl (γ:ℂ) z)
    (D.rootMultiplier hl (γ:ℂ) hz) (D.remainderMultiplier hl γ hγ hz hu.le)
    (D.weightMultiplier z) he.1 he.2 (D.rootMultiplier_adjoint hl (γ:ℂ) hz)
    ha (D.sectorScale_pos hu) (Real.sqrt_nonneg (6*Real.exp 8)) (by positivity)
    (D.correctedCompression_upper_resolvent hs b hl γ hγ hz hu
      (Complex.ofReal_ne_zero.mpr ha.ne') (by simp))
    (D.weightMultiplier_norm_ge z)
    (fun v => (D.remainderMultiplier_norm_le_weight hl γ hγ hz hu.le v).1)
    (fun v => (D.remainderMultiplier_norm_le_weight hl γ hγ hz hu.le v).2)
    (D.correctedMultiplier_adjoint_norm_le_weight hl γ hγ hz hu.le)
    (D.correctedCompression_weighted_sandwich_norm_le hs b hl ha γ hγ hz hu) v h
  simpa only [Real.sq_sqrt (by positivity : 0 ≤ 6*Real.exp 8),rangeFormConstant,
    correctedCompression,domainMultiplierCompression,isometricCompression,correctedMultiplier] using ht

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The unrestricted F₀ − 1 has uniform twenty-fourth mass

The real translated q_B is used before any cutoff. The active
translation is orthogonal to the lift coordinates. Its size, the band
index, and the full dimension do not enter the mass constant.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

def uncutLiftedPowerMassConstant (t : ℝ) (k : ℕ) : ℝ :=
  liftedEnvelopeConstant t^k*
    retainedFixedPowerMassConstant ((k:ℝ)+4*(k:ℝ)/profileRatio t) k

lemma uncutLiftedPowerMassConstant_nonneg (t : ℝ) (k : ℕ) :
    0≤uncutLiftedPowerMassConstant t k :=
  mul_nonneg (pow_nonneg (liftedEnvelopeConstant_pos t).le k)
    (retainedFixedPowerMassConstant_nonneg _ _)

set_option maxHeartbeats 1000000 in
/-- Uncut weighted q_B at the true radius d/2 on the original Fourier
space. The only translation restriction concerns the lift coordinates. -/
theorem uncut_lifted_weight_power_mass {d K : ℕ} (hK : 1≤K)
    (t R : ℝ) {k : ℕ} (hk : 1≤k) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*((k:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+2)≤d)
    (e : Fin K → Fin d) (he : Function.Injective e) (r : Ambient d)
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2)≤1/(K:ℝ)) :
    let F := fun ξ : Ambient d =>
      ((1+gradientLiftWeight R e ξ)*liftedTrialSymbol ((d:ℝ)/2) t R e r ξ)^k
    Integrable F (angularFrequencyMeasure d) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure d)≤
      radialWeylDensity d*uncutLiftedPowerMassConstant t k := by
  dsimp only
  let p : ℝ := (d:ℝ)/2
  let L : ℝ := (k:ℝ)+4*(k:ℝ)/profileRatio t
  let F := fun ξ : Ambient d =>
    ((1+gradientLiftWeight R e ξ)*liftedTrialSymbol p t R e r ξ)^k
  let H := fun ξ : Ambient d => Real.exp (L*gradientLiftWeight R e ξ)*
    fixedPowerShell k (‖ξ+r‖^2-p)
  let C := liftedEnvelopeConstant t^k
  have hL : 0≤L := by dsimp [L]; positivity [profileRatio_pos t]
  have hC : 0≤C := pow_nonneg (liftedEnvelopeConstant_pos t).le k
  have hH := angular_retainedFrame_fixedPowerMass_bound hK L R k hL hR hscale hdim e he r hr
  have hG : Integrable (fun ξ => C*H ξ) (angularFrequencyMeasure d) := hH.1.const_mul C
  have hFG (ξ : Ambient d) : F ξ≤C*H ξ := by
    have hh := liftedProfile_weighted_power_shell t
      ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩
      (gradientLiftWeight_half_le R e ξ) (‖ξ+r‖^2-p) k 0 hk
    simpa only [F,C,H,L,liftedTrialSymbol,mul_pow,pow_zero,mul_one,mul_assoc,Nat.zero_add] using hh
  have hFsm : Measurable F := by
    have hB := (continuous_gradientLiftWeight R e).measurable
    have hs : Measurable (fun ξ : Ambient d => ‖ξ+r‖^2-p) := by fun_prop
    exact ((measurable_const.add hB).mul (measurable_liftedProfile t
      (fun ξ : Ambient d => ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩)
      (fun ξ : Ambient d => ‖ξ+r‖^2-p) hB hs)).pow_const k
  have hFi : Integrable F (angularFrequencyMeasure d) := hG.mono' hFsm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (by
        dsimp [F]
        exact pow_nonneg (mul_nonneg (by linarith [gradientLiftWeight_pos R e ξ])
          (liftedTrialSymbol_pos _ _ _ _ _ _).le) k)]
      exact hFG ξ)
  refine ⟨hFi,(integral_mono hFi hG hFG).trans ?_⟩
  rw [integral_const_mul]
  convert mul_le_mul_of_nonneg_left hH.2 hC using 1;
    dsimp [uncutLiftedPowerMassConstant,C,L]; ring

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

lemma measurable_weight_sub_one (z : ℂ) :
    Measurable (fun ξ => D.weight z ξ-1) :=
  (D.measurable_weight z).sub measurable_const

lemma weight_sub_one_nonneg (z : ℂ) (ξ : Ambient d) :
    0≤D.weight z ξ-1 := sub_nonneg.mpr (D.weight_one_le z ξ)

end PrimaryProfileData

set_option maxHeartbeats 650000 in
lemma actual_primary_realTranslation_lift_orthogonal {n J K m : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (z : ℂ) (i : Fin K) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    ⟪D.realTranslation z,coordinate (D.e i)⟫_ℝ=0 := by
  dsimp only
  have hne : e (Fin.castAdd K (Fin.last J))≠e (Fin.natAdd (J+1) i) := by
    intro hh
    have hv := congrArg Fin.val (he hh)
    simp only [Fin.val_castAdd,Fin.val_last,Fin.val_natAdd] at hv
    omega
  simp only [actualPrimaryProfileData,PrimaryProfileData.realTranslation,zero_add,
    coordinate,EuclideanSpace.inner_single_left,inner_smul_left,starRingEnd_apply,
    star_trivial,PiLp.single_apply,ite_eq_right hne,mul_zero]

set_option maxHeartbeats 1000000 in
/-- The manuscript’s literal uncut F₀ − 1, including the active real
translation. In particular k = 24 supplies the twelve-weight kernel. -/
theorem actual_primary_uncut_weight_power_mass {n J K m : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((k:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+2)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1) (z : ℂ) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power hk hscale) hρ hρ' hσ
    Integrable (fun ξ => (D.weight z ξ-1)^k)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,(D.weight z ξ-1)^k ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*uncutLiftedPowerMassConstant t k := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power hk hscale) hρ hρ' hσ
  have hR : D.R^2=(K:ℝ)/2 := Real.sq_sqrt (by positivity)
  have hr : (∑ i : Fin K,⟪D.realTranslation z,coordinate (D.e i)⟫_ℝ^2)≤1/(K:ℝ) := by
    have hh (i : Fin K) : ⟪D.realTranslation z,coordinate (D.e i)⟫_ℝ=0 :=
      actual_primary_realTranslation_lift_orthogonal hK e he t
        (primaryProfile_scale_of_power hk hscale) hρ hρ' hσ z i
    simp only [hh,zero_pow (by norm_num : (2:ℕ)≠0),Finset.sum_const_zero]
    positivity
  have hh := uncut_lifted_weight_power_mass hK t D.R hk hR hscale hdim
    D.e D.he (D.realTranslation z) hr
  simpa only [PrimaryProfileData.weight,PrimaryProfileData.realProfile,PrimaryProfileData.B,
    add_sub_cancel_left] using! hh

end HighDimPolya

end
end

/-! ## The twelve-weight translation bound for the matrix

The uncut twenty-fourth weight mass and the second/fourth matrix
translation bounds are used by Cauchy--Schwarz. No mass or translation
estimate is a premise of the final theorem.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

lemma integral_nonneg_product_le_sqrt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ}
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x => (f x)^2) μ) (hg : Integrable (fun x => (g x)^2) μ)
    (hf0 : ∀ x,0≤f x) (hg0 : ∀ x,0≤g x) :
    Integrable (fun x => f x*g x) μ ∧
    (∫ x,f x*g x ∂μ)≤Real.sqrt (∫ x,(f x)^2 ∂μ)*Real.sqrt (∫ x,(g x)^2 ∂μ) := by
  have hfL : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hfm).mpr
    (by simpa only [Real.norm_eq_abs,sq_abs] using hf)
  have hgL : MemLp g 2 μ := (memLp_two_iff_integrable_sq_norm hgm).mpr
    (by simpa only [Real.norm_eq_abs,sq_abs] using hg)
  refine ⟨hfL.integrable_mul hgL,?_⟩
  have hfL' : MemLp f (ENNReal.ofReal (2:ℝ)) μ := by simpa using hfL
  have hgL' : MemLp g (ENNReal.ofReal (2:ℝ)) μ := by simpa using hgL
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
    (by norm_num [Real.holderConjugate_iff] : Real.HolderConjugate 2 2)
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0) hfL' hgL'
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow] using hh

lemma primary_twelve_weight_le {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (2+a+b)^12≤(2:ℝ)^24*(1+a^12+b^12) := by
  have hh := add_pow_le (by norm_num : (0:ℝ)≤2) (add_nonneg ha hb) 12
  have hk := add_pow_le ha hb 12
  have hh' : (2+a+b)^12≤(2:ℝ)^11*((2:ℝ)^12+(a+b)^12) := by
    simpa only [add_assoc] using hh
  have h₁ : (2+a+b)^12≤(2:ℝ)^11*((2:ℝ)^12+(2:ℝ)^11*(a^12+b^12)) := by
    apply hh'.trans
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Nat.reduceSub] using add_le_add (le_refl ((2:ℝ)^12)) hk) (by positivity)
  apply h₁.trans
  have hs : 0≤a^12+b^12 := by positivity
  nlinarith only [hs]

lemma sqrt_min_norm_fourth {F : Type*} [NormedAddCommGroup F] (v : F) :
    Real.sqrt (min (1:ℝ) (‖v‖^4))=min 1 (‖v‖^2) := by
  by_cases hv : ‖v‖^2≤1
  · have hh : ‖v‖^4≤1 := by nlinarith only [hv,sq_nonneg ‖v‖]
    rw [min_eq_right hv,min_eq_right hh,show ‖v‖^4=(‖v‖^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  · have hh : 1≤‖v‖^4 := by nlinarith only [le_of_not_ge hv,sq_nonneg ‖v‖]
    rw [min_eq_left (le_of_not_ge hv),min_eq_left hh,Real.sqrt_one]

def primaryWeightedTranslationMassConstant (ρ t l : ℝ) (γ : ℂ) : ℝ :=
  (2:ℝ)^24*(primaryMatrixTranslationMassConstant ρ t l γ 2+
    2*Real.sqrt (uncutLiftedPowerMassConstant t 24)*
      Real.sqrt (primaryMatrixTranslationMassConstant ρ t l γ 4))

set_option maxHeartbeats 1800000 in
/-- The manuscript’s actual twelve-weight matrix translation estimate.
Its coefficient excludes n,J,K,m,z,v. All real base translations other
than the active coordinate remain zero. -/
theorem actual_primary_matrix_weighted_translation {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 8*((24:ℝ)+96/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (by norm_num at hscale ⊢; exact hscale)) hρ hρ' hσ
    let F := fun ξ =>
      (D.weight z (ξ+v)+D.weight z ξ)^12*
        ‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^2
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryWeightedTranslationMassConstant ρ t l γ*
        Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*min 1 (‖v‖^2) := by
  dsimp only
  have hscale4 : 8*(((0+4:ℕ):ℝ)+16/profileRatio t)≤K := by
    have hh : 0≤(profileRatio t)⁻¹ := inv_nonneg.mpr (profileRatio_pos t).le
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at hscale ⊢
    simp only [div_eq_mul_inv] at hscale ⊢
    nlinarith only [hscale,hh]
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale4) hρ hρ' hσ
  let μ := angularFrequencyMeasure (n+((J+1)+K))
  let w := radialWeylDensity (n+((J+1)+K))
  let δ := Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)
  let ε := Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)
  let a := fun ξ : Ambient (n+((J+1)+K)) => D.weight z (ξ+v)-1
  let b := fun ξ : Ambient (n+((J+1)+K)) => D.weight z ξ-1
  let q := fun ξ : Ambient (n+((J+1)+K)) =>
    ‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^2
  let C₂ := primaryMatrixTranslationMassConstant ρ t l γ 2
  let C₄ := primaryMatrixTranslationMassConstant ρ t l γ 4
  let H := uncutLiftedPowerMassConstant t 24
  have hw : 0≤w := (radialWeylDensity_pos (by omega)).le
  have hdim0 : 4*K*(K+2)≤n+((J+1)+K) := by nlinarith
  have hmass := actual_primary_uncut_weight_power_mass (m := m) hK e he t
    (k := 24) (by norm_num) (by norm_num at hscale ⊢; exact hscale) hdim0 hρ hρ' hσ z
  dsimp only at hmass
  have hb24 : Integrable (fun ξ => b ξ^24) μ := hmass.1
  have ha24 : Integrable (fun ξ => a ξ^24) μ := hb24.comp_add_right v
  have hb24bound : (∫ ξ,b ξ^24 ∂μ)≤w*H := hmass.2
  have ha24bound : (∫ ξ,a ξ^24 ∂μ)≤w*H := by
    rw [integral_add_right_eq_self (fun ξ => b ξ^24) v]
    exact hb24bound
  have hq2 := actual_primary_matrix_translation_power_uniform (m := m) hn hK e he t
    hscale4 hdim hretain hρ hρ' hσ hl γ hz v (k := 2) (Or.inl rfl)
  have hq4 := actual_primary_matrix_translation_power_uniform (m := m) hn hK e he t
    hscale4 hdim hretain hρ hρ' hσ hl γ hz v (k := 4) (Or.inr rfl)
  dsimp only at hq2 hq4
  have hqi : Integrable q μ := hq2.1
  have hq4i : Integrable (fun ξ => q ξ^2) μ := by
    simpa only [q,← pow_mul,Nat.reduceMul] using! hq4.1
  have hqm : AEStronglyMeasurable q μ := hqi.aestronglyMeasurable
  have hbm : Measurable b := D.measurable_weight_sub_one z
  have ham : Measurable a := hbm.comp (measurable_id.add measurable_const)
  have hb0 (ξ) : 0≤b ξ := D.weight_sub_one_nonneg z ξ
  have ha0 (ξ) : 0≤a ξ := D.weight_sub_one_nonneg z (ξ+v)
  have hq0 (ξ) : 0≤q ξ := sq_nonneg _
  have hbi : Integrable (fun ξ => (b ξ^12)^2) μ := by
    simpa only [← pow_mul,Nat.reduceMul] using hb24
  have hai : Integrable (fun ξ => (a ξ^12)^2) μ := by
    simpa only [← pow_mul,Nat.reduceMul] using ha24
  have hB := integral_nonneg_product_le_sqrt (hbm.pow_const 12).aestronglyMeasurable
    hqm hbi hq4i (fun ξ => by positivity) hq0
  have hA := integral_nonneg_product_le_sqrt (ham.pow_const 12).aestronglyMeasurable
    hqm hai hq4i (fun ξ => by positivity) hq0
  have hqbound : (∫ ξ,q ξ^2 ∂μ)≤w*C₄*δ*min 1 (‖v‖^4) := by
    simpa only [q,D,μ,w,C₄,δ,← pow_mul,Nat.reduceMul] using! hq4.2
  have hC₄ : 0≤C₄ := by
    dsimp [C₄,primaryMatrixTranslationMassConstant]
    positivity [primaryMomentumUniformFourthMassConstant_nonneg ρ t l γ 0 0,
      primaryCorrectedFrameMassConstant_nonneg t 0 0 4 γ]
  have hsqrt : Real.sqrt (w*H)*Real.sqrt (w*C₄*δ*min 1 (‖v‖^4))=
      w*Real.sqrt H*Real.sqrt C₄*ε*min 1 (‖v‖^2) := by
    have he : δ=ε^2 := by
      dsimp only [δ,ε]
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [he,Real.sqrt_mul (mul_nonneg (mul_nonneg hw hC₄) (sq_nonneg _)),
      Real.sqrt_mul (mul_nonneg hw hC₄),
      Real.sqrt_mul hw,Real.sqrt_mul hw,Real.sqrt_sq (Real.exp_pos _).le,
      sqrt_min_norm_fourth]
    dsimp only [ε]
    calc
      _ = (Real.sqrt w)^2*Real.sqrt H*Real.sqrt C₄*
          Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*min 1 (‖v‖^2) := by ring
      _ = _ := by rw [Real.sq_sqrt hw]
  have hAbound : (∫ ξ,a ξ^12*q ξ ∂μ)≤
      w*Real.sqrt H*Real.sqrt C₄*ε*min 1 (‖v‖^2) := by
    apply hA.2.trans
    have ha' : (∫ ξ,(a ξ^12)^2 ∂μ)≤w*H := by
      simpa only [← pow_mul,Nat.reduceMul] using ha24bound
    exact (mul_le_mul (Real.sqrt_le_sqrt ha') (Real.sqrt_le_sqrt hqbound)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq hsqrt
  have hBbound : (∫ ξ,b ξ^12*q ξ ∂μ)≤
      w*Real.sqrt H*Real.sqrt C₄*ε*min 1 (‖v‖^2) := by
    apply hB.2.trans
    have hb' : (∫ ξ,(b ξ^12)^2 ∂μ)≤w*H := by
      simpa only [← pow_mul,Nat.reduceMul] using hb24bound
    exact (mul_le_mul (Real.sqrt_le_sqrt hb') (Real.sqrt_le_sqrt hqbound)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq hsqrt
  let F := fun ξ : Ambient (n+((J+1)+K)) =>
    (D.weight z (ξ+v)+D.weight z ξ)^12*q ξ
  let G := fun ξ : Ambient (n+((J+1)+K)) =>
    (2:ℝ)^24*(q ξ+a ξ^12*q ξ+b ξ^12*q ξ)
  have hGi : Integrable G μ := ((hqi.add hA.1).add hB.1).const_mul _
  have hFG (ξ) : F ξ≤G ξ := by
    have he : D.weight z (ξ+v)+D.weight z ξ=2+a ξ+b ξ := by dsimp [a,b]; ring
    dsimp only [F,G]
    rw [he]
    exact (mul_le_mul_of_nonneg_right (primary_twelve_weight_le (ha0 ξ) (hb0 ξ)) (hq0 ξ)).trans_eq
      (by ring)
  have hFi : Integrable F μ := hGi.mono'
    ((((D.measurable_weight z).comp (measurable_id.add measurable_const)).add
      (D.measurable_weight z)).pow_const 12 |>.aestronglyMeasurable.mul hqm)
    (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]
      exact hFG ξ)
  have hsum₁ := integral_add (hqi.add hA.1) hB.1
  have hsum₂ := integral_add hqi hA.1
  simp only [Pi.add_apply] at hsum₁ hsum₂
  have hcmp := integral_mono hFi hGi hFG
  dsimp only [G] at hcmp
  rw [integral_const_mul,hsum₁,hsum₂] at hcmp
  have hδ : δ≤ε := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hC₂ : 0≤C₂ := by
    dsimp [C₂,primaryMatrixTranslationMassConstant]
    positivity [primaryMomentumUniformSecondMassConstant_nonneg ρ t l γ 0 0,
      primaryCorrectedFrameMassConstant_nonneg t 0 0 2 γ]
  have hqfinal : (∫ ξ,q ξ ∂μ)≤w*C₂*ε*min 1 (‖v‖^2) := hq2.2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (mul_nonneg hw hC₂))
      (le_min zero_le_one (sq_nonneg _)))
  refine ⟨hFi,hcmp.trans ?_⟩
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hqfinal hAbound) hBbound) (by positivity : 0≤(2:ℝ)^24)
  convert hh using 1; dsimp [primaryWeightedTranslationMassConstant,w,C₂,C₄,H,ε]; ring

end HighDimPolya

end
end
