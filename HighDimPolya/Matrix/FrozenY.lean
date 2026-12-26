/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Resolvent.Weights
import Mathlib.Tactic

/-! # Estimates for the first frozen matrix family -/

/-! ## The twelve-weight matrix kernel is bounded by W alpha

The Frobenius matrix difference is retained throughout. The kernel is
changed to the Fourier-intensity probability measure, and the
proved weighted translation estimate is integrated against heat loss.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

def weightedMatrixKernel (Ω : Set (Ambient d)) (l : ℝ) (γ z : ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ,∫⁻ η,ENNReal.ofReal
    ((D.weight z ξ+D.weight z η)^12*
      ‖D.correctedMatrix l γ z η-D.correctedMatrix l γ z ξ‖^2*
        ‖domainFourierIndicator Ω (ξ-η)‖^2)
    ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d

lemma weightedMatrixTranslation_measurable (l : ℝ) (γ z : ℂ) :
    Measurable (fun p : Ambient d × Ambient d =>
      (D.weight z (p.2+p.1)+D.weight z p.2)^12*
        ‖D.correctedMatrix l γ z (p.2+p.1)-D.correctedMatrix l γ z p.2‖^2) :=
  ((((D.measurable_weight z).comp (measurable_snd.add measurable_fst)).add
    ((D.measurable_weight z).comp measurable_snd)).pow_const 12).mul
    ((((D.measurable_correctedMatrix l γ z).comp (measurable_snd.add measurable_fst)).sub
      ((D.measurable_correctedMatrix l γ z).comp measurable_snd)).norm.pow_const 2)

set_option maxHeartbeats 750000 in
/-- Exact full matrix kernel identity with both original angular
Fourier measures. No scalar replacement of the matrix difference. -/
lemma weightedMatrixKernel_probability {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (l : ℝ) (γ z : ℂ) :
    D.weightedMatrixKernel Ω l γ z=
      volume Ω*(∫⁻ v,∫⁻ ξ,ENNReal.ofReal
        ((D.weight z (ξ+v)+D.weight z ξ)^12*
          ‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^2)
        ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let G := fun v ξ : Ambient d => ENNReal.ofReal
    ((D.weight z (ξ+v)+D.weight z ξ)^12*
      ‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^2)
  have hm : Measurable (fun p : Ambient d × Ambient d => G p.1 p.2) :=
    (D.weightedMatrixTranslation_measurable l γ z).ennreal_ofReal
  have ht (ξ : Ambient d) :
      (∫⁻ η,ENNReal.ofReal ((D.weight z ξ+D.weight z η)^12*
        ‖D.correctedMatrix l γ z η-D.correctedMatrix l γ z ξ‖^2*
          ‖domainFourierIndicator Ω (ξ-η)‖^2) ∂angularFrequencyMeasure d)=
      ∫⁻ v,G v ξ*ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)
        ∂angularFrequencyMeasure d := by
    rw [← lintegral_add_left_eq_self (μ := angularFrequencyMeasure d) _ ξ]
    apply lintegral_congr
    intro v
    rw [show ξ-(ξ+v)=-v by abel,domainFourierIndicator_norm_neg,
      ENNReal.ofReal_mul (by positivity :
        0≤(D.weight z ξ+D.weight z (ξ+v))^12*
          ‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^2)]
    simp only [G,add_comm (D.weight z ξ)]
  unfold weightedMatrixKernel
  simp_rw [ht]
  rw [lintegral_lintegral_swap]
  · have he : (∫⁻ v,∫⁻ ξ,G v ξ*ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d)=
        ∫⁻ v,ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)*
          (∫⁻ ξ,G v ξ ∂angularFrequencyMeasure d) ∂angularFrequencyMeasure d := by
      apply lintegral_congr
      intro v
      rw [lintegral_mul_const',mul_comm]
      exact ENNReal.ofReal_ne_top
    rw [he]
    exact (lintegral_fourierIntensityMeasure hs hp hf _ hm.lintegral_prod_right').symm
  · exact (hm.comp measurable_swap |>.mul
      (((domainFourierIndicator_continuous hs hf).norm.pow 2).measurable.comp measurable_snd
        |>.ennreal_ofReal)).aemeasurable

end PrimaryProfileData

lemma primaryWeightedTranslationMassConstant_nonneg (ρ t l : ℝ) (γ : ℂ) :
    0≤primaryWeightedTranslationMassConstant ρ t l γ := by
  have h₂ : 0≤primaryMatrixTranslationMassConstant ρ t l γ 2 := by
    simp only [primaryMatrixTranslationMassConstant]
    exact add_nonneg (primaryMomentumUniformSecondMassConstant_nonneg ρ t l γ 0 0)
      (mul_nonneg (by positivity) (primaryCorrectedFrameMassConstant_nonneg t 0 0 2 γ))
  unfold primaryWeightedTranslationMassConstant
  positivity

set_option maxHeartbeats 1400000 in
/-- The source weighted-primary matrix kernel at E = d/2.
The dimension/domain/band/strip independent coefficient consumes the
actual uncut weight and matrix translation proofs, without assuming a
kernel, averaging, trace, lift or counting estimate. -/
theorem actual_primary_weighted_matrix_kernel_bound {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 8*((24:ℝ)+96/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (by norm_num at hscale ⊢; exact hscale)) hρ hρ' hσ
    D.weightedMatrixKernel Ω l γ z≤
      ENNReal.ofReal (5*primaryWeightedTranslationMassConstant ρ t l γ*
        Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*
          weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2)*
            heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2)) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
      (by norm_num at hscale ⊢; exact hscale)) hρ hρ' hσ
  let d := n+((J+1)+K)
  let w := radialWeylDensity d
  let C := 5*w*primaryWeightedTranslationMassConstant ρ t l γ*
    Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)
  let L := fun v : Ambient d => 1-Real.exp (-‖v‖^2/4)
  have hd : 0<d := by dsimp [d]; omega
  have hC : 0≤C := by
    dsimp [C,w]
    positivity [radialWeylDensity_pos hd,primaryWeightedTranslationMassConstant_nonneg ρ t l γ]
  have hL (v : Ambient d) : 0≤L v := by
    dsimp [L]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg ‖v‖]))
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) :=
    fourierIntensityMeasure_isProbability hs hp hf
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by dsimp [L]; fun_prop) 1
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hL v)]
      dsimp [L]
      linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C*heatDeficit Ω ((d:ℝ)/2))=
      ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hd hs hp hf]
    change ENNReal.ofReal (C*∫ v,L v ∂fourierIntensityMeasure Ω)=_
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Filter.Eventually.of_forall fun v => mul_nonneg hC (hL v))
  rw [D.weightedMatrixKernel_probability hs hp hf]
  have hle : (∫⁻ v,∫⁻ ξ,ENNReal.ofReal
      ((D.weight z (ξ+v)+D.weight z ξ)^12*
        ‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^2)
      ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω)≤
      ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    apply lintegral_mono
    intro v
    have hh := actual_primary_matrix_weighted_translation hn hK e he t hscale
      hdim hretain hρ hρ' hσ hl γ hz v
    dsimp only at hh
    have hhi : Integrable (fun ξ : Ambient d =>
        (D.weight z (ξ+v)+D.weight z ξ)^12*
          ‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^2)
        (angularFrequencyMeasure d) := hh.1
    dsimp only
    rw [← ofReal_integral_eq_lintegral_ofReal hhi
      (Filter.Eventually.of_forall fun ξ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply hh.2.trans
    have hmin := min_one_le_gaussianLoss (sq_nonneg ‖v‖)
    have hx := mul_le_mul_of_nonneg_left hmin
      (show 0≤w*primaryWeightedTranslationMassConstant ρ t l γ*
        Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16) by
        positivity [radialWeylDensity_pos hd,primaryWeightedTranslationMassConstant_nonneg ρ t l γ])
    convert hx using 1; dsimp [C,L,w,d]; ring
  rw [← hInt] at hle
  have hm := mul_le_mul_right hle (volume Ω)
  have hV : ENNReal.ofReal (realVolume Ω)=volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  rw [← hV,← ENNReal.ofReal_mul (show 0≤realVolume Ω from ENNReal.toReal_nonneg)] at hm
  have heq : realVolume Ω*(C*heatDeficit Ω ((d:ℝ)/2))=
      5*primaryWeightedTranslationMassConstant ρ t l γ*
        Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*weylTerm Ω ((d:ℝ)/2)*
          heatDeficit Ω ((d:ℝ)/2) := by
    dsimp [C,w,weylTerm,radialWeylDensity]
    ring
  rw [heq,hV] at hm
  exact hm

end HighDimPolya

end
end

/-! ## Exact frequency transport of frozen y translations

The primary mask remains fixed while the profile is translated. A frequency
change of variables produces an explicitly translated mask. The lift weight
and projector are unchanged only when the translation has no lift component.
The active coordinate is zero here; its complex line is already present.
This does not assert a result for frozen z translations.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace ENNReal Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false

lemma gradientLiftWeight_add_frozenY {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (r : Ambient d) (hr : ∀ i,r (e i)=0) (ξ : Ambient d) :
    gradientLiftWeight R e (ξ+r)=gradientLiftWeight R e ξ := by
  simp only [gradientLiftWeight,coordinate,EuclideanSpace.inner_single_right,
    one_mul,starRingEnd_apply,star_trivial,PiLp.add_apply,hr,add_zero]

lemma gradientLiftCoordinates_add_frozenY {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (r : Ambient d) (hr : ∀ i,r (e i)=0) (ξ : Ambient d) :
    gradientLiftCoordinates R e (ξ+r)=gradientLiftCoordinates R e ξ := by
  unfold gradientLiftCoordinates
  congr 1
  funext k
  refine Fin.cases rfl (fun i => ?_) k
  simp only [coordinate,EuclideanSpace.inner_single_right,one_mul,
    starRingEnd_apply,star_trivial,PiLp.add_apply,hr,add_zero]

lemma gradientLiftProjector_add_frozenY {d K : ℕ} (R : ℝ) (e : Fin K → Fin d)
    (r : Ambient d) (hr : ∀ i,r (e i)=0) (ξ : Ambient d) :
    gradientLiftProjector R e (ξ+r)=gradientLiftProjector R e ξ := by
  simp only [gradientLiftProjector,gradientLiftDirection,
    gradientLiftWeight_add_frozenY R e r hr,gradientLiftCoordinates_add_frozenY R e r hr]

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

/-- The original fixed mask, with an additional real frozen translation. -/
def freezeY (r : Ambient d) (hj : r D.j=0) : PrimaryProfileData d K m :=
  {D with r := D.r+r
          hr := by simpa only [PiLp.add_apply,hj,add_zero] using D.hr}

/-- The mask produced by the frequency change eta = xi + r. -/
def translateYMask (r : Ambient d) (hj : r D.j=0) : PrimaryProfileData d K m :=
  {D with
    b := fun ξ => D.b (ξ-r)
    hb := D.hb.comp (measurable_id.sub measurable_const)
    hb_bound := fun ξ => D.hb_bound (ξ-r)
    support := by
      intro ξ hb
      simpa only [PiLp.sub_apply,hj,sub_zero] using D.support (ξ-r) hb}

lemma frozenY_B (r : Ambient d) (hj : r D.j=0) (hr : ∀ i,r (D.e i)=0)
    (ξ : Ambient d) :
    (D.translateYMask r hj).B (ξ+r)=(D.freezeY r hj).B ξ := by
  apply Subtype.ext
  exact gradientLiftWeight_add_frozenY D.R D.e r hr ξ

lemma frozenY_profile (r : Ambient d) (hj : r D.j=0) (hr : ∀ i,r (D.e i)=0)
    (z : ℂ) (ξ : Ambient d) :
    (D.translateYMask r hj).profile z (ξ+r)=(D.freezeY r hj).profile z ξ := by
  unfold profile
  rw [D.frozenY_B r hj hr]
  congr 1
  change actualPrimaryOffset D.E D.r (ξ+r) D.j D.σ z=
    actualPrimaryOffset D.E (D.r+r) ξ D.j D.σ z
  rw [actualPrimaryOffset,actualPrimaryOffset,show ξ+r+D.r=ξ+(D.r+r) by abel]

lemma frozenY_correctedRaw (r : Ambient d) (hj : r D.j=0) (hr : ∀ i,r (D.e i)=0)
    (l : ℝ) (γ z : ℂ) (ξ : Ambient d) :
    (D.translateYMask r hj).correctedRaw l γ z (ξ+r)=
      (D.freezeY r hj).correctedRaw l γ z ξ := by
  unfold correctedRaw
  rw [D.frozenY_B r hj hr,D.frozenY_profile r hj hr]
  simp only [translateYMask,freezeY,add_sub_cancel_right]

lemma frozenY_correctedMatrix (r : Ambient d) (hj : r D.j=0) (hr : ∀ i,r (D.e i)=0)
    (l : ℝ) (γ z : ℂ) (ξ : Ambient d) :
    (D.translateYMask r hj).correctedMatrix l γ z (ξ+r)=
      (D.freezeY r hj).correctedMatrix l γ z ξ := by
  unfold correctedMatrix correctedExtension
  rw [D.frozenY_correctedRaw r hj hr]
  exact congrArg ((D.freezeY r hj).correctedRaw l γ (primaryClip m z) ξ • ·)
    (gradientLiftProjector_add_frozenY D.R D.e r hr ξ)

lemma frozenY_weight (r : Ambient d) (hj : r D.j=0) (hr : ∀ i,r (D.e i)=0)
    (z : ℂ) (ξ : Ambient d) :
    (D.translateYMask r hj).weight z (ξ+r)=(D.freezeY r hj).weight z ξ := by
  unfold weight realProfile liftedTrialSymbol
  rw [D.frozenY_B r hj hr]
  congr 2
  change liftedProfile D.t ((D.translateYMask r hj).B (ξ+r))
      (‖ξ+r+(D.r+(D.σ*z.re) • EuclideanSpace.single D.j (1:ℝ))‖^2-D.E)=
    liftedProfile D.t ((D.freezeY r hj).B ξ)
      (‖ξ+(D.r+r+(D.σ*z.re) • EuclideanSpace.single D.j (1:ℝ))‖^2-D.E)
  rw [D.frozenY_B r hj hr]
  apply congrArg (liftedProfile D.t ((D.freezeY r hj).B ξ))
  congr 3
  abel

set_option maxHeartbeats 800000 in
/-- Both full angular Fourier integrals are invariant under the same
frequency translation. The original domain indicator is unchanged. -/
lemma frozenY_weightedMatrixKernel (r : Ambient d) (hj : r D.j=0)
    (hr : ∀ i,r (D.e i)=0) (Ω : Set (Ambient d)) (l : ℝ) (γ z : ℂ) :
    (D.translateYMask r hj).weightedMatrixKernel Ω l γ z=
      (D.freezeY r hj).weightedMatrixKernel Ω l γ z := by
  unfold weightedMatrixKernel
  rw [← lintegral_add_right_eq_self (μ := angularFrequencyMeasure d) _ r]
  apply lintegral_congr
  intro ξ
  rw [← lintegral_add_right_eq_self (μ := angularFrequencyMeasure d) _ r]
  apply lintegral_congr
  intro η
  rw [D.frozenY_weight r hj hr,D.frozenY_weight r hj hr,
    D.frozenY_correctedMatrix r hj hr,D.frozenY_correctedMatrix r hj hr,
    show ξ+r-(η+r)=ξ-η by abel]

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Primary matrix powers with frozen y translations

The frequency-translated primary mask has its literal shifted band support.
The existing uniform shifted-box shell mass applies to that support.
Exact matrix transport returns the bound to the original fixed-mask model.
No restriction on the remaining y coordinates is needed for this mass bound.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace ENNReal Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false

/-- Translation preserves both integrability and the upper bound on a mass. -/
lemma angularMass_translate {d : ℕ} {B : ℝ} (r : Ambient d)
    (F G : Ambient d → ℝ) (heq : ∀ ξ, G (ξ + r) = F ξ)
    (h : Integrable G (angularFrequencyMeasure d) ∧
      (∫ ξ, G ξ ∂angularFrequencyMeasure d) ≤ B) :
    Integrable F (angularFrequencyMeasure d) ∧
      (∫ ξ, F ξ ∂angularFrequencyMeasure d) ≤ B := by
  rw [← funext heq]
  refine ⟨h.1.comp_add_right r, ?_⟩
  rw [integral_add_right_eq_self]
  exact h.2

lemma mem_primaryBandBox_add {J m : ℕ} (σ : ℝ) (u r : Ambient (J+1)) :
    u+r ∈ primaryBandBox J m σ r ↔ u ∈ primaryBandBox J m σ 0 := by
  change ((∀ i,primaryBandLower J m σ r i ≤ (u+r) i) ∧
    (∀ i,(u+r) i ≤ primaryBandUpper J m σ r i)) ↔
    ((∀ i,primaryBandLower J m σ 0 i ≤ u i) ∧
      (∀ i,u i ≤ primaryBandUpper J m σ 0 i))
  simp only [primaryBandLower,primaryBandUpper,PiLp.add_apply,PiLp.zero_apply,add_zero,
    add_le_add_iff_right]

set_option maxHeartbeats 800000 in
theorem actual_primary_translated_mask_matrix_power_mass {n J K m : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t) ≤ K)
    (hdim : 4*K*(K+3) ≤ n+((J+1)+K)) (hretain : 4*(J+K+3) ≤ n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    {l : ℝ} (hl : 0 < l) (γ z : ℂ) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power hk hscale) hρ hρ' hσ
    let A := D.translateYMask r hj
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let W := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+gradientLiftWeight A.R A.e ξ)^M*(1+|‖ξ‖^2-p|)^N
    Integrable (fun ξ => W ξ*‖A.correctedMatrix l γ z ξ‖^k)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,W ξ*‖A.correctedMatrix l γ z ξ‖^k
      ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryCorrectedFrameMassConstant t M N k γ*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power hk hscale) hρ hρ' hσ
  let A := D.translateYMask r hj
  let Q := primarySupportFrame e he
  have hsupport (ξ : Ambient (n+((J+1)+K))) (hb : A.b ξ ≠ 0) :
      (Q ξ).1.2 ∈ primaryBandBox J m σ (Q r).1.2 := by
    have hs := primaryAmbientMainWeight_support e he hρ hρ' hσ hb
    have heq : (Q ξ).1.2=(Q (ξ-r)).1.2+(Q r).1.2 := by
      conv_lhs => rw [show ξ=(ξ-r)+r by abel]
      simp only [Q,map_add,Prod.fst_add,Prod.snd_add]
    rw [heq]
    exact (mem_primaryBandBox_add σ _ _).mpr hs
  have hband : |(Q r).1.2 (Fin.last J)| ≤ 1/1000 := by
    simp only [Q,primarySupportFrame_band_coordinate,hj,abs_zero]
    norm_num
  have hR : A.R ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity : 0 < (K:ℝ)/2)).ne'
  have hh := primary_corrected_frame_power_mass (m := m) hn hK e he A rfl rfl rfl rfl
    M N hk hscale hdim hretain hσ (Q r).1.2 hband hsupport hl γ z
  simp only [← A.correctedMatrix_norm hR] at hh
  exact hh

set_option maxHeartbeats 1000000 in
/-- Full actual matrix powers of the fixed original mask, with arbitrary
frozen y translation away from the active coordinate. The coefficient
does not depend on that translation; both integrability and mass are proved. -/
theorem actual_primary_frozenY_matrix_power_mass {n J K m : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t) ≤ K)
    (hdim : 4*K*(K+3) ≤ n+((J+1)+K)) (hretain : 4*(J+K+3) ≤ n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ∀ i : Fin K,r (e (Fin.natAdd (J+1) i))=0)
    {l : ℝ} (hl : 0 < l) (γ z : ℂ) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power hk hscale) hρ hρ' hσ
    let A := D.freezeY r hj
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let W := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+gradientLiftWeight A.R A.e ξ)^M*(1+|‖ξ+r‖^2-p|)^N
    Integrable (fun ξ => W ξ*‖A.correctedMatrix l γ z ξ‖^k)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,W ξ*‖A.correctedMatrix l γ z ξ‖^k
      ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryCorrectedFrameMassConstant t M N k γ*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power hk hscale) hρ hρ' hσ
  have hG := actual_primary_translated_mask_matrix_power_mass (m := m) hn hK e he t M N hk
    hscale hdim hretain hρ hρ' hσ r hj hl γ z
  refine angularMass_translate r _ _ ?_ hG
  intro ξ
  dsimp only
  have hB : gradientLiftWeight (D.translateYMask r hj).R (D.translateYMask r hj).e (ξ + r) =
      gradientLiftWeight (D.freezeY r hj).R (D.freezeY r hj).e ξ :=
    congrArg Subtype.val (D.frozenY_B r hj hr ξ)
  rw [D.frozenY_correctedMatrix r hj hr, hB]

end HighDimPolya

end
end

/-! ## Complete momentum derivatives for the frozen y model

The cutoff is the translated primary cutoff. The product rule
retains its derivative, both profile derivatives and the projector
derivative. At cutoff zeros the matrix has derivative zero by
the squared-cutoff estimate. Exact curve transport returns the result
to the original fixed cutoff. No frozen z result is asserted.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

set_option maxHeartbeats 700000 in
lemma correctedMatrix_hasDerivAt_momentum_of_cutoff
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient d) (hb : D.b ξ≠0) (hbranch : (D.B ξ).val≠1)
    (hcut : DifferentiableAt ℝ (fun τ : ℝ => D.b (ξ+τ • v)) 0) :
    HasDerivAt (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v))
      (D.correctedMomentumMatrix l γ z ξ v) 0 := by
  have hb' := hcut.hasDerivAt
  have hq := D.correctedProfile_hasDerivAt_momentum hl γ hz hb v hbranch
  have hr := (hb'.ofReal_comp.pow 2).mul hq
  have hA := ((differentiable_gradientLiftProjector_line D.R D.e ξ v) 0).hasDerivAt
  have hh := hr.smul hA
  have hs : D.correctedRawMomentumSlope l γ z ξ v=
      (2*(D.b ξ:ℂ)*
        ((deriv (fun τ : ℝ => D.b (ξ+τ • v)) 0:ℝ):ℂ))*
          correctedProfile l (D.B ξ) γ (D.profile z ξ)+
        (D.b ξ:ℂ)^2*D.correctedProfileMomentumSlope l γ z ξ v := by
    dsimp only [correctedRawMomentumSlope]
    simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  rw [correctedMomentumMatrix,hs]
  simpa only [correctedMatrix,correctedExtension,primaryClip_eq hz,correctedRaw,
    zero_smul,add_zero,Pi.mul_apply,Pi.smul_apply,Pi.pow_apply,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,add_comm] using! hh

set_option maxHeartbeats 600000 in
lemma correctedMatrix_hasDerivAt_momentum_zero_of_cutoff
    (hR : D.R≠0) {l : ℝ} (hl : 0<l) (γ z : ℂ)
    (ξ v : Ambient d) (hb : D.b ξ=0)
    (hcut : DifferentiableAt ℝ (fun τ : ℝ => D.b (ξ+τ • v)) 0) :
    HasDerivAt (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v)) 0 0 := by
  let H := fun τ : ℝ => ((1+‖γ‖)*D.boundConstant)*
    liftedTrialSymbol D.E D.t D.R D.e D.r (ξ+τ • v)
  have hH : Continuous H := continuous_const.mul
    ((continuous_liftedTrialSymbol D.E D.t D.R D.e D.r).comp (by fun_prop))
  have hH0 (τ : ℝ) : 0≤H τ := by
    dsimp only [H,boundConstant]
    positivity [liftedTrialSymbol_pos D.E D.t D.R D.e D.r (ξ+τ • v)]
  exact hasDerivAt_zero_of_square_cutoff_bound
    (fun τ : ℝ => D.b (ξ+τ • v)) H
    (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v))
    hcut.hasDerivAt (by simpa only [zero_smul,add_zero] using hb)
    hH.continuousAt hH0
    (fun τ => D.correctedMatrix_norm_bound_square hR hl γ z (ξ+τ • v))

lemma correctedMatrix_hasDerivAt_momentum_full_of_cutoff
    (hR : D.R≠0) {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ}
    (hz : z∈primaryStrip m) (ξ v : Ambient d) (hbranch : (D.B ξ).val≠1)
    (hcut : DifferentiableAt ℝ (fun τ : ℝ => D.b (ξ+τ • v)) 0) :
    HasDerivAt (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v))
      (D.correctedMomentumMatrix l γ z ξ v) 0 := by
  by_cases hb : D.b ξ=0
  · rw [D.correctedMomentumMatrix_eq_zero hb l γ z v]
    exact D.correctedMatrix_hasDerivAt_momentum_zero_of_cutoff hR hl γ z ξ v hb hcut
  · exact D.correctedMatrix_hasDerivAt_momentum_of_cutoff hl γ hz ξ v hb hbranch hcut

/-- Exact transport of the whole matrix curve, before applying deriv. -/
lemma frozenY_correctedMatrix_curve (r : Ambient d) (hj : r D.j=0)
    (hr : ∀ i,r (D.e i)=0) (l : ℝ) (γ z : ℂ) (ξ v : Ambient d) :
    (fun τ : ℝ => (D.translateYMask r hj).correctedMatrix l γ z (ξ+r+τ • v))=
      (fun τ : ℝ => (D.freezeY r hj).correctedMatrix l γ z (ξ+τ • v)) := by
  funext τ
  rw [show ξ+r+τ • v=(ξ+τ • v)+r by abel]
  exact D.frozenY_correctedMatrix r hj hr l γ z (ξ+τ • v)

end PrimaryProfileData

set_option maxHeartbeats 700000 in
/-- Translated-mask product rule, including cutoff zeros.
The only excluded points are on the already proved null sphere. -/
theorem actual_primary_translated_mask_momentum_full {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient (n+((J+1)+K)))
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ≠1) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    let A := D.translateYMask r hj
    HasDerivAt (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v))
      (A.correctedMomentumMatrix l γ z ξ v) 0 := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
  let A := D.translateYMask r hj
  have hcut : DifferentiableAt ℝ (fun τ : ℝ => A.b (ξ+τ • v)) 0 := by
    have hh := (primaryAmbientMainWeight_curve_bound (m := m) e he hρ hσ (ξ-r) v).1
    convert! hh using 1
    funext τ
    change primaryAmbientMainWeight e he m ρ σ (ξ+τ • v-r)=
      primaryAmbientMainWeight e he m ρ σ (ξ-r+τ • v)
    congr 1
    abel
  exact A.correctedMatrix_hasDerivAt_momentum_full_of_cutoff
    (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)/2)).ne' hl γ hz ξ v hbranch hcut

theorem actual_primary_translated_mask_momentum_ae {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    let A := D.translateYMask r hj
    ∀ᵐ ξ ∂angularFrequencyMeasure (n+((J+1)+K)),
      HasDerivAt (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v))
        (A.correctedMomentumMatrix l γ z ξ v) 0 ∧
      deriv (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v)) 0=
        A.correctedMomentumMatrix l γ z ξ v := by
  dsimp only
  filter_upwards [primary_gradientLiftWeight_ae_ne_one hK e he] with ξ hξ
  have hh := actual_primary_translated_mask_momentum_full
    hK e he t hscale hρ hρ' hσ r hj hl γ hz ξ v hξ
  exact ⟨hh,hh.deriv⟩

set_option maxHeartbeats 700000 in
/-- The original mask is fixed. Its actual frozen matrix curve has a
derivative off the null branch sphere, by exact full-curve transport. -/
theorem actual_primary_frozenY_momentum_full {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ∀ i : Fin K,r (e (Fin.natAdd (J+1) i))=0)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient (n+((J+1)+K)))
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ≠1) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    HasDerivAt (fun τ : ℝ => (D.freezeY r hj).correctedMatrix l γ z (ξ+τ • v))
      ((D.translateYMask r hj).correctedMomentumMatrix l γ z (ξ+r) v) 0 := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
  have hb : gradientLiftWeight D.R D.e (ξ+r)≠1 := by
    rw [gradientLiftWeight_add_frozenY D.R D.e r hr]
    exact hbranch
  have hh := actual_primary_translated_mask_momentum_full
    hK e he t hscale hρ hρ' hσ r hj hl γ hz (ξ+r) v hb
  dsimp only at hh
  rw [D.frozenY_correctedMatrix_curve r hj hr l γ z ξ v] at hh
  exact hh

end HighDimPolya

end
end

/-! ## Complete derivative bounds for the translated primary mask

The mask derivative is evaluated at xi-r. Its derivative bound is
proved from the original smooth cutoff, independently of r.
The radial profile and the full projector are kept in the norm.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

set_option maxHeartbeats 750000 in
lemma profileMomentumSlope_norm_polynomial {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient d) (hv : ‖v‖≤1) (hb : D.b ξ≠0)
    (hparam : ‖D.parameterMomentumSlope ξ v‖≤2*(1+(D.B ξ).val)) :
    ‖D.profileMomentumSlope z ξ v‖≤D.boundConstant*
      (primaryMomentumProfileCoefficient D.t m*(1+(D.B ξ).val)*
        (1+|‖ξ+D.r‖^2-D.E|)+32*|⟪ξ+D.r,v⟫_ℝ|)*
          liftedTrialSymbol D.E D.t D.R D.e D.r ξ := by
  let s := actualPrimaryOffset D.E D.r ξ D.j D.σ z
  let c := |‖ξ+D.r‖^2-D.E|
  let B := (D.B ξ).val
  let P := primaryMomentumProfileCoefficient D.t m
  have hs : ‖s‖≤(4*(m:ℝ)+13)*(1+c) := D.offset_norm_polynomial hz hb
  have hoff := D.offsetMomentumSlope_norm hz ξ v hv
  have hB : 0<B := (D.B ξ).property
  have hc : 0≤c := abs_nonneg _
  have hL := (liftedParameterLipschitzConstant_pos D.t).le
  have hpol : (32*‖s‖+24*liftedParameterLipschitzConstant D.t)*
      ‖D.parameterMomentumSlope ξ v‖+16*‖D.offsetMomentumSlope z ξ v‖≤
      P*(1+B)*(1+c)+32*|⟪ξ+D.r,v⟫_ℝ| := by
    have hh := add_le_add (mul_le_mul
      (show 32*‖s‖+24*liftedParameterLipschitzConstant D.t≤
        32*((4*(m:ℝ)+13)*(1+c))+24*liftedParameterLipschitzConstant D.t by
          linarith only [hs]) hparam (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hoff (by norm_num : (0:ℝ)≤16))
    apply hh.trans
    dsimp only [P,primaryMomentumProfileCoefficient]
    nlinarith only [hB,hc,hL,mul_nonneg hB.le hc,
      mul_nonneg hL hc,mul_nonneg hL (mul_nonneg hB.le hc)]
  have hq := D.profile_real_offset_bound hz hb
  have hh := (D.profileMomentumSlope_norm hz hb v).trans
    (mul_le_mul_of_nonneg_right hpol (liftedProfile_pos D.t (D.B ξ) s.re).le)
  apply hh.trans
  have hp : 0≤P*(1+B)*(1+c)+32*|⟪ξ+D.r,v⟫_ℝ| := by
    dsimp only [P]
    positivity [primaryMomentumProfileCoefficient_nonneg D.t m]
  convert mul_le_mul_of_nonneg_left hq hp using 1;
    dsimp only [s,c,B,P]; ring

set_option maxHeartbeats 900000 in
lemma correctedMomentumMatrix_norm_polynomial (hR : D.R≠0)
    (J : ℕ) {ρ l : ℝ} (hρ : 0<ρ) (hl : 0<l) (γ : ℂ)
    {z : ℂ} (hz : z∈primaryStrip m) (ξ v : Ambient d) (hv : ‖v‖≤1)
    (hparam : ‖D.parameterMomentumSlope ξ v‖≤2*(1+(D.B ξ).val))
    (hcut : ‖deriv (fun τ : ℝ => D.b (ξ+τ • v)) 0‖≤primaryPathDerivativeBound J m ρ)
    (hPi : ‖deriv (fun τ : ℝ => gradientLiftProjector D.R D.e (ξ+τ • v)) 0‖≤3) :
    ‖D.correctedMomentumMatrix l γ z ξ v‖≤D.boundConstant*
      (primaryMomentumMatrixCoefficient J m ρ D.t l γ*(1+(D.B ξ).val)*
        (1+|‖ξ+D.r‖^2-D.E|)+
          32*primaryMomentumCorrectionCoefficient l γ*|⟪ξ+D.r,v⟫_ℝ|)*
            liftedTrialSymbol D.E D.t D.R D.e D.r ξ := by
  let a := primaryMomentumCorrectionCoefficient l γ
  let P := primaryMomentumProfileCoefficient D.t m
  let L := primaryPathDerivativeBound J m ρ
  let C := D.boundConstant
  let T := (1+(D.B ξ).val)*(1+|‖ξ+D.r‖^2-D.E|)
  let q := liftedTrialSymbol D.E D.t D.R D.e D.r ξ
  have ha : 0≤a := primaryMomentumCorrectionCoefficient_nonneg hl γ
  have hL : 0≤L := primaryPathDerivativeBound_nonneg J m hρ
  have hC : 0≤C := by dsimp only [C,boundConstant]; positivity
  have hq : 0≤q := (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have hT : 1≤T := by
    dsimp only [T]
    nlinarith only [(D.B ξ).property,abs_nonneg (‖ξ+D.r‖^2-D.E),
      mul_nonneg (D.B ξ).property.le (abs_nonneg (‖ξ+D.r‖^2-D.E))]
  by_cases hb : D.b ξ=0
  · rw [D.correctedMomentumMatrix_eq_zero hb l γ z v,norm_zero]
    exact mul_nonneg (mul_nonneg hC (add_nonneg
      (mul_nonneg (mul_nonneg (primaryMomentumMatrixCoefficient_nonneg J m hρ D.t hl γ)
        (by linarith [(D.B ξ).property])) (by positivity))
      (mul_nonneg (mul_nonneg (by norm_num) ha) (abs_nonneg _)))) hq
  have hparam' : ‖D.parameterMomentumSlope ξ v‖≤2*T := hparam.trans (by
    have hB : 0<1+(D.B ξ).val := by linarith [(D.B ξ).property]
    dsimp only [T]
    nlinarith only [hB,abs_nonneg (‖ξ+D.r‖^2-D.E)])
  have hqnorm : ‖D.profile z ξ‖≤C*q := by
    simpa only [C,q,primaryClip_eq hz] using D.profile_clip_norm_bound hb z
  have hqp := D.profileMomentumSlope_norm_polynomial hz ξ v hv hb hparam
  have hQ : ‖correctedProfile l (D.B ξ) γ (D.profile z ξ)‖≤(1+‖γ‖)*C*q :=
    ((correctedProfile_norm_le hl (D.B ξ) γ (D.profile_re_pos hb hz.1.le hz.2.le).le).trans
      (mul_le_mul_of_nonneg_left hqnorm (by positivity))).trans_eq (by ring)
  have hQ' : ‖D.correctedProfileMomentumSlope l γ z ξ v‖≤
      C*((a*P+2*‖γ‖)*T+32*a*|⟪ξ+D.r,v⟫_ℝ|)*q := by
    have hh := correctedProfileCurveSlope_norm hl (D.B ξ)
      (D.parameterMomentumSlope ξ v)
      γ (D.profile z ξ) (D.profileMomentumSlope z ξ v) (D.profile_re_pos hb hz.1.le hz.2.le).le
    apply hh.trans
    have hp := add_le_add (mul_le_mul_of_nonneg_left hqp ha)
      (mul_le_mul (mul_le_mul_of_nonneg_left hparam' (norm_nonneg γ))
        hqnorm (norm_nonneg _) (by positivity : 0≤‖γ‖*(2*T)))
    convert hp using 1 <;>
      dsimp only [a,primaryMomentumCorrectionCoefficient,P,C,T,q,
        correctedProfileMomentumSlope]; ring
  apply (D.correctedMomentumMatrix_norm_product_bound hR l γ z ξ v hL hcut hPi).trans
  have hh := add_le_add hQ' (mul_le_mul_of_nonneg_left hQ (by positivity : 0≤2*L+3))
  have hmore : (2*L+3)*((1+‖γ‖)*C*q)≤(2*L+3)*((1+‖γ‖)*C*q)*T := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hT
      (show 0≤(2*L+3)*((1+‖γ‖)*C*q) by positivity)
  convert hh.trans (add_le_add (le_refl _) hmore) using 1;
    dsimp only [primaryMomentumMatrixCoefficient,a,P,L,C,T,q]; ring

end PrimaryProfileData

/-- Translation of the cutoff leaves the lifted parameter and its slope fixed. -/
lemma PrimaryProfileData.translateYMask_parameter {d K m : ℕ}
    (D : PrimaryProfileData d K m) (r : Ambient d) (hj : r D.j = 0)
    (ξ v : Ambient d) :
    (D.translateYMask r hj).parameterMomentumSlope ξ v = D.parameterMomentumSlope ξ v ∧
    (D.translateYMask r hj).B ξ = D.B ξ :=
  ⟨rfl, rfl⟩

set_option maxHeartbeats 900000 in
/-- Every input to the generic product bound is discharged for the
actual translated mask, for all original momenta and arbitrary r. -/
theorem actual_primary_translated_mask_momentum_norm {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    let A := D.translateYMask r hj
    ‖A.correctedMomentumMatrix l γ z ξ v‖≤A.boundConstant*
      (primaryMomentumMatrixCoefficient J m ρ t l γ*(1+(A.B ξ).val)*
        (1+|‖ξ‖^2-A.E|)+
          32*primaryMomentumCorrectionCoefficient l γ*|⟪ξ,v⟫_ℝ|)*
            liftedTrialSymbol A.E A.t A.R A.e 0 ξ := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
  let A := D.translateYMask r hj
  have hparam : ‖A.parameterMomentumSlope ξ v‖≤2*(1+(A.B ξ).val) := by
    obtain ⟨hslope, hB⟩ := D.translateYMask_parameter r hj ξ v
    rw [hslope, hB, actual_primary_parameterMomentumSlope_eq hK e he t hscale hρ hρ' hσ]
    exact primary_parameter_direction_norm hK e he ξ v hv
  have hcurve : (fun τ : ℝ => A.b (ξ+τ • v))=
      (fun τ : ℝ => D.b (ξ-r+τ • v)) := by
    funext τ
    change D.b (ξ+τ • v-r)=D.b (ξ-r+τ • v)
    congr 1
    abel
  have hcut : ‖deriv (fun τ : ℝ => A.b (ξ+τ • v)) 0‖≤primaryPathDerivativeBound J m ρ := by
    rw [hcurve]
    exact (primaryAmbientMainWeight_curve_bound (m := m) e he hρ hσ (ξ-r) v).2.2.trans
      (by simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hv (primaryPathDerivativeBound_nonneg J m hρ)))
  have hPi : ‖deriv (fun τ : ℝ => gradientLiftProjector A.R A.e (ξ+τ • v)) 0‖≤3 := by
    have hs := gradientLiftProjector_derivative_sq_source hK A.e A.he ξ v
    have hv2 : ‖v‖^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 2
    have hK1 : (1:ℝ)≤K := by exact_mod_cast hK
    have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
    have hs8 : ‖deriv (fun τ : ℝ =>
        gradientLiftProjector A.R A.e (ξ+τ • v)) 0‖^2≤8 :=
      hs.trans ((div_le_iff₀ hK0).mpr (by nlinarith only [hv2,hK1]))
    nlinarith only [hs8,norm_nonneg
      (deriv (fun τ : ℝ => gradientLiftProjector A.R A.e (ξ+τ • v)) 0)]
  have hh := A.correctedMomentumMatrix_norm_polynomial
    (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)/2)).ne'
    J hρ hl γ hz ξ v hv hparam hcut hPi
  rw [show A.r = 0 from rfl, add_zero] at hh
  exact hh

end HighDimPolya

end
end

/-! ## Second derivative mass for frozen y translations

The shifted support is proved from the cutoff. The second
directional moment is controlled by the proved full fourth moment.
All constants are independent of the frozen translation. The bounded
band-shift condition below is an internal geometric condition, not an
additional hypothesis on the final Dirichlet theorem.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000 in
theorem actual_primary_translated_mask_momentum_second_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    let A := D.translateYMask r hj
    let W := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(A.B ξ).val)^M*(1+|‖ξ‖^2-A.E|)^N
    Integrable (fun ξ => W ξ*‖A.correctedMomentumMatrix l γ z ξ v‖^2)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,W ξ*‖A.correctedMomentumMatrix l γ z ξ v‖^2
      ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryMomentumSecondMassConstant J m ρ t l γ M N*
        Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  let A := D.translateYMask r hj
  let Q := primarySupportFrame e he
  let W := fun ξ : Ambient (n+((J+1)+K)) => (1+(A.B ξ).val)^M*(1+|‖ξ‖^2-A.E|)^N
  let q := liftedTrialSymbol A.E A.t A.R A.e 0
  let S := primaryBandBox J m σ (Q r).1.2
  let F := fun ξ => W ξ*‖A.correctedMomentumMatrix l γ z ξ v‖^2
  let H₁ := fun ξ : Ambient (n+((J+1)+K)) =>
    if (Q ξ).1.2∈S then
      (1+(A.B ξ).val)^(M+2)*(1+|‖ξ‖^2-A.E|)^(N+2)*q ξ^2 else 0
  let H₂ := fun ξ : Ambient (n+((J+1)+K)) =>
    if (Q ξ).1.2∈S then W ξ*q ξ^2 else 0
  let Z := fun ξ : Ambient (n+((J+1)+K)) =>
    if (Q ξ).1.2∈S then W ξ*q ξ^2*⟪ξ,v⟫_ℝ^4 else 0
  let a := primaryMomentumMatrixCoefficient J m ρ t l γ
  let b := 32*primaryMomentumCorrectionCoefficient l γ
  let C := A.boundConstant
  let G := fun ξ => 2*C^2*(a^2*H₁ ξ+b^2*(H₂ ξ+Z ξ))
  let w := radialWeylDensity (n+((J+1)+K))
  let Δ := Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)
  have hsupport (ξ : Ambient (n+((J+1)+K))) (hb : A.b ξ≠0) : (Q ξ).1.2∈S := by
    have hs := primaryAmbientMainWeight_support e he hρ hρ' hσ hb
    have heq : (Q ξ).1.2=(Q (ξ-r)).1.2+(Q r).1.2 := by
      conv_lhs => rw [show ξ=(ξ-r)+r by abel]
      simp only [Q,map_add,Prod.fst_add,Prod.snd_add]
    rw [heq]
    exact (mem_primaryBandBox_add σ _ _).mpr hs
  have hband : |(Q r).1.2 (Fin.last J)|≤1/1000 := by
    simp only [Q,primarySupportFrame_band_coordinate,hj,abs_zero]
    norm_num
  have hW0 (ξ : Ambient (n+((J+1)+K))) : 0≤W ξ := by
    dsimp only [W]
    positivity [(A.B ξ).property]
  have hq0 (ξ : Ambient (n+((J+1)+K))) : 0≤q ξ := (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have hS : MeasurableSet S := measurableSet_euclideanBox _ _
  have hratio : 0<profileRatio t := profileRatio_pos t
  have hscale₁ : 8*(((M+2:ℕ):ℝ)+4*(2:ℝ)/profileRatio t)≤K := by
    push_cast at hscale ⊢
    have hh := div_le_div_of_nonneg_right (by norm_num : (8:ℝ)≤16) hratio.le
    norm_num at ⊢
    linarith only [hscale,hh]
  have hscale₂ : 8*((M:ℝ)+4*(2:ℝ)/profileRatio t)≤K := by
    push_cast at hscale₁
    linarith only [hscale₁]
  have hH₁i : Integrable H₁ (angularFrequencyMeasure (n+((J+1)+K))) :=
    primary_frame_profile_indicator_integrable hK e he A.E t (M+2) (N+2)
      (by norm_num : 1≤2) hscale₁ hS
  have hH₂i : Integrable H₂ (angularFrequencyMeasure (n+((J+1)+K))) :=
    primary_frame_profile_indicator_integrable hK e he A.E t M N
      (by norm_num : 1≤2) hscale₂ hS
  have hZmass := primary_frame_band_actual_full_fourth_mass (m := m) hn hK e he t M N
    (by norm_num : 1≤2) hscale₁ hdim hretain hσ (Q r).1.2 hband hrnorm v
  have hZi : Integrable Z (angularFrequencyMeasure (n+((J+1)+K))) := hZmass.1
  have hGi : Integrable G (angularFrequencyMeasure (n+((J+1)+K))) :=
    ((hH₁i.const_mul (a^2)).add ((hH₂i.add hZi).const_mul (b^2))).const_mul (2*C^2)
  have hFG (ξ : Ambient (n+((J+1)+K))) : F ξ≤G ξ := by
    by_cases hcut : A.b ξ=0
    · have hzero := A.correctedMomentumMatrix_eq_zero hcut l γ z v
      dsimp only [F]
      rw [hzero,norm_zero,zero_pow (by norm_num : 2≠0),mul_zero]
      dsimp only [G,H₁,H₂,Z,W]
      split <;> positivity [(A.B ξ).property,hq0 ξ]
    · have hs := hsupport ξ hcut
      have hnrm := actual_primary_translated_mask_momentum_norm hK e he t
        (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ r hj hl γ hz ξ v hv
      dsimp only at hnrm
      change ‖A.correctedMomentumMatrix l γ z ξ v‖≤
        C*(a*(1+(A.B ξ).val)*(1+|‖ξ‖^2-A.E|)+b*|⟪ξ,v⟫_ℝ|)*q ξ at hnrm
      let X := a*(1+(A.B ξ).val)*(1+|‖ξ‖^2-A.E|)
      let Y := b*|⟪ξ,v⟫_ℝ|
      have hp := pow_le_pow_left₀ (norm_nonneg _) hnrm 2
      have hsum : (X+Y)^2≤2*(X^2+Y^2) := by nlinarith only [sq_nonneg (X-Y)]
      have hm := mul_le_mul_of_nonneg_left hsum (show 0≤C^2*q ξ^2 by positivity)
      have hraw₀ : ‖A.correctedMomentumMatrix l γ z ξ v‖^2≤
          2*C^2*(a^2*((1+(A.B ξ).val)^2*(1+|‖ξ‖^2-A.E|)^2*q ξ^2)+
            b^2*(q ξ^2*⟪ξ,v⟫_ℝ^2)) := by
        apply hp.trans
        convert hm using 1 <;> dsimp only [X,Y] <;> simp only [mul_pow,sq_abs] <;> ring
      have hd : ⟪ξ,v⟫_ℝ^2≤1+⟪ξ,v⟫_ℝ^4 := by
        nlinarith only [sq_nonneg (⟪ξ,v⟫_ℝ^2-1)]
      have hraw : ‖A.correctedMomentumMatrix l γ z ξ v‖^2≤
          2*C^2*(a^2*((1+(A.B ξ).val)^2*(1+|‖ξ‖^2-A.E|)^2*q ξ^2)+
            b^2*(q ξ^2+q ξ^2*⟪ξ,v⟫_ℝ^4)) := by
        apply hraw₀.trans
        have hh := mul_le_mul_of_nonneg_left hd (show 0≤b^2*q ξ^2 by positivity)
        have hh' := mul_le_mul_of_nonneg_left (add_le_add
          (le_refl (a^2*((1+(A.B ξ).val)^2*(1+|‖ξ‖^2-A.E|)^2*q ξ^2))) hh)
            (show 0≤2*C^2 by positivity)
        convert hh' using 1 <;> ring
      have hh := mul_le_mul_of_nonneg_left hraw (hW0 ξ)
      dsimp only [F,G,H₁,H₂,Z]
      rw [ite_eq_left hs,ite_eq_left hs,ite_eq_left hs]
      convert hh using 1; dsimp only [W]; rw [pow_add,pow_add]; ring
  have hWc : Continuous W := ((continuous_const.add
    (continuous_gradientLiftWeight A.R A.e)).pow M).mul
      ((continuous_const.add (by fun_prop : Continuous
        (fun ξ : Ambient (n+((J+1)+K)) => |‖ξ‖^2-A.E|))).pow N)
  have hbc : Continuous A.b := (contDiff_primaryAmbientMainWeight e he m ρ σ (s := 1)).continuous.comp
    (continuous_id.sub continuous_const)
  have hFm : Measurable F := hWc.measurable.mul
    ((A.measurable_correctedMomentumMatrix hbc l γ z v).norm.pow_const 2)
  have hFi : Integrable F (angularFrequencyMeasure (n+((J+1)+K))) :=
    hGi.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (mul_nonneg (hW0 ξ) (by positivity))]
      exact hFG ξ)
  have hcmp := integral_mono hFi hGi hFG
  dsimp only [G] at hcmp
  have hsum₁ := integral_add (hH₁i.const_mul (a^2)) ((hH₂i.add hZi).const_mul (b^2))
  have hsum₂ := integral_add hH₂i hZi
  simp only [Pi.add_apply] at hsum₁ hsum₂
  rw [integral_const_mul,hsum₁,integral_const_mul,integral_const_mul,hsum₂] at hcmp
  have hH₁mass := primary_frame_band_profile_mass (m := m) hn hK e he t (M+2) (N+2)
    (by norm_num : 1≤2) hscale₁ hdim hretain hσ (Q r).1.2 hband
  have hH₂mass := primary_frame_band_profile_mass (m := m) hn hK e he t M N
    (by norm_num : 1≤2) hscale₂ hdim hretain hσ (Q r).1.2 hband
  have hfast : Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2)≤Δ := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hw : 0≤w := (radialWeylDensity_pos (by omega)).le
  have hH₁fin : (∫ ξ,H₁ ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      w*primaryPowerMassConstant t (M+2) (N+2) 2*Δ := hH₁mass.trans
    (mul_le_mul_of_nonneg_left hfast (mul_nonneg hw (primaryPowerMassConstant_nonneg _ _ _ _)))
  have hH₂fin : (∫ ξ,H₂ ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      w*primaryPowerMassConstant t M N 2*Δ := hH₂mass.trans
    (mul_le_mul_of_nonneg_left hfast (mul_nonneg hw (primaryPowerMassConstant_nonneg _ _ _ _)))
  have hZfin : (∫ ξ,Z ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      w*primaryFullDirectionalMassConstant t M N 2*Δ := by
    apply hZmass.2.trans
    have hv4 : ‖v‖^4≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 4
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv4 hw) (primaryFullDirectionalMassConstant_nonneg t M N 2))
        (Real.exp_pos (-(J:ℝ)/8-(m:ℝ)^2/4)).le
    simpa only [mul_one] using hh
  refine ⟨hFi,hcmp.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hH₁fin (by positivity : 0≤a^2))
    (mul_le_mul_of_nonneg_left (add_le_add hH₂fin hZfin) (by positivity : 0≤b^2)))
      (by positivity : 0≤2*C^2)).trans_eq ?_)⟩
  dsimp only [w,Δ,a,b,C,A,D,primaryMomentumSecondMassConstant,
    PrimaryProfileData.boundConstant,PrimaryProfileData.translateYMask,actualPrimaryProfileData]
  ring

set_option maxHeartbeats 750000 in
/-- Differentiability precedes the use of deriv. The coefficient
is independent of n,J,K,m,z,v and the frozen translation. -/
theorem actual_primary_translated_mask_derivative_uniform_second_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    let A := D.translateYMask r hj
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(A.B ξ).val)^M*(1+|‖ξ‖^2-A.E|)^N*
        ‖deriv (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v)) 0‖^2
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryMomentumUniformSecondMassConstant ρ t l γ M N*
        Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  let A := D.translateYMask r hj
  have hh := actual_primary_translated_mask_momentum_second_mass hn hK e he t M N hscale
    hdim hretain hρ hρ' hσ r hj hrnorm hl γ hz v hv
  dsimp only at hh
  have heq : (fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(A.B ξ).val)^M*(1+|‖ξ‖^2-A.E|)^N*
        ‖deriv (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v)) 0‖^2) =ᵐ[
          angularFrequencyMeasure (n+((J+1)+K))]
      (fun ξ => (1+(A.B ξ).val)^M*(1+|‖ξ‖^2-A.E|)^N*
        ‖A.correctedMomentumMatrix l γ z ξ v‖^2) := by
    filter_upwards [actual_primary_translated_mask_momentum_ae hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ r hj hl γ hz v] with ξ hξ
    rw [hξ.2]
  refine ⟨hh.1.congr heq.symm,(integral_congr_ae heq).trans_le (hh.2.trans ?_)⟩
  have hdec := mul_le_mul_of_nonneg_left
    (primaryMomentumSecondMassConstant_decay J m hρ t hl γ M N)
    (radialWeylDensity_pos (by omega : 0<n+((J+1)+K))).le
  convert hdec using 1 <;> ring

set_option maxHeartbeats 900000 in
/-- Back in the original fixed-mask frozen model, with exact Fourier
translation of the complete derivative curve and radial weight. -/
theorem actual_primary_frozenY_derivative_uniform_second_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ∀ i : Fin K,r (e (Fin.natAdd (J+1) i))=0)
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    let A := D.freezeY r hj
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(A.B ξ).val)^M*(1+|‖ξ+r‖^2-A.E|)^N*
        ‖deriv (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v)) 0‖^2
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryMomentumUniformSecondMassConstant ρ t l γ M N*
        Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  have hG := actual_primary_translated_mask_derivative_uniform_second_mass (m := m)
    hn hK e he t M N hscale hdim hretain hρ hρ' hσ r hj hrnorm hl γ hz v hv
  dsimp only at hG
  refine angularMass_translate r _ _ ?_ hG
  intro ξ
  rw [D.frozenY_B r hj hr, D.frozenY_correctedMatrix_curve r hj hr l γ z ξ v]
  rfl

end HighDimPolya

end
end

/-! ## Fourth derivative mass for the frozen y primary matrix

The complete matrix product derivative and the shifted support
are used. The uniform fourth directional moment is consumed with its
actual band-shift geometry. Exact curve transport keeps the original
mask fixed in the final frozen y statement.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000 in
theorem actual_primary_translated_mask_momentum_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    let A := D.translateYMask r hj
    let W := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(A.B ξ).val)^M*(1+|‖ξ‖^2-A.E|)^N
    Integrable (fun ξ => W ξ*‖A.correctedMomentumMatrix l γ z ξ v‖^4)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,W ξ*‖A.correctedMomentumMatrix l γ z ξ v‖^4
      ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryMomentumFourthMassConstant J m ρ t l γ M N*
        Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  let A := D.translateYMask r hj
  let Q := primarySupportFrame e he
  let W := fun ξ : Ambient (n+((J+1)+K)) => (1+(A.B ξ).val)^M*(1+|‖ξ‖^2-A.E|)^N
  let q := liftedTrialSymbol A.E A.t A.R A.e 0
  let S := primaryBandBox J m σ (Q r).1.2
  let F := fun ξ => W ξ*‖A.correctedMomentumMatrix l γ z ξ v‖^4
  let H := fun ξ : Ambient (n+((J+1)+K)) =>
    if (Q ξ).1.2∈S then
      (1+(A.B ξ).val)^(M+4)*(1+|‖ξ‖^2-A.E|)^(N+4)*q ξ^4 else 0
  let Z := fun ξ : Ambient (n+((J+1)+K)) =>
    if (Q ξ).1.2∈S then W ξ*q ξ^4*⟪ξ,v⟫_ℝ^4 else 0
  let a := primaryMomentumMatrixCoefficient J m ρ t l γ
  let b := 32*primaryMomentumCorrectionCoefficient l γ
  let C := A.boundConstant
  let G := fun ξ => 8*C^4*(a^4*H ξ+b^4*Z ξ)
  let w := radialWeylDensity (n+((J+1)+K))
  let Δ := Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)
  have hsupport (ξ : Ambient (n+((J+1)+K))) (hb : A.b ξ≠0) : (Q ξ).1.2∈S := by
    have hs := primaryAmbientMainWeight_support e he hρ hρ' hσ hb
    have heq : (Q ξ).1.2=(Q (ξ-r)).1.2+(Q r).1.2 := by
      conv_lhs => rw [show ξ=(ξ-r)+r by abel]
      simp only [Q,map_add,Prod.fst_add,Prod.snd_add]
    rw [heq]
    exact (mem_primaryBandBox_add σ _ _).mpr hs
  have hband : |(Q r).1.2 (Fin.last J)|≤1/1000 := by
    simp only [Q,primarySupportFrame_band_coordinate,hj,abs_zero]
    norm_num
  have hW0 (ξ : Ambient (n+((J+1)+K))) : 0≤W ξ := by
    dsimp only [W]
    positivity [(A.B ξ).property]
  have hq0 (ξ : Ambient (n+((J+1)+K))) : 0≤q ξ := (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have hS : MeasurableSet S := measurableSet_euclideanBox _ _
  have hscaleH : 8*(((M+4:ℕ):ℝ)+4*(4:ℝ)/profileRatio t)≤K := by
    simpa only [show (4:ℝ)*4=16 by norm_num] using hscale
  have hscaleZ : 8*(((M+2:ℕ):ℝ)+4*(4:ℝ)/profileRatio t)≤K := by
    push_cast at hscale ⊢
    linarith only [hscale]
  have hHi : Integrable H (angularFrequencyMeasure (n+((J+1)+K))) :=
    primary_frame_profile_indicator_integrable hK e he A.E t (M+4) (N+4)
      (by norm_num : 1≤4) hscaleH hS
  have hZmass := primary_frame_band_actual_full_fourth_mass (m := m) hn hK e he t M N
    (by norm_num : 1≤4) hscaleZ hdim hretain hσ (Q r).1.2 hband hrnorm v
  have hZi : Integrable Z (angularFrequencyMeasure (n+((J+1)+K))) := hZmass.1
  have hGi : Integrable G (angularFrequencyMeasure (n+((J+1)+K))) :=
    ((hHi.const_mul (a^4)).add (hZi.const_mul (b^4))).const_mul (8*C^4)
  have hFG (ξ : Ambient (n+((J+1)+K))) : F ξ≤G ξ := by
    by_cases hcut : A.b ξ=0
    · have hzero := A.correctedMomentumMatrix_eq_zero hcut l γ z v
      dsimp only [F]
      rw [hzero,norm_zero,zero_pow (by norm_num : 4≠0),mul_zero]
      dsimp only [G,H,Z,W]
      split <;> positivity [(A.B ξ).property,hq0 ξ]
    · have hs := hsupport ξ hcut
      have hnrm := actual_primary_translated_mask_momentum_norm hK e he t
        (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ r hj hl γ hz ξ v hv
      dsimp only at hnrm
      change ‖A.correctedMomentumMatrix l γ z ξ v‖≤
        C*(a*(1+(A.B ξ).val)*(1+|‖ξ‖^2-A.E|)+b*|⟪ξ,v⟫_ℝ|)*q ξ at hnrm
      let X := a*(1+(A.B ξ).val)*(1+|‖ξ‖^2-A.E|)
      let Y := b*|⟪ξ,v⟫_ℝ|
      have hp := pow_le_pow_left₀ (norm_nonneg _) hnrm 4
      have hm := mul_le_mul_of_nonneg_left (real_add_fourth_le X Y)
        (show 0≤C^4*q ξ^4 by positivity)
      have hraw : ‖A.correctedMomentumMatrix l γ z ξ v‖^4≤
          8*C^4*(a^4*((1+(A.B ξ).val)^4*(1+|‖ξ‖^2-A.E|)^4*q ξ^4)+
            b^4*(q ξ^4*⟪ξ,v⟫_ℝ^4)) := by
        apply hp.trans
        have habs : |⟪ξ,v⟫_ℝ|^4=⟪ξ,v⟫_ℝ^4 := by
          rw [← abs_pow,abs_of_nonneg (by positivity : 0≤⟪ξ,v⟫_ℝ^4)]
        convert hm using 1 <;> dsimp only [X,Y] <;> simp only [mul_pow,habs] <;> ring
      have hh := mul_le_mul_of_nonneg_left hraw (hW0 ξ)
      dsimp only [F,G,H,Z]
      rw [ite_eq_left hs,ite_eq_left hs]
      convert hh using 1; dsimp only [W]; rw [pow_add,pow_add]; ring
  have hWc : Continuous W := ((continuous_const.add
    (continuous_gradientLiftWeight A.R A.e)).pow M).mul
      ((continuous_const.add (by fun_prop : Continuous
        (fun ξ : Ambient (n+((J+1)+K)) => |‖ξ‖^2-A.E|))).pow N)
  have hbc : Continuous A.b := (contDiff_primaryAmbientMainWeight e he m ρ σ (s := 1)).continuous.comp
    (continuous_id.sub continuous_const)
  have hFm : Measurable F := hWc.measurable.mul
    ((A.measurable_correctedMomentumMatrix hbc l γ z v).norm.pow_const 4)
  have hFi : Integrable F (angularFrequencyMeasure (n+((J+1)+K))) :=
    hGi.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (mul_nonneg (hW0 ξ) (by positivity))]
      exact hFG ξ)
  have hcmp := integral_mono hFi hGi hFG
  dsimp only [G] at hcmp
  rw [integral_const_mul,integral_add (hHi.const_mul (a^4)) (hZi.const_mul (b^4)),
    integral_const_mul,integral_const_mul] at hcmp
  have hHmass := primary_frame_band_profile_mass (m := m) hn hK e he t (M+4) (N+4)
    (by norm_num : 1≤4) hscaleH hdim hretain hσ (Q r).1.2 hband
  have hfast : Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2)≤Δ := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hHfin : (∫ ξ,H ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      w*primaryPowerMassConstant t (M+4) (N+4) 4*Δ := hHmass.trans
    (mul_le_mul_of_nonneg_left hfast (mul_nonneg
      (radialWeylDensity_pos (by omega)).le (primaryPowerMassConstant_nonneg _ _ _ _)))
  have hZfin : (∫ ξ,Z ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      w*primaryFullDirectionalMassConstant t M N 4*Δ := by
    apply hZmass.2.trans
    have hv4 : ‖v‖^4≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 4
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv4
        (radialWeylDensity_pos (by omega : 0<n+((J+1)+K))).le)
      (primaryFullDirectionalMassConstant_nonneg t M N 4))
        (Real.exp_pos (-(J:ℝ)/8-(m:ℝ)^2/4)).le
    simpa only [mul_one] using hh
  refine ⟨hFi,hcmp.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hHfin (by positivity : 0≤a^4))
    (mul_le_mul_of_nonneg_left hZfin (by positivity : 0≤b^4)))
      (by positivity : 0≤8*C^4)).trans_eq ?_)⟩
  dsimp only [w,Δ,a,b,C,A,D,primaryMomentumFourthMassConstant,
    PrimaryProfileData.boundConstant,PrimaryProfileData.translateYMask,actualPrimaryProfileData]
  ring

set_option maxHeartbeats 750000 in
theorem actual_primary_translated_mask_derivative_uniform_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    let A := D.translateYMask r hj
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(A.B ξ).val)^M*(1+|‖ξ‖^2-A.E|)^N*
        ‖deriv (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v)) 0‖^4
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryMomentumUniformFourthMassConstant ρ t l γ M N*
        Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  let A := D.translateYMask r hj
  have hh := actual_primary_translated_mask_momentum_fourth_mass hn hK e he t M N hscale
    hdim hretain hρ hρ' hσ r hj hrnorm hl γ hz v hv
  dsimp only at hh
  have heq : (fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(A.B ξ).val)^M*(1+|‖ξ‖^2-A.E|)^N*
        ‖deriv (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v)) 0‖^4) =ᵐ[
          angularFrequencyMeasure (n+((J+1)+K))]
      (fun ξ => (1+(A.B ξ).val)^M*(1+|‖ξ‖^2-A.E|)^N*
        ‖A.correctedMomentumMatrix l γ z ξ v‖^4) := by
    filter_upwards [actual_primary_translated_mask_momentum_ae hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ r hj hl γ hz v] with ξ hξ
    rw [hξ.2]
  refine ⟨hh.1.congr heq.symm,(integral_congr_ae heq).trans_le (hh.2.trans ?_)⟩
  have hdec := mul_le_mul_of_nonneg_left
    (primaryMomentumFourthMassConstant_decay J m hρ t hl γ M N)
    (radialWeylDensity_pos (by omega : 0<n+((J+1)+K))).le
  convert hdec using 1 <;> ring

set_option maxHeartbeats 900000 in
theorem actual_primary_frozenY_derivative_uniform_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ∀ i : Fin K,r (e (Fin.natAdd (J+1) i))=0)
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    let A := D.freezeY r hj
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(A.B ξ).val)^M*(1+|‖ξ+r‖^2-A.E|)^N*
        ‖deriv (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v)) 0‖^4
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryMomentumUniformFourthMassConstant ρ t l γ M N*
        Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  have hG := actual_primary_translated_mask_derivative_uniform_fourth_mass (m := m)
    hn hK e he t M N hscale hdim hretain hρ hρ' hσ r hj hrnorm hl γ hz v hv
  dsimp only at hG
  refine angularMass_translate r _ _ ?_ hG
  intro ξ
  rw [D.frozenY_B r hj hr, D.frozenY_correctedMatrix_curve r hj hr l γ z ξ v]
  rfl

end HighDimPolya

end
end

/-! ## Source widths discharge the frozen y band geometry

The summable widths 10^-3 (1+i)^-2 are indexed from zero here.
The same bound, or the smaller one-based source widths, gives a
band-shift norm at most 1/500 uniformly in the number of coordinates.
The final paired mass statement has no separate band-norm premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

def primaryFrozenYWidth (i : ℕ) : ℝ := 1/1000/(1+(i:ℝ))^2

lemma primaryFrozenYWidth_sum_range (n : ℕ) :
    (∑ i ∈ Finset.range n,primaryFrozenYWidth i)≤1/500-1/(500*((n:ℝ)+1)) := by
  induction n with
  | zero => norm_num [primaryFrozenYWidth]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn1 : (0:ℝ)<(n:ℝ)+1 := by positivity
    have hn2 : (0:ℝ)<(n:ℝ)+2 := by positivity
    have hstep : primaryFrozenYWidth n≤
        1/(500*((n:ℝ)+1))-1/(500*((n:ℝ)+2)) := by
      dsimp only [primaryFrozenYWidth]
      field_simp
      nlinarith only [Nat.cast_nonneg (α := ℝ) n]
    push_cast
    rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    linarith only [ih,hstep]

lemma primaryFrozenYWidth_sum (n : ℕ) :
    (∑ i : Fin n,primaryFrozenYWidth i.val)≤1/500 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact (primaryFrozenYWidth_sum_range n).trans (sub_le_self _ (by positivity))

lemma euclidean_norm_le_coordinate_abs_sum {n : ℕ} (r : Ambient n) :
    ‖r‖≤∑ i : Fin n,|r i| := by
  have hh := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i : Fin n => |r i|) (fun _ _ => abs_nonneg _)
  simp only [sq_abs,← EuclideanSpace.real_norm_sq_eq] at hh
  nlinarith only [hh,norm_nonneg r,show 0≤∑ i : Fin n,|r i| by positivity]

lemma primary_frozenY_band_norm_of_widths {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (r : Ambient (n+((J+1)+K)))
    (hwidth : ∀ i : Fin (J+1),|r (e (Fin.castAdd K i))|≤primaryFrozenYWidth i.val) :
    ‖(primarySupportFrame e he r).1.2‖≤1/500 := by
  apply (euclidean_norm_le_coordinate_abs_sum _).trans
  apply (Finset.sum_le_sum (fun i _ => ?_)).trans (primaryFrozenYWidth_sum (J+1))
  simpa only [primarySupportFrame_band_coordinate] using hwidth i

set_option maxHeartbeats 900000 in
/-- Both uniform moments of the full matrix derivative, with
the original mask fixed and the source widths consumed. These are
analytic ingredients for averaging, not the final Dirichlet count. -/
theorem actual_primary_frozenY_derivative_second_fourth_mass_of_widths {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ∀ i : Fin K,r (e (Fin.natAdd (J+1) i))=0)
    (hwidth : ∀ i : Fin (J+1),|r (e (Fin.castAdd K i))|≤primaryFrozenYWidth i.val)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    let A := D.freezeY r hj
    let F := fun k ξ => (1+(A.B ξ).val)^M*(1+|‖ξ+r‖^2-A.E|)^N*
      ‖deriv (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v)) 0‖^k
    (Integrable (F 2) (angularFrequencyMeasure (n+((J+1)+K))) ∧
      (∫ ξ,F 2 ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        radialWeylDensity (n+((J+1)+K))*primaryMomentumUniformSecondMassConstant ρ t l γ M N*
          Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)) ∧
    (Integrable (F 4) (angularFrequencyMeasure (n+((J+1)+K))) ∧
      (∫ ξ,F 4 ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        radialWeylDensity (n+((J+1)+K))*primaryMomentumUniformFourthMassConstant ρ t l γ M N*
          Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)) := by
  dsimp only
  have hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1 :=
    (primary_frozenY_band_norm_of_widths e he r hwidth).trans (by norm_num)
  exact ⟨actual_primary_frozenY_derivative_uniform_second_mass
    hn hK e he t M N hscale hdim hretain hρ hρ' hσ r hj hr hrnorm hl γ hz v hv,
    actual_primary_frozenY_derivative_uniform_fourth_mass
      hn hK e he t M N hscale hdim hretain hρ hρ' hσ r hj hr hrnorm hl γ hz v hv⟩

end HighDimPolya

end
end
