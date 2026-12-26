/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Refinement.Correction
import Mathlib.Tactic

/-! # Momentum continuity and translations -/

/-! ## Index absorption in the corrected momentum fourth mass

Polynomial cutoff costs and the complex backward shift are absorbed
without changing the original Fourier measure or the multiplier.
The remaining constant depends only on the fixed scalar parameters.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

def primaryMomentumUniformCoefficient (ρ t l : ℝ) (γ : ℂ) : ℝ :=
  primaryMomentumCorrectionCoefficient l γ*(1184+48*liftedParameterLipschitzConstant t)+
    2*‖γ‖+(12*flatCutDerivativeBound ρ+3)*(1+‖γ‖)

lemma primaryMomentumUniformCoefficient_nonneg {ρ l : ℝ}
    (hρ : 0<ρ) (t : ℝ) (hl : 0<l) (γ : ℂ) :
    0≤primaryMomentumUniformCoefficient ρ t l γ := by
  unfold primaryMomentumUniformCoefficient
  positivity [primaryMomentumCorrectionCoefficient_nonneg hl γ,
    liftedParameterLipschitzConstant_pos t,flatCutDerivativeBound_nonneg hρ]

lemma primaryMomentumMatrixCoefficient_uniform (J m : ℕ) {ρ l : ℝ}
    (hρ : 0<ρ) (t : ℝ) (hl : 0<l) (γ : ℂ) :
    primaryMomentumMatrixCoefficient J m ρ t l γ≤
      primaryMomentumUniformCoefficient ρ t l γ*(1+(J:ℝ))*(1+(m:ℝ)) := by
  let a := primaryMomentumCorrectionCoefficient l γ
  let L := liftedParameterLipschitzConstant t
  let k := flatCutDerivativeBound ρ
  let g := ‖γ‖
  have ha : 0≤a := primaryMomentumCorrectionCoefficient_nonneg hl γ
  have hL : 0≤L := (liftedParameterLipschitzConstant_pos t).le
  have hk : 0≤k := flatCutDerivativeBound_nonneg hρ
  have hg : 0≤g := norm_nonneg γ
  have hJ : 0≤(J:ℝ) := Nat.cast_nonneg _
  have hm : 0≤(m:ℝ) := Nat.cast_nonneg _
  have hpol : primaryMomentumMatrixCoefficient J m ρ t l γ≤
      primaryMomentumUniformCoefficient ρ t l γ*(1+(J:ℝ)+(m:ℝ)) := by
    dsimp only [primaryMomentumMatrixCoefficient,primaryMomentumUniformCoefficient,
      primaryMomentumProfileCoefficient,primaryPathDerivativeBound]
    change a*(64*(4*(m:ℝ)+13)+48*L+64)+2*g+
      (2*((2*(J:ℝ)+2*(m:ℝ)+4)*k)+3)*(1+g)≤
        (a*(1184+48*L)+2*g+(12*k+3)*(1+g))*(1+(J:ℝ)+(m:ℝ))
    nlinarith only [ha,hL,hk,hg,hJ,hm,mul_nonneg ha hJ,mul_nonneg ha hm,
      mul_nonneg (mul_nonneg ha hL) hJ,mul_nonneg (mul_nonneg ha hL) hm,
      mul_nonneg hg hJ,mul_nonneg hg hm,mul_nonneg hk hJ,mul_nonneg hk hm,
      mul_nonneg (mul_nonneg hk hg) hJ,mul_nonneg (mul_nonneg hk hg) hm]
  apply hpol.trans
  have hh := mul_le_mul_of_nonneg_left
    (show 1+(J:ℝ)+(m:ℝ)≤(1+(J:ℝ))*(1+(m:ℝ)) by
      nlinarith only [mul_nonneg hJ hm])
    (primaryMomentumUniformCoefficient_nonneg hρ t hl γ)
  exact hh.trans_eq (by ring)

lemma primaryMomentumDirectionCoefficient_uniform (J m : ℕ) {ρ l : ℝ}
    (hρ : 0<ρ) (t : ℝ) (hl : 0<l) (γ : ℂ) :
    32*primaryMomentumCorrectionCoefficient l γ≤
      primaryMomentumUniformCoefficient ρ t l γ*(1+(J:ℝ))*(1+(m:ℝ)) := by
  have hbase : 32*primaryMomentumCorrectionCoefficient l γ≤
      primaryMomentumUniformCoefficient ρ t l γ := by
    unfold primaryMomentumUniformCoefficient
    have ha := primaryMomentumCorrectionCoefficient_nonneg hl γ
    have hL := (liftedParameterLipschitzConstant_pos t).le
    have hk := flatCutDerivativeBound_nonneg hρ
    have hg := norm_nonneg γ
    nlinarith only [ha,hL,hk,hg,mul_nonneg ha hL,mul_nonneg hk hg]
  have hp : 1≤(1+(J:ℝ))*(1+(m:ℝ)) := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,Nat.cast_nonneg (α := ℝ) m,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (Nat.cast_nonneg (α := ℝ) m)]
  apply hbase.trans
  convert mul_le_mul_of_nonneg_left hp
    (primaryMomentumUniformCoefficient_nonneg hρ t hl γ) using 1 <;> ring

def primaryMomentumIndexConstant : ℝ :=
  4^4*64^4*fixedPowerShellConstant 4^2*Real.exp 2200

lemma primaryMomentumIndexConstant_nonneg : 0≤primaryMomentumIndexConstant := by
  unfold primaryMomentumIndexConstant
  positivity

lemma primaryMomentum_index_decay (J m : ℕ) :
    (4*Real.exp (8*((m:ℝ)+3)))^4*(1+(J:ℝ))^4*(1+(m:ℝ))^4*
      Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)≤
        primaryMomentumIndexConstant*Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := by
  have hJ : (1+(J:ℝ))^4≤64^4*fixedPowerShellConstant 4*Real.exp ((J:ℝ)/256) := by
    have h₁ : 1+(J:ℝ)≤64*(1+|(J:ℝ)/64|) := by
      rw [abs_of_nonneg (by positivity : 0≤(J:ℝ)/64)]
      linarith
    have hp := pow_le_pow_left₀ (by positivity : 0≤1+(J:ℝ)) h₁ 4
    rw [mul_pow] at hp
    have hh := mul_le_mul_of_nonneg_left (fixedPowerShell_polynomial 4 ((J:ℝ)/64))
      (by norm_num : (0:ℝ)≤64^4)
    apply hp.trans
    convert hh using 1;
      rw [abs_of_nonneg (by positivity : 0≤(J:ℝ)/64)]; ring_nf
  have hm : (1+(m:ℝ))^4≤fixedPowerShellConstant 4*Real.exp ((m:ℝ)/4) := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] using
      fixedPowerShell_polynomial 4 (m:ℝ)
  have hprod := mul_le_mul hJ hm (by positivity : 0≤(1+(m:ℝ))^4)
    (by positivity [fixedPowerShellConstant_pos 4])
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hprod
      (show 0≤(4*Real.exp (8*((m:ℝ)+3)))^4 by positivity))
    (Real.exp_pos (-(J:ℝ)/8-(m:ℝ)^2/4)).le
  have he : 4*(8*((m:ℝ)+3))+(J:ℝ)/256+(m:ℝ)/4+
      (-(J:ℝ)/8-(m:ℝ)^2/4)≤2200+(-(J:ℝ)/16-(m:ℝ)^2/8) := by
    nlinarith only [sq_nonneg ((m:ℝ)-129),Nat.cast_nonneg (α := ℝ) J]
  have hex := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (show 0≤4^4*64^4*fixedPowerShellConstant 4^2 by positivity)
  have hmul' : (4*Real.exp (8*((m:ℝ)+3)))^4*(1+(J:ℝ))^4*(1+(m:ℝ))^4*
      Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)≤
      (4*Real.exp (8*((m:ℝ)+3)))^4*
        (64^4*fixedPowerShellConstant 4*Real.exp ((J:ℝ)/256)*
          (fixedPowerShellConstant 4*Real.exp ((m:ℝ)/4)))*
            Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
    convert hmul using 1; ring
  apply hmul'.trans
  convert hex using 1 <;>
    (try dsimp only [primaryMomentumIndexConstant]) <;>
    (try rw [mul_pow,← Real.exp_natCast_mul]) <;>
    simp only [Real.exp_add] <;> ring_nf

def primaryMomentumUniformFourthMassConstant (ρ t l : ℝ) (γ : ℂ) (M N : ℕ) : ℝ :=
  8*primaryMomentumIndexConstant*primaryMomentumUniformCoefficient ρ t l γ^4*
    (primaryPowerMassConstant t (M+4) (N+4) 4+primaryFullDirectionalMassConstant t M N 4)

lemma primaryMomentumFourthMassConstant_decay (J m : ℕ) {ρ l : ℝ}
    (hρ : 0<ρ) (t : ℝ) (hl : 0<l) (γ : ℂ) (M N : ℕ) :
    primaryMomentumFourthMassConstant J m ρ t l γ M N*
      Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)≤
        primaryMomentumUniformFourthMassConstant ρ t l γ M N*
          Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := by
  let P := primaryPowerMassConstant t (M+4) (N+4) 4
  let Q := primaryFullDirectionalMassConstant t M N 4
  let U := primaryMomentumUniformCoefficient ρ t l γ
  let H := U*(1+(J:ℝ))*(1+(m:ℝ))
  have hP : 0≤P := primaryPowerMassConstant_nonneg _ _ _ _
  have hQ : 0≤Q := primaryFullDirectionalMassConstant_nonneg _ _ _ _
  have ha := pow_le_pow_left₀ (primaryMomentumMatrixCoefficient_nonneg J m hρ t hl γ)
    (primaryMomentumMatrixCoefficient_uniform J m hρ t hl γ) 4
  have hb := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤32)
    (primaryMomentumCorrectionCoefficient_nonneg hl γ))
      (primaryMomentumDirectionCoefficient_uniform J m hρ t hl γ) 4
  have hsum : primaryMomentumMatrixCoefficient J m ρ t l γ^4*P+
      (32*primaryMomentumCorrectionCoefficient l γ)^4*Q≤H^4*(P+Q) :=
    (add_le_add (mul_le_mul_of_nonneg_right ha hP)
      (mul_le_mul_of_nonneg_right hb hQ)).trans_eq (by ring)
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum
      (show 0≤8*(4*Real.exp (8*((m:ℝ)+3)))^4 by positivity))
    (Real.exp_pos (-(J:ℝ)/8-(m:ℝ)^2/4)).le
  have hdec := mul_le_mul_of_nonneg_left (primaryMomentum_index_decay J m)
    (show 0≤8*U^4*(P+Q) by positivity)
  apply hh.trans
  convert hdec using 1 <;>
    dsimp only [primaryMomentumFourthMassConstant,primaryMomentumUniformFourthMassConstant,
      H,U,P,Q] <;> (try simp only [mul_pow]) <;> ring

set_option maxHeartbeats 700000 in
/-- The matrix derivative has fourth mass with a constant
independent of n,J,K,m,z,v. The manuscript’s index absorption is proved. -/
theorem actual_primary_matrix_derivative_uniform_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(D.B ξ).val)^M*(1+|‖ξ‖^2-D.E|)^N*
        ‖deriv (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v)) 0‖^4
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryMomentumUniformFourthMassConstant ρ t l γ M N*
        Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := by
  dsimp only
  have hh := actual_primary_matrix_derivative_fourth_mass hn hK e he t M N hscale
    hdim hretain hρ hρ' hσ hl γ hz v hv
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hdec := mul_le_mul_of_nonneg_left
    (primaryMomentumFourthMassConstant_decay J m hρ t hl γ M N)
    (radialWeylDensity_pos (by omega : 0<n+((J+1)+K))).le
  convert hdec using 1 <;> ring

end HighDimPolya

end
end

/-! ## Second mass of the complete corrected momentum derivative

The full b² Q Pi product is retained. A second directional moment is
dominated by one plus the already proved fourth directional moment.
The real base translation is zero; the active complex parameter is frozen.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace Topology Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

def primaryMomentumSecondMassConstant (J m : ℕ) (ρ t l : ℝ) (γ : ℂ) (M N : ℕ) : ℝ :=
  2*(4*Real.exp (8*((m:ℝ)+3)))^2*
    (primaryMomentumMatrixCoefficient J m ρ t l γ^2*primaryPowerMassConstant t (M+2) (N+2) 2+
      (32*primaryMomentumCorrectionCoefficient l γ)^2*
        (primaryPowerMassConstant t M N 2+primaryFullDirectionalMassConstant t M N 2))

lemma primaryMomentumSecondMassConstant_nonneg (J m : ℕ) (ρ t l : ℝ) (γ : ℂ) (M N : ℕ) :
    0≤primaryMomentumSecondMassConstant J m ρ t l γ M N := by
  unfold primaryMomentumSecondMassConstant
  positivity [primaryPowerMassConstant_nonneg t (M+2) (N+2) 2,
    primaryPowerMassConstant_nonneg t M N 2,primaryFullDirectionalMassConstant_nonneg t M N 2]

set_option maxHeartbeats 1400000 in
/-- Second powers of the complete actual corrected momentum matrix,
with the same data and scale as the fourth mass theorem. -/
theorem actual_primary_corrected_momentum_second_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    let W := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(D.B ξ).val)^M*(1+|‖ξ‖^2-D.E|)^N
    Integrable (fun ξ => W ξ*‖D.correctedMomentumMatrix l γ z ξ v‖^2)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,W ξ*‖D.correctedMomentumMatrix l γ z ξ v‖^2
      ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryMomentumSecondMassConstant J m ρ t l γ M N*
        Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  let W := fun ξ : Ambient (n+((J+1)+K)) => (1+(D.B ξ).val)^M*(1+|‖ξ‖^2-D.E|)^N
  let q := liftedTrialSymbol D.E D.t D.R D.e 0
  let S := primaryBandBox J m σ (0:Ambient (J+1))
  let F := fun ξ => W ξ*‖D.correctedMomentumMatrix l γ z ξ v‖^2
  let A := fun ξ : Ambient (n+((J+1)+K)) =>
    if (primarySupportFrame e he ξ).1.2∈S then
      (1+(D.B ξ).val)^(M+2)*(1+|‖ξ‖^2-D.E|)^(N+2)*q ξ^2 else 0
  let H := fun ξ : Ambient (n+((J+1)+K)) =>
    if (primarySupportFrame e he ξ).1.2∈S then W ξ*q ξ^2 else 0
  let Z := fun ξ : Ambient (n+((J+1)+K)) =>
    if (primarySupportFrame e he ξ).1.2∈S then W ξ*q ξ^2*⟪ξ,v⟫_ℝ^4 else 0
  let a := primaryMomentumMatrixCoefficient J m ρ t l γ
  let b := 32*primaryMomentumCorrectionCoefficient l γ
  let C := D.boundConstant
  let G := fun ξ => 2*C^2*(a^2*A ξ+b^2*(H ξ+Z ξ))
  let w := radialWeylDensity (n+((J+1)+K))
  let Δ := Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)
  have hW0 (ξ : Ambient (n+((J+1)+K))) : 0≤W ξ := by
    dsimp only [W]
    positivity [(D.B ξ).property]
  have hq0 (ξ : Ambient (n+((J+1)+K))) : 0≤q ξ := (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have hS : MeasurableSet S := measurableSet_euclideanBox _ _
  have hratio : 0<profileRatio t := profileRatio_pos t
  have hscaleA : 8*(((M+2:ℕ):ℝ)+4*(2:ℝ)/profileRatio t)≤K := by
    push_cast at hscale ⊢
    have hh := div_le_div_of_nonneg_right (by norm_num : (8:ℝ)≤16) hratio.le
    norm_num at ⊢
    linarith only [hscale,hh]
  have hscaleH : 8*((M:ℝ)+4*(2:ℝ)/profileRatio t)≤K := by
    push_cast at hscaleA
    linarith only [hscaleA]
  have hAi : Integrable A (angularFrequencyMeasure (n+((J+1)+K))) :=
    primary_frame_profile_indicator_integrable hK e he D.E t (M+2) (N+2)
      (by norm_num : 1≤2) hscaleA hS
  have hHi : Integrable H (angularFrequencyMeasure (n+((J+1)+K))) :=
    primary_frame_profile_indicator_integrable hK e he D.E t M N
      (by norm_num : 1≤2) hscaleH hS
  have hZmass := primary_frame_band_actual_full_fourth_mass (m := m) hn hK e he t M N
    (by norm_num : 1≤2) hscaleA hdim hretain hσ (0:Ambient (J+1)) (by simp) (by simp) v
  have hZi : Integrable Z (angularFrequencyMeasure (n+((J+1)+K))) := hZmass.1
  have hGi : Integrable G (angularFrequencyMeasure (n+((J+1)+K))) :=
    ((hAi.const_mul (a^2)).add ((hHi.add hZi).const_mul (b^2))).const_mul (2*C^2)
  have hFG (ξ : Ambient (n+((J+1)+K))) : F ξ≤G ξ := by
    by_cases hcut : D.b ξ=0
    · have hzero := D.correctedMomentumMatrix_eq_zero hcut l γ z v
      dsimp only [F]
      rw [hzero,norm_zero,zero_pow (by norm_num : 2≠0),mul_zero]
      dsimp only [G,A,H,Z,W]
      split <;> positivity [(D.B ξ).property,hq0 ξ]
    · have hs := primaryAmbientMainWeight_support e he hρ hρ' hσ hcut
      have hnrm := actual_primary_correctedMomentumMatrix_norm hK e he t
        (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ hl γ hz ξ v hv
      change ‖D.correctedMomentumMatrix l γ z ξ v‖≤
        C*(a*(1+(D.B ξ).val)*(1+|‖ξ‖^2-D.E|)+b*|⟪ξ,v⟫_ℝ|)*q ξ at hnrm
      let X := a*(1+(D.B ξ).val)*(1+|‖ξ‖^2-D.E|)
      let Y := b*|⟪ξ,v⟫_ℝ|
      have hp := pow_le_pow_left₀ (norm_nonneg _) hnrm 2
      have hsum : (X+Y)^2≤2*(X^2+Y^2) := by nlinarith only [sq_nonneg (X-Y)]
      have hm := mul_le_mul_of_nonneg_left hsum
        (show 0≤C^2*q ξ^2 by positivity)
      have hraw₀ : ‖D.correctedMomentumMatrix l γ z ξ v‖^2≤
          2*C^2*(a^2*((1+(D.B ξ).val)^2*(1+|‖ξ‖^2-D.E|)^2*q ξ^2)+
            b^2*(q ξ^2*⟪ξ,v⟫_ℝ^2)) := by
        apply hp.trans
        convert hm using 1 <;> dsimp only [X,Y] <;> simp only [mul_pow,sq_abs] <;> ring
      have hd : ⟪ξ,v⟫_ℝ^2≤1+⟪ξ,v⟫_ℝ^4 := by
        nlinarith only [sq_nonneg (⟪ξ,v⟫_ℝ^2-1)]
      have hraw : ‖D.correctedMomentumMatrix l γ z ξ v‖^2≤
          2*C^2*(a^2*((1+(D.B ξ).val)^2*(1+|‖ξ‖^2-D.E|)^2*q ξ^2)+
            b^2*(q ξ^2+q ξ^2*⟪ξ,v⟫_ℝ^4)) := by
        apply hraw₀.trans
        have hh := mul_le_mul_of_nonneg_left hd (show 0≤b^2*q ξ^2 by positivity)
        have hh' := mul_le_mul_of_nonneg_left (add_le_add
          (le_refl (a^2*((1+(D.B ξ).val)^2*(1+|‖ξ‖^2-D.E|)^2*q ξ^2))) hh)
            (show 0≤2*C^2 by positivity)
        convert hh' using 1 <;> ring
      have hh := mul_le_mul_of_nonneg_left hraw (hW0 ξ)
      dsimp only [F,G,A,H,Z]
      rw [ite_eq_left hs,ite_eq_left hs,ite_eq_left hs]
      convert hh using 1; dsimp only [W]; rw [pow_add,pow_add]; ring
  have hWc : Continuous W := ((continuous_const.add
    (continuous_gradientLiftWeight D.R D.e)).pow M).mul
      ((continuous_const.add (by fun_prop : Continuous
        (fun ξ : Ambient (n+((J+1)+K)) => |‖ξ‖^2-D.E|))).pow N)
  have hbc : Continuous D.b := (contDiff_primaryAmbientMainWeight e he m ρ σ (s := 1)).continuous
  have hFm : Measurable F := hWc.measurable.mul
    ((D.measurable_correctedMomentumMatrix hbc l γ z v).norm.pow_const 2)
  have hFi : Integrable F (angularFrequencyMeasure (n+((J+1)+K))) :=
    hGi.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (mul_nonneg (hW0 ξ) (by positivity))]
      exact hFG ξ)
  have hcmp := integral_mono hFi hGi hFG
  dsimp only [G] at hcmp
  have hsum₁ := integral_add (hAi.const_mul (a^2)) ((hHi.add hZi).const_mul (b^2))
  have hsum₂ := integral_add hHi hZi
  simp only [Pi.add_apply] at hsum₁ hsum₂
  rw [integral_const_mul,hsum₁,integral_const_mul,integral_const_mul,hsum₂] at hcmp
  have hAmass := primary_frame_band_profile_mass (m := m) hn hK e he t (M+2) (N+2)
    (by norm_num : 1≤2) hscaleA hdim hretain hσ (0:Ambient (J+1)) (by simp)
  have hHmass := primary_frame_band_profile_mass (m := m) hn hK e he t M N
    (by norm_num : 1≤2) hscaleH hdim hretain hσ (0:Ambient (J+1)) (by simp)
  have hfast : Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2)≤Δ := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hw : 0≤w := (radialWeylDensity_pos (by omega)).le
  have hAfin : (∫ ξ,A ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      w*primaryPowerMassConstant t (M+2) (N+2) 2*Δ := hAmass.trans
    (mul_le_mul_of_nonneg_left hfast (mul_nonneg hw (primaryPowerMassConstant_nonneg _ _ _ _)))
  have hHfin : (∫ ξ,H ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      w*primaryPowerMassConstant t M N 2*Δ := hHmass.trans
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
    (mul_le_mul_of_nonneg_left hAfin (by positivity : 0≤a^2))
    (mul_le_mul_of_nonneg_left (add_le_add hHfin hZfin) (by positivity : 0≤b^2)))
      (by positivity : 0≤2*C^2)).trans_eq ?_)⟩
  dsimp only [w,Δ,a,b,C,primaryMomentumSecondMassConstant,PrimaryProfileData.boundConstant]
  ring

set_option maxHeartbeats 750000 in
/-- The matrix curve is proved differentiable almost everywhere
before the second mass is transferred to deriv. -/
theorem actual_primary_matrix_derivative_second_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(D.B ξ).val)^M*(1+|‖ξ‖^2-D.E|)^N*
        ‖deriv (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v)) 0‖^2
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryMomentumSecondMassConstant J m ρ t l γ M N*
        Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  have hh := actual_primary_corrected_momentum_second_mass hn hK e he t M N hscale
    hdim hretain hρ hρ' hσ hl γ hz v hv
  have heq : (fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(D.B ξ).val)^M*(1+|‖ξ‖^2-D.E|)^N*
        ‖deriv (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v)) 0‖^2) =ᵐ[
          angularFrequencyMeasure (n+((J+1)+K))]
      (fun ξ => (1+(D.B ξ).val)^M*(1+|‖ξ‖^2-D.E|)^N*
        ‖D.correctedMomentumMatrix l γ z ξ v‖^2) := by
    filter_upwards [actual_primary_corrected_matrix_momentum_ae hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ hl γ hz v] with ξ hξ
    rw [hξ.2]
  exact ⟨hh.1.congr heq.symm,(integral_congr_ae heq).trans_le hh.2⟩

lemma primaryMomentum_index_second_decay (J m : ℕ) :
    (4*Real.exp (8*((m:ℝ)+3)))^2*(1+(J:ℝ))^2*(1+(m:ℝ))^2*
      Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)≤
        primaryMomentumIndexConstant*Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := by
  have hC : 1≤4*Real.exp (8*((m:ℝ)+3)) := by
    have hh := Real.one_le_exp (by positivity : 0≤8*((m:ℝ)+3))
    linarith only [hh]
  have hpow (x : ℝ) (hx : 1≤x) : x^2≤x^4 := by
    have hh : 1≤x^2 := one_le_pow₀ hx
    nlinarith only [hh,sq_nonneg (x^2-1)]
  have hprod := mul_le_mul
    (mul_le_mul (hpow _ hC) (hpow _ (by linarith only [Nat.cast_nonneg (α := ℝ) J] : 1≤1+(J:ℝ)))
      (by positivity : 0≤(1+(J:ℝ))^2) (by positivity))
    (hpow _ (by linarith only [Nat.cast_nonneg (α := ℝ) m] : 1≤1+(m:ℝ)))
    (by positivity : 0≤(1+(m:ℝ))^2) (by positivity)
  exact (mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le).trans
    (primaryMomentum_index_decay J m)

def primaryMomentumUniformSecondMassConstant (ρ t l : ℝ) (γ : ℂ) (M N : ℕ) : ℝ :=
  2*primaryMomentumIndexConstant*primaryMomentumUniformCoefficient ρ t l γ^2*
    (primaryPowerMassConstant t (M+2) (N+2) 2+
      (primaryPowerMassConstant t M N 2+primaryFullDirectionalMassConstant t M N 2))

lemma primaryMomentumSecondMassConstant_decay (J m : ℕ) {ρ l : ℝ}
    (hρ : 0<ρ) (t : ℝ) (hl : 0<l) (γ : ℂ) (M N : ℕ) :
    primaryMomentumSecondMassConstant J m ρ t l γ M N*
      Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)≤
        primaryMomentumUniformSecondMassConstant ρ t l γ M N*
          Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := by
  let P := primaryPowerMassConstant t (M+2) (N+2) 2
  let Q := primaryPowerMassConstant t M N 2+primaryFullDirectionalMassConstant t M N 2
  let U := primaryMomentumUniformCoefficient ρ t l γ
  let H := U*(1+(J:ℝ))*(1+(m:ℝ))
  have hP : 0≤P := primaryPowerMassConstant_nonneg _ _ _ _
  have hQ : 0≤Q := add_nonneg (primaryPowerMassConstant_nonneg _ _ _ _)
    (primaryFullDirectionalMassConstant_nonneg _ _ _ _)
  have ha := pow_le_pow_left₀ (primaryMomentumMatrixCoefficient_nonneg J m hρ t hl γ)
    (primaryMomentumMatrixCoefficient_uniform J m hρ t hl γ) 2
  have hb := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤32)
    (primaryMomentumCorrectionCoefficient_nonneg hl γ))
      (primaryMomentumDirectionCoefficient_uniform J m hρ t hl γ) 2
  have hsum : primaryMomentumMatrixCoefficient J m ρ t l γ^2*P+
      (32*primaryMomentumCorrectionCoefficient l γ)^2*Q≤H^2*(P+Q) :=
    (add_le_add (mul_le_mul_of_nonneg_right ha hP)
      (mul_le_mul_of_nonneg_right hb hQ)).trans_eq (by ring)
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum
      (show 0≤2*(4*Real.exp (8*((m:ℝ)+3)))^2 by positivity))
    (Real.exp_pos (-(J:ℝ)/8-(m:ℝ)^2/4)).le
  have hdec := mul_le_mul_of_nonneg_left (primaryMomentum_index_second_decay J m)
    (show 0≤2*U^2*(P+Q) by positivity)
  apply hh.trans
  convert hdec using 1 <;>
    dsimp only [primaryMomentumSecondMassConstant,primaryMomentumUniformSecondMassConstant,
      H,U,P,Q] <;> (try simp only [mul_pow]) <;> ring

set_option maxHeartbeats 700000 in
/-- The matrix derivative has second mass with a constant
independent of n,J,K,m,z,v, consuming the product rule. -/
theorem actual_primary_matrix_derivative_uniform_second_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(D.B ξ).val)^M*(1+|‖ξ‖^2-D.E|)^N*
        ‖deriv (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v)) 0‖^2
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryMomentumUniformSecondMassConstant ρ t l γ M N*
        Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := by
  dsimp only
  have hh := actual_primary_matrix_derivative_second_mass hn hK e he t M N hscale
    hdim hretain hρ hρ' hσ hl γ hz v hv
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hdec := mul_le_mul_of_nonneg_left
    (primaryMomentumSecondMassConstant_decay J m hρ t hl γ M N)
    (radialWeylDensity_pos (by omega : 0<n+((J+1)+K))).le
  convert hdec using 1 <;> ring

end HighDimPolya

end
end

/-! ## Continuity of the corrected primary momentum matrix

The two real B branches are glued at B=1 on the complex
analytic domain. At zero-cutoff points the complete b² product
is controlled by a continuous actual real profile.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set Filter MeasureTheory
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

def complexLiftedProfileDomain : Set ({b : ℝ // 0<b} × ℂ) :=
  {q | |q.2.im|<Real.pi/8*min q.1.val 1}

lemma complexLiftedProfileDomain_isOpen : IsOpen complexLiftedProfileDomain := by
  exact isOpen_lt ((Complex.continuous_im.comp continuous_snd).abs)
    (continuous_const.mul (((continuous_subtypeVal.comp continuous_fst)).min continuous_const))

set_option maxHeartbeats 650000 in
/-- Joint continuity includes the B=1 interface; the
complex logarithm is used only on its proved analytic domain. -/
lemma continuousOn_complexLiftedProfile_joint (t : ℝ) :
    ContinuousOn (fun q : {b : ℝ // 0<b} × ℂ => complexLiftedProfile t q.1 q.2)
      complexLiftedProfileDomain := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let S := complexLiftedProfileDomain
  let B := fun q : S => q.val.1.val
  let s := fun q : S => q.val.2
  let u := fun q : S => extendedLiftedParameter t (B q)
  have hB : Continuous B := continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
  have hs : Continuous s := continuous_snd.comp continuous_subtypeVal
  have hu : Continuous u := (continuous_extendedLiftedParameter t).comp hB
  have hsmallArg : Continuous (fun q : S => (t:ℂ)-s q/(B q:ℂ)) :=
    continuous_const.sub (hs.div (Complex.continuous_ofReal.comp hB)
      (fun q => Complex.ofReal_ne_zero.mpr q.val.1.property.ne'))
  have hsmall : Continuous (fun q : S => complexProfile ((t:ℂ)-s q/(B q:ℂ))) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hdom := q.property
    change |(s q).im|<Real.pi/8*min (B q) 1 at hdom
    have hh : |(s q).im|<Real.pi/8*B q :=
      hdom.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    have hstrip : |((t:ℂ)-s q/(B q:ℂ)).im|<Real.pi/8 := by
      rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,
        Complex.div_ofReal_im,abs_div,abs_of_pos q.val.1.property]
      exact (div_lt_iff₀ q.val.1.property).mpr hh
    exact (hasDerivAt_complexProfile hstrip).continuousAt.comp'
      (f := fun q : S => (t:ℂ)-s q/(B q:ℂ)) hsmallArg.continuousAt
  have hlargeArg : Continuous (fun q : S => (u q:ℂ)-s q) :=
    (Complex.continuous_ofReal.comp hu).sub hs
  have hlargeProfile : Continuous (fun q : S => complexProfile ((u q:ℂ)-s q)) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hdom := q.property
    change |(s q).im|<Real.pi/8*min (B q) 1 at hdom
    have hstrip : |((u q:ℂ)-s q).im|<Real.pi/8 := by
      rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg]
      exact hdom.trans_le (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (min_le_right (B q) 1) (by positivity : 0≤Real.pi/8))
    exact (hasDerivAt_complexProfile hstrip).continuousAt.comp'
      (f := fun q : S => (u q:ℂ)-s q) hlargeArg.continuousAt
  have hlarge : Continuous (fun q : S =>
      (profile t:ℂ)*complexProfile ((u q:ℂ)-s q)/(profile (u q):ℂ)) :=
    (continuous_const.mul hlargeProfile).div
      (Complex.continuous_ofReal.comp (continuous_profile.comp hu))
      (fun q => Complex.ofReal_ne_zero.mpr (profile_pos _).ne')
  have hglue : Continuous (fun q : S =>
      if B q≤1 then complexProfile ((t:ℂ)-s q/(B q:ℂ))
      else (profile t:ℂ)*complexProfile ((u q:ℂ)-s q)/(profile (u q):ℂ)) := by
    apply hsmall.if_le hlarge hB continuous_const
    intro q hq
    have huq : u q=t := by
      dsimp only [u]
      rw [hq,extendedLiftedParameter_eq t ⟨1,le_refl 1⟩,liftedParameter_one]
    rw [hq,huq]
    simp only [Complex.ofReal_one,div_one]
    field_simp [Complex.ofReal_ne_zero.mpr (profile_pos t).ne']
  convert hglue using 1
  funext q
  exact complexLiftedProfile_eq_piecewise t q.val.1 q.val.2

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

lemma continuous_offset (z : ℂ) :
    Continuous (fun ξ => actualPrimaryOffset D.E D.r ξ D.j D.σ z) := by
  unfold actualPrimaryOffset primaryOffset
  have hc : Continuous (fun ξ : Ambient d => ‖ξ+D.r‖^2-D.E) := by fun_prop
  have hh : Continuous (fun ξ : Ambient d => D.σ*(ξ+D.r) D.j) :=
    continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) D.j).comp
      (continuous_id.add continuous_const))
  exact ((Complex.continuous_ofReal.comp hc).add
    ((continuous_const.mul (Complex.continuous_ofReal.comp hh)).mul continuous_const)).add
      continuous_const

lemma continuousAt_profile_of_nonzero {ξ : Ambient d} (hb : D.b ξ≠0) {z : ℂ}
    (hzre : |z.re|≤1/1000) (hzim : |z.im|≤primaryStripHeight m) :
    ContinuousAt (D.profile z) ξ := by
  have hdom : (D.B ξ,actualPrimaryOffset D.E D.r ξ D.j D.σ z)∈complexLiftedProfileDomain :=
    (D.offset_narrow_strip hb hzre hzim).trans_lt
      (mul_lt_mul_of_pos_right (by linarith [Real.pi_pos] : Real.pi/12<Real.pi/8)
        (lt_min (D.B ξ).property (by norm_num)))
  have hc := (continuousOn_complexLiftedProfile_joint D.t).continuousAt
    (complexLiftedProfileDomain_isOpen.mem_nhds hdom)
  exact hc.comp' (f := fun η : Ambient d =>
    (D.B η,actualPrimaryOffset D.E D.r η D.j D.σ z))
    (((continuous_gradientLiftWeight D.R D.e).subtype_mk
      (fun ξ => gradientLiftWeight_pos _ _ ξ)).prodMk (D.continuous_offset z)).continuousAt

set_option maxHeartbeats 650000 in
/-- The complete literal extension is continuous everywhere, including
zero-cutoff points and the B=1 branch interface. -/
lemma continuous_correctedMatrix (hbc : Continuous D.b) (hR : D.R≠0) {l : ℝ}
    (hl : 0<l) (γ z : ℂ) : Continuous (D.correctedMatrix l γ z) := by
  apply continuous_iff_continuousAt.mpr
  intro ξ
  by_cases hb : D.b ξ=0
  · have hz : D.correctedMatrix l γ z ξ=0 := by
      simp only [correctedMatrix,correctedExtension,correctedRaw,hb,Complex.ofReal_zero,
        zero_pow (by norm_num : 2≠0),zero_mul,zero_smul]
    let H := fun η : Ambient d => D.b η^2*
      (((1+‖γ‖)*D.boundConstant)*liftedTrialSymbol D.E D.t D.R D.e D.r η)
    have hH : Continuous H := (hbc.pow 2).mul
      (continuous_const.mul (continuous_liftedTrialSymbol D.E D.t D.R D.e D.r))
    have hH0 : H ξ=0 := by simp only [H,hb,zero_pow (by norm_num : 2≠0),zero_mul]
    have ht : Tendsto H (𝓝 ξ) (𝓝 0) := hH0 ▸ hH.continuousAt
    have hh := squeeze_zero_norm (fun η => D.correctedMatrix_norm_bound_square hR hl γ z η) ht
    simpa only [ContinuousAt,hz] using hh
  · let w := primaryClip m z
    have hw := primaryClip_bounds m z
    have hq := D.continuousAt_profile_of_nonzero hb hw.1 hw.2
    have hre : 0≤(D.profile w ξ).re := (D.profile_re_pos hb hw.1 hw.2).le
    have hk := (hasDerivAt_rationalCorrection hl hre).continuousAt.comp hq
    have hB := Complex.continuous_ofReal.comp (continuous_gradientLiftWeight D.R D.e)
    have hden : (1:ℂ)+((D.B ξ).val:ℂ)≠0 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith [(D.B ξ).property])
    have hcoef : ContinuousAt (fun η : Ambient d => γ/(1+((D.B η).val:ℂ))) ξ :=
      continuousAt_const.div (continuousAt_const.add hB.continuousAt) hden
    have hraw := ((Complex.continuous_ofReal.comp hbc).continuousAt.pow 2).mul
      (hq.add (hcoef.mul hk))
    exact hraw.smul (differentiable_gradientLiftProjector D.R D.e).continuous.continuousAt

end PrimaryProfileData

/-- Continuity of the same main-band matrix whose second and
fourth derivative masses were proved, with no branch exclusion. -/
theorem actual_primary_corrected_matrix_continuous {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    Continuous (D.correctedMatrix l γ z) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
  exact D.continuous_correctedMatrix
    (contDiff_primaryAmbientMainWeight e he m ρ σ (s := 1)).continuous
    (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)/2)).ne' hl γ z

end HighDimPolya

end
end

/-! ## Line integral of the complete corrected primary matrix

The quadratic B(xi+tau v)-1 has finitely many roots off the
original null branch sphere. Continuity and the product rule
are used by the complete-space finite-exception FTC.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory Filter
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000 in
lemma gradientLiftWeight_line_branch_finite {d K : ℕ} (R : ℝ)
    (e : Fin K → Fin d) (ξ v : Ambient d) (hbranch : gradientLiftWeight R e ξ≠1) :
    Set.Finite {τ : ℝ | gradientLiftWeight R e (ξ+τ • v)=1} := by
  let P : Polynomial ℝ := Polynomial.C (1/2-1)+Polynomial.C ((2*R^2)⁻¹)*
    ∑ i : Fin K,(Polynomial.C ⟪ξ,coordinate (e i)⟫_ℝ+
      Polynomial.X*Polynomial.C ⟪v,coordinate (e i)⟫_ℝ)^2
  have heval (τ : ℝ) : P.eval τ=gradientLiftWeight R e (ξ+τ • v)-1 := by
    simp only [P,Polynomial.eval,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      Polynomial.eval₂_finsetSum,Polynomial.eval₂_pow,Polynomial.eval₂_X,RingHom.id_apply,
      gradientLiftWeight,inner_add_left,inner_smul_left,starRingEnd_apply,star_trivial]
    rw [div_eq_mul_inv]
    ring
  have hp : P≠0 := by
    intro hp
    have hh := heval 0
    simp only [hp,Polynomial.eval_zero,zero_smul,add_zero] at hh
    exact hbranch (by linarith only [hh])
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro τ hτ
  change P.eval τ=0
  rw [heval,hτ,sub_self]

set_option maxHeartbeats 650000 in
theorem actual_primary_corrected_matrix_hasDerivAt_line {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient (n+((J+1)+K))) (τ : ℝ)
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) (ξ+τ • v)≠1) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    HasDerivAt (fun s : ℝ => D.correctedMatrix l γ z (ξ+s • v))
      (D.correctedMomentumMatrix l γ z (ξ+τ • v) v) τ := by
  dsimp only
  have hh := actual_primary_corrected_matrix_hasDerivAt_momentum_full
    hK e he t hscale hρ hρ' hσ hl γ hz (ξ+τ • v) v hbranch
  dsimp only at hh
  have hh' := hh.scomp_of_eq τ ((hasDerivAt_id τ).sub_const τ) (by simp)
  convert! hh' using 1
  · funext s
    have hvec : ξ+τ • v+(s-τ) • v=ξ+s • v := by rw [sub_smul]; abel
    simp only [Function.comp_apply,id_eq,hvec]
  · simp

set_option maxHeartbeats 750000 in
/-- The local integrability premise is for the full product-rule
matrix, to be used by its proved moment bounds and Fubini before
any translation estimate is concluded. -/
theorem actual_primary_corrected_matrix_line_integral {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient (n+((J+1)+K)))
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ≠1) {a b : ℝ} (hab : a≤b)
    (hi : let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
      IntervalIntegrable (fun τ => D.correctedMomentumMatrix l γ z (ξ+τ • v) v) volume a b) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    (∫ τ in a..b,D.correctedMomentumMatrix l γ z (ξ+τ • v) v)=
      D.correctedMatrix l γ z (ξ+b • v)-D.correctedMatrix l γ z (ξ+a • v) := by
  dsimp only at hi ⊢
  let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
  let S := (gradientLiftWeight_line_branch_finite D.R D.e ξ v hbranch).toFinset
  have hc : Continuous (fun τ : ℝ => D.correctedMatrix l γ z (ξ+τ • v)) :=
    (actual_primary_corrected_matrix_continuous hK e he t hscale hρ hρ' hσ hl γ z).comp
      (by fun_prop)
  apply integral_eq_sub_of_hasDerivAt_off_finset_vector S _ _ a b hab hc.continuousOn
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi)
  intro τ hτ hτS
  apply actual_primary_corrected_matrix_hasDerivAt_line hK e he t hscale hρ hρ' hσ hl γ hz ξ v τ
  simpa only [S,Finite.mem_toFinset,mem_ofPred_eq,D,actualPrimaryProfileData] using! hτS

end HighDimPolya

end
end

/-! ## Small translation mass of the complete corrected matrix

The product-rule derivative is homogeneous in the original
direction. Its second mass and Fubini discharge the line-integrability
premise before any translation inequality is asserted.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory Filter
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

lemma momentumLineDeriv_smul {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : F → G) (ξ v : F) (a : ℝ) :
    deriv (fun τ : ℝ => f (ξ+τ • (a • v))) 0=
      a • deriv (fun τ : ℝ => f (ξ+τ • v)) 0 := by
  simpa only [lineDeriv] using lineDeriv_smul (𝕜 := ℝ) (f := f) (x := ξ) (v := v) (c := a)

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

lemma parameterMomentumSlope_smul (ξ v : Ambient d) (a : ℝ) :
    D.parameterMomentumSlope ξ (a • v)=a*D.parameterMomentumSlope ξ v := by
  simpa only [parameterMomentumSlope,smul_eq_mul] using
    momentumLineDeriv_smul (gradientLiftWeight D.R D.e) ξ v a

lemma offsetMomentumSlope_smul (z : ℂ) (ξ v : Ambient d) (a : ℝ) :
    D.offsetMomentumSlope z ξ (a • v)=(a:ℂ)*D.offsetMomentumSlope z ξ v := by
  simp only [offsetMomentumSlope,inner_smul_right,PiLp.smul_apply,smul_eq_mul,
    Complex.ofReal_mul]
  ring

lemma profileMomentumSlope_smul (z : ℂ) (ξ v : Ambient d) (a : ℝ) :
    D.profileMomentumSlope z ξ (a • v)=(a:ℂ)*D.profileMomentumSlope z ξ v := by
  unfold profileMomentumSlope
  rw [D.parameterMomentumSlope_smul,D.offsetMomentumSlope_smul,Complex.ofReal_mul]
  ring

lemma correctedProfileMomentumSlope_smul (l : ℝ) (γ z : ℂ) (ξ v : Ambient d) (a : ℝ) :
    D.correctedProfileMomentumSlope l γ z ξ (a • v)=
      (a:ℂ)*D.correctedProfileMomentumSlope l γ z ξ v := by
  unfold correctedProfileMomentumSlope correctedProfileCurveSlope
  rw [D.parameterMomentumSlope_smul,D.profileMomentumSlope_smul,Complex.ofReal_mul]
  ring

lemma correctedRawMomentumSlope_smul (l : ℝ) (γ z : ℂ) (ξ v : Ambient d) (a : ℝ) :
    D.correctedRawMomentumSlope l γ z ξ (a • v)=
      (a:ℂ)*D.correctedRawMomentumSlope l γ z ξ v := by
  unfold correctedRawMomentumSlope
  rw [D.correctedProfileMomentumSlope_smul,momentumLineDeriv_smul]
  simp only [smul_eq_mul,Complex.ofReal_mul]
  ring

lemma correctedMomentumMatrix_smul (l : ℝ) (γ z : ℂ) (ξ v : Ambient d) (a : ℝ) :
    D.correctedMomentumMatrix l γ z ξ (a • v)=a • D.correctedMomentumMatrix l γ z ξ v := by
  unfold correctedMomentumMatrix
  rw [D.correctedRawMomentumSlope_smul,momentumLineDeriv_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,RCLike.real_smul_eq_coe_mul]
  change (a:ℂ)*D.correctedRawMomentumSlope l γ z ξ v*gradientLiftProjector D.R D.e ξ i j+
      D.correctedRaw l γ z ξ*((a:ℂ)*deriv
        (fun τ : ℝ => gradientLiftProjector D.R D.e (ξ+τ • v)) 0 i j)=
    (a:ℂ)*(D.correctedRawMomentumSlope l γ z ξ v*gradientLiftProjector D.R D.e ξ i j+
      D.correctedRaw l γ z ξ*deriv
        (fun τ : ℝ => gradientLiftProjector D.R D.e (ξ+τ • v)) 0 i j)
  ring

end PrimaryProfileData

lemma unitInterval_integral_norm_sq_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F}
    (hf : IntervalIntegrable f volume 0 1)
    (hf2 : IntervalIntegrable (fun x => ‖f x‖^2) volume 0 1) :
    ‖∫ x in (0:ℝ)..1,f x‖^2≤∫ x in (0:ℝ)..1,‖f x‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm
    (by norm_num : (0:ℝ)≤1)) 2).trans (unitInterval_integral_sq_le hf.norm hf2)

set_option maxHeartbeats 750000 in
/-- Arbitrary original directions, using exact homogeneity of all
factors of the product rule. No derivative estimate is assumed. -/
theorem actual_primary_momentum_second_mass_all_vectors {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 8*(((0+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    Integrable (fun ξ => ‖D.correctedMomentumMatrix l γ z ξ v‖^2)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,‖D.correctedMomentumMatrix l γ z ξ v‖^2
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        ‖v‖^2*(radialWeylDensity (n+((J+1)+K))*
          primaryMomentumUniformSecondMassConstant ρ t l γ 0 0*
            Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  let u : Ambient (n+((J+1)+K)) := ‖v‖⁻¹ • v
  have hu : ‖u‖≤1 := by
    by_cases hv : v=0
    · simp only [u,hv,smul_zero,norm_zero]
      norm_num
    · exact (norm_smul_inv_norm hv).le
  have hvec : ‖v‖ • u=v := by
    by_cases hv : v=0
    · simp [u,hv]
    · dsimp only [u]
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]
  have hh := actual_primary_corrected_momentum_second_mass hn hK e he t 0 0 hscale
    hdim hretain hρ hρ' hσ hl γ hz u hu
  dsimp only at hh
  simp only [pow_zero,one_mul] at hh
  have hbound : (∫ ξ,‖D.correctedMomentumMatrix l γ z ξ u‖^2
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
    radialWeylDensity (n+((J+1)+K))*primaryMomentumUniformSecondMassConstant ρ t l γ 0 0*
      Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := hh.2.trans (by
    have hx := mul_le_mul_of_nonneg_left (primaryMomentumSecondMassConstant_decay J m hρ t hl γ 0 0)
      (radialWeylDensity_pos (by omega : 0<n+((J+1)+K))).le
    convert hx using 1 <;> ring)
  have heq : (fun ξ : Ambient (n+((J+1)+K)) =>
      ‖D.correctedMomentumMatrix l γ z ξ v‖^2)=
      fun ξ => ‖v‖^2*‖D.correctedMomentumMatrix l γ z ξ u‖^2 := by
    funext ξ
    conv_lhs => rw [← hvec,D.correctedMomentumMatrix_smul,norm_smul]
    rw [Real.norm_of_nonneg (norm_nonneg v),mul_pow]
  rw [heq]
  refine ⟨hh.1.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)

set_option maxHeartbeats 1400000 in
/-- Complete actual corrected primary matrix translation, with
the second mass and line-integrability hypotheses fully consumed. -/
theorem actual_primary_matrix_translation_second_small {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 8*(((0+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    Integrable (fun ξ => ‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^2)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^2
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        ‖v‖^2*(radialWeylDensity (n+((J+1)+K))*
          primaryMomentumUniformSecondMassConstant ρ t l γ 0 0*
            Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  let μ := angularFrequencyMeasure (n+((J+1)+K))
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let A := fun ξ : Ambient (n+((J+1)+K)) => D.correctedMomentumMatrix l γ z ξ v
  let H := fun p : ℝ × Ambient (n+((J+1)+K)) => ‖A (p.2+p.1 • v)‖^2
  let F := fun ξ : Ambient (n+((J+1)+K)) =>
    ‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^2
  have hb : Continuous D.b := (contDiff_primaryAmbientMainWeight e he m ρ σ (s := 1)).continuous
  have hAm : Measurable A := D.measurable_correctedMomentumMatrix hb l γ z v
  have hAi := actual_primary_momentum_second_mass_all_vectors hn hK e he t hscale
    hdim hretain hρ hρ' hσ hl γ hz v
  dsimp only at hAi
  have hHm : Measurable H :=
    (hAm.comp (measurable_snd.add (measurable_fst.smul measurable_const))).norm.pow_const 2
  have hshift (τ : ℝ) : (∫ ξ,‖H (τ,ξ)‖ ∂μ)=(∫ ξ,‖A ξ‖^2 ∂μ) := by
    simp only [H,Real.norm_of_nonneg (sq_nonneg _)]
    exact integral_add_right_eq_self (fun ξ => ‖A ξ‖^2) (τ • v)
  have hHi : Integrable H (ν.prod μ) := by
    apply (integrable_prod_iff hHm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun τ => hAi.1.comp_add_right (τ • v)),?_⟩
    simpa only [hshift] using
      (integrable_const (∫ ξ,‖A ξ‖^2 ∂μ) : Integrable _ ν)
  have hG : Integrable (fun ξ => ∫ τ,H (τ,ξ) ∂ν) μ := hHi.integral_prod_right
  have hc : Continuous (D.correctedMatrix l γ z) :=
    actual_primary_corrected_matrix_continuous hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ hl γ z
  have hFm : Measurable F := ((hc.measurable.comp
    (measurable_id.add measurable_const)).sub hc.measurable).norm.pow_const 2
  have hFG : ∀ᵐ ξ ∂μ,F ξ≤∫ τ,H (τ,ξ) ∂ν := by
    filter_upwards [hHi.prod_left_ae,primary_gradientLiftWeight_ae_ne_one hK e he] with ξ hξ hbranch
    have hAsm : AEStronglyMeasurable (fun τ : ℝ => A (ξ+τ • v)) ν :=
      (hAm.comp (measurable_const.add (measurable_id.smul measurable_const))).aestronglyMeasurable
    have hline : Integrable (fun τ : ℝ => A (ξ+τ • v)) ν :=
      (hξ.add (integrable_const 1)).mono' hAsm (Eventually.of_forall fun τ => by
        change ‖A (ξ+τ • v)‖≤‖A (ξ+τ • v)‖^2+1
        nlinarith only [sq_nonneg (‖A (ξ+τ • v)‖-1/2)])
    have hi : IntervalIntegrable (fun τ : ℝ => A (ξ+τ • v)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hline
    have hi2 : IntervalIntegrable (fun τ : ℝ => ‖A (ξ+τ • v)‖^2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hξ
    have hFTC := actual_primary_corrected_matrix_line_integral hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ hl γ hz ξ v hbranch
        (by norm_num : (0:ℝ)≤1) hi
    dsimp only at hFTC
    simp only [one_smul,zero_smul,add_zero] at hFTC
    have hh := unitInterval_integral_norm_sq_le hi hi2
    rw [hFTC] at hh
    simpa only [F,H,ν,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)] using! hh
  have hFi : Integrable F μ := hG.mono' hFm.aestronglyMeasurable (hFG.mono fun ξ hξ => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hξ)
  refine ⟨hFi,(integral_mono_ae hFi hG hFG).trans ?_⟩
  have heq : (∫ ξ,∫ τ,H (τ,ξ) ∂ν ∂μ)=(∫ ξ,‖A ξ‖^2 ∂μ) := by
    rw [← integral_prod_symm H hHi,integral_prod H hHi]
    have hpoint (τ : ℝ) : (∫ ξ,H (τ,ξ) ∂μ)=(∫ ξ,‖A ξ‖^2 ∂μ) :=
      integral_add_right_eq_self (fun ξ => ‖A ξ‖^2) (τ • v)
    simp only [hpoint]
    simp [ν,measureReal_def,Real.volume_Ioc]
  rw [heq]
  exact hAi.2

end HighDimPolya

end
end

/-! ## Complete second and fourth translation mass of the matrix

The fourth derivative mass and the line FTC are consumed
through Fubini. Large displacements use the same matrix's primary
mass. Both powers retain min(1,norm(v)^k) and uniform index decay.
The other real base translations remain frozen at zero.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

lemma unitInterval_integral_norm_fourth_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F}
    (hf : IntervalIntegrable f volume 0 1)
    (hf2 : IntervalIntegrable (fun x => ‖f x‖^2) volume 0 1)
    (hf4 : IntervalIntegrable (fun x => ‖f x‖^4) volume 0 1) :
    ‖∫ x in (0:ℝ)..1,f x‖^4≤∫ x in (0:ℝ)..1,‖f x‖^4 := by
  have hh := unitInterval_integral_norm_sq_le hf hf2
  have hpow := pow_le_pow_left₀ (sq_nonneg ‖∫ x in (0:ℝ)..1,f x‖) hh 2
  have hsq : IntervalIntegrable (fun x => (‖f x‖^2)^2) volume 0 1 := by
    simpa only [← pow_mul,Nat.reduceMul] using hf4
  have hcs := unitInterval_integral_sq_le hf2 hsq
  convert hpow.trans hcs using 1 <;> simp only [← pow_mul,Nat.reduceMul]

set_option maxHeartbeats 750000 in
/-- Complete actual corrected derivative fourth mass in every original
direction, with the norm fourth power restored by exact homogeneity. -/
theorem actual_primary_momentum_fourth_mass_all_vectors {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 8*(((0+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    Integrable (fun ξ => ‖D.correctedMomentumMatrix l γ z ξ v‖^4)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,‖D.correctedMomentumMatrix l γ z ξ v‖^4
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        ‖v‖^4*(radialWeylDensity (n+((J+1)+K))*
          primaryMomentumUniformFourthMassConstant ρ t l γ 0 0*
            Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  let u : Ambient (n+((J+1)+K)) := ‖v‖⁻¹ • v
  have hu : ‖u‖≤1 := by
    by_cases hv : v=0
    · simp only [u,hv,smul_zero,norm_zero]
      norm_num
    · exact (norm_smul_inv_norm hv).le
  have hvec : ‖v‖ • u=v := by
    by_cases hv : v=0
    · simp [u,hv]
    · dsimp only [u]
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]
  have hh := actual_primary_corrected_momentum_fourth_mass hn hK e he t 0 0 hscale
    hdim hretain hρ hρ' hσ hl γ hz u hu
  dsimp only at hh
  simp only [pow_zero,one_mul] at hh
  have hbound : (∫ ξ,‖D.correctedMomentumMatrix l γ z ξ u‖^4
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
    radialWeylDensity (n+((J+1)+K))*primaryMomentumUniformFourthMassConstant ρ t l γ 0 0*
      Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := hh.2.trans (by
    have hx := mul_le_mul_of_nonneg_left (primaryMomentumFourthMassConstant_decay J m hρ t hl γ 0 0)
      (radialWeylDensity_pos (by omega : 0<n+((J+1)+K))).le
    convert hx using 1 <;> ring)
  have heq : (fun ξ : Ambient (n+((J+1)+K)) =>
      ‖D.correctedMomentumMatrix l γ z ξ v‖^4)=
      fun ξ => ‖v‖^4*‖D.correctedMomentumMatrix l γ z ξ u‖^4 := by
    funext ξ
    conv_lhs => rw [← hvec,D.correctedMomentumMatrix_smul,norm_smul]
    rw [Real.norm_of_nonneg (norm_nonneg v),mul_pow]
  rw [heq]
  refine ⟨hh.1.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbound (by positivity : 0≤‖v‖^4)

set_option maxHeartbeats 1400000 in
/-- Complete actual matrix translation with fourth mass, preserving
the fourth power of the displacement and the primary index decay. -/
theorem actual_primary_matrix_translation_fourth_small {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 8*(((0+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    Integrable (fun ξ => ‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^4)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^4
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        ‖v‖^4*(radialWeylDensity (n+((J+1)+K))*
          primaryMomentumUniformFourthMassConstant ρ t l γ 0 0*
            Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  let μ := angularFrequencyMeasure (n+((J+1)+K))
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let A := fun ξ : Ambient (n+((J+1)+K)) => D.correctedMomentumMatrix l γ z ξ v
  let H := fun p : ℝ × Ambient (n+((J+1)+K)) => ‖A (p.2+p.1 • v)‖^4
  let F := fun ξ : Ambient (n+((J+1)+K)) =>
    ‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^4
  have hb : Continuous D.b := (contDiff_primaryAmbientMainWeight e he m ρ σ (s := 1)).continuous
  have hAm : Measurable A := D.measurable_correctedMomentumMatrix hb l γ z v
  have hAi := actual_primary_momentum_fourth_mass_all_vectors hn hK e he t hscale
    hdim hretain hρ hρ' hσ hl γ hz v
  dsimp only at hAi
  have hHm : Measurable H :=
    (hAm.comp (measurable_snd.add (measurable_fst.smul measurable_const))).norm.pow_const 4
  have hshift (τ : ℝ) : (∫ ξ,‖H (τ,ξ)‖ ∂μ)=(∫ ξ,‖A ξ‖^4 ∂μ) := by
    simp only [H,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    exact integral_add_right_eq_self (fun ξ => ‖A ξ‖^4) (τ • v)
  have hHi : Integrable H (ν.prod μ) := by
    apply (integrable_prod_iff hHm.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall (fun τ => hAi.1.comp_add_right (τ • v)),?_⟩
    simpa only [hshift] using
      (integrable_const (∫ ξ,‖A ξ‖^4 ∂μ) : Integrable _ ν)
  have hG : Integrable (fun ξ => ∫ τ,H (τ,ξ) ∂ν) μ := hHi.integral_prod_right
  have hc : Continuous (D.correctedMatrix l γ z) :=
    actual_primary_corrected_matrix_continuous hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ hl γ z
  have hFm : Measurable F := ((hc.measurable.comp
    (measurable_id.add measurable_const)).sub hc.measurable).norm.pow_const 4
  have hFG : ∀ᵐ ξ ∂μ,F ξ≤∫ τ,H (τ,ξ) ∂ν := by
    filter_upwards [hHi.prod_left_ae,primary_gradientLiftWeight_ae_ne_one hK e he] with ξ hξ hbranch
    have hAsm : AEStronglyMeasurable (fun τ : ℝ => A (ξ+τ • v)) ν :=
      (hAm.comp (measurable_const.add (measurable_id.smul measurable_const))).aestronglyMeasurable
    have hline : Integrable (fun τ : ℝ => A (ξ+τ • v)) ν :=
      (hξ.add (integrable_const 1)).mono' hAsm (Filter.Eventually.of_forall fun τ => by
        change ‖A (ξ+τ • v)‖≤‖A (ξ+τ • v)‖^4+1
        nlinarith only [sq_nonneg (‖A (ξ+τ • v)‖-1/2),
          sq_nonneg (‖A (ξ+τ • v)‖^2-1/2)])
    have hline2 : Integrable (fun τ : ℝ => ‖A (ξ+τ • v)‖^2) ν :=
      (hξ.add (integrable_const 1)).mono' (hAsm.norm.pow 2) (Filter.Eventually.of_forall fun τ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        change ‖A (ξ+τ • v)‖^2≤‖A (ξ+τ • v)‖^4+1
        nlinarith only [sq_nonneg (‖A (ξ+τ • v)‖^2-1/2)])
    have hi : IntervalIntegrable (fun τ : ℝ => A (ξ+τ • v)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hline
    have hi2 : IntervalIntegrable (fun τ : ℝ => ‖A (ξ+τ • v)‖^2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hline2
    have hi4 : IntervalIntegrable (fun τ : ℝ => ‖A (ξ+τ • v)‖^4) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hξ
    have hFTC := actual_primary_corrected_matrix_line_integral hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ hl γ hz ξ v hbranch
        (by norm_num : (0:ℝ)≤1) hi
    dsimp only at hFTC
    simp only [one_smul,zero_smul,add_zero] at hFTC
    have hh := unitInterval_integral_norm_fourth_le hi hi2 hi4
    rw [hFTC] at hh
    simpa only [F,H,ν,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)] using! hh
  have hFi : Integrable F μ := hG.mono' hFm.aestronglyMeasurable (hFG.mono fun ξ hξ => by
    rw [Real.norm_of_nonneg (by positivity : 0≤‖D.correctedMatrix l γ z (ξ+v)-
      D.correctedMatrix l γ z ξ‖^4)]
    exact hξ)
  refine ⟨hFi,(integral_mono_ae hFi hG hFG).trans ?_⟩
  have heq : (∫ ξ,∫ τ,H (τ,ξ) ∂ν ∂μ)=(∫ ξ,‖A ξ‖^4 ∂μ) := by
    rw [← integral_prod_symm H hHi,integral_prod H hHi]
    have hpoint (τ : ℝ) : (∫ ξ,H (τ,ξ) ∂μ)=(∫ ξ,‖A ξ‖^4 ∂μ) :=
      integral_add_right_eq_self (fun ξ => ‖A ξ‖^4) (τ • v)
    simp only [hpoint]
    simp [ν,measureReal_def,Real.volume_Ioc]
  rw [heq]
  exact hAi.2

lemma norm_sub_primary_power_le {F : Type*} [NormedAddCommGroup F]
    (a b : F) {k : ℕ} (hk : k=2 ∨ k=4) :
    ‖a-b‖^k≤(2:ℝ)^k*(‖a‖^k+‖b‖^k) := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) k
  apply hh.trans
  rcases hk with rfl | rfl
  · nlinarith only [sq_nonneg (‖a‖-‖b‖),sq_nonneg ‖a‖,sq_nonneg ‖b‖]
  · have hp := real_add_fourth_le ‖a‖ ‖b‖
    nlinarith only [hp,show 0≤‖a‖^4 by positivity,show 0≤‖b‖^4 by positivity]

set_option maxHeartbeats 1000000 in
/-- Large translations of the matrix, with second/fourth
powers bounded by their already proved unshifted primary mass. -/
theorem actual_primary_matrix_translation_power_large {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 8*(((0+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ z : ℂ) (v : Ambient (n+((J+1)+K)))
    {k : ℕ} (hk : k=2 ∨ k=4) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    Integrable (fun ξ => ‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^k)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^k
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        (2:ℝ)^(k+1)*(radialWeylDensity (n+((J+1)+K))*
          primaryCorrectedFrameMassConstant t 0 0 k γ*
            Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4)) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  let μ := angularFrequencyMeasure (n+((J+1)+K))
  let F := fun ξ : Ambient (n+((J+1)+K)) =>
    ‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^k
  let G := fun ξ : Ambient (n+((J+1)+K)) =>
    (2:ℝ)^k*(‖D.correctedMatrix l γ z (ξ+v)‖^k+‖D.correctedMatrix l γ z ξ‖^k)
  have hk1 : 1≤k := by rcases hk with rfl | rfl <;> omega
  have hk4 : (k:ℝ)≤4 := by rcases hk with rfl | rfl <;> norm_num
  have hscale₀ : 8*((0:ℝ)+4*(k:ℝ)/profileRatio t)≤K := by
    have hx := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk4 (by norm_num : (0:ℝ)≤4)) (profileRatio_pos t).le
    norm_num at hscale hx ⊢
    linarith only [hscale,hx]
  have hbase := actual_primary_corrected_matrix_power_mass (m := m) hn hK e he t 0 0 hk1
    (by simpa only [Nat.cast_zero] using hscale₀) hdim hretain hρ hρ' hσ hl γ z
  dsimp only at hbase
  simp only [pow_zero,one_mul] at hbase
  have hGi : Integrable G μ :=
    ((hbase.1.comp_add_right v).add hbase.1).const_mul ((2:ℝ)^k)
  have hc : Continuous (D.correctedMatrix l γ z) :=
    actual_primary_corrected_matrix_continuous hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ hl γ z
  have hFm : Measurable F :=
    ((hc.measurable.comp (measurable_id.add measurable_const)).sub hc.measurable).norm.pow_const k
  have hFG (ξ : Ambient (n+((J+1)+K))) : F ξ≤G ξ :=
    norm_sub_primary_power_le _ _ hk
  have hFi : Integrable F μ := hGi.mono' hFm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
      exact hFG ξ)
  have hcmp := integral_mono hFi hGi hFG
  dsimp only [G] at hcmp
  have hsum := integral_add (hbase.1.comp_add_right v) hbase.1
  rw [integral_const_mul,hsum,
    integral_add_right_eq_self (fun ξ => ‖D.correctedMatrix l γ z ξ‖^k) v] at hcmp
  refine ⟨hFi,hcmp.trans ?_⟩
  have hx := mul_le_mul_of_nonneg_left (add_le_add hbase.2 hbase.2)
    (by positivity : 0≤(2:ℝ)^k)
  convert hx using 1; rw [pow_succ]; ring

def primaryMatrixTranslationMassConstant (ρ t l : ℝ) (γ : ℂ) (k : ℕ) : ℝ :=
  (if k=2 then primaryMomentumUniformSecondMassConstant ρ t l γ 0 0
    else primaryMomentumUniformFourthMassConstant ρ t l γ 0 0)+
      (2:ℝ)^(k+1)*primaryCorrectedFrameMassConstant t 0 0 k γ

lemma primaryMomentumUniformSecondMassConstant_nonneg (ρ t l : ℝ) (γ : ℂ) (M N : ℕ) :
    0≤primaryMomentumUniformSecondMassConstant ρ t l γ M N := by
  unfold primaryMomentumUniformSecondMassConstant
  positivity [primaryMomentumIndexConstant_nonneg,primaryPowerMassConstant_nonneg t (M+2) (N+2) 2,
    primaryPowerMassConstant_nonneg t M N 2,primaryFullDirectionalMassConstant_nonneg t M N 2]

lemma primaryMomentumUniformFourthMassConstant_nonneg (ρ t l : ℝ) (γ : ℂ) (M N : ℕ) :
    0≤primaryMomentumUniformFourthMassConstant ρ t l γ M N := by
  unfold primaryMomentumUniformFourthMassConstant
  positivity [primaryMomentumIndexConstant_nonneg,primaryPowerMassConstant_nonneg t (M+4) (N+4) 4,
    primaryFullDirectionalMassConstant_nonneg t M N 4]

set_option maxHeartbeats 1100000 in
/-- The complete actual second and fourth translation estimates,
combining small displacements with the matrix's primary mass.
The constant contains no n,J,K,m,z,v. -/
theorem actual_primary_matrix_translation_power_uniform {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 8*(((0+4:ℕ):ℝ)+16/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) {k : ℕ} (hk : k=2 ∨ k=4) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
    Integrable (fun ξ => ‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^k)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^k
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        radialWeylDensity (n+((J+1)+K))*primaryMatrixTranslationMassConstant ρ t l γ k*
          Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)*min 1 (‖v‖^k) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth hscale) hρ hρ' hσ
  let w := radialWeylDensity (n+((J+1)+K))
  let Δ := Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)
  let U := if k=2 then primaryMomentumUniformSecondMassConstant ρ t l γ 0 0
    else primaryMomentumUniformFourthMassConstant ρ t l γ 0 0
  let P := primaryCorrectedFrameMassConstant t 0 0 k γ
  let C := primaryMatrixTranslationMassConstant ρ t l γ k
  have hw : 0≤w := (radialWeylDensity_pos (by omega)).le
  have hU : 0≤U := by
    dsimp only [U]
    split
    · exact primaryMomentumUniformSecondMassConstant_nonneg _ _ _ _ _ _
    · exact primaryMomentumUniformFourthMassConstant_nonneg _ _ _ _ _ _
  have hP : 0≤P := primaryCorrectedFrameMassConstant_nonneg _ _ _ _ _
  have hsmall : (∫ ξ,‖D.correctedMatrix l γ z (ξ+v)-D.correctedMatrix l γ z ξ‖^k
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤‖v‖^k*(w*U*Δ) := by
    rcases hk with rfl | rfl
    · have hx := actual_primary_matrix_translation_second_small hn hK e he t hscale
        hdim hretain hρ hρ' hσ hl γ hz v
      dsimp only at hx
      simpa only [U,ite_eq_left rfl,w,Δ] using! hx.2
    · have hx := actual_primary_matrix_translation_fourth_small hn hK e he t hscale
        hdim hretain hρ hρ' hσ hl γ hz v
      dsimp only at hx
      simpa only [U,ite_eq_right (by norm_num : (4:ℕ)≠2),w,Δ] using! hx.2
  have hlarge := actual_primary_matrix_translation_power_large (m := m) hn hK e he t hscale
    hdim hretain hρ hρ' hσ hl γ z v hk
  dsimp only at hlarge
  have hfast : Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4)≤Δ := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hmid : (2:ℝ)^(k+1)*(w*P*Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4))≤
      w*((2:ℝ)^(k+1)*P)*Δ := by
    have hx := mul_le_mul_of_nonneg_left hfast
      (show 0≤(2:ℝ)^(k+1)*w*P by positivity)
    convert hx using 1 <;> ring
  have hUC : U≤C := by
    change U≤U+(2:ℝ)^(k+1)*P
    exact le_add_of_nonneg_right (by positivity)
  have hPC : (2:ℝ)^(k+1)*P≤C := by
    change (2:ℝ)^(k+1)*P≤U+(2:ℝ)^(k+1)*P
    exact le_add_of_nonneg_left hU
  have hUfull : w*U*Δ≤w*C*Δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUC hw) (Real.exp_pos _).le
  have hPfull : w*((2:ℝ)^(k+1)*P)*Δ≤w*C*Δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPC hw) (Real.exp_pos _).le
  refine ⟨hlarge.1,?_⟩
  by_cases hv : ‖v‖^k≤1
  · rw [min_eq_right hv]
    exact hsmall.trans ((mul_le_mul_of_nonneg_left hUfull
      (pow_nonneg (norm_nonneg _) k)).trans_eq (by dsimp only [w,C,Δ]; ring))
  · rw [min_eq_left (le_of_not_ge hv),mul_one]
    exact hlarge.2.trans (hmid.trans hPfull)

end HighDimPolya

end
end
