/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Refinement.Sectors
import Mathlib.Tactic

/-! # Principal logarithms and real filters -/

/-! ## A concrete principal logarithm on the resolvent ray

The logarithm is an operator integral on the unit interval. Its inverse
is the ring inverse, proved to be an inverse on the entire ray.
The scalar formula is the principal `Complex.log`, including the zero
eigenvalue. No logarithm, trace, or spectral estimate is a premise.
This module does not assert a trace formula for nonnormal operators.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def logRayDenominator (X : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  1-(t:ℂ) • X

def LogRayRegular (X : H →L[ℂ] H) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, IsUnit (logRayDenominator X t)

def logRayInverse (X : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  Ring.inverse (logRayDenominator X t)

def logRayIntegrand (X : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  -X*logRayInverse X t

/-- The canonical integral for the principal logarithm of `1-X`.
Theorems below establish ray regularity and principal scalar fidelity. -/
def principalRayLog (X : H →L[ℂ] H) : H →L[ℂ] H :=
  ∫ t in (0:ℝ)..1,logRayIntegrand X t

lemma logRayInverse_continuousOn (X : H →L[ℂ] H) (h : LogRayRegular X) :
    ContinuousOn (logRayInverse X) (Icc (0:ℝ) 1) := by
  intro t ht
  have hi : ContinuousAt Ring.inverse (logRayDenominator X t) := by
    rw [← (h t ht).unit_spec]
    exact NormedRing.inverse_continuousAt _
  exact hi.comp_continuousWithinAt (by
    unfold logRayDenominator
    fun_prop)

lemma logRayIntegrand_continuousOn (X : H →L[ℂ] H) (h : LogRayRegular X) :
    ContinuousOn (logRayIntegrand X) (Icc (0:ℝ) 1) :=
  continuousOn_const.mul (logRayInverse_continuousOn X h)

lemma logRayIntegrand_intervalIntegrable (X : H →L[ℂ] H) (h : LogRayRegular X) :
    IntervalIntegrable (logRayIntegrand X) volume 0 1 :=
  (logRayIntegrand_continuousOn X h).intervalIntegrable_of_Icc (by norm_num)

omit [CompleteSpace H] in
lemma logRayInverse_mul (X : H →L[ℂ] H) (h : LogRayRegular X)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    logRayInverse X t*logRayDenominator X t=1 :=
  Ring.inverse_mul_cancel _ (h t ht)

omit [CompleteSpace H] in
lemma logRayDenominator_mul (X : H →L[ℂ] H) (h : LogRayRegular X)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    logRayDenominator X t*logRayInverse X t=1 :=
  Ring.mul_inverse_cancel _ (h t ht)

omit [CompleteSpace H] in
/-- Positive real resolvents establish every inverse needed in the
logarithm, including `t=0`. This is used on the primary operators. -/
theorem logRayRegular_of_positive_resolvent (M : H →L[ℂ] H) {a : ℝ} (ha : 0<a)
    (hM : ∀ s : ℝ,0<s → (s:ℂ) ∈ resolventSet ℂ M) :
    LogRayRegular ((a:ℂ)⁻¹ • M) := by
  intro t ht
  by_cases ht0 : t=0
  · simp [logRayDenominator,ht0]
  have htpos : 0<t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let k : ℂ := ((a/t:ℝ):ℂ)
  have hk : k≠0 := Complex.ofReal_ne_zero.mpr (div_pos ha htpos).ne'
  have hu : IsUnit (k • (1:H →L[ℂ] H)-M) := by
    have hr := hM (a/t) (div_pos ha htpos)
    change IsUnit (algebraMap ℂ (H →L[ℂ] H) k-M) at hr
    simpa only [Algebra.algebraMap_eq_smul_one] using hr
  have hs := IsUnit.smul (Units.mk0 k hk)⁻¹ hu
  have he : k⁻¹=(t:ℂ)*(a:ℂ)⁻¹ := by
    dsimp only [k]
    rw [Complex.ofReal_div,inv_div,div_eq_mul_inv]
  change IsUnit (k⁻¹ • (k • (1:H →L[ℂ] H)-M)) at hs
  rw [smul_sub,inv_smul_smul₀ hk,he] at hs
  simpa only [logRayDenominator,smul_smul] using hs

omit [CompleteSpace H] in
lemma logRayDenominator_eigenvector (X : H →L[ℂ] H) {v : H} {w : ℂ}
    (hv : X v=w • v) (t : ℝ) :
    logRayDenominator X t v=(1-(t:ℂ)*w) • v := by
  simp only [logRayDenominator,sub_apply,one_apply_eq_self,smul_apply,hv,
    smul_smul,sub_smul,one_smul]

omit [CompleteSpace H] in
lemma logRayInverse_eigenvector (X : H →L[ℂ] H) (h : LogRayRegular X)
    {v : H} {w : ℂ} (hv : X v=w • v)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hw : 1-(t:ℂ)*w≠0) :
    logRayInverse X t v=(1-(t:ℂ)*w)⁻¹ • v := by
  have he := congrArg (fun T : H →L[ℂ] H => T ((1-(t:ℂ)*w)⁻¹ • v))
    (logRayInverse_mul X h ht)
  change logRayInverse X t
      (logRayDenominator X t ((1-(t:ℂ)*w)⁻¹ • v))=(1-(t:ℂ)*w)⁻¹ • v at he
  simp only [map_smul,logRayDenominator_eigenvector X hv,
    smul_smul,inv_mul_cancel₀ hw,one_smul] at he
  exact he

/-- The operator integral acts by the principal complex log
on every eigenvector. The proof uses the principal scalar integral
identity, not an arbitrary branch selected from the exponential. -/
theorem principalRayLog_eigenvector (X : H →L[ℂ] H) (h : LogRayRegular X)
    {v : H} {w : ℂ} (hv : X v=w • v) (hw : 1-w ∈ Complex.slitPlane) :
    principalRayLog X v=Complex.log (1-w) • v := by
  have hs : ∀ t ∈ Icc (0:ℝ) 1,1-(t:ℂ)*w≠0 := by
    intro t ht
    apply Complex.slitPlane_ne_zero
    have hw' : 1+(-w) ∈ Complex.slitPlane := by simpa only [sub_eq_add_neg] using hw
    simpa only [Complex.real_smul,sub_eq_add_neg,
      mul_neg] using
      StarConvex.add_smul_mem Complex.starConvex_one_slitPlane hw' ht.1 ht.2
  have hi : IntervalIntegrable (fun t : ℝ => (1-(t:ℂ)*w)⁻¹) volume 0 1 := by
    exact (ContinuousOn.inv₀ (by fun_prop) hs).intervalIntegrable_of_Icc (by norm_num)
  rw [principalRayLog,ContinuousLinearMap.intervalIntegral_apply
    (logRayIntegrand_intervalIntegrable X h) v]
  have he : (fun t : ℝ => logRayIntegrand X t v)=ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
      (fun t : ℝ => (-w*(1-(t:ℂ)*w)⁻¹) • v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change (-X) (logRayInverse X t v)=_
    rw [neg_apply,logRayInverse_eigenvector X h hv ⟨ht.1.le,ht.2⟩
      (hs t ⟨ht.1.le,ht.2⟩),map_smul,hv,smul_smul,← neg_smul]
    congr 1
    ring
  rw [intervalIntegral.integral_congr_ae_restrict
      (by simpa only [uIoc_of_le (by norm_num : (0:ℝ)≤1)] using he),
    intervalIntegral.integral_smul_const,intervalIntegral.integral_const_mul]
  have hlog : Complex.log (1-w)= -w*∫ t in (0:ℝ)..1,(1-(t:ℂ)*w)⁻¹ := by
    simpa only [sub_eq_add_neg,Complex.real_smul,mul_neg] using
      Complex.log_eq_integral (z := -w) hw
  rw [hlog]

omit [CompleteSpace H] in
@[simp] theorem principalRayLog_zero :
    principalRayLog (0:H →L[ℂ] H)=0 := by
  simp [principalRayLog,logRayIntegrand]

end HighDimPolya

end
end

/-! ## The compression difference of the principal ray logarithm

This is the difference of two concrete operator logarithms. Its
integrand is identified with the relative resolvent at `a/t`.
The identity terms cancel on the original source Hilbert space.
No trace formula or estimate is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def isometricCompressionMap (U : H →ₗᵢ[ℂ] G) :
    (G →L[ℂ] G) →L[ℂ] (H →L[ℂ] H) :=
  (compL ℂ H G H (adjoint U.toContinuousLinearMap)).comp
    ((compL ℂ H G G).flip U.toContinuousLinearMap)

@[simp] lemma isometricCompressionMap_apply (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) :
    isometricCompressionMap U M=isometricCompression U M := rfl

@[simp] lemma isometricCompression_one (U : H →ₗᵢ[ℂ] G) :
    isometricCompression U (1:G →L[ℂ] G)=1 := by
  ext v
  exact isometric_inclusion_adjoint_left_inverse U v

lemma isometricCompression_smul (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) (z : ℂ) :
    isometricCompression U (z • M)=z • isometricCompression U M :=
  (isometricCompressionMap U).map_smul z M

lemma isometricCompression_sub (U : H →ₗᵢ[ℂ] G) (M N : G →L[ℂ] G) :
    isometricCompression U (M-N)=isometricCompression U M-isometricCompression U N :=
  (isometricCompressionMap U).map_sub M N

omit [CompleteSpace G] in
lemma logRayInverse_eq_resolvent (M : G →L[ℂ] G) {a t : ℝ}
    (ha : 0<a) (ht : 0<t) :
    logRayInverse ((a:ℂ)⁻¹ • M) t=((a/t:ℝ):ℂ) • resolvent M ((a/t:ℝ):ℂ) := by
  let k : ℂ := ((a/t:ℝ):ℂ)
  have hk : k≠0 := Complex.ofReal_ne_zero.mpr (div_pos ha ht).ne'
  have he : k⁻¹=(t:ℂ)*(a:ℂ)⁻¹ := by
    dsimp only [k]
    rw [Complex.ofReal_div,inv_div,div_eq_mul_inv]
  have h := (spectrum.units_smul_resolvent_self (r := Units.mk0 k hk) (a := M)).symm
  simpa only [logRayInverse,logRayDenominator,resolvent,
    Algebra.algebraMap_eq_smul_one,one_smul,Units.smul_def,Units.val_inv_eq_inv_val,
    Units.val_mk0,he,smul_smul] using h

omit [CompleteSpace G] in
lemma logRayIntegrand_eq_resolvent (M : G →L[ℂ] G) {a t : ℝ}
    (ha : 0<a) (ht : 0<t) (hM : ((a/t:ℝ):ℂ) ∈ resolventSet ℂ M) :
    logRayIntegrand ((a:ℂ)⁻¹ • M) t=
      ((1/t:ℝ):ℂ) • (1:G →L[ℂ] G)-
        ((a/t^2:ℝ):ℂ) • resolvent M ((a/t:ℝ):ℂ) := by
  let k : ℂ := ((a/t:ℝ):ℂ)
  let R := resolvent M k
  have hi := operator_resolvent_right_inverse M hM
  change (k • (1:G →L[ℂ] G)-M)*R=1 at hi
  rw [sub_mul,smul_mul_assoc,one_mul] at hi
  have hMR : M*R=k • R-1 := by
    calc M*R=k • R-(k • R-M*R) := by abel
      _ = _ := by rw [hi]
  have hc : (-(a:ℂ)⁻¹)*k= -((1/t:ℝ):ℂ) := by
    dsimp only [k]
    simp only [Complex.ofReal_div,Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr ha.ne',Complex.ofReal_ne_zero.mpr ht.ne']
  have hc' : -((1/t:ℝ):ℂ)*k= -((a/t^2:ℝ):ℂ) := by
    dsimp only [k]
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow]
    ring
  unfold logRayIntegrand
  rw [logRayInverse_eq_resolvent M ha ht]
  change -((a:ℂ)⁻¹ • M)*(k • R)=_
  rw [← neg_smul,smul_mul_smul,hc,hMR,smul_sub,smul_smul,hc']
  module

def relativeRayLogIntegrand (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) (a t : ℝ) :
    H →L[ℂ] H :=
  logRayIntegrand ((a:ℂ)⁻¹ • isometricCompression U M) t-
    isometricCompression U (logRayIntegrand ((a:ℂ)⁻¹ • M) t)

def relativePrincipalRayLog (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) (a : ℝ) :
    H →L[ℂ] H :=
  principalRayLog ((a:ℂ)⁻¹ • isometricCompression U M)-
    isometricCompression U (principalRayLog ((a:ℂ)⁻¹ • M))

lemma relativeRayLogIntegrand_eq_resolvent (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    {a t : ℝ} (ha : 0<a) (ht : 0<t)
    (hM : ((a/t:ℝ):ℂ) ∈ resolventSet ℂ M)
    (hC : ((a/t:ℝ):ℂ) ∈ resolventSet ℂ (isometricCompression U M)) :
    relativeRayLogIntegrand U M a t=
      -((a/t^2:ℝ):ℂ) • relativeCompressionResolvent U M ((a/t:ℝ):ℂ) := by
  unfold relativeRayLogIntegrand
  rw [logRayIntegrand_eq_resolvent _ ha ht hC,logRayIntegrand_eq_resolvent _ ha ht hM,
    isometricCompression_sub,isometricCompression_smul,isometricCompression_smul,
    isometricCompression_one]
  change _= -((a/t^2:ℝ):ℂ) •
    (resolvent (isometricCompression U M) ((a/t:ℝ):ℂ)-
      isometricCompression U (resolvent M ((a/t:ℝ):ℂ)))
  module

theorem relativePrincipalRayLog_eq_integral (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    {a : ℝ} (hM : LogRayRegular ((a:ℂ)⁻¹ • M))
    (hC : LogRayRegular ((a:ℂ)⁻¹ • isometricCompression U M)) :
    relativePrincipalRayLog U M a=∫ t in (0:ℝ)..1,relativeRayLogIntegrand U M a t := by
  have hiM := logRayIntegrand_intervalIntegrable _ hM
  have hiC := logRayIntegrand_intervalIntegrable _ hC
  have hiUM : IntervalIntegrable
      (fun t => isometricCompression U (logRayIntegrand ((a:ℂ)⁻¹ • M) t)) volume 0 1 :=
    ⟨(isometricCompressionMap U).integrable_comp hiM.1,
      (isometricCompressionMap U).integrable_comp hiM.2⟩
  unfold relativePrincipalRayLog relativeRayLogIntegrand principalRayLog
  rw [intervalIntegral.integral_sub hiC hiUM]
  change _= _-(∫ t in (0:ℝ)..1,
    isometricCompressionMap U (logRayIntegrand ((a:ℂ)⁻¹ • M) t))
  rw [(isometricCompressionMap U).intervalIntegral_comp_comm hiM]
  rfl

@[simp] lemma relativeRayLogIntegrand_zero (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    (a : ℝ) : relativeRayLogIntegrand U M a 0=0 := by
  simp only [relativeRayLogIntegrand,logRayIntegrand,logRayInverse,logRayDenominator,
    Complex.ofReal_zero,zero_smul,sub_zero,Ring.inverse_one,mul_one,
    ← neg_smul,isometricCompression_smul,sub_self]

lemma relativeRayLogIntegrand_continuousOn (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G)
    {a : ℝ} (hM : LogRayRegular ((a:ℂ)⁻¹ • M))
    (hC : LogRayRegular ((a:ℂ)⁻¹ • isometricCompression U M)) :
    ContinuousOn (relativeRayLogIntegrand U M a) (Icc (0:ℝ) 1) :=
  (logRayIntegrand_continuousOn _ hC).sub
    ((isometricCompressionMap U).continuous.comp_continuousOn
      (logRayIntegrand_continuousOn _ hM))

/-- Fixed Hilbert--Schmidt factors for the log integrand.
The factor `t/a²` makes the cancellation at zero explicit. -/
theorem relativeRayLogIntegrand_fixed_HS_factor (U : H →ₗᵢ[ℂ] G)
    (M : G →L[ℂ] G) {a : ℝ} (ha : 0<a)
    (hM : ∀ s : ℝ,0<s → (s:ℂ) ∈ resolventSet ℂ M)
    (hC : ∀ s : ℝ,0<s → (s:ℂ) ∈ resolventSet ℂ (isometricCompression U M))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    relativeRayLogIntegrand U M a t=
      ((t/a^2:ℝ):ℂ) •
        (logRayInverse ((a:ℂ)⁻¹ • isometricCompression U M) t).comp
          ((adjoint (compressionOffDiagonal U (adjoint M))).comp
            ((logRayInverse ((a:ℂ)⁻¹ • M) t).comp
              ((compressionOffDiagonal U M).comp
                (logRayInverse ((a:ℂ)⁻¹ • isometricCompression U M) t)))) := by
  by_cases ht0 : t=0
  · simp [ht0]
  have htpos : 0<t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let k : ℂ := ((a/t:ℝ):ℂ)
  have hk : k≠0 := Complex.ofReal_ne_zero.mpr (div_pos ha htpos).ne'
  have hR : resolvent M k=k⁻¹ • logRayInverse ((a:ℂ)⁻¹ • M) t := by
    rw [logRayInverse_eq_resolvent M ha htpos,inv_smul_smul₀ hk]
  have hA : resolvent (isometricCompression U M) k=
      k⁻¹ • logRayInverse ((a:ℂ)⁻¹ • isometricCompression U M) t := by
    rw [logRayInverse_eq_resolvent _ ha htpos,inv_smul_smul₀ hk]
  rw [relativeRayLogIntegrand_eq_resolvent U M ha htpos
    (hM (a/t) (div_pos ha htpos)) (hC (a/t) (div_pos ha htpos)),
    relativeCompressionResolvent_fixed_HS_factor U M
      (hM (a/t) (div_pos ha htpos)) (hC (a/t) (div_pos ha htpos))]
  change -((a/t^2:ℝ):ℂ) •
    (-(resolvent (isometricCompression U M) k).comp
      ((adjoint (compressionOffDiagonal U (adjoint M))).comp
        ((resolvent M k).comp
          ((compressionOffDiagonal U M).comp
            (resolvent (isometricCompression U M) k)))))=_
  rw [neg_smul_neg,hR,hA]
  simp only [smul_comp,comp_smul,smul_smul]
  congr 1
  dsimp only [k]
  simp only [Complex.ofReal_div,Complex.ofReal_pow,inv_div]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne',Complex.ofReal_ne_zero.mpr htpos.ne']

end HighDimPolya

end
end

/-! ## Paired Finite Sector Resolvent -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

section
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem isometricCompression_signed_sector (V : H →ₗᵢ[ℂ] G) (U : G →L[ℂ] G)
    (sign : ℝ) {rate : ℝ} (hrate : 0≤rate)
    (hsector : ∀ v, rate*‖U v‖^2≤ -sign*(⟪v,U v⟫_ℂ).im)
    (hstrict : ∀ v ≠ 0, 0 < -sign*(⟪v,U v⟫_ℂ).im) :
    let W := isometricCompression V U
    (∀ v, rate*‖W v‖^2≤ -sign*(⟪v,W v⟫_ℂ).im) ∧
      ∀ v ≠ 0, 0 < -sign*(⟪v,W v⟫_ℂ).im := by
  dsimp only
  constructor
  · intro v
    have hn : ‖isometricCompression V U v‖≤‖U (V v)‖ := by
      rw [isometricCompression_apply]
      calc
        _ ≤ ‖adjoint V.toContinuousLinearMap‖*‖U (V v)‖ :=
          (adjoint V.toContinuousLinearMap).le_opNorm _
        _ ≤ 1*‖U (V v)‖ :=
          mul_le_mul_of_nonneg_right (isometricAdjoint_norm_le V) (norm_nonneg _)
        _ = _ := one_mul _
    rw [isometricCompression_inner]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hrate).trans
      (hsector (V v))
  · intro v hv
    rw [isometricCompression_inner]
    apply hstrict
    intro hz
    exact hv (V.injective (hz.trans V.map_zero.symm))

private theorem section_isUnit [FiniteDimensional ℂ H] (A : H →L[ℂ] H)
    (hzero : ∀ v, A v=0 → v=0) : IsUnit A := by
  apply ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
  apply (LinearMap.isUnit_iff_ker_eq_bot _).mpr
  apply eq_bot_iff.mpr
  intro v hv
  exact hzero v (LinearMap.mem_ker.mp hv)

theorem finite_operator_inverse_of_signed_imaginary [FiniteDimensional ℂ H]
    (A : H →L[ℂ] H) (sign : ℝ) (hs : |sign|=1) {δ : ℝ} (hδ : 0<δ)
    (hcoercive : ∀ v, δ*‖v‖^2 ≤ sign*(⟪v,A v⟫_ℂ).im) :
    IsUnit A ∧ ‖Ring.inverse A‖≤δ⁻¹ := by
  have hnorm (v : H) : δ*‖v‖≤‖A v‖ := by
    by_cases hv : v=0
    · simp [hv]
    have hv' : 0<‖v‖ := norm_pos_iff.mpr hv
    have hh : δ*‖v‖^2≤‖v‖*‖A v‖ := calc
      _ ≤ sign*(⟪v,A v⟫_ℂ).im := hcoercive v
      _ ≤ |sign*(⟪v,A v⟫_ℂ).im| := le_abs_self _
      _ = |(⟪v,A v⟫_ℂ).im| := by rw [abs_mul,hs,one_mul]
      _ ≤ ‖⟪v,A v⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ _ := norm_inner_le_norm _ _
    apply (mul_le_mul_iff_of_pos_right hv').mp
    simpa only [pow_two,mul_assoc,mul_comm ‖v‖] using hh
  have hA : IsUnit A := section_isUnit A (fun v hv => by
    have hh := hnorm v
    rw [hv,norm_zero] at hh
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hh hδ) (norm_nonneg _)))
  refine ⟨hA,opNorm_le_bound _ (inv_nonneg.mpr hδ.le) ?_⟩
  intro v
  have he : A (Ring.inverse A v)=v := congrArg (fun T : H →L[ℂ] H => T v)
    (Ring.mul_inverse_cancel A hA)
  have hh := hnorm (Ring.inverse A v)
  rw [he] at hh
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using hh)

theorem pairedFiniteSector_resolvent [FiniteDimensional ℂ H]
    (U S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (sign : ℝ) (hs : |sign|=1)
    {rate l : ℝ} (hrate : 0<rate) (hl : 0<l)
    (hsector : ∀ v, rate*‖U v‖^2≤ -sign*(⟪v,U v⟫_ℂ).im)
    (hstrict : ∀ v ≠ 0, 0 < -sign*(⟪v,U v⟫_ℂ).im) :
    let A := (l:ℂ) • Ring.inverse U-S
    IsUnit U ∧ (∀ v, l*rate*‖v‖^2 ≤ sign*(⟪v,A v⟫_ℂ).im) ∧
      IsUnit A ∧ ‖Ring.inverse A‖≤(l*rate)⁻¹ := by
  let A := (l:ℂ) • Ring.inverse U-S
  have hU : IsUnit U := section_isUnit U (fun v hv => by
    by_contra hz
    have hh := hstrict v hz
    simp only [hv, inner_zero_right, Complex.zero_im, mul_zero, lt_self_iff_false] at hh)
  have hA (v : H) : l*rate*‖v‖^2 ≤ sign*(⟪v,A v⟫_ℂ).im := by
    let w := Ring.inverse U v
    have hv : U w=v := congrArg (fun T : H →L[ℂ] H => T v) (Ring.mul_inverse_cancel U hU)
    have hSreal : (⟪v,S v⟫_ℂ).im=0 := by
      have hsym : ⟪S v,v⟫_ℂ=⟪v,S v⟫_ℂ := (isSelfAdjoint_iff_isSymmetric.mp hS) v v
      have hh := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) v (S v))
      simp only [Complex.conj_im] at hh
      rw [hsym] at hh
      linarith only [hh]
    have him : (⟪v,w⟫_ℂ).im=-(⟪w,v⟫_ℂ).im := by
      simpa only [Complex.conj_im] using (congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) v w)).symm
    have hAim : (⟪v,A v⟫_ℂ).im=l*(⟪v,w⟫_ℂ).im := by
      simp only [A,sub_apply,smul_apply,inner_sub_right,inner_smul_right,Complex.sub_im,
        Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,hSreal,sub_zero,w]
    have h := mul_le_mul_of_nonneg_left (hsector w) hl.le
    rw [hv] at h
    rw [hAim,him]
    nlinarith only [h]
  exact ⟨hU,hA,finite_operator_inverse_of_signed_imaginary A sign hs (mul_pos hl hrate) hA⟩

end

theorem SupportedDirectionalMultiplierPath.finite_resolvent {d : ℕ}
    {support : Set (Ambient d)} {f : ℂ → Ambient d → ℂ} {T : Set ℂ} {sign : Bool} {rate : ℝ}
    (path : SupportedDirectionalMultiplierPath support f T sign rate)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) {l : ℝ} (hl : 0<l)
    (hrate : 0<rate) {z : ℂ} (hz : z∈T) (hu : 0<z.im) :
    let U := isometricCompression V (boundedMultiplier _ (path.symbol z))
    let A := (l:ℂ) • Ring.inverse U-S
    IsUnit U ∧ (∀ v, l*(rate*z.im)*‖v‖^2≤primaryLabelSign sign*(⟪v,A v⟫_ℂ).im) ∧
      IsUnit A ∧ ‖Ring.inverse A‖≤(l*(rate*z.im))⁻¹ := by
  obtain ⟨huEnergy,huStrict⟩ := path.upper_axis z hz hu
  have h := isometricCompression_signed_sector V (boundedMultiplier _ (path.symbol z))
    (primaryLabelSign sign) (mul_nonneg hrate.le hu.le) huEnergy huStrict
  exact pairedFiniteSector_resolvent _ S hS (primaryLabelSign sign) (abs_primaryLabelSign sign)
    (mul_pos hrate hu) hl h.1 h.2

theorem SupportedDirectionalMultiplierPath.finite_resolvent_holomorphic {d : ℕ}
    {support : Set (Ambient d)} {f : ℂ → Ambient d → ℂ} {T : Set ℂ} {sign : Bool} {rate : ℝ}
    (path : SupportedDirectionalMultiplierPath support f T sign rate)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) {l : ℝ} (hl : 0<l) (hrate : 0<rate) :
    let U := fun z => isometricCompression V (boundedMultiplier _ (path.symbol z))
    let A := fun z => (l:ℂ) • Ring.inverse (U z)-S
    DifferentiableOn ℂ (fun z => Ring.inverse (A z)) {z∈T | 0<z.im} := by
  let O : Set ℂ := {z∈T | 0<z.im}
  let U := fun z => isometricCompression V (boundedMultiplier _ (path.symbol z))
  let A := fun z => (l:ℂ) • Ring.inverse (U z)-S
  have hUhol : DifferentiableOn ℂ U T := by
    intro z hz
    exact (isometricCompressionMap V).differentiableAt.comp_differentiableWithinAt z (path.holomorphic z hz)
  change DifferentiableOn ℂ (fun z => Ring.inverse (A z)) O
  intro z hz
  have h := path.finite_resolvent V S hS hl hrate hz.1 hz.2
  have hu : IsUnit (U z) := h.1
  have ha : IsUnit (A z) := h.2.2.1
  have hi := (differentiableAt_inverse (𝕜 := ℂ) hu).comp_differentiableWithinAt z
    (hUhol z hz.1 |>.mono (show O⊆T from fun _ hw => hw.1))
  have hA : DifferentiableWithinAt ℂ A O z :=
    (hi.const_smul (l:ℂ)).sub (differentiableWithinAt_const _)
  exact (differentiableAt_inverse (𝕜 := ℂ) ha).comp_differentiableWithinAt z hA

theorem SupportedDirectionalMultiplierPath.finite_Z_holomorphic_bounds {d : ℕ}
    {support : Set (Ambient d)} {f : ℂ → Ambient d → ℂ} {T : Set ℂ} {sign : Bool} {rate : ℝ}
    (path : SupportedDirectionalMultiplierPath support f T sign rate)
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (L : G →L[ℂ] H) {l : ℝ} (hl : 0<l) (hrate : 0<rate) :
    let U := fun z => isometricCompression V (boundedMultiplier _ (path.symbol z))
    let A := fun z => (l:ℂ) • Ring.inverse (U z)-S
    let Z := fun z => (adjoint L).comp ((Ring.inverse (A z)).comp L)
    DifferentiableOn ℂ Z {z∈T | 0<z.im} ∧
      ∀ z∈T, 0<z.im → ‖Z z‖≤‖L‖^2*(l*(rate*z.im))⁻¹ ∧
        ∀ v, 0 ≤ -primaryLabelSign sign*(⟪v,Z z v⟫_ℂ).im := by
  let U := fun z => isometricCompression V (boundedMultiplier _ (path.symbol z))
  let A := fun z => (l:ℂ) • Ring.inverse (U z)-S
  let Z := fun z => (adjoint L).comp ((Ring.inverse (A z)).comp L)
  refine ⟨?_,?_⟩
  · have hh := path.finite_resolvent_holomorphic V S hS hl hrate
    change DifferentiableOn ℂ (fun z => Ring.inverse (A z)) _ at hh
    exact (differentiableOn_const (c := adjoint L)).clm_comp (hh.clm_comp (differentiableOn_const (c := L)))
  · intro z hz hu
    obtain ⟨_,hcoercive,hA,hInv⟩ := path.finite_resolvent V S hS hl hrate hz hu
    have hInv' : ‖Ring.inverse (A z)‖≤(l*(rate*z.im))⁻¹ := hInv
    constructor
    · change ‖Z z‖≤_
      dsimp only [Z]
      calc
        _ ≤ ‖adjoint L‖*(‖Ring.inverse (A z)‖*‖L‖) :=
          (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ ‖adjoint L‖*((l*(rate*z.im))⁻¹*‖L‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hInv' (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by rw [LinearIsometryEquiv.norm_map]; ring
    · intro v
      let w := Ring.inverse (A z) (L v)
      have he : A z w=L v := congrArg (fun Q : H →L[ℂ] H => Q (L v))
        (Ring.mul_inverse_cancel (A z) hA)
      have hi : (⟪L v,w⟫_ℂ).im=-(⟪w,L v⟫_ℂ).im := by
        simpa only [Complex.conj_im] using
          (congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (L v) w)).symm
      change 0 ≤ -primaryLabelSign sign*(⟪v,adjoint L w⟫_ℂ).im
      rw [adjoint_inner_right,hi,← he]
      have h : l*(rate*z.im)*‖w‖^2 ≤ primaryLabelSign sign*(⟪w,A z w⟫_ℂ).im := hcoercive w
      nlinarith only [h,show 0≤l*(rate*z.im)*‖w‖^2 by positivity]

end HighDimPolya

end
end

/-! ## Paired Damped Response -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def pairedDamping (sign a : ℝ) (Z : H →L[ℂ] H) : H →L[ℂ] H :=
  1+((sign:ℂ)*Complex.I*(a:ℂ)) • Z

def pairedDampedResponse (sign a : ℝ) (Z : H →L[ℂ] H) : H →L[ℂ] H :=
  (a:ℂ) • (Z*Ring.inverse (pairedDamping sign a Z))

theorem pairedDamping_inverse_contraction [FiniteDimensional ℂ H]
    (sign : ℝ) {a : ℝ} (ha : 0≤a) (Z : H →L[ℂ] H)
    (hZ : ∀ v, 0 ≤ -sign*(⟪v,Z v⟫_ℂ).im) :
    let D := pairedDamping sign a Z
    IsUnit D ∧ ‖Ring.inverse D‖≤1 := by
  let D := pairedDamping sign a Z
  have henergy (v : H) : ‖v‖^2≤(⟪v,D v⟫_ℂ).re := by
    have he : (⟪v,D v⟫_ℂ).re=‖v‖^2+a*(-sign*(⟪v,Z v⟫_ℂ).im) := by
      change (⟪v,v+((sign:ℂ)*Complex.I*(a:ℂ)) • Z v⟫_ℂ).re=_
      rw [inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
      simp [Complex.add_re,Complex.mul_re,Complex.mul_im,pow_two]; ring
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg ha (hZ v))
  have hnorm (v : H) : ‖v‖≤‖D v‖ := by
    by_cases hv : v=0
    · simp [hv]
    have h := (henergy v).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    apply (mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr hv)).mp
    simpa only [pow_two] using h
  have hD : IsUnit D := by
    apply ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
    apply (LinearMap.isUnit_iff_ker_eq_bot _).mpr
    apply eq_bot_iff.mpr
    intro v hv
    have hz : D v=0 := LinearMap.mem_ker.mp hv
    have hh := hnorm v
    rw [hz,norm_zero] at hh
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  refine ⟨hD,opNorm_le_bound _ zero_le_one ?_⟩
  intro v
  have he : D (Ring.inverse D v)=v :=
    congrArg (fun Q : H →L[ℂ] H => Q v) (Ring.mul_inverse_cancel D hD)
  simpa only [he,one_mul] using hnorm (Ring.inverse D v)

theorem pairedDampedResponse_norms [FiniteDimensional ℂ H]
    (sign : ℝ) (hs : |sign|=1) {a : ℝ} (ha : 0≤a) (Z : H →L[ℂ] H)
    (hZ : ∀ v, 0 ≤ -sign*(⟪v,Z v⟫_ℂ).im) :
    ‖pairedDampedResponse sign a Z‖≤2 ∧ ‖pairedDampedResponse sign a Z‖≤a*‖Z‖ := by
  let D := pairedDamping sign a Z
  let R := Ring.inverse D
  let Y := pairedDampedResponse sign a Z
  obtain ⟨hD,hR⟩ := pairedDamping_inverse_contraction sign ha Z hZ
  have hR' : ‖R‖≤1 := hR
  have hEq : ((sign:ℂ)*Complex.I) • Y=1-R := by
    have h := Ring.mul_inverse_cancel D hD
    change (1+((sign:ℂ)*Complex.I*(a:ℂ)) • Z)*R=1 at h
    rw [add_mul,one_mul,smul_mul_assoc] at h
    change ((sign:ℂ)*Complex.I) • ((a:ℂ) • (Z*R))=1-R
    rw [smul_smul]
    exact eq_sub_of_add_eq (by rw [add_comm]; exact h)
  have hn : ‖((sign:ℂ)*Complex.I)‖=1 := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,hs]
  constructor
  · change ‖Y‖≤2
    calc
      _ = ‖((sign:ℂ)*Complex.I) • Y‖ := by rw [norm_smul,hn,one_mul]
      _ = ‖(1:H →L[ℂ] H)-R‖ := congrArg norm hEq
      _ ≤ ‖(1:H →L[ℂ] H)‖+‖R‖ := norm_sub_le _ _
      _ ≤ (1:ℝ)+1 := add_le_add (show ‖(1:H →L[ℂ] H)‖≤1 from norm_id_le) hR'
      _ = 2 := by norm_num
  · change ‖(a:ℂ) • (Z*R)‖≤a*‖Z‖
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    apply mul_le_mul_of_nonneg_left _ ha
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hR' (norm_nonneg _)).trans_eq (mul_one _))

theorem pairedDampedResponse_holomorphic [FiniteDimensional ℂ H]
    (sign : ℝ) {a : ℝ} (ha : 0≤a) {O : Set ℂ} {Z : ℂ → H →L[ℂ] H}
    (hhol : DifferentiableOn ℂ Z O) (hZ : ∀ z∈O, ∀ v, 0 ≤ -sign*(⟪v,Z z v⟫_ℂ).im) :
    DifferentiableOn ℂ (fun z => pairedDampedResponse sign a (Z z)) O := by
  intro z hz
  have hd := (pairedDamping_inverse_contraction sign ha (Z z) (hZ z hz)).1
  have hDhol : DifferentiableWithinAt ℂ (fun w => pairedDamping sign a (Z w)) O z := by
    change DifferentiableWithinAt ℂ ((fun _ : ℂ => (1:H →L[ℂ] H)) +
      ((sign:ℂ)*Complex.I*(a:ℂ)) • Z) O z
    exact (differentiableWithinAt_const _).add ((hhol z hz).const_smul _)
  have hR := (differentiableAt_inverse (𝕜 := ℂ) hd).comp_differentiableWithinAt z hDhol
  change DifferentiableWithinAt ℂ ((a:ℂ) • (Z * (Ring.inverse ∘ fun w => pairedDamping sign a (Z w)))) O z
  exact ((hhol z hz).mul hR).const_smul (a:ℂ)

end HighDimPolya

end
end

/-! ## Paired Damped Trace -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

section
variable {H G ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem orthonormal_image_energy_le (L : G →L[ℂ] H) (b : HilbertBasis ι ℂ G)
    {n : ℕ} {u : Fin n → G} (hu : Orthonormal ℂ u) :
    ENNReal.ofReal (∑ i,‖L (u i)‖^2)≤hilbertSchmidtEnergy L b := by
  obtain ⟨w,c,hw,hc⟩ := hu.toSubtypeRange.exists_hilbertBasis_extension
  let proj : Fin n → w := fun i => ⟨u i,hw ⟨i,rfl⟩⟩
  have hp : Function.Injective proj := fun _ _ h => hu.linearIndependent.injective (congrArg Subtype.val h)
  have he (i : Fin n) : c (proj i)=u i := congrFun hc (proj i)
  rw [hilbertSchmidtEnergy_basis_independent L b c,hilbertSchmidtEnergy]
  calc
    _ = ∑' i : Fin n,ENNReal.ofReal (‖L (c (proj i))‖^2) := by
      simp only [tsum_fintype,he,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    _ ≤ _ := tsum_comp_le_tsum_of_injective hp (fun j : w => ENNReal.ofReal (‖L (c j)‖^2))

theorem extendedTraceNorm_adjoint_sandwich_contraction (L : G →L[ℂ] H) (b : HilbertBasis ι ℂ G)
    (C : H →L[ℂ] H) (R : G →L[ℂ] G)
    (hL : hilbertSchmidtEnergy L b<⊤) (hR : ‖R‖≤1) :
    extendedTraceNorm ((adjoint L).comp (C.comp (L.comp R)))≤
      ENNReal.ofReal (‖C‖*(hilbertSchmidtEnergy L b).toReal) := by
  let E := (hilbertSchmidtEnergy L b).toReal
  have hE : 0≤E := ENNReal.toReal_nonneg
  have hLR : hilbertSchmidtEnergy (L.comp R) b ≤ hilbertSchmidtEnergy L b := by
    refine (hilbertSchmidtEnergy_comp_right L R b b).trans ?_
    have h : ENNReal.ofReal (‖R‖^2)≤1 := by
      simpa only [one_pow,ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg R) hR 2)
    exact (mul_le_mul' le_rfl h).trans_eq (mul_one _)
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro n u hu v hv
  have hleft : (∑ i,‖L (v i)‖^2)≤E := by
    have hh := ENNReal.toReal_mono hL.ne (orthonormal_image_energy_le L b hv)
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hh
  have hright : (∑ i,‖L (R (u i))‖^2)≤E := by
    have hh := ENNReal.toReal_mono hL.ne
      ((orthonormal_image_energy_le (L.comp R) b hu).trans hLR)
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hh
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i,‖C‖*(‖L (v i)‖*‖L (R (u i))‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [comp_apply,adjoint_inner_right,comp_apply,comp_apply]
      exact ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (C.le_opNorm _) (norm_nonneg _))).trans_eq (by ring)
    _ = ‖C‖*(∑ i,‖L (v i)‖*‖L (R (u i))‖) := by rw [Finset.mul_sum]
    _ ≤ ‖C‖*(Real.sqrt (∑ i,‖L (v i)‖^2)*Real.sqrt (∑ i,‖L (R (u i))‖^2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (norm_nonneg _)
    _ ≤ ‖C‖*(Real.sqrt E*Real.sqrt E) := mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt hleft) (Real.sqrt_le_sqrt hright)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
    _ = ‖C‖*E := by rw [← pow_two,Real.sq_sqrt hE]

theorem pairedDampedResponse_traceNorm_le [FiniteDimensional ℂ G]
    (sign : ℝ) {a : ℝ} (ha : 0≤a) (L : G →L[ℂ] H) (b : HilbertBasis ι ℂ G)
    (C : H →L[ℂ] H) (hL : hilbertSchmidtEnergy L b<⊤)
    (hZ : ∀ v, 0 ≤ -sign*(⟪v,(adjoint L).comp (C.comp L) v⟫_ℂ).im) :
    extendedTraceNorm (pairedDampedResponse sign a ((adjoint L).comp (C.comp L)))≤
      ENNReal.ofReal (a*‖C‖*(hilbertSchmidtEnergy L b).toReal) := by
  let Z := (adjoint L).comp (C.comp L)
  let R := Ring.inverse (pairedDamping sign a Z)
  have hR : ‖R‖≤1 := (pairedDamping_inverse_contraction sign ha Z hZ).2
  have hY : pairedDampedResponse sign a Z = (adjoint L).comp (((a:ℂ) • C).comp (L.comp R)) := by
    ext v
    simp only [pairedDampedResponse,Z,smul_apply,comp_apply,map_smul,R]
    rfl
  rw [hY]
  have h := extendedTraceNorm_adjoint_sandwich_contraction L b ((a:ℂ) • C) R hL hR
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] using h

end

theorem SupportedDirectionalMultiplierPath.finite_Y_holomorphic_costs {d : ℕ}
    {support : Set (Ambient d)} {f : ℂ → Ambient d → ℂ} {T : Set ℂ} {sign : Bool} {rate : ℝ}
    (path : SupportedDirectionalMultiplierPath support f T sign rate)
    {H G ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (L : G →L[ℂ] H) (b : HilbertBasis ι ℂ G)
    {l a : ℝ} (hl : 0<l) (hrate : 0<rate) (ha : 0≤a) :
    let U := fun z => isometricCompression V (boundedMultiplier _ (path.symbol z))
    let A := fun z => (l:ℂ) • Ring.inverse (U z)-S
    let Z := fun z => (adjoint L).comp ((Ring.inverse (A z)).comp L)
    let Y := fun z => pairedDampedResponse (primaryLabelSign sign) a (Z z)
    DifferentiableOn ℂ Y {z∈T | 0<z.im} ∧
      ∀ z∈T, 0<z.im → ‖Y z‖≤2 ∧ ‖Y z‖≤a*‖L‖^2*(l*(rate*z.im))⁻¹ ∧
        extendedTraceNorm (Y z)≤
          ENNReal.ofReal (a*(l*(rate*z.im))⁻¹*(hilbertSchmidtEnergy L b).toReal) := by
  let U := fun z => isometricCompression V (boundedMultiplier _ (path.symbol z))
  let A := fun z => (l:ℂ) • Ring.inverse (U z)-S
  let Z := fun z => (adjoint L).comp ((Ring.inverse (A z)).comp L)
  have hL : hilbertSchmidtEnergy L b<⊤ := by
    let : Finite ι := b.orthonormal.linearIndependent.finite
    let : Fintype ι := Fintype.ofFinite ι
    rw [hilbertSchmidtEnergy,tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
  obtain ⟨hhol,hZ⟩ := path.finite_Z_holomorphic_bounds V S hS L hl hrate
  refine ⟨pairedDampedResponse_holomorphic _ ha hhol (fun z hz => (hZ z hz.1 hz.2).2),?_⟩
  intro z hz hu
  obtain ⟨hn,hsign⟩ := hZ z hz hu
  have hinv := (path.finite_resolvent V S hS hl hrate hz hu).2.2.2
  obtain ⟨hY,hY'⟩ := pairedDampedResponse_norms (primaryLabelSign sign)
    (abs_primaryLabelSign sign) ha (Z z) hsign
  refine ⟨hY,hY'.trans ((mul_le_mul_of_nonneg_left hn ha).trans_eq (by ring)),?_⟩
  exact (pairedDampedResponse_traceNorm_le (primaryLabelSign sign) ha L b (Ring.inverse (A z)) hL hsign).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv ha) ENNReal.toReal_nonneg))

end HighDimPolya

end
end

/-! ## Paired Real Filter -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2950000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def pairedRealFilter (a : ℝ) (Z : H →L[ℂ] H) : H →L[ℂ] H :=
  let B := (a:ℂ) • Z
  (B*B)*Ring.inverse (1+B*B)

omit [CompleteSpace H] in
private theorem damping_pair_products (a : ℝ) (Z : H →L[ℂ] H) :
    let B := (a:ℂ) • Z
    pairedDamping (-1) a Z*pairedDamping 1 a Z=1+B*B ∧
      pairedDamping 1 a Z*pairedDamping (-1) a Z=1+B*B := by
  let B := (a:ℂ) • Z
  let W := Complex.I • B
  have hp : pairedDamping 1 a Z=1+W := by
    simp only [pairedDamping,W,B,Complex.ofReal_one,one_mul,smul_smul]
  have hm : pairedDamping (-1) a Z=1-W := by
    simp only [pairedDamping,W,B,Complex.ofReal_neg,Complex.ofReal_one,one_mul,neg_mul,
      sub_eq_add_neg,neg_smul,smul_smul]
  have hw : W*W=-(B*B) := by
    dsimp only [W]
    rw [smul_mul_smul,← pow_two,Complex.I_sq,neg_smul,one_smul]
  have he : 1+B*B=1-W*W := by rw [hw,sub_neg_eq_add]
  change pairedDamping (-1) a Z*pairedDamping 1 a Z=1+B*B ∧
    pairedDamping 1 a Z*pairedDamping (-1) a Z=1+B*B
  rw [hm,hp,he]
  constructor <;> noncomm_ring

theorem selfAdjoint_im_inner_zero (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) (v : H) :
    (⟪v,Z v⟫_ℂ).im=0 := by
  have hs : ⟪Z v,v⟫_ℂ=⟪v,Z v⟫_ℂ := (isSelfAdjoint_iff_isSymmetric.mp hZ) v v
  have hh := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) v (Z v))
  simp only [Complex.conj_im] at hh
  rw [hs] at hh
  linarith only [hh]

theorem pairedRealFilter_denominator_isUnit [FiniteDimensional ℂ H]
    {a : ℝ} (ha : 0≤a) (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) :
    let B := (a:ℂ) • Z
    IsUnit (1+B*B) := by
  obtain ⟨hm,_⟩ := pairedDamping_inverse_contraction (-1) ha Z (fun v => by simp [selfAdjoint_im_inner_zero Z hZ])
  obtain ⟨hp,_⟩ := pairedDamping_inverse_contraction 1 ha Z (fun v => by simp [selfAdjoint_im_inner_zero Z hZ])
  dsimp only
  rw [← (damping_pair_products a Z).1]
  exact hm.mul hp

theorem pairedRealFilter_eq_damped_difference [FiniteDimensional ℂ H]
    {a : ℝ} (ha : 0≤a) (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) :
    ((2:ℂ)*Complex.I)⁻¹ • (pairedDampedResponse (-1) a Z-pairedDampedResponse 1 a Z)=
      pairedRealFilter a Z := by
  let B := (a:ℂ) • Z
  let W := Complex.I • B
  let P := 1+B*B
  let Dm := pairedDamping (-1) a Z
  let Dp := pairedDamping 1 a Z
  let Ym := pairedDampedResponse (-1) a Z
  let Yp := pairedDampedResponse 1 a Z
  obtain ⟨hm,_⟩ := pairedDamping_inverse_contraction (-1) ha Z (fun v => by simp [selfAdjoint_im_inner_zero Z hZ])
  obtain ⟨hp,_⟩ := pairedDamping_inverse_contraction 1 ha Z (fun v => by simp [selfAdjoint_im_inner_zero Z hZ])
  have hP : IsUnit P := pairedRealFilter_denominator_isUnit ha Z hZ
  have hPm : Dm*Dp=P := (damping_pair_products a Z).1
  have hPp : Dp*Dm=P := (damping_pair_products a Z).2
  have hYm : Ym*P=B*Dp := by
    rw [← hPm]
    change ((a:ℂ) • (Z*Ring.inverse Dm))*(Dm*Dp)=((a:ℂ) • Z)*Dp
    rw [smul_mul_assoc,smul_mul_assoc,mul_assoc Z,← mul_assoc (Ring.inverse Dm),
      Ring.inverse_mul_cancel Dm hm,one_mul]
  have hYp : Yp*P=B*Dm := by
    rw [← hPp]
    change ((a:ℂ) • (Z*Ring.inverse Dp))*(Dp*Dm)=((a:ℂ) • Z)*Dm
    rw [smul_mul_assoc,smul_mul_assoc,mul_assoc Z,← mul_assoc (Ring.inverse Dp),
      Ring.inverse_mul_cancel Dp hp,one_mul]
  have hDiff : Dp-Dm=((2:ℂ)*Complex.I) • B := by
    have he : Dp=1+W := by simp only [Dp,pairedDamping,Complex.ofReal_one,one_mul,W,B,smul_smul]
    have he' : Dm=1-W := by simp only [Dm,pairedDamping,Complex.ofReal_neg,Complex.ofReal_one,
      one_mul,neg_mul,sub_eq_add_neg,neg_smul,W,B,smul_smul]
    rw [he,he']
    calc
      _ = W+W := by abel
      _ = (2:ℂ) • W := (two_smul ℂ W).symm
      _ = _ := smul_smul _ _ _
  let X := ((2:ℂ)*Complex.I)⁻¹ • (Ym-Yp)
  have hX : X*P=B*B := by
    dsimp only [X]
    rw [smul_mul_assoc,sub_mul,hYm,hYp,← mul_sub,hDiff,mul_smul_comm,smul_smul,
      inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero),one_smul]
  change X=(B*B)*Ring.inverse P
  calc
    _ = (X*P)*Ring.inverse P := by rw [mul_assoc,Ring.mul_inverse_cancel P hP,mul_one]
    _ = _ := by rw [hX]

theorem pairedRealFilter_on_eigenvector [FiniteDimensional ℂ H]
    {a : ℝ} (ha : 0≤a) (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z)
    (v : H) (x : ℝ) (heig : Z v=(x:ℂ) • v) :
    pairedRealFilter a Z v=((((a*x)^2/(1+(a*x)^2):ℝ):ℂ)) • v := by
  let B := (a:ℂ) • Z
  let P := 1+B*B
  let q := (a*x)^2
  let β : ℂ := ((1+q:ℝ):ℂ)
  have hP : IsUnit P := pairedRealFilter_denominator_isUnit ha Z hZ
  have hB : B v=((a*x:ℝ):ℂ) • v := by
    dsimp only [B]
    rw [smul_apply,heig,smul_smul,Complex.ofReal_mul]
  have hv : (B*B) v=(q:ℂ) • v := by
    change B (B v)=_
    rw [hB,map_smul,hB,smul_smul,← Complex.ofReal_mul,← pow_two]
  have hβ : P v=β • v := by
    change v+(B*B) v=_
    rw [hv]
    calc
      _ = (1:ℂ) • v+(q:ℂ) • v := by rw [one_smul]
      _ = _ := by rw [← add_smul,← Complex.ofReal_one,← Complex.ofReal_add]
  have hβ₀ : β≠0 := Complex.ofReal_ne_zero.mpr (by dsimp only [q]; positivity)
  have hInv : Ring.inverse P v=β⁻¹ • v := by
    have hInvP : Ring.inverse P (P v)=v := congrArg (fun T : H →L[ℂ] H => T v)
      (Ring.inverse_mul_cancel P hP)
    rw [hβ,map_smul] at hInvP
    have h := congrArg (fun w : H => β⁻¹ • w) hInvP
    simpa only [smul_smul,inv_mul_cancel₀ hβ₀,one_smul] using h
  change (B*B) (Ring.inverse P v)=_
  rw [hInv,map_smul,hv,smul_smul]
  dsimp only [β,q]
  rw [← Complex.ofReal_inv,← Complex.ofReal_mul,← div_eq_inv_mul]

def pairedFiniteEigenvalues [FiniteDimensional ℂ H] (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) :
    Fin (Module.finrank ℂ H) → ℝ :=
  let hSym : (Z : H →ₗ[ℂ] H).IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hZ
  hSym.eigenvalues rfl

theorem pairedRealFilter_trace_re [FiniteDimensional ℂ H]
    {a : ℝ} (ha : 0≤a) (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) :
    let eigen := pairedFiniteEigenvalues Z hZ
    (LinearMap.trace ℂ H (pairedRealFilter a Z).toLinearMap).re =
      ∑ i, (a*eigen i)^2/(1+(a*eigen i)^2) := by
  let hSym : (Z : H →ₗ[ℂ] H).IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hZ
  let b := hSym.eigenvectorBasis (n := Module.finrank ℂ H) rfl
  let eigen := pairedFiniteEigenvalues Z hZ
  let filter := pairedRealFilter a Z
  have hdiag (i : Fin (Module.finrank ℂ H)) :
      LinearMap.toMatrix b.toBasis b.toBasis filter.toLinearMap i i =
        (((a*eigen i)^2/(1+(a*eigen i)^2):ℝ):ℂ) := by
    have heig : Z (b i)=(eigen i:ℂ) • b i := hSym.apply_eigenvectorBasis rfl i
    have h := pairedRealFilter_on_eigenvector ha Z hZ (b i) (eigen i) heig
    change filter (b i)=_ at h
    rw [LinearMap.toMatrix_apply]
    change b.toBasis.repr (filter (b i)) i=_
    rw [h]
    simp
  change (LinearMap.trace ℂ H filter.toLinearMap).re=_
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis,Matrix.trace]
  simp only [Matrix.diag_apply,hdiag,Complex.re_sum,Complex.ofReal_re]; rfl

private lemma large_eigenvalue_filter_lower {R x : ℝ} (hR : 0<R) (hx : R < |x|) :
    1 ≤ 2*((R⁻¹*x)^2/(1+(R⁻¹*x)^2)) := by
  have habs : 1 ≤ |R⁻¹*x| := by
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hR.le),← div_eq_inv_mul]
    exact (le_div_iff₀ hR).mpr (by simpa only [one_mul] using hx.le)
  have hsq : 1≤(R⁻¹*x)^2 := by
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ zero_le_one habs 2
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hsq])

theorem pairedRealFilter_large_count_le_trace [FiniteDimensional ℂ H]
    (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) {R : ℝ} (hR : 0<R) :
    let eigen := pairedFiniteEigenvalues Z hZ
    ((Finset.univ.filter fun i => R < |eigen i|).card:ℝ) ≤
      2*(LinearMap.trace ℂ H (pairedRealFilter R⁻¹ Z).toLinearMap).re := by
  dsimp only
  let eigen := pairedFiniteEigenvalues Z hZ
  rw [pairedRealFilter_trace_re (inv_nonneg.mpr hR.le) Z hZ]
  change ((Finset.univ.filter fun i => R < |eigen i|).card:ℝ) ≤
    2*∑ i,(R⁻¹*eigen i)^2/(1+(R⁻¹*eigen i)^2)
  rw [← Finset.sum_boole (R := ℝ),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  split
  · rename_i hi
    exact large_eigenvalue_filter_lower hR hi
  · positivity

end HighDimPolya

end
end

/-! ## Paired Real Sections -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem isometricCompression_positive_injective {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (V : H →ₗᵢ[ℂ] G) (U : G →L[ℂ] G) (hU : U.IsPositive) (hi : Function.Injective U) :
    (isometricCompression V U).IsPositive ∧ Function.Injective (isometricCompression V U) := by
  let R := CFC.sqrt U
  have hr : (adjoint R)=R := isSelfAdjoint_iff'.mp
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg U)).isSelfAdjoint
  have hUeq : U=(adjoint R).comp R := by
    rw [hr]
    exact (CFC.sqrt_mul_sqrt_self U (nonneg_iff_isPositive.mpr hU)).symm
  have hR : Function.Injective R := by
    intro x y hxy
    apply hi
    simp only [hUeq,comp_apply,hxy]
  let P := R.comp V.toContinuousLinearMap
  have he : isometricCompression V U=(adjoint P).comp P := by
    dsimp only [isometricCompression,P]
    rw [adjoint_comp,hUeq]
    simp only [comp_assoc]
  rw [he]
  exact ⟨isPositive_adjoint_comp_self P, (adjoint_comp_self_injective_iff P).mpr (hR.comp V.injective)⟩

theorem SupportedDirectionalMultiplierPath.finite_pencil_real {d : ℕ}
    {support : Set (Ambient d)} {f : ℂ → Ambient d → ℂ} {T : Set ℂ} {sign : Bool} {rate : ℝ}
    (path : SupportedDirectionalMultiplierPath support f T sign rate)
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (L : G →L[ℂ] H) (l : ℝ)
    {z : ℂ} (hz : z∈T) (hreal : z.im=0) :
    let U := isometricCompression V (boundedMultiplier _ (path.symbol z))
    let A := (l:ℂ) • Ring.inverse U-S
    let Z := (adjoint L).comp ((Ring.inverse A).comp L)
    IsUnit U ∧ U.IsPositive ∧ IsSelfAdjoint A ∧ (IsUnit A → IsSelfAdjoint Z) := by
  let U := isometricCompression V (boundedMultiplier _ (path.symbol z))
  let A := (l:ℂ) • Ring.inverse U-S
  let Z := (adjoint L).comp ((Ring.inverse A).comp L)
  obtain ⟨hMp,hMi⟩ := path.real_axis z hz hreal
  have hi := isometricCompression_positive_injective V _ hMp hMi
  have hUnit : IsUnit U := ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
    ((LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr hi.2))
  have hInv : IsSelfAdjoint (Ring.inverse U) := hi.1.isSelfAdjoint.ringInverse
  have hl : IsSelfAdjoint ((l:ℂ) • Ring.inverse U) := by
    rw [isSelfAdjoint_iff,star_smul,hInv.star_eq]
    change conj (l:ℂ) • Ring.inverse U = (l:ℂ) • Ring.inverse U
    rw [Complex.conj_ofReal]
  have hA : IsSelfAdjoint A := hl.sub hS
  refine ⟨hUnit,hi.1,hA,?_⟩
  intro _
  change IsSelfAdjoint Z
  dsimp only [Z]
  rw [isSelfAdjoint_iff',adjoint_comp,adjoint_comp,adjoint_adjoint,
    isSelfAdjoint_iff'.mp hA.ringInverse,comp_assoc]

theorem SupportedDirectionalMultiplierPath.finite_real_filter_and_tail {d : ℕ}
    {support : Set (Ambient d)} {f : ℂ → Ambient d → ℂ} {T : Set ℂ} {sign : Bool} {rate : ℝ}
    (path : SupportedDirectionalMultiplierPath support f T sign rate)
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (L : G →L[ℂ] H) (l : ℝ)
    {z : ℂ} (hz : z∈T) (hreal : z.im=0) {R : ℝ} (hR : 0<R) :
    let U := isometricCompression V (boundedMultiplier _ (path.symbol z))
    let A := (l:ℂ) • Ring.inverse U-S
    let Z := (adjoint L).comp ((Ring.inverse A).comp L)
    IsUnit A → ∃ hZ : IsSelfAdjoint Z,
      (((2:ℂ)*Complex.I)⁻¹ •
        (pairedDampedResponse (-1) R⁻¹ Z-pairedDampedResponse 1 R⁻¹ Z))=pairedRealFilter R⁻¹ Z ∧
      ((Finset.univ.filter fun i => R < |pairedFiniteEigenvalues Z hZ i|).card:ℝ) ≤
        2*(LinearMap.trace ℂ G (pairedRealFilter R⁻¹ Z).toLinearMap).re := by
  dsimp only
  intro hA
  have hZ := (path.finite_pencil_real V S hS L l hz hreal).2.2.2 hA
  exact ⟨hZ,pairedRealFilter_eq_damped_difference (inv_nonneg.mpr hR.le) _ hZ,
    pairedRealFilter_large_count_le_trace _ hZ hR⟩

end HighDimPolya

end
end

/-! ## Paired Pencil Boundary -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set Filter Metric Module
open scoped Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

section Finite
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

omit [CompleteSpace H] in
theorem finite_operator_det_holomorphic {B : ℂ → H →L[ℂ] H} {T : Set ℂ}
    (hB : DifferentiableOn ℂ B T) : DifferentiableOn ℂ (fun z => (B z).det) T := by
  classical
  let b := Module.finBasis ℂ H
  have hentry (i j : Fin (Module.finrank ℂ H)) :
      DifferentiableOn ℂ (fun z => (LinearMap.toMatrix b b (B z).toLinearMap) i j) T := by
    have hc := ((b.coord i).toContinuousLinearMap).differentiable.comp_differentiableOn
      (hB.clm_apply (differentiableOn_const (c := b j)))
    simpa only [LinearMap.toMatrix_apply,Basis.coord_apply,LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.coe_coe,Function.comp_def] using hc
  simp_rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply']
  have hsum : DifferentiableOn ℂ
      (∑ p : Equiv.Perm (Fin (Module.finrank ℂ H)), fun z => ((Equiv.Perm.sign p:ℤ):ℂ)*
        ∏ i, (LinearMap.toMatrix b b (B z).toLinearMap) (p i) i) T := by
    apply DifferentiableOn.sum
    intro p _
    apply DifferentiableOn.const_mul
    apply DifferentiableOn.fun_finsetProd
    intro i _
    exact hentry (p i) i
  apply hsum.congr
  intro z _
  simp only [Finset.sum_apply]

lemma finite_operator_det_ne_zero_iff (B : H →L[ℂ] H) : B.det≠0 ↔ IsUnit B := by
  let b := Module.finBasis ℂ H
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix b,← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det,LinearMap.isUnit_toMatrix_iff b,
    ← ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
lemma pairedPencil_isUnit_iff (U S : H →L[ℂ] H) (l : ℝ) (hU : IsUnit U) :
    IsUnit ((l:ℂ) • Ring.inverse U-S) ↔ IsUnit ((l:ℂ) • (1 : H →L[ℂ] H)-U*S) := by
  let A := (l:ℂ) • Ring.inverse U-S
  have he : U*A=(l:ℂ) • (1 : H →L[ℂ] H)-U*S := by
    dsimp only [A]
    rw [mul_sub,mul_smul_comm,Ring.mul_inverse_cancel U hU]
  rw [← he]
  refine ⟨hU.mul,?_⟩
  intro h
  have hh := hU.ringInverse.mul h
  rwa [← mul_assoc,Ring.inverse_mul_cancel U hU,one_mul] at hh

end Finite

namespace SupportedDirectionalMultiplierPath
section Sections
variable {d : ℕ} {support : Set (Ambient d)} {f : ℂ → Ambient d → ℂ} {T : Set ℂ}
  {sign : Bool} {rate : ℝ} (path : SupportedDirectionalMultiplierPath support f T sign rate)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))

def sectionOperator (z : ℂ) : H →L[ℂ] H :=
  isometricCompression V (boundedMultiplier _ (path.symbol z))

def sectionPencil (S : H →L[ℂ] H) (l : ℝ) (z : ℂ) : H →L[ℂ] H :=
  (l:ℂ) • Ring.inverse (path.sectionOperator V z)-S

omit [FiniteDimensional ℂ H] in
theorem sectionOperator_holomorphic : DifferentiableOn ℂ (path.sectionOperator V) T := by
  intro z hz
  exact (isometricCompressionMap V).differentiableAt.comp_differentiableWithinAt z (path.holomorphic z hz)

theorem sectionOperator_real_unit {z : ℂ} (hz : z∈T) (hreal : z.im=0) :
    IsUnit (path.sectionOperator V z) :=
  (path.finite_pencil_real V 0 (by simp) (1 : H →L[ℂ] H) 1 hz hreal).1

variable (hT : IsOpen T) (S : H →L[ℂ] H) (hS : IsSelfAdjoint S)
  {l : ℝ} (hl : 0<l) (hrate : 0<rate)

include hT hS hl hrate in
theorem sectionPencil_real_punctured_unit {x : ℝ} (hx : (x:ℂ)∈T) :
    ∀ᶠ z in 𝓝[≠] (x:ℂ), IsUnit (path.sectionPencil V S l z) := by
  let U := path.sectionOperator V
  let B := fun z => (l:ℂ) • (1:H →L[ℂ] H)-U z*S
  have hU := path.sectionOperator_holomorphic V
  have hB : DifferentiableOn ℂ B T := by
    change DifferentiableOn ℂ ((fun _ : ℂ => (l:ℂ) • (1:H →L[ℂ] H))-U*(fun _ => S)) T
    exact (differentiableOn_const _).sub (hU.mul (differentiableOn_const _))
  have han := (finite_operator_det_holomorphic hB).analyticAt (hT.mem_nhds hx)
  have hnot : ¬∀ᶠ z in 𝓝 (x:ℂ), (B z).det=0 := by
    intro hzero
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hzero (hT.mem_nhds hx))
    let w : ℂ := (x:ℂ)+((ε/2:ℝ):ℂ)*Complex.I
    have hw : w∈ball (x:ℂ) ε := by
      rw [mem_ball_iff_norm]
      dsimp only [w]
      rw [add_sub_cancel_left,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (by positivity),Complex.norm_I,mul_one]
      linarith
    have hu : 0<w.im := by
      dsimp only [w]
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
      positivity
    have hc := path.finite_resolvent V S hS hl hrate (hball hw).2 hu
    have hunit : IsUnit (B w) := (pairedPencil_isUnit_iff (U w) S l hc.1).mp hc.2.2.1
    exact (finite_operator_det_ne_zero_iff _).mpr hunit (hball hw).1
  have hUbase : IsUnit (U (x:ℂ)) := path.sectionOperator_real_unit V hx (by simp)
  have hUcont := (hU (x:ℂ) hx).continuousWithinAt.continuousAt (hT.mem_nhds hx)
  have hUnear : ∀ᶠ z in 𝓝 (x:ℂ), IsUnit (U z) :=
    hUcont.tendsto.eventually (Units.isOpen.mem_nhds hUbase)
  filter_upwards [han.eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot,
    hUnear.filter_mono nhdsWithin_le_nhds] with z he hu
  exact (pairedPencil_isUnit_iff (U z) S l hu).mpr ((finite_operator_det_ne_zero_iff _).mp he)

include hT hS hl hrate in
theorem sectionPencil_real_singularities_finite {K : Set ℝ}
    (hK : IsCompact K) (hKT : ∀ x∈K, (x:ℂ)∈T) :
    {x∈K | ¬IsUnit (path.sectionPencil V S l (x:ℂ))}.Finite := by
  change (K \ {x : ℝ | IsUnit (path.sectionPencil V S l (x:ℂ))}).Finite
  apply hK.finite_sdiff_of_mem_codiscreteWithin
  change ∀ᶠ x : ℝ in codiscreteWithin K, IsUnit (path.sectionPencil V S l (x:ℂ))
  rw [eventually_codiscreteWithin_iff_forall_eventually_nhdsNE]
  intro x hx
  have ht : Tendsto (fun y : ℝ => (y:ℂ)) (𝓝[≠] x) (𝓝[≠] (x:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa only [mem_compl_iff,mem_singleton_iff,Complex.ofReal_inj] using hy
  exact (ht.eventually (path.sectionPencil_real_punctured_unit V hT S hS hl hrate
    (hKT x hx))).mono (fun y hy _ => hy)

include hT hS hl hrate in
theorem sectionPencil_real_ae_regular_on_compact {K : Set ℝ}
    (hK : IsCompact K) (hKT : ∀ x∈K, (x:ℂ)∈T) :
    ∀ᵐ x : ℝ ∂volume, x∈K → IsUnit (path.sectionPencil V S l (x:ℂ)) := by
  have he := (path.sectionPencil_real_singularities_finite V hT S hS hl hrate hK hKT).countable.ae_notMem volume
  filter_upwards [he] with x hx hxK
  exact not_not.mp (fun hn => hx ⟨hxK,hn⟩)

def sectionZ {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (L : G →L[ℂ] H) (l : ℝ) (z : ℂ) : G →L[ℂ] G :=
  (adjoint L).comp ((Ring.inverse (path.sectionPencil V S l z)).comp L)

def sectionY {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (L : G →L[ℂ] H) (l a : ℝ) (z : ℂ) : G →L[ℂ] G :=
  pairedDampedResponse (primaryLabelSign sign) a (path.sectionZ V S L l z)

include hT hS in
theorem sectionY_differentiableAt_real_regular {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
    (L : G →L[ℂ] H) {a : ℝ} (ha : 0≤a) {x : ℝ} (hx : (x:ℂ)∈T)
    (hreg : IsUnit (path.sectionPencil V S l (x:ℂ))) :
    DifferentiableAt ℂ (path.sectionY V S L l a) (x:ℂ) := by
  let U := path.sectionOperator V
  let A := path.sectionPencil V S l
  let Z := path.sectionZ V S L l
  let σ := primaryLabelSign sign
  have hUx : IsUnit (U (x:ℂ)) := path.sectionOperator_real_unit V hx (by simp)
  have hUd := (path.sectionOperator_holomorphic V _ hx).differentiableAt (hT.mem_nhds hx)
  have hUinv := (differentiableAt_inverse (𝕜 := ℂ) hUx).comp (x:ℂ) hUd
  have hAd : DifferentiableAt ℂ A (x:ℂ) := by
    change DifferentiableAt ℂ ((l:ℂ) • (Ring.inverse ∘ U)-(fun _ : ℂ => S)) (x:ℂ)
    exact (hUinv.const_smul (l:ℂ)).sub (differentiableAt_const _)
  have hAdInv := (differentiableAt_inverse (𝕜 := ℂ) hreg).comp (x:ℂ) hAd
  have hZd : DifferentiableAt ℂ Z (x:ℂ) :=
    (differentiableAt_const (c := adjoint L)).clm_comp
      (hAdInv.clm_comp (differentiableAt_const (c := L)))
  have hZsa : IsSelfAdjoint (Z (x:ℂ)) :=
    (path.finite_pencil_real V S hS L l hx (by simp)).2.2.2 hreg
  have hDunit := (pairedDamping_inverse_contraction σ ha (Z (x:ℂ))
    (fun v => by simp only [selfAdjoint_im_inner_zero _ hZsa v,mul_zero,le_refl])).1
  have hDd : DifferentiableAt ℂ (fun z => pairedDamping σ a (Z z)) (x:ℂ) := by
    change DifferentiableAt ℂ ((fun _ : ℂ => (1:G →L[ℂ] G)) + ((σ:ℂ)*Complex.I*(a:ℂ)) • Z) (x:ℂ)
    exact (differentiableAt_const _).add (hZd.const_smul _)
  have hInv := (differentiableAt_inverse (𝕜 := ℂ) hDunit).comp (x:ℂ) hDd
  change DifferentiableAt ℂ ((a:ℂ) • (Z * (Ring.inverse ∘ fun z => pairedDamping σ a (Z z)))) (x:ℂ)
  exact (hZd.mul hInv).const_smul _

include hT hS hl hrate in
theorem sectionY_ae_real_boundary_on_compact {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
    (L : G →L[ℂ] H) {a : ℝ} (ha : 0≤a) {K : Set ℝ}
    (hK : IsCompact K) (hKT : ∀ x∈K, (x:ℂ)∈T) :
    ∀ᵐ x : ℝ ∂volume.restrict K,
      Tendsto (fun u : ℝ => path.sectionY V S L l a ((x:ℂ)+(u:ℂ)*Complex.I))
        (𝓝[>] 0) (𝓝 (path.sectionY V S L l a (x:ℂ))) := by
  have hreg := path.sectionPencil_real_ae_regular_on_compact V hT S hS hl hrate hK hKT
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet,ae_restrict_of_ae hreg] with x hx hxreg
  have hc := (path.sectionY_differentiableAt_real_regular V hT S hS L ha (hKT x hx) (hxreg hx)).continuousAt
  have hv : Tendsto (fun u : ℝ => (x:ℂ)+(u:ℂ)*Complex.I) (𝓝 0) (𝓝 (x:ℂ)) := by
    have hv' : ContinuousAt (fun u : ℝ => (x:ℂ)+(u:ℂ)*Complex.I) (0:ℝ) :=
      (show Continuous (fun u : ℝ => (x:ℂ)+(u:ℂ)*Complex.I) by fun_prop).continuousAt
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hv'.tendsto
  exact (hc.tendsto.comp hv).mono_left nhdsWithin_le_nhds

end Sections
end SupportedDirectionalMultiplierPath
end HighDimPolya

end
end
