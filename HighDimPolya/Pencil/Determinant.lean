/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Finite
public import HighDimPolya.Pairing.Shifts
import Mathlib.Tactic

/-! # Determinants, resolvents and roots -/

/-! ## Physical Shift Real Positive -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

theorem ae_pairedCoordinateIndependentLaw_allowed {d : ℕ} (width : Fin d → ℝ)
    (hw : ∀ idx,0<width idx) :
    ∀ᵐ point ∂pairedCoordinateIndependentLaw width,point ∈ allowedFrequencyShifts width := by
  rw [pairedCoordinateIndependentLaw_eq_density width hw]
  apply (ae_withDensity_iff (pairedCoordinateProductDensity_contDiff width).continuous.measurable.ennreal_ofReal).2
  filter_upwards with point hp
  have hnonzero : pairedCoordinateProductDensity width point ≠ 0 :=
    fun hz => hp (by rw [hz,ENNReal.ofReal_zero])
  intro idx
  exact (pairedCoordinateProductDensity_tsupport width hw (subset_tsupport _ hnonzero) idx).trans
    (by linarith only [hw idx])

private theorem exists_bounded_complex_Lp_representative {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (symbol : X → ℂ) (hm : Measurable symbol) (bound : ℝ)
    (hb : ∀ᵐ point ∂μ,‖symbol point‖≤bound) :
    ∃ Q : Lp ℂ ⊤ μ,(Q : X → ℂ) =ᵐ[μ] symbol := by
  let hmem : MemLp symbol ⊤ μ := memLp_top_of_bound hm.aestronglyMeasurable bound hb
  let Q := hmem.toLp symbol
  have hQ : (Q : X → ℂ) =ᵐ[μ] symbol := hmem.coeFn_toLp
  exact ⟨Q,hQ⟩

private theorem physicalShiftSymbol_measurable_fixed {d K : ℕ}
    (E t R threshold γ : ℝ) (retained : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ)
    (hwidth : ∀ idx,0≤width idx) (point : Ambient d) :
    Measurable (physicalShiftSymbol E t R threshold γ retained M width point) := by
  have he (ξ : Ambient d) :
      actualDirectionalNormalizedProfile E t R threshold γ retained M width point ξ 0 0 =
        physicalShiftSymbol E t R threshold γ retained M width point ξ := by
    rw [← Complex.ofReal_zero,physicalShiftSymbol_of_directional_real,zero_smul,add_zero]
  simpa only [he] using actualDirectionalNormalizedProfile_measurable E t R threshold γ retained M
    width hwidth point (0:Ambient d) (0:ℂ)

theorem physicalShiftSymbol_exists_bounded_representative {d K : ℕ} (support : Set (Ambient d))
    (E t R : ℝ) {threshold : ℝ} (ht : 0<threshold) (γ : ℝ)
    (hγ : |γ| * (1+4/threshold)≤1/2) (retained : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
    (width : Fin d → ℝ) (hwidth : ∀ idx,0≤width idx) (point : Ambient d)
    (hp : point∈allowedFrequencyShifts width) :
    ∃ Q : Lp ℂ ⊤ ((angularFrequencyMeasure d).restrict support),
      (Q : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict support]
        physicalShiftSymbol E t R threshold γ retained M width point := by
  refine exists_bounded_complex_Lp_representative ((angularFrequencyMeasure d).restrict support)
    (physicalShiftSymbol E t R threshold γ retained M width point)
    (physicalShiftSymbol_measurable_fixed E t R threshold γ retained M width hwidth point) (6*Real.exp 8) ?_
  filter_upwards with ξ
  exact physicalShiftSymbol_norm_le E t R ht γ hγ retained hM width hwidth point hp ξ

theorem physicalShiftSection_positive_unit_of_allowed {d K : ℕ} {support : Set (Ambient d)}
    {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
    [FiniteDimensional ℂ work]
    (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (E t R : ℝ) {threshold : ℝ} (ht : 0<threshold) (γ : ℝ)
    (hγ : |γ| * (1+4/threshold)≤1/2) (retained : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
    (width : Fin d → ℝ) (hwidth : ∀ idx,0≤width idx) (point : Ambient d)
    (hp : point∈allowedFrequencyShifts width) :
    let weight := physicalShiftSection V E t R threshold γ retained M width point
    weight.IsPositive ∧ IsUnit weight := by
  intro weight
  let μ := (angularFrequencyMeasure d).restrict support
  obtain ⟨multiplier,he⟩ :=
    physicalShiftSymbol_exists_bounded_representative support E t R ht γ hγ retained hM width hwidth point hp
  have hreal : ∀ᵐ ξ ∂μ,∃ value : ℝ,0<value ∧ multiplier ξ=(value:ℂ) := by
    filter_upwards [he] with ξ hx
    rw [hx]
    exact physicalShiftSymbol_positive E t R ht γ hγ retained hM width hwidth point hp ξ
  obtain ⟨hpos,hinj⟩ := boundedMultiplier_positive_injective μ multiplier hreal
  let compression : work →L[ℂ] work := isometricCompression V (boundedMultiplier μ multiplier)
  have hcompression : compression.IsPositive ∧ Function.Injective compression :=
    isometricCompression_positive_injective V (boundedMultiplier μ multiplier) hpos hinj
  have hweight : weight=compression :=
    physicalShiftSection_eq_compression V E t R threshold γ retained M width point multiplier he
  have hunit : IsUnit compression :=
    ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
      ((LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr hcompression.2))
  rw [hweight]
  exact ⟨hcompression.1,hunit⟩

end HighDimPolya

end
end

/-! ## A scalar logarithm along a bent resolvent path

The lower semicircular-type polynomial path keeps both endpoints of
the original ray. At a regular real eigenvalue it approaches the
negative logarithmic cut from above, fixing the sign as +pi.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def bentLogPath (s : ℝ) : ℂ := (s:ℂ)-(s*(1-s):ℝ)*Complex.I

def bentLogPathDeriv (s : ℝ) : ℂ := 1-(1-2*s:ℝ)*Complex.I

@[simp] lemma bentLogPath_zero : bentLogPath 0=0 := by simp [bentLogPath]
@[simp] lemma bentLogPath_one : bentLogPath 1=1 := by simp [bentLogPath]
@[simp] lemma bentLogPath_re (s : ℝ) : (bentLogPath s).re=s := by simp [bentLogPath]
@[simp] lemma bentLogPath_im (s : ℝ) : (bentLogPath s).im= -s*(1-s) := by
  simp [bentLogPath]

lemma bentLogPath_hasDerivAt (s : ℝ) :
    HasDerivAt bentLogPath (bentLogPathDeriv s) s := by
  have h₀ : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 s := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := s))
  have h := h₀.sub
    ((h₀.mul ((hasDerivAt_const s (1:ℂ)).sub h₀)).mul_const Complex.I)
  convert! h using 1
  · funext t
    simp [bentLogPath]
  · simp only [bentLogPathDeriv,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_ofNat,one_mul,zero_sub,Pi.sub_apply]
    ring

lemma bentLogPath_continuous : Continuous bentLogPath := by unfold bentLogPath; fun_prop
lemma bentLogPathDeriv_continuous : Continuous bentLogPathDeriv := by
  unfold bentLogPathDeriv
  fun_prop

lemma bentLogDenominator_re (s : ℝ) (w : ℂ) :
    (1-bentLogPath s*w).re=1-s*w.re-s*(1-s)*w.im := by
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,bentLogPath_re,bentLogPath_im]
  ring

lemma bentLogDenominator_im (s : ℝ) (w : ℂ) :
    (1-bentLogPath s*w).im= -s*w.im+s*(1-s)*w.re := by
  simp only [Complex.sub_im,Complex.one_im,Complex.mul_im,bentLogPath_re,bentLogPath_im]
  ring

lemma bentLogDenominator_slit_of_lower {w : ℂ} (hw : w.im < 0)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    1-bentLogPath s*w ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hx : w.re ≤ 0
  · left
    rw [bentLogDenominator_re]
    have h₁ : s*w.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1 hx
    have h₂ : s*(1-s)*w.im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs.1 (by linarith [hs.2])) hw.le
    linarith
  · by_cases hs₀ : s=0
    · left; simp [hs₀]
    · right
      rw [bentLogDenominator_im]
      have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs₀)
      exact ne_of_gt (add_pos_of_pos_of_nonneg
        (by simpa only [neg_mul] using neg_pos.mpr (mul_neg_of_pos_of_neg hsp hw))
        (mul_nonneg (mul_nonneg hs.1 (by linarith [hs.2])) (le_of_not_ge hx)))

lemma bentLogDenominator_slit_of_real_interior {w : ℂ} (hw : w.im=0)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    1-bentLogPath s*w ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hx : w.re ≤ 0
  · left
    rw [bentLogDenominator_re,hw,mul_zero,sub_zero]
    have h := mul_nonpos_of_nonneg_of_nonpos hs.1.le hx
    linarith
  · right
    rw [bentLogDenominator_im,hw,mul_zero,zero_add]
    exact ne_of_gt (mul_pos (mul_pos hs.1 (by linarith [hs.2])) (lt_of_not_ge hx))

lemma bentLogDenominator_ne_zero_of_real {w : ℂ} (hw : w.im=0) (hw₁ : w≠1)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 1-bentLogPath s*w≠0 := by
  by_cases hs₀ : s=0
  · simp [hs₀]
  by_cases hs₁ : s=1
  · simpa [hs₁,sub_eq_zero] using Ne.symm hw₁
  exact Complex.slitPlane_ne_zero (bentLogDenominator_slit_of_real_interior hw
    ⟨lt_of_le_of_ne hs.1 (Ne.symm hs₀),lt_of_le_of_ne hs.2 hs₁⟩)

lemma bentLog_real_log_continuousOn {w : ℂ} (hw : w.im=0) (hw₁ : w≠1) :
    ContinuousOn (fun s => Complex.log (1-bentLogPath s*w)) (Icc (0:ℝ) 1) := by
  have hc : Continuous (fun s => 1-bentLogPath s*w) :=
    continuous_const.sub (bentLogPath_continuous.mul continuous_const)
  intro s hs
  by_cases hsl : 1-bentLogPath s*w ∈ Complex.slitPlane
  · exact hc.continuousWithinAt.clog hsl
  · have hne := bentLogDenominator_ne_zero_of_real hw hw₁ hs
    have hx : (1-bentLogPath s*w).re < 0 := by
      have hneg : (1-bentLogPath s*w).re ≤ 0 :=
        le_of_not_gt (fun h => hsl (Complex.mem_slitPlane_iff.mpr (Or.inl h)))
      have him : (1-bentLogPath s*w).im=0 :=
        not_not.mp (fun h => hsl (Complex.mem_slitPlane_iff.mpr (Or.inr h)))
      have hzero : (1-bentLogPath s*w).re≠0 := by
        intro hr
        exact hne (Complex.ext (by simpa using hr) (by simpa using him))
      exact lt_of_le_of_ne hneg hzero
    have him : (1-bentLogPath s*w).im=0 :=
      not_not.mp (fun h => hsl (Complex.mem_slitPlane_iff.mpr (Or.inr h)))
    have hwp : 0 < w.re := by
      rw [bentLogDenominator_re,hw,mul_zero,sub_zero] at hx
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hs.1 (le_of_not_gt h)
      linarith
    have hm : MapsTo (fun t : ℝ => 1-bentLogPath t*w) (Icc (0:ℝ) 1)
        {z : ℂ | 0 ≤ z.im} := by
      intro t ht
      change 0 ≤ (1-bentLogPath t*w).im
      rw [bentLogDenominator_im,hw,mul_zero,zero_add]
      exact mul_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) hwp.le
    exact (Complex.continuousWithinAt_log_of_re_neg_of_im_zero hx him).comp
      (f := fun t : ℝ => 1-bentLogPath t*w) hc.continuousWithinAt hm

def bentScalarLogIntegrand (w : ℂ) (s : ℝ) : ℂ :=
  -bentLogPathDeriv s*w*(1-bentLogPath s*w)⁻¹

lemma bentScalarLogIntegrand_intervalIntegrable {w : ℂ}
    (hn : ∀ s ∈ Icc (0:ℝ) 1,1-bentLogPath s*w≠0) :
    IntervalIntegrable (bentScalarLogIntegrand w) volume 0 1 := by
  have hc : ContinuousOn (bentScalarLogIntegrand w) (Icc (0:ℝ) 1) :=
    (bentLogPathDeriv_continuous.neg.mul continuous_const).continuousOn.mul
      (ContinuousOn.inv₀
        (continuous_const.sub (bentLogPath_continuous.mul continuous_const)).continuousOn hn)
  exact hc.intervalIntegrable_of_Icc (by norm_num)

theorem bentScalarLog_integral_of_lower {w : ℂ} (hw : w.im < 0) :
    (∫ s in (0:ℝ)..1,bentScalarLogIntegrand w s)=Complex.log (1-w) := by
  have hs : ∀ s ∈ Icc (0:ℝ) 1, 1-bentLogPath s*w ∈ Complex.slitPlane :=
    fun s ht => bentLogDenominator_slit_of_lower hw ht
  have hi := bentScalarLogIntegrand_intervalIntegrable
    (fun s ht => Complex.slitPlane_ne_zero (hs s ht))
  have hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt
      (fun s => Complex.log (1-bentLogPath s*w)) (bentScalarLogIntegrand w s) s := by
    intro s ht
    simpa only [bentScalarLogIntegrand,div_eq_mul_inv,zero_sub,neg_mul,Pi.sub_apply] using!
      (((hasDerivAt_const s (1:ℂ)).sub ((bentLogPath_hasDerivAt s).mul_const w)).clog_real
        (hs s ht))
  have hd' : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt
      (fun s => Complex.log (1-bentLogPath s*w)) (bentScalarLogIntegrand w s) s := by
    simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hd
  simpa only [bentLogPath_zero,
    bentLogPath_one,zero_mul,one_mul,sub_zero,Complex.log_one] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hi

/-- Regular real eigenvalues use the upper value of the logarithm,
including eigenvalues greater than the threshold. -/
theorem bentScalarLog_integral_of_real {w : ℂ} (hw : w.im=0) (hw₁ : w≠1) :
    (∫ s in (0:ℝ)..1,bentScalarLogIntegrand w s)=Complex.log (1-w) := by
  have hi := bentScalarLogIntegrand_intervalIntegrable
    (fun s ht => bentLogDenominator_ne_zero_of_real hw hw₁ ht)
  have hd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt
      (fun s => Complex.log (1-bentLogPath s*w)) (bentScalarLogIntegrand w s) s := by
    intro s ht
    simpa only [bentScalarLogIntegrand,div_eq_mul_inv,zero_sub,neg_mul,Pi.sub_apply] using!
      (((hasDerivAt_const s (1:ℂ)).sub ((bentLogPath_hasDerivAt s).mul_const w)).clog_real
        (bentLogDenominator_slit_of_real_interior hw ht))
  simpa only [bentLogPath_zero,bentLogPath_one,zero_mul,one_mul,sub_zero,
    Complex.log_one] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (0:ℝ) ≤ 1) (bentLog_real_log_continuousOn hw hw₁) hd hi

theorem bentScalarLog_integral_im_real (w : ℝ) (hw : w≠1) :
    (∫ s in (0:ℝ)..1,bentScalarLogIntegrand (w:ℂ) s).im=
      if 1 < w then Real.pi else 0 := by
  rw [bentScalarLog_integral_of_real (by simp) (by exact_mod_cast hw),
    Complex.log_im,← Complex.ofReal_one,← Complex.ofReal_sub]
  by_cases h : 1 < w
  · rw [ite_eq_left h,Complex.arg_ofReal_of_neg (by linarith : 1-w < 0)]
  · rw [ite_eq_right h,Complex.arg_ofReal_of_nonneg (by linarith : 0 ≤ 1-w)]

end HighDimPolya

end
end

/-! ## A finite matrix for each HS section

The coefficient matrix is the finite reverse product of the section's
output and input maps. Its trace equals the original section trace,
and its characteristic roots retain their polynomial multiplicities.
No passage of those multiplicities to the full operator is asserted.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Set
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

local instance : DecidableEq κ := Classical.decEq κ

def finiteHSOutput (x : ℓ²(κ,H)) (F : Finset κ) : (F → ℂ) →ₗ[ℂ] H where
  toFun u := ∑ k : F,u k • x k
  map_add' u v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z u := by
    simp only [Pi.smul_apply,smul_smul,Finset.smul_sum,smul_eq_mul,RingHom.id_apply]

def finiteHSInput (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (y : ℓ²(ι,G)) (F : Finset κ) : H →ₗ[ℂ] (F → ℂ) :=
  LinearMap.pi (fun k => ((innerSL ℂ (c k)).comp (columnOperator b y)).toLinearMap)

def finiteHSCoefficientMatrix (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) : Matrix F F ℂ :=
  fun i j => ⟪c i,columnOperator b y (x j)⟫_ℂ

lemma finiteHSCompression_linear_factor (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) :
    (finiteHSCompression b c x y F).toLinearMap=
      (finiteHSOutput x F).comp (finiteHSInput b c y F) := by
  apply LinearMap.ext
  intro v
  change finiteHSCompression b c x y F v=
    ∑ k : F,⟪c k,columnOperator b y v⟫_ℂ • x k
  rw [finiteHSCompression_apply]
  exact (Finset.sum_coe_sort F (fun k : κ => ⟪c k,columnOperator b y v⟫_ℂ • x k)).symm

omit [CompleteSpace H] in
lemma finiteHSCoefficientMatrix_linear_factor (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) :
    Matrix.mulVecLin (finiteHSCoefficientMatrix b c x y F)=
      (finiteHSInput b c y F).comp (finiteHSOutput x F) := by
  apply LinearMap.ext
  intro v
  funext i
  change (Matrix.mulVecLin (finiteHSCoefficientMatrix b c x y F) v) i=
    ⟪c i,columnOperator b y (∑ k : F,v k • x k)⟫_ℂ
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    finiteHSCoefficientMatrix,map_sum,map_smul,inner_sum,inner_smul_right,mul_comm]

theorem finiteHSCompression_matrix_trace (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) :
    (∑' i,⟪b i,finiteHSCompression b c x y F (b i)⟫_ℂ)=
      (finiteHSCoefficientMatrix b c x y F).trace := by
  rw [(finiteHSCompression_trace b c x y F).2]
  simp only [Matrix.trace,Matrix.diag,finiteHSCoefficientMatrix]
  exact (Finset.sum_coe_sort F (fun k : κ => ⟪c k,columnOperator b y (x k)⟫_ℂ)).symm

theorem finiteHSCompression_matrix_roots_trace (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) :
    (∑' i,⟪b i,finiteHSCompression b c x y F (b i)⟫_ℂ)=
      (finiteHSCoefficientMatrix b c x y F).charpoly.roots.sum := by
  rw [finiteHSCompression_matrix_trace,Matrix.trace_eq_sum_roots_charpoly]

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def finiteQuantumMatrix {l : ℝ} (hl : 0<l) (γ z : ℂ) (F : Finset κ) : Matrix F F ℂ :=
  finiteHSCoefficientMatrix b c (D.fixedTraceLeft b c) (D.fixedTraceRight b hl γ z) F

def finiteQuantumDeterminant {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z : ℂ) (F : Finset κ) : ℂ :=
  Matrix.det (1-(a:ℂ)⁻¹ • D.finiteQuantumMatrix b c hl γ z F)

theorem finiteQuantumMatrix_roots_trace {l : ℝ} (hl : 0<l)
    (γ z : ℂ) (F : Finset κ) :
    (∑' i,⟪b i,D.finiteQuantumCompression b c hl γ z F (b i)⟫_ℂ)=
      (D.finiteQuantumMatrix b c hl γ z F).charpoly.roots.sum :=
  finiteHSCompression_matrix_roots_trace b c _ _ F

theorem finiteQuantumMatrix_entry_holomorphic {l : ℝ} (hl : 0<l)
    (γ : ℂ) (F : Finset κ) (i j : F) :
    DifferentiableOn ℂ (fun z => D.finiteQuantumMatrix b c hl γ z F i j)
      (primaryStrip n) := by
  have hB : DifferentiableOn ℂ
      (fun z => columnOperator b (D.fixedTraceRight b hl γ z)) (primaryStrip n) := by
    intro z hz
    exact (columnOperator b).differentiableAt.comp_differentiableWithinAt
      z (D.fixedTraceRight_holomorphic b hl γ z hz)
  have he := hB.clm_apply (differentiableOn_const (D.fixedTraceLeft b c j))
  intro z hz
  exact (innerSL ℂ (c i)).differentiableAt.comp_differentiableWithinAt z (he z hz)

theorem finiteQuantumDeterminant_holomorphic {l : ℝ} (hl : 0<l)
    (γ : ℂ) (a : ℝ) (F : Finset κ) :
    DifferentiableOn ℂ (fun z => D.finiteQuantumDeterminant b c hl γ a z F)
      (primaryStrip n) := by
  classical
  unfold finiteQuantumDeterminant
  simp only [Matrix.det_apply',Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have hsum : DifferentiableOn ℂ
    (∑ p : Equiv.Perm F,fun z => ((Equiv.Perm.sign p:ℤ):ℂ)*
      ∏ i : F,((1:Matrix F F ℂ) (p i) i-(a:ℂ)⁻¹*D.finiteQuantumMatrix b c hl γ z F (p i) i))
    (primaryStrip n) := by
    apply DifferentiableOn.sum
    intro p hp
    apply DifferentiableOn.const_mul
    apply DifferentiableOn.fun_finsetProd
    intro i hi
    exact (differentiableOn_const _).sub
      ((D.finiteQuantumMatrix_entry_holomorphic b c hl γ F _ _).const_mul (a:ℂ)⁻¹)
  apply hsum.congr
  intro z hz
  simp only [Finset.sum_apply]

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Nonzero generalized multiplicities of the finite sections

The two products output ∘ input and input ∘ output have the
same generalized eigenspace dimension at every nonzero eigenvalue,
including the union of all generalized eigenspaces. The ambient
domain Hilbert space is not assumed finite dimensional.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Module Set
open scoped ENat
set_option backward.isDefEq.respectTransparency false

section Products
variable {𝕜 V U : Type*} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup U] [Module 𝕜 U]

lemma shifted_power_apply_of_kernel (f : Module.End 𝕜 V) (μ : 𝕜)
    {v : V} (hv : f v=0) (k : ℕ) :
    ((f-μ • 1)^k) v=(-μ)^k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih]
    simp only [map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      one_apply_eq_self,hv,zero_sub]
    rw [pow_succ',mul_smul,neg_smul,smul_smul]
    simp only [smul_neg,smul_smul,mul_comm]

lemma genEigenspace_nonzero_kernel (f : Module.End 𝕜 V)
    {μ : 𝕜} (hμ : μ≠0) {k : ℕ∞} {v : V}
    (hv : v ∈ f.genEigenspace μ k) (hf : f v=0) : v=0 := by
  obtain ⟨m,hm,hv⟩ := Module.End.mem_genEigenspace.mp hv
  rw [LinearMap.mem_ker,shifted_power_apply_of_kernel f μ hf] at hv
  exact (smul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hμ))

def productGenEigenspaceInput (A : U →ₗ[𝕜] V) (B : V →ₗ[𝕜] U)
    (μ : 𝕜) (k : ℕ∞) :
    Module.End.genEigenspace (A.comp B) μ k →ₗ[𝕜]
      Module.End.genEigenspace (B.comp A) μ k :=
  B.restrict (Module.End.mapsTo_genEigenspace_of_comp B
    (by rw [LinearMap.comp_assoc]) μ k)

lemma productGenEigenspaceInput_injective (A : U →ₗ[𝕜] V) (B : V →ₗ[𝕜] U)
    {μ : 𝕜} (hμ : μ≠0) (k : ℕ∞) :
    Function.Injective (productGenEigenspaceInput A B μ k) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  have hB : B v.1=0 := by
    exact congrArg Subtype.val (LinearMap.mem_ker.mp hv)
  have hAB : (A.comp B) v.1=0 := by simp only [LinearMap.comp_apply,hB,map_zero]
  exact Subtype.ext (genEigenspace_nonzero_kernel (A.comp B) hμ v.2 hAB)

theorem product_genEigenspace_finrank [FiniteDimensional 𝕜 U]
    (A : U →ₗ[𝕜] V) (B : V →ₗ[𝕜] U) {μ : 𝕜} (hμ : μ≠0) (k : ℕ∞) :
    finrank 𝕜 (Module.End.genEigenspace (A.comp B) μ k)=
      finrank 𝕜 (Module.End.genEigenspace (B.comp A) μ k) := by
  let : FiniteDimensional 𝕜 (Module.End.genEigenspace (A.comp B) μ k) :=
    FiniteDimensional.of_injective (productGenEigenspaceInput A B μ k)
      (productGenEigenspaceInput_injective A B hμ k)
  exact le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (productGenEigenspaceInput_injective A B hμ k))
    (LinearMap.finrank_le_finrank_of_injective (productGenEigenspaceInput_injective B A hμ k))

theorem product_maxGenEigenspace_finite [FiniteDimensional 𝕜 U]
    (A : U →ₗ[𝕜] V) (B : V →ₗ[𝕜] U) {μ : 𝕜} (hμ : μ≠0) :
    FiniteDimensional 𝕜 (Module.End.maxGenEigenspace (A.comp B) μ) :=
  FiniteDimensional.of_injective (productGenEigenspaceInput A B μ ⊤)
    (productGenEigenspaceInput_injective A B hμ ⊤)

theorem product_maxGenEigenspace_charpoly [FiniteDimensional 𝕜 U]
    (A : U →ₗ[𝕜] V) (B : V →ₗ[𝕜] U) {μ : 𝕜} (hμ : μ≠0) :
    finrank 𝕜 (Module.End.maxGenEigenspace (A.comp B) μ)=
      (B.comp A).charpoly.rootMultiplicity μ := by
  rw [Module.End.maxGenEigenspace,product_genEigenspace_finrank A B hμ ⊤]
  exact LinearMap.finrank_maxGenEigenspace_eq (B.comp A) μ

end Products

section ActualSections
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace lp
variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

local instance : DecidableEq κ := Classical.decEq κ

theorem finiteHSCompression_generalized_multiplicity
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) {μ : ℂ} (hμ : μ≠0) (k : ℕ∞) :
    finrank ℂ (Module.End.genEigenspace (finiteHSCompression b c x y F).toLinearMap μ k)=
      finrank ℂ (Module.End.genEigenspace
        (Matrix.mulVecLin (finiteHSCoefficientMatrix b c x y F)) μ k) := by
  rw [finiteHSCompression_linear_factor,finiteHSCoefficientMatrix_linear_factor]
  exact product_genEigenspace_finrank _ _ hμ k

theorem finiteHSCompression_algebraic_multiplicity
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) {μ : ℂ} (hμ : μ≠0) :
    finrank ℂ (Module.End.maxGenEigenspace (finiteHSCompression b c x y F).toLinearMap μ)=
      (finiteHSCoefficientMatrix b c x y F).charpoly.roots.count μ := by
  rw [Polynomial.count_roots]
  rw [finiteHSCompression_linear_factor]
  have h := product_maxGenEigenspace_charpoly (finiteHSOutput x F)
    (finiteHSInput b c y F) hμ
  rw [← finiteHSCoefficientMatrix_linear_factor] at h
  simpa only [Matrix.charpoly_mulVecLin] using h

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

theorem finiteQuantumCompression_algebraic_multiplicity {l : ℝ}
    (hl : 0<l) (γ z : ℂ) (F : Finset κ) {μ : ℂ} (hμ : μ≠0) :
    finrank ℂ (Module.End.maxGenEigenspace
      (D.finiteQuantumCompression b c hl γ z F).toLinearMap μ)=
      (D.finiteQuantumMatrix b c hl γ z F).charpoly.roots.count μ :=
  finiteHSCompression_algebraic_multiplicity b c _ _ F hμ

end PrimaryProfileData
end ActualSections
end HighDimPolya

end
end

/-! ## Finite determinants with characteristic multiplicities

These are the determinants of the concrete reverse-product matrices.
The product formula keeps the complete characteristic-root multiset,
including zeros. No infinite Fredholm determinant is defined here.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Module
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

section Matrices
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_det_one_sub_smul_roots (A : Matrix ι ι ℂ)
    {a : ℂ} (ha : a≠0) :
    Matrix.det (1-a⁻¹ • A)=
      (A.charpoly.roots.map (fun μ => 1-a⁻¹*μ)).prod := by
  have hs : 1-a⁻¹ • A=a⁻¹ • (Matrix.scalar ι a-A) := by
    ext i j
    by_cases hij : i=j <;>
      simp [Matrix.scalar_apply,hij,
        smul_eq_mul,mul_sub,ha]
  have hc : A.charpoly.roots.card=Fintype.card ι := by
    rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim]
  rw [hs,Matrix.det_smul,← Matrix.eval_charpoly,
    (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic A.charpoly_monic]
  have he : (fun μ : ℂ => 1-a⁻¹*μ)=(fun μ => a⁻¹*(a-μ)) := by
    funext μ
    rw [mul_sub,inv_mul_cancel₀ ha]
  rw [he,Multiset.prod_map_mul]
  simp only [Multiset.map_const',Multiset.prod_replicate,hc]

theorem matrix_det_one_sub_smul_zero_iff (A : Matrix ι ι ℂ)
    {a : ℂ} (ha : a≠0) :
    Matrix.det (1-a⁻¹ • A)=0 ↔ a ∈ A.charpoly.roots := by
  rw [matrix_det_one_sub_smul_roots A ha,Multiset.prod_eq_zero_iff,
    Multiset.mem_map]
  constructor
  · rintro ⟨μ,hμ,he⟩
    have he' : a=μ := by
      have hmul := congrArg (fun z : ℂ => a*z) he
      simp only [mul_sub,mul_one,mul_zero,← mul_assoc,mul_inv_cancel₀ ha,one_mul,
        sub_eq_zero] at hmul
      exact hmul
    exact he' ▸ hμ
  · intro ha'
    exact ⟨a,ha',by rw [inv_mul_cancel₀ ha,sub_self]⟩

end Matrices

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

local instance : DecidableEq κ := Classical.decEq κ

theorem finiteQuantumDeterminant_roots {l a : ℝ}
    (hl : 0<l) (ha : a≠0) (γ z : ℂ) (F : Finset κ) :
    D.finiteQuantumDeterminant b c hl γ a z F=
      ((D.finiteQuantumMatrix b c hl γ z F).charpoly.roots.map
        (fun μ => 1-(a:ℂ)⁻¹*μ)).prod :=
  matrix_det_one_sub_smul_roots _ (Complex.ofReal_ne_zero.mpr ha)

theorem finiteQuantumDeterminant_zero_iff_multiplicity {l a : ℝ}
    (hl : 0<l) (ha : a≠0) (γ z : ℂ) (F : Finset κ) :
    D.finiteQuantumDeterminant b c hl γ a z F=0 ↔
      0<finrank ℂ (Module.End.maxGenEigenspace
        (D.finiteQuantumCompression b c hl γ z F).toLinearMap (a:ℂ)) := by
  rw [D.finiteQuantumCompression_algebraic_multiplicity b c hl γ z F
    (Complex.ofReal_ne_zero.mpr ha)]
  exact (matrix_det_one_sub_smul_zero_iff _ (Complex.ofReal_ne_zero.mpr ha)).trans
    Multiset.count_pos.symm

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Uniform continuity of the resolvent ray

The entire ray is a single continuous function on the compact unit
interval. Its actual inverse is continuous in the uniform norm near
every regular ray. This yields convergence of the HS factor
of the principal logarithm, without a spectral trace assumption.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Set
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

variable {H G ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def logRayDenominatorPath (X : H →L[ℂ] H) :
    C(Icc (0:ℝ) 1,H →L[ℂ] H) :=
  ⟨fun t => logRayDenominator X t,by
    unfold logRayDenominator
    fun_prop⟩

lemma logRayDenominatorPath_lipschitz :
    LipschitzWith 1 (logRayDenominatorPath (H := H)) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  apply (ContinuousMap.norm_le _ (norm_nonneg (X-Y))).mpr
  intro t
  change ‖logRayDenominator X t-logRayDenominator Y t‖≤‖X-Y‖
  have he : logRayDenominator X t-logRayDenominator Y t= -(t:ℂ) • (X-Y) := by
    simp only [logRayDenominator,smul_sub,neg_smul]
    abel
  rw [he,norm_smul,norm_neg,Complex.norm_real,Real.norm_of_nonneg t.2.1]
  exact (mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)).trans_eq (one_mul _)

lemma logRayDenominatorPath_isUnit_iff (X : H →L[ℂ] H) :
    IsUnit (logRayDenominatorPath X) ↔ LogRayRegular X := by
  rw [ContinuousMap.isUnit_iff_forall_isUnit]
  exact ⟨fun h t ht => h ⟨t,ht⟩,fun h t => h t t.2⟩

lemma logRayDenominatorPath_inverse_apply (X : H →L[ℂ] H)
    (hX : LogRayRegular X) (t : Icc (0:ℝ) 1) :
    Ring.inverse (logRayDenominatorPath X) t=logRayInverse X t := by
  let ev : C(Icc (0:ℝ) 1,H →L[ℂ] H) →* (H →L[ℂ] H) :=
    FunLike.evalMonoidHom C(Icc (0:ℝ) 1,H →L[ℂ] H) t
  exact (logRayDenominatorPath_isUnit_iff X).mpr hX |>.map_ringInverse ev

theorem logRayRegular_eventually {J : Type*} {L : Filter J}
    {X : J → H →L[ℂ] H} {X₀ : H →L[ℂ] H}
    (hX : Tendsto X L (𝓝 X₀)) (hreg : LogRayRegular X₀) :
    ∀ᶠ j in L,LogRayRegular (X j) := by
  have ht := logRayDenominatorPath_lipschitz.continuous.tendsto X₀ |>.comp hX
  have hu := (logRayDenominatorPath_isUnit_iff X₀).mpr hreg
  have he := ht.eventually (Units.isOpen.mem_nhds hu)
  exact he.mono (fun j hj => (logRayDenominatorPath_isUnit_iff (X j)).mp hj)

theorem logRayDenominatorPath_inverse_tendsto {J : Type*} {L : Filter J}
    {X : J → H →L[ℂ] H} {X₀ : H →L[ℂ] H}
    (hX : Tendsto X L (𝓝 X₀)) (hreg : LogRayRegular X₀) :
    Tendsto (fun j => Ring.inverse (logRayDenominatorPath (X j))) L
      (𝓝 (Ring.inverse (logRayDenominatorPath X₀))) := by
  have hu := (logRayDenominatorPath_isUnit_iff X₀).mpr hreg
  have hi : ContinuousAt Ring.inverse (logRayDenominatorPath X₀) := by
    rw [← hu.unit_spec]
    exact NormedRing.inverse_continuousAt _
  exact hi.tendsto.comp (logRayDenominatorPath_lipschitz.continuous.tendsto X₀ |>.comp hX)

set_option maxHeartbeats 1600000 in
theorem principalRayHSRight_tendsto {J : Type*} {L : Filter J}
    (b : HilbertBasis ι ℂ H) (y : ℓ²(ι,G)) (a : ℝ)
    {A : J → H →L[ℂ] H} {A₀ : H →L[ℂ] H}
    (hA : Tendsto A L (𝓝 A₀)) (hreg : LogRayRegular ((a:ℂ)⁻¹ • A₀)) :
    Tendsto (fun j => principalRayHSRight b y (A j) a) L
      (𝓝 (principalRayHSRight b y A₀ a)) := by
  let X := fun j => (a:ℂ)⁻¹ • A j
  let X₀ := (a:ℂ)⁻¹ • A₀
  have hX : Tendsto X L (𝓝 X₀) := hA.const_smul (a:ℂ)⁻¹
  have hunit := logRayRegular_eventually hX hreg
  have hi := logRayDenominatorPath_inverse_tendsto hX hreg
  let C := ‖(a:ℂ)⁻¹‖*‖y‖
  have hb : ∀ᶠ j in L,
      ‖principalRayHSRight b y (A j) a-principalRayHSRight b y A₀ a‖≤
        C*‖Ring.inverse (logRayDenominatorPath (X j))-
          Ring.inverse (logRayDenominatorPath X₀)‖ := by
    filter_upwards [hunit] with j hj
    rw [principalRayHSRight,principalRayHSRight,← intervalIntegral.integral_sub
      (principalRayHSRightIntegrand_intervalIntegrable b y (A j) a hj)
      (principalRayHSRightIntegrand_intervalIntegrable b y A₀ a hreg)]
    have hbound (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
        ‖principalRayHSRightIntegrand b y (A j) a t-
          principalRayHSRightIntegrand b y A₀ a t‖≤
        C*‖Ring.inverse (logRayDenominatorPath (X j))-
          Ring.inverse (logRayDenominatorPath X₀)‖ := by
      have he : principalRayHSRightIntegrand b y (A j) a t-
          principalRayHSRightIntegrand b y A₀ a t=
          -((a:ℂ)⁻¹ • hsColumnsRightAction b y (logRayInverse (X j) t-
            logRayInverse X₀ t)) := by
        change -((a:ℂ)⁻¹ • hsColumnsRightMap b y _)-
          -((a:ℂ)⁻¹ • hsColumnsRightMap b y _)=
            -((a:ℂ)⁻¹ • hsColumnsRightMap b y (_-_))
        rw [map_sub,smul_sub]
        dsimp only [X,X₀]
        abel
      rw [he,norm_neg,norm_smul]
      have hp : ‖logRayInverse (X j) t-logRayInverse X₀ t‖≤
          ‖Ring.inverse (logRayDenominatorPath (X j))-
            Ring.inverse (logRayDenominatorPath X₀)‖ := by
        have hv := (Ring.inverse (logRayDenominatorPath (X j))-
          Ring.inverse (logRayDenominatorPath X₀)).norm_coe_le_norm
            ⟨t,ht.1.le,ht.2⟩
        simpa only [sub_apply,
          logRayDenominatorPath_inverse_apply (X j) hj,
          logRayDenominatorPath_inverse_apply X₀ hreg] using hv
      exact (mul_le_mul_of_nonneg_left
        ((hsColumnsRightAction_norm_le b y _).trans
          (mul_le_mul_of_nonneg_left hp (norm_nonneg y))) (norm_nonneg _)).trans_eq
        (by dsimp only [C]; ring)
    simpa only [sub_zero,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
        (by simpa only [uIoc_of_le (by norm_num : (0:ℝ)≤1)] using hbound)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun j => C*‖Ring.inverse (logRayDenominatorPath (X j))-
      Ring.inverse (logRayDenominatorPath X₀)‖) L (𝓝 (0:ℝ)) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (hi.sub_const (Ring.inverse (logRayDenominatorPath X₀))).norm.const_mul C
  exact squeeze_zero' (Eventually.of_forall (fun j => norm_nonneg _)) hb ht

end HighDimPolya

end
end

/-! ## The finite-section logarithms converge to the original trace

The ray regularity of the original operator implies eventual
regularity of the concrete finite sections. The two HS
factors, rather than eigenvalue lists, give trace convergence.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Set
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

local instance : DecidableEq κ := Classical.decEq κ

theorem finiteHSCompression_tendsto (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) :
    Tendsto (finiteHSCompression b c x y) atTop
      (𝓝 ((columnOperator c x).comp (columnOperator b y))) := by
  have hC : Continuous (fun u : ℓ²(κ,H) =>
      (columnOperator c u).comp (columnOperator b y)) :=
    (columnOperator c).continuous.clm_comp_const _
  exact hC.tendsto x |>.comp (finiteHSColumns_tendsto x)

theorem finiteHSCompression_logRayRegular_eventually
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (a : ℝ)
    (hreg : LogRayRegular ((a:ℂ)⁻¹ •
      (columnOperator c x).comp (columnOperator b y))) :
    ∀ᶠ F : Finset κ in atTop,
      LogRayRegular ((a:ℂ)⁻¹ • finiteHSCompression b c x y F) :=
  logRayRegular_eventually ((finiteHSCompression_tendsto b c x y).const_smul (a:ℂ)⁻¹) hreg

set_option maxHeartbeats 1600000 in
theorem finiteHSCompression_principalLogTrace_tendsto
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (a : ℝ)
    (hreg : LogRayRegular ((a:ℂ)⁻¹ •
      (columnOperator c x).comp (columnOperator b y))) :
    Tendsto (fun F : Finset κ =>
      ∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ • finiteHSCompression b c x y F) (b i)⟫_ℂ)
      atTop (𝓝 (∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ •
        (columnOperator c x).comp (columnOperator b y)) (b i)⟫_ℂ)) := by
  have hy := principalRayHSRight_tendsto b y a (finiteHSCompression_tendsto b c x y) hreg
  have htrace := (hsRectangularTraceMap b c).continuous₂.tendsto
    (x,principalRayHSRight b y ((columnOperator c x).comp (columnOperator b y)) a) |>.comp
      ((finiteHSColumns_tendsto x).prodMk_nhds hy)
  have he : (fun F : Finset κ =>
      ∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ • finiteHSCompression b c x y F) (b i)⟫_ℂ)
      =ᶠ[atTop] (fun F => hsRectangularTrace b c (finiteHSColumns x F)
        (principalRayHSRight b y (finiteHSCompression b c x y F) a)) := by
    filter_upwards [finiteHSCompression_logRayRegular_eventually b c x y a hreg] with F hF
    exact (principalRayLog_trace_HS_identity b c (finiteHSColumns x F) y
      (finiteHSCompression b c x y F) a rfl hF).2
  rw [(principalRayLog_trace_HS_identity b c x y _ a rfl hreg).2]
  exact htrace.congr' he.symm

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include hs c in
theorem finiteQuantumCompression_logRayRegular_eventually {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryUpperStrip n) :
    ∀ᶠ F : Finset κ in atTop,
      LogRayRegular ((a:ℂ)⁻¹ • D.finiteQuantumCompression b c hl (γ:ℂ) z F) := by
  apply finiteHSCompression_logRayRegular_eventually
  rw [← D.correctedCompression_fixed_HS_factor hs b c hl (γ:ℂ)]
  exact logRayRegular_of_positive_resolvent _ ha (fun s hs' =>
    D.correctedCompression_upper_resolvent hs b hl γ hγ hz.1 hz.2
      (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp))

theorem finiteQuantumPrincipalLogTrace_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryUpperStrip n) :
    Tendsto (fun F : Finset κ =>
      ∑' i,⟪b i,principalRayLog
        ((a:ℂ)⁻¹ • D.finiteQuantumCompression b c hl (γ:ℂ) z F) (b i)⟫_ℂ)
      atTop (𝓝 (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z)) := by
  have hreg : LogRayRegular ((a:ℂ)⁻¹ •
      (columnOperator c (D.fixedTraceLeft b c)).comp
        (columnOperator b (D.fixedTraceRight b hl (γ:ℂ) z))) := by
    rw [← D.correctedCompression_fixed_HS_factor hs b c hl (γ:ℂ)]
    exact logRayRegular_of_positive_resolvent _ ha (fun s hs' =>
      D.correctedCompression_upper_resolvent hs b hl γ hγ hz.1 hz.2
        (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp))
  have h := finiteHSCompression_principalLogTrace_tendsto b c
    (D.fixedTraceLeft b c) (D.fixedTraceRight b hl (γ:ℂ) z) a hreg
  rw [← D.correctedCompression_fixed_HS_factor hs b c hl (γ:ℂ)] at h
  exact h

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Resolvents of the section and its reverse matrix

The finite reverse product is invertible whenever the original
section denominator is invertible. Its inverse reconstructs the
actual input-resolvent-output product, with no normality assumption.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Module Set
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false

section LinearProducts
variable {𝕜 U V : Type*} [Field 𝕜]
  [AddCommGroup U] [Module 𝕜 U] [AddCommGroup V] [Module 𝕜 V]

lemma product_denominator_intertwine (A : U →ₗ[𝕜] V) (B : V →ₗ[𝕜] U) (s : 𝕜) :
    (1-s • B.comp A).comp B=B.comp (1-s • A.comp B) := by
  ext v
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    one_apply_eq_self,map_sub,map_smul]

lemma product_denominator_injective (A : U →ₗ[𝕜] V) (B : V →ₗ[𝕜] U) (s : 𝕜)
    (h : Function.Injective (1-s • A.comp B : Module.End 𝕜 V)) :
    Function.Injective (1-s • B.comp A : Module.End 𝕜 U) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro u hu
  have he := LinearMap.mem_ker.mp hu
  have hAu : A u=0 := by
    apply h
    have hi := congrArg (fun f : U →ₗ[𝕜] V => f u)
      (product_denominator_intertwine B A s)
    simpa only [LinearMap.comp_apply,he,map_zero] using hi
  change u=0
  simpa only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,
    LinearMap.comp_apply,hAu,map_zero,smul_zero,sub_zero] using he

theorem product_denominator_isUnit [FiniteDimensional 𝕜 U]
    (A : U →ₗ[𝕜] V) (B : V →ₗ[𝕜] U) (s : 𝕜)
    (h : Function.Injective (1-s • A.comp B : Module.End 𝕜 V)) : IsUnit (1-s • B.comp A) :=
  (LinearMap.isUnit_iff_ker_eq_bot _).mpr
    (LinearMap.ker_eq_bot.mpr (product_denominator_injective A B s h))

lemma product_resolvent_reverse (A : U →ₗ[𝕜] V) (B : V →ₗ[𝕜] U)
    (R : Module.End 𝕜 V) (S : Module.End 𝕜 U) (s : 𝕜)
    (hR : (1-s • A.comp B).comp R=1)
    (hS : S.comp (1-s • B.comp A)=1) :
    B.comp (R.comp A)=S.comp (B.comp A) := by
  have he : (1-s • B.comp A).comp (B.comp (R.comp A))=B.comp A := by
    ext u
    have h := congrArg (fun f : Module.End 𝕜 V => B (f (A u))) hR
    simpa only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      one_apply_eq_self,map_sub,map_smul] using h
  calc
    B.comp (R.comp A)=(S.comp (1-s • B.comp A)).comp (B.comp (R.comp A)) := by
      rw [hS,Module.End.one_eq_id,LinearMap.id_comp]
    _ = S.comp (B.comp A) := by rw [LinearMap.comp_assoc,he]

end LinearProducts

section Sections
variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
local instance : DecidableEq κ := Classical.decEq κ

lemma mulVecLin_sub {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    (A-B).mulVecLin = A.mulVecLin - B.mulVecLin :=
  map_sub (Matrix.mulVecBilin ℂ ℂ) A B

lemma mulVecLin_smul {n : Type*} [Fintype n] (s : ℂ) (A : Matrix n n ℂ) :
    (s • A).mulVecLin = s • A.mulVecLin :=
  map_smul (Matrix.mulVecBilin ℂ ℂ) s A

theorem finiteHSCompression_matrix_denominator_unit
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) (s : ℂ)
    (hu : IsUnit (1-s • finiteHSCompression b c x y F)) :
    IsUnit (1-s • finiteHSCoefficientMatrix b c x y F) := by
  apply Matrix.isUnit_mulVecLin_iff.mp
  rw [mulVecLin_sub,mulVecLin_smul,Matrix.mulVecLin_one,finiteHSCoefficientMatrix_linear_factor]
  apply product_denominator_isUnit
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  have hv' : (1-s • finiteHSCompression b c x y F) v=0 := by
    rw [← finiteHSCompression_linear_factor] at hv
    exact LinearMap.mem_ker.mp hv
  have he := congrArg (fun T : H →L[ℂ] H => T v) (hu.unit.inv_mul)
  rw [hu.unit_spec] at he
  change (↑hu.unit⁻¹ : H →L[ℂ] H) ((1-s • finiteHSCompression b c x y F) v)=v at he
  rw [hv',map_zero] at he
  exact he.symm

theorem finiteHSCompression_reverse_resolvent_matrix
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) (s : ℂ)
    (hu : IsUnit (1-s • finiteHSCompression b c x y F)) :
    LinearMap.toMatrix' ((finiteHSInput b c y F).comp
      ((Ring.inverse (1-s • finiteHSCompression b c x y F)).toLinearMap.comp
        (finiteHSOutput x F)))=
      (1-s • finiteHSCoefficientMatrix b c x y F)⁻¹*
        finiteHSCoefficientMatrix b c x y F := by
  let M := finiteHSCoefficientMatrix b c x y F
  let P := finiteHSCompression b c x y F
  have hM : IsUnit (1-s • M) := finiteHSCompression_matrix_denominator_unit b c x y F s hu
  have hd : IsUnit (Matrix.det (1-s • M)) := (Matrix.isUnit_iff_isUnit_det _).mp hM
  apply Matrix.mulVecLin_injective
  rw [LinearMap.mulVecLin_toMatrix',Matrix.mulVecLin_mul,finiteHSCoefficientMatrix_linear_factor]
  apply product_resolvent_reverse _ _ _ _ s
  · rw [← finiteHSCompression_linear_factor]
    have h := Ring.mul_inverse_cancel (1-s • P) hu
    exact congrArg ContinuousLinearMap.toLinearMap h
  · have h := Matrix.nonsing_inv_mul (1-s • M) hd
    have hl := congrArg Matrix.mulVecLin h
    simpa only [Matrix.mulVecLin_mul,mulVecLin_sub,mulVecLin_smul,Matrix.mulVecLin_one,Module.End.one_eq_id,
      finiteHSCoefficientMatrix_linear_factor,M] using hl

omit [CompleteSpace H] in
lemma finiteHSOutput_single (x : ℓ²(κ,H)) (F : Finset κ) (k : F) :
    finiteHSOutput x F (Pi.single k 1)=x k := by
  classical
  simp [finiteHSOutput,Pi.single_apply]

theorem finiteHSCompression_reverse_resolvent_trace
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) (s : ℂ)
    (hu : IsUnit (1-s • finiteHSCompression b c x y F)) :
    Matrix.trace ((1-s • finiteHSCoefficientMatrix b c x y F)⁻¹*
        finiteHSCoefficientMatrix b c x y F)=
      ∑ k ∈ F,⟪c k,columnOperator b y
        (Ring.inverse (1-s • finiteHSCompression b c x y F) (x k))⟫_ℂ := by
  rw [← finiteHSCompression_reverse_resolvent_matrix b c x y F s hu]
  simp only [Matrix.trace,Matrix.diag,LinearMap.toMatrix'_apply,LinearMap.comp_apply,
    finiteHSOutput_single]
  change (∑ k : F,⟪c k,columnOperator b y
      (Ring.inverse (1-s • finiteHSCompression b c x y F) (x k))⟫_ℂ)=_
  exact Finset.sum_coe_sort F (fun k : κ => ⟪c k,columnOperator b y
    (Ring.inverse (1-s • finiteHSCompression b c x y F) (x k))⟫_ℂ)

set_option maxHeartbeats 1600000 in
theorem finiteHSCompression_principalLogTrace_matrix_integral
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) (a : ℝ)
    (hreg : LogRayRegular ((a:ℂ)⁻¹ • finiteHSCompression b c x y F)) :
    (∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ • finiteHSCompression b c x y F) (b i)⟫_ℂ)=
      ∫ t in (0:ℝ)..1,-(a:ℂ)⁻¹*
        Matrix.trace ((1-((t:ℂ)*(a:ℂ)⁻¹) • finiteHSCoefficientMatrix b c x y F)⁻¹*
          finiteHSCoefficientMatrix b c x y F) := by
  let P := finiteHSCompression b c x y F
  rw [(principalRayLog_trace_HS_identity b c (finiteHSColumns x F) y P a rfl hreg).2]
  have he := (hsRectangularTraceMap b c (finiteHSColumns x F)).intervalIntegral_comp_comm
    (principalRayHSRightIntegrand_intervalIntegrable b y P a hreg)
  rw [principalRayHSRight]
  change (hsRectangularTraceMap b c (finiteHSColumns x F))
    (∫ t in (0:ℝ)..1,principalRayHSRightIntegrand b y P a t)=_
  rw [← he]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht
  have hu : IsUnit (1-((t:ℂ)*(a:ℂ)⁻¹) • P) := by
    simpa only [logRayDenominator,smul_smul] using hreg t ht'
  dsimp only []
  rw [hsRectangularTraceMap_apply,hsRectangularTrace_eq]
  change (∑' i,⟪b i,finiteHSCompression b c x
      (principalRayHSRightIntegrand b y P a t) F (b i)⟫_ℂ)=_
  rw [(finiteHSCompression_trace b c x _ F).2,
    finiteHSCompression_reverse_resolvent_trace b c x y F _ hu]
  simp only [principalRayHSRightIntegrand,map_neg,map_smul,columnOperator_rightAction,
    neg_apply,smul_apply,comp_apply,inner_neg_right,inner_smul_right,Finset.mul_sum,
    neg_mul,logRayInverse,logRayDenominator,smul_smul]
  rfl

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

theorem finiteQuantumMatrix_rayTrace_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryUpperStrip n) :
    Filter.Tendsto (fun F : Finset κ =>
      ∫ t in (0:ℝ)..1,-(a:ℂ)⁻¹*
        Matrix.trace ((1-((t:ℂ)*(a:ℂ)⁻¹) • D.finiteQuantumMatrix b c hl (γ:ℂ) z F)⁻¹*
          D.finiteQuantumMatrix b c hl (γ:ℂ) z F))
      Filter.atTop (𝓝 (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z)) := by
  have he : (fun F : Finset κ =>
      ∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ •
        D.finiteQuantumCompression b c hl (γ:ℂ) z F) (b i)⟫_ℂ)=ᶠ[Filter.atTop]
      (fun F => ∫ t in (0:ℝ)..1,-(a:ℂ)⁻¹*
        Matrix.trace ((1-((t:ℂ)*(a:ℂ)⁻¹) • D.finiteQuantumMatrix b c hl (γ:ℂ) z F)⁻¹*
          D.finiteQuantumMatrix b c hl (γ:ℂ) z F)) := by
    filter_upwards [D.finiteQuantumCompression_logRayRegular_eventually hs b c hl ha γ hγ hz]
      with F hF
    exact finiteHSCompression_principalLogTrace_matrix_integral b c _ _ F a hF
  exact (D.finiteQuantumPrincipalLogTrace_tendsto hs b c hl ha γ hγ hz).congr' he

end PrimaryProfileData
end Sections
end HighDimPolya

end
end

/-! ## Resolvent traces with the full characteristic-root multiset

All matrices here are the matrices and their nonsingular inverses.
The proof uses determinant polynomials, so Jordan blocks are retained.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Polynomial
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_det_one_sub_smul (A : Matrix ι ι ℂ) (s : ℂ) :
    Matrix.det (1-s • A)=
      (A.charpoly.roots.map (fun μ => 1-s*μ)).prod := by
  by_cases hs : s=0
  · simp [hs]
  · simpa only [inv_inv] using matrix_det_one_sub_smul_roots A (inv_ne_zero hs)

lemma matrix_resolvent_denominator_product (A : Matrix ι ι ℂ) (s u : ℂ)
    (h : IsUnit (1-s • A)) :
    (1-s • A)*(1-u • ((1-s • A)⁻¹*A))=1-(s+u) • A := by
  have hi := Matrix.mul_nonsing_inv (1-s • A)
    ((Matrix.isUnit_iff_isUnit_det _).mp h)
  rw [mul_sub,mul_one,Matrix.mul_smul,← mul_assoc,hi,one_mul,add_smul]
  abel

lemma matrix_resolvent_det_product (A : Matrix ι ι ℂ) (s u : ℂ)
    (h : IsUnit (1-s • A)) :
    Matrix.det (1-s • A)*Matrix.det (1-u • ((1-s • A)⁻¹*A))=
      Matrix.det (1-(s+u) • A) := by
  rw [← Matrix.det_mul,matrix_resolvent_denominator_product A s u h]

lemma matrix_root_denominator_ne_zero (A : Matrix ι ι ℂ) (s : ℂ)
    (h : IsUnit (1-s • A)) {μ : ℂ} (hμ : μ ∈ A.charpoly.roots) :
    1-s*μ≠0 := by
  have hd : Matrix.det (1-s • A)≠0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  rw [matrix_det_one_sub_smul] at hd
  exact fun he => hd (Multiset.prod_eq_zero_iff.mpr
    (Multiset.mem_map.mpr ⟨μ,hμ,he⟩))

theorem matrix_resolvent_det_roots (A : Matrix ι ι ℂ) (s u : ℂ)
    (h : IsUnit (1-s • A)) :
    Matrix.det (1-u • ((1-s • A)⁻¹*A))=
      (A.charpoly.roots.map (fun μ => 1-u*(μ/(1-s*μ)))).prod := by
  have hd : Matrix.det (1-s • A)≠0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  apply mul_left_cancel₀ hd
  rw [matrix_resolvent_det_product A s u h,matrix_det_one_sub_smul,
    matrix_det_one_sub_smul,← Multiset.prod_map_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro μ hμ
  have hn := matrix_root_denominator_ne_zero A s h hμ
  field_simp
  ring

lemma matrix_charpolyRev_eval (A : Matrix ι ι ℂ) (u : ℂ) :
    A.charpolyRev.eval u=Matrix.det (1-u • A) := by
  rw [Matrix.charpolyRev,← coe_evalRingHom,RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i=j <;> simp [hij] <;> exact mul_comm _ _

lemma linear_roots_product_coeff_zero (m : Multiset ℂ) :
    ((m.map (fun w => (1:ℂ[X])-X*C w)).prod).coeff 0=1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons w m ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,mul_coeff_zero]
    simpa using ih

lemma linear_roots_product_coeff_one (m : Multiset ℂ) :
    ((m.map (fun w => (1:ℂ[X])-X*C w)).prod).coeff 1=-m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons w m ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,mul_coeff_one,coeff_sub,
      coeff_one,coeff_X_mul_zero,coeff_C_zero,
      linear_roots_product_coeff_zero,ih,Multiset.sum_cons]
    norm_num

theorem matrix_resolvent_charpolyRev (A : Matrix ι ι ℂ) (s : ℂ)
    (h : IsUnit (1-s • A)) :
    ((1-s • A)⁻¹*A).charpolyRev=
      ((A.charpoly.roots.map (fun μ => μ/(1-s*μ))).map
        (fun w => (1:ℂ[X])-X*C w)).prod := by
  apply Polynomial.funext
  intro u
  rw [matrix_charpolyRev_eval,matrix_resolvent_det_roots A s u h,
    Polynomial.eval_multiset_prod]
  simp only [Multiset.map_map,Function.comp_def,eval_sub,eval_one,eval_mul,eval_X,eval_C]

theorem matrix_resolvent_trace_roots (A : Matrix ι ι ℂ) (s : ℂ)
    (h : IsUnit (1-s • A)) :
    Matrix.trace ((1-s • A)⁻¹*A)=
      (A.charpoly.roots.map (fun μ => μ/(1-s*μ))).sum := by
  have he := congrArg (fun p : ℂ[X] => p.coeff 1)
    (matrix_resolvent_charpolyRev A s h)
  rw [Matrix.coeff_charpolyRev_eq_neg_trace,linear_roots_product_coeff_one] at he
  exact neg_injective he

end HighDimPolya

end
end

/-! ## Principal roots logarithms of the finite quantum matrices

The regularity of the resolvent ray supplies the principal cut
condition. No spectral trace formula is an assumption.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false

lemma slitPlane_of_real_ray_ne_zero {w : ℂ}
    (h : ∀ t ∈ Icc (0:ℝ) 1,1-(t:ℂ)*w≠0) :
    1-w ∈ Complex.slitPlane := by
  by_contra hn
  rw [Complex.mem_slitPlane_iff] at hn
  have hre : 1≤w.re := by
    have := (not_or.mp hn).1
    simp only [Complex.sub_re,Complex.one_re] at this
    linarith
  have him : w.im=0 := by
    have := not_not.mp (not_or.mp hn).2
    simpa only [Complex.sub_im,Complex.one_im,zero_sub,neg_eq_zero] using this
  have hp : 0<w.re := by linarith
  have ht : w.re⁻¹ ∈ Icc (0:ℝ) 1 :=
    ⟨(inv_pos.mpr hp).le,(inv_le_one₀ hp).mpr hre⟩
  apply h _ ht
  apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im,him,ne_of_gt hp]

lemma scalar_principalLog_ray_integral {w : ℂ} (hw : 1-w ∈ Complex.slitPlane) :
    IntervalIntegrable (fun t : ℝ => -w*(1-(t:ℂ)*w)⁻¹) volume 0 1 ∧
      (∫ t in (0:ℝ)..1,-w*(1-(t:ℂ)*w)⁻¹)=Complex.log (1-w) := by
  have hs : ∀ t ∈ Icc (0:ℝ) 1,1-(t:ℂ)*w≠0 := by
    intro t ht
    apply Complex.slitPlane_ne_zero
    have hw' : 1+(-w) ∈ Complex.slitPlane := by
      simpa only [sub_eq_add_neg] using hw
    simpa only [Complex.real_smul,sub_eq_add_neg,mul_neg] using
      StarConvex.add_smul_mem Complex.starConvex_one_slitPlane hw' ht.1 ht.2
  constructor
  · exact (continuousOn_const.mul
      (ContinuousOn.inv₀ (by fun_prop) hs)).intervalIntegrable_of_Icc (by norm_num)
  · rw [intervalIntegral.integral_const_mul]
    simpa only [sub_eq_add_neg,Complex.real_smul,mul_neg] using
      (Complex.log_eq_integral (z := -w) hw).symm

lemma multiset_principalLog_ray_integral (m : Multiset ℂ)
    (h : ∀ w ∈ m,1-w ∈ Complex.slitPlane) :
    IntervalIntegrable
        (fun t : ℝ => (m.map (fun w => -w*(1-(t:ℂ)*w)⁻¹)).sum) volume 0 1 ∧
      (∫ t in (0:ℝ)..1,(m.map (fun w => -w*(1-(t:ℂ)*w)⁻¹)).sum)=
        (m.map (fun w => Complex.log (1-w))).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons w m ih =>
    have hw := scalar_principalLog_ray_integral (h w (by simp))
    have hm := ih (fun v hv => h v (by simp [hv]))
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact ⟨hw.1.add hm.1,by rw [intervalIntegral.integral_add hw.1 hm.1,hw.2,hm.2]⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_principalLog_roots_integral (A : Matrix ι ι ℂ) (a : ℂ)
    (h : ∀ t ∈ Icc (0:ℝ) 1,IsUnit (1-((t:ℂ)*a⁻¹) • A)) :
    (∫ t in (0:ℝ)..1,-a⁻¹*
      Matrix.trace ((1-((t:ℂ)*a⁻¹) • A)⁻¹*A))=
        (A.charpoly.roots.map (fun μ => Complex.log (1-a⁻¹*μ))).sum := by
  have hc : ∀ w ∈ A.charpoly.roots.map (fun μ => a⁻¹*μ),
      1-w ∈ Complex.slitPlane := by
    intro w hw
    obtain ⟨μ,hμ,rfl⟩ := Multiset.mem_map.mp hw
    apply slitPlane_of_real_ray_ne_zero
    intro t ht
    simpa only [mul_assoc] using matrix_root_denominator_ne_zero A
      ((t:ℂ)*a⁻¹) (h t ht) hμ
  have hm := (multiset_principalLog_ray_integral _ hc).2
  simp only [Multiset.map_map,Function.comp_def] at hm
  rw [← hm]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht
  dsimp only []
  rw [matrix_resolvent_trace_roots A _ (h t ht'),← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro μ hμ
  simp only [div_eq_mul_inv]
  ring

section ActualSections
variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
local instance : DecidableEq κ := Classical.decEq κ

theorem finiteHSCompression_principalLogTrace_roots
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) (a : ℝ)
    (hreg : LogRayRegular ((a:ℂ)⁻¹ • finiteHSCompression b c x y F)) :
    (∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ • finiteHSCompression b c x y F) (b i)⟫_ℂ)=
      ((finiteHSCoefficientMatrix b c x y F).charpoly.roots.map
        (fun μ => Complex.log (1-(a:ℂ)⁻¹*μ))).sum := by
  rw [finiteHSCompression_principalLogTrace_matrix_integral b c x y F a hreg]
  apply matrix_principalLog_roots_integral
  intro t ht
  apply finiteHSCompression_matrix_denominator_unit
  simpa only [logRayDenominator,smul_smul] using hreg t ht

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

theorem finiteQuantumRootsLog_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryUpperStrip n) :
    Tendsto (fun F : Finset κ =>
      ((D.finiteQuantumMatrix b c hl (γ:ℂ) z F).charpoly.roots.map
        (fun μ => Complex.log (1-(a:ℂ)⁻¹*μ))).sum)
      atTop (𝓝 (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z)) := by
  have he : (fun F : Finset κ =>
      ∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ •
        D.finiteQuantumCompression b c hl (γ:ℂ) z F) (b i)⟫_ℂ)=ᶠ[atTop]
      (fun F => ((D.finiteQuantumMatrix b c hl (γ:ℂ) z F).charpoly.roots.map
        (fun μ => Complex.log (1-(a:ℂ)⁻¹*μ))).sum) := by
    filter_upwards [D.finiteQuantumCompression_logRayRegular_eventually hs b c hl ha γ hγ hz]
      with F hF
    exact finiteHSCompression_principalLogTrace_roots b c _ _ F a hF
  exact (D.finiteQuantumPrincipalLogTrace_tendsto hs b c hl ha γ hγ hz).congr' he

end PrimaryProfileData
end ActualSections
end HighDimPolya

end
end
