/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Localization.HalfLine
public import HighDimPolya.Localization.Slices
import Mathlib.Tactic

/-! # Coordinate lifts of position primitives -/

/-! ## Bounded lifts from one Fourier coordinate

The only analytic input is the displayed transverse L² mass of a
measurable scalar weight. The operator is multiplication by that weight
and pullback of the input along the coordinate, not an arbitrary
operator satisfying a norm estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option backward.isDefEq.respectTransparency false

structure CoordinateSliceWeight (n : ℕ) where
  weight : Ambient 1 × Ambient n → ℂ
  measurable_weight : Measurable weight
  bound : ℝ
  bound_nonneg : 0≤bound
  slice_integrable : ∀ s : Ambient 1,Integrable (fun y : Ambient n => ‖weight (s,y)‖^2)
    (angularFrequencyMeasure n)
  slice_mass_le : ∀ s : Ambient 1,
    (∫ y : Ambient n,‖weight (s,y)‖^2 ∂angularFrequencyMeasure n)≤bound^2

namespace CoordinateSliceWeight
variable {n : ℕ} (A : CoordinateSliceWeight n)

def productRaw (f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (q : Ambient 1 × Ambient n) : ℂ := A.weight q*f q.1

lemma productRaw_aestronglyMeasurable (f : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    AEStronglyMeasurable (A.productRaw f)
      ((angularFrequencyMeasure 1).prod (angularFrequencyMeasure n)) :=
  A.measurable_weight.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_fst

lemma productRaw_sq_integrable (f : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    Integrable (fun q => ‖A.productRaw f q‖^2)
      ((angularFrequencyMeasure 1).prod (angularFrequencyMeasure n)) := by
  apply (integrable_prod_iff ((A.productRaw_aestronglyMeasurable f).norm.pow 2)).mpr
  constructor
  · exact Filter.Eventually.of_forall fun s => by
      change Integrable (fun y : Ambient n => ‖A.weight (s,y)*f s‖^2) _
      simpa only [productRaw,norm_mul,mul_pow] using
        (A.slice_integrable s).mul_const (‖f s‖^2)
  · have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    apply (hf.const_mul (A.bound^2)).mono'
      (((A.productRaw_aestronglyMeasurable f).norm.pow 2).norm.integral_prod_right')
    exact Filter.Eventually.of_forall fun s => by
      change ‖∫ y : Ambient n,‖‖A.weight (s,y)*f s‖^2‖
        ∂angularFrequencyMeasure n‖≤A.bound^2*‖f s‖^2
      simp_rw [Real.norm_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
      rw [integral_mul_const,Real.norm_of_nonneg (mul_nonneg
        (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))]
      exact (mul_le_mul_of_nonneg_right (A.slice_mass_le s) (sq_nonneg _)).trans_eq
        (by ring)

lemma productRaw_memLp (f : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    MemLp (A.productRaw f) 2
      ((angularFrequencyMeasure 1).prod (angularFrequencyMeasure n)) :=
  (memLp_two_iff_integrable_sq_norm (A.productRaw_aestronglyMeasurable f)).mpr
    (A.productRaw_sq_integrable f)

def productLp (f : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    Lp ℂ 2 ((angularFrequencyMeasure 1).prod (angularFrequencyMeasure n)) :=
  (A.productRaw_memLp f).toLp (A.productRaw f)

lemma productLp_coeFn (f : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    (A.productLp f : Ambient 1 × Ambient n → ℂ)=ᵐ[
      (angularFrequencyMeasure 1).prod (angularFrequencyMeasure n)] A.productRaw f :=
  MemLp.coeFn_toLp _

lemma productLp_norm_sq (f : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ‖A.productLp f‖^2=
      ∫ s : Ambient 1,‖f s‖^2*
        (∫ y : Ambient n,‖A.weight (s,y)‖^2 ∂angularFrequencyMeasure n)
        ∂angularFrequencyMeasure 1 := by
  rw [sq_norm_L2_eq_integral,integral_congr_ae ((A.productLp_coeFn f).mono fun q hq => by rw [hq]),
    integral_prod _ (A.productRaw_sq_integrable f)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    simp only [productRaw,norm_mul,mul_pow,integral_mul_const]
    rw [mul_comm]

lemma productLp_norm_le (f : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ‖A.productLp f‖≤A.bound*‖f‖ := by
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hs := integral_mono_ae
    (A.productRaw_sq_integrable f).integral_prod_left (hf.const_mul (A.bound^2))
    (Filter.Eventually.of_forall fun s => by
      simp only [productRaw,norm_mul,mul_pow,integral_mul_const]
      exact (mul_le_mul_of_nonneg_right (A.slice_mass_le s) (sq_nonneg _)).trans_eq
        (by ring))
  have hn : (∫ s : Ambient 1,‖f s‖^2 ∂angularFrequencyMeasure 1)=‖f‖^2 := by
    exact (sq_norm_L2_eq_integral _ f).symm
  rw [integral_const_mul,hn] at hs
  have he : (∫ s : Ambient 1,∫ y : Ambient n,‖A.productRaw f (s,y)‖^2
      ∂angularFrequencyMeasure n ∂angularFrequencyMeasure 1)=‖A.productLp f‖^2 := by
    rw [A.productLp_norm_sq]
    simp only [productRaw,norm_mul,mul_pow,integral_mul_const]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => mul_comm _ _
  rw [he] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg A.bound_nonneg (norm_nonneg f))).mp
  simpa only [mul_pow] using hs

lemma productLp_add (f g : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    A.productLp (f+g)=A.productLp f+A.productLp g := by
  apply Lp.ext
  filter_upwards [A.productLp_coeFn (f+g),A.productLp_coeFn f,A.productLp_coeFn g,
    Lp.coeFn_add (A.productLp f) (A.productLp g),
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add f g)] with q ha hf hg ht hs
  rw [ha,ht,Pi.add_apply,hf,hg]
  simp only [productRaw,hs,Pi.add_apply,mul_add]

lemma productLp_smul (z : ℂ) (f : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    A.productLp (z • f)=z • A.productLp f := by
  apply Lp.ext
  filter_upwards [A.productLp_coeFn (z • f),A.productLp_coeFn f,
    Lp.coeFn_smul z (A.productLp f),
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul z f)] with q ha hf ht hs
  rw [ha,ht,Pi.smul_apply,hf]
  simp only [productRaw,hs,Pi.smul_apply,smul_eq_mul]
  ring

def productMap :
    Lp ℂ 2 (angularFrequencyMeasure 1) →L[ℂ]
      Lp ℂ 2 ((angularFrequencyMeasure 1).prod (angularFrequencyMeasure n)) :=
  ({toFun := A.productLp,map_add' := A.productLp_add,map_smul' := A.productLp_smul} :
    Lp ℂ 2 (angularFrequencyMeasure 1) →ₗ[ℂ]
      Lp ℂ 2 ((angularFrequencyMeasure 1).prod (angularFrequencyMeasure n))).mkContinuous
        A.bound A.productLp_norm_le

def lift (i : Fin (n+1)) :
    Lp ℂ 2 (angularFrequencyMeasure 1) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure (n+1)) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (coordinateFrequencySplit_measurePreserving i)).toContinuousLinearMap.comp
    A.productMap

theorem lift_coeFn (i : Fin (n+1)) (f : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    (A.lift i f : Ambient (n+1) → ℂ)=ᵐ[angularFrequencyMeasure (n+1)]
      fun ξ => A.weight (coordinateFrequencySplit i ξ)*f (coordinateFrequencySplit i ξ).1 := by
  exact (Lp.coeFn_compMeasurePreserving _ _).trans
    ((coordinateFrequencySplit_measurePreserving i).quasiMeasurePreserving.ae
      (A.productLp_coeFn f))

theorem lift_norm_le (i : Fin (n+1)) : ‖A.lift i‖≤A.bound := by
  apply opNorm_le_bound _ A.bound_nonneg
  intro f
  change ‖Lp.compMeasurePreserving _ (coordinateFrequencySplit_measurePreserving i)
    (A.productLp f)‖≤_
  rw [Lp.norm_compMeasurePreserving]
  exact A.productLp_norm_le f

end CoordinateSliceWeight
end HighDimPolya

end
end

/-! ## Transport of the half-line nuclear factor

The lift acts on each of the two L² kernel rows. The
composition identity is proved on all input and test vectors.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {X H G H' G' : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [CompleteSpace G']

theorem kernelFactorProduct_transport (μ : Measure X)
    (h : X → G) (hh : MemLp h 2 μ) (k : X → H) (hk : MemLp k 2 μ)
    (σ : Lp ℂ ⊤ μ) (L : G →L[ℂ] G') (R : H →L[ℂ] H') :
    L.comp ((kernelFactorProduct μ h hh k hk σ).comp (adjoint R))=
      kernelFactorProduct μ (fun x => L (h x)) (L.comp_memLp' hh)
        (fun x => R (k x)) (R.comp_memLp' hk) σ := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [comp_apply,comp_apply,← adjoint_inner_left L,kernelFactorProduct_inner,
    kernelFactorProduct_inner]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [← adjoint_inner_right L,← adjoint_inner_right R]

theorem liftedHalfLineExponential_traceNorm_le {n m : ℕ}
    (A : CoordinateSliceWeight n) (B : CoordinateSliceWeight m)
    (i : Fin (n+1)) (j : Fin (m+1))
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f) (a τ : ℝ) :
    extendedTraceNorm ((A.lift i).comp
      ((weightedHalfLineExponentialCommutator G F a τ).comp (adjoint (B.lift j))))≤
        ENNReal.ofReal (A.bound*B.bound*(|τ| * ‖g‖*‖f‖)) := by
  rw [weightedHalfLineExponentialCommutator_eq_factor G F g f hG hF,
    exponentialHalfLineFactor,kernelFactorProduct_transport]
  have h := kernelFactorProduct_traceNorm_le halfLineParameterMeasure
    (fun z => A.lift i (exponentialHalfLineLeft g a τ z))
    ((A.lift i).comp_memLp' (exponentialHalfLineLeft_memLp g a τ))
    (fun z => B.lift j (exponentialHalfLineRight f a τ z))
    ((B.lift j).comp_memLp' (exponentialHalfLineRight_memLp f a τ))
    halfLineParameterOne (halfLineParameterOne_coeFn.mono fun z hz => by rw [hz,norm_one])
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  have hi := memLp_norm_product_integrable halfLineParameterMeasure
    (fun z => A.lift i (exponentialHalfLineLeft g a τ z))
    ((A.lift i).comp_memLp' (exponentialHalfLineLeft_memLp g a τ))
    (fun z => B.lift j (exponentialHalfLineRight f a τ z))
    ((B.lift j).comp_memLp' (exponentialHalfLineRight_memLp f a τ))
  calc
    _≤∫ _ : ℝ,A.bound*B.bound*(|τ| * ‖g‖*‖f‖) ∂halfLineParameterMeasure := by
      apply integral_mono hi (integrable_const _)
      intro z
      have hA := (A.lift i).le_opNorm (exponentialHalfLineLeft g a τ z)
      have hB := (B.lift j).le_opNorm (exponentialHalfLineRight f a τ z)
      have hAn := hA.trans (mul_le_mul_of_nonneg_right (A.lift_norm_le i) (norm_nonneg _))
      have hBn := hB.trans (mul_le_mul_of_nonneg_right (B.lift_norm_le j) (norm_nonneg _))
      rw [exponentialHalfLineLeft_norm] at hAn
      rw [exponentialHalfLineRight_norm] at hBn
      exact (mul_le_mul hAn hBn (norm_nonneg _) (by positivity [A.bound_nonneg])).trans_eq
        (by ring)
    _=_ := by rw [integral_const,halfLineParameterMeasure_real_univ,one_smul]

end HighDimPolya

end
end

/-! ## The radial envelope supplies a dimension-uniform slice lift

The radial fixed-power envelope and its already proved retained-density
bound are consumed. This is the unshifted radial envelope, not the
source's shift supremum Γ or a primary-label decay theorem.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate Real
set_option backward.isDefEq.respectTransparency false

def radialShellSliceMass (n M : ℕ) : ℝ :=
  (radialWeylDensity (n+1)*(2*π)/Real.sqrt π)*fixedPowerShellMass M

lemma radialShellSliceMass_nonneg (n M : ℕ) : 0≤radialShellSliceMass n M :=
  mul_nonneg (div_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
    (by positivity)) (by positivity)) (fixedPowerShellMass_nonneg M)

def radialShellLiftWeight (n M : ℕ) (c : ℝ) (x : Ambient n)
    (q : Ambient 1 × Ambient n) : ℂ :=
  (Real.sqrt (fixedPowerShell M ((q.1 0)^2+‖q.2‖^2-((n+1:ℕ):ℝ)/2)):ℂ)*
    (Real.exp (c*(q.1 0)^2):ℂ)*conj (planeWave q.2 x)

lemma radialShellLiftWeight_continuous (n M : ℕ) (c : ℝ) (x : Ambient n) :
    Continuous (radialShellLiftWeight n M c x) := by
  unfold radialShellLiftWeight
  apply Continuous.mul
  · exact ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      ((continuous_fixedPowerShell M).comp (by fun_prop)))).mul
        (by fun_prop))
  · unfold planeWave
    fun_prop

lemma radialShellLiftWeight_norm_sq (n M : ℕ) (c : ℝ) (x : Ambient n)
    (s : Ambient 1) (y : Ambient n) :
    ‖radialShellLiftWeight n M c x (s,y)‖^2=
      fixedPowerShell M (‖y‖^2-((n+1:ℕ):ℝ)/2+(s 0)^2)*
        Real.exp (2*c*(s 0)^2) := by
  rw [radialShellLiftWeight,norm_mul,norm_mul,Complex.norm_conj,planeWave_norm,mul_one,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,
    Real.sq_sqrt (fixedPowerShell_pos M _).le]
  change fixedPowerShell M ((s 0)^2+‖y‖^2-((n+1:ℕ):ℝ)/2)*
    Real.exp (c*(s 0)^2)^2=_
  rw [show Real.exp (c*(s 0)^2)^2=Real.exp (2*c*(s 0)^2) by
    rw [pow_two,← Real.exp_add]; congr 1; ring]
  congr 2
  ring

def radialShellCoordinateWeight {n : ℕ} (hn : 0<n) (M : ℕ)
    (hρ : 1/2≤retainedRadialRate (((n+1:ℕ):ℝ)/2) 1)
    (c : ℝ) (hc : 2*c≤1/2) (x : Ambient n) : CoordinateSliceWeight n where
  weight := radialShellLiftWeight n M c x
  measurable_weight := (radialShellLiftWeight_continuous n M c x).measurable
  bound := Real.sqrt (radialShellSliceMass n M)
  bound_nonneg := Real.sqrt_nonneg _
  slice_integrable := fun s => by
    simp_rw [radialShellLiftWeight_norm_sq]
    exact (integrable_angular_fixedPowerShell (n := n) M (((n+1:ℕ):ℝ)/2)
      ((s 0)^2)).mul_const _
  slice_mass_le := fun s => by
    simp_rw [radialShellLiftWeight_norm_sq]
    rw [integral_mul_const,Real.sq_sqrt (radialShellSliceMass_nonneg n M)]
    have h := mul_le_mul_of_nonneg_right
      (angular_fixedPowerShell_retained_bound (K := 1) hn M hρ ((s 0)^2))
      (Real.exp_pos (2*c*(s 0)^2)).le
    simp only [pow_one] at h
    have he : Real.exp (-retainedRadialRate (((n+1:ℕ):ℝ)/2) 1*(s 0)^2)*
        Real.exp (2*c*(s 0)^2)≤1 := by
      rw [← Real.exp_add,Real.exp_le_one_iff]
      nlinarith only [hρ,hc,sq_nonneg (s 0)]
    apply h.trans
    change _≤radialShellSliceMass n M
    calc
      _=radialShellSliceMass n M*
        (Real.exp (-retainedRadialRate (((n+1:ℕ):ℝ)/2) 1*(s 0)^2)*
          Real.exp (2*c*(s 0)^2)) := by unfold radialShellSliceMass; ring
      _≤radialShellSliceMass n M*1 :=
        mul_le_mul_of_nonneg_left he (radialShellSliceMass_nonneg n M)
      _=_ := mul_one _

theorem radialShellCoordinateLift_norm {n : ℕ} (hn : 0<n) (M : ℕ)
    (hρ : 1/2≤retainedRadialRate (((n+1:ℕ):ℝ)/2) 1)
    (c : ℝ) (hc : 2*c≤1/2) (x : Ambient n) (i : Fin (n+1)) :
    ‖(radialShellCoordinateWeight hn M hρ c hc x).lift i‖≤
      Real.sqrt (radialShellSliceMass n M) :=
  (radialShellCoordinateWeight hn M hρ c hc x).lift_norm_le i

theorem radialShellCoordinateLift_actual {n : ℕ} (hn : 0<n) (M : ℕ)
    (hρ : 1/2≤retainedRadialRate (((n+1:ℕ):ℝ)/2) 1)
    (c : ℝ) (hc : 2*c≤1/2) (x : Ambient n) (i : Fin (n+1))
    (f : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ((radialShellCoordinateWeight hn M hρ c hc x).lift i f : Ambient (n+1) → ℂ)=ᵐ[
      angularFrequencyMeasure (n+1)] fun ξ =>
        (Real.sqrt (fixedPowerShell M (‖ξ‖^2-((n+1:ℕ):ℝ)/2)):ℂ)*
          (Real.exp (c*(ξ i)^2):ℂ)*
            conj (planeWave (coordinateFrequencySplit i ξ).2 x)*
              f (coordinateFrequencySplit i ξ).1 := by
  apply ((radialShellCoordinateWeight hn M hρ c hc x).lift_coeFn i f).trans
  exact Filter.Eventually.of_forall fun ξ => by
    change radialShellLiftWeight n M c x (coordinateFrequencySplit i ξ)*
      f (coordinateFrequencySplit i ξ).1=_
    dsimp only
    rw [radialShellLiftWeight,coordinateFrequencySplit_first,
      coordinateFrequencySplit_norm_sq i ξ]

end HighDimPolya

end
end

/-! ## The primitive trace estimate on lifted Fourier spaces

Finite orthonormal tests are performed after applying the lifts.
The exponential estimate then cancels the singular Fourier coefficient.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate SchwartzMap Real
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

def liftedHalfLineSymbolCommutator {n m : ℕ}
    (A : CoordinateSliceWeight n) (B : CoordinateSliceWeight m)
    (i : Fin (n+1)) (j : Fin (m+1))
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1)) (a : ℝ) :
    Lp ℂ 2 (angularFrequencyMeasure (m+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure (n+1)) :=
  (A.lift i).comp ((weightedHalfLineSymbolCommutator G F Θ a).comp (adjoint (B.lift j)))

set_option maxHeartbeats 800000 in
theorem liftedHalfLinePrimitive_traceNorm_le {n m : ℕ}
    (A : CoordinateSliceWeight n) (B : CoordinateSliceWeight m)
    (i : Fin (n+1)) (j : Fin (m+1))
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f)
    (hGM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*G ξ) ⊤ (angularFrequencyMeasure 1))
    (hFM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*F ξ) ⊤ (angularFrequencyMeasure 1))
    (a : ℝ) (θ : ℝ → ℂ)
    (hθ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] fun ξ => θ (ξ 0))
    (φ : 𝓢(ℝ,ℂ)) (hd : ∀ s,HasDerivAt θ (φ s) s) :
    extendedTraceNorm (liftedHalfLineSymbolCommutator A B i j G F Θ a)≤
      ENNReal.ofReal (A.bound*B.bound*((∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖g‖*‖f‖)) := by
  let T (τ : ℝ) := (A.lift i).comp
    ((weightedHalfLineExponentialCommutator G F a τ).comp (adjoint (B.lift j)))
  have hinner (u : Lp ℂ 2 (angularFrequencyMeasure (m+1)))
      (v : Lp ℂ 2 (angularFrequencyMeasure (n+1))) :
      ⟪v,liftedHalfLineSymbolCommutator A B i j G F Θ a u⟫_ℂ=
        ∫ τ,(lineAngularFourierCoefficient φ τ/((τ:ℂ)*Complex.I))*⟪v,T τ u⟫_ℂ := by
    rw [liftedHalfLineSymbolCommutator,comp_apply,comp_apply,← adjoint_inner_left (A.lift i),
      weightedHalfLinePrimitive_inner G F Θ hGM hFM a θ hθ φ hd]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun τ => by
      dsimp only [T]
      rw [comp_apply,comp_apply,← adjoint_inner_left (A.lift i)]
  have hint (u : Lp ℂ 2 (angularFrequencyMeasure (m+1)))
      (v : Lp ℂ 2 (angularFrequencyMeasure (n+1))) :
      Integrable (fun τ => (lineAngularFourierCoefficient φ τ/((τ:ℂ)*Complex.I))*
        ⟪v,T τ u⟫_ℂ) := by
    have h := weightedHalfLinePrimitive_integrable G F hGM hFM a φ
      (adjoint (B.lift j) u) (adjoint (A.lift i) v)
    simpa only [T,comp_apply,← adjoint_inner_left] using h
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro k u hu v hv
  apply ENNReal.ofReal_le_ofReal
  have hfinite (τ : ℝ) :
      (∑ r,‖⟪v r,T τ (u r)⟫_ℂ‖)≤A.bound*B.bound*(|τ| * ‖g‖*‖f‖) := by
    have h := (finite_orthonormal_trace_le (T τ) hu hv).trans
      (liftedHalfLineExponential_traceNorm_le A B i j G F g f hG hF a τ)
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa only [ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun r _ => norm_nonneg _),
      ENNReal.toReal_ofReal (by positivity [A.bound_nonneg,B.bound_nonneg] :
        0≤A.bound*B.bound*(|τ| * ‖g‖*‖f‖))] using ht
  have hbound (τ : ℝ) :
      (∑ r,‖(lineAngularFourierCoefficient φ τ/((τ:ℂ)*Complex.I))*
        ⟪v r,T τ (u r)⟫_ℂ‖)≤
          A.bound*B.bound*(‖lineAngularFourierCoefficient φ τ‖*‖g‖*‖f‖) := by
    by_cases hτ : τ=0
    · subst τ
      simp only [Complex.ofReal_zero,zero_mul,div_zero,zero_mul,norm_zero,
        Finset.sum_const_zero]
      positivity [A.bound_nonneg,B.bound_nonneg]
    · simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
        Complex.norm_I,mul_one,← Finset.mul_sum]
      calc
        _≤(‖lineAngularFourierCoefficient φ τ‖/|τ|)*
          (A.bound*B.bound*(|τ| * ‖g‖*‖f‖)) :=
            mul_le_mul_of_nonneg_left (hfinite τ) (by positivity)
        _=_ := by field_simp
  calc
    (∑ r,‖⟪v r,liftedHalfLineSymbolCommutator A B i j G F Θ a (u r)⟫_ℂ‖)
      ≤∑ r,∫ τ,‖(lineAngularFourierCoefficient φ τ/((τ:ℂ)*Complex.I))*
        ⟪v r,T τ (u r)⟫_ℂ‖ := by
          apply Finset.sum_le_sum
          intro r _
          rw [hinner]
          exact norm_integral_le_integral_norm _
    _=∫ τ,∑ r,‖(lineAngularFourierCoefficient φ τ/((τ:ℂ)*Complex.I))*
        ⟪v r,T τ (u r)⟫_ℂ‖ := by
          rw [integral_finsetSum _ (fun r _ => (hint (u r) (v r)).norm)]
    _≤∫ τ,A.bound*B.bound*(‖lineAngularFourierCoefficient φ τ‖*‖g‖*‖f‖) :=
      integral_mono (integrable_finsetSum _ (fun r _ => (hint (u r) (v r)).norm))
        ((((lineAngularFourierCoefficient_integrable φ).norm.mul_const ‖g‖).mul_const ‖f‖).const_mul
          (A.bound*B.bound)) hbound
    _=A.bound*B.bound*((∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖g‖*‖f‖) := by
      rw [integral_const_mul,integral_mul_const,integral_mul_const]

theorem liftedGaussianConstantTails_uniform_traceNorm {n m : ℕ}
    (A : CoordinateSliceWeight n) (B : CoordinateSliceWeight m)
    (i : Fin (n+1)) (j : Fin (m+1)) (c : ℝ) (hc : 0<c)
    (Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1)) (θ : ℝ → ℂ)
    (hs : ContDiff ℝ ∞ θ)
    (hΘ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] fun ξ => θ (ξ 0))
    (x₀ x₁ : ℝ) (L R : ℂ) (hl : ∀ x≤x₀,θ x=L) (hr : ∀ x,x₁≤x → θ x=R) :
    ∃ C : ℝ,0≤C ∧ ∀ a : ℝ,
      extendedTraceNorm (liftedHalfLineSymbolCommutator A B i j
        (lineGaussianClass c hc) (lineGaussianClass c hc) Θ a)≤
          ENNReal.ofReal (A.bound*B.bound*C) := by
  have hD := hasCompactSupport_deriv_of_constant_tails θ x₀ x₁ L R hl hr
  have hd := contDiff_infty_iff_deriv.mp hs
  let φ : 𝓢(ℝ,ℂ) := hD.toSchwartzMap hd.2
  refine ⟨(∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖lineGaussianL2 c hc‖*
    ‖lineGaussianL2 c hc‖,by positivity,fun a => ?_⟩
  exact liftedHalfLinePrimitive_traceNorm_le A B i j _ _ Θ _ _
    (lineGaussianClass_eq_L2 c hc) (lineGaussianClass_eq_L2 c hc)
    (lineGaussianClass_coordinate_memLp_top c hc) (lineGaussianClass_coordinate_memLp_top c hc)
    a θ hΘ φ (fun s => (hd.1 s).hasDerivAt)

theorem liftedGaussianFlatHigh_uniform_traceNorm {n m : ℕ}
    (A : CoordinateSliceWeight n) (B : CoordinateSliceWeight m)
    (i : Fin (n+1)) (j : Fin (m+1)) (c : ℝ) (hc : 0<c)
    (b δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ a : ℝ,
      extendedTraceNorm (liftedHalfLineSymbolCommutator A B i j
        (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatHighClass b δ) a)≤
          ENNReal.ofReal (A.bound*B.bound*C) := by
  apply liftedGaussianConstantTails_uniform_traceNorm A B i j c hc _
    (fun x => (flatSplitHigh b δ x:ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_flatSplitHigh b δ))
    (lineRealUnitClass_coeFn _ _ _) (b-δ) (b-δ/2) 0 1
  · intro x hx
    rw [flatSplitHigh_eq_zero hδ hx,Complex.ofReal_zero]
  · intro x hx
    rw [flatSplitHigh_eq_one hδ hx,Complex.ofReal_one]

theorem radialShellFlatHigh_actual_uniform_traceNorm (M : ℕ)
    (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/2)
    (b δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ (n : ℕ) (hn : 0<n)
      (hρ : 1/2≤retainedRadialRate (((n+1:ℕ):ℝ)/2) 1) (i : Fin (n+1))
      (x y : Ambient n) (a : ℝ),
      extendedTraceNorm (liftedHalfLineSymbolCommutator
        (radialShellCoordinateWeight hn M hρ c hsmall x)
        (radialShellCoordinateWeight hn M hρ c hsmall y) i i
        (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatHighClass b δ) a)≤
          ENNReal.ofReal (radialWeylDensity (n+1)*C) := by
  have hD := hasCompactSupport_deriv_of_constant_tails
    (fun x => (flatSplitHigh b δ x:ℂ)) (b-δ) (b-δ/2) 0 1
    (fun x hx => by rw [flatSplitHigh_eq_zero hδ hx,Complex.ofReal_zero])
    (fun x hx => by rw [flatSplitHigh_eq_one hδ hx,Complex.ofReal_one])
  have hd := contDiff_infty_iff_deriv.mp
    (Complex.ofRealCLM.contDiff.comp (contDiff_flatSplitHigh b δ) :
      ContDiff ℝ ∞ (fun x => (flatSplitHigh b δ x:ℂ)))
  let φ : 𝓢(ℝ,ℂ) := hD.toSchwartzMap hd.2
  let D := (∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖lineGaussianL2 c hc‖*
    ‖lineGaussianL2 c hc‖
  refine ⟨((2*π)/Real.sqrt π)*fixedPowerShellMass M*D,by
    dsimp only [D]; positivity [fixedPowerShellMass_nonneg M],fun n hn hρ i x y a => ?_⟩
  have ht := liftedHalfLinePrimitive_traceNorm_le
    (radialShellCoordinateWeight hn M hρ c hsmall x)
    (radialShellCoordinateWeight hn M hρ c hsmall y) i i _ _ (lineFlatHighClass b δ) _ _
    (lineGaussianClass_eq_L2 c hc) (lineGaussianClass_eq_L2 c hc)
    (lineGaussianClass_coordinate_memLp_top c hc) (lineGaussianClass_coordinate_memLp_top c hc)
    a (fun s => (flatSplitHigh b δ s:ℂ)) (lineRealUnitClass_coeFn _ _ _) φ
    (fun s => (hd.1 s).hasDerivAt)
  apply ht.trans_eq
  congr 1
  change Real.sqrt (radialShellSliceMass n M)*Real.sqrt (radialShellSliceMass n M)*D=_
  rw [← pow_two,Real.sq_sqrt (radialShellSliceMass_nonneg n M)]
  unfold radialShellSliceMass
  ring

end HighDimPolya

end
end

/-! ## The Γ slice lift and its one-coordinate trace estimate

The weight is the square root of the shift supremum, with the
Gaussian compensation and the original transverse Fourier phase.
No transverse mass estimate is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Real InnerProductSpace ComplexConjugate SchwartzMap
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

def shiftMajorantLiftWeight {N K : ℕ} (t R : ℝ) (e : Fin K → Fin (N+1))
    (M : ℕ) (a : Fin (N+1) → ℝ) (i : Fin (N+1)) (c : ℝ) (x : Ambient N)
    (q : Ambient 1 × Ambient N) : ℂ :=
  (Real.sqrt (sourceShiftMajorant (((N+1:ℕ):ℝ)/2) t R e M a
    ((coordinateFrequencySplit i).symm q)):ℂ)*
      (Real.exp (c*(q.1 0)^2):ℂ)*conj (planeWave q.2 x)

lemma shiftMajorantLiftWeight_continuous {N K : ℕ} (t R : ℝ)
    (e : Fin K → Fin (N+1)) (M : ℕ) (a : Fin (N+1) → ℝ) (ha : ∀ j,0 ≤ a j)
    (i : Fin (N+1)) (c : ℝ) (x : Ambient N) :
    Continuous (shiftMajorantLiftWeight t R e M a i c x) := by
  have hs := (continuous_sourceShiftMajorant (((N+1:ℕ):ℝ)/2) t R e M a ha).comp
    (coordinateFrequencySplit i).symm.continuous
  unfold shiftMajorantLiftWeight
  apply Continuous.mul
  · exact ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hs)).mul
      (by fun_prop))
  · unfold planeWave
    fun_prop

lemma shiftMajorantLiftWeight_norm_sq {N K : ℕ} (t R : ℝ)
    (e : Fin K → Fin (N+1)) (M : ℕ) (a : Fin (N+1) → ℝ) (ha : ∀ j,0 ≤ a j)
    (i : Fin (N+1)) (c : ℝ) (x : Ambient N) (s : Ambient 1) (y : Ambient N) :
    ‖shiftMajorantLiftWeight t R e M a i c x (s,y)‖^2=
      sourceShiftMajorant (((N+1:ℕ):ℝ)/2) t R e M a
        ((coordinateFrequencySplit i).symm (s,y))*Real.exp (2*c*(s 0)^2) := by
  rw [shiftMajorantLiftWeight,norm_mul,norm_mul,Complex.norm_conj,planeWave_norm,mul_one,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,
    Real.sq_sqrt (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _)]
  rw [show Real.exp (c*(s 0)^2)^2=Real.exp (2*c*(s 0)^2) by
    rw [pow_two,← Real.exp_add]; congr 1; ring]

def actualShiftMajorantCoordinateWeight {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*shiftMajorantLiftExponent t M ≤ (K:ℝ))
    (hd : 4*K*(K+3) ≤ (n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0 ≤ a j)
    (S : ℝ) (hS : 0 < S) (hsum : ∑ j,a j ≤ S)
    (i : Fin ((n+K)+1)) (c : ℝ) (hc : 2*c ≤ 1/2) (x : Ambient (n+K)) :
    CoordinateSliceWeight (n+K) where
  weight := shiftMajorantLiftWeight t R e M a i c x
  measurable_weight := (shiftMajorantLiftWeight_continuous t R e M a ha i c x).measurable
  bound := Real.sqrt (angularSliceDensity ((n+K)+1)*shiftMajorantSliceConstant t M S)
  bound_nonneg := Real.sqrt_nonneg _
  slice_integrable := fun s => by
    simp_rw [shiftMajorantLiftWeight_norm_sq t R e M a ha]
    exact (angular_sourceShiftMajorant_slice hn hK t R M hR hscale hd e he a ha
      S hS hsum i s).1.mul_const _
  slice_mass_le := fun s => by
    simp_rw [shiftMajorantLiftWeight_norm_sq t R e M a ha]
    have hC : 0 ≤ angularSliceDensity ((n+K)+1)*shiftMajorantSliceConstant t M S :=
      mul_nonneg (angularSliceDensity_nonneg (by omega)) (shiftMajorantSliceConstant_nonneg _ _ _)
    rw [integral_mul_const,Real.sq_sqrt hC]
    have hh := mul_le_mul_of_nonneg_right
      (angular_sourceShiftMajorant_slice hn hK t R M hR hscale hd e he a ha S hS hsum i s).2
      (Real.exp_pos (2*c*(s 0)^2)).le
    have he : Real.exp (-(s 0)^2/2)*Real.exp (2*c*(s 0)^2) ≤ 1 := by
      rw [← Real.exp_add,Real.exp_le_one_iff]
      nlinarith only [hc,sq_nonneg (s 0)]
    apply hh.trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left he hC).trans_eq (mul_one _)

variable {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 8*shiftMajorantLiftExponent t M ≤ (K:ℝ))
  (hd : 4*K*(K+3) ≤ (n+K)+1) (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0 ≤ a j)
  (S : ℝ) (hS : 0 < S) (hsum : ∑ j,a j ≤ S)
  (i : Fin ((n+K)+1)) (c : ℝ) (hc : 2*c ≤ 1/2)

theorem actualShiftMajorantCoordinateLift_norm (x : Ambient (n+K)) :
    ‖(actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hc x).lift i‖ ≤
        Real.sqrt (angularSliceDensity ((n+K)+1)*shiftMajorantSliceConstant t M S) :=
  (actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
    S hS hsum i c hc x).lift_norm_le i

theorem actualShiftMajorantCoordinateLift_actual (x : Ambient (n+K))
    (f : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ((actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hc x).lift i f : Ambient ((n+K)+1) → ℂ)=ᵐ[
        angularFrequencyMeasure ((n+K)+1)] fun ξ =>
      (Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ):ℂ)*
        (Real.exp (c*(ξ i)^2):ℂ)*conj (planeWave (coordinateFrequencySplit i ξ).2 x)*
          f (coordinateFrequencySplit i ξ).1 := by
  apply ((actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
    S hS hsum i c hc x).lift_coeFn i f).trans
  exact Filter.Eventually.of_forall fun ξ => by
    change shiftMajorantLiftWeight t R e M a i c x (coordinateFrequencySplit i ξ)*
      f (coordinateFrequencySplit i ξ).1=_
    rw [shiftMajorantLiftWeight,(coordinateFrequencySplit i).symm_apply_apply,
      coordinateFrequencySplit_first]

set_option maxHeartbeats 1000000 in
/-- One-coordinate trace estimate for the Γ lift (M=6), with a
dimension-independent constant. -/
theorem sourceShiftMajorantFlatHigh_uniform_traceNorm
    (t : ℝ) (M : ℕ) (S : ℝ) (hS : 0 < S)
    (c : ℝ) (hc : 0 < c) (hsmall : 2*c ≤ 1/2)
    (b δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (n K : ℕ) (hn : 0 < n) (hK : 1 ≤ K)
      (R : ℝ) (hR : R^2=(K:ℝ)/2)
      (hscale : 8*shiftMajorantLiftExponent t M ≤ (K:ℝ))
      (hd : 4*K*(K+3) ≤ (n+K)+1)
      (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
      (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0 ≤ a j) (hsum : ∑ j,a j ≤ S)
      (i : Fin ((n+K)+1)) (x y : Ambient (n+K)) (v : ℝ),
      extendedTraceNorm (liftedHalfLineSymbolCommutator
        (actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
          S hS hsum i c hsmall x)
        (actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
          S hS hsum i c hsmall y) i i
        (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatHighClass b δ) v) ≤
          ENNReal.ofReal (radialWeylDensity ((n+K)+1)*C) := by
  have hD := hasCompactSupport_deriv_of_constant_tails
    (fun x => (flatSplitHigh b δ x:ℂ)) (b-δ) (b-δ/2) 0 1
    (fun x hx => by rw [flatSplitHigh_eq_zero hδ hx,Complex.ofReal_zero])
    (fun x hx => by rw [flatSplitHigh_eq_one hδ hx,Complex.ofReal_one])
  have hθ := contDiff_infty_iff_deriv.mp
    (Complex.ofRealCLM.contDiff.comp (contDiff_flatSplitHigh b δ) :
      ContDiff ℝ ∞ (fun x => (flatSplitHigh b δ x:ℂ)))
  let φ : 𝓢(ℝ,ℂ) := hD.toSchwartzMap hθ.2
  let D := (∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖lineGaussianL2 c hc‖*
    ‖lineGaussianL2 c hc‖
  refine ⟨((2*π)/Real.sqrt π)*shiftMajorantSliceConstant t M S*D,by
    dsimp only [D]; positivity [shiftMajorantSliceConstant_nonneg t M S],
    fun n K hn hK R hR hscale hd e he a ha hsum i x y v => ?_⟩
  have ht := liftedHalfLinePrimitive_traceNorm_le
    (actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hsmall x)
    (actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hsmall y) i i _ _ (lineFlatHighClass b δ) _ _
    (lineGaussianClass_eq_L2 c hc) (lineGaussianClass_eq_L2 c hc)
    (lineGaussianClass_coordinate_memLp_top c hc) (lineGaussianClass_coordinate_memLp_top c hc)
    v (fun u => (flatSplitHigh b δ u:ℂ)) (lineRealUnitClass_coeFn _ _ _) φ
    (fun u => (hθ.1 u).hasDerivAt)
  apply ht.trans_eq
  congr 1
  change Real.sqrt (angularSliceDensity ((n+K)+1)*shiftMajorantSliceConstant t M S)*
    Real.sqrt (angularSliceDensity ((n+K)+1)*shiftMajorantSliceConstant t M S)*D=_
  rw [← pow_two,Real.sq_sqrt (mul_nonneg
    (angularSliceDensity_nonneg (by omega)) (shiftMajorantSliceConstant_nonneg _ _ _))]
  unfold angularSliceDensity
  ring

end HighDimPolya

end
end

/-! ## Smooth position commutators on lifted Fourier spaces

The operator is the position multiplier conjugated by the
angular Fourier isometry. Its weak half-line integral and trace estimate
are proved, rather than included as assumptions.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false

def integrableLinePositionClass (u du : ℝ → ℂ)
    (hu : Integrable u) (hd : Integrable du)
    (hderiv : ∀ s,HasDerivAt u (du s) s) :
    Lp ℂ ⊤ (volume : Measure (Ambient 1)) :=
  (memLp_top_of_bound
    (((continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt).comp
      (show Continuous (fun x : Ambient 1 => x 0) from by fun_prop)).aestronglyMeasurable)
    (∫ a,‖du a‖) (Filter.Eventually.of_forall fun x =>
      integrableLine_norm_le u du hu hd hderiv (x 0))).toLp (fun x => u (x 0))

theorem integrableLinePositionClass_actual (u du : ℝ → ℂ)
    (hu : Integrable u) (hd : Integrable du)
    (hderiv : ∀ s,HasDerivAt u (du s) s) :
    (integrableLinePositionClass u du hu hd hderiv : Ambient 1 → ℂ)=ᵐ[volume]
      fun x => u (x 0) :=
  MemLp.coeFn_toLp _

def weightedSmoothPositionCommutator
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    Lp ℂ 2 (angularFrequencyMeasure 1) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure 1) :=
  (adjoint (boundedMultiplier (angularFrequencyMeasure 1) G)).comp
    (((boundedMultiplier (angularFrequencyMeasure 1) Θ).comp (angularPositionOperator σ)-
      (angularPositionOperator σ).comp (boundedMultiplier (angularFrequencyMeasure 1) Θ)).comp
        (boundedMultiplier (angularFrequencyMeasure 1) F))

lemma weightedHalfLineSymbolCommutator_inner_position_split
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1)) (a : ℝ)
    (f g : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ⟪g,weightedHalfLineSymbolCommutator G F Θ a f⟫_ℂ=
      ⟪adjoint (boundedMultiplier (angularFrequencyMeasure 1) Θ)
          (boundedMultiplier (angularFrequencyMeasure 1) G g),
        domainFourierProjection (measurableSet_lineHalfSpace a)
          (boundedMultiplier (angularFrequencyMeasure 1) F f)⟫_ℂ-
      ⟪boundedMultiplier (angularFrequencyMeasure 1) G g,
        domainFourierProjection (measurableSet_lineHalfSpace a)
          (boundedMultiplier (angularFrequencyMeasure 1) Θ
            (boundedMultiplier (angularFrequencyMeasure 1) F f))⟫_ℂ := by
  rw [weightedHalfLineSymbolCommutator,comp_apply,comp_apply,adjoint_inner_right,
    sub_apply,comp_apply,comp_apply,inner_sub_right,← adjoint_inner_left]

lemma weightedSmoothPositionCommutator_inner_position_split
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1)))
    (f g : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ⟪g,weightedSmoothPositionCommutator G F Θ σ f⟫_ℂ=
      ⟪adjoint (boundedMultiplier (angularFrequencyMeasure 1) Θ)
          (boundedMultiplier (angularFrequencyMeasure 1) G g),
        angularPositionOperator σ (boundedMultiplier (angularFrequencyMeasure 1) F f)⟫_ℂ-
      ⟪boundedMultiplier (angularFrequencyMeasure 1) G g,
        angularPositionOperator σ (boundedMultiplier (angularFrequencyMeasure 1) Θ
          (boundedMultiplier (angularFrequencyMeasure 1) F f))⟫_ℂ := by
  rw [weightedSmoothPositionCommutator,comp_apply,comp_apply,adjoint_inner_right,
    sub_apply,comp_apply,comp_apply,inner_sub_right,← adjoint_inner_left]

theorem weightedSmoothPosition_halfLine_integrable
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1)) (du : ℝ → ℂ)
    (hd : Integrable du) (f g : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    Integrable (fun a => du a*⟪g,weightedHalfLineSymbolCommutator G F Θ a f⟫_ℂ) := by
  simp_rw [weightedHalfLineSymbolCommutator_inner_position_split,mul_sub]
  exact (angularPositionOperator_halfLine_integrable du hd _ _).sub
    (angularPositionOperator_halfLine_integrable du hd _ _)

theorem weightedSmoothPosition_halfLine_inner
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) (u du : ℝ → ℂ)
    (hσ : (σ : Ambient 1 → ℂ)=ᵐ[volume] fun x => u (x 0))
    (hu : Integrable u) (hd : Integrable du)
    (hderiv : ∀ s,HasDerivAt u (du s) s)
    (f g : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ⟪g,weightedSmoothPositionCommutator G F Θ σ f⟫_ℂ=
      ∫ a,du a*⟪g,weightedHalfLineSymbolCommutator G F Θ a f⟫_ℂ := by
  rw [weightedSmoothPositionCommutator_inner_position_split,
    angularPositionOperator_halfLine_primitive σ u du hσ hu hd hderiv,
    angularPositionOperator_halfLine_primitive σ u du hσ hu hd hderiv,
    ← integral_sub (angularPositionOperator_halfLine_integrable du hd _ _)
      (angularPositionOperator_halfLine_integrable du hd _ _)]
  simp only [weightedHalfLineSymbolCommutator_inner_position_split,mul_sub]

def liftedSmoothPositionCommutator {n m : ℕ}
    (A : CoordinateSliceWeight n) (B : CoordinateSliceWeight m)
    (i : Fin (n+1)) (j : Fin (m+1))
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    Lp ℂ 2 (angularFrequencyMeasure (m+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure (n+1)) :=
  (A.lift i).comp ((weightedSmoothPositionCommutator G F Θ σ).comp (adjoint (B.lift j)))

theorem liftedSmoothPosition_halfLine_inner {n m : ℕ}
    (A : CoordinateSliceWeight n) (B : CoordinateSliceWeight m)
    (i : Fin (n+1)) (j : Fin (m+1))
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) (u du : ℝ → ℂ)
    (hσ : (σ : Ambient 1 → ℂ)=ᵐ[volume] fun x => u (x 0))
    (hu : Integrable u) (hd : Integrable du)
    (hderiv : ∀ s,HasDerivAt u (du s) s)
    (f : Lp ℂ 2 (angularFrequencyMeasure (m+1)))
    (g : Lp ℂ 2 (angularFrequencyMeasure (n+1))) :
    ⟪g,liftedSmoothPositionCommutator A B i j G F Θ σ f⟫_ℂ=
      ∫ a,du a*⟪g,liftedHalfLineSymbolCommutator A B i j G F Θ a f⟫_ℂ := by
  rw [liftedSmoothPositionCommutator,comp_apply,comp_apply,← adjoint_inner_left (A.lift i),
    weightedSmoothPosition_halfLine_inner G F Θ σ u du hσ hu hd hderiv]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun a => by
    simp only [liftedHalfLineSymbolCommutator,comp_apply,
      ← adjoint_inner_left (A.lift i)]

theorem liftedSmoothPosition_halfLine_integrable {n m : ℕ}
    (A : CoordinateSliceWeight n) (B : CoordinateSliceWeight m)
    (i : Fin (n+1)) (j : Fin (m+1))
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1)) (du : ℝ → ℂ)
    (hd : Integrable du)
    (f : Lp ℂ 2 (angularFrequencyMeasure (m+1)))
    (g : Lp ℂ 2 (angularFrequencyMeasure (n+1))) :
    Integrable (fun a =>
      du a*⟪g,liftedHalfLineSymbolCommutator A B i j G F Θ a f⟫_ℂ) := by
  simpa only [liftedHalfLineSymbolCommutator,comp_apply,← adjoint_inner_left] using
    weightedSmoothPosition_halfLine_integrable G F Θ du hd
      (adjoint (B.lift j) f) (adjoint (A.lift i) g)

set_option maxHeartbeats 1000000 in
theorem liftedSmoothPositionPrimitive_traceNorm_le {n m : ℕ}
    (A : CoordinateSliceWeight n) (B : CoordinateSliceWeight m)
    (i : Fin (n+1)) (j : Fin (m+1))
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (g f : Lp ℂ 2 (angularFrequencyMeasure 1))
    (hG : (G : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] g)
    (hF : (F : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] f)
    (hGM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*G ξ) ⊤ (angularFrequencyMeasure 1))
    (hFM : MemLp (fun ξ : Ambient 1 => (ξ 0:ℂ)*F ξ) ⊤ (angularFrequencyMeasure 1))
    (θ : ℝ → ℂ)
    (hθ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] fun ξ => θ (ξ 0))
    (φ : 𝓢(ℝ,ℂ)) (hθd : ∀ s,HasDerivAt θ (φ s) s)
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) (u du : ℝ → ℂ)
    (hσ : (σ : Ambient 1 → ℂ)=ᵐ[volume] fun x => u (x 0))
    (hu : Integrable u) (hd : Integrable du)
    (hderiv : ∀ s,HasDerivAt u (du s) s) :
    extendedTraceNorm (liftedSmoothPositionCommutator A B i j G F Θ σ)≤
      ENNReal.ofReal (A.bound*B.bound*
        ((∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖g‖*‖f‖)*(∫ a,‖du a‖)) := by
  let C := A.bound*B.bound*((∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖g‖*‖f‖)
  have hC : 0≤C := by dsimp [C]; positivity [A.bound_nonneg,B.bound_nonneg]
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro k v hv w hw
  apply ENNReal.ofReal_le_ofReal
  have hint (r : Fin k) := liftedSmoothPosition_halfLine_integrable
    A B i j G F Θ du hd (v r) (w r)
  have hfinite (a : ℝ) :
      (∑ r,‖⟪w r,liftedHalfLineSymbolCommutator A B i j G F Θ a (v r)⟫_ℂ‖)≤C := by
    have ht := (finite_orthonormal_trace_le _ hv hw).trans
      (liftedHalfLinePrimitive_traceNorm_le A B i j G F Θ g f hG hF hGM hFM
        a θ hθ φ hθd)
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    change (ENNReal.ofReal (∑ r,
      ‖⟪w r,liftedHalfLineSymbolCommutator A B i j G F Θ a (v r)⟫_ℂ‖)).toReal≤
        (ENNReal.ofReal C).toReal at hr
    simpa only [ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun _ _ => norm_nonneg _),ENNReal.toReal_ofReal hC] using hr
  calc
    (∑ r,‖⟪w r,liftedSmoothPositionCommutator A B i j G F Θ σ (v r)⟫_ℂ‖)
      ≤∑ r,∫ a,‖du a*⟪w r,liftedHalfLineSymbolCommutator A B i j G F Θ a (v r)⟫_ℂ‖ := by
        apply Finset.sum_le_sum
        intro r _
        rw [liftedSmoothPosition_halfLine_inner A B i j G F Θ σ u du hσ hu hd hderiv]
        exact norm_integral_le_integral_norm _
    _=∫ a,∑ r,‖du a*⟪w r,liftedHalfLineSymbolCommutator A B i j G F Θ a (v r)⟫_ℂ‖ := by
        rw [integral_finsetSum _ (fun r _ => (hint r).norm)]
    _≤∫ a,‖du a‖*C := by
        apply integral_mono (integrable_finsetSum _ (fun r _ => (hint r).norm))
          (hd.norm.mul_const C)
        intro a
        simp only [norm_mul,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hfinite a) (norm_nonneg _)
    _=_ := by rw [integral_mul_const]; dsimp only [C]; ring

end HighDimPolya

end
end
