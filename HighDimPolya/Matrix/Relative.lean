/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.Trial
import Mathlib.Tactic

/-! # Relative traces and mask families -/

/-! ## Quantum Profile Relative -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

@[ext] theorem IntegrableQuantumSymbol.ext {d : ℕ} {q q' : IntegrableQuantumSymbol d}
    (h : q.val=q'.val) : q=q' := by
  cases q; cases q'
  congr

theorem physicalQuantumSymbol_zero {d K : ℕ} (E t R : ℝ) (hscale : 2≤R^2*profileRatio t)
    (e : Fin K → Fin d) (he : Function.Injective e) (r : Ambient d) {l : ℝ} (hl : 0<l) :
    physicalQuantumSymbol E t R hscale e he r hl 0 (by norm_num) =
    trialQuantumSymbol E t R hscale e he r := by
  apply IntegrableQuantumSymbol.ext
  funext ξ
  simp only [physicalQuantumSymbol,physicalQuantumValue,realCorrectedProfile,
    zero_div,zero_mul,add_zero,trialQuantumSymbol]

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m) {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω)
  {l : ℝ} (hl : 0<l) (γ : ℝ) (hg : |γ| * (1+4/l)≤1/2)

def translatedPoint (x : ℝ) : Ambient d :=
  D.r+(D.σ*x) • EuclideanSpace.single D.j (1:ℝ)

def matrixRelativeValue (a x : ℝ) :=
  (compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
    realVolume Ω*(∫ ξ,if a≤(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
      then (1:ℝ) else 0 ∂angularFrequencyMeasure d)

theorem matrixRelativeValue_eq (a x : ℝ) (hx : |x|<1/1000) :
    let q := physicalQuantumSymbol D.E D.t D.R D.hscale D.e D.he (D.translatedPoint x) hl γ hg
    D.matrixRelativeValue hs hl γ a x =
      (q.mask D.b D.hb D.hb_bound).unitRelative Ω D.R D.radius_ne_zero D.e a := by
  intro q
  let Q := q.mask D.b D.hb D.hb_bound
  have hraw (ξ) : D.correctedRaw l (γ:ℂ) (x:ℂ) ξ=(Q.val ξ:ℂ) := by
    rw [D.correctedRaw_real]
    change ((D.b ξ^2*q.val ξ:ℝ):ℂ)=((q.val ξ*D.b ξ^2:ℝ):ℂ)
    rw [mul_comm]
  have hz : (x:ℂ)∈primaryStrip m :=
    ⟨by simpa using hx,by simpa using primaryStripHeight_pos m⟩
  have heq (ξ) : D.correctedExtension l (γ:ℂ) (x:ℂ) ξ=(Q.val ξ:ℂ) := by
    rw [D.correctedExtension_eq hz,hraw]
  unfold matrixRelativeValue IntegrableQuantumSymbol.unitRelative IntegrableQuantumSymbol.unitCount
  rw [D.correctedMatrixCompression_gram hs hl _ _ Q heq]
  simp only [hraw,Complex.ofReal_re,IntegrableQuantumSymbol.freeCount,
    IntegrableQuantumSymbol.freeIndicator,one_pow,mul_one,Q]

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Quantum Axis Comparison -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ} (k : Fin d) {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
  (width : Fin d → ℝ) (hw : ∀ i,0<width i)

include hw hσ in
theorem quantumCenter_axis_comparison {ι : Type*} [Fintype ι] (s : Finset ι)
    (f g : ι → Ambient d × ℝ → ℝ) (hf : ∀ i,Integrable (f i) (quantumCenterLaw width))
    (hg : ∀ i,Integrable (g i) (quantumCenterLaw width))
    {B : ℝ} (h : ∀ (r : Ambient d),AdmissibleFrozenShift {k} width r → ∀ y : ℝ,
      (∑ i ∈ s,abs (axisAverage k σ (width k) (fun p => f i (p,y)) r-
        axisAverage k σ (width k) (fun p => g i (p,y)) r))≤B) :
    (∑ i ∈ s,abs ((∫ p,f i p ∂quantumCenterLaw width)-(∫ p,g i p ∂quantumCenterLaw width)))≤B := by
  let μ := pairedCoordinateIndependentLaw width
  let ν := pairedCoordinateLaw 1
  let νf := pairedFrozenCoordinateLaw (physicalSingleAxisModel k) width
  let : IsProbabilityMeasure μ := pairedCoordinateIndependentLaw_isProbability width hw
  let : IsProbabilityMeasure ν := pairedCoordinateLaw_isProbability (by norm_num : (0:ℝ)<1)
  let : IsProbabilityMeasure νf := pairedFrozenCoordinateLaw_isProbability _ width hw
  change ∀ i,Integrable (f i) (μ.prod ν) at hf
  change ∀ i,Integrable (g i) (μ.prod ν) at hg
  let F := fun i y => ∫ p,f i (p,y) ∂μ
  let G := fun i y => ∫ p,g i (p,y) ∂μ
  have he i : (∫ p,f i p ∂quantumCenterLaw width)=∫ y,F i y ∂ν := integral_prod_symm _ (hf i)
  have he' i : (∫ p,g i p ∂quantumCenterLaw width)=∫ y,G i y ∂ν := integral_prod_symm _ (hg i)
  simp_rw [he,he']
  refine sum_abs_average_pair ν s F G (fun i => (hf i).integral_prod_right)
    (fun i => (hg i).integral_prod_right) ?_
  filter_upwards [ae_all_iff.mpr fun i => (hf i).prod_left_ae,
    ae_all_iff.mpr fun i => (hg i).prod_left_ae] with y hy hy'
  have h₁ i := axisAverage_split k hσ width hw (fun p => f i (p,y)) (hy i)
  have h₂ i := axisAverage_split k hσ width hw (fun p => g i (p,y)) (hy' i)
  have hf' (i) : F i y=∫ r,axisAverage k σ (width k) (fun p => f i (p,y)) r ∂νf := (h₁ i).2
  have hg' (i) : G i y=∫ r,axisAverage k σ (width k) (fun p => g i (p,y)) r ∂νf := (h₂ i).2
  simp_rw [hf',hg']
  refine sum_abs_average_pair νf s _ _ (fun i => (h₁ i).1) (fun i => (h₂ i).1) ?_
  filter_upwards [ae_pairedFrozenCoordinateLaw_admissible (physicalSingleAxisModel k) width hw] with r hr
  rw [physicalSingleAxisModel_range] at hr
  exact h r hr y

theorem AdmissibleFrozenShift.single_zero {r : Ambient d} (hr : AdmissibleFrozenShift {k} width r) :
    r k=0 := hr.1 k (mem_singleton k)

include hw in
theorem AdmissibleFrozenShift.single_bound {r : Ambient d} (hr : AdmissibleFrozenShift {k} width r) :
    r∈allowedFrequencyShifts width := by
  intro i
  by_cases he : i=k
  · subst i
    rw [hr.single_zero k width,abs_zero]
    exact (hw k).le
  · exact (hr.2 i he).le

include hσ in
theorem AdmissibleFrozenShift.single_insert {r : Ambient d} (hr : AdmissibleFrozenShift {k} width r)
    {x : ℝ} (hx : |x|≤width k) : r+(σ*x) • coordinate k∈allowedFrequencyShifts width := by
  intro i
  by_cases he : i=k
  · subst i
    simp only [PiLp.add_apply,PiLp.smul_apply,hr.single_zero k width,zero_add,coordinate,
      PiLp.single_apply,ite_true,smul_eq_mul,mul_one]
    rcases hσ with rfl | rfl <;> simpa using hx
  · simpa [coordinate,PiLp.single_apply,he,Ne.symm he] using (hr.2 i he).le

end HighDimPolya

end
end

/-! ## Primary Density Bounds -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem pairedCoordinate_uniform_derivative :
    ∃ C : ℝ,0≤C ∧ ∀ w : ℝ,0<w → w≤1 → ∀ k≤6,∀ x,
      |iteratedDeriv k (pairedCoordinateDensity w) x|≤C*(w⁻¹)^7 := by
  obtain ⟨C,hC,hder⟩ := density_derivatives_bounded (pairedCoordinateDensity_contDiff 1)
    (pairedCoordinateDensity_compactSupport (by norm_num : (0:ℝ)<1))
  refine ⟨C,hC,?_⟩
  intro w hw hw1 k hk x
  have he : pairedCoordinateDensity w = fun y => pairedCoordinateDensity 1 (w⁻¹*y)/w := by
    ext y
    simp only [pairedCoordinateDensity,div_eq_inv_mul,inv_one,one_mul]
  have hdiff : ContDiff ℝ k (pairedCoordinateDensity 1) :=
    (pairedCoordinateDensity_contDiff 1).of_le (by simp)
  rw [he,iteratedDeriv_div_const,iteratedDeriv_comp_const_mul hdiff,
    abs_div,abs_of_pos hw,abs_mul,abs_of_nonneg (by positivity : 0≤w⁻¹^k)]
  calc
    _ ≤ w⁻¹^k*C/w := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hder k hk _) (by positivity)) hw.le
    _ = C*w⁻¹^(k+1) := by rw [pow_succ,div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ((one_le_inv₀ hw).mpr hw1) (by omega)) hC

def primaryDensityCoefficient :=
  Classical.choose pairedCoordinate_uniform_derivative * (1000:ℝ)^7

theorem primaryDensityCoefficient_nonneg : 0≤primaryDensityCoefficient :=
  mul_nonneg (Classical.choose_spec pairedCoordinate_uniform_derivative).1 (by norm_num)

theorem primaryDensity_derivative (j : ℕ) (k : ℕ) (hk : k≤6) (x : ℝ) :
    |iteratedDeriv k (pairedCoordinateDensity (sourceYShiftWidth j)) x|≤
      primaryDensityCoefficient*((j:ℝ)+2)^14 := by
  have h := (Classical.choose_spec pairedCoordinate_uniform_derivative).2 _ (sourceYShiftWidth_pos j)
    ((sourceYShiftWidth_le_default j).trans (by norm_num)) k hk x
  refine h.trans_eq ?_
  unfold primaryDensityCoefficient sourceYShiftWidth
  rw [inv_div,div_eq_mul_inv,inv_div,div_one,mul_pow,← pow_mul]
  ring

theorem primaryDensity_endpoints (j : ℕ) :
    -(1/2000:ℝ)∉tsupport (pairedCoordinateDensity (sourceYShiftWidth j)) ∧
    (1/2000:ℝ)∉tsupport (pairedCoordinateDensity (sourceYShiftWidth j)) := by
  have hw : sourceYShiftWidth j ≤ 1/4000 := by
    refine (sourceYShiftWidth_antitone (Nat.zero_le j)).trans ?_
    norm_num [sourceYShiftWidth]
  have hsub : tsupport (pairedCoordinateDensity (sourceYShiftWidth j)) ⊆
      Icc (-(1/8000:ℝ)) (1/8000) := by
    refine closure_minimal ?_ isClosed_Icc
    intro x hx
    exact abs_le.mp ((pairedCoordinateDensity_support (sourceYShiftWidth_pos j) hx).le.trans
      (by linarith only [hw]))
  constructor <;> intro h <;> have hh := hsub h <;> norm_num [Set.mem_Icc] at hh

end HighDimPolya

end
end

/-! ## Summation before averaging: two-endpoint matrix difference

The smaller endpoint norm in the mask error retains decay at both
endpoints. The leading coefficient uses the fourth mask sum only.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Classical

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
lemma norm_add_square_le_twice (X Y : V) :
    ‖X+Y‖^2≤2*(‖X‖^2+‖Y‖^2) := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X Y) 2
  nlinarith only [hh,sq_nonneg (‖X‖-‖Y‖)]

lemma real_mask_matrix_difference_square (a b : ℝ) (X Y : V) :
    ‖a^2 • X-b^2 • Y‖^2≤
      2*a^4*‖X-Y‖^2+2*(a^2-b^2)^2*‖Y‖^2 := by
  have he : a^2 • X-b^2 • Y=a^2 • (X-Y)+(a^2-b^2) • Y := by module
  rw [he]
  have hh := norm_add_square_le_twice (a^2 • (X-Y)) ((a^2-b^2) • Y)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg a),
    Real.norm_eq_abs,mul_pow,mul_pow,sq_abs] at hh
  convert hh using 1; ring

lemma finite_mask_matrix_difference_side {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (X Y : V) {L : ℝ}
    (hL : (∑ i ∈ s,a i^4)≤L) (hsmall : ‖Y‖≤‖X‖) :
    (∑ i ∈ s,‖a i^2 • X-b i^2 • Y‖^2)≤
      2*L*‖X-Y‖^2+2*‖X‖*‖Y‖*(∑ i ∈ s,(a i^2-b i^2)^2) := by
  have hprod : ‖Y‖^2≤‖X‖*‖Y‖ := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hsmall (norm_nonneg Y)
  have hpoint (i : ι) : ‖a i^2 • X-b i^2 • Y‖^2≤
      2*a i^4*‖X-Y‖^2+2*‖X‖*‖Y‖*(a i^2-b i^2)^2 := by
    apply (real_mask_matrix_difference_square (a i) (b i) X Y).trans
    have hh := mul_le_mul_of_nonneg_left hprod
      (show 0≤2*(a i^2-b i^2)^2 by positivity)
    have hh' := add_le_add (le_refl (2*a i^4*‖X-Y‖^2)) hh
    exact hh'.trans_eq (by ring)
  have hh := Finset.sum_le_sum (fun i (_ : i∈s) => hpoint i)
  have hlead := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ)≤2)) (sq_nonneg ‖X-Y‖)
  apply hh.trans
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  exact add_le_add hlead (le_refl _)

/-- The source two-endpoint estimate. No matrix norm or mask
derivative is replaced by a scalar surrogate. -/
theorem finite_mask_matrix_difference {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (X Y : V) {L : ℝ}
    (ha : (∑ i ∈ s,a i^4)≤L) (hb : (∑ i ∈ s,b i^4)≤L) :
    (∑ i ∈ s,‖a i^2 • X-b i^2 • Y‖^2)≤
      2*L*‖X-Y‖^2+2*‖X‖*‖Y‖*(∑ i ∈ s,(a i^2-b i^2)^2) := by
  rcases le_total ‖Y‖ ‖X‖ with h | h
  · exact finite_mask_matrix_difference_side s a b X Y ha h
  · have hh := finite_mask_matrix_difference_side s b a Y X hb h
    simp only [norm_sub_rev] at hh
    have he : (∑ i ∈ s,(b i^2-a i^2)^2)=(∑ i ∈ s,(a i^2-b i^2)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he] at hh
    exact hh.trans_eq (by ring)

end HighDimPolya

end
end

/-! ## Scalar factors with the gradient rank-one projector -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false

variable {d K : ℕ} (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)
include hR

lemma gradientMatrixEntry_memLp
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d)) (i j : Fin (K+1)) :
    MemLp (fun ξ => Q ξ*gradientLiftProjector R e ξ i j) ⊤
      (angularFrequencyMeasure d) := by
  have hm : AEStronglyMeasurable
      (fun ξ => Q ξ*gradientLiftProjector R e ξ i j) (angularFrequencyMeasure d) :=
    ((Lp.aestronglyMeasurable Q).mul
      (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        (differentiable_gradientLiftProjector R e).continuous.measurable)).aestronglyMeasurable))
  apply (Lp.memLp Q).of_le_mul hm (c := 1)
  apply Filter.Eventually.of_forall
  intro ξ
  rw [norm_mul,one_mul]
  have hp : ‖gradientLiftProjector R e ξ i j‖≤1 := by
    exact (frobenius_matrix_entry_norm_le _ i j).trans_eq
      (gradientLiftProjector_norm R hR e ξ)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (norm_nonneg (Q ξ))

def gradientMatrixEntryLp (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (i j : Fin (K+1)) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (gradientMatrixEntry_memLp R hR e Q i j).toLp _

lemma gradientMatrixEntryLp_coeFn
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d)) (i j : Fin (K+1)) :
    (gradientMatrixEntryLp R hR e Q i j : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => Q ξ*gradientLiftProjector R e ξ i j :=
  MemLp.coeFn_toLp _

def gradientMatrixMultiplier (Q : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) :=
  finiteMatrixOperator (fun i j => boundedMultiplier _ (gradientMatrixEntryLp R hR e Q i j))

lemma gradientMatrixMultiplier_vector_coeFn
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (v : PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d))) :
    (fun ξ => finiteLpRepresentative _ (gradientMatrixMultiplier R hR e Q v) ξ)
      =ᵐ[angularFrequencyMeasure d] fun ξ =>
        Q ξ • InnerProductSpace.rankOne ℂ (gradientLiftDirection R e ξ)
          (gradientLiftDirection R e ξ) (finiteLpRepresentative _ v ξ) := by
  have hh := finiteLpMatrix_vector_coeFn _ (gradientMatrixEntryLp R hR e Q)
    (fun ξ => Q ξ • gradientLiftProjector R e ξ)
    (gradientMatrixEntryLp_coeFn R hR e Q) v
  simpa only [matrixHilbertOperator_smul,gradientLiftProjector,matrixHilbertOperator_outer,
    smul_apply] using! hh

lemma gradientMatrixMultiplier_eq_of_ae
    (Q S : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (h : (Q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] S) :
    gradientMatrixMultiplier R hR e Q=gradientMatrixMultiplier R hR e S := by
  have hQS : Q=S := Lp.ext h
  rw [hQS]

lemma gradientMatrixMultiplier_adjoint (Q : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    adjoint (gradientMatrixMultiplier R hR e Q)=
      gradientMatrixMultiplier R hR e (star Q) := by
  unfold gradientMatrixMultiplier
  rw [finiteMatrixOperator_adjoint]
  congr 1
  funext i j
  rw [boundedMultiplier_adjoint]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (gradientMatrixEntryLp R hR e Q j i),
    gradientMatrixEntryLp_coeFn R hR e Q j i,
    gradientMatrixEntryLp_coeFn R hR e (star Q) i j,Lp.coeFn_star Q]
      with ξ hs hq ht hQ
  rw [hs,Pi.star_apply,hq,ht,hQ,Pi.star_apply,star_mul]
  have hp := congrArg (fun A => A i j) (gradientLiftProjector_conjTranspose R e ξ)
  calc
    _ = star (Q ξ)*star (gradientLiftProjector R e ξ j i) := mul_comm _ _
    _ = _ := congrArg (fun a : ℂ => star (Q ξ)*a) hp

lemma gradientRankOne_idempotent (ξ : Ambient d)
    (v : PiLp 2 (fun _ : Fin (K+1) => ℂ)) :
    InnerProductSpace.rankOne ℂ (gradientLiftDirection R e ξ) (gradientLiftDirection R e ξ)
      (InnerProductSpace.rankOne ℂ (gradientLiftDirection R e ξ) (gradientLiftDirection R e ξ) v)=
      InnerProductSpace.rankOne ℂ (gradientLiftDirection R e ξ) (gradientLiftDirection R e ξ) v := by
  have hh := congrArg (fun A => matrixHilbertOperator A v)
    (vectorOuterMatrix_self_idempotent (gradientLiftDirection R e ξ)
      (gradientLiftDirection_norm_sq R hR e ξ))
  simpa only [matrixHilbertOperator_mul,matrixHilbertOperator_outer,mul_apply_eq_comp] using hh

lemma gradientMatrixMultiplier_comp_of_ae
    (Q S T : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (h : ∀ᵐ ξ ∂angularFrequencyMeasure d,Q ξ*S ξ=T ξ) :
    (gradientMatrixMultiplier R hR e Q).comp (gradientMatrixMultiplier R hR e S)=
      gradientMatrixMultiplier R hR e T := by
  apply ContinuousLinearMap.ext
  intro v
  apply finiteLp_ext
  filter_upwards [gradientMatrixMultiplier_vector_coeFn R hR e Q
      (gradientMatrixMultiplier R hR e S v),
    gradientMatrixMultiplier_vector_coeFn R hR e S v,
    gradientMatrixMultiplier_vector_coeFn R hR e T v,h] with ξ hQ hS hT hq
  change finiteLpRepresentative _ (gradientMatrixMultiplier R hR e Q
    (gradientMatrixMultiplier R hR e S v)) ξ=_
  rw [hQ,hS,hT,map_smul,smul_smul,gradientRankOne_idempotent R hR e,hq]

omit hR in
lemma finiteDiagonalMultiplier_vector_coeFn
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (v : PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d))) :
    (fun ξ => finiteLpRepresentative _ (finiteDiagonalOperator (boundedMultiplier _ Q) v) ξ)
      =ᵐ[angularFrequencyMeasure d] fun ξ => Q ξ • finiteLpRepresentative _ v ξ := by
  have hh : ∀ᵐ ξ ∂angularFrequencyMeasure d,∀ i : Fin (K+1),
      boundedMultiplier _ Q (v i) ξ=Q ξ*v i ξ :=
    ae_all_iff.mpr (fun i => boundedMultiplier_coeFn _ Q (v i))
  filter_upwards [hh] with ξ hx
  apply PiLp.ext
  intro i
  exact hx i

lemma gradientMatrixMultiplier_norm_le_weighted
    (Q W : Lp ℂ ⊤ (angularFrequencyMeasure d)) {L : ℝ} (hL : 0≤L)
    (h : ∀ᵐ ξ ∂angularFrequencyMeasure d,‖Q ξ‖≤L*‖W ξ‖)
    (v : PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d))) :
    ‖gradientMatrixMultiplier R hR e Q v‖≤
      L*‖finiteDiagonalOperator (boundedMultiplier _ W) v‖ := by
  apply finiteLp_norm_le_of_pointwise _ _ _ hL
  filter_upwards [gradientMatrixMultiplier_vector_coeFn R hR e Q v,
    finiteDiagonalMultiplier_vector_coeFn W v,h] with ξ hQ hW hx
  rw [hQ,hW,norm_smul,norm_smul]
  have hn : ‖gradientLiftDirection R e ξ‖=1 := by
    nlinarith only [gradientLiftDirection_norm_sq R hR e ξ,
      norm_nonneg (gradientLiftDirection R e ξ)]
  have hp : ‖InnerProductSpace.rankOne ℂ (gradientLiftDirection R e ξ)
      (gradientLiftDirection R e ξ) (finiteLpRepresentative _ v ξ)‖≤
      ‖finiteLpRepresentative _ v ξ‖ := by
    rw [InnerProductSpace.rankOne_apply,norm_smul,hn,mul_one]
    simpa only [hn,one_mul] using norm_inner_le_norm
      (gradientLiftDirection R e ξ) (finiteLpRepresentative _ v ξ)
  exact (mul_le_mul hx hp (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).trans_eq
    (by ring)

/-- Both factors retain the same projector, including its kernel. -/
lemma gradientMatrixMultiplier_weighted_energy
    (Q S : Lp ℂ ⊤ (angularFrequencyMeasure d)) {η : ℝ}
    (hsign : ∀ᵐ ξ ∂angularFrequencyMeasure d,η*‖S ξ‖^2≤-(Q ξ).im)
    (v : PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d))) :
    η*‖gradientMatrixMultiplier R hR e S v‖^2≤
      -(⟪v,gradientMatrixMultiplier R hR e Q v⟫_ℂ).im := by
  let M := gradientMatrixMultiplier R hR e Q
  let B := gradientMatrixMultiplier R hR e S
  change η*‖B v‖^2≤-(⟪v,M v⟫_ℂ).im
  rw [finiteLp_norm_sq_eq_integral _ (B v),finiteLp_inner_eq_integral,
    ← RCLike.im_eq_complex_im,
    ← integral_im (𝕜 := ℂ) (finiteLp_inner_integrable _ v (M v)),
    ← integral_const_mul,← integral_neg]
  apply integral_mono_ae
    ((finiteLpRepresentative_norm_sq_integrable _ (B v)).const_mul η)
    ((finiteLp_inner_integrable _ v (M v)).im.neg)
  filter_upwards [gradientMatrixMultiplier_vector_coeFn R hR e S v,
    gradientMatrixMultiplier_vector_coeFn R hR e Q v,hsign] with ξ hS hQ hs
  change η*‖finiteLpRepresentative _ (B v) ξ‖^2≤
    -(⟪finiteLpRepresentative _ v ξ,finiteLpRepresentative _ (M v) ξ⟫_ℂ).im
  rw [hS,hQ,InnerProductSpace.rankOne_apply,smul_smul,smul_smul]
  have hn : ‖gradientLiftDirection R e ξ‖=1 := by
    nlinarith only [gradientLiftDirection_norm_sq R hR e ξ,
      norm_nonneg (gradientLiftDirection R e ξ)]
  rw [norm_smul,norm_mul,hn,mul_one,mul_pow,inner_smul_right]
  have hc : ⟪finiteLpRepresentative _ v ξ,gradientLiftDirection R e ξ⟫_ℂ=
      star ⟪gradientLiftDirection R e ξ,finiteLpRepresentative _ v ξ⟫_ℂ :=
    (inner_conj_symm _ _).symm
  rw [hc]
  have he : (Q ξ*⟪gradientLiftDirection R e ξ,finiteLpRepresentative _ v ξ⟫_ℂ)*
      star ⟪gradientLiftDirection R e ξ,finiteLpRepresentative _ v ξ⟫_ℂ=
      Q ξ*(‖⟪gradientLiftDirection R e ξ,finiteLpRepresentative _ v ξ⟫_ℂ‖^2:ℝ) := by
    have hh := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      ⟪gradientLiftDirection R e ξ,finiteLpRepresentative _ v ξ⟫_ℂ
    simp only [RCLike.inner_apply'] at hh
    rw [← RCLike.ofReal_pow] at hh
    simp only [RCLike.star_def]
    calc
      _ = Q ξ*((starRingEnd ℂ) ⟪gradientLiftDirection R e ξ,finiteLpRepresentative _ v ξ⟫_ℂ*
          ⟪gradientLiftDirection R e ξ,finiteLpRepresentative _ v ξ⟫_ℂ) := by ring
      _ = _ := by rw [hh]; rfl
  rw [he,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
  nlinarith only [mul_le_mul_of_nonneg_right hs
    (sq_nonneg ‖⟪gradientLiftDirection R e ξ,finiteLpRepresentative _ v ξ⟫_ℂ‖)]

end HighDimPolya

end
end

/-! ## The matrix square-root sandwich and two-sided range form

The root and remainder both contain the original gradient projector.
F₀ is kept on the original Fourier space, outside the inclusion.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

lemma correctedMatrixMultiplier_eq_gradient {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    D.correctedMatrixMultiplier hl γ z=
      gradientMatrixMultiplier D.R D.radius_ne_zero D.e
        (D.correctedLp hl γ D.base_memLp_top z) := by
  unfold correctedMatrixMultiplier gradientMatrixMultiplier
  congr 1
  funext i j
  congr 1
  apply Lp.ext
  filter_upwards [D.correctedMatrixEntryLp_coeFn hl γ z i j,
    gradientMatrixEntryLp_coeFn D.R D.radius_ne_zero D.e
      (D.correctedLp hl γ D.base_memLp_top z) i j,
    MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ D.base_memLp_top z)] with ξ hM hP hq
  change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hq
  rw [hM,hP,hq]
  rfl

def rootMatrixMultiplier {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ}
    (hz : z∈primaryStrip m) :
    PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) :=
  gradientMatrixMultiplier D.R D.radius_ne_zero D.e (D.rootLp hl γ hz)

def remainderMatrixMultiplier {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0≤z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) :=
  gradientMatrixMultiplier D.R D.radius_ne_zero D.e (D.remainderLpDisk hl γ₀ hγ₀ hz hu hγ)

lemma correctedMatrixMultiplier_root_factor {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0≤z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    D.correctedMatrixMultiplier hl γ z=
      (D.rootMatrixMultiplier hl γ hz).comp (D.remainderMatrixMultiplier hl γ₀ hγ₀ hz hu hγ) ∧
    D.correctedMatrixMultiplier hl γ z=
      (D.remainderMatrixMultiplier hl γ₀ hγ₀ hz hu hγ).comp (D.rootMatrixMultiplier hl γ hz) := by
  have he : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      D.rootLp hl γ hz ξ*D.remainderLpDisk hl γ₀ hγ₀ hz hu hγ ξ=
        D.correctedLp hl γ D.base_memLp_top z ξ := by
    filter_upwards [MemLp.coeFn_toLp (D.rootRaw_memLp hl γ hz),
      MemLp.coeFn_toLp (D.remainderRaw_disk_memLp hl γ₀ hγ₀ hz hu hγ),
      MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ D.base_memLp_top z)]
        with ξ hS hT hM
    change D.rootLp hl γ hz ξ=D.rootRaw l γ z ξ at hS
    change D.remainderLpDisk hl γ₀ hγ₀ hz hu hγ ξ=D.remainderRaw l γ z ξ at hT
    change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hM
    rw [hS,hT,hM,congrFun (D.correctedExtension_eq hz l γ) ξ]
    exact D.rootRaw_remainderRaw l γ z ξ
  rw [D.correctedMatrixMultiplier_eq_gradient hl γ z]
  exact ⟨(gradientMatrixMultiplier_comp_of_ae _ _ _ _ _ _ he).symm,
    (gradientMatrixMultiplier_comp_of_ae _ _ _ _ _ _
      (he.mono fun ξ h => (mul_comm _ _).trans h)).symm⟩

lemma rootMatrixMultiplier_adjoint {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ}
    (hz : z∈primaryStrip m) :
    adjoint (D.rootMatrixMultiplier hl γ hz)=D.rootMatrixMultiplier hl γ hz := by
  unfold rootMatrixMultiplier
  rw [gradientMatrixMultiplier_adjoint]
  apply gradientMatrixMultiplier_eq_of_ae
  filter_upwards [Lp.coeFn_star (D.rootLp hl γ hz),
    MemLp.coeFn_toLp (D.rootRaw_memLp hl γ hz)] with ξ hs hq
  change D.rootLp hl γ hz ξ=D.rootRaw l γ z ξ at hq
  rw [hs,Pi.star_apply,hq,rootRaw]
  simp

lemma matrixWeightMultiplier_norm_ge (z : ℂ)
    (v : PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d))) :
    ‖v‖≤‖D.matrixWeightMultiplier z v‖ := by
  have hh := finiteLp_norm_le_of_pointwise (angularFrequencyMeasure d) v
    (D.matrixWeightMultiplier z v) (C := 1) (by norm_num) (by
      filter_upwards [D.matrixWeightMultiplier_vector_coeFn z v] with ξ hx
      rw [hx,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
      simpa only [one_mul] using le_mul_of_one_le_left
        (norm_nonneg (finiteLpRepresentative _ v ξ)) (D.weight_one_le z ξ))
  simpa only [one_mul] using hh

lemma remainderMatrixMultiplier_norm_le_weight {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0≤z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z)
    (v : PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d))) :
    ‖D.remainderMatrixMultiplier hl γ₀ hγ₀ hz hu hγ v‖≤
      Real.sqrt (8*Real.exp 8)*‖D.matrixWeightMultiplier z v‖ ∧
    ‖adjoint (D.remainderMatrixMultiplier hl γ₀ hγ₀ hz hu hγ) v‖≤
      Real.sqrt (8*Real.exp 8)*‖D.matrixWeightMultiplier z v‖ := by
  have he : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      ‖D.remainderLpDisk hl γ₀ hγ₀ hz hu hγ ξ‖≤
        Real.sqrt (8*Real.exp 8)*‖D.weightLp z ξ‖ := by
    filter_upwards [MemLp.coeFn_toLp (D.remainderRaw_disk_memLp hl γ₀ hγ₀ hz hu hγ),
      MemLp.coeFn_toLp (D.weight_memLp z)] with ξ ht hw
    change D.remainderLpDisk hl γ₀ hγ₀ hz hu hγ ξ=D.remainderRaw l γ z ξ at ht
    change D.weightLp z ξ=D.weightRaw z ξ at hw
    rw [ht,hw,weightRaw,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
    exact D.remainderRaw_disk_norm_le_weight hl γ₀ hγ₀ hz hu hγ ξ
  constructor
  · exact gradientMatrixMultiplier_norm_le_weighted _ _ _ _ _ (Real.sqrt_nonneg _) he v
  · unfold remainderMatrixMultiplier
    rw [gradientMatrixMultiplier_adjoint]
    apply gradientMatrixMultiplier_norm_le_weighted _ _ _ _ _ (Real.sqrt_nonneg _)
    filter_upwards [he,Lp.coeFn_star (D.remainderLpDisk hl γ₀ hγ₀ hz hu hγ)] with ξ hx hs
    rw [hs,Pi.star_apply,norm_star]
    exact hx

lemma correctedMatrixMultiplier_adjoint_norm_le_weight {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0≤z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z)
    (v : PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d))) :
    ‖adjoint (D.correctedMatrixMultiplier hl γ z) v‖≤
      (8*Real.exp 8)*‖D.matrixWeightMultiplier z v‖ := by
  rw [D.correctedMatrixMultiplier_eq_gradient hl γ z,gradientMatrixMultiplier_adjoint]
  apply gradientMatrixMultiplier_norm_le_weighted _ _ _ _ _ (by positivity)
  filter_upwards [Lp.coeFn_star (D.correctedLp hl γ D.base_memLp_top z),
    MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ D.base_memLp_top z),
    MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hs hq hw
  change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hq
  change D.weightLp z ξ=D.weightRaw z ξ at hw
  rw [hs,Pi.star_apply,norm_star,hq,congrFun (D.correctedExtension_eq hz l γ) ξ,
    hw,weightRaw,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
  exact D.correctedRaw_disk_norm_le_weight hl γ₀ hγ₀ hz hu hγ ξ

lemma rootMatrixMultiplier_disk_energy {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z)
    (v : PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d))) :
    D.gammaDiskSector z*‖D.rootMatrixMultiplier hl γ hz v‖^2≤
      -(⟪v,D.correctedMatrixMultiplier hl γ z v⟫_ℂ).im := by
  rw [D.correctedMatrixMultiplier_eq_gradient hl γ z]
  apply gradientMatrixMultiplier_weighted_energy
  filter_upwards [MemLp.coeFn_toLp (D.rootRaw_memLp hl γ hz),
    MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ D.base_memLp_top z)] with ξ hS hM
  change D.rootLp hl γ hz ξ=D.rootRaw l γ z ξ at hS
  change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hM
  rw [hS,hM,congrFun (D.correctedExtension_eq hz l γ) ξ,D.rootRaw_norm_sq,← mul_div_assoc]
  exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    (D.weight_one_le z ξ))).mpr (D.correctedRaw_disk_weighted_sector hl γ₀ hγ₀ hz hu hγ ξ)

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

include b in
theorem correctedMatrixCompression_disk_sandwich_norm_le {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    ‖((D.rootMatrixMultiplier hl γ hz).comp (D.matrixFourierIsometry hs).toContinuousLinearMap).comp
      ((resolvent (D.correctedMatrixCompression hs hl γ z) (a:ℂ)).comp
        (adjoint ((D.rootMatrixMultiplier hl γ hz).comp
          (D.matrixFourierIsometry hs).toContinuousLinearMap)))‖≤(D.gammaDiskSector z)⁻¹ := by
  apply isometricCompression_weighted_resolvent_norm_le _ _ _ (D.gammaDiskSector_pos hu)
    (D.rootMatrixMultiplier_disk_energy hl γ₀ hγ₀ hz hu hγ)
  exact D.correctedMatrixCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hγ
    (Complex.ofReal_ne_zero.mpr ha.ne') (by simp)

include b in
/-- The manuscript’s matrix range form has no inverse, norm or trace
estimate among its hypotheses. Its constant has no coordinate factor. -/
theorem correctedMatrixCompression_disk_range_form {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z)
    (v h : PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω)) :
    ‖⟪v,resolvent (D.correctedMatrixCompression hs hl γ z) (a:ℂ) h⟫_ℂ‖≤
      D.diskRangeFormConstant a z*
        ‖D.matrixWeightMultiplier z (D.matrixFourierIsometry hs v)‖*
        ‖D.matrixWeightMultiplier z (D.matrixFourierIsometry hs h)‖ := by
  have he := D.correctedMatrixMultiplier_root_factor hl γ₀ hγ₀ hz hu.le hγ
  have ht := isometricCompression_weighted_range_form
    (D.matrixFourierIsometry hs) (D.correctedMatrixMultiplier hl γ z)
    (D.rootMatrixMultiplier hl γ hz) (D.remainderMatrixMultiplier hl γ₀ hγ₀ hz hu.le hγ)
    (D.matrixWeightMultiplier z) he.1 he.2 (D.rootMatrixMultiplier_adjoint hl γ hz)
    ha (D.gammaDiskSector_pos hu) (Real.sqrt_nonneg (8*Real.exp 8)) (by positivity)
    (D.correctedMatrixCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hγ
      (Complex.ofReal_ne_zero.mpr ha.ne') (by simp))
    (D.matrixWeightMultiplier_norm_ge z)
    (fun v => (D.remainderMatrixMultiplier_norm_le_weight hl γ₀ hγ₀ hz hu.le hγ v).1)
    (fun v => (D.remainderMatrixMultiplier_norm_le_weight hl γ₀ hγ₀ hz hu.le hγ v).2)
    (D.correctedMatrixMultiplier_adjoint_norm_le_weight hl γ₀ hγ₀ hz hu.le hγ)
    (D.correctedMatrixCompression_disk_sandwich_norm_le hs b hl ha γ₀ hγ₀ hz hu hγ) v h
  simpa only [Real.sq_sqrt (by positivity : 0≤8*Real.exp 8),diskRangeFormConstant,
    correctedMatrixCompression] using ht

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Relative resolvent trace of the primary matrix compression

The two weighted off-diagonal blocks are consumed columnwise.
Summability is proved before using the trace. The kernel is the
original Frobenius matrix kernel with both angular measures.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include hs b c in
lemma weightedMatrixKernel_lt_top {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    D.weightedMatrixKernel Ω l γ z<⊤ := by
  rw [D.weightedMatrixKernel_eq_sum_entries hs hl γ z]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  apply ENNReal.sum_lt_top.mpr
  intro j _
  apply weightedFourierKernelEnergy_lt_top hs c _ _ (D.weightBound_pos z).le
  · filter_upwards [MemLp.coeFn_toLp (D.weight_memLp z)] with ξ hw
    change D.weightLp z ξ=D.weightRaw z ξ at hw
    rw [hw,weightRaw,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (D.weight_one_le z ξ))]
    exact D.weight_le_bound z ξ
  · apply fourierMultiplierCommutator_complex_energy_lt_top hs _ _ b c
    exact (memLp_congr_ae (D.correctedMatrixEntryLp_coeFn hl γ z i j).symm).mp
      (D.correctedMatrixEntry_memLp_two hl γ z i j)

def correctedMatrixRelativeTrace {l : ℝ} (hl : 0<l) (γ a z : ℂ) : ℂ :=
  relativeCompressionResolventTrace (D.matrixFourierIsometry hs)
    (D.correctedMatrixMultiplier hl γ z) (finiteHilbertBasis b) a

include b c in
/-- The source matrix trace has a twelve-weight kernel bound.
No compressed inverse, range bound, kernel estimate or summability
is a hypothesis. The finite global F₀ bound is absent from the coefficient. -/
theorem correctedMatrixRelativeTrace_disk_kernel_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    Summable (fun i => ⟪finiteHilbertBasis b i,
      relativeCompressionResolvent (D.matrixFourierIsometry hs)
        (D.correctedMatrixMultiplier hl γ z) (a:ℂ) (finiteHilbertBasis b i)⟫_ℂ) ∧
    ‖D.correctedMatrixRelativeTrace hs b hl γ (a:ℂ) z‖≤
      D.diskRangeFormConstant a z*(min (a/2) (D.gammaDiskSector z*a/2))⁻¹^2*
        (D.weightedMatrixKernel Ω l γ z).toReal := by
  let U := D.matrixFourierIsometry hs
  let M := D.correctedMatrixMultiplier hl γ z
  let R := resolvent M (a:ℂ)
  let C := resolvent (D.correctedMatrixCompression hs hl γ z) (a:ℂ)
  let X := adjoint (compressionOffDiagonal U (adjoint M))
  let Y := adjoint (compressionOffDiagonal U R)
  let Z := (D.matrixWeightMultiplier z).comp U.toContinuousLinearMap
  let δ := min (a/2) (D.gammaDiskSector z*a/2)
  have hM := D.correctedMatrixMultiplier_disk_resolvent hl ha γ₀ hγ₀ hz hu hγ
  have hC := D.correctedMatrixCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hγ
    (Complex.ofReal_ne_zero.mpr ha.ne') (by simp)
  have htop := D.weightedMatrixKernel_lt_top hs b c hl γ z
  have hxt := D.weightedMatrixOffDiagonal_energy_le hs c hl γ z
  have hyt := D.weightedMatrixResolventOffDiagonal_energy_le hs c hl ha γ₀ hγ₀ hz hu hγ
  have hx : hilbertSchmidtEnergy (Z.comp X) (finiteHilbertBasis c)≤
      D.weightedMatrixKernel Ω l γ z := hxt
  have hy : hilbertSchmidtEnergy (Z.comp Y) (finiteHilbertBasis c)≤
      ENNReal.ofReal (δ⁻¹^4)*D.weightedMatrixKernel Ω l γ z := hyt
  have hytop := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := δ⁻¹^4)) htop
  have hZ (v : PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω)) :
      ‖v‖≤‖Z v‖ := by
    rw [← LinearIsometry.norm_map U v]
    exact D.matrixWeightMultiplier_norm_ge z (U v)
  have hη := (D.gammaDiskSector_pos hu).le
  have hB : 0≤D.diskRangeFormConstant a z := by unfold diskRangeFormConstant; positivity
  have hf := hs_triple_trace_weighted_bound C X Y Z (finiteHilbertBasis b)
    (finiteHilbertBasis c) hB hZ (hx.trans_lt htop) (hy.trans_lt hytop)
    (D.correctedMatrixCompression_disk_range_form hs b hl ha γ₀ hγ₀ hz hu hγ)
  have he : relativeCompressionResolvent U M (a:ℂ)= -C.comp (X.comp (adjoint Y)) := by
    simpa only [C,X,Y,R,adjoint_adjoint,correctedMatrixCompression,U,M] using
      relativeCompressionResolvent_factorization U M hM hC
  refine ⟨?_,?_⟩
  · change Summable (fun i => ⟪finiteHilbertBasis b i,
      relativeCompressionResolvent U M (a:ℂ) (finiteHilbertBasis b i)⟫_ℂ)
    simp_rw [he,neg_apply,inner_neg_right]
    exact hf.1.neg
  · unfold correctedMatrixRelativeTrace relativeCompressionResolventTrace
    change ‖∑' i,⟪finiteHilbertBasis b i,
      relativeCompressionResolvent U M (a:ℂ) (finiteHilbertBasis b i)⟫_ℂ‖≤_
    simp_rw [he,neg_apply,inner_neg_right]
    rw [tsum_neg,norm_neg]
    have hxr := ENNReal.toReal_mono htop.ne hx
    have hyr : (hilbertSchmidtEnergy (Z.comp Y) (finiteHilbertBasis c)).toReal≤
        δ⁻¹^4*(D.weightedMatrixKernel Ω l γ z).toReal := by
      simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤δ⁻¹^4)]
        using ENNReal.toReal_mono hytop.ne hy
    have hsqrt : Real.sqrt (δ⁻¹^4*(D.weightedMatrixKernel Ω l γ z).toReal)=
        δ⁻¹^2*Real.sqrt (D.weightedMatrixKernel Ω l γ z).toReal := by
      rw [Real.sqrt_mul (by positivity : 0≤δ⁻¹^4),
        show δ⁻¹^4=(δ⁻¹^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
    exact hf.2.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxr) hB)
      ((Real.sqrt_le_sqrt hyr).trans_eq hsqrt) (Real.sqrt_nonneg _)
      (mul_nonneg hB (Real.sqrt_nonneg _))).trans_eq (by
        rw [show D.diskRangeFormConstant a z*
          Real.sqrt (D.weightedMatrixKernel Ω l γ z).toReal*
          (δ⁻¹^2*Real.sqrt (D.weightedMatrixKernel Ω l γ z).toReal)=
            D.diskRangeFormConstant a z*δ⁻¹^2*
              (Real.sqrt (D.weightedMatrixKernel Ω l γ z).toReal)^2 by ring,
          Real.sq_sqrt ENNReal.toReal_nonneg]))

include b c in
/-- The manuscript's power-three upper-strip matrix resolvent trace bound. -/
theorem correctedMatrixRelativeTrace_disk_kernel_power_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    ‖D.correctedMatrixRelativeTrace hs b hl γ (a:ℂ) z‖≤
      (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*(a⁻¹^3+a⁻¹^4)*
        (D.weightedMatrixKernel Ω l γ z).toReal := by
  let η := D.gammaDiskSector z
  let J := 8*Real.exp 8
  have hη : 0<η := D.gammaDiskSector_pos hu
  have hη1 : η≤1 := D.gammaDiskSector_le_one hz hu.le
  have hy : 1≤η⁻¹ := by
    have h : 1≤η⁻¹*1 := (le_inv_mul_iff₀ hη).mpr (by simpa using hη1)
    simpa only [mul_one] using h
  have hJ : 0≤J := by dsimp only [J]; positivity
  have hx : 0≤a⁻¹ := inv_nonneg.mpr ha.le
  have hy0 : 0≤η⁻¹ := inv_nonneg.mpr hη.le
  have hd : (min (a/2) (η*a/2))⁻¹=2*η⁻¹*a⁻¹ := by
    rw [min_eq_right (by nlinarith)]
    field_simp
  have h1 : a⁻¹≤a⁻¹*η⁻¹ := le_mul_of_one_le_right hx hy
  have h2 : J*(a⁻¹)^2≤J*(a⁻¹)^2*η⁻¹ :=
    le_mul_of_one_le_right (mul_nonneg hJ (sq_nonneg _)) hy
  have hr : D.diskRangeFormConstant a z≤(1+2*J)*η⁻¹*(a⁻¹+(a⁻¹)^2) := by
    change a⁻¹+J*(a⁻¹)^2+J*(a⁻¹)^2*η⁻¹≤_
    nlinarith only [h1,h2,mul_nonneg (sq_nonneg (a⁻¹)) hy0,
      mul_nonneg (mul_nonneg hJ hx) hy0]
  have ht := (D.correctedMatrixRelativeTrace_disk_kernel_bound hs b c hl ha γ₀ hγ₀ hz hu hγ).2
  exact ht.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans_eq
      (by rw [hd]; dsimp only [J,η]; ring)) ENNReal.toReal_nonneg)

end PrimaryProfileData

set_option maxHeartbeats 1000000 in
/-- The main-band construction uses the matrix resolvent
trace estimate and its proven W alpha primary kernel decay. -/
theorem actual_primary_matrix_relative_resolvent_trace_bound {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 8*((24:ℝ)+96/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l a : ℝ} (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι κ : Type*} [Countable ι] [Countable κ]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+((J+1)+K))))) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (by norm_num at hscale ⊢; exact hscale)) hρ hρ' hσ
    ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z →
    ‖D.correctedMatrixRelativeTrace hs b hl γ (a:ℂ) z‖≤
      (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*(a⁻¹^3+a⁻¹^4)*
        (ENNReal.ofReal (5*primaryWeightedTranslationMassConstant ρ t l γ*
          Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*
            weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2)*
              heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2))).toReal := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
      (by norm_num at hscale ⊢; exact hscale)) hρ hρ' hσ
  intro hγ
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hbound := actual_primary_weighted_matrix_kernel_bound hn hK e he t hscale
    hdim hretain hρ hρ' hσ hl γ hz hs hp hf
  have hη := (D.gammaDiskSector_pos hu).le
  exact (D.correctedMatrixRelativeTrace_disk_kernel_power_bound hs b c hl ha γ₀ hγ₀ hz hu hγ).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound)
      (by positivity))

end HighDimPolya

end
end

/-! ## The full Frobenius kernel as a continuous matrix-valued L² path

Both angular measures, the original matrix difference and the
Fourier indicator remain in the function. Its squared L² norm is
the twelve-weight kernel, without a coordinate factor.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal NNReal Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

def weightedMatrixKernelFunction (Ω : Set (Ambient d)) (l : ℝ) (γ z : ℂ)
    (p : Ambient d × Ambient d) : Matrix (Fin (K+1)) (Fin (K+1)) ℂ :=
  (((D.weight z p.1+D.weight z p.2:ℝ):ℂ)^6*
    domainFourierIndicator Ω (p.1-p.2)) •
      (D.correctedMatrix l γ z p.2-D.correctedMatrix l γ z p.1)

lemma weightedMatrixKernelFunction_norm_sq (Ω : Set (Ambient d)) (l : ℝ) (γ z : ℂ)
    (p : Ambient d × Ambient d) :
    ‖D.weightedMatrixKernelFunction Ω l γ z p‖^2=
      (D.weight z p.1+D.weight z p.2)^12*
        ‖D.correctedMatrix l γ z p.2-D.correctedMatrix l γ z p.1‖^2*
          ‖domainFourierIndicator Ω (p.1-p.2)‖^2 := by
  have hw : 0≤D.weight z p.1+D.weight z p.2 := by
    linarith [D.weight_one_le z p.1,D.weight_one_le z p.2]
  simp only [weightedMatrixKernelFunction,norm_smul,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,mul_pow,← pow_mul]
  ring

lemma weightedMatrixKernelFunction_affine (Ω : Set (Ambient d)) (l : ℝ) (γ z : ℂ) :
    D.weightedMatrixKernelFunction Ω l γ z=
      D.weightedMatrixKernelFunction Ω l 0 z+
        γ • (D.weightedMatrixKernelFunction Ω l 1 z-
          D.weightedMatrixKernelFunction Ω l 0 z) := by
  funext p
  ext i j
  simp only [weightedMatrixKernelFunction,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
    Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,correctedMatrix,correctedExtension,
    correctedRaw,correctedProfile]
  ring

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include hs in
lemma weightedMatrixKernelFunction_measurable (l : ℝ) (γ z : ℂ) :
    Measurable (D.weightedMatrixKernelFunction Ω l γ z) := by
  have hf : volume Ω<⊤ := by
    simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter] using
      measure_lt_top (volume.restrict Ω) univ
  unfold weightedMatrixKernelFunction
  exact (((Complex.continuous_ofReal.measurable.comp
    ((D.measurable_weight z).comp measurable_fst |>.add
      ((D.measurable_weight z).comp measurable_snd))).pow_const 6).mul
        ((domainFourierIndicator_continuous hs hf).measurable.comp
          (measurable_fst.sub measurable_snd))).smul
    (((D.measurable_correctedMatrix l γ z).comp measurable_snd).sub
      ((D.measurable_correctedMatrix l γ z).comp measurable_fst))

include hs in
lemma weightedMatrixKernel_eq_product (l : ℝ) (γ z : ℂ) :
    D.weightedMatrixKernel Ω l γ z=
      ∫⁻ p,ENNReal.ofReal (‖D.weightedMatrixKernelFunction Ω l γ z p‖^2)
        ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d) := by
  rw [lintegral_prod _ ((D.weightedMatrixKernelFunction_measurable hs l γ z).norm.pow_const 2
    |>.ennreal_ofReal.aemeasurable)]
  simp_rw [D.weightedMatrixKernelFunction_norm_sq]
  rfl

include hs b c in
lemma weightedMatrixKernelFunction_memLp {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    MemLp (D.weightedMatrixKernelFunction Ω l γ z) 2
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) := by
  have hm : AEStronglyMeasurable (D.weightedMatrixKernelFunction Ω l γ z)
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) :=
    (D.weightedMatrixKernelFunction_measurable hs l γ z).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ⟨hm.norm.pow 2,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _),
    ← D.weightedMatrixKernel_eq_product hs l γ z]
  exact D.weightedMatrixKernel_lt_top hs b c hl γ z

def weightedMatrixKernelL2 {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    Lp (Matrix (Fin (K+1)) (Fin (K+1)) ℂ) 2
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) :=
  (D.weightedMatrixKernelFunction_memLp hs b c hl γ z).toLp _

lemma weightedMatrixKernelL2_sq_norm {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    ‖D.weightedMatrixKernelL2 hs b c hl γ z‖^2=
      (D.weightedMatrixKernel Ω l γ z).toReal := by
  let v := D.weightedMatrixKernelL2 hs b c hl γ z
  have hv : ENNReal.ofReal (‖v‖^2)=∫⁻ p,ENNReal.ofReal (‖v p‖^2)
      ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d) := by
    simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    rw [Lp.eNorm_def]
    simpa using
      (eLpNorm_nnreal_pow_eq_lintegral (p := (2:ℝ≥0)) (by norm_num)
        (Lp.aestronglyMeasurable v))
  have he : ENNReal.ofReal (‖v‖^2)=D.weightedMatrixKernel Ω l γ z := by
    rw [hv,D.weightedMatrixKernel_eq_product hs l γ z]
    apply lintegral_congr_ae
    filter_upwards [(D.weightedMatrixKernelFunction_memLp hs b c hl γ z).coeFn_toLp]
      with p hp
    change ENNReal.ofReal (‖(D.weightedMatrixKernelFunction_memLp hs b c hl γ z).toLp _ p‖^2)=_
    rw [hp]
  rw [← he,ENNReal.toReal_ofReal (sq_nonneg _)]

lemma weightedMatrixKernelL2_affine {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    D.weightedMatrixKernelL2 hs b c hl γ z=
      D.weightedMatrixKernelL2 hs b c hl 0 z+
        γ • (D.weightedMatrixKernelL2 hs b c hl 1 z-D.weightedMatrixKernelL2 hs b c hl 0 z) := by
  unfold weightedMatrixKernelL2
  rw [← MemLp.toLp_sub,← MemLp.toLp_const_smul,← MemLp.toLp_add]
  apply MemLp.toLp_congr
  exact Eventually.of_forall (congrFun (D.weightedMatrixKernelFunction_affine Ω l γ z))

lemma weightedMatrixKernelL2_gamma_continuous {l : ℝ} (hl : 0<l) (z : ℂ) :
    Continuous (fun γ => D.weightedMatrixKernelL2 hs b c hl γ z) := by
  have he : (fun γ => D.weightedMatrixKernelL2 hs b c hl γ z)=
      (fun γ => D.weightedMatrixKernelL2 hs b c hl 0 z+
        γ • (D.weightedMatrixKernelL2 hs b c hl 1 z-D.weightedMatrixKernelL2 hs b c hl 0 z)) :=
    funext (fun γ => D.weightedMatrixKernelL2_affine hs b c hl γ z)
  rw [he]
  exact continuous_const.add (continuous_id.smul continuous_const)

include hs b c in
theorem weightedMatrixKernel_toReal_gamma_continuous {l : ℝ} (hl : 0<l) (z : ℂ) :
    Continuous (fun γ => (D.weightedMatrixKernel Ω l γ z).toReal) := by
  have he : (fun γ => (D.weightedMatrixKernel Ω l γ z).toReal)=
      (fun γ => ‖D.weightedMatrixKernelL2 hs b c hl γ z‖^2) :=
    funext (fun γ => (D.weightedMatrixKernelL2_sq_norm hs b c hl γ z).symm)
  rw [he]
  exact (D.weightedMatrixKernelL2_gamma_continuous hs b c hl z).norm.pow 2

include hs b c in
theorem weightedMatrixKernel_circle_intervalIntegrable {l : ℝ} (hl : 0<l)
    (z γ₀ : ℂ) (r : ℝ) :
    IntervalIntegrable
      (fun θ => (D.weightedMatrixKernel Ω l (circleMap γ₀ r θ) z).toReal)
      volume 0 (2*Real.pi) :=
  ((D.weightedMatrixKernel_toReal_gamma_continuous hs b c hl z).comp
    (continuous_circleMap γ₀ r)).intervalIntegrable _ _

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Finite mask families on a primary matrix

The cutoff is multiplied by each mask. Both endpoint norms
are retained in the error kernel of summation before averaging.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real InnerProductSpace ENNReal Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

/-- Multiplication of the primary cutoff; profile, translations,
lift and projector are unchanged. Signed bounded masks are allowed. -/
def withMask (u : Ambient d → ℝ) (hu : Measurable u) (hb : ∀ ξ,|u ξ|≤1) :
    PrimaryProfileData d K m :=
  {D with
    b := fun ξ => D.b ξ*u ξ
    hb := D.hb.mul hu
    hb_bound := fun ξ => by
      rw [abs_mul]
      exact (mul_le_mul (D.hb_bound ξ) (hb ξ) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    support := fun ξ h => D.support ξ (mul_ne_zero_iff.mp h).1}

lemma withMask_weight (u : Ambient d → ℝ) (hu : Measurable u)
    (hb : ∀ ξ,|u ξ|≤1) (z : ℂ) (ξ : Ambient d) :
    (D.withMask u hu hb).weight z ξ=D.weight z ξ := rfl

lemma withMask_correctedMatrix (u : Ambient d → ℝ) (hu : Measurable u)
    (hb : ∀ ξ,|u ξ|≤1) (l : ℝ) (γ z : ℂ) (ξ : Ambient d) :
    (D.withMask u hu hb).correctedMatrix l γ z ξ=u ξ^2 • D.correctedMatrix l γ z ξ := by
  ext i j
  change ((D.b ξ*u ξ:ℝ):ℂ)^2*
      correctedProfile l (D.B ξ) γ (D.profile (primaryClip m z) ξ)*
        gradientLiftProjector D.R D.e ξ i j =
    ((u ξ^2:ℝ):ℂ)*((D.b ξ:ℂ)^2*
      correctedProfile l (D.B ξ) γ (D.profile (primaryClip m z) ξ)*
        gradientLiftProjector D.R D.e ξ i j)
  push_cast
  ring

/-- Two-endpoint mask error with the same full Fourier
normalization as `weightedMatrixKernel`. -/
def matrixMaskKernelError {ι : Type*} (s : Finset ι) (u : ι → Ambient d → ℝ)
    (Ω : Set (Ambient d)) (l : ℝ) (γ z : ℂ) : ℝ≥0∞ :=
  ∫⁻ p : Ambient d × Ambient d,ENNReal.ofReal
    ((D.weight z p.1+D.weight z p.2)^12*
      (‖D.correctedMatrix l γ z p.1‖*‖D.correctedMatrix l γ z p.2‖*
        (∑ i ∈ s,(u i p.1^2-u i p.2^2)^2))*
          ‖domainFourierIndicator Ω (p.1-p.2)‖^2)
    ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d)

set_option maxHeartbeats 1500000 in
/-- The source finite-family estimate, with the leading constant
independent of mask number and derivatives. Its remaining error is the
actual two-endpoint kernel, not an assumed midpoint estimate. -/
theorem withMask_weightedMatrixKernel_sum {ι : Type*} (s : Finset ι)
    (u : ι → Ambient d → ℝ) (hu : ∀ i,Measurable (u i))
    (hb : ∀ i ξ,|u i ξ|≤1) {L : ℝ} (hL : 0≤L)
    (hsum : ∀ ξ,(∑ i ∈ s,u i ξ^4)≤L)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (l : ℝ) (γ z : ℂ) :
    (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).weightedMatrixKernel Ω l γ z)≤
      ENNReal.ofReal (2*L)*D.weightedMatrixKernel Ω l γ z+
        2*D.matrixMaskKernelError s u Ω l γ z := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let μ := (angularFrequencyMeasure d).prod (angularFrequencyMeasure d)
  let W := fun p : Ambient d × Ambient d => (D.weight z p.1+D.weight z p.2)^12
  let I := fun p : Ambient d × Ambient d => ‖domainFourierIndicator Ω (p.1-p.2)‖^2
  let M := D.correctedMatrix l γ z
  let f := fun (i : ι) (p : Ambient d × Ambient d) =>
    ENNReal.ofReal (W p*‖u i p.2^2 • M p.2-u i p.1^2 • M p.1‖^2*I p)
  let g := fun p : Ambient d × Ambient d => ENNReal.ofReal (W p*‖M p.2-M p.1‖^2*I p)
  let h := fun p : Ambient d × Ambient d => ENNReal.ofReal
    (W p*(‖M p.1‖*‖M p.2‖*(∑ i ∈ s,(u i p.1^2-u i p.2^2)^2))*I p)
  have hW : Measurable W := (((D.measurable_weight z).comp measurable_fst).add
    ((D.measurable_weight z).comp measurable_snd)).pow_const 12
  have hI : Measurable I := ((domainFourierIndicator_continuous hs hf).measurable.comp
    (measurable_fst.sub measurable_snd)).norm.pow_const 2
  have hM : Measurable M := D.measurable_correctedMatrix l γ z
  have hfi (i : ι) : Measurable (f i) := by
    have hm := ((((hu i).comp measurable_snd).pow_const 2).smul
      (hM.comp measurable_snd)).sub
        ((((hu i).comp measurable_fst).pow_const 2).smul (hM.comp measurable_fst))
    exact ((hW.mul (hm.norm.pow_const 2)).mul hI).ennreal_ofReal
  have hg : Measurable g := by
    have hm := (hM.comp measurable_snd).sub (hM.comp measurable_fst)
    exact ((hW.mul (hm.norm.pow_const 2)).mul hI).ennreal_ofReal
  have heq : (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).weightedMatrixKernel Ω l γ z)=
      ∫⁻ p,∑ i ∈ s,f i p ∂μ := by
    rw [lintegral_finsetSum s (fun i _ => hfi i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [(D.withMask (u i) (hu i) (hb i)).weightedMatrixKernel_eq_product hs]
    apply lintegral_congr
    intro p
    rw [(D.withMask (u i) (hu i) (hb i)).weightedMatrixKernelFunction_norm_sq,
      withMask_weight,withMask_weight,withMask_correctedMatrix,withMask_correctedMatrix]
  have hpoint (p : Ambient d × Ambient d) :
      (∑ i ∈ s,f i p)≤ENNReal.ofReal (2*L)*g p+2*h p := by
    dsimp only [f,g,h]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    have hbase := finite_mask_matrix_difference s (fun i => u i p.2) (fun i => u i p.1)
      (M p.2) (M p.1) (hsum p.2) (hsum p.1)
    have hweighted := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbase (show 0≤W p by dsimp [W]; positivity))
        (show 0≤I p by dsimp [I]; positivity)
    have hswap : (∑ i ∈ s,(u i p.2^2-u i p.1^2)^2)=
        (∑ i ∈ s,(u i p.1^2-u i p.2^2)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hswap] at hweighted
    have hh : (∑ i ∈ s,W p*‖u i p.2^2 • M p.2-u i p.1^2 • M p.1‖^2*I p)≤
        (2*L)*(W p*‖M p.2-M p.1‖^2*I p)+
          2*(W p*(‖M p.1‖*‖M p.2‖*(∑ i ∈ s,(u i p.1^2-u i p.2^2)^2))*I p) := by
      convert hweighted using 1 <;> (try simp only [← Finset.sum_mul,← Finset.mul_sum]); ring
    have hen := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_add (by positivity [hL]) (by positivity)] at hen
    simp only [ENNReal.ofReal_mul (show 0≤2*L by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat] at hen ⊢
    exact hen
  rw [heq]
  have hcmp := lintegral_mono (μ := μ) hpoint
  have hg' : Measurable (fun p => ENNReal.ofReal (2*L)*g p) := measurable_const.mul hg
  rw [lintegral_add_left hg',
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠⊤)] at hcmp
  have hgeq : (∫⁻ p,g p ∂μ)=D.weightedMatrixKernel Ω l γ z := by
    rw [D.weightedMatrixKernel_eq_product hs]
    apply lintegral_congr
    intro p
    rw [D.weightedMatrixKernelFunction_norm_sq]
  rw [hgeq] at hcmp
  exact hcmp

end PrimaryProfileData
end HighDimPolya

end
end
