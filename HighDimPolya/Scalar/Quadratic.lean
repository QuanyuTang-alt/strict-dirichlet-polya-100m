/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.LinearTrace
public import HighDimPolya.Scalar.Compensation
public import HighDimPolya.Scalar.Differentiation
import Mathlib.Tactic

/-! # Quadratic symbols and weighted commutators -/

/-! ## Quadratic scalar symbols

For each fixed dimension Gaussian majorants give boundedness and L²
membership of the |ξ+r|²g and b multipliers in the D/K₂ identity.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def scalarRadiusProfile {d : ℕ} (E t : ℝ) (r x : Ambient d) : ℝ :=
  ‖x+r‖^2*profile (t-(‖x+r‖^2-E))

def scalarRadiusSlope {d : ℕ} (E t : ℝ) (r x : Ambient d) : ℝ :=
  ‖x+r‖^2*profileSlope (t-(‖x+r‖^2-E))

lemma radius_gaussian_bound {d : ℕ} (x : Ambient d) (a c : ℝ)
    (ha : 0≤a) (hb : a≤Real.exp (4*(c-‖x‖^2))) :
    |‖x‖^2*a| ≤ Real.exp (4*c)*Real.exp (-3*‖x‖^2) := by
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg ha]
  apply (mul_le_mul (norm_sq_le_exp_norm_sq x) hb ha (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

lemma scalarRadiusProfile_memLp {d : ℕ} (E t : ℝ) (r : Ambient d) :
    MemLp (fun x => (scalarRadiusProfile E t r x:ℂ)) 2 (angularFrequencyMeasure d) ∧
    MemLp (fun x => (scalarRadiusProfile E t r x:ℂ)) ⊤ (angularFrequencyMeasure d) := by
  apply gaussianBound_memLp_two_top _
    ((by fun_prop : Continuous (fun x : Ambient d => ‖x+r‖^2)).mul
      (continuous_profile.comp (by fun_prop))) r (t+E)
  intro x
  apply radius_gaussian_bound (x+r) _ (t+E) (profile_pos _).le
  convert profile_le_exp (t-(‖x+r‖^2-E)) using 1; congr 1; ring

lemma scalarRadiusSlope_memLp {d : ℕ} (E t : ℝ) (r : Ambient d) :
    MemLp (fun x => (scalarRadiusSlope E t r x:ℂ)) 2 (angularFrequencyMeasure d) ∧
    MemLp (fun x => (scalarRadiusSlope E t r x:ℂ)) ⊤ (angularFrequencyMeasure d) := by
  apply gaussianBound_memLp_two_top _
    ((by fun_prop : Continuous (fun x : Ambient d => ‖x+r‖^2)).mul
      (continuous_profileSlope.comp (by fun_prop))) r (t+E)
  intro x
  apply radius_gaussian_bound (x+r) _ (t+E) (profileSlope_pos _).le
  convert profileSlope_le_exp (t-(‖x+r‖^2-E)) using 1; congr 1; ring

lemma scalarSlope_memLp {d : ℕ} (E t : ℝ) (r : Ambient d) :
    MemLp (fun x : Ambient d => (profileSlope (t-(‖x+r‖^2-E)):ℂ))
      2 (angularFrequencyMeasure d) ∧
    MemLp (fun x : Ambient d => (profileSlope (t-(‖x+r‖^2-E)):ℂ))
      ⊤ (angularFrequencyMeasure d) := by
  apply gaussianBound_memLp_two_top _ (continuous_profileSlope.comp (by fun_prop)) r (t+E)
  intro x
  change |profileSlope (t-(‖x+r‖^2-E))| ≤
    Real.exp (4*(t+E))*Real.exp (-3*‖x+r‖^2)
  rw [abs_of_pos (profileSlope_pos _)]
  apply (profileSlope_le_exp _).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [sq_nonneg ‖x+r‖]

def scalarRadiusProfileTop {d : ℕ} (E t : ℝ) (r : Ambient d) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) := (scalarRadiusProfile_memLp E t r).2.toLp _

def scalarRadiusSlopeTop {d : ℕ} (E t : ℝ) (r : Ambient d) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) := (scalarRadiusSlope_memLp E t r).2.toLp _

def scalarSlopeTop {d : ℕ} (E t : ℝ) (r : Ambient d) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) := (scalarSlope_memLp E t r).2.toLp _

lemma scalarRadiusProfileTop_coeFn {d : ℕ} (E t : ℝ) (r : Ambient d) :
    (scalarRadiusProfileTop E t r : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun x => (scalarRadiusProfile E t r x:ℂ) := MemLp.coeFn_toLp _

lemma scalarRadiusSlopeTop_coeFn {d : ℕ} (E t : ℝ) (r : Ambient d) :
    (scalarRadiusSlopeTop E t r : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun x => (scalarRadiusSlope E t r x:ℂ) := MemLp.coeFn_toLp _

lemma scalarSlopeTop_coeFn {d : ℕ} (E t : ℝ) (r : Ambient d) :
    (scalarSlopeTop E t r : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun x => (profileSlope (t-(‖x+r‖^2-E)):ℂ) := MemLp.coeFn_toLp _

lemma scalarRadiusProfile_projection_HS {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t : ℝ) (r : Ambient d) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (boundedMultiplier _ (scalarRadiusProfileTop E t r)*
      domainFourierProjection hs) b < ⊤ :=
  boundedL2_projection_energy_lt_top hs ((scalarRadiusProfile_memLp E t r).1.toLp _) _
    ((MemLp.coeFn_toLp _).trans (scalarRadiusProfileTop_coeFn E t r).symm) b

lemma scalarSlope_projection_HS {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t : ℝ) (r : Ambient d) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (boundedMultiplier _ (scalarSlopeTop E t r)*
      domainFourierProjection hs) b < ⊤ :=
  boundedL2_projection_energy_lt_top hs ((scalarSlope_memLp E t r).1.toLp _) _
    ((MemLp.coeFn_toLp _).trans (scalarSlopeTop_coeFn E t r).symm) b

end HighDimPolya

end
end

/-! ## The scalar D/K₂ operator and its Fourier kernel

K₂ is a finite combination of actual multiplier-projection products.
Its row is square integrable and acts on every full-frequency L² input.
The midpoint uniform bound and weighted trace comparison are separate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Set
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def l2MultiplierSandwichRow {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (a : Lp ℂ 2 (angularFrequencyMeasure d)) (B : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (ξ : Ambient d) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  adjoint (boundedMultiplier _ B) (weightedFourierProjectionRow hs a ξ)

lemma l2MultiplierSandwichRow_memLp {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (a : Lp ℂ 2 (angularFrequencyMeasure d)) (B : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    MemLp (l2MultiplierSandwichRow hs a B) 2 (angularFrequencyMeasure d) := by
  have hk := weightedFourierProjectionRow_memLp hs a
  apply (hk.norm.const_mul ‖adjoint (boundedMultiplier _ B)‖).mono'
    ((adjoint (boundedMultiplier _ B)).continuous.comp_aestronglyMeasurable hk.aestronglyMeasurable)
  exact Eventually.of_forall fun ξ => (adjoint (boundedMultiplier _ B)).le_opNorm _

lemma l2MultiplierSandwich_row_coeFn {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (a : Lp ℂ 2 (angularFrequencyMeasure d)) (B : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (u : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ((weightedFourierProjection hs a*boundedMultiplier _ B) u : Ambient d → ℂ)
      =ᵐ[angularFrequencyMeasure d] fun ξ => ⟪l2MultiplierSandwichRow hs a B ξ,u⟫_ℂ := by
  exact (weightedFourierProjection_row_coeFn hs a (boundedMultiplier _ B u)).mono
    (fun ξ hξ => hξ.trans (adjoint_inner_left _ _ _).symm)

lemma l2MultiplierSandwichRow_coeFn {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (a : Lp ℂ 2 (angularFrequencyMeasure d)) (B : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (ξ : Ambient d) :
    (l2MultiplierSandwichRow hs a B ξ : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun η => conj (a ξ*B η*domainFourierIndicator Ω (ξ-η)) := by
  rw [l2MultiplierSandwichRow,boundedMultiplier_adjoint]
  filter_upwards [boundedMultiplier_coeFn _ (star B) (weightedFourierProjectionRow hs a ξ),
    Lp.coeFn_star B,weightedFourierProjectionRow_coeFn hs a ξ] with η hm hB ha
  change boundedMultiplier _ (star B) (weightedFourierProjectionRow hs a ξ) η=_
  rw [hm,hB,ha]
  change conj (B η)*conj (a ξ*domainFourierIndicator Ω (ξ-η))=_
  simp only [map_mul]
  ring

def scalarRadiusProfileTwo {d : ℕ} (E t : ℝ) (r : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) := (scalarRadiusProfile_memLp E t r).1.toLp _

lemma scalarRadiusProfileTwo_coeFn {d : ℕ} (E t : ℝ) (r : Ambient d) :
    (scalarRadiusProfileTwo E t r : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun x => (scalarRadiusProfile E t r x:ℂ) := MemLp.coeFn_toLp _

def scalarK2Operator {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t : ℝ) (r : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  weightedFourierProjection hs (scalarRadiusProfileTwo E t r)*
    boundedMultiplier _ (scalarSlopeTop E t r)+
  weightedFourierProjection hs (scalarProfileTwo E t r)*
    boundedMultiplier _ (scalarRadiusSlopeTop E t r)-
  (2:ℝ) • ∑ j : Fin d,weightedFourierProjection hs (scalarCoordinateProfileTwo E t r j)*
    boundedMultiplier _ (scalarCoordinateSlopeTop E t r j)

def scalarK2Row {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t : ℝ) (r ξ : Ambient d) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  l2MultiplierSandwichRow hs (scalarRadiusProfileTwo E t r) (scalarSlopeTop E t r) ξ+
  l2MultiplierSandwichRow hs (scalarProfileTwo E t r) (scalarRadiusSlopeTop E t r) ξ-
  (2:ℝ) • ∑ j : Fin d,l2MultiplierSandwichRow hs (scalarCoordinateProfileTwo E t r j)
    (scalarCoordinateSlopeTop E t r j) ξ

lemma scalarK2Row_memLp {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t : ℝ) (r : Ambient d) :
    MemLp (scalarK2Row hs E t r) 2 (angularFrequencyMeasure d) :=
  ((l2MultiplierSandwichRow_memLp hs _ _).add (l2MultiplierSandwichRow_memLp hs _ _)).sub
    ((memLp_finsetSum _ (fun _j _ => l2MultiplierSandwichRow_memLp hs _ _)).const_smul (2:ℝ))

lemma scalarK2Operator_row_coeFn {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t : ℝ) (r : Ambient d) (u : Lp ℂ 2 (angularFrequencyMeasure d)) :
    (scalarK2Operator hs E t r u : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => ⟪scalarK2Row hs E t r ξ,u⟫_ℂ := by
  let A := weightedFourierProjection hs (scalarRadiusProfileTwo E t r)*
    boundedMultiplier _ (scalarSlopeTop E t r)
  let B := weightedFourierProjection hs (scalarProfileTwo E t r)*
    boundedMultiplier _ (scalarRadiusSlopeTop E t r)
  let C := fun j : Fin d => weightedFourierProjection hs (scalarCoordinateProfileTwo E t r j)*
    boundedMultiplier _ (scalarCoordinateSlopeTop E t r j)
  have hC : ∀ᵐ ξ ∂angularFrequencyMeasure d,∀ j : Fin d,
      C j u ξ=⟪l2MultiplierSandwichRow hs (scalarCoordinateProfileTwo E t r j)
        (scalarCoordinateSlopeTop E t r j) ξ,u⟫_ℂ :=
    ae_all_iff.mpr (fun j => l2MultiplierSandwich_row_coeFn hs _ _ u)
  filter_upwards [Lp.coeFn_sub ((A+B) u) (((2:ℝ) • ∑ j : Fin d,C j) u),
    Lp.coeFn_add (A u) (B u),Lp.coeFn_smul (2:ℝ) ((∑ j : Fin d,C j) u),
    Lp.coeFn_finsetSum Finset.univ (fun j : Fin d => C j u),
    l2MultiplierSandwich_row_coeFn hs (scalarRadiusProfileTwo E t r) (scalarSlopeTop E t r) u,
    l2MultiplierSandwich_row_coeFn hs (scalarProfileTwo E t r) (scalarRadiusSlopeTop E t r) u,hC]
      with ξ hsub hadd hsm hsum hA hB hC
  change ((A+B) u-((2:ℝ) • ∑ j : Fin d,C j) u) ξ=_
  rw [hsub,Pi.sub_apply]
  change (A u+B u) ξ-((2:ℝ) • (∑ j : Fin d,C j) u) ξ=_
  rw [hadd,Pi.add_apply,hsm,Pi.smul_apply]
  simp only [sum_apply] at hsum ⊢
  rw [hsum,hA,hB]
  simp only [scalarK2Row,inner_sub_left,inner_add_left]
  congr 1
  simp only [Finset.sum_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_eq_mul]
  change (2:ℂ)*(∑ j : Fin d,C j u ξ)=
    ⟪(2:ℂ) • ∑ j : Fin d,l2MultiplierSandwichRow hs (scalarCoordinateProfileTwo E t r j)
      (scalarCoordinateSlopeTop E t r j) ξ,u⟫_ℂ
  rw [inner_smul_left]
  norm_num only [map_ofNat]
  rw [sum_inner]
  congr 1
  exact Finset.sum_congr rfl fun j _ => hC j

lemma scalarK2Operator_eq_kernel {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t : ℝ) (r : Ambient d) :
    scalarK2Operator hs E t r=l2KernelEvaluation (angularFrequencyMeasure d)
      (scalarK2Row hs E t r) (scalarK2Row_memLp hs E t r) := by
  apply ContinuousLinearMap.ext
  intro u
  exact Lp.ext ((scalarK2Operator_row_coeFn hs E t r u).trans
    (l2KernelEvaluation_coeFn _ _ _ u).symm)

theorem scalarK2Operator_HS {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t : ℝ) (r : Ambient d) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (scalarK2Operator hs E t r) b<⊤ := by
  rw [scalarK2Operator_eq_kernel]
  exact l2KernelEvaluation_hilbertSchmidtEnergy_lt_top _ _ _ b

lemma coordinate_distance_square {d : ℕ} (x y r : Ambient d) :
    ‖x+r‖^2+‖y+r‖^2-2*(∑ j : Fin d,(x+r) j*(y+r) j)=‖x-y‖^2 := by
  rw [show x-y=(x+r)-(y+r) by abel]
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [PiLp.sub_apply]
  ring

set_option maxHeartbeats 800000 in
/-- The exact literal manuscript kernel, with the same angular measure.
The formula holds for almost every outer point and almost every inner point. -/
theorem scalarK2Row_literal {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t : ℝ) (r : Ambient d) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d,
    (scalarK2Row hs E t r ξ : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun η => conj ((‖ξ-η‖^2:ℂ)*
        (profile (t-(‖ξ+r‖^2-E)):ℂ)*
        (profileSlope (t-(‖η+r‖^2-E)):ℂ)*domainFourierIndicator Ω (ξ-η)) := by
  have hX : ∀ᵐ ξ ∂angularFrequencyMeasure d,∀ j : Fin d,
      scalarCoordinateProfileTwo E t r j ξ=(scalarCoordinateProfile E t r j ξ:ℂ) :=
    ae_all_iff.mpr (fun j => scalarCoordinateProfileTwo_coeFn E t r j)
  filter_upwards [scalarRadiusProfileTwo_coeFn E t r,scalarProfileTwo_coeFn E t r,hX]
    with ξ hRG hG hX
  let a := l2MultiplierSandwichRow hs (scalarRadiusProfileTwo E t r) (scalarSlopeTop E t r) ξ
  let b := l2MultiplierSandwichRow hs (scalarProfileTwo E t r) (scalarRadiusSlopeTop E t r) ξ
  let c := fun j : Fin d => l2MultiplierSandwichRow hs (scalarCoordinateProfileTwo E t r j)
    (scalarCoordinateSlopeTop E t r j) ξ
  have hc : ∀ᵐ η ∂angularFrequencyMeasure d,∀ j : Fin d,
      c j η=conj (scalarCoordinateProfileTwo E t r j ξ*
        scalarCoordinateSlopeTop E t r j η*domainFourierIndicator Ω (ξ-η)) :=
    ae_all_iff.mpr (fun j => l2MultiplierSandwichRow_coeFn hs _ _ ξ)
  have hY : ∀ᵐ η ∂angularFrequencyMeasure d,∀ j : Fin d,
      scalarCoordinateSlopeTop E t r j η=(scalarCoordinateSlope E t r j η:ℂ) :=
    ae_all_iff.mpr (fun j => scalarCoordinateSlopeTop_coeFn E t r j)
  filter_upwards [Lp.coeFn_sub (a+b) ((2:ℝ) • ∑ j : Fin d,c j),
    Lp.coeFn_add a b,Lp.coeFn_smul (2:ℝ) (∑ j : Fin d,c j),
    Lp.coeFn_finsetSum Finset.univ c,l2MultiplierSandwichRow_coeFn hs
      (scalarRadiusProfileTwo E t r) (scalarSlopeTop E t r) ξ,
    l2MultiplierSandwichRow_coeFn hs (scalarProfileTwo E t r) (scalarRadiusSlopeTop E t r) ξ,
    hc,scalarSlopeTop_coeFn E t r,scalarRadiusSlopeTop_coeFn E t r,hY]
      with η hsub hadd hsm hsum ha hb hc hB hRB hY
  change (a+b-(2:ℝ) • ∑ j : Fin d,c j) η=_
  rw [hsub,Pi.sub_apply,hadd,Pi.add_apply,hsm,Pi.smul_apply,hsum]
  simp only [Finset.sum_apply]
  rw [ha,hb,hRG,hG,hB,hRB]
  simp_rw [hc,hX,hY]
  simp only [scalarRadiusProfile,scalarRadiusSlope,scalarCoordinateProfile,
    scalarCoordinateSlope,Complex.ofReal_mul,Complex.real_smul]
  apply (star_injective : Function.Injective (star : ℂ → ℂ))
  change conj _=conj _
  simp only [map_add,map_sub,map_mul,map_sum,Complex.conj_conj,Complex.conj_ofReal,
    ← Complex.ofReal_pow]
  have he := congrArg Complex.ofReal (coordinate_distance_square ξ η r)
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.ofReal_ofNat] at he
  rw [← he]
  have hsum :
      (∑ j : Fin d,((ξ+r) j:ℂ)*(profile (t-(‖ξ+r‖^2-E)):ℂ)*
        (((η+r) j:ℂ)*(profileSlope (t-(‖η+r‖^2-E)):ℂ))*domainFourierIndicator Ω (ξ-η))=
      (∑ j : Fin d,((ξ+r) j:ℂ)*((η+r) j:ℂ))*
        (profile (t-(‖ξ+r‖^2-E)):ℂ)*(profileSlope (t-(‖η+r‖^2-E)):ℂ)*
          domainFourierIndicator Ω (ξ-η) := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  norm_num only [Complex.ofReal_ofNat]
  ring

set_option maxHeartbeats 800000 in
theorem scalarK2Operator_eq_bounded {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r 0)
    let B := boundedMultiplier (angularFrequencyMeasure d) (scalarSlopeTop E t r)
    let RG := boundedMultiplier (angularFrequencyMeasure d) (scalarRadiusProfileTop E t r)
    let RB := boundedMultiplier (angularFrequencyMeasure d) (scalarRadiusSlopeTop E t r)
    let X := fun j => boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateProfileTop E t r j)
    let Y := fun j => boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSlopeTop E t r j)
    scalarK2Operator hs E t r=RG*P*B+G*P*RB-(2:ℝ) • ∑ j : Fin d,X j*P*Y j := by
  dsimp only
  have hRG : (scalarRadiusProfileTwo E t r : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      scalarRadiusProfileTop E t r :=
    (scalarRadiusProfileTwo_coeFn E t r).trans (scalarRadiusProfileTop_coeFn E t r).symm
  have hG : (scalarProfileTwo E t r : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      liftedInterpolationSymbolTop E t R e r 0 := by
    filter_upwards [scalarProfileTwo_coeFn E t r,liftedInterpolationSymbolTop_coeFn E t R e r 0]
      with x hx hy
    rw [hx,hy,liftedInterpolationSymbol_zero]
  have hX (j : Fin d) : (scalarCoordinateProfileTwo E t r j : Ambient d → ℂ)
      =ᵐ[angularFrequencyMeasure d] scalarCoordinateProfileTop E t r j :=
    (scalarCoordinateProfileTwo_coeFn E t r j).trans (scalarCoordinateProfileTop_coeFn E t r j).symm
  unfold scalarK2Operator
  rw [weightedFourierProjection_eq_bounded hs _ _ hRG,
    weightedFourierProjection_eq_bounded hs _ _ hG]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [weightedFourierProjection_eq_bounded hs _ _ (hX j)]
  rfl

set_option maxHeartbeats 800000 in
/-- Exact decomposition of D before taking traces or replacing the
compressed operators by free multipliers. -/
theorem actualScalar_D_K2_identity {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r 0)*P
    let B := P*boundedMultiplier (angularFrequencyMeasure d) (scalarSlopeTop E t r)*P
    let RG := P*boundedMultiplier (angularFrequencyMeasure d) (scalarRadiusProfileTop E t r)*P
    let RB := P*boundedMultiplier (angularFrequencyMeasure d) (scalarRadiusSlopeTop E t r)*P
    let X := fun j => P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateProfileTop E t r j)*P
    let Y := fun j => P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSlopeTop E t r j)*P
    (∑ j : Fin d,X j*Y j)-E • (M*B)=
      (1/2:ℝ) • ((RG-E • M)*B+M*(RB-E • B)-P*scalarK2Operator hs E t r*P) := by
  dsimp only
  rw [scalarK2Operator_eq_bounded hs E t R e r]
  let P := domainFourierProjection hs
  let G := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r 0)
  let B := boundedMultiplier (angularFrequencyMeasure d) (scalarSlopeTop E t r)
  let RG := boundedMultiplier (angularFrequencyMeasure d) (scalarRadiusProfileTop E t r)
  let RB := boundedMultiplier (angularFrequencyMeasure d) (scalarRadiusSlopeTop E t r)
  let X := fun j => boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateProfileTop E t r j)
  let Y := fun j => boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSlopeTop E t r j)
  have hPP : P*P=P := domainFourierProjection_idempotent hs
  have hsum :
      P*(∑ j : Fin d,boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateProfileTop E t r j)*
        P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSlopeTop E t r j))*P=
      ∑ j : Fin d,(P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateProfileTop E t r j)*P)*
        (P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSlopeTop E t r j)*P) := by
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_assoc,← mul_assoc P P,hPP]
  change (∑ j : Fin d,(P*X j*P)*(P*Y j*P))-E • ((P*G*P)*(P*B*P))=
    (1/2:ℝ) • (((P*RG*P)-E • (P*G*P))*(P*B*P)+(P*G*P)*((P*RB*P)-E • (P*B*P))-
      P*(RG*P*B+G*P*RB-(2:ℝ) • ∑ j : Fin d,X j*P*Y j)*P)
  have hsmul (A C : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      (a : ℝ) : (a • A)*C=a • (A*C) := smul_comp a A C
  have hmulsmul (A C : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      (a : ℝ) : A*(a • C)=a • (A*C) := comp_smul A a C
  simp only [mul_sub,sub_mul,mul_add,add_mul,hsmul,hmulsmul]
  rw [hsum]
  simp only [mul_assoc,← mul_assoc P P,hPP]
  module

end HighDimPolya

end
end

/-! ## Fourier commutators for s b and s g

The L-infinity representatives are the radius-weighted multipliers
minus E times the corresponding literal unweighted multiplier.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def scalarRadialWeightTop {d K : ℕ} (k : Bool) (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  if k then scalarRadiusProfileTop E t r-E • liftedInterpolationSymbolTop E t R e r 0
  else scalarRadiusSlopeTop E t r-E • scalarSlopeTop E t r

lemma scalarRadialWeightTop_coeFn {d K : ℕ} (k : Bool) (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    (scalarRadialWeightTop k E t R e r : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun x => (scalarRadialWeight k t (‖x+r‖^2-E):ℂ) := by
  cases k
  · filter_upwards [Lp.coeFn_sub (scalarRadiusSlopeTop E t r) (E • scalarSlopeTop E t r),
      Lp.coeFn_smul E (scalarSlopeTop E t r),scalarRadiusSlopeTop_coeFn E t r,
      scalarSlopeTop_coeFn E t r] with x hx hsm hR hB
    change (scalarRadiusSlopeTop E t r-E • scalarSlopeTop E t r) x=_
    rw [hx]
    simp only [Pi.sub_apply]
    rw [hsm]
    simp only [Pi.smul_apply]
    rw [hR,hB]
    change (scalarRadiusSlope E t r x:ℂ)-(E:ℂ)*
      (profileSlope (t-(‖x+r‖^2-E)):ℂ)=_
    simp only [scalarRadialWeight,scalarRadiusSlope]
    push_cast
    ring
  · filter_upwards [Lp.coeFn_sub (scalarRadiusProfileTop E t r)
      (E • liftedInterpolationSymbolTop E t R e r 0),
      Lp.coeFn_smul E (liftedInterpolationSymbolTop E t R e r 0),
      scalarRadiusProfileTop_coeFn E t r,liftedInterpolationSymbolTop_coeFn E t R e r 0]
      with x hx hsm hR hG
    change (scalarRadiusProfileTop E t r-E • liftedInterpolationSymbolTop E t R e r 0) x=_
    rw [hx]
    simp only [Pi.sub_apply]
    rw [hsm]
    simp only [Pi.smul_apply]
    rw [hR,hG,liftedInterpolationSymbol_zero]
    change (scalarRadiusProfile E t r x:ℂ)-(E:ℂ)*
      (profile (t-(‖x+r‖^2-E)):ℂ)=_
    simp only [scalarRadialWeight,scalarRadiusProfile,ite_true]
    push_cast
    ring

lemma scalarRadialWeightMultiplier_literal {d K : ℕ} (k : Bool) (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    boundedMultiplier (angularFrequencyMeasure d) (scalarRadialWeightTop k E t R e r)=
      if k then boundedMultiplier _ (scalarRadiusProfileTop E t r)-
        E • boundedMultiplier _ (liftedInterpolationSymbolTop E t R e r 0)
      else boundedMultiplier _ (scalarRadiusSlopeTop E t r)-
        E • boundedMultiplier _ (scalarSlopeTop E t r) := by
  cases k <;> dsimp [scalarRadialWeightTop]
  all_goals
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
  · filter_upwards [boundedMultiplier_coeFn _ (scalarRadialWeightTop false E t R e r) u,
      scalarRadialWeightTop_coeFn false E t R e r,
      Lp.coeFn_sub (boundedMultiplier _ (scalarRadiusSlopeTop E t r) u)
        (E • boundedMultiplier _ (scalarSlopeTop E t r) u),
      Lp.coeFn_smul E (boundedMultiplier _ (scalarSlopeTop E t r) u),
      boundedMultiplier_coeFn _ (scalarRadiusSlopeTop E t r) u,
      boundedMultiplier_coeFn _ (scalarSlopeTop E t r) u,
      scalarRadiusSlopeTop_coeFn E t r,scalarSlopeTop_coeFn E t r]
      with x hx hW hsub hsm hR hB hR₀ hB₀
    change boundedMultiplier _ (scalarRadialWeightTop false E t R e r) u x=
      ((boundedMultiplier _ (scalarRadiusSlopeTop E t r) u)-
        E • (boundedMultiplier _ (scalarSlopeTop E t r) u)) x
    rw [hx,hW,hsub]
    simp only [Pi.sub_apply]
    rw [hsm]
    simp only [Pi.smul_apply]
    rw [hR,hB,hR₀,hB₀]
    change (scalarRadialWeight false t (‖x+r‖^2-E):ℂ)*u x=
      (scalarRadiusSlope E t r x:ℂ)*u x-(E:ℂ)*
        ((profileSlope (t-(‖x+r‖^2-E)):ℂ)*u x)
    simp only [scalarRadialWeight,scalarRadiusSlope]
    push_cast
    ring
  · filter_upwards [boundedMultiplier_coeFn _ (scalarRadialWeightTop true E t R e r) u,
      scalarRadialWeightTop_coeFn true E t R e r,
      Lp.coeFn_sub (boundedMultiplier _ (scalarRadiusProfileTop E t r) u)
        (E • boundedMultiplier _ (liftedInterpolationSymbolTop E t R e r 0) u),
      Lp.coeFn_smul E (boundedMultiplier _ (liftedInterpolationSymbolTop E t R e r 0) u),
      boundedMultiplier_coeFn _ (scalarRadiusProfileTop E t r) u,
      boundedMultiplier_coeFn _ (liftedInterpolationSymbolTop E t R e r 0) u,
      scalarRadiusProfileTop_coeFn E t r,liftedInterpolationSymbolTop_coeFn E t R e r 0]
      with x hx hW hsub hsm hR hG hR₀ hG₀
    change boundedMultiplier _ (scalarRadialWeightTop true E t R e r) u x=
      ((boundedMultiplier _ (scalarRadiusProfileTop E t r) u)-
        E • (boundedMultiplier _ (liftedInterpolationSymbolTop E t R e r 0) u)) x
    rw [hx,hW,hsub]
    simp only [Pi.sub_apply]
    rw [hsm]
    simp only [Pi.smul_apply]
    rw [hR,hG,hR₀,hG₀,liftedInterpolationSymbol_zero]
    change (scalarRadialWeight true t (‖x+r‖^2-E):ℂ)*u x=
      (scalarRadiusProfile E t r x:ℂ)*u x-(E:ℂ)*
        ((profile (t-(‖x+r‖^2-E)):ℂ)*u x)
    simp only [scalarRadialWeight,scalarRadiusProfile,ite_true]
    push_cast
    ring

set_option maxHeartbeats 1200000 in
theorem scalarRadialWeight_commutator_uniform {d K : ℕ} (hd : 4≤d)
    (k : Bool) (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs
      (scalarRadialWeightTop k ((d:ℝ)/2) t R e r)) b≤
      ENNReal.ofReal (scalarRadialWeightConstant k t*
        (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2))) := by
  let p : ℝ := (d:ℝ)/2
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C := scalarRadialWeightConstant k t*radialWeylDensity d
  let L := fun v : Ambient d => 1-Real.exp (-‖v‖^2/4)
  have hdim : 0<d := by omega
  have hL0 (v : Ambient d) : 0≤L v := by
    have hh := Real.exp_le_one_iff.mpr (show -‖v‖^2/4≤0 by
      nlinarith only [sq_nonneg ‖v‖])
    dsimp [L]
    linarith only [hh]
  have hC : 0≤C := mul_nonneg (scalarRadialWeightConstant_nonneg k t)
    (radialWeylDensity_pos hdim).le
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    exact Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hL0 v)]
      dsimp [L]
      linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C*heatDeficit Ω p)=
      ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hdim hs hp hf]
    change ENNReal.ofReal (C*∫ v,L v ∂fourierIntensityMeasure Ω)=_
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Eventually.of_forall fun v => mul_nonneg hC (hL0 v))
  have ht (v : Ambient d) :
      (∫⁻ x,ENNReal.ofReal (‖scalarRadialWeightTop k p t R e r (x+v)-
        scalarRadialWeightTop k p t R e r x‖^2) ∂angularFrequencyMeasure d)≤
      ENNReal.ofReal (C*L v) := by
    have hi := scalarRadialWeight_translation_uniform hd k t r v
    have hshift := (measurePreserving_add_right (angularFrequencyMeasure d) v).quasiMeasurePreserving.ae
      (scalarRadialWeightTop_coeFn k p t R e r)
    have heq : (∫⁻ x,ENNReal.ofReal (‖scalarRadialWeightTop k p t R e r (x+v)-
        scalarRadialWeightTop k p t R e r x‖^2) ∂angularFrequencyMeasure d)=
        ENNReal.ofReal (∫ x,(scalarRadialWeight k t (‖x+v+r‖^2-p)-
          scalarRadialWeight k t (‖x+r‖^2-p))^2 ∂angularFrequencyMeasure d) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi.1 (Eventually.of_forall fun x => sq_nonneg _)]
      apply lintegral_congr_ae
      filter_upwards [hshift,scalarRadialWeightTop_coeFn k p t R e r] with x hx hx0
      rw [hx,hx0,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal hi.2
  have hm := mul_le_mul_right (lintegral_mono (μ := fourierIntensityMeasure Ω) ht) (volume Ω)
  rw [← hInt,← fourierMultiplierCommutator_energy_probability hs hp hf
    (scalarRadialWeightTop k p t R e r) b] at hm
  have hV : ENNReal.ofReal (realVolume Ω)=volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  rw [← hV,← ENNReal.ofReal_mul (show 0≤realVolume Ω from ENNReal.toReal_nonneg)] at hm
  convert hm using 1; congr 1; dsimp [C,p,weylTerm,radialWeylDensity]; ring

end HighDimPolya

end
end

/-! ## Product trace for the K₂ multiplier

The weight is an L² symbol. For a real weight, the adjoint of hP
is Ph. Applying this identity gives the adjoint form of the replacement
estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false

theorem scalarK2_multiplier_trace_rows {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t : ℝ) (r : Ambient d) (h : Lp ℂ 2 (angularFrequencyMeasure d))
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    Summable (fun i => ‖⟪b i,(adjoint (weightedFourierProjection hs h)*
      scalarK2Operator hs E t r) (b i)⟫_ℂ‖) ∧
    Integrable (fun ξ => ⟪scalarK2Row hs E t r ξ,weightedFourierProjectionRow hs h ξ⟫_ℂ)
      (angularFrequencyMeasure d) ∧
    (∑' i,⟪b i,(adjoint (weightedFourierProjection hs h)*scalarK2Operator hs E t r) (b i)⟫_ℂ)=
      ∫ ξ,⟪scalarK2Row hs E t r ξ,weightedFourierProjectionRow hs h ξ⟫_ℂ
        ∂angularFrequencyMeasure d := by
  have hk := scalarK2Row_memLp hs E t r
  have hh := weightedFourierProjectionRow_memLp hs h
  have hW : hilbertSchmidtEnergy (weightedFourierProjection hs h) b<⊤ := by
    rw [weightedFourierProjection_eq_kernel]
    exact l2KernelEvaluation_hilbertSchmidtEnergy_lt_top _ _ _ b
  have hK := scalarK2Operator_HS hs E t r b
  have hsum := (hs_summable_diagonal (weightedFourierProjection hs h)
    (scalarK2Operator hs E t r) b hW hK).norm
  have hd (i : ι) :
      ⟪b i,(adjoint (weightedFourierProjection hs h)*scalarK2Operator hs E t r) (b i)⟫_ℂ=
      ⟪weightedFourierProjection hs h (b i),scalarK2Operator hs E t r (b i)⟫_ℂ := by
    change ⟪b i,adjoint (weightedFourierProjection hs h) (scalarK2Operator hs E t r (b i))⟫_ℂ=_
    rw [adjoint_inner_right]
  refine ⟨?_,memLp_integrable_inner _ hk hh,?_⟩
  · simpa only [hd] using hsum
  · simp_rw [hd]
    change hsProductTrace (weightedFourierProjection hs h) (scalarK2Operator hs E t r) b=_
    rw [weightedFourierProjection_eq_kernel,scalarK2Operator_eq_kernel]
    exact l2KernelEvaluation_product_trace _ _ _ _ _ b

set_option maxHeartbeats 800000 in
/-- An exact literal Fourier formula for the convergent diagonal
trace. The weight is at xi because the comparison uses P h(g), the
adjoint replacement of h(g) P. No cyclic transpose is assumed. -/
theorem scalarK2_multiplier_trace_kernel {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t : ℝ) (r : Ambient d) (h : Lp ℂ 2 (angularFrequencyMeasure d))
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let F := fun ξ η => (‖ξ-η‖^2:ℝ) •
      ((profile (t-(‖ξ+r‖^2-E)):ℂ)*(profileSlope (t-(‖η+r‖^2-E)):ℂ)*
        conj (h ξ)*(‖domainFourierIndicator Ω (ξ-η)‖^2:ℝ))
    (∀ᵐ ξ ∂angularFrequencyMeasure d,Integrable (F ξ) (angularFrequencyMeasure d)) ∧
    Integrable (fun ξ => ∫ η,F ξ η ∂angularFrequencyMeasure d) (angularFrequencyMeasure d) ∧
    (∑' i,⟪b i,(adjoint (weightedFourierProjection hs h)*scalarK2Operator hs E t r) (b i)⟫_ℂ)=
      ∫ ξ,∫ η,F ξ η ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  dsimp only
  let k := scalarK2Row hs E t r
  let l := weightedFourierProjectionRow hs h
  let F := fun ξ η => (‖ξ-η‖^2:ℝ) •
    ((profile (t-(‖ξ+r‖^2-E)):ℂ)*(profileSlope (t-(‖η+r‖^2-E)):ℂ)*
      conj (h ξ)*(‖domainFourierIndicator Ω (ξ-η)‖^2:ℝ))
  have he : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      (fun η => ⟪k ξ η,l ξ η⟫_ℂ)=ᵐ[angularFrequencyMeasure d] F ξ := by
    filter_upwards [scalarK2Row_literal hs E t r] with ξ hξ
    filter_upwards [hξ,weightedFourierProjectionRow_coeFn hs h ξ] with η hk hl
    rw [hk,hl,RCLike.inner_apply',Complex.conj_conj]
    dsimp [F]
    have hx : domainFourierIndicator Ω (ξ-η)*conj (domainFourierIndicator Ω (ξ-η))=
        (‖domainFourierIndicator Ω (ξ-η)‖^2:ℝ) := by
      rw [Complex.mul_conj']
      push_cast
      ring
    simp only [map_mul]
    rw [show ((‖ξ-η‖^2:ℂ)*(profile (t-(‖ξ+r‖^2-E)):ℂ)*
      (profileSlope (t-(‖η+r‖^2-E)):ℂ)*domainFourierIndicator Ω (ξ-η))*
        (conj (h ξ)*conj (domainFourierIndicator Ω (ξ-η)))=
      (‖ξ-η‖^2:ℂ)*(profile (t-(‖ξ+r‖^2-E)):ℂ)*
        (profileSlope (t-(‖η+r‖^2-E)):ℂ)*conj (h ξ)*
          (domainFourierIndicator Ω (ξ-η)*conj (domainFourierIndicator Ω (ξ-η))) by ring,hx]
    push_cast
    ring
  have hFi : ∀ᵐ ξ ∂angularFrequencyMeasure d,Integrable (F ξ) (angularFrequencyMeasure d) :=
    he.mono fun ξ hξ => (L2.integrable_inner (k ξ) (l ξ)).congr hξ
  have hInt : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      ⟪k ξ,l ξ⟫_ℂ=∫ η,F ξ η ∂angularFrequencyMeasure d :=
    he.mono fun ξ hξ => by rw [L2.inner_def,integral_congr_ae hξ]
  have ht := scalarK2_multiplier_trace_rows hs E t r h b
  refine ⟨hFi,ht.2.1.congr hInt,?_⟩
  rw [ht.2.2]
  exact integral_congr_ae hInt

end HighDimPolya

end
end

/-! ## Uniform energy of the K₂

The K₂ operator is used throughout. Its squared energy is
controlled by the existing fourth-power midpoint correlation and the
exact displacement fourth moment, then by the heat deficit.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
theorem scalarK2_energy_kernel {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t : ℝ) (r : Ambient d) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (scalarK2Operator hs E t r) b=
      ∫⁻ ξ,∫⁻ η,ENNReal.ofReal (‖ξ-η‖^4*
        profile (t-(‖ξ+r‖^2-E))^2*profileSlope (t-(‖η+r‖^2-E))^2*
          ‖domainFourierIndicator Ω (ξ-η)‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  rw [hilbertSchmidtEnergy_eq_lintegral_kernel _ _ b _
    (scalarK2Row_memLp hs E t r).aestronglyMeasurable
    (scalarK2Operator_row_coeFn hs E t r)]
  apply lintegral_congr_ae
  filter_upwards [scalarK2Row_literal hs E t r] with ξ hξ
  rw [ofReal_sq_norm_L2]
  apply lintegral_congr_ae
  filter_upwards [hξ] with η hη
  rw [hη,Complex.norm_conj]
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs,abs_norm,← pow_mul]

set_option maxHeartbeats 800000 in
theorem scalarK2_energy_translation {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t : ℝ) (r : Ambient d) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (scalarK2Operator hs E t r) b=
      ∫⁻ v,ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)*
        (∫⁻ ξ,ENNReal.ofReal (‖v‖^4*
          profile (t-(‖ξ+r‖^2-E))^2*profileSlope (t-(‖ξ+v+r‖^2-E))^2)
          ∂angularFrequencyMeasure d) ∂angularFrequencyMeasure d := by
  rw [scalarK2_energy_kernel]
  have hf : volume Ω<⊤ := by simpa using measure_lt_top (volume.restrict Ω) univ
  have ht (ξ : Ambient d) :
      (∫⁻ η,ENNReal.ofReal (‖ξ-η‖^4*profile (t-(‖ξ+r‖^2-E))^2*
        profileSlope (t-(‖η+r‖^2-E))^2*‖domainFourierIndicator Ω (ξ-η)‖^2)
        ∂angularFrequencyMeasure d)=
      ∫⁻ v,ENNReal.ofReal (‖v‖^4*profile (t-(‖ξ+r‖^2-E))^2*
        profileSlope (t-(‖ξ+v+r‖^2-E))^2)*
          ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2) ∂angularFrequencyMeasure d := by
    rw [← lintegral_add_left_eq_self (μ := angularFrequencyMeasure d) _ ξ]
    apply lintegral_congr
    intro v
    rw [show ξ-(ξ+v) = -v by abel,norm_neg,domainFourierIndicator_norm_neg,
      ENNReal.ofReal_mul (by positivity)]
  simp_rw [ht]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro v
    rw [lintegral_mul_const',mul_comm]
    exact ENNReal.ofReal_ne_top
  · apply Measurable.aemeasurable
    exact ((((by fun_prop : Continuous (fun q : Ambient d×Ambient d => ‖q.2‖^4)).mul
      ((continuous_profile.comp (by fun_prop)).pow 2)).mul
        ((continuous_profileSlope.comp (by fun_prop)).pow 2)).measurable.ennreal_ofReal).mul
      (((domainFourierIndicator_continuous hs hf).norm.pow 2).measurable.comp
        measurable_snd |>.ennreal_ofReal)

theorem scalarK2_energy_probability {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    [IsFiniteMeasure (volume.restrict Ω)] (E t : ℝ) (r : Ambient d)
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (scalarK2Operator hs E t r) b=
      volume Ω*(∫⁻ v,∫⁻ ξ,ENNReal.ofReal (‖v‖^4*
        profile (t-(‖ξ+r‖^2-E))^2*profileSlope (t-(‖ξ+v+r‖^2-E))^2)
        ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω) := by
  rw [scalarK2_energy_translation]
  apply (lintegral_fourierIntensityMeasure hs hp hf _ _).symm
  have hm : Measurable (fun q : Ambient d×Ambient d =>
      ENNReal.ofReal (‖q.1‖^4*profile (t-(‖q.2+r‖^2-E))^2*
        profileSlope (t-(‖q.2+q.1+r‖^2-E))^2)) := by
    exact (((by fun_prop : Continuous (fun q : Ambient d×Ambient d => ‖q.1‖^4)).mul
      ((continuous_profile.comp (by fun_prop)).pow 2)).mul
        ((continuous_profileSlope.comp (by fun_prop)).pow 2)).measurable.ennreal_ofReal
  exact hm.lintegral_prod_right'

set_option maxHeartbeats 800000 in
lemma scalarK2_kernel_displacement_bound {d : ℕ} (hd : 4≤d)
    (t : ℝ) (r v : Ambient d) :
    (∫⁻ ξ,ENNReal.ofReal (‖v‖^4*profile (t-(‖ξ+r‖^2-(d:ℝ)/2))^2*
      profileSlope (t-(‖ξ+v+r‖^2-(d:ℝ)/2))^2) ∂angularFrequencyMeasure d) ≤
    ENNReal.ofReal (81920*scalarMidpointFourthConstant t*radialWeylDensity d*
      (1-Real.exp (-‖v‖^2/4))) := by
  have hu := actualScalar_midpoint_correlation_uniform hd t r v
  have hi := hu.1.const_mul (16*‖v‖^4)
  have hn := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun ξ => by positivity)
  have hpoint (ξ : Ambient d) :
      ENNReal.ofReal (‖v‖^4*profile (t-(‖ξ+r‖^2-(d:ℝ)/2))^2*
        profileSlope (t-(‖ξ+v+r‖^2-(d:ℝ)/2))^2) ≤
      ENNReal.ofReal (16*‖v‖^4*(profile (t-(‖ξ+r‖^2-(d:ℝ)/2))^2*
        profile (t-(‖ξ+v+r‖^2-(d:ℝ)/2))^2)) := by
    apply ENNReal.ofReal_le_ofReal
    have hb := pow_le_pow_left₀ (profileSlope_pos _).le
      (profileSlope_le_four_profile (t-(‖ξ+v+r‖^2-(d:ℝ)/2))) 2
    have h := mul_le_mul_of_nonneg_left hb
      (show 0≤‖v‖^4*profile (t-(‖ξ+r‖^2-(d:ℝ)/2))^2 by positivity)
    nlinarith only [h]
  apply (lintegral_mono (μ := angularFrequencyMeasure d) hpoint).trans
  rw [← hn,integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left hu.2 (by positivity : 0≤16*‖v‖^4)).trans
  have hg : (‖v‖^2)^2*Real.exp (-‖v‖^2/8) ≤
        5120*(1-Real.exp (-‖v‖^2/4)) :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg ‖v‖]))
        (sq_nonneg (‖v‖^2))).trans (square_gaussian_le_heatLoss (sq_nonneg ‖v‖))
  have h := mul_le_mul_of_nonneg_left hg
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤16)
        (scalarMidpointFourthConstant_nonneg t))
          (radialWeylDensity_pos (d := d) (by omega)).le)
  convert h using 1 <;> ring

set_option maxHeartbeats 800000 in
/-- Uniform actual K₂ energy for all finite positive measurable domains.
There is no restriction on the translation and no parity restriction. -/
theorem scalarK2_energy_uniform {d : ℕ} (hd : 4≤d)
    (t : ℝ) (r : Ambient d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    hilbertSchmidtEnergy (scalarK2Operator hs ((d:ℝ)/2) t r) b ≤
      ENNReal.ofReal (81920*scalarMidpointFourthConstant t*
        weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hdim : 0<d := by omega
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) :=
    fourierIntensityMeasure_isProbability hs hp hf
  rw [scalarK2_energy_probability hs hp hf]
  let C := 81920*scalarMidpointFourthConstant t*radialWeylDensity d
  let L := fun v : Ambient d => 1-Real.exp (-‖v‖^2/4)
  have hC : 0≤C := by
    exact mul_nonneg (mul_nonneg (by norm_num) (scalarMidpointFourthConstant_nonneg t))
      (radialWeylDensity_pos hdim).le
  have hL (v : Ambient d) : 0≤L v := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg ‖v‖]))
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by dsimp [L]; fun_prop) 1
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hL v)]
      dsimp [L]
      linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C*heatDeficit Ω ((d:ℝ)/2))=
      ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hdim hs hp hf]
    change ENNReal.ofReal (C*∫ v,L v ∂fourierIntensityMeasure Ω)=_
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Filter.Eventually.of_forall fun v => mul_nonneg hC (hL v))
  have hle := lintegral_mono (μ := fourierIntensityMeasure Ω)
    (fun v => scalarK2_kernel_displacement_bound hd t r v)
  change _ ≤ ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω at hle
  rw [← hInt] at hle
  apply (mul_le_mul_right hle (volume Ω)).trans_eq
  have hV : ENNReal.ofReal (realVolume Ω)=volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  rw [← hV,← ENNReal.ofReal_mul (show 0≤realVolume Ω from ENNReal.toReal_nonneg)]
  congr 1
  dsimp [C,weylTerm,radialWeylDensity]
  ring

end HighDimPolya

end
end

/-! ## The unsquared midpoint product

This uses the second-power envelope, not the fourth-power correlation.
It is the displacement estimate needed in the unsquared K₂ trace.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

lemma exponential_radial_profile_sq_le (s : ℝ) :
    Real.exp (if s≤0 then s/2 else s)*profile (-s)^2 ≤ profileRadialEnvelope s := by
  by_cases hs : s≤0
  · rw [ite_eq_left hs,profileRadialEnvelope,ite_eq_left hs]
    have hf := pow_le_pow_left₀ (profile_pos _).le
      (profile_le_exp_eighth (neg_nonneg.mpr hs)) 2
    apply (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans_eq
    rw [mul_pow,← Real.exp_natCast_mul]
    norm_num only [Nat.cast_ofNat,show (8:ℝ)^2=64 by norm_num]
    rw [← mul_assoc,mul_comm (Real.exp (s/2)) (64:ℝ),mul_assoc,← Real.exp_add]
    congr 1
    ring_nf
  · rw [ite_eq_right hs]
    exact exp_profile_sq_le s

lemma radialDensity_midpoint_sq_le {p : ℝ} (hp : 2≤p)
    {h : ℝ} (hh : 0≤h) (t s : ℝ) :
    radialDensity p s*profile (t-s-h)^2 ≤
      Real.exp (8*|t|)*Real.exp (-h/2)*profileRadialEnvelope (s+h) := by
  have hf : profile (t-s-h)^2 ≤ Real.exp (8*|t|)*profile (-(s+h))^2 := by
    have ht := pow_le_pow_left₀ (profile_pos _).le (profile_shift_abs_le (-(s+h)) t) 2
    rw [mul_pow,← Real.exp_natCast_mul] at ht
    norm_num only [Nat.cast_ofNat] at ht
    convert ht using 1 <;> congr 1 <;> ring_nf
  calc
    _ ≤ (Real.exp (-h/2)*Real.exp (if s+h≤0 then (s+h)/2 else s+h))*
        (Real.exp (8*|t|)*profile (-(s+h))^2) :=
      mul_le_mul (radialDensity_midpoint_shift_le hp hh s) hf (sq_nonneg _) (by positivity)
    _ = (Real.exp (8*|t|)*Real.exp (-h/2))*
        (Real.exp (if s+h≤0 then (s+h)/2 else s+h)*profile (-(s+h))^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exponential_radial_profile_sq_le (s+h))
      (by positivity)

def scalarMidpointSecondConstant (t : ℝ) : ℝ :=
  Real.exp (8*|t|)*∫ s,profileRadialEnvelope s

lemma scalarMidpointSecondConstant_nonneg (t : ℝ) :
    0 ≤ scalarMidpointSecondConstant t :=
  mul_nonneg (Real.exp_pos _).le (integral_nonneg profileRadialEnvelope_nonneg)

set_option maxHeartbeats 800000 in
theorem angular_shifted_profile_sq_uniform {d : ℕ} (hd : 4≤d)
    (t h : ℝ) (hh : 0≤h) :
    Integrable (fun x : Ambient d => profile (t-(‖x‖^2-(d:ℝ)/2)-h)^2)
      (angularFrequencyMeasure d) ∧
    (∫ x : Ambient d,profile (t-(‖x‖^2-(d:ℝ)/2)-h)^2
      ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*scalarMidpointSecondConstant t*Real.exp (-h/2) := by
  have hdim : 0<d := by omega
  have hp : (2:ℝ)≤(d:ℝ)/2 := by
    have h : (4:ℝ)≤d := by exact_mod_cast hd
    linarith
  let C := Real.exp (8*|t|)
  have hi : Integrable (fun x : Ambient d => profile (t-(‖x‖^2-(d:ℝ)/2)-h)^2)
      (angularFrequencyMeasure d) := by
    apply ((integrable_radialSymbol_sq d).const_mul C).mono'
      ((continuous_profile.comp (by fun_prop)).pow 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      change ‖profile (t-(‖x‖^2-(d:ℝ)/2)-h)^2‖ ≤ C*radialSymbol d x^2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hf := pow_le_pow_left₀ (profile_pos _).le
        ((strictMono_profile.monotone (show
          t-(‖x‖^2-(d:ℝ)/2)-h ≤ ((d:ℝ)/2-‖x‖^2)+t by linarith)).trans
          (profile_shift_abs_le ((d:ℝ)/2-‖x‖^2) t)) 2
      rw [mul_pow,← Real.exp_natCast_mul] at hf
      norm_num only [Nat.cast_ofNat] at hf
      simpa only [C,radialSymbol,show (2:ℝ)*(4*|t|)=8*|t| by ring] using hf
  refine ⟨hi,?_⟩
  have hmajor : Integrable (fun s : ℝ =>
      Real.exp (8*|t|)*Real.exp (-h/2)*profileRadialEnvelope (s+h)) :=
    (integrable_profileRadialEnvelope.comp_add_right h).const_mul _
  have hactual : Integrable (fun s : ℝ => radialDensity ((d:ℝ)/2) s*profile (t-s-h)^2) := by
    apply hmajor.mono' (by
      exact ((measurable_radialDensity _).mul
        ((continuous_profile.comp (by fun_prop)).pow 2).measurable).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (mul_nonneg (radialDensity_bounds hp s).1 (sq_nonneg _))]
      exact radialDensity_midpoint_sq_le hp hh t s
  have ht := integral_mono hactual hmajor (radialDensity_midpoint_sq_le hp hh t)
  rw [integral_const_mul,integral_add_right_eq_self] at ht
  rw [angular_integral_radialDensity hdim (fun s => profile (t-s-h)^2)]
  apply (mul_le_mul_of_nonneg_left ht (radialWeylDensity_pos hdim).le).trans_eq
  dsimp [scalarMidpointSecondConstant]
  ring

set_option maxHeartbeats 800000 in
theorem actualScalar_midpoint_product_uniform {d : ℕ} (hd : 4≤d)
    (t : ℝ) (r v : Ambient d) :
    Integrable (fun x : Ambient d => profile (t-(‖x+r‖^2-(d:ℝ)/2))*
      profile (t-(‖x+v+r‖^2-(d:ℝ)/2))) (angularFrequencyMeasure d) ∧
    (∫ x : Ambient d,profile (t-(‖x+r‖^2-(d:ℝ)/2))*
      profile (t-(‖x+v+r‖^2-(d:ℝ)/2)) ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*scalarMidpointSecondConstant t*Real.exp (-‖v‖^2/8) := by
  let F := fun x : Ambient d => profile (t-(‖x+r‖^2-(d:ℝ)/2))*
    profile (t-(‖x+v+r‖^2-(d:ℝ)/2))
  let H := fun x : Ambient d =>
    profile (t-(‖x+(r+(1/2:ℝ) • v)‖^2-(d:ℝ)/2)-‖v‖^2/4)^2
  have hu := angular_shifted_profile_sq_uniform hd t (‖v‖^2/4) (by positivity)
  have hiH : Integrable H (angularFrequencyMeasure d) := hu.1.comp_add_right (r+(1/2:ℝ) • v)
  have hb (x : Ambient d) : F x ≤ H x := by
    have h := radial_profile_correlation_le ((d:ℝ)/2+t) (x+r) v
    have he1 : t-(‖x+r‖^2-(d:ℝ)/2)=(d:ℝ)/2+t-‖x+r‖^2 := by ring
    have he2 : t-(‖x+v+r‖^2-(d:ℝ)/2)=(d:ℝ)/2+t-‖x+r+v‖^2 := by
      rw [add_right_comm x v r]; ring
    have he3 : t-(‖x+(r+(1/2:ℝ) • v)‖^2-(d:ℝ)/2)-‖v‖^2/4=
        (d:ℝ)/2+t-‖x+r+(1/2:ℝ) • v‖^2-‖v‖^2/4 := by
      rw [show x+(r+(1/2:ℝ) • v)=x+r+(1/2:ℝ) • v by abel]; ring
    dsimp only [F,H]
    rw [he1,he2,he3]
    exact h
  have hiF : Integrable F (angularFrequencyMeasure d) := by
    apply hiH.mono' (((continuous_profile.comp (by fun_prop)).mul
      (continuous_profile.comp (by fun_prop))).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x => by
      change ‖profile (t-(‖x+r‖^2-(d:ℝ)/2))*profile (t-(‖x+v+r‖^2-(d:ℝ)/2))‖ ≤ H x
      rw [Real.norm_of_nonneg (mul_nonneg (profile_pos _).le (profile_pos _).le)]
      exact hb x
  refine ⟨hiF,(integral_mono hiF hiH hb).trans ?_⟩
  change (∫ x : Ambient d,(fun y : Ambient d =>
    profile (t-(‖y‖^2-(d:ℝ)/2)-‖v‖^2/4)^2) (x+(r+(1/2:ℝ) • v))
      ∂angularFrequencyMeasure d) ≤ _
  rw [integral_add_right_eq_self
    (fun y : Ambient d => profile (t-(‖y‖^2-(d:ℝ)/2)-‖v‖^2/4)^2)
    (r+(1/2:ℝ) • v) (μ := angularFrequencyMeasure d)]
  convert hu.2 using 1; congr 2; ring

set_option maxHeartbeats 800000 in
theorem actualScalar_slope_product_displacement_uniform {d : ℕ} (hd : 4≤d)
    (t : ℝ) (r v : Ambient d) :
    (∫⁻ ξ,ENNReal.ofReal (‖v‖^2*profile (t-(‖ξ+r‖^2-(d:ℝ)/2))*
      profileSlope (t-(‖ξ+v+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d) ≤
    ENNReal.ofReal (160*scalarMidpointSecondConstant t*radialWeylDensity d*
      (1-Real.exp (-‖v‖^2/4))) := by
  have hu := actualScalar_midpoint_product_uniform hd t r v
  have hi := hu.1.const_mul (4*‖v‖^2)
  have hn := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun ξ =>
      mul_nonneg (by positivity : 0≤4*‖v‖^2)
        (mul_nonneg (profile_pos _).le (profile_pos _).le))
  have hpoint (ξ : Ambient d) :
      ENNReal.ofReal (‖v‖^2*profile (t-(‖ξ+r‖^2-(d:ℝ)/2))*
        profileSlope (t-(‖ξ+v+r‖^2-(d:ℝ)/2))) ≤
      ENNReal.ofReal (4*‖v‖^2*(profile (t-(‖ξ+r‖^2-(d:ℝ)/2))*
        profile (t-(‖ξ+v+r‖^2-(d:ℝ)/2)))) := by
    apply ENNReal.ofReal_le_ofReal
    convert mul_le_mul_of_nonneg_left (profileSlope_le_four_profile _)
      (mul_nonneg (sq_nonneg ‖v‖) (profile_pos _).le) using 1; ring
  apply (lintegral_mono (μ := angularFrequencyMeasure d) hpoint).trans
  rw [← hn,integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left hu.2 (by positivity : 0≤4*‖v‖^2)).trans
  have h := mul_le_mul_of_nonneg_left (squaredDisplacement_midpoint_heat_bound (sq_nonneg ‖v‖))
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4)
      (radialWeylDensity_pos (show 0<d by omega)).le) (scalarMidpointSecondConstant_nonneg t))
  convert h using 1 <;> ring

end HighDimPolya

end
end
