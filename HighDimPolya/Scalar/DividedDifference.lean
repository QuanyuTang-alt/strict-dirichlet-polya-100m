/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Scalar.Mixed
import Mathlib.Tactic

/-! # Divided differences and summed trace derivatives -/

/-! ## The exact scalar trapezoidal divided-difference error

The integral definition includes the diagonal. With the derivative
identity it is the divided difference, not a selected extension.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped NNReal

def scalarDividedDifference (f' : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, f' (y+u*(x-y))

lemma scalarDividedDifference_self {f' : ℝ → ℝ} (x : ℝ) :
    scalarDividedDifference f' x x=f' x := by
  simp [scalarDividedDifference]

lemma scalarDividedDifference_abs_le {f' : ℝ → ℝ} (_hc : Continuous f')
    {B : ℝ} (hb : ∀ z,|f' z| ≤ B) (x y : ℝ) :
    |scalarDividedDifference f' x y| ≤ B := by
  have ht : ‖∫ u in (0:ℝ)..1,f' (y+u*(x-y))‖ ≤ ∫ _ in (0:ℝ)..1,B := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
      (continuous_const.intervalIntegrable 0 1)
    filter_upwards with u
    intro _
    simpa only [Real.norm_eq_abs] using hb (y+u*(x-y))
  simpa only [scalarDividedDifference,Real.norm_eq_abs,intervalIntegral.integral_const,
    sub_zero,one_smul] using ht

lemma scalarDividedDifference_mul {f f' : ℝ → ℝ}
    (hd : ∀ z,HasDerivAt f (f' z) z) (hc : Continuous f') (x y : ℝ) :
    (x-y)*scalarDividedDifference f' x y=f x-f y := by
  have hg (u : ℝ) : HasDerivAt (fun v : ℝ => f (y+v*(x-y)))
      ((x-y)*f' (y+u*(x-y))) u := by
    convert (hd (y+u*(x-y))).comp u
      (((hasDerivAt_id u).mul_const (x-y)).const_add y) using 1
    · ext v
      dsimp
    · ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun u _ => hg u)
    ((continuous_const.mul (hc.comp (by fun_prop))).intervalIntegrable 0 1)
  simpa only [intervalIntegral.integral_const_mul,zero_mul,add_zero,one_mul,
    add_sub_cancel,scalarDividedDifference] using hi

lemma scalarDividedDifference_eq_quotient {f f' : ℝ → ℝ}
    (hd : ∀ z,HasDerivAt f (f' z) z) (hc : Continuous f') {x y : ℝ} (hxy : x≠y) :
    scalarDividedDifference f' x y=(f x-f y)/(x-y) := by
  apply (eq_div_iff (sub_ne_zero.mpr hxy)).mpr
  simpa only [mul_comm] using scalarDividedDifference_mul hd hc x y

lemma scalar_linearInterpolation_error {h h' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ z,HasDerivAt h (h' z) z) (hL : LipschitzWith L h')
    (x y u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    |h (y+u*(x-y))-((1-u)*h y+u*h x)| ≤
      (L:ℝ)/2*(x-y)^2*(u*(1-u)) := by
  let z := y+u*(x-y)
  let a := h y-h z-(y-z)*h' z
  let b := h x-h z-(x-z)*h' z
  have ha := scalar_taylor_error_half hd hL y z
  have hb := scalar_taylor_error_half hd hL x z
  have he : h z-((1-u)*h y+u*h x)=-((1-u)*a+u*b) := by
    dsimp [z,a,b]
    ring
  change |h z-((1-u)*h y+u*h x)| ≤ _
  rw [he,abs_neg]
  calc
    _ ≤ |(1-u)*a|+|u*b| := abs_add_le _ _
    _ = (1-u)*|a|+u*|b| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.2),abs_of_nonneg hu.1]
    _ ≤ (1-u)*((L:ℝ)/2*(y-z)^2)+u*((L:ℝ)/2*(x-z)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.2))
        (mul_le_mul_of_nonneg_left hb hu.1)
    _ = _ := by dsimp [z]; ring

theorem scalarDividedDifference_trapezoid {f' f'' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ z,HasDerivAt f' (f'' z) z) (hL : LipschitzWith L f'') (x y : ℝ) :
    |scalarDividedDifference f' x y-(f' x+f' y)/2| ≤
      (L:ℝ)/12*(x-y)^2 := by
  have hc : Continuous f' := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  let a : ℝ → ℝ := fun u => f' (y+u*(x-y))-((1-u)*f' y+u*f' x)
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hb : ‖∫ u in (0:ℝ)..1,a u‖ ≤
      ∫ u in (0:ℝ)..1,((L:ℝ)/2*(x-y)^2)*(u-u^2) := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
      ((by fun_prop : Continuous (fun u : ℝ =>
        ((L:ℝ)/2*(x-y)^2)*(u-u^2))).intervalIntegrable 0 1)
    filter_upwards with u
    intro hu
    have ht := scalar_linearInterpolation_error hd hL x y u ⟨hu.1.le,hu.2⟩
    simpa only [a,Real.norm_eq_abs,show u*(1-u)=u-u^2 by ring] using ht
  have hi : (∫ u in (0:ℝ)..1,a u)=
      scalarDividedDifference f' x y-(f' x+f' y)/2 := by
    dsimp only [a]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun u : ℝ => f' (y+u*(x-y)))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous (fun u : ℝ => (1-u)*f' y+u*f' x)).intervalIntegrable 0 1)]
    change scalarDividedDifference f' x y-_=_
    congr 1
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun u : ℝ => (1-u)*f' y)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous (fun u : ℝ => u*f' x)).intervalIntegrable 0 1),
      intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun _ : ℝ => (1:ℝ))).intervalIntegrable 0 1)
        ((by fun_prop : Continuous (fun u : ℝ => u)).intervalIntegrable 0 1),
      intervalIntegral.integral_const,integral_id]
    norm_num
    ring
  have hi2 : (∫ u in (0:ℝ)..1,((L:ℝ)/2*(x-y)^2)*(u-u^2))=
      (L:ℝ)/12*(x-y)^2 := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun u : ℝ => u)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous (fun u : ℝ => u^2)).intervalIntegrable 0 1),
      integral_id,integral_pow]
    norm_num
    ring
  simpa only [hi,hi2,Real.norm_eq_abs] using hb

end HighDimPolya

end
end

/-! ## The spectral divided-difference trace error

The spectral basis includes the kernel and all repeated eigenvalues.
Each spectral gap is attached to an actual commutator matrix entry.
The resulting double series is absolutely convergent. Identification
of the divided-difference series with a path derivative is separate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma hs_matrix_square_sum {ι : Type*} (S : H →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    (hS : hilbertSchmidtEnergy S b < ⊤) :
    Summable (fun z : ι×ι => ‖⟪b z.1,S (b z.2)⟫_ℂ‖^2) ∧
    (∑' z : ι×ι,‖⟪b z.1,S (b z.2)⟫_ℂ‖^2)=(hilbertSchmidtEnergy S b).toReal := by
  have he : (∑' z : ι×ι,ENNReal.ofReal (‖⟪b z.1,S (b z.2)⟫_ℂ‖^2))=
      hilbertSchmidtEnergy S b := by
    rw [show (∑' z : ι×ι,ENNReal.ofReal (‖⟪b z.1,S (b z.2)⟫_ℂ‖^2))=
      ∑' i : ι,∑' j : ι,ENNReal.ofReal (‖⟪b i,S (b j)⟫_ℂ‖^2) from
        tsum_prod (f := fun i j => ENNReal.ofReal (‖⟪b i,S (b j)⟫_ℂ‖^2)),
      tsum_comm,← hilbertSchmidtEnergy_columns S b b]
  have hs : Summable (fun z : ι×ι => ‖⟪b z.1,S (b z.2)⟫_ℂ‖^2) := by
    have ht := ENNReal.summable_toReal (he ▸ hS.ne)
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ht
  refine ⟨hs,?_⟩
  rw [← he,← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs,
    ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))]

theorem hs_matrix_product_absolute_bound {ι : Type*} (S T : H →L[ℂ] H)
    (b : HilbertBasis ι ℂ H) (hS : hilbertSchmidtEnergy S b < ⊤)
    (hT : hilbertSchmidtEnergy T b < ⊤) :
    Summable (fun z : ι×ι => ‖⟪b z.1,S (b z.2)⟫_ℂ‖*‖⟪b z.2,T (b z.1)⟫_ℂ‖) ∧
    (∑' z : ι×ι,‖⟪b z.1,S (b z.2)⟫_ℂ‖*‖⟪b z.2,T (b z.1)⟫_ℂ‖) ≤
      Real.sqrt (hilbertSchmidtEnergy S b).toReal*
        Real.sqrt (hilbertSchmidtEnergy T b).toReal := by
  have hTa : hilbertSchmidtEnergy (adjoint T) b < ⊤ := by
    rwa [hilbertSchmidtEnergy_adjoint T b b]
  have hs := hs_matrix_square_sum S b hS
  have ht := hs_matrix_square_sum (adjoint T) b hTa
  have hn (i j : ι) : ‖⟪b i,adjoint T (b j)⟫_ℂ‖=‖⟪b j,T (b i)⟫_ℂ‖ := by
    rw [adjoint_inner_right,norm_inner_symm]
  simp only [hn,hilbertSchmidtEnergy_adjoint T b b] at ht
  let x : lp (fun _ : ι×ι => ℝ) 2 := ⟨fun z => ‖⟪b z.1,S (b z.2)⟫_ℂ‖,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_norm] using hs.1)⟩
  let y : lp (fun _ : ι×ι => ℝ) 2 := ⟨fun z => ‖⟪b z.2,T (b z.1)⟫_ℂ‖,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_norm] using ht.1)⟩
  have hx : ‖x‖^2=(hilbertSchmidtEnergy S b).toReal := by
    rw [← hs.2]
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_norm,x,lp.coe_mk] using
      (lp.hasSum_norm (p := 2) (by norm_num) x).tsum_eq.symm
  have hy : ‖y‖^2=(hilbertSchmidtEnergy T b).toReal := by
    rw [← ht.2]
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_norm,y,lp.coe_mk] using
      (lp.hasSum_norm (p := 2) (by norm_num) y).tsum_eq.symm
  have hxy : Summable (fun z : ι×ι => ‖⟪b z.1,S (b z.2)⟫_ℂ‖*
      ‖⟪b z.2,T (b z.1)⟫_ℂ‖) := by
    simpa only [Real.inner_apply,x,y,lp.coe_mk] using (lp.hasSum_inner x y (𝕜 := ℝ)).summable
  have hx' : ‖x‖=Real.sqrt (hilbertSchmidtEnergy S b).toReal := by
    rw [← hx,Real.sqrt_sq (norm_nonneg _)]
  have hy' : ‖y‖=Real.sqrt (hilbertSchmidtEnergy T b).toReal := by
    rw [← hy,Real.sqrt_sq (norm_nonneg _)]
  refine ⟨hxy,?_⟩
  calc
    _ = ⟪x,y⟫_ℝ := by simp only [lp.inner_eq_tsum,Real.inner_apply,x,y,lp.coe_mk]
    _ ≤ ‖x‖*‖y‖ := real_inner_le_norm _ _
    _ = _ := by rw [hx',hy']

def spectralTrapezoidEntry (M X Y : H →L[ℂ] H) (hc : IsCompactOperator M)
    (hM : IsSelfAdjoint M) (f' : ℝ → ℝ)
    (z : CompactEigenIndex M×CompactEigenIndex M) : ℂ :=
  ((scalarDividedDifference f' z.1.1.re z.2.1.re-
      (f' z.1.1.re+f' z.2.1.re)/2 : ℝ):ℂ)*
    ⟪compactEigenbasis M hc hM z.1,Y (compactEigenbasis M hc hM z.2)⟫_ℂ*
    ⟪compactEigenbasis M hc hM z.2,X (compactEigenbasis M hc hM z.1)⟫_ℂ

lemma compact_commutator_entry (M X : H →L[ℂ] H) (hc : IsCompactOperator M)
    (hM : IsSelfAdjoint M) (i j : CompactEigenIndex M) :
    ⟪compactEigenbasis M hc hM i,(M*X-X*M) (compactEigenbasis M hc hM j)⟫_ℂ=
      ((i.1.re-j.1.re : ℝ):ℂ)*
        ⟪compactEigenbasis M hc hM i,X (compactEigenbasis M hc hM j)⟫_ℂ := by
  set_option backward.isDefEq.respectTransparency false in
    change ⟪compactEigenbasis M hc hM i,M (X (compactEigenbasis M hc hM j))-
      X (M (compactEigenbasis M hc hM j))⟫_ℂ=_
  have hi : i.1=(i.1.re:ℂ) :=
    (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj M hc hM i)).symm
  have hj : j.1=(j.1.re:ℂ) :=
    (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj M hc hM j)).symm
  rw [inner_sub_right]
  rw [selfAdjoint_eigen_left_entry M hM (compactEigenbasis_eigen M hc hM i)
    (compactEigenbasis_conj M hc hM i),compactEigenbasis_eigen M hc hM j,
    map_smul,inner_smul_right,hi,hj,← sub_mul,← Complex.ofReal_sub]
  simp only [Complex.ofReal_re]

set_option maxHeartbeats 800000 in
lemma spectralTrapezoidEntry_norm_le (M X Y : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f' f'' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ z,HasDerivAt f' (f'' z) z) (hL : LipschitzWith L f'')
    (z : CompactEigenIndex M×CompactEigenIndex M) :
    ‖spectralTrapezoidEntry M X Y hc hM f' z‖ ≤
      (L:ℝ)/12*
        (‖⟪compactEigenbasis M hc hM z.1,(M*Y-Y*M)
          (compactEigenbasis M hc hM z.2)⟫_ℂ‖*
        ‖⟪compactEigenbasis M hc hM z.2,(M*X-X*M)
          (compactEigenbasis M hc hM z.1)⟫_ℂ‖) := by
  rw [spectralTrapezoidEntry,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,compact_commutator_entry,compact_commutator_entry,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm z.2.1.re z.1.1.re]
  calc
    _ ≤ ((L:ℝ)/12*(z.1.1.re-z.2.1.re)^2)*
        ‖⟪compactEigenbasis M hc hM z.1,Y (compactEigenbasis M hc hM z.2)⟫_ℂ‖*
        ‖⟪compactEigenbasis M hc hM z.2,X (compactEigenbasis M hc hM z.1)⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (scalarDividedDifference_trapezoid hd hL _ _) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [show (z.1.1.re-z.2.1.re)^2=|z.1.1.re-z.2.1.re|^2 from (sq_abs _).symm]; ring

set_option maxHeartbeats 1000000 in
/-- The full spectral divided-difference error. The HS hypotheses
are class membership; no commutator estimate is assumed. This will be
specialized to the manuscript’s actual X_j,Y_j once their kernel bounds hold. -/
theorem compact_spectral_trapezoid_trace_bound {ι : Type*}
    (M X Y : H →L[ℂ] H) (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f' f'' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ z,HasDerivAt f' (f'' z) z) (hL : LipschitzWith L f'')
    (b : HilbertBasis ι ℂ H)
    (hX : hilbertSchmidtEnergy (M*X-X*M) b < ⊤)
    (hY : hilbertSchmidtEnergy (M*Y-Y*M) b < ⊤) :
    Summable (fun z : CompactEigenIndex M×CompactEigenIndex M =>
      ‖spectralTrapezoidEntry M X Y hc hM f' z‖) ∧
    (∑' z : CompactEigenIndex M×CompactEigenIndex M,
      ‖spectralTrapezoidEntry M X Y hc hM f' z‖) ≤
      (L:ℝ)/12*(Real.sqrt (hilbertSchmidtEnergy (M*Y-Y*M) b).toReal*
        Real.sqrt (hilbertSchmidtEnergy (M*X-X*M) b).toReal) := by
  let a := compactEigenbasis M hc hM
  have hXa : hilbertSchmidtEnergy (M*X-X*M) a < ⊤ := by
    rwa [← hilbertSchmidtEnergy_basis_independent _ b a]
  have hYa : hilbertSchmidtEnergy (M*Y-Y*M) a < ⊤ := by
    rwa [← hilbertSchmidtEnergy_basis_independent _ b a]
  have ht := hs_matrix_product_absolute_bound (M*Y-Y*M) (M*X-X*M) a hYa hXa
  have hs := (ht.1.mul_left ((L:ℝ)/12)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (spectralTrapezoidEntry_norm_le M X Y hc hM hd hL)
  refine ⟨hs,?_⟩
  have hb := hs.tsum_le_tsum (spectralTrapezoidEntry_norm_le M X Y hc hM hd hL)
    (ht.1.mul_left ((L:ℝ)/12))
  rw [tsum_mul_left] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ (L:ℝ)/12))
  simpa only [hilbertSchmidtEnergy_basis_independent _ a b] using hh

end HighDimPolya

end
end

/-! ## The divided-difference trace versus the CFC product

The endpoint mean is identified with genuine CFC product diagonals.
All double series are absolutely summable. This result does not assert
that the divided-difference series is the derivative of a path.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace NNReal ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

def spectralWeightedProductEntry (M X Y : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M) (f' : ℝ → ℝ)
    (z : CompactEigenIndex M×CompactEigenIndex M) : ℂ :=
  (f' z.1.1.re:ℂ)*⟪compactEigenbasis M hc hM z.1,Y (compactEigenbasis M hc hM z.2)⟫_ℂ*
    ⟪compactEigenbasis M hc hM z.2,X (compactEigenbasis M hc hM z.1)⟫_ℂ

theorem spectralWeightedProductEntry_summable (M X Y : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f' : ℝ → ℝ} {B : ℝ} (hb : ∀ z,|f' z| ≤ B)
    (hX : hilbertSchmidtEnergy X (compactEigenbasis M hc hM) < ⊤)
    (hY : hilbertSchmidtEnergy Y (compactEigenbasis M hc hM) < ⊤) :
    Summable (fun z : CompactEigenIndex M×CompactEigenIndex M =>
      ‖spectralWeightedProductEntry M X Y hc hM f' z‖) := by
  have ht := (hs_matrix_product_absolute_bound Y X (compactEigenbasis M hc hM) hY hX).1
  apply (ht.mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  rw [spectralWeightedProductEntry,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)) (norm_nonneg _)).trans_eq
      (by ring)

set_option maxHeartbeats 1000000 in
/-- The weighted spectral matrix series is the CFC product trace. -/
theorem spectralWeightedProductEntry_tsum (M X Y : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f' : ℝ → ℝ} (hf' : Continuous f') {B : ℝ} (hb : ∀ z,|f' z| ≤ B)
    (hX : hilbertSchmidtEnergy X (compactEigenbasis M hc hM) < ⊤)
    (hY : hilbertSchmidtEnergy Y (compactEigenbasis M hc hM) < ⊤) :
    (∑' z : CompactEigenIndex M×CompactEigenIndex M,
      spectralWeightedProductEntry M X Y hc hM f' z)=
    ∑' i : CompactEigenIndex M,⟪compactEigenbasis M hc hM i,
      (cfc (p := IsSelfAdjoint) f' M*Y*X) (compactEigenbasis M hc hM i)⟫_ℂ := by
  let a := compactEigenbasis M hc hM
  let F := cfc (p := IsSelfAdjoint) f' M
  have hs := (spectralWeightedProductEntry_summable M X Y hc hM hb hX hY).of_norm
  rw [hs.tsum_prod]
  apply tsum_congr
  intro i
  have hrow : (∑' j : CompactEigenIndex M,⟪a i,Y (a j)⟫_ℂ*⟪a j,X (a i)⟫_ℂ)=
      ⟪a i,Y (X (a i))⟫_ℂ := by
    have ht := a.tsum_inner_mul_inner (adjoint Y (a i)) (X (a i))
    simpa only [adjoint_inner_left] using ht
  change (∑' j : CompactEigenIndex M,(f' i.1.re:ℂ)*⟪a i,Y (a j)⟫_ℂ*
      ⟪a j,X (a i)⟫_ℂ)=⟪a i,F (Y (X (a i)))⟫_ℂ
  simp_rw [mul_assoc]
  rw [tsum_mul_left,hrow,selfAdjoint_eigen_left_entry F (cfc_predicate f' M)
    (cfc_real_selfAdjoint_eigen M hM (compactEigenbasis_eigen M hc hM i)
      (a.orthonormal.ne_zero i) hf') (Complex.conj_ofReal _)]

def spectralEndpointMeanEntry (M X Y : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M) (f' : ℝ → ℝ)
    (z : CompactEigenIndex M×CompactEigenIndex M) : ℂ :=
  (((f' z.1.1.re+f' z.2.1.re)/2:ℝ):ℂ)*
    ⟪compactEigenbasis M hc hM z.1,Y (compactEigenbasis M hc hM z.2)⟫_ℂ*
    ⟪compactEigenbasis M hc hM z.2,X (compactEigenbasis M hc hM z.1)⟫_ℂ

lemma spectralEndpointMeanEntry_eq (M X Y : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M) (f' : ℝ → ℝ)
    (z : CompactEigenIndex M×CompactEigenIndex M) :
    spectralEndpointMeanEntry M X Y hc hM f' z=
      (spectralWeightedProductEntry M X Y hc hM f' z+
        spectralWeightedProductEntry M Y X hc hM f' (z.2,z.1))/2 := by
  dsimp [spectralEndpointMeanEntry,spectralWeightedProductEntry]
  push_cast
  ring

lemma spectralEndpointMeanEntry_summable (M X Y : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f' : ℝ → ℝ} {B : ℝ} (hb : ∀ z,|f' z| ≤ B)
    (hX : hilbertSchmidtEnergy X (compactEigenbasis M hc hM) < ⊤)
    (hY : hilbertSchmidtEnergy Y (compactEigenbasis M hc hM) < ⊤) :
    Summable (fun z : CompactEigenIndex M×CompactEigenIndex M =>
      spectralEndpointMeanEntry M X Y hc hM f' z) := by
  have hs := (spectralWeightedProductEntry_summable M X Y hc hM hb hX hY).of_norm
  have ht := (spectralWeightedProductEntry_summable M Y X hc hM hb hY hX).of_norm
  have ht' : Summable (fun z : CompactEigenIndex M×CompactEigenIndex M =>
      spectralWeightedProductEntry M Y X hc hM f' (z.2,z.1)) := by
    exact ht.comp_injective (i := fun z : CompactEigenIndex M×CompactEigenIndex M =>
      (z.2,z.1)) (fun _ _ he => Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  set_option backward.isDefEq.respectTransparency false in
    simpa only [spectralEndpointMeanEntry_eq] using (hs.add ht').div_const 2

set_option maxHeartbeats 1000000 in
theorem spectralEndpointMeanEntry_tsum (M X Y : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f' : ℝ → ℝ} (hf' : Continuous f') {B : ℝ} (hb : ∀ z,|f' z| ≤ B)
    (hX : hilbertSchmidtEnergy X (compactEigenbasis M hc hM) < ⊤)
    (hY : hilbertSchmidtEnergy Y (compactEigenbasis M hc hM) < ⊤) :
    (∑' z : CompactEigenIndex M×CompactEigenIndex M,
      spectralEndpointMeanEntry M X Y hc hM f' z)=
      ((∑' i : CompactEigenIndex M,⟪compactEigenbasis M hc hM i,
        (cfc (p := IsSelfAdjoint) f' M*Y*X) (compactEigenbasis M hc hM i)⟫_ℂ)+
        (∑' i : CompactEigenIndex M,⟪compactEigenbasis M hc hM i,
        (cfc (p := IsSelfAdjoint) f' M*X*Y) (compactEigenbasis M hc hM i)⟫_ℂ))/2 := by
  have hs := (spectralWeightedProductEntry_summable M X Y hc hM hb hX hY).of_norm
  have ht := (spectralWeightedProductEntry_summable M Y X hc hM hb hY hX).of_norm
  have ht' : Summable (fun z : CompactEigenIndex M×CompactEigenIndex M =>
      spectralWeightedProductEntry M Y X hc hM f' (z.2,z.1)) := by
    exact ht.comp_injective (i := fun z : CompactEigenIndex M×CompactEigenIndex M =>
      (z.2,z.1)) (fun _ _ he => Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  have he := (Equiv.prodComm (CompactEigenIndex M) (CompactEigenIndex M)).tsum_eq
    (spectralWeightedProductEntry M Y X hc hM f')
  simp only [Equiv.prodComm_apply,Prod.swap] at he
  simp_rw [spectralEndpointMeanEntry_eq]
  rw [tsum_div_const,hs.tsum_add ht']
  rw [he,
    spectralWeightedProductEntry_tsum M X Y hc hM hf' hb hX hY,
    spectralWeightedProductEntry_tsum M Y X hc hM hf' hb hY hX]

set_option maxHeartbeats 1000000 in
theorem spectralEndpointMeanEntry_real_tsum (M X Y : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    (hXa : IsSelfAdjoint X) (hYa : IsSelfAdjoint Y)
    {f' : ℝ → ℝ} (hf' : Continuous f') {B : ℝ} (hb : ∀ z,|f' z| ≤ B)
    (hX : hilbertSchmidtEnergy X (compactEigenbasis M hc hM) < ⊤)
    (hY : hilbertSchmidtEnergy Y (compactEigenbasis M hc hM) < ⊤) :
    Complex.re (∑' z : CompactEigenIndex M×CompactEigenIndex M,
      spectralEndpointMeanEntry M X Y hc hM f' z)=
      ∑' i : CompactEigenIndex M,Complex.re ⟪compactEigenbasis M hc hM i,
        (cfc (p := IsSelfAdjoint) f' M*X*Y) (compactEigenbasis M hc hM i)⟫_ℂ := by
  let a := compactEigenbasis M hc hM
  let F := cfc (p := IsSelfAdjoint) f' M
  have hFY : hilbertSchmidtEnergy (F*Y) a < ⊤ :=
    (hilbertSchmidtEnergy_comp_left F Y a).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hY)
  have hFX : hilbertSchmidtEnergy (F*X) a < ⊤ :=
    (hilbertSchmidtEnergy_comp_left F X a).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX)
  have hs := (hilbertSchmidt_pair_trace_norm_sq_le (F*Y) X a hFY hX).1
  have ht := (hilbertSchmidt_pair_trace_norm_sq_le (F*X) Y a hFX hY).1
  change Summable (fun i => ⟪a i,(F*Y*X) (a i)⟫_ℂ) at hs
  change Summable (fun i => ⟪a i,(F*X*Y) (a i)⟫_ℂ) at ht
  have hp (i : CompactEigenIndex M) :
      Complex.re ⟪a i,(F*Y*X) (a i)⟫_ℂ=Complex.re ⟪a i,(F*X*Y) (a i)⟫_ℂ := by
    change Complex.re ⟪a i,F (Y (X (a i)))⟫_ℂ=
      Complex.re ⟪a i,F (X (Y (a i)))⟫_ℂ
    rw [selfAdjoint_eigen_left_entry F (cfc_predicate f' M)
      (cfc_real_selfAdjoint_eigen M hM (compactEigenbasis_eigen M hc hM i)
        (a.orthonormal.ne_zero i) hf') (Complex.conj_ofReal _),
      selfAdjoint_eigen_left_entry F (cfc_predicate f' M)
      (cfc_real_selfAdjoint_eigen M hM (compactEigenbasis_eigen M hc hM i)
        (a.orthonormal.ne_zero i) hf') (Complex.conj_ofReal _)]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact congrArg (fun z => f' i.1.re*z)
      (selfAdjoint_pair_real_diagonal_swap Y X hYa hXa (a i))
  have hrS : Complex.re (∑' i,⟪a i,(F*Y*X) (a i)⟫_ℂ)=
      ∑' i,Complex.re ⟪a i,(F*X*Y) (a i)⟫_ℂ := by
    rw [Complex.re_tsum hs]
    exact tsum_congr hp
  have hrT : Complex.re (∑' i,⟪a i,(F*X*Y) (a i)⟫_ℂ)=
      ∑' i,Complex.re ⟪a i,(F*X*Y) (a i)⟫_ℂ := Complex.re_tsum ht
  have hdiv (z : ℂ) : Complex.re (z/2)=z.re/2 := by
    simp [div_eq_mul_inv]
  rw [spectralEndpointMeanEntry_tsum M X Y hc hM hf' hb hX hY,hdiv,Complex.add_re]
  change (Complex.re (∑' i,⟪a i,(F*Y*X) (a i)⟫_ℂ)+
    Complex.re (∑' i,⟪a i,(F*X*Y) (a i)⟫_ℂ))/2=_
  rw [hrS,hrT]
  ring

def spectralDividedProductEntry (M X Y : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M) (f' : ℝ → ℝ)
    (z : CompactEigenIndex M×CompactEigenIndex M) : ℂ :=
  (scalarDividedDifference f' z.1.1.re z.2.1.re:ℂ)*
    ⟪compactEigenbasis M hc hM z.1,Y (compactEigenbasis M hc hM z.2)⟫_ℂ*
    ⟪compactEigenbasis M hc hM z.2,X (compactEigenbasis M hc hM z.1)⟫_ℂ

lemma spectralDividedProductEntry_eq (M X Y : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M) (f' : ℝ → ℝ)
    (z : CompactEigenIndex M×CompactEigenIndex M) :
    spectralDividedProductEntry M X Y hc hM f' z=
      spectralEndpointMeanEntry M X Y hc hM f' z+spectralTrapezoidEntry M X Y hc hM f' z := by
  dsimp [spectralDividedProductEntry,spectralEndpointMeanEntry,spectralTrapezoidEntry]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- The manuscript’s spectral divided-difference replacement with a literal
CFC product on the right. No derivative or quantitative kernel estimate
is a premise. All multiplicities and the zero eigenspace are retained. -/
theorem compact_divided_trace_minus_cfc_bound {ι : Type*}
    (M X Y : H →L[ℂ] H) (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    (hXa : IsSelfAdjoint X) (hYa : IsSelfAdjoint Y)
    {f' f'' : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ z,HasDerivAt f' (f'' z) z) (hL : LipschitzWith L f'')
    {B : ℝ} (hb : ∀ z,|f' z| ≤ B) (b : HilbertBasis ι ℂ H)
    (hX : hilbertSchmidtEnergy X b < ⊤) (hY : hilbertSchmidtEnergy Y b < ⊤)
    (hCX : hilbertSchmidtEnergy (M*X-X*M) b < ⊤)
    (hCY : hilbertSchmidtEnergy (M*Y-Y*M) b < ⊤) :
    Summable (fun z : CompactEigenIndex M×CompactEigenIndex M =>
      ‖spectralDividedProductEntry M X Y hc hM f' z‖) ∧
    |Complex.re (∑' z : CompactEigenIndex M×CompactEigenIndex M,
      spectralDividedProductEntry M X Y hc hM f' z)-
      (∑' i : CompactEigenIndex M,Complex.re ⟪compactEigenbasis M hc hM i,
        (cfc (p := IsSelfAdjoint) f' M*X*Y) (compactEigenbasis M hc hM i)⟫_ℂ)| ≤
      (L:ℝ)/12*(Real.sqrt (hilbertSchmidtEnergy (M*Y-Y*M) b).toReal*
        Real.sqrt (hilbertSchmidtEnergy (M*X-X*M) b).toReal) := by
  have hXa' : hilbertSchmidtEnergy X (compactEigenbasis M hc hM) < ⊤ := by
    rwa [← hilbertSchmidtEnergy_basis_independent X b (compactEigenbasis M hc hM)]
  have hYa' : hilbertSchmidtEnergy Y (compactEigenbasis M hc hM) < ⊤ := by
    rwa [← hilbertSchmidtEnergy_basis_independent Y b (compactEigenbasis M hc hM)]
  have hc' : Continuous f' := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have hs := spectralEndpointMeanEntry_summable M X Y hc hM hb hXa' hYa'
  have he := compact_spectral_trapezoid_trace_bound M X Y hc hM hd hL b hCX hCY
  have ht : Summable (fun z : CompactEigenIndex M×CompactEigenIndex M =>
      spectralDividedProductEntry M X Y hc hM f' z) := by
    simpa only [spectralDividedProductEntry_eq] using hs.add he.1.of_norm
  refine ⟨ht.norm,?_⟩
  simp_rw [spectralDividedProductEntry_eq]
  rw [hs.tsum_add he.1.of_norm,Complex.add_re,
    spectralEndpointMeanEntry_real_tsum M X Y hc hM hXa hYa hc' hb hXa' hYa',
    add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm he.1).trans he.2)

end HighDimPolya

end
end

/-! ## Coordinate profiles in the scalar translation argument

The two functions are (ξ+r)ⱼ g(ξ+r) and (ξ+r)ⱼ b(ξ+r).
Gaussian bounds imply boundedness and L² membership for fixed E, t, r and d.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal NNReal ContDiff

def scalarCoordinateProfile {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d)
    (x : Ambient d) : ℝ := (x+r) j*profile (t-(‖x+r‖^2-E))

def scalarCoordinateSlope {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d)
    (x : Ambient d) : ℝ := (x+r) j*profileSlope (t-(‖x+r‖^2-E))

lemma coordinate_gaussian_bound {d : ℕ} (j : Fin d) (x : Ambient d)
    (a c : ℝ) (ha : 0 ≤ a) (hb : a ≤ Real.exp (4*(c-‖x‖^2))) :
    |x j*a| ≤ Real.exp (4*c)*Real.exp (-3*‖x‖^2) := by
  have hx : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hr : ‖x‖ ≤ Real.exp (‖x‖^2) := by
    nlinarith only [Real.add_one_le_exp (‖x‖^2),sq_nonneg (‖x‖-1/2)]
  rw [abs_mul,abs_of_nonneg ha]
  calc
    _ ≤ Real.exp (‖x‖^2)*Real.exp (4*(c-‖x‖^2)) :=
      mul_le_mul (hx.trans hr) hb ha (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

lemma scalarCoordinateProfile_gaussian {d : ℕ} (E t : ℝ) (r x : Ambient d) (j : Fin d) :
    |scalarCoordinateProfile E t r j x| ≤
      Real.exp (4*(t+E))*Real.exp (-3*‖x+r‖^2) := by
  apply coordinate_gaussian_bound j (x+r) _ (t+E) (profile_pos _).le
  convert profile_le_exp (t-(‖x+r‖^2-E)) using 1; congr 1; ring

lemma scalarCoordinateSlope_gaussian {d : ℕ} (E t : ℝ) (r x : Ambient d) (j : Fin d) :
    |scalarCoordinateSlope E t r j x| ≤
      Real.exp (4*(t+E))*Real.exp (-3*‖x+r‖^2) := by
  apply coordinate_gaussian_bound j (x+r) _ (t+E) (profileSlope_pos _).le
  convert profileSlope_le_exp (t-(‖x+r‖^2-E)) using 1; congr 1; ring

lemma gaussianBound_memLp_two_top {d : ℕ} (f : Ambient d → ℝ) (hc : Continuous f)
    (r : Ambient d) (c : ℝ)
    (hb : ∀ x,|f x| ≤ Real.exp (4*c)*Real.exp (-3*‖x+r‖^2)) :
    MemLp (fun x => (f x:ℂ)) 2 (angularFrequencyMeasure d) ∧
      MemLp (fun x => (f x:ℂ)) ⊤ (angularFrequencyMeasure d) := by
  have hi : Integrable (fun x => (f x)^2) (angularFrequencyMeasure d) := by
    have hg := ((integrable_angular_gaussian (d := d) (by norm_num : (0:ℝ) < 6)).comp_add_right r
      ).const_mul (Real.exp (4*c)^2)
    apply hg.mono' (hc.pow 2).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖(f x)^2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have ht := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
      have he : Real.exp (-3*‖x+r‖^2)^2=Real.exp (-6*‖x+r‖^2) := by
        rw [pow_two,← Real.exp_add]
        congr 1
        ring
      simpa only [sq_abs,mul_pow,he] using ht
  constructor
  · apply (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.comp hc).aestronglyMeasurable).mpr
    simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hi
  · apply memLp_top_of_bound (Complex.continuous_ofReal.comp hc).aestronglyMeasurable (Real.exp (4*c))
    exact Eventually.of_forall fun x => by
      change ‖(f x:ℂ)‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact (hb x).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (by nlinarith only [sq_nonneg ‖x+r‖])) (Real.exp_pos _).le).trans_eq (mul_one _))

lemma scalarCoordinateProfile_memLp {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d) :
    MemLp (fun x => (scalarCoordinateProfile E t r j x:ℂ)) 2 (angularFrequencyMeasure d) ∧
      MemLp (fun x => (scalarCoordinateProfile E t r j x:ℂ)) ⊤ (angularFrequencyMeasure d) :=
  gaussianBound_memLp_two_top _
    (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp (continuous_id.add continuous_const)).mul
      (continuous_profile.comp (by fun_prop))) r (t+E)
    (fun x => scalarCoordinateProfile_gaussian E t r x j)

lemma scalarCoordinateSlope_memLp {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d) :
    MemLp (fun x => (scalarCoordinateSlope E t r j x:ℂ)) 2 (angularFrequencyMeasure d) ∧
      MemLp (fun x => (scalarCoordinateSlope E t r j x:ℂ)) ⊤ (angularFrequencyMeasure d) :=
  gaussianBound_memLp_two_top _
    (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp (continuous_id.add continuous_const)).mul
      (continuous_profileSlope.comp (by fun_prop))) r (t+E)
    (fun x => scalarCoordinateSlope_gaussian E t r x j)

def scalarCoordinateProfileTop {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (scalarCoordinateProfile_memLp E t r j).2.toLp _

def scalarCoordinateSlopeTop {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (scalarCoordinateSlope_memLp E t r j).2.toLp _

lemma scalarCoordinateProfileTop_coeFn {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d) :
    (scalarCoordinateProfileTop E t r j : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun x => (scalarCoordinateProfile E t r j x:ℂ) := MemLp.coeFn_toLp _

lemma scalarCoordinateSlopeTop_coeFn {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d) :
    (scalarCoordinateSlopeTop E t r j : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun x => (scalarCoordinateSlope E t r j x:ℂ) := MemLp.coeFn_toLp _

lemma scalarCoordinateProfile_multiplier_isSelfAdjoint {d : ℕ}
    (E t : ℝ) (r : Ambient d) (j : Fin d) :
    IsSelfAdjoint (boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateProfileTop E t r j)) := by
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [scalarCoordinateProfileTop_coeFn E t r j] with x hx
  change star (scalarCoordinateProfileTop E t r j x)=_
  rw [hx]
  exact Complex.conj_ofReal _

lemma scalarCoordinateSlope_multiplier_isSelfAdjoint {d : ℕ}
    (E t : ℝ) (r : Ambient d) (j : Fin d) :
    IsSelfAdjoint (boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSlopeTop E t r j)) := by
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [scalarCoordinateSlopeTop_coeFn E t r j] with x hx
  change star (scalarCoordinateSlopeTop E t r j x)=_
  rw [hx]
  exact Complex.conj_ofReal _

lemma boundedL2_compression_energy_lt_top {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (q : Lp ℂ 2 (angularFrequencyMeasure d)) (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : (q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] Q)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (domainFourierProjection hs*boundedMultiplier (angularFrequencyMeasure d) Q*
      domainFourierProjection hs) b < ⊤ := by
  rw [mul_assoc]
  exact (hilbertSchmidtEnergy_comp_left _ _ b).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (boundedL2_projection_energy_lt_top hs q Q hQ b))

lemma scalarCoordinate_compressions_HS {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t : ℝ) (r : Ambient d) (j : Fin d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (domainFourierProjection hs*
      boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateProfileTop E t r j)*
        domainFourierProjection hs) b < ⊤ ∧
    hilbertSchmidtEnergy (domainFourierProjection hs*
      boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSlopeTop E t r j)*
        domainFourierProjection hs) b < ⊤ := by
  constructor
  · exact boundedL2_compression_energy_lt_top hs
      ((scalarCoordinateProfile_memLp E t r j).1.toLp _) _ ((MemLp.coeFn_toLp _).trans
        (scalarCoordinateProfileTop_coeFn E t r j).symm) b
  · exact boundedL2_compression_energy_lt_top hs
      ((scalarCoordinateSlope_memLp E t r j).1.toLp _) _ ((MemLp.coeFn_toLp _).trans
        (scalarCoordinateSlopeTop_coeFn E t r j).symm) b

end HighDimPolya

end
end

/-! ## The summed X-coordinate commutator energy

This uses the exact two-multiplier kernel and the uniform midpoint
integral. The coordinate sum is |v|², not a dimension times a bound for
one coordinate. Both the raw kernel and the outside P compressions are
actual operators on angular-frequency L².
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
theorem actualScalar_X_raw_energy_identity {d K : ℕ} (hd : 4≤d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    (∑ j : Fin d,hilbertSchmidtEnergy (twoMultiplierKernelOperator hs
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
      (scalarCoordinateProfileTop ((d:ℝ)/2) t r j)) b)=
    volume Ω*(∫⁻ v,ENNReal.ofReal (‖v‖^2*
      (∫ x : Ambient d,profile (t-(‖x+r‖^2-(d:ℝ)/2))^2*
        profile (t-(‖x+v+r‖^2-(d:ℝ)/2))^2 ∂angularFrequencyMeasure d))
      ∂fourierIntensityMeasure Ω) := by
  rw [twoMultiplierKernelOperator_sum_energy_probability hs hp hf]
  congr 1
  apply lintegral_congr
  intro v
  have hi := (actualScalar_midpoint_correlation_uniform hd t r v).1.const_mul (‖v‖^2)
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => by positivity)]
  let g := liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0
  let H := scalarCoordinateProfileTop ((d:ℝ)/2) t r
  have hG := liftedInterpolationSymbolTop_coeFn ((d:ℝ)/2) t R e r 0
  have hGv := (measurePreserving_add_right (angularFrequencyMeasure d) v
    ).quasiMeasurePreserving.ae hG
  have hH : ∀ᵐ x ∂angularFrequencyMeasure d,∀ j : Fin d,
      H j x=(scalarCoordinateProfile ((d:ℝ)/2) t r j x:ℂ) :=
    ae_all_iff.mpr (fun j => scalarCoordinateProfileTop_coeFn ((d:ℝ)/2) t r j)
  have hHv := (measurePreserving_add_right (angularFrequencyMeasure d) v
    ).quasiMeasurePreserving.ae hH
  apply lintegral_congr_ae
  filter_upwards [hG,hGv,hH,hHv] with x hx hxv hX hXv
  change (∑ j : Fin d,ENNReal.ofReal (‖g x*H j (x+v)-H j x*g (x+v)‖^2))=_
  have hterm (j : Fin d) :
      ‖g x*H j (x+v)-H j x*g (x+v)‖^2=
        (v j)^2*(profile (t-(‖x+r‖^2-(d:ℝ)/2))^2*
          profile (t-(‖x+v+r‖^2-(d:ℝ)/2))^2) := by
    change g x=_ at hx
    change g (x+v)=_ at hxv
    rw [hx,hxv,hX j,hXv j,liftedInterpolationSymbol_zero,liftedInterpolationSymbol_zero,
      ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simp only [scalarCoordinateProfile,PiLp.add_apply]
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity),
    ← Finset.sum_mul,← EuclideanSpace.real_norm_sq_eq]

set_option maxHeartbeats 800000 in
/-- The manuscript’s summed X-energy bound for every translation. No
commutator estimate is assumed; it is obtained from the kernel. -/
theorem actualScalar_X_commutator_uniform {d K : ℕ} (hd : 4≤d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)*P
    let X := fun j => P*boundedMultiplier (angularFrequencyMeasure d)
      (scalarCoordinateProfileTop ((d:ℝ)/2) t r j)*P
    (∑ j : Fin d,hilbertSchmidtEnergy (M*X j-X j*M) b) ≤
      ENNReal.ofReal (40*scalarMidpointFourthConstant t*
        weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  dsimp only
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  apply (Finset.sum_le_sum (fun j _ => compressed_commutator_energy_le_twoMultiplier hs
    (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
      (scalarCoordinateProfileTop ((d:ℝ)/2) t r j) b)).trans
  rw [actualScalar_X_raw_energy_identity hd t R e r hs hp hf]
  exact actualScalar_coordinate_kernel_mass_uniform hd t r hs hp hf

end HighDimPolya

end
end

/-! ## Summed Y-coordinate commutator energy

The raw kernel is identified on the Lp representatives, then
the centered vector estimate is integrated against Fourier intensity.
The resulting bound is O(p W alpha), with no operator estimate assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

lemma scalarYCenteredKernel_actual_coordinate {d : ℕ} (p t : ℝ) (r v x : Ambient d)
    (j : Fin d) :
    scalarYCenteredKernel p t v (x+(r+(1/2:ℝ) • v)) j=
      profile (t-(‖x+r‖^2-p))*scalarCoordinateSlope p t r j (x+v)-
        scalarCoordinateSlope p t r j x*profile (t-(‖x+v+r‖^2-p)) := by
  have hm : x+(r+(1/2:ℝ) • v)-(1/2:ℝ) • v=x+r := by module
  have hp : x+(r+(1/2:ℝ) • v)+(1/2:ℝ) • v=x+v+r := by module
  unfold scalarYCenteredKernel
  rw [hm,hp]
  simp only [scalarCoordinateSlope,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
theorem actualScalar_Y_raw_energy_identity {d K : ℕ}
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    (∑ j : Fin d,hilbertSchmidtEnergy (twoMultiplierKernelOperator hs
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
      (scalarCoordinateSlopeTop ((d:ℝ)/2) t r j)) b)=
      volume Ω*(∫⁻ v,∫⁻ x,ENNReal.ofReal
        (‖scalarYCenteredKernel ((d:ℝ)/2) t v (x+(r+(1/2:ℝ) • v))‖^2)
          ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω) := by
  rw [twoMultiplierKernelOperator_sum_energy_probability hs hp hf]
  congr 1
  apply lintegral_congr
  intro v
  let g := liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0
  let H := scalarCoordinateSlopeTop ((d:ℝ)/2) t r
  have hG := liftedInterpolationSymbolTop_coeFn ((d:ℝ)/2) t R e r 0
  have hGv := (measurePreserving_add_right (angularFrequencyMeasure d) v
    ).quasiMeasurePreserving.ae hG
  have hH : ∀ᵐ x ∂angularFrequencyMeasure d,∀ j : Fin d,
      H j x=(scalarCoordinateSlope ((d:ℝ)/2) t r j x:ℂ) :=
    ae_all_iff.mpr (fun j => scalarCoordinateSlopeTop_coeFn ((d:ℝ)/2) t r j)
  have hHv := (measurePreserving_add_right (angularFrequencyMeasure d) v
    ).quasiMeasurePreserving.ae hH
  apply lintegral_congr_ae
  filter_upwards [hG,hGv,hH,hHv] with x hx hxv hY hYv
  change (∑ j : Fin d,ENNReal.ofReal (‖g x*H j (x+v)-H j x*g (x+v)‖^2))=_
  have hterm (j : Fin d) :
      ‖g x*H j (x+v)-H j x*g (x+v)‖^2=
        (scalarYCenteredKernel ((d:ℝ)/2) t v (x+(r+(1/2:ℝ) • v)) j)^2 := by
    change g x=_ at hx
    change g (x+v)=_ at hxv
    rw [hx,hxv,hY j,hYv j,liftedInterpolationSymbol_zero,liftedInterpolationSymbol_zero,
      ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,
      scalarYCenteredKernel_actual_coordinate]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _),
    ← EuclideanSpace.real_norm_sq_eq]

set_option maxHeartbeats 800000 in
theorem actualScalar_Y_kernel_translation_uniform {d : ℕ} (hd : 4≤d)
    (t : ℝ) (r v : Ambient d) :
    Integrable (fun x =>
      ‖scalarYCenteredKernel ((d:ℝ)/2) t v (x+(r+(1/2:ℝ) • v))‖^2)
        (angularFrequencyMeasure d) ∧
    (∫ x,‖scalarYCenteredKernel ((d:ℝ)/2) t v (x+(r+(1/2:ℝ) • v))‖^2
      ∂angularFrequencyMeasure d) ≤
      40*((d:ℝ)/2)*scalarYKernelConstant t*radialWeylDensity d*
        (1-Real.exp (-‖v‖^2/4)) := by
  have h := scalarYCenteredKernel_integral_uniform hd t v
  refine ⟨h.1.comp_add_right (r+(1/2:ℝ) • v),?_⟩
  rw [integral_add_right_eq_self
    (fun u => ‖scalarYCenteredKernel ((d:ℝ)/2) t v u‖^2)
    (r+(1/2:ℝ) • v) (μ := angularFrequencyMeasure d)]
  apply h.2.trans
  have hc : 0≤((d:ℝ)/2)*scalarYKernelConstant t*radialWeylDensity d :=
    mul_nonneg (mul_nonneg (by positivity) (scalarYKernelConstant_nonneg t))
      (radialWeylDensity_pos (show 0<d by omega)).le
  exact (mul_le_mul_of_nonneg_left
    (squaredDisplacement_midpoint_heat_bound (sq_nonneg ‖v‖)) hc).trans_eq (by ring)

set_option maxHeartbeats 800000 in
theorem actualScalar_Y_kernel_mass_uniform {d : ℕ} (hd : 4≤d)
    (t : ℝ) (r : Ambient d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    volume Ω*(∫⁻ v,∫⁻ x,ENNReal.ofReal
      (‖scalarYCenteredKernel ((d:ℝ)/2) t v (x+(r+(1/2:ℝ) • v))‖^2)
        ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω) ≤
      ENNReal.ofReal (40*((d:ℝ)/2)*scalarYKernelConstant t*
        weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hdim : 0<d := by omega
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C := 40*((d:ℝ)/2)*scalarYKernelConstant t*radialWeylDensity d
  let L := fun v : Ambient d => 1-Real.exp (-‖v‖^2/4)
  have hC : 0≤C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (by positivity) (scalarYKernelConstant_nonneg t))
      (radialWeylDensity_pos hdim).le
  have hL (v : Ambient d) : 0≤L v := by
    dsimp [L]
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
  have hle : (∫⁻ v,∫⁻ x,ENNReal.ofReal
      (‖scalarYCenteredKernel ((d:ℝ)/2) t v (x+(r+(1/2:ℝ) • v))‖^2)
        ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω) ≤
      ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    apply lintegral_mono
    intro v
    have h := actualScalar_Y_kernel_translation_uniform hd t r v
    change (∫⁻ x,ENNReal.ofReal
      (‖scalarYCenteredKernel ((d:ℝ)/2) t v (x+(r+(1/2:ℝ) • v))‖^2)
        ∂angularFrequencyMeasure d) ≤ ENNReal.ofReal (C*L v)
    rw [← ofReal_integral_eq_lintegral_ofReal h.1
      (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h.2
  rw [← hInt] at hle
  have hm := mul_le_mul_right hle (volume Ω)
  have hV : ENNReal.ofReal (realVolume Ω)=volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  rw [← hV,← ENNReal.ofReal_mul (show 0≤realVolume Ω from ENNReal.toReal_nonneg)] at hm
  have he : realVolume Ω*(C*heatDeficit Ω ((d:ℝ)/2))=
      40*((d:ℝ)/2)*scalarYKernelConstant t*weylTerm Ω ((d:ℝ)/2)*
        heatDeficit Ω ((d:ℝ)/2) := by
    dsimp [C,weylTerm,radialWeylDensity]
    ring
  rw [he,hV] at hm
  exact hm

set_option maxHeartbeats 800000 in
/-- The manuscript’s actual summed Y energy, on the compressed scalar
multiplier, for every translation and every finite-positive-volume set. -/
theorem actualScalar_Y_commutator_uniform {d K : ℕ} (hd : 4≤d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)*P
    let Y := fun j => P*boundedMultiplier (angularFrequencyMeasure d)
      (scalarCoordinateSlopeTop ((d:ℝ)/2) t r j)*P
    (∑ j : Fin d,hilbertSchmidtEnergy (M*Y j-Y j*M) b) ≤
      ENNReal.ofReal (40*((d:ℝ)/2)*scalarYKernelConstant t*
        weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  dsimp only
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  apply (Finset.sum_le_sum (fun j _ => compressed_commutator_energy_le_twoMultiplier hs
    (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
      (scalarCoordinateSlopeTop ((d:ℝ)/2) t r j) b)).trans
  rw [actualScalar_Y_raw_energy_identity t R e r hs hp hf]
  exact actualScalar_Y_kernel_mass_uniform hd t r hs hp hf

end HighDimPolya

end
end

/-! ## Divided differences for the scalar operators Xⱼ and Yⱼ

We verify compactness, Hilbert–Schmidt membership, self-adjointness and
the derivative bounds on the test function. The comparison keeps the
commutator energies explicit for the uniform midpoint estimates.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ContDiff

local instance actualScalarDividedRealCfc (d : ℕ) :
    ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

lemma hs_commutator_lt_top {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (M X : V →L[ℂ] V)
    (b : HilbertBasis ι ℂ V) (hX : hilbertSchmidtEnergy X b < ⊤) :
    hilbertSchmidtEnergy (M*X-X*M) b < ⊤ := by
  have hMX : hilbertSchmidtEnergy (M*X) b < ⊤ :=
    (hilbertSchmidtEnergy_comp_left M X b).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX)
  have hXM : hilbertSchmidtEnergy (X*M) b < ⊤ :=
    (hilbertSchmidtEnergy_comp_right X M b b).trans_lt
      (ENNReal.mul_lt_top hX ENNReal.ofReal_lt_top)
  have hn : hilbertSchmidtEnergy (-(X*M)) b=hilbertSchmidtEnergy (X*M) b := by
    simp only [hilbertSchmidtEnergy,neg_apply,norm_neg]
  rw [sub_eq_add_neg]
  exact (hilbertSchmidtEnergy_add_le _ _ b).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hMX,hn ▸ hXM⟩))

lemma actualScalar_compression_HS {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (domainFourierProjection hs*
      boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r 0)*
        domainFourierProjection hs) b < ⊤ := by
  let q := (shiftedScalarProfile_memLp_two E t r).toLp _
  have hq : (q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      liftedInterpolationSymbolTop E t R e r 0 := by
    filter_upwards [MemLp.coeFn_toLp (shiftedScalarProfile_memLp_two E t r),
      liftedInterpolationSymbolTop_coeFn E t R e r 0] with x hx hy
    rw [hx,hy,liftedInterpolationSymbol_zero]
  exact boundedL2_compression_energy_lt_top hs q _ hq b

set_option maxHeartbeats 1200000 in
/-- Compact smooth scalar test and coordinate weights. No lift
scale, rank, frame, spectral gap or quantitative analytic estimate is
assumed. This is the divided-difference comparison, not its derivative
identification or the uniform O(sqrt(p) W alpha) conclusion. -/
theorem actualScalar_realCompact_divided_trace {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) (j : Fin d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (φ : ℝ → ℝ) (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) :
    ∃ L : ℝ≥0,LipschitzWith L (deriv (deriv φ)) ∧
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop E t R e r 0)*P
    let X := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateProfileTop E t r j)*P
    let Y := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSlopeTop E t r j)*P
    ∃ hMc : IsCompactOperator M,∃ hM : IsSelfAdjoint M,
    Summable (fun z : CompactEigenIndex M×CompactEigenIndex M =>
      ‖spectralDividedProductEntry M X Y hMc hM (deriv φ) z‖) ∧
    |Complex.re (∑' z : CompactEigenIndex M×CompactEigenIndex M,
      spectralDividedProductEntry M X Y hMc hM (deriv φ) z)-
      (∑' i : CompactEigenIndex M,Complex.re ⟪compactEigenbasis M hMc hM i,
        (cfc (p := IsSelfAdjoint) (deriv φ) M*X*Y) (compactEigenbasis M hMc hM i)⟫_ℂ)| ≤
      (L:ℝ)/12*(Real.sqrt (hilbertSchmidtEnergy (M*Y-Y*M) b).toReal*
        Real.sqrt (hilbertSchmidtEnergy (M*X-X*M) b).toReal) := by
  have hφ1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hφ2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp hφ1).2
  obtain ⟨L,hL⟩ := realCompactSmooth_lipschitz (deriv (deriv φ)) hcφ.deriv.deriv hφ2
  refine ⟨L,hL,?_⟩
  dsimp only
  let P := domainFourierProjection hs
  let M := P*boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop E t R e r 0)*P
  let X := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateProfileTop E t r j)*P
  let Y := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSlopeTop E t r j)*P
  have hMHS := actualScalar_compression_HS hs E t R e r b
  have hXY := scalarCoordinate_compressions_HS hs E t r j b
  have hP := domainFourierProjection_isSelfAdjoint hs
  have hM : IsSelfAdjoint M := (liftedInterpolationMultiplier_isSelfAdjoint E t R e r 0).conjugate_self hP
  have hX : IsSelfAdjoint X := (scalarCoordinateProfile_multiplier_isSelfAdjoint E t r j).conjugate_self hP
  have hY : IsSelfAdjoint Y := (scalarCoordinateSlope_multiplier_isSelfAdjoint E t r j).conjugate_self hP
  have hMc : IsCompactOperator M := isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b hMHS
  refine ⟨hMc,hM,?_⟩
  obtain ⟨x,hx⟩ := hφ1.continuous.norm.exists_forall_ge_of_hasCompactSupport hcφ.deriv.norm
  have hb : ∀ z,|deriv φ z| ≤ ‖deriv φ x‖ := by
    intro z
    simpa only [Real.norm_eq_abs] using hx z
  set_option backward.isDefEq.respectTransparency false in
    exact compact_divided_trace_minus_cfc_bound M X Y hMc hM hX hY
      (fun z => (hφ1.differentiable (by simp) z).hasDerivAt) hL hb b hXY.1 hXY.2
      (hs_commutator_lt_top M X b hXY.1) (hs_commutator_lt_top M Y b hXY.2)

end HighDimPolya

end
end
