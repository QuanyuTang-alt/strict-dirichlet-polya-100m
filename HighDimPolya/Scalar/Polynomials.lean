/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Scalar.Differentiation
import Mathlib.Tactic

/-! # Polynomial approximation of the trace derivatives -/

/-! ## Multiplication and product traces in the HS column topology

The product reconstructs the product of the represented operators.
The trace is the real inner product with the adjoint columns.
These maps are used to differentiate polynomial CFC along the actual
scalar compression paths; no trace or differentiation estimate is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

lemma columnOperator_apply_basis (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,H)) (i : ι) :
    columnOperator b x (b i)=x i := by
  classical
  rw [columnOperator_apply,tsum_eq_single i]
  · rw [inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
    simp
  · intro j hj
    rw [b.orthonormal.inner_eq_zero hj,zero_smul]

lemma columnOperator_injective (b : HilbertBasis ι ℂ H) :
    Function.Injective (columnOperator b : ℓ²(ι,H) → H →L[ℂ] H) := by
  intro x y h
  apply lp.ext
  funext i
  simpa only [columnOperator_apply_basis] using
    congrArg (fun A : H →L[ℂ] H => A (b i)) h

lemma columnOperator_energy (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,H)) :
    hilbertSchmidtEnergy (columnOperator b x) b=ENNReal.ofReal (‖x‖^2) := by
  have hs : Summable (fun i => ‖x i‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (p := 2) (by norm_num) x).summable
  have he : (∑' i,‖x i‖^2)=‖x‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (p := 2) (by norm_num) x).tsum_eq
  simp only [hilbertSchmidtEnergy,columnOperator_apply_basis]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs,he]

lemma columnOperator_HS (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,H)) :
    hilbertSchmidtEnergy (columnOperator b x) b < ⊤ := by
  rw [columnOperator_energy]
  exact ENNReal.ofReal_lt_top

lemma columnOperator_norm_le (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,H)) :
    ‖columnOperator b x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (columnOperator b x) (norm_nonneg _)
  intro v
  exact columnSeries_bound b x v

def hsColumnProduct (b : HilbertBasis ι ℂ H) (x y : ℓ²(ι,H)) : ℓ²(ι,H) :=
  hsOperatorColumns (columnOperator b x*columnOperator b y) b
    ((hilbertSchmidtEnergy_comp_left (columnOperator b x) (columnOperator b y) b).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (columnOperator_HS b y)))

lemma hsColumnProduct_apply (b : HilbertBasis ι ℂ H) (x y : ℓ²(ι,H)) (i : ι) :
    hsColumnProduct b x y i=columnOperator b x (y i) := by
  change columnOperator b x (columnOperator b y (b i))=_
  rw [columnOperator_apply_basis]

lemma columnOperator_product (b : HilbertBasis ι ℂ H) (x y : ℓ²(ι,H)) :
    columnOperator b (hsColumnProduct b x y)=columnOperator b x*columnOperator b y :=
  columnOperator_hsOperatorColumns _ b _

lemma hsColumnProduct_norm_le (b : HilbertBasis ι ℂ H) (x y : ℓ²(ι,H)) :
    ‖hsColumnProduct b x y‖ ≤ ‖x‖*‖y‖ := by
  have h := hilbertSchmidtEnergy_comp_left (columnOperator b x) (columnOperator b y) b
  change hilbertSchmidtEnergy (columnOperator b x*columnOperator b y) b ≤ _ at h
  rw [← columnOperator_product,columnOperator_energy,columnOperator_energy,
    ← ENNReal.ofReal_mul (sq_nonneg _)] at h
  have hr := (ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ ‖columnOperator b x‖^2*‖y‖^2)).mp h
  have hn := columnOperator_norm_le b x
  have hp : 0 ≤ ‖x‖*‖y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg ‖y‖)
  nlinarith only [hr,hsq,hp,norm_nonneg (hsColumnProduct b x y)]

/-- A bounded bilinear multiplication in the HS column space. -/
def hsColumnMul (b : HilbertBasis ι ℂ H) :
    ℓ²(ι,H) →L[ℝ] ℓ²(ι,H) →L[ℝ] ℓ²(ι,H) :=
  LinearMap.mkContinuous₂
    { toFun x :=
        { toFun := hsColumnProduct b x
          map_add' y z := by
            apply lp.ext
            funext i
            simp only [hsColumnProduct_apply,FunLike.coe_add,Pi.add_apply,map_add]
          map_smul' c y := by
            apply lp.ext
            funext i
            change hsColumnProduct b x (c • y) i=c • hsColumnProduct b x y i
            rw [hsColumnProduct_apply,hsColumnProduct_apply,FunLike.coe_smul,Pi.smul_apply]
            exact (columnOperator b x).map_smul_of_tower c (y i) }
      map_add' x y := by
        apply LinearMap.ext
        intro z
        apply lp.ext
        funext i
        change hsColumnProduct b (x+y) z i=hsColumnProduct b x z i+hsColumnProduct b y z i
        simp only [hsColumnProduct_apply,map_add,add_apply]
      map_smul' c x := by
        apply LinearMap.ext
        intro y
        apply lp.ext
        funext i
        change hsColumnProduct b (c • x) y i=c • hsColumnProduct b x y i
        rw [hsColumnProduct_apply,hsColumnProduct_apply,
          (columnOperator b).map_smul_of_tower,_root_.smul_apply] }
    1 (fun x y => by rw [one_mul]; exact hsColumnProduct_norm_le b x y)

lemma hsColumnMul_apply (b : HilbertBasis ι ℂ H) (x y : ℓ²(ι,H)) :
    hsColumnMul b x y=hsColumnProduct b x y := rfl

lemma hsColumnProduct_hasDerivAt (b : HilbertBasis ι ℂ H)
    {x y : ℝ → ℓ²(ι,H)} {x' y' : ℓ²(ι,H)} {u : ℝ}
    (hx : HasDerivAt x x' u) (hy : HasDerivAt y y' u) :
    HasDerivAt (fun v => hsColumnProduct b (x v) (y v))
      (hsColumnProduct b x' (y u)+hsColumnProduct b (x u) y') u := by
  simpa only [hsColumnMul_apply,add_comm] using
    (hsColumnMul b).hasDerivAt_of_bilinear (fun _ => hx) (fun _ => hy)

def hsColumnAdjoint (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,H)) : ℓ²(ι,H) :=
  hsOperatorColumns (adjoint (columnOperator b x)) b (by
    rw [hilbertSchmidtEnergy_adjoint]
    exact columnOperator_HS b x)

lemma columnOperator_columnAdjoint (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,H)) :
    columnOperator b (hsColumnAdjoint b x)=adjoint (columnOperator b x) :=
  columnOperator_hsOperatorColumns _ b _

lemma hsColumnAdjoint_norm (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,H)) :
    ‖hsColumnAdjoint b x‖=‖x‖ := by
  have h := hsOperatorColumns_norm_sq (adjoint (columnOperator b x)) b
    (by rw [hilbertSchmidtEnergy_adjoint]; exact columnOperator_HS b x)
  change ‖hsColumnAdjoint b x‖^2=
    (hilbertSchmidtEnergy (adjoint (columnOperator b x)) b).toReal at h
  rw [hilbertSchmidtEnergy_adjoint,columnOperator_energy,
    ENNReal.toReal_ofReal (sq_nonneg _)] at h
  nlinarith only [h,norm_nonneg (hsColumnAdjoint b x),norm_nonneg x]

def hsColumnAdjointMap (b : HilbertBasis ι ℂ H) : ℓ²(ι,H) →L[ℝ] ℓ²(ι,H) :=
  ({ toFun := hsColumnAdjoint b
     map_add' := fun x y => by
       apply columnOperator_injective b
       simp only [columnOperator_columnAdjoint,map_add]
     map_smul' := fun c x => by
       apply columnOperator_injective b
       rw [columnOperator_columnAdjoint,(columnOperator b).map_smul_of_tower,
         (columnOperator b).map_smul_of_tower,columnOperator_columnAdjoint]
       change adjoint (c • columnOperator b x)=c • adjoint (columnOperator b x)
       rw [← IsScalarTower.algebraMap_smul ℂ c (columnOperator b x),
         ← IsScalarTower.algebraMap_smul ℂ c (adjoint (columnOperator b x)),
         map_smulₛₗ]
       change (starRingEnd ℂ) (c:ℂ) • adjoint (columnOperator b x)=
         (c:ℂ) • adjoint (columnOperator b x)
       rw [Complex.conj_ofReal] } :
    ℓ²(ι,H) →ₗ[ℝ] ℓ²(ι,H)).mkContinuous 1 (fun x => by
      change ‖hsColumnAdjoint b x‖ ≤ 1*‖x‖
      rw [one_mul,hsColumnAdjoint_norm])

def hsColumnTrace (b : HilbertBasis ι ℂ H) (x y : ℓ²(ι,H)) : ℂ :=
  ⟪hsColumnAdjoint b x,y⟫_ℂ

lemma hsColumnTrace_real_smul_left (b : HilbertBasis ι ℂ H)
    (x y : ℓ²(ι,H)) (c : ℝ) :
    hsColumnTrace b (c • x) y=(c:ℂ)*hsColumnTrace b x y := by
  have he : hsColumnAdjoint b (c • x)=c • hsColumnAdjoint b x :=
    (hsColumnAdjointMap b).map_smul c x
  rw [hsColumnTrace,he,← IsScalarTower.algebraMap_smul ℂ c,inner_smul_left]
  change (starRingEnd ℂ) (c:ℂ)*_=_
  rw [Complex.conj_ofReal]
  rfl

lemma hsColumnTrace_eq (b : HilbertBasis ι ℂ H) (x y : ℓ²(ι,H)) :
    hsColumnTrace b x y=
      ∑' i,⟪b i,(columnOperator b x*columnOperator b y) (b i)⟫_ℂ := by
  rw [hsColumnTrace,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  change ⟪adjoint (columnOperator b x) (b i),y i⟫_ℂ=_
  rw [adjoint_inner_left]
  change ⟪b i,columnOperator b x (y i)⟫_ℂ=
    ⟪b i,columnOperator b x (columnOperator b y (b i))⟫_ℂ
  rw [columnOperator_apply_basis]

lemma hsColumnTrace_hasDerivAt (b : HilbertBasis ι ℂ H)
    {x y : ℝ → ℓ²(ι,H)} {x' y' : ℓ²(ι,H)} {u : ℝ}
    (hx : HasDerivAt x x' u) (hy : HasDerivAt y y' u) :
    HasDerivAt (fun v => hsColumnTrace b (x v) (y v))
      (hsColumnTrace b x' (y u)+hsColumnTrace b (x u) y') u := by
  have ha := (hsColumnAdjointMap b).hasFDerivAt.comp_hasDerivAt u hx
  change HasDerivAt (fun v => hsColumnAdjoint b (x v)) (hsColumnAdjoint b x') u at ha
  have ht := ha.inner ℂ hy
  change HasDerivAt (fun v => hsColumnTrace b (x v) (y v))
    (hsColumnTrace b (x u) y'+hsColumnTrace b x' (y u)) u at ht
  simpa only [add_comm] using ht

end HighDimPolya

end
end

/-! ## Polynomial CFC differentiation in Hilbert–Schmidt topology

Only the constant term is subtracted, as required in infinite dimension.
The differential entries use the complete compact eigenbasis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Polynomial
open scoped InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

def hsPositivePower (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,H)) : ℕ → ℓ²(ι,H)
  | 0 => x
  | n+1 => hsColumnProduct b x (hsPositivePower b x n)

def hsPositiveDifferential (b : HilbertBasis ι ℂ H) (x y : ℓ²(ι,H)) : ℕ → ℓ²(ι,H)
  | 0 => y
  | n+1 => hsColumnProduct b y (hsPositivePower b x n)+
      hsColumnProduct b x (hsPositiveDifferential b x y n)

lemma columnOperator_positivePower (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,H)) (n : ℕ) :
    columnOperator b (hsPositivePower b x n)=(columnOperator b x)^(n+1) := by
  induction n with
  | zero => simp [hsPositivePower]
  | succ n hn =>
      rw [hsPositivePower,columnOperator_product,hn]
      exact (pow_succ' _ _).symm

lemma hsPositivePower_hasDerivAt (b : HilbertBasis ι ℂ H)
    {x : ℝ → ℓ²(ι,H)} {y : ℓ²(ι,H)} {u : ℝ} (hx : HasDerivAt x y u) (n : ℕ) :
    HasDerivAt (fun v => hsPositivePower b (x v) n)
      (hsPositiveDifferential b (x u) y n) u := by
  induction n with
  | zero => exact hx
  | succ n hn => exact hsColumnProduct_hasDerivAt b hx hn

def hsReducedPower (b : HilbertBasis ι ℂ H) (x : ℓ²(ι,H)) : ℕ → ℓ²(ι,H)
  | 0 => 0
  | n+1 => hsPositivePower b x n

def hsReducedDifferential (b : HilbertBasis ι ℂ H) (x y : ℓ²(ι,H)) : ℕ → ℓ²(ι,H)
  | 0 => 0
  | n+1 => hsPositiveDifferential b x y n

def hsPolynomial (b : HilbertBasis ι ℂ H) (p : ℝ[X]) (x : ℓ²(ι,H)) : ℓ²(ι,H) :=
  p.sum (fun n c => c • hsReducedPower b x n)

def hsPolynomialDifferential (b : HilbertBasis ι ℂ H) (p : ℝ[X])
    (x y : ℓ²(ι,H)) : ℓ²(ι,H) :=
  p.sum (fun n c => c • hsReducedDifferential b x y n)

lemma hsPositiveDifferential_real_smul (b : HilbertBasis ι ℂ H)
    (x y : ℓ²(ι,H)) (c : ℝ) (n : ℕ) :
    hsPositiveDifferential b x (c • y) n=c • hsPositiveDifferential b x y n := by
  induction n with
  | zero => rfl
  | succ n hn =>
      change hsColumnMul b (c • y) (hsPositivePower b x n)+
        hsColumnMul b x (hsPositiveDifferential b x (c • y) n)=_
      rw [hn,map_smul,_root_.smul_apply,map_smul,← smul_add]
      rfl

lemma hsPolynomialDifferential_real_smul (b : HilbertBasis ι ℂ H) (p : ℝ[X])
    (x y : ℓ²(ι,H)) (c : ℝ) :
    hsPolynomialDifferential b p x (c • y)=c • hsPolynomialDifferential b p x y := by
  have he (n : ℕ) : hsReducedDifferential b x (c • y) n=c • hsReducedDifferential b x y n := by
    cases n with
    | zero => simp [hsReducedDifferential]
    | succ n => exact hsPositiveDifferential_real_smul b x y c n
  simp only [hsPolynomialDifferential,Polynomial.sum_def,he,smul_comm _ c,Finset.smul_sum]

lemma hsPolynomial_add (b : HilbertBasis ι ℂ H) (p q : ℝ[X]) (x : ℓ²(ι,H)) :
    hsPolynomial b (p+q) x=hsPolynomial b p x+hsPolynomial b q x := by
  exact Polynomial.sum_add_index _ _ _ (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

lemma hsPolynomialDifferential_add (b : HilbertBasis ι ℂ H) (p q : ℝ[X])
    (x y : ℓ²(ι,H)) :
    hsPolynomialDifferential b (p+q) x y=
      hsPolynomialDifferential b p x y+hsPolynomialDifferential b q x y := by
  exact Polynomial.sum_add_index _ _ _ (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

lemma hsPolynomial_monomial (b : HilbertBasis ι ℂ H) (n : ℕ) (c : ℝ) (x : ℓ²(ι,H)) :
    hsPolynomial b (monomial n c) x=c • hsReducedPower b x n :=
  Polynomial.sum_monomial_index _ _ (zero_smul _ _)

lemma hsPolynomialDifferential_monomial (b : HilbertBasis ι ℂ H)
    (n : ℕ) (c : ℝ) (x y : ℓ²(ι,H)) :
    hsPolynomialDifferential b (monomial n c) x y=c • hsReducedDifferential b x y n :=
  Polynomial.sum_monomial_index _ _ (zero_smul _ _)

/-- The polynomial is differentiated in HS norm, not just operator norm. -/
theorem hsPolynomial_hasDerivAt (b : HilbertBasis ι ℂ H) (p : ℝ[X])
    {x : ℝ → ℓ²(ι,H)} {y : ℓ²(ι,H)} {u : ℝ} (hx : HasDerivAt x y u) :
    HasDerivAt (fun v => hsPolynomial b p (x v))
      (hsPolynomialDifferential b p (x u) y) u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      have ht := hp.add hq
      change HasDerivAt (fun v => hsPolynomial b p (x v)+hsPolynomial b q (x v))
        (hsPolynomialDifferential b p (x u) y+hsPolynomialDifferential b q (x u) y) u at ht
      simpa only [hsPolynomial_add,hsPolynomialDifferential_add] using ht
  | monomial n c =>
      simp only [hsPolynomial_monomial,hsPolynomialDifferential_monomial]
      cases n with
      | zero => simpa only [hsReducedPower,hsReducedDifferential,smul_zero] using
          hasDerivAt_const u (0 : ℓ²(ι,H))
      | succ n => exact (hsPositivePower_hasDerivAt b hx n).const_smul c

lemma columnOperator_polynomial (b : HilbertBasis ι ℂ H) (p : ℝ[X]) (x : ℓ²(ι,H)) :
    columnOperator b (hsPolynomial b p x)=
      aeval (columnOperator b x) p-p.eval 0 • (1 : H →L[ℂ] H) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [hsPolynomial_add,map_add,hp,hq,map_add,eval_add,add_smul]
      abel
  | monomial n c =>
      rw [hsPolynomial_monomial,(columnOperator b).map_smul_of_tower]
      cases n with
      | zero =>
          simp only [hsReducedPower,map_zero,smul_zero,aeval_monomial,eval_monomial,
            pow_zero,mul_one]
          rw [Algebra.algebraMap_eq_smul_one,sub_self]
      | succ n =>
          rw [hsReducedPower,columnOperator_positivePower,aeval_monomial,eval_monomial]
          simp only [zero_pow (Nat.succ_ne_zero _),mul_zero,zero_smul,sub_zero,
            Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]

def positivePowerCoefficient : ℕ → ℝ → ℝ → ℝ
  | 0,_,_ => 1
  | n+1,x,y => y^(n+1)+x*positivePowerCoefficient n x y

lemma positivePowerCoefficient_mul (n : ℕ) (x y : ℝ) :
    (x-y)*positivePowerCoefficient n x y=x^(n+1)-y^(n+1) := by
  induction n with
  | zero => simp [positivePowerCoefficient]
  | succ n hn =>
      rw [positivePowerCoefficient]
      calc
        _ = (x-y)*y^(n+1)+x*((x-y)*positivePowerCoefficient n x y) := by ring
        _ = _ := by rw [hn,pow_succ,pow_succ]; ring

lemma positivePowerCoefficient_self (n : ℕ) (x : ℝ) :
    positivePowerCoefficient n x x=(n+1)*x^n := by
  induction n with
  | zero => simp [positivePowerCoefficient]
  | succ n hn => rw [positivePowerCoefficient,hn,pow_succ]; push_cast; ring

lemma positivePowerCoefficient_divided (n : ℕ) (x y : ℝ) :
    positivePowerCoefficient n x y=
      scalarDividedDifference (fun z => (n+1)*z^n) x y := by
  by_cases hxy : x=y
  · rw [hxy,scalarDividedDifference_self,positivePowerCoefficient_self]
  · have hd (z : ℝ) : HasDerivAt (fun v : ℝ => v^(n+1)) ((n+1)*z^n) z := by
      simpa only [Nat.add_sub_cancel,mul_one,Nat.cast_add,Nat.cast_one] using
        hasDerivAt_pow (n+1) z
    rw [scalarDividedDifference_eq_quotient hd (by fun_prop) hxy]
    apply (eq_div_iff (sub_ne_zero.mpr hxy)).mpr
    simpa only [mul_comm] using positivePowerCoefficient_mul n x y

lemma hsPositiveDifferential_entry (b : HilbertBasis ι ℂ H) (x y : ℓ²(ι,H))
    (hM : IsSelfAdjoint (columnOperator b x)) {μ ν : ℝ} {v w : H}
    (hv : columnOperator b x v=(μ:ℂ) • v)
    (hw : columnOperator b x w=(ν:ℂ) • w) (n : ℕ) :
    ⟪v,columnOperator b (hsPositiveDifferential b x y n) w⟫_ℂ=
      (positivePowerCoefficient n μ ν:ℂ)*⟪v,columnOperator b y w⟫_ℂ := by
  induction n with
  | zero => simp [hsPositiveDifferential,positivePowerCoefficient]
  | succ n hn =>
      have hpall (k : ℕ) : ((columnOperator b x)^k) w=(ν^k:ℂ) • w := by
        induction k with
        | zero => simp
        | succ k hk =>
            rw [pow_succ']
            change columnOperator b x (((columnOperator b x)^k) w)=_
            rw [hk,map_smul,hw,smul_smul,pow_succ]
      have hp := hpall (n+1)
      rw [hsPositiveDifferential,map_add,columnOperator_product,columnOperator_product,
        columnOperator_positivePower]
      change ⟪v,columnOperator b y (((columnOperator b x)^(n+1)) w)+
        columnOperator b x (columnOperator b (hsPositiveDifferential b x y n) w)⟫_ℂ=_
      rw [inner_add_right,hp,map_smul,inner_smul_right,
        selfAdjoint_eigen_left_entry _ hM hv (Complex.conj_ofReal _),hn,
        positivePowerCoefficient]
      push_cast
      ring

lemma scalarDividedDifference_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x y : ℝ) :
    scalarDividedDifference (fun z => f z+g z) x y=
      scalarDividedDifference f x y+scalarDividedDifference g x y := by
  exact intervalIntegral.integral_add
    ((hf.comp (by fun_prop)).intervalIntegrable 0 1)
    ((hg.comp (by fun_prop)).intervalIntegrable 0 1)

lemma scalarDividedDifference_real_mul (f : ℝ → ℝ) (c x y : ℝ) :
    scalarDividedDifference (fun z => c*f z) x y=c*scalarDividedDifference f x y :=
  intervalIntegral.integral_const_mul _ _

/-- Every polynomial differential has the divided-difference
matrix entries, including at repeated eigenvalues. -/
theorem hsPolynomialDifferential_entry (b : HilbertBasis ι ℂ H) (p : ℝ[X])
    (x y : ℓ²(ι,H)) (hM : IsSelfAdjoint (columnOperator b x))
    {μ ν : ℝ} {v w : H}
    (hv : columnOperator b x v=(μ:ℂ) • v)
    (hw : columnOperator b x w=(ν:ℂ) • w) :
    ⟪v,columnOperator b (hsPolynomialDifferential b p x y) w⟫_ℂ=
      (scalarDividedDifference p.derivative.eval μ ν:ℂ)*⟪v,columnOperator b y w⟫_ℂ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [hsPolynomialDifferential_add,map_add,add_apply,inner_add_right,derivative_add]
      have he : (p.derivative+q.derivative).eval=fun z =>
        p.derivative.eval z+q.derivative.eval z := by ext z; exact eval_add
      rw [he,scalarDividedDifference_add p.derivative.continuous q.derivative.continuous,
        hp,hq,Complex.ofReal_add,add_mul]
  | monomial n c =>
      rw [hsPolynomialDifferential_monomial,(columnOperator b).map_smul_of_tower,
        _root_.smul_apply,← IsScalarTower.algebraMap_smul ℂ c,inner_smul_right]
      cases n with
      | zero =>
          simp [hsReducedDifferential,scalarDividedDifference]
      | succ n =>
          change (c:ℂ)*⟪v,columnOperator b (hsPositiveDifferential b x y n) w⟫_ℂ=_
          rw [hsPositiveDifferential_entry b x y hM hv hw,
            positivePowerCoefficient_divided]
          have he : (monomial (n+1) c).derivative.eval=fun z => c*((n+1)*z^n) := by
            ext z
            simp only [derivative_monomial,eval_monomial,Nat.add_sub_cancel,Nat.cast_add,
              Nat.cast_one]
            ring
          simp only [he,scalarDividedDifference_real_mul,Complex.ofReal_mul]
          ring

end HighDimPolya

end
end

/-! ## The polynomial CFC product-trace derivative

The complete divided-difference series is absolutely convergent and is
the derivative. The constant term is explicitly subtracted.
The smooth CFC extension is separate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Polynomial
open scoped InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

lemma hsColumnTrace_basis (b : HilbertBasis ι ℂ H) (x y : ℓ²(ι,H))
    {κ : Type*} (a : HilbertBasis κ ℂ H) :
    hsColumnTrace b x y=
      ∑' i,⟪a i,(columnOperator b x*columnOperator b y) (a i)⟫_ℂ := by
  have ha : hilbertSchmidtEnergy (adjoint (columnOperator b x)) b < ⊤ := by
    rw [hilbertSchmidtEnergy_adjoint]
    exact columnOperator_HS b x
  have h := hsProductTrace_basis_independent (adjoint (columnOperator b x))
    (columnOperator b y) b a ha (columnOperator_HS b y)
  change (∑' i,⟪adjoint (columnOperator b x) (b i),columnOperator b y (b i)⟫_ℂ)=
    ∑' i,⟪adjoint (columnOperator b x) (a i),columnOperator b y (a i)⟫_ℂ at h
  simp only [adjoint_inner_left] at h
  exact (hsColumnTrace_eq b x y).trans h

theorem hsPolynomialDifferential_trace (b : HilbertBasis ι ℂ H) (p : ℝ[X])
    (x y z : ℓ²(ι,H)) (hM : IsSelfAdjoint (columnOperator b x)) :
    let M := columnOperator b x
    let Y := columnOperator b y
    let X := columnOperator b z
    ∃ hc : IsCompactOperator M,
    Summable (fun q : CompactEigenIndex M×CompactEigenIndex M =>
      ‖spectralDividedProductEntry M X Y hc hM p.derivative.eval q‖) ∧
    hsColumnTrace b (hsPolynomialDifferential b p x y) z=
      ∑' q : CompactEigenIndex M×CompactEigenIndex M,
        spectralDividedProductEntry M X Y hc hM p.derivative.eval q := by
  dsimp only
  let M := columnOperator b x
  let Y := columnOperator b y
  let X := columnOperator b z
  let D := columnOperator b (hsPolynomialDifferential b p x y)
  have hc : IsCompactOperator M := columnOperator_compact b x
  let a := compactEigenbasis M hc hM
  have hD : hilbertSchmidtEnergy D a < ⊤ := by
    rw [← hilbertSchmidtEnergy_basis_independent D b a]
    exact columnOperator_HS b _
  have hX : hilbertSchmidtEnergy X a < ⊤ := by
    rw [← hilbertSchmidtEnergy_basis_independent X b a]
    exact columnOperator_HS b z
  have he (i j : CompactEigenIndex M) :
      ⟪a i,D (a j)⟫_ℂ*⟪a j,X (a i)⟫_ℂ=
        spectralDividedProductEntry M X Y hc hM p.derivative.eval (i,j) := by
    have hi : M (a i)=(i.1.re:ℂ) • a i := by
      exact (compactEigenbasis_eigen M hc hM i).trans
        (congrArg (fun c : ℂ => c • a i)
          (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj M hc hM i)).symm)
    have hj : M (a j)=(j.1.re:ℂ) • a j := by
      exact (compactEigenbasis_eigen M hc hM j).trans
        (congrArg (fun c : ℂ => c • a j)
          (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj M hc hM j)).symm)
    rw [hsPolynomialDifferential_entry b p x y hM hi hj]
    rfl
  have hn := (hs_matrix_product_absolute_bound D X a hD hX).1
  have hs : Summable (fun q : CompactEigenIndex M×CompactEigenIndex M =>
      ⟪a q.1,D (a q.2)⟫_ℂ*⟪a q.2,X (a q.1)⟫_ℂ) :=
    .of_norm (by simpa only [norm_mul] using hn)
  refine ⟨hc,?_,?_⟩
  · change Summable (fun q : CompactEigenIndex M×CompactEigenIndex M =>
      ‖spectralDividedProductEntry M X Y hc hM p.derivative.eval q‖)
    exact hs.norm.congr (fun q => congrArg norm (he q.1 q.2))
  · rw [hsColumnTrace_basis b _ z a]
    change (∑' i,⟪a i,(D*X) (a i)⟫_ℂ)=_
    calc
      _ = ∑' i,∑' j,⟪a i,D (a j)⟫_ℂ*⟪a j,X (a i)⟫_ℂ := by
        apply tsum_congr
        intro i
        change ⟪a i,D (X (a i))⟫_ℂ=_
        have hh := a.tsum_inner_mul_inner (adjoint D (a i)) (X (a i))
        simpa only [adjoint_inner_left] using hh.symm
      _ = ∑' q : CompactEigenIndex M×CompactEigenIndex M,
        ⟪a q.1,D (a q.2)⟫_ℂ*⟪a q.2,X (a q.1)⟫_ℂ := hs.tsum_prod.symm
      _ = _ := tsum_congr fun q => he q.1 q.2

/-- The derivative of the polynomial CFC product trace. The two
summands arise from the two HS paths. -/
theorem polynomial_cfc_product_trace_hasDerivAt (b : HilbertBasis ι ℂ H) (p : ℝ[X])
    {x z : ℝ → ℓ²(ι,H)} {y w : ℓ²(ι,H)} {u : ℝ}
    (hx : HasDerivAt x y u) (hz : HasDerivAt z w u)
    (hM : ∀ v,IsSelfAdjoint (columnOperator b (x v))) :
    HasDerivAt (fun v => ∑' i,⟪b i,
      ((cfc (p := IsSelfAdjoint) p.eval (columnOperator b (x v))-
        p.eval 0 • (1 : H →L[ℂ] H))*columnOperator b (z v)) (b i)⟫_ℂ)
      (hsColumnTrace b (hsPolynomialDifferential b p (x u) y) (z u)+
        hsColumnTrace b (hsPolynomial b p (x u)) w) u := by
  have ht := hsColumnTrace_hasDerivAt b (hsPolynomial_hasDerivAt b p hx) hz
  have he (v : ℝ) : hsColumnTrace b (hsPolynomial b p (x v)) (z v)=
      ∑' i,⟪b i,
        ((cfc (p := IsSelfAdjoint) p.eval (columnOperator b (x v))-
          p.eval 0 • (1 : H →L[ℂ] H))*columnOperator b (z v)) (b i)⟫_ℂ := by
    rw [hsColumnTrace_eq,columnOperator_polynomial,cfc_polynomial p _ (hM v)]
  simpa only [he] using ht

end HighDimPolya

end
end

/-! ## Simultaneous translation identity for polynomial tests

We use the operators M, X_j, Y_j and the square-slope compression.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Polynomial
open scoped InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false

local instance (d : ℕ) : ContinuousFunctionalCalculus ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

theorem actualScalar_polynomial_product_trace_translation {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) (j : Fin d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (p : ℝ[X]) (hp : p.eval 0=0) :
    let P := domainFourierProjection hs
    let M (v : Ambient d) := P*boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop E t R e v 0)*P
    let X (v : Ambient d) := P*boundedMultiplier (angularFrequencyMeasure d)
      (scalarCoordinateProfileTop E t v j)*P
    Summable (fun i => ‖⟪b i,(cfc (p := IsSelfAdjoint) p.eval (M r)*X r) (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,(cfc (p := IsSelfAdjoint) p.eval (M r)*X r) (b i)⟫_ℂ)=
      ∑' i,⟪b i,(cfc (p := IsSelfAdjoint) p.eval (M 0)*X 0) (b i)⟫_ℂ := by
  dsimp only
  let P := domainFourierProjection hs
  let M (v : Ambient d) := P*boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop E t R e v 0)*P
  let X (v : Ambient d) := P*boundedMultiplier (angularFrequencyMeasure d)
    (scalarCoordinateProfileTop E t v j)*P
  let U := frequencyTranslationEquiv d r
  have hM : IsSelfAdjoint (M 0) :=
    (liftedInterpolationMultiplier_isSelfAdjoint E t R e 0 0).conjugate_self
      (domainFourierProjection_isSelfAdjoint hs)
  let x := scalarL2CompressionColumns hs b (scalarProfileTwo E t 0)
  have hx : columnOperator b x=M 0 :=
    actualScalarCompression_columns_operator hs b E t R e 0
  have hF : hilbertSchmidtEnergy (cfc (p := IsSelfAdjoint) p.eval (M 0)) b < ⊤ := by
    have he := columnOperator_polynomial b p x
    rw [hx,← cfc_polynomial p _ hM,hp,zero_smul,sub_zero] at he
    rw [← he]
    exact columnOperator_HS b _
  have hX := (scalarCoordinate_compressions_HS hs E t 0 j b).1
  have hMr : M r=U.conjStarAlgEquiv (M 0) := by
    change P*boundedMultiplier _ _*P=_
    rw [scalarProfileTop_eq_translation]
    exact translatedFrequencyCompression_eq_conjugate hs r _
  have hXr : X r=U.conjStarAlgEquiv (X 0) := by
    change P*boundedMultiplier _ _*P=_
    rw [scalarCoordinateProfileTop_eq_translation]
    exact translatedFrequencyCompression_eq_conjugate hs r _
  change Summable (fun i => ‖⟪b i,(cfc (p := IsSelfAdjoint) p.eval (M r)*X r) (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,(cfc (p := IsSelfAdjoint) p.eval (M r)*X r) (b i)⟫_ℂ)=_
  rw [hMr,hXr,cfc_unitary_conjugate U (M 0) hM p.continuous,← map_mul]
  exact hilbertSchmidt_pair_trace_unitary_conjugate U _ _ b hF hX

set_option maxHeartbeats 1000000 in
/-- The polynomial simultaneous translation identity, with the true
full divided-difference double series and actual square-slope term. -/
theorem actualScalar_polynomial_translation_identity {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) (j : Fin d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (p : ℝ[X]) (hp : p.eval 0=0) :
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop E t R e r 0)*P
    let X := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateProfileTop E t r j)*P
    let Y := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSlopeTop E t r j)*P
    let Q := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSquareSlopeTop E t r j)*P
    ∃ hc : IsCompactOperator M,∃ hM : IsSelfAdjoint M,
    Summable (fun q : CompactEigenIndex M×CompactEigenIndex M =>
      ‖spectralDividedProductEntry M X Y hc hM p.derivative.eval q‖) ∧
    (2:ℂ)*(∑' q : CompactEigenIndex M×CompactEigenIndex M,
      spectralDividedProductEntry M X Y hc hM p.derivative.eval q)=
      ∑' i,⟪b i,(cfc (p := IsSelfAdjoint) p.eval M*(M-(2:ℝ) • Q)) (b i)⟫_ℂ := by
  dsimp only
  let v (z : ℝ) := r+z • EuclideanSpace.single j (1:ℝ)
  let x (z : ℝ) := scalarL2CompressionColumns hs b (scalarProfileTwo E t (v z))
  let z (u : ℝ) := scalarL2CompressionColumns hs b (scalarCoordinateProfileTwo E t (v u) j)
  let y := scalarL2CompressionColumns hs b (scalarCoordinateSlopeTwo E t r j)
  let q := scalarL2CompressionColumns hs b (scalarCoordinateSquareSlopeTwo E t r j)
  have hv : v 0=r := by simp [v]
  have hx : HasDerivAt x ((-2:ℝ) • y) 0 := by
    simpa only [x,y,v,zero_smul,add_zero] using
      actualScalarCompression_columns_hasDerivAt hs b E t r j 0
  have hz : HasDerivAt z (x 0-(2:ℝ) • q) 0 := by
    simpa only [x,z,q,v,zero_smul,add_zero] using
      actualScalarCoordinateCompression_columns_hasDerivAt hs b E t r j 0
  have hM (u : ℝ) : IsSelfAdjoint (columnOperator b (x u)) := by
    rw [actualScalarCompression_columns_operator hs b E t R e]
    exact (liftedInterpolationMultiplier_isSelfAdjoint E t R e (v u) 0).conjugate_self
      (domainFourierProjection_isSelfAdjoint hs)
  have ht := polynomial_cfc_product_trace_hasDerivAt b p hx hz hM
  have he (u : ℝ) :
      (∑' i,⟪b i,((cfc (p := IsSelfAdjoint) p.eval (columnOperator b (x u))-
        p.eval 0 • 1)*columnOperator b (z u)) (b i)⟫_ℂ)=
      ∑' i,⟪b i,(cfc (p := IsSelfAdjoint) p.eval
        (domainFourierProjection hs*boundedMultiplier (angularFrequencyMeasure d)
          (liftedInterpolationSymbolTop E t R e 0 0)*domainFourierProjection hs)*
        (domainFourierProjection hs*boundedMultiplier (angularFrequencyMeasure d)
          (scalarCoordinateProfileTop E t 0 j)*domainFourierProjection hs)) (b i)⟫_ℂ := by
    rw [hp,zero_smul,sub_zero,
      actualScalarCompression_columns_operator hs b E t R e,
      actualScalarCoordinateCompression_columns_operator]
    exact (actualScalar_polynomial_product_trace_translation hs E t R e (v u) j b p hp).2
  have ht0 := ht.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun u => (he u).symm))
  have hsum := ht0.unique (hasDerivAt_const 0 _)
  rw [hsPolynomialDifferential_real_smul,hsColumnTrace_real_smul_left] at hsum
  obtain ⟨hc,hsumDD,hDD⟩ := hsPolynomialDifferential_trace b p (x 0) y (z 0) (hM 0)
  rw [hDD] at hsum
  have hK := hsColumnTrace_eq b (hsPolynomial b p (x 0)) (x 0-(2:ℝ) • q)
  rw [columnOperator_polynomial,← cfc_polynomial p _ (hM 0),hp,zero_smul,sub_zero,
    map_sub,(columnOperator b).map_smul_of_tower] at hK
  rw [hK] at hsum
  have hcast : ((-2:ℝ):ℂ)=(-2:ℂ) := by
    rw [Complex.ofReal_neg]
    norm_num
  rw [hcast] at hsum
  have hx0 := actualScalarCompression_columns_operator hs b E t R e r
  have hz0 := actualScalarCoordinateCompression_columns_operator hs b E t r j
  have hy := actualScalarSlopeCompression_columns_operator hs b E t r j
  have hq := actualScalarSquareSlopeCompression_columns_operator hs b E t r j
  have hx0' : columnOperator b (x 0)=
      domainFourierProjection hs*boundedMultiplier (angularFrequencyMeasure d)
        (liftedInterpolationSymbolTop E t R e r 0)*domainFourierProjection hs := by
    simpa only [x,v,zero_smul,add_zero] using hx0
  have hz0' : columnOperator b (z 0)=
      domainFourierProjection hs*boundedMultiplier (angularFrequencyMeasure d)
        (scalarCoordinateProfileTop E t r j)*domainFourierProjection hs := by
    simpa only [z,v,zero_smul,add_zero] using hz0
  change columnOperator b y=_ at hy
  change columnOperator b q=_ at hq
  rw [← hx0',← hz0',← hy,← hq]
  refine ⟨hc,hM 0,hsumDD,?_⟩
  linear_combination -hsum

end HighDimPolya

end
end

/-! ## Normalized C¹ polynomial approximation on a spectral interval

Approximate the derivative first and take a polynomial primitive with
value zero at zero. The value error is proportional to |x|, including at
zero. The integral divided difference has the same derivative error.
These estimates pass the polynomial translation identity to C¹
tests without assuming a functional-calculus derivative.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Polynomial Set
set_option backward.isDefEq.respectTransparency false

lemma exists_normalized_polynomial_primitive (q : ℝ[X]) :
    ∃ p : ℝ[X], p.eval 0=0 ∧ p.derivative=q := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
      obtain ⟨p,hp,hdp⟩ := hq
      obtain ⟨s,hs,hds⟩ := hr
      exact ⟨p+s,by simp [hp,hs],by simp [hdp,hds]⟩
  | monomial n c =>
      refine ⟨monomial (n+1) (c/((n:ℝ)+1)),by simp,?_⟩
      rw [derivative_monomial_succ]
      congr 1
      field_simp

lemma scalarInterpolation_mem_Icc {a b x y u : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hu : u ∈ Icc (0:ℝ) 1) :
    y+u*(x-y) ∈ Icc a b := by
  constructor
  · nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hx.1),
      mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hy.1)]
  · nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hx.2),
      mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hy.2)]

lemma scalarDividedDifference_sub_bound_on {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {a b ε x y : ℝ}
    (hb : ∀ z ∈ Icc a b, |f z-g z| ≤ ε)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |scalarDividedDifference f x y-scalarDividedDifference g x y| ≤ ε := by
  have hi : scalarDividedDifference f x y-scalarDividedDifference g x y=
      ∫ u in (0:ℝ)..1, f (y+u*(x-y))-g (y+u*(x-y)) := by
    dsimp only [scalarDividedDifference]
    simpa only [Function.comp_apply] using (intervalIntegral.integral_sub
      ((hf.comp (by fun_prop : Continuous (fun u : ℝ => y+u*(x-y)))).intervalIntegrable 0 1)
      ((hg.comp (by fun_prop : Continuous (fun u : ℝ => y+u*(x-y)))).intervalIntegrable 0 1)).symm
  rw [hi]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := ε)
    (f := fun u => f (y+u*(x-y))-g (y+u*(x-y))) (fun u hu => by
      have hu' : u ∈ Icc (0:ℝ) 1 := by
        exact Ioc_subset_Icc_self (show u ∈ Ioc (0:ℝ) 1 from by simpa using hu)
      simpa only [Real.norm_eq_abs] using hb _
        (scalarInterpolation_mem_Icc hx hy hu'))
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using h

lemma scalar_normalized_value_error {f f' : ℝ → ℝ} (p : ℝ[X])
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (hf0 : f 0=0)
    (hp0 : p.eval 0=0) {a b ε x : ℝ}
    (h0 : (0:ℝ) ∈ Icc a b) (hx : x ∈ Icc a b)
    (hb : ∀ z ∈ Icc a b, |p.derivative.eval z-f' z| ≤ ε) :
    |p.eval x-f x| ≤ ε*|x| := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := x) (fun z _ => (p.hasDerivAt z).sub (hd z))
    ((p.derivative.continuous.sub hc).intervalIntegrable 0 x)
  change (∫ z in (0:ℝ)..x,p.derivative.eval z-f' z)=
    (p.eval x-f x)-(p.eval 0-f 0) at hi
  rw [hp0,hf0,sub_self,sub_zero] at hi
  rw [← hi]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := x) (C := ε)
    (f := fun z => p.derivative.eval z-f' z) (fun z hz => by
      simpa only [Real.norm_eq_abs] using hb _
        (uIcc_subset_Icc h0 hx (uIoc_subset_uIcc hz)))
  simpa only [Real.norm_eq_abs,sub_zero] using h

/-- C¹ approximation with the exact normalization needed in infinite
dimension. No spectral gap is required at zero. -/
theorem exists_normalized_C1_polynomial {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (hf0 : f 0=0)
    {a b ε : ℝ} (h0 : (0:ℝ) ∈ Icc a b) (hε : 0<ε) :
    ∃ p : ℝ[X], p.eval 0=0 ∧
      (∀ x ∈ Icc a b, |p.derivative.eval x-f' x| ≤ ε) ∧
      (∀ x ∈ Icc a b, |p.eval x-f x| ≤ ε*|x|) ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        |scalarDividedDifference p.derivative.eval x y-
          scalarDividedDifference f' x y| ≤ ε) := by
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn a b f' hc.continuousOn ε hε
  obtain ⟨p,hp0,hp⟩ := exists_normalized_polynomial_primitive q
  have hb : ∀ x ∈ Icc a b, |p.derivative.eval x-f' x| ≤ ε := by
    intro x hx
    rw [hp]
    exact (hq x hx).le
  exact ⟨p,hp0,hb,
    fun x hx => scalar_normalized_value_error p hd hc hf0 hp0 h0 hx hb,
    fun x hx y hy => scalarDividedDifference_sub_bound_on
      p.derivative.continuous hc hb hx hy⟩

end HighDimPolya

end
end

/-! ## Absolute trace estimates for fixed-operator C¹ approximation

The basis is the complete eigenbasis of the same compact
self-adjoint operator. Both kernels and all multiplicities are retained.
The bounds control literal convergent series before cancellation.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Set Polynomial
open scoped InnerProductSpace ENNReal Polynomial
set_option backward.isDefEq.respectTransparency false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

lemma compactEigenbasis_real_mem_interval (M : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M) (i : CompactEigenIndex M) :
    i.1.re ∈ Icc (-‖M‖) ‖M‖ := by
  exact abs_le.mp ((Complex.abs_re_le_norm i.1).trans (compactEigenbasis_norm M hc hM i))

lemma compactEigenbasis_column_norm (M : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M) (i : CompactEigenIndex M) :
    ‖M (compactEigenbasis M hc hM i)‖=|i.1.re| := by
  rw [compactEigenbasis_eigen,norm_smul,
    (compactEigenbasis M hc hM).orthonormal.norm_eq_one,mul_one]
  have hi := (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj M hc hM i)).symm
  rw [hi,Complex.norm_real,Real.norm_eq_abs]
  simp only [Complex.ofReal_re]

omit [CompleteSpace H] in
lemma hs_column_norm_product_summable {ι : Type*}
    (M A : H →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    (hM : hilbertSchmidtEnergy M b < ⊤) (hA : hilbertSchmidtEnergy A b < ⊤) :
    Summable (fun i => ‖M (b i)‖*‖A (b i)‖) := by
  apply ((hs_summable_columns M b hM).add (hs_summable_columns A b hA)).of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro i
  nlinarith only [sq_nonneg (‖M (b i)‖-‖A (b i)‖),
    mul_nonneg (norm_nonneg (M (b i))) (norm_nonneg (A (b i)))]

lemma compact_cfc_product_diagonal (M A : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f : ℝ → ℝ} (hf : Continuous f) (i : CompactEigenIndex M) :
    ⟪compactEigenbasis M hc hM i,
      (cfc (p := IsSelfAdjoint) f M*A) (compactEigenbasis M hc hM i)⟫_ℂ=
      (f i.1.re:ℂ)*⟪compactEigenbasis M hc hM i,A (compactEigenbasis M hc hM i)⟫_ℂ := by
  change ⟪compactEigenbasis M hc hM i,
    cfc (p := IsSelfAdjoint) f M (A (compactEigenbasis M hc hM i))⟫_ℂ=_
  exact selfAdjoint_eigen_left_entry _ (cfc_predicate f M)
    (cfc_real_selfAdjoint_eigen M hM (compactEigenbasis_eigen M hc hM i)
      ((compactEigenbasis M hc hM).orthonormal.ne_zero i) hf) (Complex.conj_ofReal _)
      (A (compactEigenbasis M hc hM i))

lemma compact_cfc_product_diagonal_norm_le (M A : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ x ∈ Icc (-‖M‖) ‖M‖, |f x| ≤ C*|x|) (i : CompactEigenIndex M) :
    ‖⟪compactEigenbasis M hc hM i,
      (cfc (p := IsSelfAdjoint) f M*A) (compactEigenbasis M hc hM i)⟫_ℂ‖ ≤
      C*(‖M (compactEigenbasis M hc hM i)‖*‖A (compactEigenbasis M hc hM i)‖) := by
  rw [compact_cfc_product_diagonal M A hc hM hf,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    compactEigenbasis_column_norm]
  have hv : ‖⟪compactEigenbasis M hc hM i,A (compactEigenbasis M hc hM i)⟫_ℂ‖ ≤
      ‖A (compactEigenbasis M hc hM i)‖ := by
    simpa only [(compactEigenbasis M hc hM).orthonormal.norm_eq_one,one_mul] using
      norm_inner_le_norm (compactEigenbasis M hc hM i) (A (compactEigenbasis M hc hM i))
  calc
    _ ≤ (C*|i.1.re|)*‖A (compactEigenbasis M hc hM i)‖ :=
      (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hb _ (compactEigenbasis_real_mem_interval M hc hM i))
          (norm_nonneg _))
    _ = _ := by ring

lemma compact_cfc_product_diagonal_sub_norm_le (M A : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {ε : ℝ}
    (hb : ∀ x ∈ Icc (-‖M‖) ‖M‖, |f x-g x| ≤ ε*|x|)
    (i : CompactEigenIndex M) :
    ‖⟪compactEigenbasis M hc hM i,
      (cfc (p := IsSelfAdjoint) f M*A) (compactEigenbasis M hc hM i)⟫_ℂ-
      ⟪compactEigenbasis M hc hM i,
      (cfc (p := IsSelfAdjoint) g M*A) (compactEigenbasis M hc hM i)⟫_ℂ‖ ≤
      ε*(‖M (compactEigenbasis M hc hM i)‖*‖A (compactEigenbasis M hc hM i)‖) := by
  have he := compact_cfc_product_diagonal_norm_le M A hc hM (hf.sub hg) hb i
  rw [compact_cfc_product_diagonal M A hc hM (hf.sub hg)] at he
  change ‖((f i.1.re-g i.1.re:ℝ):ℂ)*_‖ ≤ _ at he
  rw [Complex.ofReal_sub,sub_mul] at he
  rw [compact_cfc_product_diagonal M A hc hM hf,
    compact_cfc_product_diagonal M A hc hM hg]
  exact he

lemma spectralDividedProductEntry_norm_le_on (M X Y : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f' : ℝ → ℝ} (hf' : Continuous f') {B : ℝ}
    (hb : ∀ x ∈ Icc (-‖M‖) ‖M‖, |f' x| ≤ B)
    (q : CompactEigenIndex M×CompactEigenIndex M) :
    ‖spectralDividedProductEntry M X Y hc hM f' q‖ ≤
      B*(‖⟪compactEigenbasis M hc hM q.1,Y (compactEigenbasis M hc hM q.2)⟫_ℂ‖*
        ‖⟪compactEigenbasis M hc hM q.2,X (compactEigenbasis M hc hM q.1)⟫_ℂ‖) := by
  have h := scalarDividedDifference_sub_bound_on hf' continuous_const
    (g := fun _ => 0) (by simpa only [sub_zero] using hb)
    (compactEigenbasis_real_mem_interval M hc hM q.1)
    (compactEigenbasis_real_mem_interval M hc hM q.2)
  have h0 : scalarDividedDifference (fun _ => 0) q.1.1.re q.2.1.re=0 := by
    simp [scalarDividedDifference]
  rw [h0,sub_zero] at h
  rw [spectralDividedProductEntry,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)

lemma spectralDividedProductEntry_sub_norm_le_on (M X Y : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f' g' : ℝ → ℝ} (hf' : Continuous f') (hg' : Continuous g') {ε : ℝ}
    (hb : ∀ x ∈ Icc (-‖M‖) ‖M‖, |f' x-g' x| ≤ ε)
    (q : CompactEigenIndex M×CompactEigenIndex M) :
    ‖spectralDividedProductEntry M X Y hc hM f' q-
      spectralDividedProductEntry M X Y hc hM g' q‖ ≤
      ε*(‖⟪compactEigenbasis M hc hM q.1,Y (compactEigenbasis M hc hM q.2)⟫_ℂ‖*
        ‖⟪compactEigenbasis M hc hM q.2,X (compactEigenbasis M hc hM q.1)⟫_ℂ‖) := by
  have h := scalarDividedDifference_sub_bound_on hf' hg' hb
    (compactEigenbasis_real_mem_interval M hc hM q.1)
    (compactEigenbasis_real_mem_interval M hc hM q.2)
  rw [spectralDividedProductEntry,spectralDividedProductEntry,← sub_mul,← sub_mul,
    ← Complex.ofReal_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)

/-- A normalized C¹ test has both absolutely convergent traces.
The derivative bound is proved on the compact interval, not assumed. -/
theorem compact_C1_test_absolute_summable (M X Y A : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    (hMHS : hilbertSchmidtEnergy M (compactEigenbasis M hc hM) < ⊤)
    (hX : hilbertSchmidtEnergy X (compactEigenbasis M hc hM) < ⊤)
    (hY : hilbertSchmidtEnergy Y (compactEigenbasis M hc hM) < ⊤)
    (hA : hilbertSchmidtEnergy A (compactEigenbasis M hc hM) < ⊤)
    {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hf0 : f 0=0) :
    Summable (fun q : CompactEigenIndex M×CompactEigenIndex M =>
      ‖spectralDividedProductEntry M X Y hc hM f' q‖) ∧
    Summable (fun i : CompactEigenIndex M =>
      ‖⟪compactEigenbasis M hc hM i,
        (cfc (p := IsSelfAdjoint) f M*A) (compactEigenbasis M hc hM i)⟫_ℂ‖) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'.continuousOn
    (s := Icc (-‖M‖) ‖M‖)
  have hB' : ∀ x ∈ Icc (-‖M‖) ‖M‖, |f' x| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  constructor
  · exact ((hs_matrix_product_absolute_bound Y X (compactEigenbasis M hc hM) hY hX).1.mul_left B
      ).of_nonneg_of_le (fun _ => norm_nonneg _)
        (spectralDividedProductEntry_norm_le_on M X Y hc hM hf' hB')
  · have hb : ∀ x ∈ Icc (-‖M‖) ‖M‖, |f x| ≤ B*|x| := by
      intro x hx
      have h := scalar_normalized_value_error (0 : ℝ[X]) hd hf' hf0 (by simp)
        ⟨by linarith [norm_nonneg M],norm_nonneg M⟩ hx
        (by simpa only [derivative_zero,eval_zero,zero_sub,abs_neg] using hB')
      simpa only [eval_zero,zero_sub,abs_neg] using h
    exact ((hs_column_norm_product_summable M A (compactEigenbasis M hc hM) hMHS hA).mul_left B
      ).of_nonneg_of_le (fun _ => norm_nonneg _)
        (compact_cfc_product_diagonal_norm_le M A hc hM hf hb)

lemma spectralDividedProductEntry_tsum_sub_bound_on (M X Y : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f' g' : ℝ → ℝ} (hf' : Continuous f') (hg' : Continuous g') {ε : ℝ}
    (hb : ∀ x ∈ Icc (-‖M‖) ‖M‖, |f' x-g' x| ≤ ε)
    (hsf : Summable (fun q : CompactEigenIndex M×CompactEigenIndex M =>
      ‖spectralDividedProductEntry M X Y hc hM f' q‖))
    (hsg : Summable (fun q : CompactEigenIndex M×CompactEigenIndex M =>
      ‖spectralDividedProductEntry M X Y hc hM g' q‖))
    (hX : hilbertSchmidtEnergy X (compactEigenbasis M hc hM) < ⊤)
    (hY : hilbertSchmidtEnergy Y (compactEigenbasis M hc hM) < ⊤) :
    ‖(∑' q : CompactEigenIndex M×CompactEigenIndex M,
      spectralDividedProductEntry M X Y hc hM f' q)-
      (∑' q : CompactEigenIndex M×CompactEigenIndex M,
      spectralDividedProductEntry M X Y hc hM g' q)‖ ≤
      ε*(∑' q : CompactEigenIndex M×CompactEigenIndex M,
        ‖⟪compactEigenbasis M hc hM q.1,Y (compactEigenbasis M hc hM q.2)⟫_ℂ‖*
        ‖⟪compactEigenbasis M hc hM q.2,X (compactEigenbasis M hc hM q.1)⟫_ℂ‖) := by
  have hs := hsf.of_norm.sub hsg.of_norm
  rw [← hsf.of_norm.tsum_sub hsg.of_norm]
  apply (norm_tsum_le_tsum_norm hs.norm).trans
  have hw := (hs_matrix_product_absolute_bound Y X (compactEigenbasis M hc hM) hY hX).1
  simpa only [tsum_mul_left] using hs.norm.tsum_le_tsum
    (spectralDividedProductEntry_sub_norm_le_on M X Y hc hM hf' hg' hb) (hw.mul_left ε)

lemma compact_cfc_product_trace_sub_bound_on (M A : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {ε : ℝ}
    (hb : ∀ x ∈ Icc (-‖M‖) ‖M‖, |f x-g x| ≤ ε*|x|)
    (hsf : Summable (fun i : CompactEigenIndex M =>
      ‖⟪compactEigenbasis M hc hM i,
        (cfc (p := IsSelfAdjoint) f M*A) (compactEigenbasis M hc hM i)⟫_ℂ‖))
    (hsg : Summable (fun i : CompactEigenIndex M =>
      ‖⟪compactEigenbasis M hc hM i,
        (cfc (p := IsSelfAdjoint) g M*A) (compactEigenbasis M hc hM i)⟫_ℂ‖))
    (hMHS : hilbertSchmidtEnergy M (compactEigenbasis M hc hM) < ⊤)
    (hA : hilbertSchmidtEnergy A (compactEigenbasis M hc hM) < ⊤) :
    ‖(∑' i : CompactEigenIndex M,⟪compactEigenbasis M hc hM i,
      (cfc (p := IsSelfAdjoint) f M*A) (compactEigenbasis M hc hM i)⟫_ℂ)-
      (∑' i : CompactEigenIndex M,⟪compactEigenbasis M hc hM i,
      (cfc (p := IsSelfAdjoint) g M*A) (compactEigenbasis M hc hM i)⟫_ℂ)‖ ≤
      ε*(∑' i : CompactEigenIndex M,
        ‖M (compactEigenbasis M hc hM i)‖*‖A (compactEigenbasis M hc hM i)‖) := by
  have hs := hsf.of_norm.sub hsg.of_norm
  rw [← hsf.of_norm.tsum_sub hsg.of_norm]
  apply (norm_tsum_le_tsum_norm hs.norm).trans
  have hw := hs_column_norm_product_summable M A (compactEigenbasis M hc hM) hMHS hA
  simpa only [tsum_mul_left] using hs.norm.tsum_le_tsum
    (compact_cfc_product_diagonal_sub_norm_le M A hc hM hf hg hb) (hw.mul_left ε)

end HighDimPolya

end
end

/-! ## Simultaneous translation identity for C¹ tests

Normalized polynomial approximation at the fixed M, X_j, Y_j and Q_j
gives the identity in each coordinate. Both trace series converge absolutely.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Polynomial
open scoped InnerProductSpace ENNReal NNReal lp ContDiff
set_option backward.isDefEq.respectTransparency false

local instance (d : ℕ) : ContinuousFunctionalCalculus ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

set_option maxHeartbeats 1000000 in
/-- The C¹ simultaneous translation identity. The basis on the
right is the complete eigenbasis of the same compressed multiplier,
not Dirichlet eigenmodes. This is an identity, not a uniform estimate. -/
theorem actualScalar_C1_translation_identity {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) (j : Fin d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {φ φ' : ℝ → ℝ} (hd : ∀ x,HasDerivAt φ (φ' x) x)
    (hφ' : Continuous φ') (hφ0 : φ 0=0) :
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop E t R e r 0)*P
    let X := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateProfileTop E t r j)*P
    let Y := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSlopeTop E t r j)*P
    let Q := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSquareSlopeTop E t r j)*P
    ∃ hc : IsCompactOperator M,∃ hM : IsSelfAdjoint M,
    Summable (fun q : CompactEigenIndex M×CompactEigenIndex M =>
      ‖spectralDividedProductEntry M X Y hc hM φ' q‖) ∧
    Summable (fun i : CompactEigenIndex M => ‖⟪compactEigenbasis M hc hM i,
      (cfc (p := IsSelfAdjoint) φ M*(M-(2:ℝ) • Q)) (compactEigenbasis M hc hM i)⟫_ℂ‖) ∧
    (2:ℂ)*(∑' q : CompactEigenIndex M×CompactEigenIndex M,
      spectralDividedProductEntry M X Y hc hM φ' q)=
      ∑' i : CompactEigenIndex M,⟪compactEigenbasis M hc hM i,
        (cfc (p := IsSelfAdjoint) φ M*(M-(2:ℝ) • Q)) (compactEigenbasis M hc hM i)⟫_ℂ := by
  dsimp only
  let P := domainFourierProjection hs
  let M := P*boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop E t R e r 0)*P
  let X := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateProfileTop E t r j)*P
  let Y := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSlopeTop E t r j)*P
  let Q := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSquareSlopeTop E t r j)*P
  let A := M-(2:ℝ) • Q
  have hMHS := actualScalar_compression_HS hs E t R e r b
  have hM : IsSelfAdjoint M := (liftedInterpolationMultiplier_isSelfAdjoint E t R e r 0
    ).conjugate_self (domainFourierProjection_isSelfAdjoint hs)
  have hc : IsCompactOperator M := isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b hMHS
  let x := scalarL2CompressionColumns hs b (scalarProfileTwo E t r)
  let q := scalarL2CompressionColumns hs b (scalarCoordinateSquareSlopeTwo E t r j)
  have hx : columnOperator b x=M := actualScalarCompression_columns_operator hs b E t R e r
  have hq : columnOperator b q=Q := actualScalarSquareSlopeCompression_columns_operator hs b E t r j
  have hA : hilbertSchmidtEnergy A b < ⊤ := by
    have ht := columnOperator_HS b (x-(2:ℝ) • q)
    rw [map_sub,(columnOperator b).map_smul_of_tower,hx,hq] at ht
    exact ht
  have hXY := scalarCoordinate_compressions_HS hs E t r j b
  let a := compactEigenbasis M hc hM
  have hMa : hilbertSchmidtEnergy M a < ⊤ := by
    rwa [← hilbertSchmidtEnergy_basis_independent M b a]
  have hXa : hilbertSchmidtEnergy X a < ⊤ := by
    rw [← hilbertSchmidtEnergy_basis_independent X b a]
    exact hXY.1
  have hYa : hilbertSchmidtEnergy Y a < ⊤ := by
    rw [← hilbertSchmidtEnergy_basis_independent Y b a]
    exact hXY.2
  have hAa : hilbertSchmidtEnergy A a < ⊤ := by
    rwa [← hilbertSchmidtEnergy_basis_independent A b a]
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : Countable (CompactEigenIndex M) := hilbertBasis_countable_of_separable a
  have htests := compact_C1_test_absolute_summable M X Y A hc hM hMa hXa hYa hAa hd hφ' hφ0
  refine ⟨hc,hM,htests.1,htests.2,?_⟩
  let D (f' : ℝ → ℝ) := ∑' z : CompactEigenIndex M×CompactEigenIndex M,
    spectralDividedProductEntry M X Y hc hM f' z
  let T (f : ℝ → ℝ) := ∑' i : CompactEigenIndex M,⟪a i,
    (cfc (p := IsSelfAdjoint) f M*A) (a i)⟫_ℂ
  change (2:ℂ)*D φ'=T φ
  apply eq_of_forall_dist_le
  intro δ hδ
  let S := ∑' z : CompactEigenIndex M×CompactEigenIndex M,
    ‖⟪a z.1,Y (a z.2)⟫_ℂ‖*‖⟪a z.2,X (a z.1)⟫_ℂ‖
  let U := ∑' i : CompactEigenIndex M,‖M (a i)‖*‖A (a i)‖
  have hS : 0≤S := tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hU : 0≤U := tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let C := 2*S+U+1
  have hC : 0<C := by dsimp [C]; positivity
  let ε := δ/C
  have hε : 0<ε := div_pos hδ hC
  obtain ⟨p,hp0,hpd,hpv,_⟩ := exists_normalized_C1_polynomial hd hφ' hφ0
    (a := -‖M‖) (b := ‖M‖) ⟨by linarith [norm_nonneg M],norm_nonneg M⟩ hε
  have hptests := compact_C1_test_absolute_summable M X Y A hc hM hMa hXa hYa hAa
    p.hasDerivAt p.derivative.continuous hp0
  obtain ⟨hc',hM',_,hpIdentity⟩ := actualScalar_polynomial_translation_identity
    hs E t R e r j a p hp0
  change (2:ℂ)*D p.derivative.eval=T p.eval at hpIdentity
  have hDD : ‖D p.derivative.eval-D φ'‖ ≤ ε*S :=
    spectralDividedProductEntry_tsum_sub_bound_on M X Y hc hM p.derivative.continuous hφ'
      hpd hptests.1 htests.1 hXa hYa
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have hTT : ‖T p.eval-T φ‖ ≤ ε*U :=
    compact_cfc_product_trace_sub_bound_on M A hc hM p.continuous hφ
      hpv hptests.2 htests.2 hMa hAa
  have he : (2:ℂ)*D φ'-T φ=
      (-2:ℂ)*(D p.derivative.eval-D φ')+(T p.eval-T φ) := by
    rw [← hpIdentity]
    ring
  rw [dist_eq_norm,he]
  calc
    _ ≤ ‖(-2:ℂ)*(D p.derivative.eval-D φ')‖+‖T p.eval-T φ‖ := norm_add_le _ _
    _ = 2*‖D p.derivative.eval-D φ'‖+‖T p.eval-T φ‖ := by rw [norm_mul]; norm_num
    _ ≤ 2*(ε*S)+ε*U := add_le_add (mul_le_mul_of_nonneg_left hDD (by norm_num)) hTT
    _ ≤ ε*C := by dsimp [C]; nlinarith only [hε.le]
    _ = δ := by dsimp [ε]; exact div_mul_cancel₀ δ hC.ne'

set_option maxHeartbeats 1000000 in
/-- The C¹ identity is used by the trapezoidal trace estimate.
The remaining error is expressed in actual commutator energies; its
uniform dimension estimate is separate. -/
theorem actualScalar_smooth_translation_trace_comparison {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) (j : Fin d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (φ : ℝ → ℝ) (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0=0) :
    ∃ L : ℝ≥0,LipschitzWith L (deriv (deriv φ)) ∧
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop E t R e r 0)*P
    let X := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateProfileTop E t r j)*P
    let Y := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSlopeTop E t r j)*P
    let Q := P*boundedMultiplier (angularFrequencyMeasure d) (scalarCoordinateSquareSlopeTop E t r j)*P
    ∃ hc : IsCompactOperator M,∃ hM : IsSelfAdjoint M,
    |Complex.re (∑' i : CompactEigenIndex M,⟪compactEigenbasis M hc hM i,
      (cfc (p := IsSelfAdjoint) φ M*(M-(2:ℝ) • Q)) (compactEigenbasis M hc hM i)⟫_ℂ)/2-
      (∑' i : CompactEigenIndex M,Complex.re ⟪compactEigenbasis M hc hM i,
        (cfc (p := IsSelfAdjoint) (deriv φ) M*X*Y) (compactEigenbasis M hc hM i)⟫_ℂ)| ≤
      (L:ℝ)/12*(Real.sqrt (hilbertSchmidtEnergy (M*Y-Y*M) b).toReal*
        Real.sqrt (hilbertSchmidtEnergy (M*X-X*M) b).toReal) := by
  obtain ⟨L,hL,hc,hM,_,hbound⟩ := actualScalar_realCompact_divided_trace hs E t R e r j b φ hcφ hφ
  refine ⟨L,hL,hc,hM,?_⟩
  obtain ⟨hc',hM',_,_,he⟩ := actualScalar_C1_translation_identity hs E t R e r j b
    (fun x => (hφ.differentiable (by simp) x).hasDerivAt)
    ((contDiff_infty_iff_deriv.mp hφ).2.continuous) hφ0
  have hr (z : ℂ) : Complex.re ((2:ℂ)*z)/2=z.re := by
    simp only [Complex.mul_re]
    norm_num
  rw [← he,hr]
  exact hbound

end HighDimPolya

end
end

/-! ## Uniform summed scalar trapezoidal trace comparison

The test constant is chosen before the dimension and domain. Actual X
and Y energies are summed before Cauchy--Schwarz, proving the manuscript's
O(sqrt(p) W alpha) error. The modes are compressed-multiplier modes.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ENNReal NNReal ContDiff
set_option backward.isDefEq.respectTransparency false

local instance (d : ℕ) : ContinuousFunctionalCalculus ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

lemma finite_sqrt_energy_product_le {n : ℕ} (A B : Fin n → ℝ≥0∞)
    {X Y : ℝ} (hX : 0≤X) (hY : 0≤Y)
    (hA : (∑ j : Fin n,A j) ≤ ENNReal.ofReal X)
    (hB : (∑ j : Fin n,B j) ≤ ENNReal.ofReal Y) :
    (∑ j : Fin n,Real.sqrt (A j).toReal*Real.sqrt (B j).toReal) ≤ Real.sqrt (X*Y) := by
  have hAf : (∑ j : Fin n,A j)≠⊤ := (lt_of_le_of_lt hA ENNReal.ofReal_lt_top).ne
  have hBf : (∑ j : Fin n,B j)≠⊤ := (lt_of_le_of_lt hB ENNReal.ofReal_lt_top).ne
  have hAr : (∑ j : Fin n,(A j).toReal)≤X := by
    rw [← ENNReal.toReal_sum (fun j hj => (ENNReal.lt_top_of_sum_ne_top hAf hj).ne)]
    exact ENNReal.toReal_le_of_le_ofReal hX hA
  have hBr : (∑ j : Fin n,(B j).toReal)≤Y := by
    rw [← ENNReal.toReal_sum (fun j hj => (ENNReal.lt_top_of_sum_ne_top hBf hj).ne)]
    exact ENNReal.toReal_le_of_le_ofReal hY hB
  have h := Real.sum_sqrt_mul_sqrt_le (f := fun j => (A j).toReal)
    (g := fun j => (B j).toReal) Finset.univ
    (fun j : Fin n => ENNReal.toReal_nonneg) (fun j : Fin n => ENNReal.toReal_nonneg)
  apply h.trans
  rw [Real.sqrt_mul hX]
  exact mul_le_mul (Real.sqrt_le_sqrt hAr) (Real.sqrt_le_sqrt hBr)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

set_option maxHeartbeats 800000 in
theorem actualScalar_summed_commutator_product_uniform {d K : ℕ} (hd : 4≤d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)*P
    let X := fun j => P*boundedMultiplier (angularFrequencyMeasure d)
      (scalarCoordinateProfileTop ((d:ℝ)/2) t r j)*P
    let Y := fun j => P*boundedMultiplier (angularFrequencyMeasure d)
      (scalarCoordinateSlopeTop ((d:ℝ)/2) t r j)*P
    (∑ j : Fin d,Real.sqrt (hilbertSchmidtEnergy (M*Y j-Y j*M) b).toReal*
      Real.sqrt (hilbertSchmidtEnergy (M*X j-X j*M) b).toReal) ≤
      40*Real.sqrt ((d:ℝ)/2)*
        Real.sqrt (scalarYKernelConstant t*scalarMidpointFourthConstant t)*
          (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  dsimp only
  have hdim : 0<d := by omega
  let p : ℝ := (d:ℝ)/2
  let Wα := weylTerm Ω p*heatDeficit Ω p
  have hp0 : 0≤p := by dsimp [p]; positivity
  have hW : 0≤Wα := by
    have hα := (heatDeficit_bounds hdim hs hp hf
      (half_pos (show (0:ℝ)<d by exact_mod_cast hdim))).1.le
    have hw : 0≤weylTerm Ω p := by
      convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
        (radialWeylDensity_pos hdim).le using 1
      dsimp [p,weylTerm,radialWeylDensity]
      ring
    exact mul_nonneg hw hα
  have hY := actualScalar_Y_commutator_uniform hd t R e r hs hp hf b
  have hX := actualScalar_X_commutator_uniform hd t R e r hs hp hf b
  dsimp only at hY hX
  have hY' := hY
  have hX' := hX
  rw [show 40*((d:ℝ)/2)*scalarYKernelConstant t*weylTerm Ω ((d:ℝ)/2)*
    heatDeficit Ω ((d:ℝ)/2)=40*p*scalarYKernelConstant t*Wα by dsimp [p,Wα]; ring] at hY'
  rw [show 40*scalarMidpointFourthConstant t*weylTerm Ω ((d:ℝ)/2)*
    heatDeficit Ω ((d:ℝ)/2)=40*scalarMidpointFourthConstant t*Wα by dsimp [p,Wα]; ring] at hX'
  have hC0 := scalarMidpointFourthConstant_nonneg t
  have hCY := scalarYKernelConstant_nonneg t
  apply (finite_sqrt_energy_product_le _ _
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp0) hCY) hW)
    (mul_nonneg (mul_nonneg (by norm_num) hC0) hW) hY' hX').trans_eq
  have he : (40*p*scalarYKernelConstant t*Wα)*(40*scalarMidpointFourthConstant t*Wα)=
      p*((scalarYKernelConstant t*scalarMidpointFourthConstant t)*(40*Wα)^2) := by ring
  rw [he,Real.sqrt_mul hp0,Real.sqrt_mul (mul_nonneg hCY hC0),
    Real.sqrt_sq (mul_nonneg (by norm_num) hW)]
  change Real.sqrt p*(Real.sqrt (scalarYKernelConstant t*scalarMidpointFourthConstant t)*
    (40*Wα))=40*Real.sqrt p*
      Real.sqrt (scalarYKernelConstant t*scalarMidpointFourthConstant t)*Wα
  ring

set_option maxHeartbeats 1200000 in
/-- Summed translation comparison, with a smooth test constant
uniform over all domains and dimensions. -/
theorem actualScalar_summed_smooth_translation_trace
    (φ : ℝ → ℝ) (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0=0) :
    ∃ L : ℝ≥0,LipschitzWith L (deriv (deriv φ)) ∧
    ∀ {d K : ℕ} (_hd : 4≤d) (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
      {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (_hp : 0<volume Ω) (_hf : volume Ω<⊤)
      {ι : Type*} [Countable ι] (_b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)*P
    let X := fun j => P*boundedMultiplier (angularFrequencyMeasure d)
      (scalarCoordinateProfileTop ((d:ℝ)/2) t r j)*P
    let Y := fun j => P*boundedMultiplier (angularFrequencyMeasure d)
      (scalarCoordinateSlopeTop ((d:ℝ)/2) t r j)*P
    let Q := fun j => P*boundedMultiplier (angularFrequencyMeasure d)
      (scalarCoordinateSquareSlopeTop ((d:ℝ)/2) t r j)*P
    ∃ hc : IsCompactOperator M,∃ hM : IsSelfAdjoint M,
    |∑ j : Fin d,
      (Complex.re (∑' i : CompactEigenIndex M,⟪compactEigenbasis M hc hM i,
        (cfc (p := IsSelfAdjoint) φ M*(M-(2:ℝ) • Q j))
          (compactEigenbasis M hc hM i)⟫_ℂ)/2-
      (∑' i : CompactEigenIndex M,Complex.re ⟪compactEigenbasis M hc hM i,
        (cfc (p := IsSelfAdjoint) (deriv φ) M*X j*Y j)
          (compactEigenbasis M hc hM i)⟫_ℂ))| ≤
      (L:ℝ)/12*40*Real.sqrt (scalarYKernelConstant t*scalarMidpointFourthConstant t)*
        Real.sqrt ((d:ℝ)/2)*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hφ1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hφ2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp hφ1).2
  obtain ⟨L,hL⟩ := realCompactSmooth_lipschitz (deriv (deriv φ)) hcφ.deriv.deriv hφ2
  refine ⟨L,hL,?_⟩
  intro d K hd t R e r Ω hs hp hf ι _ b
  dsimp only
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let P := domainFourierProjection hs
  let M := P*boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)*P
  let X := fun j => P*boundedMultiplier (angularFrequencyMeasure d)
    (scalarCoordinateProfileTop ((d:ℝ)/2) t r j)*P
  let Y := fun j => P*boundedMultiplier (angularFrequencyMeasure d)
    (scalarCoordinateSlopeTop ((d:ℝ)/2) t r j)*P
  let Q := fun j => P*boundedMultiplier (angularFrequencyMeasure d)
    (scalarCoordinateSquareSlopeTop ((d:ℝ)/2) t r j)*P
  have hMHS := actualScalar_compression_HS hs ((d:ℝ)/2) t R e r b
  have hc : IsCompactOperator M := isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b hMHS
  have hM : IsSelfAdjoint M := (liftedInterpolationMultiplier_isSelfAdjoint
    ((d:ℝ)/2) t R e r 0).conjugate_self (domainFourierProjection_isSelfAdjoint hs)
  refine ⟨hc,hM,?_⟩
  let T : Fin d → ℝ := fun j =>
    Complex.re (∑' i : CompactEigenIndex M,⟪compactEigenbasis M hc hM i,
      (cfc (p := IsSelfAdjoint) φ M*(M-(2:ℝ) • Q j)) (compactEigenbasis M hc hM i)⟫_ℂ)/2-
    (∑' i : CompactEigenIndex M,Complex.re ⟪compactEigenbasis M hc hM i,
      (cfc (p := IsSelfAdjoint) (deriv φ) M*X j*Y j) (compactEigenbasis M hc hM i)⟫_ℂ)
  have hT (j : Fin d) : |T j| ≤ (L:ℝ)/12*
      (Real.sqrt (hilbertSchmidtEnergy (M*Y j-Y j*M) b).toReal*
        Real.sqrt (hilbertSchmidtEnergy (M*X j-X j*M) b).toReal) := by
    have hXY := scalarCoordinate_compressions_HS hs ((d:ℝ)/2) t r j b
    have hXa : IsSelfAdjoint (X j) := (scalarCoordinateProfile_multiplier_isSelfAdjoint
      ((d:ℝ)/2) t r j).conjugate_self (domainFourierProjection_isSelfAdjoint hs)
    have hYa : IsSelfAdjoint (Y j) := (scalarCoordinateSlope_multiplier_isSelfAdjoint
      ((d:ℝ)/2) t r j).conjugate_self (domainFourierProjection_isSelfAdjoint hs)
    obtain ⟨x,hx⟩ := hφ1.continuous.norm.exists_forall_ge_of_hasCompactSupport hcφ.deriv.norm
    have hb : ∀ z,|deriv φ z| ≤ ‖deriv φ x‖ := by
      intro z
      simpa only [Real.norm_eq_abs] using hx z
    obtain ⟨_,hbound⟩ := compact_divided_trace_minus_cfc_bound M (X j) (Y j) hc hM hXa hYa
      (fun z => (hφ1.differentiable (by simp) z).hasDerivAt) hL hb b hXY.1 hXY.2
      (hs_commutator_lt_top M (X j) b hXY.1) (hs_commutator_lt_top M (Y j) b hXY.2)
    obtain ⟨hc',hM',_,_,he⟩ := actualScalar_C1_translation_identity hs ((d:ℝ)/2) t R e r j b
      (fun z => (hφ.differentiable (by simp) z).hasDerivAt) hφ1.continuous hφ0
    change (2:ℂ)*(∑' q : CompactEigenIndex M×CompactEigenIndex M,
      spectralDividedProductEntry M (X j) (Y j) hc hM (deriv φ) q)=
        ∑' i : CompactEigenIndex M,⟪compactEigenbasis M hc hM i,
          (cfc (p := IsSelfAdjoint) φ M*(M-(2:ℝ) • Q j))
            (compactEigenbasis M hc hM i)⟫_ℂ at he
    have hr (z : ℂ) : Complex.re ((2:ℂ)*z)/2=z.re := by
      simp only [Complex.mul_re]
      norm_num
    dsimp only [T]
    rw [← he,hr]
    exact hbound
  change |∑ j : Fin d,T j| ≤ _
  apply (Finset.abs_sum_le_sum_abs T Finset.univ).trans
  have ht := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hT j)
  rw [← Finset.mul_sum] at ht
  apply ht.trans
  have hprod := actualScalar_summed_commutator_product_uniform hd t R e r hs hp hf b
  dsimp only at hprod
  exact (mul_le_mul_of_nonneg_left hprod (by positivity : 0≤(L:ℝ)/12)).trans_eq (by ring)

end HighDimPolya

end
end
