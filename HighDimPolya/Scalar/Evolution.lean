/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Scalar.Polynomials
public import HighDimPolya.Scalar.Product
import Mathlib.Tactic

/-! # Evolution in the shift parameter -/

/-! ## The scalar time derivative in L² and HS column topology

The local Gaussian remainder is for fixed dimension. It is not a
dimension-uniform trace estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Metric
open scoped ENNReal InnerProductSpace NNReal lp Topology
set_option backward.isDefEq.respectTransparency false

def scalarSlopeTwo {d : ℕ} (E t : ℝ) (r : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) := (scalarSlope_memLp E t r).1.toLp _

lemma scalarSlopeTwo_coeFn {d : ℕ} (E t : ℝ) (r : Ambient d) :
    (scalarSlopeTwo E t r : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun x => (profileSlope (t-(‖x+r‖^2-E)):ℂ) := MemLp.coeFn_toLp _

def scalarTimeGaussianMajorant {d : ℕ} (E t : ℝ) (r x : Ambient d) : ℝ :=
  4*Real.exp (4*(t+E+1))*Real.exp (-‖x+r‖^2)

lemma scalarTimeGaussianMajorant_memLp {d : ℕ} (E t : ℝ) (r : Ambient d) :
    MemLp (fun x => (scalarTimeGaussianMajorant E t r x:ℂ))
      2 (angularFrequencyMeasure d) := by
  have hi := ((integrable_angular_gaussian (d := d) (by norm_num : (0:ℝ)<2)).comp_add_right r
    ).const_mul ((4*Real.exp (4*(t+E+1)))^2)
  apply (memLp_two_iff_integrable_sq_norm (by
    exact (Complex.continuous_ofReal.comp (by
      unfold scalarTimeGaussianMajorant
      fun_prop)).aestronglyMeasurable)).mpr
  convert hi using 1
  funext x
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  dsimp [scalarTimeGaussianMajorant]
  rw [mul_pow,pow_two (Real.exp _),← Real.exp_add]
  congr 1; ring_nf

lemma scalarProfile_time_local_taylor {d : ℕ} (E t : ℝ) (r x : Ambient d)
    (z : ℝ) (hz : |z-t|≤1) :
    |profile (z-(‖x+r‖^2-E))-profile (t-(‖x+r‖^2-E))-
      (z-t)*profileSlope (t-(‖x+r‖^2-E))|≤
      scalarTimeGaussianMajorant E t r x*(z-t)^2 := by
  let f : ℝ → ℝ := fun u => profile (u-(‖x+r‖^2-E))
  let f' : ℝ → ℝ := fun u => profileSlope (u-(‖x+r‖^2-E))
  let C : ℝ≥0 := ⟨scalarTimeGaussianMajorant E t r x,by
    unfold scalarTimeGaussianMajorant; positivity⟩
  have hd (u : ℝ) : HasDerivAt f (f' u) u := by
    convert
      (hasDerivAt_profile (u-(‖x+r‖^2-E))).comp u
      ((hasDerivAt_id u).sub_const (‖x+r‖^2-E)) using 1 <;>
      simp only [Function.comp_def,id_eq,mul_one,f,f']
  apply scalar_taylor_error_local hd t z (C := C) ?_ hz
  apply (convex_closedBall t 1).lipschitzOnWith_of_nnNorm_deriv_le
    (fun u _ => by
      exact ((hasDerivAt_profileSlope (u-(‖x+r‖^2-E))).comp u
        ((hasDerivAt_id u).sub_const (‖x+r‖^2-E))).differentiableAt)
  intro u hu
  apply NNReal.coe_le_coe.mp
  change ‖deriv f' u‖≤ scalarTimeGaussianMajorant E t r x
  have hdd := (hasDerivAt_profileSlope (u-(‖x+r‖^2-E))).comp u
    ((hasDerivAt_id u).sub_const (‖x+r‖^2-E))
  have hder : HasDerivAt f' (4*Real.exp (4*(u-(‖x+r‖^2-E)))/
      (1+Real.exp (4*(u-(‖x+r‖^2-E))))^2) u := by
    convert hdd using 1 <;> simp only [Function.comp_def,id_eq,mul_one,f']
  rw [hder.deriv,Real.norm_eq_abs]
  have hb := profileSlope_derivative_le_exp (u-(‖x+r‖^2-E))
  rw [abs_of_nonneg hb.1]
  apply hb.2.trans
  dsimp [scalarTimeGaussianMajorant]
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hu' : |u-t|≤1 := by simpa only [mem_closedBall,Real.dist_eq] using hu
  have hut := (le_abs_self (u-t)).trans hu'
  nlinarith only [hut,sq_nonneg ‖x+r‖]

theorem scalarProfileTwo_time_hasDerivAt {d : ℕ} (E t : ℝ) (r : Ambient d) :
    HasDerivAt (fun z : ℝ => scalarProfileTwo E z r) (scalarSlopeTwo E t r) t := by
  let B := (scalarTimeGaussianMajorant_memLp E t r).toLp _
  exact lp_hasDerivAt_of_local_taylor (angularFrequencyMeasure d) _ _ _
    (fun z => scalarProfileTwo E z r) (scalarSlopeTwo E t r) B
    (fun z => scalarProfileTwo_coeFn E z r) (scalarSlopeTwo_coeFn E t r)
    (MemLp.coeFn_toLp _) t
    (fun x => by unfold scalarTimeGaussianMajorant; positivity)
    (fun z x hz => scalarProfile_time_local_taylor E t r x z hz)

theorem actualScalarCompression_columns_time_hasDerivAt {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (E t : ℝ) (r : Ambient d) :
    HasDerivAt (fun z : ℝ => scalarL2CompressionColumns hs b (scalarProfileTwo E z r))
      (scalarL2CompressionColumns hs b (scalarSlopeTwo E t r)) t :=
  (scalarL2CompressionColumnMap hs b).hasFDerivAt.comp_hasDerivAt t
    (scalarProfileTwo_time_hasDerivAt E t r)

lemma actualScalarTimeSlope_columns_operator {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (E t : ℝ) (r : Ambient d) :
    columnOperator b (scalarL2CompressionColumns hs b (scalarSlopeTwo E t r))=
      domainFourierProjection hs*boundedMultiplier _ (scalarSlopeTop E t r)*domainFourierProjection hs := by
  rw [columnOperator_scalarL2CompressionColumns]
  exact scalarL2FrequencyCompression_eq_bounded hs _ _
    ((scalarSlopeTwo_coeFn E t r).trans (scalarSlopeTop_coeFn E t r).symm)

theorem actualScalarCompression_time_hasDerivAt {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    HasDerivAt (fun z : ℝ => domainFourierProjection hs*
      boundedMultiplier _ (liftedInterpolationSymbolTop E z R e r 0)*domainFourierProjection hs)
      (domainFourierProjection hs*boundedMultiplier _ (scalarSlopeTop E t r)*domainFourierProjection hs) t := by
  have ht := (columnOperator b).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt t
    (actualScalarCompression_columns_time_hasDerivAt hs b E t r)
  change HasDerivAt (fun z => columnOperator b
    (scalarL2CompressionColumns hs b (scalarProfileTwo E z r)))
      (columnOperator b (scalarL2CompressionColumns hs b (scalarSlopeTwo E t r))) t at ht
  simpa only [actualScalarCompression_columns_operator hs b E _ R e r,
    actualScalarTimeSlope_columns_operator] using ht

end HighDimPolya

end
end

/-! ## Full compact spectral trace derivatives along HS paths -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal NNReal lp Topology
set_option backward.isDefEq.respectTransparency false
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

set_option maxHeartbeats 2000000 in
theorem compact_HS_spectral_trace_hasDerivAt (b : HilbertBasis ι ℂ H)
    {x : ℝ → ℓ²(ι,H)} {x' : ℓ²(ι,H)} {u : ℝ} (hx : HasDerivAt x x' u)
    (hA : ∀ v,IsSelfAdjoint (columnOperator b (x v)))
    {f f' : ℝ → ℝ} {L : ℝ≥0} (hd : ∀ z,HasDerivAt f (f' z) z)
    (hLip : LipschitzWith L f') {s : ℝ} (hs : 0<s)
    (hzero : ∀ z,|z|<s → f z=0) (hzero' : ∀ z,|z|<s → f' z=0) :
    HasDerivAt (fun v => ∑' i : CompactEigenIndex (columnOperator b (x v)),f i.1.re)
      (∑' j,Complex.re ⟪b j,(cfc (p := IsSelfAdjoint) f' (columnOperator b (x u))*
        columnOperator b x') (b j)⟫_ℂ) u := by
  let A (v : ℝ) := columnOperator b (x v)
  have hc (v : ℝ) : IsCompactOperator (A v) :=
    isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b (columnOperator_HS b (x v))
  let F := cfc (p := IsSelfAdjoint) f' (A u)
  have hF : hilbertSchmidtEnergy F b<⊤ :=
    compact_cutoff_cfc_energy_lt_top (A u) (hc u) (hA u) hLip.continuous hs hzero' b
  let k := hsOperatorColumns F b hF
  have hk : columnOperator b k=F := columnOperator_hsOperatorColumns _ b _
  let S (v : ℝ) := ∑' i : CompactEigenIndex (A v),f i.1.re
  let Q (v : ℝ) := Complex.re (hsColumnTrace b k (x v))
  let q := ∑' j,Complex.re ⟪b j,(F*columnOperator b x') (b j)⟫_ℂ
  have hQ : HasDerivAt Q q u := by
    have ht := (Complex.reCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u
      (hsColumnTrace_hasDerivAt b (hasDerivAt_const u k) hx)
    have hzeroTrace : hsColumnTrace b 0 (x u)=0 := by
      simp [hsColumnTrace,show hsColumnAdjoint b (0:ℓ²(ι,H))=0 from
        (hsColumnAdjointMap b).map_zero]
    change HasDerivAt Q (Complex.re (hsColumnTrace b 0 (x u)+hsColumnTrace b k x')) u at ht
    rw [hzeroTrace,zero_add,hsColumnTrace_eq,hk,Complex.re_tsum] at ht
    · exact ht
    · exact (hilbertSchmidt_pair_absolute_trace_sq_le F (columnOperator b x') b
        hF (columnOperator_HS b x')).1.of_norm
  have he (v : ℝ) : A v-A u=columnOperator b (x v-x u) := by
    dsimp [A]
    rw [map_sub]
  have hbound (v : ℝ) : |S v-S u-(Q v-Q u)|≤(L:ℝ)/2*‖x v-x u‖^2 := by
    have hdiff : hilbertSchmidtEnergy (A v-A u) b<⊤ := by
      rw [he]
      exact columnOperator_HS b _
    let a := compactEigenbasis (A u) (hc u) (hA u)
    have hdiffa : hilbertSchmidtEnergy (A v-A u) a<⊤ := by
      rwa [← hilbertSchmidtEnergy_basis_independent _ b a]
    have ht := (compact_cfc_spectral_trace_taylor (A v) (A u) (hc v) (hA v) (hc u) (hA u)
      hd hLip (compact_cutoff_spectral_summable _ (hc v) (hA v) hs hzero)
      (compact_cutoff_spectral_summable _ (hc u) (hA u) hs hzero) hdiffa).2
    have hfA : hilbertSchmidtEnergy F a<⊤ := by
      rwa [← hilbertSchmidtEnergy_basis_independent _ b a]
    have hcycle := hilbertSchmidt_pair_trace_basis_independent F (A v-A u)
      (cfc_predicate f' (A u)) a b hfA hdiffa
    change (∑' j,Complex.re ⟪a j,(F*(A v-A u)) (a j)⟫_ℂ)=
      ∑' j,Complex.re ⟪b j,(F*(A v-A u)) (b j)⟫_ℂ at hcycle
    have hlin : (∑' j,Complex.re ⟪b j,(F*(A v-A u)) (b j)⟫_ℂ)=Q v-Q u := by
      rw [he,← hk,← Complex.re_tsum]
      · rw [← hsColumnTrace_eq]
        dsimp [Q,hsColumnTrace]
        rw [inner_sub_right,Complex.sub_re]
      · exact (hilbertSchmidt_pair_absolute_trace_sq_le (columnOperator b k)
          (columnOperator b (x v-x u)) b (columnOperator_HS b _) (columnOperator_HS b _)).1.of_norm
    change |S v-S u-(∑' j,Complex.re ⟪a j,(F*(A v-A u)) (a j)⟫_ℂ)|≤_ at ht
    rw [hcycle,hlin,← hilbertSchmidtEnergy_basis_independent _ b a,he,columnOperator_energy,
      ENNReal.toReal_ofReal (sq_nonneg _)] at ht
    exact ht
  have hbigo : (fun v => S v-S u-(Q v-Q u)) =O[𝓝 u] (fun v => ‖x v-x u‖^2) := by
    apply Asymptotics.IsBigO.of_bound ((L:ℝ)/2)
    exact Eventually.of_forall fun v => by
      change |S v-S u-(Q v-Q u)|≤(L:ℝ)/2*|‖x v-x u‖^2|
      rw [abs_of_nonneg (sq_nonneg ‖x v-x u‖)]
      exact hbound v
  have hxsq : (fun v => ‖x v-x u‖^2) =O[𝓝 u] (fun v : ℝ => ‖v-u‖^2) := by
    simpa only [Pi.pow_apply] using hx.isBigO_sub.norm_left.norm_right.pow 2
  have hsmall : (fun v => S v-S u-(Q v-Q u)) =o[𝓝 u] (fun v : ℝ => v-u) :=
    (hbigo.trans hxsq).trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub u (by norm_num : 1<2))
  have hQsmall := hasDerivAt_iff_isLittleO.mp hQ
  apply HasDerivAt.of_isLittleO
  convert hsmall.add hQsmall using 1
  funext v
  simp only [smul_eq_mul]
  ring

end HighDimPolya

end
end

/-! ## The scalar t spectral trace derivative

All compactness, HS differentiability and projection support obligations
are proved for the scalar multiplier.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace NNReal lp
set_option backward.isDefEq.respectTransparency false

local instance (d : ℕ) : ContinuousFunctionalCalculus ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

set_option maxHeartbeats 1600000 in
theorem actualScalar_time_spectral_trace_hasDerivAt {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {f f' : ℝ → ℝ} {L : ℝ≥0} (hd : ∀ z,HasDerivAt f (f' z) z)
    (hLip : LipschitzWith L f') {s : ℝ} (hs0 : 0<s)
    (hzero : ∀ z,|z|<s → f z=0) :
    let P := domainFourierProjection hs
    let G (v : ℝ) := boundedMultiplier _ (liftedInterpolationSymbolTop E v R e r 0)
    let M (v : ℝ) := P*G v*P
    let B := P*boundedMultiplier _ (scalarSlopeTop E t r)*P
    HasDerivAt (fun v => ∑' i : CompactEigenIndex (M v),f i.1.re)
      (∑' j,Complex.re ⟪b j,(cfc (p := IsSelfAdjoint) f' (M t)*B) (b j)⟫_ℂ) t := by
  dsimp only
  let x (v : ℝ) := scalarL2CompressionColumns hs b (scalarProfileTwo E v r)
  let x' := scalarL2CompressionColumns hs b (scalarSlopeTwo E t r)
  have hx : HasDerivAt x x' t := actualScalarCompression_columns_time_hasDerivAt hs b E t r
  have hA (v : ℝ) : IsSelfAdjoint (columnOperator b (x v)) := by
    rw [actualScalarCompression_columns_operator hs b E v R e r]
    exact (liftedInterpolationMultiplier_isSelfAdjoint E v R e r 0).conjugate_self
      (domainFourierProjection_isSelfAdjoint hs)
  have ht := compact_HS_spectral_trace_hasDerivAt b hx hA hd hLip hs0 hzero
    (cutoff_derivative_zero hd hzero)
  have he (v : ℝ) : columnOperator b (x v)=domainFourierProjection hs*
      boundedMultiplier _ (liftedInterpolationSymbolTop E v R e r 0)*domainFourierProjection hs :=
    actualScalarCompression_columns_operator hs b E v R e r
  have he' : columnOperator b x'=domainFourierProjection hs*
      boundedMultiplier _ (scalarSlopeTop E t r)*domainFourierProjection hs :=
    actualScalarTimeSlope_columns_operator hs b E t r
  simp_rw [he,he'] at ht
  have htrace (v : ℝ) :
      (∑' i : CompactEigenIndex (columnOperator b (x v)),f i.1.re)=
      ∑' i : CompactEigenIndex (domainFourierProjection hs*
        boundedMultiplier _ (liftedInterpolationSymbolTop E v R e r 0)*domainFourierProjection hs),
        f i.1.re := congrArg
          (fun A : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
            Lp ℂ 2 (angularFrequencyMeasure d) =>
            ∑' i : CompactEigenIndex A,f i.1.re) (he v)
  exact ht.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => (htrace v).symm)

set_option maxHeartbeats 1600000 in
/-- The t derivative in source order B₁ P f'(M) P. The derivative
vanishes on the kernel and has exactly the projection support. -/
theorem actualScalar_time_spectral_trace_hasDerivAt_source {d K : ℕ}
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {f f' : ℝ → ℝ} {L : ℝ≥0} (hd : ∀ z,HasDerivAt f (f' z) z)
    (hLip : LipschitzWith L f') {s : ℝ} (hs0 : 0<s)
    (hzero : ∀ z,|z|<s → f z=0) :
    let P := domainFourierProjection hs
    let G (v : ℝ) := boundedMultiplier _ (liftedInterpolationSymbolTop E v R e r 0)
    let M (v : ℝ) := P*G v*P
    let B := P*boundedMultiplier _ (scalarSlopeTop E t r)*P
    HasDerivAt (fun v => ∑' i : CompactEigenIndex (M v),f i.1.re)
      (∑' j,Complex.re ⟪b j,(B*(P*cfc (p := IsSelfAdjoint) f' (M t)*P)) (b j)⟫_ℂ) t := by
  dsimp only
  let P := domainFourierProjection hs
  let G (v : ℝ) := boundedMultiplier _ (liftedInterpolationSymbolTop E v R e r 0)
  let M (v : ℝ) := P*G v*P
  let B := P*boundedMultiplier _ (scalarSlopeTop E t r)*P
  let F := cfc (p := IsSelfAdjoint) f' (M t)
  have hP := domainFourierProjection_isSelfAdjoint hs
  have hPP : P*P=P := domainFourierProjection_idempotent hs
  have hF : IsSelfAdjoint F := cfc_predicate f' (M t)
  have hB₀ : IsSelfAdjoint (boundedMultiplier _ (scalarSlopeTop E t r)) := by
    apply boundedMultiplier_isSelfAdjoint_of_real
    filter_upwards [scalarSlopeTop_coeFn E t r] with x hx
    change star (scalarSlopeTop E t r x)=_
    rw [hx]
    exact Complex.conj_ofReal _
  have hB : IsSelfAdjoint B := hB₀.conjugate_self hP
  have hzero' := cutoff_derivative_zero hd hzero
  have hPA : P*M t=M t := by
    dsimp [M]
    simp only [← mul_assoc,hPP]
  have hMc : IsCompactOperator (M t) := isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b
    (actualScalar_compression_HS hs E t R e r b)
  have hM : IsSelfAdjoint (M t) :=
    (liftedInterpolationMultiplier_isSelfAdjoint E t R e r 0).conjugate_self hP
  have hsupp := compact_cfc_projection_support (M t) P hMc hM hP hPA
    hLip.continuous (hzero' 0 (by simpa using hs0))
  have hPFP : P*F*P=F := (congrArg (fun X => X*P) hsupp.1).trans hsupp.2
  have htrace : (∑' j,Complex.re ⟪b j,(B*(P*F*P)) (b j)⟫_ℂ)=
      ∑' j,Complex.re ⟪b j,(F*B) (b j)⟫_ℂ := by
    rw [hPFP]
    exact tsum_congr fun j => selfAdjoint_pair_real_diagonal_swap _ _ hB hF (b j)
  change HasDerivAt (fun v => ∑' i : CompactEigenIndex (M v),f i.1.re)
    (∑' j,Complex.re ⟪b j,(B*(P*F*P)) (b j)⟫_ℂ) t
  rw [htrace]
  exact actualScalar_time_spectral_trace_hasDerivAt hs b E t R e r hd hLip hs0 hzero

end HighDimPolya

end
end

/-! ## The scalar relative spectral trace t derivative -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Metric Set
open scoped ENNReal InnerProductSpace NNReal lp Topology
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000 in
theorem actualScalar_time_free_integral_hasDerivAt {d : ℕ} (E t : ℝ)
    (r : Ambient d) {f f' : ℝ → ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L f) (h0 : f 0=0)
    (hd : ∀ z,HasDerivAt f (f' z) z) (hcont : Continuous f') :
    Integrable (fun x : Ambient d => f' (profile (t-(‖x+r‖^2-E)))*
      profileSlope (t-(‖x+r‖^2-E))) (angularFrequencyMeasure d) ∧
    HasDerivAt (fun v : ℝ => ∫ x,f (profile (v-(‖x+r‖^2-E))) ∂angularFrequencyMeasure d)
      (∫ x,f' (profile (t-(‖x+r‖^2-E)))*profileSlope (t-(‖x+r‖^2-E))
        ∂angularFrequencyMeasure d) t := by
  let F (v : ℝ) (x : Ambient d) := f (profile (v-(‖x+r‖^2-E)))
  let F' (v : ℝ) (x : Ambient d) :=
    f' (profile (v-(‖x+r‖^2-E)))*profileSlope (v-(‖x+r‖^2-E))
  let G := scalarTimeGaussianMajorant E t r
  have hiG : Integrable G (angularFrequencyMeasure d) := by
    have hi := ((integrable_angular_gaussian (d := d) (by norm_num : (0:ℝ)<1)).comp_add_right r
      ).const_mul (4*Real.exp (4*(t+E+1)))
    convert hi using 1
    funext x
    dsimp [G,scalarTimeGaussianMajorant]
    ring_nf
  have hiF : Integrable (F t) (angularFrequencyMeasure d) := by
    apply ((integrable_shiftedScalarProfile E t r).norm.const_mul (L:ℝ)).mono'
      (hLip.continuous.comp (continuous_profile.comp (by fun_prop))).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa only [F,h0,sub_zero,Function.comp_apply] using
        hLip.norm_sub_le (profile (t-(‖x+r‖^2-E))) 0
  have hb (x : Ambient d) (v : ℝ) (hv : v∈ball t 1) : ‖F' v x‖≤(L:ℝ)*G x := by
    have hv' : |v-t|≤1 := by
      exact (show |v-t|<1 from by simpa only [mem_ball,Real.dist_eq] using hv).le
    have hexp : Real.exp (4*(v-(‖x+r‖^2-E)))≤
        Real.exp (4*(t+E+1))*Real.exp (-‖x+r‖^2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := (le_abs_self (v-t)).trans hv'
      nlinarith only [hh,sq_nonneg ‖x+r‖]
    have hslope : ‖profileSlope (v-(‖x+r‖^2-E))‖≤G x := by
      rw [Real.norm_eq_abs,abs_of_pos (profileSlope_pos _)]
      apply (profileSlope_le_exp _).trans (hexp.trans ?_)
      dsimp [G,scalarTimeGaussianMajorant]
      nlinarith only [mul_pos (Real.exp_pos (4*(t+E+1))) (Real.exp_pos (-‖x+r‖^2))]
    dsimp only [F']
    rw [norm_mul]
    exact mul_le_mul ((hd _).le_of_lipschitz hLip) hslope (norm_nonneg _) L.coe_nonneg
  have hder (x : Ambient d) (v : ℝ) : HasDerivAt (fun w => F w x) (F' v x) v := by
    have hg := (hasDerivAt_profile (v-(‖x+r‖^2-E))).comp v
      ((hasDerivAt_id v).sub_const (‖x+r‖^2-E))
    convert (hd (profile (v-(‖x+r‖^2-E)))).comp v hg using 1 <;>
      simp only [F,F',Function.comp_def,id_eq,mul_one]
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball t 1)
    (bound := fun x => (L:ℝ)*G x) (ball_mem_nhds t (by norm_num))
    (Eventually.of_forall fun v => by
      exact (hLip.continuous.comp (continuous_profile.comp (by fun_prop))).aestronglyMeasurable)
    hiF (by
      exact ((hcont.comp (continuous_profile.comp (by fun_prop))).mul
        (continuous_profileSlope.comp (by fun_prop))).aestronglyMeasurable)
    (Eventually.of_forall fun x v hv => hb x v hv) (hiG.const_mul (L:ℝ))
    (Eventually.of_forall fun x v _ => hder x v)

local instance (d : ℕ) : ContinuousFunctionalCalculus ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

set_option maxHeartbeats 1600000 in
/-- The true scalar relative trace derivative, without a frame, lift
scale or trace estimate premise. The free angular measure is unchanged. -/
theorem actualScalar_time_relative_spectral_trace_hasDerivAt {d K : ℕ}
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {f f' : ℝ → ℝ} {L M : ℝ≥0} (hLip : LipschitzWith L f)
    (hd : ∀ z,HasDerivAt f (f' z) z) (hLip' : LipschitzWith M f')
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ z,|z|<s → f z=0) :
    let P := domainFourierProjection hs
    let G (v : ℝ) := boundedMultiplier _ (liftedInterpolationSymbolTop E v R e r 0)
    let A (v : ℝ) := P*G v*P
    let B := P*boundedMultiplier _ (scalarSlopeTop E t r)*P
    HasDerivAt (fun v => (∑' i : CompactEigenIndex (A v),f i.1.re)-
      realVolume Ω*(∫ x,f (profile (v-(‖x+r‖^2-E))) ∂angularFrequencyMeasure d))
      ((∑' j,Complex.re ⟪b j,(B*(P*cfc (p := IsSelfAdjoint) f' (A t)*P)) (b j)⟫_ℂ)-
        realVolume Ω*(∫ x,f' (profile (t-(‖x+r‖^2-E)))*
          profileSlope (t-(‖x+r‖^2-E)) ∂angularFrequencyMeasure d)) t := by
  dsimp only
  have h0 : f 0=0 := hzero 0 (by simpa using hs0)
  have hspec := actualScalar_time_spectral_trace_hasDerivAt_source hs b E t R e r hd hLip' hs0 hzero
  have hfree := (actualScalar_time_free_integral_hasDerivAt E t r hLip h0 hd hLip'.continuous).2
  exact hspec.sub (hfree.const_mul (realVolume Ω))

end HighDimPolya

end
end

/-! ## The scalar summed trace identity

The finite coordinate sum is taken inside the same complete compact
eigenbasis. Every series is proved summable. No Dirichlet modes enter.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped ENNReal InnerProductSpace NNReal ContDiff
set_option backward.isDefEq.respectTransparency false

section Compact
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

lemma compact_cfc_right_product_diagonal (M A : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f : ℝ → ℝ} (hf : Continuous f) (i : CompactEigenIndex M) :
    ⟪compactEigenbasis M hc hM i,
      (A*cfc (p := IsSelfAdjoint) f M) (compactEigenbasis M hc hM i)⟫_ℂ=
      (f i.1.re:ℂ)*⟪compactEigenbasis M hc hM i,A (compactEigenbasis M hc hM i)⟫_ℂ := by
  change ⟪compactEigenbasis M hc hM i,
    A (cfc (p := IsSelfAdjoint) f M (compactEigenbasis M hc hM i))⟫_ℂ=_
  rw [cfc_real_selfAdjoint_eigen M hM (compactEigenbasis_eigen M hc hM i)
    ((compactEigenbasis M hc hM).orthonormal.ne_zero i) hf,map_smul,inner_smul_right]

lemma compact_cutoff_product_diagonal_summable (M A : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {f : ℝ → ℝ} (hf : Continuous f) {s : ℝ} (hs : 0<s)
    (hzero : ∀ x,|x|<s → f x=0) :
    Summable (fun i : CompactEigenIndex M => ‖⟪compactEigenbasis M hc hM i,
      (cfc (p := IsSelfAdjoint) f M*A) (compactEigenbasis M hc hM i)⟫_ℂ‖) ∧
    Summable (fun i : CompactEigenIndex M => ‖⟪compactEigenbasis M hc hM i,
      (A*cfc (p := IsSelfAdjoint) f M) (compactEigenbasis M hc hM i)⟫_ℂ‖) := by
  classical
  have hS := compactEigenbasis_abs_threshold_finite M hc hM hs
  constructor <;> apply summable_of_ne_finset_zero (s := hS.toFinset) <;> intro i hi
  · rw [compact_cfc_product_diagonal M A hc hM hf i,
      hzero _ (lt_of_not_ge (fun h => hi (hS.mem_toFinset.mpr h)))]
    simp
  · rw [compact_cfc_right_product_diagonal M A hc hM hf i,
      hzero _ (lt_of_not_ge (fun h => hi (hS.mem_toFinset.mpr h)))]
    simp

set_option maxHeartbeats 1200000 in
lemma compact_summed_translation_diagonal {n : ℕ}
    (M B S : H →L[ℂ] H) (X Y Q : Fin n → H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    (hQ : (∑ j : Fin n,Q j)=((n:ℝ)/2) • B+S)
    {φ φ' : ℝ → ℝ} (hφ : Continuous φ) (hφ' : Continuous φ')
    (i : CompactEigenIndex M) :
    let a := compactEigenbasis M hc hM
    let D := (∑ j : Fin n,X j*Y j)-((n:ℝ)/2) • (M*B)
    (∑ j : Fin n,
      (Complex.re ⟪a i,(cfc (p := IsSelfAdjoint) φ M*(M-(2:ℝ) • Q j)) (a i)⟫_ℂ/2-
        Complex.re ⟪a i,(cfc (p := IsSelfAdjoint) φ' M*X j*Y j) (a i)⟫_ℂ))=
      ((n:ℝ)/2)*(i.1.re*φ i.1.re-
        Complex.re ⟪a i,(B*cfc (p := IsSelfAdjoint)
          (fun x => φ x+x*φ' x) M) (a i)⟫_ℂ)-
      Complex.re ⟪a i,(S*cfc (p := IsSelfAdjoint) φ M) (a i)⟫_ℂ-
      Complex.re ⟪a i,(D*cfc (p := IsSelfAdjoint) φ' M) (a i)⟫_ℂ := by
  dsimp only
  let a := compactEigenbasis M hc hM
  have hsm (v : H) (z : ℝ) : z • v=(z:ℂ) • v :=
    (IsScalarTower.algebraMap_smul ℂ z v).symm
  have hreal : (i.1.re:ℂ)=i.1 := Complex.conj_eq_iff_re.mp (compactEigenbasis_conj M hc hM i)
  have hMi : M (a i)=(i.1.re:ℂ) • a i := by
    rw [hreal]
    exact compactEigenbasis_eigen M hc hM i
  have hMB : ⟪a i,(M*B) (a i)⟫_ℂ=(i.1.re:ℂ)*⟪a i,B (a i)⟫_ℂ :=
    selfAdjoint_eigen_left_entry M hM hMi (Complex.conj_ofReal _) (B (a i))
  have hQdiag : (∑ j : Fin n,⟪a i,Q j (a i)⟫_ℂ)=
      (((n:ℝ)/2):ℂ)*⟪a i,B (a i)⟫_ℂ+⟪a i,S (a i)⟫_ℂ := by
    rw [← inner_sum,← sum_apply,hQ,add_apply,smul_apply,inner_add_right]
    rw [hsm,inner_smul_right]
    push_cast
    rfl
  have hXYdiag : ⟪a i,(∑ j : Fin n,X j*Y j) (a i)⟫_ℂ=
      ∑ j : Fin n,⟪a i,(X j*Y j) (a i)⟫_ℂ := by rw [sum_apply,inner_sum]
  have hN : ⟪a i,a i⟫_ℂ=1 := inner_self_eq_one_of_norm_eq_one (a.orthonormal.norm_eq_one i)
  simp only [a] at hMi hMB hQdiag hXYdiag hN
  have hpsi : Continuous (fun x : ℝ => φ x+x*φ' x) := hφ.add (continuous_id.mul hφ')
  rw [compact_cfc_right_product_diagonal M B hc hM hpsi i]
  simp only [mul_assoc]
  simp only [
    compact_cfc_product_diagonal M _ hc hM hφ,
    compact_cfc_product_diagonal M _ hc hM hφ',
    compact_cfc_right_product_diagonal M _ hc hM hφ,
    compact_cfc_right_product_diagonal M _ hc hM hφ',
    sub_apply,smul_apply,inner_sub_right,hsm,inner_smul_right,
    hMi,hN,hXYdiag,hMB,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.sub_re,Complex.add_re,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,

    sub_zero,mul_one,Finset.sum_sub_distrib,← Finset.mul_sum]
  have hQr := congrArg Complex.re hQdiag
  norm_num [Complex.re_sum] at hQr
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,
    mul_zero,zero_mul,add_zero,sub_zero]
  have hdivide (v z q : ℝ) : v*(z-2*q)/2=v*z/2-v*q := by ring
  simp_rw [hdivide]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  rw [hQr]
  ring

set_option maxHeartbeats 1600000 in
lemma compact_summed_translation_trace {n : ℕ}
    (M B S : H →L[ℂ] H) (X Y Q : Fin n → H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    (hQ : (∑ j : Fin n,Q j)=((n:ℝ)/2) • B+S)
    {φ φ' : ℝ → ℝ} (hφ : Continuous φ) (hφ' : Continuous φ')
    {s : ℝ} (hs : 0<s) (hzero : ∀ x,|x|<s → φ x=0)
    (hzero' : ∀ x,|x|<s → φ' x=0) :
    let a := compactEigenbasis M hc hM
    let D := (∑ j : Fin n,X j*Y j)-((n:ℝ)/2) • (M*B)
    (∑ j : Fin n,
      (Complex.re (∑' i : CompactEigenIndex M,⟪a i,
        (cfc (p := IsSelfAdjoint) φ M*(M-(2:ℝ) • Q j)) (a i)⟫_ℂ)/2-
      (∑' i : CompactEigenIndex M,Complex.re ⟪a i,
        (cfc (p := IsSelfAdjoint) φ' M*X j*Y j) (a i)⟫_ℂ)))=
      ((n:ℝ)/2)*((∑' i : CompactEigenIndex M,i.1.re*φ i.1.re)-
        (∑' i : CompactEigenIndex M,Complex.re ⟪a i,
          (B*cfc (p := IsSelfAdjoint) (fun x => φ x+x*φ' x) M) (a i)⟫_ℂ))-
      (∑' i : CompactEigenIndex M,Complex.re ⟪a i,
        (S*cfc (p := IsSelfAdjoint) φ M) (a i)⟫_ℂ)-
      (∑' i : CompactEigenIndex M,Complex.re ⟪a i,
        (D*cfc (p := IsSelfAdjoint) φ' M) (a i)⟫_ℂ) := by
  dsimp only
  let a := compactEigenbasis M hc hM
  let D := (∑ j : Fin n,X j*Y j)-((n:ℝ)/2) • (M*B)
  let F := cfc (p := IsSelfAdjoint) φ M
  let F' := cfc (p := IsSelfAdjoint) φ' M
  let ψ' := fun x : ℝ => φ x+x*φ' x
  let q (j : Fin n) (i : CompactEigenIndex M) :=
    Complex.re ⟪a i,(F*(M-(2:ℝ) • Q j)) (a i)⟫_ℂ/2-
      Complex.re ⟪a i,(F'*X j*Y j) (a i)⟫_ℂ
  have hreal {u : CompactEigenIndex M → ℂ} (hu : Summable u) :
      Summable (fun i => (u i).re) := (hu.hasSum.mapL Complex.reCLM).summable
  have hA (j : Fin n) : Summable (fun i : CompactEigenIndex M =>
      ⟪a i,(F*(M-(2:ℝ) • Q j)) (a i)⟫_ℂ) :=
    (compact_cutoff_product_diagonal_summable M _ hc hM hφ hs hzero).1.of_norm
  have hB (j : Fin n) : Summable (fun i : CompactEigenIndex M =>
      ⟪a i,(F'*X j*Y j) (a i)⟫_ℂ) := by
    simpa only [mul_assoc] using
      (compact_cutoff_product_diagonal_summable M (X j*Y j) hc hM hφ' hs hzero').1.of_norm
  have hq (j : Fin n) : Summable (q j) := (hreal (hA j) |>.div_const 2).sub (hreal (hB j))
  have hqt (j : Fin n) :
      Complex.re (∑' i : CompactEigenIndex M,⟪a i,(F*(M-(2:ℝ) • Q j)) (a i)⟫_ℂ)/2-
        (∑' i : CompactEigenIndex M,Complex.re ⟪a i,(F'*X j*Y j) (a i)⟫_ℂ)=
      ∑' i : CompactEigenIndex M,q j i := by
    rw [Complex.re_tsum (hA j)]
    dsimp only [q]
    rw [((hreal (hA j)).div_const 2).tsum_sub (hreal (hB j)),tsum_div_const]
  have hψ : Summable (fun i : CompactEigenIndex M => i.1.re*φ i.1.re) :=
    compact_cutoff_spectral_summable M hc hM (f := fun x => x*φ x)
      hs (fun x hx => by rw [hzero x hx]; ring)
  have hψ' : Continuous ψ' := hφ.add (continuous_id.mul hφ')
  have hψzero : ∀ x,|x|<s → ψ' x=0 := by
    intro x hx
    dsimp only [ψ']
    rw [hzero x hx,hzero' x hx]
    ring
  have hBB := hreal (compact_cutoff_product_diagonal_summable M B hc hM hψ' hs hψzero).2.of_norm
  have hSS := hreal (compact_cutoff_product_diagonal_summable M S hc hM hφ hs hzero).2.of_norm
  have hDD := hreal (compact_cutoff_product_diagonal_summable M D hc hM hφ' hs hzero').2.of_norm
  change (∑ j : Fin n,
    (Complex.re (∑' i : CompactEigenIndex M,⟪a i,(F*(M-(2:ℝ) • Q j)) (a i)⟫_ℂ)/2-
      (∑' i : CompactEigenIndex M,Complex.re ⟪a i,(F'*X j*Y j) (a i)⟫_ℂ)))=_
  simp_rw [hqt]
  rw [← Summable.tsum_finsetSum (fun j (_ : j∈Finset.univ) => hq j)]
  have hpoint (i : CompactEigenIndex M) :
      (∑ j : Fin n,q j i)=((n:ℝ)/2)*(i.1.re*φ i.1.re-
        Complex.re ⟪a i,(B*cfc (p := IsSelfAdjoint) ψ' M) (a i)⟫_ℂ)-
      Complex.re ⟪a i,(S*F) (a i)⟫_ℂ-Complex.re ⟪a i,(D*F') (a i)⟫_ℂ :=
    compact_summed_translation_diagonal M B S X Y Q hc hM hQ hφ hφ' i
  simp_rw [hpoint]
  rw [(((hψ.sub hBB).mul_left ((n:ℝ)/2)).sub hSS).tsum_sub hDD,
    ((hψ.sub hBB).mul_left ((n:ℝ)/2)).tsum_sub hSS,tsum_mul_left,hψ.tsum_sub hBB]

end Compact

local instance (d : ℕ) : ContinuousFunctionalCalculus ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

set_option maxHeartbeats 800000 in
lemma actualScalar_coordinate_square_sum {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    let P := domainFourierProjection hs
    (∑ j : Fin d,P*boundedMultiplier _ (scalarCoordinateSquareSlopeTop E t r j)*P)=
      E • (P*boundedMultiplier _ (scalarSlopeTop E t r)*P)+
      P*boundedMultiplier _ (scalarRadialWeightTop false E t R e r)*P := by
  dsimp only
  have he : (∑ j : Fin d,scalarCoordinateSquareSlopeTop E t r j)=
      scalarRadiusSlopeTop E t r := by
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr (fun j : Fin d =>
        scalarCoordinateSquareSlopeTop_coeFn E t r j),
      Lp.coeFn_finsetSum Finset.univ (fun j : Fin d => scalarCoordinateSquareSlopeTop E t r j),
      scalarRadiusSlopeTop_coeFn E t r] with x hj hsum hr
    rw [hsum,hr]
    simp only [Finset.sum_apply,hj,scalarCoordinateSquareSlope,scalarRadiusSlope,
      ← Complex.ofReal_sum]
    congr 1
    rw [← Finset.sum_mul,← EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have hsum : (∑ j : Fin d,boundedMultiplier _ (scalarCoordinateSquareSlopeTop E t r j))=
      boundedMultiplier _ (∑ j : Fin d,scalarCoordinateSquareSlopeTop E t r j) := by
    exact (map_sum (boundedMultiplierRealMap (angularFrequencyMeasure d))
      (fun j : Fin d => scalarCoordinateSquareSlopeTop E t r j) Finset.univ).symm
  rw [hsum,he,scalarRadialWeightMultiplier_literal]
  change domainFourierProjection hs*boundedMultiplier _ (scalarRadiusSlopeTop E t r)*
      domainFourierProjection hs=E • (domainFourierProjection hs*
        boundedMultiplier _ (scalarSlopeTop E t r)*domainFourierProjection hs)+
      domainFourierProjection hs*(boundedMultiplier _ (scalarRadiusSlopeTop E t r)-
        E • boundedMultiplier _ (scalarSlopeTop E t r))*domainFourierProjection hs
  have hms (U U' : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure d)) (z : ℝ) : U*(z • U')=z • (U*U') := comp_smul U z U'
  have hsm (U U' : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure d)) (z : ℝ) : (z • U)*U'=z • (U*U') := smul_comp z U U'
  simp only [mul_sub,sub_mul,hms,hsm]
  module

set_option maxHeartbeats 2000000 in
/-- Summed translation error for the scalar multiplier. The test
constant is fixed before the dimension, domain and translation. -/
theorem actualScalar_summed_evolution_trace_uniform
    (φ : ℝ → ℝ) (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → φ x=0) :
    ∃ L : ℝ≥0,LipschitzWith L (deriv (deriv φ)) ∧
    ∀ {d K : ℕ} (_hd : 4≤d) (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
      {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (_hp : 0<volume Ω) (_hf : volume Ω<⊤)
      {ι : Type*} [Countable ι] (_b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)*P
    let B := P*boundedMultiplier _ (scalarSlopeTop ((d:ℝ)/2) t r)*P
    let S := P*boundedMultiplier _ (scalarRadialWeightTop false ((d:ℝ)/2) t R e r)*P
    let X := fun j => P*boundedMultiplier _ (scalarCoordinateProfileTop ((d:ℝ)/2) t r j)*P
    let Y := fun j => P*boundedMultiplier _ (scalarCoordinateSlopeTop ((d:ℝ)/2) t r j)*P
    let D := (∑ j : Fin d,X j*Y j)-((d:ℝ)/2) • (M*B)
    ∃ hc : IsCompactOperator M,∃ hM : IsSelfAdjoint M,
    let a := compactEigenbasis M hc hM
    let Z := P*cfc (p := IsSelfAdjoint) φ M*P
    let Z' := P*cfc (p := IsSelfAdjoint) (deriv φ) M*P
    let Zψ' := P*cfc (p := IsSelfAdjoint) (fun x => φ x+x*deriv φ x) M*P
    |((d:ℝ)/2)*((∑' i : CompactEigenIndex M,i.1.re*φ i.1.re)-
        (∑' i : CompactEigenIndex M,Complex.re ⟪a i,(B*Zψ') (a i)⟫_ℂ))-
      (∑' i : CompactEigenIndex M,Complex.re ⟪a i,(S*Z) (a i)⟫_ℂ)-
      (∑' i : CompactEigenIndex M,Complex.re ⟪a i,(D*Z') (a i)⟫_ℂ)|≤
      (L:ℝ)/12*40*Real.sqrt (scalarYKernelConstant t*scalarMidpointFourthConstant t)*
        Real.sqrt ((d:ℝ)/2)*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have h0 : φ 0=0 := hzero 0 (by simpa using hs0)
  obtain ⟨L,hL,htrace⟩ := actualScalar_summed_smooth_translation_trace φ hcφ hφ h0
  refine ⟨L,hL,?_⟩
  intro d K hd t R e r Ω hs hp hf ι _ b
  dsimp only
  obtain ⟨hc,hM,hbound⟩ := htrace hd t R e r hs hp hf b
  dsimp only at hc hM hbound
  refine ⟨hc,hM,?_⟩
  let P := domainFourierProjection hs
  let M := P*boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)*P
  let B := P*boundedMultiplier _ (scalarSlopeTop ((d:ℝ)/2) t r)*P
  let S := P*boundedMultiplier _ (scalarRadialWeightTop false ((d:ℝ)/2) t R e r)*P
  let X := fun j => P*boundedMultiplier _ (scalarCoordinateProfileTop ((d:ℝ)/2) t r j)*P
  let Y := fun j => P*boundedMultiplier _ (scalarCoordinateSlopeTop ((d:ℝ)/2) t r j)*P
  let Q := fun j => P*boundedMultiplier _ (scalarCoordinateSquareSlopeTop ((d:ℝ)/2) t r j)*P
  have hQ : (∑ j : Fin d,Q j)=((d:ℝ)/2) • B+S :=
    actualScalar_coordinate_square_sum hs ((d:ℝ)/2) t R e r
  have hφ1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hzero' : ∀ x,|x|<s → deriv φ x=0 :=
    cutoff_derivative_zero (fun x => (hφ.differentiable (by simp) x).hasDerivAt) hzero
  have hpsi : Continuous (fun x : ℝ => φ x+x*deriv φ x) :=
    hφ.continuous.add (continuous_id.mul hφ1.continuous)
  have hpsi0 : φ 0+0*deriv φ 0=0 := by rw [h0]; ring
  have hPP : P*P=P := domainFourierProjection_idempotent hs
  have hPA : P*M=M := by
    dsimp [M]
    simp only [← mul_assoc,hPP]
  have hP := domainFourierProjection_isSelfAdjoint hs
  have hsupp (f : ℝ → ℝ) (hfc : Continuous f) (hf0 : f 0=0) :
      P*cfc (p := IsSelfAdjoint) f M*P=cfc (p := IsSelfAdjoint) f M := by
    have hh := compact_cfc_projection_support M P hc hM hP hPA hfc hf0
    exact (congrArg (fun T => T*P) hh.1).trans hh.2
  have hid := compact_summed_translation_trace M B S X Y Q hc hM hQ
    hφ.continuous hφ1.continuous hs0 hzero hzero'
  change |((d:ℝ)/2)*((∑' i : CompactEigenIndex M,i.1.re*φ i.1.re)-
      (∑' i : CompactEigenIndex M,Complex.re ⟪compactEigenbasis M hc hM i,
        (B*(P*cfc (p := IsSelfAdjoint) (fun x => φ x+x*deriv φ x) M*P))
          (compactEigenbasis M hc hM i)⟫_ℂ))-
    (∑' i : CompactEigenIndex M,Complex.re ⟪compactEigenbasis M hc hM i,
      (S*(P*cfc (p := IsSelfAdjoint) φ M*P)) (compactEigenbasis M hc hM i)⟫_ℂ)-
    (∑' i : CompactEigenIndex M,Complex.re ⟪compactEigenbasis M hc hM i,
      (((∑ j : Fin d,X j*Y j)-((d:ℝ)/2) • (M*B))*
        (P*cfc (p := IsSelfAdjoint) (deriv φ) M*P)) (compactEigenbasis M hc hM i)⟫_ℂ)|≤_
  rw [hsupp φ hφ.continuous h0,hsupp (deriv φ) hφ1.continuous (hzero' 0 (by simpa using hs0)),
    hsupp (fun x => φ x+x*deriv φ x) hpsi hpsi0,← hid]
  exact hbound

end HighDimPolya

end
end

/-! ## Scalar compensation and its relative spectral trace

The polynomial spectral terms are retained explicitly, and then compared
with their free integral. No scalar evolution estimate is a hypothesis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace NNReal ContDiff
set_option backward.isDefEq.respectTransparency false

section Compact
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

set_option maxHeartbeats 1200000 in
lemma compact_scalar_compensation_diagonal (M S D : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M) (t : ℝ)
    {φ φ' : ℝ → ℝ} (hφ : Continuous φ) (hφ' : Continuous φ')
    (i : CompactEigenIndex M) :
    let a := compactEigenbasis M hc hM
    let F := cfc (p := IsSelfAdjoint) φ M
    let F' := cfc (p := IsSelfAdjoint) φ' M
    Complex.re ⟪a i,(S*F) (a i)⟫_ℂ+Complex.re ⟪a i,(D*F') (a i)⟫_ℂ=
      Complex.re ⟪a i,((S+M)*F) (a i)⟫_ℂ+
      Complex.re ⟪a i,((D-t • M+M*M)*F') (a i)⟫_ℂ+
      (t*i.1.re*φ' i.1.re-i.1.re*φ i.1.re-i.1.re^2*φ' i.1.re) := by
  dsimp only
  let a := compactEigenbasis M hc hM
  have hsm (v : H) (z : ℝ) : z • v=(z:ℂ) • v :=
    (IsScalarTower.algebraMap_smul ℂ z v).symm
  have hreal : (i.1.re:ℂ)=i.1 := Complex.conj_eq_iff_re.mp (compactEigenbasis_conj M hc hM i)
  have hMi : M (a i)=(i.1.re:ℂ) • a i := by
    rw [hreal]
    exact compactEigenbasis_eigen M hc hM i
  have hM2 : (M*M) (a i)=(i.1.re:ℂ)^2 • a i := by
    change M (M (a i))=_
    rw [hMi,map_smul,hMi,smul_smul,pow_two]
  have hN : ⟪a i,a i⟫_ℂ=1 := inner_self_eq_one_of_norm_eq_one (a.orthonormal.norm_eq_one i)
  simp only [a] at hMi hM2 hN
  simp only [compact_cfc_right_product_diagonal M _ hc hM hφ,
    compact_cfc_right_product_diagonal M _ hc hM hφ',
    add_apply,sub_apply,smul_apply,inner_add_right,inner_sub_right,hsm,inner_smul_right,
    hMi,hM2,hN,inner_smul_right,Complex.add_re,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,
    ← Complex.ofReal_pow,mul_one]
  ring

set_option maxHeartbeats 1200000 in
lemma compact_scalar_compensation_trace (M S D : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M) (t : ℝ)
    {φ φ' : ℝ → ℝ} (hφ : Continuous φ) (hφ' : Continuous φ')
    {s : ℝ} (hs : 0<s) (hzero : ∀ x,|x|<s → φ x=0)
    (hzero' : ∀ x,|x|<s → φ' x=0) :
    let a := compactEigenbasis M hc hM
    let F := cfc (p := IsSelfAdjoint) φ M
    let F' := cfc (p := IsSelfAdjoint) φ' M
    (∑' i : CompactEigenIndex M,Complex.re ⟪a i,(S*F) (a i)⟫_ℂ)+
      (∑' i : CompactEigenIndex M,Complex.re ⟪a i,(D*F') (a i)⟫_ℂ)=
      (∑' i : CompactEigenIndex M,Complex.re ⟪a i,((S+M)*F) (a i)⟫_ℂ)+
      (∑' i : CompactEigenIndex M,Complex.re ⟪a i,((D-t • M+M*M)*F') (a i)⟫_ℂ)+
      (∑' i : CompactEigenIndex M,
        (t*i.1.re*φ' i.1.re-i.1.re*φ i.1.re-i.1.re^2*φ' i.1.re)) := by
  dsimp only
  have hr (A : H →L[ℂ] H) (f : ℝ → ℝ) (hf : Continuous f)
      (hz : ∀ x,|x|<s → f x=0) : Summable (fun i : CompactEigenIndex M =>
        Complex.re ⟪compactEigenbasis M hc hM i,
          (A*cfc (p := IsSelfAdjoint) f M) (compactEigenbasis M hc hM i)⟫_ℂ) :=
    ((compact_cutoff_product_diagonal_summable M A hc hM hf hs hz).2.of_norm.hasSum.mapL
      Complex.reCLM).summable
  have hpoly : Summable (fun i : CompactEigenIndex M =>
      t*i.1.re*φ' i.1.re-i.1.re*φ i.1.re-i.1.re^2*φ' i.1.re) :=
    compact_cutoff_spectral_summable M hc hM
      (f := fun x => t*x*φ' x-x*φ x-x^2*φ' x) hs
      (fun x hx => by rw [hzero x hx,hzero' x hx]; ring)
  rw [← (hr S φ hφ hzero).tsum_add (hr D φ' hφ' hzero')]
  simp_rw [compact_scalar_compensation_diagonal M S D hc hM t hφ hφ']
  rw [((hr (S+M) φ hφ hzero).add (hr (D-t • M+M*M) φ' hφ' hzero')).tsum_add hpoly,
    (hr (S+M) φ hφ hzero).tsum_add (hr (D-t • M+M*M) φ' hφ' hzero')]

end Compact

local instance (d : ℕ) : ContinuousFunctionalCalculus ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

set_option maxHeartbeats 1600000 in
/-- A compact smooth test's actual full spectral trace minus its free
angular integral. The coefficient depends on t and the test alone. -/
theorem actualScalar_test_spectral_trace_continuousCoefficient (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    ∃ C : ℝ → ℝ,Continuous C ∧ (∀ t,0≤C t) ∧
      ∀ (t : ℝ) {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤),
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)*P
    |(∑' i : CompactEigenIndex M,f i.1.re)-
      realVolume Ω*(∫ x,f (profile (t-(‖x+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d)|≤
      C t*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hCg : Continuous scalarProfileCommutatorConstant := by
    change Continuous (fun t : ℝ => 5*Real.exp (4*|t|)^2*radialTranslationConstant)
    fun_prop
  refine ⟨fun t => schwartzSecondOrderMoment (realCompactSchwartzTest f hc hsmooth)*
    scalarProfileCommutatorConstant t,continuous_const.mul hCg,
    fun t => mul_nonneg (schwartzSecondOrderMoment_nonneg _)
      (scalarProfileCommutatorConstant_nonneg t),?_⟩
  intro t d K hd R e r Ω hs hp hf
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  dsimp only
  let P := domainFourierProjection hs
  let G := boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
  let M := P*G*P
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable ι := hilbertBasis_countable_of_separable b
  have hMc : IsCompactOperator M := isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b
    (actualScalar_compression_HS hs ((d:ℝ)/2) t R e r b)
  have hMa : IsSelfAdjoint M :=
    (liftedInterpolationMultiplier_isSelfAdjoint ((d:ℝ)/2) t R e r 0).conjugate_self
      (domainFourierProjection_isSelfAdjoint hs)
  let a := compactEigenbasis M hMc hMa
  let : Countable (CompactEigenIndex M) := hilbertBasis_countable_of_separable a
  have h0 : f 0=0 := hzero 0 (by simpa using hs0)
  obtain ⟨Lf,hLf,habs,ht⟩ := actualScalar_mixed_trace_minus_free hd t R e r hs hp hf a
    (H := fun _ : ℝ => 1) (LH := 0) (LipschitzWith.const 1)
    (B := 1) (by norm_num) (fun _ => by norm_num) f hc hsmooth h0
  have hG : IsSelfAdjoint G := liftedInterpolationMultiplier_isSelfAdjoint ((d:ℝ)/2) t R e r 0
  have hPP : P*P=P := domainFourierProjection_idempotent hs
  have hPA : P*M=M := by dsimp [M]; simp only [← mul_assoc,hPP]
  have hsupp := compact_cfc_projection_support M P hMc hMa
    (domainFourierProjection_isSelfAdjoint hs) hPA hsmooth.continuous h0
  have hPF : P*cfc (p := IsSelfAdjoint) f M*P=cfc (p := IsSelfAdjoint) f M :=
    (congrArg (fun A => A*P) hsupp.1).trans hsupp.2
  change |(∑' i,Complex.re ⟪a i,
    ((P*cfc (p := IsSelfAdjoint) (fun _ : ℝ => 1) G*P)*
      (P*cfc (p := IsSelfAdjoint) f M*P)) (a i)⟫_ℂ)-
    realVolume Ω*(∫ x,1*f (liftedInterpolationSymbol ((d:ℝ)/2) t R e r 0 x)
      ∂angularFrequencyMeasure d)|≤_ at ht
  have hOne : cfc (p := IsSelfAdjoint) (fun _ : ℝ => 1) G=1 :=
    cfc_const_one ℝ G hG
  rw [hOne,hPF,mul_one,hPP,hsupp.1] at ht
  simp only [one_mul,liftedInterpolationSymbol_zero,NNReal.coe_zero,zero_mul,add_zero] at ht
  have htrace := compact_cfc_spectral_trace_in_basis M hMc hMa hsmooth.continuous
    (compact_cutoff_spectral_summable M hMc hMa hs0 hzero) a
  rw [htrace.2] at ht
  exact ht

theorem actualScalar_test_spectral_trace_uniform (t : ℝ) (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    ∃ C : ℝ,0≤C ∧ ∀ {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤),
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)*P
    |(∑' i : CompactEigenIndex M,f i.1.re)-
      realVolume Ω*(∫ x,f (profile (t-(‖x+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d)|≤
      C*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨C,_,hC,htrace⟩ :=
    actualScalar_test_spectral_trace_continuousCoefficient f hc hsmooth hs0 hzero
  exact ⟨C t,hC t,htrace t⟩

set_option maxHeartbeats 2000000 in
/-- The time-dependent polynomial is controlled by three fixed tests.
The full spectral sums and free angular integrals are literally linear. -/
theorem actualScalar_polynomial_test_spectral_trace_continuousCoefficient
    (φ : ℝ → ℝ) (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → φ x=0) :
    ∃ C : ℝ → ℝ,Continuous C ∧ (∀ t,0≤C t) ∧
      ∀ (t : ℝ) {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤),
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)*P
    let h := fun x : ℝ => t*x*deriv φ x-x*φ x-x^2*deriv φ x
    |(∑' i : CompactEigenIndex M,h i.1.re)-
      realVolume Ω*(∫ x,h (profile (t-(‖x+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d)|≤
      C t*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hφ1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hzero' : ∀ x,|x|<s → deriv φ x=0 :=
    cutoff_derivative_zero (fun x => (hφ.differentiable (by simp) x).hasDerivAt) hzero
  let f₁ := fun x : ℝ => x*deriv φ x
  let f₂ := fun x : ℝ => x*φ x
  let f₃ := fun x : ℝ => x^2*deriv φ x
  have hc₁ : HasCompactSupport f₁ := hcφ.deriv.mul_left
  have hc₂ : HasCompactSupport f₂ := hcφ.mul_left
  have hc₃ : HasCompactSupport f₃ := hcφ.deriv.mul_left
  have hd₁ : ContDiff ℝ ∞ f₁ := contDiff_id.mul hφ1
  have hd₂ : ContDiff ℝ ∞ f₂ := contDiff_id.mul hφ
  have hd₃ : ContDiff ℝ ∞ f₃ := (contDiff_id.pow 2).mul hφ1
  have hz₁ : ∀ x,|x|<s → f₁ x=0 := fun x hx => by simp only [f₁,hzero' x hx,mul_zero]
  have hz₂ : ∀ x,|x|<s → f₂ x=0 := fun x hx => by simp only [f₂,hzero x hx,mul_zero]
  have hz₃ : ∀ x,|x|<s → f₃ x=0 := fun x hx => by simp only [f₃,hzero' x hx,mul_zero]
  obtain ⟨C₁,hcC₁,hC₁,h₁⟩ :=
    actualScalar_test_spectral_trace_continuousCoefficient f₁ hc₁ hd₁ hs0 hz₁
  obtain ⟨C₂,hcC₂,hC₂,h₂⟩ :=
    actualScalar_test_spectral_trace_continuousCoefficient f₂ hc₂ hd₂ hs0 hz₂
  obtain ⟨C₃,hcC₃,hC₃,h₃⟩ :=
    actualScalar_test_spectral_trace_continuousCoefficient f₃ hc₃ hd₃ hs0 hz₃
  refine ⟨fun t => |t| * C₁ t+C₂ t+C₃ t,
    ((continuous_id.abs.mul hcC₁).add hcC₂).add hcC₃,
    fun t => add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (hC₁ t)) (hC₂ t))
      (hC₃ t),?_⟩
  intro t d K hd R e r Ω hs hp hf
  dsimp only
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let p : ℝ := (d:ℝ)/2
  let P := domainFourierProjection hs
  let M := P*boundedMultiplier _ (liftedInterpolationSymbolTop p t R e r 0)*P
  let g := fun x : Ambient d => profile (t-(‖x+r‖^2-p))
  let W := weylTerm Ω p*heatDeficit Ω p
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable ι := hilbertBasis_countable_of_separable b
  have hMc : IsCompactOperator M := isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b
    (actualScalar_compression_HS hs p t R e r b)
  have hMa : IsSelfAdjoint M :=
    (liftedInterpolationMultiplier_isSelfAdjoint p t R e r 0).conjugate_self
      (domainFourierProjection_isSelfAdjoint hs)
  have hs₁ := compact_cutoff_spectral_summable M hMc hMa hs0 hz₁
  have hs₂ := compact_cutoff_spectral_summable M hMc hMa hs0 hz₂
  have hs₃ := compact_cutoff_spectral_summable M hMc hMa hs0 hz₃
  have hi (f : ℝ → ℝ) (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f)
      (hz : ∀ x,|x|<s → f x=0) :
      Integrable (fun x => f (g x)) (angularFrequencyMeasure d) := by
    obtain ⟨L,hL⟩ := realCompactSmooth_lipschitz f hc hd
    apply ((integrable_shiftedScalarProfile p t r).norm.const_mul (L:ℝ)).mono'
      (hL.continuous.comp (continuous_profile.comp (by fun_prop))).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      have hf0 : f 0=0 := hz 0 (by simpa using hs0)
      simpa only [hf0,sub_zero,Function.comp_apply] using hL.norm_sub_le (g x) 0
  have hi₁ := hi f₁ hc₁ hd₁ hz₁
  have hi₂ := hi f₂ hc₂ hd₂ hz₂
  have hi₃ := hi f₃ hc₃ hd₃ hz₃
  have hi₁₂ : Integrable (fun x => t*f₁ (g x)-f₂ (g x)) (angularFrequencyMeasure d) :=
    (hi₁.const_mul t).sub hi₂
  let T₁ := (∑' i : CompactEigenIndex M,f₁ i.1.re)-
    realVolume Ω*(∫ x,f₁ (g x) ∂angularFrequencyMeasure d)
  let T₂ := (∑' i : CompactEigenIndex M,f₂ i.1.re)-
    realVolume Ω*(∫ x,f₂ (g x) ∂angularFrequencyMeasure d)
  let T₃ := (∑' i : CompactEigenIndex M,f₃ i.1.re)-
    realVolume Ω*(∫ x,f₃ (g x) ∂angularFrequencyMeasure d)
  have h₁t : |T₁|≤C₁ t*W := h₁ t hd R e r hs hp hf
  have h₂t : |T₂|≤C₂ t*W := h₂ t hd R e r hs hp hf
  have h₃t : |T₃|≤C₃ t*W := h₃ t hd R e r hs hp hf
  have he : (∑' i : CompactEigenIndex M,
      (t*i.1.re*deriv φ i.1.re-i.1.re*φ i.1.re-i.1.re^2*deriv φ i.1.re))-
      realVolume Ω*(∫ x,(t*g x*deriv φ (g x)-g x*φ (g x)-g x^2*deriv φ (g x))
        ∂angularFrequencyMeasure d)=t*T₁-T₂-T₃ := by
    have hp₁ (x : ℝ) : t*x*deriv φ x=t*f₁ x := by dsimp [f₁]; ring
    simp_rw [hp₁]
    change (∑' i : CompactEigenIndex M,(t*f₁ i.1.re-f₂ i.1.re-f₃ i.1.re))-
      realVolume Ω*(∫ x,(t*f₁ (g x)-f₂ (g x)-f₃ (g x))
        ∂angularFrequencyMeasure d)=t*T₁-T₂-T₃
    rw [((hs₁.mul_left t).sub hs₂).tsum_sub hs₃,
      (hs₁.mul_left t).tsum_sub hs₂,tsum_mul_left,
      integral_sub hi₁₂ hi₃,
      integral_sub (hi₁.const_mul t) hi₂,integral_const_mul]
    dsimp [T₁,T₂,T₃]
    ring
  change |(∑' i : CompactEigenIndex M,
      (t*i.1.re*deriv φ i.1.re-i.1.re*φ i.1.re-i.1.re^2*deriv φ i.1.re))-
      realVolume Ω*(∫ x,(t*g x*deriv φ (g x)-g x*φ (g x)-g x^2*deriv φ (g x))
        ∂angularFrequencyMeasure d)|≤(|t| * C₁ t+C₂ t+C₃ t)*W
  rw [he]
  calc
    |t*T₁-T₂-T₃| ≤ |t*T₁-T₂|+|T₃| := abs_sub _ _
    _ ≤ |t*T₁|+|T₂|+|T₃| := add_le_add (abs_sub _ _) le_rfl
    _ = |t| * |T₁|+|T₂|+|T₃| := by rw [abs_mul]
    _ ≤ |t| * (C₁ t*W)+C₂ t*W+C₃ t*W :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁t (abs_nonneg _)) h₂t) h₃t
    _ = _ := by ring

set_option maxHeartbeats 2400000 in
/-- The scalar summed identity after both compensations and all
polynomial spectral terms have been compared with their free integrals.
The remaining free identity is integration by parts, not an assumption. -/
theorem actualScalar_summed_trace_minus_free_continuousCoefficient
    (φ : ℝ → ℝ) (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → φ x=0) :
    ∃ C : ℝ → ℝ,Continuous C ∧ (∀ t,0≤C t) ∧
      ∀ (t : ℝ) {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤),
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)*P
    let B := P*boundedMultiplier _ (scalarSlopeTop ((d:ℝ)/2) t r)*P
    ∃ hc : IsCompactOperator M,∃ hM : IsSelfAdjoint M,
    let a := compactEigenbasis M hc hM
    let Zψ' := P*cfc (p := IsSelfAdjoint) (fun x => φ x+x*deriv φ x) M*P
    |((d:ℝ)/2)*((∑' i : CompactEigenIndex M,i.1.re*φ i.1.re)-
        (∑' i : CompactEigenIndex M,Complex.re ⟪a i,(B*Zψ') (a i)⟫_ℂ))-
      realVolume Ω*(∫ x,
        (‖x+r‖^2-(d:ℝ)/2)*profileSlope (t-(‖x+r‖^2-(d:ℝ)/2))*
          φ (profile (t-(‖x+r‖^2-(d:ℝ)/2)))+
        (‖x+r‖^2-(d:ℝ)/2)*profile (t-(‖x+r‖^2-(d:ℝ)/2))*
          profileSlope (t-(‖x+r‖^2-(d:ℝ)/2))*
          deriv φ (profile (t-(‖x+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d)|≤
      C t*Real.sqrt ((d:ℝ)/2)*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hφ1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hzero' : ∀ x,|x|<s → deriv φ x=0 :=
    cutoff_derivative_zero (fun x => (hφ.differentiable (by simp) x).hasDerivAt) hzero
  have h0 : φ 0=0 := hzero 0 (by simpa using hs0)
  have h0' : deriv φ 0=0 := hzero' 0 (by simpa using hs0)
  obtain ⟨L,hL,hraw⟩ := actualScalar_summed_evolution_trace_uniform φ hcφ hφ hs0 hzero
  obtain ⟨ClFun,hClc,hCl0,hlAll⟩ := scalar_sb_compensated_trace_continuousCoefficient φ hcφ hφ h0
  obtain ⟨CqFun,hCqc,hCq0,hqAll⟩ :=
    scalar_D_compensated_trace_continuousCoefficient (deriv φ) hcφ.deriv hφ1 hs0 hzero'
  obtain ⟨ChFun,hChc,hCh0,hhAll⟩ :=
    actualScalar_polynomial_test_spectral_trace_continuousCoefficient φ hcφ hφ hs0 hzero
  let AFun (t : ℝ) := (L:ℝ)/12*40*
    Real.sqrt (scalarYKernelConstant t*scalarMidpointFourthConstant t)
  have hA0 (t : ℝ) : 0≤AFun t := by dsimp [AFun]; positivity
  have hAc : Continuous AFun := by
    dsimp [AFun,scalarYKernelConstant,scalarMidpointRadiusConstant,scalarMidpointFourthConstant]
    fun_prop
  refine ⟨fun t => AFun t+ClFun t+CqFun t+ChFun t,
    ((hAc.add hClc).add hCqc).add hChc,
    fun t => add_nonneg (add_nonneg (add_nonneg (hA0 t) (hCl0 t)) (hCq0 t))
      (hCh0 t),?_⟩
  intro t d K hd R e r Ω hs hp hf
  let A := AFun t
  let Cl := ClFun t
  let Cq := CqFun t
  let Ch := ChFun t
  have hCl := hCl0 t
  have hCq := hCq0 t
  have hCh := hCh0 t
  have hl := hlAll t (d := d) (K := K)
  have hq := hqAll t (d := d) (K := K)
  have hh := hhAll t (d := d) (K := K)
  let h : ℝ → ℝ := fun x => t*x*deriv φ x-x*φ x-x^2*deriv φ x
  have hhc : HasCompactSupport h := by
    exact ((hcφ.deriv.mul_left (f := fun x : ℝ => t*x)).sub
      (hcφ.mul_left (f := fun x : ℝ => x))).sub
      (hcφ.deriv.mul_left (f := fun x : ℝ => x^2))
  have hhs : ContDiff ℝ ∞ h := by
    exact (((contDiff_const.mul contDiff_id).mul hφ1).sub
      (contDiff_id.mul hφ)).sub ((contDiff_id.pow 2).mul hφ1)
  have hhz : ∀ x,|x|<s → h x=0 := by
    intro x hx
    dsimp only [h]
    rw [hzero x hx,hzero' x hx]
    ring
  dsimp only
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable ι := hilbertBasis_countable_of_separable b
  obtain ⟨hc,hM,hbound⟩ := hraw hd t R e r hs hp hf b
  dsimp only at hc hM hbound
  refine ⟨hc,hM,?_⟩
  let p : ℝ := (d:ℝ)/2
  let P := domainFourierProjection hs
  let M := P*boundedMultiplier _ (liftedInterpolationSymbolTop p t R e r 0)*P
  let B := P*boundedMultiplier _ (scalarSlopeTop p t r)*P
  let S := P*boundedMultiplier _ (scalarRadialWeightTop false p t R e r)*P
  let X := fun j => P*boundedMultiplier _ (scalarCoordinateProfileTop p t r j)*P
  let Y := fun j => P*boundedMultiplier _ (scalarCoordinateSlopeTop p t r j)*P
  let D := (∑ j : Fin d,X j*Y j)-p • (M*B)
  let a := compactEigenbasis M hc hM
  let : Countable (CompactEigenIndex M) := hilbertBasis_countable_of_separable a
  let Z := P*cfc (p := IsSelfAdjoint) φ M*P
  let Z' := P*cfc (p := IsSelfAdjoint) (deriv φ) M*P
  let W := weylTerm Ω p*heatDeficit Ω p
  let g := fun x : Ambient d => profile (t-(‖x+r‖^2-p))
  let l := fun x : Ambient d => scalarCompensatedWeight false t (‖x+r‖^2-p)*φ (g x)
  let q := fun x : Ambient d => scalarCompensatedWeight true t (‖x+r‖^2-p)*deriv φ (g x)
  let k := fun x : Ambient d => h (g x)
  let T := p*((∑' i : CompactEigenIndex M,i.1.re*φ i.1.re)-
    (∑' i : CompactEigenIndex M,Complex.re ⟪a i,
      (B*(P*cfc (p := IsSelfAdjoint) (fun x => φ x+x*deriv φ x) M*P)) (a i)⟫_ℂ))
  let Tl := ∑' i : CompactEigenIndex M,Complex.re ⟪a i,((S+M)*Z) (a i)⟫_ℂ
  let Tq := ∑' i : CompactEigenIndex M,Complex.re ⟪a i,((D-t • M+M*M)*Z') (a i)⟫_ℂ
  let Th := ∑' i : CompactEigenIndex M,h i.1.re
  have hPP : P*P=P := domainFourierProjection_idempotent hs
  have hPA : P*M=M := by dsimp [M]; simp only [← mul_assoc,hPP]
  have hsupp (f : ℝ → ℝ) (hfc : Continuous f) (hf0 : f 0=0) :
      P*cfc (p := IsSelfAdjoint) f M*P=cfc (p := IsSelfAdjoint) f M := by
    have hh := compact_cfc_projection_support M P hc hM
      (domainFourierProjection_isSelfAdjoint hs) hPA hfc hf0
    exact (congrArg (fun T => T*P) hh.1).trans hh.2
  have hcomp := compact_scalar_compensation_trace M S D hc hM t
    hφ.continuous hφ1.continuous hs0 hzero hzero'
  change (∑' i : CompactEigenIndex M,Complex.re ⟪a i,(S*cfc (p := IsSelfAdjoint) φ M) (a i)⟫_ℂ)+
    (∑' i : CompactEigenIndex M,Complex.re ⟪a i,(D*cfc (p := IsSelfAdjoint) (deriv φ) M) (a i)⟫_ℂ)=
    (∑' i : CompactEigenIndex M,Complex.re ⟪a i,((S+M)*cfc (p := IsSelfAdjoint) φ M) (a i)⟫_ℂ)+
    (∑' i : CompactEigenIndex M,Complex.re ⟪a i,
      ((D-t • M+M*M)*cfc (p := IsSelfAdjoint) (deriv φ) M) (a i)⟫_ℂ)+Th at hcomp
  change |T-(∑' i : CompactEigenIndex M,Complex.re ⟪a i,(S*Z) (a i)⟫_ℂ)-
    (∑' i : CompactEigenIndex M,Complex.re ⟪a i,(D*Z') (a i)⟫_ℂ)|≤A*Real.sqrt p*W at hbound
  have hraw' : |T-(Tl+Tq+Th)|≤A*Real.sqrt p*W := by
    dsimp only [Z,Z'] at hbound
    rw [hsupp φ hφ.continuous h0,hsupp (deriv φ) hφ1.continuous h0'] at hbound
    dsimp only [Tl,Tq,Z,Z']
    rw [hsupp φ hφ.continuous h0,hsupp (deriv φ) hφ1.continuous h0']
    have he := hcomp.symm
    rw [he]
    simpa only [sub_add_eq_sub_sub] using hbound
  have hlt := (hl hd R e r hs hp hf a).2
  have hqt := (hq hd R e r hs hp hf a).2
  have hht := hh hd R e r hs hp hf
  change |Tl-realVolume Ω*(∫ x,l x ∂angularFrequencyMeasure d)|≤Cl*W at hlt
  change |Tq-realVolume Ω*(∫ x,q x ∂angularFrequencyMeasure d)|≤Cq*W at hqt
  change |Th-realVolume Ω*(∫ x,k x ∂angularFrequencyMeasure d)|≤Ch*W at hht
  have htotal : |T-(realVolume Ω*(∫ x,l x ∂angularFrequencyMeasure d)+
      realVolume Ω*(∫ x,q x ∂angularFrequencyMeasure d)+
      realVolume Ω*(∫ x,k x ∂angularFrequencyMeasure d))|≤
      A*Real.sqrt p*W+(Cl+Cq+Ch)*W := by
    rcases abs_le.mp hraw' with ⟨hr0,hr1⟩
    rcases abs_le.mp hlt with ⟨hl0,hl1⟩
    rcases abs_le.mp hqt with ⟨hq0,hq1⟩
    rcases abs_le.mp hht with ⟨hh0,hh1⟩
    apply abs_le.mpr
    constructor <;> nlinarith only [hr0,hr1,hl0,hl1,hq0,hq1,hh0,hh1]
  obtain ⟨Lf,hLf⟩ := realCompactSmooth_lipschitz φ hcφ hφ
  obtain ⟨Lf',hLf'⟩ := realCompactSmooth_lipschitz (deriv φ) hcφ.deriv hφ1
  obtain ⟨Lh,hLh⟩ := realCompactSmooth_lipschitz h hhc hhs
  have hil : Integrable l (angularFrequencyMeasure d) :=
    (scalarCompensated_mixed_free_trace false p t R e r hs a hLf h0).1
  have hiq : Integrable q (angularFrequencyMeasure d) :=
    (scalarCompensated_mixed_free_trace true p t R e r hs a hLf' h0').1
  have hik : Integrable k (angularFrequencyMeasure d) := by
    apply ((integrable_shiftedScalarProfile p t r).norm.const_mul (Lh:ℝ)).mono'
      (hLh.continuous.comp (continuous_profile.comp (by fun_prop))).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      have h0h : h 0=0 := hhz 0 (by simpa using hs0)
      simpa only [k,g,h0h,sub_zero,Function.comp_apply] using hLh.norm_sub_le (g x) 0
  have hsum : realVolume Ω*(∫ x,l x ∂angularFrequencyMeasure d)+
      realVolume Ω*(∫ x,q x ∂angularFrequencyMeasure d)+
      realVolume Ω*(∫ x,k x ∂angularFrequencyMeasure d)=
      realVolume Ω*(∫ x,
        (‖x+r‖^2-p)*profileSlope (t-(‖x+r‖^2-p))*φ (g x)+
        (‖x+r‖^2-p)*g x*profileSlope (t-(‖x+r‖^2-p))*deriv φ (g x)
        ∂angularFrequencyMeasure d) := by
    rw [← mul_add,← mul_add,← integral_add hil hiq]
    have hilq : Integrable (fun x => l x+q x) (angularFrequencyMeasure d) := hil.add hiq
    rw [← integral_add hilq hik]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp [l,q,k,h,g,scalarCompensatedWeight,scalarCompensatedLinear,scalarCompensatedQuadratic]
      ring
  rw [hsum] at htotal
  have hdim : 0<d := by omega
  have hW : 0≤W := by
    have ha := (heatDeficit_bounds hdim hs hp hf
      (half_pos (by exact_mod_cast hdim : (0:ℝ)<d))).1.le
    have hw : 0≤weylTerm Ω p := by
      convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
        (radialWeylDensity_pos hdim).le using 1
      dsimp [p,weylTerm,radialWeylDensity]
      ring
    exact mul_nonneg hw ha
  have hsqrt : 1≤Real.sqrt p := by
    have hp2 : 1≤p := by
      have hdr : (4:ℝ)≤d := by exact_mod_cast hd
      dsimp [p]
      linarith
    simpa using Real.sqrt_le_sqrt hp2
  change |T-realVolume Ω*(∫ x,
    (‖x+r‖^2-p)*profileSlope (t-(‖x+r‖^2-p))*φ (g x)+
    (‖x+r‖^2-p)*g x*profileSlope (t-(‖x+r‖^2-p))*deriv φ (g x)
    ∂angularFrequencyMeasure d)|≤(A+Cl+Cq+Ch)*Real.sqrt p*W
  apply htotal.trans
  nlinarith only [mul_nonneg (mul_nonneg (add_nonneg (add_nonneg hCl hCq) hCh)
    (sub_nonneg.mpr hsqrt)) hW]

theorem actualScalar_summed_trace_minus_free_uniform
    (t : ℝ) (φ : ℝ → ℝ) (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → φ x=0) :
    ∃ C : ℝ,0≤C ∧ ∀ {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤),
    let P := domainFourierProjection hs
    let M := P*boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)*P
    let B := P*boundedMultiplier _ (scalarSlopeTop ((d:ℝ)/2) t r)*P
    ∃ hc : IsCompactOperator M,∃ hM : IsSelfAdjoint M,
    let a := compactEigenbasis M hc hM
    let Zψ' := P*cfc (p := IsSelfAdjoint) (fun x => φ x+x*deriv φ x) M*P
    |((d:ℝ)/2)*((∑' i : CompactEigenIndex M,i.1.re*φ i.1.re)-
        (∑' i : CompactEigenIndex M,Complex.re ⟪a i,(B*Zψ') (a i)⟫_ℂ))-
      realVolume Ω*(∫ x,
        (‖x+r‖^2-(d:ℝ)/2)*profileSlope (t-(‖x+r‖^2-(d:ℝ)/2))*
          φ (profile (t-(‖x+r‖^2-(d:ℝ)/2)))+
        (‖x+r‖^2-(d:ℝ)/2)*profile (t-(‖x+r‖^2-(d:ℝ)/2))*
          profileSlope (t-(‖x+r‖^2-(d:ℝ)/2))*
          deriv φ (profile (t-(‖x+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d)|≤
      C*Real.sqrt ((d:ℝ)/2)*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨C,_,hC,htrace⟩ :=
    actualScalar_summed_trace_minus_free_continuousCoefficient φ hcφ hφ hs0 hzero
  exact ⟨C t,hC t,htrace t⟩

end HighDimPolya

end
end

/-! ## Exact free scalar evolution identity

The radial integration by parts uses integer powers of the radius.
It includes odd dimensions and keeps the angular Fourier measure.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false

lemma scalar_radius_profile_tendsto_zero (p t : ℝ) :
    Tendsto (fun u : ℝ => profile (t-(u^2-p))) atTop (𝓝 0) := by
  have hsq : Tendsto (fun u : ℝ => u^2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)
  have harg : Tendsto (fun u : ℝ => t-(u^2-p)) atTop atBot := by
    convert tendsto_atBot_add_const_right atTop (t+p)
      (tendsto_neg_atTop_atBot.comp hsq) using 1
    funext u
    dsimp only [Function.comp_apply]
    ring
  have he := Real.tendsto_exp_atBot.comp (harg.const_mul_atBot (by norm_num : (0:ℝ)<4))
  have hl := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp
    (show Tendsto (fun u : ℝ => 1+Real.exp (4*(t-(u^2-p)))) atTop (𝓝 1) by
      simpa only [add_zero,Function.comp_apply] using he.const_add 1)
  simpa only [profile,Real.log_one,zero_div,Function.comp_def] using hl.div_const 4

lemma scalar_continuous_integrableOn_Ioi_of_eventually_zero
    {f : ℝ → ℝ} (hc : Continuous f) (hz : ∀ᶠ u in atTop,f u=0) :
    IntegrableOn f (Ioi 0) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 hz
  have hi : IntegrableOn f (Ioi B) := integrableOn_zero.congr_fun
    (fun u hu => (hB u hu.le).symm) measurableSet_Ioi
  refine (integrableOn_union.mpr ⟨hc.integrableOn_Icc (a := 0) (b := B),hi⟩).mono_set ?_
  intro u hu
  by_cases hb : u≤B
  · exact Or.inl ⟨hu.le,hb⟩
  · exact Or.inr (lt_of_not_ge hb)

set_option maxHeartbeats 1600000 in
lemma scalar_radius_free_ibp {d : ℕ} (hd : 0<d) (t : ℝ)
    {ψ ψ' : ℝ → ℝ} (hc : Continuous ψ) (hc' : Continuous ψ')
    (hder : ∀ x,HasDerivAt ψ (ψ' x) x)
    {s : ℝ} (hs : 0<s) (hz : ∀ x,|x|<s → ψ x=0)
    (hz' : ∀ x,|x|<s → ψ' x=0) :
    let p := (d:ℝ)/2
    let g (u : ℝ) := profile (t-(u^2-p))
    let b (u : ℝ) := profileSlope (t-(u^2-p))
    IntegrableOn (fun u : ℝ => u^(d-1)*ψ (g u)) (Ioi 0) ∧
    IntegrableOn (fun u : ℝ => u^(d-1)*(u^2*ψ' (g u)*b u)) (Ioi 0) ∧
    p*(∫ u in Ioi (0:ℝ),u^(d-1)*ψ (g u))=
      ∫ u in Ioi (0:ℝ),u^(d-1)*(u^2*ψ' (g u)*b u) := by
  dsimp only
  let p := (d:ℝ)/2
  let g (u : ℝ) := profile (t-(u^2-p))
  let b (u : ℝ) := profileSlope (t-(u^2-p))
  let A (u : ℝ) := u^(d-1)*ψ (g u)
  let B (u : ℝ) := u^(d-1)*(u^2*ψ' (g u)*b u)
  let F (u : ℝ) := u^d*ψ (g u)
  have hgc : Continuous g := continuous_profile.comp (by fun_prop)
  have hbc : Continuous b := continuous_profileSlope.comp (by fun_prop)
  have ha : Continuous A := (continuous_id.pow _).mul (hc.comp hgc)
  have hb : Continuous B := (continuous_id.pow _).mul
    (((continuous_id.pow 2).mul (hc'.comp hgc)).mul hbc)
  have hfg : ∀ᶠ u in atTop,ψ (g u)=0 ∧ ψ' (g u)=0 := by
    filter_upwards [(scalar_radius_profile_tendsto_zero p t).eventually_lt_const hs] with u hu
    have hgu : |g u|<s := by rw [abs_of_pos (profile_pos _)]; exact hu
    exact ⟨hz _ hgu,hz' _ hgu⟩
  have hia : IntegrableOn A (Ioi 0) :=
    scalar_continuous_integrableOn_Ioi_of_eventually_zero ha (by
      filter_upwards [hfg] with u hu; dsimp [A]; rw [hu.1,mul_zero])
  have hib : IntegrableOn B (Ioi 0) :=
    scalar_continuous_integrableOn_Ioi_of_eventually_zero hb (by
      filter_upwards [hfg] with u hu; dsimp [B]; rw [hu.2]; ring)
  have hF : Continuous F := (continuous_id.pow _).mul (hc.comp hgc)
  have hlim : Tendsto F atTop (𝓝 0) := by
    apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [hfg] with u hu
    dsimp [F]; rw [hu.1,mul_zero]
  have hFd (u : ℝ) : HasDerivAt F ((d:ℝ)*A u-2*B u) u := by
    have hg := (hasDerivAt_profile (t-(u^2-p))).comp u
      (((hasDerivAt_pow 2 u).sub_const p).const_sub t)
    convert (hasDerivAt_pow d u).mul ((hder (g u)).comp u hg) using 1
    · rfl
    · dsimp [A,B,g,b]
      simp only [pow_one]
      have hu : u^d=u^(d-1)*u := by
        conv_lhs => rw [show d=(d-1)+1 by omega,pow_succ]
      rw [hu]
      ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF.continuousAt.continuousWithinAt
    (fun u _ => hFd u) ((hia.const_mul (d:ℝ)).sub (hib.const_mul 2)) hlim
  have hF0 : F 0=0 := by dsimp [F]; rw [zero_pow (Nat.ne_of_gt hd),zero_mul]
  rw [hF0,sub_zero,integral_sub (hia.const_mul (d:ℝ)) (hib.const_mul 2),
    integral_const_mul,integral_const_mul] at hftc
  refine ⟨hia,hib,?_⟩
  change p*(∫ u in Ioi (0:ℝ),A u)=∫ u in Ioi (0:ℝ),B u
  dsimp [p]
  linarith only [hftc]

set_option maxHeartbeats 1600000 in
/-- Exact free radial identity in the angular frequency measure.
No compactness at infinity of the test is needed: at fixed dimension the
profile samples a bounded interval, and the test vanishes near zero. -/
theorem actualScalar_free_radial_identity {d : ℕ} (hd : 0<d) (t : ℝ)
    (r : Ambient d) {ψ ψ' : ℝ → ℝ} (hc : Continuous ψ) (hc' : Continuous ψ')
    (hder : ∀ x,HasDerivAt ψ (ψ' x) x) {s : ℝ} (hs : 0<s)
    (hz : ∀ x,|x|<s → ψ x=0) (hz' : ∀ x,|x|<s → ψ' x=0) :
    ((d:ℝ)/2)*(∫ x,ψ (profile (t-(‖x+r‖^2-(d:ℝ)/2)))
      ∂angularFrequencyMeasure d)=
      ∫ x,‖x+r‖^2*ψ' (profile (t-(‖x+r‖^2-(d:ℝ)/2)))*
        profileSlope (t-(‖x+r‖^2-(d:ℝ)/2)) ∂angularFrequencyMeasure d := by
  have hdim : 0<Module.finrank ℝ (Ambient d) := by simpa [Ambient] using hd
  let : Nontrivial (Ambient d) := Module.nontrivial_of_finrank_pos hdim
  have hrad := (scalar_radius_free_ibp hd t hc hc' hder hs hz hz').2.2
  rw [integral_add_right_eq_self (fun x : Ambient d =>
    ψ (profile (t-(‖x‖^2-(d:ℝ)/2)))) r,
    integral_add_right_eq_self (fun x : Ambient d =>
      ‖x‖^2*ψ' (profile (t-(‖x‖^2-(d:ℝ)/2)))*
        profileSlope (t-(‖x‖^2-(d:ℝ)/2))) r]
  simp only [angularFrequencyMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0≤((2*Real.pi)^d)⁻¹)]
  rw [integral_fun_norm_addHaar volume (fun u : ℝ =>
      ψ (profile (t-(u^2-(d:ℝ)/2)))),
    integral_fun_norm_addHaar volume (fun u : ℝ =>
      u^2*ψ' (profile (t-(u^2-(d:ℝ)/2)))*profileSlope (t-(u^2-(d:ℝ)/2)))]
  simp only [finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul]
  dsimp only at hrad
  linear_combination (((2*Real.pi)^d)⁻¹*(d:ℝ)*volume.real (Metric.ball (0:Ambient d) 1))*hrad

set_option maxHeartbeats 1000000 in
lemma actualScalar_free_radial_integrable {d : ℕ} (hd : 0<d) (t : ℝ)
    (r : Ambient d) {w f : ℝ → ℝ} (hw : Continuous w) (hc : Continuous f)
    {s : ℝ} (hs : 0<s) (hz : ∀ x,|x|<s → f x=0) :
    Integrable (fun x : Ambient d =>
      w ‖x+r‖*f (profile (t-(‖x+r‖^2-(d:ℝ)/2)))) (angularFrequencyMeasure d) := by
  have hdim : 0<Module.finrank ℝ (Ambient d) := by simpa [Ambient] using hd
  let : Nontrivial (Ambient d) := Module.nontrivial_of_finrank_pos hdim
  have hi : IntegrableOn (fun u : ℝ =>
      u^(d-1)*(w u*f (profile (t-(u^2-(d:ℝ)/2))))) (Ioi 0) := by
    apply scalar_continuous_integrableOn_Ioi_of_eventually_zero
      ((continuous_id.pow _).mul (hw.mul (hc.comp (continuous_profile.comp (by fun_prop)))))
    filter_upwards [(scalar_radius_profile_tendsto_zero ((d:ℝ)/2) t).eventually_lt_const hs]
      with u hu
    change u^(d-1)*(w u*f (profile (t-(u^2-(d:ℝ)/2))))=0
    rw [hz _ (by rw [abs_of_pos (profile_pos _)]; exact hu)]
    ring
  have hiV : Integrable (fun x : Ambient d =>
      w ‖x‖*f (profile (t-(‖x‖^2-(d:ℝ)/2)))) volume := by
    apply (integrable_fun_norm_addHaar (E := Ambient d) volume
      (f := fun u : ℝ => w u*f (profile (t-(u^2-(d:ℝ)/2))))).2
    simpa only [finrank_euclideanSpace_fin,smul_eq_mul] using hi
  exact (hiV.smul_measure ENNReal.ofReal_ne_top).comp_add_right r

set_option maxHeartbeats 1600000 in
/-- The free counterpart of the scalar summed identity, after subtraction
of its t derivative. All integrals are actual integrable functions. -/
theorem actualScalar_free_evolution_identity {d : ℕ} (hd : 0<d) (t : ℝ)
    (r : Ambient d) {ψ ψ' : ℝ → ℝ} (hc : Continuous ψ) (hc' : Continuous ψ')
    (hder : ∀ x,HasDerivAt ψ (ψ' x) x) {s : ℝ} (hs : 0<s)
    (hz : ∀ x,|x|<s → ψ x=0) (hz' : ∀ x,|x|<s → ψ' x=0) :
    ((d:ℝ)/2)*((∫ x,ψ (profile (t-(‖x+r‖^2-(d:ℝ)/2)))
      ∂angularFrequencyMeasure d)-
      (∫ x,ψ' (profile (t-(‖x+r‖^2-(d:ℝ)/2)))*
        profileSlope (t-(‖x+r‖^2-(d:ℝ)/2)) ∂angularFrequencyMeasure d))=
      ∫ x,(‖x+r‖^2-(d:ℝ)/2)*ψ' (profile (t-(‖x+r‖^2-(d:ℝ)/2)))*
        profileSlope (t-(‖x+r‖^2-(d:ℝ)/2)) ∂angularFrequencyMeasure d := by
  let p := (d:ℝ)/2
  let g (x : Ambient d) := profile (t-(‖x+r‖^2-p))
  let b (x : Ambient d) := profileSlope (t-(‖x+r‖^2-p))
  have hiU : Integrable (fun x : Ambient d => ‖x+r‖^2*ψ' (g x)*b x)
      (angularFrequencyMeasure d) := by
    convert actualScalar_free_radial_integrable hd t r
      (w := fun u : ℝ => u^2*profileSlope (t-(u^2-p)))
      ((continuous_id.pow 2).mul (continuous_profileSlope.comp (by fun_prop))) hc' hs hz'
      using 1
    funext x
    dsimp [g,b]
    ring
  have hiB : Integrable (fun x : Ambient d => ψ' (g x)*b x)
      (angularFrequencyMeasure d) := by
    convert actualScalar_free_radial_integrable hd t r
      (w := fun u : ℝ => profileSlope (t-(u^2-p)))
      (continuous_profileSlope.comp (by fun_prop)) hc' hs hz' using 1
    funext x
    dsimp [g,b]
    ring
  have hI := actualScalar_free_radial_identity hd t r hc hc' hder hs hz hz'
  change p*(∫ x,ψ (g x) ∂angularFrequencyMeasure d)=
    ∫ x,‖x+r‖^2*ψ' (g x)*b x ∂angularFrequencyMeasure d at hI
  change p*((∫ x,ψ (g x) ∂angularFrequencyMeasure d)-
    (∫ x,ψ' (g x)*b x ∂angularFrequencyMeasure d))=
    ∫ x,(‖x+r‖^2-p)*ψ' (g x)*b x ∂angularFrequencyMeasure d
  have hf (x : Ambient d) : (‖x+r‖^2-p)*ψ' (g x)*b x=
      ‖x+r‖^2*ψ' (g x)*b x-p*(ψ' (g x)*b x) := by ring
  simp_rw [hf]
  rw [integral_sub hiU (hiB.const_mul p),integral_const_mul,← hI]
  ring

set_option maxHeartbeats 1600000 in
theorem actualScalar_free_test_identity {d : ℕ} (hd : 0<d) (t : ℝ)
    (r : Ambient d) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {s : ℝ} (hs : 0<s) (hz : ∀ x,|x|<s → φ x=0) :
    ((d:ℝ)/2)*((∫ x,profile (t-(‖x+r‖^2-(d:ℝ)/2))*
        φ (profile (t-(‖x+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d)-
      (∫ x,(φ (profile (t-(‖x+r‖^2-(d:ℝ)/2)))+
        profile (t-(‖x+r‖^2-(d:ℝ)/2))*deriv φ (profile (t-(‖x+r‖^2-(d:ℝ)/2))))*
        profileSlope (t-(‖x+r‖^2-(d:ℝ)/2)) ∂angularFrequencyMeasure d))=
      ∫ x,(‖x+r‖^2-(d:ℝ)/2)*profileSlope (t-(‖x+r‖^2-(d:ℝ)/2))*
          φ (profile (t-(‖x+r‖^2-(d:ℝ)/2)))+
        (‖x+r‖^2-(d:ℝ)/2)*profile (t-(‖x+r‖^2-(d:ℝ)/2))*
          profileSlope (t-(‖x+r‖^2-(d:ℝ)/2))*
          deriv φ (profile (t-(‖x+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d := by
  have hdφ := fun x => (hφ.differentiable (by simp) x).hasDerivAt
  have hcφ' := (contDiff_infty_iff_deriv.mp hφ).2.continuous
  have hz' := cutoff_derivative_zero hdφ hz
  have hdψ (x : ℝ) : HasDerivAt (fun y => y*φ y) (φ x+x*deriv φ x) x := by
    convert (hasDerivAt_id x).mul (hdφ x) using 1
    · rfl
    · simp only [id_eq,one_mul]
  have hI := actualScalar_free_evolution_identity hd t r
    (ψ := fun x => x*φ x) (ψ' := fun x => φ x+x*deriv φ x)
    (continuous_id.mul hφ.continuous) (hφ.continuous.add (continuous_id.mul hcφ')) hdψ hs
    (fun x hx => by rw [hz x hx,mul_zero])
    (fun x hx => by rw [hz x hx,hz' x hx]; ring)
  refine hI.trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring

end HighDimPolya

end
end

/-! ## Scalar relative trace differential estimate

This uses the summed operator identity, both compensations, the
polynomial spectral trace comparison and the exact free integration by
parts. It is a differential estimate, not the integrated scalar lemma.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace NNReal ContDiff
set_option backward.isDefEq.respectTransparency false

local instance (d : ℕ) : ContinuousFunctionalCalculus ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

/-- The relative spectral trace of the scalar compressed
multiplier, with the entire compact eigenindex and its multiplicities.
The differential theorem proves that the test vanishes on the kernel. -/
def actualScalarRelativeTrace {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (E R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  let P := domainFourierProjection hs
  let G := boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop E t R e r 0)
  (∑' i : CompactEigenIndex (P*G*P),f i.1.re)-
    realVolume Ω*(∫ x,f (profile (t-(‖x+r‖^2-E))) ∂angularFrequencyMeasure d)

set_option maxHeartbeats 2400000 in
/-- The full relative scalar trace satisfies R'−R=O(p⁻¹/² Wα).
The coefficient is chosen before dimension, domain and translation.
No trace, counting, trial-space or averaging estimate is an input. -/
theorem actualScalar_relative_trace_derivative_continuousCoefficient
    (φ : ℝ → ℝ) (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → φ x=0) :
    ∃ C : ℝ → ℝ,Continuous C ∧ (∀ t,0≤C t) ∧
      ∀ (t : ℝ) {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤),
    ∃ δ : ℝ,
      HasDerivAt (actualScalarRelativeTrace hs ((d:ℝ)/2) R e r (fun x => x*φ x)) δ t ∧
      |δ-actualScalarRelativeTrace hs ((d:ℝ)/2) R e r (fun x => x*φ x) t|≤
        (C t/Real.sqrt ((d:ℝ)/2))*
          (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨CFun,hCc,hC0,hboundAll⟩ :=
    actualScalar_summed_trace_minus_free_continuousCoefficient φ hcφ hφ hs0 hzero
  refine ⟨CFun,hCc,hC0,?_⟩
  intro t d K hd R e r Ω hs hp hf
  let C := CFun t
  have hbound := hboundAll t (d := d) (K := K)
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let p := (d:ℝ)/2
  let P := domainFourierProjection hs
  let G (v : ℝ) := boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop p v R e r 0)
  let M (v : ℝ) := P*G v*P
  let B := P*boundedMultiplier _ (scalarSlopeTop p t r)*P
  let ψ := fun x : ℝ => x*φ x
  let ψ' := fun x : ℝ => φ x+x*deriv φ x
  let W := weylTerm Ω p*heatDeficit Ω p
  obtain ⟨hMc,hMa,hb⟩ := hbound hd R e r hs hp hf
  let a := compactEigenbasis (M t) hMc hMa
  let : Countable (CompactEigenIndex (M t)) := hilbertBasis_countable_of_separable a
  let T := ∑' i : CompactEigenIndex (M t),i.1.re*φ i.1.re
  let T' := ∑' i : CompactEigenIndex (M t),Complex.re ⟪a i,
    (B*(P*cfc (p := IsSelfAdjoint) ψ' (M t)*P)) (a i)⟫_ℂ
  let I := ∫ x,ψ (profile (t-(‖x+r‖^2-p))) ∂angularFrequencyMeasure d
  let I' := ∫ x,ψ' (profile (t-(‖x+r‖^2-p)))*profileSlope (t-(‖x+r‖^2-p))
    ∂angularFrequencyMeasure d
  let J := ∫ x,
    (‖x+r‖^2-p)*profileSlope (t-(‖x+r‖^2-p))*φ (profile (t-(‖x+r‖^2-p)))+
    (‖x+r‖^2-p)*profile (t-(‖x+r‖^2-p))*profileSlope (t-(‖x+r‖^2-p))*
      deriv φ (profile (t-(‖x+r‖^2-p))) ∂angularFrequencyMeasure d
  have hψc : HasCompactSupport ψ := hcφ.mul_left
  have hψsmooth : ContDiff ℝ ∞ ψ := contDiff_id.mul hφ
  have hφ1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hψ'c : HasCompactSupport ψ' := hcφ.add (hcφ.deriv.mul_left)
  have hψ'smooth : ContDiff ℝ ∞ ψ' := hφ.add (contDiff_id.mul hφ1)
  obtain ⟨L,hLip⟩ := realCompactSmooth_lipschitz ψ hψc hψsmooth
  obtain ⟨L',hLip'⟩ := realCompactSmooth_lipschitz ψ' hψ'c hψ'smooth
  have hdψ (x : ℝ) : HasDerivAt ψ (ψ' x) x := by
    convert (hasDerivAt_id x).mul ((hφ.differentiable (by simp) x).hasDerivAt) using 1
    · rfl
    · dsimp [ψ']; simp only [one_mul]
  have hzψ : ∀ x,|x|<s → ψ x=0 := by
    intro x hx; dsimp [ψ]; rw [hzero x hx,mul_zero]
  have htime := actualScalar_time_relative_spectral_trace_hasDerivAt hs a p t R e r
    hLip hdψ hLip' hs0 hzψ
  have hδ : HasDerivAt (actualScalarRelativeTrace hs p R e r ψ) (T'-realVolume Ω*I') t := by
    exact htime
  refine ⟨T'-realVolume Ω*I',hδ,?_⟩
  have hfree : p*(I-I')=J := actualScalar_free_test_identity (by omega) t r hφ hs0 hzero
  change |p*(T-T')-realVolume Ω*J|≤C*Real.sqrt p*W at hb
  have hR : actualScalarRelativeTrace hs p R e r ψ t=T-realVolume Ω*I := rfl
  have hcancel : p*(T-T')-realVolume Ω*J=
      p*(actualScalarRelativeTrace hs p R e r ψ t-(T'-realVolume Ω*I')) := by
    rw [hR,← hfree]
    ring
  rw [hcancel] at hb
  have hp0 : 0<p := by
    have hdR : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
    exact half_pos hdR
  rw [abs_mul,abs_of_pos hp0,abs_sub_comm] at hb
  have hsq : Real.sqrt p^2=p := Real.sq_sqrt hp0.le
  have hsqp : 0<Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hdiv : p/Real.sqrt p=Real.sqrt p :=
    (div_eq_iff hsqp.ne').2 (by nlinarith only [hsq])
  have heq : p*((C/Real.sqrt p)*W)=C*Real.sqrt p*W := by
    calc p*((C/Real.sqrt p)*W)=C*(p/Real.sqrt p)*W := by ring
      _=C*Real.sqrt p*W := by rw [hdiv]
  change |(T'-realVolume Ω*I')-actualScalarRelativeTrace hs p R e r ψ t|≤(C/Real.sqrt p)*W
  apply (mul_le_mul_iff_right₀ hp0).mp
  nlinarith only [hb,heq]

theorem actualScalar_relative_trace_derivative_uniform
    (t : ℝ) (φ : ℝ → ℝ) (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → φ x=0) :
    ∃ C : ℝ,0≤C ∧ ∀ {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤),
    ∃ δ : ℝ,
      HasDerivAt (actualScalarRelativeTrace hs ((d:ℝ)/2) R e r (fun x => x*φ x)) δ t ∧
      |δ-actualScalarRelativeTrace hs ((d:ℝ)/2) R e r (fun x => x*φ x) t|≤
        (C/Real.sqrt ((d:ℝ)/2))*
          (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨C,_,hC,htrace⟩ :=
    actualScalar_relative_trace_derivative_continuousCoefficient φ hcφ hφ hs0 hzero
  exact ⟨C t,hC t,htrace t⟩

end HighDimPolya

end
end
