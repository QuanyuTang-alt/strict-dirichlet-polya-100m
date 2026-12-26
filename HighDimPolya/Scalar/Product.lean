/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Scalar.Quadratic
import Mathlib.Tactic

/-! # Products of compressed symbols -/

/-! ## The unsquared K₂ trace

The product-measure absolute integral is proved explicitly. The estimate
is linear in the heat deficit, uniformly in the translation and
in every integer dimension d ≥ 4.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def scalarK2MassDensity {d : ℕ} (Ω : Set (Ambient d)) (E t : ℝ)
    (r ξ η : Ambient d) : ℝ :=
  ‖ξ-η‖^2*profile (t-(‖ξ+r‖^2-E))*profileSlope (t-(‖η+r‖^2-E))*
    ‖domainFourierIndicator Ω (ξ-η)‖^2

lemma scalarK2MassDensity_nonneg {d : ℕ} (Ω : Set (Ambient d)) (E t : ℝ)
    (r ξ η : Ambient d) : 0 ≤ scalarK2MassDensity Ω E t r ξ η :=
  mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (profile_pos _).le)
    (profileSlope_pos _).le) (sq_nonneg _)

lemma scalarK2MassDensity_continuous {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) (E t : ℝ) (r : Ambient d) :
    Continuous (fun q : Ambient d×Ambient d => scalarK2MassDensity Ω E t r q.1 q.2) := by
  exact ((((by fun_prop : Continuous (fun q : Ambient d×Ambient d => ‖q.1-q.2‖^2)).mul
    (continuous_profile.comp (by fun_prop))).mul
      (continuous_profileSlope.comp (by fun_prop))).mul
        (((domainFourierIndicator_continuous hs hf).comp (by fun_prop)).norm.pow 2))

set_option maxHeartbeats 800000 in
theorem scalarK2_mass_probability {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (E t : ℝ) (r : Ambient d) :
    (∫⁻ ξ,∫⁻ η,ENNReal.ofReal (scalarK2MassDensity Ω E t r ξ η)
      ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d)=
      volume Ω*(∫⁻ v,∫⁻ ξ,ENNReal.ofReal (‖v‖^2*profile (t-(‖ξ+r‖^2-E))*
        profileSlope (t-(‖ξ+v+r‖^2-E))) ∂angularFrequencyMeasure d
          ∂fourierIntensityMeasure Ω) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have ht (ξ : Ambient d) :
      (∫⁻ η,ENNReal.ofReal (scalarK2MassDensity Ω E t r ξ η)
        ∂angularFrequencyMeasure d)=
      ∫⁻ v,ENNReal.ofReal (‖v‖^2*profile (t-(‖ξ+r‖^2-E))*
        profileSlope (t-(‖ξ+v+r‖^2-E)))*
          ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2) ∂angularFrequencyMeasure d := by
    rw [← lintegral_add_left_eq_self (μ := angularFrequencyMeasure d) _ ξ]
    apply lintegral_congr
    intro v
    dsimp [scalarK2MassDensity]
    rw [show ξ-(ξ+v) = -v by abel,norm_neg,domainFourierIndicator_norm_neg,
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sq_nonneg _) (profile_pos _).le)
        (profileSlope_pos _).le)]
  simp_rw [ht]
  have hm : Measurable (fun q : Ambient d×Ambient d =>
      ENNReal.ofReal (‖q.1‖^2*profile (t-(‖q.2+r‖^2-E))*
        profileSlope (t-(‖q.2+q.1+r‖^2-E)))) :=
    ((((by fun_prop : Continuous (fun q : Ambient d×Ambient d => ‖q.1‖^2)).mul
      (continuous_profile.comp (by fun_prop))).mul
        (continuous_profileSlope.comp (by fun_prop))).measurable.ennreal_ofReal)
  rw [lintegral_lintegral_swap]
  · have he :
        (∫⁻ v,∫⁻ ξ,ENNReal.ofReal (‖v‖^2*profile (t-(‖ξ+r‖^2-E))*
          profileSlope (t-(‖ξ+v+r‖^2-E)))*ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)
            ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d)=
        ∫⁻ v,ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)*
          (∫⁻ ξ,ENNReal.ofReal (‖v‖^2*profile (t-(‖ξ+r‖^2-E))*
            profileSlope (t-(‖ξ+v+r‖^2-E))) ∂angularFrequencyMeasure d)
              ∂angularFrequencyMeasure d := by
      apply lintegral_congr
      intro v
      rw [lintegral_mul_const',mul_comm]
      exact ENNReal.ofReal_ne_top
    rw [he]
    exact (lintegral_fourierIntensityMeasure hs hp hf _ hm.lintegral_prod_right').symm
  · exact ((hm.comp measurable_swap).mul
      (((domainFourierIndicator_continuous hs hf).norm.pow 2).measurable.comp
        measurable_snd |>.ennreal_ofReal)).aemeasurable

set_option maxHeartbeats 800000 in
theorem scalarK2_mass_uniform {d : ℕ} (hd : 4≤d) (t : ℝ) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    (∫⁻ ξ,∫⁻ η,ENNReal.ofReal (scalarK2MassDensity Ω ((d:ℝ)/2) t r ξ η)
      ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d) ≤
    ENNReal.ofReal (160*scalarMidpointSecondConstant t*
      weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have hdim : 0<d := by omega
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) :=
    fourierIntensityMeasure_isProbability hs hp hf
  rw [scalarK2_mass_probability hs hp hf]
  let C := 160*scalarMidpointSecondConstant t*radialWeylDensity d
  let L := fun v : Ambient d => 1-Real.exp (-‖v‖^2/4)
  have hC : 0≤C :=
    mul_nonneg (mul_nonneg (by norm_num) (scalarMidpointSecondConstant_nonneg t))
      (radialWeylDensity_pos hdim).le
  have hL (v : Ambient d) : 0≤L v :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg ‖v‖]))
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
    (fun v => actualScalar_slope_product_displacement_uniform hd t r v)
  change _ ≤ ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω at hle
  rw [← hInt] at hle
  apply (mul_le_mul_right hle (volume Ω)).trans_eq
  have hV : ENNReal.ofReal (realVolume Ω)=volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  rw [← hV,← ENNReal.ofReal_mul (show 0≤realVolume Ω from ENNReal.toReal_nonneg)]
  congr 1
  dsimp [C,weylTerm,radialWeylDensity]
  ring

def scalarK2WeightedKernel {d : ℕ} (Ω : Set (Ambient d)) (E t : ℝ) (r : Ambient d)
    (h : Lp ℂ 2 (angularFrequencyMeasure d)) (ξ η : Ambient d) : ℂ :=
  (‖ξ-η‖^2:ℝ) • ((profile (t-(‖ξ+r‖^2-E)):ℂ)*
    (profileSlope (t-(‖η+r‖^2-E)):ℂ)*conj (h ξ)*
      (‖domainFourierIndicator Ω (ξ-η)‖^2:ℝ))

lemma scalarK2WeightedKernel_norm {d : ℕ} (Ω : Set (Ambient d)) (E t : ℝ) (r : Ambient d)
    (h : Lp ℂ 2 (angularFrequencyMeasure d)) (ξ η : Ambient d) :
    ‖scalarK2WeightedKernel Ω E t r h ξ η‖=‖h ξ‖*scalarK2MassDensity Ω E t r ξ η := by
  dsimp [scalarK2WeightedKernel,scalarK2MassDensity]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖ξ-η‖),
    abs_of_nonneg (sq_nonneg ‖domainFourierIndicator Ω (ξ-η)‖),
    abs_of_pos (profile_pos _),abs_of_pos (profileSlope_pos _),Complex.norm_conj]
  ring

lemma scalarK2WeightedKernel_measurable {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) (E t : ℝ) (r : Ambient d)
    (h : Lp ℂ 2 (angularFrequencyMeasure d)) :
    Measurable (fun q : Ambient d×Ambient d => scalarK2WeightedKernel Ω E t r h q.1 q.2) := by
  dsimp [scalarK2WeightedKernel]
  apply Measurable.mul (by fun_prop)
  exact (((Complex.continuous_ofReal.comp (continuous_profile.comp (by fun_prop))).measurable.mul
    (Complex.continuous_ofReal.comp (continuous_profileSlope.comp (by fun_prop))).measurable).mul
      (Complex.continuous_conj.measurable.comp
        ((Lp.stronglyMeasurable h).measurable.comp measurable_fst))).mul
        (Complex.continuous_ofReal.comp
          (((domainFourierIndicator_continuous hs hf).comp (by fun_prop)).norm.pow 2)).measurable

set_option maxHeartbeats 800000 in
theorem scalarK2WeightedKernel_absolute_uniform {d : ℕ} (hd : 4≤d) (t : ℝ) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (h : Lp ℂ 2 (angularFrequencyMeasure d)) {A : ℝ} (hA : 0≤A)
    (hb : ∀ᵐ ξ ∂angularFrequencyMeasure d,‖h ξ‖≤A) :
    Integrable (fun q : Ambient d×Ambient d =>
      scalarK2WeightedKernel Ω ((d:ℝ)/2) t r h q.1 q.2)
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) ∧
    (∫⁻ ξ,∫⁻ η,ENNReal.ofReal ‖scalarK2WeightedKernel Ω ((d:ℝ)/2) t r h ξ η‖
      ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d) ≤
      ENNReal.ofReal A*ENNReal.ofReal (160*scalarMidpointSecondConstant t*
        weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  let μ := angularFrequencyMeasure d
  let F := scalarK2WeightedKernel Ω ((d:ℝ)/2) t r h
  have hm := scalarK2WeightedKernel_measurable hs hf ((d:ℝ)/2) t r h
  have hle : (∫⁻ ξ,∫⁻ η,ENNReal.ofReal ‖F ξ η‖ ∂μ ∂μ) ≤
      ENNReal.ofReal A*(∫⁻ ξ,∫⁻ η,ENNReal.ofReal
        (scalarK2MassDensity Ω ((d:ℝ)/2) t r ξ η) ∂μ ∂μ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hb] with ξ hξ
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro η
    change ENNReal.ofReal ‖scalarK2WeightedKernel Ω ((d:ℝ)/2) t r h ξ η‖ ≤
      ENNReal.ofReal A*ENNReal.ofReal (scalarK2MassDensity Ω ((d:ℝ)/2) t r ξ η)
    rw [scalarK2WeightedKernel_norm,← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hξ
      (scalarK2MassDensity_nonneg Ω _ _ _ _ _))
  have hbound := hle.trans (mul_le_mul' le_rfl (scalarK2_mass_uniform hd t r hs hp hf))
  refine ⟨⟨hm.aestronglyMeasurable,?_⟩,hbound⟩
  rw [hasFiniteIntegral_iff_norm,lintegral_prod _ hm.norm.ennreal_ofReal.aemeasurable]
  exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

set_option maxHeartbeats 800000 in
/-- The convergent K₂ trace has a Wα bound. The operator in this
statement is exactly (hP)† K₂, as in ScalarK2Trace; no change of weight
location or cyclic trace identity is hidden in the estimate. -/
theorem scalarK2_multiplier_trace_uniform {d : ℕ} (hd : 4≤d) (t : ℝ) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (h : Lp ℂ 2 (angularFrequencyMeasure d)) {A : ℝ} (hA : 0≤A)
    (hb : ∀ᵐ ξ ∂angularFrequencyMeasure d,‖h ξ‖≤A)
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    Summable (fun i => ‖⟪b i,(adjoint (weightedFourierProjection hs h)*
      scalarK2Operator hs ((d:ℝ)/2) t r) (b i)⟫_ℂ‖) ∧
    ENNReal.ofReal ‖∑' i,⟪b i,(adjoint (weightedFourierProjection hs h)*
      scalarK2Operator hs ((d:ℝ)/2) t r) (b i)⟫_ℂ‖ ≤
      ENNReal.ofReal A*ENNReal.ofReal (160*scalarMidpointSecondConstant t*
        weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have ht := scalarK2_multiplier_trace_kernel hs ((d:ℝ)/2) t r h b
  have habs := scalarK2WeightedKernel_absolute_uniform hd t r hs hp hf h hA hb
  refine ⟨(scalarK2_multiplier_trace_rows hs ((d:ℝ)/2) t r h b).1,?_⟩
  rw [ht.2.2]
  change ENNReal.ofReal ‖∫ ξ,∫ η,scalarK2WeightedKernel Ω ((d:ℝ)/2) t r h ξ η
    ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d‖ ≤ _
  rw [ofReal_norm]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  apply (lintegral_mono (fun ξ => eNorm_integral_le_lintegral_eNorm _)).trans
  simpa only [ofReal_norm] using habs.2

end HighDimPolya

end
end

/-! ## K₂-weighted compressed CFC replacement

An arbitrary HS weight is paired with the first-order Duhamel factor.
For the K₂, both factors have energy O(Wα), so the trace error
retains Wα. No norm-only replacement losing a square root is used.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 800000 in
lemma hsWeightedDuhamel_integrand_bound {ι : Type*}
    (P D G : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hG : IsSelfAdjoint G) (b : HilbertBasis ι ℂ H)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hD : hilbertSchmidtEnergy D b≤ENNReal.ofReal A)
    (hcomm : hilbertSchmidtEnergy (P*G-G*P) b≤ENNReal.ofReal B)
    (h v : ℝ) :
    Summable (fun i => ‖⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,weightedCompressionDuhamelIntegrand P D G h v (b i)⟫_ℂ‖)≤
      Real.sqrt (A*B) := by
  let U := operatorEvolution (Complex.I • G) v
  let V := operatorEvolution (Complex.I • (P*G*P)) (h-v)
  let S := weightedDuhamelFactor P D U
  let T := ordinaryDuhamelFactor P G V
  have hPn := selfAdjoint_projection_norm_le P hP hPP
  have hQn := selfAdjoint_complement_norm_le P hP hPP
  have hUn : ‖U‖≤1 := selfAdjoint_operatorEvolution_norm_le G hG v
  have hS : hilbertSchmidtEnergy S b≤ENNReal.ofReal A := by
    change hilbertSchmidtEnergy (((P*D*P)*U)*(1-P)) b≤_
    exact (hilbertSchmidtEnergy_mul_right_contraction _ _ b hQn).trans
      ((hilbertSchmidtEnergy_mul_right_contraction _ _ b hUn).trans
        ((hilbertSchmidtEnergy_mul_right_contraction _ _ b hPn).trans
          ((hilbertSchmidtEnergy_mul_left_contraction _ _ b hPn).trans hD)))
  have hT : hilbertSchmidtEnergy T b≤ENNReal.ofReal B :=
    (ordinaryDuhamelFactor_energy_le P G V hP hPP
      (selfAdjoint_operatorEvolution_norm_le _ (hG.conjugate_self hP) (h-v)) b).trans hcomm
  have hSr : (hilbertSchmidtEnergy S b).toReal≤A := by
    simpa only [ENNReal.toReal_ofReal hA] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
  have hTr : (hilbertSchmidtEnergy T b).toReal≤B := by
    simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
  have ht := hilbertSchmidt_pair_absolute_trace_sq_le S T b
    (hS.trans_lt ENNReal.ofReal_lt_top) (hT.trans_lt ENNReal.ofReal_lt_top)
  have hsq := ht.2.trans (mul_le_mul hSr hTr ENNReal.toReal_nonneg hA)
  refine ⟨ht.1,?_⟩
  change (∑' i,‖⟪b i,(S*T) (b i)⟫_ℂ‖)≤_
  change (∑' i,‖⟪b i,(S*T) (b i)⟫_ℂ‖)^2≤A*B at hsq
  have hsqrt := Real.sq_sqrt (mul_nonneg hA hB)
  have hn := Real.sqrt_nonneg (A*B)
  nlinarith only [hsq,hsqrt,hn]

set_option maxHeartbeats 1000000 in
theorem hsWeightedDuhamel_exponential_trace {ι : Type*} [Countable ι]
    (P D G : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hG : IsSelfAdjoint G) (b : HilbertBasis ι ℂ H)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hD : hilbertSchmidtEnergy D b≤ENNReal.ofReal A)
    (hcomm : hilbertSchmidtEnergy (P*G-G*P) b≤ENNReal.ofReal B) (h : ℝ) :
    let T := (P*D*P)*(P*operatorEvolution (Complex.I • G) h*P-
      P*operatorEvolution (Complex.I • (P*G*P)) h*P)
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,T (b i)⟫_ℂ‖)≤Real.sqrt (A*B)*|h| := by
  exact weightedDuhamel_absolute_trace_bound P D G hPP h b (Real.sqrt (A*B))
    (fun v _ => (hsWeightedDuhamel_integrand_bound P D G hP hPP hG b hA hB hD hcomm h v).1)
    (fun v _ => (hsWeightedDuhamel_integrand_bound P D G hP hPP hG b hA hB hD hcomm h v).2)

set_option maxHeartbeats 1000000 in
theorem hsWeightedDuhamel_schwartz_trace {ι : Type*} [Countable ι]
    (f : 𝓢(ℝ,ℂ)) (P D G : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hG : IsSelfAdjoint G) (b : HilbertBasis ι ℂ H)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hD : hilbertSchmidtEnergy D b≤ENNReal.ofReal A)
    (hcomm : hilbertSchmidtEnergy (P*G-G*P) b≤ENNReal.ofReal B) :
    let T := (P*D*P)*(P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G*P-
      P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) (P*G*P)*P)
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,T (b i)⟫_ℂ‖)≤Real.sqrt (A*B)*schwartzDuhamelMoment f := by
  have ht := weighted_schwartz_absolute_trace_bound f P D G hP hG b
    (Real.sqrt (A*B)) (fun β => by
      have he := hsWeightedDuhamel_exponential_trace P D G hP hPP hG b hA hB hD hcomm β
      refine ⟨he.1,he.2.trans ?_⟩
      nlinarith only [Real.sqrt_nonneg (A*B),abs_nonneg β,
        mul_nonneg (Real.sqrt_nonneg (A*B)) (sq_nonneg |β|)])
  exact ⟨ht.1,ht.2.2⟩

local instance (d : ℕ) : ContinuousFunctionalCalculus ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

def scalarK2CfcReplacementConstant (t : ℝ) : ℝ :=
  Real.sqrt ((81920*scalarMidpointFourthConstant t)*scalarProfileCommutatorConstant t)

set_option maxHeartbeats 1000000 in
/-- The K₂-weighted difference of the compressed functional calculi. -/
theorem scalarK2_Cfc_compressed_replacement {d K : ℕ} (hd : 4≤d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (f : ℝ → ℝ) (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f) :
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let T := (P*scalarK2Operator hs ((d:ℝ)/2) t r*P)*
      (P*cfc (p := IsSelfAdjoint) f G*P-P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,T (b i)⟫_ℂ‖)≤
      scalarK2CfcReplacementConstant t*
        schwartzDuhamelMoment (realCompactSchwartzTest f hc hsmooth)*
          (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let P := domainFourierProjection hs
  let G := boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
  let D := scalarK2Operator hs ((d:ℝ)/2) t r
  let W := weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)
  have hdim : 0<d := by omega
  have hW : 0≤W := by
    have hp0 : (0:ℝ)<(d:ℝ)/2 := half_pos (by exact_mod_cast hdim)
    have hα := (heatDeficit_bounds hdim hs hp hf hp0).1.le
    have hw : 0≤weylTerm Ω ((d:ℝ)/2) := by
      convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
        (radialWeylDensity_pos hdim).le using 1
      dsimp [weylTerm,radialWeylDensity]
      ring
    exact mul_nonneg hw hα
  let A := (81920*scalarMidpointFourthConstant t)*W
  let B := scalarProfileCommutatorConstant t*W
  have hA : 0≤A :=
    mul_nonneg (mul_nonneg (by norm_num) (scalarMidpointFourthConstant_nonneg t)) hW
  have hB : 0≤B := mul_nonneg (scalarProfileCommutatorConstant_nonneg t) hW
  have hD : hilbertSchmidtEnergy D b≤ENNReal.ofReal A := by
    convert scalarK2_energy_uniform hd t r hs hp hf b using 1; dsimp [D,A,W]; ring_nf
  have hcomm : hilbertSchmidtEnergy (P*G-G*P) b≤ENNReal.ofReal B := by
    have he := actualScalar_commutator_upper_uniform hd t R e r hs hp hf b
    change hilbertSchmidtEnergy (P*G-G*P) b≤ENNReal.ofReal
      (scalarProfileCommutatorConstant t*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) at he
    convert he using 1; dsimp [B,W]; ring_nf
  have hG : IsSelfAdjoint G := liftedInterpolationMultiplier_isSelfAdjoint _ t R e r 0
  have ht := hsWeightedDuhamel_schwartz_trace (realCompactSchwartzTest f hc hsmooth)
    P D G (domainFourierProjection_isSelfAdjoint hs) (domainFourierProjection_idempotent hs)
      hG b hA hB hD hcomm
  dsimp only at ht ⊢
  rw [realCompactSchwartzTest_cfc _ hG f hc hsmooth,
    realCompactSchwartzTest_cfc _ (hG.conjugate_self (domainFourierProjection_isSelfAdjoint hs))
      f hc hsmooth] at ht
  refine ⟨ht.1,ht.2.trans_eq ?_⟩
  have he : A*B=((81920*scalarMidpointFourthConstant t)*scalarProfileCommutatorConstant t)*W^2 := by
    dsimp [A,B]
    ring
  rw [he,Real.sqrt_mul (mul_nonneg
    (mul_nonneg (by norm_num) (scalarMidpointFourthConstant_nonneg t))
      (scalarProfileCommutatorConstant_nonneg t)),Real.sqrt_sq hW]
  dsimp [scalarK2CfcReplacementConstant,W]
  ring

end HighDimPolya

end
end

/-! ## K₂ trace against the scalar test functional calculus

The free weight and the compressed weight are different actual operators.
Cyclicity is proved from convergent HS diagonal series.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal NNReal ContDiff SchwartzMap BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma hs_pair_trace_cyclic {ι : Type*} (S T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    (hS : hilbertSchmidtEnergy S b<⊤) (hT : hilbertSchmidtEnergy T b<⊤) :
    (∑' i,⟪b i,(S*T) (b i)⟫_ℂ)=(∑' i,⟪b i,(T*S) (b i)⟫_ℂ) := by
  have ha : hilbertSchmidtEnergy (adjoint S) b<⊤ := by
    rwa [hilbertSchmidtEnergy_adjoint S b b]
  have ht := hsProductTrace_adjoint (adjoint S) T b b ha hT
  rw [adjoint_adjoint] at ht
  simp only [hsProductTrace,← hilbertSchmidt_pair_diagonal] at ht
  change (∑' i,⟪b i,(S*T) (b i)⟫_ℂ)=(∑' i,⟪b i,(T*S) (b i)⟫_ℂ) at ht
  exact ht

lemma hs_trace_compressed_remove_projection {ι : Type*}
    (P D F : H →L[ℂ] H) (hPn : ‖P‖≤1) (hPP : P*P=P)
    (b : HilbertBasis ι ℂ H) (hD : hilbertSchmidtEnergy D b<⊤)
    (hFP : hilbertSchmidtEnergy (F*P) b<⊤) :
    (∑' i,⟪b i,((P*D*P)*(P*F*P)) (b i)⟫_ℂ)=
      ∑' i,⟪b i,((P*F*P)*D) (b i)⟫_ℂ := by
  have hPD := (hilbertSchmidtEnergy_mul_left_contraction P D b hPn).trans_lt hD
  have hPFP : hilbertSchmidtEnergy (P*F*P) b<⊤ := by
    rw [mul_assoc]
    exact (hilbertSchmidtEnergy_mul_left_contraction P (F*P) b hPn).trans_lt hFP
  have ht := hs_pair_trace_cyclic (P*D) (P*F*P) b hPD hPFP
  have he1 : (P*D)*(P*F*P)=(P*D*P)*(P*F*P) := by
    simp only [mul_assoc,← mul_assoc P P,hPP]
  have he2 : (P*F*P)*(P*D)=(P*F*P)*D := by
    simp only [mul_assoc,← mul_assoc P P,hPP]
  rwa [he1,he2] at ht

lemma hs_pair_absolute_energy_bound {ι : Type*}
    (S T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hS : hilbertSchmidtEnergy S b≤ENNReal.ofReal A)
    (hT : hilbertSchmidtEnergy T b≤ENNReal.ofReal B) :
    Summable (fun i => ‖⟪b i,(S*T) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,(S*T) (b i)⟫_ℂ‖)≤Real.sqrt (A*B) := by
  have ht := hilbertSchmidt_pair_absolute_trace_sq_le S T b
    (hS.trans_lt ENNReal.ofReal_lt_top) (hT.trans_lt ENNReal.ofReal_lt_top)
  have hSr : (hilbertSchmidtEnergy S b).toReal≤A := by
    simpa only [ENNReal.toReal_ofReal hA] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
  have hTr : (hilbertSchmidtEnergy T b).toReal≤B := by
    simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
  have hsq := ht.2.trans (mul_le_mul hSr hTr ENNReal.toReal_nonneg hA)
  change (∑' i,‖⟪b i,(S*T) (b i)⟫_ℂ‖)^2≤A*B at hsq
  refine ⟨ht.1,?_⟩
  nlinarith only [hsq,Real.sq_sqrt (mul_nonneg hA hB),Real.sqrt_nonneg (A*B)]

local instance (d : ℕ) : ContinuousFunctionalCalculus ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

set_option maxHeartbeats 1000000 in
/-- Construct the L² symbol of f(g), with the correct real
adjoint identity. The supplied scalar bound is not a trace estimate. -/
theorem actualScalar_test_L2_weight {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {f : ℝ → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L f) (h0 : f 0=0)
    {A : ℝ} (hbound : ∀ x,‖f x‖≤A) :
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r 0)
    ∃ h : Lp ℂ 2 (angularFrequencyMeasure d),
      (h : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
        (fun ξ => (f (profile (t-(‖ξ+r‖^2-E))):ℂ)) ∧
      (∀ᵐ ξ ∂angularFrequencyMeasure d,‖h ξ‖≤A) ∧
      weightedFourierProjection hs h=cfc (p := IsSelfAdjoint) f G*P ∧
      adjoint (weightedFourierProjection hs h)=P*cfc (p := IsSelfAdjoint) f G := by
  let μ := angularFrequencyMeasure d
  let q := liftedInterpolationBounded E t R e r 0
  let Q := liftedInterpolationSymbolTop E t R e r 0
  let G := boundedMultiplier μ Q
  let F := continuousSymbolClass μ (continuousTestSymbol q (realTest_complex_lipschitz hLip))
  let a := fun ξ : Ambient d => (f (profile (t-(‖ξ+r‖^2-E))):ℂ)
  have hm : MemLp a 2 μ := by
    apply (shiftedScalarProfile_memLp_two E t r).of_le_mul
      (Complex.continuous_ofReal.comp
        (hLip.continuous.comp (continuous_profile.comp (by fun_prop)))).aestronglyMeasurable
      (c := (L:ℝ))
    exact Eventually.of_forall fun ξ => by
      simpa only [Function.comp_apply,Complex.norm_real,h0,sub_zero,a] using hLip.norm_sub_le
        (profile (t-(‖ξ+r‖^2-E))) 0
  let h := hm.toLp a
  have hh : (h : Ambient d → ℂ)=ᵐ[μ] a := MemLp.coeFn_toLp _
  have hQ : (Q : Ambient d → ℂ)=ᵐ[μ] q := liftedInterpolationSymbolTop_coeFn E t R e r 0
  have hF : (F : Ambient d → ℂ)=ᵐ[μ] a := by
    filter_upwards [continuousSymbolClass_coeFn μ
      (continuousTestSymbol q (realTest_complex_lipschitz hLip))] with ξ hx
    rw [hx]
    change (f (liftedInterpolationSymbol E t R e r 0 ξ):ℂ)=_
    rw [liftedInterpolationSymbol_zero]
  have hFc : boundedMultiplier μ F=cfc (p := IsSelfAdjoint) f G :=
    (continuousTestMultiplier_eq_cfc μ q Q hQ (realTest_complex_lipschitz hLip)).trans
      (cfc_real_eq_complex f (liftedInterpolationMultiplier_isSelfAdjoint E t R e r 0)).symm
  have hW : weightedFourierProjection hs h=cfc (p := IsSelfAdjoint) f G*domainFourierProjection hs := by
    rw [weightedFourierProjection_eq_bounded hs h F (hh.trans hF.symm),hFc]
    rfl
  refine ⟨h,hh,?_,hW,?_⟩
  · filter_upwards [hh] with ξ hx
    rw [hx,Complex.norm_real]
    exact hbound _
  · rw [hW]
    change adjoint ((cfc (p := IsSelfAdjoint) f G).comp (domainFourierProjection hs))=
      (domainFourierProjection hs).comp (cfc (p := IsSelfAdjoint) f G)
    rw [adjoint_comp,(isSelfAdjoint_iff').mp (domainFourierProjection_isSelfAdjoint hs),
      (isSelfAdjoint_iff').mp (cfc_predicate f G)]

set_option maxHeartbeats 1500000 in
/-- The compressed K₂ trace for a smooth, compactly supported test that
vanishes near zero. The constants depend only on the test and t. -/
theorem scalarK2_actual_test_trace_continuousCoefficient (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    ∃ C : ℝ → ℝ,Continuous C ∧ (∀ t,0≤C t) ∧
      ∀ (t : ℝ) {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (hf : volume Ω<⊤) {ι : Type*} [Countable ι]
        (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
      letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
      let P := domainFourierProjection hs
      let G := boundedMultiplier (angularFrequencyMeasure d)
        (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
      let T := (P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)*
        scalarK2Operator hs ((d:ℝ)/2) t r
      Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
      ‖∑' i,⟪b i,T (b i)⟫_ℂ‖≤C t*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨L,hLip⟩ := realCompactSmooth_lipschitz f hc hsmooth
  obtain ⟨x₀,hx₀⟩ := hsmooth.continuous.norm.exists_forall_ge_of_hasCompactSupport hc.norm
  let A := ‖f x₀‖
  let J := schwartzDuhamelMoment (realCompactSchwartzTest f hc hsmooth)
  let C (t : ℝ) := A*(160*scalarMidpointSecondConstant t)+
    scalarK2CfcReplacementConstant t*((L:ℝ)+J)
  have hA : 0≤A := norm_nonneg _
  have hJ : 0≤J := schwartzDuhamelMoment_nonneg _
  have hC : ∀ t,0≤C t := by
    intro t
    have hC2 := scalarMidpointSecondConstant_nonneg t
    have hCk : 0 ≤ scalarK2CfcReplacementConstant t := Real.sqrt_nonneg _
    dsimp [C]; positivity
  have hCc : Continuous C := by
    dsimp [C,scalarMidpointSecondConstant,scalarK2CfcReplacementConstant,
      scalarMidpointFourthConstant,scalarProfileCommutatorConstant]
    fun_prop
  refine ⟨C,hCc,hC,?_⟩
  intro t d K hd R e r Ω hs hp hf ι inst b
  have hC2 := scalarMidpointSecondConstant_nonneg t
  have hCk : 0 ≤ scalarK2CfcReplacementConstant t := Real.sqrt_nonneg _
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let P := domainFourierProjection hs
  let G := boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
  let M := P*G*P
  let F := cfc (p := IsSelfAdjoint) f G
  let Z := cfc (p := IsSelfAdjoint) f M
  let D := scalarK2Operator hs ((d:ℝ)/2) t r
  let W := weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)
  let C4 := 81920*scalarMidpointFourthConstant t
  let Cg := scalarProfileCommutatorConstant t
  have hdim : 0<d := by omega
  have hp0 : (0:ℝ)<(d:ℝ)/2 := half_pos (by exact_mod_cast hdim)
  have hW : 0≤W := by
    have hα := (heatDeficit_bounds hdim hs hp hf hp0).1.le
    have hw : 0≤weylTerm Ω ((d:ℝ)/2) := by
      convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
        (radialWeylDensity_pos hdim).le using 1
      dsimp [weylTerm,radialWeylDensity]
      ring
    exact mul_nonneg hw hα
  have hC4 : 0≤C4 := mul_nonneg (by norm_num) (scalarMidpointFourthConstant_nonneg t)
  have hCg : 0≤Cg := scalarProfileCommutatorConstant_nonneg t
  have hPn := selfAdjoint_projection_norm_le P (domainFourierProjection_isSelfAdjoint hs)
    (domainFourierProjection_idempotent hs)
  have hQn := selfAdjoint_complement_norm_le P (domainFourierProjection_isSelfAdjoint hs)
    (domainFourierProjection_idempotent hs)
  have hPP : P*P=P := domainFourierProjection_idempotent hs
  have hG : IsSelfAdjoint G := liftedInterpolationMultiplier_isSelfAdjoint _ t R e r 0
  have hM : IsSelfAdjoint M := hG.conjugate_self (domainFourierProjection_isSelfAdjoint hs)
  have hMHS := actualScalar_compression_HS hs ((d:ℝ)/2) t R e r b
  have hMc : IsCompactOperator M := isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b hMHS
  have h0 : f 0=0 := hzero 0 (by simpa using hs0)
  have hZ : hilbertSchmidtEnergy Z b<⊤ :=
    compact_cutoff_cfc_energy_lt_top M hMc hM hLip.continuous hs0 hzero b
  have hZP := (hilbertSchmidtEnergy_mul_right_contraction Z P b hPn).trans_lt hZ
  obtain ⟨h,hh,hb,hWP,hWPa⟩ :=
    actualScalar_test_L2_weight ((d:ℝ)/2) t R e r hs hLip h0 hx₀
  have hWPHS : hilbertSchmidtEnergy (weightedFourierProjection hs h) b<⊤ := by
    rw [weightedFourierProjection_eq_kernel]
    exact l2KernelEvaluation_hilbertSchmidtEnergy_lt_top _ _ _ b
  have hFP : hilbertSchmidtEnergy (F*P) b<⊤ := by
    rw [← hWP]
    exact hWPHS
  have hPF : hilbertSchmidtEnergy (P*F) b<⊤ := by
    rw [← hWPa,hilbertSchmidtEnergy_adjoint _ b b]
    exact hWPHS
  have hPFP : hilbertSchmidtEnergy (P*F*P) b<⊤ := by
    rw [mul_assoc]
    exact (hilbertSchmidtEnergy_mul_left_contraction _ _ b hPn).trans_lt hFP
  have hPZP : hilbertSchmidtEnergy (P*Z*P) b<⊤ := by
    rw [mul_assoc]
    exact (hilbertSchmidtEnergy_mul_left_contraction _ _ b hPn).trans_lt hZP
  have hD : hilbertSchmidtEnergy D b≤ENNReal.ofReal (C4*W) := by
    convert scalarK2_energy_uniform hd t r hs hp hf b using 1; dsimp [D,C4,W]; ring_nf
  have hDHS := hD.trans_lt ENNReal.ofReal_lt_top
  have hsumF := (hilbertSchmidt_pair_absolute_trace_sq_le (P*F*P) D b hPFP hDHS).1
  have hsumZ := (hilbertSchmidt_pair_absolute_trace_sq_le (P*Z*P) D b hPZP hDHS).1
  have hsumFree := (hilbertSchmidt_pair_absolute_trace_sq_le (P*F) D b hPF hDHS).1
  change Summable (fun i => ‖⟪b i,((P*F*P)*D) (b i)⟫_ℂ‖) at hsumF
  change Summable (fun i => ‖⟪b i,((P*Z*P)*D) (b i)⟫_ℂ‖) at hsumZ
  change Summable (fun i => ‖⟪b i,((P*F)*D) (b i)⟫_ℂ‖) at hsumFree
  let a := ∑' i,⟪b i,((P*F*P)*D) (b i)⟫_ℂ
  let z := ∑' i,⟪b i,((P*Z*P)*D) (b i)⟫_ℂ
  let q := ∑' i,⟪b i,((P*F)*D) (b i)⟫_ℂ
  have hfree := scalarK2_multiplier_trace_uniform hd t r hs hp hf h hA hb b
  rw [hWPa] at hfree
  have hqn : ‖q‖≤A*(160*scalarMidpointSecondConstant t)*W := by
    have he := ENNReal.toReal_mono
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne hfree.2
    rw [ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hA,ENNReal.toReal_ofReal
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC2)
          (show 0≤weylTerm Ω ((d:ℝ)/2) from by
            convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
              (radialWeylDensity_pos hdim).le using 1
            dsimp [weylTerm,radialWeylDensity]; ring))
          (heatDeficit_bounds hdim hs hp hf hp0).1.le)] at he
    convert he using 1; dsimp [q,D,F,W]; ring
  have htest := actualScalar_test_commutator_real hd t R e r hs hp hf b hLip
  dsimp only at htest
  let S := P*F*(1-P)
  have hSEq : S=(P*F-F*P)*(1-P) := by
    have hPa (Y : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) :
        P*(P*Y)=P*Y := by rw [← mul_assoc,hPP]
    dsimp [S]
    noncomm_ring [hPP,hPa]
  have hS : hilbertSchmidtEnergy S b≤ENNReal.ofReal ((L:ℝ)^2*Cg*W) := by
    rw [hSEq]
    apply (hilbertSchmidtEnergy_mul_right_contraction _ _ b hQn).trans
    convert htest using 1
  have herr2 := hs_pair_absolute_energy_bound S D b
    (mul_nonneg (mul_nonneg (sq_nonneg _) hCg) hW) (mul_nonneg hC4 hW) hS hD
  have hCksq : scalarK2CfcReplacementConstant t^2=C4*Cg :=
    Real.sq_sqrt (mul_nonneg hC4 hCg)
  have hsq2 : ((L:ℝ)^2*Cg*W)*(C4*W)=
      ((L:ℝ)*scalarK2CfcReplacementConstant t*W)^2 := by
    rw [mul_pow,mul_pow,hCksq]
    ring
  rw [hsq2,Real.sqrt_sq (mul_nonneg (mul_nonneg L.coe_nonneg hCk) hW)] at herr2
  have haqn : ‖a-q‖≤(L:ℝ)*scalarK2CfcReplacementConstant t*W := by
    have hdif : a-q= -∑' i,⟪b i,(S*D) (b i)⟫_ℂ := by
      dsimp [a,q]
      rw [← hsumF.of_norm.tsum_sub hsumFree.of_norm]
      rw [← tsum_neg]
      apply tsum_congr
      intro i
      have he : (P*F*P)*D-(P*F)*D= -(S*D) := by
        dsimp only [S]
        rw [mul_sub,mul_one,sub_mul,neg_sub]
      rw [← inner_sub_right,← sub_apply,he,neg_apply,inner_neg_right]
    rw [hdif,norm_neg]
    exact (norm_tsum_le_tsum_norm herr2.1).trans herr2.2
  have hdiffFP : hilbertSchmidtEnergy ((F-Z)*P) b<⊤ := by
    rw [sub_mul]
    exact (hilbertSchmidtEnergy_sub_le _ _ b).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hFP,hZP⟩))
  have hcycle := hs_trace_compressed_remove_projection P D (F-Z) hPn hPP b hDHS hdiffFP
  simp only [mul_sub,sub_mul,sub_apply,inner_sub_right] at hcycle
  have hrepl := scalarK2_Cfc_compressed_replacement hd t R e r hs hp hf b f hc hsmooth
  dsimp only at hrepl
  change Summable (fun i => ‖⟪b i,((P*D*P)*((P*F*P)-(P*Z*P))) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,((P*D*P)*((P*F*P)-(P*Z*P))) (b i)⟫_ℂ‖)≤
      scalarK2CfcReplacementConstant t*J*W at hrepl
  have hazn : ‖a-z‖ ≤ scalarK2CfcReplacementConstant t*J*W := by
    dsimp [a,z]
    rw [← hsumF.of_norm.tsum_sub hsumZ.of_norm]
    rw [← hcycle]
    have he : (∑' i,(⟪b i,((P*D*P)*(P*F*P)) (b i)⟫_ℂ-
        ⟪b i,((P*D*P)*(P*Z*P)) (b i)⟫_ℂ))=
        ∑' i,⟪b i,((P*D*P)*((P*F*P)-(P*Z*P))) (b i)⟫_ℂ := by
      apply tsum_congr
      intro i
      rw [mul_sub,sub_apply,inner_sub_right]
    rw [he]
    exact (norm_tsum_le_tsum_norm hrepl.1).trans hrepl.2
  refine ⟨hsumZ,?_⟩
  change ‖z‖≤C t*W
  calc
    ‖z‖=‖q+(a-q)-(a-z)‖ := by congr 1; ring
    _ ≤ ‖q+(a-q)‖+‖a-z‖ := norm_sub_le _ _
    _ ≤ ‖q‖+‖a-q‖+‖a-z‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ A*(160*scalarMidpointSecondConstant t)*W+
        (L:ℝ)*scalarK2CfcReplacementConstant t*W+
        scalarK2CfcReplacementConstant t*J*W := add_le_add (add_le_add hqn haqn) hazn
    _ = C t*W := by dsimp [C]; ring

set_option maxHeartbeats 1500000 in
/-- The original fixed-time interface, obtained from the same proved
continuous coefficient. -/
theorem scalarK2_actual_test_trace_uniform (t : ℝ) (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    ∃ C : ℝ,0≤C ∧ ∀ {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (hf : volume Ω<⊤) {ι : Type*} [Countable ι]
        (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
      letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
      let P := domainFourierProjection hs
      let G := boundedMultiplier (angularFrequencyMeasure d)
        (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
      let T := (P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)*
        scalarK2Operator hs ((d:ℝ)/2) t r
      Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
      ‖∑' i,⟪b i,T (b i)⟫_ℂ‖≤C*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨C,_,hC,htrace⟩ := scalarK2_actual_test_trace_continuousCoefficient f hc hsmooth hs0 hzero
  exact ⟨C t,hC t,htrace t⟩

end HighDimPolya

end
end

/-! ## Product replacement in the scalar D identity

This is the manuscript's ([s g] B + M [s b])/2 to [s g b]
replacement. All commutator bounds concern the scalar symbols.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false

lemma profileSlope_difference_profile (a b : ℝ) :
    |profileSlope a-profileSlope b|≤4*|profile a-profile b| := by
  apply derivative_comparison_difference hasDerivAt_profileSlope hasDerivAt_profile
    (by norm_num) strictMono_profile.monotone
  intro x
  rw [profileSlope_derivative_identity]
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (profileSlope_pos _).le)
    (sub_nonneg.mpr (profileSlope_lt_one _).le))]
  nlinarith only [mul_nonneg (profileSlope_pos x).le (profileSlope_pos x).le]

set_option maxHeartbeats 1200000 in
theorem scalarSlope_commutator_uniform {d K : ℕ} (hd : 4≤d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (scalarSlopeTop ((d:ℝ)/2) t r)) b≤
      ENNReal.ofReal (16*scalarProfileCommutatorConstant t*
        (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2))) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let p : ℝ := (d:ℝ)/2
  let B := scalarSlopeTop p t r
  let G := liftedInterpolationSymbolTop p t R e r 0
  have hBG : hilbertSchmidtEnergy (fourierMultiplierCommutator hs B) b≤
      ENNReal.ofReal 16*hilbertSchmidtEnergy (fourierMultiplierCommutator hs G) b := by
    rw [fourierMultiplierCommutator_energy_probability hs hp hf B b,
      fourierMultiplierCommutator_energy_probability hs hp hf G b]
    have hinner (v : Ambient d) :
        (∫⁻ x,ENNReal.ofReal (‖B (x+v)-B x‖^2) ∂angularFrequencyMeasure d)≤
        ENNReal.ofReal 16*(∫⁻ x,ENNReal.ofReal (‖G (x+v)-G x‖^2) ∂angularFrequencyMeasure d) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      have hB := scalarSlopeTop_coeFn p t r
      have hG := liftedInterpolationSymbolTop_coeFn p t R e r 0
      have hBv := (measurePreserving_add_right (angularFrequencyMeasure d) v).quasiMeasurePreserving.ae hB
      have hGv := (measurePreserving_add_right (angularFrequencyMeasure d) v).quasiMeasurePreserving.ae hG
      filter_upwards [hB,hG,hBv,hGv] with x hxB hxG hxBv hxGv
      change B x=_ at hxB
      change G x=_ at hxG
      change B (x+v)=_ at hxBv
      change G (x+v)=_ at hxGv
      rw [hxB,hxG,hxBv,hxGv,liftedInterpolationSymbol_zero,liftedInterpolationSymbol_zero,
        ← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16)]
      have hh := pow_le_pow_left₀ (abs_nonneg _)
        (profileSlope_difference_profile (t-(‖x+v+r‖^2-p)) (t-(‖x+r‖^2-p))) 2
      apply ENNReal.ofReal_le_ofReal
      simpa only [mul_pow,sq_abs,show (4:ℝ)^2=16 by norm_num] using hh
    have hh := mul_le_mul_right (lintegral_mono (μ := fourierIntensityMeasure Ω) hinner) (volume Ω)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
    exact hh.trans_eq (by ring)
  have hG := actualScalar_commutator_upper_uniform hd t R e r hs hp hf b
  have hh := hBG.trans (mul_le_mul_right hG (ENNReal.ofReal 16))
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16)] at hh
  exact hh.trans_eq (by congr 1; ring)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1000000 in
lemma offDiagonal_test_absolute_trace_bound {ι : Type*}
    (P D F Z : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (b : HilbertBasis ι ℂ H) {A B L : ℝ} (hA : 0≤A) (hB : 0≤B)
    (_hL : 0≤L) (hZ : ‖Z‖≤L)
    (hD : hilbertSchmidtEnergy (P*D-D*P) b≤ENNReal.ofReal A)
    (hF : hilbertSchmidtEnergy (P*F-F*P) b≤ENNReal.ofReal B) :
    Summable (fun i => ‖⟪b i,(P*D*(1-P)*F*P*Z) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,(P*D*(1-P)*F*P*Z) (b i)⟫_ℂ‖)^2≤A*B*L^2 := by
  let S := P*D*(1-P)
  let T := (1-P)*F*P
  have hPn := selfAdjoint_projection_norm_le P hP hPP
  have hQn := selfAdjoint_complement_norm_le P hP hPP
  have hPa (Y : H →L[ℂ] H) : P*(P*Y)=P*Y := by rw [← mul_assoc,hPP]
  have hSe : S=P*(P*D-D*P)*(1-P) := by dsimp [S]; noncomm_ring [hPP,hPa]
  have hTe : T=-((1-P)*(P*F-F*P)*P) := by dsimp [T]; noncomm_ring [hPP,hPa]
  have hS : hilbertSchmidtEnergy S b≤ENNReal.ofReal A := by
    rw [hSe]
    exact (hilbertSchmidtEnergy_mul_right_contraction _ _ b hQn).trans
      ((hilbertSchmidtEnergy_mul_left_contraction _ _ b hPn).trans hD)
  have hT : hilbertSchmidtEnergy T b≤ENNReal.ofReal B := by
    rw [hTe,hilbertSchmidtEnergy_neg_eq]
    exact (hilbertSchmidtEnergy_mul_right_contraction _ _ b hPn).trans
      ((hilbertSchmidtEnergy_mul_left_contraction _ _ b hQn).trans hF)
  have hTZ : hilbertSchmidtEnergy (T*Z) b≤ENNReal.ofReal (B*L^2) := by
    have hh := (hilbertSchmidtEnergy_comp_right T Z b b).trans
      (mul_le_mul hT (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg Z) hZ 2))
        (by positivity) (by positivity))
    rw [← ENNReal.ofReal_mul hB] at hh
    exact hh
  have ht := hilbertSchmidt_pair_absolute_trace_sq_le S (T*Z) b
    (hS.trans_lt ENNReal.ofReal_lt_top) (hTZ.trans_lt ENNReal.ofReal_lt_top)
  change Summable (fun i => ‖⟪b i,(S*(T*Z)) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,(S*(T*Z)) (b i)⟫_ℂ‖)^2≤
      (hilbertSchmidtEnergy S b).toReal*(hilbertSchmidtEnergy (T*Z) b).toReal at ht
  have hSr : (hilbertSchmidtEnergy S b).toReal≤A :=
    ENNReal.toReal_le_of_le_ofReal hA hS
  have hTr : (hilbertSchmidtEnergy (T*Z) b).toReal≤B*L^2 :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB (sq_nonneg L)) hTZ
  have he : S*(T*Z)=P*D*(1-P)*F*P*Z := by
    dsimp [S,T]
    noncomm_ring [hPP,hPa]
  rw [he] at ht
  exact ⟨ht.1,(ht.2.trans (mul_le_mul hSr hTr ENNReal.toReal_nonneg hA)).trans_eq (by ring)⟩

set_option maxHeartbeats 800000 in
lemma scalar_sgb_actual_product {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    boundedMultiplier _ (scalarRadialWeightTop true E t R e r)*
      boundedMultiplier _ (scalarSlopeTop E t r)=
    boundedMultiplier _ (liftedInterpolationSymbolTop E t R e r 0)*
      boundedMultiplier _ (scalarRadialWeightTop false E t R e r) := by
  let S := scalarRadialWeightTop true E t R e r
  let B := scalarSlopeTop E t r
  let G := liftedInterpolationSymbolTop E t R e r 0
  let T := scalarRadialWeightTop false E t R e r
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn _ S (boundedMultiplier _ B u),
    boundedMultiplier_coeFn _ B u,boundedMultiplier_coeFn _ G (boundedMultiplier _ T u),
    boundedMultiplier_coeFn _ T u,scalarRadialWeightTop_coeFn true E t R e r,
    scalarSlopeTop_coeFn E t r,liftedInterpolationSymbolTop_coeFn E t R e r 0,
    scalarRadialWeightTop_coeFn false E t R e r] with x hxS hxB hxG hxT hS hB hG hT
  change boundedMultiplier _ S (boundedMultiplier _ B u) x=
    boundedMultiplier _ G (boundedMultiplier _ T u) x
  rw [hxS,hxB,hxG,hxT,hS,hB,hG,hT,liftedInterpolationSymbol_zero]
  simp only [scalarRadialWeight,ite_true]
  push_cast
  ring

def scalarProductReplacementConstant (t : ℝ) : ℝ :=
  Real.sqrt (scalarRadialWeightConstant true t*(16*scalarProfileCommutatorConstant t))+
    Real.sqrt (scalarProfileCommutatorConstant t*scalarRadialWeightConstant false t)

lemma scalarProductReplacementConstant_nonneg (t : ℝ) : 0≤ scalarProductReplacementConstant t :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

set_option maxHeartbeats 1600000 in
/-- Sgb product replacement, uniformly in the domain and dimension.
The bounded right factor is arbitrary, so this can be used by the
actual scalar functional calculus without a new trace estimate premise. -/
theorem scalar_sgb_product_trace_uniform {d K : ℕ} (hd : 4≤d)
    (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (Z : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    {L : ℝ} (hL : 0≤L) (hZ : ‖Z‖≤L) :
    let P := domainFourierProjection hs
    let G := boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let B := boundedMultiplier _ (scalarSlopeTop ((d:ℝ)/2) t r)
    let S := boundedMultiplier _ (scalarRadialWeightTop true ((d:ℝ)/2) t R e r)
    let T := boundedMultiplier _ (scalarRadialWeightTop false ((d:ℝ)/2) t R e r)
    let A := ((1/2:ℝ) • ((P*S*P)*(P*B*P)+(P*G*P)*(P*T*P))-P*(S*B)*P)*Z
    Summable (fun i => ‖⟪b i,A (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,A (b i)⟫_ℂ‖)≤
      L*scalarProductReplacementConstant t*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  dsimp only
  let P := domainFourierProjection hs
  let G := boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
  let B := boundedMultiplier _ (scalarSlopeTop ((d:ℝ)/2) t r)
  let S := boundedMultiplier _ (scalarRadialWeightTop true ((d:ℝ)/2) t R e r)
  let T := boundedMultiplier _ (scalarRadialWeightTop false ((d:ℝ)/2) t R e r)
  let W := weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)
  let Cg := scalarProfileCommutatorConstant t
  let Cs := scalarRadialWeightConstant true t
  let Ct := scalarRadialWeightConstant false t
  let X := P*S*(1-P)*B*P*Z
  let Y := P*G*(1-P)*T*P*Z
  have hdim : 0<d := by omega
  have hW : 0≤W := by
    have hα := (heatDeficit_bounds hdim hs hp hf
      (half_pos (by exact_mod_cast hdim : (0:ℝ)<d))).1.le
    have hw : 0≤weylTerm Ω ((d:ℝ)/2) := by
      convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
        (radialWeylDensity_pos hdim).le using 1
      dsimp [weylTerm,radialWeylDensity]
      ring
    exact mul_nonneg hw hα
  have hCg : 0≤Cg := scalarProfileCommutatorConstant_nonneg t
  have hCs : 0≤Cs := scalarRadialWeightConstant_nonneg true t
  have hCt : 0≤Ct := scalarRadialWeightConstant_nonneg false t
  have hS := scalarRadialWeight_commutator_uniform hd true t R e r hs hp hf b
  have hT := scalarRadialWeight_commutator_uniform hd false t R e r hs hp hf b
  have hB := scalarSlope_commutator_uniform hd t R e r hs hp hf b
  have hG := actualScalar_commutator_upper_uniform hd t R e r hs hp hf b
  change hilbertSchmidtEnergy (P*G-G*P) b≤ENNReal.ofReal
    (Cg*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) at hG
  rw [mul_assoc] at hG
  have hP := domainFourierProjection_isSelfAdjoint hs
  have hPP : P*P=P := domainFourierProjection_idempotent hs
  have hX := offDiagonal_test_absolute_trace_bound P S B Z hP hPP b
    (mul_nonneg hCs hW) (mul_nonneg (mul_nonneg (by norm_num) hCg) hW) hL hZ hS hB
  have hY := offDiagonal_test_absolute_trace_bound P G T Z hP hPP b
    (mul_nonneg hCg hW) (mul_nonneg hCt hW) hL hZ hG hT
  have hXn : (∑' i,‖⟪b i,X (b i)⟫_ℂ‖)≤L*Real.sqrt (Cs*(16*Cg))*W := by
    have hsq : (Cs*W)*((16*Cg)*W)*L^2=(L*Real.sqrt (Cs*(16*Cg))*W)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hCs (mul_nonneg (by norm_num) hCg))]
      ring
    rw [hsq] at hX
    nlinarith only [hX.2,mul_nonneg (mul_nonneg hL (Real.sqrt_nonneg (Cs*(16*Cg)))) hW]
  have hYn : (∑' i,‖⟪b i,Y (b i)⟫_ℂ‖)≤L*Real.sqrt (Cg*Ct)*W := by
    have hsq : (Cg*W)*(Ct*W)*L^2=(L*Real.sqrt (Cg*Ct)*W)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hCg hCt)]
      ring
    rw [hsq] at hY
    nlinarith only [hY.2,mul_nonneg (mul_nonneg hL (Real.sqrt_nonneg (Cg*Ct))) hW]
  have hprod : S*B=G*T := scalar_sgb_actual_product ((d:ℝ)/2) t R e r
  have he : ((1/2:ℝ) • ((P*S*P)*(P*B*P)+(P*G*P)*(P*T*P))-P*(S*B)*P)*Z=
      (-1/2:ℝ) • (X+Y) := by
    dsimp [X,Y]
    have hPa (A : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) :
        P*(P*A)=P*A := by rw [← mul_assoc,hPP]
    have hsm (A C : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
        (a : ℝ) : (a • A)*C=a • (A*C) := smul_comp a A C
    have htmp : P*S*(1-P)*B*P+P*G*(1-P)*T*P=
        (2:ℝ) • (P*(S*B)*P)-((P*S*P)*(P*B*P)+(P*G*P)*(P*T*P)) := by
      simp only [mul_sub,sub_mul,mul_one]
      simp only [mul_assoc,← mul_assoc P P,hPP,← hprod]
      module
    rw [← add_mul,htmp]
    simp only [sub_mul,hsm]
    module
  rw [he]
  have hpoint (i : ι) : ‖⟪b i,((-1/2:ℝ) • (X+Y)) (b i)⟫_ℂ‖≤
      ‖⟪b i,X (b i)⟫_ℂ‖+‖⟪b i,Y (b i)⟫_ℂ‖ := by
    change ‖⟪b i,((-1/2:ℝ):ℂ) • ((X+Y) (b i))⟫_ℂ‖≤_
    rw [inner_smul_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,add_apply,inner_add_right]
    norm_num
    have hh := norm_add_le ⟪b i,X (b i)⟫_ℂ ⟪b i,Y (b i)⟫_ℂ
    nlinarith only [hh,norm_nonneg ⟪b i,X (b i)⟫_ℂ,norm_nonneg ⟪b i,Y (b i)⟫_ℂ]
  have hsum := (hX.1.add hY.1).of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨hsum,(hsum.tsum_le_tsum hpoint (hX.1.add hY.1)).trans ?_⟩
  rw [hX.1.tsum_add hY.1]
  exact (add_le_add hXn hYn).trans_eq (by dsimp [scalarProductReplacementConstant]; ring)

local instance (d : ℕ) : ContinuousFunctionalCalculus ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

set_option maxHeartbeats 1800000 in
/-- The scalar D trace with its literal K2 remainder.
The constant is chosen before d and the domain. This is the source
line-127 replacement, not the scalar evolution theorem. -/
theorem scalar_D_K2_test_replacement_continuousCoefficient (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hcont : Continuous f) :
    ∃ C : ℝ → ℝ,Continuous C ∧ (∀ t,0≤C t) ∧
      ∀ (t : ℝ) {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (hf : volume Ω<⊤) {ι : Type*} [Countable ι]
      (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    let P := domainFourierProjection hs
    let G := boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let M := P*G*P
    let B := boundedMultiplier _ (scalarSlopeTop ((d:ℝ)/2) t r)
    let S := boundedMultiplier _ (scalarRadialWeightTop true ((d:ℝ)/2) t R e r)
    let X := fun j => P*boundedMultiplier _ (scalarCoordinateProfileTop ((d:ℝ)/2) t r j)*P
    let Y := fun j => P*boundedMultiplier _ (scalarCoordinateSlopeTop ((d:ℝ)/2) t r j)*P
    let D := (∑ j : Fin d,X j*Y j)-((d:ℝ)/2) • (M*(P*B*P))
    let Z := P*cfc (p := IsSelfAdjoint) f M*P
    let A := (D+(1/2:ℝ) • (P*scalarK2Operator hs ((d:ℝ)/2) t r*P)-P*(S*B)*P)*Z
    Summable (fun i => ‖⟪b i,A (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,A (b i)⟫_ℂ‖)≤
      C t*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨x₀,hx₀⟩ := hcont.norm.exists_forall_ge_of_hasCompactSupport hc.norm
  let L := ‖f x₀‖
  have hL : 0≤L := norm_nonneg _
  refine ⟨fun t => L*scalarProductReplacementConstant t,?_,
    fun t => mul_nonneg hL (scalarProductReplacementConstant_nonneg t),?_⟩
  · dsimp [scalarProductReplacementConstant,scalarRadialWeightConstant,
      scalarProfileCommutatorConstant,scalarSquareShiftConstant,scalarReflectedShiftConstant,
      scalarCompensatedCommutatorConstant]
    fun_prop
  intro t d K hd R e r Ω hs hp hf ι _ b
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  dsimp only
  let p : ℝ := (d:ℝ)/2
  let P := domainFourierProjection hs
  let G := boundedMultiplier _ (liftedInterpolationSymbolTop p t R e r 0)
  let M := P*G*P
  let B := boundedMultiplier _ (scalarSlopeTop p t r)
  let S := boundedMultiplier _ (scalarRadialWeightTop true p t R e r)
  let T := boundedMultiplier _ (scalarRadialWeightTop false p t R e r)
  let RG := P*boundedMultiplier _ (scalarRadiusProfileTop p t r)*P
  let RB := P*boundedMultiplier _ (scalarRadiusSlopeTop p t r)*P
  let Z := P*cfc (p := IsSelfAdjoint) f M*P
  let D := (∑ j : Fin d,(P*boundedMultiplier _ (scalarCoordinateProfileTop p t r j)*P)*
    (P*boundedMultiplier _ (scalarCoordinateSlopeTop p t r j)*P))-p • (M*(P*B*P))
  have hP := domainFourierProjection_isSelfAdjoint hs
  have hPP : P*P=P := domainFourierProjection_idempotent hs
  have hPn := selfAdjoint_projection_norm_le P hP hPP
  have hZn : ‖Z‖≤L := by
    have hFn : ‖cfc (p := IsSelfAdjoint) f M‖≤L :=
      norm_cfc_le hL (fun x _ => hx₀ x)
    calc _ ≤ ‖P*cfc (p := IsSelfAdjoint) f M‖*‖P‖ := norm_mul_le _ _
      _ ≤ (‖P‖*‖cfc (p := IsSelfAdjoint) f M‖)*‖P‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1*L)*1 := mul_le_mul
        (mul_le_mul hPn hFn (norm_nonneg _) zero_le_one) hPn (norm_nonneg _)
          (by simpa only [one_mul] using hL)
      _ = L := by ring
  have hsm (A C : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      (a : ℝ) : (a • A)*C=a • (A*C) := smul_comp a A C
  have hms (A C : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      (a : ℝ) : A*(a • C)=a • (A*C) := comp_smul A a C
  have hS : P*S*P=RG-p • M := by
    change P*boundedMultiplier _ (scalarRadialWeightTop true p t R e r)*P=_
    rw [scalarRadialWeightMultiplier_literal]
    simp [RG,M,G,mul_sub,sub_mul,hsm,hms]
  have hT : P*T*P=RB-p • (P*B*P) := by
    change P*boundedMultiplier _ (scalarRadialWeightTop false p t R e r)*P=_
    rw [scalarRadialWeightMultiplier_literal]
    simp [RB,B,mul_sub,sub_mul,hsm,hms]
  have hD : D=(1/2:ℝ) • ((P*S*P)*(P*B*P)+M*(P*T*P)-
      P*scalarK2Operator hs p t r*P) := by
    rw [hS,hT]
    exact actualScalar_D_K2_identity hs p t R e r
  have he : D+(1/2:ℝ) • (P*scalarK2Operator hs p t r*P)-P*(S*B)*P=
      (1/2:ℝ) • ((P*S*P)*(P*B*P)+(P*G*P)*(P*T*P))-P*(S*B)*P := by
    rw [hD]
    change (1/2:ℝ) • ((P*S*P)*(P*B*P)+(P*G*P)*(P*T*P)-
      P*scalarK2Operator hs p t r*P)+(1/2:ℝ) • (P*scalarK2Operator hs p t r*P)-
      P*(S*B)*P=_
    module
  change Summable (fun i => ‖⟪b i,((D+(1/2:ℝ) • (P*scalarK2Operator hs p t r*P)-
    P*(S*B)*P)*Z) (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,((D+(1/2:ℝ) • (P*scalarK2Operator hs p t r*P)-
    P*(S*B)*P)*Z) (b i)⟫_ℂ‖)≤_
  rw [he]
  exact scalar_sgb_product_trace_uniform hd t R e r hs hp hf b Z hL hZn

set_option maxHeartbeats 1000000 in
theorem scalar_D_K2_test_replacement_uniform (t : ℝ) (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hcont : Continuous f) :
    ∃ C : ℝ,0≤C ∧ ∀ {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (hf : volume Ω<⊤) {ι : Type*} [Countable ι]
      (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    let P := domainFourierProjection hs
    let G := boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let M := P*G*P
    let B := boundedMultiplier _ (scalarSlopeTop ((d:ℝ)/2) t r)
    let S := boundedMultiplier _ (scalarRadialWeightTop true ((d:ℝ)/2) t R e r)
    let X := fun j => P*boundedMultiplier _ (scalarCoordinateProfileTop ((d:ℝ)/2) t r j)*P
    let Y := fun j => P*boundedMultiplier _ (scalarCoordinateSlopeTop ((d:ℝ)/2) t r j)*P
    let D := (∑ j : Fin d,X j*Y j)-((d:ℝ)/2) • (M*(P*B*P))
    let Z := P*cfc (p := IsSelfAdjoint) f M*P
    let A := (D+(1/2:ℝ) • (P*scalarK2Operator hs ((d:ℝ)/2) t r*P)-P*(S*B)*P)*Z
    Summable (fun i => ‖⟪b i,A (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,A (b i)⟫_ℂ‖)≤
      C*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨C,_,hC,htrace⟩ := scalar_D_K2_test_replacement_continuousCoefficient f hc hcont
  exact ⟨C t,hC t,htrace t⟩

end HighDimPolya

end
end

/-! ## Removing the K₂ remainder from the scalar D test trace

The compressed and uncompressed K₂ traces are connected by proved
Hilbert--Schmidt cyclicity. The constant precedes the dimension and domain.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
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

set_option maxHeartbeats 2000000 in
/-- Test trace comparison for D, using the K₂ bound above. -/
theorem scalar_D_actual_test_trace_continuousCoefficient (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    ∃ C : ℝ → ℝ,Continuous C ∧ (∀ t,0≤C t) ∧
      ∀ (t : ℝ) {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (hf : volume Ω<⊤) {ι : Type*} [Countable ι]
      (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    let P := domainFourierProjection hs
    let G := boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let M := P*G*P
    let B := boundedMultiplier _ (scalarSlopeTop ((d:ℝ)/2) t r)
    let S := boundedMultiplier _ (scalarRadialWeightTop true ((d:ℝ)/2) t R e r)
    let X := fun j => P*boundedMultiplier _ (scalarCoordinateProfileTop ((d:ℝ)/2) t r j)*P
    let Y := fun j => P*boundedMultiplier _ (scalarCoordinateSlopeTop ((d:ℝ)/2) t r j)*P
    let D := (∑ j : Fin d,X j*Y j)-((d:ℝ)/2) • (M*(P*B*P))
    let Z := P*cfc (p := IsSelfAdjoint) f M*P
    let A := (D-P*(S*B)*P)*Z
    Summable (fun i => ‖⟪b i,A (b i)⟫_ℂ‖) ∧
    ‖∑' i,⟪b i,A (b i)⟫_ℂ‖≤
      C t*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨CaFun,hCac,hCa0,haAll⟩ :=
    scalar_D_K2_test_replacement_continuousCoefficient f hc hsmooth.continuous
  obtain ⟨CkFun,hCkc,hCk0,hkAll⟩ :=
    scalarK2_actual_test_trace_continuousCoefficient f hc hsmooth hs0 hzero
  refine ⟨fun t => CaFun t+CkFun t,hCac.add hCkc,
    fun t => add_nonneg (hCa0 t) (hCk0 t),?_⟩
  intro t d K hd R e r Ω hs hp hf ι _ b
  let Ca := CaFun t
  let Ck := CkFun t
  have ha := haAll t (d := d) (K := K)
  have hk := hkAll t (d := d) (K := K)
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  dsimp only
  let p : ℝ := (d:ℝ)/2
  let P := domainFourierProjection hs
  let G := boundedMultiplier _ (liftedInterpolationSymbolTop p t R e r 0)
  let M := P*G*P
  let B := boundedMultiplier _ (scalarSlopeTop p t r)
  let S := boundedMultiplier _ (scalarRadialWeightTop true p t R e r)
  let D := (∑ j : Fin d,(P*boundedMultiplier _ (scalarCoordinateProfileTop p t r j)*P)*
    (P*boundedMultiplier _ (scalarCoordinateSlopeTop p t r j)*P))-p • (M*(P*B*P))
  let F := cfc (p := IsSelfAdjoint) f M
  let Z := P*F*P
  let K₂ := scalarK2Operator hs p t r
  let A := (D-P*(S*B)*P)*Z
  let Q := (P*K₂*P)*Z
  let T := (D+(1/2:ℝ) • (P*K₂*P)-P*(S*B)*P)*Z
  let W := weylTerm Ω p*heatDeficit Ω p
  have hdim : 0<d := by omega
  have hW : 0≤W := by
    have hα := (heatDeficit_bounds hdim hs hp hf
      (half_pos (by exact_mod_cast hdim : (0:ℝ)<d))).1.le
    have hw : 0≤weylTerm Ω p := by
      convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
        (radialWeylDensity_pos hdim).le using 1
      dsimp [p,weylTerm,radialWeylDensity]
      ring
    exact mul_nonneg hw hα
  have hP := domainFourierProjection_isSelfAdjoint hs
  have hPP : P*P=P := domainFourierProjection_idempotent hs
  have hPn := selfAdjoint_projection_norm_le P hP hPP
  have hM : IsSelfAdjoint M :=
    (liftedInterpolationMultiplier_isSelfAdjoint p t R e r 0).conjugate_self hP
  have hMc : IsCompactOperator M := isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b
    (actualScalar_compression_HS hs p t R e r b)
  have hF : hilbertSchmidtEnergy F b<⊤ :=
    compact_cutoff_cfc_energy_lt_top M hMc hM hsmooth.continuous hs0 hzero b
  have hFP := (hilbertSchmidtEnergy_mul_right_contraction F P b hPn).trans_lt hF
  have hZ : hilbertSchmidtEnergy Z b<⊤ := by
    rw [show Z=P*(F*P) by dsimp [Z]; rw [mul_assoc]]
    exact (hilbertSchmidtEnergy_mul_left_contraction P (F*P) b hPn).trans_lt hFP
  have hK : hilbertSchmidtEnergy K₂ b<⊤ :=
    (scalarK2_energy_uniform hd t r hs hp hf b).trans_lt ENNReal.ofReal_lt_top
  have hPK := (hilbertSchmidtEnergy_mul_left_contraction P K₂ b hPn).trans_lt hK
  have hPKP := (hilbertSchmidtEnergy_mul_right_contraction (P*K₂) P b hPn).trans_lt hPK
  have hQ := (hilbertSchmidt_pair_absolute_trace_sq_le (P*K₂*P) Z b hPKP hZ).1
  change Summable (fun i => ‖⟪b i,Q (b i)⟫_ℂ‖) at hQ
  have hcycle := hs_trace_compressed_remove_projection P K₂ F hPn hPP b hK hFP
  have ht := ha hd R e r hs hp hf b
  have hkt := hk hd R e r hs hp hf b
  dsimp only at ht hkt
  change Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,T (b i)⟫_ℂ‖)≤Ca*W at ht
  have hqn : ‖∑' i,⟪b i,Q (b i)⟫_ℂ‖≤Ck*W := by
    change ‖∑' i,⟪b i,((P*K₂*P)*(P*F*P)) (b i)⟫_ℂ‖≤_
    rw [hcycle]
    exact hkt.2
  have he : A=T-(1/2:ℝ) • Q := by
    dsimp [A,T,Q]
    have hsm (U V : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
        Lp ℂ 2 (angularFrequencyMeasure d)) (a : ℝ) :
        (a • U)*V=a • (U*V) := smul_comp a U V
    simp only [sub_mul,add_mul,hsm]
    module
  have hpoint (i : ι) : ⟪b i,A (b i)⟫_ℂ=
      ⟪b i,T (b i)⟫_ℂ-(1/2:ℂ)*⟪b i,Q (b i)⟫_ℂ := by
    rw [he,sub_apply,inner_sub_right]
    change ⟪b i,T (b i)⟫_ℂ-⟪b i,((1/2:ℝ):ℂ) • Q (b i)⟫_ℂ=
      ⟪b i,T (b i)⟫_ℂ-(1/2:ℂ)*⟪b i,Q (b i)⟫_ℂ
    rw [inner_smul_right]
    norm_num
  have hAnorm (i : ι) : ‖⟪b i,A (b i)⟫_ℂ‖≤
      ‖⟪b i,T (b i)⟫_ℂ‖+‖⟪b i,Q (b i)⟫_ℂ‖ := by
    rw [hpoint]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    norm_num
    linarith only [norm_nonneg ⟪b i,Q (b i)⟫_ℂ]
  have hsum := (ht.1.add hQ).of_nonneg_of_le (fun _ => norm_nonneg _) hAnorm
  have htrace : (∑' i,⟪b i,A (b i)⟫_ℂ)=
      (∑' i,⟪b i,T (b i)⟫_ℂ)-(1/2:ℂ)*(∑' i,⟪b i,Q (b i)⟫_ℂ) := by
    simp only [hpoint]
    rw [ht.1.of_norm.tsum_sub (hQ.of_norm.mul_left _),tsum_mul_left]
  refine ⟨hsum,?_⟩
  change ‖∑' i,⟪b i,A (b i)⟫_ℂ‖≤(Ca+Ck)*W
  rw [htrace]
  calc
    _ ≤ ‖∑' i,⟪b i,T (b i)⟫_ℂ‖+
      ‖(1/2:ℂ)*(∑' i,⟪b i,Q (b i)⟫_ℂ)‖ := norm_sub_le _ _
    _ ≤ Ca*W+Ck*W := by
      apply add_le_add ((norm_tsum_le_tsum_norm ht.1).trans ht.2)
      rw [norm_mul]
      norm_num
      linarith only [hqn,norm_nonneg (∑' i,⟪b i,Q (b i)⟫_ℂ)]
    _ = (Ca+Ck)*W := by ring

set_option maxHeartbeats 1000000 in
theorem scalar_D_actual_test_trace_uniform (t : ℝ) (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    ∃ C : ℝ,0≤C ∧ ∀ {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (hf : volume Ω<⊤) {ι : Type*} [Countable ι]
      (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    let P := domainFourierProjection hs
    let G := boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let M := P*G*P
    let B := boundedMultiplier _ (scalarSlopeTop ((d:ℝ)/2) t r)
    let S := boundedMultiplier _ (scalarRadialWeightTop true ((d:ℝ)/2) t R e r)
    let X := fun j => P*boundedMultiplier _ (scalarCoordinateProfileTop ((d:ℝ)/2) t r j)*P
    let Y := fun j => P*boundedMultiplier _ (scalarCoordinateSlopeTop ((d:ℝ)/2) t r j)*P
    let D := (∑ j : Fin d,X j*Y j)-((d:ℝ)/2) • (M*(P*B*P))
    let Z := P*cfc (p := IsSelfAdjoint) f M*P
    let A := (D-P*(S*B)*P)*Z
    Summable (fun i => ‖⟪b i,A (b i)⟫_ℂ‖) ∧
    ‖∑' i,⟪b i,A (b i)⟫_ℂ‖≤
      C*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨C,_,hC,htrace⟩ := scalar_D_actual_test_trace_continuousCoefficient f hc hsmooth hs0 hzero
  exact ⟨C t,hC t,htrace t⟩

end HighDimPolya

end
end

/-! ## Mixed trace replacement for the compensated weights

We use the bounds for the two specific compensated profiles.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal NNReal SchwartzMap ContDiff BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false

local instance (d : ℕ) : ContinuousFunctionalCalculus ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

def scalarCompensatedPairConstant (t : ℝ) : ℝ :=
  Real.sqrt (scalarCompensatedCommutatorConstant t*scalarProfileCommutatorConstant t)

lemma scalarCompensatedPairConstant_nonneg (t : ℝ) :
    0 ≤ scalarCompensatedPairConstant t := Real.sqrt_nonneg _

set_option maxHeartbeats 1200000 in
theorem scalarCompensated_mixed_trace_replacement {d K : ℕ} (hd : 4≤d)
    (k : Bool) (t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (f : ℝ → ℝ) (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f)
    {Lf : ℝ≥0} (hfLip : LipschitzWith Lf f) :
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let D := boundedMultiplier (angularFrequencyMeasure d) (scalarCompensatedTop k ((d:ℝ)/2) t r)
    let T := (P*D*P)*(P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)-
      P*D*cfc (p := IsSelfAdjoint) f G*P
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,T (b i)⟫_ℂ‖)≤
      ((|t|+2)*scalarProfileCommutatorConstant t*
          schwartzSecondOrderMoment (realCompactSchwartzTest f hc hsmooth)+
        (Lf:ℝ)*scalarCompensatedPairConstant t)*
          (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  dsimp only
  let P := domainFourierProjection hs
  let G := boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
  let D := boundedMultiplier (angularFrequencyMeasure d) (scalarCompensatedTop k ((d:ℝ)/2) t r)
  let F := cfc (p := IsSelfAdjoint) f G
  let Z := cfc (p := IsSelfAdjoint) f (P*G*P)
  let A := (P*D*P)*(P*F*P-P*Z*P)
  let B := P*D*(1-P)*F*P
  let W := weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)
  let Cg := scalarProfileCommutatorConstant t
  let Cd := scalarCompensatedCommutatorConstant t
  have hdim : 0<d := by omega
  have hW : 0≤W := by
    have hp0 : (0:ℝ)<(d:ℝ)/2 := half_pos (by exact_mod_cast hdim)
    have hα := (heatDeficit_bounds hdim hs hp hf hp0).1.le
    have hw : 0≤weylTerm Ω ((d:ℝ)/2) := by
      convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
        (radialWeylDensity_pos hdim).le using 1
      dsimp [weylTerm,radialWeylDensity]
      ring
    exact mul_nonneg hw hα
  have hCg : 0≤Cg := scalarProfileCommutatorConstant_nonneg t
  have hCd : 0≤Cd := scalarCompensatedCommutatorConstant_nonneg t
  have hP := domainFourierProjection_isSelfAdjoint hs
  have hPP : P*P=P := domainFourierProjection_idempotent hs
  have hPn := selfAdjoint_projection_norm_le P hP hPP
  have hDn : ‖D‖≤|t|+2 := by
    apply boundedMultiplier_norm_le _ _ (by positivity : 0≤|t|+2)
    filter_upwards [scalarCompensatedTop_coeFn k ((d:ℝ)/2) t r] with x hx
    rw [hx,Complex.norm_real,Real.norm_eq_abs]
    exact scalarCompensatedWeight_bound k t _
  have hnorm : ‖P*D*P‖≤|t|+2 := by
    calc _ ≤ ‖P*D‖*‖P‖ := norm_mul_le _ _
      _ ≤ (‖P‖*‖D‖)*‖P‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1*(|t|+2))*1 := mul_le_mul
        (mul_le_mul hPn hDn (norm_nonneg _) zero_le_one) hPn (norm_nonneg _) (by positivity)
      _ = |t|+2 := by ring
  have hD : hilbertSchmidtEnergy (P*D-D*P) b≤ENNReal.ofReal (Cd*W) :=
    scalarCompensated_commutator_uniform hd k t r hs hp hf b
  have hF : hilbertSchmidtEnergy (P*F-F*P) b≤ENNReal.ofReal ((Lf:ℝ)^2*Cg*W) :=
    actualScalar_test_commutator_real hd t R e r hs hp hf b hfLip
  have hB := offDiagonal_absolute_trace_bound P D F hP hPP b (Cd*W)
    ((Lf:ℝ)^2*Cg*W) (mul_nonneg hCd hW)
    (mul_nonneg (mul_nonneg (sq_nonneg _) hCg) hW) hD hF
  have hsq : (Cd*W)*((Lf:ℝ)^2*Cg*W)=
      ((Lf:ℝ)*scalarCompensatedPairConstant t*W)^2 := by
    rw [mul_pow,mul_pow,show scalarCompensatedPairConstant t^2=Cd*Cg from
      Real.sq_sqrt (mul_nonneg hCd hCg)]
    ring
  have hBn : (∑' i,‖⟪b i,B (b i)⟫_ℂ‖)≤(Lf:ℝ)*scalarCompensatedPairConstant t*W := by
    rw [hsq] at hB
    nlinarith only [hB.2,mul_nonneg (mul_nonneg Lf.coe_nonneg
      (scalarCompensatedPairConstant_nonneg t)) hW]
  have hA := actualScalar_secondOrder_realCompact hd t R e r hs hp hf b (P*D*P) f hc hsmooth
  dsimp only at hA
  have hAn : (∑' i,‖⟪b i,A (b i)⟫_ℂ‖)≤
      (|t|+2)*Cg*schwartzSecondOrderMoment (realCompactSchwartzTest f hc hsmooth)*W := by
    apply hA.2.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnorm hCg)
        (schwartzSecondOrderMoment_nonneg _)) hW
  have hpoint (i : ι) :
      ‖⟪b i,((P*D*P)*(P*Z*P)-P*D*F*P) (b i)⟫_ℂ‖≤
        ‖⟪b i,A (b i)⟫_ℂ‖+‖⟪b i,B (b i)⟫_ℂ‖ := by
    rw [scalarMixed_operator_identity P D F Z hPP]
    simpa only [neg_apply,add_apply,inner_neg_right,inner_add_right,norm_neg] using
      norm_add_le ⟪b i,A (b i)⟫_ℂ ⟪b i,B (b i)⟫_ℂ
  have hsum := (hA.1.add hB.1).of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨hsum,(hsum.tsum_le_tsum hpoint (hA.1.add hB.1)).trans ?_⟩
  rw [hA.1.tsum_add hB.1]
  exact (add_le_add hAn hBn).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem scalarCompensated_mixed_free_trace {d K : ℕ}
    (k : Bool) (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {f : ℝ → ℝ} {Lf : ℝ≥0} (hf : LipschitzWith Lf f) (h0 : f 0=0) :
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r 0)
    let D := boundedMultiplier (angularFrequencyMeasure d) (scalarCompensatedTop k E t r)
    let a := fun x : Ambient d => scalarCompensatedWeight k t (‖x+r‖^2-E)*
      f (profile (t-(‖x+r‖^2-E)))
    Integrable a (angularFrequencyMeasure d) ∧
    Summable (fun i => ‖⟪b i,(P*D*cfc (p := IsSelfAdjoint) f G*P) (b i)⟫_ℂ‖) ∧
    (∑' i,Complex.re ⟪b i,(P*D*cfc (p := IsSelfAdjoint) f G*P) (b i)⟫_ℂ)=
      realVolume Ω*∫ x,a x ∂angularFrequencyMeasure d := by
  dsimp only
  let μ := angularFrequencyMeasure d
  let q := liftedInterpolationBounded E t R e r 0
  let Q := liftedInterpolationSymbolTop E t R e r 0
  let G := boundedMultiplier μ Q
  let D₀ := scalarCompensatedTop k E t r
  let F₀ := continuousSymbolClass μ (continuousTestSymbol q (realTest_complex_lipschitz hf))
  let A : Lp ℂ ⊤ μ := D₀ • F₀
  let a := fun x : Ambient d => scalarCompensatedWeight k t (‖x+r‖^2-E)*
    f (profile (t-(‖x+r‖^2-E)))
  have hQ : (Q : Ambient d → ℂ)=ᵐ[μ] q := liftedInterpolationSymbolTop_coeFn E t R e r 0
  have hF₀ : (F₀ : Ambient d → ℂ)=ᵐ[μ] fun x =>
      (f (profile (t-(‖x+r‖^2-E))):ℂ) := by
    filter_upwards [continuousSymbolClass_coeFn μ
      (continuousTestSymbol q (realTest_complex_lipschitz hf))] with x hx
    rw [hx]
    change (f (liftedInterpolationSymbol E t R e r 0 x):ℂ)=_
    rw [liftedInterpolationSymbol_zero]
  have hG := liftedInterpolationMultiplier_isSelfAdjoint E t R e r 0
  have hF : boundedMultiplier μ F₀=cfc (p := IsSelfAdjoint) f G :=
    (continuousTestMultiplier_eq_cfc μ q Q hQ (realTest_complex_lipschitz hf)).trans
      (cfc_real_eq_complex f hG).symm
  have hmul : boundedMultiplier μ A=boundedMultiplier μ D₀*cfc (p := IsSelfAdjoint) f G := by
    rw [← hF]
    exact boundedMultiplier_comp_of_ae μ D₀ F₀ A (Lp.coeFn_lpSMul D₀ F₀)
  have hA : (A : Ambient d → ℂ)=ᵐ[μ] fun x => (a x:ℂ) := by
    filter_upwards [Lp.coeFn_lpSMul (r := ⊤) D₀ F₀,
      scalarCompensatedTop_coeFn k E t r,hF₀] with x hx hD hF
    rw [hx]
    change D₀ x*F₀ x=(a x:ℂ)
    rw [hD,hF,← Complex.ofReal_mul]
  have hiF : Integrable (fun x : Ambient d => f (profile (t-(‖x+r‖^2-E)))) μ := by
    apply ((integrable_shiftedScalarProfile E t r).norm.const_mul (Lf:ℝ)).mono'
      (hf.continuous.comp (continuous_profile.comp (by fun_prop))).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa only [h0,sub_zero,Function.comp_apply] using
        hf.norm_sub_le (profile (t-(‖x+r‖^2-E))) 0
  have hcont : Continuous a :=
    ((scalarCompensatedWeight_continuous k t).comp (by fun_prop)).mul
      (hf.continuous.comp (continuous_profile.comp (by fun_prop)))
  have hi : Integrable a μ := by
    apply (hiF.norm.const_mul (|t|+2)).mono' hcont.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      dsimp [a]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (scalarCompensatedWeight_bound k t _)
        (abs_nonneg _)
  have ht := signed_fullFrequency_multiplier_trace hs a hcont hi A hA b
  rw [hmul] at ht
  simp only [← mul_assoc] at ht
  exact ⟨hi,ht⟩

set_option maxHeartbeats 1500000 in
/-- The source-facing compensated spectral traces and their free integrals.
The constant is selected before d, the arbitrary domain, and all shifts.
This covers compact smooth tests; no scalar evolution is asserted here. -/
theorem scalarCompensated_actual_trace_continuousCoefficient (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f) (h0 : f 0=0) :
    ∃ C : ℝ → ℝ,Continuous C ∧ (∀ t,0≤C t) ∧
      ∀ (t : ℝ) {d K : ℕ},4≤d → ∀ (k : Bool) (R : ℝ)
      (e : Fin K → Fin d) (r : Ambient d) {Ω : Set (Ambient d)}
      (hs : MeasurableSet Ω) (_hp : 0<volume Ω) (_hf : volume Ω<⊤)
      {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let D := boundedMultiplier (angularFrequencyMeasure d) (scalarCompensatedTop k ((d:ℝ)/2) t r)
    let T := (P*D*P)*(P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    |(∑' i,Complex.re ⟪b i,T (b i)⟫_ℂ)-
      realVolume Ω*(∫ x,scalarCompensatedWeight k t (‖x+r‖^2-(d:ℝ)/2)*
        f (profile (t-(‖x+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d)|≤
      C t*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨Lf,hfLip⟩ := realCompactSmooth_lipschitz f hc hsmooth
  let C (t : ℝ) := (|t|+2)*scalarProfileCommutatorConstant t*
    schwartzSecondOrderMoment (realCompactSchwartzTest f hc hsmooth)+
      (Lf:ℝ)*scalarCompensatedPairConstant t
  have hC : ∀ t,0≤C t := fun t => add_nonneg (mul_nonneg
      (mul_nonneg (by positivity) (scalarProfileCommutatorConstant_nonneg t))
        (schwartzSecondOrderMoment_nonneg _))
      (mul_nonneg Lf.coe_nonneg (scalarCompensatedPairConstant_nonneg t))
  have hCc : Continuous C := by
    dsimp [C,scalarCompensatedPairConstant,scalarCompensatedCommutatorConstant,
      scalarProfileCommutatorConstant]
    fun_prop
  refine ⟨C,hCc,hC,?_⟩
  intro t d K hd k R e r Ω hs hp hf ι _ b
  dsimp only
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let P := domainFourierProjection hs
  let G := boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
  let D := boundedMultiplier (angularFrequencyMeasure d) (scalarCompensatedTop k ((d:ℝ)/2) t r)
  let T := (P*D*P)*(P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)
  let A := P*D*cfc (p := IsSelfAdjoint) f G*P
  have hcomp := scalarCompensated_mixed_trace_replacement hd k t R e r hs hp hf b f hc hsmooth hfLip
  have hfree := scalarCompensated_mixed_free_trace k ((d:ℝ)/2) t R e r hs b hfLip h0
  dsimp only at hcomp hfree
  have hpoint (i : ι) : ‖⟪b i,T (b i)⟫_ℂ‖≤
      ‖⟪b i,(T-A) (b i)⟫_ℂ‖+‖⟪b i,A (b i)⟫_ℂ‖ := by
    have he : T=(T-A)+A := (sub_add_cancel T A).symm
    conv_lhs => rw [he]
    rw [add_apply,inner_add_right]
    exact norm_add_le _ _
  have hT : Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) :=
    (hcomp.1.add hfree.2.1).of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  have hTr : Summable (fun i => Complex.re ⟪b i,T (b i)⟫_ℂ) :=
    (hT.of_norm.hasSum.mapL Complex.reCLM).summable
  have hAr : Summable (fun i => Complex.re ⟪b i,A (b i)⟫_ℂ) :=
    (hfree.2.1.of_norm.hasSum.mapL Complex.reCLM).summable
  have hdiff : (∑' i,Complex.re ⟪b i,T (b i)⟫_ℂ)-
      (∑' i,Complex.re ⟪b i,A (b i)⟫_ℂ)=
      Complex.re (∑' i,⟪b i,(T-A) (b i)⟫_ℂ) := by
    rw [← hTr.tsum_sub hAr,Complex.re_tsum hcomp.1.of_norm]
    apply tsum_congr
    intro i
    rw [sub_apply,inner_sub_right,Complex.sub_re]
  refine ⟨hT,?_⟩
  rw [← hfree.2.2]
  change |(∑' i,Complex.re ⟪b i,T (b i)⟫_ℂ)-
    (∑' i,Complex.re ⟪b i,A (b i)⟫_ℂ)|≤_
  rw [hdiff]
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hcomp.1).trans hcomp.2)

set_option maxHeartbeats 1000000 in
theorem scalarCompensated_actual_trace_uniform (t : ℝ) (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f) (h0 : f 0=0) :
    ∃ C : ℝ,0≤C ∧ ∀ {d K : ℕ},4≤d → ∀ (k : Bool) (R : ℝ)
      (e : Fin K → Fin d) (r : Ambient d) {Ω : Set (Ambient d)}
      (hs : MeasurableSet Ω) (_hp : 0<volume Ω) (_hf : volume Ω<⊤)
      {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
    let P := domainFourierProjection hs
    let G := boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let D := boundedMultiplier (angularFrequencyMeasure d) (scalarCompensatedTop k ((d:ℝ)/2) t r)
    let T := (P*D*P)*(P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    |(∑' i,Complex.re ⟪b i,T (b i)⟫_ℂ)-
      realVolume Ω*(∫ x,scalarCompensatedWeight k t (‖x+r‖^2-(d:ℝ)/2)*
        f (profile (t-(‖x+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d)|≤
      C*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨C,_,hC,htrace⟩ := scalarCompensated_actual_trace_continuousCoefficient f hc hsmooth h0
  exact ⟨C t,hC t,htrace t⟩

end HighDimPolya

end
end

/-! ## The compensated D trace and its free integral

The square compression error is a product of two off-diagonal
factors. No bound on the dimension-dependent norm of g is used.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal InnerProductSpace NNReal ContDiff
set_option backward.isDefEq.respectTransparency false

lemma scalarCompensatedQuadratic_multiplier_identity {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    let G := boundedMultiplier _ (liftedInterpolationSymbolTop E t R e r 0)
    let B := boundedMultiplier _ (scalarSlopeTop E t r)
    let S := boundedMultiplier _ (scalarRadialWeightTop true E t R e r)
    boundedMultiplier _ (scalarCompensatedTop true E t r)=S*B-t • G+G*G := by
  dsimp only
  let G := liftedInterpolationSymbolTop E t R e r 0
  let B := scalarSlopeTop E t r
  let S := scalarRadialWeightTop true E t R e r
  let C := scalarCompensatedTop true E t r
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn _ C u,
    boundedMultiplier_coeFn _ S (boundedMultiplier _ B u),
    boundedMultiplier_coeFn _ B u,boundedMultiplier_coeFn _ G u,
    boundedMultiplier_coeFn _ G (boundedMultiplier _ G u),
    scalarCompensatedTop_coeFn true E t r,scalarRadialWeightTop_coeFn true E t R e r,
    scalarSlopeTop_coeFn E t r,liftedInterpolationSymbolTop_coeFn E t R e r 0,
    Lp.coeFn_add (boundedMultiplier _ S (boundedMultiplier _ B u)-
      t • boundedMultiplier _ G u) (boundedMultiplier _ G (boundedMultiplier _ G u)),
    Lp.coeFn_sub (boundedMultiplier _ S (boundedMultiplier _ B u)) (t • boundedMultiplier _ G u),
    Lp.coeFn_smul t (boundedMultiplier _ G u)] with x hC hSB hB hG hGG c s b g ha hs hm
  change boundedMultiplier _ C u x=
    (boundedMultiplier _ S (boundedMultiplier _ B u)-t • boundedMultiplier _ G u+
      boundedMultiplier _ G (boundedMultiplier _ G u)) x
  rw [hC,ha]
  simp only [Pi.add_apply]
  rw [hs]
  simp only [Pi.sub_apply]
  rw [hm]
  simp only [Pi.smul_apply]
  rw [hSB,hB,hG,hGG,hG,c,s,b,g,liftedInterpolationSymbol_zero]
  simp only [scalarCompensatedWeight,ite_true,scalarCompensatedQuadratic,
    scalarRadialWeight,Complex.real_smul]
  push_cast
  ring

local instance (d : ℕ) : ContinuousFunctionalCalculus ℝ
    (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

set_option maxHeartbeats 2400000 in
/-- The source compensation D−tM+M², compared with its free
sgb−tg+g² integral. All estimates are discharged for actual operators. -/
theorem scalar_D_compensated_trace_continuousCoefficient (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    ∃ C : ℝ → ℝ,Continuous C ∧ (∀ t,0≤C t) ∧
      ∀ (t : ℝ) {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤) {ι : Type*} [Countable ι]
      (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
    let P := domainFourierProjection hs
    let G := boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let M := P*G*P
    let B := boundedMultiplier _ (scalarSlopeTop ((d:ℝ)/2) t r)
    let X := fun j => P*boundedMultiplier _ (scalarCoordinateProfileTop ((d:ℝ)/2) t r j)*P
    let Y := fun j => P*boundedMultiplier _ (scalarCoordinateSlopeTop ((d:ℝ)/2) t r j)*P
    let D := (∑ j : Fin d,X j*Y j)-((d:ℝ)/2) • (M*(P*B*P))
    let Z := P*cfc (p := IsSelfAdjoint) f M*P
    let T := (D-t • M+M*M)*Z
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    |(∑' i,Complex.re ⟪b i,T (b i)⟫_ℂ)-
      realVolume Ω*(∫ x,scalarCompensatedWeight true t (‖x+r‖^2-(d:ℝ)/2)*
        f (profile (t-(‖x+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d)|≤
      C t*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have h0 : f 0=0 := hzero 0 (by simpa using hs0)
  obtain ⟨CdFun,hCdc,hCd0,hdtraceAll⟩ :=
    scalar_D_actual_test_trace_continuousCoefficient f hc hsmooth hs0 hzero
  obtain ⟨CcFun,hCcc,hCc0,hctraceAll⟩ :=
    scalarCompensated_actual_trace_continuousCoefficient f hc hsmooth h0
  obtain ⟨x₀,hx₀⟩ := hsmooth.continuous.norm.exists_forall_ge_of_hasCompactSupport hc.norm
  let L := ‖f x₀‖
  have hL : 0≤L := norm_nonneg _
  have hCgc : Continuous scalarProfileCommutatorConstant := by
    change Continuous (fun t : ℝ => 5*Real.exp (4*|t|)^2*radialTranslationConstant)
    fun_prop
  refine ⟨fun t => CdFun t+L*scalarProfileCommutatorConstant t+CcFun t,
    (hCdc.add (continuous_const.mul hCgc)).add hCcc,
    fun t => add_nonneg (add_nonneg (hCd0 t)
      (mul_nonneg hL (scalarProfileCommutatorConstant_nonneg t))) (hCc0 t),?_⟩
  intro t d K hd R e r Ω hs hp hf ι _ b
  let Cd := CdFun t
  let Cc := CcFun t
  let Cg := scalarProfileCommutatorConstant t
  have hCg : 0≤Cg := scalarProfileCommutatorConstant_nonneg t
  have hdtrace := hdtraceAll t (d := d) (K := K)
  have hctrace := hctraceAll t (d := d) (K := K)
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  dsimp only
  let p : ℝ := (d:ℝ)/2
  let P := domainFourierProjection hs
  let G := boundedMultiplier _ (liftedInterpolationSymbolTop p t R e r 0)
  let M := P*G*P
  let B := boundedMultiplier _ (scalarSlopeTop p t r)
  let S := boundedMultiplier _ (scalarRadialWeightTop true p t R e r)
  let F := boundedMultiplier _ (scalarCompensatedTop true p t r)
  let Z := P*cfc (p := IsSelfAdjoint) f M*P
  let D := (∑ j : Fin d,(P*boundedMultiplier _ (scalarCoordinateProfileTop p t r j)*P)*
    (P*boundedMultiplier _ (scalarCoordinateSlopeTop p t r j)*P))-p • (M*(P*B*P))
  let T := (D-t • M+M*M)*Z
  let A := (D-P*(S*B)*P)*Z
  let V := P*G*(1-P)*G*P*Z
  let Q := (P*F*P)*Z
  let W := weylTerm Ω p*heatDeficit Ω p
  have hdim : 0<d := by omega
  have hW : 0≤W := by
    have hα := (heatDeficit_bounds hdim hs hp hf
      (half_pos (by exact_mod_cast hdim : (0:ℝ)<d))).1.le
    have hw : 0≤weylTerm Ω p := by
      convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
        (radialWeylDensity_pos hdim).le using 1
      dsimp [p,weylTerm,radialWeylDensity]
      ring
    exact mul_nonneg hw hα
  have hP := domainFourierProjection_isSelfAdjoint hs
  have hPP : P*P=P := domainFourierProjection_idempotent hs
  have hPn := selfAdjoint_projection_norm_le P hP hPP
  have hZn : ‖Z‖≤L := by
    have hFn : ‖cfc (p := IsSelfAdjoint) f M‖≤L := norm_cfc_le hL (fun x _ => hx₀ x)
    calc _ ≤ ‖P*cfc (p := IsSelfAdjoint) f M‖*‖P‖ := norm_mul_le _ _
      _ ≤ (‖P‖*‖cfc (p := IsSelfAdjoint) f M‖)*‖P‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1*L)*1 := mul_le_mul
        (mul_le_mul hPn hFn (norm_nonneg _) zero_le_one) hPn (norm_nonneg _) (by simpa using hL)
      _ = L := by ring
  have hg := actualScalar_commutator_upper_uniform hd t R e r hs hp hf b
  change hilbertSchmidtEnergy (P*G-G*P) b≤ENNReal.ofReal
    (Cg*weylTerm Ω p*heatDeficit Ω p) at hg
  rw [mul_assoc] at hg
  have hv := offDiagonal_test_absolute_trace_bound P G G Z hP hPP b
    (mul_nonneg hCg hW) (mul_nonneg hCg hW) hL hZn hg hg
  change Summable (fun i => ‖⟪b i,V (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,V (b i)⟫_ℂ‖)^2≤(Cg*W)*(Cg*W)*L^2 at hv
  have hvn : (∑' i,‖⟪b i,V (b i)⟫_ℂ‖)≤L*Cg*W := by
    have hh : (Cg*W)*(Cg*W)*L^2=(L*Cg*W)^2 := by ring
    rw [hh] at hv
    nlinarith only [hv.2,mul_nonneg (mul_nonneg hL hCg) hW]
  have ha := hdtrace hd R e r hs hp hf b
  have hq := hctrace hd true R e r hs hp hf b
  dsimp only at ha hq
  change Summable (fun i => ‖⟪b i,A (b i)⟫_ℂ‖) ∧
    ‖∑' i,⟪b i,A (b i)⟫_ℂ‖≤Cd*W at ha
  change Summable (fun i => ‖⟪b i,Q (b i)⟫_ℂ‖) ∧
    |(∑' i,Complex.re ⟪b i,Q (b i)⟫_ℂ)-_|≤Cc*W at hq
  have hF : F=S*B-t • G+G*G := scalarCompensatedQuadratic_multiplier_identity p t R e r
  have he : T=A-V+Q := by
    dsimp [T,A,V,Q,M]
    rw [hF]
    have hsm (U U' : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
        Lp ℂ 2 (angularFrequencyMeasure d)) (a : ℝ) :
        (a • U)*U'=a • (U*U') := smul_comp a U U'
    have hms (U U' : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
        Lp ℂ 2 (angularFrequencyMeasure d)) (a : ℝ) :
        U*(a • U')=a • (U*U') := comp_smul U a U'
    simp only [mul_sub,sub_mul,mul_add,add_mul,mul_one,hsm,hms]
    simp only [mul_assoc,← mul_assoc P P,hPP]
    module
  have hpoint (i : ι) : ⟪b i,T (b i)⟫_ℂ=
      ⟪b i,A (b i)⟫_ℂ-⟪b i,V (b i)⟫_ℂ+⟪b i,Q (b i)⟫_ℂ := by
    rw [he,add_apply,sub_apply,inner_add_right,inner_sub_right]
  have hT : Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) := by
    apply ((ha.1.add hv.1).add hq.1).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [hpoint]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have htrace : (∑' i,Complex.re ⟪b i,T (b i)⟫_ℂ)=
      Complex.re (∑' i,⟪b i,A (b i)⟫_ℂ)-
      Complex.re (∑' i,⟪b i,V (b i)⟫_ℂ)+(∑' i,Complex.re ⟪b i,Q (b i)⟫_ℂ) := by
    rw [← Complex.re_tsum hT.of_norm]
    simp only [hpoint]
    rw [(ha.1.of_norm.sub hv.1.of_norm).tsum_add hq.1.of_norm,
      ha.1.of_norm.tsum_sub hv.1.of_norm,Complex.add_re,Complex.sub_re,
      Complex.re_tsum hq.1.of_norm]
  refine ⟨hT,?_⟩
  change |(∑' i,Complex.re ⟪b i,T (b i)⟫_ℂ)-_|≤(Cd+L*Cg+Cc)*W
  rw [htrace]
  have hvtrace : |Complex.re (∑' i,⟪b i,V (b i)⟫_ℂ)|≤L*Cg*W :=
    (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hv.1).trans hvn)
  have hatrace : |Complex.re (∑' i,⟪b i,A (b i)⟫_ℂ)|≤Cd*W :=
    (Complex.abs_re_le_norm _).trans ha.2
  calc
    _ ≤ |Complex.re (∑' i,⟪b i,A (b i)⟫_ℂ)-
      Complex.re (∑' i,⟪b i,V (b i)⟫_ℂ)|+
      |(∑' i,Complex.re ⟪b i,Q (b i)⟫_ℂ)-_| := by
        have hh (a v q j : ℝ) : |a-v+q-j|≤|a-v|+|q-j| := by
          rw [show a-v+q-j=(a-v)+(q-j) by ring]
          exact abs_add_le _ _
        exact hh _ _ _ _
    _ ≤ (Cd*W+L*Cg*W)+Cc*W := add_le_add
      ((abs_sub _ _).trans (add_le_add hatrace hvtrace)) hq.2
    _ = (Cd+L*Cg+Cc)*W := by ring

set_option maxHeartbeats 1000000 in
theorem scalar_D_compensated_trace_uniform (t : ℝ) (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f)
    {s : ℝ} (hs0 : 0<s) (hzero : ∀ x,|x|<s → f x=0) :
    ∃ C : ℝ,0≤C ∧ ∀ {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤) {ι : Type*} [Countable ι]
      (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
    let P := domainFourierProjection hs
    let G := boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let M := P*G*P
    let B := boundedMultiplier _ (scalarSlopeTop ((d:ℝ)/2) t r)
    let X := fun j => P*boundedMultiplier _ (scalarCoordinateProfileTop ((d:ℝ)/2) t r j)*P
    let Y := fun j => P*boundedMultiplier _ (scalarCoordinateSlopeTop ((d:ℝ)/2) t r j)*P
    let D := (∑ j : Fin d,X j*Y j)-((d:ℝ)/2) • (M*(P*B*P))
    let Z := P*cfc (p := IsSelfAdjoint) f M*P
    let T := (D-t • M+M*M)*Z
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    |(∑' i,Complex.re ⟪b i,T (b i)⟫_ℂ)-
      realVolume Ω*(∫ x,scalarCompensatedWeight true t (‖x+r‖^2-(d:ℝ)/2)*
        f (profile (t-(‖x+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d)|≤
      C*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨C,_,hC,htrace⟩ := scalar_D_compensated_trace_continuousCoefficient f hc hsmooth hs0 hzero
  exact ⟨C t,hC t,htrace t⟩

lemma scalarCompensatedLinear_multiplier_identity {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    boundedMultiplier _ (scalarCompensatedTop false E t r)=
      boundedMultiplier _ (scalarRadialWeightTop false E t R e r)+
      boundedMultiplier _ (liftedInterpolationSymbolTop E t R e r 0) := by
  have he : scalarCompensatedTop false E t r=
      scalarRadialWeightTop false E t R e r+liftedInterpolationSymbolTop E t R e r 0 := by
    apply Lp.ext
    filter_upwards [scalarCompensatedTop_coeFn false E t r,
      scalarRadialWeightTop_coeFn false E t R e r,
      liftedInterpolationSymbolTop_coeFn E t R e r 0,
      Lp.coeFn_add (scalarRadialWeightTop false E t R e r)
        (liftedInterpolationSymbolTop E t R e r 0)] with x hc hs hg ha
    rw [hc,ha,Pi.add_apply,hs,hg,liftedInterpolationSymbol_zero]
    simp [scalarCompensatedWeight,scalarCompensatedLinear,
      scalarRadialWeight,Complex.ofReal_add,Complex.ofReal_mul]
  rw [he,boundedMultiplier_add]

set_option maxHeartbeats 1000000 in
/-- The sb+g compensation in the free comparison, paired with the
preceding comparison for D. -/
theorem scalar_sb_compensated_trace_continuousCoefficient (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f) (h0 : f 0=0) :
    ∃ C : ℝ → ℝ,Continuous C ∧ (∀ t,0≤C t) ∧
      ∀ (t : ℝ) {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤) {ι : Type*} [Countable ι]
      (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
    let P := domainFourierProjection hs
    let G := boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let M := P*G*P
    let S := boundedMultiplier _ (scalarRadialWeightTop false ((d:ℝ)/2) t R e r)
    let Z := P*cfc (p := IsSelfAdjoint) f M*P
    let T := (P*S*P+M)*Z
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    |(∑' i,Complex.re ⟪b i,T (b i)⟫_ℂ)-
      realVolume Ω*(∫ x,scalarCompensatedWeight false t (‖x+r‖^2-(d:ℝ)/2)*
        f (profile (t-(‖x+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d)|≤
      C t*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨C,hCc,hC,htrace⟩ := scalarCompensated_actual_trace_continuousCoefficient f hc hsmooth h0
  refine ⟨C,hCc,hC,?_⟩
  intro t d K hd R e r Ω hs hp hf ι _ b
  have ht := htrace t hd false R e r hs hp hf b
  dsimp only at ht ⊢
  rw [scalarCompensatedLinear_multiplier_identity ((d:ℝ)/2) t R e r,
    mul_add,add_mul] at ht
  exact ht

set_option maxHeartbeats 1000000 in
theorem scalar_sb_compensated_trace_uniform (t : ℝ) (f : ℝ → ℝ)
    (hc : HasCompactSupport f) (hsmooth : ContDiff ℝ ∞ f) (h0 : f 0=0) :
    ∃ C : ℝ,0≤C ∧ ∀ {d K : ℕ},4≤d → ∀ (R : ℝ) (e : Fin K → Fin d)
      (r : Ambient d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
      (_hp : 0<volume Ω) (_hf : volume Ω<⊤) {ι : Type*} [Countable ι]
      (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
    let P := domainFourierProjection hs
    let G := boundedMultiplier _ (liftedInterpolationSymbolTop ((d:ℝ)/2) t R e r 0)
    let M := P*G*P
    let S := boundedMultiplier _ (scalarRadialWeightTop false ((d:ℝ)/2) t R e r)
    let Z := P*cfc (p := IsSelfAdjoint) f M*P
    let T := (P*S*P+M)*Z
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    |(∑' i,Complex.re ⟪b i,T (b i)⟫_ℂ)-
      realVolume Ω*(∫ x,scalarCompensatedWeight false t (‖x+r‖^2-(d:ℝ)/2)*
        f (profile (t-(‖x+r‖^2-(d:ℝ)/2))) ∂angularFrequencyMeasure d)|≤
      C*(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  obtain ⟨C,_,hC,htrace⟩ := scalar_sb_compensated_trace_continuousCoefficient f hc hsmooth h0
  exact ⟨C t,hC t,htrace t⟩

end HighDimPolya

end
end
