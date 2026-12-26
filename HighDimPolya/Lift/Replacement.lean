/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Duhamel
import Mathlib.Tactic

/-! # Replacement of the shifted symbol in the trace -/

/-! ## Integrand for the scalar trace replacement

We control the two terms in the derivative along the interpolation path.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal SchwartzMap ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance scalarReplacementRealCfc (d : ℕ) :
    ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

def scalarReplacementTraceIntegrand (P D G : H →L[ℂ] H) (f : ℝ → ℂ) : H →L[ℂ] H :=
  (P*D*P)*(P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) (P*G*P)*P)-
    P*D*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G*P

lemma scalarReplacementTraceIntegrand_eq (P D G : H →L[ℂ] H)
    (hPP : P*P=P) (f : ℝ → ℂ) :
    scalarReplacementTraceIntegrand P D G f=
      -((P*D*P)*(P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G*P-
          P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) (P*G*P)*P)+
        P*D*(1-P)*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G*P) := by
  have hPa (Y : H →L[ℂ] H) : P*(P*Y)=P*Y := by rw [← mul_assoc,hPP]
  unfold scalarReplacementTraceIntegrand
  noncomm_ring [hPP,hPa]

def scalarReplacementTraceCoefficient (t : ℝ) (K : ℕ) (f : 𝓢(ℝ,ℂ)) (L : ℝ≥0) : ℝ :=
  Real.sqrt (liftedDuhamelTraceConstant t/(K:ℝ))*schwartzDuhamelMoment f+
    Real.sqrt (liftedOffDiagonalTraceConstant t/(K:ℝ))*(L:ℝ)

set_option maxHeartbeats 1000000 in
theorem lifted_scalarReplacement_absolute_trace_bound {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K))))
    (f : 𝓢(ℝ,ℂ)) {L : ℝ≥0} (hLip : LipschitzWith L f) :
    let E : ℝ := ((n+K:ℕ):ℝ)/2
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
    let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
    let T := scalarReplacementTraceIntegrand P D G f
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,T (b i)⟫_ℂ‖) ≤
      scalarReplacementTraceCoefficient t K f L*(weylTerm Ω E*heatDeficit Ω E) := by
  dsimp only
  let E : ℝ := ((n+K:ℕ):ℝ)/2
  let P := domainFourierProjection hs
  let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
  let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
  let A := (P*D*P)*(P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G*P-
    P*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) (P*G*P)*P)
  let B := P*D*(1-P)*cfc (p := IsStarNormal) (fun z : ℂ => f z.re) G*P
  have hscale' : 8*(8/profileRatio t+1) ≤ (K:ℝ) := by
    have hh := div_le_div_of_nonneg_right (by norm_num : (8:ℝ) ≤ 16) (profileRatio_pos t).le
    nlinarith only [hscale,hh]
  have hA := lifted_schwartz_duhamel_absolute_trace_bound hn hK t R hR hscale hdim e he r hr
    u hu0 hu1 hs hp hf b f
  have hB := lifted_offDiagonal_trace_bound hn hK t R hR hscale' hdim e he r hr
    u hu0 hu1 hs hp hf b hLip
  dsimp only at hA hB
  have hpoint (i : ι) : ‖⟪b i,scalarReplacementTraceIntegrand P D G f (b i)⟫_ℂ‖ ≤
      ‖⟪b i,A (b i)⟫_ℂ‖+‖⟪b i,B (b i)⟫_ℂ‖ := by
    rw [scalarReplacementTraceIntegrand_eq P D G (domainFourierProjection_idempotent hs)]
    simpa only [A,B,neg_apply,add_apply,inner_neg_right,inner_add_right,norm_neg] using
      norm_add_le ⟪b i,A (b i)⟫_ℂ ⟪b i,B (b i)⟫_ℂ
  have hsum := (hA.1.add hB.1).of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨hsum,(hsum.tsum_le_tsum hpoint (hA.1.add hB.1)).trans ?_⟩
  rw [hA.1.tsum_add hB.1]
  apply (add_le_add hA.2.2 hB.2).trans_eq
  dsimp [scalarReplacementTraceCoefficient]
  ring

set_option maxHeartbeats 1000000 in
/-- The real CFC source expression for every real compact smooth
test. Its Lipschitz constant is proved to exist, rather than assumed. -/
theorem lifted_realCompact_scalarReplacement_trace {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K))))
    (f : ℝ → ℝ) (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) :
    ∃ L : ℝ≥0,LipschitzWith L f ∧ ∀ u : ℝ,0 ≤ u → u ≤ 1 →
    let E : ℝ := ((n+K:ℕ):ℝ)/2
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
    let G := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
    let T := (P*D*P)*(P*cfc (p := IsSelfAdjoint) f (P*G*P)*P)-
      P*D*cfc (p := IsSelfAdjoint) f G*P
    Summable (fun i => ‖⟪b i,T (b i)⟫_ℂ‖) ∧
    (∑' i,‖⟪b i,T (b i)⟫_ℂ‖) ≤
      scalarReplacementTraceCoefficient t K (realCompactSchwartzTest f hc hd) L*
        (weylTerm Ω E*heatDeficit Ω E) := by
  obtain ⟨L,hL⟩ := realCompactSmooth_lipschitz f hc hd
  refine ⟨L,hL,fun u hu0 hu1 => ?_⟩
  have hLip : LipschitzWith L (realCompactSchwartzTest f hc hd) := realTest_complex_lipschitz hL
  have ht := lifted_scalarReplacement_absolute_trace_bound hn hK t R hR hscale hdim e he r hr
    u hu0 hu1 hs hp hf b (realCompactSchwartzTest f hc hd) hLip
  dsimp only [scalarReplacementTraceIntegrand] at ht ⊢
  have hP := domainFourierProjection_isSelfAdjoint hs
  have hG := liftedInterpolationMultiplier_isSelfAdjoint (((n+K:ℕ):ℝ)/2) t R e r u
  rw [realCompactSchwartzTest_cfc _ (hG.conjugate_self hP) f hc hd,
    realCompactSchwartzTest_cfc _ hG f hc hd] at ht
  exact ht

end HighDimPolya

end
end

/-! ## Integration along the scalar replacement path

Along the affine multiplier path, absolute domination allows termwise
integration of the trace series. The derivative of the relative spectral
trace is treated separately.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped InnerProductSpace ENNReal NNReal SchwartzMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 800000 in
lemma liftedInterpolationMultiplier_affine {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u : ℝ) :
    boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r u)=
      boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r 0)+
        u • boundedMultiplier (angularFrequencyMeasure d) (liftedReplacementSymbolTop E t R e r) := by
  let μ := angularFrequencyMeasure d
  let Q := liftedInterpolationSymbolTop E t R e r 0
  let D := liftedReplacementSymbolTop E t R e r
  have hq : liftedInterpolationSymbolTop E t R e r u=Q+u • D := by
    apply Lp.ext
    filter_upwards [liftedInterpolationSymbolTop_coeFn E t R e r u,
      liftedInterpolationSymbolTop_coeFn E t R e r 0,liftedReplacementSymbolTop_coeFn E t R e r,
      Lp.coeFn_add Q (u • D),Lp.coeFn_smul u D]
      with x hu h0 hD ha hs
    rw [hu,ha,Pi.add_apply,hs,Pi.smul_apply]
    change (liftedInterpolationSymbol E t R e r u x : ℂ)=
      liftedInterpolationSymbolTop E t R e r 0 x+u • liftedReplacementSymbolTop E t R e r x
    rw [h0,hD]
    simp only [liftedInterpolationSymbol,zero_mul,add_zero,Complex.real_smul]
    push_cast
    ring
  rw [hq,boundedMultiplier_add,boundedMultiplier_real_smul]

lemma continuous_liftedInterpolationMultiplier {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    Continuous (fun u : ℝ => boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop E t R e r u)) := by
  have heq : (fun u : ℝ => boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop E t R e r u))=
      fun u : ℝ => boundedMultiplier (angularFrequencyMeasure d)
        (liftedInterpolationSymbolTop E t R e r 0)+
        u • boundedMultiplier (angularFrequencyMeasure d) (liftedReplacementSymbolTop E t R e r) :=
    funext (liftedInterpolationMultiplier_affine E t R e r)
  rw [heq]
  exact continuous_const.add (continuous_id.smul continuous_const)

set_option maxHeartbeats 800000 in
lemma continuous_scalarReplacementTraceIntegrand (P D : H →L[ℂ] H)
    (hP : IsSelfAdjoint P) (G : ℝ → H →L[ℂ] H) (hG : Continuous G)
    (hGS : ∀ u,IsSelfAdjoint (G u)) (f : ℝ → ℂ) (hf : Continuous f) :
    Continuous (fun u => scalarReplacementTraceIntegrand P D (G u) f) := by
  have hfc : Continuous (fun z : ℂ => f z.re) := hf.comp Complex.continuous_re
  have hfree := Continuous.cfc_of_mem_nhdsSet (p := IsStarNormal)
    (s := Set.univ) (fun z : ℂ => f z.re) Filter.univ_mem hG
      (fun u => (hGS u).isStarNormal) hfc.continuousOn
  have hcomp := Continuous.cfc_of_mem_nhdsSet (p := IsStarNormal)
    (s := Set.univ) (fun z : ℂ => f z.re) Filter.univ_mem
      ((continuous_const.mul hG).mul continuous_const)
      (fun u => ((hGS u).conjugate_self hP).isStarNormal) hfc.continuousOn
  unfold scalarReplacementTraceIntegrand
  exact (continuous_const.mul ((continuous_const.mul hcomp).mul continuous_const)).sub
    ((continuous_const.mul hfree).mul continuous_const)

set_option maxHeartbeats 1200000 in
theorem lifted_scalarReplacement_integrated_trace {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K))))
    (f : 𝓢(ℝ,ℂ)) {L : ℝ≥0} (hLip : LipschitzWith L f) :
    let E : ℝ := ((n+K:ℕ):ℝ)/2
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
    let G (u : ℝ) := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
    let T (u : ℝ) := scalarReplacementTraceIntegrand P D (G u) f
    Summable (fun i => ‖⟪b i,(∫ u in (0:ℝ)..1,T u) (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,(∫ u in (0:ℝ)..1,T u) (b i)⟫_ℂ)=
      ∫ u in (0:ℝ)..1,∑' i,⟪b i,T u (b i)⟫_ℂ ∧
    (∑' i,‖⟪b i,(∫ u in (0:ℝ)..1,T u) (b i)⟫_ℂ‖) ≤
      scalarReplacementTraceCoefficient t K f L*(weylTerm Ω E*heatDeficit Ω E) := by
  dsimp only
  let E : ℝ := ((n+K:ℕ):ℝ)/2
  let P := domainFourierProjection hs
  let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
  let G (u : ℝ) := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
  let T (u : ℝ) := scalarReplacementTraceIntegrand P D (G u) f
  let A := scalarReplacementTraceCoefficient t K f L*(weylTerm Ω E*heatDeficit Ω E)
  have hT : Continuous T := continuous_scalarReplacementTraceIntegrand P D
    (domainFourierProjection_isSelfAdjoint hs) G (continuous_liftedInterpolationMultiplier E t R e r)
    (liftedInterpolationMultiplier_isSelfAdjoint E t R e r) f f.continuous
  have hbnd (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      Summable (fun i => ‖⟪b i,T u (b i)⟫_ℂ‖) ∧
        (∑' i,‖⟪b i,T u (b i)⟫_ℂ‖) ≤ A := by
    have huu : 0 ≤ u ∧ u ≤ 1 := by simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1),mem_Icc] using hu
    exact lifted_scalarReplacement_absolute_trace_bound hn hK t R hR hscale hdim e he r hr
      u huu.1 huu.2 hs hp hf b f hLip
  have habs := continuousOperatorTrace_intervalIntegral_absolute T hT b 0 1 A
    (fun u hu => (hbnd u hu).1) (fun u hu => (hbnd u hu).2)
  have htrace := continuousOperatorTrace_intervalIntegral T hT b 0 1 A
    (fun u hu => (hbnd u hu).1) (fun u hu => (hbnd u hu).2)
  refine ⟨habs.1,htrace.2,?_⟩
  change (∑' i,‖⟪b i,(∫ u in (0:ℝ)..1,T u) (b i)⟫_ℂ‖) ≤ A
  set_option backward.isDefEq.respectTransparency false in
    simpa only [sub_zero,abs_one,mul_one] using habs.2

end HighDimPolya

end
end

/-! ## Positive-factor spectral traces

The eigenvalue sums are proved from the Hilbert--Schmidt factor.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace NNReal
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

lemma compact_positive_product_eigenvalue (T : H →L[ℂ] G) (hc : IsCompactOperator T)
    (i : CompactEigenIndex (T.comp (adjoint T))) :
    i.1.re =
      ‖adjoint T (compactEigenbasis (T.comp (adjoint T)) (hc.comp_clm _)
        (isPositive_self_comp_adjoint T).isSelfAdjoint i)‖^2 := by
  let a := compactEigenbasis (T.comp (adjoint T)) (hc.comp_clm _)
    (isPositive_self_comp_adjoint T).isSelfAdjoint
  have h := congrArg (RCLike.re : ℂ → ℝ) (adjoint_inner_left T (adjoint T (a i)) (a i))
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h
  have he := compactEigenbasis_eigen (T.comp (adjoint T)) (hc.comp_clm _)
    (isPositive_self_comp_adjoint T).isSelfAdjoint i
  change T (adjoint T (a i)) = i.1 • a i at he
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K,
    a.orthonormal.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one] at h
  exact h.symm

lemma compact_positive_product_eigenvalues_summable {ι : Type*} (T : H →L[ℂ] G)
    (hc : IsCompactOperator T) (b : HilbertBasis ι ℂ H)
    (hT : hilbertSchmidtEnergy T b < ⊤) :
    Summable (fun i : CompactEigenIndex (T.comp (adjoint T)) => i.1.re) := by
  let a := compactEigenbasis (T.comp (adjoint T)) (hc.comp_clm _)
    (isPositive_self_comp_adjoint T).isSelfAdjoint
  have hTa : hilbertSchmidtEnergy (adjoint T) a < ⊤ := by
    rwa [hilbertSchmidtEnergy_adjoint T b a]
  simpa only [compact_positive_product_eigenvalue T hc] using
    hs_summable_columns (adjoint T) a hTa

lemma compact_positive_product_test_summable {ι : Type*} (T : H →L[ℂ] G)
    (hc : IsCompactOperator T) (b : HilbertBasis ι ℂ H)
    (hT : hilbertSchmidtEnergy T b < ⊤)
    {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (h0 : f 0 = 0) :
    Summable (fun i : CompactEigenIndex (T.comp (adjoint T)) => f i.1.re) := by
  apply ((compact_positive_product_eigenvalues_summable T hc b hT).mul_left
    (K:ℝ)).of_norm_bounded
  intro i
  have hp : 0 ≤ i.1.re := by rw [compact_positive_product_eigenvalue T hc]; positivity
  have hb := hf.dist_le_mul i.1.re 0
  simpa only [h0, dist_zero_right, Real.norm_of_nonneg hp] using hb

lemma compact_positive_product_energy_lt_top {ι κ : Type*} (T : H →L[ℂ] G)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (hT : hilbertSchmidtEnergy T b < ⊤) :
    hilbertSchmidtEnergy (T.comp (adjoint T)) c < ⊤ := by
  have hTa : hilbertSchmidtEnergy (adjoint T) c < ⊤ := by
    rwa [hilbertSchmidtEnergy_adjoint T b c]
  exact (hilbertSchmidtEnergy_comp_left T (adjoint T) c).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTa)

omit [CompleteSpace G] in
lemma hilbertSchmidtEnergy_sub_lt_top {ι : Type*} (A B : G →L[ℂ] G)
    (b : HilbertBasis ι ℂ G)
    (hA : hilbertSchmidtEnergy A b < ⊤) (hB : hilbertSchmidtEnergy B b < ⊤) :
    hilbertSchmidtEnergy (A-B) b < ⊤ := by
  have hn : hilbertSchmidtEnergy (-B) b = hilbertSchmidtEnergy B b := by
    simp only [hilbertSchmidtEnergy, neg_apply, norm_neg]
  rw [sub_eq_add_neg]
  exact (hilbertSchmidtEnergy_add_le A (-B) b).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (by rw [hn]; exact ENNReal.add_lt_top.mpr ⟨hA,hB⟩))

end HighDimPolya

end
end

/-! ## Lifted spectral traces and Taylor comparison

All summability and HS finiteness premises of the generic theorem are
proved from the two Fourier factors. The domain need not be bounded.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace NNReal ENNReal

local instance frequencyL2_taylorCfc (d : ℕ) :
    ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

lemma weightedFourierFactor_energy_lt_top {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (q : Ambient d → ℝ)
    (hqm : Measurable q) (hq : ∀ ξ, 0 ≤ q ξ)
    (hqi : Integrable q (angularFrequencyMeasure d))
    (w : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hw : (w : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (Real.sqrt (q ξ) : ℂ))
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d) w).comp
      (domainFourierIsometry hs).toContinuousLinearMap) b < ⊤ := by
  rw [weightedFourierFactor_eq_kernel hs q hqm hq hqi w hw]
  exact l2KernelEvaluation_hilbertSchmidtEnergy_lt_top _ _ _ b

lemma shiftedTrialFactor_energy_lt_top {d K : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (VectorDomainL2 Ω (K+1))) :
    hilbertSchmidtEnergy (shiftedTrialFactor Ω E t R hR e he hscale r) b < ⊤ :=
  l2KernelEvaluation_hilbertSchmidtEnergy_lt_top _ _ _ b

lemma shiftedTrialProjectionFactor_energy_lt_top {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    hilbertSchmidtEnergy (shiftedTrialProjectionFactor hs E t R e r) b < ⊤ :=
  weightedFourierFactor_energy_lt_top hs (liftedTrialSymbol E t R e r)
    (measurable_liftedTrialSymbol E t R e r)
    (fun ξ => (liftedTrialSymbol_pos E t R e r ξ).le)
    (integrable_liftedTrialSymbol E t R hscale e he r) _
    (shiftedTrialSqrtLp_coeFn E t R e r) b

lemma shiftedTrialScalar_test_summable {d K : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {M : ℝ≥0} (hf : LipschitzWith M f) (h0 : f 0 = 0) :
    Summable (fun i : CompactEigenIndex
      (shiftedTrialScalarCompression Ω E t R hR e he hscale r) => f i.1.re) := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (VectorDomainL2 Ω (K+1))
  let : Countable ι := hilbertBasis_countable_of_separable b
  exact compact_positive_product_test_summable (shiftedTrialFactor Ω E t R hR e he hscale r)
    (shiftedTrialFactor_compact Ω E t R hR e he hscale r) b
    (shiftedTrialFactor_energy_lt_top Ω E t R hR e he hscale r b) hf h0

lemma shiftedTrialProjection_test_summable {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {M : ℝ≥0} (hf : LipschitzWith M f) (h0 : f 0 = 0) :
    Summable (fun i : CompactEigenIndex
      (shiftedTrialProjectionCompression hs E t R e r) => f i.1.re) := by
  rw [shiftedTrialProjectionCompression_eq_product]
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable ι := hilbertBasis_countable_of_separable b
  exact compact_positive_product_test_summable (shiftedTrialProjectionFactor hs E t R e r)
    (shiftedTrialProjectionFactor_compact hs E t R e he hscale r) b
    (shiftedTrialProjectionFactor_energy_lt_top hs E t R e he hscale r b) hf h0

lemma shiftedTrialDifference_energy_lt_top {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (shiftedTrialDifference hs E t R hR e r) c < ⊤ := by
  rw [shiftedTrialDifference_eq hs E t R hR e he hscale r]
  apply hilbertSchmidtEnergy_sub_lt_top
  · let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
    obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (VectorDomainL2 Ω (K+1))
    let : Countable ι := hilbertBasis_countable_of_separable b
    exact compact_positive_product_energy_lt_top _ b c
      (shiftedTrialFactor_energy_lt_top Ω E t R hR e he hscale r b)
  · change hilbertSchmidtEnergy (shiftedTrialProjectionCompression hs E t R e r) c < ⊤
    rw [shiftedTrialProjectionCompression_eq_product]
    let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
    obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
    let : Countable ι := hilbertBasis_countable_of_separable b
    exact compact_positive_product_energy_lt_top _ b c
      (shiftedTrialProjectionFactor_energy_lt_top hs E t R e he hscale r b)

set_option maxHeartbeats 800000 in
/-- The manuscript's actual A+D versus A spectral trace Taylor estimate.
Neither trace summability nor a perturbation estimate is assumed. -/
theorem shiftedTrial_spectral_trace_taylor {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    {f f' : ℝ → ℝ} {M L : ℝ≥0}
    (hf : LipschitzWith M f) (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hl : LipschitzWith L f') :
    let A := shiftedTrialScalarCompression Ω E t R hR e he hscale r
    let B := shiftedTrialProjectionCompression hs E t R e r
    let b := compactEigenbasis B (shiftedTrialProjectionCompression_compact hs E t R e he hscale r)
      (shiftedTrialProjectionCompression_positive hs E t R e r).isSelfAdjoint
    Summable (fun j : CompactEigenIndex B => Complex.re ⟪b j,
      (cfc (p := IsSelfAdjoint) f' B).comp (shiftedTrialDifference hs E t R hR e r) (b j)⟫_ℂ) ∧
    |(∑' i : CompactEigenIndex A, f i.1.re) - (∑' j : CompactEigenIndex B, f j.1.re) -
      (∑' j : CompactEigenIndex B, Complex.re ⟪b j,
        (cfc (p := IsSelfAdjoint) f' B).comp (shiftedTrialDifference hs E t R hR e r) (b j)⟫_ℂ)| ≤
      (L:ℝ)/2 * (hilbertSchmidtEnergy (shiftedTrialDifference hs E t R hR e r) b).toReal := by
  let A := shiftedTrialScalarCompression Ω E t R hR e he hscale r
  let B := shiftedTrialProjectionCompression hs E t R e r
  have hcA := shiftedTrialScalarCompression_compact Ω E t R hR e he hscale r
  have hA := (shiftedTrialScalarCompression_positive Ω E t R hR e he hscale r).isSelfAdjoint
  have hcB := shiftedTrialProjectionCompression_compact hs E t R e he hscale r
  have hB := (shiftedTrialProjectionCompression_positive hs E t R e r).isSelfAdjoint
  let b := compactEigenbasis B hcB hB
  have hD : shiftedTrialDifference hs E t R hR e r = A-B :=
    shiftedTrialDifference_eq hs E t R hR e he hscale r
  have hAB : hilbertSchmidtEnergy (A-B) b < ⊤ := by
    rw [← hD]
    exact shiftedTrialDifference_energy_lt_top hs E t R hR e he hscale r b
  have ht := compact_cfc_spectral_trace_taylor A B hcA hA hcB hB hd hl
    (shiftedTrialScalar_test_summable Ω E t R hR e he hscale r hf h0)
    (shiftedTrialProjection_test_summable hs E t R e he hscale r hf h0) hAB
  set_option backward.isDefEq.respectTransparency false in
    simpa only [← hD, A, B, hcB, hB] using ht

set_option maxHeartbeats 800000 in
/-- Spectral trace error bounded by the explicit fourth moment.
The extended-real bound remains meaningful even before the moment's
uniform high-dimensional estimate has been proved. -/
theorem shiftedTrial_spectral_trace_taylor_fourth_moment {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R ^ 2 * profileRatio t) (r : Ambient d)
    {f f' : ℝ → ℝ} {M L : ℝ≥0}
    (hf : LipschitzWith M f) (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hl : LipschitzWith L f') :
    let A := shiftedTrialScalarCompression Ω E t R hR e he hscale r
    let B := shiftedTrialProjectionCompression hs E t R e r
    let b := compactEigenbasis B (shiftedTrialProjectionCompression_compact hs E t R e he hscale r)
      (shiftedTrialProjectionCompression_positive hs E t R e r).isSelfAdjoint
    ENNReal.ofReal |(∑' i : CompactEigenIndex A, f i.1.re) - (∑' j : CompactEigenIndex B, f j.1.re) -
      (∑' j : CompactEigenIndex B, Complex.re ⟪b j,
        (cfc (p := IsSelfAdjoint) f' B).comp (shiftedTrialDifference hs E t R hR e r) (b j)⟫_ℂ)| ≤
      ENNReal.ofReal ((L:ℝ)/2) * (∫⁻ ξ, ∫⁻ η, ENNReal.ofReal
        (liftedTrialSymbol E t R e r ξ * liftedTrialSymbol E t R e r η *
          ‖ξ-η‖^4 / (4*R^4) * ‖domainFourierIndicator Ω (ξ-η)‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d) := by
  let B := shiftedTrialProjectionCompression hs E t R e r
  let b := compactEigenbasis B (shiftedTrialProjectionCompression_compact hs E t R e he hscale r)
    (shiftedTrialProjectionCompression_positive hs E t R e r).isSelfAdjoint
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : Countable (CompactEigenIndex B) := hilbertBasis_countable_of_separable b
  have hD := shiftedTrialDifference_energy_lt_top hs E t R hR e he hscale r b
  have ht := ENNReal.ofReal_le_ofReal
    (shiftedTrial_spectral_trace_taylor hs E t R hR e he hscale r hf h0 hd hl).2
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (L:ℝ)/2), ENNReal.ofReal_toReal hD.ne] at ht
  exact ht.trans (mul_le_mul_right
    (shiftedTrialDifference_energy_le_fourth_moment hs E t R hR e he r b) _)

end HighDimPolya

end
end

/-! ## Lipschitz tests of the shifted symbol in L² and L∞ -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped NNReal ENNReal

lemma bounded_integrable_nonneg_memLp_two {d : ℕ} (q : Ambient d → ℝ)
    (hqm : Measurable q) (hq : ∀ ξ,0 ≤ q ξ)
    (hi : Integrable q (angularFrequencyMeasure d)) (M : ℝ)
    (_hM : 0 ≤ M) (hbound : ∀ ξ,q ξ ≤ M) :
    MemLp q 2 (angularFrequencyMeasure d) := by
  apply (memLp_two_iff_integrable_sq hqm.aestronglyMeasurable).2
  apply (hi.const_mul M).mono' (hqm.pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [mul_nonneg (hq ξ) (sub_nonneg.mpr (hbound ξ))]

lemma shiftedTest_norm_le {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (h0 : f 0 = 0) (x : ℝ) :
    ‖(f x : ℂ)‖ ≤ (L:ℝ) * ‖x‖ := by
  have h := hf.norm_sub_le x 0
  simpa only [h0, sub_zero, Complex.norm_real] using h

lemma shiftedTest_memLp_two {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (he : Function.Injective e) (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (h0 : f 0 = 0) :
    MemLp (fun ξ => (f (liftedTrialSymbol E t R e r ξ) : ℂ)) 2
      (angularFrequencyMeasure d) := by
  have hq := bounded_integrable_nonneg_memLp_two (liftedTrialSymbol E t R e r)
    (measurable_liftedTrialSymbol E t R e r) (fun ξ => (liftedTrialSymbol_pos E t R e r ξ).le)
    (integrable_liftedTrialSymbol E t R hscale e he r)
    (profile (t+2*|E|) + profile t + |E|)
    (add_nonneg (add_nonneg (profile_pos _).le (profile_pos _).le) (abs_nonneg _))
    (liftedTrialSymbol_bound E t R e r)
  exact hq.of_le_mul
    (Complex.continuous_ofReal.measurable.comp
      (hf.continuous.measurable.comp (measurable_liftedTrialSymbol E t R e r))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => shiftedTest_norm_le hf h0 _)

lemma shiftedTest_memLp_top {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (h0 : f 0 = 0) :
    MemLp (fun ξ => (f (liftedTrialSymbol E t R e r ξ) : ℂ)) ⊤
      (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp
      (hf.continuous.measurable.comp (measurable_liftedTrialSymbol E t R e r))).aestronglyMeasurable
    ((L:ℝ) * (profile (t+2*|E|) + profile t + |E|))
  apply Filter.Eventually.of_forall
  intro ξ
  refine (shiftedTest_norm_le hf h0 _).trans ?_
  rw [Real.norm_of_nonneg (liftedTrialSymbol_pos E t R e r ξ).le]
  exact mul_le_mul_of_nonneg_left (liftedTrialSymbol_bound E t R e r ξ) L.coe_nonneg

def shiftedTestLpTwo {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (he : Function.Injective e) (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (h0 : f 0 = 0) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  (shiftedTest_memLp_two E t R e he hscale r hf h0).toLp _

def shiftedTestLpTop {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (h0 : f 0 = 0) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (shiftedTest_memLp_top E t R e r hf h0).toLp _

lemma shiftedTestLpTwo_coeFn {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (he : Function.Injective e) (hscale : 2 ≤ R^2 * profileRatio t) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (h0 : f 0 = 0) :
    (shiftedTestLpTwo E t R e he hscale r hf h0 : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (f (liftedTrialSymbol E t R e r ξ) : ℂ) :=
  MemLp.coeFn_toLp _

lemma shiftedTestLpTop_coeFn {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (h0 : f 0 = 0) :
    (shiftedTestLpTop E t R e r hf h0 : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (f (liftedTrialSymbol E t R e r ξ) : ℂ) :=
  MemLp.coeFn_toLp _

end HighDimPolya

end
end

/-! ## The scalar interpolation spectral trace derivative

Compactness and Hilbert--Schmidt finiteness follow from the literal
Fourier factors on every measurable finite-volume domain. The path is
the manuscript's q₁+u(q_B-q₁), not a substitute family.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal NNReal Topology ComplexConjugate

local instance interpolationTraceRealCfc (d : ℕ) :
    ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

lemma integrable_shiftedScalarProfile {d : ℕ} (E t : ℝ) (r : Ambient d) :
    Integrable (fun x : Ambient d => profile (t-(‖x+r‖^2-E)))
      (angularFrequencyMeasure d) := by
  have hg := (integrable_angular_gaussian (d := d) (by norm_num : (0:ℝ) < 4)).comp_add_right r
  apply (hg.const_mul (Real.exp (4*(t+E))/4)).mono'
    (continuous_profile.comp (by fun_prop)).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  simp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (profile_pos _).le]
  apply (profile_le_exp_quarter _).trans_eq
  rw [show 4*(t-(‖x+r‖^2-E))=4*(t+E)+(-4*‖x+r‖^2) by ring,Real.exp_add]
  ring

lemma shiftedScalarProfile_memLp_two {d : ℕ} (E t : ℝ) (r : Ambient d) :
    MemLp (fun x : Ambient d => (profile (t-(‖x+r‖^2-E)) : ℂ)) 2
      (angularFrequencyMeasure d) := by
  have hq := bounded_integrable_nonneg_memLp_two
    (fun x : Ambient d => profile (t-(‖x+r‖^2-E)))
    (continuous_profile.comp (by fun_prop)).measurable
    (fun _ => (profile_pos _).le) (integrable_shiftedScalarProfile E t r)
    (profile (t+E)) (profile_pos _).le
    (fun x => strictMono_profile.monotone (by nlinarith only [sq_nonneg ‖x+r‖]))
  apply hq.of_le_mul
    (Complex.continuous_ofReal.comp (continuous_profile.comp (by fun_prop))).aestronglyMeasurable
    (c := 1)
  exact Eventually.of_forall fun x => by
    simp only [Function.comp_apply,Complex.norm_real,one_mul,le_refl]

lemma boundedL2_projection_energy_lt_top {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (q : Lp ℂ 2 (angularFrequencyMeasure d)) (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : (q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] Q)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d) Q)*
      domainFourierProjection hs) b < ⊤ := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ,a,_⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable κ := hilbertBasis_countable_of_separable a
  change hilbertSchmidtEnergy ((boundedMultiplier _ Q).comp (domainFourierProjection hs)) b < ⊤
  rw [← weightedFourierProjection_eq_bounded hs q Q hQ,
    weightedFourierProjection_energy hs q a b]
  exact ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) Set.univ)
    ENNReal.ofReal_lt_top

lemma liftedReplacementMultiplier_isSelfAdjoint {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    IsSelfAdjoint (boundedMultiplier (angularFrequencyMeasure d)
      (liftedReplacementSymbolTop E t R e r)) := by
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [liftedReplacementSymbolTop_coeFn E t R e r] with x hx
  change conj (liftedReplacementSymbolTop E t R e r x)=_
  rw [hx]
  exact Complex.conj_ofReal _

lemma actualInterpolation_compression_affine {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) (u : ℝ) :
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure d) (liftedReplacementSymbolTop E t R e r)
    let G (v : ℝ) := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r v)
    P*G u*P=P*G 0*P+u • (P*D*P) := by
  dsimp only
  let P := domainFourierProjection hs
  let D := boundedMultiplier (angularFrequencyMeasure d) (liftedReplacementSymbolTop E t R e r)
  let G (v : ℝ) := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r v)
  change P*G u*P=P*G 0*P+u • (P*D*P)
  rw [show G u=G 0+u • D from liftedInterpolationMultiplier_affine E t R e r u]
  change (P.comp (G 0+u • D)).comp P=(P.comp (G 0)).comp P+u • (P.comp D).comp P
  rw [comp_add,add_comp,comp_smul,smul_comp]

set_option maxHeartbeats 1000000 in
theorem actualInterpolation_initial_and_direction_HS {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2*profileRatio t) (r : Ambient d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let P := domainFourierProjection hs
    let G₀ := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r 0)
    let D := boundedMultiplier (angularFrequencyMeasure d) (liftedReplacementSymbolTop E t R e r)
    hilbertSchmidtEnergy (P*G₀*P) b < ⊤ ∧ hilbertSchmidtEnergy (P*D*P) b < ⊤ := by
  dsimp only
  let μ := angularFrequencyMeasure d
  let P := domainFourierProjection hs
  let G₀ := boundedMultiplier μ (liftedInterpolationSymbolTop E t R e r 0)
  let D := boundedMultiplier μ (liftedReplacementSymbolTop E t R e r)
  let q₀ : Lp ℂ 2 μ := (shiftedScalarProfile_memLp_two E t r).toLp _
  have hq₀ : (q₀ : Ambient d → ℂ)=ᵐ[μ] fun x => (profile (t-(‖x+r‖^2-E)) : ℂ) :=
    MemLp.coeFn_toLp _
  have hQ₀ : (q₀ : Ambient d → ℂ)=ᵐ[μ] liftedInterpolationSymbolTop E t R e r 0 := by
    filter_upwards [hq₀,liftedInterpolationSymbolTop_coeFn E t R e r 0] with x h0 hQ
    rw [h0,hQ]
    simp only [liftedInterpolationSymbol,zero_mul,add_zero]
  have hG₀ : hilbertSchmidtEnergy (G₀*P) b < ⊤ :=
    boundedL2_projection_energy_lt_top hs q₀ _ hQ₀ b
  let qB := shiftedTestLpTwo E t R e he hscale r LipschitzWith.id rfl
  have hdiff : ((qB-q₀ : Lp ℂ 2 μ) : Ambient d → ℂ)=ᵐ[μ] liftedReplacementSymbolTop E t R e r := by
    filter_upwards [Lp.coeFn_sub qB q₀,
      shiftedTestLpTwo_coeFn E t R e he hscale r LipschitzWith.id rfl,
      hq₀,liftedReplacementSymbolTop_coeFn E t R e r] with x hsub hB h0 hD
    rw [hsub,Pi.sub_apply,hB,h0,hD]
    simp only [liftedReplacementSymbol,Complex.ofReal_sub,id_eq]
  have hDP : hilbertSchmidtEnergy (D*P) b < ⊤ :=
    boundedL2_projection_energy_lt_top hs (qB-q₀) _ hdiff b
  constructor
  · rw [mul_assoc]
    exact (hilbertSchmidtEnergy_comp_left P (G₀*P) b).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG₀)
  · rw [mul_assoc]
    exact (hilbertSchmidtEnergy_comp_left P (D*P) b).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDP)

set_option maxHeartbeats 1000000 in
theorem actualInterpolation_spectral_trace_hasDerivAt {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2*profileRatio t) (r : Ambient d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {f f' : ℝ → ℝ} {L : ℝ≥0} (hd : ∀ x,HasDerivAt f (f' x) x)
    (hLip : LipschitzWith L f') {s : ℝ} (hs0 : 0 < s)
    (hzero : ∀ x,|x| < s → f x=0) (hzero' : ∀ x,|x| < s → f' x=0) (u : ℝ) :
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure d) (liftedReplacementSymbolTop E t R e r)
    let G (v : ℝ) := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r v)
    HasDerivAt (fun v : ℝ => ∑' i : CompactEigenIndex (P*G v*P),f i.1.re)
      (∑' j,Complex.re ⟪b j,((cfc (p := IsSelfAdjoint) f' (P*G u*P))*(P*D*P)) (b j)⟫_ℂ) u := by
  dsimp only
  let P := domainFourierProjection hs
  let D := boundedMultiplier (angularFrequencyMeasure d) (liftedReplacementSymbolTop E t R e r)
  let G (v : ℝ) := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r v)
  have hfin := actualInterpolation_initial_and_direction_HS hs E t R e he hscale r b
  have hP := domainFourierProjection_isSelfAdjoint hs
  have hD := liftedReplacementMultiplier_isSelfAdjoint E t R e r
  have hG := liftedInterpolationMultiplier_isSelfAdjoint E t R e r 0
  have hpath (v : ℝ) : P*G v*P=P*G 0*P+v • (P*D*P) := by
    exact actualInterpolation_compression_affine hs E t R e r v
  have ht := compact_affine_spectral_trace_hasDerivAt (P*G 0*P) (P*D*P)
    (isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b hfin.1)
    (hG.conjugate_self hP) (hD.conjugate_self hP) b hfin.2 hd hLip hs0 hzero hzero' u
  have heq : (fun v : ℝ => ∑' i : CompactEigenIndex (P*G v*P),f i.1.re)=
      fun v : ℝ => ∑' i : CompactEigenIndex (P*G 0*P+v • (P*D*P)),f i.1.re := by
    funext v
    rw [hpath v]
  rw [heq,hpath u]
  exact ht

theorem actualInterpolation_compression_compact {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2*profileRatio t) (r : Ambient d) (u : ℝ) :
    IsCompactOperator (domainFourierProjection hs*
      boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r u)*
        domainFourierProjection hs) := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable ι := hilbertBasis_countable_of_separable b
  have hfin := actualInterpolation_initial_and_direction_HS hs E t R e he hscale r b
  rw [actualInterpolation_compression_affine hs E t R e r u]
  exact (isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b hfin.1).add
    ((isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b hfin.2).smul u)

set_option maxHeartbeats 1000000 in
/-- The derivative in the precise source order, with compression
support and the derivative's vanishing proved rather than assumed. -/
theorem actualInterpolation_spectral_trace_hasDerivAt_source {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2*profileRatio t) (r : Ambient d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {f f' : ℝ → ℝ} {L : ℝ≥0} (hd : ∀ x,HasDerivAt f (f' x) x)
    (hLip : LipschitzWith L f') {s : ℝ} (hs0 : 0 < s)
    (hzero : ∀ x,|x| < s → f x=0) (u : ℝ) :
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure d) (liftedReplacementSymbolTop E t R e r)
    let G (v : ℝ) := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r v)
    HasDerivAt (fun v : ℝ => ∑' i : CompactEigenIndex (P*G v*P),f i.1.re)
      (∑' j,Complex.re ⟪b j,((P*D*P)*(P*cfc (p := IsSelfAdjoint) f' (P*G u*P)*P)) (b j)⟫_ℂ) u := by
  dsimp only
  let P := domainFourierProjection hs
  let D := boundedMultiplier (angularFrequencyMeasure d) (liftedReplacementSymbolTop E t R e r)
  let G (v : ℝ) := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r v)
  let K := cfc (p := IsSelfAdjoint) f' (P*G u*P)
  have hP := domainFourierProjection_isSelfAdjoint hs
  have hPP : P*P=P := domainFourierProjection_idempotent hs
  have hK : IsSelfAdjoint K := cfc_predicate f' (P*G u*P)
  have hD := (liftedReplacementMultiplier_isSelfAdjoint E t R e r).conjugate_self hP
  have hzero' := cutoff_derivative_zero hd hzero
  have hPA : P*(P*G u*P)=P*G u*P := by
    have hPa : P*(P*G u)=P*G u := by rw [← mul_assoc,hPP]
    rw [← mul_assoc,hPa]
  have hsupp := compact_cfc_projection_support (P*G u*P) P
    (actualInterpolation_compression_compact hs E t R e he hscale r u)
    ((liftedInterpolationMultiplier_isSelfAdjoint E t R e r u).conjugate_self hP) hP
    hPA hLip.continuous (hzero' 0 (by simpa using hs0))
  have hPKP : P*K*P=K := by
    set_option backward.isDefEq.respectTransparency false in
      exact (congrArg (fun X => X*P) hsupp.1).trans hsupp.2
  have htrace : (∑' j,Complex.re ⟪b j,((P*D*P)*(P*K*P)) (b j)⟫_ℂ)=
      ∑' j,Complex.re ⟪b j,(K*(P*D*P)) (b j)⟫_ℂ := by
    rw [hPKP]
    exact tsum_congr (fun j => selfAdjoint_pair_real_diagonal_swap _ _ hD hK (b j))
  rw [htrace]
  exact actualInterpolation_spectral_trace_hasDerivAt hs E t R e he hscale r b hd hLip hs0
    hzero hzero' u

end HighDimPolya

end
end

/-! ## The free integral and relative spectral trace derivative

An integrable derivative majorant is proved from the two symbols.
No interchange, trace differentiation, or replacement estimate is a premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProductSpace NNReal ENNReal Topology ContDiff

local instance freeInterpolationRealCfc (d : ℕ) :
    ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

lemma integrable_liftedReplacementSymbol {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2*profileRatio t) (r : Ambient d) :
    Integrable (liftedReplacementSymbol E t R e r) (angularFrequencyMeasure d) :=
  (integrable_liftedTrialSymbol E t R hscale e he r).sub (integrable_shiftedScalarProfile E t r)

lemma integrable_liftedInterpolationSymbol {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2*profileRatio t) (r : Ambient d) (u : ℝ) :
    Integrable (liftedInterpolationSymbol E t R e r u) (angularFrequencyMeasure d) :=
  (integrable_shiftedScalarProfile E t r).add
    ((integrable_liftedReplacementSymbol E t R e he hscale r).const_mul u)

lemma integrable_liftedInterpolation_test {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2*profileRatio t) (r : Ambient d) (u : ℝ)
    {f : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzWith M f) (h0 : f 0=0) :
    Integrable (fun x => f (liftedInterpolationSymbol E t R e r u x))
      (angularFrequencyMeasure d) := by
  apply ((integrable_liftedInterpolationSymbol E t R e he hscale r u).norm.const_mul
    (M:ℝ)).mono'
      (hLip.continuous.comp (continuous_liftedInterpolationSymbol E t R e r u)).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    simpa only [h0,sub_zero,Function.comp_apply] using
      hLip.norm_sub_le (liftedInterpolationSymbol E t R e r u x) 0

lemma hasDerivAt_liftedInterpolation_parameter {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r x : Ambient d) (u : ℝ) :
    HasDerivAt (fun v : ℝ => liftedInterpolationSymbol E t R e r v x)
      (liftedReplacementSymbol E t R e r x) u := by
  set_option backward.isDefEq.respectTransparency false in
    simpa only [liftedInterpolationSymbol,one_mul,id_eq] using
      (((hasDerivAt_id u).mul_const (liftedReplacementSymbol E t R e r x)).const_add
        (profile (t-(‖x+r‖^2-E))))

set_option maxHeartbeats 1000000 in
theorem actualInterpolation_free_integral_hasDerivAt {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2*profileRatio t) (r : Ambient d)
    {f f' : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzWith M f) (h0 : f 0=0)
    (hd : ∀ x,HasDerivAt f (f' x) x) (hc' : Continuous f') (u : ℝ) :
    Integrable (fun x => f' (liftedInterpolationSymbol E t R e r u x)*
      liftedReplacementSymbol E t R e r x) (angularFrequencyMeasure d) ∧
    HasDerivAt (fun v : ℝ => ∫ x,f (liftedInterpolationSymbol E t R e r v x)
      ∂angularFrequencyMeasure d)
      (∫ x,f' (liftedInterpolationSymbol E t R e r u x)*
        liftedReplacementSymbol E t R e r x ∂angularFrequencyMeasure d) u := by
  let Q (v : ℝ) := liftedInterpolationSymbol E t R e r v
  let D := liftedReplacementSymbol E t R e r
  let F (v : ℝ) (x : Ambient d) := f (Q v x)
  let F' (v : ℝ) (x : Ambient d) := f' (Q v x)*D x
  have hiD : Integrable D (angularFrequencyMeasure d) :=
    integrable_liftedReplacementSymbol E t R e he hscale r
  have hmeas (v : ℝ) : AEStronglyMeasurable (F v) (angularFrequencyMeasure d) :=
    (hLip.continuous.comp (continuous_liftedInterpolationSymbol E t R e r v)).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F' u) (angularFrequencyMeasure d) :=
    ((hc'.comp (continuous_liftedInterpolationSymbol E t R e r u)).mul
      (continuous_liftedReplacementSymbol E t R e r)).aestronglyMeasurable
  have hb (x : Ambient d) (v : ℝ) : ‖F' v x‖ ≤ (M:ℝ)*‖D x‖ := by
    dsimp only [F']
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hd (Q v x)).le_of_lipschitz hLip) (norm_nonneg _)
  have hder (x : Ambient d) (v : ℝ) : HasDerivAt (fun w => F w x) (F' v x) v :=
    (hd (Q v x)).comp v (hasDerivAt_liftedInterpolation_parameter E t R e r x v)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (bound := fun x => (M:ℝ)*‖D x‖) (by simp)
    (Eventually.of_forall hmeas) (integrable_liftedInterpolation_test E t R e he hscale r u hLip h0)
    hmeas' (Eventually.of_forall fun x v _ => hb x v)
    (hiD.norm.const_mul (M:ℝ)) (Eventually.of_forall fun x v _ => hder x v)

set_option maxHeartbeats 1000000 in
/-- The relative spectral trace, with the exact free integral.
The identification of its derivative with the full trace series is
proved separately; it is not assumed here. -/
theorem actualInterpolation_relative_spectral_trace_hasDerivAt {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2*profileRatio t) (r : Ambient d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {f f' : ℝ → ℝ} {M L : ℝ≥0} (hLip : LipschitzWith M f)
    (hd : ∀ x,HasDerivAt f (f' x) x) (hLip' : LipschitzWith L f')
    {s : ℝ} (hs0 : 0 < s) (hzero : ∀ x,|x| < s → f x=0) (u : ℝ) :
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure d) (liftedReplacementSymbolTop E t R e r)
    let G (v : ℝ) := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r v)
    HasDerivAt (fun v : ℝ => (∑' i : CompactEigenIndex (P*G v*P),f i.1.re)-
      realVolume Ω*(∫ x,f (liftedInterpolationSymbol E t R e r v x) ∂angularFrequencyMeasure d))
      ((∑' j,Complex.re ⟪b j,((P*D*P)*(P*cfc (p := IsSelfAdjoint) f' (P*G u*P)*P)) (b j)⟫_ℂ)-
        realVolume Ω*(∫ x,f' (liftedInterpolationSymbol E t R e r u x)*
          liftedReplacementSymbol E t R e r x ∂angularFrequencyMeasure d)) u := by
  dsimp only
  have h0 : f 0=0 := hzero 0 (by simpa using hs0)
  have hspec := actualInterpolation_spectral_trace_hasDerivAt_source hs E t R e he hscale r
    b hd hLip' hs0 hzero u
  have hfree := (actualInterpolation_free_integral_hasDerivAt E t R e he hscale r
    hLip h0 hd hLip'.continuous u).2
  exact hspec.sub (hfree.const_mul (realVolume Ω))

theorem realSmooth_compactDerivative_lipschitz (f : ℝ → ℝ)
    (hc : HasCompactSupport (deriv f)) (hd : ContDiff ℝ ∞ f) :
    ∃ M : ℝ≥0,LipschitzWith M f := by
  have hder : Continuous (deriv f) := hd.continuous_deriv (by simp)
  obtain ⟨x,hx⟩ := hder.norm.exists_forall_ge_of_hasCompactSupport hc.norm
  refine ⟨‖deriv f x‖₊,lipschitzWith_of_nnNorm_deriv_le (hd.differentiable (by simp)) ?_⟩
  intro y
  exact_mod_cast hx y

set_option maxHeartbeats 1000000 in
/-- Every supplied smooth source test with compactly supported derivative
and vanishing near zero has the relative trace derivative. The
two Lipschitz constants are chosen once, before all interpolation values. -/
theorem actualInterpolation_relative_sourceTest {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2*profileRatio t) (r : Ambient d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (f : ℝ → ℝ) (hc : HasCompactSupport (deriv f)) (hd : ContDiff ℝ ∞ f)
    {s : ℝ} (hs0 : 0 < s) (hzero : ∀ x,|x| < s → f x=0) :
    ∃ M L : ℝ≥0,LipschitzWith M f ∧ LipschitzWith L (deriv f) ∧ ∀ u : ℝ,
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure d) (liftedReplacementSymbolTop E t R e r)
    let G (v : ℝ) := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r v)
    HasDerivAt (fun v : ℝ => (∑' i : CompactEigenIndex (P*G v*P),f i.1.re)-
      realVolume Ω*(∫ x,f (liftedInterpolationSymbol E t R e r v x) ∂angularFrequencyMeasure d))
      ((∑' j,Complex.re ⟪b j,((P*D*P)*(P*cfc (p := IsSelfAdjoint) (deriv f) (P*G u*P)*P)) (b j)⟫_ℂ)-
        realVolume Ω*(∫ x,deriv f (liftedInterpolationSymbol E t R e r u x)*
          liftedReplacementSymbol E t R e r x ∂angularFrequencyMeasure d)) u := by
  obtain ⟨M,hM⟩ := realSmooth_compactDerivative_lipschitz f hc hd
  obtain ⟨L,hL⟩ := realCompactSmooth_lipschitz (deriv f) hc
    (contDiff_infty_iff_deriv.mp hd).2
  refine ⟨M,L,hM,hL,fun u => ?_⟩
  exact actualInterpolation_relative_spectral_trace_hasDerivAt hs E t R e he hscale r b hM
    (fun x => ((hd.differentiable (by simp)) x).hasDerivAt) hL hs0 hzero u

end HighDimPolya

end
end

/-! ## The full-frequency trace of the signed multiplier

The square-root Fourier kernel and isometric extension prove the positive
trace identity. Positive and negative parts then give absolute convergence
and the signed identity. No trace formula is a hypothesis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal NNReal

local instance actualMultiplierTraceRealCfc (d : ℕ) :
    ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

set_option maxHeartbeats 1000000 in
theorem positive_fullFrequency_multiplier_trace {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (a : Ambient d → ℝ) (hc : Continuous a) (ha : ∀ x,0 ≤ a x)
    (hi : Integrable a (angularFrequencyMeasure d))
    (A : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hA : (A : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] fun x => (a x:ℂ))
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let P := domainFourierProjection hs
    Summable (fun i => ‖⟪b i,(P*boundedMultiplier (angularFrequencyMeasure d) A*P) (b i)⟫_ℂ‖) ∧
    (∑' i,Complex.re ⟪b i,(P*boundedMultiplier (angularFrequencyMeasure d) A*P) (b i)⟫_ℂ)=
      realVolume Ω*(∫ x,a x ∂angularFrequencyMeasure d) := by
  dsimp only
  let U := (domainFourierIsometry hs).toContinuousLinearMap
  let T := positiveMultiplierFactor Ω a hc ha hi
  let F := T.comp (adjoint U)
  let P := domainFourierProjection hs
  let M := boundedMultiplier (angularFrequencyMeasure d) A
  have heq : (adjoint F).comp F=P*M*P := by
    change (adjoint (T.comp (adjoint U))).comp (T.comp (adjoint U))=
      ((U.comp (adjoint U)).comp M).comp (U.comp (adjoint U))
    rw [adjoint_comp,adjoint_adjoint]
    have hT : (adjoint T).comp T=(adjoint U).comp (M.comp U) :=
      positiveMultiplierCompression_eq_domainMultiplierCompression hs a hc ha hi A hA
    calc
      (U.comp (adjoint T)).comp (T.comp (adjoint U))=
        U.comp (((adjoint T).comp T).comp (adjoint U)) := by simp only [comp_assoc]
      _ = _ := by rw [hT]; simp only [comp_assoc]
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ,c,_⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable κ := hilbertBasis_countable_of_separable c
  have henergy : hilbertSchmidtEnergy F b=
      volume Ω*ENNReal.ofReal (∫ x,a x ∂angularFrequencyMeasure d) := by
    rw [hilbertSchmidtEnergy_comp_isometry_adjoint T (domainFourierIsometry hs) c b]
    have ht : hilbertSchmidtEnergy T c=positiveDiagonalTrace
        (positiveMultiplierCompression Ω a hc ha hi) c := by
      unfold hilbertSchmidtEnergy positiveDiagonalTrace
      apply tsum_congr
      intro j
      rw [positiveMultiplierCompression,comp_apply,adjoint_inner_left]
      change ENNReal.ofReal (‖T (c j)‖^2)=ENNReal.ofReal (RCLike.re ⟪T (c j),T (c j)⟫_ℂ)
      rw [inner_self_eq_norm_sq]
    rw [ht,positiveMultiplierCompression_trace]
  have hfinite : hilbertSchmidtEnergy F b < ⊤ := by
    rw [henergy]
    exact ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) Set.univ)
      ENNReal.ofReal_lt_top
  have hdiag (i : ι) : ⟪b i,(P*M*P) (b i)⟫_ℂ=(‖F (b i)‖^2:ℝ) := by
    rw [← heq,comp_apply,adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  change Summable (fun i => ‖⟪b i,(P*M*P) (b i)⟫_ℂ‖) ∧
    (∑' i,Complex.re ⟪b i,(P*M*P) (b i)⟫_ℂ)=realVolume Ω*(∫ x,a x ∂angularFrequencyMeasure d)
  constructor
  · simp_rw [hdiag,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact hs_summable_columns F b hfinite
  · simp_rw [hdiag,Complex.ofReal_re]
    rw [← hilbertSchmidtEnergy_toReal_eq_tsum F b hfinite,henergy,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (integral_nonneg ha)]
    rfl

set_option maxHeartbeats 1000000 in
theorem signed_fullFrequency_multiplier_trace {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (a : Ambient d → ℝ) (hc : Continuous a)
    (hi : Integrable a (angularFrequencyMeasure d))
    (A : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hA : (A : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] fun x => (a x:ℂ))
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let P := domainFourierProjection hs
    Summable (fun i => ‖⟪b i,(P*boundedMultiplier (angularFrequencyMeasure d) A*P) (b i)⟫_ℂ‖) ∧
    (∑' i,Complex.re ⟪b i,(P*boundedMultiplier (angularFrequencyMeasure d) A*P) (b i)⟫_ℂ)=
      realVolume Ω*(∫ x,a x ∂angularFrequencyMeasure d) := by
  dsimp only
  let μ := angularFrequencyMeasure d
  let ap := fun x => max (a x) 0
  let am := fun x => max (-a x) 0
  have hcp : Continuous ap := hc.max continuous_const
  have hcm : Continuous am := hc.neg.max continuous_const
  have hmp : MemLp (fun x => (ap x:ℂ)) ⊤ μ := by
    apply (Lp.memLp A).of_le (Complex.continuous_ofReal.comp hcp).aestronglyMeasurable
    filter_upwards [hA] with x hx
    simp only [Function.comp_apply]
    rw [hx,Complex.norm_real,Complex.norm_real]
    dsimp only [ap]
    by_cases h : 0 ≤ a x
    · simp [max_eq_left h,Real.norm_of_nonneg h]
    · simp [max_eq_right (le_of_not_ge h)]
  have hmm : MemLp (fun x => (am x:ℂ)) ⊤ μ := by
    apply (Lp.memLp A).of_le (Complex.continuous_ofReal.comp hcm).aestronglyMeasurable
    filter_upwards [hA] with x hx
    simp only [Function.comp_apply]
    rw [hx,Complex.norm_real,Complex.norm_real]
    dsimp only [am]
    by_cases h : 0 ≤ -a x
    · rw [max_eq_left h,norm_neg]
    · simp [max_eq_right (le_of_not_ge h)]
  let Ap : Lp ℂ ⊤ μ := hmp.toLp _
  let Am : Lp ℂ ⊤ μ := hmm.toLp _
  have hAp : (Ap : Ambient d → ℂ)=ᵐ[μ] fun x => (ap x:ℂ) := MemLp.coeFn_toLp _
  have hAm : (Am : Ambient d → ℂ)=ᵐ[μ] fun x => (am x:ℂ) := MemLp.coeFn_toLp _
  have hparts (x : Ambient d) : ap x-am x=a x := by
    dsimp only [ap,am]
    by_cases h : 0 ≤ a x
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
      ring
  have heq : A=Ap-Am := by
    apply Lp.ext
    filter_upwards [hA,hAp,hAm,Lp.coeFn_sub Ap Am] with x hx hp hm hs
    rw [hx,hs,Pi.sub_apply,hp,hm,← Complex.ofReal_sub,hparts]
  have hp := positive_fullFrequency_multiplier_trace hs ap hcp
    (fun x => le_max_right _ _) hi.pos_part Ap hAp b
  have hm := positive_fullFrequency_multiplier_trace hs am hcm
    (fun x => le_max_right _ _) hi.neg_part Am hAm b
  dsimp only at hp hm
  let P := domainFourierProjection hs
  have hM : boundedMultiplier μ A=boundedMultiplier μ Ap-boundedMultiplier μ Am := by
    have h := boundedMultiplier_add μ A Am
    rw [heq,sub_add_cancel] at h
    rw [← heq] at h
    exact eq_sub_of_add_eq h.symm
  have hop : P*boundedMultiplier μ A*P=
      P*boundedMultiplier μ Ap*P-P*boundedMultiplier μ Am*P := by
    rw [hM,mul_sub,sub_mul]
  have hdi (i : ι) :
      ⟪b i,(P*boundedMultiplier μ A*P) (b i)⟫_ℂ=
      ⟪b i,(P*boundedMultiplier μ Ap*P) (b i)⟫_ℂ-
      ⟪b i,(P*boundedMultiplier μ Am*P) (b i)⟫_ℂ := by
    rw [hop,sub_apply,inner_sub_right]
  change Summable (fun i => ‖⟪b i,(P*boundedMultiplier μ A*P) (b i)⟫_ℂ‖) ∧
    (∑' i,Complex.re ⟪b i,(P*boundedMultiplier μ A*P) (b i)⟫_ℂ)=realVolume Ω*(∫ x,a x ∂μ)
  constructor
  · apply (hp.1.add hm.1).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [hdi]
    exact norm_sub_le _ _
  · simp_rw [hdi,Complex.sub_re]
    have hsp : Summable (fun i => Complex.re ⟪b i,(P*boundedMultiplier μ Ap*P) (b i)⟫_ℂ) := by
      set_option backward.isDefEq.respectTransparency false in
        exact (hp.1.of_norm.hasSum.mapL Complex.reCLM).summable
    have hsm : Summable (fun i => Complex.re ⟪b i,(P*boundedMultiplier μ Am*P) (b i)⟫_ℂ) := by
      set_option backward.isDefEq.respectTransparency false in
        exact (hm.1.of_norm.hasSum.mapL Complex.reCLM).summable
    rw [hsp.tsum_sub hsm]
    dsimp only [P,μ]
    rw [hp.2,hm.2,← mul_sub,
      ← integral_sub hi.pos_part hi.neg_part]
    congr 1
    exact integral_congr_ae (Eventually.of_forall hparts)

set_option maxHeartbeats 1000000 in
/-- The free derivative term is the full-frequency CFC trace.
Its absolute summability and its identity are both proved. -/
theorem actualInterpolation_free_derivative_trace {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (he : Function.Injective e)
    (hscale : 2 ≤ R^2*profileRatio t) (r : Ambient d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {f f' : ℝ → ℝ} {M L : ℝ≥0} (hLip : LipschitzWith M f) (h0 : f 0=0)
    (hd : ∀ x,HasDerivAt f (f' x) x) (hLip' : LipschitzWith L f') (u : ℝ) :
    let P := domainFourierProjection hs
    let D := boundedMultiplier (angularFrequencyMeasure d) (liftedReplacementSymbolTop E t R e r)
    let G := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r u)
    Summable (fun j => ‖⟪b j,(P*D*cfc (p := IsSelfAdjoint) f' G*P) (b j)⟫_ℂ‖) ∧
    (∑' j,Complex.re ⟪b j,(P*D*cfc (p := IsSelfAdjoint) f' G*P) (b j)⟫_ℂ)=
      realVolume Ω*(∫ x,f' (liftedInterpolationSymbol E t R e r u x)*
        liftedReplacementSymbol E t R e r x ∂angularFrequencyMeasure d) := by
  dsimp only
  let μ := angularFrequencyMeasure d
  let q := liftedInterpolationBounded E t R e r u
  let Q := liftedInterpolationSymbolTop E t R e r u
  let D₀ := liftedReplacementSymbolTop E t R e r
  let G := boundedMultiplier μ Q
  let D := boundedMultiplier μ D₀
  let F := continuousSymbolClass μ (continuousTestSymbol q (realTest_complex_lipschitz hLip'))
  let A : Lp ℂ ⊤ μ := D₀ • F
  have hQ : (Q : Ambient d → ℂ)=ᵐ[μ] q := liftedInterpolationSymbolTop_coeFn E t R e r u
  have hF : (F : Ambient d → ℂ)=ᵐ[μ] fun x => (f' (liftedInterpolationSymbol E t R e r u x):ℂ) := by
    filter_upwards [continuousSymbolClass_coeFn μ
      (continuousTestSymbol q (realTest_complex_lipschitz hLip'))] with x hx
    rw [hx]
    rfl
  have hFC : boundedMultiplier μ F=cfc (p := IsSelfAdjoint) f' G := by
    have ht := continuousTestMultiplier_eq_cfc μ q Q hQ (realTest_complex_lipschitz hLip')
    exact ht.trans (cfc_real_eq_complex f'
      (liftedInterpolationMultiplier_isSelfAdjoint E t R e r u)).symm
  have hmul : boundedMultiplier μ A=D*cfc (p := IsSelfAdjoint) f' G := by
    rw [← hFC]
    exact boundedMultiplier_comp_of_ae μ D₀ F A (Lp.coeFn_lpSMul D₀ F)
  let a := fun x => f' (liftedInterpolationSymbol E t R e r u x)*
    liftedReplacementSymbol E t R e r x
  have hA : (A : Ambient d → ℂ)=ᵐ[μ] fun x => (a x:ℂ) := by
    filter_upwards [Lp.coeFn_lpSMul (r := ⊤) D₀ F,hF,liftedReplacementSymbolTop_coeFn E t R e r]
      with x hx hf hD
    rw [hx]
    change D₀ x*F x=(a x:ℂ)
    rw [hD,hf,← Complex.ofReal_mul,mul_comm]
  have hi : Integrable a μ :=
    (actualInterpolation_free_integral_hasDerivAt E t R e he hscale r hLip h0 hd hLip'.continuous u).1
  have ht := signed_fullFrequency_multiplier_trace hs a
    ((hLip'.continuous.comp (continuous_liftedInterpolationSymbol E t R e r u)).mul
      (continuous_liftedReplacementSymbol E t R e r)) hi A hA b
  rw [hmul] at ht
  simp only [← mul_assoc] at ht
  exact ht

end HighDimPolya

end
end

/-! ## Scalar replacement along the affine path

Differentiate the relative spectral trace and integrate the result along
the affine path. The estimates here control the free derivative and both
compressed trace terms.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped InnerProductSpace ENNReal NNReal SchwartzMap ContDiff

local instance replacementEndpointRealCfc (d : ℕ) :
    ContinuousFunctionalCalculus ℝ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsSelfAdjoint := by
  let : ContinuousFunctionalCalculus ℂ
      (Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
      IsStarNormal := inferInstance
  exact IsSelfAdjoint.instContinuousFunctionalCalculus
    (A := Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))

/-- The relative spectral trace, including every nonzero compact
mode with multiplicity. The kernel test is zero in the theorem below. -/
def actualInterpolationRelativeTrace {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d)
    (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  let P := domainFourierProjection hs
  let G := boundedMultiplier (angularFrequencyMeasure d) (liftedInterpolationSymbolTop E t R e r u)
  (∑' i : CompactEigenIndex (P*G*P),f i.1.re)-
    realVolume Ω*(∫ x,f (liftedInterpolationSymbol E t R e r u x) ∂angularFrequencyMeasure d)

set_option maxHeartbeats 1400000 in
/-- An actual endpoint estimate with a proved constant for each supplied
source test. No differentiation, trace, lift, or replacement estimate is
an input. The scalar symbols remain distinct from Dirichlet eigenmodes. -/
theorem lifted_scalarReplacement_endpoint_with_constants {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K))))
    (f : ℝ → ℝ) (hc : HasCompactSupport (deriv f)) (hd : ContDiff ℝ ∞ f)
    {s : ℝ} (hs0 : 0 < s) (hzero : ∀ x,|x| < s → f x=0)
    {M L : ℝ≥0} (hM : LipschitzWith M f) (hL : LipschitzWith L (deriv f)) :
      |actualInterpolationRelativeTrace hs (((n+K:ℕ):ℝ)/2) t R e r f 1-
        actualInterpolationRelativeTrace hs (((n+K:ℕ):ℝ)/2) t R e r f 0| ≤
      scalarReplacementTraceCoefficient t K
        (realCompactSchwartzTest (deriv f) hc (contDiff_infty_iff_deriv.mp hd).2) L*
          (weylTerm Ω (((n+K:ℕ):ℝ)/2)*heatDeficit Ω (((n+K:ℕ):ℝ)/2)) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let E : ℝ := ((n+K:ℕ):ℝ)/2
  let P := domainFourierProjection hs
  let D := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedReplacementSymbolTop E t R e r)
  let G (u : ℝ) := boundedMultiplier (angularFrequencyMeasure (n+K)) (liftedInterpolationSymbolTop E t R e r u)
  let fTest := realCompactSchwartzTest (deriv f) hc (contDiff_infty_iff_deriv.mp hd).2
  let T (u : ℝ) := scalarReplacementTraceIntegrand P D (G u) fTest
  let A := scalarReplacementTraceCoefficient t K fTest L*(weylTerm Ω E*heatDeficit Ω E)
  let Z (u : ℝ) := ∑' j,⟪b j,T u (b j)⟫_ℂ
  have h2scale : 2 ≤ R^2*profileRatio t := by
    have hpR := profileRatio_pos t
    have hKlarge := (div_le_iff₀ hpR).mp
      (show 128/profileRatio t ≤ (K:ℝ) from by
        rw [show 128/profileRatio t=8*(16/profileRatio t) by ring]
        linarith only [hscale])
    rw [hR]
    nlinarith only [hKlarge]
  have h0 : f 0=0 := hzero 0 (by simpa using hs0)
  have hder (x : ℝ) : HasDerivAt f (deriv f x) x := ((hd.differentiable (by simp)) x).hasDerivAt
  have hLipTest : LipschitzWith L fTest := realTest_complex_lipschitz hL
  have hT : Continuous T := continuous_scalarReplacementTraceIntegrand P D
    (domainFourierProjection_isSelfAdjoint hs) G (continuous_liftedInterpolationMultiplier E t R e r)
    (liftedInterpolationMultiplier_isSelfAdjoint E t R e r) fTest fTest.continuous
  have hbound (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      Summable (fun j => ‖⟪b j,T u (b j)⟫_ℂ‖) ∧
        (∑' j,‖⟪b j,T u (b j)⟫_ℂ‖) ≤ A := by
    have huu : 0 ≤ u ∧ u ≤ 1 := by simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1),mem_Icc] using hu
    exact lifted_scalarReplacement_absolute_trace_bound hn hK t R hR hscale hdim e he r hr
      u huu.1 huu.2 hs hp hf b fTest hLipTest
  have hTreal (u : ℝ) : T u=
      (P*D*P)*(P*cfc (p := IsSelfAdjoint) (deriv f) (P*G u*P)*P)-
        P*D*cfc (p := IsSelfAdjoint) (deriv f) (G u)*P := by
    dsimp only [T,scalarReplacementTraceIntegrand]
    rw [realCompactSchwartzTest_cfc _ ((liftedInterpolationMultiplier_isSelfAdjoint E t R e r u).conjugate_self
      (domainFourierProjection_isSelfAdjoint hs)) (deriv f) hc (contDiff_infty_iff_deriv.mp hd).2,
      realCompactSchwartzTest_cfc _ (liftedInterpolationMultiplier_isSelfAdjoint E t R e r u)
        (deriv f) hc (contDiff_infty_iff_deriv.mp hd).2]
    set_option backward.isDefEq.respectTransparency false in rfl
  have hZd (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (actualInterpolationRelativeTrace hs E t R e r f) (Z u).re u := by
    have ht := actualInterpolation_relative_spectral_trace_hasDerivAt hs E t R e he h2scale r
      b hM hder hL hs0 hzero u
    dsimp only at ht
    have hfree := actualInterpolation_free_derivative_trace hs E t R e he h2scale r b hM h0 hder hL u
    dsimp only at hfree
    have hsumT : Summable (fun j => ⟪b j,T u (b j)⟫_ℂ) := (hbound u hu).1.of_norm
    have hsumTR : Summable (fun j => Complex.re ⟪b j,T u (b j)⟫_ℂ) := by
      set_option backward.isDefEq.respectTransparency false in
        exact (hsumT.hasSum.mapL Complex.reCLM).summable
    have hsumFR : Summable (fun j => Complex.re
        ⟪b j,(P*D*cfc (p := IsSelfAdjoint) (deriv f) (G u)*P) (b j)⟫_ℂ) := by
      set_option backward.isDefEq.respectTransparency false in
        exact (hfree.1.of_norm.hasSum.mapL Complex.reCLM).summable
    have hpoint (j : ι) :
        Complex.re ⟪b j,((P*D*P)*(P*cfc (p := IsSelfAdjoint) (deriv f) (P*G u*P)*P)) (b j)⟫_ℂ=
        Complex.re ⟪b j,T u (b j)⟫_ℂ+
        Complex.re ⟪b j,(P*D*cfc (p := IsSelfAdjoint) (deriv f) (G u)*P) (b j)⟫_ℂ := by
      rw [hTreal,sub_apply,inner_sub_right,Complex.sub_re]
      ring
    have hfirst := (tsum_congr hpoint).trans (hsumTR.tsum_add hsumFR)
    change HasDerivAt (actualInterpolationRelativeTrace hs E t R e r f)
      ((∑' j,Complex.re ⟪b j,((P*D*P)*(P*cfc (p := IsSelfAdjoint) (deriv f) (P*G u*P)*P)) (b j)⟫_ℂ)-
        realVolume Ω*(∫ x,deriv f (liftedInterpolationSymbol E t R e r u x)*
          liftedReplacementSymbol E t R e r x ∂angularFrequencyMeasure (n+K))) u at ht
    rw [hfirst] at ht
    have hfreeEq : (∑' j,Complex.re ⟪b j,(P*D*cfc (p := IsSelfAdjoint) (deriv f) (G u)*P) (b j)⟫_ℂ)=
        realVolume Ω*(∫ x,deriv f (liftedInterpolationSymbol E t R e r u x)*
          liftedReplacementSymbol E t R e r x ∂angularFrequencyMeasure (n+K)) := hfree.2
    rw [hfreeEq,add_sub_cancel_right,← Complex.re_tsum hsumT] at ht
    exact ht
  have hmeas : Measurable Z := Measurable.tsum (fun j =>
    (continuous_const.inner (hT.clm_apply continuous_const)).measurable)
  have hZi : IntervalIntegrable Z volume 0 1 := by
    rw [intervalIntegrable_iff]
    refine (intervalIntegrable_const (c := A) (μ := volume) (a := (0:ℝ)) (b := 1)).def'.mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    exact (norm_tsum_le_tsum_norm (hbound u (uIoc_subset_uIcc hu)).1).trans
      (hbound u (uIoc_subset_uIcc hu)).2
  have hRei : IntervalIntegrable (fun u => (Z u).re) volume 0 1 := by
    exact ⟨Complex.reCLM.integrable_comp hZi.1,Complex.reCLM.integrable_comp hZi.2⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hZd hRei
  have hint := lifted_scalarReplacement_integrated_trace hn hK t R hR hscale hdim e he r hr
    hs hp hf b fTest hLipTest
  dsimp only at hint
  have heqInt : (∫ u in (0:ℝ)..1,Z u)=∑' j,⟪b j,(∫ u in (0:ℝ)..1,T u) (b j)⟫_ℂ := hint.2.1.symm
  change |actualInterpolationRelativeTrace hs E t R e r f 1-
      actualInterpolationRelativeTrace hs E t R e r f 0| ≤ A
  have hRe : (∫ u in (0:ℝ)..1,(Z u).re)=(∫ u in (0:ℝ)..1,Z u).re := by
    set_option backward.isDefEq.respectTransparency false in
      exact intervalIntegral.intervalIntegral_re hZi
  rw [← hFTC,hRe,heqInt]
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hint.1).trans hint.2.2)

/-- The original endpoint interface, retained for existing consumers. -/
theorem lifted_scalarReplacement_endpoint {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K))))
    (f : ℝ → ℝ) (hc : HasCompactSupport (deriv f)) (hd : ContDiff ℝ ∞ f)
    {s : ℝ} (hs0 : 0 < s) (hzero : ∀ x,|x| < s → f x=0) :
    ∃ L : ℝ≥0,LipschitzWith L (deriv f) ∧
      |actualInterpolationRelativeTrace hs (((n+K:ℕ):ℝ)/2) t R e r f 1-
        actualInterpolationRelativeTrace hs (((n+K:ℕ):ℝ)/2) t R e r f 0| ≤
      scalarReplacementTraceCoefficient t K
        (realCompactSchwartzTest (deriv f) hc (contDiff_infty_iff_deriv.mp hd).2) L*
          (weylTerm Ω (((n+K:ℕ):ℝ)/2)*heatDeficit Ω (((n+K:ℕ):ℝ)/2)) := by
  obtain ⟨M,hM⟩ := realSmooth_compactDerivative_lipschitz f hc hd
  obtain ⟨L,hL⟩ := realCompactSmooth_lipschitz (deriv f) hc (contDiff_infty_iff_deriv.mp hd).2
  exact ⟨L,hL,lifted_scalarReplacement_endpoint_with_constants hn hK t R hR hscale hdim
    e he r hr hs hp hf b f hc hd hs0 hzero hM hL⟩

end HighDimPolya

end
end
