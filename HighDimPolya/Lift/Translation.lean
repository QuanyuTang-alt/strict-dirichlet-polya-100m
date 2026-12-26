/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Lift.Parameters
import Mathlib.Tactic

/-! # Line integration and phase commutators -/

/-! ## Finite-exception FTC and unit interval Cauchy--Schwarz

The previously consumed real declarations keep their exact types.
The finite-exception FTC is also provided for complete real normed
spaces so that it can be used by the matrix curve.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory Filter
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000 in
/-- FTC across finitely many exceptional parameters, proved by
splitting at each interior exceptional point. No derivative or
absolute continuity is assumed at an exceptional point. -/
lemma integral_eq_sub_of_hasDerivAt_off_finset_vector {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (S : Finset ℝ) (f f' : ℝ → F) (a b : ℝ) (hab : a≤b)
    (hcont : ContinuousOn f (Icc a b)) (hint : IntegrableOn f' (Icc a b))
    (hderiv : ∀ x∈Ioo a b,x∉S → HasDerivAt f (f' x) x) :
    (∫ x in a..b,f' x)=f b-f a := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
        (fun x hx => hderiv x hx (by simp))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hint)
  | @insert c S hc ih =>
      by_cases hcint : c∈Ioo a b
      · have hac : a≤c := hcint.1.le
        have hcb : c≤b := hcint.2.le
        have hsub₁ : Icc a c⊆Icc a b := Icc_subset_Icc le_rfl hcb
        have hsub₂ : Icc c b⊆Icc a b := Icc_subset_Icc hac le_rfl
        have hi₁ : IntegrableOn f' (Icc a c) := hint.mono_set hsub₁
        have hi₂ : IntegrableOn f' (Icc c b) := hint.mono_set hsub₂
        have hleft := ih a c hac (hcont.mono hsub₁) hi₁ (fun x hx hxS => by
          apply hderiv x ⟨hx.1,hx.2.trans_le hcb⟩
          simp only [Finset.mem_insert,not_or]
          exact ⟨ne_of_lt hx.2,hxS⟩)
        have hright := ih c b hcb (hcont.mono hsub₂) hi₂ (fun x hx hxS => by
          apply hderiv x ⟨hac.trans_lt hx.1,hx.2⟩
          simp only [Finset.mem_insert,not_or]
          exact ⟨ne_of_gt hx.1,hxS⟩)
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hac).mpr hi₁)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hcb).mpr hi₂),hleft,hright]
        abel
      · apply ih a b hab hcont hint
        intro x hx hxS
        apply hderiv x hx
        simp only [Finset.mem_insert,not_or]
        exact ⟨fun hxc => hcint (hxc ▸ hx),hxS⟩

lemma integral_eq_sub_of_hasDerivAt_off_finset {f f' : ℝ → ℝ}
    (S : Finset ℝ) {a b : ℝ} (hab : a≤b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x∈Ioo a b,x∉S → HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    (∫ x in a..b,f' x)=f b-f a :=
  integral_eq_sub_of_hasDerivAt_off_finset_vector S f f' a b hab hcont
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hint) hderiv

lemma unitInterval_integral_sq_le {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (hf2 : IntervalIntegrable (fun x => f x^2) volume 0 1) :
    (∫ x in (0:ℝ)..1,f x)^2≤∫ x in (0:ℝ)..1,f x^2 := by
  let A := ∫ x in (0:ℝ)..1,f x
  have he : (fun x : ℝ => (f x-A)^2)=fun x => f x^2-2*A*f x+A^2 := by
    funext x
    ring
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) (by norm_num : (0:ℝ)≤1)
    (fun x : ℝ => sq_nonneg (f x-A))
  rw [he,intervalIntegral.integral_add (hf2.sub (hf.const_mul (2*A))) intervalIntegrable_const,
    intervalIntegral.integral_sub hf2 (hf.const_mul (2*A)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hn
  simp only [sub_zero,one_smul] at hn
  change 0≤(∫ x in (0:ℝ)..1,f x^2)-2*A*A+A^2 at hn
  change A^2≤_
  nlinarith only [hn]

end HighDimPolya

end
end

/-! ## Fundamental theorem for the lifted replacement along a line

The retained norm is quadratic along a line. If its direction is nonzero,
the B=1 boundary has finitely many preimages. If the direction is zero,
the parameter is constant; at B=1 the replacement is identically zero.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace

def liftedReplacementSymbol {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r x : Ambient d) : ℝ :=
  liftedTrialSymbol E t R e r x-profile (t-(‖x+r‖^2-E))

lemma continuous_liftedReplacementSymbol {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    Continuous (liftedReplacementSymbol E t R e r) := by
  exact (continuous_liftedTrialSymbol E t R e r).sub
    (continuous_profile.comp (by fun_prop))

lemma hasDerivAt_liftedReplacement_line_at {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r x v : Ambient (n+K)) (τ : ℝ)
    (hb : gradientLiftWeight R e (x+τ • v) ≠ 1) :
    HasDerivAt (fun σ : ℝ => liftedReplacementSymbol E t R e r (x+σ • v))
      (liftedReplacementDirection E t R e he r (x+τ • v) v) τ := by
  have h := hasDerivAt_liftedReplacement_line E t R e he r (x+τ • v) v hb
  have h' := h.comp_of_eq τ ((hasDerivAt_id τ).sub_const τ) (by simp)
  convert h' using 1
  · funext σ
    have hvec : x+τ • v+(σ-τ) • v=x+σ • v := by rw [sub_smul]; abel
    simp only [liftedReplacementSymbol,Function.comp_apply,id_eq,hvec]
  · simp

lemma gradientLiftWeight_line_boundary_finite {n K : ℕ}
    (R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (x v : Ambient (n+K)) (hv : (retainedFrameSplit e he v).1 ≠ 0) :
    {τ : ℝ | gradientLiftWeight R e (x+τ • v)=1}.Finite := by
  let Q := retainedFrameSplit e he
  let z := (Q x).1
  let w := (Q v).1
  let P : Polynomial ℝ := Polynomial.monomial 0 (‖z‖^2-R^2)+
    Polynomial.monomial 1 (2*⟪z,w⟫_ℝ)+Polynomial.monomial 2 (‖w‖^2)
  have hP : P ≠ 0 := by
    intro hp
    have hh := congrArg (fun p : Polynomial ℝ => p.coeff 2) hp
    simp only [P,Polynomial.coeff_add,Polynomial.coeff_monomial,Polynomial.coeff_zero] at hh
    norm_num at hh
    exact hv hh
  apply (Polynomial.finite_setOfPred_isRoot hP).subset
  intro τ hτ
  change gradientLiftWeight R e (x+τ • v)=1 at hτ
  have hQ : (Q (x+τ • v)).1=z+τ • w := by simp [z,w,map_add]
  rw [gradientLiftWeight_eq_frame R e he] at hτ
  change 1/2+‖(Q (x+τ • v)).1‖^2/(2*R^2)=1 at hτ
  rw [hQ,norm_add_sq (𝕜 := ℝ)] at hτ
  simp only [RCLike.re_to_real,norm_smul,Real.norm_eq_abs,inner_smul_right,mul_pow,sq_abs] at hτ
  field_simp at hτ
  change P.eval τ=0
  simp only [P,Polynomial.eval_add,Polynomial.eval_monomial,pow_zero,pow_one,mul_one]
  nlinarith only [hτ]

lemma liftedReplacement_line_constant_boundary {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r x v : Ambient (n+K))
    (hv : (retainedFrameSplit e he v).1=0)
    (hb : gradientLiftWeight R e x=1) :
    (fun τ : ℝ => liftedReplacementSymbol E t R e r (x+τ • v))=fun _ => 0 := by
  funext τ
  have hB : gradientLiftWeight R e (x+τ • v)=1 := by
    rw [gradientLiftWeight_eq_frame R e he]
    have hh : (retainedFrameSplit e he (x+τ • v)).1=
        (retainedFrameSplit e he x).1 := by simp [map_add,hv]
    rw [hh]
    exact (gradientLiftWeight_eq_frame R e he x).symm.trans hb
  unfold liftedReplacementSymbol liftedTrialSymbol liftedProfile
  rw [dite_eq_left (by simpa only [hB] using le_refl (1:ℝ))]
  simp only [smallLiftedProfile,hB,div_one,sub_self]

/-- The interval integrability premise is a local calculus premise, to
be discharged by actual directional estimates before using this identity
in a translation or commutator bound. -/
theorem liftedReplacement_line_integral {n K : ℕ} (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r x v : Ambient (n+K)) {a b : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable
      (fun τ => liftedReplacementDirection E t R e he r (x+τ • v) v) volume a b) :
    (∫ τ in a..b,liftedReplacementDirection E t R e he r (x+τ • v) v)=
      liftedReplacementSymbol E t R e r (x+b • v)-
        liftedReplacementSymbol E t R e r (x+a • v) := by
  classical
  have hc : Continuous (fun τ : ℝ => liftedReplacementSymbol E t R e r (x+τ • v)) :=
    (continuous_liftedReplacementSymbol E t R e r).comp (by fun_prop)
  by_cases hv : (retainedFrameSplit e he v).1=0
  · have hB (τ : ℝ) : gradientLiftWeight R e (x+τ • v)=gradientLiftWeight R e x := by
      rw [gradientLiftWeight_eq_frame R e he,gradientLiftWeight_eq_frame R e he]
      simp [map_add,hv]
    by_cases hb : gradientLiftWeight R e x=1
    · have hz := liftedReplacement_line_constant_boundary E t R e he r x v hv hb
      have hD (τ : ℝ) : liftedReplacementDirection E t R e he r (x+τ • v) v=0 := by
        unfold liftedReplacementDirection liftedTrialSymbolDirection gradientLiftWeightDirection
        simp only [hv,inner_zero_right,zero_div,mul_zero,zero_add]
        simp [hB τ,hb,liftedProfileSlope,smallLiftedProfileSlope]
      simp only [hD,intervalIntegral.integral_zero,congrFun hz,sub_self]
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc.continuousOn
        (fun τ _ => hasDerivAt_liftedReplacement_line_at E t R e he r x v τ
          (by rw [hB τ]; exact hb)) hi
  · let S := (gradientLiftWeight_line_boundary_finite R hR e he x v hv).toFinset
    apply integral_eq_sub_of_hasDerivAt_off_finset S hab hc.continuousOn _ hi
    intro τ hτ hτS
    apply hasDerivAt_liftedReplacement_line_at E t R e he r x v τ
    simpa only [S,Finite.mem_toFinset,mem_ofPred_eq] using hτS

end HighDimPolya

end
end

/-! ## Translation energy of the lifted replacement

The line integral is consumed with Fubini and the O(w/K)
directional estimate. No differentiability or integrability assumptions
are added to the resulting translation estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace

lemma measurable_liftedReplacementDirection {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r v : Ambient (n+K)) :
    Measurable (fun x => liftedReplacementDirection E t R e he r x v) := by
  let B := fun x : Ambient (n+K) => gradientLiftWeight R e x
  let s := fun x : Ambient (n+K) => ‖x+r‖^2-E
  have hBm : Measurable B := (continuous_gradientLiftWeight R e).measurable
  have hsm : Measurable s := by dsimp [s]; fun_prop
  have hP := measurable_liftedProfileParameterDerivative t
    (fun x => ⟨B x,gradientLiftWeight_pos R e x⟩) s hBm hsm
  have hS := measurable_liftedProfileSlope t
    (fun x => ⟨B x,gradientLiftWeight_pos R e x⟩) s hBm hsm
  have hD : Measurable (fun x : Ambient (n+K) => gradientLiftWeightDirection R e he x v) := by
    unfold gradientLiftWeightDirection
    fun_prop
  have hJ : Measurable (fun x : Ambient (n+K) => 2*⟪x+r,v⟫_ℝ) := by fun_prop
  exact ((hP.mul hD).add (hS.mul hJ)).add
    ((continuous_profileSlope.measurable.comp (measurable_const.sub hsm)).mul hJ)

lemma liftedReplacementDirection_smul {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r x v : Ambient (n+K)) (a : ℝ) :
    liftedReplacementDirection E t R e he r x (a • v)=
      a*liftedReplacementDirection E t R e he r x v := by
  unfold liftedReplacementDirection liftedTrialSymbolDirection gradientLiftWeightDirection
  have hproj : (retainedFrameSplit e he (a • v)).1=a • (retainedFrameSplit e he v).1 := by
    simp only [map_smul]
    rfl
  rw [hproj]
  simp only [inner_smul_right]
  ring

lemma liftedReplacementDirection_zero {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r x : Ambient (n+K)) :
    liftedReplacementDirection E t R e he r x 0=0 := by
  simpa only [zero_smul,zero_mul] using
    liftedReplacementDirection_smul E t R e he r x (0 : Ambient (n+K)) 0

set_option maxHeartbeats 1500000 in
lemma liftedReplacementDirection_integral_all_vectors {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(8/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    Integrable (fun x => (liftedReplacementDirection p t R e he r x v)^2)
      (angularFrequencyMeasure (n+K)) ∧
    (∫ x,(liftedReplacementDirection p t R e he r x v)^2
      ∂angularFrequencyMeasure (n+K)) ≤
        ‖v‖^2*(radialWeylDensity (n+K)*liftedFullDirectionConstant t/(K:ℝ)) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  by_cases hv : v=0
  · subst v
    simp only [liftedReplacementDirection_zero,zero_pow (by norm_num : 2 ≠ 0),
      norm_zero,zero_mul,integral_zero,le_refl,and_true]
    exact integrable_zero _ _ _
  · let u : Ambient (n+K) := ‖v‖⁻¹ • v
    have hu : ‖u‖ ≤ 1 := (norm_smul_inv_norm hv).le
    have hvec : ‖v‖ • u=v := by
      dsimp [u]
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]
    have hh := liftedReplacementDirection_integral_uniform hn hK t R hR hscale hdim
      e he r u hr hu
    dsimp only at hh
    have heq : (fun x => (liftedReplacementDirection p t R e he r x v)^2)=
        fun x => ‖v‖^2*(liftedReplacementDirection p t R e he r x u)^2 := by
      funext x
      conv_lhs => rw [← hvec,liftedReplacementDirection_smul,mul_pow]
    rw [heq]
    refine ⟨hh.1.const_mul _,?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hh.2 (sq_nonneg _)

set_option maxHeartbeats 1500000 in
/-- The replacement translation has the small directional
energy bound for every displacement v, in the original Fourier measure. -/
theorem liftedReplacementSymbol_translation_integral_small {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(8/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    Integrable (fun x => (liftedReplacementSymbol p t R e r (x+v)-
      liftedReplacementSymbol p t R e r x)^2) (angularFrequencyMeasure (n+K)) ∧
    (∫ x,(liftedReplacementSymbol p t R e r (x+v)-liftedReplacementSymbol p t R e r x)^2
      ∂angularFrequencyMeasure (n+K)) ≤
        ‖v‖^2*(radialWeylDensity (n+K)*liftedFullDirectionConstant t/(K:ℝ)) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let μ := angularFrequencyMeasure (n+K)
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let D := fun x : Ambient (n+K) => liftedReplacementDirection p t R e he r x v
  let H := fun q : ℝ × Ambient (n+K) => (D (q.2+q.1 • v))^2
  let F := fun x => (liftedReplacementSymbol p t R e r (x+v)-
    liftedReplacementSymbol p t R e r x)^2
  have hD := liftedReplacementDirection_integral_all_vectors hn hK t R hR hscale hdim
    e he r v hr
  have hDm : Measurable D := measurable_liftedReplacementDirection p t R e he r v
  have hHm : Measurable H :=
    (hDm.comp (measurable_snd.add (measurable_fst.smul measurable_const))).pow_const 2
  have hshift (τ : ℝ) : (∫ x,‖H (τ,x)‖ ∂μ)=(∫ x,(D x)^2 ∂μ) := by
    simp only [H,Real.norm_of_nonneg (sq_nonneg _)]
    exact integral_add_right_eq_self (fun x => (D x)^2) (τ • v)
  have hHi : Integrable H (ν.prod μ) := by
    apply (integrable_prod_iff hHm.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun τ => hD.1.comp_add_right (τ • v)
    · simpa only [hshift] using
        (integrable_const (∫ x,(D x)^2 ∂μ) : Integrable _ ν)
  have hG : Integrable (fun x => ∫ τ,H (τ,x) ∂ν) μ := hHi.integral_prod_right
  have hFi : Measurable F :=
    (((continuous_liftedReplacementSymbol p t R e r).measurable.comp
      (measurable_id.add measurable_const)).sub
        (continuous_liftedReplacementSymbol p t R e r).measurable).pow_const 2
  have hFG : ∀ᵐ x ∂μ,F x ≤ ∫ τ,H (τ,x) ∂ν := by
    filter_upwards [hHi.prod_left_ae] with x hx
    have hd : Integrable (fun τ => D (x+τ • v)) ν :=
      (hx.add (integrable_const 1)).mono'
        ((hDm.comp (measurable_const.add (measurable_id.smul measurable_const))).aestronglyMeasurable)
        (Eventually.of_forall fun τ => by
          change ‖D (x+τ • v)‖ ≤ (D (x+τ • v))^2+1
          rw [Real.norm_eq_abs]
          nlinarith only [sq_abs (D (x+τ • v)),sq_nonneg (|D (x+τ • v)|-1/2)])
    have hdi : IntervalIntegrable (fun τ => D (x+τ • v)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hd
    have hdi2 : IntervalIntegrable (fun τ => (D (x+τ • v))^2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hx
    have hR0 : R ≠ 0 := by
      intro hz
      rw [hz] at hR
      have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      nlinarith only [hR,hk]
    have hFTC := liftedReplacement_line_integral p t R hR0 e he r x v
      (by norm_num : (0:ℝ) ≤ 1) hdi
    simp only [one_smul,zero_smul,add_zero] at hFTC
    have hh := unitInterval_integral_sq_le hdi hdi2
    rw [hFTC] at hh
    simpa only [F,H,ν,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using hh
  have hFint : Integrable F μ := hG.mono' hFi.aestronglyMeasurable (hFG.mono fun x hx => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx)
  refine ⟨hFint,(integral_mono_ae hFint hG hFG).trans ?_⟩
  have heq : (∫ x,∫ τ,H (τ,x) ∂ν ∂μ)=(∫ x,(D x)^2 ∂μ) := by
    rw [← integral_prod_symm H hHi,integral_prod H hHi]
    have hpoint (τ : ℝ) : (∫ x,H (τ,x) ∂μ)=(∫ x,(D x)^2 ∂μ) := by
      dsimp only [H]
      exact integral_add_right_eq_self (fun x => (D x)^2) (τ • v)
    simp only [hpoint]
    simp [ν,measureReal_def,Real.volume_Ioc]
  rw [heq]
  exact hD.2

end HighDimPolya

end
end

/-! ## The small replacement commutator

The local derivative bound is consumed with the global replacement
mass and the Fourier-intensity probability identity.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace ENNReal

def liftedReplacementTranslationConstant (t : ℝ) : ℝ :=
  liftedFullDirectionConstant t+4*liftedReplacementIntegralConstant t

lemma liftedReplacementTranslationConstant_nonneg (t : ℝ) :
    0 ≤ liftedReplacementTranslationConstant t :=
  add_nonneg (liftedFullDirectionConstant_nonneg t)
    (mul_nonneg (by norm_num) (liftedReplacementIntegralConstant_nonneg t))

set_option maxHeartbeats 1500000 in
lemma liftedReplacementSymbol_translation_integral_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(8/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    (∫ x,(liftedReplacementSymbol p t R e r (x+v)-liftedReplacementSymbol p t R e r x)^2
      ∂angularFrequencyMeasure (n+K)) ≤
        5*(radialWeylDensity (n+K)*liftedReplacementTranslationConstant t/(K:ℝ))*
          (1-Real.exp (-‖v‖^2/4)) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let q := liftedReplacementSymbol p t R e r
  let μ := angularFrequencyMeasure (n+K)
  have hsmall := liftedReplacementSymbol_translation_integral_small hn hK t R hR
    hscale hdim e he r v hr
  have hscale' : 64 ≤ (K:ℝ)*profileRatio t := by
    have hh : 8*(8/profileRatio t) ≤ (K:ℝ) := by linarith only [hscale]
    rw [← mul_div_assoc] at hh
    have h := (div_le_iff₀ (profileRatio_pos t)).mp hh
    norm_num at h
    exact h
  have hrep := liftedTrialSymbol_replacement_integral_uniform hn hK t R hR
    hscale' hdim e he r hr
  dsimp only at hrep
  let F := fun x : Ambient (n+K) =>
    (‖liftedTrialSymbol p t R e r x-profile (t-(‖x+r‖^2-p))‖+
      ‖deriv (liftedProfile t
        ⟨gradientLiftWeight R e x,gradientLiftWeight_pos R e x⟩) (‖x+r‖^2-p)+
        profileSlope (t-(‖x+r‖^2-p))‖)^2
  have hqF (x : Ambient (n+K)) : (q x)^2 ≤ F x := by
    have h := pow_le_pow_left₀ (norm_nonneg (q x))
      (show ‖q x‖ ≤ ‖q x‖+‖deriv (liftedProfile t
        ⟨gradientLiftWeight R e x,gradientLiftWeight_pos R e x⟩) (‖x+r‖^2-p)+
          profileSlope (t-(‖x+r‖^2-p))‖ by
            exact le_add_of_nonneg_right (norm_nonneg _)) 2
    simpa only [q,liftedReplacementSymbol,F,Real.norm_eq_abs,sq_abs] using h
  have hqi : Integrable (fun x => (q x)^2) μ :=
    hrep.1.mono' ((continuous_liftedReplacementSymbol p t R e r).measurable.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hqF x)
  have hqbound : (∫ x,(q x)^2 ∂μ) ≤
      radialWeylDensity (n+K)*liftedReplacementIntegralConstant t/(K:ℝ) :=
    (integral_mono hqi hrep.1 hqF).trans hrep.2
  have hlarge : (∫ x,(q (x+v)-q x)^2 ∂μ) ≤
      4*(radialWeylDensity (n+K)*liftedReplacementIntegralConstant t/(K:ℝ)) := by
    have hqt := hqi.comp_add_right v
    have hh := integral_mono hsmall.1 ((hqt.const_mul 2).add (hqi.const_mul 2))
      (fun x => show (q (x+v)-q x)^2 ≤ 2*(q (x+v))^2+2*(q x)^2 by
        nlinarith only [sq_nonneg (q (x+v)+q x)])
    change (∫ x,(q (x+v)-q x)^2 ∂μ) ≤ ∫ x,2*(q (x+v))^2+2*(q x)^2 ∂μ at hh
    rw [integral_add (hqt.const_mul 2) (hqi.const_mul 2),
      integral_const_mul,integral_const_mul,
      integral_add_right_eq_self (fun x => (q x)^2) v (μ := μ)] at hh
    nlinarith only [hh,hqbound]
  let C := radialWeylDensity (n+K)*liftedReplacementTranslationConstant t/(K:ℝ)
  have hw := (radialWeylDensity_pos (show 0 < n+K by omega)).le
  have hC : 0 ≤ C := div_nonneg
    (mul_nonneg hw (liftedReplacementTranslationConstant_nonneg t)) (Nat.cast_nonneg K)
  have hfull : radialWeylDensity (n+K)*liftedFullDirectionConstant t/(K:ℝ) ≤ C := by
    dsimp [C,liftedReplacementTranslationConstant]
    gcongr
    exact le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (liftedReplacementIntegralConstant_nonneg t))
  have hmass : 4*(radialWeylDensity (n+K)*liftedReplacementIntegralConstant t/(K:ℝ)) ≤ C := by
    dsimp [C,liftedReplacementTranslationConstant]
    rw [mul_add,add_div]
    have hh : 0 ≤ radialWeylDensity (n+K)*liftedFullDirectionConstant t/(K:ℝ) :=
      div_nonneg (mul_nonneg hw (liftedFullDirectionConstant_nonneg t)) (Nat.cast_nonneg K)
    rw [show radialWeylDensity (n+K)*(4*liftedReplacementIntegralConstant t)/(K:ℝ)=
      4*(radialWeylDensity (n+K)*liftedReplacementIntegralConstant t/(K:ℝ)) by ring]
    nlinarith only [hh]
  have hm : (∫ x,(q (x+v)-q x)^2 ∂μ) ≤ C*min 1 (‖v‖^2) := by
    by_cases hv : ‖v‖^2 ≤ 1
    · rw [min_eq_right hv]
      exact hsmall.2.trans ((mul_le_mul_of_nonneg_left hfull (sq_nonneg ‖v‖)).trans_eq
        (mul_comm _ _))
    · rw [min_eq_left (le_of_not_ge hv),mul_one]
      exact hlarge.trans hmass
  have hh := mul_le_mul_of_nonneg_left (min_one_le_gaussianLoss (sq_nonneg ‖v‖)) hC
  exact hm.trans (by convert hh using 1; dsimp [C]; ring)

lemma liftedReplacementSymbol_memLp_top {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    MemLp (fun x => (liftedReplacementSymbol E t R e r x : ℂ)) ⊤
      (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.comp (continuous_liftedReplacementSymbol E t R e r)).aestronglyMeasurable
    (profile (t+2*|E|)+profile t+|E|+profile (t+E))
  apply Eventually.of_forall
  intro x
  change ‖(liftedReplacementSymbol E t R e r x : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  change ‖liftedTrialSymbol E t R e r x-profile (t-(‖x+r‖^2-E))‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_of_nonneg (liftedTrialSymbol_pos E t R e r x).le,
    Real.norm_of_nonneg (profile_pos _).le]
  exact add_le_add (liftedTrialSymbol_bound E t R e r x)
    (strictMono_profile.monotone (by nlinarith only [sq_nonneg ‖x+r‖]))

def liftedReplacementSymbolTop {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (liftedReplacementSymbol_memLp_top E t R e r).toLp _

lemma liftedReplacementSymbolTop_coeFn {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) :
    (liftedReplacementSymbolTop E t R e r : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun x => (liftedReplacementSymbol E t R e r x : ℂ) :=
  MemLp.coeFn_toLp _

set_option maxHeartbeats 1500000 in
/-- The replacement commutator has O(W alpha/K) squared
Hilbert--Schmidt energy on every measurable finite-positive-volume domain. -/
theorem liftedReplacement_commutator_upper_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(8/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K)))) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (liftedReplacementSymbolTop p t R e r)) c ≤
      ENNReal.ofReal (5*liftedReplacementTranslationConstant t/(K:ℝ)*
        weylTerm Ω p*heatDeficit Ω p) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C : ℝ := 5*(radialWeylDensity (n+K)*liftedReplacementTranslationConstant t/(K:ℝ))
  let L := fun v : Ambient (n+K) => 1-Real.exp (-‖v‖^2/4)
  have hpositive : 0 < n+K := by omega
  have hL0 (v : Ambient (n+K)) : 0 ≤ L v := by
    have hh := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    dsimp [L]
    linarith only [hh]
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by norm_num) (div_nonneg
      (mul_nonneg (radialWeylDensity_pos hpositive).le (liftedReplacementTranslationConstant_nonneg t))
      (Nat.cast_nonneg K))
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    exact Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hL0 v)]
      dsimp [L]
      linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C*heatDeficit Ω p)=
      ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hpositive hs hp hf]
    change ENNReal.ofReal (C*∫ v,L v ∂fourierIntensityMeasure Ω)=_
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Eventually.of_forall fun v => mul_nonneg hC (hL0 v))
  have ht (v : Ambient (n+K)) :
      (∫⁻ x,ENNReal.ofReal (‖liftedReplacementSymbolTop p t R e r (x+v)-
        liftedReplacementSymbolTop p t R e r x‖^2) ∂angularFrequencyMeasure (n+K)) ≤
      ENNReal.ofReal (C*L v) := by
    have hi := liftedReplacementSymbol_translation_integral_small hn hK t R hR
      hscale hdim e he r v hr
    have hshift := (measurePreserving_add_right (angularFrequencyMeasure (n+K)) v).quasiMeasurePreserving.ae
      (liftedReplacementSymbolTop_coeFn p t R e r)
    have heq : (∫⁻ x,ENNReal.ofReal (‖liftedReplacementSymbolTop p t R e r (x+v)-
        liftedReplacementSymbolTop p t R e r x‖^2) ∂angularFrequencyMeasure (n+K))=
        ENNReal.ofReal (∫ x,(liftedReplacementSymbol p t R e r (x+v)-
          liftedReplacementSymbol p t R e r x)^2 ∂angularFrequencyMeasure (n+K)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi.1 (Eventually.of_forall fun x => sq_nonneg _)]
      apply lintegral_congr_ae
      filter_upwards [hshift,liftedReplacementSymbolTop_coeFn p t R e r] with x hx hx0
      rw [hx,hx0,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal
      (liftedReplacementSymbol_translation_integral_uniform hn hK t R hR hscale hdim e he r v hr)
  have hm := mul_le_mul_right (lintegral_mono (μ := fourierIntensityMeasure Ω) ht) (volume Ω)
  rw [← hInt,← fourierMultiplierCommutator_energy_probability hs hp hf
    (liftedReplacementSymbolTop p t R e r) c] at hm
  have hV : ENNReal.ofReal (realVolume Ω)=volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  rw [← hV,← ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)] at hm
  have heq : realVolume Ω*(C*heatDeficit Ω p)=
      5*liftedReplacementTranslationConstant t/(K:ℝ)*weylTerm Ω p*heatDeficit Ω p := by
    dsimp [C,p]
    unfold weylTerm radialWeylDensity
    ring
  rwa [heq] at hm

end HighDimPolya

end
end

/-! ## Translation differences for the shifted scalar profile

The logistic derivative gives a shift constant depending only on t.
Integration preserves both endpoint differences.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma profileSlope_shift_le (x t : ℝ) :
    profileSlope (x+t) ≤ Real.exp (4*|t|)*profileSlope x := by
  have ht := le_abs_self t
  have hm := strictMono_profileSlope.monotone (show x+t ≤ x+|t| by linarith only [ht])
  apply hm.trans
  unfold profileSlope
  have he : Real.exp (4*x) ≤ Real.exp (4*(x+|t|)) :=
    Real.exp_le_exp.mpr (by nlinarith only [abs_nonneg t])
  have hh := div_le_div_of_nonneg_left (Real.exp_pos (4*(x+|t|))).le
    (show 0 < 1+Real.exp (4*x) by positivity) (add_le_add (le_refl (1:ℝ)) he)
  apply hh.trans_eq
  rw [show 4*(x+|t|)=4*x+4*|t| by ring,Real.exp_add]
  ring

lemma profile_shift_difference_sq_le (x y t : ℝ) :
    (profile (x+t)-profile (y+t))^2 ≤
      Real.exp (4*|t|)^2*(profile x-profile y)^2 := by
  wlog hxy : x ≤ y generalizing x y
  · have hh := this y x (le_of_not_ge hxy)
    convert hh using 1 <;> ring
  have hi := continuous_profileSlope.intervalIntegrable (μ := volume) (a := x) (b := y)
  have hit := (continuous_profileSlope.comp
    (continuous_id.add (continuous_const : Continuous (fun _ : ℝ => t)))).intervalIntegrable
    (μ := volume) (a := x) (b := y)
  have hbase := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => hasDerivAt_profile z) hi
  have hshift := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => show HasDerivAt (fun z => profile (z+t)) (profileSlope (z+t)) z by
      convert (hasDerivAt_profile (z+t)).comp z ((hasDerivAt_id z).add_const t) using 1
      · rfl
      · simp) hit
  have hh := intervalIntegral.integral_mono_on hxy hit (hi.const_mul (Real.exp (4*|t|)))
    (fun z _ => profileSlope_shift_le z t)
  simp only [Function.comp_apply,Pi.add_apply,id_eq] at hh
  rw [intervalIntegral.integral_const_mul,hbase,hshift] at hh
  have hnon : 0 ≤ profile (y+t)-profile (x+t) :=
    sub_nonneg.mpr (strictMono_profile.monotone (add_le_add hxy (le_refl t)))
  have hs := pow_le_pow_left₀ hnon hh 2
  rw [mul_pow] at hs
  convert hs using 1 <;> ring

set_option maxHeartbeats 1500000 in
lemma shiftedProfile_translation_integral_uniform {d : ℕ} (hd : 4 ≤ d)
    (t : ℝ) (r v : Ambient d) :
    Integrable (fun x => (profile (t- (‖x+v+r‖^2-(d:ℝ)/2))-
      profile (t-(‖x+r‖^2-(d:ℝ)/2)))^2) (angularFrequencyMeasure d) ∧
    (∫ x,(profile (t-(‖x+v+r‖^2-(d:ℝ)/2))-
      profile (t-(‖x+r‖^2-(d:ℝ)/2)))^2 ∂angularFrequencyMeasure d) ≤
      5*Real.exp (4*|t|)^2*radialTranslationConstant*radialWeylDensity d*
        (1-Real.exp (-‖v‖^2/4)) := by
  let F := fun x : Ambient d => (profile (t-(‖x+v+r‖^2-(d:ℝ)/2))-
    profile (t-(‖x+r‖^2-(d:ℝ)/2)))^2
  let G := fun x : Ambient d => (radialSymbol d (x+r+v)-radialSymbol d (x+r))^2
  have hGi : Integrable G (angularFrequencyMeasure d) :=
    (integrable_radialSymbol_difference_sq d v).comp_add_right r
  have hFG (x : Ambient d) : F x ≤ Real.exp (4*|t|)^2*G x := by
    have hh := profile_shift_difference_sq_le ((d:ℝ)/2-‖x+v+r‖^2)
      ((d:ℝ)/2-‖x+r‖^2) t
    convert hh using 1 <;> dsimp [F,G,radialSymbol]
    · congr 3 <;> ring
    · rw [show x+r+v=x+v+r by abel]
  have hFm : Measurable F :=
    ((continuous_profile.comp (by fun_prop)).sub
      (continuous_profile.comp (by fun_prop))).measurable.pow_const 2
  have hFi : Integrable F (angularFrequencyMeasure d) :=
    (hGi.const_mul (Real.exp (4*|t|)^2)).mono' hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hFG x)
  refine ⟨hFi,(integral_mono hFi (hGi.const_mul _) hFG).trans ?_⟩
  rw [integral_const_mul,integral_add_right_eq_self
    (fun x => (radialSymbol d (x+v)-radialSymbol d x)^2) r]
  have hh := mul_le_mul_of_nonneg_left (radialSymbol_translation_upper_uniform hd v)
    (sq_nonneg (Real.exp (4*|t|)))
  convert hh using 1; ring

end HighDimPolya

end
end

/-! ## The ordinary commutator of the lifted interpolation

The replacement and shifted scalar translation estimates are both
consumed for the exact interpolation g=(1-u)q_1+u q_B.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace ENNReal

def liftedInterpolationSymbol {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u : ℝ) (x : Ambient d) : ℝ :=
  profile (t-(‖x+r‖^2-E))+u*liftedReplacementSymbol E t R e r x

lemma liftedInterpolationSymbol_eq {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u : ℝ) (x : Ambient d) :
    liftedInterpolationSymbol E t R e r u x=
      (1-u)*profile (t-(‖x+r‖^2-E))+u*liftedTrialSymbol E t R e r x := by
  unfold liftedInterpolationSymbol liftedReplacementSymbol
  ring

lemma continuous_liftedInterpolationSymbol {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u : ℝ) :
    Continuous (liftedInterpolationSymbol E t R e r u) :=
  (continuous_profile.comp (by fun_prop)).add
    (continuous_const.mul (continuous_liftedReplacementSymbol E t R e r))

def liftedInterpolationTranslationConstant (t : ℝ) : ℝ :=
  10*(Real.exp (4*|t|)^2*radialTranslationConstant+liftedReplacementTranslationConstant t)

lemma liftedInterpolationTranslationConstant_nonneg (t : ℝ) :
    0 ≤ liftedInterpolationTranslationConstant t :=
  mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg (sq_nonneg _) radialTranslationConstant_nonneg)
    (liftedReplacementTranslationConstant_nonneg t))

set_option maxHeartbeats 1500000 in
theorem liftedInterpolationSymbol_translation_integral_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(8/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) (u : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    Integrable (fun x => (liftedInterpolationSymbol p t R e r u (x+v)-
      liftedInterpolationSymbol p t R e r u x)^2) (angularFrequencyMeasure (n+K)) ∧
    (∫ x,(liftedInterpolationSymbol p t R e r u (x+v)-
      liftedInterpolationSymbol p t R e r u x)^2 ∂angularFrequencyMeasure (n+K)) ≤
      liftedInterpolationTranslationConstant t*radialWeylDensity (n+K)*
        (1-Real.exp (-‖v‖^2/4)) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let Q := fun x : Ambient (n+K) => profile (t-(‖x+r‖^2-p))
  let D := liftedReplacementSymbol p t R e r
  let F := fun x => (liftedInterpolationSymbol p t R e r u (x+v)-
    liftedInterpolationSymbol p t R e r u x)^2
  let G := fun x => 2*(Q (x+v)-Q x)^2+2*(D (x+v)-D x)^2
  let μ := angularFrequencyMeasure (n+K)
  have hd4 : 4 ≤ n+K := by nlinarith only [hK,hdim]
  have hQ := shiftedProfile_translation_integral_uniform hd4 t r v
  have hDi := liftedReplacementSymbol_translation_integral_small hn hK t R hR
    hscale hdim e he r v hr
  have hD := liftedReplacementSymbol_translation_integral_uniform hn hK t R hR
    hscale hdim e he r v hr
  have hGi : Integrable G μ := (hQ.1.const_mul 2).add (hDi.1.const_mul 2)
  have hu2 : u^2 ≤ 1 := by nlinarith only [hu0,hu1]
  have hFG (x : Ambient (n+K)) : F x ≤ G x := by
    have heq : liftedInterpolationSymbol p t R e r u (x+v)-
        liftedInterpolationSymbol p t R e r u x=
        (Q (x+v)-Q x)+u*(D (x+v)-D x) := by
      dsimp [liftedInterpolationSymbol,Q,D]
      ring
    have hm := mul_le_mul_of_nonneg_right hu2 (sq_nonneg (D (x+v)-D x))
    dsimp only [F,G]
    rw [heq]
    nlinarith only [hm,sq_nonneg ((Q (x+v)-Q x)-u*(D (x+v)-D x))]
  have hFm : Measurable F :=
    (((continuous_liftedInterpolationSymbol p t R e r u).measurable.comp
      (measurable_id.add measurable_const)).sub
        (continuous_liftedInterpolationSymbol p t R e r u).measurable).pow_const 2
  have hFi : Integrable F μ := hGi.mono' hFm.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hFG x)
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  change (∫ x,2*(Q (x+v)-Q x)^2+2*(D (x+v)-D x)^2 ∂μ) ≤ _
  rw [integral_add (hQ.1.const_mul 2) (hDi.1.const_mul 2),integral_const_mul,integral_const_mul]
  have hh := add_le_add (mul_le_mul_of_nonneg_left hQ.2 (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 2))
  apply hh.trans
  have hw := (radialWeylDensity_pos (show 0 < n+K by omega)).le
  have hloss : 0 ≤ 1-Real.exp (-‖v‖^2/4) := by
    have he := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    linarith only [he]
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hdrop : radialWeylDensity (n+K)*liftedReplacementTranslationConstant t/(K:ℝ) ≤
      radialWeylDensity (n+K)*liftedReplacementTranslationConstant t :=
    div_le_self (mul_nonneg hw (liftedReplacementTranslationConstant_nonneg t)) hk
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdrop (by norm_num : (0:ℝ) ≤ 5)) hloss
  have hm2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)
  dsimp only [liftedInterpolationTranslationConstant]
  nlinarith only [hm2]

lemma liftedInterpolationSymbol_memLp_top {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u : ℝ) :
    MemLp (fun x => (liftedInterpolationSymbol E t R e r u x : ℂ)) ⊤
      (angularFrequencyMeasure d) := by
  let M := profile (t+2*|E|)+profile t+|E|
  have hbound (x : Ambient d) : ‖liftedReplacementSymbol E t R e r x‖ ≤ M+profile (t+E) := by
    exact (norm_sub_le _ _).trans (by
      rw [Real.norm_of_nonneg (liftedTrialSymbol_pos E t R e r x).le,
        Real.norm_of_nonneg (profile_pos _).le]
      exact add_le_add (liftedTrialSymbol_bound E t R e r x)
        (strictMono_profile.monotone (by nlinarith only [sq_nonneg ‖x+r‖])))
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.comp (continuous_liftedInterpolationSymbol E t R e r u)).aestronglyMeasurable
    (profile (t+E)+‖u‖*(M+profile (t+E)))
  apply Eventually.of_forall
  intro x
  change ‖(liftedInterpolationSymbol E t R e r u x : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  unfold liftedInterpolationSymbol
  refine (norm_add_le _ _).trans ?_
  rw [Real.norm_of_nonneg (profile_pos _).le,norm_mul]
  exact add_le_add (strictMono_profile.monotone (by nlinarith only [sq_nonneg ‖x+r‖]))
    (mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg u))

def liftedInterpolationSymbolTop {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u : ℝ) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (liftedInterpolationSymbol_memLp_top E t R e r u).toLp _

lemma liftedInterpolationSymbolTop_coeFn {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u : ℝ) :
    (liftedInterpolationSymbolTop E t R e r u : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun x => (liftedInterpolationSymbol E t R e r u x : ℂ) :=
  MemLp.coeFn_toLp _

set_option maxHeartbeats 1500000 in
/-- The manuscript’s ordinary g commutator, with a constant depending only
on t, uniform in u, dimension, allowed shift and finite-volume domain. -/
theorem liftedInterpolation_commutator_upper_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(8/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K)))) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (liftedInterpolationSymbolTop p t R e r u)) c ≤
      ENNReal.ofReal (liftedInterpolationTranslationConstant t*weylTerm Ω p*heatDeficit Ω p) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C : ℝ := liftedInterpolationTranslationConstant t*radialWeylDensity (n+K)
  let L := fun v : Ambient (n+K) => 1-Real.exp (-‖v‖^2/4)
  have hpositive : 0 < n+K := by omega
  have hL0 (v : Ambient (n+K)) : 0 ≤ L v := by
    have hh := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    dsimp [L]
    linarith only [hh]
  have hC : 0 ≤ C :=
    mul_nonneg (liftedInterpolationTranslationConstant_nonneg t) (radialWeylDensity_pos hpositive).le
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    exact Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hL0 v)]
      dsimp [L]
      linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C*heatDeficit Ω p)=
      ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hpositive hs hp hf]
    change ENNReal.ofReal (C*∫ v,L v ∂fourierIntensityMeasure Ω)=_
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Eventually.of_forall fun v => mul_nonneg hC (hL0 v))
  have ht (v : Ambient (n+K)) :
      (∫⁻ x,ENNReal.ofReal (‖liftedInterpolationSymbolTop p t R e r u (x+v)-
        liftedInterpolationSymbolTop p t R e r u x‖^2) ∂angularFrequencyMeasure (n+K)) ≤
      ENNReal.ofReal (C*L v) := by
    have hi := liftedInterpolationSymbol_translation_integral_uniform hn hK t R hR
      hscale hdim e he r v hr u hu0 hu1
    have hshift := (measurePreserving_add_right (angularFrequencyMeasure (n+K)) v).quasiMeasurePreserving.ae
      (liftedInterpolationSymbolTop_coeFn p t R e r u)
    have heq : (∫⁻ x,ENNReal.ofReal (‖liftedInterpolationSymbolTop p t R e r u (x+v)-
        liftedInterpolationSymbolTop p t R e r u x‖^2) ∂angularFrequencyMeasure (n+K))=
        ENNReal.ofReal (∫ x,(liftedInterpolationSymbol p t R e r u (x+v)-
          liftedInterpolationSymbol p t R e r u x)^2 ∂angularFrequencyMeasure (n+K)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi.1 (Eventually.of_forall fun x => sq_nonneg _)]
      apply lintegral_congr_ae
      filter_upwards [hshift,liftedInterpolationSymbolTop_coeFn p t R e r u] with x hx hx0
      rw [hx,hx0,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal hi.2
  have hm := mul_le_mul_right (lintegral_mono (μ := fourierIntensityMeasure Ω) ht) (volume Ω)
  rw [← hInt,← fourierMultiplierCommutator_energy_probability hs hp hf
    (liftedInterpolationSymbolTop p t R e r u) c] at hm
  have hV : ENNReal.ofReal (realVolume Ω)=volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  rw [← hV,← ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)] at hm
  have heq : realVolume Ω*(C*heatDeficit Ω p)=
      liftedInterpolationTranslationConstant t*weylTerm Ω p*heatDeficit Ω p := by
    dsimp [C,p]
    unfold weylTerm radialWeylDensity
    ring
  rwa [heq] at hm

end HighDimPolya

end
end

/-! ## The small weighted derivative of the interpolation

The logistic slope bound reduces the B derivative to a first-degree
radial envelope. Its product with the replacement therefore
uses the already proved fourth-degree shell. No new moment estimate is
assumed, and no dimension-dependent sup norm is used.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace

def liftedParameterFirstConstant (t : ℝ) : ℝ :=
  4+4*Real.exp (4*|t|)+4*liftedParameterLipschitzConstant t*liftedEnvelopeConstant t

lemma liftedParameterFirstConstant_pos (t : ℝ) : 0 < liftedParameterFirstConstant t := by
  unfold liftedParameterFirstConstant
  have hL := liftedParameterLipschitzConstant_pos t
  have hC := liftedEnvelopeConstant_pos t
  positivity

lemma liftedProfileParameterDerivative_first_envelope (t : ℝ)
    (B : {b : ℝ // 0 < b}) (hB : (1:ℝ)/2 ≤ B.val) (s : ℝ) :
    ‖liftedProfileParameterDerivative t B s‖ ≤
      liftedParameterFirstConstant t*Real.exp (4*max 1 B.val/profileRatio t)*
        radialShellEnvelope s := by
  let C := liftedParameterFirstConstant t
  have hC4 : 4 ≤ C := by
    dsimp [C,liftedParameterFirstConstant]
    have hL := liftedParameterLipschitzConstant_pos t
    have hE := liftedEnvelopeConstant_pos t
    nlinarith only [(Real.exp_pos (4*|t|)).le,mul_nonneg hL.le hE.le]
  have hCe : 4*Real.exp (4*|t|) ≤ C := by
    dsimp [C,liftedParameterFirstConstant]
    have hL := liftedParameterLipschitzConstant_pos t
    have hE := liftedEnvelopeConstant_pos t
    nlinarith only [mul_nonneg hL.le hE.le]
  have he1 : 1 ≤ Real.exp (4*max 1 B.val/profileRatio t) :=
    Real.one_le_exp_iff.mpr (div_nonneg (by positivity) (profileRatio_pos t).le)
  by_cases hb : B.val ≤ 1
  · rw [liftedProfileParameterDerivative,ite_eq_left hb]
    rw [norm_div,norm_mul,Real.norm_of_nonneg (profileSlope_pos _).le,
      Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg B.val)]
    have hb2 : 1/4 ≤ B.val^2 := by nlinarith only [hB]
    have hslope : profileSlope (t-s/B.val)/B.val^2 ≤ 4 :=
      (div_le_iff₀ (sq_pos_of_pos B.property)).mpr (by
        linarith only [(profileSlope_lt_one (t-s/B.val)).le,hb2])
    by_cases hs : s ≤ 0
    · have hh := mul_le_mul_of_nonneg_right hslope (abs_nonneg s)
      rw [div_mul_eq_mul_div] at hh
      have hCE := mul_le_mul_of_nonneg_left he1 (liftedParameterFirstConstant_pos t).le
      rw [mul_one] at hCE
      rw [radialShellEnvelope,max_eq_right hs,mul_zero,Real.exp_zero,mul_one]
      change profileSlope (t-s/B.val)*|s|/B.val^2 ≤ C*_*_
      have hm := mul_le_mul_of_nonneg_right (hC4.trans hCE) (show 0 ≤ 1+|s| by positivity)
      dsimp only [C]
      nlinarith only [hh,hm]
    · have hs0 := (lt_of_not_ge hs).le
      have harg : 4*(t-s/B.val) ≤ 4*|t|-4*s := by
        have hd : s ≤ s/B.val := (le_div_iff₀ B.property).mpr
          (mul_le_of_le_one_right hs0 hb)
        linarith only [hd,le_abs_self t]
      have hse := (profileSlope_le_exp (t-s/B.val)).trans (Real.exp_le_exp.mpr harg)
      have hdiv : profileSlope (t-s/B.val)/B.val^2 ≤
          4*Real.exp (4*|t|-4*s) :=
        (div_le_iff₀ (sq_pos_of_pos B.property)).mpr (by
          have hh := mul_le_mul_of_nonneg_left hb2 (Real.exp_pos (4*|t|-4*s)).le
          nlinarith only [hse,hh])
      have hh := mul_le_mul_of_nonneg_right hdiv (abs_nonneg s)
      rw [div_mul_eq_mul_div] at hh
      have hCE := mul_le_mul_of_nonneg_left he1 (liftedParameterFirstConstant_pos t).le
      rw [mul_one] at hCE
      have hm := mul_le_mul_of_nonneg_right (hCe.trans hCE)
        (mul_nonneg (show 0 ≤ 1+|s| by positivity) (Real.exp_pos (-4*s)).le)
      rw [radialShellEnvelope,max_eq_left hs0]
      rw [show 4*|t|-4*s=4*|t|+(-4*s) by ring,Real.exp_add] at hh
      dsimp only [C] at *
      nlinarith only [hh,hm,mul_nonneg
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Real.exp_pos (4*|t|)).le)
        (Real.exp_pos (-4*s)).le]
  · have hb1 := lt_of_not_ge hb
    have hh := extendedLargeLiftedProfile_derivative_norm t s hb1
    rw [extendedLargeLiftedProfile_eq t s ⟨B.val,hb1.le⟩] at hh
    rw [liftedProfileParameterDerivative,ite_eq_right hb]
    have hq := liftedProfile_radial_envelope t B hB s
    rw [liftedProfile,dite_eq_right hb] at hq
    have hm := mul_le_mul_of_nonneg_left hq
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (liftedParameterLipschitzConstant_pos t).le)
    apply hh.trans (hm.trans ?_)
    have hc : 4*liftedParameterLipschitzConstant t*liftedEnvelopeConstant t ≤ C := by
      dsimp [C,liftedParameterFirstConstant]
      linarith only [(Real.exp_pos (4*|t|)).le]
    have he := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right 1 B.val) (by norm_num : (0:ℝ) ≤ 4))
      (profileRatio_pos t).le)
    have hmul := mul_le_mul hc he (Real.exp_pos _).le
      (by positivity : 0 ≤ C)
    convert mul_le_mul_of_nonneg_right hmul (radialShellEnvelope_pos s).le using 1; ring

lemma liftedProfileSlope_norm_le_two (t : ℝ) (B : {b : ℝ // 0 < b})
    (hB : (1:ℝ)/2 ≤ B.val) (s : ℝ) :
    ‖liftedProfileSlope t B s‖ ≤ 2 := by
  by_cases hb : B.val ≤ 1
  · rw [liftedProfileSlope,ite_eq_left hb,smallLiftedProfileSlope,norm_div,norm_neg,
      Real.norm_of_nonneg (profileSlope_pos _).le,Real.norm_of_nonneg B.property.le]
    apply (div_le_iff₀ B.property).mpr
    linarith only [(profileSlope_lt_one (t-s/B.val)).le,hB]
  · rw [liftedProfileSlope,ite_eq_right hb,extendedLargeLiftedProfileSlope,
      largeProfileSlopeArgument,norm_div,norm_mul,norm_neg,
      Real.norm_of_nonneg (profile_pos t).le,Real.norm_of_nonneg (profileSlope_pos _).le,
      Real.norm_of_nonneg (profile_pos _).le]
    have hp : profile t ≤ profile (extendedLiftedParameter t B.val) :=
      strictMono_profile.monotone (liftedParameter_ge t ⟨max 1 B.val,le_max_left _ _⟩)
    apply (div_le_iff₀ (profile_pos _)).mpr
    have hh := mul_le_mul_of_nonneg_left (profileSlope_lt_one
      (extendedLiftedParameter t B.val-s)).le (profile_pos t).le
    nlinarith only [hh,hp,(profile_pos (extendedLiftedParameter t B.val)).le]

lemma liftedReplacementSymbol_first_envelope {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r x : Ambient d) :
    ‖liftedReplacementSymbol E t R e r x‖ ≤
      (2*liftedEnvelopeConstant t)*Real.exp
        (4*max 1 (gradientLiftWeight R e x)/profileRatio t)*
          radialShellEnvelope (‖x+r‖^2-E) := by
  let B := gradientLiftWeight R e x
  let s := ‖x+r‖^2-E
  have hq := liftedProfile_radial_envelope t
    ⟨B,gradientLiftWeight_pos R e x⟩ (gradientLiftWeight_half_le R e x) s
  have h1 := liftedProfile_radial_envelope t ⟨1,by norm_num⟩ (by norm_num) s
  simp only [liftedProfile,dite_eq_left (by norm_num : (1:ℝ) ≤ 1),
    smallLiftedProfile,div_one] at h1
  have hq' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right 1 B) (by norm_num : (0:ℝ) ≤ 4))
        (profileRatio_pos t).le)) (liftedEnvelopeConstant_pos t).le)
    (radialShellEnvelope_pos s).le
  have h1' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left 1 B) (by norm_num : (0:ℝ) ≤ 4))
        (profileRatio_pos t).le)) (liftedEnvelopeConstant_pos t).le)
    (radialShellEnvelope_pos s).le
  unfold liftedReplacementSymbol
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_of_nonneg (liftedTrialSymbol_pos E t R e r x).le,
    Real.norm_of_nonneg (profile_pos _).le]
  have hh := add_le_add (hq.trans hq') (h1.trans h1')
  convert hh using 1 <;> dsimp [B,s,liftedTrialSymbol]; ring

def liftedProductParameterConstant (t : ℝ) : ℝ :=
  4*(2*liftedEnvelopeConstant t*liftedParameterFirstConstant t)^2*
    Real.exp (8/profileRatio t)*retainedParameterMassConstant (16/profileRatio t+1)

lemma liftedProductParameterConstant_nonneg (t : ℝ) :
    0 ≤ liftedProductParameterConstant t :=
  mul_nonneg (by positivity) (retainedParameterMassConstant_nonneg _)

set_option maxHeartbeats 1500000 in
theorem liftedReplacement_parameter_product_integral {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) (hv : ‖v‖ ≤ 1) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    let B := fun x => gradientLiftWeight R e x
    let F := fun x => (liftedReplacementSymbol p t R e r x*
      liftedProfileParameterDerivative t ⟨B x,gradientLiftWeight_pos R e x⟩
        (‖x+r‖^2-p)*gradientLiftWeightDirection R e he x v)^2
    Integrable F (angularFrequencyMeasure (n+K)) ∧
    (∫ x,F x ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*liftedProductParameterConstant t/(K:ℝ) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let B := fun x => gradientLiftWeight R e x
  let s := fun x : Ambient (n+K) => ‖x+r‖^2-p
  let D := liftedReplacementSymbol p t R e r
  let P := fun x : Ambient (n+K) =>
    liftedProfileParameterDerivative t ⟨B x,gradientLiftWeight_pos R e x⟩ (s x)
  let b := fun x => gradientLiftWeightDirection R e he x v
  let A := 16/profileRatio t
  let C := 4*(2*liftedEnvelopeConstant t*liftedParameterFirstConstant t)^2*Real.exp (8/profileRatio t)
  let G := fun x : Ambient (n+K) =>
    (B x/(K:ℝ))*Real.exp (A*B x)*replacementShell (s x)
  let F := fun x => (D x*P x*b x)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hu := angular_retainedFrame_parameterWeight_bound hn hK A R
    (div_nonneg (by norm_num) (profileRatio_pos t).le) hR hscale hdim e he r hr
  have hGi : Integrable (fun x => C*G x) (angularFrequencyMeasure (n+K)) := hu.1.const_mul C
  have hFG (x : Ambient (n+K)) : F x ≤ C*G x := by
    have hD := liftedReplacementSymbol_first_envelope p t R e r x
    have hP := liftedProfileParameterDerivative_first_envelope t
      ⟨B x,gradientLiftWeight_pos R e x⟩ (gradientLiftWeight_half_le R e x) (s x)
    have hprod := mul_le_mul hD hP (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (liftedEnvelopeConstant_pos t).le)
        (Real.exp_pos _).le) (radialShellEnvelope_pos _).le)
    rw [← norm_mul] at hprod
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hprod 2
    rw [Real.norm_eq_abs,sq_abs] at hsq
    have hmax : max 1 (B x) ≤ B x+1/2 := by
      apply max_le
      · have hh := gradientLiftWeight_half_le R e x
        change 1/2 ≤ B x at hh
        linarith only [hh]
      · linarith
    have hexp : Real.exp (4*max 1 (B x)/profileRatio t)^4 ≤
        Real.exp (8/profileRatio t)*Real.exp (A*B x) := by
      rw [← Real.exp_natCast_mul,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmax (by norm_num : (0:ℝ) ≤ 16)) (profileRatio_pos t).le
      convert hh using 1 <;> dsimp [A] <;> ring
    have htail : (radialShellEnvelope (s x))^4 ≤ replacementShell (s x) := by
      unfold radialShellEnvelope replacementShell
      rw [mul_pow,← Real.exp_natCast_mul]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _ ) (by positivity)
      norm_num
      nlinarith only [le_max_right (s x) 0]
    have henvelope :
        ((2*liftedEnvelopeConstant t)*Real.exp
          (4*max 1 (B x)/profileRatio t)*radialShellEnvelope (s x)*
            (liftedParameterFirstConstant t*Real.exp
              (4*max 1 (B x)/profileRatio t)*radialShellEnvelope (s x)))^2 ≤
        (2*liftedEnvelopeConstant t*liftedParameterFirstConstant t)^2*
          (Real.exp (8/profileRatio t)*Real.exp (A*B x))*replacementShell (s x) := by
      have hh := mul_le_mul hexp htail (by positivity) (by positivity)
      have hm := mul_le_mul_of_nonneg_left hh
        (sq_nonneg (2*liftedEnvelopeConstant t*liftedParameterFirstConstant t))
      convert hm using 1 <;> ring
    have hb := gradientLiftWeightDirection_sq_bound hK R hR e he x v hv
    have hm := mul_le_mul (hsq.trans henvelope) hb (sq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) (replacementShell_pos _).le)
    convert hm using 1 <;> dsimp [F,C,G,D,P,b,s] <;> ring
  have hpm := measurable_liftedProfileParameterDerivative t
    (fun x => ⟨B x,gradientLiftWeight_pos R e x⟩) s
    (continuous_gradientLiftWeight R e).measurable (by dsimp [s]; fun_prop)
  have hbm : Measurable b := by dsimp [b,gradientLiftWeightDirection]; fun_prop
  have hFm : Measurable F :=
    (((continuous_liftedReplacementSymbol p t R e r).measurable.mul hpm).mul hbm).pow_const 2
  have hFi : Integrable F (angularFrequencyMeasure (n+K)) :=
    hGi.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hFG x)
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  rw [integral_const_mul]
  convert mul_le_mul_of_nonneg_left hu.2 hC using 1;
    dsimp [liftedProductParameterConstant,C,A]; ring

end HighDimPolya

end
end

/-! ## The replacement-weighted derivative of the g

This is the derivative needed for dot-g times exp(i beta g).
The radial contribution uses the small directional replacement moment;
the parameter contribution uses the small weighted product.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace

def liftedInterpolationDirection {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r x v : Ambient (n+K)) (u : ℝ) : ℝ :=
  -profileSlope (t-(‖x+r‖^2-E))*(2*⟪x+r,v⟫_ℝ)+
    u*liftedReplacementDirection E t R e he r x v

lemma liftedInterpolationDirection_smul {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r x v : Ambient (n+K)) (u a : ℝ) :
    liftedInterpolationDirection E t R e he r x (a • v) u=
      a*liftedInterpolationDirection E t R e he r x v u := by
  unfold liftedInterpolationDirection
  rw [liftedReplacementDirection_smul,inner_smul_right]
  ring

lemma measurable_liftedInterpolationDirection {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r v : Ambient (n+K)) (u : ℝ) :
    Measurable (fun x => liftedInterpolationDirection E t R e he r x v u) :=
  (((continuous_profileSlope.measurable.comp (by fun_prop)).neg).mul (by fun_prop)).add
    (measurable_const.mul (measurable_liftedReplacementDirection E t R e he r v))

lemma hasDerivAt_liftedInterpolation_line_at {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r x v : Ambient (n+K)) (u τ : ℝ)
    (hb : gradientLiftWeight R e (x+τ • v) ≠ 1) :
    HasDerivAt (fun σ => liftedInterpolationSymbol E t R e r u (x+σ • v))
      (liftedInterpolationDirection E t R e he r (x+τ • v) v u) τ := by
  have hs := ((((hasDerivAt_id τ).smul_const v).const_add x).add_const r).norm_sq.sub_const E
  have hq := (hasDerivAt_profile (t-(‖x+τ • v+r‖^2-E))).comp τ (hs.const_sub t)
  have hD := hasDerivAt_liftedReplacement_line_at E t R e he r x v τ hb
  convert hq.add (hD.const_mul u) using 1
  · rfl
  · simp only [id_eq,one_smul,liftedInterpolationDirection]
    ring

def liftedWeightedInterpolationConstant (t : ℝ) : ℝ :=
  2*liftedProductParameterConstant t+32*liftedDirectionalReplacementConstant t

lemma liftedWeightedInterpolationConstant_nonneg (t : ℝ) :
    0 ≤ liftedWeightedInterpolationConstant t :=
  add_nonneg (mul_nonneg (by norm_num) (liftedProductParameterConstant_nonneg t))
    (mul_nonneg (by norm_num) (liftedDirectionalReplacementConstant_nonneg t))

set_option maxHeartbeats 1500000 in
theorem liftedWeightedInterpolation_integral_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) (hv : ‖v‖ ≤ 1)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    Integrable (fun x => (liftedReplacementSymbol p t R e r x*
      liftedInterpolationDirection p t R e he r x v u)^2) (angularFrequencyMeasure (n+K)) ∧
    (∫ x,(liftedReplacementSymbol p t R e r x*
      liftedInterpolationDirection p t R e he r x v u)^2 ∂angularFrequencyMeasure (n+K)) ≤
        radialWeylDensity (n+K)*liftedWeightedInterpolationConstant t/(K:ℝ) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let B := fun x => gradientLiftWeight R e x
  let s := fun x : Ambient (n+K) => ‖x+r‖^2-p
  let D := liftedReplacementSymbol p t R e r
  let P := fun x : Ambient (n+K) => liftedProfileParameterDerivative t
    ⟨B x,gradientLiftWeight_pos R e x⟩ (s x)*gradientLiftWeightDirection R e he x v
  let S := fun x : Ambient (n+K) => liftedProfileSlope t
    ⟨B x,gradientLiftWeight_pos R e x⟩ (s x)+profileSlope (t-s x)
  let J := fun x : Ambient (n+K) => ⟪x+r,v⟫_ℝ
  let H := fun x => (‖D x‖+‖S x‖)^2*(1+J x^2)
  let F := fun x => (D x*liftedInterpolationDirection p t R e he r x v u)^2
  let G := fun x => 2*(D x*P x)^2+32*H x
  have hscale' : 64 ≤ (K:ℝ)*profileRatio t := by
    have hh : 8*(8/profileRatio t) ≤ (K:ℝ) := by
      have hd : 8/profileRatio t ≤ 16/profileRatio t :=
        div_le_div_of_nonneg_right (by norm_num) (profileRatio_pos t).le
      linarith only [hd,hscale]
    rw [← mul_div_assoc] at hh
    have h := (div_le_iff₀ (profileRatio_pos t)).mp hh
    norm_num at h
    exact h
  have hpar := liftedReplacement_parameter_product_integral hn hK t R hR hscale hdim e he r v hr hv
  have hdir := liftedTrialSymbol_directional_replacement_integral_uniform hn hK t R hR
    hscale' hdim e he r v hr hv
  dsimp only at hpar hdir
  simp_rw [(hasDerivAt_liftedProfile t
    ⟨gradientLiftWeight R e _,gradientLiftWeight_pos R e _⟩ _).deriv] at hdir
  have hPi : Integrable (fun x => (D x*P x)^2) (angularFrequencyMeasure (n+K)) := by
    convert hpar.1 using 1
    funext x
    dsimp [D,P]
    ring
  have hHi : Integrable H (angularFrequencyMeasure (n+K)) := hdir.1
  have hGi : Integrable G (angularFrequencyMeasure (n+K)) :=
    (hPi.const_mul 2).add (hHi.const_mul 32)
  have hu2 : u^2 ≤ 1 := by nlinarith only [hu0,hu1]
  have hFG (x : Ambient (n+K)) : F x ≤ G x := by
    let T := (1-u)*(-profileSlope (t-s x))+
      u*liftedProfileSlope t ⟨B x,gradientLiftWeight_pos R e x⟩ (s x)
    have hT : ‖T‖ ≤ 2 := by
      have hb := liftedProfileSlope_norm_le_two t
        ⟨B x,gradientLiftWeight_pos R e x⟩ (gradientLiftWeight_half_le R e x) (s x)
      have hq : ‖-profileSlope (t-s x)‖ ≤ 1 := by
        rw [norm_neg,Real.norm_of_nonneg (profileSlope_pos _).le]
        exact (profileSlope_lt_one _).le
      have hh := norm_add_le ((1-u)*(-profileSlope (t-s x)))
        (u*liftedProfileSlope t ⟨B x,gradientLiftWeight_pos R e x⟩ (s x))
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr hu1),
        Real.norm_of_nonneg hu0] at hh
      have hm := add_le_add (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hu1))
        (mul_le_mul_of_nonneg_left hb hu0)
      exact hh.trans (hm.trans (by linarith only [hu1]))
    have hT2 : T^2 ≤ 4 := by
      have hh := pow_le_pow_left₀ (norm_nonneg T) hT 2
      norm_num only [Real.norm_eq_abs,sq_abs] at hh
      exact hh
    have hD2 : (D x)^2 ≤ (‖D x‖+‖S x‖)^2 := by
      have hh := pow_le_pow_left₀ (norm_nonneg (D x))
        (le_add_of_nonneg_right (norm_nonneg (S x))) 2
      simpa only [Real.norm_eq_abs,sq_abs] using hh
    have hDJ : (D x)^2*(J x)^2 ≤ H x := by
      exact mul_le_mul hD2 (by linarith : (J x)^2 ≤ 1+(J x)^2)
        (sq_nonneg _) (sq_nonneg _)
    have hTJ := mul_le_mul_of_nonneg_right hT2
      (mul_nonneg (sq_nonneg (D x)) (sq_nonneg (J x)))
    have hUP := mul_le_mul_of_nonneg_right hu2 (sq_nonneg (D x*P x))
    have heq : liftedInterpolationDirection p t R e he r x v u=u*P x+T*(2*J x) := by
      dsimp [liftedInterpolationDirection,liftedReplacementDirection,liftedTrialSymbolDirection,
        P,T,J,B,s]
      ring
    dsimp only [F,G]
    rw [heq]
    nlinarith only [hDJ,hTJ,hUP,sq_nonneg (D x*(u*P x-T*(2*J x)))]
  have hFm : Measurable F := ((continuous_liftedReplacementSymbol p t R e r).measurable.mul
    (measurable_liftedInterpolationDirection p t R e he r v u)).pow_const 2
  have hFi : Integrable F (angularFrequencyMeasure (n+K)) :=
    hGi.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hFG x)
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  change (∫ x,2*(D x*P x)^2+32*H x ∂angularFrequencyMeasure (n+K)) ≤ _
  rw [integral_add (hPi.const_mul _) (hHi.const_mul _),integral_const_mul,integral_const_mul]
  have hpar' : (∫ x,(D x*P x)^2 ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*liftedProductParameterConstant t/(K:ℝ) := by
    convert hpar.2 using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp [D,P]; ring
  have hdir' : (∫ x,H x ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*liftedDirectionalReplacementConstant t/(K:ℝ) := hdir.2
  have hh := add_le_add (mul_le_mul_of_nonneg_left hpar' (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hdir' (by norm_num : (0:ℝ) ≤ 32))
  convert hh using 1; dsimp [liftedWeightedInterpolationConstant]; ring

set_option maxHeartbeats 1500000 in
theorem liftedWeightedInterpolation_integral_all_vectors {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    Integrable (fun x => (liftedReplacementSymbol p t R e r x*
      liftedInterpolationDirection p t R e he r x v u)^2) (angularFrequencyMeasure (n+K)) ∧
    (∫ x,(liftedReplacementSymbol p t R e r x*
      liftedInterpolationDirection p t R e he r x v u)^2 ∂angularFrequencyMeasure (n+K)) ≤
        ‖v‖^2*(radialWeylDensity (n+K)*liftedWeightedInterpolationConstant t/(K:ℝ)) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  by_cases hv : v=0
  · subst v
    have hz (x : Ambient (n+K)) : liftedInterpolationDirection p t R e he r x 0 u=0 := by
      simpa only [zero_smul,zero_mul] using
        liftedInterpolationDirection_smul p t R e he r x 0 u 0
    dsimp only [p] at hz
    simp only [hz,mul_zero,zero_pow (by norm_num : 2 ≠ 0),norm_zero,zero_mul,
      integral_zero,le_refl,and_true]
    exact integrable_zero _ _ _
  · let w : Ambient (n+K) := ‖v‖⁻¹ • v
    have hw : ‖w‖ ≤ 1 := (norm_smul_inv_norm hv).le
    have hvec : ‖v‖ • w=v := by
      dsimp [w]
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]
    have hh := liftedWeightedInterpolation_integral_uniform hn hK t R hR hscale hdim
      e he r w hr hw u hu0 hu1
    dsimp only at hh
    have heq : (fun x => (liftedReplacementSymbol p t R e r x*
        liftedInterpolationDirection p t R e he r x v u)^2)=
        fun x => ‖v‖^2*(liftedReplacementSymbol p t R e r x*
          liftedInterpolationDirection p t R e he r x w u)^2 := by
      funext x
      conv_lhs => rw [← hvec,liftedInterpolationDirection_smul]
      ring
    rw [heq]
    refine ⟨hh.1.const_mul _,?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hh.2 (sq_nonneg _)

end HighDimPolya

end
end

/-! ## Derivative energy of dot g exp(i beta g)

Both real factors are the shifted symbols. The weighted derivative
estimate is consumed with the replacement derivative before integration.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace

def liftedPhaseSymbol {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u β : ℝ) (x : Ambient d) : ℂ :=
  (liftedReplacementSymbol E t R e r x : ℂ)*
    Complex.exp ((β*liftedInterpolationSymbol E t R e r u x : ℝ)*Complex.I)

lemma continuous_liftedPhaseSymbol {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u β : ℝ) :
    Continuous (liftedPhaseSymbol E t R e r u β) :=
  (Complex.continuous_ofReal.comp (continuous_liftedReplacementSymbol E t R e r)).mul
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_liftedInterpolationSymbol E t R e r u))).mul
          continuous_const))

lemma norm_liftedPhaseSymbol {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u β : ℝ) (x : Ambient d) :
    ‖liftedPhaseSymbol E t R e r u β x‖=‖liftedReplacementSymbol E t R e r x‖ := by
  rw [liftedPhaseSymbol,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real]

def liftedPhaseDirection {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r x v : Ambient (n+K)) (u β : ℝ) : ℂ :=
  ((liftedReplacementDirection E t R e he r x v : ℂ)+
    (β*liftedReplacementSymbol E t R e r x*
      liftedInterpolationDirection E t R e he r x v u : ℝ)*Complex.I)*
    Complex.exp ((β*liftedInterpolationSymbol E t R e r u x : ℝ)*Complex.I)

lemma measurable_liftedPhaseDirection {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r v : Ambient (n+K)) (u β : ℝ) :
    Measurable (fun x => liftedPhaseDirection E t R e he r x v u β) := by
  have hD := measurable_liftedReplacementDirection E t R e he r v
  have hG := measurable_liftedInterpolationDirection E t R e he r v u
  have hq := (continuous_liftedReplacementSymbol E t R e r).measurable
  have hg := (continuous_liftedInterpolationSymbol E t R e r u).measurable
  exact ((Complex.continuous_ofReal.measurable.comp hD).add
    ((Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul hq).mul hG)).mul measurable_const)).mul
        (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul hg)).mul measurable_const))

lemma hasDerivAt_liftedPhase_line_at {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r x v : Ambient (n+K)) (u β τ : ℝ)
    (hb : gradientLiftWeight R e (x+τ • v) ≠ 1) :
    HasDerivAt (fun σ => liftedPhaseSymbol E t R e r u β (x+σ • v))
      (liftedPhaseDirection E t R e he r (x+τ • v) v u β) τ := by
  have hD := (hasDerivAt_liftedReplacement_line_at E t R e he r x v τ hb).ofReal_comp
  have hG := ((hasDerivAt_liftedInterpolation_line_at E t R e he r x v u τ hb).const_mul β).ofReal_comp
  have hh := hD.mul ((hG.mul_const Complex.I).cexp)
  convert hh using 1
  · rfl
  · unfold liftedPhaseDirection
    push_cast
    ring

lemma liftedPhaseDirection_sq_bound {n K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r x v : Ambient (n+K)) (u β : ℝ) :
    ‖liftedPhaseDirection E t R e he r x v u β‖^2 ≤
      2*(liftedReplacementDirection E t R e he r x v)^2+
        2*β^2*(liftedReplacementSymbol E t R e r x*
          liftedInterpolationDirection E t R e he r x v u)^2 := by
  unfold liftedPhaseDirection
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  have hh := norm_add_le (liftedReplacementDirection E t R e he r x v : ℂ)
    ((β*liftedReplacementSymbol E t R e r x*
      liftedInterpolationDirection E t R e he r x v u : ℝ)*Complex.I)
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real] at hh
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hs
  nlinarith only [hs,sq_abs (liftedReplacementDirection E t R e he r x v),
    sq_abs (β*liftedReplacementSymbol E t R e r x*
      liftedInterpolationDirection E t R e he r x v u),
    sq_nonneg (|liftedReplacementDirection E t R e he r x v|-
      |β*liftedReplacementSymbol E t R e r x*
        liftedInterpolationDirection E t R e he r x v u|)]

def liftedPhaseDirectionConstant (t β : ℝ) : ℝ :=
  2*liftedFullDirectionConstant t+2*β^2*liftedWeightedInterpolationConstant t

lemma liftedPhaseDirectionConstant_nonneg (t β : ℝ) :
    0 ≤ liftedPhaseDirectionConstant t β :=
  add_nonneg (mul_nonneg (by norm_num) (liftedFullDirectionConstant_nonneg t))
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg β))
      (liftedWeightedInterpolationConstant_nonneg t))

set_option maxHeartbeats 1500000 in
theorem liftedPhaseDirection_integral_all_vectors {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u β : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    Integrable (fun x => ‖liftedPhaseDirection p t R e he r x v u β‖^2)
      (angularFrequencyMeasure (n+K)) ∧
    (∫ x,‖liftedPhaseDirection p t R e he r x v u β‖^2
      ∂angularFrequencyMeasure (n+K)) ≤
        ‖v‖^2*(radialWeylDensity (n+K)*liftedPhaseDirectionConstant t β/(K:ℝ)) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let μ := angularFrequencyMeasure (n+K)
  let F := fun x => ‖liftedPhaseDirection p t R e he r x v u β‖^2
  let G := fun x => 2*(liftedReplacementDirection p t R e he r x v)^2+
    2*β^2*(liftedReplacementSymbol p t R e r x*
      liftedInterpolationDirection p t R e he r x v u)^2
  have hscale' : 8*(8/profileRatio t+1) ≤ (K:ℝ) := by
    have hh := div_le_div_of_nonneg_right (by norm_num : (8:ℝ) ≤ 16) (profileRatio_pos t).le
    linarith only [hh,hscale]
  have hD := liftedReplacementDirection_integral_all_vectors hn hK t R hR hscale'
    hdim e he r v hr
  have hDG := liftedWeightedInterpolation_integral_all_vectors hn hK t R hR hscale
    hdim e he r v hr u hu0 hu1
  have hGi : Integrable G μ := (hD.1.const_mul 2).add (hDG.1.const_mul (2*β^2))
  have hFG (x : Ambient (n+K)) : F x ≤ G x := liftedPhaseDirection_sq_bound p t R e he r x v u β
  have hFi : Integrable F μ :=
    hGi.mono' ((measurable_liftedPhaseDirection p t R e he r v u β).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hFG x)
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  change (∫ x,2*(liftedReplacementDirection p t R e he r x v)^2+
    2*β^2*(liftedReplacementSymbol p t R e r x*
      liftedInterpolationDirection p t R e he r x v u)^2 ∂μ) ≤ _
  rw [integral_add (hD.1.const_mul _) (hDG.1.const_mul _),integral_const_mul,integral_const_mul]
  have hh := add_le_add (mul_le_mul_of_nonneg_left hD.2 (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hDG.2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg β)))
  convert hh using 1; dsimp [liftedPhaseDirectionConstant]; ring

end HighDimPolya

end
end

/-! ## The complex phase along lines crossing B=1

The finite exceptional set is removed by interval splitting. If the
retained direction vanishes at B=1, dot g and the phase symbol are zero
along the whole line. Almost everywhere differentiability alone is not
used as a fundamental theorem hypothesis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace

theorem complex_integral_eq_sub_of_hasDerivAt_off_finset
    {f f' : ℝ → ℂ} (S : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ S → HasDerivAt f (f' x) x)
    (hi : IntervalIntegrable f' volume a b) :
    (∫ x in a..b,f' x)=f b-f a := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
        (fun x hx => hd x hx (by simp)) hi
  | @insert c S hcs ih =>
      by_cases hci : c ∈ Ioo a b
      · have hac : a ≤ c := hci.1.le
        have hcb : c ≤ b := hci.2.le
        have hl : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb
        have hr : Icc c b ⊆ Icc a b := Icc_subset_Icc hac le_rfl
        have hil : IntervalIntegrable f' volume a c := hi.mono_set (by
          simpa only [uIcc_of_le hab,uIcc_of_le hac] using hl)
        have hir : IntervalIntegrable f' volume c b := hi.mono_set (by
          simpa only [uIcc_of_le hab,uIcc_of_le hcb] using hr)
        have hdl : ∀ x ∈ Ioo a c,x ∉ S → HasDerivAt f (f' x) x := by
          intro x hx hxS
          apply hd x ⟨hx.1,hx.2.trans hci.2⟩
          simp only [Finset.mem_insert,not_or]
          exact ⟨ne_of_lt hx.2,hxS⟩
        have hdr : ∀ x ∈ Ioo c b,x ∉ S → HasDerivAt f (f' x) x := by
          intro x hx hxS
          apply hd x ⟨hci.1.trans hx.1,hx.2⟩
          simp only [Finset.mem_insert,not_or]
          exact ⟨ne_of_gt hx.1,hxS⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals hil hir,
          ih hac (hc.mono hl) hdl hil,ih hcb (hc.mono hr) hdr hir]
        ring
      · apply ih hab hc _ hi
        intro x hx hxS
        apply hd x hx
        simp only [Finset.mem_insert,not_or]
        exact ⟨fun h => hci (h ▸ hx),hxS⟩

theorem unitInterval_norm_integral_sq_le {f : ℝ → ℂ}
    (hi : IntervalIntegrable f volume 0 1)
    (hi2 : IntervalIntegrable (fun x => ‖f x‖^2) volume 0 1) :
    ‖∫ x in (0:ℝ)..1,f x‖^2 ≤ ∫ x in (0:ℝ)..1,‖f x‖^2 := by
  have hn := intervalIntegral.norm_integral_le_integral_norm
    (f := f) (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (unitInterval_integral_sq_le hi.norm hi2)

theorem liftedPhase_line_integral {n K : ℕ} (E t R : ℝ) (hR : R ≠ 0)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (r x v : Ambient (n+K)) (u β : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable
      (fun τ => liftedPhaseDirection E t R e he r (x+τ • v) v u β) volume a b) :
    (∫ τ in a..b,liftedPhaseDirection E t R e he r (x+τ • v) v u β)=
      liftedPhaseSymbol E t R e r u β (x+b • v)-
        liftedPhaseSymbol E t R e r u β (x+a • v) := by
  classical
  have hc : Continuous (fun τ : ℝ => liftedPhaseSymbol E t R e r u β (x+τ • v)) :=
    (continuous_liftedPhaseSymbol E t R e r u β).comp (by fun_prop)
  by_cases hv : (retainedFrameSplit e he v).1=0
  · have hB (τ : ℝ) : gradientLiftWeight R e (x+τ • v)=gradientLiftWeight R e x := by
      rw [gradientLiftWeight_eq_frame R e he,gradientLiftWeight_eq_frame R e he]
      simp [map_add,hv]
    by_cases hb : gradientLiftWeight R e x=1
    · have hz := liftedReplacement_line_constant_boundary E t R e he r x v hv hb
      have hD (τ : ℝ) : liftedReplacementDirection E t R e he r (x+τ • v) v=0 := by
        unfold liftedReplacementDirection liftedTrialSymbolDirection gradientLiftWeightDirection
        simp only [hv,inner_zero_right,zero_div,mul_zero,zero_add]
        simp [hB τ,hb,liftedProfileSlope,smallLiftedProfileSlope]
      simp only [liftedPhaseDirection,hD,congrFun hz,mul_zero,zero_mul,Complex.ofReal_zero,
        zero_add,intervalIntegral.integral_zero,liftedPhaseSymbol,sub_self]
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc.continuousOn
        (fun τ _ => hasDerivAt_liftedPhase_line_at E t R e he r x v u β τ
          (by rw [hB τ]; exact hb)) hi
  · let S := (gradientLiftWeight_line_boundary_finite R hR e he x v hv).toFinset
    apply complex_integral_eq_sub_of_hasDerivAt_off_finset S hab hc.continuousOn _ hi
    intro τ hτ hτS
    apply hasDerivAt_liftedPhase_line_at E t R e he r x v u β τ
    simpa only [S,Finite.mem_toFinset,mem_ofPred_eq] using hτS

end HighDimPolya

end
end

/-! ## Small translation energy of the complex phase

The phase derivative is integrated with Fubini and the proved
line fundamental theorem. The large-displacement estimate uses only
the replacement mass, since the exponential has norm one.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace

set_option maxHeartbeats 1500000 in
theorem liftedPhaseSymbol_translation_integral_small {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u β : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    Integrable (fun x => ‖liftedPhaseSymbol p t R e r u β (x+v)-
      liftedPhaseSymbol p t R e r u β x‖^2) (angularFrequencyMeasure (n+K)) ∧
    (∫ x,‖liftedPhaseSymbol p t R e r u β (x+v)-
      liftedPhaseSymbol p t R e r u β x‖^2 ∂angularFrequencyMeasure (n+K)) ≤
        ‖v‖^2*(radialWeylDensity (n+K)*liftedPhaseDirectionConstant t β/(K:ℝ)) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let μ := angularFrequencyMeasure (n+K)
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let D := fun x : Ambient (n+K) => liftedPhaseDirection p t R e he r x v u β
  let H := fun q : ℝ × Ambient (n+K) => ‖D (q.2+q.1 • v)‖^2
  let F := fun x => ‖liftedPhaseSymbol p t R e r u β (x+v)-
    liftedPhaseSymbol p t R e r u β x‖^2
  have hD := liftedPhaseDirection_integral_all_vectors hn hK t R hR hscale hdim
    e he r v hr u β hu0 hu1
  have hDm : Measurable D := measurable_liftedPhaseDirection p t R e he r v u β
  have hHm : Measurable H :=
    (hDm.comp (measurable_snd.add (measurable_fst.smul measurable_const))).norm.pow_const 2
  have hshift (τ : ℝ) : (∫ x,‖H (τ,x)‖ ∂μ)=(∫ x,‖D x‖^2 ∂μ) := by
    simp only [H,Real.norm_of_nonneg (sq_nonneg _)]
    exact integral_add_right_eq_self (fun x => ‖D x‖^2) (τ • v)
  have hHi : Integrable H (ν.prod μ) := by
    apply (integrable_prod_iff hHm.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun τ => hD.1.comp_add_right (τ • v)
    · simpa only [hshift] using
        (integrable_const (∫ x,‖D x‖^2 ∂μ) : Integrable _ ν)
  have hG : Integrable (fun x => ∫ τ,H (τ,x) ∂ν) μ := hHi.integral_prod_right
  have hFm : Measurable F :=
    (((continuous_liftedPhaseSymbol p t R e r u β).measurable.comp
      (measurable_id.add measurable_const)).sub
        (continuous_liftedPhaseSymbol p t R e r u β).measurable).norm.pow_const 2
  have hFG : ∀ᵐ x ∂μ,F x ≤ ∫ τ,H (τ,x) ∂ν := by
    filter_upwards [hHi.prod_left_ae] with x hx
    have hd : Integrable (fun τ => D (x+τ • v)) ν :=
      (hx.add (integrable_const 1)).mono'
        ((hDm.comp (measurable_const.add (measurable_id.smul measurable_const))).aestronglyMeasurable)
        (Eventually.of_forall fun τ => by
          change ‖D (x+τ • v)‖ ≤ ‖D (x+τ • v)‖^2+1
          nlinarith only [sq_nonneg (‖D (x+τ • v)‖-1/2)])
    have hdi : IntervalIntegrable (fun τ => D (x+τ • v)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hd
    have hdi2 : IntervalIntegrable (fun τ => ‖D (x+τ • v)‖^2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hx
    have hR0 : R ≠ 0 := by
      intro hz
      rw [hz] at hR
      have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      nlinarith only [hR,hk]
    have hFTC := liftedPhase_line_integral p t R hR0 e he r x v u β
      (by norm_num : (0:ℝ) ≤ 1) hdi
    simp only [one_smul,zero_smul,add_zero] at hFTC
    have hh := unitInterval_norm_integral_sq_le hdi hdi2
    rw [hFTC] at hh
    simpa only [F,H,ν,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using hh
  have hFi : Integrable F μ := hG.mono' hFm.aestronglyMeasurable (hFG.mono fun x hx => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx)
  refine ⟨hFi,(integral_mono_ae hFi hG hFG).trans ?_⟩
  have heq : (∫ x,∫ τ,H (τ,x) ∂ν ∂μ)=(∫ x,‖D x‖^2 ∂μ) := by
    rw [← integral_prod_symm H hHi,integral_prod H hHi]
    have hpoint (τ : ℝ) : (∫ x,H (τ,x) ∂μ)=(∫ x,‖D x‖^2 ∂μ) := by
      dsimp only [H]
      exact integral_add_right_eq_self (fun x => ‖D x‖^2) (τ • v)
    simp only [hpoint]
    simp [ν,measureReal_def,Real.volume_Ioc]
  rw [heq]
  exact hD.2

set_option maxHeartbeats 1500000 in
lemma liftedReplacementSymbol_sq_integral {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 64 ≤ (K:ℝ)*profileRatio t) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ)) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    Integrable (fun x => (liftedReplacementSymbol p t R e r x)^2) (angularFrequencyMeasure (n+K)) ∧
    (∫ x,(liftedReplacementSymbol p t R e r x)^2 ∂angularFrequencyMeasure (n+K)) ≤
      radialWeylDensity (n+K)*liftedReplacementIntegralConstant t/(K:ℝ) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let μ := angularFrequencyMeasure (n+K)
  let D := liftedReplacementSymbol p t R e r
  let G := fun x => (‖D x‖+‖deriv (liftedProfile t
    ⟨gradientLiftWeight R e x,gradientLiftWeight_pos R e x⟩) (‖x+r‖^2-p)+
      profileSlope (t-(‖x+r‖^2-p))‖)^2
  have hg := liftedTrialSymbol_replacement_integral_uniform hn hK t R hR hscale hdim e he r hr
  have hDG (x : Ambient (n+K)) : (D x)^2 ≤ G x := by
    have hh := pow_le_pow_left₀ (norm_nonneg (D x))
      (le_add_of_nonneg_right (norm_nonneg
        (deriv (liftedProfile t ⟨gradientLiftWeight R e x,gradientLiftWeight_pos R e x⟩)
          (‖x+r‖^2-p)+profileSlope (t-(‖x+r‖^2-p))))) 2
    simpa only [G,Real.norm_eq_abs,sq_abs] using hh
  have hi : Integrable (fun x => (D x)^2) μ :=
    hg.1.mono' ((continuous_liftedReplacementSymbol p t R e r).measurable.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hDG x)
  exact ⟨hi,(integral_mono hi hg.1 hDG).trans hg.2⟩

def liftedPhaseTranslationConstant (t β : ℝ) : ℝ :=
  liftedPhaseDirectionConstant t β+4*liftedReplacementIntegralConstant t

lemma liftedPhaseTranslationConstant_nonneg (t β : ℝ) :
    0 ≤ liftedPhaseTranslationConstant t β :=
  add_nonneg (liftedPhaseDirectionConstant_nonneg t β)
    (mul_nonneg (by norm_num) (liftedReplacementIntegralConstant_nonneg t))

set_option maxHeartbeats 1500000 in
theorem liftedPhaseSymbol_translation_integral_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r v : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u β : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    (∫ x,‖liftedPhaseSymbol p t R e r u β (x+v)-
      liftedPhaseSymbol p t R e r u β x‖^2 ∂angularFrequencyMeasure (n+K)) ≤
        5*(radialWeylDensity (n+K)*liftedPhaseTranslationConstant t β/(K:ℝ))*
          (1-Real.exp (-‖v‖^2/4)) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let μ := angularFrequencyMeasure (n+K)
  let q := liftedPhaseSymbol p t R e r u β
  let D := liftedReplacementSymbol p t R e r
  have hsmall := liftedPhaseSymbol_translation_integral_small hn hK t R hR hscale hdim
    e he r v hr u β hu0 hu1
  have hscale' : 64 ≤ (K:ℝ)*profileRatio t := by
    have hh : 8*(8/profileRatio t) ≤ (K:ℝ) := by
      have hd := div_le_div_of_nonneg_right (by norm_num : (8:ℝ) ≤ 16) (profileRatio_pos t).le
      linarith only [hd,hscale]
    rw [← mul_div_assoc] at hh
    have h := (div_le_iff₀ (profileRatio_pos t)).mp hh
    norm_num at h
    exact h
  have hmass := liftedReplacementSymbol_sq_integral hn hK t R hR hscale' hdim e he r hr
  have hqt := hmass.1.comp_add_right v
  have hlarge : (∫ x,‖q (x+v)-q x‖^2 ∂μ) ≤
      4*(radialWeylDensity (n+K)*liftedReplacementIntegralConstant t/(K:ℝ)) := by
    have hbound (x : Ambient (n+K)) : ‖q (x+v)-q x‖^2 ≤ 2*(D (x+v))^2+2*(D x)^2 := by
      have hh := norm_sub_le (q (x+v)) (q x)
      rw [norm_liftedPhaseSymbol,norm_liftedPhaseSymbol] at hh
      have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
      rw [Real.norm_eq_abs,Real.norm_eq_abs] at hs
      nlinarith only [hs,sq_abs (D (x+v)),sq_abs (D x),
        sq_nonneg (|D (x+v)|-|D x|)]
    have hh := integral_mono hsmall.1 ((hqt.const_mul 2).add (hmass.1.const_mul 2)) hbound
    change (∫ x,‖q (x+v)-q x‖^2 ∂μ) ≤ ∫ x,2*(D (x+v))^2+2*(D x)^2 ∂μ at hh
    rw [integral_add (hqt.const_mul 2) (hmass.1.const_mul 2),
      integral_const_mul,integral_const_mul,integral_add_right_eq_self
        (fun x => (D x)^2) v (μ := μ)] at hh
    have hm : (∫ x,(D x)^2 ∂μ) ≤
      radialWeylDensity (n+K)*liftedReplacementIntegralConstant t/(K:ℝ) := hmass.2
    nlinarith only [hh,hm]
  let C := radialWeylDensity (n+K)*liftedPhaseTranslationConstant t β/(K:ℝ)
  have hw := (radialWeylDensity_pos (show 0 < n+K by omega)).le
  have hC : 0 ≤ C := div_nonneg
    (mul_nonneg hw (liftedPhaseTranslationConstant_nonneg t β)) (Nat.cast_nonneg K)
  have hfull : radialWeylDensity (n+K)*liftedPhaseDirectionConstant t β/(K:ℝ) ≤ C := by
    dsimp [C,liftedPhaseTranslationConstant]
    gcongr
    exact le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (liftedReplacementIntegralConstant_nonneg t))
  have hmassC : 4*(radialWeylDensity (n+K)*liftedReplacementIntegralConstant t/(K:ℝ)) ≤ C := by
    dsimp [C,liftedPhaseTranslationConstant]
    rw [mul_add,add_div]
    have hh : 0 ≤ radialWeylDensity (n+K)*liftedPhaseDirectionConstant t β/(K:ℝ) :=
      div_nonneg (mul_nonneg hw (liftedPhaseDirectionConstant_nonneg t β)) (Nat.cast_nonneg K)
    rw [show radialWeylDensity (n+K)*(4*liftedReplacementIntegralConstant t)/(K:ℝ)=
      4*(radialWeylDensity (n+K)*liftedReplacementIntegralConstant t/(K:ℝ)) by ring]
    linarith only [hh]
  have hm : (∫ x,‖q (x+v)-q x‖^2 ∂μ) ≤ C*min 1 (‖v‖^2) := by
    by_cases hv : ‖v‖^2 ≤ 1
    · rw [min_eq_right hv]
      exact hsmall.2.trans ((mul_le_mul_of_nonneg_left hfull (sq_nonneg ‖v‖)).trans_eq
        (mul_comm _ _))
    · rw [min_eq_left (le_of_not_ge hv),mul_one]
      exact hlarge.trans hmassC
  have hh := mul_le_mul_of_nonneg_left (min_one_le_gaussianLoss (sq_nonneg ‖v‖)) hC
  exact hm.trans (by convert hh using 1; dsimp [C]; ring)

end HighDimPolya

end
end

/-! ## The manuscript's small phase commutator

The multiplier is dot g exp(i beta g), not an arbitrary replacement
representative. The translation estimate is integrated against
the exact Fourier-intensity probability measure of every finite-volume
measurable domain. The result has the manuscript’s quadratic beta cost.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real InnerProductSpace ENNReal

lemma liftedPhaseSymbol_memLp_top {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u β : ℝ) :
    MemLp (liftedPhaseSymbol E t R e r u β) ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound (continuous_liftedPhaseSymbol E t R e r u β).aestronglyMeasurable
    (profile (t+2*|E|)+profile t+|E|+profile (t+E))
  apply Eventually.of_forall
  intro x
  rw [norm_liftedPhaseSymbol]
  unfold liftedReplacementSymbol
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_of_nonneg (liftedTrialSymbol_pos E t R e r x).le,
    Real.norm_of_nonneg (profile_pos _).le]
  exact add_le_add (liftedTrialSymbol_bound E t R e r x)
    (strictMono_profile.monotone (by nlinarith only [sq_nonneg ‖x+r‖]))

def liftedPhaseSymbolTop {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u β : ℝ) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (liftedPhaseSymbol_memLp_top E t R e r u β).toLp _

lemma liftedPhaseSymbolTop_coeFn {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (u β : ℝ) :
    (liftedPhaseSymbolTop E t R e r u β : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      liftedPhaseSymbol E t R e r u β :=
  MemLp.coeFn_toLp _

set_option maxHeartbeats 1500000 in
theorem liftedPhase_commutator_upper {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u β : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K)))) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (liftedPhaseSymbolTop p t R e r u β)) c ≤
      ENNReal.ofReal (5*liftedPhaseTranslationConstant t β/(K:ℝ)*weylTerm Ω p*heatDeficit Ω p) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C : ℝ := 5*(radialWeylDensity (n+K)*liftedPhaseTranslationConstant t β/(K:ℝ))
  let L := fun v : Ambient (n+K) => 1-Real.exp (-‖v‖^2/4)
  have hpositive : 0 < n+K := by omega
  have hL0 (v : Ambient (n+K)) : 0 ≤ L v := by
    have hh := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    dsimp [L]
    linarith only [hh]
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by norm_num) (div_nonneg
      (mul_nonneg (radialWeylDensity_pos hpositive).le (liftedPhaseTranslationConstant_nonneg t β))
      (Nat.cast_nonneg K))
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    exact Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hL0 v)]
      dsimp [L]
      linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C*heatDeficit Ω p)=
      ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hpositive hs hp hf]
    change ENNReal.ofReal (C*∫ v,L v ∂fourierIntensityMeasure Ω)=_
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Eventually.of_forall fun v => mul_nonneg hC (hL0 v))
  have ht (v : Ambient (n+K)) :
      (∫⁻ x,ENNReal.ofReal (‖liftedPhaseSymbolTop p t R e r u β (x+v)-
        liftedPhaseSymbolTop p t R e r u β x‖^2) ∂angularFrequencyMeasure (n+K)) ≤
      ENNReal.ofReal (C*L v) := by
    have hi := liftedPhaseSymbol_translation_integral_small hn hK t R hR
      hscale hdim e he r v hr u β hu0 hu1
    have hshift := (measurePreserving_add_right (angularFrequencyMeasure (n+K)) v).quasiMeasurePreserving.ae
      (liftedPhaseSymbolTop_coeFn p t R e r u β)
    have heq : (∫⁻ x,ENNReal.ofReal (‖liftedPhaseSymbolTop p t R e r u β (x+v)-
        liftedPhaseSymbolTop p t R e r u β x‖^2) ∂angularFrequencyMeasure (n+K))=
        ENNReal.ofReal (∫ x,‖liftedPhaseSymbol p t R e r u β (x+v)-
          liftedPhaseSymbol p t R e r u β x‖^2 ∂angularFrequencyMeasure (n+K)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi.1 (Eventually.of_forall fun x => sq_nonneg _)]
      apply lintegral_congr_ae
      filter_upwards [hshift,liftedPhaseSymbolTop_coeFn p t R e r u β] with x hx hx0
      rw [hx,hx0]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal
      (liftedPhaseSymbol_translation_integral_uniform hn hK t R hR hscale hdim e he r v hr u β hu0 hu1)
  have hm := mul_le_mul_right (lintegral_mono (μ := fourierIntensityMeasure Ω) ht) (volume Ω)
  rw [← hInt,← fourierMultiplierCommutator_energy_probability hs hp hf
    (liftedPhaseSymbolTop p t R e r u β) c] at hm
  have hV : ENNReal.ofReal (realVolume Ω)=volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  rw [← hV,← ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)] at hm
  have heq : realVolume Ω*(C*heatDeficit Ω p)=
      5*liftedPhaseTranslationConstant t β/(K:ℝ)*weylTerm Ω p*heatDeficit Ω p := by
    dsimp [C,p]
    unfold weylTerm radialWeylDensity
    ring
  rwa [heq] at hm

lemma liftedPhaseTranslationConstant_beta_bound (t β : ℝ) :
    liftedPhaseTranslationConstant t β ≤
      (1+|β|)^2*liftedPhaseTranslationConstant t 1 := by
  have hB := liftedWeightedInterpolationConstant_nonneg t
  have hA : 0 ≤ 2*liftedFullDirectionConstant t+4*liftedReplacementIntegralConstant t :=
    add_nonneg (mul_nonneg (by norm_num) (liftedFullDirectionConstant_nonneg t))
      (mul_nonneg (by norm_num) (liftedReplacementIntegralConstant_nonneg t))
  have h1 : 1 ≤ (1+|β|)^2 := by nlinarith only [abs_nonneg β,sq_nonneg |β|]
  have h2 : β^2 ≤ (1+|β|)^2 := by nlinarith only [abs_nonneg β,sq_abs β]
  have hm := add_le_add (mul_le_mul_of_nonneg_right h1 hA)
    (mul_le_mul_of_nonneg_right h2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB))
  dsimp [liftedPhaseTranslationConstant,liftedPhaseDirectionConstant]
  nlinarith only [hm]

set_option maxHeartbeats 1500000 in
/-- Squared Hilbert–Schmidt estimate with a constant depending only
on t, uniform in beta, u, dimension, shift and domain. -/
theorem liftedPhase_commutator_upper_uniform {n K : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (hR : R^2=(K:ℝ)/2)
    (hscale : 8*(16/profileRatio t+1) ≤ (K:ℝ)) (hdim : 4*K*(K+2) ≤ n+K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (r : Ambient (n+K))
    (hr : (∑ j : Fin K,⟪r,coordinate (e j)⟫_ℝ^2) ≤ 1/(K:ℝ))
    (u β : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {Ω : Set (Ambient (n+K))} (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+K)))) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (liftedPhaseSymbolTop p t R e r u β)) c ≤
      ENNReal.ofReal (5*liftedPhaseTranslationConstant t 1*(1+|β|)^2/(K:ℝ)*
        weylTerm Ω p*heatDeficit Ω p) := by
  dsimp only
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  have hh := liftedPhase_commutator_upper hn hK t R hR hscale hdim e he r hr u β hu0 hu1 hs hp hf c
  apply hh.trans
  apply ENNReal.ofReal_le_ofReal
  have hpositive : 0 < n+K := by omega
  have hW : 0 ≤ weylTerm Ω p := by
    rw [show weylTerm Ω p=realVolume Ω*radialWeylDensity (n+K) by
      dsimp [p]
      unfold weylTerm radialWeylDensity
      ring]
    exact mul_nonneg ENNReal.toReal_nonneg (radialWeylDensity_pos hpositive).le
  have hL : 0 ≤ heatDeficit Ω p := by
    rw [heatDeficit_at_half_dimension hpositive hs hp hf]
    exact integral_nonneg fun v => by
      change 0 ≤ 1-Real.exp (-‖v‖^2/4)
      have he := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
      exact sub_nonneg.mpr he
  have hm := mul_le_mul_of_nonneg_right (liftedPhaseTranslationConstant_beta_bound t β)
    (show 0 ≤ (5/(K:ℝ))*weylTerm Ω p*heatDeficit Ω p from
      mul_nonneg (mul_nonneg (by positivity) hW) hL)
  convert hm using 1 <;> ring

end HighDimPolya

end
end
