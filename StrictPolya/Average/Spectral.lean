/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Average.Order

/-! # Averaging the trace and the counting function -/

/-! ## Scalar Poisson convolution

The normalization follows by changing variables to the Cauchy density.
All operator statements below will only need the scalar convolution.
-/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Average
open Real

def point (y η : ℝ) : ℂ := ⟨y,η⟩

@[simp] lemma point_re (y η : ℝ) : (point y η).re = y := rfl
@[simp] lemma point_im (y η : ℝ) : (point y η).im = η := rfl

lemma point_continuous (η : ℝ) : Continuous (fun y => point y η) := by
  have he : (fun y => point y η) = (fun y : ℝ => (y:ℂ) + η * Complex.I) := by
    funext y; apply Complex.ext <;> simp [point]
  rw [he]
  fun_prop

def poisson (η x y : ℝ) := η / ((y-x)^2 + η^2) / π

lemma extract_inv (η x y : ℝ) : extract (point y η - (x:ℂ))⁻¹ = poisson η x y := by
  rw [extract_apply, Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, point_re, point_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, neg_div, neg_neg, poisson, sq]

lemma poisson_bounds {η : ℝ} (h : 0 < η) (x y : ℝ) :
    0 ≤ poisson η x y ∧ poisson η x y ≤ η⁻¹ / π := by
  unfold poisson
  refine ⟨by positivity,div_le_div_of_nonneg_right ?_ pi_pos.le⟩
  field_simp
  nlinarith [sq_nonneg (y-x)]

lemma continuous_poisson {η : ℝ} (h : 0 < η) (x : ℝ) :
    Continuous (poisson η x) := by
  unfold poisson
  fun_prop (disch := intros; positivity)

def smooth (g : ℝ → ℝ) (η x : ℝ) := ∫ y, g y * poisson η x y

lemma smooth_eq {η : ℝ} (h : 0 < η) (g : ℝ → ℝ) (x : ℝ) :
    smooth g η x = ∫ t : ℝ, g (x+η*t) * ((1+t^2)⁻¹/π) := by
  let f (y : ℝ) := g y * poisson η x y
  have hh := Measure.integral_comp_mul_left (fun u => f (x+u)) η
  rw [integral_add_left_eq_self, abs_of_pos (inv_pos.mpr h), smul_eq_mul] at hh
  change (∫ y, f y) = _
  rw [← mul_inv_cancel_left₀ h.ne' (∫ y, f y), ← hh, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold f poisson
  rw [add_sub_cancel_left, show (η*t)^2 + η^2 = η^2*(1+t^2) by ring]
  field_simp

lemma smooth_dom {C : ℝ} (_hC : 0 ≤ C) {g : ℝ → ℝ} (hg : ∀ x, |g x| ≤ C) (η x t : ℝ) :
    ‖g (x+η*t) * ((1+t^2)⁻¹/π)‖ ≤ C * ((1+t^2)⁻¹/π) := by
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (1+t^2)⁻¹/π), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hg _) (by positivity)

lemma cauchy_integral (C : ℝ) : (∫ t : ℝ, C * ((1+t^2)⁻¹ / π)) = C := by
  rw [integral_const_mul, integral_div, integral_univ_inv_one_add_sq,
    div_self pi_pos.ne', mul_one]

theorem smooth_abs {η C : ℝ} (h : 0 < η) {g : ℝ → ℝ} (hg : Continuous g)
    (hC : 0 ≤ C) (hb : ∀ x, |g x| ≤ C) (x : ℝ) : |smooth g η x| ≤ C := by
  rw [smooth_eq h, ← Real.norm_eq_abs]
  have hi := (integrable_inv_one_add_sq.div_const π).const_mul C
  have hd := Eventually.of_forall (f := ae (volume : Measure ℝ)) (smooth_dom hC hb η x)
  have hm : Continuous (fun t : ℝ => g (x+η*t) * ((1+t^2)⁻¹/π)) := by
    fun_prop (disch := intros; positivity)
  exact norm_integral_le_integral_norm _ |>.trans ((integral_mono_ae
    (hi.mono' hm.aestronglyMeasurable hd).norm hi hd).trans_eq (cauchy_integral C))

theorem smooth_limit {C : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hC : 0 ≤ C) (hb : ∀ x, |g x| ≤ C) (x : ℝ) :
    Tendsto (fun η => smooth g η x) (𝓝[>] 0) (𝓝 (g x)) := by
  rw [← cauchy_integral (g x)]
  apply Tendsto.congr' (f₁ := fun η => ∫ t : ℝ, g (x+η*t) * ((1+t^2)⁻¹/π))
  · filter_upwards [self_mem_nhdsWithin] with η h
    exact (smooth_eq h g x).symm
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => C * ((1+t^2)⁻¹/π)) (Eventually.of_forall fun η => ?_)
    (Eventually.of_forall fun η => Eventually.of_forall (smooth_dom hC hb η x))
    ((integrable_inv_one_add_sq.div_const π).const_mul C) (Eventually.of_forall fun t => ?_)
  · exact (show Continuous (fun t : ℝ => g (x+η*t) * ((1+t^2)⁻¹/π)) by
      fun_prop (disch := intros; positivity)).aestronglyMeasurable
  have ht : Tendsto (fun η : ℝ => x + η*t) (𝓝[>] 0) (𝓝 x) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := x)).add ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const t)
  exact (hg.continuousAt.tendsto.comp ht).mul_const _

end Average
end StrictPolya
end
end

/-! ## Scalar spectral measures of compact operators -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Average
open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}


omit [CompleteSpace H] in
/-- A diagonal formula for linear functionals of a quadratic form. -/
theorem diagonal_form {ι : Type} (b : HilbertBasis ι ℂ H) (x : H)
    (l : ℂ →L[ℝ] ℝ) {f : ι → ℂ} (hf : ∀ i, A (b i) = f i • b i) :
    HasSum (fun i => l (f i) * ‖⟪b i,x⟫_ℂ‖^2) (l ⟪x,A x⟫_ℂ) := by
  have h := l.hasSum (((innerSL ℂ x).comp A).hasSum (b.hasSum_repr x))
  refine h.congr_fun ?_
  intro i
  change _ = l ⟪x,A ((b.repr x) i • b i)⟫_ℂ
  rw [map_smul, hf, inner_smul_right, inner_smul_right, b.repr_apply_apply,
    ← inner_conj_symm x, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    mul_comm (f i), ← smul_eq_mul _ (f i), Complex.coe_smul, map_smul, smul_eq_mul, mul_comm]

omit [CompleteSpace H] in
lemma parseval {ι : Type} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i,x⟫_ℂ‖^2) (‖x‖^2) := by
  have h := diagonal_form (A := 1) b x Complex.reCLM (f := fun _ => 1) (fun _ => by simp)
  change HasSum _ (⟪x,x⟫_ℂ).re at h
  simpa only [Complex.reCLM_apply, Complex.one_re, one_mul,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re] using h

lemma self_eigen (hc : IsCompactOperator A) (hs : IsSelfAdjoint A)
    (i : CompactEigenIndex A) : A (compactEigenbasis A hc hs i) =
      (i.1.re:ℂ) • compactEigenbasis A hc hs i := by
  rw [Complex.conj_eq_iff_re.mp (compactEigenbasis_conj A hc hs i)]
  exact compactEigenbasis_eigen A hc hs i

theorem poisson_form (hc : IsCompactOperator A) (hs : IsSelfAdjoint A)
    {η : ℝ} (hη : 0 < η) (x : H) (y : ℝ) :
    HasSum (fun i : CompactEigenIndex A =>
      poisson η i.1.re y * ‖⟪compactEigenbasis A hc hs i,x⟫_ℂ‖^2)
      (extract ⟪x,resolvent A (point y η) x⟫_ℂ) := by
  have hz : 0 < (point y η).im := hη
  simp_rw [← extract_inv]
  exact diagonal_form _ _ _ (fun i => resolvent_eigen (upper_mem hs hz) (self_eigen hc hs i) hz)

theorem poisson_form_bounds (hc : IsCompactOperator A) (hs : IsSelfAdjoint A)
    {η : ℝ} (hη : 0 < η) (x : H) (y : ℝ) :
    0 ≤ extract ⟪x,resolvent A (point y η) x⟫_ℂ ∧
    extract ⟪x,resolvent A (point y η) x⟫_ℂ ≤ η⁻¹/π * ‖x‖^2 := by
  have h := poisson_form hc hs hη x y
  exact ⟨(tsum_nonneg (fun i => mul_nonneg (poisson_bounds hη _ _).1 (sq_nonneg _))).trans_eq h.tsum_eq,
    hasSum_le (fun i => mul_le_mul_of_nonneg_right (poisson_bounds hη _ _).2
      (sq_nonneg _)) h ((parseval _ x).mul_left _)⟩

theorem cfc_form (hc : IsCompactOperator A) (hs : IsSelfAdjoint A)
    {g : ℝ → ℝ} (hg : Continuous g) (x : H) :
    HasSum (fun i : CompactEigenIndex A =>
      g i.1.re * ‖⟪compactEigenbasis A hc hs i,x⟫_ℂ‖^2)
      (⟪x,cfc (p := IsSelfAdjoint) g A x⟫_ℂ).re := by
  exact diagonal_form (compactEigenbasis A hc hs) x Complex.reCLM (f := fun i => ↑(g i.1.re))
    (fun i => cfc_real_selfAdjoint_eigen A hs (compactEigenbasis_eigen A hc hs i)
      ((compactEigenbasis A hc hs).orthonormal.ne_zero i) hg)

end Average
end StrictPolya
end
end

/-! ## The spectral limit of the Poisson average of a test function -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Average
open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}


/-- Tests used in the averaging estimate. -/
structure Test (g : ℝ → ℝ) (C : ℝ) : Prop where
  cont : Continuous g
  int : Integrable g
  bound : ∀ x, |g x| ≤ C
  nonneg : ∀ x, 0 ≤ g x

variable {g : ℝ → ℝ} {C η : ℝ}

lemma Test.C_nonneg (h : Test g C) : 0 ≤ C := (abs_nonneg _).trans (h.bound 0)

lemma Test.pair_integrable (h : Test g C) (hη : 0 < η) (x : ℝ) :
    Integrable (fun y => g y * poisson η x y) :=
  h.int.mul_bdd (continuous_poisson hη x).aestronglyMeasurable (c := η⁻¹ / π)
    (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (poisson_bounds hη x y).1]
      exact (poisson_bounds hη x y).2)

/-- The series may be indexed by an uncountable basis. The nonzero
coordinates of the vector select a countable subsequence. -/
lemma smooth_series {ι : Type} {u : ι → ℝ} (hu : Summable u) (hn : ∀ i, 0 ≤ u i)
    (x : ι → ℝ) (hg : Test g C) (hη : 0 < η) {P : ℝ → ℝ}
    (hp : ∀ y, HasSum (fun i => poisson η (x i) y * u i) (P y)) :
    HasSum (fun i => smooth g η (x i) * u i) (∫ y, g y * P y) := by
  let s := Function.support u
  let : Countable s := hu.countable_support.to_subtype
  let F (i : s) (y : ℝ) := g y * poisson η (x i) y * u i
  have hi (i : s) : Integrable (F i) := (hg.pair_integrable hη _).mul_const _
  have he (i : s) : (∫ y, F i y) = smooth g η (x i) * u i := integral_mul_const _ _
  have hf (i : s) : (∫ y, ‖F i y‖) ≤ C * u i := by
    have h (y : ℝ) : ‖F i y‖ = F i y := Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (hg.nonneg _) (poisson_bounds hη _ _).1) (hn _))
    simp_rw [h]
    rw [he]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (smooth_abs hη hg.cont hg.C_nonneg hg.bound _)) (hn _)
  have hsum := hasSum_integral_of_summable_integral_norm hi
    (Summable.of_nonneg_of_le (fun i => integral_nonneg fun y => norm_nonneg _) hf
      ((hu.subtype (· ∈ s)).mul_left C))
  have heq (y : ℝ) : (∑' i : s, F i y) = g y * P y := by
    have hs : Function.support (fun i => poisson η (x i) y * u i) ⊆ s := by
      intro i h
      exact fun hi => h (by simp [hi])
    have h := (hasSum_subtype_iff_of_support_subset hs).mpr (hp y)
    exact ((h.mul_left (g y)).congr_fun (fun _ => mul_assoc _ _ _)).tsum_eq
  simp_rw [heq] at hsum
  have hs : Function.support (fun i => smooth g η (x i) * u i) ⊆ s := by
    intro i h
    exact fun hi => h (by simp [hi])
  exact (hasSum_subtype_iff_of_support_subset hs).mp (hsum.congr_fun fun i => (he i).symm)

def tested (g : ℝ → ℝ) (η : ℝ) (A : H →L[ℂ] H) (x : H) : ℝ :=
  ∫ y, g y * extract ⟪x,resolvent A (point y η) x⟫_ℂ

lemma tested_sum (hc : IsCompactOperator A) (hs : IsSelfAdjoint A) (hg : Test g C)
    (hη : 0 < η) (x : H) :
    HasSum (fun i : CompactEigenIndex A =>
      smooth g η i.1.re * ‖⟪compactEigenbasis A hc hs i,x⟫_ℂ‖^2) (tested g η A x) :=
  smooth_series (u := fun i => ‖⟪compactEigenbasis A hc hs i,x⟫_ℂ‖^2)
    (P := fun y => extract ⟪x,resolvent A (point y η) x⟫_ℂ)
    (parseval (compactEigenbasis A hc hs) x).summable (fun _ => sq_nonneg _) (fun i => i.1.re)
    hg hη (poisson_form hc hs hη x)

lemma tested_le (hc : IsCompactOperator A) (hs : IsSelfAdjoint A) (hg : Test g C)
    (hη : 0 < η) (x : H) : ‖tested g η A x‖ ≤ C * ‖x‖^2 := by
  have h := tested_sum hc hs hg hη x
  rw [← h.tsum_eq]
  apply (norm_tsum_le_tsum_norm h.summable.norm).trans
  apply hasSum_le _ h.summable.norm.hasSum ((parseval (compactEigenbasis A hc hs) x).mul_left C)
  intro i
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (smooth_abs hη hg.cont hg.C_nonneg hg.bound _) (sq_nonneg _)

theorem tested_limit (hc : IsCompactOperator A) (hs : IsSelfAdjoint A)
    (hg : Test g C) (x : H) :
    Tendsto (fun η => tested g η A x) (𝓝[>] 0)
      (𝓝 (⟪x,cfc (p := IsSelfAdjoint) g A x⟫_ℂ).re) := by
  let b := compactEigenbasis A hc hs
  rw [← (cfc_form hc hs hg.cont x).tsum_eq]
  apply Tendsto.congr' (f₁ := fun η => ∑' i : CompactEigenIndex A,
    smooth g η i.1.re * ‖⟪b i,x⟫_ℂ‖^2)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact (tested_sum hc hs hg hη x).tsum_eq
  refine tendsto_tsum_of_dominated_convergence ((parseval b x).summable.mul_left C)
    (fun i => (smooth_limit hg.cont hg.C_nonneg hg.bound _).mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with η hη i
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (smooth_abs hη hg.cont hg.C_nonneg hg.bound _) (sq_nonneg _)

end Average
end StrictPolya
end
end

/-! ## Averaging the resolvent against a positive test -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Average
open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}

namespace Family
variable (F : Family H)

variable {g : ℝ → ℝ} {C η : ℝ}

lemma response_pair {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (z : ℂ) (A : H →L[ℂ] H) (x : H) :
    ⟪x,F.response z A b x⟫_ℂ =
      ⟪F.T b x,resolvent (F.mat A b) z (F.T b x)⟫_ℂ := by
  change ⟪x,F.T b (resolvent (F.mat A b) z (F.T b x))⟫_ℂ = _
  rw [← adjoint_inner_left, isSelfAdjoint_iff'.mp (F.sa b hb)]

def integrand (g : ℝ → ℝ) (η : ℝ) (A : H →L[ℂ] H) (x : H) (b y : ℝ) :=
  g y * extract ⟪x,F.response (point y η) A b x⟫_ℂ

lemma contraction {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (x : H) : ‖F.T b x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using (F.T b).le_of_opNorm_le (F.bound b hb) x

lemma integrand_norm (ha : Nuclear A) (hs : IsSelfAdjoint A) (hg : Test g C)
    (hη : 0 < η) (x : H) {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (y : ℝ) :
    ‖F.integrand g η A x b y‖ ≤ g y * (η⁻¹/π * ‖x‖^2) := by
  have h := poisson_form_bounds (F.mat_nuclear ha b).compact (F.mat_self hs hb) hη (F.T b x) y
  rw [integrand, F.response_pair hb, norm_mul, Real.norm_of_nonneg (hg.nonneg _),
    Real.norm_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_left (h.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (F.contraction hb x) 2) (by positivity))) (hg.nonneg _)

lemma integrand_integrable (ha : Nuclear A) (hs : IsSelfAdjoint A) (hg : Test g C)
    (hη : 0 < η) (x : H) :
    Integrable (Function.uncurry (F.integrand g η A x)) (shiftLaw.prod volume) := by
  let s := Icc (-1:ℝ) 1 ×ˢ (univ : Set ℝ)
  have hm : MeasurableSet s := measurableSet_Icc.prod MeasurableSet.univ
  have hμ : (shiftLaw.prod volume).restrict s = shiftLaw.prod volume := by
    rw [show s = _ from rfl, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_eq_self_of_ae_mem ae_shiftLaw]
  have hc := F.continuous_response (s := s) (b := Prod.fst) (D := fun _ => A)
    continuous_fst.continuousOn (fun _ h => h.1) continuousOn_const (fun _ _ => hs)
    ((point_continuous η).comp continuous_snd).continuousOn (fun _ _ => hη)
  have ht : ContinuousOn (Function.uncurry (F.integrand g η A x)) s :=
    (hg.cont.comp continuous_snd).continuousOn.mul (extract.continuous.comp_continuousOn
      (continuousOn_const.inner (hc.clm_apply continuousOn_const)))
  apply ((hg.int.comp_snd shiftLaw).mul_const (η⁻¹/π * ‖x‖^2)).mono'
  · rw [← hμ]
    exact ht.aestronglyMeasurable hm
  · rw [← hμ]
    filter_upwards [ae_restrict_mem hm] with p hp
    exact F.integrand_norm ha hs hg hη x hp.1 p.2

lemma tested_ae (g : ℝ → ℝ) (η : ℝ) (A : H →L[ℂ] H) (x : H) :
    (fun b => tested g η (F.mat A b) (F.T b x)) =ᵐ[shiftLaw]
      (fun b => ∫ y, F.integrand g η A x b y) := by
  filter_upwards [ae_shiftLaw] with b hb
  simp only [tested,integrand,F.response_pair hb]

lemma tested_integrable (ha : Nuclear A) (hs : IsSelfAdjoint A) (hg : Test g C)
    (hη : 0 < η) (x : H) :
    Integrable (fun b => tested g η (F.mat A b) (F.T b x)) shiftLaw :=
  (F.integrand_integrable ha hs hg hη x).integral_prod_left.congr (F.tested_ae _ _ _ _).symm

lemma tested_mean {W : H →L[ℂ] H} {a : ℝ}
    (hf : ∀ y, a ≤ y → F.Bound (point y η) W y⁻¹)
    (ha : Nuclear A) (hs : IsSelfAdjoint A) (hg : Test g C) (hη : 0 < η)
    (ha' : 0 < a) (hzero : ∀ y, y < a → g y = 0) (x : H) :
    (∫ b, tested g η (F.mat A b) (F.T b x) ∂shiftLaw) ≤
      (∫ y, g y / y) * (⟪x,W x⟫_ℂ).re := by
  have hi := F.integrand_integrable ha hs hg hη x
  rw [integral_congr_ae (F.tested_ae g η A x), integral_integral_swap hi,
    ← integral_mul_const]
  have hd : Integrable (fun y => g y / y) := by
    apply (hg.int.mul_const a⁻¹).mono' ((hg.cont.measurable.div measurable_id).aestronglyMeasurable)
    filter_upwards with y
    rcases lt_or_ge y a with hy | hy
    · simp [hzero y hy]
    change ‖g y / y‖ ≤ _
    rw [Real.norm_of_nonneg (div_nonneg (hg.nonneg y) (ha'.le.trans hy)), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha' hy) (hg.nonneg _)
  apply integral_mono hi.integral_prod_right (hd.mul_const _)
  intro y
  change (∫ b, g y * extract ⟪x,F.response (point y η) A b x⟫_ℂ ∂shiftLaw) ≤ _
  rw [integral_const_mul]
  rcases lt_or_ge y a with hy | hy
  · simp [hzero y hy]
  dsimp only
  rw [div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf y hy A ha hs x) (hg.nonneg y)

end Family
end Average
end StrictPolya
end
end

/-! ## The two consequences of a conditional resolvent estimate -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Average
open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}

namespace Family
variable (F : Family H)


variable {g : ℝ → ℝ} {C a : ℝ} {W : H →L[ℂ] H}

/-- The two upper half-plane estimates can be checked on one sector. -/
def Criterion (W : H →L[ℂ] H) : Prop :=
  (∀ᶠ r in 𝓝[>] 0, F.Bound (edge 1 r) W 1) ∧
  ∀ a : ℝ, 0 < a → ∀ᶠ η in 𝓝[>] 0, ∀ y, a ≤ y → F.Bound (point y η) W y⁻¹

def testOp (g : ℝ → ℝ) (A : H →L[ℂ] H) (b : ℝ) :=
  F.T b * cfc (p := IsSelfAdjoint) g (F.mat A b) * F.T b

lemma testOp_continuous (hs : IsSelfAdjoint A) (hg : Continuous g) :
    ContinuousOn (F.testOp g A) (Icc (-1:ℝ) 1) := by
  have hm : ContinuousOn (F.mat A) (Icc (-1:ℝ) 1) :=
    (F.cont.mul continuousOn_const).mul F.cont
  exact (F.cont.mul (ContinuousOn.cfc_of_mem_nhdsSet g Filter.univ_mem hm
    (fun _ hb => F.mat_self hs hb) hg.continuousOn)).mul F.cont

lemma testOp_eq {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (g : ℝ → ℝ) (A : H →L[ℂ] H) (x : H) :
    ⟪x,F.testOp g A b x⟫_ℂ =
      ⟪F.T b x,cfc (p := IsSelfAdjoint) g (F.mat A b) (F.T b x)⟫_ℂ := by
  change ⟪x,F.T b (cfc (p := IsSelfAdjoint) g (F.mat A b) (F.T b x))⟫_ℂ = _
  rw [← adjoint_inner_left, isSelfAdjoint_iff'.mp (F.sa b hb)]

lemma spectral_limit (ha : Nuclear A) (hs : IsSelfAdjoint A) (hg : Test g C) (x : H) :
    Tendsto (fun η => ∫ b, tested g η (F.mat A b) (F.T b x) ∂shiftLaw) (𝓝[>] 0)
      (𝓝 (∫ b, (⟪x,F.testOp g A b x⟫_ℂ).re ∂shiftLaw)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * ‖x‖^2) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact (F.tested_integrable ha hs hg hη x).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    filter_upwards [ae_shiftLaw] with b hb
    exact (tested_le (F.mat_nuclear ha b).compact (F.mat_self hs hb) hg hη _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (F.contraction hb x) 2)
        hg.C_nonneg)
  filter_upwards [ae_shiftLaw] with b hb
  rw [F.testOp_eq hb]
  exact tested_limit (F.mat_nuclear ha b).compact (F.mat_self hs hb) hg _

theorem spectral (hf : F.Criterion W) (ha : Nuclear A) (hs : IsSelfAdjoint A)
    (hg : Test g C) (ha' : 0 < a) (hzero : ∀ y, y < a → g y = 0) (x : H) :
    (∫ b, (⟪x,F.testOp g A b x⟫_ℂ).re ∂shiftLaw) ≤ (∫ y, g y / y) * (⟪x,W x⟫_ℂ).re := by
  refine le_of_tendsto (F.spectral_limit ha hs hg x) ?_
  filter_upwards [hf.2 a ha', self_mem_nhdsWithin] with η h hη
  exact F.tested_mean h ha hs hg hη ha' hzero x

/-- The spectral estimate for a positive trace pairing. -/
theorem spectral_trace (hf : F.Criterion W) (ha : Nuclear A) (hs : IsSelfAdjoint A)
    (hg : Test g C) (ha' : 0 < a) (hzero : ∀ y, y < a → g y = 0)
    (hb : Nuclear B) (hp : B.IsPositive) :
    (∫ b, (tr (F.testOp g A b * B)).re ∂shiftLaw) ≤ (∫ y, g y / y) * (tr (W*B)).re := by
  let L := ∫ b, F.testOp g A b ∂shiftLaw
  let r := (∫ y, g y / y) • Complex.reCLM
  have hi := integrable_shift (F.testOp_continuous hs hg.cont)
  have he (l : (H →L[ℂ] H) →L[ℂ] ℂ) :
      (∫ b, (l (F.testOp g A b)).re ∂shiftLaw) = (l L).re :=
    (Complex.reCLM.comp (l.restrictScalars ℝ)).integral_comp_comm hi
  refine (he (traceFun hb)).trans_le (trace_form_le hb hp L W Complex.reCLM r ?_)
  intro x
  let l := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x)
  exact (he l).symm.trans_le (F.spectral hf ha hs hg ha' hzero x)

end Family
end Average
end StrictPolya
end
end
