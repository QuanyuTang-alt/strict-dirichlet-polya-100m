/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Resolvent.Compression
public import Mathlib
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import StrictPolya.Trace.Cone

/-! # Resolvent regularization and the limit of the counting trace -/

/-! ## Resolvent regularization of the inclusive step function

Using r as the square root of the regularization parameter places the
real part of the spectral parameter at y − r, much farther from y than
the imaginary part r². Thus the limit at equality is one.
-/

@[expose] public section
noncomputable section
namespace StrictPolya
open ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Average
open Real

/-- The spectral parameter approaching the level y from the upper half-plane. -/
def edge (y r : ℝ) : ℂ := ⟨y - r, r ^ 2⟩

@[simp] lemma edge_re (y r : ℝ) : (edge y r).re = y - r := rfl
@[simp] lemma edge_im (y r : ℝ) : (edge y r).im = r ^ 2 := rfl

lemma edge_upper (y : ℝ) {r : ℝ} (hr : 0 < r) : 0 < (edge y r).im := pow_pos hr 2

/-- The Poisson integral from 0 to x of the point mass near the level. -/
def step (z : ℂ) (x : ℝ) : ℝ :=
  (arctan ((x-z.re)/z.im) - arctan ((0-z.re)/z.im)) / π

@[simp] theorem step_zero (z : ℂ) : step z 0 = 0 := by simp [step]

lemma step_abs_le (z : ℂ) (x : ℝ) : |step z x| ≤ 1 := by
  unfold step
  rw [abs_div, abs_of_pos pi_pos, div_le_iff₀ pi_pos, one_mul]
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [arctan_lt_pi_div_two ((x-z.re)/z.im),
      neg_pi_div_two_lt_arctan ((0-z.re)/z.im)]
  · linarith only [neg_pi_div_two_lt_arctan ((x-z.re)/z.im),
      arctan_lt_pi_div_two ((0-z.re)/z.im)]

lemma step_deriv {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    HasDerivAt (step z) (z.im / ((x-z.re)^2 + z.im^2) / π) x := by
  have h := ((hasDerivAt_id' x).sub_const z.re).div_const z.im
  have h' := (((hasDerivAt_arctan _).comp x h).sub_const
    (arctan ((0-z.re)/z.im))).div_const π
  convert h' using 1
  · rfl
  field_simp
  ring

lemma step_continuous {z : ℂ} (hz : 0 < z.im) : Continuous (step z) :=
  continuous_iff_continuousAt.mpr fun x => (step_deriv hz x).continuousAt

lemma upper_ne {z : ℂ} (hz : 0 < z.im) (x : ℝ) : z - (x : ℂ) ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h, Complex.ofReal_im] at hz
  exact lt_irrefl _ hz

/-- Scalar derivative in a radial contraction of the eigenvalue. -/
lemma step_ray_deriv {z : ℂ} (hz : 0 < z.im) (x t : ℝ) :
    HasDerivAt (fun u : ℝ => step z (u*x))
      (-((x : ℂ) / (z - ↑(t*x))).im / π) t := by
  have h := (step_deriv hz (t*x)).comp t ((hasDerivAt_id' t).mul_const x)
  convert h using 1
  · rfl
  rw [Complex.div_im, Complex.normSq_apply]
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.sub_re, Complex.sub_im,
    zero_mul, zero_div, zero_sub, neg_neg, sub_zero, one_mul]
  rw [show (z.re - t*x)*(z.re - t*x) + z.im*z.im = (t*x-z.re)^2 + z.im^2 by ring]
  ring

theorem step_ray {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    step z x = ∫ t in (0:ℝ)..1, -((x : ℂ) / (z - ↑(t*x))).im / π := by
  have hc : Continuous (fun t : ℝ => -((x : ℂ) / (z - ↑(t*x))).im / π) := by
    fun_prop (disch := intro t; exact upper_ne hz _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => step_ray_deriv hz x t) (hc.intervalIntegrable _ _),
    one_mul, zero_mul, step_zero, sub_zero]

lemma edge_ratio_low {x y : ℝ} (hx : x < y) :
    Tendsto (fun r : ℝ => (x - (edge y r).re) / (edge y r).im) (𝓝[>] 0) atBot := by
  apply tendsto_atBot_mono' _ _ (tendsto_neg_atTop_atBot.comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (sub_pos.mpr hx)))] with r hr hr'
  change 0 < r at hr
  change (x - (y-r)) / r^2 ≤ -r⁻¹
  field_simp
  linarith

lemma edge_ratio_high {x y : ℝ} (hx : y ≤ x) :
    Tendsto (fun r : ℝ => (x - (edge y r).re) / (edge y r).im) (𝓝[>] 0) atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  change r⁻¹ ≤ (x - (y-r)) / r^2
  field_simp
  linarith

theorem step_inclusive {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Tendsto (fun r => step (edge y r) x) (𝓝[>] 0) (𝓝 (if y ≤ x then 1 else 0)) := by
  have hneg := tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot
  have hz := hneg.comp (edge_ratio_low hy)
  by_cases h : y ≤ x
  · simp only [h, ↓reduceIte]
    have hj := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp (edge_ratio_high h)
    have he : (π/2 - -(π/2))/π = 1 := by field_simp; norm_num
    exact he ▸ (hj.sub hz).div_const π
  · simp only [h, ↓reduceIte]
    simpa only [Function.comp_apply, sub_self, zero_div, step] using
      ((hneg.comp (edge_ratio_low (lt_of_not_ge h))).sub hz).div_const π

/-- Uniform linear domination near the spectral edge. -/
theorem step_linear {z : ℂ} {a : ℝ} (ha : 0 < a) (hz : 0 < z.im) (hza : 2*a ≤ z.re)
    (x : ℝ) : |step z x| ≤ a⁻¹ * |x| := by
  rcases le_or_gt a |x| with hx | hx
  · rw [inv_mul_eq_div]
    exact (step_abs_le z x).trans ((one_le_div ha).mpr hx)
  have hd (w : ℝ) (hw : w ∈ Icc (-a) a) :
      ‖z.im / ((w-z.re)^2 + z.im^2) / π‖ ≤ a⁻¹ := by
    have hp : 0 < (w-z.re)^2 + z.im^2 := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    have ht : a * z.im ≤ (w-z.re)^2 + z.im^2 := by
      nlinarith only [sq_nonneg (z.im-a), sq_nonneg z.im,
        sq_le_sq₀ ha.le (show 0 ≤ z.re-w by linarith [hw.2]) |>.mpr (by linarith [hw.2]),
        sq_nonneg (z.re-w-z.im)]
    rw [div_le_iff₀ pi_pos, div_le_iff₀ hp]
    calc
      _ ≤ a⁻¹ * ((w-z.re)^2 + z.im^2) := (le_inv_mul_iff₀ ha).mpr ht
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (by linarith [Real.pi_gt_three])) hp.le
  have hh := (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (step_deriv hz w).hasDerivWithinAt) hd
    (show (0:ℝ) ∈ Icc (-a) a from ⟨by linarith,ha.le⟩) (abs_le.mp hx.le)
  simpa only [step_zero, sub_zero, Real.norm_eq_abs] using hh

end Average
end StrictPolya
end
end

/-! ## Upper half-plane resolvents and differentiation of inverses -/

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


lemma upper_mem (ha : IsSelfAdjoint A) (hz : 0 < z.im) : z ∈ resolventSet ℂ A := by
  apply spectrum.notMem_iff.mp
  rw [← ha.spectrumRestricts.algebraMap_image]
  rintro ⟨x, _, rfl⟩
  exact (lt_irrefl (0:ℝ)) hz

lemma sa_real (ha : IsSelfAdjoint A) (s : ℝ) : IsSelfAdjoint (s • A) := by
  rw [← Complex.coe_smul]
  exact IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) ha

omit [CompleteSpace H] in
lemma nuclear_real (ha : Nuclear A) (s : ℝ) : Nuclear (s • A) := by
  rw [← Complex.coe_smul]
  exact ha.smul s

lemma tr_real (s : ℝ) (A : H →L[ℂ] H) : tr (s • A) = (s : ℂ) * tr A := by
  rw [← Complex.coe_smul, tr_smul]

section Inverse
variable {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 R]

theorem inverse_deriv {f : 𝕜 → R} {v : R} {x : 𝕜}
    (h : HasDerivAt f v x) (hu : IsUnit (f x)) :
    HasDerivAt (fun t => Ring.inverse (f t))
      (-(Ring.inverse (f x) * v * Ring.inverse (f x))) x := by
  have he : Ring.inverse (f x) = ↑hu.unit⁻¹ := Ring.inverse_unit hu.unit
  rw [he]
  exact
    (hasFDerivAt_ringInverse (𝕜 := 𝕜) hu.unit).comp_hasDerivAt x h

include 𝕜 in
theorem inverse_continuousAt {X : Type*} [TopologicalSpace X] {f : X → R} {x : X}
    (h : ContinuousAt f x) (hu : IsUnit (f x)) :
    ContinuousAt (fun t => Ring.inverse (f t)) x :=
  (show ContinuousAt Ring.inverse (f x) from
    (hasFDerivAt_ringInverse (𝕜 := 𝕜) hu.unit).continuousAt).comp h

end Inverse

theorem resolvent_continuousAt {X : Type*} [TopologicalSpace X] {f : X → H →L[ℂ] H}
    {g : X → ℂ} {x : X} (h : ContinuousAt f x) (k : ContinuousAt g x)
    (hu : g x ∈ resolventSet ℂ (f x)) :
    ContinuousAt (fun t => resolvent (f t) (g t)) x :=
  inverse_continuousAt (𝕜 := ℂ) (((algebraMapCLM ℂ (H →L[ℂ] H)).continuous.continuousAt.comp k).sub h) hu

theorem resolvent_continuous {X : Type*} [TopologicalSpace X] {f : X → H →L[ℂ] H}
    {z : ℂ} (h : Continuous f) (ha : ∀ x, IsSelfAdjoint (f x)) (hz : 0 < z.im) :
    Continuous (fun x => resolvent (f x) z) :=
  continuous_iff_continuousAt.mpr fun x =>
    resolvent_continuousAt h.continuousAt continuousAt_const (upper_mem (ha x) hz)

theorem resolvent_deriv {f : ℝ → H →L[ℂ] H} {t : ℝ} (h : HasDerivAt f B t)
    (hu : z ∈ resolventSet ℂ (f t)) :
    HasDerivAt (fun r => resolvent (f r) z) (resolvent (f t) z * B * resolvent (f t) z) t := by
  have hk := inverse_deriv (h.const_sub (algebraMap ℂ _ z)) hu
  simpa only [resolvent, mul_neg, neg_mul, neg_neg] using hk

omit [CompleteSpace H] in
theorem resolvent_eigen (hu : z ∈ resolventSet ℂ A) {x : ℝ} {v : H}
    (he : A v = (x:ℂ) • v) (hz : 0 < z.im) :
    resolvent A z v = (z - x)⁻¹ • v := by
  have hh := congrArg (fun L : H →L[ℂ] H => L v) (operator_resolvent_left_inverse A hu)
  change resolvent A z (z • v - A v) = v at hh
  rw [he, ← sub_smul, map_smul] at hh
  rw [← hh, inv_smul_smul₀ (upper_ne hz x)]
  rw [hh]

theorem ray_continuous (ha : IsSelfAdjoint A) (hz : 0 < z.im) :
    Continuous (fun t : ℝ => resolvent (t • A) z) :=
  resolvent_continuous (by fun_prop) (sa_real ha) hz

theorem ray_eigen (ha : IsSelfAdjoint A) (hz : 0 < z.im) {x : ℝ} {v : H}
    (he : A v = (x:ℂ) • v) (t : ℝ) :
    resolvent (t • A) z v = (z - ↑(t*x))⁻¹ • v := by
  apply resolvent_eigen (upper_mem (sa_real ha t) hz) _ hz
  rw [← Complex.coe_smul, smul_apply, he, smul_smul, Complex.ofReal_mul]

end Average
end StrictPolya
end
end

/-! ## Dissipative weighted resolvents

All estimates are stated on the ambient space, so the multiplier U
may vanish on a fixed subset. No inverse of U as an operator is needed.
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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}


variable {U D : H →L[ℂ] H}

/-- Imaginary part of D nonpositive. -/
def Dissipative (D : H →L[ℂ] H) : Prop := ∀ x : H, (⟪x,D x⟫_ℂ).im ≤ 0

/-- Strict accretivity of the imaginary part of z/U, on the range of U. -/
def UpperForm (z : ℂ) (U : H →L[ℂ] H) : Prop :=
  ∀ x : H, U x ≠ 0 → 0 < (⟪U x,z • x⟫_ℂ).im

/-- The ordered product U(z−DU)⁻¹. -/
def rowR (z : ℂ) (D U : H →L[ℂ] H) := U * resolvent (D * U) z

lemma dissipative_sa (hs : IsSelfAdjoint D) : Dissipative D :=
  fun x => ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs).im_inner_self_apply x).le

lemma row_mem (hd : IsCompactOperator D) (hs : Dissipative D)
    (hz : z ≠ 0) (hu : UpperForm z U) : z ∈ resolventSet ℂ (D*U) := by
  have hc : IsCompactOperator (D*U) := hd.comp_clm U
  rcases hc.hasEigenvalue_or_mem_resolventSet hz with he | h
  · obtain ⟨x,hx⟩ := he.exists_hasEigenvector
    have hy : D (U x) = z • x := hx.apply_eq_smul
    have hn : U x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hy
      exact (smul_ne_zero hz hx.2) hy.symm
    exact (not_lt.mpr (hs (U x)) (hy.symm ▸ hu x hn)).elim
  exact h

omit [CompleteSpace H] in
lemma row_equation (hu : z ∈ resolventSet ℂ (D*U)) (x : H) :
    z • resolvent (D * U) z x = x + D (rowR z D U x) := by
  apply sub_eq_iff_eq_add.mp
  exact congrArg (fun L : H →L[ℂ] H => L x) (operator_resolvent_right_inverse (D*U) hu)

omit [CompleteSpace H] in
lemma row_energy (hu : z ∈ resolventSet ℂ (D*U)) (hs : Dissipative D) (x : H) :
    (⟪rowR z D U x,z • resolvent (D*U) z x⟫_ℂ).im ≤ -(⟪x,rowR z D U x⟫_ℂ).im := by
  rw [row_equation hu, inner_add_right, Complex.add_im, ← inner_conj_symm x, Complex.conj_im, neg_neg]
  exact add_le_of_nonpos_right (hs _)

omit [CompleteSpace H] in
lemma rowR_sandwich {T : H →L[ℂ] H} (ht : z ∈ resolventSet ℂ (T*D*T))
    (hu : z ∈ resolventSet ℂ (D*(T*T))) :
    rowR z D (T*T) = T * resolvent (T*D*T) z * T := by
  have h : (z • 1 - T*D*T) * T = T * (z • 1 - D*(T*T)) := by
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    simp only [mul_assoc]
  have he : T * resolvent (D*(T*T)) z = resolvent (T*D*T) z * T := by
    calc
      _ = (resolvent (T*D*T) z * (z • 1 - T*D*T)) * (T * resolvent (D*(T*T)) z) := by
        rw [operator_resolvent_left_inverse _ ht, one_mul]
      _ = _ := by
        rw [mul_assoc, ← mul_assoc (z • 1 - _), h, mul_assoc T (z • 1 - _),
          operator_resolvent_right_inverse _ hu, mul_one]
  rw [rowR, mul_assoc, he, ← mul_assoc T (resolvent _ _)]

lemma upper_sq (hs : IsSelfAdjoint U) (hz : 0 < z.im) : UpperForm z (U*U) := by
  intro x hx
  have he : ⟪(U*U) x,x⟫_ℂ = ⟪U x,U x⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs).apply_clm (U x) x
  have hn : U x ≠ 0 := by
    intro h
    exact hx (by change U (U x) = 0; rw [h, map_zero])
  rw [inner_smul_right, he, inner_self_eq_norm_sq_to_K, Complex.mul_im]
  rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add]
  positivity

lemma sandwich_sa (hs : IsSelfAdjoint U) (hd : IsSelfAdjoint D) :
    IsSelfAdjoint (U*D*U) := by
  rw [isSelfAdjoint_iff, star_mul, star_mul, isSelfAdjoint_iff.mp hs, isSelfAdjoint_iff.mp hd, mul_assoc]

theorem rowR_real (hd : IsCompactOperator D) (hs : IsSelfAdjoint D)
    (ht : IsSelfAdjoint U) (hz : 0 < z.im) :
    rowR z D (U*U) = U * resolvent (U*D*U) z * U := by
  apply rowR_sandwich (upper_mem (sandwich_sa ht hs) hz)
  exact row_mem hd (dissipative_sa hs) (by simpa using upper_ne hz 0) (upper_sq ht hz)

end Average
end StrictPolya
end
end

/-! ## Weighted disk estimates in quadratic forms -/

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


variable {U D : H →L[ℂ] H}

/-- A quadratic form version of a bound by the reciprocal weight.
This form can be checked before integrating over frequency. -/
def ReciprocalBound (z : ℂ) (U : H →L[ℂ] H) (x : H) (q : ℝ) : Prop :=
  ∀ y : H, 2 * (⟪x,U y⟫_ℂ).re ≤ q + (⟪U y,z • y⟫_ℂ).im

lemma scalar_disk {w : ℂ} {q : ℝ} (hq : 0 ≤ q) (hw : w.im ≤ 0)
    (h : ∀ u : ℂ, 2 * (u * w).re ≤ q + ‖u‖^2 * (-w.im)) :
    ‖w‖^2 ≤ q * (-w.im) := by
  by_cases he : w.im = 0
  · have hu (t : ℝ) := h (t:ℂ)
    simp only [he, neg_zero, mul_zero, add_zero, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero] at hu
    have hz : w.re = 0 := by
      by_contra hn
      have hx := hu ((q+1)/w.re)
      rw [div_mul_cancel₀ _ hn] at hx
      linarith
    simp [Complex.sq_norm, Complex.normSq_apply, hz, he]
  have hi : 0 < -w.im := neg_pos.mpr (lt_of_le_of_ne hw he)
  have hh := h ((-w.im : ℝ)⁻¹ • conj w)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), Complex.norm_conj, mul_pow,
    smul_mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.smul_re, Complex.ofReal_re, smul_eq_mul,
    Complex.normSq_eq_norm_sq] at hh
  field_simp at hh
  rw [← neg_div, div_le_iff_of_neg (lt_of_le_of_ne hw he), div_mul_cancel₀ _ he] at hh
  linarith

lemma disk_slope {w : ℂ} {q : ℝ} (hq : 0 ≤ q) (hw : ‖w‖^2 ≤ q * (-w.im)) (k : ℂ) :
    -(k*w).im ≤ (‖k‖ + k.re) / 2 * q := by
  have he : ‖w + (q/2 : ℝ) • Complex.I‖ ≤ q/2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Complex.sq_norm, Complex.normSq_apply] at hw ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.I_re, Complex.I_im, smul_eq_mul, mul_zero, mul_one, add_zero]
    linarith
  have hh := (neg_le_abs _).trans (Complex.abs_im_le_norm (k * (w + (q/2 : ℝ) • Complex.I)))
  rw [norm_mul, mul_add, Complex.add_im, mul_smul_comm, Complex.smul_im,
    Complex.mul_I_im, smul_eq_mul] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left he (norm_nonneg k)]

omit [CompleteSpace H] in
lemma rowR_disk (hu : z ∈ resolventSet ℂ (D*U)) (hs : Dissipative D)
    (hp : UpperForm z U) {x : H} {q : ℝ} (hq : 0 ≤ q) (hb : ReciprocalBound z U x q) :
    ‖⟪x,rowR z D U x⟫_ℂ‖^2 ≤ q * (-(⟪x,rowR z D U x⟫_ℂ).im) := by
  let v := resolvent (D*U) z x
  change ‖⟪x,U v⟫_ℂ‖^2 ≤ q * (-(⟪x,U v⟫_ℂ).im)
  by_cases hv : U v = 0
  · simp [hv]
  have he : (⟪U v,z • v⟫_ℂ).im ≤ -(⟪x,U v⟫_ℂ).im := row_energy hu hs x
  apply scalar_disk hq (by linarith [hp v hv])
  intro u
  have ht := hb (u • v)
  rw [map_smul, inner_smul_right, smul_comm z u, inner_smul_left, inner_smul_right, ← mul_assoc,
    mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (sq_nonneg _)))

omit [CompleteSpace H] in
theorem rowR_slope (hu : z ∈ resolventSet ℂ (D*U)) (hs : Dissipative D) (hp : UpperForm z U)
    {x : H} {q : ℝ} (hq : 0 ≤ q) (hb : ReciprocalBound z U x q) (k : ℂ) :
    -(k * ⟪x,rowR z D U x⟫_ℂ).im ≤ (‖k‖ + k.re) / 2 * q :=
  disk_slope hq (rowR_disk hu hs hp hq hb) k

theorem rowR_contraction (hu : z ∈ resolventSet ℂ (D*U)) (hs : Dissipative D)
    (L : H →L[ℂ] H) (hl : ∀ v, ‖L (U v)‖^2 ≤ (⟪U v,z • v⟫_ℂ).im) :
    ‖L * rowR z D U * adjoint L‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  let y := rowR z D U (adjoint L x)
  have he : ‖L y‖^2 ≤ -(⟪adjoint L x,y⟫_ℂ).im :=
    (hl _).trans (row_energy hu hs _)
  rw [adjoint_inner_left] at he
  have h := he.trans ((neg_le_abs _).trans
    ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm x (L y))))
  change ‖L y‖ ≤ 1 * ‖x‖
  rw [one_mul]
  nlinarith only [h, norm_nonneg x, norm_nonneg (L y)]

end Average
end StrictPolya
end
end

/-! ## The regularized counting trace and its inclusive endpoint limit -/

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


/-- Integrate in operator norm before pairing with the trace class operator. -/
def ray (z : ℂ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  ∫ t in (0:ℝ)..1, resolvent (t • A) z

def regularized (z : ℂ) (A : H →L[ℂ] H) : ℝ := -(tr (ray z A * A)).im / π

theorem regularized_eq (ha : Nuclear A) (hs : IsSelfAdjoint A) (hz : 0 < z.im) :
    regularized z A = -(∫ t in (0:ℝ)..1, tr (resolvent (t • A) z * A)).im / π := by
  unfold regularized ray
  rw [← traceFun_apply ha, ← (traceFun ha).intervalIntegral_comp_comm
    ((ray_continuous hs hz).intervalIntegrable _ _)]
  rfl

lemma ray_diagonal (hs : IsSelfAdjoint A) (hz : 0 < z.im) {x : ℝ} {v : H}
    (he : A v = (x:ℂ) • v) (hv : ‖v‖ = 1) :
    -(⟪v,(ray z A * A) v⟫_ℂ).im / π = step z x := by
  let L := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ H (A v))
  have hi := (ray_continuous hs hz).intervalIntegrable (μ := volume) (0:ℝ) 1
  change -(L (∫ t in (0:ℝ)..1, resolvent (t • A) z)).im / π = _
  rw [← L.intervalIntegral_comp_comm hi, ← Complex.imCLM_apply,
    ← Complex.imCLM.intervalIntegral_comp_comm
      (f := fun t : ℝ => L (resolvent (t • A) z)) ((L.continuous.comp
        (ray_continuous hs hz)).intervalIntegrable _ _),
    ← intervalIntegral.integral_neg, ← intervalIntegral.integral_div, step_ray hz x]
  apply intervalIntegral.integral_congr
  intro t _
  change -(⟪v,resolvent (t • A) z (A v)⟫_ℂ).im / π = _
  rw [he, map_smul, ray_eigen hs hz he, inner_smul_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow, mul_one]
  simp only [div_eq_mul_inv]

theorem regularized_hasSum (ha : Nuclear A) (hs : IsSelfAdjoint A) (hz : 0 < z.im) :
    HasSum (fun i : CompactEigenIndex A => step z i.1.re) (regularized z A) := by
  let b := compactEigenbasis A ha.compact hs
  have ht := hasSum_tr (ha.mul_left (ray z A)) b
  refine HasSum.congr_fun ((Complex.hasSum_im ht).neg.div_const π) ?_
  intro i
  have he : A (b i) = (i.1.re : ℂ) • b i := by
    rw [Complex.conj_eq_iff_re.mp (compactEigenbasis_conj A ha.compact hs i)]
    exact compactEigenbasis_eigen A ha.compact hs i
  exact (ray_diagonal hs hz he (b.orthonormal.norm_eq_one i)).symm

lemma count_tsum (ha : IsCompactOperator A) (hs : IsSelfAdjoint A) {y : ℝ} (hy : 0 < y) :
    (∑' i : CompactEigenIndex A, if y ≤ i.1.re then (1:ℝ) else 0) = compactInclusiveCount A y := by
  let s := {i : CompactEigenIndex A | y ≤ i.1.re}
  let := (compactEigenbasis_threshold_finite A ha hs hy).fintype
  change (∑' i, s.indicator (fun _ => (1:ℝ)) i) = (Nat.card s : ℝ)
  rw [← tsum_subtype, tsum_fintype, Nat.card_eq_fintype_card]
  simp

lemma regularized_abs_le (ha : Nuclear A) (hs : IsSelfAdjoint A) (hz : 0 < z.im)
    {a : ℝ} (hp : 0 < a) (hza : 2*a ≤ z.re) :
    |regularized z A| ≤ a⁻¹ * (extendedTraceNorm A).toReal := by
  let b := compactEigenbasis A ha.compact hs
  rw [← Real.norm_eq_abs, ← (regularized_hasSum ha hs hz).tsum_eq]
  apply le_trans (norm_tsum_le_tsum_norm (regularized_hasSum ha hs hz).summable.norm)
  apply (regularized_hasSum ha hs hz).summable.norm.tsum_le_of_sum_le
  intro s
  apply le_trans _ (mul_le_mul_of_nonneg_left (finite_diagonal_le ha.traceClass b.orthonormal s)
    (inv_nonneg.mpr hp.le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [b, compactEigenbasis_eigen, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (compactEigenbasis A ha.compact hs).orthonormal.norm_eq_one, one_pow, RCLike.ofReal_one, mul_one]
  rw [Real.norm_eq_abs]
  exact (step_linear hp hz hza _).trans
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity))

theorem tendsto_regularized (ha : Nuclear A) (hs : IsSelfAdjoint A) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun r => regularized (edge y r) A) (𝓝[>] 0) (𝓝 (compactInclusiveCount A y : ℝ)) := by
  rw [← count_tsum ha.compact hs hy]
  have hh : 0 < y/4 := by positivity
  apply Tendsto.congr' (f₁ := fun r => ∑' i : CompactEigenIndex A, step (edge y r) i.1.re)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (regularized_hasSum ha hs (edge_upper y hr)).tsum_eq
  apply tendsto_tsum_of_dominated_convergence
    ((eigenvalue_summable ha.traceClass ha.compact hs).mul_left (y/4)⁻¹)
    (fun _ => step_inclusive hy _)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos hy))] with r hr hr' i
  rw [Real.norm_eq_abs]
  exact (step_linear hh (edge_upper y hr) (by rw [edge_re]; linarith) i.1.re).trans
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity))

end Average
end StrictPolya
end
end
