/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Scalar.Differentiation
public import HighDimPolya.Scalar.Quadratic
public import StrictPolya.Pressure.Gram
public import StrictPolya.Pressure.Overlap
public import StrictPolya.Pressure.Sandwich
import Mathlib.Tactic

/-! # Counting under translation and the commutator energy -/

/-! ## Differentiation of translated Gaussian factors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}

/-- Translation in a single coordinate. -/
def shift (j : Fin d) (t : ℝ) : Ambient d := t • EuclideanSpace.single j (1:ℝ)

@[simp] lemma shift_zero (j : Fin d) : shift j 0 = 0 := zero_smul _ _
@[simp] lemma shift_neg (j : Fin d) (t : ℝ) : shift j (-t) = - shift j t := neg_smul _ _
@[simp] lemma shift_apply (j : Fin d) (t : ℝ) : shift j t j = t := by
  simp [shift, EuclideanSpace.single]

lemma shifted_root_deriv (j : Fin d) (ξ : Ambient d) (t : ℝ) :
    HasDerivAt (fun u => root (ξ + shift j u))
      (-M⁻¹ * coordinate j (ξ + shift j t)) t := by
  have hh := hasDerivAt_scalar_shift_argument 0 ((d:ℝ)/2) 0 ξ j t
  simp only [zero_add, sub_zero] at hh
  convert (hh.div_const (2*M)).exp using 1
  · rfl
  · unfold coordinate root radialGap shift
    ring

lemma shifted_second_deriv (j : Fin d) (ξ : Ambient d) (t : ℝ) :
    HasDerivAt (fun u => -M⁻¹ * coordinate j (ξ + shift j u))
      ((M⁻¹)^2 * ((ξ + shift j t) j)^2 * root (ξ + shift j t) -
        M⁻¹ * root (ξ + shift j t)) t := by
  have hc : HasDerivAt (fun u => (ξ + shift j u) j) 1 t := by
    simpa only [zero_add, shift] using hasDerivAt_scalar_shift_coordinate 0 ξ j t
  convert (hc.mul (shifted_root_deriv j ξ t)).const_mul (-M⁻¹) using 1
  · rfl
  · simp only [coordinate]
    ring

lemma shifted_deriv_lipschitz (j : Fin d) (ξ : Ambient d) :
    LipschitzWith (NNReal.mk (4 * peak d) (mul_nonneg (by norm_num) (peak_pos d).le))
      (fun u => -M⁻¹ * coordinate j (ξ + shift j u)) := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun u => (shifted_second_deriv j ξ u).differentiableAt)
  intro u
  rw [(shifted_second_deriv j ξ u).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  rw [NNReal.coe_mk]
  generalize ξ + shift j u = x
  have hr := (root_pos x).le
  have hp := (peak_pos d).le
  have hsq := mul_nonneg (sq_nonneg (x j)) hr
  have hu := square_coordinate_bounded j x
  have hv := root_bound x
  norm_num [M,abs_le]
  constructor <;> linarith

theorem rootOp_deriv (j : Fin d) :
    HasDerivAt (fun t => rootOp (shift j t)) ((-M⁻¹ : ℝ) • coordOp j) 0 := by
  let μ := angularFrequencyMeasure d
  let T : Symbol d := (-M⁻¹ : ℝ) • coordTop j
  have hT : (T : Ambient d → ℂ) =ᵐ[μ] fun ξ => ((-M⁻¹ * coordinate j ξ:ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_smul (-M⁻¹:ℝ) (coordTop j), coordTop_coeFn j] with ξ h h'
    rw [show T ξ = ((-M⁻¹:ℝ) • (coordTop j : Ambient d → ℂ)) ξ from h, Pi.smul_apply, h']
    simp only [Complex.real_smul, Complex.ofReal_mul]
  have ht := boundedMultiplier_hasDerivAt_of_uniform_taylor μ
    (fun t ξ => root (ξ + shift j t)) (fun ξ => -M⁻¹ * coordinate j ξ)
    (fun t => rootTop (shift j t)) T (fun t => rootTop_coeFn _) hT 0
    (4 * peak d / 2) (by have := peak_pos d; positivity)
    (fun t ξ => by
      simpa only [shift_zero, add_zero, NNReal.coe_mk] using scalar_taylor_error_half
        (shifted_root_deriv j ξ) (shifted_deriv_lipschitz j ξ) t 0)
  unfold T at ht
  rw [boundedMultiplier_real_smul] at ht
  exact ht

lemma hasDerivAt_clm_apply_complex {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] {f : ℝ → E →L[ℂ] F} {f' : E →L[ℂ] F}
    {v : ℝ → E} {v' : E} {t : ℝ} (hf : HasDerivAt f f' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => f s (v s)) (f' (v t) + f t v') t := by
  let L := restrictScalarsL ℂ E F ℝ ℝ
  exact (L.hasFDerivAt.comp_hasDerivAt t hf).clm_apply hv

lemma hasDerivAt_clm_complex {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] (L : E →L[ℂ] F)
    {v : ℝ → E} {v' : E} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => L (v s)) (L v') t :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hv

lemma phase_shift (j : Fin d) (t : ℝ) (x : Ambient d) :
    planeWave (-shift j t) x = Complex.exp ((t:ℂ) * (-(x j : ℂ) * Complex.I)) := by
  rw [planeWave, shift, inner_neg_right, inner_smul_right, EuclideanSpace.inner_single_right]
  simp only [RCLike.conj_to_real, one_mul, Complex.ofReal_neg, Complex.ofReal_mul]
  ring_nf


lemma modulation_deriv (hs : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (j : Fin d) (v : ComplexDomainL2 Ω) :
    ∃ w, HasDerivAt (fun t => domainModulation Ω (shift j t) v) w 0 := by
  obtain ⟨R,hR,hbound⟩ := hb.exists_pos_norm_le
  let μ := volume.restrict Ω
  let f (x : Ambient d) : ℂ := -(x j : ℂ) * Complex.I
  have hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ R := by
    filter_upwards [ae_restrict_mem hs] with x hx
    simp only [f, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one]
    exact (PiLp.norm_apply_le x j).trans (hbound x hx)
  have hf' : MemLp f ⊤ μ := memLp_top_of_bound (by unfold f; fun_prop) R hf
  let Dv := boundedMultiplier μ (hf'.toLp f) v
  have hdv : (Dv : Ambient d → ℂ) =ᵐ[μ] fun x => f x * v x := by
    filter_upwards [boundedMultiplier_coeFn μ (hf'.toLp f) v, hf'.coeFn_toLp] with x h h'
    exact h.trans (congrArg (· * v x) h')
  refine ⟨Dv, HasDerivAt.of_isLittleO ?_⟩
  have hO : (fun t : ℝ => domainModulation Ω (shift j t) v -
      domainModulation Ω (shift j 0) v - (t-0) • Dv) =O[𝓝 0] (fun t : ℝ => ‖t-0‖^2) := by
    apply Asymptotics.IsBigO.of_bound (R^2 * ‖v‖)
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (one_div_pos.mpr hR)] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    rw [shift_zero, domainModulation_zero, sub_zero, Real.norm_of_nonneg (sq_nonneg _)]
    have ho : ‖domainModulation Ω (shift j t) v - v - t • Dv‖ ≤ (‖t‖ * R)^2 * ‖v‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub (domainModulation Ω (shift j t) v - v) (t • Dv),
        Lp.coeFn_sub (domainModulation Ω (shift j t) v) v, Lp.coeFn_smul t Dv,
        domainModulation_coeFn Ω (shift j t) v, hdv, hf] with x hsub hdif hsm hm hD hx
      rw [hsub, Pi.sub_apply, hdif, Pi.sub_apply, hsm, Pi.smul_apply, hm, hD, phase_shift,
        Complex.real_smul]
      have h₁ : ‖(t:ℂ) * f x‖ ≤ ‖t‖ * R := by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      have h₂ := Complex.norm_exp_sub_one_sub_id_le
        (h₁.trans ((lt_div_iff₀ hR).mp ht).le)
      change ‖Complex.exp ((t:ℂ) * f x) * v x - v x - (t:ℂ)*(f x * v x)‖ ≤ _
      rw [show Complex.exp ((t:ℂ) * f x) * v x - v x - (t:ℂ)*(f x * v x) =
        (Complex.exp ((t:ℂ)*f x) - 1 - (t:ℂ)*f x) * v x by ring, norm_mul]
      exact mul_le_mul_of_nonneg_right (h₂.trans (pow_le_pow_left₀ (norm_nonneg _) h₁ _))
        (norm_nonneg _)
    exact ho.trans_eq (by ring)
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub 0 (by norm_num : 1 < 2))

end StrictPolya.Pressure
end
end

/-! ## Coordinate identities under translations -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}

/-- Product by a coordinate, defined on positive eigenvectors of the
Gaussian sandwich via the bounded multiplier ξⱼ √X. -/
def coordVector (hs : MeasurableSet Ω) (y : ℝ) (v : Freq d) (j : Fin d) : Freq d :=
  (y⁻¹:ℝ) • coordOp j (domainFourierProjection hs (rootOp 0 v))

lemma coordVector_scaled (hs : MeasurableSet Ω) {y : ℝ} (hy : 0 < y) (v : Freq d)
    (j : Fin d) :
    coordOp j (domainFourierProjection hs (rootOp 0 v)) = (y:ℂ) • coordVector hs y v j := by
  rw [coordVector, Complex.coe_smul, smul_smul, mul_inv_cancel₀ hy.ne', one_smul]

lemma coordVector_coeFn (hs : MeasurableSet Ω) {y : ℝ} (hy : 0 < y)
    {v : Freq d} (hv : sandwich hs v = (y:ℂ) • v) (j : Fin d) :
    (coordVector hs y v j : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (ξ j:ℂ) * v ξ := by
  let u := domainFourierProjection hs (rootOp 0 v)
  have hh : rootOp 0 u = (y:ℂ) • v := (sandwich_apply hs v).symm.trans hv
  have hr := rootOp_zero_coeFn u
  rw [hh] at hr
  filter_upwards [Lp.coeFn_smul (y⁻¹ : ℝ) (coordOp j u), coordOp_coeFn j u,
    hr, Lp.coeFn_smul (y:ℂ) v] with ξ hv' hc h hs'
  rw [hs', Pi.smul_apply, smul_eq_mul] at h
  change ((y⁻¹ : ℝ) • coordOp j u : Freq d) ξ = _
  rw [hv', Pi.smul_apply, Complex.real_smul, hc, coordinate, Complex.ofReal_mul,
    mul_assoc (ξ j : ℂ), ← h, Complex.ofReal_inv]
  have hn : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp

lemma rootOp_coordVector (hs : MeasurableSet Ω) {y : ℝ} (hy : 0 < y)
    {v : Freq d} (hv : sandwich hs v = (y:ℂ) • v) (j : Fin d) :
    coordOp j v = rootOp 0 (coordVector hs y v j) := by
  apply Lp.ext
  filter_upwards [coordVector_coeFn hs hy hv j, coordOp_coeFn j v,
    rootOp_zero_coeFn (coordVector hs y v j)] with ξ h hc hr
  rw [hc, hr, h, coordinate, Complex.ofReal_mul]
  ring

lemma rootOp_translation (r : Ambient d) (v : Freq d) :
    rootOp r (frequencyTranslation d r v) = frequencyTranslation d r (rootOp 0 v) := by
  apply Lp.ext
  filter_upwards [rootOp_coeFn r (frequencyTranslation d r v), frequencyTranslation_coeFn r v,
    frequencyTranslation_coeFn r (rootOp 0 v),
    (measurePreserving_add_right (angularFrequencyMeasure d) r).quasiMeasurePreserving.ae
      (rootOp_zero_coeFn v)] with ξ h h' ht hu
  rw [h, h', ht]
  exact hu.symm


lemma coord_selfadjoint {j : Fin d} {v w x z : Freq d}
    (hx : (x : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (ξ j:ℂ) * v ξ)
    (hz : (z : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (ξ j:ℂ) * w ξ) :
    ⟪x,w⟫_ℂ = ⟪v,z⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx, hz] with ξ hx' hz'
  change ⟪x ξ,w ξ⟫_ℂ = ⟪v ξ,z ξ⟫_ℂ
  rw [hx', hz', RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

lemma translated_coord {j : Fin d} {v x : Freq d}
    (hx : (x : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (ξ j:ℂ) * v ξ)
    (t : ℝ) :
    (frequencyTranslation d (shift j t) x - (t:ℂ) • frequencyTranslation d (shift j t) v :
      Freq d) =ᵐ[angularFrequencyMeasure d]
        fun ξ => (ξ j:ℂ) * frequencyTranslation d (shift j t) v ξ := by
  let r := shift j t
  filter_upwards [Lp.coeFn_sub (frequencyTranslation d r x)
      ((t:ℂ) • frequencyTranslation d r v), frequencyTranslation_coeFn r x,
    Lp.coeFn_smul (t:ℂ) (frequencyTranslation d r v), frequencyTranslation_coeFn r v,
    (measurePreserving_add_right (angularFrequencyMeasure d) r).quasiMeasurePreserving.ae hx]
    with ξ h hx' hsm hv hu
  change x (ξ + r) = (↑((ξ + r) j):ℂ) * v (ξ + r) at hu
  rw [h, Pi.sub_apply, hx', hu, PiLp.add_apply, shift_apply, hsm, Pi.smul_apply,
    smul_eq_mul, hv, Complex.ofReal_add]
  ring

lemma coordinate_correlation {j : Fin d} {v x : Freq d}
    (hx : (x : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (ξ j:ℂ) * v ξ)
    (t : ℝ) :
    ⟪x,frequencyTranslation d (shift j t) v⟫_ℂ =
      ⟪frequencyTranslation d (shift j (-t)) v,x⟫_ℂ -
        t • ⟪frequencyTranslation d (shift j (-t)) v,v⟫_ℂ := by
  rw [← (frequencyTranslation d (shift j (-t))).inner_map_map x
    (frequencyTranslation d (shift j t) v), frequencyTranslation_add, shift_neg, neg_add_cancel,
    frequencyTranslation_zero]
  have h := coord_selfadjoint (translated_coord hx (-t)) hx
  rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.ofReal_neg, neg_mul,
    sub_neg_eq_add, shift_neg] at h
  rw [Complex.real_smul]
  exact eq_sub_of_add_eq h


lemma coord_translation_deriv {j : Fin d} {v x w : Freq d}
    (hx : (x : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (ξ j:ℂ) * v ξ)
    (hn : ‖v‖ = 1)
    (hw : HasDerivAt (fun t => frequencyTranslation d (shift j t) v) w 0) :
    (⟪x,w⟫_ℂ).re = -1/2 := by
  have hw' : HasDerivAt (fun t => frequencyTranslation d (shift j (-t)) v) (-w) 0 := by
    have hh : HasDerivAt (fun t => frequencyTranslation d (shift j t) v) w (-(0:ℝ)) := by
      rwa [neg_zero]
    simpa only [Function.comp_def, id_eq, neg_smul, one_smul] using
      hh.scomp 0 (hasDerivAt_id (0:ℝ)).neg
  have h₁ := (hasDerivAt_const (0:ℝ) x).inner ℂ hw
  have h₂ := (hw'.inner ℂ (hasDerivAt_const (0:ℝ) x)).sub
    ((hasDerivAt_id (0:ℝ)).smul (hw'.inner ℂ (hasDerivAt_const (0:ℝ) v)))
  have he := h₁.unique (h₂.congr_of_eventuallyEq
    (Eventually.of_forall fun t => coordinate_correlation hx t))
  simp only [inner_zero_left, inner_zero_right, zero_add, add_zero, neg_zero, shift_zero,
    frequencyTranslation_zero, id_eq, zero_smul, one_smul, inner_neg_left,
    inner_self_eq_norm_sq_to_K, hn, ← inner_conj_symm w x] at he
  have h := congrArg Complex.re he
  simp only [Complex.sub_re, Complex.neg_re, Complex.conj_re] at h
  norm_num at h
  linarith

end StrictPolya.Pressure
end
end

/-! ## The Gaussian virial identity on a finite-volume open set -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}

variable [IsFiniteMeasure (volume.restrict Ω)]
variable {v w : Freq d} {y : ℝ}

lemma eigen_translation_deriv (hs : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (hy : 0 < y) (hv : sandwich hs v = (y:ℂ) • v) (j : Fin d) :
    ∃ w, HasDerivAt (fun t => frequencyTranslation d (shift j t) v) w 0 := by
  let u := adjoint (factor hs) v
  obtain ⟨w,hw⟩ := modulation_deriv hs hb j u
  let T := (domainFourierIsometry hs).toContinuousLinearMap
  have ha := hasDerivAt_clm_complex T hw
  have hr := hasDerivAt_clm_apply_complex (rootOp_deriv j) ha
  have ht := hr.const_smul ((y:ℂ)⁻¹)
  refine ⟨_, ht.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)⟩
  change frequencyTranslation d (shift j t) v = (y:ℂ)⁻¹ •
    rootOp (shift j t) (domainFourierIsometry hs (domainModulation Ω (shift j t) u))
  have he : rootOp 0 (domainFourierIsometry hs u) = (y:ℂ) • v := hv
  have hn : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [domainModulation_fourier, rootOp_translation, he, map_smul, inv_smul_smul₀ hn]

lemma eigen_translation (hs : MeasurableSet Ω)
    (hv : sandwich hs v = (y:ℂ) • v) (r : Ambient d) :
    rootOp r (domainFourierProjection hs (rootOp r (frequencyTranslation d r v))) =
      (y:ℂ) • frequencyTranslation d r v := by
  rw [rootOp_translation, domainFourierProjection_translation, rootOp_translation,
    ← sandwich_apply, hv, map_smul]

lemma eigen_translation_relation (hs : MeasurableSet Ω)
    (hy : 0 < y) (hv : sandwich hs v = (y:ℂ) • v) (j : Fin d)
    (hw : HasDerivAt (fun t => frequencyTranslation d (shift j t) v) w 0) :
    (M:ℂ) • (sandwich hs w - (y:ℂ) • w) =
      (y:ℂ) • coordVector hs y v j + sandwich hs (coordVector hs y v j) := by
  have h₁ := hasDerivAt_clm_apply_complex (rootOp_deriv j) hw
  have h₂ := hasDerivAt_clm_complex (domainFourierProjection hs) h₁
  have h₃ := hasDerivAt_clm_apply_complex (rootOp_deriv j) h₂
  have he := h₃.unique ((hw.const_smul (y:ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => eigen_translation hs hv (shift j t)))
  simp only [shift_zero, frequencyTranslation_zero, smul_apply, coordVector_scaled hs hy,
    rootOp_coordVector hs hy hv, map_add, ← Complex.coe_smul (-M⁻¹), map_smul,
    ← sandwich_apply] at he
  have hg := congrArg (fun z : Freq d => (M:ℂ) • z) he
  change (M:ℂ) • (_ + (_ + _)) = (M:ℂ) • ((y:ℂ) • w) at hg
  rw [smul_add, smul_add, smul_smul, smul_smul (M:ℂ) (((-M⁻¹:ℝ):ℂ))] at hg
  have hM : (M:ℂ) * ((-M⁻¹:ℝ):ℂ) = -1 := by
    rw [← Complex.ofReal_mul, mul_neg, mul_inv_cancel₀ M_pos.ne']
    norm_num
  rw [hM, neg_one_smul, neg_one_smul] at hg
  rw [smul_sub]
  linear_combination (norm := module) hg


/-- Spectral index of the Gaussian sandwich. -/
abbrev Idx (hs : MeasurableSet Ω) := CompactEigenIndex (sandwich hs)

/-- Real eigenvalue, allowing zero for the nullspace. -/
def eig {hs : MeasurableSet Ω} (i : Idx hs) : ℝ := i.1.re

/-- Complete eigenbasis including the nullspace. -/
def basis (hs : MeasurableSet Ω) : HilbertBasis (Idx hs) ℂ (Freq d) :=
  compactEigenbasis (sandwich hs) (sandwich_compact hs) (sandwich_sa hs)

lemma basis_eigen {hs : MeasurableSet Ω} (i : Idx hs) :
    sandwich hs (basis hs i) = (eig i:ℂ) • basis hs i := by
  have he : (eig i:ℂ) = i.1 := Complex.conj_eq_iff_re.mp
    (compactEigenbasis_conj (sandwich hs) (sandwich_compact hs) (sandwich_sa hs) i)
  rw [he]
  exact compactEigenbasis_eigen (sandwich hs) (sandwich_compact hs) (sandwich_sa hs) i

lemma eig_nonneg {hs : MeasurableSet Ω} (i : Idx hs) : 0 ≤ eig i := by
  have h := (sandwich_positive hs).re_inner_nonneg_left (basis hs i)
  rw [basis_eigen, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
    (basis hs).orthonormal.norm_eq_one] at h
  simpa using h

/-- Coordinate matrix element squared, summed over the ambient basis. -/
def entry {hs : MeasurableSet Ω} (i k : Idx hs) : ℝ :=
  ∑ j, ‖⟪basis hs k, coordVector hs (eig i) (basis hs i) j⟫_ℂ‖ ^ 2

/-- Frequency second moment of one eigenvector. -/
def radius {hs : MeasurableSet Ω} (i : Idx hs) : ℝ :=
  ∑ j, ‖coordVector hs (eig i) (basis hs i) j‖ ^ 2

lemma entry_nonneg {hs : MeasurableSet Ω} (i k : Idx hs) : 0 ≤ entry i k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma entry_sum {hs : MeasurableSet Ω} (i : Idx hs) : HasSum (entry i) (radius i) :=
  hasSum_sum (fun j _ => hasSum_norm_sq_inner (basis hs)
    (coordVector hs (eig i) (basis hs i) j))

lemma entry_symm {hs : MeasurableSet Ω} {i k : Idx hs} (hi : 0 < eig i) (hk : 0 < eig k) :
    entry i k = entry k i := by
  apply Finset.sum_congr rfl
  intro j _
  have h := coord_selfadjoint (coordVector_coeFn hs hk (basis_eigen k) j)
    (coordVector_coeFn hs hi (basis_eigen i) j)
  rw [← h, norm_inner_symm]


lemma basis_virial_data {hs : MeasurableSet Ω} (hb : Bornology.IsBounded Ω)
    {i : Idx hs} (hi : 0 < eig i) (j : Fin d) :
    ∃ w : Freq d, (M:ℂ) • (sandwich hs w - (eig i:ℂ) • w) =
      (eig i:ℂ) • coordVector hs (eig i) (basis hs i) j +
      sandwich hs (coordVector hs (eig i) (basis hs i) j) ∧
      (⟪coordVector hs (eig i) (basis hs i) j,w⟫_ℂ).re = -1/2 := by
  obtain ⟨w,hw⟩ := eigen_translation_deriv hs hb hi (basis_eigen i) j
  exact ⟨w,eigen_translation_relation hs hi (basis_eigen i) j hw,
    coord_translation_deriv (coordVector_coeFn hs hi (basis_eigen i) j)
      ((basis hs).orthonormal.norm_eq_one i) hw⟩

theorem entry_zero_of_eq {hs : MeasurableSet Ω} (hb : Bornology.IsBounded Ω)
    {i k : Idx hs} (hi : 0 < eig i) (he : eig k = eig i) : entry i k = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨w,hw,_⟩ := basis_virial_data hb hi j
  have he' := basis_eigen k
  rw [he] at he'
  rw [virial_equal_zero (sandwich_sa hs) hi he' hw, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/-- Exact virial identity for the two level weights. -/
theorem entry_virial {hs : MeasurableSet Ω} (hb : Bornology.IsBounded Ω)
    {i : Idx hs} (hi : 0 < eig i) (p ℓ t : ℝ) :
    HasSum (fun k : Idx hs => ordered p ℓ t (eig i) (eig k) * entry i k)
      (slope p ℓ t (eig i) * (eig i / t) * radius i -
        (d:ℝ)/2 * M * primitive p ℓ t (eig i)) :=
  summed_virial (sandwich_sa hs) (basis hs) eig basis_eigen hi
    (coordVector hs (eig i) (basis hs i)) (basis_virial_data hb hi) p ℓ t

end StrictPolya.Pressure
end
end

/-! ## Translation of the squared Fourier kernel -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {Ω : Set (Ambient d)}
variable [IsFiniteMeasure (volume.restrict Ω)]

theorem kernel_translation (hs : MeasurableSet Ω) {g : Ambient d → Ambient d → ℝ}
    (hc : Continuous (Function.uncurry g)) (hg : ∀ ξ η, 0 ≤ g ξ η) :
    (∫⁻ ξ, ∫⁻ η, ENNReal.ofReal (g ξ η * ‖domainFourierIndicator Ω (ξ-η)‖^2)
      ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d) =
    ∫⁻ v, ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2) *
      (∫⁻ η, ENNReal.ofReal (g (η+v) η) ∂angularFrequencyMeasure d)
      ∂angularFrequencyMeasure d := by
  have hf : volume Ω < ⊤ := by simpa using measure_lt_top (volume.restrict Ω) Set.univ
  have hf' := domainFourierIndicator_continuous hs hf
  have ha : Continuous (fun q : Ambient d × Ambient d => g q.1 q.2 *
      ‖domainFourierIndicator Ω (q.1 - q.2)‖^2) :=
    hc.mul ((hf'.comp (continuous_fst.sub continuous_snd)).norm.pow 2)
  rw [lintegral_lintegral_swap ha.measurable.ennreal_ofReal.aemeasurable]
  have ht (η : Ambient d) :
      (∫⁻ ξ, ENNReal.ofReal (g ξ η * ‖domainFourierIndicator Ω (ξ-η)‖^2)
        ∂angularFrequencyMeasure d) =
      ∫⁻ v, ENNReal.ofReal (g (η+v) η) * ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)
        ∂angularFrequencyMeasure d := by
    rw [← lintegral_add_left_eq_self (μ := angularFrequencyMeasure d) _ η]
    apply lintegral_congr
    intro v
    rw [add_sub_cancel_left, ENNReal.ofReal_mul (hg _ _)]
  simp_rw [ht]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro v
    rw [lintegral_mul_const', mul_comm]
    exact ENNReal.ofReal_ne_top
  · exact (((hc.comp ((continuous_fst.add continuous_snd).prodMk continuous_fst)).measurable
      |>.ennreal_ofReal).mul ((hf'.norm.pow 2).measurable.comp measurable_snd
        |>.ennreal_ofReal)).aemeasurable


lemma weighted_gram_energy (hs : MeasurableSet Ω) {ι : Type*} [Countable ι]
    (c : HilbertBasis ι ℂ (Freq d)) {a : Freq d} {B : Symbol d}
    (ha : (a : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] B)
    {g : Ambient d → ℝ} (hc : Continuous g) (hg : ∀ ξ, 0 ≤ g ξ)
    (he : ∀ᵐ ξ ∂angularFrequencyMeasure d, ‖a ξ‖^2 = g ξ) :
    hilbertSchmidtEnergy ((weightedDomainFourier Ω a).comp
      (adjoint (weightedDomainFourier Ω a))) c =
    ∫⁻ v, ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2) *
      (∫⁻ η, ENNReal.ofReal (g (η+v) * g η) ∂angularFrequencyMeasure d)
      ∂angularFrequencyMeasure d := by
  have hF : (weightedDomainFourier Ω a).comp (adjoint (weightedDomainFourier Ω a)) =
      weightedFourierProjection hs a * boundedMultiplier _ (star B) := by
    rw [weightedDomainFourier_eq_bounded hs a B ha, adjoint_comp, boundedMultiplier_adjoint,
      weightedFourierProjection_eq_bounded hs a B ha]
    rfl
  rw [hF, hilbertSchmidtEnergy_eq_lintegral_kernel _ _ c _
    (l2MultiplierSandwichRow_memLp hs a (star B)).aestronglyMeasurable
    (l2MultiplierSandwich_row_coeFn hs a (star B))]
  have hc' : Continuous (Function.uncurry (fun ξ η => g ξ * g η)) :=
    (hc.comp continuous_fst).mul (hc.comp continuous_snd)
  rw [← kernel_translation hs hc' (fun ξ η => mul_nonneg (hg ξ) (hg η))]
  apply lintegral_congr_ae
  filter_upwards [he] with ξ hξ
  rw [ofReal_sq_norm_L2]
  apply lintegral_congr_ae
  filter_upwards [l2MultiplierSandwichRow_coeFn hs a (star B) ξ,
    Lp.coeFn_star B, ha, he] with η hr hB ha' hη
  rw [hr, Complex.norm_conj, norm_mul, norm_mul, hB, Pi.star_apply, norm_star,
    ← ha', mul_pow, mul_pow, hξ, hη]

lemma weighted_gram_orthonormal (hs : MeasurableSet Ω) {a : Freq d} {B : Symbol d}
    (ha : (a : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] B)
    {g : Ambient d → ℝ} (hc : Continuous g) (hg : ∀ ξ, 0 ≤ g ξ)
    (he : ∀ᵐ ξ ∂angularFrequencyMeasure d, ‖a ξ‖^2 = g ξ)
    {ι : Type*} [Fintype ι] {u : ι → ComplexDomainL2 Ω} (hu : Orthonormal ℂ u) :
    ENNReal.ofReal (∑ i, (‖weightedDomainFourier Ω a (u i)‖^2)^2) ≤
    ∫⁻ v, ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2) *
      (∫⁻ η, ENNReal.ofReal (g (η+v) * g η) ∂angularFrequencyMeasure d)
      ∂angularFrequencyMeasure d := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have := hilbertBasis_countable_of_separable b
  have := hilbertBasis_countable_of_separable (basis hs)
  have hf : volume Ω < ⊤ := by simpa using measure_lt_top (volume.restrict Ω) Set.univ
  have hT : hilbertSchmidtEnergy (weightedDomainFourier Ω a) b < ⊤ := by
    rw [weightedDomainFourier_energy]
    exact ENNReal.mul_lt_top hf ENNReal.ofReal_lt_top
  rw [← weighted_gram_energy hs (basis hs) ha hc hg he]
  exact orthonormal_fourth_moment _ b _ hT hu

end StrictPolya.Pressure
end
end

/-! ## Fourier probability densities of the companion eigenvectors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {Ω : Set (Ambient d)}
variable [IsFiniteMeasure (volume.restrict Ω)] {hs : MeasurableSet Ω}

def physical (i : Idx hs) : ComplexDomainL2 Ω := companion hs (eig i) (basis hs i)

def waveWeight (i : Idx hs) (ξ : Ambient d) : ℝ :=
  ‖⟪physical i, planeWaveVector Ω ξ⟫_ℂ‖^2

lemma physical_norm {i : Idx hs} (hi : 0 < eig i) : ‖physical i‖ = 1 :=
  companion_norm hs hi (basis_eigen i) ((basis hs).orthonormal.norm_eq_one i)

lemma physical_orthonormal {s : Finset (Idx hs)} (hp : ∀ i ∈ s, 0 < eig i) :
    Orthonormal ℂ (fun i : s => physical i.val) :=
  companion_orthonormal hs ((basis hs).orthonormal.comp Subtype.val Subtype.val_injective)
    (fun i : s => hp i.1 i.2) (fun i => basis_eigen i.1)

lemma physical_factor {i : Idx hs} (hi : 0 < eig i) :
    factor hs (physical i) = Real.sqrt (eig i) • basis hs i :=
  companion_factor hs hi (basis_eigen i)

lemma waveWeight_nonneg (i : Idx hs) (ξ : Ambient d) : 0 ≤ waveWeight i ξ :=
  sq_nonneg _

lemma waveWeight_sum_le {s : Finset (Idx hs)} (hp : ∀ i ∈ s, 0 < eig i) (ξ : Ambient d) :
    ∑ i ∈ s, waveWeight i ξ ≤ realVolume Ω := by
  rw [← Finset.sum_attach, ← planeWaveVector_real_sq_norm Ω ξ]
  exact (physical_orthonormal hp).sum_inner_products_le _

lemma waveWeight_le {i : Idx hs} (hi : 0 < eig i) (ξ : Ambient d) :
    waveWeight i ξ ≤ realVolume Ω := by
  have h : ∀ k ∈ ({i} : Finset (Idx hs)), 0 < eig k := by simpa
  simpa using waveWeight_sum_le h ξ

lemma waveWeight_ae (i : Idx hs) :
    waveWeight i =ᵐ[angularFrequencyMeasure d]
      fun ξ => ‖domainFourierIsometry hs (physical i) ξ‖^2 := by
  have h : (domainFourierIsometry hs (physical i) : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ⟪planeWaveVector Ω ξ, physical i⟫_ℂ :=
    angularFourierL2_zeroExtend_coeFn hs (physical i)
  filter_upwards [h] with ξ he
  rw [waveWeight, he, norm_inner_symm]

lemma freq_integrable (v : Freq d) :
    Integrable (fun ξ => ‖v ξ‖^2) (angularFrequencyMeasure d) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)

lemma waveWeight_integrable (i : Idx hs) : Integrable (waveWeight i) (angularFrequencyMeasure d) :=
  (freq_integrable (domainFourierIsometry hs (physical i))).congr (waveWeight_ae i).symm

lemma waveWeight_integral {i : Idx hs} (hi : 0 < eig i) :
    (∫ ξ, waveWeight i ξ ∂angularFrequencyMeasure d) = 1 := by
  rw [integral_congr_ae (waveWeight_ae i), ← sq_norm_L2_eq_integral, LinearIsometry.norm_map,
    physical_norm hi, one_pow]

lemma symbol_weight_ae {i : Idx hs} (hi : 0 < eig i) :
    (fun ξ => pressureSymbol ξ * waveWeight i ξ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => eig i * ‖basis hs i ξ‖^2 := by
  have h := factor_coeFn hs (physical i)
  rw [physical_factor hi] at h
  filter_upwards [h, waveWeight_ae i, Lp.coeFn_smul (Real.sqrt (eig i)) (basis hs i)]
    with ξ he hw hv
  rw [hv, Pi.smul_apply] at he
  have ht := congrArg (fun z : ℂ => ‖z‖^2) he
  simp only [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    sq_sqrt hi.le, sq_root] at ht
  rw [hw]
  exact ht.symm

lemma symbol_weight_integrable {i : Idx hs} (hi : 0 < eig i) :
    Integrable (fun ξ => pressureSymbol ξ * waveWeight i ξ) (angularFrequencyMeasure d) :=
  ((freq_integrable (basis hs i)).const_mul _).congr (symbol_weight_ae hi).symm

lemma symbol_weight_integral {i : Idx hs} (hi : 0 < eig i) :
    (∫ ξ, pressureSymbol ξ * waveWeight i ξ ∂angularFrequencyMeasure d) = eig i := by
  rw [integral_congr_ae (symbol_weight_ae hi), integral_const_mul, ← sq_norm_L2_eq_integral,
    (basis hs).orthonormal.norm_eq_one, one_pow, mul_one]

lemma radius_weight_ae {i : Idx hs} (hi : 0 < eig i) :
    (fun ξ => ‖ξ‖^2 * (pressureSymbol ξ * waveWeight i ξ)) =ᵐ[angularFrequencyMeasure d]
      fun ξ => eig i * ∑ j, ‖coordVector hs (eig i) (basis hs i) j ξ‖^2 := by
  have hcoord : ∀ᵐ ξ ∂angularFrequencyMeasure d, ∀ j,
      coordVector hs (eig i) (basis hs i) j ξ = (ξ j:ℂ) * basis hs i ξ :=
    ae_all_iff.mpr fun j => coordVector_coeFn hs hi (basis_eigen i) j
  filter_upwards [symbol_weight_ae hi, hcoord] with ξ hw hc
  rw [hw, mul_left_comm, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  simp only [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma radius_weight_integrable {i : Idx hs} (hi : 0 < eig i) :
    Integrable (fun ξ => ‖ξ‖^2 * (pressureSymbol ξ * waveWeight i ξ))
      (angularFrequencyMeasure d) :=
  ((integrable_finsetSum Finset.univ
    (fun j _ => freq_integrable (coordVector hs (eig i) (basis hs i) j))).const_mul _).congr
      (radius_weight_ae hi).symm

lemma radius_weight_integral {i : Idx hs} (hi : 0 < eig i) :
    (∫ ξ, ‖ξ‖^2 * (pressureSymbol ξ * waveWeight i ξ) ∂angularFrequencyMeasure d) =
      eig i * radius i := by
  rw [integral_congr_ae (radius_weight_ae hi), integral_const_mul, integral_finsetSum _ (fun j _ =>
    freq_integrable (coordVector hs (eig i) (basis hs i) j))]
  simp only [← sq_norm_L2_eq_integral, radius]

lemma mul_waveWeight_integrable {i : Idx hs} (hi : 0 < eig i) {g : Ambient d → ℝ}
    (hg : Integrable g (angularFrequencyMeasure d)) :
    Integrable (fun ξ => g ξ * waveWeight i ξ) (angularFrequencyMeasure d) := by
  apply (hg.norm.mul_const (realVolume Ω)).mono' (hg.aestronglyMeasurable.mul
    (waveWeight_integrable i).aestronglyMeasurable)
  exact Eventually.of_forall fun ξ => by
    rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (waveWeight_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (waveWeight_le hi ξ) (norm_nonneg _)

lemma mul_waveWeight_sum {s : Finset (Idx hs)} (hp : ∀ i ∈ s, 0 < eig i)
    {g : Ambient d → ℝ} (hg : Integrable g (angularFrequencyMeasure d)) (hn : ∀ ξ, 0 ≤ g ξ) :
    ∑ i ∈ s, (∫ ξ, g ξ * waveWeight i ξ ∂angularFrequencyMeasure d) ≤
      realVolume Ω * (∫ ξ, g ξ ∂angularFrequencyMeasure d) := by
  rw [← integral_finsetSum s (fun i hi => mul_waveWeight_integrable (hp i hi) hg),
    ← integral_const_mul]
  apply integral_mono (integrable_finsetSum s (fun i hi =>
    mul_waveWeight_integrable (hp i hi) hg)) (hg.const_mul _)
  intro ξ
  dsimp only
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (waveWeight_sum_le hp ξ) (hn ξ)

end StrictPolya.Pressure
end
end

/-! ## Quantitative loss from the compressed square ramp -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

variable {d : ℕ} {Ω : Set (Ambient d)}
variable [IsFiniteMeasure (volume.restrict Ω)] {hs : MeasurableSet Ω}

lemma differential_ramp_le {i : Idx hs} (hi : 0 < eig i) (ℓ : ℝ) :
    ramp (level ℓ) (eig i) ≤
      ∫ ξ, ramp (level ℓ) (pressureSymbol ξ) * waveWeight i ξ ∂angularFrequencyMeasure d := by
  apply max_le
  · have h := ((symbol_weight_integrable hi).div_const (level ℓ)).sub
      (waveWeight_integrable i)
    have he : (∫ ξ, ((pressureSymbol ξ * waveWeight i ξ) / level ℓ - waveWeight i ξ)
        ∂angularFrequencyMeasure d) = eig i / level ℓ - 1 := by
      rw [integral_sub ((symbol_weight_integrable hi).div_const _) (waveWeight_integrable i),
        integral_div, symbol_weight_integral hi, waveWeight_integral hi]
    rw [← he]
    apply integral_mono h (mul_waveWeight_integrable hi (ramp_integrable ℓ))
    intro ξ
    dsimp only [Pi.sub_apply]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (waveWeight_nonneg _ _))
    exact le_of_eq (by ring)
  · exact integral_nonneg fun ξ => mul_nonneg (ramp_nonneg _ _) (waveWeight_nonneg _ _)

lemma ramp_root_classes (d : ℕ) (ℓ : ℝ) :
    ∃ (a : Freq d) (B : Symbol d), (a : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] B ∧
      ∀ᵐ ξ ∂angularFrequencyMeasure d, ‖a ξ‖^2 = ramp (level ℓ) (pressureSymbol ξ) := by
  let r := fun ξ : Ambient d => (Real.sqrt (ramp (level ℓ) (pressureSymbol ξ)):ℂ)
  have hc : Continuous r :=
    Complex.continuous_ofReal.comp ((ramp_continuous _).comp continuous_symbol).sqrt
  have hr (ξ : Ambient d) : ‖r ξ‖^2 = ramp (level ℓ) (pressureSymbol ξ) := by
    rw [show r ξ = _ from rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      sq_sqrt (ramp_nonneg _ _)]
  have hm : MemLp r 2 (angularFrequencyMeasure d) := by
    rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
    simp_rw [hr]
    exact ramp_integrable ℓ
  have hq := level_pos ℓ
  have hb : MemLp r ⊤ (angularFrequencyMeasure d) := by
    refine memLp_top_of_bound hc.aestronglyMeasurable (Real.sqrt (peak d ^ 2 / level ℓ))
      (Eventually.of_forall fun ξ => ?_)
    rw [← sqrt_sq (norm_nonneg (r ξ)), hr]
    apply sqrt_le_sqrt
    exact max_le ((sub_le_self _ zero_le_one).trans
      (div_le_div_of_nonneg_right (symbol_bound ξ) hq.le)) (by positivity)
  refine ⟨hm.toLp r, hb.toLp r, hm.coeFn_toLp.trans hb.coeFn_toLp.symm, ?_⟩
  filter_upwards [hm.coeFn_toLp] with ξ he
  rw [he,hr]

lemma weighted_fourier_waveWeight (a : Freq d) (i : Idx hs)
    {f : Ambient d → ℝ} (hf : ∀ᵐ ξ ∂angularFrequencyMeasure d, ‖a ξ‖^2 = f ξ) :
    ‖weightedDomainFourier Ω a (physical i)‖^2 =
      ∫ ξ, f ξ * waveWeight i ξ ∂angularFrequencyMeasure d := by
  rw [sq_norm_L2_eq_integral]
  apply integral_congr_ae
  filter_upwards [weightedDomainFourier_coeFn Ω a (physical i), hf] with ξ hw hξ
  rw [hw,norm_mul,mul_pow,hξ,waveWeight,norm_inner_symm]

theorem compressed_square_loss (hd : 100000000 ≤ d) {ℓ : ℝ} (hℓ : |ℓ| ≤ 0.0022)
    {s : Finset (Idx hs)} (hp : ∀ i ∈ s, 0 < eig i) :
    0.9975 * heatLoss Ω (1/4) ≤ C ((d:ℝ)/2) ℓ *
      (realVolume Ω * (∫ ξ, ramp (level ℓ) (pressureSymbol ξ)^2 ∂angularFrequencyMeasure d)
        - ∑ i ∈ s, ramp (level ℓ) (eig i)^2) := by
  have hf : volume Ω < ⊤ := by simpa using measure_lt_top (volume.restrict Ω) Set.univ
  refine second_moment_loss hd hℓ hs hf ?_
  obtain ⟨a,B,ha,hr⟩ := ramp_root_classes d ℓ
  have hc := (ramp_continuous (level ℓ)).comp (continuous_symbol (d := d))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (weighted_gram_orthonormal hs ha hc
    (fun ξ => ramp_nonneg _ _) hr (physical_orthonormal hp))
  rw [← Finset.sum_attach]
  apply Finset.sum_le_sum
  intro i _
  rw [weighted_fourier_waveWeight a _ hr]
  exact pow_le_pow_left₀ (ramp_nonneg _ _) (differential_ramp_le (hp i.1 i.2) ℓ) _

end StrictPolya.Pressure
end
end

/-! ## Reduction of the counting error to a signed spectral sum -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

variable {d : ℕ} {Ω : Set (Ambient d)}

/-- Tangent with the closed endpoint convention at the threshold. -/
def countTangent (p ℓ q y : ℝ) := if q ≤ y then tangent p ℓ q y else 0

lemma count_tangent_le {p ℓ : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022) (y s : ℝ) :
    cut (level ℓ) y - C p ℓ * ramp (level ℓ) y^2 +
      countTangent p ℓ (level ℓ) y * (level s / level ℓ - y / level ℓ) ≤
    slope p ℓ (level ℓ) y * (level s / level ℓ) * D p s -
      M * primitive p ℓ (level ℓ) y + freeTerm p ℓ (level ℓ) (level s) := by
  by_cases hy : level ℓ ≤ y
  · simpa only [cut, countTangent, ite_eq_left hy] using tangent_le hp hℓ hy s
  · have h := lt_of_not_ge hy
    have hq := level_pos ℓ
    simp only [cut, countTangent, ite_eq_right hy, ramp_of_lt hq h, slope_of_lt hq h,
      primitive_of_lt hq h, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
      zero_mul, add_zero, zero_add]
    exact freeTerm_nonneg hp hℓ hq _

lemma weighted_tangent_le (hd : 100000000 ≤ d) {ℓ : ℝ} (hℓ : |ℓ| ≤ 0.0022)
    (y : ℝ) (ξ : Ambient d) {w : ℝ} (hw : 0 ≤ w) :
    let p := (d:ℝ)/2
    let q := level ℓ
    (cut q y - C p ℓ * ramp q y^2) * w +
      (countTangent p ℓ q y / q) * (pressureSymbol ξ * w - y*w) ≤
    (slope p ℓ q y / q / p) * (‖ξ‖^2 * (pressureSymbol ξ * w)) -
      (M * primitive p ℓ q y) * w + freeTerm p ℓ q (pressureSymbol ξ) * w := by
  have hp := half_dimension hd
  have h := mul_le_mul_of_nonneg_right (count_tangent_le hp hℓ y (radialGap ξ)) hw
  have hd' : D ((d:ℝ)/2) (radialGap ξ) = ‖ξ‖^2 / ((d:ℝ)/2) := by
    rw [D_sub (by linarith), radialGap, sub_sub_cancel]
  rw [hd', show level (radialGap ξ) = pressureSymbol ξ from rfl] at h
  dsimp only
  convert h using 1 <;> ring

variable [IsFiniteMeasure (volume.restrict Ω)] {hs : MeasurableSet Ω}

def virialTerm (p ℓ q : ℝ) (i : Idx hs) :=
  slope p ℓ q (eig i) * (eig i/q) * radius i - p * M * primitive p ℓ q (eig i)

lemma integrated_tangent_le (hd : 100000000 ≤ d) {ℓ : ℝ} (hℓ : |ℓ| ≤ 0.0022)
    {i : Idx hs} (hi : 0 < eig i) :
    let p := (d:ℝ)/2
    let q := level ℓ
    cut q (eig i) - C p ℓ * ramp q (eig i)^2 ≤
    virialTerm p ℓ q i / p +
      ∫ ξ, freeTerm p ℓ q (pressureSymbol ξ) * waveWeight i ξ ∂angularFrequencyMeasure d := by
  intro p q
  let y := eig i
  have ha := (waveWeight_integrable i).const_mul (cut q y - C p ℓ * ramp q y^2)
  have hb := ((symbol_weight_integrable hi).sub ((waveWeight_integrable i).const_mul y))
    |>.const_mul (countTangent p ℓ q y / q)
  have hc := (radius_weight_integrable hi).const_mul (slope p ℓ q y / q / p)
  have he := (waveWeight_integrable i).const_mul (M * primitive p ℓ q y)
  have hf := mul_waveWeight_integrable hi (freeTerm_integrable p ℓ)
  have h := integral_mono (ha.add hb) ((hc.sub he).add hf)
    (fun ξ => weighted_tangent_le hd hℓ y ξ (waveWeight_nonneg i ξ))
  rw [integral_add' ha hb, integral_add' (hc.sub he) hf, integral_sub' hc he] at h
  simp only [integral_const_mul, integral_sub' (symbol_weight_integrable hi)
    ((waveWeight_integrable i).const_mul y), waveWeight_integral hi, mul_one,
    symbol_weight_integral hi, radius_weight_integral hi, y, sub_self, mul_zero, add_zero] at h
  have hp : 0 < p := by unfold p; linarith [half_dimension hd]
  refine h.trans_eq ?_
  apply congrArg (· + _)
  unfold virialTerm
  field_simp

/-- This one finite set contains all crossings encountered in the averaging window. -/
def high (hs : MeasurableSet Ω) : Finset (Idx hs) :=
  (compactEigenbasis_threshold_finite (sandwich hs) (sandwich_compact hs) (sandwich_sa hs)
    (show 0 < (0.99:ℝ) by norm_num)).toFinset

lemma mem_high {i : Idx hs} : i ∈ high hs ↔ 0.99 ≤ eig i :=
  Set.Finite.mem_toFinset _

lemma high_pos (i : Idx hs) (hi : i ∈ high hs) : 0 < eig i :=
  lt_of_lt_of_le (by norm_num) (mem_high.mp hi)

lemma level_window_lower {ℓ : ℝ} (hℓ : |ℓ| ≤ 0.0022) : 0.999 ≤ level ℓ := by
  apply le_trans _ (add_one_le_exp _)
  norm_num [M]
  linarith [(abs_le.mp hℓ).1]

lemma count_eq_sum (hs : MeasurableSet Ω) {q : ℝ} (hq : 0.99 ≤ q) :
    (compactInclusiveCount (domainMultiplierCompression hs (symbolTop d)) q : ℝ) =
      ∑ i ∈ high hs, cut q (eig i) := by
  have hq' : 0 < q := by linarith
  have ht := compactEigenbasis_threshold_finite (sandwich hs) (sandwich_compact hs)
    (sandwich_sa hs) hq'
  have he : ht.toFinset = (high hs).filter (fun i => q ≤ eig i) := by
    ext i
    rw [ht.mem_toFinset, Finset.mem_filter, mem_high, Set.mem_ofPred]
    exact ⟨fun h => ⟨hq.trans h,h⟩, fun h => h.2⟩
  rw [sandwich_count hs hq', compactInclusiveCount, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ ht, he]
  simp only [cut, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem counting_le_virial (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)
    {ℓ : ℝ} (hℓ : |ℓ| ≤ 0.0022) :
    let p := (d:ℝ)/2
    let q := level ℓ
    (compactInclusiveCount (domainMultiplierCompression hs (symbolTop d)) q : ℝ) -
      weylTerm Ω (p - ℓ) ≤ -0.9975 * heatLoss Ω (1/4) +
        (∑ i ∈ high hs, virialTerm p ℓ q i) / p := by
  intro p q
  have hq : 0.99 ≤ q := (by norm_num : (0.99:ℝ) ≤ 0.999).trans (level_window_lower hℓ)
  rw [count_eq_sum hs hq]
  have hsum := Finset.sum_le_sum (s := high hs)
    (fun i hi => integrated_tangent_le hd hℓ (high_pos i hi))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  have hf := mul_waveWeight_sum (hs := hs) (s := high hs) high_pos
    (freeTerm_integrable p ℓ) (fun ξ => freeTerm_nonneg (half_dimension hd) hℓ (level_pos ℓ) _)
  have hl := compressed_square_loss hd hℓ (hs := hs) (s := high hs) high_pos
  have he := free_integral_identity hd hℓ Ω
  dsimp only [p,q] at hf he ⊢
  linarith only [hsum,hf,hl,he]

end StrictPolya.Pressure
end
end

/-! ## A weighted Bessel inequality above the spectral cutoff -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {Ω : Set (Ambient d)}

def liftedRoot (x : ℝ) := Real.sqrt ((1/4:ℝ)+x)
def attenuation (ξ : Ambient d) := root ξ / liftedRoot (pressureSymbol ξ)

lemma liftedRoot_pos {x : ℝ} (hx : 0 ≤ x) : 0 < liftedRoot x :=
  sqrt_pos.mpr (by positivity)

lemma sq_liftedRoot {x : ℝ} (hx : 0 ≤ x) : liftedRoot x^2 = 1/4 + x :=
  sq_sqrt (by positivity)

lemma lift_multiplier_memLp (d : ℕ) :
    MemLp (fun ξ : Ambient d => (liftedRoot (pressureSymbol ξ):ℂ)) ⊤
      (angularFrequencyMeasure d) := by
  refine memLp_top_of_bound (by unfold liftedRoot; fun_prop) (liftedRoot (peak d ^ 2))
    (Eventually.of_forall fun ξ => ?_)
  rw [Complex.norm_real, norm_of_nonneg (liftedRoot_pos (symbol_pos _).le).le]
  exact sqrt_le_sqrt (add_le_add_right (symbol_bound _) _)

lemma attenuation_memLp (d : ℕ) :
    MemLp (fun ξ : Ambient d => (attenuation ξ:ℂ)) ⊤ (angularFrequencyMeasure d) := by
  have hc : Continuous (attenuation (d := d)) :=
    continuous_root.div (continuous_const.add continuous_symbol).sqrt
      (fun ξ => (liftedRoot_pos (symbol_pos ξ).le).ne')
  refine memLp_top_of_bound (Complex.continuous_ofReal.comp hc).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ => ?_)
  have hp := liftedRoot_pos (symbol_pos ξ).le
  rw [Complex.norm_real, attenuation, norm_of_nonneg (div_nonneg (root_pos ξ).le hp.le),
    div_le_iff₀ hp, one_mul]
  apply le_of_sq_le_sq _ hp.le
  rw [sq_root, sq_liftedRoot (symbol_pos _).le]
  linarith

def liftOp (d : ℕ) : Freq d →L[ℂ] Freq d :=
  boundedMultiplier _ ((lift_multiplier_memLp d).toLp _)

def attenuate (d : ℕ) : Freq d →L[ℂ] Freq d :=
  boundedMultiplier _ ((attenuation_memLp d).toLp _)

lemma liftOp_coeFn (v : Freq d) :
    (liftOp d v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (liftedRoot (pressureSymbol ξ):ℂ) * v ξ := by
  filter_upwards [boundedMultiplier_coeFn _ ((lift_multiplier_memLp d).toLp _) v,
    (lift_multiplier_memLp d).coeFn_toLp] with ξ h he
  rw [liftOp,h,he]

lemma attenuate_coeFn (v : Freq d) :
    (attenuate d v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (attenuation ξ:ℂ) * v ξ := by
  filter_upwards [boundedMultiplier_coeFn _ ((attenuation_memLp d).toLp _) v,
    (attenuation_memLp d).coeFn_toLp] with ξ h he
  rw [attenuate,h,he]

lemma liftOp_adjoint (d : ℕ) : adjoint (liftOp d) = liftOp d := by
  apply (isSelfAdjoint_iff').mp
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [(lift_multiplier_memLp d).coeFn_toLp] with ξ h
  rw [Pi.star_apply, h]
  exact Complex.conj_ofReal _

lemma attenuate_adjoint (d : ℕ) : adjoint (attenuate d) = attenuate d := by
  apply (isSelfAdjoint_iff').mp
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [(attenuation_memLp d).coeFn_toLp] with ξ h
  rw [Pi.star_apply, h]
  exact Complex.conj_ofReal _

lemma attenuate_liftOp (v : Freq d) : attenuate d (liftOp d v) = rootOp 0 v := by
  apply Lp.ext
  filter_upwards [attenuate_coeFn (liftOp d v), liftOp_coeFn v,
    rootOp_zero_coeFn v] with ξ hw hl hr
  rw [hw,hl,hr,← mul_assoc,← Complex.ofReal_mul, attenuation,
    div_mul_cancel₀ _ (liftedRoot_pos (symbol_pos ξ).le).ne']

lemma liftOp_sq (v : Freq d) :
    liftOp d (liftOp d v) = ((1/4:ℝ):ℂ) • v + rootOp 0 (rootOp 0 v) := by
  apply Lp.ext
  filter_upwards [liftOp_coeFn (liftOp d v), liftOp_coeFn v,
      rootOp_zero_coeFn (rootOp 0 v), rootOp_zero_coeFn v,
      Lp.coeFn_add (((1/4:ℝ):ℂ) • v) (rootOp 0 (rootOp 0 v)),
      Lp.coeFn_smul ((1/4:ℝ):ℂ) v] with ξ hl hl' hr hr' ha hs
  rw [hl,hl',ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,hr,hr',
    ← mul_assoc,← Complex.ofReal_mul, ← pow_two, sq_liftedRoot (symbol_pos _).le,
    Complex.ofReal_add, ← sq_root, Complex.ofReal_pow]
  ring

lemma liftOp_inner (x y : Freq d) :
    ⟪liftOp d x, liftOp d y⟫_ℂ =
      ((1/4:ℝ):ℂ) * ⟪x,y⟫_ℂ + ⟪rootOp 0 x,rootOp 0 y⟫_ℂ := by
  rw [← liftOp_adjoint d, adjoint_inner_left, liftOp_adjoint d, liftOp_sq,
    inner_add_right, inner_smul_right]
  congr 1
  exact (by simpa only [rootOp_adjoint] using (adjoint_inner_left (rootOp 0) (rootOp 0 y) x).symm)

variable [IsFiniteMeasure (volume.restrict Ω)] {hs : MeasurableSet Ω}

def liftedWave (i : Idx hs) : Freq d :=
  ((liftedRoot (eig i):ℂ)⁻¹) • liftOp d (domainFourierIsometry hs (physical i))

lemma liftOp_physical_inner {i k : Idx hs} (hi : 0 < eig i) (hk : 0 < eig k) :
    ⟪liftOp d (domainFourierIsometry hs (physical i)),
      liftOp d (domainFourierIsometry hs (physical k))⟫_ℂ =
      ((1/4:ℝ):ℂ) * ⟪physical i, physical k⟫_ℂ +
      (Real.sqrt (eig i):ℂ) * ((Real.sqrt (eig k):ℂ) * ⟪basis hs i,basis hs k⟫_ℂ) := by
  rw [liftOp_inner, LinearIsometry.inner_map_map, ← factor_apply, ← factor_apply,
    physical_factor hi, physical_factor hk,
    ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

lemma liftedWave_norm {i : Idx hs} (hi : 0 < eig i) : ‖liftedWave i‖ = 1 := by
  let u := liftOp d (domainFourierIsometry hs (physical i))
  have hu : ‖u‖ = liftedRoot (eig i) := by
    have h := liftOp_physical_inner hi hi
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, physical_norm hi,
      inner_self_eq_norm_sq_to_K, (basis hs).orthonormal.norm_eq_one] at h
    have he : ‖u‖ ^ 2 = ((1/4:ℝ) + eig i) := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow, Complex.ofReal_add]
      simp only [RCLike.ofReal_one, one_pow, mul_one, ← pow_two, ← Complex.ofReal_pow,
        sq_sqrt hi.le] at h
      exact h
    unfold liftedRoot
    rw [← he, sqrt_sq (norm_nonneg _)]
  change ‖((liftedRoot (eig i):ℂ)⁻¹) • u‖ = 1
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (liftedRoot_pos hi.le).le,
    hu, inv_mul_cancel₀ (liftedRoot_pos hi.le).ne']

lemma liftedWave_orthonormal (hs : MeasurableSet Ω) :
    Orthonormal ℂ (fun i : high hs => liftedWave i.1) := by
  refine ⟨fun i => liftedWave_norm (high_pos _ i.2), ?_⟩
  intro i k hik
  have hp := (physical_orthonormal (hs := hs) (s := high hs) high_pos).inner_eq_zero hik
  have hb := (basis hs).orthonormal.inner_eq_zero (show i.val ≠ k.val from
    fun h => hik (Subtype.ext h))
  change ⟪physical i.val, physical k.val⟫_ℂ = 0 at hp
  change ⟪liftedWave i.val,liftedWave k.val⟫_ℂ = 0
  rw [liftedWave, liftedWave, inner_smul_left, inner_smul_right,
    liftOp_physical_inner (high_pos _ i.2) (high_pos _ k.2), hp, hb]
  ring

lemma attenuate_liftedWave {i : Idx hs} (hi : 0 < eig i) :
    attenuate d (liftedWave i) =
      ((liftedRoot (eig i):ℂ)⁻¹ * (Real.sqrt (eig i):ℂ)) • basis hs i := by
  rw [liftedWave, map_smul, attenuate_liftOp, ← factor_apply, physical_factor hi,
    ← Complex.coe_smul, smul_smul]

lemma wave_inner_bound {i : Idx hs} (hi : i ∈ high hs) (x : Freq d) :
    ‖⟪basis hs i,x⟫_ℂ‖^2 ≤ 1.253 * ‖⟪liftedWave i,attenuate d x⟫_ℂ‖^2 := by
  have hp := high_pos i hi
  have he : ⟪liftedWave i,attenuate d x⟫_ℂ =
      ⟪attenuate d (liftedWave i),x⟫_ℂ := by
    simpa only [attenuate_adjoint] using (adjoint_inner_left (attenuate d) x (liftedWave i)).symm
  rw [he, attenuate_liftedWave hp, inner_smul_left, norm_mul, Complex.norm_conj,
    norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow, inv_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    sq_liftedRoot hp.le, sq_sqrt hp.le, ← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  have ha := mem_high.mp hi
  rw [← div_eq_inv_mul]
  have hb : 0 < (1:ℝ)/4 + eig i := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hb]
  linarith

theorem weighted_bessel (hs : MeasurableSet Ω) (x : Freq d) :
    ∑ i ∈ high hs, ‖⟪x,basis hs i⟫_ℂ‖^2 ≤ 1.253 * ‖attenuate d x‖^2 := by
  rw [← Finset.sum_attach]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((liftedWave_orthonormal hs).sum_inner_products_le (s := (high hs).attach) (attenuate d x))
    (by norm_num : (0:ℝ) ≤ 1.253))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_inner_symm]
  exact wave_inner_bound i.2 _

end StrictPolya.Pressure
end
end

/-! ## The coordinate commutators of the Gaussian sandwich -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {Ω : Set (Ambient d)}
variable [IsFiniteMeasure (volume.restrict Ω)] {hs : MeasurableSet Ω}

/-- Bounded realization of the coordinate commutator. -/
def commutator (hs : MeasurableSet Ω) (j : Fin d) : Freq d →L[ℂ] Freq d :=
  (coordOp j).comp ((domainFourierProjection hs).comp (rootOp 0)) -
    (rootOp 0).comp ((domainFourierProjection hs).comp (coordOp j))

def commutatorEnergy (i : Idx hs) :=
  ∑ j, ‖commutator hs j (basis hs i)‖^2

omit [IsFiniteMeasure (volume.restrict Ω)] in
lemma commutator_apply (hs : MeasurableSet Ω) (j : Fin d) (v : Freq d) :
    commutator hs j v = coordOp j (domainFourierProjection hs (rootOp 0 v)) -
      rootOp 0 (domainFourierProjection hs (coordOp j v)) := rfl

lemma commutator_basis {i : Idx hs} (hi : 0 < eig i) (j : Fin d) :
    commutator hs j (basis hs i) =
      (eig i:ℂ) • coordVector hs (eig i) (basis hs i) j -
        sandwich hs (coordVector hs (eig i) (basis hs i) j) := by
  rw [commutator_apply, coordVector_scaled hs hi, rootOp_coordVector hs hi (basis_eigen i),
    ← sandwich_apply]

lemma commutator_inner {i : Idx hs} (hi : 0 < eig i) (k : Idx hs) (j : Fin d) :
    ⟪basis hs k,commutator hs j (basis hs i)⟫_ℂ =
      ((eig i-eig k:ℝ):ℂ) * ⟪basis hs k,coordVector hs (eig i) (basis hs i) j⟫_ℂ := by
  rw [commutator_basis hi, inner_sub_right, inner_smul_right,
    ← (isSelfAdjoint_iff'.mp (sandwich_sa hs)), adjoint_inner_right, basis_eigen,
    inner_smul_left, Complex.conj_ofReal, Complex.ofReal_sub, sub_mul]

theorem commutator_sum {i : Idx hs} (hi : 0 < eig i) :
    HasSum (fun k => (eig i - eig k)^2 * entry i k) (commutatorEnergy i) := by
  refine (hasSum_sum (s := Finset.univ) (fun j _ =>
    hasSum_norm_sq_inner (basis hs) (commutator hs j (basis hs i)))).congr_fun ?_
  intro k
  simp only [entry, commutator_inner hi, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

def commutatorRow (hs : MeasurableSet Ω) (j : Fin d) (ξ : Ambient d) : Freq d :=
  l2MultiplierSandwichRow hs ((coordinate_memLp j).toLp _) (rootTop 0) ξ -
    l2MultiplierSandwichRow hs (root_memLp.toLp _) (coordTop j) ξ

lemma commutator_row_coeFn (hs : MeasurableSet Ω) (j : Fin d) (v : Freq d) :
    (commutator hs j v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ⟪commutatorRow hs j ξ,v⟫_ℂ := by
  let a := (coordinate_memLp j).toLp _
  let b := (root_memLp (d := d)).toLp _
  have ha : (a : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] coordTop j :=
    (coordinate_memLp j).coeFn_toLp.trans (coordTop_coeFn j).symm
  have hb : (b : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] rootTop 0 := by
    refine root_memLp.coeFn_toLp.trans ?_
    simpa only [add_zero] using (rootTop_coeFn (0 : Ambient d)).symm
  have h₁ := l2MultiplierSandwich_row_coeFn hs a (rootTop 0) v
  have h₂ := l2MultiplierSandwich_row_coeFn hs b (coordTop j) v
  rw [weightedFourierProjection_eq_bounded hs a _ ha] at h₁
  rw [weightedFourierProjection_eq_bounded hs b _ hb] at h₂
  rw [commutator_apply]
  have h := Lp.coeFn_sub
    (coordOp j (domainFourierProjection hs (rootOp 0 v)))
    (rootOp 0 (domainFourierProjection hs (coordOp j v)))
  filter_upwards [h, h₁, h₂] with ξ hh h₁ h₂
  rw [hh, Pi.sub_apply, commutatorRow, inner_sub_left]
  exact congrArg₂ (· - ·) h₁ h₂

lemma commutator_row_literal (hs : MeasurableSet Ω) (j : Fin d) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d, (commutatorRow hs j ξ : Ambient d → ℂ)
      =ᵐ[angularFrequencyMeasure d] fun η =>
        conj (((ξ-η) j:ℂ) * (root ξ:ℂ) * (root η:ℂ) * domainFourierIndicator Ω (ξ-η)) := by
  let a := (coordinate_memLp j).toLp _
  let b := (root_memLp (d := d)).toLp _
  filter_upwards [(coordinate_memLp j).coeFn_toLp, (root_memLp (d := d)).coeFn_toLp]
    with ξ hξ hξ'
  have h₁ := l2MultiplierSandwichRow_coeFn hs a (rootTop 0) ξ
  have h₂ := l2MultiplierSandwichRow_coeFn hs b (coordTop j) ξ
  have h := Lp.coeFn_sub (l2MultiplierSandwichRow hs a (rootTop 0) ξ)
    (l2MultiplierSandwichRow hs b (coordTop j) ξ)
  filter_upwards [h, h₁, h₂, coordTop_coeFn j, rootTop_coeFn (0 : Ambient d)]
    with η hh h₁ h₂ hη hη'
  change (l2MultiplierSandwichRow hs a (rootTop 0) ξ -
    l2MultiplierSandwichRow hs b (coordTop j) ξ : Freq d) η = _
  rw [hh, Pi.sub_apply, h₁, h₂, hη, hη', add_zero, ← map_sub]
  dsimp only [a,b]
  rw [hξ,hξ']
  congr 1
  simp only [coordinate, PiLp.sub_apply, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

/-- The product of Gaussian factors in the squared attenuated kernel. -/
def commutatorDensity (ξ η : Ambient d) : ℝ :=
  pressureSymbol η ^ 2 * pressureSymbol ξ / ((1/4:ℝ) + pressureSymbol η)

omit [IsFiniteMeasure (volume.restrict Ω)] in
lemma density_nonneg (ξ η : Ambient d) : 0 ≤ commutatorDensity ξ η := by
  have := symbol_pos ξ
  have := symbol_pos η
  unfold commutatorDensity
  positivity

omit [IsFiniteMeasure (volume.restrict Ω)] in
lemma continuous_density (d : ℕ) :
    Continuous (Function.uncurry (commutatorDensity (d := d))) :=
  (((continuous_symbol.comp continuous_snd).pow 2).mul
    (continuous_symbol.comp continuous_fst)).div
    (continuous_const.add (continuous_symbol.comp continuous_snd))
    (fun p => (add_pos (by norm_num : (0:ℝ) < 1/4) (symbol_pos p.2)).ne')

lemma attenuated_row_sq (hs : MeasurableSet Ω) (j : Fin d) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d, ∀ᵐ η ∂angularFrequencyMeasure d,
      ‖attenuate d (commutatorRow hs j ξ) η‖^2 =
        (ξ-η) j ^ 2 * commutatorDensity ξ η * ‖domainFourierIndicator Ω (ξ-η)‖^2 := by
  filter_upwards [commutator_row_literal hs j] with ξ hξ
  filter_upwards [attenuate_coeFn (commutatorRow hs j ξ), hξ] with η ha he
  rw [ha, he, norm_mul, Complex.norm_conj]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, sq_root,
    attenuation, div_pow, sq_liftedRoot (symbol_pos _).le, commutatorDensity]
  ring

end StrictPolya.Pressure
end
end

/-! ## Weighted commutator energy via Fourier kernel rows -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {Ω : Set (Ambient d)}

lemma lintegral_sq_sum {ι : Type*} (s : Finset ι) (f : ι → Freq d) :
    ENNReal.ofReal (∑ i ∈ s, ‖f i‖^2) =
      ∫⁻ ξ, ENNReal.ofReal (∑ i ∈ s, ‖f i ξ‖^2) ∂angularFrequencyMeasure d := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ofReal_sq_norm_L2]
  exact (lintegral_finsetSum' s (fun i _ =>
    ((Lp.aestronglyMeasurable (f i)).aemeasurable.norm.pow_const 2).ennreal_ofReal)).symm

variable [IsFiniteMeasure (volume.restrict Ω)]

lemma attenuated_row_integral (hs : MeasurableSet Ω) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d,
      ENNReal.ofReal (∑ j, ‖attenuate d (commutatorRow hs j ξ)‖^2) =
        ∫⁻ η, ENNReal.ofReal (‖ξ-η‖^2 * commutatorDensity ξ η *
          ‖domainFourierIndicator Ω (ξ-η)‖^2) ∂angularFrequencyMeasure d := by
  filter_upwards [ae_all_iff.mpr (attenuated_row_sq hs)] with ξ hξ
  rw [lintegral_sq_sum]
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr hξ] with η hη
  simp only [hη, EuclideanSpace.real_norm_sq_eq (ξ-η), Finset.sum_mul]

lemma commutator_row_sum_le (hs : MeasurableSet Ω) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d,
      (∑ i ∈ high hs, ∑ j, ‖commutator hs j (basis hs i) ξ‖^2) ≤
        1.253 * ∑ j, ‖attenuate d (commutatorRow hs j ξ)‖^2 := by
  have h : ∀ᵐ ξ ∂angularFrequencyMeasure d, ∀ j, ∀ i : high hs,
      commutator hs j (basis hs i.1) ξ = ⟪commutatorRow hs j ξ,basis hs i.1⟫_ℂ :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => commutator_row_coeFn hs j _
  filter_upwards [h] with ξ hξ
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  refine le_trans ?_ (weighted_bessel hs (commutatorRow hs j ξ))
  apply Finset.sum_le_sum
  intro i hi
  exact le_of_eq (by rw [hξ j ⟨i,hi⟩])

lemma commutator_kernel_integral (hs : MeasurableSet Ω) :
    ENNReal.ofReal (∑ i ∈ high hs, commutatorEnergy i) ≤
      ENNReal.ofReal 1.253 *
        ∫⁻ ξ, ∫⁻ η, ENNReal.ofReal (‖ξ-η‖^2 * commutatorDensity ξ η *
          ‖domainFourierIndicator Ω (ξ-η)‖^2) ∂angularFrequencyMeasure d
            ∂angularFrequencyMeasure d := by
  have he := lintegral_sq_sum ((high hs) ×ˢ (Finset.univ : Finset (Fin d)))
    (fun t => commutator hs t.2 (basis hs t.1))
  simp only [Finset.sum_product] at he
  unfold commutatorEnergy
  rw [he, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [attenuated_row_integral hs, commutator_row_sum_le hs] with ξ hξ h
  rw [← hξ, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1.253)]
  exact ENNReal.ofReal_le_ofReal h

theorem commutator_translated (hs : MeasurableSet Ω) :
    ENNReal.ofReal (∑ i ∈ high hs, commutatorEnergy i) ≤
      ENNReal.ofReal 1.253 *
        ∫⁻ v, ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2) *
          (ENNReal.ofReal (‖v‖^2) *
            ∫⁻ η, ENNReal.ofReal (commutatorDensity (η+v) η) ∂angularFrequencyMeasure d)
          ∂angularFrequencyMeasure d := by
  have hc : Continuous (Function.uncurry (fun ξ η : Ambient d =>
      ‖ξ-η‖^2 * commutatorDensity ξ η)) :=
    ((continuous_fst.sub continuous_snd).norm.pow 2).mul (continuous_density d)
  refine (commutator_kernel_integral hs).trans_eq ?_
  rw [kernel_translation hs hc (fun ξ η => mul_nonneg (sq_nonneg _) (density_nonneg _ _))]
  apply congrArg (_ * ·)
  apply lintegral_congr
  intro v
  simp only [add_sub_cancel_left, ENNReal.ofReal_mul (sq_nonneg _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end StrictPolya.Pressure
end
end
