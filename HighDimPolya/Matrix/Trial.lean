/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.Fourier
public import HighDimPolya.Matrix.Parameters
import Mathlib.Tactic

/-! # Trial bracket and the quantum average -/

/-! ## Classical imaginary boundary values

The imaginary logarithm has an integrable majorant independent of
height. At each regular real parameter it tends to π times the strict
classical threshold indicator.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

lemma principal_log_im_linear_bound (q : ℂ) :
    |(Complex.log (1-q)).im|≤(2*Real.pi+2)*‖q‖ := by
  by_cases hsmall : ‖q‖≤1/2
  · have h := Complex.norm_log_one_add_half_le_self (z := -q)
      (by simpa only [norm_neg] using hsmall)
    have hh := (Complex.abs_im_le_norm (Complex.log (1-q))).trans
      (by simpa only [sub_eq_add_neg,norm_neg] using h)
    exact hh.trans (by nlinarith [Real.pi_pos,norm_nonneg q])
  · rw [Complex.log_im]
    have hq : 1/2≤‖q‖ := (lt_of_not_ge hsmall).le
    exact (Complex.abs_arg_le_pi (1-q)).trans
      (by nlinarith [Real.pi_pos,norm_nonneg q])

lemma principal_log_im_tendsto_real {X : Type*} {L : Filter X}
    {q : X → ℂ} {w : ℂ} (hwim : w.im=0) (hwre : w.re≠1)
    (hlim : Tendsto q L (𝓝 w)) (hsign : ∀ᶠ x in L,(q x).im≤0) :
    Tendsto (fun x => (Complex.log (1-q x)).im) L
      (𝓝 (if 1<w.re then Real.pi else 0)) := by
  have hdiff : Tendsto (fun x => (1:ℂ)-q x) L (𝓝 (1-w)) :=
    tendsto_const_nhds.sub hlim
  by_cases hlarge : 1<w.re
  · rw [ite_eq_left hlarge]
    have hre : (1-w).re<0 := by simp only [Complex.sub_re,Complex.one_re]; linarith
    have him : (1-w).im=0 := by simp [hwim]
    have hs : ∀ᶠ x in L,0≤((1:ℂ)-q x).im := hsign.mono fun x hx => by
      simpa only [Complex.sub_im,Complex.one_im,zero_sub,neg_nonneg] using hx
    have ht : Tendsto (fun x => (1:ℂ)-q x) L
        (𝓝[{z : ℂ | 0≤z.im}] (1-w)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hdiff,hs⟩
    simpa only [Function.comp_def,Complex.log_im] using
      (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp ht
  · rw [ite_eq_right hlarge]
    have hre : 0<(1-w).re := by
      simp only [Complex.sub_re,Complex.one_re]
      have hlt : w.re<1 := lt_of_le_of_ne (le_of_not_gt hlarge) hwre
      linarith
    have him : (1-w).im=0 := by simp [hwim]
    have harg : Complex.arg (1-w)=0 := Complex.arg_eq_zero_iff.mpr ⟨hre.le,him⟩
    have hc := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).tendsto
    simpa only [Function.comp_def,Complex.log_im,harg] using hc.comp hdiff

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def classicalImaginaryMajorant (_l : ℝ) (γ : ℂ) (a : ℝ) (ξ : Ambient d) : ℝ :=
  ((2*Real.pi+2)*a⁻¹*((1+‖γ‖)*D.boundConstant))*
    liftedTrialSymbol D.E D.t D.R D.e D.r ξ

lemma classicalImaginaryMajorant_integrable (l : ℝ) (γ : ℂ) (a : ℝ) :
    Integrable (D.classicalImaginaryMajorant l γ a) (angularFrequencyMeasure d) :=
  (integrable_liftedTrialSymbol D.E D.t D.R D.hscale D.e D.he D.r).const_mul _

lemma correctedClassicalLog_im_majorant {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ : ℂ) {z : ℂ} (hz : z ∈ primaryStrip n) (ξ : Ambient d) :
    |(D.correctedClassicalLogRaw l γ a z ξ).im|≤
      D.classicalImaginaryMajorant l γ a ξ := by
  have h := principal_log_im_linear_bound (D.correctedNormalizedRaw l γ a z ξ)
  have hraw := D.correctedExtension_norm_bound hl γ z ξ
  rw [congrFun (D.correctedExtension_eq hz l γ) ξ] at hraw
  have hn : ‖D.correctedNormalizedRaw l γ a z ξ‖=
      a⁻¹*‖D.correctedRaw l γ z ξ‖ := by
    rw [correctedNormalizedRaw,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ha.le]
  rw [hn] at h
  exact h.trans (by
    dsimp only [classicalImaginaryMajorant]
    have hh := mul_le_mul_of_nonneg_left hraw
      (mul_nonneg (by linarith [Real.pi_pos] : 0≤2*Real.pi+2) (inv_nonneg.mpr ha.le))
    nlinarith only [hh])

set_option maxHeartbeats 1600000 in
/-- The primary scalar boundary count at every regular real point.
The excluded equality is local to this pointwise lemma, not a domain or
spectral endpoint assumption in either final theorem. -/
theorem correctedClassicalLog_im_tendsto {l a x : ℝ} (hl : 0<l) (ha : 0<a)
    (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2) (hx : |x|<1/1000)
    (ξ : Ambient d) (hregular : (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re≠a) :
    Tendsto (fun u : ℝ => (D.correctedClassicalLogRaw l (γ:ℂ) a (x+u*Complex.I) ξ).im)
      (𝓝[>] (0:ℝ))
      (𝓝 (if a<(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then Real.pi else 0)) := by
  let L : Filter ℝ := 𝓝[>] (0:ℝ)
  let q (u : ℝ) := D.correctedNormalizedRaw l (γ:ℂ) a (x+u*Complex.I) ξ
  let w := D.correctedNormalizedRaw l (γ:ℂ) a (x:ℂ) ξ
  have hxz : (x:ℂ) ∈ primaryStrip n := by
    exact ⟨by simpa using hx,by simpa using primaryStripHeight_pos n⟩
  have hp : Tendsto (fun u : ℝ => (x:ℂ)+u*Complex.I) L (𝓝 (x:ℂ)) := by
    have h := ((Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
      (show L≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)).mul_const
      Complex.I
    simpa using h.const_add (x:ℂ)
  have hlim : Tendsto q L (𝓝 w) :=
    ((D.correctedRaw_hasDerivAt hl (γ:ℂ) hxz).continuousAt.const_mul (a:ℂ)⁻¹).tendsto.comp hp
  have hreal : (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).im=0 := by
    rw [D.correctedRaw_real]
    exact Complex.ofReal_im _
  have hwim : w.im=0 := by
    simp only [w,correctedNormalizedRaw,← Complex.ofReal_inv,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,hreal,mul_zero,zero_mul,add_zero]
  have hwre : w.re=a⁻¹*(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re := by
    simp only [w,correctedNormalizedRaw,← Complex.ofReal_inv,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hwr : w.re≠1 := by
    rw [hwre]
    intro he
    apply hregular
    have hh := congrArg (fun y : ℝ => a*y) he
    simpa only [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,mul_one] using hh
  have hsign : ∀ᶠ u in L,(q u).im≤0 := by
    filter_upwards [hp ((primaryStrip_isOpen n).mem_nhds hxz),
      self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u hzu hu
    have him : 0<((x:ℂ)+u*Complex.I).im := by simpa using hu
    have hd : ‖(γ:ℂ)-(γ:ℂ)‖≤D.gammaDiskRadius ((x:ℂ)+u*Complex.I) :=
      by simpa using (D.gammaDiskRadius_pos him).le
    have hraw := D.correctedRaw_disk_strict_sign hl γ hγ hzu him hd ξ
    have hnonpos : (D.correctedRaw l (γ:ℂ) ((x:ℂ)+u*Complex.I) ξ).im≤0 := by
      rcases hraw with hz | hn
      · simp [hz]
      · exact hn.le
    dsimp only [q,correctedNormalizedRaw]
    simp only [← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha.le) hnonpos
  have ht := principal_log_im_tendsto_real hwim hwr hlim hsign
  have hiff : (1<w.re) ↔ a<(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re := by
    rw [hwre,mul_comm,← div_eq_mul_inv,one_lt_div ha]
  simpa only [q,correctedClassicalLogRaw,hiff] using ht

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Null classical thresholds of the primary symbol

The correction is strictly increasing on nonnegative scalar values.
The primary real offset is strictly increasing on the active support,
so the corrected raw symbol is strictly decreasing along that line.
Consequently a positive threshold has at most one preimage on each
frequency slice. This is a scalar statement, not a Dirichlet or quantum
spectral transversality assumption.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false

lemma realCorrectedProfile_strictMonoOn {l : ℝ} (hl : 0<l)
    (B : {b : ℝ // 0<b}) (γ : ℝ)
    (hγ : |γ| * (1+4/l)/(1+B.val)<1) :
    StrictMonoOn (realCorrectedProfile l B γ) (Ici (0:ℝ)) := by
  intro x hx y hy hxy
  have hk := rationalCorrection_lipschitz hl (z := (y:ℂ)) (w := (x:ℂ)) hy hx
  rw [rationalCorrection_ofReal,rationalCorrection_ofReal,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hxy)] at hk
  have hb : 0<1+B.val := by linarith [B.property]
  have he : |γ/(1+B.val)*
      (realRationalCorrection l y-realRationalCorrection l x)|≤
      (|γ| * (1+4/l)/(1+B.val))*(y-x) := by
    rw [abs_mul,abs_div,abs_of_pos hb]
    convert mul_le_mul_of_nonneg_left hk
      (div_nonneg (abs_nonneg γ) hb.le) using 1; ring
  have hs := mul_lt_mul_of_pos_right hγ (sub_pos.mpr hxy)
  have he' := (abs_le.mp he).1
  unfold realCorrectedProfile
  nlinarith only [he',hs]

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

lemma correctedRaw_real_offset (l γ x : ℝ) (ξ : Ambient d) :
    (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re=
      (D.b ξ)^2*realCorrectedProfile l (D.B ξ) γ
        (liftedProfile D.t (D.B ξ)
          (‖ξ+D.r‖^2-D.E+2*(D.σ*(ξ+D.r) D.j)*x+x^2)) := by
  have ho : actualPrimaryOffset D.E D.r ξ D.j D.σ (x:ℂ)=
      ((‖ξ+D.r‖^2-D.E+2*(D.σ*(ξ+D.r) D.j)*x+x^2:ℝ):ℂ) := by
    unfold actualPrimaryOffset primaryOffset
    push_cast
    ring
  unfold correctedRaw profile
  rw [ho,complexLiftedProfile_ofReal,correctedProfile_ofReal,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

lemma correctedRaw_real_strictAntiOn {l : ℝ} (hl : 0<l)
    (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {ξ : Ambient d} (hb : D.b ξ≠0) :
    StrictAntiOn (fun x : ℝ => (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re)
      {x : ℝ | |x|<1/1000} := by
  intro x hx y hy hxy
  change |x|<1/1000 at hx
  change |y|<1/1000 at hy
  have hd := actual_primary_direction_bounds D.r ξ D.j D.hσ
    (D.support ξ hb).1 (D.support ξ hb).2 D.hr
  have hdir : 0<2*(D.σ*(ξ+D.r) D.j)+x+y := by
    have hx' := (abs_lt.mp hx).1
    have hy' := (abs_lt.mp hy).1
    linarith [hd.1]
  have ho :
      ‖ξ+D.r‖^2-D.E+2*(D.σ*(ξ+D.r) D.j)*x+x^2<
        ‖ξ+D.r‖^2-D.E+2*(D.σ*(ξ+D.r) D.j)*y+y^2 := by
    have hh := mul_pos (sub_pos.mpr hxy) hdir
    nlinarith only [hh]
  have hq := strictAnti_liftedProfile D.t (D.B ξ) ho
  have hc : |γ| * (1+4/l)/(1+(D.B ξ).val)<1 := by
    have hp : 0 ≤ |γ| * (1+4/l) := by positivity
    exact ((div_le_self hp (by linarith [(D.B ξ).property])).trans hγ).trans_lt
      (by norm_num)
  have hQ := realCorrectedProfile_strictMonoOn hl (D.B ξ) γ hc
    (liftedProfile_pos _ _ _).le (liftedProfile_pos _ _ _).le hq
  change (D.correctedRaw l (γ:ℂ) (y:ℂ) ξ).re<
    (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
  rw [D.correctedRaw_real_offset,D.correctedRaw_real_offset]
  exact mul_lt_mul_of_pos_left hQ (sq_pos_of_ne_zero hb)

/-- The positive threshold equality set on each frequency slice
has at most one point. The zero-weight case has no positive threshold. -/
lemma correctedRaw_threshold_subsingleton {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2) (ξ : Ambient d) :
    {x : ℝ | |x|<1/1000 ∧ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re=a}.Subsingleton := by
  by_cases hb : D.b ξ=0
  · intro x hx y hy
    have hz : (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re=0 := by
      simp [correctedRaw,hb]
    exact False.elim (ha.ne (hz.symm.trans hx.2))
  · intro x hx y hy
    exact (D.correctedRaw_real_strictAntiOn hl γ hγ hb).injOn hx.1 hy.1
      (hx.2.trans hy.2.symm)

lemma correctedRaw_threshold_volume_zero {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2) (ξ : Ambient d) :
    volume {x : ℝ | |x|<1/1000 ∧ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re=a}=0 :=
  (D.correctedRaw_threshold_subsingleton hl ha γ hγ ξ).countable.measure_zero volume

/-- Joint measurability uses the raw formula, including the
measurable primary weight. No continuity of that weight is required. -/
lemma measurable_correctedRaw_joint (l : ℝ) (γ : ℂ) :
    Measurable (fun p : ℂ × Ambient d => D.correctedRaw l γ p.1 p.2) := by
  have hc : Measurable (fun p : ℂ × Ambient d => ‖p.2+D.r‖^2-D.E) := by fun_prop
  have hh : Measurable (fun p : ℂ × Ambient d => D.σ*(p.2+D.r) D.j) := by
    exact measurable_const.mul (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) D.j).comp
      (continuous_snd.add continuous_const)).measurable)
  have ho : Measurable (fun p : ℂ × Ambient d =>
      actualPrimaryOffset D.E D.r p.2 D.j D.σ p.1) := by
    unfold actualPrimaryOffset primaryOffset
    exact ((Complex.continuous_ofReal.measurable.comp hc).add
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hh)).mul
        measurable_fst)).add (measurable_fst.pow_const 2)
  have hB : Measurable (fun p : ℂ × Ambient d => gradientLiftWeight D.R D.e p.2) :=
    (continuous_gradientLiftWeight D.R D.e).measurable.comp measurable_snd
  have hBc := Complex.continuous_ofReal.measurable.comp hB
  have hq := measurable_complexLiftedProfile D.t (fun p : ℂ × Ambient d => D.B p.2)
    _ hB ho
  unfold correctedRaw profile correctedProfile rationalCorrection
  exact ((Complex.continuous_ofReal.measurable.comp (D.hb.comp measurable_snd)).pow_const 2).mul
    (hq.add ((measurable_const.div (measurable_const.add hBc)).mul
      ((hq.div (measurable_const.add hq)).mul
        (((hq.sub measurable_const).div (hq.add measurable_const)).pow_const 2))))

lemma measurable_correctedRaw_real_joint (l γ : ℝ) :
    Measurable (fun p : ℝ × Ambient d => (D.correctedRaw l (γ:ℂ) (p.1:ℂ) p.2).re) :=
  Complex.continuous_re.measurable.comp ((D.measurable_correctedRaw_joint l (γ:ℂ)).comp
    ((Complex.continuous_ofReal.measurable.comp measurable_fst).prodMk measurable_snd))

/-- Fubini removes the classical scalar equality for almost every real
parameter and almost every frequency at every fixed positive level. -/
theorem correctedRaw_threshold_ae_ae {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2) :
    ∀ᵐ x : ℝ ∂volume, ∀ᵐ ξ ∂angularFrequencyMeasure d,
      |x|<1/1000 → (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re≠a := by
  have hm : MeasurableSet {p : ℝ × Ambient d |
      |p.1|<1/1000 ∧ (D.correctedRaw l (γ:ℂ) (p.1:ℂ) p.2).re=a} :=
    (measurableSet_lt measurable_fst.abs measurable_const).inter
      (measurableSet_eq_fun (D.measurable_correctedRaw_real_joint l γ) measurable_const)
  have hm' : MeasurableSet {p : ℝ × Ambient d |
      |p.1|<1/1000 → (D.correctedRaw l (γ:ℂ) (p.1:ℂ) p.2).re≠a} := by
    convert hm.compl using 1
    ext p
    simp
  apply (Measure.ae_ae_comm hm').mpr
  apply Eventually.of_forall
  intro ξ
  apply ae_iff.mpr
  simpa only [not_imp,not_not] using
    D.correctedRaw_threshold_volume_zero hl ha γ hγ ξ

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Quantum Matrix Compression -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

theorem quantum_projector_inner {N : ℕ} (a v w : Fin N → ℂ) {q : ℝ} (hq : 0≤q) :
    (∑ i,⟪v i,∑ j,(q:ℂ)*(a i*conj (a j))*w j⟫_ℂ) =
      ⟪(Real.sqrt q:ℂ)*(∑ i,conj (a i)*v i),(Real.sqrt q:ℂ)*(∑ j,conj (a j)*w j)⟫_ℂ := by
  have h : (Real.sqrt q:ℂ)*(Real.sqrt q:ℂ)=(q:ℂ) := by
    rw [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt hq]
  simp only [RCLike.inner_apply',Complex.conj_ofReal,map_mul,map_sum,Complex.conj_conj]
  rw [show ∀ A B : ℂ,(Real.sqrt q:ℂ)*A*((Real.sqrt q:ℂ)*B)=(q:ℂ)*A*B from fun A B =>
    calc
      _ = (Real.sqrt q:ℂ)*(Real.sqrt q:ℂ)*A*B := by ring
      _ = _ := by rw [h]]
  conv_rhs => lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m) {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω)
  {l : ℝ} (hl : 0<l) (γ z : ℂ)
  (q : IntegrableQuantumSymbol d) (heq : ∀ ξ,D.correctedExtension l γ z ξ=(q.val ξ:ℂ))

include heq in
theorem correctedMatrixCompression_gram :
    let A := q.unitFactor Ω D.R D.radius_ne_zero D.e
    D.correctedMatrixCompression hs hl γ z=(adjoint A).comp A := by
  intro A
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [correctedMatrixCompression,isometricCompression_inner,comp_apply,adjoint_inner_right,
    finiteLp_inner_eq_integral,L2.inner_def]
  apply integral_congr_ae
  have hv (k) : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      D.matrixFourierIsometry hs v k ξ=⟪planeWaveVector Ω ξ,v k⟫_ℂ :=
    angularFourierL2_zeroExtend_coeFn hs (v k)
  have hw (k) : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      D.matrixFourierIsometry hs w k ξ=⟪planeWaveVector Ω ξ,w k⟫_ℂ :=
    angularFourierL2_zeroExtend_coeFn hs (w k)
  have hmul := ae_all_iff.mpr (D.correctedMatrixMultiplier_coeFn hl γ z (D.matrixFourierIsometry hs w))
  filter_upwards [ae_all_iff.mpr hv,ae_all_iff.mpr hw,hmul,
    q.unitFactor_coeFn Ω D.R D.radius_ne_zero D.e v,
    q.unitFactor_coeFn Ω D.R D.radius_ne_zero D.e w] with ξ h₁ h₂ h₃ h₄ h₅
  simp only [PiLp.inner_apply,finiteLpRepresentative_apply,h₃,h₁,h₂,A,h₄,h₅,correctedMatrix,
    heq,Matrix.smul_apply,smul_eq_mul,gradientLiftProjector,vectorOuterMatrix,partitionAmplitude]
  exact quantum_projector_inner (fun k => gradientLiftDirection D.R D.e ξ k)
    (fun k => ⟪planeWaveVector Ω ξ,v k⟫_ℂ) (fun k => ⟪planeWaveVector Ω ξ,w k⟫_ℂ) (q.nonneg ξ)
end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Quantum Center Family -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

variable {d K : ℕ} (E t R : ℝ) (hscale : 2≤R^2*profileRatio t) (e : Fin K → Fin d)
  (he : Function.Injective e) {M : ℕ} (hM : 2≤M) (width : Fin d → ℝ) (hw : ∀ i,0<width i)
  (hmem : MemLp (fun ξ => Real.sqrt (sourceShiftMajorant E t R e M width ξ)) 2 (angularFrequencyMeasure d))
  {l : ℝ} (hl : 0<l) (hd : 0<d) (hdim : 4*(1+4/l)≤(d:ℝ)) (sign : Bool)

def majorantQuantumSymbol (M : ℕ) (width : Fin d → ℝ) (hw : ∀ i,0<width i)
    (hmem : MemLp (fun ξ => Real.sqrt (sourceShiftMajorant E t R e M width ξ)) 2 (angularFrequencyMeasure d)) :
    IntegrableQuantumSymbol d where
  val := sourceShiftMajorant E t R e M width
  meas := (continuous_sourceShiftMajorant E t R e M width (fun i => (hw i).le)).measurable
  nonneg := sourceShiftMajorant_nonneg E t R e M width (fun i => (hw i).le)
  integrable := by
    convert hmem.integrable_sq using 1
    ext ξ
    exact (Real.sq_sqrt (sourceShiftMajorant_nonneg E t R e M width (fun i => (hw i).le) ξ)).symm

theorem continuous_trial_center :
    Continuous (fun x : (Ambient d × ℝ) × Ambient d =>
      liftedTrialSymbol E t R e (boundedFrequency width x.1.1) x.2) := by
  exact (continuous_liftedProfile_joint t).comp
    ((((continuous_gradientLiftWeight R e).comp continuous_snd).subtype_mk
      (fun x => gradientLiftWeight_pos R e x.2)).prodMk
        (((continuous_snd.add ((continuous_boundedFrequency width).comp
          (continuous_fst.comp continuous_fst))).norm.pow 2).sub continuous_const))

include hl in
theorem continuous_physical_center :
    Continuous (fun x : (Ambient d × ℝ) × Ambient d =>
      physicalQuantumValue E t R e (boundedFrequency width x.1.1) (threshold := l)
        (physicalCenterRealGamma d sign (boundedCenter x.1.2)) x.2) := by
  have hq := continuous_trial_center E t R e width
  let q := fun x : (Ambient d × ℝ) × Ambient d => liftedTrialSymbol E t R e (boundedFrequency width x.1.1) x.2
  have hqp (x) : 0<q x := liftedTrialSymbol_pos E t R e _ _
  have hB := (continuous_gradientLiftWeight R e).comp
    (continuous_snd (X := Ambient d × ℝ) (Y := Ambient d))
  have hg : Continuous (fun x : (Ambient d × ℝ) × Ambient d =>
      physicalCenterRealGamma d sign (boundedCenter x.1.2)) :=
    continuous_const.sub ((continuous_boundedCenter.comp (continuous_snd.comp continuous_fst)).div_const _)
  exact hq.add ((hg.div (continuous_const.add hB) (fun x => ne_of_gt
    (add_pos zero_lt_one (gradientLiftWeight_pos R e x.2)))).mul
      ((hq.div (continuous_const.add hq) (fun x => ne_of_gt (add_pos zero_lt_one (hqp x)))).mul
        (((hq.sub continuous_const).div (hq.add continuous_const)
          (fun x => ne_of_gt (add_pos (hqp x) hl))).pow 2)))

def trialCenterFamily : QuantumParameterFamily d (Ambient d × ℝ) where
  sym p := trialQuantumSymbol E t R hscale e he (boundedFrequency width p.1)
  bound := majorantQuantumSymbol E t R e M width hw hmem
  le p ξ := liftedTrialSymbol_le_sourceShiftMajorant E t R e hM width (fun i => (hw i).le)
    ξ _ (boundedFrequency_mem width hw p.1)
  cont ξ := by
    have h := (continuous_trial_center E t R e width).comp (show Continuous (fun p : Ambient d × ℝ => (p,ξ)) from continuous_id.prodMk continuous_const)
    exact h
  joint := (continuous_trial_center E t R e width).measurable

def physicalCenterFamily : QuantumParameterFamily d (Ambient d × ℝ) where
  sym p := physicalQuantumSymbol E t R hscale e he (boundedFrequency width p.1) hl
    (physicalCenterRealGamma d sign (boundedCenter p.2)) (boundedCenter_small hd hl hdim sign p.2)
  bound := let B := majorantQuantumSymbol E t R e M width hw hmem
           ⟨fun ξ => 3*B.val ξ/2,(measurable_const.mul B.meas).div_const _,
             fun ξ => div_nonneg (mul_nonneg (by norm_num) (B.nonneg ξ)) (by norm_num),
             (B.integrable.const_mul 3).div_const 2⟩
  le p ξ := by
    refine (physicalQuantumValue_bounds E t R e (boundedFrequency width p.1) hl _
      (boundedCenter_small hd hl hdim sign p.2) ξ).2.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (liftedTrialSymbol_le_sourceShiftMajorant E t R e hM width (fun i => (hw i).le)
        ξ _ (boundedFrequency_mem width hw p.1)) (by norm_num : (0:ℝ)≤3)) (by norm_num : (0:ℝ)≤2)
  cont ξ := by
    have h := (continuous_physical_center E t R e width hl sign).comp (show Continuous (fun p : Ambient d × ℝ => (p,ξ)) from continuous_id.prodMk continuous_const)
    exact h
  joint := (continuous_physical_center E t R e width hl sign).measurable

end HighDimPolya

end
end

/-! ## Quantum Average Bracket -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {d K : ℕ} {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
  [FirstCountableTopology P] [OpensMeasurableSpace P] (ν : Measure P) [IsFiniteMeasure ν]
  (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
  (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (T : FlatCutTree d)

theorem quantum_average_bracket (F G : QuantumParameterFamily d P) {l : ℝ} (hl : 0<l)
    (sign : Bool) (loss : P → ℝ) (B : ℝ) (hi : Integrable loss ν) (hb : (∫ p,loss p ∂ν)≤B)
    (heq : ∀ᵐ p ∂ν, loss p = |(G.sym p).unitRelative Ω R hR e l -
      T.signedRelative Ω R hR e (G.sym p) l|)
    (ho : ∀ p, (sign=true → (F.sym p).unitRelative Ω R hR e l ≤ (G.sym p).unitRelative Ω R hR e l) ∧
      (sign=false → (G.sym p).unitRelative Ω R hR e l ≤ (F.sym p).unitRelative Ω R hR e l)) :
    let A := ∫ p,(F.sym p).unitRelative Ω R hR e l ∂ν
    let S := ∫ p,T.signedRelative Ω R hR e (G.sym p) l ∂ν
    (sign=true → A≤S+B) ∧ (sign=false → S-B≤A) := by
  let f := fun p => (F.sym p).unitRelative Ω R hR e l
  let g := fun p => (G.sym p).unitRelative Ω R hR e l
  let s := fun p => T.signedRelative Ω R hR e (G.sym p) l
  have hf : Integrable f ν := F.integrable_unitRelative ν Ω R hR e hl
  have hs : Integrable s ν := G.integrable_signedRelative Ω R hR e ν hl T
  constructor
  · intro hsign
    have h : ∀ᵐ p ∂ν,f p ≤ s p+loss p := by
      filter_upwards [heq] with p hp
      change loss p=|g p-s p| at hp
      rw [hp]
      exact ((ho p).1 hsign).trans (by linarith only [le_abs_self (g p-s p)])
    have H := integral_mono_ae hf (hs.add hi) h
    simp only [Pi.add_apply,integral_add hs hi] at H
    exact H.trans (add_le_add_right hb _)
  · intro hsign
    have h : ∀ᵐ p ∂ν,s p-loss p≤f p := by
      filter_upwards [heq] with p hp
      change loss p=|g p-s p| at hp
      rw [hp]
      exact le_trans (by linarith only [neg_le_abs (g p-s p)]) ((ho p).2 hsign)
    have H := integral_mono_ae (hs.sub hi) hf h
    simp only [Pi.sub_apply,integral_sub hs hi] at H
    exact (sub_le_sub_left hb _).trans H

end HighDimPolya

end
end

/-! ## Quantum Bracket -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {d K : ℕ} (coords : List (Fin d)) (count J : ℕ) (ρ : ℝ) (hρ : 0<ρ)
  (e : Fin K → Fin d) (ss : List (SourceCellMask K)) (t R : ℝ) (hR : R≠0)
  (M : ℕ) (width : Fin d → ℝ)
  (hmem : MemLp (fun ξ => Real.sqrt (sourceShiftMajorant ((d:ℝ)/2) t R e M width ξ))
    2 (angularFrequencyMeasure d))
  {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)] (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤)
  (hw : ∀ i,0<width i) (hM : 2≤M)
  {l : ℝ} (hl : 0<l) (hd : 0<d) (hdim : 4*(1+4/l)≤(d:ℝ)) (sign : Bool)
  (hscale : 2≤R^2*profileRatio t) (he : Function.Injective e)

local notation "TR" => (primaryCellRefinedTree coords count J ρ hρ e ss)
local notation "FAM" => (trialCenterFamily ((d:ℝ)/2) t R hscale e he hM width hw hmem)
local notation "COR" => (physicalCenterFamily ((d:ℝ)/2) t R hscale e he hM width hw hmem hl hd hdim sign)
local notation "LOSS" => (primaryActualJointLoss coords count J ρ hρ e ss t R hR M width hmem
  hΩ hf (fun i => le_of_lt (hw i)) hM hl sign true l)

theorem quantum_actual_bracket {B : ℝ} (hi : Integrable LOSS (quantumCenterLaw width))
    (hb : (∫ p, LOSS p ∂quantumCenterLaw width) ≤ B) :
    let A := ∫ p,((FAM).sym p).unitRelative Ω R hR e l ∂quantumCenterLaw width
    let S := ∫ p,(TR).signedRelative Ω R hR e ((COR).sym p) l ∂quantumCenterLaw width
    (sign=true → A≤S+B) ∧ (sign=false → S-B≤A) := by
  let := quantumCenterLaw_prob width hw
  refine quantum_average_bracket (quantumCenterLaw width) Ω R hR e TR FAM COR hl sign LOSS B hi hb ?_ ?_
  · filter_upwards [ae_quantumCenterLaw width hw] with p hp
    have hg := boundedCenter_small hd hl hdim sign p.2
    rw [boundedCenter_eq hp.2] at hg
    rw [primaryActualJointLoss_eq_signed coords count J ρ hρ e ss t R hR M width hmem hΩ hf
      (fun i => (hw i).le) hM hl sign p hscale he hg hp.1 hl]
    simp only [physicalCenterFamily,boundedFrequency_eq width hp.1,boundedCenter_eq hp.2]
  · intro p
    have h := physicalQuantum_unit_bracket Ω ((d:ℝ)/2) t R hR hscale e he
      (boundedFrequency width p.1) hl _ (boundedCenter_small hd hl hdim sign p.2)
    have hs := (physicalCenterGamma_bounds hd sign (boundedCenter_abs p.2)).2
    exact ⟨fun hsign => h.1 (hs.1 hsign),fun hsign => h.2 (hs.2 hsign)⟩

include hd in
theorem quantum_actual_trial (ho : IsOpen Ω) :
    (realDirichletCount ho hf ((d:ℝ)/2):ℝ)-weylTerm Ω ((d:ℝ)/2) ≤
      ∫ p,((FAM).sym p).unitRelative Ω R hR e (profile t) ∂quantumCenterLaw width := by
  let := quantumCenterLaw_prob width hw
  have h := (FAM).integrable_unitRelative (quantumCenterLaw width) Ω R hR e (profile_pos t)
  have aux := integral_mono (μ := quantumCenterLaw width) (integrable_const
    ((realDirichletCount ho hf ((d:ℝ)/2):ℝ)-weylTerm Ω ((d:ℝ)/2))) h
    (fun p => quantumTrial_lower ho hf (by positivity : 0<(d:ℝ)/2) t R hR e he hscale
      (boundedFrequency width p.1))
  simpa only [integral_const,probReal_univ,one_smul] using aux

end HighDimPolya

end
end
