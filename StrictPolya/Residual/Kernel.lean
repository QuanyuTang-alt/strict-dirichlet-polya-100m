/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.Levels
public import StrictPolya.Residual.IndexEstimate
public import StrictPolya.Residual.Plane
public import StrictPolya.Rows.FrameTranslation
public import StrictPolya.Rows.ShortOperator
public import StrictPolya.Rows.Unitary
import Mathlib.Tactic

/-! # Construction and support of the residual kernel -/

/-! ## Positive Fourier series for the triangular density on a finite window -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set Rows Rows.Triangle
open scoped Classical ComplexOrder ComplexConjugate
namespace Cutoff
variable {r x : ℝ}


def tent (x : ℝ) := max 0 (1-|x|)
def coeff (r : ℝ) (n : ℤ) := r * |coefficient n| * (1 - Real.cos (shift r n))

lemma coeff_nonneg (hr : 0 < r) (n : ℤ) : 0 ≤ coeff r n :=
  mul_nonneg (mul_nonneg hr.le (abs_nonneg _)) (sub_nonneg.mpr (Real.cos_le_one _))

lemma peak_eq (hr : 0 < r) (hx : |x| ≤ 2*r) : tri r (r+x) = r-|x| := by
  rw [tri,wave_interval]
  · rw [piece,show (r+x)/r - 1 = x/r by field_simp; ring,abs_div,abs_of_pos hr]
    field_simp
  rw [mem_Icc,le_div_iff₀ hr,div_le_iff₀ hr]
  exact ⟨by linarith only [(abs_le.mp hx).1],by linarith only [(abs_le.mp hx).2]⟩

lemma osc_add (s x y : ℝ) : Triangle.oscillation s (x+y) = Triangle.oscillation s x * Triangle.oscillation s y := by
  simp [Triangle.oscillation,mul_add,add_mul,Complex.exp_add]

lemma peak_series (hr : 0 < r) (hx : |x| ≤ 2*r) :
    HasSum (fun n => ((r * |coefficient n|:ℝ) : ℂ) * Triangle.oscillation (shift r n) x)
      ((r-|x| : ℝ) : ℂ) := by
  have h := (hasSum_tri r (r+x)).mul_right (-Complex.I)
  rw [peak_eq hr hx,mul_right_comm, mul_neg,Complex.I_mul_I,neg_neg,one_mul] at h
  refine h.congr_fun ?_
  intro n
  have hs : Triangle.oscillation (shift r n) r = (-1:ℂ)^n * Complex.I := by
    rw [Triangle.oscillation,← Complex.ofReal_mul,shift,div_mul_cancel₀ _ hr.ne']
    simpa using phase_one n
  symm
  change (amplitude r n : ℂ) * Triangle.oscillation (shift r n) (r+x) * (-Complex.I) = _
  rw [osc_add,hs,amplitude,← sign_coefficient]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma shifted_mean (s x : ℝ) : (Triangle.oscillation s (x+1) + Triangle.oscillation s (x+(-1))) / 2 =
    (Real.cos s : ℂ) * Triangle.oscillation s x := by
  rw [osc_add,osc_add,← mul_add,Complex.ofReal_cos,Complex.cos]
  simp only [Triangle.oscillation,Complex.ofReal_one,Complex.ofReal_neg,mul_one,mul_neg,neg_mul]
  ring

lemma tent_eq (r x : ℝ) : tent x =
    r-|x| - ((r-|x+1|)+(r-|x+(-1)|))/2 := by
  rw [tent]
  rcases le_total |x| 1 with h|h
  · rw [max_eq_right (sub_nonneg.mpr h), abs_of_nonneg (show 0 ≤ x+1 by
      linarith only [(abs_le.mp h).1]),abs_of_nonpos (show x+(-1) ≤ 0 by
      linarith only [(abs_le.mp h).2])]
    ring
  rw [max_eq_left (sub_nonpos.mpr h)]
  rcases le_abs.mp h with h|h
  · rw [abs_of_nonneg (show 0 ≤ x by linarith),abs_of_nonneg (show 0 ≤ x+1 by linarith),
      abs_of_nonneg (show 0 ≤ x+(-1) by linarith)]
    ring
  rw [abs_of_nonpos (show x ≤ 0 by linarith),abs_of_nonpos (show x+1 ≤ 0 by linarith),
    abs_of_nonpos (show x+(-1) ≤ 0 by linarith)]
  ring

lemma tent_series (hr : 0 < r) (hx : |x| + 1 ≤ 2*r) :
    HasSum (fun n => (coeff r n : ℂ) * Triangle.oscillation (shift r n) x) (tent x : ℂ) := by
  have h₁ : |x+1| ≤ 2*r := (abs_add_le _ _).trans (by simpa using hx)
  have h₂ : |x+(-1)| ≤ 2*r := (abs_add_le _ _).trans (by simpa using hx)
  have h := (peak_series hr (x := x) (by linarith only [hx])).sub
    (((peak_series hr h₁).add (peak_series hr h₂)).div_const 2)
  rw [tent_eq r]
  push_cast at h ⊢
  refine h.congr_fun ?_
  intro n
  rw [coeff,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
    ← mul_add, mul_div_assoc,shifted_mean]
  push_cast
  ring

lemma coeff_sum (hr : 1 ≤ r) : HasSum (coeff r) 1 := by
  have h := tent_series (by linarith : 0 < r) (x := 0) (by rw [abs_zero];linarith)
  apply Complex.hasSum_ofReal.mp
  simpa [Triangle.oscillation,tent] using h

end Cutoff

end StrictPolya.Residual
end
end

/-! ## Compactly supported plateau for one coordinate -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set Rows Rows.Triangle
open scoped Classical ComplexOrder ComplexConjugate
namespace Cutoff
variable {r x : ℝ}


def bump (x : ℝ) := ∫ t in Icc (-3:ℝ) 3, tent (x+t)

lemma tent_cont : Continuous tent := by unfold tent; fun_prop

lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_left _ _

lemma tent_zero {x : ℝ} (h : 1 ≤ |x|) : tent x = 0 := max_eq_left (sub_nonpos.mpr h)

lemma tent_integral : ∫ t, tent t = 1 := by
  have h : levelWeight (1/0.45) = fun y => tent (-1+y) := by
    funext y
    rw [levelWeight,tent,show -1+y=y-1 by ring]
    norm_num
  have he := integral_levelWeight (h := 1/0.45) (by norm_num)
  rwa [h,integral_add_left_eq_self] at he

lemma shifted_integral (x : ℝ) : ∫ t, tent (x+t) = 1 := by
  rw [integral_add_left_eq_self,tent_integral]

lemma bump_meas : Measurable bump :=
  (StronglyMeasurable.integral_prod_right
    (f := fun x t => tent (x+t)) (tent_cont.comp
      (continuous_fst.add continuous_snd)).stronglyMeasurable).measurable

lemma bump_bounds (x : ℝ) : bump x ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun t => tent_nonneg _),?_⟩
  have hi : Integrable (fun t => tent (x+t)) := by
    by_contra hn
    exact one_ne_zero ((shifted_integral x).symm.trans (integral_undef hn))
  exact (setIntegral_le_integral hi (Eventually.of_forall fun t => tent_nonneg _)).trans_eq
    (shifted_integral x)

lemma bump_one (hx : |x| ≤ 2) : bump x = 1 := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => ?_)).trans
    (shifted_integral x)
  apply tent_zero
  by_contra! h
  apply ht
  exact ⟨by linarith only [(abs_le.mp hx).2,(abs_lt.mp h).1],
    by linarith only [(abs_le.mp hx).1,(abs_lt.mp h).2]⟩

lemma bump_zero (hx : 4 ≤ |x|) : bump x = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  apply tent_zero
  rcases le_abs.mp hx with h|h
  · exact le_abs.mpr (Or.inl (by linarith only [h,ht.1]))
  exact le_abs.mpr (Or.inr (by linarith only [h,ht.2]))

end Cutoff

end StrictPolya.Residual
end
end

/-! ## Absolute Fourier moment bounds for the plateau -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set Rows Rows.Triangle
open scoped Classical ComplexOrder ComplexConjugate
namespace Cutoff
variable {r x : ℝ}


def packet (s : ℝ) := ∫ t in Icc (-3:ℝ) 3, Triangle.oscillation s t

def amplitude (r : ℝ) (n : ℤ) : ℂ := coeff r n * packet (shift r n)
def mass (r : ℝ) (n : ℤ) := ‖amplitude r n‖

lemma osc_deriv (s x : ℝ) : HasDerivAt (Triangle.oscillation s)
    (((s:ℂ) * Complex.I) * Triangle.oscillation s x) x := by
  have h := (((hasDerivAt_id' x).ofReal_comp.const_mul (s:ℂ)).mul_const Complex.I).cexp
  rw [Complex.ofReal_one,mul_one,mul_comm] at h
  exact h

lemma osc_cont (s : ℝ) : Continuous (Triangle.oscillation s) :=
  continuous_iff_continuousAt.mpr fun x => (osc_deriv s x).continuousAt

lemma packet_norm (s : ℝ) : ‖packet s‖ ≤ 6 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [oscillation_norm]
  norm_num

lemma packet_moment (s : ℝ) : ‖packet s‖ * |s| ≤ 2 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Triangle.oscillation s)
    (f' := fun x => ((s:ℂ)*Complex.I) * Triangle.oscillation s x)
    (a := -3) (b := 3) (fun x _ => osc_deriv s x)
    ((continuous_const.mul (osc_cont s)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc,
    integral_const_mul] at he
  change ((s:ℂ) * Complex.I) * packet s = _ at he
  have hb := norm_sub_le (Triangle.oscillation s 3) (Triangle.oscillation s (-3))
  rw [← he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
    oscillation_norm,oscillation_norm,one_add_one_eq_two] at hb
  rwa [mul_comm]

lemma mass_nonneg (r : ℝ) (n : ℤ) : 0 ≤ mass r n := norm_nonneg _

lemma mass_eq (hr : 1 ≤ r) (n : ℤ) : mass r n = coeff r n * ‖packet (shift r n)‖ := by
  rw [mass,amplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (coeff_nonneg (by linarith) n)]

lemma mass_bound (hr : 1 ≤ r) (n : ℤ) : mass r n ≤ coeff r n * 6 := by
  rw [mass_eq hr]
  exact mul_le_mul_of_nonneg_left (packet_norm _) (coeff_nonneg (by linarith) n)

lemma moment_bound (hr : 1 ≤ r) (n : ℤ) : mass r n * |shift r n| ≤ coeff r n * 2 := by
  rw [mass_eq hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left (packet_moment _) (coeff_nonneg (by linarith) n)

lemma mass_summable (hr : 1 ≤ r) : Summable (mass r) :=
  Summable.of_nonneg_of_le (mass_nonneg r) (mass_bound hr) ((coeff_sum hr).summable.mul_right _)

lemma moment_summable (hr : 1 ≤ r) : Summable fun n => mass r n * |shift r n| :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (mass_nonneg _ _) (abs_nonneg _))
    (moment_bound hr) ((coeff_sum hr).summable.mul_right _)

lemma mass_le (hr : 1 ≤ r) : ∑' n, mass r n ≤ 6 := by
  simpa only [one_mul] using hasSum_le (mass_bound hr) (mass_summable hr).hasSum
    ((coeff_sum hr).mul_right _)

lemma moment_le (hr : 1 ≤ r) : ∑' n, mass r n * |shift r n| ≤ 2 := by
  simpa only [one_mul] using hasSum_le (moment_bound hr) (moment_summable hr).hasSum
    ((coeff_sum hr).mul_right _)


lemma bump_series (hr : 1 ≤ r) (hx : |x|+4 ≤ 2*r) :
    HasSum (fun n => amplitude r n * Triangle.oscillation (shift r n) x) (bump x : ℂ) := by
  let F := fun n (t : ℝ) => (coeff r n : ℂ) * Triangle.oscillation (shift r n) (x+t)
  let ν := volume.restrict (Icc (-3:ℝ) 3)
  have hi (n : ℤ) : Integrable (F n) ν :=
    (continuous_const.mul ((osc_cont _).comp (continuous_const.add continuous_id))).integrableOn_Icc
  have hn (n : ℤ) : (∫ t, ‖F n t‖ ∂ν) = coeff r n * 6 := by
    simp only [F,norm_mul,oscillation_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (coeff_nonneg (show 0 < r by linarith) n),mul_one]
    rw [integral_const]
    norm_num [ν,Measure.real,smul_eq_mul,mul_comm]
  have ht := hasSum_integral_of_summable_integral_norm hi
    (by simp_rw [hn]; exact (coeff_sum hr).summable.mul_right 6)
  have he : (∫ t, ∑' n, F n t ∂ν) = (bump x : ℂ) := by
    rw [bump,← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact (tent_series (by linarith : 0 < r) (x := x+t)
      (by linarith only [abs_add_le x t,show |t| ≤ 3 from abs_le.mpr ht,hx])).tsum_eq
  rw [he] at ht
  refine ht.congr_fun ?_
  intro n
  simp only [F,osc_add,← mul_assoc,integral_const_mul]
  rw [amplitude,packet]
  ring

end Cutoff

end StrictPolya.Residual
end
end

/-! ## Dilated and translated cutoffs on the support of the head -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set Rows Rows.Triangle
open scoped Classical ComplexOrder ComplexConjugate
namespace Cutoff
variable {r x : ℝ}
variable {d n : ℕ}


def scale (n : ℕ) := 4 / mesh n
def period (d n : ℕ) := scale n * (Real.sqrt d + 20)
def offset (i : LineIndex n) (x : ℝ) := scale n * (x - location i)

def axis (j : Fin d) (i : LineIndex n) : RealSymbol d where
  val ξ := bump (offset i (ξ j))
  meas := bump_meas.comp (measurable_const.mul
    ((PiLp.continuous_apply 2 _ _).measurable.sub measurable_const))
  bound := ⟨1,fun _ => (abs_of_nonneg (bump_bounds _).1).trans_le (bump_bounds _).2⟩

lemma scale_ge (n : ℕ) : 1 ≤ scale n := by
  rw [scale,one_le_div (mesh_pos n)]
  linarith only [mesh_le n]

lemma scale_pos (n : ℕ) : 0 < scale n := lt_of_lt_of_le one_pos (scale_ge n)
lemma scale_mesh (n : ℕ) : scale n * mesh n = 4 := div_mul_cancel₀ _ (mesh_pos n).ne'

lemma period_ge (d n : ℕ) : 1 ≤ period d n :=
  one_le_mul_of_one_le_of_one_le (scale_ge n) (by linarith only [Real.sqrt_nonneg (d:ℝ)])

lemma offset_abs (i : LineIndex n) (x : ℝ) :
    |offset i x| = scale n * |x-location i| := by
  rw [offset,abs_mul,abs_of_pos (scale_pos _)]

lemma axis_bounds (j : Fin d) (i : LineIndex n) (ξ : Ambient d) :
    axis j i ξ ∈ Icc (0:ℝ) 1 := bump_bounds _

lemma axis_one {j : Fin d} {i : LineIndex n} {ξ : Ambient d} (h : contains i (ξ j)) :
    axis j i ξ = 1 := by
  apply bump_one
  rw [offset_abs]
  exact (mul_le_mul_of_nonneg_left (contains_close h) (scale_pos _).le).trans_eq
    (by rw [← mul_div_assoc,scale_mesh]; norm_num)

lemma axis_active {j : Fin d} {i : LineIndex n} {ξ : Ambient d} (h : axis j i ξ ≠ 0) :
    strip i (ξ j) := by
  by_contra hn
  apply h
  apply bump_zero
  rw [offset_abs,← scale_mesh n]
  exact mul_le_mul_of_nonneg_left (le_of_not_gt hn) (scale_pos _).le

lemma location_le (i : LineIndex n) : |location i| ≤ 11 := by
  have h : (i.val:ℝ) ≤ (side n:ℝ) := by exact_mod_cast i.isLt.le
  rw [location,abs_le]
  constructor <;> linarith only [mesh_side n,
    mul_le_mul_of_nonneg_left h (mesh_pos n).le,
    mul_nonneg (mesh_pos n).le (Nat.cast_nonneg (α := ℝ) i.val)]

lemma offset_range (hd : 100000000 ≤ d) (j : Fin d) (i : LineIndex n) {ξ : Ambient d}
    (h : ξ ∈ Board.window d) : |offset i (ξ j)|+4 ≤ 2*period d n := by
  have hm : |ξ j| ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ j
  have hb : |ξ j-location i| + mesh n ≤ 2*(Real.sqrt d + 20) := by
    linarith only [hm,support_radius hd ξ h,abs_sub_le (ξ j) 0 (location i),
      show |ξ j-location i| ≤ |ξ j| + |location i| from abs_sub _ _,
      location_le i,mesh_le n,Real.sqrt_nonneg (d:ℝ)]
  rw [offset_abs,← scale_mesh n,← mul_add,period,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (scale_pos _).le

def frequency (d n : ℕ) (l : ℤ) := shift (period d n) l * scale n
def waveVector (n : ℕ) (j : Fin d) (l : ℤ) := frequency d n l • coordinate j

def weightAt (d : ℕ) (i : LineIndex n) (l : ℤ) :=
  amplitude (period d n) l * Triangle.oscillation (frequency d n l) (-location i)

lemma weight_norm (d : ℕ) (i : LineIndex n) (l : ℤ) :
    ‖weightAt d i l‖ = mass (period d n) l := by
  rw [weightAt,norm_mul,oscillation_norm,mul_one,mass]

lemma wave_norm (n : ℕ) (j : Fin d) (l : ℤ) : ‖waveVector n j l‖ = |frequency d n l| := by
  rw [waveVector,norm_smul,Real.norm_eq_abs]
  simp [coordinate,EuclideanSpace.single]

lemma wave_apply (n : ℕ) (j : Fin d) (l : ℤ) (ξ : Ambient d) :
    planeWave (waveVector n j l) ξ = Triangle.oscillation (frequency d n l) (ξ j) := by
  rw [planeWave,waveVector,real_inner_smul_right,coordinate,EuclideanSpace.inner_single_right]
  simp [Triangle.oscillation]

lemma scalar_series (hd : 100000000 ≤ d) (j : Fin d) (i : LineIndex n) {ξ : Ambient d}
    (h : ξ ∈ Board.window d) :
    HasSum (fun l => weightAt d i l * planeWave (waveVector n j l) ξ)
      (axis j i ξ : ℂ) := by
  refine (bump_series (period_ge d n) (offset_range hd j i h)).congr_fun ?_
  intro l
  rw [weightAt,wave_apply,mul_assoc,← osc_add,Triangle.oscillation,Triangle.oscillation]
  unfold frequency offset
  push_cast
  ring_nf

end Cutoff

end StrictPolya.Residual
end
end

/-! ## Weak modulation expansion on the full head subspace -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set Rows Rows.Triangle
open scoped Classical ComplexOrder ComplexConjugate
namespace Cutoff
variable {r x : ℝ}
variable {d n : ℕ}


def line (j : Fin d) (i : LineIndex n) : Ops d :=
  repeatOp (Index (4*d)) (axis j i).op

lemma line_apply (j : Fin d) (i : LineIndex n) (u : Vector d) (k : Index (4*d)) :
    line j i u k = (axis j i).op (u k) := rfl

lemma scalar_action (hd : 100000000 ≤ d) (j : Fin d) (i : LineIndex n)
    (u v : Frequency d) (hu : ∀ᵐ ξ ∂angularFrequencyMeasure d, u ξ ≠ 0 → ξ ∈ Board.window d) :
    HasSum (fun l => weightAt d i l * ⟪v,modulate (waveVector n j l) u⟫_ℂ)
      ⟪v,(axis j i).op u⟫_ℂ := by
  let μ := angularFrequencyMeasure d
  let p := fun l ξ => weightAt d i l * planeWave (waveVector n j l) ξ
  let G := fun ξ => ⟪v ξ,u ξ⟫_ℂ
  let f := fun l ξ => p l ξ * G ξ
  have hn (l : ℤ) (ξ : Ambient d) : ‖p l ξ‖ = mass (period d n) l := by
    rw [show p l ξ = _ from rfl,norm_mul,weight_norm,planeWave_norm,mul_one]
  have hi (l : ℤ) : Integrable (f l) μ := by
    have hm : Continuous (p l) := by unfold p planeWave; fun_prop
    exact (L2.integrable_inner (𝕜 := ℂ) v u).bdd_mul hm.aestronglyMeasurable
      (Eventually.of_forall fun ξ => (hn l ξ).le)
  have hs : Summable (fun l => ∫ ξ, ‖f l ξ‖ ∂μ) := by
    simp only [f,norm_mul,hn,integral_const_mul]
    exact (mass_summable (period_ge d n)).mul_right _
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have he : (∫ ξ, ∑' l, f l ξ ∂μ) = ⟪v,(axis j i).op u⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu,(axis j i).coeFn u] with ξ hx hv
    by_cases hu' : u ξ = 0
    · simp [f,G,hv,hu']
    rw [((scalar_series hd j i (hx hu')).mul_right (G ξ)).tsum_eq,hv]
    simp only [G,RCLike.inner_apply,mul_assoc]
  rw [he] at h
  refine h.congr_fun ?_
  intro l
  rw [L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [modulate_coeFn (waveVector n j l) u] with ξ hξ
  simp only [f,p,G,RCLike.inner_apply,hξ,mul_assoc]

lemma head_support (u : Vector d) (k : Index (4*d)) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d, (fullHead d u k) ξ ≠ 0 → ξ ∈ Board.window d := by
  change ∀ᵐ ξ ∂angularFrequencyMeasure d,
    ((maskOn (fullHeadSupport_measurable k)).op (u k)) ξ ≠ 0 → _
  filter_upwards [(maskOn (fullHeadSupport_measurable k)).coeFn (u k)] with ξ he
  rw [he,maskOn_val]
  split
  · rename_i hx
    exact fun _ => ((taper_pos_iff ξ).mp ((mem_support_iff k ξ).mp hx.1).2).le
  simp

lemma line_series (hd : 100000000 ≤ d) (j : Fin d) (i : LineIndex n) (u v : Vector d) :
    HasSum (fun l => weightAt d i l *
      ⟪v,modulation (waveVector n j l) (fullHead d u)⟫_ℂ)
      ⟪v,line j i (fullHead d u)⟫_ℂ := by
  simp only [PiLp.inner_apply,line_apply,modulation_apply,Finset.mul_sum]
  exact hasSum_sum (fun k _ => scalar_action hd j i _ _ (head_support u k))

end Cutoff

end StrictPolya.Residual
end
end

/-! ## Diagonal real multipliers and support overlap on row sums -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}


abbrev RowSymbol (d : ℕ) := Index (4*d) → RealSymbol d

def mulOp (u : RowSymbol d) : Ops d := diagonalOp (fun i => (u i).op)

lemma mulOp_apply (u : RowSymbol d) (x : Vector d) (i : Index (4*d)) :
    mulOp u x i = (u i).op (x i) := rfl

lemma mulOp_selfadjoint (u : RowSymbol d) : IsSelfAdjoint (mulOp u) :=
  pairedFiniteBlockDiagonal_isSelfAdjoint _ (fun _ => RealSymbol.selfAdjoint _)

lemma mulOp_mul (u v : RowSymbol d) : mulOp u * mulOp v = mulOp (u*v) := by
  simp only [mulOp,diagonal_mul,Pi.mul_apply,RealSymbol.op_mul]

lemma mulOp_comm (u v : RowSymbol d) : Commute (mulOp u) (mulOp v) := by
  change _ * _ = _ * _
  rw [mulOp_mul,mulOp_mul]
  congr 1
  funext i
  ext ξ
  exact mul_comm (u i ξ) (v i ξ)

lemma mulOp_positive (u : RowSymbol d) (h : ∀ i ξ, 0 ≤ u i ξ) : (mulOp u).IsPositive := by
  let v : RowSymbol d := fun i => (u i).root
  have hv : v*v = u := funext (fun i => RealSymbol.root_mul_self _ (h i))
  have hp := isPositive_adjoint_comp_self (mulOp v)
  rw [(mulOp_selfadjoint v).adjoint_eq,← ContinuousLinearMap.mul_def,mulOp_mul,hv] at hp
  exact hp

lemma mulOp_contract {u : RowSymbol d} (hu : ∀ i ξ, |u i ξ| ≤ 1) (x : Vector d) :
    ‖mulOp u x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (u i).op.le_of_opNorm_le ((u i).op_norm_le zero_le_one (hu i)) (x i)
  rw [one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h _

lemma mulOp_subordinate {i : Index (4*d)} (u : RowSymbol d) (x : Vector d) :
    (∫ ξ, (u i ξ)^2 * ‖(x i) ξ‖^2 ∂angularFrequencyMeasure d) = ‖mulOp u x i‖^2 := by
  rw [mulOp_apply,sq_norm_L2_eq_integral]
  apply integral_congr_ae
  filter_upwards [(u i).coeFn (x i)] with ξ hx
  rw [hx,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma integrable_weight {i : Index (4*d)} (u : RowSymbol d) (x : Vector d) :
    Integrable (fun ξ => (u i ξ)^2 * ‖(x i) ξ‖^2) (angularFrequencyMeasure d) := by
  have h := (memLp_two_iff_integrable_sq_norm
    (Lp.stronglyMeasurable ((u i).op (x i))).aestronglyMeasurable).mp (Lp.memLp _)
  apply h.congr
  filter_upwards [(u i).coeFn (x i)] with ξ hx
  rw [hx,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma mulOp_overlap {ι : Type} [Fintype ι] (u : ι → RowSymbol d) {C : ℝ}
    (h : ∀ i ξ, ∑ a, (u a i ξ)^2 ≤ C) (x : Vector d) :
    ∑ a, ‖mulOp (u a) x‖^2 ≤ C * ‖x‖^2 := by
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp_rw [← mulOp_subordinate]
  rw [← integral_finsetSum _ (fun a _ => integrable_weight (i := i) (u a) x),
    sq_norm_L2_eq_integral,← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun a _ => integrable_weight (i := i) (u a) x))
    (Integrable.const_mul ((memLp_two_iff_integrable_sq_norm
      (Lp.stronglyMeasurable (x i)).aestronglyMeasurable).mp (Lp.memLp _)) _) ?_
  intro ξ
  simp only [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h i ξ) (sq_nonneg _)


end StrictPolya.Residual
end
end

/-! ## Real cutoffs on the full head and local intertwining -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
namespace Cutoff
variable (hd : 100000000 ≤ d) (a : Label)


def headSymbol (d : ℕ) : RowSymbol d := fun i => maskOn (fullHeadSupport_measurable i)

def axisSymbol (j : Fin d) (i : LineIndex n) : RowSymbol d := fun _ => axis j i

def first := axisSymbol (a.2.1.i hd) a.2.2.1
def second := axisSymbol (a.2.1.j hd) a.2.2.2

def symbol : RowSymbol d := first hd a * second hd a * headSymbol d

def χ : Ops d := mulOp (symbol hd a)

lemma χ_eq : χ hd a =
    line (a.2.1.i hd) a.2.2.1 * line (a.2.1.j hd) a.2.2.2 * fullHead d := by
  unfold χ symbol
  rw [← mulOp_mul,← mulOp_mul]
  rfl

lemma product_bounds {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    a*b ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

lemma symbol_bounds (i : Index (4*d)) (ξ : Ambient d) : symbol hd a i ξ ∈ Icc (0:ℝ) 1 := by
  unfold symbol
  simp only [Pi.mul_apply,RealSymbol.mul_apply,first,second,axisSymbol,headSymbol,maskOn_val]
  split
  · rw [mul_one]
    exact product_bounds (axis_bounds _ _ _) (axis_bounds _ _ _)
  simp

lemma symbol_one {i : Index (4*d)} {ξ : Ambient d} (hx : ξ ∈ headSupport i)
    (h : a.2.1.square hd a.2.2 ξ) : symbol hd a i ξ = 1 := by
  simp only [symbol,Pi.mul_apply,RealSymbol.mul_apply,first,second,axisSymbol,headSymbol,
    maskOn_val,ite_eq_left (show ξ ∈ fullHeadSupport i from ⟨hx.1,hx.2.2⟩),
    axis_one h.1,axis_one h.2,mul_one]

lemma symbol_active {i : Index (4*d)} {ξ : Ambient d} (h : symbol hd a i ξ ≠ 0) :
    a.2.1.active hd a.2.2 ξ ∧ ξ ∈ fullHeadSupport i := by
  simp only [symbol,Pi.mul_apply,RealSymbol.mul_apply,first,second,axisSymbol,headSymbol,
    maskOn_val] at h
  split at h
  · rename_i hx
    rw [mul_one,mul_ne_zero_iff] at h
    exact ⟨⟨axis_active h.1,axis_active h.2⟩,hx⟩
  simp at h

lemma symbol_support {i : Index (4*d)} {ξ : Ambient d} (h : symbol hd a i ξ ≠ 0) :
    ξ ∈ a.2.1.localSet hd a.2.2 := by
  obtain ⟨⟨h₁,h₂⟩,hx⟩ := symbol_active hd a h
  exact ⟨((taper_pos_iff ξ).mp ((mem_support_iff i ξ).mp hx.1).2).le,h₁.le,h₂.le⟩

lemma χ_sa : IsSelfAdjoint (χ hd a) := mulOp_selfadjoint _

lemma χ_contract (x : Vector d) : ‖χ hd a x‖ ≤ ‖x‖ :=
  mulOp_contract (fun i ξ => (abs_of_nonneg (symbol_bounds hd a i ξ).1).trans_le
    (symbol_bounds hd a i ξ).2) x

lemma line_contract (j : Fin d) (i : LineIndex n) (u : Vector d) :
    ‖line j i u‖ ≤ ‖u‖ :=
  mulOp_contract (u := axisSymbol j i) (fun _ ξ =>
    (abs_of_nonneg (axis_bounds j i ξ).1).trans_le (axis_bounds j i ξ).2) u

lemma intertwine (s : Shift d) : a.2.1.localT hd a.2.2 s * χ hd a =
    χ hd a * s.weights.T (system d) := by
  change mulOp (a.2.1.windowSymbol hd a.2.2 s) * mulOp (symbol hd a) =
    mulOp (symbol hd a) * mulOp (s.weights.rootWeight (system d))
  rw [mulOp_mul,mulOp_mul]
  congr 1
  funext i
  ext ξ
  simp only [Pi.mul_apply,Board.windowSymbol,RealSymbol.mul_apply,maskOn_val]
  by_cases h : symbol hd a i ξ = 0
  · simp [h]
  rw [ite_eq_left (symbol_support hd a h),one_mul,mul_comm]

lemma overlap (I : Board) (n : ℕ) (x : Vector d) :
    ∑ c : Corner n, ‖χ hd (tile I c) x‖^2 ≤ 4 * ‖x‖^2 := by
  apply mulOp_overlap
  intro i ξ
  let s := Finset.univ.filter (fun c : Corner n => I.active hd c ξ)
  have he : ∑ c : Corner n, (symbol hd (tile I c) i ξ)^2 =
      ∑ c ∈ s, (symbol hd (tile I c) i ξ)^2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro c hc hn
    have hz : symbol hd (tile I c) i ξ = 0 :=
      by_contra fun h => hn (Finset.mem_filter.mpr ⟨hc,(symbol_active hd _ h).1⟩)
    rw [hz,zero_pow (by decide : 2 ≠ 0)]
  rw [he]
  apply le_trans (b := ∑ _ ∈ s, (1:ℝ))
  · refine Finset.sum_le_sum fun c _ => pow_le_one₀ (symbol_bounds hd _ _ _).1
      (symbol_bounds hd _ _ _).2
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
    (show (s.card:ℝ) ≤ 4 by exact_mod_cast I.overlap hd n ξ)

end Cutoff

end StrictPolya.Residual
end
end

/-! ## Cutoffs act as identity on assigned pieces -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set Box
open StrictPolya.Random (Sample realized law z main₀ u average3)
variable {d m n : ℕ}
open Rows
variable {a b : Label} {ξ η : Ambient d} {ω : Sample d} {hd : 100000000 ≤ d}
variable {D : Operator d (4*d)} {k : MatrixField d (4*d)}


lemma MatrixKernel.sandwich (h : MatrixKernel D k) (u v : RowSymbol d) :
    MatrixKernel (mulOp u * D * mulOp v)
      (fun i j ξ η => (u i ξ : ℂ) * k i j ξ η * (v j η : ℂ)) := by
  have he (i j : Index (4*d)) : pairedFiniteBlockEntry (mulOp u * D * mulOp v) i j =
      (u i).op * pairedFiniteBlockEntry D i j * (v j).op := by
    unfold mulOp diagonalOp
    rw [entry_blockDiagonal_right,entry_blockDiagonal_left]
  refine ⟨fun i j => ?_,fun i j => ?_,fun i j => ?_⟩
  · exact ((Complex.measurable_ofReal.comp ((u i).meas.comp measurable_fst)).mul
      (h.meas i j)).mul (Complex.measurable_ofReal.comp ((v j).meas.comp measurable_snd))
  · rw [he]
    exact ((h.finite i j).comp_left _).comp_right _
  rw [he]
  exact ((h.kernel i j).mul_left _).mul_right _

lemma Input.cutoffs (h : Input hd D k) (ω : Sample d) (a b : Label) :
    Cutoff.χ hd a * h.E ω a b * Cutoff.χ hd b = h.E ω a b := by
  have hk := h.piece_spec ω a b
  apply (hk.sandwich (Cutoff.symbol hd a) (Cutoff.symbol hd b)).eq hk
  intro i j x y
  by_cases hn : pieceField hd k ω a b i j x y = 0
  · rw [hn,mul_zero,zero_mul]
  obtain ⟨hs,he⟩ := piece_ne hn
  obtain ⟨hx,hy,_⟩ := h.location _ _ _ _ he
  rw [Cutoff.symbol_one hd a hx hs.2.2.1,Cutoff.symbol_one hd b hy hs.2.2.2,
    Complex.ofReal_one,one_mul,mul_one]

lemma Board.localT_cont (I : Board) (hd : 100000000 ≤ d) (c : Corner n) :
    Continuous (fun ω => I.localT hd c (realized hd ω)) := by
  have he (ω : Sample d) : I.localT hd c (realized hd ω) =
      repeatOp _ (maskOn (I.localSet_measurable hd c)).op * Random.sumT hd ω := by
    change _ = diagonalOp (fun _ : Index (4*d) => (maskOn (I.localSet_measurable hd c)).op) *
      diagonalOp (fun i => Random.T hd i ω)
    rw [diagonal_mul]
    simp only [localT,windowSymbol,RealSymbol.op_mul]
    rfl
  simp_rw [he]
  exact continuous_const.mul (Random.sumT_cont hd)


end StrictPolya.Residual
end
end

/-! ## The actual residual kernel and its support -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
variable {Ω : Set (Ambient d)}


lemma energy_of_nuclear {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hn : Nuclear A) : FiniteEnergy A := by
  have ht := (Complex.hasSum_re (hasSum_tr (hn.mul_left (adjoint A)) (referenceBasis H))).summable
  have ht' : Summable (fun i => ‖A (referenceBasis H i)‖^2) := by
    refine ht.congr (fun i => ?_)
    rw [mul_apply_eq_comp,adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  exact ht'.tsum_ofReal_lt_top

lemma row_action_meas (hd : 100000000 ≤ d) (i : Index (4*d))
    {f : Pairs d → Ambient d} (hf : Measurable f) :
    Measurable (fun p => rowAction hd (fields hd) i (f p) (p.1-p.2)) := by
  unfold rowAction
  apply Finset.measurable_sum
  intro j _
  by_cases he : row hd j = i
  · simp only [ite_eq_left he,fieldAction]
    apply Finset.measurable_sum
    intro k _
    exact (((fields hd) k j).meas.comp hf).mul
      ((signedCoord_measurable _).comp (measurable_fst.sub measurable_snd))
  simp only [ite_eq_right he]
  exact measurable_const

lemma corrected_meas (hd : 100000000 ≤ d) (i l : Index (4*d)) :
    Measurable (Function.uncurry (correctedCoefficient hd (fields hd) i l)) := by
  have hr (u v : Index (4*d)) := (rotationEntry (system d) u v).meas
  have hp : Measurable (fun p : Pairs d => rotationProduct (system d) p.1 p.2 i l) := by
    simp_rw [rotationProduct_apply]
    exact Finset.measurable_sum _ fun j _ =>
      ((hr i j).comp measurable_fst).mul ((hr l j).comp measurable_snd)
  exact (hp.sub ((row_action_meas hd i measurable_fst).mul
    ((hr l none).comp measurable_snd))).add
      (((hr i none).comp measurable_fst).mul (row_action_meas hd l measurable_snd))

lemma retained_meas (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) (i l : Index (4*d)) :
    Measurable (Function.uncurry (retainedKernel hd (Ω := Ω) i l)) := by
  simp only [Function.uncurry_def,retainedKernel,restrictKernel]
  exact Measurable.ite (((headSupport_measurable i).preimage measurable_fst).inter
    ((headSupport_measurable l).preimage measurable_snd))
      (rowKernel_measurable hs hf _ (corrected_meas hd i l)) measurable_const

def residual (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) : Ops d :=
  retained hs hd - shortOperator hs hd

def residualField (hd : 100000000 ≤ d) (Ω : Set (Ambient d)) : MatrixField d (4*d) :=
  fun i j ξ η => if i = j then 0 else
    retainedKernel hd (Ω := Ω) i j ξ η - shortKernel hd Ω i j ξ η

lemma residual_sa (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d) :
    IsSelfAdjoint (residual hs hd) := by
  rw [isSelfAdjoint_iff',residual,map_sub,(retained_selfAdjoint hs hd).adjoint_eq,
    (short_selfAdjoint hs hf hd).adjoint_eq]

lemma residual_meas (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) (i l : Index (4*d)) :
    Measurable (Function.uncurry (residualField hd Ω i l)) := by
  by_cases he : i = l
  · simp only [Function.uncurry_def,residualField,ite_eq_left he]
    exact measurable_const
  simp only [Function.uncurry_def,residualField,ite_eq_right he]
  exact (retained_meas hs hf hd i l).sub (shortKernel_measurable hs hf hd i l)

lemma residual_kernel (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) (i l : Index (4*d)) :
    HasKernel (pairedFiniteBlockEntry (residual hs hd) i l) (residualField hd Ω i l) := by
  let := isFiniteMeasure_restrict.mpr hf.ne
  rw [residual,entry_sub]
  by_cases he : i = l
  · subst l
    rw [retained_diagonal,short_diagonal hs hf,sub_zero]
    apply HasKernel.zero.congr
    intro ξ η
    rw [residualField,ite_eq_left rfl]
  apply ((retained_kernel hs hd i l he).sub (short_kernel hs hf hd i l)).congr
  intro ξ η
  rw [residualField,ite_eq_right he]

lemma residual_location (hd : 100000000 ≤ d) (i l : Index (4*d)) (ξ η : Ambient d)
    (h : residualField hd Ω i l ξ η ≠ 0) :
    ξ ∈ headSupport i ∧ η ∈ headSupport l ∧ long hd (ξ-η) := by
  unfold residualField at h
  split at h
  · exact absurd rfl h
  rename_i he
  have hs : ξ ∈ headSupport i ∧ η ∈ headSupport l := by
    by_contra hn
    rw [shortKernel_off hd Ω i l ξ η hn,retainedKernel,restrictKernel,ite_eq_right hn,sub_zero] at h
    exact h rfl
  refine ⟨hs.1,hs.2,?_⟩
  by_contra hl
  have hv (j : Fin d) (hj : j.val < 1500) : |ξ j - η j| ≤ shortRadius := by
    let k : Key := ⟨j.val,hj⟩
    have hk : key hd k = j := Fin.ext rfl
    have hu : |(ξ-η) (key hd k)| ≤ shortRadius := le_of_not_gt (fun hh => hl ⟨k,hh⟩)
    rw [hk] at hu
    exact hu
  rw [short_agrees hd Ω i l ξ η hv he,sub_self] at h
  exact h rfl

theorem actual_input (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d)
    (hn : Nuclear (residual hs hd)) : Input hd (residual hs hd) (residualField hd Ω) :=
  ⟨⟨residual_meas hs hf hd,fun i j => energy_of_nuclear (entry_nuclear hn i j),
    residual_kernel hs hf hd⟩,residual_location hd⟩

end StrictPolya.Residual
end
end
