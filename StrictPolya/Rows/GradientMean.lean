/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.RowIntegral
public import StrictPolya.Rows.FrameTranslation
import Mathlib.Tactic

/-! # Directional variation averaged over frames -/

/-! ## Normalized smoothing density and absolute directional moments -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real StrictPolya.Frames
variable {d : ℕ}

def heatPrefactor (d : ℕ) : ℝ := (4 * π * (1/8)) ^ (-(d : ℝ)/2)

def smoothingDensity (x : Ambient d) : ℝ := freeHeatKernel d (1/8) x

theorem smoothingDensity_eq (x : Ambient d) :
    smoothingDensity x = heatPrefactor d * exp (-2 * ‖x‖^2) := by
  unfold smoothingDensity freeHeatKernel heatPrefactor
  rw [show -‖x‖^2 / (4 * (1/8)) = -2 * ‖x‖^2 by ring]

theorem heatPrefactor_pos (d : ℕ) : 0 < heatPrefactor d := by unfold heatPrefactor; positivity

theorem smoothingDensity_pos (x : Ambient d) : 0 < smoothingDensity x := by
  rw [smoothingDensity_eq]
  exact mul_pos (heatPrefactor_pos _) (exp_pos _)

theorem smoothingDensity_continuous : Continuous (smoothingDensity (d:=d)) := by
  unfold smoothingDensity freeHeatKernel
  fun_prop

theorem smoothingDensity_integral (d : ℕ) : ∫ x : Ambient d, smoothingDensity x = 1 :=
  integral_freeHeatKernel d (by norm_num : (0:ℝ) < 1/8)

theorem smoothingDensity_integrable (d : ℕ) :
    Integrable (smoothingDensity (d:=d)) :=
  integrable_freeHeatKernel d (by norm_num : (0:ℝ) < 1/8)

theorem smoothingDensity_iso (U : Frame d) (x : Ambient d) :
    smoothingDensity (iso U x) = smoothingDensity x := by
  rw [smoothingDensity_eq,smoothingDensity_eq,LinearIsometryEquiv.norm_map]

theorem smoothingDensity_neg (x : Ambient d) :
    smoothingDensity (-x) = smoothingDensity x := by
  rw [smoothingDensity_eq,smoothingDensity_eq,norm_neg]

def heatLine (x : ℝ) := exp (-2*x^2)

theorem heatLine_integral : ∫ x, heatLine x = √(π/2) := integral_gaussian 2

theorem heatLine_abs : ∫ x, |x| * heatLine x = 1/2 := by
  have h : (∫ x in Set.Ioi (0:ℝ), x * heatLine x) = 1/4 := by
    have hi := integral_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (0:ℝ) < 2) (by norm_num : (-1:ℝ) < 1) (by norm_num : (0:ℝ) < 2)
    rw [show -((1:ℝ)+1)/2 = -1 by norm_num,show ((1:ℝ)+1)/2 = 1 by norm_num,
      Gamma_one,rpow_neg_one] at hi
    norm_num [rpow_two] at hi
    simpa only [heatLine,neg_mul] using hi
  have h' := integral_comp_abs (f:=fun x => x * heatLine x)
  have he (x : ℝ) : heatLine |x| = heatLine x := by rw [heatLine,heatLine,sq_abs]
  simp_rw [he,h] at h'
  exact h'.trans (by norm_num)

theorem smoothingDensity_prod (x : Ambient d) :
    smoothingDensity x = heatPrefactor d * ∏ j, heatLine (x j) := by
  rw [smoothingDensity_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum,Real.exp_sum]
  simp only [Real.norm_eq_abs,sq_abs,heatLine]

theorem smoothingDensity_abs_coord (i : Fin d) :
    ∫ x : Ambient d, |x i| * smoothingDensity x = (1/2)/√(π/2) := by
  let f (j : Fin d) (x : ℝ) := if j = i then |x| * heatLine x else heatLine x
  have he (x : Ambient d) : |x i| * smoothingDensity x = heatPrefactor d * ∏ j, f j (x j) := by
    rw [smoothingDensity_prod,mul_left_comm,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => f j (x j)) (Finset.mem_univ i),
      ← mul_assoc |x i|,show f i (x i) = _ from ite_eq_left rfl]
    refine congrArg (heatPrefactor d * ·) (congrArg (|x i| * heatLine (x i) * ·)
      (Finset.prod_congr rfl (fun j hj => ?_)))
    exact (ite_eq_right (Finset.mem_erase.mp hj).1).symm
  have h := smoothingDensity_integral d
  simp_rw [smoothingDensity_prod] at h
  rw [integral_const_mul,ambient_integral_prod (fun _ => heatLine),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),heatLine_integral] at h
  simp_rw [he]
  rw [integral_const_mul,ambient_integral_prod f,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h₁ : (∫ x, f i x) = 1/2 := by simp only [f,ite_true,heatLine_abs]
  have h₂ : (∏ j ∈ Finset.univ.erase i, ∫ x, f j x) =
      ∏ _j ∈ Finset.univ.erase i, ∫ x, heatLine x := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [f,ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [h₁,h₂,heatLine_integral,eq_div_iff (by positivity)]
  linear_combination (1/2)*h

theorem smoothingDensity_abs_dir (hd : 0 < d) {e : Ambient d} (he : ‖e‖ = 1) :
    ∫ x : Ambient d, |⟪e,x⟫_ℝ| * smoothingDensity x = (1/2)/√(π/2) := by
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨U,h⟩ := Frames.transitive ((coord_norm i).trans he.symm)
  rw [← (iso U).measurePreserving.integral_comp
    (iso U).toHomeomorph.toMeasurableEquiv.measurableEmbedding,← h]
  simp only [LinearIsometryEquiv.inner_map_map,smoothingDensity_iso,coord_inner]
  exact smoothingDensity_abs_coord i


end StrictPolya.Rows
end
end

/-! ## First derivative of the heat regularization -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set Filter
open scoped Topology
variable {d : ℕ} {Ω : Set (Ambient d)}

def densityDerivative (x : Ambient d) : Ambient d →L[ℝ] ℝ :=
  (-4 * smoothingDensity x) • InnerProductSpace.toDual ℝ (Ambient d) x

theorem densityDerivative_apply (x v : Ambient d) :
    densityDerivative x v = -4 * smoothingDensity x * ⟪x,v⟫_ℝ := by
  rw [densityDerivative,smul_apply,smul_eq_mul,InnerProductSpace.toDual_apply_apply]

theorem densityDerivative_continuous : Continuous (densityDerivative (d:=d)) :=
  (continuous_const.mul smoothingDensity_continuous).smul
    (InnerProductSpace.toDual ℝ (Ambient d)).continuous

theorem smoothingDensity_hasFDerivAt (x : Ambient d) :
    HasFDerivAt smoothingDensity (densityDerivative x) x := by
  have h := ((((hasFDerivAt_id (𝕜:=ℝ) x).norm_sq).const_mul (-2:ℝ)).exp).const_mul
    (heatPrefactor d)
  rw [funext (smoothingDensity_eq (d:=d))]
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp only [id_eq,smul_apply,smul_eq_mul,densityDerivative_apply,smoothingDensity_eq,
    comp_apply,id_apply,show innerSL ℝ x v = ⟪x,v⟫_ℝ from rfl]
  ring

theorem densityDerivative_bound (x : Ambient d) :
    ‖densityDerivative x‖ ≤ 4 * heatPrefactor d := by
  have h : exp (-2*‖x‖^2) * ‖x‖ ≤ 1 := by
    rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
    exact le_trans (by nlinarith only [sq_nonneg (‖x‖-1),sq_nonneg ‖x‖])
      (Real.add_one_le_exp _)
  rw [densityDerivative,norm_smul,LinearIsometryEquiv.norm_map,norm_mul,
    Real.norm_of_nonneg (smoothingDensity_pos x).le,
    Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4),smoothingDensity_eq,
    ← mul_assoc, mul_assoc (4 * heatPrefactor d)]
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (heatPrefactor_pos _).le) h

def smoothU (Ω : Set (Ambient d)) (x : Ambient d) : ℝ :=
  ∫ y in Ω, smoothingDensity (x-y)

def smoothDu (Ω : Set (Ambient d)) (x : Ambient d) : Ambient d →L[ℝ] ℝ :=
  ∫ y in Ω, densityDerivative (x-y)

theorem smoothU_mem (Ω : Set (Ambient d)) (x : Ambient d) : smoothU Ω x ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => (smoothingDensity_pos _).le),?_⟩
  have h := (smoothingDensity_integrable d).comp_sub_left x
  exact (setIntegral_le_integral h (ae_of_all _ fun _ => (smoothingDensity_pos _).le)).trans_eq
    ((integral_sub_left_eq_self smoothingDensity volume x).trans (smoothingDensity_integral d))

theorem densityDerivative_integrable (hf : volume Ω < ⊤) (x : Ambient d) :
    IntegrableOn (fun y => densityDerivative (x-y)) Ω :=
  (integrableOn_const (C := 4*heatPrefactor d) hf.ne).mono'
    (densityDerivative_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun _ => densityDerivative_bound _)

theorem smoothU_hasFDerivAt (hf : volume Ω < ⊤) (x : Ambient d) :
    HasFDerivAt (smoothU Ω) (smoothDu Ω x) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun x y => smoothingDensity (x-y)) (F':=fun x y => densityDerivative (x-y))
    (μ:=volume.restrict Ω) (bound:=fun _ => 4*heatPrefactor d)
    (univ_mem : univ ∈ 𝓝 x) (Eventually.of_forall (fun _ =>
      (smoothingDensity_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
    ((smoothingDensity_integrable d).comp_sub_left x).integrableOn
    (densityDerivative_integrable hf x).aestronglyMeasurable
    (ae_of_all _ fun _ _ _ => densityDerivative_bound _)
    (integrableOn_const hf.ne) ?_
  filter_upwards with y
  intro z _
  simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
    (smoothingDensity_hasFDerivAt (z-y)).comp z ((hasFDerivAt_id (𝕜:=ℝ) z).sub_const y)

theorem smoothU_continuous (hf : volume Ω < ⊤) : Continuous (smoothU Ω) :=
  continuous_iff_continuousAt.mpr fun x => (smoothU_hasFDerivAt hf x).continuousAt

theorem smoothDu_measurable (Ω : Set (Ambient d)) : Measurable (smoothDu Ω) :=
  (show Continuous (Function.uncurry (fun x y : Ambient d => densityDerivative (x-y))) from
    densityDerivative_continuous.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable.integral_prod_right.measurable


end StrictPolya.Rows
end
end

/-! ## Dimension-free gradient bound for the heat average -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real Set
variable {d : ℕ} {Ω : Set (Ambient d)}

theorem setIntegral_zero_mean {f : Ambient d → ℝ} (hf : Integrable f)
    (h : ∫ y, f y = 0) (hs : MeasurableSet Ω) :
    2 * ‖∫ y in Ω, f y‖ ≤ ∫ y, ‖f y‖ := by
  have hl := norm_integral_le_integral_norm (μ := volume.restrict Ω) f
  have hr := norm_integral_le_integral_norm (μ := volume.restrict Ωᶜ) f
  rw [setIntegral_compl hs hf,h,zero_sub,norm_neg] at hr
  rw [← integral_add_compl hs hf.norm,two_mul]
  exact add_le_add hl hr

theorem densityDerivative_norm {e : Ambient d} (hd : 0 < d) (he : ‖e‖ = 1) :
    ∫ x : Ambient d, ‖densityDerivative x e‖ = 2 / √(π/2) := by
  have he' (x : Ambient d) :
      ‖densityDerivative x e‖ = 4 * (|⟪e,x⟫_ℝ| * smoothingDensity x) := by
    rw [densityDerivative_apply,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (smoothingDensity_pos _),real_inner_comm]
    ring
  simp_rw [he']
  rw [integral_const_mul,smoothingDensity_abs_dir hd he]
  ring

theorem densityDerivative_zero (e : Ambient d) :
    ∫ x : Ambient d, densityDerivative x e = 0 := by
  have h := integral_neg_eq_self (fun x : Ambient d => densityDerivative x e) volume
  have he (x : Ambient d) : densityDerivative (-x) e = -densityDerivative x e := by
    rw [densityDerivative_apply,densityDerivative_apply,smoothingDensity_neg,inner_neg_left,mul_neg]
  simp_rw [he,integral_neg] at h
  linarith only [h]

theorem smoothDu_bound (hd : 0 < d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (x : Ambient d) :
    ‖smoothDu Ω x‖ ≤ 7/8 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
  intro e he
  have hm : Continuous (fun y : Ambient d => densityDerivative y e) :=
    densityDerivative_continuous.clm_apply continuous_const
  have hi : Integrable (fun y : Ambient d => densityDerivative y e) :=
    (integrable_norm_iff hm.aestronglyMeasurable).mp
      (Integrable.of_integral_ne_zero (by rw [densityDerivative_norm hd he]; positivity))
  have h₀ : (∫ y, densityDerivative (x-y) e) = 0 :=
    (integral_sub_left_eq_self (fun z => densityDerivative z e) volume x).trans
      (densityDerivative_zero e)
  have h₁ := setIntegral_zero_mean (hi.comp_sub_left x) h₀ hs
  rw [integral_sub_left_eq_self (fun z => ‖densityDerivative z e‖),
    densityDerivative_norm hd he] at h₁
  have h₂ : 2 / √(π/2) ≤ (7:ℝ)/4 := by
    have hπ : 8/7 ≤ √(π/2) := (Real.le_sqrt (by norm_num) (by positivity)).mpr
      (by linarith only [pi_gt_three])
    rw [div_le_iff₀ (by positivity)]
    linarith only [hπ]
  rw [smoothDu,ContinuousLinearMap.integral_apply (densityDerivative_integrable hf x)]
  linarith only [h₁,h₂]


end StrictPolya.Rows
end
end

/-! ## Fourier transform and mass of the smoothed indicator -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Complex
variable {d : ℕ} {Ω : Set (Ambient d)}

theorem smoothingDensity_fourier (v : Ambient d) :
    angularFourier (fun x : Ambient d => (smoothingDensity x : ℂ)) v =
      ↑(Real.exp (-1/8 * ‖v‖^2)) := by
  let C := (heatPrefactor d : ℂ) *
    ((Real.pi:ℂ) / 2) ^ ((Module.finrank ℝ (Ambient d):ℂ) / 2)
  have h (w : Ambient d) :
      angularFourier (fun x : Ambient d => (smoothingDensity x : ℂ)) w =
        C * ↑(Real.exp (-1/8 * ‖w‖^2)) := by
    have he (x : Ambient d) :
        exp (-(↑⟪x,w⟫_ℝ * I)) * ↑(smoothingDensity x) =
        (heatPrefactor d : ℂ) * exp (-2 * (‖x‖:ℂ)^2 + -I * ↑⟪w,x⟫_ℝ) := by
      rw [smoothingDensity_eq,ofReal_mul,mul_left_comm,ofReal_exp,← exp_add,
        real_inner_comm x w]
      push_cast
      congr 2
      ring
    have he' : (-I)^2 * (‖w‖:ℂ)^2 / (4 * 2) = ↑(-1/8 * ‖w‖^2 : ℝ) := by
      rw [neg_sq,I_sq]
      push_cast
      ring
    unfold angularFourier
    simp_rw [he]
    rw [integral_const_mul,
      GaussianFourier.integral_cexp_neg_mul_sq_norm_add
        (by norm_num : 0 < (2:ℂ).re) (-I) w,
      he',← ofReal_exp,← mul_assoc]
  have h₀ := h 0
  simp only [angularFourier,inner_zero_right,ofReal_zero,zero_mul,neg_zero,exp_zero,
    one_mul,integral_complex_ofReal,smoothingDensity_integral,ofReal_one,norm_zero,
    zero_pow (by decide : 2 ≠ 0),mul_zero,Real.exp_zero,mul_one] at h₀
  rw [h,← h₀,one_mul]

theorem smoothingDensity_pair (hf : volume Ω < ⊤) :
    Integrable (fun p : Ambient d × Ambient d => smoothingDensity (p.1-p.2))
      ((volume.restrict Ω).prod volume) := by
  have hc : Continuous (fun p : Ambient d × Ambient d => smoothingDensity (p.1-p.2)) :=
    smoothingDensity_continuous.comp (continuous_fst.sub continuous_snd)
  rw [integrable_prod_iff hc.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall (fun x =>
    (smoothingDensity_integrable d).comp_sub_left x),?_⟩
  have he (x : Ambient d) : ∫ y, ‖smoothingDensity (x-y)‖ = 1 := by
    simp_rw [Real.norm_of_nonneg (smoothingDensity_pos _).le]
    rw [integral_sub_left_eq_self,smoothingDensity_integral]
  simp_rw [he]
  exact integrableOn_const hf.ne

theorem smoothingDensity_joint (hf : volume Ω < ⊤) :
    Integrable (fun p : Ambient d × Ambient d => smoothingDensity (p.1-p.2))
      (volume.prod (volume.restrict Ω)) := by
  apply (smoothingDensity_pair hf).swap.congr
  filter_upwards with p
  dsimp only [Function.comp_apply,Prod.fst_swap,Prod.snd_swap]
  rw [← smoothingDensity_neg,neg_sub]

theorem smoothU_integrable (hf : volume Ω < ⊤) :
    Integrable (smoothU Ω) := (smoothingDensity_joint hf).integral_prod_left

theorem smoothU_integral (hf : volume Ω < ⊤) : ∫ x, smoothU Ω x = realVolume Ω := by
  unfold smoothU
  rw [integral_integral_swap (f:=fun x y => smoothingDensity (x-y)) (smoothingDensity_joint hf)]
  simp_rw [integral_sub_right_eq_self,smoothingDensity_integral]
  rw [setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem smoothU_fourier (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (v : Ambient d) :
    angularFourier (fun x => (smoothU Ω x : ℂ)) v =
      domainFourierIndicator Ω v * ↑(Real.exp (-1/8 * ‖v‖^2)) := by
  let F (x y : Ambient d) := exp (-(↑⟪x,v⟫_ℝ * I)) * ↑(smoothingDensity (x-y))
  have hc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    have h := smoothingDensity_continuous (d:=d)
    fun_prop
  have hF : Integrable (Function.uncurry F) (volume.prod (volume.restrict Ω)) := by
    refine (smoothingDensity_joint hf).mono' hc.aestronglyMeasurable ?_
    filter_upwards with p
    unfold Function.uncurry F
    rw [norm_mul,norm_exp,neg_re,mul_I_re,ofReal_im,neg_zero,neg_zero,
      Real.exp_zero,one_mul,norm_real,Real.norm_of_nonneg (smoothingDensity_pos _).le]
  have he (y : Ambient d) :
      ∫ x, F x y = exp (-(↑⟪y,v⟫_ℝ * I)) * ↑(Real.exp (-1/8 * ‖v‖^2)) := by
    rw [← smoothingDensity_fourier v,← integral_add_right_eq_self (fun x => F x y) y,
      angularFourier,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold F
    rw [add_sub_cancel_right,← mul_assoc,← exp_add,inner_add_left,ofReal_add]
    congr 2
    ring
  rw [domainFourierIndicator_eq hs,angularFourier,angularFourier]
  simp_rw [smoothU,← integral_complex_ofReal,← integral_const_mul]
  rw [integral_integral_swap hF]
  simp_rw [he]
  rw [integral_mul_const]
  have h' (x : Ambient d) :
      exp (-(↑⟪x,v⟫_ℝ * I)) * Ω.indicator (fun _ => (1:ℂ)) x =
        Ω.indicator (fun x => exp (-(↑⟪x,v⟫_ℝ * I))) x := by
    by_cases hx : x ∈ Ω <;> simp [hx]
  simp_rw [h',integral_indicator hs]


end StrictPolya.Rows
end
end

/-! ## The smoothing variance and the squared approximation error -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real
variable {d : ℕ} {Ω : Set (Ambient d)}

def smoothVariance (Ω : Set (Ambient d)) (x : Ambient d) := smoothU Ω x * (1 - smoothU Ω x)

theorem smoothVariance_nonneg (Ω : Set (Ambient d)) (x : Ambient d) :
    0 ≤ smoothVariance Ω x :=
  mul_nonneg (smoothU_mem Ω x).1 (sub_nonneg.mpr (smoothU_mem Ω x).2)

theorem smoothU_squared (hf : volume Ω < ⊤) : Integrable (fun x => smoothU Ω x ^ 2) := by
  have h := smoothU_integrable hf
  apply h.mono' (h.aestronglyMeasurable.pow 2)
  filter_upwards with x
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_of_le_one (smoothU_mem Ω x).1 (smoothU_mem Ω x).2 (by decide : (2:ℕ) ≠ 0)

theorem smoothVariance_integrable (hf : volume Ω < ⊤) : Integrable (smoothVariance Ω) := by
  have he : smoothVariance Ω = fun x => smoothU Ω x - smoothU Ω x ^ 2 := by
    funext x
    unfold smoothVariance
    ring
  rw [he]
  exact (smoothU_integrable hf).sub (smoothU_squared hf)

def smoothFilter (v : Ambient d) := exp (-1/8 * ‖v‖^2)

theorem smoothFilter_mem (v : Ambient d) : smoothFilter v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))⟩

theorem smoothFilter_sq (v : Ambient d) :
    smoothFilter v ^ 2 = exp (-(1/4) * ‖v‖^2) := by
  rw [smoothFilter,sq,← exp_add]
  congr 1
  ring

theorem smoothVariance_heat (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    phaseDensity d * ∫ x, smoothVariance Ω x = heatLoss Ω (1/4) := by
  have hi := smoothU_squared hf
  have hn : Integrable (fun x => ‖(smoothU Ω x:ℂ)‖^2) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hi
  have hu : Integrable (fun x => (smoothU Ω x:ℂ)) := (smoothU_integrable hf).ofReal
  have h := l1_l2_plancherel hu hn
  simp only [smoothU_fourier hs hf,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs] at h
  change (∫ x, smoothU Ω x ^ 2) = ∫ v, ‖domainFourierIndicator Ω v‖^2 *
    smoothFilter v ^ 2 ∂angularFrequencyMeasure d at h
  have he (x : Ambient d) : smoothVariance Ω x = smoothU Ω x - smoothU Ω x ^ 2 := by
    unfold smoothVariance
    ring
  have hi' : Integrable (fun v => ‖domainFourierIndicator Ω v‖^2 * smoothFilter v ^ 2)
      (angularFrequencyMeasure d) := by
    apply (integrable_domainFourierIndicator_sq hs hf).mono'
      (((domainFourierIndicator_continuous hs hf).norm.pow 2).mul
        ((show Continuous (smoothFilter (d:=d)) by unfold smoothFilter; fun_prop).pow 2)
        |>.aestronglyMeasurable)
    filter_upwards with v
    rw [Pi.mul_apply,Pi.pow_apply,Pi.pow_apply,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (smoothFilter_mem v).1 (smoothFilter_mem v).2)
  rw [funext he]
  rw [integral_sub (smoothU_integrable hf) hi,smoothU_integral hf,h,
    ← integral_domainFourierIndicator_sq hs hf,
    ← integral_sub (integrable_domainFourierIndicator_sq hs hf) hi',heatLoss]
  simp only [smoothFilter_sq,mul_sub,mul_one]

def smoothError (Ω : Set (Ambient d)) (x : Ambient d) : ℂ :=
  spatialIndicator Ω x - ↑(smoothU Ω x)

theorem smoothError_le (Ω : Set (Ambient d)) (x : Ambient d) : ‖smoothError Ω x‖ ≤ 1 := by
  have h := smoothU_mem Ω x
  unfold smoothError spatialIndicator
  by_cases hx : x ∈ Ω
  · rw [Set.indicator_of_mem hx,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr h.2)]
    exact sub_le_self _ h.1
  rw [Set.indicator_of_notMem hx,zero_sub,norm_neg,Complex.norm_real,Real.norm_of_nonneg h.1]
  exact h.2

theorem smoothError_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Integrable (smoothError Ω) :=
  (spatialIndicator_integrable hs hf).sub (smoothU_integrable hf).ofReal

theorem smoothError_squared (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Integrable (fun x => ‖smoothError Ω x‖^2) := by
  have h := (smoothError_integrable hs hf).norm
  apply h.mono' (h.aestronglyMeasurable.pow 2)
  filter_upwards with x
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_of_le_one (norm_nonneg _) (smoothError_le Ω x) (by decide : (2:ℕ) ≠ 0)

theorem smoothError_fourier (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (v : Ambient d) :
    angularFourier (smoothError Ω) v = domainFourierIndicator Ω v * ↑(1-smoothFilter v) := by
  unfold smoothError
  have hu : Integrable (fun x => (smoothU Ω x:ℂ)) := (smoothU_integrable hf).ofReal
  rw [angularFourier_sub (spatialIndicator_integrable hs hf) hu,smoothU_fourier hs hf,domainFourierIndicator_eq hs]
  rw [Complex.ofReal_sub,Complex.ofReal_one,mul_sub,mul_one]
  rfl

theorem smoothError_heat (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    phaseDensity d * (∫ x, ‖smoothError Ω x‖^2) ≤ heatLoss Ω (1/4) := by
  rw [l1_l2_plancherel (smoothError_integrable hs hf) (smoothError_squared hs hf),heatLoss]
  apply mul_le_mul_of_nonneg_left _ (phaseDensity_nonneg _)
  have h : Continuous (fun v => ‖angularFourier (smoothError Ω) v‖^2) := by
    simp_rw [smoothError_fourier hs hf]
    have hc := domainFourierIndicator_continuous hs hf
    unfold smoothFilter
    fun_prop
  have he (v : Ambient d) : ‖angularFourier (smoothError Ω) v‖^2 ≤
      ‖domainFourierIndicator Ω v‖^2 * (1-exp (-(1/4) * ‖v‖^2)) := by
    rw [smoothError_fourier hs hf,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      ← smoothFilter_sq]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hm := smoothFilter_mem v
    nlinarith only [hm.1,hm.2]
  have hi := integrable_heatLoss hs hf (by norm_num : (0:ℝ) ≤ 1/4)
  apply integral_mono _ hi he
  apply hi.mono' h.aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact he v


end StrictPolya.Rows
end
end

/-! ## Continuous rounding of the heat average and first-order variation -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set Real Filter
open scoped Topology

def smoothRound (x : ℝ) : ℝ := if x ≤ 1/2 then 2*x^2 else 1-2*(1-x)^2
def roundSlope (x : ℝ) : ℝ := 4 * min x (1-x)

theorem smoothRound_left {x : ℝ} (h : x ≤ 1/2) : smoothRound x = 2*x^2 := ite_eq_left h

theorem smoothRound_right {x : ℝ} (h : 1/2 ≤ x) : smoothRound x = 1-2*(1-x)^2 := by
  rcases h.eq_or_lt with rfl|h
  · norm_num [smoothRound]
  exact ite_eq_right (not_le.mpr h)

theorem smoothRound_hasDerivAt (x : ℝ) : HasDerivAt smoothRound (roundSlope x) x := by
  have hl (h : x ≤ 1/2) : HasDerivAt (fun y => 2*y^2) (roundSlope x) x := by
    apply (((hasDerivAt_id' x).pow 2).const_mul 2).congr_deriv
    rw [roundSlope,min_eq_left (by linarith only [h])]
    norm_num
    ring
  have hr (h : 1/2 ≤ x) : HasDerivAt (fun y => 1-2*(1-y)^2) (roundSlope x) x := by
    apply (((((hasDerivAt_id' x).const_sub 1).pow 2).const_mul 2).const_sub 1).congr_deriv
    rw [roundSlope,min_eq_right (by linarith only [h])]
    norm_num
    ring
  rcases lt_trichotomy x (1/2) with h|h|h
  · exact (hl h.le).congr_of_eventuallyEq
      ((gt_mem_nhds h : Iio (1/2) ∈ 𝓝 x) |>.mono fun _ h' => smoothRound_left (le_of_lt h'))
  · rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a:=(1:ℝ)/2)]
    exact ((hl h.le).hasDerivWithinAt.congr (fun _ hy => smoothRound_left hy)
      (smoothRound_left h.le)).union
        ((hr h.ge).hasDerivWithinAt.congr (fun _ hy => smoothRound_right hy)
          (smoothRound_right h.ge))
  · exact (hr h.le).congr_of_eventuallyEq
      ((lt_mem_nhds h : Ioi (1/2) ∈ 𝓝 x) |>.mono fun _ h' => smoothRound_right (le_of_lt h'))

theorem smoothRound_bounds {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    0 ≤ smoothRound x ∧ smoothRound x ≤ 1 ∧ smoothRound x ≤ 2*x^2 ∧
    1-smoothRound x ≤ 2*(1-x)^2 := by
  rcases le_total x (1/2) with hx|hx
  · rw [smoothRound_left hx]
    have h₁ := pow_le_pow_left₀ h.1 hx 2
    refine ⟨by positivity,by linarith only [h₁],le_rfl,?_⟩
    nlinarith only [sq_nonneg (2*x-1)]
  · rw [smoothRound_right hx]
    have h₁ := pow_le_pow_left₀ (sub_nonneg.mpr h.2)
      (show 1-x ≤ 1/2 by linarith only [hx]) 2
    exact ⟨by linarith only [h₁],by nlinarith only [sq_nonneg (1-x)],
      by nlinarith only [sq_nonneg (2*x-1)],by linarith⟩

theorem roundSlope_bound {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    ‖roundSlope x‖ ≤ 8 * (x*(1-x)) := by
  rw [roundSlope,Real.norm_of_nonneg (mul_nonneg (by norm_num)
    (le_min h.1 (sub_nonneg.mpr h.2)))]
  rcases le_total x (1-x) with h'|h'
  · rw [min_eq_left h']
    nlinarith only [mul_le_mul_of_nonneg_left h' h.1]
  · rw [min_eq_right h']
    nlinarith only [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h.2)]

variable {d : ℕ} {Ω : Set (Ambient d)}

def regularized (Ω : Set (Ambient d)) (x : Ambient d) := smoothRound (smoothU Ω x)
def regularizedDu (Ω : Set (Ambient d)) (x : Ambient d) :=
  roundSlope (smoothU Ω x) • smoothDu Ω x

theorem regularized_hasFDerivAt (hf : volume Ω < ⊤) (x : Ambient d) :
    HasFDerivAt (regularized Ω) (regularizedDu Ω x) x :=
  (smoothRound_hasDerivAt _).comp_hasFDerivAt x (smoothU_hasFDerivAt hf x)

theorem regularized_continuous (hf : volume Ω < ⊤) : Continuous (regularized Ω) :=
  continuous_iff_continuousAt.mpr fun x => (regularized_hasFDerivAt hf x).continuousAt

theorem regularized_integrable (hf : volume Ω < ⊤) : Integrable (regularized Ω) := by
  apply ((smoothU_squared hf).const_mul (2:ℝ)).mono'
    (regularized_continuous hf).aestronglyMeasurable
  filter_upwards with x
  obtain ⟨h₀,_,h₁,_⟩ := smoothRound_bounds (smoothU_mem Ω x)
  rw [regularized,Real.norm_of_nonneg h₀]
  exact h₁

theorem regularizedDu_measurable (hf : volume Ω < ⊤) : Measurable (regularizedDu Ω) := by
  have hc : Continuous roundSlope :=
    continuous_const.mul (continuous_id.min (continuous_const.sub continuous_id))
  exact ((hc.comp (smoothU_continuous hf)).measurable.smul (smoothDu_measurable Ω))

theorem regularizedDu_bound (hd : 0 < d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (x : Ambient d) : ‖regularizedDu Ω x‖ ≤ 7 * smoothVariance Ω x := by
  rw [regularizedDu,norm_smul]
  exact (mul_le_mul (roundSlope_bound (smoothU_mem Ω x)) (smoothDu_bound hd hs hf x)
    (norm_nonneg _) (mul_nonneg (by norm_num) (smoothVariance_nonneg Ω x))).trans_eq
      (by unfold smoothVariance; ring)

theorem regularizedDu_integrable (hd : 0 < d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Integrable (regularizedDu Ω) := by
  exact ((smoothVariance_integrable hf).const_mul (7:ℝ)).mono'
    (regularizedDu_measurable hf).aestronglyMeasurable
    (ae_of_all _ (regularizedDu_bound hd hs hf))


end StrictPolya.Rows
end
end

/-! ## Integration by parts for the Fourier transform of each directional derivative -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Complex
variable {d : ℕ} {Ω : Set (Ambient d)}

def phaseLinear (v : Ambient d) : Ambient d →L[ℝ] ℂ :=
  (-I) • Complex.ofRealCLM.comp (innerSL ℝ v)

theorem phaseLinear_apply (v x : Ambient d) :
    phaseLinear v x = -(↑⟪x,v⟫_ℝ * I) := by
  rw [phaseLinear,smul_apply,smul_eq_mul,comp_apply,Complex.ofRealCLM_apply,
    show innerSL ℝ v x = ⟪v,x⟫_ℝ from rfl,real_inner_comm]
  ring

def phaseFunction (v x : Ambient d) : ℂ := exp (phaseLinear v x)

theorem phaseFunction_hasFDerivAt (v x : Ambient d) :
    HasFDerivAt (phaseFunction v) (phaseFunction v x • phaseLinear v) x :=
  (phaseLinear v).hasFDerivAt.cexp

theorem phaseFunction_deriv (v x e : Ambient d) :
    fderiv ℝ (phaseFunction v) x e = phaseLinear v e * phaseFunction v x := by
  rw [(phaseFunction_hasFDerivAt v x).fderiv,smul_apply,smul_eq_mul,mul_comm]

theorem phaseFunction_integrable {f : Ambient d → ℂ} (hf : Integrable f) (v : Ambient d) :
    Integrable (fun x => phaseFunction v x * f x) := by
  simp only [phaseFunction,phaseLinear_apply]
  exact fourier_integrable hf v

theorem phaseFunction_integral (f : Ambient d → ℂ) (v : Ambient d) :
    ∫ x, phaseFunction v x * f x = angularFourier f v := by
  simp only [phaseFunction,phaseLinear_apply,angularFourier]

theorem derivative_fourier {f : Ambient d → ℂ} (hf : Integrable f)
    (h : Differentiable ℝ f) {e : Ambient d}
    (he : Integrable (fun x => fderiv ℝ f x e)) (v : Ambient d) :
    angularFourier (fun x => fderiv ℝ f x e) v =
      (↑⟪e,v⟫_ℝ * I) * angularFourier f v := by
  have hi := phaseFunction_integrable hf v
  have he' (x : Ambient d) : fderiv ℝ (phaseFunction v) x e * f x =
      phaseLinear v e * (phaseFunction v x * f x) := by
    rw [phaseFunction_deriv,mul_assoc]
  have h₁ : Integrable (fun x => fderiv ℝ (phaseFunction v) x e * f x) := by
    simp_rw [he']
    exact hi.const_mul _
  have h₂ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁
    (phaseFunction_integrable he v) hi
    (fun x _ => (phaseFunction_hasFDerivAt v x).differentiableAt) (fun x _ => h x)
  simp_rw [he',integral_const_mul,phaseFunction_integral,phaseLinear_apply,neg_mul,neg_neg] at h₂
  exact h₂

def smoothTransform (Ω : Set (Ambient d)) := angularFourier (fun x => (regularized Ω x:ℂ))

def directionalLoss (Ω : Set (Ambient d)) (e : Ambient d) : ℝ :=
  ∫ x, ‖regularizedDu Ω x e‖

theorem directionalLoss_nonneg (Ω : Set (Ambient d)) (e : Ambient d) :
    0 ≤ directionalLoss Ω e := integral_nonneg (fun _ => norm_nonneg _)

theorem smoothTransform_derivative (hd : 0 < d) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (e : Ambient d) :
    FourierCost (fun v => (⟪e,v⟫_ℝ:ℂ) * smoothTransform Ω v) (directionalLoss Ω e) := by
  let f (x : Ambient d) : ℂ := ↑(regularized Ω x)
  have hi : Integrable f := (regularized_integrable hf).ofReal
  have hh (x : Ambient d) : HasFDerivAt f (Complex.ofRealCLM.comp (regularizedDu Ω x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (regularized_hasFDerivAt hf x)
  have he (x : Ambient d) : fderiv ℝ f x e = ↑(regularizedDu Ω x e) := by
    rw [(hh x).fderiv,comp_apply,Complex.ofRealCLM_apply]
  have hi' : Integrable (fun x => fderiv ℝ f x e) := by
    simp_rw [he]
    exact ((regularizedDu_integrable hd hs hf).apply_continuousLinearMap e).ofReal
  have hc : FourierCost (fun v => ((⟪e,v⟫_ℝ:ℂ) * I) * smoothTransform Ω v)
      (directionalLoss Ω e) := by
    refine ⟨_,hi',derivative_fourier hi (fun x => (hh x).differentiableAt) hi',?_⟩
    simp only [he,norm_real,directionalLoss,le_refl]
  have hc' := hc.scale (-I)
  rw [norm_neg,norm_I,one_mul] at hc'
  apply hc'.congr
  intro v
  linear_combination -((⟪e,v⟫_ℝ:ℂ) * smoothTransform Ω v) * I_sq


end StrictPolya.Rows
end
end

/-! ## The nonsmooth Fourier remainder and its heat-content budget -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Frames

variable {d : ℕ} {Ω : Set (Ambient d)}

def roughTransform (Ω : Set (Ambient d)) (v : Ambient d) :=
  domainFourierIndicator Ω v - smoothTransform Ω v

def roughCost (Ω : Set (Ambient d)) := 2 * heatLoss Ω (1/4) / phaseDensity d

theorem smooth_rough_eq (Ω : Set (Ambient d)) (v : Ambient d) :
    roughTransform Ω v + smoothTransform Ω v = domainFourierIndicator Ω v :=
  sub_add_cancel _ _

theorem rough_error_bound (Ω : Set (Ambient d)) (x : Ambient d) :
    ‖spatialIndicator Ω x - (regularized Ω x:ℂ)‖ ≤ 2 * ‖smoothError Ω x‖ ^ 2 := by
  obtain ⟨h₀,h₁⟩ := smoothU_mem Ω x
  obtain ⟨h₂,h₃,h₄,h₅⟩ := smoothRound_bounds (smoothU_mem Ω x)
  unfold smoothError spatialIndicator regularized
  by_cases hx : x ∈ Ω
  · rw [Set.indicator_of_mem hx,← Complex.ofReal_one,← Complex.ofReal_sub,
      ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr h₃),Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
    exact h₅
  rw [Set.indicator_of_notMem hx,zero_sub,zero_sub,norm_neg,norm_neg,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg h₂,Real.norm_of_nonneg h₀]
  exact h₄

theorem roughTransform_cost (hd : 0 < d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    FourierCost (roughTransform Ω) (roughCost Ω) := by
  have hu : Integrable (fun x => (regularized Ω x:ℂ)) := (regularized_integrable hf).ofReal
  let f (x : Ambient d) := spatialIndicator Ω x - (regularized Ω x:ℂ)
  have hi : Integrable f := (spatialIndicator_integrable hs hf).sub hu
  refine ⟨f,hi,fun v => ?_,?_⟩
  · unfold f roughTransform smoothTransform
    rw [angularFourier_sub (spatialIndicator_integrable hs hf) hu,domainFourierIndicator_eq hs]
    rfl
  · apply (integral_mono hi.norm ((smoothError_squared hs hf).const_mul (2:ℝ))
      (rough_error_bound Ω)).trans
    rw [integral_const_mul,roughCost,le_div_iff₀ (phaseDensity_pos hd)]
    linarith only [smoothError_heat hs hf]

theorem roughCost_mul (hd : 0 < d) (Ω : Set (Ambient d)) :
    phaseDensity d * roughCost Ω = 2 * heatLoss Ω (1/4) := by
  rw [roughCost,mul_div_cancel₀ _ (phaseDensity_pos hd).ne']

theorem roughCost_frame (U : Frame d) (Ω : Set (Ambient d)) :
    roughCost (domain U Ω) = roughCost Ω := by rw [roughCost,loss_preserved,roughCost]

theorem regularized_frame (U : Frame d) (Ω : Set (Ambient d)) :
    regularized (domain U Ω) = regularized Ω ∘ iso U := by
  have he (x : Ambient d) : smoothU (domain U Ω) x = smoothU Ω (iso U x) := by
    unfold smoothU
    refine Eq.trans ?_ ((iso U).measurePreserving.setIntegral_preimage_emb
      (iso U).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun y => smoothingDensity (iso U x - y)) Ω)
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      simp only [← map_sub,smoothingDensity_iso])
  funext x
  rw [Function.comp_apply,regularized,regularized,he]

theorem regularizedDu_frame (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (U : Frame d) (x e : Ambient d) :
    regularizedDu (domain U Ω) x e = regularizedDu Ω (iso U x) (iso U e) := by
  have h := regularized_hasFDerivAt (finite_domain U hs hf) x
  rw [regularized_frame] at h
  rw [h.unique ((regularized_hasFDerivAt hf _).comp x (iso U).hasFDerivAt)]
  rfl


end StrictPolya.Rows
end
end

/-! ## Gradient Mean -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Frames Real
variable {d : ℕ} {Ω : Set (Ambient d)} {e : Ambient d}

def gradientCost (Ω : Set (Ambient d)) (e : Ambient d) (U : Frame d) :=
  directionalLoss (domain U Ω) e

def gradientDensity (Ω : Set (Ambient d)) (e : Ambient d)
    (U : Frame d) (x : Ambient d) : ℝ :=
  |⟪iso U e,(InnerProductSpace.toDual ℝ (Ambient d)).symm (regularizedDu Ω x)⟫_ℝ|

theorem gradientDensity_eq (Ω : Set (Ambient d)) (e : Ambient d)
    (U : Frame d) (x : Ambient d) :
    gradientDensity Ω e U x = ‖regularizedDu Ω x (iso U e)‖ := by
  rw [gradientDensity,real_inner_comm,InnerProductSpace.toDual_symm_apply,Real.norm_eq_abs]

theorem gradientDensity_integrable (hd : 0 < d) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (he : ‖e‖ = 1) :
    Integrable (Function.uncurry (gradientDensity Ω e)) ((law d).prod volume) := by
  apply ((regularizedDu_integrable hd hs hf).norm.comp_snd (law d)).mono'
  · have h₁ : Continuous (fun p : Frame d × Ambient d => iso p.1 e) :=
      iso_cont.comp (continuous_fst.prodMk continuous_const)
    have h₂ : Measurable (fun p : Frame d × Ambient d =>
        (InnerProductSpace.toDual ℝ (Ambient d)).symm (regularizedDu Ω p.2)) :=
      (InnerProductSpace.toDual ℝ (Ambient d)).symm.continuous.measurable.comp
        ((regularizedDu_measurable hf).comp measurable_snd)
    exact (h₁.measurable.inner h₂).abs.aestronglyMeasurable
  filter_upwards with p
  change ‖gradientDensity Ω e p.1 p.2‖ ≤ ‖regularizedDu Ω p.2‖
  rw [gradientDensity_eq,norm_norm]
  exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map,he,mul_one])

theorem gradientCost_eq (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (U : Frame d) (e : Ambient d) : gradientCost Ω e U = ∫ x, gradientDensity Ω e U x := by
  unfold gradientCost directionalLoss
  simp_rw [regularizedDu_frame hs hf,gradientDensity_eq]
  exact (iso U).measurePreserving.integral_comp
    (iso U).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun x => ‖regularizedDu Ω x (iso U e)‖)

theorem gradientCost_integrable (hd : 0 < d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (he : ‖e‖ = 1) : Integrable (gradientCost Ω e) (law d) :=
  (gradientDensity_integrable hd hs hf he).integral_prod_left.congr
    (Filter.Eventually.of_forall fun U => (gradientCost_eq hs hf U e).symm)

theorem gradientCost_mean (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (he : ‖e‖ = 1) :
    phaseDensity d * (∫ U, gradientCost Ω e U ∂law d) ≤
      (7/√(d:ℝ)) * heatLoss Ω (1/4) := by
  have hd₀ : 0 < d := by omega
  simp_rw [gradientCost_eq hs hf]
  have hi := gradientDensity_integrable hd₀ hs hf he
  rw [integral_integral_swap hi,← smoothVariance_heat hs hf,mul_left_comm,
    ← integral_const_mul (7/√(d:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (phaseDensity_nonneg _)
  refine integral_mono hi.integral_prod_right ((smoothVariance_integrable hf).const_mul _) ?_
  intro x
  apply le_trans (mean_abs hd he ((InnerProductSpace.toDual ℝ (Ambient d)).symm
    (regularizedDu Ω x)))
  dsimp only
  rw [LinearIsometryEquiv.norm_map,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (regularizedDu_bound hd₀ hs hf x) (sqrt_nonneg _)

theorem gradientCost_bound (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (he : ‖e‖ = 1) :
    phaseDensity d * (∫ U, gradientCost Ω e U ∂law d) ≤
      0.0007 * heatLoss Ω (1/4) := by
  apply (gradientCost_mean hd hs hf he).trans
  apply mul_le_mul_of_nonneg_right _ (heatLoss_nonneg Ω (by norm_num))
  have h : 10000 ≤ √(d:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by
    norm_num
    exact_mod_cast hd)
  rw [div_le_iff₀ (by linarith only [h])]
  linarith only [h]


end StrictPolya.Rows
end
end
