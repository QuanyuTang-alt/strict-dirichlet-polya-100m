/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.AxisMass
public import StrictPolya.Geometry.OuterArc
public import StrictPolya.Geometry.RowIntegral
import Mathlib.Tactic

/-! # The joint density bound after one parabolic profile is inserted -/

/-! ## Signed-axis test functions and the other Gaussian coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {k d : ℕ} {σ c : ℝ} {i : Fin k} {w : Ambient k → ℝ}

/-- A bounded nonnegative test function on a block of coordinates, supported
in the signed interval where a head row can be nonzero. -/
structure AxisTest (i : Fin k) (σ c : ℝ) (w : Ambient k → ℝ) : Prop where
  sign : |σ| = 1
  meas : Measurable w
  bounds : ∀ z, w z ∈ Icc (0:ℝ) 1
  support : ∀ z, w z ≠ 0 → σ*z i ∈ Icc c 2.4

/-- Product of all the translated Gaussian densities except the row axis. -/
def otherGauss (i : Fin k) (a z : Ambient k) :=
  ∏ j ∈ Finset.univ.erase i, gaussDensity (z j + a j)

theorem otherGauss_pos (i : Fin k) (a z : Ambient k) : 0 < otherGauss i a z :=
  Finset.prod_pos fun _ _ => gaussDensity_pos _

theorem otherGauss_continuous (i : Fin k) (a : Ambient k) : Continuous (otherGauss i a) :=
  continuous_finsetProd (f := fun j : Fin k => fun z : Ambient k => gaussDensity (z j + a j))
    _ fun j _ => gaussDensity_continuous.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) j).add continuous_const)

theorem otherGauss_congr {a a' : Ambient k} (ha : ∀ j, j ≠ i → a j = a' j) (z : Ambient k) :
    otherGauss i a z = otherGauss i a' z :=
  Finset.prod_congr rfl fun j hj => by rw [ha j (Finset.mem_erase.mp hj).1]

theorem gaussDensity_sign (hσ : |σ| = 1) (x : ℝ) :
    gaussDensity (σ*x) = gaussDensity x := by
  rcases (abs_eq (by norm_num)).mp hσ with rfl | rfl <;> simp [gaussDensity_neg]

theorem integral_sign (hσ : |σ| = 1) (f : ℝ → ℝ) :
    (∫ x, f (σ*x)) = ∫ x, f x := by
  rcases (abs_eq (by norm_num)).mp hσ with rfl | rfl
  · simp
  · simpa using integral_neg_eq_self f volume

theorem integrable_sign (hσ : |σ| = 1) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun x => f (σ*x)) := by
  rcases (abs_eq (by norm_num)).mp hσ with rfl | rfl
  · simpa using hf
  · simpa using hf.comp_neg

theorem otherGauss_split (i : Fin k) (a : Ambient k) (hσ : |σ| = 1) (z : Ambient k) :
    (∏ j, gaussDensity (z j)) =
      gaussDensity (σ*(z-a) i + σ*a i) * otherGauss i a (z-a) := by
  rw [← mul_add, PiLp.sub_apply, sub_add_cancel, gaussDensity_sign hσ]
  simp only [otherGauss,PiLp.sub_apply,sub_add_cancel]
  exact (Finset.mul_prod_erase _ (fun j => gaussDensity (z j)) (Finset.mem_univ i)).symm

/-- Product integration for a possibly non-Gaussian signed row coordinate. -/
theorem otherGauss_integral (i : Fin k) (a : Ambient k) (hσ : |σ| = 1)
    {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun z => f (σ*z i) * otherGauss i a z) ∧
      (∫ z : Ambient k, f (σ*z i) * otherGauss i a z) = ∫ x, f x := by
  let F (j : Fin k) (x : ℝ) := if j = i then f (σ*x) else gaussDensity (x+a j)
  have hg (j : Fin k) : Integrable (F j) := by
    by_cases hj : j = i
    · simpa [F,hj] using integrable_sign hσ hf
    · simpa [F,hj] using gaussDensity_integrable.comp_add_right (a j)
  have heq (z : Ambient k) : f (σ*z i) * otherGauss i a z = ∏ j, F j (z j) := by
    rw [← Finset.mul_prod_erase _ (fun j => F j (z j)) (Finset.mem_univ i)]
    congr 1
    · simp [F]
    · exact Finset.prod_congr rfl fun j hj => by simp [F,(Finset.mem_erase.mp hj).1]
  simp_rw [heq]
  refine ⟨ambient_integrable_prod hg, ?_⟩
  rw [ambient_integral_prod F,← Finset.mul_prod_erase _ (fun j => ∫ x, F j x)
    (Finset.mem_univ i)]
  have hp : (∏ j ∈ Finset.univ.erase i, ∫ x, F j x) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp only [F,(Finset.mem_erase.mp hj).1,↓reduceIte,integral_add_right_eq_self,
      gaussDensity_integral]
  rw [hp,mul_one]
  simpa [F] using integral_sign hσ f

theorem AxisTest.integrable (hw : AxisTest i σ c w) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc c 2.4)) (a : Ambient k) :
    Integrable (fun z => w z * (f (σ*z i) * otherGauss i a z)) := by
  have hi := (otherGauss_integral i a hw.sign (hf.integrable_indicator measurableSet_Icc)).1
  apply (hi.bdd_mul hw.meas.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_of_nonneg (hw.bounds z).1).trans_le (hw.bounds z).2)).congr
  filter_upwards with z
  by_cases hz : w z = 0
  · simp [hz]
  · rw [indicator_of_mem (hw.support z hz)]

theorem AxisTest.indicator {s : Set (Ambient k)} (hσ : |σ| = 1) (hs : MeasurableSet s)
    (hx : ∀ z ∈ s, σ*z i ∈ Icc c 2.4) :
    AxisTest i σ c (s.indicator (fun _ => (1:ℝ))) := by
  refine ⟨hσ,measurable_const.indicator hs,fun z => ?_,fun z hz => ?_⟩
  · by_cases h : z ∈ s <;> simp [h]
  · exact hx z (by by_contra h; exact hz (indicator_of_notMem h _))

end StrictPolya
end
end

/-! ## Integrating families of nonnegative estimates -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {X Y B : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace B]
  {μ : Measure X} {ν : Measure Y} {β : Measure B} [SFinite μ] [SFinite ν] [SFinite β]

/-- Integrate a family of estimates and exchange both orders of integration.
Integrability of the left family is a conclusion. -/
theorem integral_average_transfer (F : B → X → ℝ) (G : B → Y → ℝ)
    (fm : Measurable (Function.uncurry F))
    (gi : Integrable (Function.uncurry G) (β.prod ν))
    {C : ℝ} (h : ∀ᵐ b ∂β, (∀ x, 0 ≤ F b x) ∧ Integrable (F b) μ ∧
      (∫ x, F b x ∂μ) ≤ C * ∫ y, G b y ∂ν) :
    Integrable (fun x => ∫ b, F b x ∂β) μ ∧
    (∫ x, (∫ b, F b x ∂β) ∂μ) ≤ C * ∫ y, (∫ b, G b y ∂β) ∂ν := by
  have hm : AEStronglyMeasurable (Function.uncurry F) (β.prod μ) := fm.aestronglyMeasurable
  have hi : Integrable (Function.uncurry F) (β.prod μ) := by
    refine (integrable_prod_iff hm).mpr ⟨h.mono (fun _ hb => hb.2.1), ?_⟩
    apply (gi.integral_prod_left.const_mul C).mono' hm.norm.integral_prod_right'
    filter_upwards [h] with b hb
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (hb.1 _)]
    exact hb.2.2
  refine ⟨hi.integral_prod_right, ?_⟩
  change (∫ x, (∫ b, Function.uncurry F (b,x) ∂β) ∂μ) ≤ C *
    ∫ y, (∫ b, Function.uncurry G (b,y) ∂β) ∂ν
  rw [← integral_prod_symm _ hi, ← integral_prod_symm _ gi, integral_prod _ hi,
    integral_prod _ gi, ← integral_const_mul]
  exact integral_mono_ae hi.integral_prod_left (gi.integral_prod_left.const_mul C)
    (h.mono fun _ hb => hb.2.2)

theorem continuousOn_indicator_measurable {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {f : Z → ℝ} {s : Set Z}
    (hc : ContinuousOn f s) (hs : MeasurableSet s) : Measurable (s.indicator f) := by
  classical
  exact hc.measurable_piecewise (continuousOn_const (c := (0:ℝ))) hs

variable {k : ℕ} {i : Fin k} {σ c : ℝ} {w : Ambient k → ℝ}

/-- Transfer all fixed-parameter estimates to the averaged coordinate
density. Only continuity on the closed rectangle is used. -/
theorem AxisTest.average (hw : AxisTest i σ c w) (a : Ambient k)
    (F : ℝ → X → ℝ) (fm : Measurable (Function.uncurry F))
    (A : ℝ → ℝ → ℝ)
    (ac : ContinuousOn (Function.uncurry A) (Icc (-1:ℝ) 1 ×ˢ Icc c 2.4))
    (ap : ∀ b ∈ Icc (-1:ℝ) 1, ∀ x ∈ Icc c 2.4, 0 ≤ A b x)
    {C : ℝ} (h : ∀ b ∈ Icc (-1:ℝ) 1, (∀ ξ, 0 ≤ F b ξ) ∧ Integrable (F b) μ ∧
      (∫ ξ, F b ξ ∂μ) ≤ C * ∫ z, w z * (A b (σ*z i) * otherGauss i a z)) :
    Integrable (fun ξ => ∫ b in Icc (-1:ℝ) 1, F b ξ) μ ∧
    (∫ ξ, (∫ b in Icc (-1:ℝ) 1, F b ξ) ∂μ) ≤
      C * ∫ z, w z * ((∫ b in Icc (-1:ℝ) 1, A b (σ*z i)) * otherGauss i a z) := by
  let I := Icc (-1:ℝ) 1
  let J := Icc c 2.4
  let K := (I ×ˢ J).indicator (Function.uncurry A)
  let G (b : ℝ) (z : Ambient k) := w z * (K (b,σ*z i) * otherGauss i a z)
  have hI : MeasurableSet I := measurableSet_Icc
  have hK : Measurable K := continuousOn_indicator_measurable ac (hI.prod measurableSet_Icc)
  have xm : Measurable (fun z : Ambient k => σ*z i) := measurable_const.mul
    (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i).measurable
  have gm : Measurable (Function.uncurry G) :=
    (hw.meas.comp measurable_snd).mul
      ((hK.comp (measurable_fst.prodMk (xm.comp measurable_snd))).mul
        ((otherGauss_continuous i a).measurable.comp measurable_snd))
  have gp (b z) : 0 ≤ G b z :=
    mul_nonneg (hw.bounds _).1 (mul_nonneg
      (indicator_nonneg (s := I ×ˢ J) (f := Function.uncurry A) (fun _ hp => ap _ hp.1 _ hp.2) _) (otherGauss_pos _ _ _).le)
  have ge (b) (hb : b ∈ I) (z) : G b z = w z * (A b (σ*z i) * otherGauss i a z) := by
    by_cases hz : w z = 0
    · simp [G,hz]
    · unfold G K
      rw [indicator_of_mem (show (b,σ*z i) ∈ I ×ˢ J from ⟨hb,hw.support z hz⟩)]
      rfl
  have gc (z) : IntegrableOn (fun b => G b z) I := by
    by_cases hz : w z = 0
    · simp [G,hz]
    · have hc : ContinuousOn (fun b => A b (σ*z i)) I :=
        ac.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hb => ⟨hb,hw.support z hz⟩)
      exact (continuousOn_const.mul (hc.mul continuousOn_const)).integrableOn_Icc.congr_fun
        (fun b hb => (ge b hb z).symm) hI
  have gavg (z) : (∫ b in I, G b z) =
      w z * ((∫ b in I, A b (σ*z i)) * otherGauss i a z) := by
    rw [← integral_mul_const, ← integral_const_mul]
    exact setIntegral_congr_fun hI (fun b hb => ge b hb z)
  have hac : ContinuousOn (fun x => ∫ b in I, A b x) J :=
    continuousOn_compact_integral (f := fun x b => A b x) isCompact_Icc
      (ac.comp continuous_swap.continuousOn (fun _ hp => ⟨hp.2,hp.1⟩))
  have gi := (integrable_prod_of_integral_le G gm gp gc
    (hw.integrable hac.integrableOn_Icc a) (fun z => (gavg z).le)).1
  have ht := integral_average_transfer F G fm gi (C := C) (by
    filter_upwards [ae_restrict_mem hI] with b hb
    simp_rw [ge b hb]
    exact h b hb)
  simp_rw [gavg] at ht
  exact ht

end StrictPolya
end
end

/-! ## Transferring a radial estimate to a signed coordinate -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
open scoped InnerProductSpace
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {d k : ℕ} {σ c : ℝ} {i : Fin k} {w : Ambient k → ℝ}

/-- Convert a one-dimensional profile estimate, uniform in a linear
functional, to a bound against arbitrary bounded tests of retained
coordinates. The row coordinate is signed and the other coordinates are
translated before the Gaussian factors are evaluated. -/
theorem AxisTest.radial (hw : AxisTest i σ c w) (hd : 100000000 ≤ d) (hk : k ≤ 1501)
    (e : Fin k → Fin d) (he : Function.Injective e) (a v : Ambient d)
    (φ : ℝ → ℝ → ℝ → ℝ)
    (pm : Measurable (fun p : ℝ × ℝ × ℝ => φ p.1 p.2.1 p.2.2))
    (pp : ∀ x ∈ Icc c 2.4, ∀ s r, 0 ≤ φ x s r)
    {A : ℝ → ℝ} (ac : ContinuousOn A (Icc c 2.4))
    (hi : ∀ x ∈ Icc c 2.4, ∀ r,
      Integrable (fun s => exp (-s) * φ x s r) ∧
      1.006 * (∫ s, exp (-s) * φ x s r) * gaussDensity (x + σ*a (e i)) ≤ A x) :
    let f (ξ : Ambient d) := w (retainCoords e ξ) *
      φ (σ*ξ (e i)) (radialGap (ξ+a)) ⟪ξ+a,v⟫_ℝ
    Integrable f (angularFrequencyMeasure d) ∧
    (∫ ξ, f ξ ∂angularFrequencyMeasure d) ≤ phaseDensity d *
      ∫ z, w z * (A (σ*z i) * otherGauss i (retainCoords e a) z) := by
  let y := retainCoords e a
  let x (z : Ambient k) := σ*(z-y) i
  let g (s : ℝ) (z : Ambient k) (r : ℝ) := w (z-y) * φ (x z) s r
  have xm : Continuous x := continuous_const.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i).comp (continuous_id.sub continuous_const))
  have gm : Measurable (fun u : ℝ × Ambient k × ℝ => g u.1 u.2.1 u.2.2) :=
    (hw.meas.comp ((measurable_fst.comp measurable_snd).sub_const y)).mul
      (pm.comp ((xm.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have gp (s z r) : 0 ≤ g s z r := by
    by_cases hz : w (z-y) = 0
    · simp [g,hz]
    · exact mul_nonneg (hw.bounds _).1 (pp _ (hw.support _ hz) s r)
  have gi (z r) : Integrable (fun s => exp (-s) * g s z r) := by
    by_cases hz : w (z-y) = 0
    · simp [g,hz]
    · apply ((hi (x z) (hw.support _ hz) r).1.const_mul (w (z-y))).congr
      exact ae_of_all _ fun _ => mul_left_comm _ _ _
  let H (z : Ambient k) := w z * (A (σ*z i) * otherGauss i y z)
  have Hpos (z) : 0 ≤ H z := by
    by_cases hz : w z = 0
    · simp [H,hz]
    · have hs := hw.support z hz
      have hap := (hi _ hs 0).2
      exact mul_nonneg (hw.bounds _).1 (mul_nonneg
        ((mul_nonneg (mul_nonneg (by norm_num)
          (integral_nonneg fun s => mul_nonneg (exp_pos _).le (pp _ hs s 0)))
          (gaussDensity_pos _).le).trans hap) (otherGauss_pos _ _ _).le)
  have Hhi : Integrable H := hw.integrable ac.integrableOn_Icc y
  have hle (z : Ambient k) (r : ℝ) :
      (∫ s, exp (-s) * g s z r) * (∏ j, gaussDensity (z j)) ≤ H (z-y) / 1.006 := by
    by_cases hz : w (z-y) = 0
    · simp [g,H,hz]
    · have hu := (hi (x z) (hw.support _ hz) r).2
      have huv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
        (otherGauss_pos i y (z-y)).le) (hw.bounds (z-y)).1
      rw [otherGauss_split i y hw.sign,le_div_iff₀ (by norm_num)]
      have hg (s : ℝ) : exp (-s) * g s z r = w (z-y) * (exp (-s) * φ (x z) s r) :=
        mul_left_comm _ _ _
      simp_rw [hg,integral_const_mul]
      apply le_trans _ huv
      change w (z-y) * _ * (gaussDensity (x z + σ*a (e i)) * _) * _ ≤ _
      exact le_of_eq (by ring)
  let F (ξ : Ambient d) := g (radialGap (ξ+a)) (retainCoords e (ξ+a)) ⟪ξ+a,v⟫_ℝ
  have hc : Continuous (fun ξ : Ambient d => ξ+a) := continuous_id.add continuous_const
  have hc' : Continuous (fun ξ : Ambient d =>
      (radialGap (ξ+a),retainCoords e (ξ+a),⟪ξ+a,v⟫_ℝ)) :=
    ((radialGap_continuous d).comp hc).prodMk
      (((retainCoords_continuous e).comp hc).prodMk (hc.inner (𝕜 := ℝ) (continuous_const (y := v))))
  have fm := gm.comp hc'.measurable
  change Measurable F at fm
  have h := angular_linear_translate (by omega : k + 3 < d) e he a v g gm gp gi
    ((Hhi.comp_sub_right y).div_const 1.006) hle fm (fun ξ => (abs_of_nonneg (gp (radialGap (ξ+a)) (retainCoords e (ξ+a)) ⟪ξ+a,v⟫_ℝ)).le)
  have heq (ξ : Ambient d) : retainCoords e (ξ+a)-y = retainCoords e ξ := by
    ext j
    simp [y]
  have hF : F = fun ξ => w (retainCoords e ξ) *
      φ (σ*ξ (e i)) (radialGap (ξ+a)) ⟪ξ+a,v⟫_ℝ := by
    funext ξ
    simp only [F,g,x,heq,retainCoords_apply]
  rw [hF] at h
  refine ⟨h.1,h.2.trans ?_⟩
  rw [integral_div, integral_sub_right_eq_self]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_radialLoss_head_extra hd (by omega : k+1 ≤ 1502)).le
      (phaseDensity_nonneg d)) (div_nonneg (integral_nonneg Hpos) (by norm_num)))
  change _ ≤ phaseDensity d * ∫ z, H z
  exact le_of_eq (by ring)

end StrictPolya
end
end

/-! ## One-coordinate real translations and radial kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
open scoped InnerProductSpace
set_option maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

variable {d k : ℕ} {σ t T c δ b x : ℝ}

/-- Shift obtained by adding the main averaging variable to its own axis. -/
def axisShift (ρ : Ambient d) (j : Fin d) (σ t b : ℝ) : Ambient d :=
  ρ + EuclideanSpace.single j (σ*(t*b))

theorem axisShift_continuous (ρ : Ambient d) (j : Fin d) (σ t : ℝ) :
    Continuous (axisShift ρ j σ t) := by
  apply continuous_const.add
  let f (b : ℝ) (l : Fin d) := if l = j then σ*(t*b) else 0
  have hf : Continuous f := continuous_pi fun l => by
    by_cases hl : l = j
    · simp only [f,hl,↓reduceIte]
      fun_prop
    · simp only [f,hl,↓reduceIte]
      exact continuous_const
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hf).congr ?_
  intro b
  ext l
  exact (PiLp.single_apply 2 ℝ j (σ*(t*b)) l).symm

theorem axisShift_self (hσ : |σ| = 1) (ρ : Ambient d) (j : Fin d) (t b : ℝ) :
    σ * axisShift ρ j σ t b j = t*b + σ*ρ j := by
  have hs : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  simp only [axisShift,PiLp.add_apply,EuclideanSpace.single,PiLp.single_eq_same]
  rw [mul_add,← mul_assoc,← sq,hs,one_mul,add_comm]

theorem axisShift_other (ρ : Ambient d) (j : Fin d) (σ t b : ℝ) {l : Fin d} (hl : l ≠ j) :
    axisShift ρ j σ t b l = ρ l := by
  rw [axisShift,PiLp.add_apply,EuclideanSpace.single,PiLp.single_eq_of_ne 2 hl,add_zero]

theorem axisShift_gap (hσ : |σ| = 1) (ρ ξ : Ambient d) (j : Fin d) (t b : ℝ) :
    radialGap (ξ + axisShift ρ j σ t b) = radialGap (ξ+ρ) -
      2 * (t*b) * (σ*ξ j + σ*ρ j) - (t*b)^2 := by
  have hs : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  rw [axisShift,← add_assoc,radialGap,radialGap,norm_add_sq_real,
    EuclideanSpace.inner_single_right,EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,
    sq_abs,mul_pow,hs]
  simp only [PiLp.add_apply,starRingEnd_apply,star_trivial]
  ring

/-- The contribution of a fixed point of the parabola after cancellation
of the common majorant. -/
def axisKernel (t δ b x s : ℝ) : ℝ := 1 / widthRatio t *
  (parabolicWeight b * parabolicProfile t b x s / (x+t*b+δ))

theorem axisKernel_measurable {X : Type*} [MeasurableSpace X] {b x s : X → ℝ}
    (t δ : ℝ) (bm : Measurable b) (xm : Measurable x) (sm : Measurable s) :
    Measurable (fun z => axisKernel t δ (b z) (x z) (s z)) := by
  have hc (u : ℝ) : Measurable (fun z => parabolicCoeff u t (b z) (x z)) := by
    have hh : Continuous (fun u' : ℝ × ℝ => parabolicCoeff u t u'.1 u'.2) :=
      continuousOn_univ.mp (parabolicCoeff_continuous u t
        continuous_fst.continuousOn continuous_snd.continuousOn)
    have he := hh.measurable.comp (bm.prodMk xm)
    simpa only [Function.comp_def] using he
  have hp : Measurable (fun z => parabolicProfile t (b z) (x z) (s z)) := by
    have hu : Measurable (fun z => exp (-0.35 * s z)) :=
      Real.measurable_exp.comp ((measurable_const (a := (-0.35:ℝ))).mul sm)
    have hv : Measurable (fun z => exp (-2 * s z)) :=
      Real.measurable_exp.comp ((measurable_const (a := (-2:ℝ))).mul sm)
    have h := ((((measurable_const (a := (0.938:ℝ))).mul (hc 0.35)).mul hu).add
      (((measurable_const (a := (0.062:ℝ))).mul (hc 2)).mul hv)).inv
    simpa only [parabolicProfile,mixedProfile, Pi.add_def,Pi.mul_def,Pi.inv_def] using h
  have h := (measurable_const (a := 1 / widthRatio t)).mul
    (((parabolicWeight_continuous.measurable.comp bm).mul hp).div
      ((xm.add ((measurable_const (a := t)).mul bm)).add_const δ))
  simpa only [axisKernel,Function.comp_def,Pi.mul_def,Pi.add_def,Pi.div_def] using h

theorem HeadData.axisKernel_nonneg (h : HeadData t T c) (hδ : -0.00025 ≤ δ)
    (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1) (s : ℝ) : 0 ≤ axisKernel t δ b x s :=
  mul_nonneg (one_div_pos.mpr h.widthRatio_pos).le
    (div_nonneg (mul_nonneg (parabolicWeight_nonneg hb) (h.profile_pos hx hb s).le)
      (h.translated_pos hx.1 hb hδ).le)

theorem headWeight_kernel (t x δ : ℝ) (S : ℝ → ℝ) :
    headWeight t x δ 1 S = ∫ b in Icc (-1:ℝ) 1, axisKernel t δ b x (S b) := by
  simp only [axisKernel,headWeight,mul_one,integral_const_mul]

theorem headWeight_cancel (t x δ M : ℝ) (hM : M ≠ 0) (S : ℝ → ℝ) :
    headWeight t x δ M S * M = headWeight t x δ 1 S := by
  rw [headWeight,mul_assoc,← integral_mul_const,headWeight]
  simp_rw [mul_one, div_mul_eq_div_div,div_mul_cancel₀ _ hM]

theorem HeadData.axisKernel_integral (h : HeadData t T c) (δ : ℝ)
    (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1) :
    Integrable (fun s => exp (-s) * axisKernel t δ b x s) ∧
    (∫ s, exp (-s) * axisKernel t δ b x s) =
      1 / widthRatio t * (parabolicWeight b * parabolicIntegral 1 t b x / (x+t*b+δ)) := by
  have hp : Integrable (fun s => exp (-s) * parabolicProfile t b x s) := by
    simpa only [parabolicProfile,pow_one] using mixedProfile_integrable (.inl rfl)
      (mul_pos (by norm_num : (0:ℝ) < 0.938) (h.coeff_slow hx hb))
      (mul_pos (by norm_num : (0:ℝ) < 0.062) (h.coeff_fast hx hb))
  have he (s) : exp (-s) * axisKernel t δ b x s =
      1 / widthRatio t * (parabolicWeight b * (exp (-s) * parabolicProfile t b x s) /
        (x+t*b+δ)) := by unfold axisKernel; ring
  simp_rw [he]
  refine ⟨((hp.const_mul _).div_const _).const_mul _, ?_⟩
  rw [integral_const_mul,integral_div,integral_const_mul]
  simp only [parabolicIntegral,profileIntegral,parabolicProfile,pow_one]

end StrictPolya
end
end

/-! ## Axis Domination -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable {d k : ℕ} {σ t T c δ b x : ℝ} {i : Fin k} {w : Ambient k → ℝ}

theorem HeadData.axisKernel_bound (h : HeadData t T c) (hδ : -0.00025 ≤ δ)
    (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1) :
    1.006 * (∫ s, exp (-s) * axisKernel t δ b x s) * gaussDensity (x+t*b+δ) ≤
      axisIntegrand t b x / widthRatio t := by
  have hp := h.parabolicIntegral_pos (.inl rfl) hx hb
  have hw := parabolicWeight_nonneg hb
  have hy : 0 < x+t*b-0.00025 := h.translated_pos hx.1 hb le_rfl
  have hg := gaussDensity_div_antitone hy
    (by linarith only [hδ] : x+t*b-0.00025 ≤ x+t*b+δ)
  rw [(h.axisKernel_integral δ hx hb).2]
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (show 0 ≤ parabolicWeight b *
      (1.006 * parabolicIntegral 1 t b x) by positivity)) h.widthRatio_pos.le)
  exact le_of_eq (by ring)

theorem HeadData.axisKernel_mixture (h : HeadData t T c) (hδ : -0.00025 ≤ δ)
    (hx : x ∈ Icc c 2.4) (hb : b ∈ Icc (-1:ℝ) 1) :
    1.006 * (∫ s, exp (-s) * axisKernel t δ b x s) * gaussDensity (x+t*b+δ) ≤
      axisMixture t c b * gaussDensity (x+t*b+δ) / widthRatio t := by
  have hp := h.parabolicIntegral_pos (.inl rfl) hx hb
  have hw := parabolicWeight_nonneg hb
  have hy : 0 < c+t*b-0.00025 := h.translated_pos le_rfl hb le_rfl
  have hu := h.parabolicIntegral_mono (.inl rfl) hx.1 ⟨hx.2,le_rfl⟩ hb
  have hn : 0 ≤ parabolicWeight b * (1.006 * parabolicIntegral 1 t b 2.4) :=
    mul_nonneg hw (mul_nonneg (by norm_num) (hp.le.trans hu))
  have hle := div_le_div₀ hn (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (by norm_num)) hw) hy
    (by linarith only [hδ,hx.1] : c+t*b-0.00025 ≤ x+t*b+δ)
  rw [(h.axisKernel_integral δ hx hb).2]
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (gaussDensity_pos _).le) h.widthRatio_pos.le)
  exact le_of_eq (by ring)

/-- The parabolic head weight with its normalizing majorant cancelled.
This agrees with the weighted integrand wherever the head row is active. -/
def headProfileMass (ρ : Ambient d) (j : Fin d) (σ t : ℝ) (ξ : Ambient d) :=
  headWeight t (σ*ξ j) (σ*ρ j) 1 (fun b => radialGap (ξ+axisShift ρ j σ t b))

theorem headProfileMass_eq (ρ : Ambient d) (j : Fin d) (σ t : ℝ) (ξ : Ambient d) :
    headProfileMass ρ j σ t ξ = ∫ b in Icc (-1:ℝ) 1,
      axisKernel t (σ*ρ j) b (σ*ξ j) (radialGap (ξ+axisShift ρ j σ t b)) :=
  headWeight_kernel _ _ _ _

theorem HeadData.headProfileMass_nonneg (h : HeadData t T c)
    {ρ ξ : Ambient d} {j : Fin d} (hδ : -0.00025 ≤ σ*ρ j) (hx : σ*ξ j ∈ Icc c 2.4) :
    0 ≤ headProfileMass ρ j σ t ξ := by
  rw [headProfileMass_eq]
  exact setIntegral_nonneg measurableSet_Icc fun _ hb => h.axisKernel_nonneg hδ hx hb _

theorem otherGauss_shift (e : Fin k → Fin d) (he : Function.Injective e)
    (i : Fin k) (ρ : Ambient d) (σ t b : ℝ) (z : Ambient k) :
    otherGauss i (retainCoords e (axisShift ρ (e i) σ t b)) z =
      otherGauss i (retainCoords e ρ) z :=
  otherGauss_congr (i := i) (a := retainCoords e (axisShift ρ (e i) σ t b))
    (a' := retainCoords e ρ) (fun l hl =>
      axisShift_other ρ (e i) σ t b (l := e l) (he.ne hl)) z

theorem AxisTest.head_bound (hw : AxisTest i σ c w) (h : HeadData t T c)
    (hd : 100000000 ≤ d) (hk : k ≤ 1501)
    (e : Fin k → Fin d) (he : Function.Injective e) (ρ : Ambient d)
    (hδ : -0.00025 ≤ σ*ρ (e i))
    (A : ℝ → ℝ → ℝ)
    (ac : ContinuousOn (Function.uncurry A) (Icc (-1:ℝ) 1 ×ˢ Icc c 2.4))
    (ap : ∀ b ∈ Icc (-1:ℝ) 1, ∀ x ∈ Icc c 2.4, 0 ≤ A b x)
    (hl : ∀ b ∈ Icc (-1:ℝ) 1, ∀ x ∈ Icc c 2.4,
      1.006 * (∫ s, exp (-s) * axisKernel t (σ*ρ (e i)) b x s) *
        gaussDensity (x+t*b+σ*ρ (e i)) ≤ A b x) :
    let f (ξ : Ambient d) := w (retainCoords e ξ) * headProfileMass ρ (e i) σ t ξ
    Integrable f (angularFrequencyMeasure d) ∧
    (∫ ξ, f ξ ∂angularFrequencyMeasure d) ≤ phaseDensity d *
      ∫ z, w z * ((∫ b in Icc (-1:ℝ) 1, A b (σ*z i)) * otherGauss i (retainCoords e ρ) z) := by
  let j := e i
  let a := axisShift ρ j σ t
  let δ := σ*ρ j
  let F (b : ℝ) (ξ : Ambient d) :=
    w (retainCoords e ξ) * axisKernel t δ b (σ*ξ j) (radialGap (ξ+a b))
  have fm : Measurable (Function.uncurry F) := by
    have hc := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable
    have hm : Measurable (fun p : ℝ × Ambient d => σ*p.2 j) :=
      measurable_const.mul (hc.comp measurable_snd)
    have hu : Continuous (fun p : ℝ × Ambient d => radialGap (p.2+a p.1)) :=
      (radialGap_continuous d).comp (continuous_snd.add
        ((axisShift_continuous ρ j σ t).comp continuous_fst))
    exact (hw.meas.comp ((retainCoords_continuous e).measurable.comp measurable_snd)).mul
      (axisKernel_measurable t δ measurable_fst hm hu.measurable)
  have fp (b) (hb : b ∈ Icc (-1:ℝ) 1) (ξ) : 0 ≤ F b ξ := by
    by_cases hz : w (retainCoords e ξ) = 0
    · simp [F,hz]
    · exact mul_nonneg (hw.bounds _).1 (h.axisKernel_nonneg hδ (hw.support _ hz) hb _)
  have ha := hw.average (μ := angularFrequencyMeasure d) (C := phaseDensity d)
    (retainCoords e ρ) F fm A ac ap (by
      intro b hb
      refine ⟨fp b hb, ?_⟩
      have hp : Measurable (fun u : ℝ × ℝ × ℝ => axisKernel t δ b u.1 u.2.1) :=
        axisKernel_measurable t δ measurable_const measurable_fst (measurable_fst.comp measurable_snd)
      have hac : ContinuousOn (A b) (Icc c 2.4) :=
        ac.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hb,hx⟩)
      have hr := hw.radial hd hk e he (a b) 0 (fun x s _ => axisKernel t δ b x s)
        hp (fun _ hx _ _ => h.axisKernel_nonneg hδ hx hb _) hac (fun x hx _ => by
          refine ⟨(h.axisKernel_integral δ hx hb).1, ?_⟩
          rw [show σ * a b (e i) = t*b + σ*ρ (e i) from axisShift_self hw.sign ρ j t b,
            ← add_assoc]
          exact hl b hb x hx)
      dsimp only [a,j] at hr
      simp_rw [otherGauss_shift e he] at hr
      exact hr)
  have heq (ξ) : (∫ b in Icc (-1:ℝ) 1, F b ξ) =
      w (retainCoords e ξ) * headProfileMass ρ (e i) σ t ξ := by
    rw [headProfileMass_eq, ← integral_const_mul]
  simp_rw [heq] at ha
  exact ha


/-- Domination of the joint density in the signed coordinate and all
other retained coordinates by the one-axis density and translated Gaussians. -/
theorem AxisTest.coordinate_domination (hw : AxisTest i σ c w) (h : HeadData t T c)
    (hd : 100000000 ≤ d) (hk : k ≤ 1501)
    (e : Fin k → Fin d) (he : Function.Injective e) (ρ : Ambient d)
    (hδ : -0.00025 ≤ σ*ρ (e i)) :
    let f (ξ : Ambient d) := w (retainCoords e ξ) * headProfileMass ρ (e i) σ t ξ
    Integrable f (angularFrequencyMeasure d) ∧
    (∫ ξ, f ξ ∂angularFrequencyMeasure d) ≤ phaseDensity d *
      ∫ z, w z * (axisDensity t (σ*z i) / widthRatio t * otherGauss i (retainCoords e ρ) z) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => axisIntegrand t p.1 p.2)
      (Icc (-1:ℝ) 1 ×ˢ Icc c 2.4) :=
    h.axisIntegrand_continuous continuous_snd.continuousOn continuous_fst.continuousOn
      (fun _ hp => hp.2) (fun _ hp => hp.1)
  have ha := hw.head_bound h hd hk e he ρ hδ (fun b x => axisIntegrand t b x / widthRatio t)
    (hc.div_const _) (fun _ hb _ hx => div_nonneg (h.axisIntegrand_nonneg hx hb)
      h.widthRatio_pos.le) (fun _ hb _ hx => h.axisKernel_bound hδ hx hb)
  simp_rw [integral_div] at ha
  exact ha

/-- A coarser domination using a mixture of ordinary translated Gaussians
on the signed axis as well. Its mixing mass is bounded by 21. -/
theorem AxisTest.coordinate_mixture (hw : AxisTest i σ c w) (h : HeadData t T c)
    (hd : 100000000 ≤ d) (hk : k ≤ 1501)
    (e : Fin k → Fin d) (he : Function.Injective e) (ρ : Ambient d)
    (hδ : -0.00025 ≤ σ*ρ (e i)) :
    let f (ξ : Ambient d) := w (retainCoords e ξ) * headProfileMass ρ (e i) σ t ξ
    Integrable f (angularFrequencyMeasure d) ∧
    (∫ ξ, f ξ ∂angularFrequencyMeasure d) ≤ phaseDensity d *
      ∫ z, w z * (((∫ b in Icc (-1:ℝ) 1, axisMixture t c b *
        gaussDensity (σ*z i+t*b+σ*ρ (e i))) / widthRatio t) * otherGauss i (retainCoords e ρ) z) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ =>
      axisMixture t c p.1 * gaussDensity (p.2+t*p.1+σ*ρ (e i)))
      (Icc (-1:ℝ) 1 ×ˢ Icc c 2.4) :=
    (h.axisMixture_continuous.comp continuous_fst.continuousOn
      (show MapsTo Prod.fst (Icc (-1:ℝ) 1 ×ˢ Icc c 2.4) _ from fun _ hp => hp.1)).mul
      (gaussDensity_continuous.comp
        (show Continuous (fun p : ℝ × ℝ => p.2+t*p.1+σ*ρ (e i)) by fun_prop)).continuousOn
  have ha := hw.head_bound h hd hk e he ρ hδ
    (fun b x => axisMixture t c b * gaussDensity (x+t*b+σ*ρ (e i)) / widthRatio t)
    (hc.div_const _) (fun _ hb _ _ => div_nonneg
      (mul_nonneg (h.axisMixture_nonneg hb) (gaussDensity_pos _).le) h.widthRatio_pos.le)
    (fun _ hb _ hx => h.axisKernel_mixture hδ hx hb)
  simp_rw [integral_div] at ha
  exact ha


end StrictPolya
end
end
