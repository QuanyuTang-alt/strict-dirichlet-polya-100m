/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Multipliers.Polynomial
public import StrictPolya.Rows.Energy

/-! # Scalar Fourier multipliers and row estimates -/

/-! ## Identification with the actual Fourier multipliers on the real interval -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Multipliers
open Rows Average
variable {d : ℕ} {i : Index (4*d)}

namespace Line
variable (p : Line i)


lemma regular_real (b : ℝ) : p.profile.regular b := by
  intro ξ
  apply complexMixture_ne_zero
  change -(p.polynomial b ξ).im ∈ _
  rw [p.polynomial_real,Complex.ofReal_im]
  norm_num

lemma value_real (b : ℝ) (ξ : carrier p.hd i) :
    p.profile.value b ξ =
      ↑(factor i ξ.val / gamma p.hd i ξ * levelProfile (p.lowered b ξ)) := by
  rw [p.amp.symbol (p.regular_real b)]
  change continuedSymbol (factor i ξ.val) (gamma p.hd i ξ) (p.polynomial b ξ) = _
  rw [continuedSymbol,p.polynomial_real,continuedProfile_real,Complex.ofReal_mul]

theorem real_axis : p.profile.RealAxis where
  reg b _ := p.regular_real b
  im b _ ξ := by rw [p.value_real,Complex.ofReal_im]
  re b hb ξ := by
    rw [p.value_real,Complex.ofReal_re]
    have hf := factor_bounds i ξ.val
    have hm := gamma_pos (hd := p.hd) (i := i) ξ
    have hs := levelProfile_pos (p.lowered b ξ)
    have ht := (strictMono_levelProfile.monotone (p.lowered_le b hb ξ))
    have hu := p.profile_le b hb ξ
    refine ⟨mul_nonneg (div_nonneg hf.1 hm.le) hs.le,?_⟩
    rw [div_mul_eq_mul_div, div_le_one hm]
    exact (mul_le_of_le_one_left hs.le hf.2).trans (by linarith only [ht,hs,hu])

def family : Family (Frequency d) := p.profile.family p.real_axis

def top (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) :=
  (p.atShift b hb).weights.rootWeight (system d) i

lemma top_nonneg (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) (ξ : Ambient d) :
    0 ≤ p.top b hb ξ :=
  mul_nonneg ((system d).output_bounds ξ i).1 (Real.sqrt_nonneg _)

theorem top_sq (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) (ξ : Ambient d) :
    p.top b hb ξ ^ 2 = factor i ξ / rowMajorant ξ * levelProfile (p.lowered b ξ) := by
  let W := (p.atShift b hb).weights
  change ((system d).output ξ i * Real.sqrt (W.Q ξ / W.Γ ξ)) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (W.ratio_bounds ξ).1]
  change (system d).output ξ i ^ 2 *
    (taper ξ * levelProfile (p.lowered b ξ) / rowMajorant ξ) = _
  unfold factor
  ring

lemma top_out (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) (ξ : Ambient d)
    (h : ξ ∉ Rows.support i) : p.top b hb ξ = 0 := by
  apply sq_eq_zero_iff.mp
  rw [p.top_sq, factor_out h,zero_div,zero_mul]

theorem realRoot_eq (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) (ξ : Ambient d) :
    extend (realRoot (carrier p.hd i) (p.profile.value b)) ξ = p.top b hb ξ := by
  by_cases hξ : ξ ∈ carrier p.hd i
  · rw [extend_mem _ hξ]
    change Real.sqrt (p.profile.value b ⟨ξ,hξ⟩).re = _
    rw [p.value_real,Complex.ofReal_re,gamma_eq]
    exact (congrArg Real.sqrt (p.top_sq b hb ξ).symm).trans
      (Real.sqrt_sq (p.top_nonneg b hb ξ))
  rw [extend_out _ hξ, p.top_out b hb ξ (mt (in_carrier p.hd) hξ)]

theorem family_apply (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) :
    p.family.T b = (p.top b hb).op := by
  change actR _ (realRoot _ (p.profile.value b)) = _
  rw [actR_eq]
  have he : realSymbol (realRoot _ (p.profile.value b)) = p.top b hb := by
    cases h₁ : realSymbol (realRoot _ (p.profile.value b)) with
    | mk f hf bf =>
      cases h₂ : p.top b hb with
      | mk g hg bg =>
        have eq : f = g := funext fun ξ => by
          have h : (realSymbol (realRoot _ (p.profile.value b))).val ξ = (p.top b hb).val ξ :=
            p.realRoot_eq b hb ξ
          rwa [h₁,h₂] at h
        subst g
        rfl
  rw [he]

end Line
end Multipliers
end StrictPolya
end
end

/-! ## The actual parabolic, semicircular, and elliptic estimates -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Multipliers
open Rows Average
variable {d : ℕ} {i : Index (4*d)}

namespace Line
variable (p : Line i)


variable {k : Fin (4*d)}

lemma raw_cont_carrier :
    Continuous (Function.uncurry (fun b (ξ : carrier p.hd i) => p.raw b ξ.val)) := by
  have hc : Continuous (fun u : ℝ × carrier p.hd i => (u.1,u.2.val)) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hh := p.raw_cont.comp hc
  exact hh

def head (p : Line (some k)) (hk : firstList k = true) (hj : (axis k).val < 1500) :
    p.profile.Head (gamma p.hd (some k)) where
  t := shiftWidth d (axis k)
  T := groupWidth (axis k)
  c := lowerEdge (axis k)
  e := signedCoord k p.ρ
  x := ⟨fun ξ => signedCoord k ξ, (signed_cont k).comp continuous_subtypeVal⟩
  S b ξ := p.raw b ξ
  data := headData_of_index d hj
  residual := p.residual_le
  coord ξ := carrier_first hk ξ.2
  majorant ξ := gamma_pos (hd := p.hd) (i := some k) ξ
  cont := p.raw_cont_carrier
  phase v _ ξ := p.polynomial_axis v ξ
  real b hb ξ := by
    change (p.polynomial (parabolicArc b) ξ).re ≤ p.raw b ξ + parabolicHeight (shiftWidth d (axis k)) b ^ 2
    rw [p.polynomial_re, ← parabola_arc,parabola_lift]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add, one_mul]
    apply add_le_add (p.lowered_le b hb ξ)
    rw [curvature, parabolicHeight]
    exact le_of_eq (by ring)

/-- The real part bound common to all three continuations off the head. -/
lemma outer_real {v : ℂ} (hv : v.re ∈ Icc (-1:ℝ) 1) (hr : curvature i * v.im^2 ≤ 0.2)
    (ξ : carrier p.hd i) :
    ∃ s, (p.profile.gap v ξ).re ≤ s + 0.2 ∧ 3 * levelProfile s ≤ gamma p.hd i ξ := by
  refine ⟨p.raw v.re ξ,?_, p.profile_le _ hv ξ⟩
  change (p.polynomial v ξ).re ≤ _
  rw [p.polynomial_re]
  exact add_le_add (p.lowered_le _ hv _) hr

lemma first (p : Line (some k)) (hk : firstList k = true) (hj : 1500 ≤ (axis k).val) :
    p.profile.Outer (gamma p.hd (some k)) 1 (0.2 * shiftWidth d (axis k)) := by
  refine ⟨right_mem_Icc.mpr zero_le_one,mul_pos (by norm_num) (shiftWidth_pos _ _),?_⟩
  intro b hb q hq ξ
  have hx := carrier_first hk ξ.2
  obtain ⟨h1,h2,h3⟩ := first_arc_bounds p.hd hj hx hb hq
  have he := p.polynomial_axis ⟨b,1*q⟩ ξ
  rw [p.residual_zero hj,add_zero,one_mul] at he
  simp only [one_mul]
  exact ⟨he.symm ▸ h2, he.symm ▸ h3,p.outer_real (v := ⟨b,q⟩) hb (by
    rw [curvature]; simpa only [mul_pow] using h1) ξ⟩

lemma first_late (p : Line (some k)) (hk : firstList k = true) (hj : 1500 ≤ (axis k).val) :
    p.profile.Outer (gamma p.hd (some k)) 1 (lateCoefficient d) := by
  have ho := p.first hk hj
  refine ⟨ho.axis,lateCoefficient_pos p.hd,?_⟩
  intro b hb q hq ξ
  obtain ⟨h₁,h₂,h₃⟩ := ho.gap b hb q hq ξ
  exact ⟨h₁,(mul_le_mul_of_nonneg_right (lateCoefficient_first p.hd _) hq.1).trans h₂,h₃⟩

lemma second (p : Line (some k)) :
    p.profile.Outer (gamma p.hd (some k)) (ellipseRatio d) (lateCoefficient d) := by
  refine ⟨Ioc_subset_Icc_self (ellipseRatio_mem p.hd),lateCoefficient_pos p.hd,?_⟩
  intro b hb q hq ξ
  obtain ⟨h1,h2,h3⟩ := second_arc_bounds (j := axis k) p.hd
    ⟨carrier_coord ξ.2, carrier_coord_upper ξ.2⟩ hb p.residual_le hq
  have he := p.polynomial_axis ⟨b,ellipseRatio d*q⟩ ξ
  rw [← mul_assoc (shiftWidth d (axis k)) (ellipseRatio d) q] at he
  exact ⟨he.symm ▸ h2, he.symm ▸ h3,p.outer_real (v := ⟨b,ellipseRatio d*q⟩) hb (by
    rw [curvature]; simpa only [mul_pow,mul_assoc] using h1) ξ⟩

lemma central (p : Line (d := d) none) :
    p.profile.Outer (gamma p.hd none) 1 (lateCoefficient d) := by
  refine ⟨right_mem_Icc.mpr zero_le_one,lateCoefficient_pos p.hd,?_⟩
  intro b hb q hq ξ
  obtain ⟨h1,h2⟩ := central_arc_bounds p.hd hq
  have he := p.polynomial_center ⟨b,q⟩ ξ
  simp only [one_mul]
  exact ⟨he.symm ▸ h1,he.symm ▸ h2,p.outer_real (v := ⟨b,q⟩) hb (by
    rw [curvature,zero_mul]; norm_num) ξ⟩

end Line
end Multipliers
end StrictPolya
end
end

/-! ## Localized cost of each of the scalar rows -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Multipliers
open Rows Average
variable {d : ℕ} {i : Index (4*d)}

namespace Line
variable (p : Line i)


def costMap {i : Index (4*d)} (p : Line i) : C(carrier p.hd i,ℝ) := by
  cases i with
  | none => exact ContinuousMap.const _ (lateWeight d)
  | some k =>
    exact if hk : firstList k = true then
      if hj : (axis k).val < 1500 then (p.head hk hj).weight
      else ContinuousMap.const _ (if (axis k).val < earlyLength d then
        earlyWeight (axis k) else lateWeight d)
      else ContinuousMap.const _ (lateWeight d)

theorem costMap_criterion :
    p.family.Criterion (actR (carrier p.hd i) p.costMap) := by
  cases i with
  | none => exact p.central.criterion p.amp p.real_axis (lateWeight_dominates p.hd)
  | some k =>
    simp only [costMap]
    split
    next hk =>
      split
      next hj => exact (p.head hk hj).criterion p.amp p.real_axis
      next hj =>
        split
        · exact (p.first hk (le_of_not_gt hj)).criterion p.amp p.real_axis
            (earlyWeight_dominates d _)
        · exact (p.first_late hk (le_of_not_gt hj)).criterion p.amp p.real_axis
            (lateWeight_dominates p.hd)
    next => exact p.second.criterion p.amp p.real_axis (lateWeight_dominates p.hd)

theorem costMap_pos (ξ : carrier p.hd i) : 0 < p.costMap ξ := by
  have hl := lt_of_lt_of_le (div_pos (by norm_num : (0:ℝ) < 100)
    (mul_pos (by norm_num) (lateCoefficient_pos p.hd))) (lateWeight_dominates p.hd)
  cases i with
  | none => exact hl
  | some k =>
    simp only [costMap]
    split
    next hk =>
      split
      next hj => exact (p.head hk hj).weight_pos ξ
      next hj =>
        split
        · exact lt_of_lt_of_le (div_pos (by norm_num : (0:ℝ) < 100)
            (by have := shiftWidth_pos d (axis k); positivity)) (earlyWeight_dominates d _)
        · exact hl
    next => exact hl

def mask (i : Index (4*d)) : RealSymbol d where
  val ξ := if ξ ∈ Rows.support i then 1 else 0
  meas := Measurable.ite (support_measurableSet i) measurable_const measurable_const
  bound := ⟨1,fun _ => by split <;> norm_num⟩

def weight : RealSymbol d := mask i * realSymbol p.costMap * mask i

theorem weight_apply (ξ : Ambient d) : p.weight ξ =
    if h : ξ ∈ Rows.support i then p.costMap ⟨ξ,in_carrier p.hd h⟩ else 0 := by
  change (if ξ ∈ Rows.support i then (1:ℝ) else 0) * extend p.costMap ξ *
    (if ξ ∈ Rows.support i then 1 else 0) = _
  split
  next h => rw [one_mul,mul_one,extend_mem _ (in_carrier p.hd h)]
  next h => rw [zero_mul,zero_mul]

theorem weight_nonneg (ξ : Ambient d) : 0 ≤ p.weight ξ := by
  rw [p.weight_apply]
  split
  · exact (p.costMap_pos _).le
  · exact le_rfl

theorem family_mask (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) :
    p.family.T b * (mask i).op = p.family.T b := by
  rw [p.family_apply b hb,← RealSymbol.op_mul]
  congr 1
  apply RealSymbol.ext
  intro ξ
  rw [RealSymbol.mul_apply]
  change _ * (if ξ ∈ Rows.support i then 1 else 0) = _
  split
  · rw [mul_one]
  next h => rw [mul_zero,p.top_out b hb ξ h]

theorem masked {z : ℂ} {c : ℝ}
    (h : p.family.Bound z (actR _ p.costMap) c) :
    p.family.Bound z p.weight.op c := by
  intro A hA sA x
  have h' := h A hA sA ((mask i).op x)
  rw [weight, RealSymbol.op_mul, RealSymbol.op_mul, ← actR_eq]
  have hs (y : Frequency d) :
      ⟪(mask i).op x,y⟫_ℂ = ⟪x,(mask i).op y⟫_ℂ := by
    simpa only [RealSymbol.adjoint_op] using adjoint_inner_left (mask i).op y x
  rw [hs] at h'
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h'
  filter_upwards [ae_shiftLaw] with b hb
  have ht (y : Frequency d) :
      ⟪(mask i).op x,p.family.T b y⟫_ℂ = ⟪x,p.family.T b y⟫_ℂ := by
    have ht' := isSelfAdjoint_iff'.mp (p.family.sa b hb)
    rw [← adjoint_inner_left, ← adjoint_inner_left (p.family.T b) y x,ht']
    exact congrArg (fun t => ⟪t,y⟫_ℂ)
      (congrArg (fun t : ScalarOp d => t x) (p.family_mask b hb))
  have he : p.family.T b ((mask i).op x) = p.family.T b x :=
    congrArg (fun t : ScalarOp d => t x) (p.family_mask b hb)
  let L := resolvent (p.family.mat A b) z
  change extract ⟪x,p.family.T b (L (p.family.T b x))⟫_ℂ =
    extract ⟪(mask i).op x,p.family.T b (L (p.family.T b ((mask i).op x)))⟫_ℂ
  rw [ht,he]

theorem criterion : p.family.Criterion p.weight.op :=
  ⟨p.costMap_criterion.1.mono (fun _ => p.masked),
    fun a ha => (p.costMap_criterion.2 a ha).mono
      (fun _ h y hy => p.masked (h y hy))⟩

end Line
end Multipliers
end StrictPolya
end
end
