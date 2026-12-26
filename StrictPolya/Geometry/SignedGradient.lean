/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.FixedGradient
public import StrictPolya.Geometry.PriorProduct
public import StrictPolya.Geometry.RowIntegral
public import StrictPolya.Geometry.SignedPointwise
import Mathlib.Tactic

/-! # Tilting and integration of the signed gradients -/

/-! ## Small translations of the retained Gaussian coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

def tilt (x : ℝ) := tiltedGaussian 0.006 x

theorem tilt_pos (x : ℝ) : 0 < tilt x := tiltedGaussian_pos _ _

theorem tilt_cont : Continuous tilt := tiltedGaussian_continuous _

theorem tilt_integrable : Integrable tilt := tiltedGaussian_integrable _

theorem tilt_upper {x u : ℝ} (hu : |u| ≤ 0.006) : gaussDensity (x+u) ≤ tilt x := by
  rw [tilt,tiltedGaussian,gaussDensity,gaussDensity,← mul_div_assoc,← exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  have he : -(x*u) ≤ |x| * 0.006 := (neg_le_abs (x*u)).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg x))
  linarith only [he,sq_nonneg u]

theorem tilt_lower (x : ℝ) : gaussDensity x ≤ tilt x := by
  simpa only [add_zero] using tilt_upper (x:=x) (u:=0) (by norm_num)

theorem tilt_total : (∫ x, tilt x) ≤ 1.0069 := by
  rw [show tilt = tiltedGaussian 0.006 from rfl,tiltedGaussian_integral]
  exact (tiltNormalizer_bounds (by norm_num)).2.trans
    ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))

theorem tilt_compact {x : ℝ} (hx : |x| ≤ 1.7) : tilt x ≤ 1.021 * gaussDensity x := by
  apply mul_le_mul_of_nonneg_right _ (gaussDensity_pos _).le
  apply (exp_le_exp.mpr (by linarith : 2*0.006*|x| ≤ 0.0204)).trans
  exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem tilt_constant : (1.0099:ℝ)^50 * 1.021^2 ≤ 1.71 := by norm_num

def packet (F : Test) (a : ℝ) := ∫ x, F x * tilt (x+a)

theorem packet_meas (F : Test) : Measurable (packet F) := by
  have hm : Measurable (fun p : ℝ × ℝ => F p.2 * tilt (p.2+p.1)) :=
    (F.meas.comp measurable_snd).mul
      (tilt_cont.measurable.comp (measurable_snd.add measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem packet_integrable (F : Test) (a : ℝ) :
    Integrable (fun x => F x * tilt (x+a)) :=
  (tilt_integrable.comp_add_right a).bdd_mul F.meas.aestronglyMeasurable
    (ae_of_all _ fun x => F.norm_le x)

theorem packet_nonneg (F : Test) (a : ℝ) : 0 ≤ packet F a :=
  integral_nonneg fun x => mul_nonneg (F.nonneg x) (tilt_pos _).le

theorem packet_le (F : Test) (a : ℝ) : packet F a ≤ 1.0099 := by
  calc
    _ ≤ ∫ x, tilt (x+a) :=
      integral_mono (packet_integrable F a) (tilt_integrable.comp_add_right a)
        (fun _ => mul_le_of_le_one_left (tilt_pos _).le (F.le_one _))
    _ ≤ _ := by rw [integral_add_right_eq_self]; exact tilt_total.trans (by norm_num)

theorem packet_residual (F : Test) (a : ℝ) : packet F a ≤ F.gauss a + 0.0069 := by
  have h := gaussDensity_integrable.comp_add_right a
  have hg : Integrable (fun x => F x * gaussDensity (x+a)) :=
    h.bdd_mul F.meas.aestronglyMeasurable (ae_of_all _ fun x => F.norm_le x)
  have ht := tilt_integrable.comp_add_right a
  have hh : Integrable (fun x => tilt (x+a) - gaussDensity (x+a)) := ht.sub h
  calc
    _ ≤ ∫ x, F x * gaussDensity (x+a) + (tilt (x+a) - gaussDensity (x+a)) := by
      apply integral_mono (packet_integrable F a) (hg.add (ht.sub h))
      intro x
      simp only [Pi.add_apply,Pi.sub_apply]
      linarith only [mul_le_of_le_one_left (sub_nonneg.mpr (tilt_lower (x+a))) (F.le_one x)]
    _ ≤ _ := by
      rw [integral_add hg hh,integral_sub ht h,integral_add_right_eq_self,
        integral_add_right_eq_self,gaussDensity_integral]
      unfold Test.gauss
      linarith only [tilt_total]

theorem packet_compact {F : Test} (hF : ∀ x, F x ≠ 0 → |x| ≤ 0.93)
    {a : ℝ} (ha : |a| ≤ 0.72025) : packet F a ≤ 1.021 * F.gauss a := by
  have hg : Integrable (fun x => F x * gaussDensity (x+a)) :=
    (gaussDensity_integrable.comp_add_right a).bdd_mul F.meas.aestronglyMeasurable
      (ae_of_all _ fun x => F.norm_le x)
  unfold Test.gauss packet
  rw [← integral_const_mul]
  apply integral_mono (packet_integrable F a) (hg.const_mul _)
  intro x
  by_cases h : F x = 0
  · simp [h]
  dsimp only
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (tilt_compact
    ((abs_add_le x a).trans (by linarith only [ha,hF x h]))) (F.nonneg _)


end SignedPrice

end StrictPolya
end
end

/-! ## Coordinate tests for tilted angular averages -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

def testSet (s : Set ℝ) (hs : MeasurableSet s) : Test where
  val := s.indicator (fun _ => 1)
  meas := measurable_const.indicator hs
  bounds := by intro x; unfold indicator; split <;> simp

theorem testSet_one {s : Set ℝ} {hs : MeasurableSet s} {x : ℝ} (hx : x ∈ s) :
    testSet s hs x = 1 := indicator_of_mem hx (fun _ => (1:ℝ))

theorem testSet_gauss {s : Set ℝ} (hs : MeasurableSet s) (a : ℝ) :
    (testSet s hs).gauss a = Early.gaussProb a s := by
  unfold Test.gauss testSet Early.gaussProb
  simp only [← indicator_mul_left _ _ (fun x => gaussDensity (x+a)),one_mul,
    integral_indicator hs]

def miss (l : Fin 50) := testSet {x | axisMiss l x} (measurableSet_axisMiss _)

def block := testSet (Icc (-0.8135:ℝ) 0.8135) measurableSet_Icc

def edgeSet := Icc (-0.8135:ℝ) (-0.8115) ∪ Icc 0.8115 0.8135

theorem edge_meas : MeasurableSet edgeSet := measurableSet_Icc.union measurableSet_Icc

def edge := testSet edgeSet edge_meas

def target (i : Step) := testSet ((fun x => orient i*x) ⁻¹' Ici 0.83)
  ((measurable_const.mul measurable_id') measurableSet_Ici)

def band (j : Step) (b : Bool) : Test where
  val x := strip b (orient j*x)
  meas := by
    cases b
    · exact earlierBand_measurable.comp (measurable_const.mul measurable_id')
    · exact currentBand_measurable.comp (measurable_const.mul measurable_id')
  bounds := by
    intro x
    refine ⟨strip_nonneg _ _,?_⟩
    cases b
    · change earlierBand _ ≤ _
      unfold earlierBand indicator
      split
      · exact (sq_le_sq.mpr ((abs_sin_le_one _).trans_eq (abs_one (α:=ℝ)).symm)).trans_eq
          (one_pow _)
      · exact zero_le_one
    · change currentBand _ ≤ _
      unfold currentBand indicator
      split
      · exact (sq_le_sq.mpr ((abs_cos_le_one _).trans_eq (abs_one (α:=ℝ)).symm)).trans_eq
          (one_pow _)
      · exact zero_le_one

theorem miss_one {l : Fin 50} {x : ℝ} (hx : axisMiss l x) : miss l x = 1 :=
  testSet_one hx

theorem block_one {x : ℝ} (hx : |x| ≤ 0.8135) : block x = 1 := testSet_one (abs_le.mp hx)

theorem edge_iff {x : ℝ} : x ∈ edgeSet ↔ |x| ∈ Icc (0.8115:ℝ) 0.8135 := by
  unfold edgeSet
  rw [mem_union,mem_Icc,mem_Icc,mem_Icc]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact or_iff_right (fun b => by linarith [b.2])
  rw [abs_of_nonpos h,or_iff_left (fun b => by linarith [b.1])]
  constructor <;> intro hu <;> constructor <;> linarith [hu.1,hu.2]

theorem edge_one {x : ℝ} (hx : |x| ∈ Icc (0.8115:ℝ) 0.8135) : edge x = 1 :=
  testSet_one (edge_iff.mpr hx)

theorem edge_compact (x : ℝ) (h : edge x ≠ 0) : |x| ≤ 0.93 :=
  by
    change edgeSet.indicator (fun _ => (1:ℝ)) x ≠ 0 at h
    exact (edge_iff.mp (mem_of_indicator_ne_zero h)).2.trans (by norm_num)

theorem target_one {x : P} (hx : x ∈ allowed i) : target i (x (ax i)) = 1 :=
  testSet_one hx.1.le

theorem band_compact (j : Step) (b : Bool) (x : ℝ) (h : band j b x ≠ 0) : |x| ≤ 0.93 := by
  have he : |orient j*x| = |x| := by rw [abs_mul,orient_abs,one_mul]
  rw [← he,abs_le]
  cases b
  · change earlierBand (orient j*x) ≠ 0 at h
    have hu := mem_of_indicator_ne_zero h
    constructor <;> linarith [hu.1,hu.2]
  · change currentBand (orient j*x) ≠ 0 at h
    have hu := mem_of_indicator_ne_zero h
    constructor <;> linarith [hu.1,hu.2]


end SignedPrice

end StrictPolya
end
end

/-! ## Gaussian estimates for strips and gate edges -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

theorem strip_cost (b : Bool) {r : ℝ → ℝ} {A : ℝ}
    (hm : Measurable r) (hp : ∀ x, 0 ≤ r x) (ha : ∀ x, 0.83 ≤ x → r x ≤ A) :
    AxisCost r (strip b) (A * 0.045001) := by
  cases b
  · have h := AxisCost.ramp_sin (a:=0.830001) (c:=0.000001) hm hp (by norm_num)
      (fun x hx => ha x ((by norm_num : (0.83:ℝ) ≤ 0.830001).trans hx.1))
    rw [show (0.830001:ℝ)+0.09+0.000001=0.920002 by norm_num,
      show (0.045:ℝ)+0.000001=0.045001 by norm_num] at h
    exact h
  · have h := AxisCost.ramp_cos (a:=0.830001) (c:=0.000001) hm hp (by norm_num)
      (fun x hx => ha x ((by norm_num : (0.83:ℝ) ≤ 0.830001-0.000001).trans hx.1))
    rw [show (0.830001:ℝ)-0.000001=0.83 by norm_num,
      show (0.830001:ℝ)+0.09=0.920001 by norm_num,
      show (0.045:ℝ)+0.000001=0.045001 by norm_num] at h
    exact h

theorem band_gauss (j : Step) (b : Bool) (a : ℝ) :
    (band j b).gauss a ≤ 0.565 * 0.045001 := by
  let r (x : ℝ) := gaussDensity (x+orient j*a)
  have hm : Measurable r :=
    gaussDensity_continuous.measurable.comp (measurable_id'.add_const _)
  have h := (strip_cost b hm (fun x => (gaussDensity_pos _).le)
    (fun _ _ => Early.gaussDensity_le_max _)).signed (orient_abs j)
  have he (x : ℝ) : r (orient j * x) = gaussDensity (x+a) := by
    rw [show r (orient j * x) = gaussDensity (orient j*(x+a)) by unfold r; rw [mul_add]]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (orient_abs j) with h|h <;>
      simp only [h,one_mul,neg_one_mul,gaussDensity_neg]
  have hh := h.2
  simp_rw [he,mul_comm (gaussDensity _)] at hh
  exact hh

theorem band_mean (j : Step) (b : Bool) {e : ℝ} (he : |e| ≤ 0.00025) :
    (∫ t : Main, (band j b).gauss (0.72*t.val+e) ∂mainLaw) ≤ 0.287 * 0.045001 := by
  rw [Test.gauss_averaged]
  have he' : |orient j*e| ≤ 0.00025 := by rwa [abs_mul,orient_abs,one_mul]
  have h := ((strip_cost b (shiftedGauss_measurable 0.72 (orient j*e))
    (shiftedGauss_nonneg _ _) (fun _ h => shiftedGauss_first_field he' h)).signed
      (orient_abs j)).2
  simp_rw [shiftedGauss_signed _ _ _ (orient_abs j),mul_comm (shiftedGauss _ _ _)] at h
  exact h

theorem edge_point {e x : ℝ} (he : |e| ≤ 0.00025) (hx : |x| ≥ 0.8115) :
    shiftedGauss 0.72 e x ≤ 0.295 := by
  have h₀ : avgDensity (0.8115-0.00025) ≤ 0.295 := by
    have h := (abs_le.mp (gaussian_local_0_83 (s:=-0.01875) (by norm_num)).1).2
    rw [show (0.8115:ℝ)-0.00025 = 0.83 + -0.01875 by norm_num]
    linarith only [h]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx
    exact (shiftedGauss_first_le he (by norm_num) hx).trans h₀
  · rw [abs_of_nonpos h] at hx
    have hu := shiftedGauss_first_le (e:=-e) (by rwa [abs_neg]) (by norm_num) hx
    rw [shiftedGauss_neg,neg_neg] at hu
    exact hu.trans h₀

theorem edge_gauss {e : ℝ} (he : |e| ≤ 0.00025) :
    (∫ t : Main, edge.gauss (0.72*t.val+e) ∂mainLaw) ≤ 2*0.002*0.295 := by
  rw [Test.gauss_averaged]
  simp only [edge,testSet,← indicator_mul_left _ _ (shiftedGauss _ _),one_mul,
    integral_indicator edge_meas]
  have h₀ : IntegrableOn (fun _ => (0.295:ℝ)) edgeSet :=
    integrableOn_const (by unfold edgeSet; finiteness)
  refine le_trans (setIntegral_mono_on (shiftedGauss_integrable _ _).integrableOn
    h₀ edge_meas (fun x hx => edge_point he (edge_iff.mp hx).1)) ?_
  have hd : Disjoint (Icc (-0.8135:ℝ) (-0.8115)) (Icc 0.8115 0.8135) :=
    disjoint_left.mpr fun _ ha hb => by linarith only [ha.2,hb.1]
  rw [edgeSet,setIntegral_union hd measurableSet_Icc (integrableOn_const (by finiteness))
      (integrableOn_const (by finiteness)),setIntegral_const,setIntegral_const,
    Real.volume_real_Icc,Real.volume_real_Icc,smul_eq_mul,smul_eq_mul]
  norm_num


end SignedPrice

end StrictPolya
end
end

/-! ## One-coordinate allowances for the tilted product -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

def average (F : Test) (e : ℝ) := ∫ b : Main, packet F (0.72*b.val+e) ∂mainLaw

theorem average_nonneg (F : Test) (e : ℝ) : 0 ≤ average F e :=
  integral_nonneg fun _ => packet_nonneg _ _

theorem average_le (F : Test) (e : ℝ) : average F e ≤ 1.0099 := by
  refine (integral_mono_of_nonneg (ae_of_all mainLaw (fun b =>
    packet_nonneg F (0.72*b.val+e))) (integrable_const (1.0099:ℝ))
    (ae_of_all _ (fun b => packet_le _ _))).trans_eq ?_
  simp

theorem gauss_integrable (F : Test) (e : ℝ) :
    Integrable (fun b : Main => F.gauss (0.72*b.val+e)) mainLaw := by
  refine (integrable_const (1:ℝ)).mono'
    (F.gauss_meas.comp ((measurable_const.mul measurable_subtypeVal).add_const e)).aestronglyMeasurable
    (ae_of_all _ (fun b => ?_))
  rw [Real.norm_of_nonneg (F.gauss_nonneg _)]
  exact F.gauss_le_one _

theorem average_compact {F : Test} (hF : ∀ x, F x ≠ 0 → |x| ≤ 0.93)
    {e : ℝ} (he : |e| ≤ 0.00025) :
    average F e ≤ 1.021 * ∫ b : Main, F.gauss (0.72*b.val+e) ∂mainLaw := by
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ (fun _ => packet_nonneg _ _))
    ((gauss_integrable F e).const_mul _)
  filter_upwards with b
  apply packet_compact hF
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.72)]
  linarith only [he,abs_le.mpr b.property]

theorem average_residual (F : Test) {e A : ℝ} (ha : 0.7 ≤ A)
    (hg : (∫ b : Main, F.gauss (0.72*b.val+e) ∂mainLaw) ≤ A) :
    average F e ≤ 1.0099 * A := by
  refine (integral_mono_of_nonneg (ae_of_all mainLaw (fun b => packet_nonneg F (0.72*b.val+e)))
    ((gauss_integrable F e).add (integrable_const (0.0069:ℝ))) (ae_of_all _ fun b =>
      packet_residual _ _)).trans ?_
  simp only [Pi.add_apply,integral_add (gauss_integrable F e) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  linarith only [hg,ha]

theorem average_miss (l : Fin 50) {e : ℝ} (he : |e| ≤ 0.00025) :
    average (miss l) e ≤ 1.0099 * 0.7935 := by
  apply average_residual _ (by norm_num)
  rw [Test.gauss_averaged]
  simp only [miss,testSet,← indicator_mul_left _ _ (shiftedGauss _ _),one_mul,
    integral_indicator (measurableSet_axisMiss _)]
  have h := shiftedGauss_miss (d:=100000000) le_rfl l.val he
  rwa [shiftWidth,ite_eq_left l.isLt,missProb,ite_eq_left l.isLt,enlargedMiss_zero] at h

theorem average_block {e : ℝ} (he : |e| ≤ 0.00025) :
    average block e ≤ 1.0099 * 0.7343 := by
  apply average_residual _ (by norm_num)
  rw [Test.gauss_averaged]
  simp only [block,testSet,← indicator_mul_left _ _ (shiftedGauss _ _),one_mul,
    integral_indicator measurableSet_Icc]
  exact shiftedGauss_gate he

theorem average_edge {e : ℝ} (he : |e| ≤ 0.00025) :
    average edge e ≤ 1.021 * (2*0.002*0.295) :=
  (average_compact edge_compact he).trans
    (mul_le_mul_of_nonneg_left (edge_gauss he) (by norm_num))

theorem average_band (j : Step) (b : Bool) {e : ℝ} (he : |e| ≤ 0.00025) :
    average (band j b) e ≤ 1.021 * (0.287*0.045001) :=
  (average_compact (band_compact j b) he).trans
    (mul_le_mul_of_nonneg_left (band_mean j b he) (by norm_num))

theorem packet_band (j : Step) (b : Bool) {a : ℝ} (ha : |a| ≤ 0.72025) :
    packet (band j b) a ≤ 1.021 * (0.565*0.045001) :=
  (packet_compact (band_compact j b) ha).trans
    (mul_le_mul_of_nonneg_left (band_gauss j b a) (by norm_num))

theorem packet_target (i : Step) {a : ℝ} (ha : |a| ≤ 0.72025) : packet (target i) a ≤ 0.45 := by
  apply (packet_residual _ _).trans
  rw [target,testSet_gauss,Early.gaussProb_sign a (orient_abs i) measurableSet_Ici]
  have he : |orient i * a| ≤ 0.72025 := by rwa [abs_mul,orient_abs,one_mul]
  exact (add_le_add_left (Early.gaussProb_tail (by linarith only [(abs_le.mp he).1])) _).trans
    (by norm_num)


end SignedPrice

end StrictPolya
end
end

/-! ## Tilted measure on shifts and angular coordinates -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

def shift (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ω : Sample d) :=
  proj hd (Early.realShift hd (step hd i) θ ω)

def density (a x : P) := ∏ l, tilt (x l + a l)

def bundle (F : Fin 50 → Test) (x : P) := ∏ l, F l (x l)

abbrev joint (d : ℕ) := (volume : Measure P).prod (Random.law d)

def weight (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (p : P × Sample d) :=
  density (shift hd i θ p.2) p.1

def Budget (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (f : P → ℝ) (A : ℝ) :=
  IntegralCap (joint d) (fun p => f p.1 * weight hd i θ p) A

theorem shift_cont (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) : Continuous (shift hd i θ) :=
  (proj_cont hd).comp (Early.realShift_cont hd _ _)

theorem shift_cap (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ω : Sample d) (l : Fin 50) :
    |shift hd i θ ω l| ≤ 0.72025 :=
  (Early.realShift_bound hd (step hd i) θ ω (embed hd l)).trans_eq
    (shiftCap_first d l.isLt)

theorem shift_other (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (ω : Sample d)
    {l : Fin 50} (h : l ≠ ax i) : shift hd i θ ω l =
      0.72 * (ω.2 (some (embed hd l))).val + Early.jitter ω.1 (embed hd l) := by
  rw [shift,proj_apply,Early.realShift_other hd _ _ _ (by
    rw [← embed_ax]; exact (embed_injective hd).ne h)]
  change shiftWidth d (embed hd l) * _ + _ = _
  rw [shiftWidth,ite_eq_left (show (embed hd l).val < 50 from l.isLt)]
  rfl

theorem density_nonneg (a x : P) : 0 ≤ density a x :=
  Finset.prod_nonneg fun _ _ => (tilt_pos _).le

theorem density_meas {X : Type*} [MeasurableSpace X] {a x : X → P}
    (ha : Measurable a) (hx : Measurable x) : Measurable (fun z => density (a z) (x z)) := by
  refine Finset.measurable_prod _ (fun l _ => tilt_cont.measurable.comp ?_)
  have hm := (PiLp.continuous_apply 2 (fun _ : Fin 50 => ℝ) l).measurable
  exact (hm.comp hx).add (hm.comp ha)

theorem weight_nonneg (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (p : P × Sample d) :
    0 ≤ weight hd i θ p := density_nonneg _ _

theorem weight_meas (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) :
    Measurable (weight hd i θ) :=
  density_meas ((shift_cont hd i θ).measurable.comp measurable_snd) measurable_fst

theorem bundle_meas (F : Fin 50 → Test) : Measurable (bundle F) :=
  Finset.measurable_prod _ fun l _ => (F l).meas.comp (PiLp.continuous_apply _ _ l).measurable

theorem bundle_nonneg (F : Fin 50 → Test) (x : P) : 0 ≤ bundle F x :=
  Finset.prod_nonneg fun _ _ => Test.nonneg _ _

theorem density_integrable (a : P) : Integrable (density a) :=
  ambient_integrable_prod (f:=fun l (x : ℝ) => tilt (x+a l))
    (fun _ => tilt_integrable.comp_add_right _)

theorem bundle_integrable (F : Fin 50 → Test) (a : P) :
    Integrable (fun x => bundle F x * density a x) := by
  simp only [bundle,density,← Finset.prod_mul_distrib]
  exact ambient_integrable_prod (f:=fun l (x : ℝ) => F l x * tilt (x+a l))
    (fun l => packet_integrable _ _)

theorem bundle_integral (F : Fin 50 → Test) (a : P) :
    (∫ x, bundle F x * density a x) = ∏ l, packet (F l) (a l) := by
  simp only [bundle,density,← Finset.prod_mul_distrib]
  exact ambient_integral_prod (fun l (x : ℝ) => F l x * tilt (x+a l))

namespace Budget

variable {hd : 100000000 ≤ d} {θ : ℝ} {f g : P → ℝ} {A B : ℝ}

theorem add (hf : Budget hd i θ f A) (hg : Budget hd i θ g B) :
    Budget hd i θ (fun x => f x + g x) (A+B) := by
  simp only [Budget,add_mul]
  exact IntegralCap.add hf hg

theorem scale (hf : Budget hd i θ f A) (h : 0 ≤ B) :
    Budget hd i θ (fun x => B * f x) (B*A) := by
  simp only [Budget,mul_assoc]
  exact IntegralCap.const_mul hf h

theorem le (hf : Budget hd i θ f A) (h : A ≤ B) : Budget hd i θ f B :=
  IntegralCap.mono hf h

theorem mono (hg : Budget hd i θ g A) (hm : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (h : ∀ᵐ x, f x ≤ g x) : Budget hd i θ f A := by
  refine IntegralCap.dominate hg
    ((hm.comp measurable_fst).mul (weight_meas hd i θ)).aestronglyMeasurable
    (ae_of_all _ fun _ => mul_nonneg (hp _) (weight_nonneg _ _ _ _)) ?_
  exact (Measure.quasiMeasurePreserving_fst.ae h).mono fun p h' =>
    mul_le_mul_of_nonneg_right h' (weight_nonneg _ _ _ _)

end Budget


end SignedPrice

end StrictPolya
end
end

/-! ## Product bounds after averaging the other signed main variables -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

def Allowance (i : Step) (l : Fin 50) (F : Test) (A : ℝ) :=
  if l = ax i then ∀ a, |a| ≤ 0.72025 → packet F a ≤ A
  else ∀ e, |e| ≤ 0.00025 → average F e ≤ A

def profile (F : Fin 50 → Test) (a : P) := ∏ l, packet (F l) (a l)

theorem profile_nonneg (F : Fin 50 → Test) (a : P) : 0 ≤ profile F a :=
  Finset.prod_nonneg fun _ _ => packet_nonneg _ _

theorem profile_integrable (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (F : Fin 50 → Test) :
    Integrable (fun ω => profile F (shift hd i θ ω)) (Random.law d) := by
  have hm : Measurable (profile F) :=
    Finset.measurable_prod _ fun l _ => (packet_meas (F l)).comp
      (PiLp.continuous_apply _ _ l).measurable
  refine (integrable_const (∏ _l : Fin 50, (1.0099:ℝ))).mono'
    (hm.comp (shift_cont hd i θ).measurable).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (profile_nonneg _ _)]
  exact Finset.prod_le_prod₀ (fun _ _ => packet_nonneg _ _) (fun _ _ => packet_le _ _)

theorem independent (hd : 100000000 ≤ d) (F : Fin 50 → Main → ℝ) :
    (∫ y : Index d → Main, ∏ l, F l (y (some (embed hd l)))
      ∂Measure.pi (fun _ => mainLaw)) = ∏ l, ∫ b, F l b ∂mainLaw := by
  have he := Early.independent_main (Finset.univ.image (embed hd))
    (fun k => F (Function.invFun (embed hd) k))
  simp_rw [Finset.prod_image (embed_injective hd).injOn,
    Function.leftInverse_invFun (embed_injective hd) _] at he
  exact he

theorem profile_mean (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (F : Fin 50 → Test)
    (A : Fin 50 → ℝ) (ha : ∀ l, Allowance i l (F l) (A l)) (u : Triples d) :
    (∫ y : Index d → Main, profile F (shift hd i θ (u,y)) ∂Measure.pi (fun _ => mainLaw))
      ≤ ∏ l, A l := by
  let G (l : Fin 50) (b : Main) := if l = ax i then A l
    else packet (F l) (0.72*b.val + Early.jitter u (embed hd l))
  have hp (l : Fin 50) (b : Main) : 0 ≤ G l b := by
    unfold G
    split
    next h =>
      have h₁ := ha l
      rw [Allowance,ite_eq_left h] at h₁
      exact (packet_nonneg _ 0).trans (h₁ 0 (by norm_num))
    · exact packet_nonneg _ _
  have hm (l : Fin 50) : Measurable (G l) := by
    by_cases h : l = ax i
    · simp only [G,ite_eq_left h]
      exact measurable_const
    · simp only [G,ite_eq_right h]
      exact (packet_meas _).comp ((measurable_const.mul measurable_subtypeVal).add_const _)
  let f (y : Index d → Main) := ∏ l, G l (y (some (embed hd l)))
  have hi : Integrable f (Measure.pi (fun _ => mainLaw)) := by
    have hf : Measurable f := Finset.measurable_prod _ fun l _ =>
      (hm l).comp (measurable_pi_apply _)
    refine (integrable_const (∏ l, max 1.0099 (A l))).mono' hf.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (show 0 ≤ f y from Finset.prod_nonneg fun _ _ => hp _ _)]
    refine Finset.prod_le_prod₀ (fun _ _ => hp _ _) ?_
    intro l _
    unfold G
    split
    · exact le_max_right _ _
    · exact (packet_le _ _).trans (le_max_left _ _)
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ (fun _ => profile_nonneg _ _)) hi ?_) ?_
  · filter_upwards with y
    apply Finset.prod_le_prod₀ (fun _ _ => packet_nonneg _ _)
    intro l _
    unfold G
    split
    next h =>
      have h₁ := ha l
      rw [Allowance,ite_eq_left h] at h₁
      exact h₁ _ (shift_cap hd _ _ _ _)
    next h => rw [shift_other hd i θ (u,y) h]
  · unfold f
    rw [independent hd G]
    refine Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => hp _ _) ?_
    intro l _
    have h₁ := ha l
    by_cases h : l = ax i
    · simp only [G,ite_eq_left h,integral_const,probReal_univ,one_smul,le_refl]
    · rw [Allowance,ite_eq_right h] at h₁
      simp only [G,ite_eq_right h]
      exact h₁ _ (Early.jitter_le _ _)

theorem bundle_budget (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) (F : Fin 50 → Test)
    (A : Fin 50 → ℝ) (ha : ∀ l, Allowance i l (F l) (A l)) :
    Budget hd i θ (bundle F) (∏ l, A l) := by
  have hi := profile_integrable hd i θ F
  have h := integrable_prod_of_integral_le (fun x ω =>
      bundle F x * density (shift hd i θ ω) x)
    ((bundle_meas F).comp measurable_fst |>.mul (weight_meas hd i θ))
    (fun x _ => mul_nonneg (bundle_nonneg _ x) (density_nonneg _ _))
    (fun _ => bundle_integrable _ _) hi (fun _ => (bundle_integral _ _).le)
  refine ⟨h.1,ae_of_all _ fun _ => mul_nonneg (bundle_nonneg _ _)
    (density_nonneg _ _),h.2.trans ?_⟩
  rw [Random.law] at hi ⊢
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (integrable_const _) (profile_mean hd i θ F A ha)).trans_eq ?_
  simp


end SignedPrice

end StrictPolya
end
end

/-! ## Product formulas for the unmarked and one-edge tests -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

def ordinary (i : Step) (l : Fin 50) : Test :=
  if l < ax i then miss l else if l = ax i then target i else Test.full

def basic (j i : Step) (b : Bool) (l : Fin 50) : Test :=
  if l < ax j then block else if l = ax j then band j b else ordinary i l

def marked (j i : Step) (b : Bool) (k l : Fin 50) : Test :=
  if l = k then edge else basic j i b l

def ordinaryRate (i : Step) (l : Fin 50) : ℝ :=
  1.0099 * (if l < ax i then 0.7935 else 1) * (if l = ax i then 0.45 else 1)

def basicRate (j i : Step) (l : Fin 50) : ℝ :=
  1.0099 * (if l < ax j then 0.7343 else 1) *
    (if ax j < l ∧ l < ax i then 0.7935 else 1) *
    (if l = ax j then 1.021 * 0.045001 * (if j=i then 0.565 else 0.287) else 1) *
    (if l = ax i then (if j=i then 1 else 0.45) else 1)

def edgeRate : ℝ := 1.021 * (2*0.002*0.295)/0.7343

def markedRate (j i : Step) (k l : Fin 50) : ℝ :=
  basicRate j i l * (if l = k then edgeRate else 1)

private theorem prod_before (a : Fin 50) (C : ℝ) :
    (∏ l : Fin 50, if l < a then C else 1) = C ^ a.val := by
  have hs : Finset.univ.filter (fun l : Fin 50 => l < a) = Finset.Iio a := by ext; simp
  rw [Finset.prod_ite,hs,Finset.prod_const,Fin.card_Iio,Finset.prod_const_one,mul_one]

private theorem prod_between (a b : Fin 50) (C : ℝ) :
    (∏ l : Fin 50, if a < l ∧ l < b then C else 1) = C ^ (b.val-a.val-1) := by
  have hs : Finset.univ.filter (fun l : Fin 50 => a < l ∧ l < b) = Finset.Ioo a b := by
    ext; simp
  rw [Finset.prod_ite,hs,Finset.prod_const,Fin.card_Ioo,Finset.prod_const_one,mul_one]

theorem ordinary_prod (i : Step) : (∏ l, ordinaryRate i l) = 1.0099^50 * U (i.val/2) := by
  unfold ordinaryRate
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,prod_before,Finset.prod_ite_eq',ite_eq_left
    (Finset.mem_univ _),U,ax_val]
  ring

theorem basic_prod (h : eligible j i) : (∏ l, basicRate j i l) =
    1.0099^50 * 1.021 * V (j.val/2) (i.val/2) := by
  unfold basicRate
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    prod_before,prod_between,Finset.prod_ite_eq',ite_eq_left (Finset.mem_univ _),
    Finset.prod_ite_eq',ite_eq_left (Finset.mem_univ _),V,ax_val,ax_val]
  rcases h with h|h
  · subst j
    simp only [ite_true,Nat.sub_self,Nat.zero_sub,pow_zero]
    ring
  · have hn : j ≠ i := by rintro rfl; exact lt_irrefl _ h
    simp only [hn,h.ne,ite_false,U]
    ring

theorem marked_prod (h : eligible j i) (k : Fin 50) : (∏ l, markedRate j i k l) =
    1.0099^50 * 1.021 * V (j.val/2) (i.val/2) * edgeRate := by
  unfold markedRate
  rw [Finset.prod_mul_distrib,basic_prod h,Finset.prod_ite_eq',ite_eq_left (Finset.mem_univ _)]

theorem ordinary_allowance (i : Step) (l : Fin 50) :
    Allowance i l (ordinary i l) (ordinaryRate i l) := by
  unfold ordinary ordinaryRate Allowance
  rcases lt_trichotomy l (ax i) with h|h|h
  · simp only [h,h.ne,ite_true,ite_false,mul_one]
    exact fun _ hu => average_miss l hu
  · subst l
    simp only [lt_self_iff_false,ite_false,ite_true,mul_one]
    exact fun _ hu => (packet_target i hu).trans (by norm_num)
  · simp only [h.not_gt,h.ne',ite_false,mul_one]
    exact fun _ _ => average_le _ _


end SignedPrice

end StrictPolya
end
end

/-! ## Integrating the three product families -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

theorem ax_le (h : eligible j i) : ax j ≤ ax i := by
  rcases eligible_iff.mp h with h|h
  · rw [h]
  · exact h.le

theorem basic_before (h : eligible j i) {l : Fin 50} (hl : l < ax j) :
    basicRate j i l = 1.0099 * 0.7343 := by
  have hi := hl.trans_le (ax_le h)
  simp [basicRate,hl,hl.not_gt,hl.ne,hi.ne]

theorem basic_after (h : eligible j i) {l : Fin 50} (hl : ax j < l) :
    basicRate j i l = ordinaryRate i l := by
  rcases eligible_iff.mp h with h|h
  · subst j
    simp [basicRate,ordinaryRate,hl,hl.not_gt,hl.ne']
  · simp [basicRate,ordinaryRate,hl,hl.not_gt,hl.ne',(step_lt h).ne]

theorem basic_allowance (h : eligible j i) (b : Bool) (l : Fin 50) :
    Allowance i l (basic j i b l) (basicRate j i l) := by
  rcases lt_trichotomy l (ax j) with h₁|h₁|h₁
  · rw [basic,ite_eq_left h₁,basic_before h h₁,Allowance,
      ite_eq_right (h₁.trans_le (ax_le h)).ne]
    exact fun _ he => average_block he
  · subst l
    rw [basic,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    rcases eligible_iff.mp h with h|h
    · subst j
      simp [Allowance,basicRate]
      intro a ha
      exact (packet_band i b ha).trans (by norm_num)
    · simp [Allowance,basicRate,h.ne,(step_lt h).ne]
      intro e he
      exact (average_band j b he).trans (by norm_num)
  · rw [basic,ite_eq_right h₁.not_gt,ite_eq_right h₁.ne',basic_after h h₁]
    exact ordinary_allowance i l

theorem marked_allowance (h : eligible j i) (b : Bool) {k : Fin 50} (hk : k < ax j)
    (l : Fin 50) : Allowance i l (marked j i b k l) (markedRate j i k l) := by
  unfold marked markedRate
  by_cases hl : l = k
  · subst l
    rw [ite_eq_left rfl,ite_eq_left rfl,basic_before h hk,Allowance,
      ite_eq_right (hk.trans_le (ax_le h)).ne]
    exact fun _ he => (average_edge he).trans (by norm_num [edgeRate])
  · rw [ite_eq_right hl,ite_eq_right hl,mul_one]
    exact basic_allowance h b l

theorem ordinary_budget (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) :
    Budget hd i θ (bundle (ordinary i)) (1.71 * U (i.val/2)) := by
  apply (bundle_budget hd i θ _ _ (ordinary_allowance i)).le
  rw [ordinary_prod]
  exact mul_le_mul_of_nonneg_right (by norm_num) (U_nonneg _)

theorem basic_budget (hd : 100000000 ≤ d) (h : eligible j i) (θ : ℝ) (b : Bool) :
    Budget hd i θ (bundle (basic j i b)) (1.71 * V (j.val/2) (i.val/2)) := by
  apply (bundle_budget hd i θ _ _ (basic_allowance h b)).le
  rw [basic_prod h]
  exact mul_le_mul_of_nonneg_right (by norm_num) (V_nonneg _ _)

theorem marked_budget (hd : 100000000 ≤ d) (h : eligible j i) (θ : ℝ) (b : Bool)
    {k : Fin 50} (hk : k < ax j) : Budget hd i θ (bundle (marked j i b k))
      (1.71 * V (j.val/2) (i.val/2) * (2*0.002*0.295/0.7343)) := by
  apply (bundle_budget hd i θ _ _ (marked_allowance h b hk)).le
  rw [marked_prod h,edgeRate,mul_right_comm _ (V _ _),mul_right_comm (1.71:ℝ) (V _ _)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (V_nonneg _ _)


end SignedPrice

end StrictPolya
end
end

/-! ## Bounds on allowed angular components by product tests -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

variable {x : P}

def restrict (i : Step) (f : P → ℝ) := (allowed i).indicator f

theorem restrict_meas (i : Step) {f : P → ℝ} (hf : Measurable f) :
    Measurable (restrict i f) := hf.indicator (allowed_meas i)

theorem restrict_nonneg (i : Step) {f : P → ℝ} (hf : ∀ x, 0 ≤ f x) (x : P) :
    0 ≤ restrict i f x := indicator_nonneg (fun y _ => hf y) x

theorem ordinary_one (hx : x ∈ allowed i) (l : Fin 50) : ordinary i l (x l) = 1 := by
  rw [ordinary]
  split
  next h => exact miss_one (hx.2 l h)
  split
  next h => subst l; exact target_one hx
  · rfl

theorem ordinary_eq (hx : x ∈ allowed i) : bundle (ordinary i) x = 1 :=
  Finset.prod_eq_one fun l _ => ordinary_one hx l

theorem basic_one (hx : x ∈ allowed i) (b : Bool) (hg : ∀ l < ax j, |x l| ≤ 0.8135)
    {l : Fin 50} (hl : l ≠ ax j) : basic j i b l (x l) = 1 := by
  rw [basic,ite_eq_right hl]
  split
  next h => exact block_one (hg l h)
  · exact ordinary_one hx l

theorem basic_eq (hx : x ∈ allowed i) (b : Bool) (hg : ∀ l < ax j, |x l| ≤ 0.8135) :
    bundle (basic j i b) x = strip b (coord j x) := by
  rw [bundle,Finset.prod_eq_single_of_mem (ax j) (Finset.mem_univ _)
    (fun _ _ h => basic_one hx b hg h),basic,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
  rfl

theorem marked_eq (hx : x ∈ allowed i) (b : Bool) (hg : ∀ l < ax j, |x l| ≤ 0.8135)
    {k : Fin 50} (hk : k < ax j) (he : |x k| ∈ Icc (0.8115:ℝ) 0.8135) :
    bundle (marked j i b k) x = strip b (coord j x) := by
  rw [← basic_eq hx b hg,bundle,bundle]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [marked]
  split
  next h => subst l; rw [edge_one he,basic_one hx b hg hk.ne]
  · rfl

theorem basic_le (hx : x ∈ allowed i) (j : Step) (b : Bool) :
    gate (ax j) x ^ 2 * strip b (coord j x) ≤ bundle (basic j i b) x := by
  by_cases h : gate (ax j) x = 0
  · rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact bundle_nonneg _ _
  rw [basic_eq hx b (gate_active h)]
  exact mul_le_of_le_one_left (strip_nonneg _ _)
    (pow_le_one₀ (gate_bounds _ _).1 (gate_bounds _ _).2)

theorem marked_le (hx : x ∈ allowed i) (j : Step) (b : Bool) :
    ‖gradient (gate (ax j)) x‖^2 * strip b (coord j x) ≤
      500^2 * ∑ l ∈ Finset.Iio (ax j), bundle (marked j i b l) x := by
  have hp (l : Fin 50) : 0 ≤ bundle (marked j i b l) x := bundle_nonneg _ _
  by_cases h : gradient (gate (ax j)) x = 0
  · rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun l _ => hp l))
  obtain ⟨l,hl,he⟩ := gate_grad_edge h
  have hu := Finset.single_le_sum (f:=fun l => bundle (marked j i b l) x)
    (fun l _ => hp l) (Finset.mem_Iio.mpr hl)
  rw [marked_eq hx b (gate_grad_active h) hl he] at hu
  apply mul_le_mul _ hu (strip_nonneg _ _) (sq_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using grad_le (gate_lip (ax j)) x) _


end SignedPrice

end StrictPolya
end
end

/-! ## Summing one-edge costs and estimating tilted multiplier masses -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

theorem Budget.sum {ι : Type*} {hd : 100000000 ≤ d} {θ : ℝ}
    (s : Finset ι) {f : ι → P → ℝ} {b : ι → ℝ} (h : ∀ l ∈ s, Budget hd i θ (f l) (b l)) :
    Budget hd i θ (fun x => ∑ l ∈ s, f l x) (∑ l ∈ s, b l) := by
  simp only [Budget,Finset.sum_mul]
  exact IntegralCap.sum s (f:=fun l p => f l p.1 * weight hd i θ p) h

theorem Budget.support {hd : 100000000 ≤ d} {θ : ℝ} {f g : P → ℝ} {A : ℝ}
    (hg : Budget hd i θ g A) (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) (hn : ∀ x, 0 ≤ g x)
    (h : ∀ᵐ x, x ∈ allowed i → f x ≤ g x) : Budget hd i θ (restrict i f) A := by
  refine hg.mono (restrict_meas i hm) (restrict_nonneg _ hp) ?_
  filter_upwards [h] with x hx
  rw [restrict]
  by_cases he : x ∈ allowed i
  · rw [indicator_of_mem he]
    exact hx he
  rw [indicator_of_notMem he]
  exact hn _

def gatePrice (j i : Step) :=
  1.71 * V (j.val/2) (i.val/2) * (2*((j.val/2:ℕ):ℝ)*0.295/(0.002*0.7343))

def edgeBundles (j i : Step) (x : P) :=
  500^2 * ∑ l ∈ Finset.Iio (ax j), bundle (marked j i (decide (j=i)) l) x

theorem edges_nonneg (j i : Step) (x : P) : 0 ≤ edgeBundles j i x :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => bundle_nonneg _ _)

theorem edges_budget (hd : 100000000 ≤ d) (h : eligible j i) (θ : ℝ) :
    Budget hd i θ (edgeBundles j i) (gatePrice j i) := by
  have he := Budget.sum (Finset.Iio (ax j)) (f:=fun l => bundle (marked j i (decide (j=i)) l))
    (fun _ hl => marked_budget hd h θ _ (Finset.mem_Iio.mp hl))
  apply (he.scale (by norm_num : (0:ℝ) ≤ 500^2)).le
  rw [Finset.sum_const,nsmul_eq_mul,Fin.card_Iio,ax_val,gatePrice]
  exact le_of_eq (by ring)

theorem rotation_budget (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) :
    Budget hd i θ (restrict i (fun x => rotation i x ^ 2)) (1.71 * U (i.val/2)) := by
  apply (ordinary_budget hd i θ).support
    ((rotation_lip i).continuous.measurable.pow_const _) (fun _ => sq_nonneg _)
    (bundle_nonneg _)
  exact ae_of_all _ fun x hx => (rotation_sq _ x).trans_eq (ordinary_eq hx).symm

theorem rotation_grad_budget (hd : 100000000 ≤ d) (i : Step) (θ : ℝ) :
    Budget hd i θ (restrict i (fun x => ‖gradient (rotation i) x‖^2))
      (1.71 * turnRate^2 * U (i.val/2)) := by
  have h := (ordinary_budget hd i θ).scale (sq_nonneg turnRate)
  rw [← mul_assoc,mul_comm (turnRate^2)] at h
  apply h.support ((grad_measurable _).norm.pow_const _) (fun _ => sq_nonneg _)
    (fun _ => mul_nonneg (sq_nonneg _) (bundle_nonneg _ _))
  filter_upwards with x
  intro hx
  rw [ordinary_eq hx,mul_one]
  exact rotation_grad_sq i x

theorem extension_budget (hd : 100000000 ≤ d) (h : eligible j i) (θ : ℝ) :
    Budget hd i θ (restrict i (fun x => extension j i x ^ 2)) (1.71 * V (j.val/2) (i.val/2)) := by
  apply (basic_budget hd h θ (decide (j=i))).support
    ((extension_lip j i).continuous.measurable.pow_const _) (fun _ => sq_nonneg _)
    (bundle_nonneg _)
  exact ae_of_all _ fun _ hx => (extension_sq h hx).trans (basic_le hx _ _)


end SignedPrice

end StrictPolya
end
end

/-! ## The tilted integral of the normalized correction gradient -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

def bands (j i : Step) (x : P) :=
  bundle (basic j i false) x + if j = i then 0 else bundle (basic j i true) x

theorem bands_nonneg (j i : Step) (x : P) : 0 ≤ bands j i x := by
  apply add_nonneg (bundle_nonneg _ _)
  split
  · exact le_rfl
  · exact bundle_nonneg _ _

theorem bands_budget (hd : 100000000 ≤ d) (h : eligible j i) (θ : ℝ) :
    Budget hd i θ (bands j i)
      (1.71 * V (j.val/2) (i.val/2) * if j.val/2 = i.val/2 then 1 else 2) := by
  unfold bands
  rcases h with h|h
  · subst j
    simp only [ite_true,add_zero,mul_one]
    exact basic_budget hd (Or.inl rfl) θ false
  · have hn : j ≠ i := by rintro rfl; exact lt_irrefl _ h
    simp only [h.ne,hn,ite_false,mul_two]
    exact (basic_budget hd (Or.inr h) θ false).add (basic_budget hd (Or.inr h) θ true)

theorem extension_grad_budget (hd : 100000000 ≤ d) (h : eligible j i) (θ : ℝ) :
    Budget hd i θ (restrict i (fun x => ‖gradient (extension j i) x‖^2))
      (1.71 * G (j.val/2) (i.val/2)) := by
  have hb := ((bands_budget hd h θ).scale (sq_nonneg turnRate)).add (edges_budget hd h θ)
  refine Budget.le (A:=_) (hb.support ((grad_measurable _).norm.pow_const _)
    (fun _ => sq_nonneg _)
    (fun _ => add_nonneg (mul_nonneg (sq_nonneg _) (bands_nonneg _ _ _)) (edges_nonneg _ _ _))
    ?_) ?_
  · filter_upwards [extension_grad h] with x hx
    intro ha
    apply (hx ha).trans
    apply add_le_add _ (marked_le ha j (decide (j=i)))
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply add_le_add (basic_le ha j false)
    split
    · exact le_rfl
    · exact basic_le ha j true
  · rw [G,charge,gatePrice]
    exact le_of_eq (by ring)


end SignedPrice

end StrictPolya
end
end

/-! ## Line derivatives through almost every translated segment -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya MeasureTheory Set
open Real Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open scoped Classical
open Rows
namespace SignedPrice
variable {d : ℕ} {j i : Step} {Ω : Set (Ambient d)}
open StrictPolya.Random
open DiagonalPrice (Test)

variable {f : P → ℝ} {K : ℝ≥0}

abbrev interval := volume.restrict (Icc (0:ℝ) 1)

theorem interval_mass : interval.real univ = 1 := by
  simp [interval,Measure.real,Real.volume_Icc]

theorem line_lip (x u : P) : LipschitzWith ‖u‖₊ (fun t : ℝ => x + t • u) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro t r
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,mul_comm]
  exact le_rfl

theorem line_ae (hf : LipschitzWith K f) (u : P) :
    ∀ᵐ x : P, ∀ᵐ t ∂interval, DifferentiableAt ℝ f (x+t • u) := by
  have hm : Measurable (fun p : P × ℝ => p.1 + p.2 • u) :=
    measurable_fst.add (measurable_snd.smul_const _)
  apply (Measure.ae_ae_comm (p:=fun (x : P) (t : ℝ) => DifferentiableAt ℝ f (x+t • u))
    (hm (measurableSet_of_differentiableAt ℝ f))).mpr
  exact ae_of_all interval fun t =>
    (measurePreserving_add_right volume (t • u)).quasiMeasurePreserving.ae
      hf.ae_differentiableAt

theorem line_deriv {x u : P} {t : ℝ} (h : DifferentiableAt ℝ f (x+t • u)) :
    deriv (fun s : ℝ => f (x+s • u)) t = ⟪gradient f (x+t • u),u⟫_ℝ := by
  have he : HasDerivAt (fun s : ℝ => x + s • u) u t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add x
  rw [grad_inner]
  exact (h.hasFDerivAt.comp_hasDerivAt t he).deriv

theorem line_increment (hf : LipschitzWith K f) (u : P) :
    ∀ᵐ x : P, f (x+u) - f x = ∫ t, ⟪gradient f (x+t • u),u⟫_ℝ ∂interval := by
  filter_upwards [line_ae hf u] with x hx
  have hl := (hf.comp (line_lip x u)).lipschitzOnWith (s:=uIcc (0:ℝ) 1)
  have he := hl.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc] at he
  simp only [Function.comp_def,one_smul,zero_smul,add_zero] at he
  apply he.symm.trans
  exact integral_congr_ae (hx.mono fun _ h => line_deriv h)

theorem unit_cauchy {g : ℝ → ℝ} (hg : Integrable g interval)
    (hq : Integrable (fun t => g t ^ 2) interval) :
    (∫ t, g t ∂interval)^2 ≤ ∫ t, g t^2 ∂interval := by
  let m := ∫ t, g t ∂interval
  have he : (∫ t, 2*m*g t - m^2 ∂interval) ≤ ∫ t, g t^2 ∂interval := by
    apply integral_mono ((hg.const_mul _).sub (integrable_const _)) hq
    intro t
    change 2*m*g t-m^2 ≤ g t^2
    nlinarith only [sq_nonneg (g t-m)]
  rw [integral_sub (hg.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,interval_mass,one_smul] at he
  change m^2 ≤ _
  change 2*m*m - m^2 ≤ _ at he
  linarith

theorem slope_bound (hf : LipschitzWith K f) (x u : P) :
    |⟪gradient f x,u⟫_ℝ| ≤ K * ‖u‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (grad_le hf x) (norm_nonneg _))

theorem slope_meas (f : P → ℝ) (x u : P) :
    Measurable (fun t : ℝ => ⟪gradient f (x+t • u),u⟫_ℝ) :=
  ((grad_measurable _).comp (line_lip x u).continuous.measurable).inner measurable_const

theorem increment_sq (hf : LipschitzWith K f) (u : P) :
    ∀ᵐ x : P, (f (x+u)-f x)^2 ≤ ∫ t, ⟪gradient f (x+t • u),u⟫_ℝ^2 ∂interval := by
  filter_upwards [line_increment hf u] with x hx
  rw [hx]
  apply unit_cauchy
  · exact Integrable.of_bound (slope_meas f x u).aestronglyMeasurable (K*‖u‖)
      (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (slope_bound hf _ _))
  · refine Integrable.of_bound ((slope_meas f x u).pow_const _).aestronglyMeasurable
      ((K*‖u‖)^2) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (slope_bound hf _ _) 2


end SignedPrice

end StrictPolya
end
end
