/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Field.Terms
public import StrictPolya.Frames.Integration
public import StrictPolya.Frames.Tilt
import Mathlib.Tactic

/-! # Second moments under the field measure -/

/-! ## Angular estimates with one distinguished axis -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Frames Real
variable {d : ℕ}

theorem sq_split (a b c : ℝ) {t : ℝ} (ht : 0 < t) :
    (a+b+c)^2 ≤ (1+t)*a^2 + (2+2/t)*(b^2+c^2) := by
  apply le_of_mul_le_mul_left _ ht
  field_simp
  nlinarith only [sq_nonneg (t*a-(b+c)),mul_nonneg (add_nonneg zero_le_one ht.le)
    (sq_nonneg (b-c))]

def B (u z : ℝ) := 2*(u + 0.72*z + 0.02)

theorem B_second (u z : ℝ) : B u z ^ 2 ≤ 4.2*u^2 + 100*z^2 + 0.09 := by
  unfold B
  linarith only [sq_split u (0.72*z) 0.02 (t:=0.05) (by norm_num),sq_nonneg z]

theorem B_fourth (u z : ℝ) : B u z ^ 4 ≤ 20*u^4 + 220000*z^4 + 0.18 := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (B_second u z) 2
  linarith only [h,sq_split (4.2*u^2) (100*z^2) 0.09 (t:=0.1) (by norm_num),sq_nonneg (u^2)]

variable {v x : Ambient d} {j : Fin d} (i : Fin d) (hv : ‖v‖ = 1)
  (hd : 100000000 ≤ d) (hx : ‖x‖^2 ≤ 0.505*d) (hj : |x j| ≤ 10)
include hv hd hx hj

theorem angle_second : Expected (law d) (fun U =>
    (d:ℝ) * dir v U j^2 * (B (max ⟪x,dir v U⟫_ℝ 0) |dir v U i|)^2) 1.2 := by
  have ha := (continuous_const (y := (d:ℝ))).mul ((coord_cont v j).pow 2)
  have hb : Continuous (fun U => ⟪x,dir v U⟫_ℝ) := continuous_const.inner (dir_cont v)
  have m := Expected.of_integral (int_cont ha) (tilted_mass hv j).le
  have a := Expected.of_integral
    (int_cont (ha.mul ((hb.max continuous_const).pow 2))) (tilted_second_bound hv j x hd hx hj)
  have b := Expected.of_integral (int_cont (ha.mul ((coord_cont v i).abs.pow 2)))
    (tilted_coord_second hv j hd i)
  apply (((a.scale (by norm_num : (0:ℝ) ≤ 4.2)).add
    (b.scale (by norm_num : (0:ℝ) ≤ 100))).add
    (m.scale (by norm_num : (0:ℝ) ≤ 0.09))).le (by norm_num) |>.mono
  intro U
  apply (mul_le_mul_of_nonneg_left (B_second _ _) (by positivity : 0 ≤ (d:ℝ)*dir v U j^2)).trans
  simp only [Pi.mul_apply,Pi.pow_apply]
  exact le_of_eq (by ring)

theorem angle_fourth : Expected (law d) (fun U =>
    (d:ℝ) * dir v U j^2 * (B (max ⟪x,dir v U⟫_ℝ 0) |dir v U i|)^4) 8 := by
  have ha := (continuous_const (y := (d:ℝ))).mul ((coord_cont v j).pow 2)
  have hb : Continuous (fun U => ⟪x,dir v U⟫_ℝ) := continuous_const.inner (dir_cont v)
  have m := Expected.of_integral (int_cont ha) (tilted_mass hv j).le
  have a := Expected.of_integral
    (int_cont (ha.mul ((hb.max continuous_const).pow 4))) (tilted_bound hv j x hd hx hj)
  have b := Expected.of_integral (int_cont (ha.mul ((coord_cont v i).abs.pow 4)))
    (tilted_coord hv i j hd)
  apply (((a.scale (by norm_num : (0:ℝ) ≤ 20)).add
    (b.scale (by norm_num : (0:ℝ) ≤ 220000))).add
    (m.scale (by norm_num : (0:ℝ) ≤ 0.18))).le (by norm_num) |>.mono
  intro U
  apply (mul_le_mul_of_nonneg_left (B_fourth _ _) (by positivity : 0 ≤ (d:ℝ)*dir v U j^2)).trans
  simp only [Pi.mul_apply,Pi.pow_apply]
  exact le_of_eq (by ring)

theorem angle_cost {A : ℝ} (hA : 0 ≤ A) : Expected (law d) (fun U =>
    (d:ℝ) * dir v U j^2 * (A + (B (max ⟪x,dir v U⟫_ℝ 0) |dir v U i|)^2)^2)
      (A^2 + 2.4*A + 8) := by
  have ha := (continuous_const (y := (d:ℝ))).mul ((coord_cont v j).pow 2)
  have m := Expected.of_integral (int_cont ha) (tilted_mass hv j).le
  apply (((m.scale (sq_nonneg A)).add ((angle_second i hv hd hx hj).scale
    (show 0 ≤ 2*A by positivity))).add (angle_fourth i hv hd hx hj)).le
      (by linarith only) |>.mono
  intro U
  simp only [Pi.mul_apply,Pi.pow_apply]
  exact le_of_eq (by ring)

end Field
end StrictPolya
end
end

/-! ## Coordinate second moments for a signed field -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}

def factorAt (l k : HeadIndex) (x : ℝ) := if k = l then x^2 else 1

theorem factorAt_meas (l k : HeadIndex) : Measurable (factorAt l k) := by
  unfold factorAt; split
  · exact measurable_id.pow_const _
  · exact measurable_const

theorem factorAt_pos (l k : HeadIndex) (x : ℝ) : 0 ≤ factorAt l k x := by
  unfold factorAt; split <;> positivity

theorem Tensor.coord {p : Ambient d → ℝ} {c : ℝ} {a l : HeadIndex}
    (h : Tensor hd i a p c) (hp : Measurable p) (hpn : ∀ ξ, 0 ≤ p ξ)
    (h₁ : l ≠ a) (h₂ : l ≠ stepHead i) :
    Mass hd (row hd i) (fun ξ => p ξ * ξ (headEmbed hd l)^2) (0.8*c) := by
  obtain ⟨F,b,hm,hg,hle,hb,hl,ht,hc⟩ := h
  let G (k : HeadIndex) (x : ℝ) := F k x * factorAt l k x
  let B (k : HeadIndex) := b k * atAxis l 0.8 k
  have hg' (k : HeadIndex) (x : ℝ) : 0 ≤ G k x := mul_nonneg (hg k x) (factorAt_pos l k x)
  refine Mass.of_product hd (step_head hd i) (f:=G) (b:=B)
    (hp.mul ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) _).measurable.pow_const _))
    (fun ξ => mul_nonneg (hpn ξ) (sq_nonneg _))
    (fun k => (hm k).mul (factorAt_meas _ _)) hg' ?_ ?_ ?_
  · intro ξ _
    unfold productTest G factorAt
    rw [Finset.prod_mul_distrib,Finset.prod_ite_eq' _ l (fun k => (headCoords hd ξ k)^2),
      ite_eq_left (Finset.mem_univ _),headCoords_apply]
    exact mul_le_mul_of_nonneg_right (hl ξ) (sq_nonneg _)
  · intro δ hδ k
    by_cases he : k = l
    · subst k
      have hm' := headData_of_index d l.isLt
      have hsq := shiftedGauss_sq_cost hm'.pos.le (hm'.le.trans hm'.T_le) (hδ l)
      have he' : l ≠ ownIndex hd (step_head hd i) := by rwa [← stepHead_own]
      refine (hsq.dominated (effective_measurable hd (step_head hd i) δ l)
        ((hm l).mul (factorAt_meas l l))
        (fun x => mul_nonneg (effective_nonneg _ _ _ _ _) (hg' l x)) ?_).mono ?_
      · intro x
        apply mul_le_mul (effective_other hd _ δ he' _) _ (hg' l x) (shiftedGauss_nonneg _ _ _)
        simp only [G,factorAt,ite_true]
        exact mul_le_of_le_one_left (sq_nonneg _) (hle l h₁ x)
      · rw [show B l = b l * 0.8 by simp [B,atAxis]]
        linarith [hb l h₁]
    · simp only [G,factorAt,he,ite_false,mul_one,B,atAxis]
      exact ht δ hδ k
  · rw [show (∏ k, B k) = (∏ k, b k)*0.8 by unfold B; rw [Finset.prod_mul_distrib,prod_atAxis],
      mul_comm]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)

theorem oneBudget_nonneg (j i : Step) : 0 ≤ oneFieldBudget j i := by
  unfold oneFieldBudget earlierBudget currentBudget
  split_ifs <;> positivity

def reserve (j i : Step) (l : HeadIndex) : ℝ :=
  0.8 + (if l = stepHead i then 6 else 0) + (if l = stepHead j then 6 else 0)

theorem entry_coord (hd : 100000000 ≤ d) (i j : Step) (l : HeadIndex) :
    Mass hd (row hd i) (fun ξ => fieldEntry hd j i ξ ^ 2 * ξ (headEmbed hd l)^2)
      (reserve j i l * oneFieldBudget j i) := by
  have hb := oneBudget_nonneg j i
  have hp := (fieldEntry_measurable hd j i).pow_const 2
  have hr : 0.8 ≤ reserve j i l := by unfold reserve; split_ifs <;> norm_num
  have hm : Measurable (fun ξ => fieldEntry hd j i ξ ^ 2 * ξ (headEmbed hd l)^2) :=
    hp.mul ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) _).measurable.pow_const _)
  by_cases he : l = stepHead i ∨ l = stepHead j
  · refine ((field_entry_mass hd j i).scale ((by norm_num : (0:ℝ) ≤ 0.8).trans hr)).dominated
      hm (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    intro ξ hξ
    by_cases hz : fieldEntry hd j i ξ = 0
    · simp [hz]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hb' : 6 ≤ reserve j i l := by
      unfold reserve
      rcases he with he|he <;> rw [ite_eq_left he] <;> split <;> norm_num
    apply le_trans _ hb'
    rw [← sq_abs]
    rcases he with rfl|rfl
    · rw [stepHead_axis]
      exact (pow_le_pow_left₀ (abs_nonneg _) (own_axis_bound hd (step_head hd i) hξ) 2).trans
        (by norm_num)
    · rw [stepHead_axis]
      exact (pow_le_pow_left₀ (abs_nonneg _) (active_bound hd hz) 2).trans (by norm_num)
  by_cases h : stepHead j < stepHead i ∨ j = i
  · exact ((tensor_entry hd j i h).coord hp (fun _ => sq_nonneg _)
      (not_or.mp he).2 (not_or.mp he).1).mono (mul_le_mul_of_nonneg_right hr hb)
  have hz (ξ : Ambient d) : fieldEntry hd j i ξ = 0 :=
    by_contra fun hn => h (field_order hd hn)
  simp only [hz,zero_pow (by decide : 2 ≠ 0),zero_mul]
  exact (Mass.zero _ _).mono (mul_nonneg ((by norm_num : (0:ℝ) ≤ 0.8).trans hr) hb)

theorem head_mass_sq (hd : 100000000 ≤ d) (i j : Step) :
    Mass hd (row hd i) (fun ξ => fieldEntry hd j i ξ ^ 2 * ‖headCoords hd ξ‖^2)
      (1212 * oneFieldBudget j i) := by
  have he (ξ : Ambient d) : ‖headCoords hd ξ‖^2 = ∑ l, ξ (headEmbed hd l)^2 := by
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,headCoords_apply]
  simp_rw [he,Finset.mul_sum]
  have hm := Mass.sum (p := fun l ξ => fieldEntry hd j i ξ ^ 2 * ξ (headEmbed hd l)^2)
    (b := fun l => reserve j i l * oneFieldBudget j i)
    Finset.univ (fun l _ => entry_coord hd i j l)
  rw [← Finset.sum_mul] at hm
  have hb : ∑ l, reserve j i l = 1212 := by
    unfold reserve
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Finset.sum_ite_eq' _ _ (fun _ => (6:ℝ)),Finset.sum_ite_eq' _ _ (fun _ => (6:ℝ)),
      ite_eq_left (Finset.mem_univ _),ite_eq_left (Finset.mem_univ _)]
    norm_num
  rwa [hb] at hm

end Field
end StrictPolya
end
end

/-! ## The joint shift-frequency measure of a single signed field -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}
variable (hd : 100000000 ≤ d) (j i : Step)

abbrev Pair (d : ℕ) := Sample d × Ambient d

def density (p : Pair d) : ℝ :=
  sampleWeight hd (row hd i) p.1 p.2 * fieldEntry hd j i p.2 ^ 2

theorem density_nonneg (p : Pair d) : 0 ≤ density hd j i p :=
  mul_nonneg (sampleWeight_nonneg _ _ _ _) (sq_nonneg _)

theorem density_meas : Measurable (density hd j i) :=
  ((sampleWeight_measurable hd (row hd i)).comp measurable_swap).mul
    (((fieldEntry_measurable hd j i).comp measurable_snd).pow_const _)

def measure : Measure (Pair d) :=
  ((law d).prod (angularFrequencyMeasure d)).withDensity
    (fun p => ENNReal.ofReal (density hd j i p))

theorem ae_support : ∀ᵐ p ∂measure hd j i,
    p.2 ∈ support (row hd i) ∧ fieldEntry hd j i p.2 ≠ 0 := by
  rw [measure,ae_withDensity_iff (density_meas hd j i).ennreal_ofReal]
  filter_upwards with p
  intro hn
  constructor
  · by_contra h
    simp [density,sampleWeight,w_apply,h] at hn
  · intro h
    simp [density,h] at hn

theorem to_pair {g : Pair d → ℝ} (hg : Measurable g) :
    (∫⁻ p, ENNReal.ofReal (g p) ∂measure hd j i) =
    ∫⁻ ω, ∫⁻ ξ, ENNReal.ofReal (density hd j i (ω,ξ) * g (ω,ξ))
      ∂angularFrequencyMeasure d ∂law d := by
  rw [measure,lintegral_withDensity_eq_lintegral_mul _ (density_meas hd j i).ennreal_ofReal
    hg.ennreal_ofReal,lintegral_prod _ (((density_meas hd j i).ennreal_ofReal.mul
      hg.ennreal_ofReal).aemeasurable)]
  simp_rw [ENNReal.ofReal_mul (density_nonneg hd j i _)]
  rfl

theorem from_mass {f : Ambient d → ℝ} {c : ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (h : Mass hd (row hd i) (fun ξ => fieldEntry hd j i ξ ^ 2 * f ξ) c) :
    (∫⁻ p, ENNReal.ofReal (f p.2) ∂measure hd j i) ≤ ENNReal.ofReal c := by
  have hm := rowMeasure_lintegral hd (row hd i)
    (((fieldEntry_measurable hd j i).pow_const 2).mul hf)
  simp only [Pi.mul_apply] at hm
  rw [← ofReal_integral_eq_lintegral_ofReal h.1
    (Eventually.of_forall (fun ξ => mul_nonneg (sq_nonneg _) (hp ξ)))] at hm
  apply le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h.2)
  rw [hm,to_pair hd j i (g:=fun p => f p.2) (hf.comp measurable_snd)]
  simp only [density,mul_assoc,ENNReal.ofReal_mul (sampleWeight_nonneg _ _ _ _)]

theorem mass_le : (measure hd j i) univ ≤ ENNReal.ofReal (oneFieldBudget j i) := by
  have h := from_mass hd j i (measurable_const (a:=(1:ℝ))) (fun _ => zero_le_one)
    (by simpa only [mul_one] using field_entry_mass hd j i)
  simpa using h

instance finite : IsFiniteMeasure (measure hd j i) :=
  ⟨(mass_le hd j i).trans_lt ENNReal.ofReal_lt_top⟩

end Field
end StrictPolya
end
end

/-! ## Averaged radial and head costs of a field -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}
variable (hd : 100000000 ≤ d) (j i : Step)

theorem of_size {f : Pair d → ℝ} {c : ℝ} (hm : Measurable f)
    (hp : ∀ p, 0 ≤ f p) (hc : 0 ≤ c)
    (h : (∫⁻ p, ENNReal.ofReal (f p) ∂measure hd j i) ≤ ENNReal.ofReal c) :
    Expected (measure hd j i) f c := by
  have hn : 0 ≤ᵐ[measure hd j i] f := Eventually.of_forall hp
  have hi : Integrable f (measure hd j i) :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
      (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at h
  exact Expected.of_integral hi ((ENNReal.ofReal_le_ofReal_iff hc).mp h)

theorem one_cost : Expected (measure hd j i) (fun _ => 1) (oneFieldBudget j i) := by
  apply of_size hd j i measurable_const (fun _ => zero_le_one) (oneBudget_nonneg j i)
  simpa using mass_le hd j i

def S (p : Pair d) := max (low hd (step hd i) p.1 p.2) 0
def R (p : Pair d) := ‖headCoords hd p.2‖

theorem radial_cost :
    Expected (measure hd j i) (fun p => S hd i p ^ 2) (1.7^2*oneFieldBudget j i) := by
  let g (p : Pair d) := radialTest (low hd (step hd i) p.1 p.2)
  have hm : Measurable g := (test_cont.comp ((radialGap_continuous d).comp
    (continuous_snd.add (((line_cont hd (row hd i)).comp continuous_fst).add
      continuous_const)))).measurable
  have e : Expected (measure hd j i) g (oneFieldBudget j i) := by
    apply of_size hd j i hm (fun _ => test_pos _) (oneBudget_nonneg _ _)
    rw [to_pair hd j i hm]
    refine le_trans (le_of_eq ?_) (entry_insert hd j i)
    unfold insertSize
    apply lintegral_congr
    intro ω
    apply lintegral_congr
    intro ξ
    rw [← ENNReal.ofReal_mul (insertWeight_nonneg _ _ _ _)]
    congr 1
    change (sampleWeight hd (row hd i) ω ξ * fieldEntry hd j i ξ ^ 2) *
        radialTest (low hd (step hd i) ω ξ) = sampleWeight hd (row hd i) ω ξ *
        radialTest (low hd (step hd i) ω ξ) * fieldEntry hd j i ξ ^ 2
    ring
  apply (e.scale (sq_nonneg 1.7)).mono
  intro p
  unfold S g radialTest; exact le_of_eq (by ring)

theorem head_cost :
    Expected (measure hd j i) (fun p => R hd p ^ 2) (1212*oneFieldBudget j i) := by
  have h := ((headCoords_continuous hd).norm.pow 2).measurable
  exact of_size hd j i (h.comp measurable_snd) (fun _ => sq_nonneg _)
    (mul_nonneg (by norm_num) (oneBudget_nonneg _ _))
    (from_mass hd j i h (fun _ => sq_nonneg _) (head_mass_sq hd i j))

end Field
end StrictPolya
end
end

/-! ## Variations of the shift in the supremum defining the correction -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {i : Fin (4*d)}

variable (hd : 100000000 ≤ d) (k : Fin (4*d)) (ω : Sample d) (r : BoxParam d)

def variableAxis :=
  axisShift (line hd (some k) ω).ρ (axis k) (Rows.sign k) (shiftWidth d (axis k)) (Rows.sign k*r.1)

def residual := variedShift (axis k) (z ω) r - variableAxis hd k ω r

theorem variableAxis_apply (j : Fin d) :
    variableAxis hd k ω r j = shiftWidth d j * (if j = axis k then r.1 else z ω j) +
        (if j.val < 1500 then 0.0005 * (u ω j - 1/2) else 0) := by
  have he : (line hd (some k) ω).ρ =
      frequencyShift (z (Random.set (some k) ω origin)) (u ω) := rfl
  by_cases h : j = axis k
  · subst j
    have hs : Rows.sign k ^ 2 = 1 := by rw [← sq_abs,sign_abs,one_pow]
    rw [variableAxis,axisShift,PiLp.add_apply,EuclideanSpace.single,PiLp.single_eq_same,
      he,frequencyShift_apply,z_set,ite_eq_left rfl]
    change _ * (Rows.sign k * (0:ℝ)) + _ + _ = _
    linear_combination shiftWidth d (axis k) * r.1 * hs
  rw [variableAxis,axisShift_other _ _ _ _ _ h,ite_eq_right h,
    he,frequencyShift_apply,z_other _ _ _ h]

theorem residual_apply (j : Fin d) :
    residual hd k ω r j = if j.val < 1500 then 0.0005 * (r.2 j - u ω j) else 0 := by
  rw [residual,PiLp.sub_apply,variedShift_apply,variableAxis_apply]
  split_ifs <;> ring

theorem residual_zero {j : Fin d} (hj : j ∉ range (headEmbed hd)) :
    residual hd k ω r j = 0 := by
  rw [residual_apply,ite_eq_right]
  exact fun h => hj ⟨⟨j.val,h⟩,rfl⟩

theorem residual_norm (hr : r ∈ shiftBox d) :
    ‖residual hd k ω r‖ ≤ 0.02 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 0.02)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have he := Fintype.sum_of_injective (headEmbed hd) (headEmbed_injective hd)
    (fun l => residual hd k ω r (headEmbed hd l)^2)
    (fun j => residual hd k ω r j^2)
    (fun j hj => by rw [residual_zero hd k ω r hj]; norm_num) (fun _ => rfl)
  rw [← he]
  refine le_trans (Finset.sum_le_sum (g:=fun _ => (0.0005:ℝ)^2) ?_) ?_
  · intro l _
    have hl : (headEmbed hd l).val < 1500 := l.isLt
    have hx := hu ω _ hl
    have hy : r.2 (headEmbed hd l) ∈ Icc (0:ℝ) 1 := ⟨hr.1.2 _,hr.2.2 _⟩
    rw [residual_apply,ite_eq_left hl,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [hx.2,hy.1],by linarith [hx.1,hy.2]⟩) 2
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num

theorem variable_norm (hr : r ∈ shiftBox d) : ‖variableAxis hd k ω r‖ ≤ 6 := by
  have h := shift_sq_lt hd (variedShift_bound (axis k) (hz ω) hr)
  have hq := residual_norm hd k ω r hr
  rw [residual,norm_sub_rev] at hq
  nlinarith [norm_le_norm_sub_add (variableAxis hd k ω r)
        (variedShift (axis k) (z ω) r)]


theorem residual_inner (ξ : Ambient d) :
    ⟪headCoords hd ξ, headCoords hd (residual hd k ω r)⟫_ℝ =
      ⟪ξ,residual hd k ω r⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Fintype.sum_of_injective (headEmbed hd) (headEmbed_injective hd) _ _
    (fun j hj => by rw [residual_zero hd k ω r hj,inner_zero_right]) (fun _ => rfl)

theorem residual_cross (hr : r ∈ shiftBox d) (ξ : Ambient d) :
    |⟪ξ+variableAxis hd k ω r,residual hd k ω r⟫_ℝ| ≤
    (‖headCoords hd ξ‖+6)*0.02 := by
  have he := residual_inner hd k ω r (residual hd k ω r)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.le
  have hq := residual_norm hd k ω r hr
  rw [inner_add_left,← residual_inner hd k ω r ξ,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hn.trans hq) (norm_nonneg _))
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (variable_norm hd k ω r hr) hq (norm_nonneg _) (by norm_num))

end Field
end StrictPolya
end
end

/-! ## Worst shift at each frequency and direction -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}

open Frames
variable (hd : 100000000 ≤ d) (i : Step) (p : Pair d)

def center := p.2 + (line hd (row hd i) p.1).ρ
def A := S hd i p + 7.16 + 0.04 * R hd p

theorem A_nonneg : 0 ≤ A hd i p := by unfold A S R; positivity

theorem gap_axis {b u : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (hu : u ∈ Icc (0.82975:ℝ) 2.40025) :
    -(2 * (0.72*b) * u) - (0.72*b)^2 ≤ -(2 * (0.72*1) * u) - (0.72*1)^2 + 6.913 := by
  have h := mul_nonneg (by linarith [hb.1] : 0 ≤ b+1)
    (by linarith [hu.1,hb.1] : 0 ≤ 2*u-0.72*(1-b))
  linarith [hu.2]

theorem signed_bounds (hp : p.2 ∈ support (row hd i)) :
    Rows.sign (step hd i)*p.2 (axis (step hd i)) +
      Rows.sign (step hd i)*(line hd (row hd i) p.1).ρ (axis (step hd i)) ∈
        Icc (0.82975:ℝ) 2.40025 := by
  have hx := ownDensity_mem hd (step_head hd i) hp
  rw [← stepHead_axis,show lowerEdge (headEmbed hd (stepHead i)).val = 0.83 from
    ite_eq_left (stepHead_lt i),stepHead_axis] at hx
  have hy := (line hd (some (step hd i)) p.1).residual_le
  unfold signedCoord at hy
  change _ + Rows.sign _ * (line hd (some (step hd i)) p.1).ρ _ ∈ _
  exact ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩

variable {r : BoxParam d} (hr : r ∈ shiftBox d)
include hr

theorem gap_base (hp : p.2 ∈ support (row hd i)) :
    radialGap (p.2 + variableAxis hd (step hd i) p.1 r) ≤ low hd (step hd i) p.1 p.2 + 6.913 := by
  let k := step hd i
  have hb : Rows.sign k * r.1 ∈ Icc (-1:ℝ) 1 := by
    rw [mem_Icc,← abs_le,abs_mul,sign_abs,one_mul]
    exact abs_le.mpr ⟨hr.1.1,hr.2.1⟩
  have he : shiftWidth d (axis k) = 0.72 := by
    rw [show axis k = headEmbed hd (stepHead i) from (stepHead_axis hd i).symm]
    exact stepHead_shift d i
  rw [variableAxis,low,axisShift_gap (sign_abs _),axisShift_gap (sign_abs _),he]
  have h := gap_axis hb (signed_bounds hd i p hp)
  unfold k at h
  unfold row at h
  linarith only [h]

theorem base (hp : p.2 ∈ support (row hd i)) :
    radialGap (p.2 + variedShift (axis (step hd i)) (z p.1) r) ≤ A hd i p := by
  let k := step hd i
  have h := gap_base hd i p hr hp
  have hb := (abs_le.mp (residual_cross hd k p.1 r hr p.2)).1
  have he : p.2 + variedShift (axis k) (z p.1) r =
      (p.2 + variableAxis hd k p.1 r) + residual hd k p.1 r := by unfold residual; abel
  rw [he,radialGap,norm_add_sq_real,A,S,R]
  have hl := le_max_left (low hd k p.1 p.2) 0
  unfold radialGap at h
  unfold k at *
  linarith only [h,hl,hb,sq_nonneg ‖residual hd (step hd i) p.1 r‖]

end Field
end StrictPolya
end
end

/-! ## Parabolic upper bound on the largest possible displaced gap -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}
open Frames
variable (hd : 100000000 ≤ d) (i : Step) (p : Pair d)

theorem center_size (hp : p.2 ∈ support (row hd i)) :
    ‖center hd i p‖^2 ≤ 0.505*d := by
  have h : 0 < (system d).output p.2 (row hd i)^2 * taper p.2 := hp
  have ht := support_radius hd p.2 ((taper_pos_iff p.2).mp
    (pos_of_mul_pos_right h (sq_nonneg _))).le
  have hk := shift_sq_lt hd (line hd (row hd i) p.1).hρ
  have hd' : (10000:ℝ) ≤ √(d:ℝ) :=
    (le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact hd)
  have hh : ‖center hd i p‖ ≤ 0.709 * √(d:ℝ) := by
    unfold center
    refine (norm_add_le _ _).trans ?_
    nlinarith only [ht,hd',hk,sq_nonneg (‖(line hd (row hd i) p.1).ρ‖-5)]
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [Nat.cast_nonneg (α:=ℝ) d]

theorem center_active (hf : fieldEntry hd j i p.2 ≠ 0) :
    |center hd i p (axis (step hd j))| ≤ 10 := by
  let ρ := (line hd (row hd i) p.1).ρ
  have hk : ‖ρ‖^2 < 29 := shift_sq_lt hd (line hd (row hd i) p.1).hρ
  have hh : ‖ρ‖ ≤ 6 := by nlinarith
  apply (abs_add_le _ _).trans
  have h : |ρ (axis (step hd j))| ≤ ‖ρ‖ := by
    rw [← Real.norm_eq_abs]; exact ρ.norm_apply_le _
  exact (add_le_add (active_bound hd hf) (h.trans hh)).trans (by norm_num)

def D (ν : Ambient d) :=
  A hd i p + (B (max ⟪center hd i p,ν⟫_ℝ 0) |ν (axis (step hd i))|)^2

theorem D_nonneg (ν : Ambient d) : 0 ≤ D hd i p ν := add_nonneg (A_nonneg _ _ _) (sq_nonneg _)

theorem inner_upper {ν : Ambient d} (hn : ‖ν‖ = 1) {r : BoxParam d} (hr : r ∈ shiftBox d) :
    2 * ⟪p.2 + variedShift (axis (step hd i)) (z p.1) r,ν⟫_ℝ ≤
      B (max ⟪center hd i p,ν⟫_ℝ 0) |ν (axis (step hd i))| := by
  let k := step hd i
  have hq := (le_abs_self _).trans (abs_real_inner_le_norm (residual hd k p.1 r) ν)
  rw [hn,mul_one] at hq
  have hr' := hq.trans (residual_norm hd k p.1 r hr)
  have he : p.2 + variedShift (axis k) (z p.1) r =
      center hd i p + EuclideanSpace.single (axis k)
        (Rows.sign k*(shiftWidth d (axis k)*(Rows.sign k*r.1))) + residual hd k p.1 r := by
    unfold residual variableAxis axisShift center row k
    abel
  have hs : shiftWidth d (axis k) = 0.72 := by
    rw [show axis k = headEmbed hd (stepHead i) from (stepHead_axis hd i).symm]
    exact stepHead_shift d i
  rw [he,inner_add_left,inner_add_left,EuclideanSpace.inner_single_left,
    starRingEnd_apply,star_trivial,hs,B]
  have hh : Rows.sign k * (0.72*(Rows.sign k*r.1)) * ν (axis k) ≤ 0.72*|ν (axis k)| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_mul,sign_abs,one_mul,one_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.72)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
      (abs_le.mpr ⟨hr.1.1,hr.2.1⟩)) (abs_nonneg _)
  unfold k at *
  linarith only [hr',hh,le_max_left ⟪center hd i p,ν⟫_ℝ 0]

theorem displaced {ν : Ambient d} (hn : ‖ν‖ = 1) {a : ℝ} (ha : 0 ≤ a)
    (hp : p.2 ∈ support (row hd i)) :
    maxGap (axis (step hd i)) (z p.1) (p.2-a • ν) ≤ D hd i p ν - 3*a^2/4 := by
  obtain ⟨r,hr,he,-⟩ := maxGap_attained (axis (step hd i)) (z p.1) (p.2-a • ν)
  have h := Field.base hd i p hr hp
  have ht := mul_le_mul_of_nonneg_left (inner_upper hd i p hn hr) ha
  rw [he,sub_add_eq_add_sub,radialGap,norm_sub_sq_real,real_inner_smul_right,norm_smul,
    hn,Real.norm_of_nonneg ha,mul_one,D]
  unfold radialGap at h
  linarith only [h,ht,sq_nonneg
    (B (max ⟪center hd i p,ν⟫_ℝ 0) |ν (axis (step hd i))| - a/2)]

end Field
end StrictPolya
end
end

/-! ## The second moment of the worst-shift allowance -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Field
open Rows Real
variable {d : ℕ}
open Multipliers StrictPolya.Random
variable {hd : 100000000 ≤ d} {j i : Step}
open Frames
variable (hd : 100000000 ≤ d) (i : Step) (p : Pair d)


def cost := A hd i p ^ 2 + 2.4 * A hd i p + 8

theorem weighted_square (s r : ℝ) :
    (s+7.16+0.04*r)^2 + 2.4*(s+7.16+0.04*r) + 8 ≤ 7*s^2 + 0.014*r^2 + 105 := by
  linarith only [sq_nonneg (s-1.7),sq_nonneg (r-35),sq_nonneg (35*s-1.7*r),
    sq_nonneg s,sq_nonneg r]

theorem cost_avg (j : Step) :
    Expected (measure hd j i) (cost hd i) (12^2 * oneFieldBudget j i) := by
  apply (((((radial_cost hd j i).scale (by norm_num : (0:ℝ) ≤ 7)).add
    ((head_cost hd j i).scale (by norm_num : (0:ℝ) ≤ 0.014))).add
      ((one_cost hd j i).scale (by norm_num : (0:ℝ) ≤ 105))).le
        (by linarith only [oneBudget_nonneg j i])).mono
  intro p
  simpa only [mul_one,cost,A] using weighted_square (S hd i p) (R hd p)

open Frames
variable {v : Ambient d} {a : ℝ}
def tilt (j : Step) (ν : Ambient d) := (d:ℝ) * ν (axis (step hd j)) ^ 2

theorem tilt_nonneg (j : Step) (ν : Ambient d) : 0 ≤ tilt hd j ν := by unfold tilt; positivity

theorem tilt_mass (j : Step) (hv : ‖v‖ = 1) :
    Expected (Frames.law d) (fun U => tilt hd j (dir v U)) 1 := by
  apply Expected.of_integral (int_cont (continuous_const.mul ((coord_cont v _).pow 2)))
  exact (tilted_mass hv _).le

theorem tilt_D (hv : ‖v‖ = 1) (hp : p.2 ∈ support (row hd i))
    (hf : fieldEntry hd j i p.2 ≠ 0) :
    Expected (Frames.law d) (fun U => tilt hd j (dir v U) * D hd i p (dir v U) ^ 2)
      (cost hd i p) :=
  angle_cost _ hv hd (center_size hd i p hp) (center_active hd i p hf) (A_nonneg _ _ _)

end Field
end StrictPolya
end
end
