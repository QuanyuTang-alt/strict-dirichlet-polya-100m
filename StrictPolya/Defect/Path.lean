/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Average.Order
public import StrictPolya.Defect.Commutator
public import StrictPolya.Level.Limit
public import StrictPolya.Multipliers.Polynomial
public import StrictPolya.Random.Continuity
import Mathlib.Tactic

/-! # A path of regularized traces and its derivative -/

/-! ## Differentiation with respect to the counting level -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Real Average
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


variable {A : H →L[ℂ] H} {z : ℂ} {r : ℝ}


theorem edge_d (y r : ℝ) : HasDerivAt (fun u => edge u r) 1 y := by
  have he (u : ℝ) : edge u r = ↑(u-r) + ↑(r^2) * Complex.I := by
    apply Complex.ext <;> simp [edge, pow_two]
  simp_rw [he]
  simpa using ((hasDerivAt_id' y).sub_const r).ofReal_comp.add_const
    (↑(r^2) * Complex.I)

theorem edge_cont (r : ℝ) : Continuous (fun u => edge u r) :=
  continuous_iff_continuousAt.mpr fun y => (edge_d y r).continuousAt

theorem edge_upper (y : ℝ) (hr : 0 < r) : 0 < (edge y r).im := by
  rw [edge_im]; positivity

theorem edge_ne (y : ℝ) (hr : 0 < r) : edge y r ≠ 0 :=
  fun h => (edge_upper y hr).ne' (by rw [h]; rfl)

theorem resolvent_level (ha : IsSelfAdjoint A) (hr : 0 < r) (y : ℝ) :
    HasDerivAt (fun u => resolvent A (edge u r)) (-(resolvent A (edge y r))^2) y := by
  have h : HasDerivAt (fun u => edge u r • (1 : H →L[ℂ] H) - A) 1 y := by
    simpa using ((edge_d y r).smul_const (1 : H →L[ℂ] H)).sub_const A
  have hm : IsUnit (edge y r • (1 : H →L[ℂ] H) - A) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact upper_mem ha (edge_upper y hr)
  simpa only [mul_one, resolvent, Algebra.algebraMap_eq_smul_one,pow_two] using!
    inverse_deriv h hm

theorem resolvent_ray (ha : IsSelfAdjoint A) (hz : 0 < z.im) (t : ℝ) :
    HasDerivAt (fun u : ℝ => -z⁻¹ • (u • resolvent (u • A) z))
      (-(resolvent (t • A) z)^2) t := by
  have ht : HasDerivAt (fun u : ℝ => u • A) A t := by
    simpa using (hasDerivAt_id' t).smul_const A
  have hu := upper_mem (sa_real ha t) hz
  have hd := ((hasDerivAt_id' t).smul (resolvent_deriv ht hu)).const_smul (-z⁻¹)
  let R := resolvent (t • A) z
  have he : t • (R * A * R) + R = z • R^2 := by
    have h : R * (z • 1 - t • A) = 1 := operator_resolvent_left_inverse _ hu
    rw [mul_sub,mul_smul_comm,mul_one,mul_smul_comm] at h
    have h' := congrArg (fun S => S * R) h
    simp only [sub_mul,smul_mul_assoc,one_mul] at h'
    rw [pow_two,add_comm]
    exact (eq_sub_iff_add_eq).mp h'.symm
  have hn : z ≠ 0 := fun h => hz.ne' (by rw [h]; rfl)
  unfold R at he
  rw [one_smul,he,neg_smul _ (z • _),inv_smul_smul₀ hn] at hd
  exact hd

def first (A : H →L[ℂ] H) (z : ℂ) := -z⁻¹ • resolvent A z

theorem ray_increment (ha : IsSelfAdjoint A) (hr : 0 < r) (a b : ℝ) :
    ray (edge b r) A - ray (edge a r) A = ∫ y in a..b, first A (edge y r) := by
  let F (y t : ℝ) := resolvent (t • A) (edge y r)
  let G (y t : ℝ) := -(edge y r)⁻¹ • (t • F y t)
  let K (y t : ℝ) := -(F y t)^2
  have hc : Continuous (Function.uncurry F) :=
    continuous_iff_continuousAt.mpr fun p => resolvent_continuousAt
      (f := fun q : ℝ × ℝ => q.2 • A) (g := fun q => edge q.1 r)
      (by fun_prop) ((edge_cont r).comp continuous_fst).continuousAt
      (upper_mem (sa_real ha p.2) (edge_upper p.1 hr))
  have hk : Continuous (Function.uncurry K) := (hc.pow 2).neg
  have he := rectangle_integral (a:=a) (b:=b) (c:=0) (d:=1) (F:=F) (G:=G) (K:=K)
    hk.continuousOn (fun y _ t _ => resolvent_level (sa_real ha t) hr y)
    (fun y _ t _ => resolvent_ray ha (edge_upper y hr) t)
  rw [intervalIntegral.integral_sub (ray_continuous ha (edge_upper b hr) |>.intervalIntegrable ..)
    (ray_continuous ha (edge_upper a hr) |>.intervalIntegrable ..)] at he
  simpa only [ray,F,G,first,one_smul,zero_smul,smul_zero,sub_zero] using he

theorem ray_level (ha : IsSelfAdjoint A) (hr : 0 < r) (y : ℝ) :
    HasDerivAt (fun u => ray (edge u r) A) (first A (edge y r)) y := by
  have hc : Continuous (fun u => first A (edge u r)) :=
    ((edge_cont r).inv₀ (fun u => edge_ne u hr)).neg.smul
      (continuous_iff_continuousAt.mpr fun x => (resolvent_level ha hr x).continuousAt)
  have h := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable y y) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine (h.add_const (ray (edge y r) A)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← ray_increment ha hr,sub_add_cancel]

end Defect
end StrictPolya
end
end

/-! ## Regularized compression differences and their derivatives -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Rows Real Average
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


variable {A : H →L[ℂ] H} {z : ℂ} {r : ℝ}


def twice (A : H →L[ℂ] H) (z : ℂ) :=
  z⁻¹ • (resolvent A z)^2 + (z^2)⁻¹ • resolvent A z

theorem first_level (ha : IsSelfAdjoint A) (hr : 0 < r) (y : ℝ) :
    HasDerivAt (fun u => first A (edge u r)) (twice A (edge y r)) y := by
  have h := ((edge_d y r).inv (edge_ne y hr)).neg.smul (resolvent_level ha hr y)
  simp only [Pi.neg_apply,Pi.inv_apply,neg_div,neg_neg,one_div,neg_smul,smul_neg] at h
  convert h using 1
  · funext u; rw [first,neg_smul]; rfl
  · rfl

omit [CompleteSpace H] in
theorem twice_mul (ha : z ∈ resolventSet ℂ A) (hz : z ≠ 0) :
    twice A z * A = (resolvent A z)^2 - (z^2)⁻¹ • 1 := by
  let R := resolvent A z
  have h : R * A = z • R - 1 := by
    have hh : R * (z • 1 - A) = 1 := operator_resolvent_left_inverse A ha
    rw [mul_sub,mul_smul_comm,mul_one] at hh
    rw [sub_eq_iff_eq_add.mp hh]
    abel
  change (z⁻¹ • R^2 + (z^2)⁻¹ • R) * A = R^2 - _
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,pow_two,mul_assoc,h,mul_sub,mul_smul_comm,
    mul_one,smul_sub,inv_smul_smul₀ hz,smul_sub,smul_smul]
  rw [show (z^2)⁻¹*z = z⁻¹ by field_simp]
  abel


omit [CompleteSpace H] in
theorem commute_inverse {S : H →L[ℂ] H} (ha : z ∈ resolventSet ℂ A) (h : Commute S A) :
    Commute S (resolvent A z) := by
  have he := ((Commute.one_right S).smul_right z).sub_right h
  change S * resolvent A z = resolvent A z * S
  calc
    _ = (resolvent A z * (z • 1 - A)) * (S * resolvent A z) := by
      rw [operator_resolvent_left_inverse A ha,one_mul]
    _ = _ := by
      rw [mul_assoc,← mul_assoc (z • _ - A),← he.eq,mul_assoc S,
        operator_resolvent_right_inverse A ha,mul_one]

structure Clipped (S B : G →L[ℂ] G) : Prop where
  self : adjoint S = S
  left : S * B = B
  right : B * S = B

variable {S B : G →L[ℂ] G}

namespace Clipped
variable (h : Clipped S B)

theorem commutes (h : Clipped S B) : Commute S B := h.left.trans h.right.symm

theorem mul_left (h : Clipped S B) {X : G →L[ℂ] G} (hx : Commute S X) :
    Clipped S (X*B) :=
  ⟨h.self, by rw [← mul_assoc,hx.eq,mul_assoc,h.left], by rw [mul_assoc,h.right]⟩

theorem twice_clip (h : Clipped S B) (hz : z ∈ resolventSet ℂ B) :
    Clipped S (twice B z * B) := by
  have hc := commute_inverse hz h.commutes
  exact h.mul_left (((hc.pow_right 2).smul_right _).add_right (hc.smul_right _))

theorem sandwich_eq (h : Clipped S B) (U : H →ₗᵢ[ℂ] G) :
    sand (S.comp U.toContinuousLinearMap) B = isometricCompression U B := by
  unfold sand isometricCompression
  rw [adjoint_comp,h.self,comp_assoc,← comp_assoc S B,← mul_def,h.left,
    ← comp_assoc B,← mul_def,h.right]

theorem localized (h : Clipped S B) {U : H →ₗᵢ[ℂ] G}
    (hf : FiniteEnergy (S.comp U.toContinuousLinearMap)) (hn : adjoint B * B = B * adjoint B) :
    Localized U B := by
  refine ⟨hn,?_,?_⟩
  · simpa only [← comp_assoc,← mul_def,h.right] using hf.comp_left B
  · have hl : adjoint B * S = adjoint B := by
      have he := congrArg adjoint h.left
      rw [mul_def,adjoint_comp,h.self] at he
      exact he
    simpa only [← comp_assoc,← mul_def,hl] using hf.comp_left (adjoint B)

end Clipped

end Defect
end StrictPolya
end
end

/-! ## Levels of a localized relative trace -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Rows Real Average
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


variable (J : H →L[ℂ] G) (B : G →L[ℂ] G) (z : ℂ)


def diff (X : H →L[ℂ] H) (Y : G →L[ℂ] G) :=
  product J X B - product J 1 (Y*B)

def value := diff J B (ray z (sand J B)) (ray z B)
def derivative := diff J B (first (sand J B) z) (first B z)
def curvature := diff J B (twice (sand J B) z) (twice B z)

theorem value_eq :
    extract (value J B z) =
      regularized z (sand J B) - extract (tr (sand J (ray z B * B))) := by
  rw [value,diff,product,product,one_mul,map_sub,extract_apply]
  rfl

variable {J B z}

theorem diff_deriv (hj : FiniteEnergy J) {X : ℝ → H →L[ℂ] H} {Y : ℝ → G →L[ℂ] G}
    {X' : H →L[ℂ] H} {Y' : G →L[ℂ] G} {y : ℝ}
    (hx : HasDerivAt X X' y) (hy : HasDerivAt Y Y' y) (B : G →L[ℂ] G) :
    HasDerivAt (fun u => diff J B (X u) (Y u)) (diff J B X' Y') y := by
  have hd := (((pairing hj).flip B).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y hx
  have he := ((pairing hj 1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y (hy.mul_const B)
  exact hd.sub he

theorem value_deriv (hj : FiniteEnergy J) (hb : IsSelfAdjoint B)
    {r : ℝ} (hr : 0 < r) (y : ℝ) :
    HasDerivAt (fun u => value J B (edge u r)) (derivative J B (edge y r)) y :=
  diff_deriv hj (ray_level (sand_self J hb) hr y) (ray_level hb hr y) B

theorem curvature_deriv (hj : FiniteEnergy J) (hb : IsSelfAdjoint B)
    {r : ℝ} (hr : 0 < r) (y : ℝ) :
    HasDerivAt (fun u => derivative J B (edge u r)) (curvature J B (edge y r)) y :=
  diff_deriv hj (first_level (sand_self J hb) hr y) (first_level hb hr y) B

theorem curvature_eq {S : G →L[ℂ] G} {U : H →ₗᵢ[ℂ] G}
    (hf : FiniteEnergy (S.comp U.toContinuousLinearMap))
    (hs : Clipped S B) (hz : z ≠ 0) (hb : z ∈ resolventSet ℂ B)
    (hc : z ∈ resolventSet ℂ (isometricCompression U B)) :
    curvature (S.comp U.toContinuousLinearMap) B z = -tr (second U B z) := by
  unfold curvature diff product
  rw [one_mul,← tr_sub ((sand_nuclear hf _).mul_left _) (sand_nuclear hf _),
    hs.sandwich_eq U,(hs.twice_clip hb).sandwich_eq U,twice_mul hc hz,twice_mul hb hz]
  have he : isometricCompression U ((resolvent B z)^2 - (z^2)⁻¹ • 1) =
      isometricCompression U ((resolvent B z)^2) - (z^2)⁻¹ • 1 := by
    rw [isometricCompression,sub_comp,comp_sub,smul_comp,comp_smul,one_def,id_comp,left_inv U]
    rfl
  rw [he,sub_sub_sub_cancel_right,← neg_sub,← neg_one_smul ℂ _,tr_smul,neg_one_mul]
  rfl

end Defect
end StrictPolya
end
end

/-! ## Holomorphic continuation of the differentiated defect -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Rows Real Average
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


variable {J : H →L[ℂ] G} {B : ℂ → G →L[ℂ] G} {w z : ℂ}

theorem analytic_twice (hb : AnalyticAt ℂ B w) (hu : z ∈ resolventSet ℂ (B w)) :
    AnalyticAt ℂ (fun v => twice (B v) z) w := by
  have hr := analytic_resolvent hb hu
  exact ((hr.pow 2).const_smul (c:=z⁻¹)).add (hr.const_smul (c:=(z^2)⁻¹))

theorem analytic_curvature (hj : FiniteEnergy J) (hb : AnalyticAt ℂ B w)
    (hu : z ∈ resolventSet ℂ (B w)) (hc : z ∈ resolventSet ℂ (sand J (B w))) :
    AnalyticAt ℂ (fun v => curvature J (B v) z) w := by
  have hA : AnalyticAt ℂ (fun v => sand J (B v)) w :=
    ((sandwich J).analyticAt (B w)).comp hb
  have hx := analytic_twice hA hc
  have hy := analytic_twice hb hu
  have h₁ := ((pairing hj).analyticAt_bilinear _).comp (hx.prod hb)
  have h₂ := ((pairing hj 1).analyticAt _).comp (hy.mul hb)
  exact h₁.sub h₂

section Continuity
variable {X : Type*} [TopologicalSpace X] {F : X → G →L[ℂ] G} {g : X → ℂ} {x : X}

theorem cont_twice (hf : ContinuousAt F x) (hg : ContinuousAt g x)
    (hu : g x ∈ resolventSet ℂ (F x)) (hne : g x ≠ 0) :
    ContinuousAt (fun v => twice (F v) (g v)) x := by
  have hr := resolvent_continuousAt hf hg hu
  exact ((hg.inv₀ hne).smul (hr.pow 2)).add (((hg.pow 2).inv₀ (pow_ne_zero _ hne)).smul hr)

theorem cont_first (hf : ContinuousAt F x) (hg : ContinuousAt g x)
    (hu : g x ∈ resolventSet ℂ (F x)) (hne : g x ≠ 0) :
    ContinuousAt (fun v => first (F v) (g v)) x :=
  (hg.inv₀ hne).neg.smul (resolvent_continuousAt hf hg hu)

theorem cont_diff (hj : FiniteEnergy J) (hf : ContinuousAt F x)
    {L : X → H →L[ℂ] H} {R : X → G →L[ℂ] G}
    (hl : ContinuousAt L x) (hr : ContinuousAt R x) :
    ContinuousAt (fun v => diff J (F v) (L v) (R v)) x := by
  have h₁ := ((pairing hj).continuous.continuousAt.comp hl).clm_apply hf
  have h₂ := (pairing hj 1).continuous.continuousAt.comp (hr.mul hf)
  exact h₁.sub h₂

theorem cont_curvature (hj : FiniteEnergy J) (hf : ContinuousAt F x) (hg : ContinuousAt g x)
    (hu : g x ∈ resolventSet ℂ (F x)) (hc : g x ∈ resolventSet ℂ (sand J (F x))) (hne : g x ≠ 0) :
    ContinuousAt (fun v => curvature J (F v) (g v)) x :=
  cont_diff hj hf (cont_twice ((sandwich J).continuous.continuousAt.comp hf) hg hc hne)
    (cont_twice hf hg hu hne)

theorem cont_derivative (hj : FiniteEnergy J) (hf : ContinuousAt F x) (hg : ContinuousAt g x)
    (hu : g x ∈ resolventSet ℂ (F x)) (hc : g x ∈ resolventSet ℂ (sand J (F x))) (hne : g x ≠ 0) :
    ContinuousAt (fun v => derivative J (F v) (g v)) x :=
  cont_diff hj hf (cont_first ((sandwich J).continuous.continuousAt.comp hf) hg hc hne)
    (cont_first hf hg hu hne)

variable [FirstCountableTopology X] [LocallyCompactSpace X]

theorem cont_ray (hf : Continuous F) (hg : Continuous g) (hs : ∀ v, IsSelfAdjoint (F v))
    (hp : ∀ v, 0 < (g v).im) :
    Continuous (fun v => ray (g v) (F v)) := by
  have hh : Continuous (Function.uncurry fun v (t : ℝ) => resolvent (t • F v) (g v)) :=
    continuous_iff_continuousAt.mpr fun p =>
      resolvent_continuousAt (f := fun q : X × ℝ => q.2 • F q.1) (g := fun q => g q.1)
        (by fun_prop) (hg.comp continuous_fst).continuousAt (upper_mem (sa_real (hs p.1) _) (hp p.1))
  have hc := continuous_parametric_integral_of_continuous (μ:=volume) hh
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  simpa only [ray,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc] using hc

theorem cont_value (hj : FiniteEnergy J) (hf : Continuous F) (hg : Continuous g)
    (hs : ∀ v, IsSelfAdjoint (F v)) (hp : ∀ v, 0 < (g v).im) :
    Continuous (fun v => value J (F v) (g v)) := by
  have hc : Continuous (fun v => sand J (F v)) := (sandwich J).continuous.comp hf
  exact continuous_iff_continuousAt.mpr fun _ =>
    cont_diff hj hf.continuousAt
      (cont_ray hc hg (fun v => sand_self J (hs v)) hp).continuousAt
      (cont_ray hf hg hs hp).continuousAt

end Continuity
end Defect
end StrictPolya
end
end

/-! ## Twice differentiating a randomly shifted relative trace -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Rows Real Average
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


variable {d : ℕ} {J : H →L[ℂ] G} {B : Random.Sample d → G →L[ℂ] G} {r : ℝ}

def average (J : H →L[ℂ] G) (B : Random.Sample d → G →L[ℂ] G) (r y : ℝ) : ℝ :=
  ∫ ω, extract (value J (B ω) (edge y r)) ∂Random.law d

theorem bend (hj : FiniteEnergy J) (hc : Continuous B) (hs : ∀ ω, IsSelfAdjoint (B ω))
    (hr : 0 < r) {b : ℝ → ℝ}
    (hb : ∀ y ∈ Level.band,
      |∫ ω, extract (curvature J (B ω) (edge y r)) ∂Random.law d| ≤ b y) :
    Level.Bend (average J B r) b := by
  let f := fun y ω => extract (value J (B ω) (edge y r))
  let g := fun y ω => extract (derivative J (B ω) (edge y r))
  let k := fun y ω => extract (curvature J (B ω) (edge y r))
  have hf : Continuous (Function.uncurry f) := extract.continuous.comp
    (cont_value hj (hc.comp continuous_snd) ((edge_cont r).comp continuous_fst)
      (fun p => hs p.2) fun p => edge_upper p.1 hr)
  have hg : Continuous (Function.uncurry g) := by
    refine continuous_iff_continuousAt.mpr fun p => extract.continuous.continuousAt.comp ?_
    exact cont_derivative hj (hc.comp continuous_snd).continuousAt
      ((edge_cont r).comp continuous_fst).continuousAt
      (upper_mem (hs p.2) (edge_upper _ hr)) (upper_mem (sand_self J (hs p.2))
        (edge_upper _ hr)) (edge_ne _ hr)
  have hk : Continuous (Function.uncurry k) := by
    refine continuous_iff_continuousAt.mpr fun p => extract.continuous.continuousAt.comp ?_
    exact cont_curvature hj (hc.comp continuous_snd).continuousAt
      ((edge_cont r).comp continuous_fst).continuousAt
      (upper_mem (hs p.2) (edge_upper _ hr)) (upper_mem (sand_self J (hs p.2))
        (edge_upper _ hr)) (edge_ne _ hr)
  refine ⟨fun y => ∫ ω, g y ω ∂Random.law d,fun y => ∫ ω, k y ω ∂Random.law d,
    Level.diff_average _ hf hg ?_, Level.diff_average _ hg hk ?_,
    Level.continuous_average _ hk,hb⟩
  · exact fun y ω => extract.hasFDerivAt.comp_hasDerivAt y (value_deriv hj (hs ω) hr y)
  · exact fun y ω => extract.hasFDerivAt.comp_hasDerivAt y (curvature_deriv hj (hs ω) hr y)

end Defect
end StrictPolya
end
end

/-! ## Conditional deformation for curvature of the trace -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Rows Real Average
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


variable {d : ℕ} {J : H →L[ℂ] G} {B : Random.Sample d → G →L[ℂ] G} {r : ℝ}

open Multipliers
variable {a : ℝ} {f : ℂ → ℂ}

def density (a t : ℝ) := ‖shiftKernel (deformedArc a t) * deformedVelocity a t‖ / π

theorem density_nonneg (a t : ℝ) : 0 ≤ density a t := by unfold density; positivity

theorem density_cont (a : ℝ) : Continuous (density a) := by
  unfold density deformedArc deformedVelocity shiftKernel
  fun_prop

theorem ellipse_mem {t : ℝ} (a : ℝ) (ht : t ∈ Level.Angles) :
    deformedArc a t ∈ (ellipse a).region := by
  have ht' : π - t ∈ Level.Angles := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have h := (ellipse a).mem_arc ht'
  rwa [ellipse_arc,sub_sub_cancel] at h

theorem arch_bound (hf : AnalyticOnNhd ℂ f (ellipse a).region) :
    |∫ b : Random.Main, extract (f b.val) ∂Random.mainLaw| ≤
       ∫ t in Level.Angles, density a t * ‖f (deformedArc a t)‖ := by
  rw [Random.main_integral (fun t => extract (f t))]
  simp_rw [extract_apply]
  rw [form_deform hf]
  change |∫ t in (0:ℝ)..π, _| ≤ _
  let g := fun t => -((ellipse a).weight t * f ((ellipse a).lift 1 t)).im / π
  have he := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=π) g π
  rw [sub_self,sub_zero] at he
  change |∫ t in (0:ℝ)..π, g t| ≤ _
  rw [← he,intervalIntegral.integral_of_le pi_pos.le,← integral_Icc_eq_integral_Ioc]
  have hc : ContinuousOn (fun t => density a t * ‖f (deformedArc a t)‖) Level.Angles :=
    (density_cont a).continuousOn.mul
      (hf.continuousOn.comp (by unfold deformedArc;fun_prop) (fun _ => ellipse_mem a)).norm
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun t => abs_nonneg _) (hc.integrableOn_compact isCompact_Icc)
    (Eventually.of_forall fun t => ?_))
  dsimp only [g]
  rw [abs_div,abs_neg,abs_of_pos pi_pos,Arc.weight,ellipse_arc,Multipliers.ellipse_velocity,sub_sub_cancel]
  apply (div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) pi_pos.le).trans_eq
  rw [mul_neg,norm_mul,norm_neg,density,div_mul_eq_mul_div]

end Defect
end StrictPolya
end
end

/-! ## Charging the relative trace to the deformed family -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Rows Real Average
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


variable {d : ℕ} {J : H →L[ℂ] G} {B : Random.Sample d → G →L[ℂ] G} {r : ℝ}

open Multipliers
variable {a : ℝ} {i : Index (4*d)} {A : Random.Sample d → ℂ → G →L[ℂ] G}

structure Path (J : H →L[ℂ] G) (i : Index (4*d)) (B : Random.Sample d → G →L[ℂ] G)
    (A : Random.Sample d → ℂ → G →L[ℂ] G) (a : ℝ) : Prop where
  finite : FiniteEnergy J
  continuous : Continuous B
  self : ∀ ω, IsSelfAdjoint (B ω)
  analytic : ∀ ω, AnalyticOnNhd ℂ (A ω) (ellipse a).region
  match_real : ∀ ω (b : Random.Main), B (Random.set i ω b) = A ω b.val
  arch : ∀ p ∈ Level.Angles ×ˢ (univ : Set (Random.Sample d)),
    ContinuousAt (fun q : ℝ × Random.Sample d => A q.2 (deformedArc a q.1)) p
  regular : ∀ ω w, w ∈ (ellipse a).region → ∀ z : ℂ, 0.9988 ≤ z.re → 0 < z.im →
    z ∈ resolventSet ℂ (A ω w) ∧ z ∈ resolventSet ℂ (sand J (A ω w))

def charge (J : H →L[ℂ] G) (A : Random.Sample d → ℂ → G →L[ℂ] G) (a r : ℝ) :
    Level.Charge d := fun y t ω =>
  density a t * ‖curvature J (A ω (deformedArc a t)) (edge y r)‖

theorem charge_nonneg (J : H →L[ℂ] G) (A : Random.Sample d → ℂ → G →L[ℂ] G) (a r y t ω) :
    0 ≤ charge J A a r y t ω :=
  mul_nonneg (density_nonneg _ _) (norm_nonneg _)

theorem Path.regular_charge (h : Path J i B A a) (hr : 0 < r) (hr' : r ≤ 0.0001) :
    Level.Regular (charge J A a r) := by
  intro y hy p hp
  have hu := h.regular p.2 _ (ellipse_mem a hp.1) (edge y r) (Level.lower_edge hy hr')
    (edge_upper y hr)
  exact (((density_cont a).comp continuous_fst).continuousAt.mul
    (cont_curvature h.finite (h.arch p hp) continuousAt_const hu.1 hu.2
      (edge_ne _ hr)).norm).continuousWithinAt

theorem Path.bound (h : Path J i B A a) (hr : 0 < r) (hr' : r ≤ 0.0001) :
    Level.Account (average J B r) (charge J A a r) := by
  have hc := h.regular_charge hr hr'
  refine ⟨hc,bend h.finite h.continuous h.self hr ?hr'₀⟩
  case hr'₀ =>
    intro y hy
    let f := fun ω => extract (curvature J (B ω) (edge y r))
    have hf : Continuous f := by
      refine continuous_iff_continuousAt.mpr fun ω => extract.continuous.continuousAt.comp ?_
      exact cont_curvature h.finite h.continuous.continuousAt continuousAt_const
        (upper_mem (h.self ω) (edge_upper y hr)) (upper_mem (sand_self J (h.self ω))
          (edge_upper y hr)) (edge_ne y hr)
    change |∫ ω, f ω ∂Random.law d| ≤ _
    rw [Random.condition (Level.integrable _ hf) i, Level.total,integral_integral_swap (hc.int hy)]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) (hc.int hy).integral_prod_right
      (Eventually.of_forall fun ω => ?_))
    have ha : AnalyticOnNhd ℂ (fun w => curvature J (A ω w) (edge y r)) (ellipse a).region := by
      intro w hw
      obtain ⟨hu,hv⟩ := h.regular ω w hw (edge y r) (Level.lower_edge hy hr') (edge_upper y hr)
      exact analytic_curvature h.finite (h.analytic ω _ hw) hu hv
    dsimp only [f]
    simp_rw [h.match_real]
    simp only [charge]
    exact arch_bound (a:=a) (f:=fun w => curvature J (A ω w) (edge y r)) ha

end Defect
end StrictPolya
end
end
