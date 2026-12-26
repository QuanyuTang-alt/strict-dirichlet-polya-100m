/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Average.Order
public import StrictPolya.Average.Regularized
public import StrictPolya.Channel.Phase
public import StrictPolya.Defect.Commutator
public import StrictPolya.Diagonal.Comparison
public import StrictPolya.Geometry.EllipseIntegrals
public import StrictPolya.Geometry.EllipseWeight
public import StrictPolya.Geometry.SignedSum
public import StrictPolya.Multipliers.Criterion
public import StrictPolya.Multipliers.Polynomial
public import StrictPolya.Rows.TailMarginals
import Mathlib.Tactic

/-! # Weighted resolvent estimates on the early rows -/

/-! ## Intertwining identities and weighted factorization of the row resolvent -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}
variable {U D R S W J X Y : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem pull (ha : z ∈ resolventSet ℂ A) (hb : z ∈ resolventSet ℂ B)
    (g : H →L[ℂ] H) :
    resolvent A z * g - g * resolvent B z =
      resolvent A z * (A*g-g*B) * resolvent B z := by
  have he : A*g-g*B = g*(z • 1 - B) - (z • 1 - A)*g := by
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]; abel
  rw [he,mul_sub,sub_mul,← mul_assoc _ (z • 1 - A),operator_resolvent_left_inverse _ ha,
    one_mul,← mul_assoc (resolvent A z) g,mul_assoc _ (z • 1 - B),
    operator_resolvent_right_inverse _ hb,mul_one]

omit [CompleteSpace H] in
theorem difference (ha : z ∈ resolventSet ℂ (A*U)) (hb : z ∈ resolventSet ℂ (B*U)) :
    rowR z A U - rowR z B U = rowR z A U * (A-B) * rowR z B U := by
  have h := pull ha hb 1
  rw [mul_one,one_mul,mul_one,one_mul,← sub_mul] at h
  rw [rowR,rowR,← mul_sub,h]
  simp only [mul_assoc]

omit [CompleteSpace H] in
theorem commute (ha : z ∈ resolventSet ℂ (A*U)) (h : U*X = X*U) :
    rowR z A U * X - X * rowR z A U =
    rowR z A U * (A*X-X*A) * rowR z A U := by
  rw [rowR,mul_assoc,← mul_assoc X,← h,mul_assoc U X,← mul_sub,pull ha ha X,
    mul_assoc A U X,h,← mul_assoc A,← mul_assoc X,← sub_mul]
  simp only [mul_assoc]

omit [CompleteSpace H] in
theorem right_support (ha : z ∈ resolventSet ℂ (A*U)) (hz : z ≠ 0) (h : U*X = U) :
    rowR z A U * X = rowR z A U := by
  have ht : z • rowR z A U - rowR z A U * (A*U) = U := by
    rw [rowR,← mul_smul_comm,mul_assoc U (resolvent _ _),← mul_sub]
    rw [show z • resolvent (A*U) z = resolvent (A*U) z * (z • 1) by
      rw [mul_smul_comm,mul_one],← mul_sub,
      operator_resolvent_left_inverse _ ha,mul_one]
  have he := congrArg (fun L : H →L[ℂ] H => L*X) ht
  simp only [sub_mul,smul_mul_assoc,mul_assoc,h] at he ht
  exact smul_right_injective _ hz (sub_left_inj.mp (he.trans ht.symm))

structure Factor (W R : H →L[ℂ] H) : Prop where
  contract : ∃ C : H →L[ℂ] H, ‖C‖ ≤ 1 ∧ R = W*C*W

theorem factor (ha : z ∈ resolventSet ℂ (A*U)) (hz : z ≠ 0)
    (hs : IsSelfAdjoint A) (hw : W * J * U = U) (hj : U * (adjoint J * W) = U)
    (hl : ∀ v, ‖J (U v)‖^2 ≤ (⟪U v,z • v⟫_ℂ).im) :
    Factor W (rowR z A U) := by
  refine ⟨_,rowR_contraction ha (dissipative_sa hs) J hl,?_⟩
  have ht : W*J*rowR z A U = rowR z A U := by rw [rowR,← mul_assoc,hw]
  rw [← mul_assoc W,← mul_assoc W,ht,mul_assoc,right_support ha hz hj]

end Signed
end StrictPolya
end
end

/-! ## Hilbert--Schmidt bounds for the first and second traces -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}
variable {U D R S W J X Y : H →L[ℂ] H}

def wrap (W X : H →L[ℂ] H) := W*X*W

theorem Factor.cross (hr : Factor W R) (hs : Factor W S)
    (hx : Nuclear X) (_hy : Nuclear Y)
    (ex : FiniteEnergy (wrap W X)) (ey : FiniteEnergy (wrap W Y)) :
    ‖tr (R*X*S*Y)‖ ≤ Defect.hs (wrap W X) * Defect.hs (wrap W Y) := by
  obtain ⟨C,hc,rfl⟩ := hr.contract
  obtain ⟨D,hd,rfl⟩ := hs.contract
  have hn : Nuclear (C*W*X*(W*D*W)*Y) :=
    ((hx.mul_left _).mul_right _).mul_right _
  have he : tr (W*C*W*X*(W*D*W)*Y) = tr (C*(wrap W X*(D*wrap W Y))) := by
    calc
      _ = tr (W*(C*W*X*(W*D*W)*Y)) := by simp only [mul_assoc]
      _ = _ := by rw [tr_mul_comm hn]; simp only [wrap,mul_assoc]
  rw [he]
  have hD : FiniteEnergy (D * wrap W Y) := ey.comp_left D
  apply (cross_bound ex hD C).trans
  have hl : Defect.hs (D * wrap W Y) ≤ Defect.hs (wrap W Y) :=
    (hs_left ey D).trans (mul_le_of_le_one_left (hs_pos _) hd)
  exact mul_le_mul (mul_le_of_le_one_left (hs_pos _) hc) hl (hs_pos _) (hs_pos _)

theorem Factor.remainder (ha : z ∈ resolventSet ℂ (A*U))
    {s : ℝ} (hp : 0 ≤ s) (ha' : z ∈ resolventSet ℂ ((A+s • D)*U))
    (h₀ : Factor W (rowR z A U)) (h₁ : Factor W (rowR z (A+s • D) U))
    (hn : Nuclear D) (he : FiniteEnergy (wrap W D)) :
    ‖tr (rowR z (A+s • D) U * D) - tr (rowR z A U * D)‖ ≤ s * energy (wrap W D) := by
  rw [← tr_sub (hn.mul_left _) (hn.mul_left _),← sub_mul,difference ha' ha,
    add_sub_cancel_left,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,tr_real,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg hp,← hs_sq,pow_two]
  exact mul_le_mul_of_nonneg_left (h₁.cross h₀ hn hn he he) hp

end Signed
end StrictPolya
end
end

/-! ## Commutator cancellation in the first variation -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}
variable {U D R S W J X Y : H →L[ℂ] H}

variable {L : H →L[ℂ] H}

theorem cycle (hl : Nuclear L) (hxy : X*Y = Y*X) (R : H →L[ℂ] H) :
    tr (R*(X*L*Y - Y*L*X)) =
      tr ((R*X-X*R)*(L*Y)) - tr ((R*Y-Y*R)*(L*X)) := by
  have he : tr (X*R*(L*Y)) = tr (Y*R*(L*X)) := by
    rw [mul_assoc X,mul_assoc Y,tr_mul_comm ((hl.mul_right Y).mul_left R) X,
      tr_mul_comm ((hl.mul_right X).mul_left R) Y]
    simp only [mul_assoc,hxy]
  rw [mul_sub,tr_sub (((hl.mul_left X).mul_right Y).mul_left R)
    (((hl.mul_left Y).mul_right X).mul_left R),sub_mul,sub_mul,
    tr_sub ((hl.mul_right Y).mul_left _) ((hl.mul_right Y).mul_left _),
    tr_sub ((hl.mul_right X).mul_left _) ((hl.mul_right X).mul_left _),he]
  simp only [mul_assoc]
  abel

theorem single (ha : z ∈ resolventSet ℂ (A*U))
    (hr : Factor W (rowR z A U)) (hn : Nuclear A) (hl : Nuclear L)
    (hx : U*X = X*U) (hy : U*Y = Y*U) (hxy : X*Y = Y*X)
    (ex : FiniteEnergy (wrap W (A*X-X*A)))
    (ey : FiniteEnergy (wrap W (A*Y-Y*A)))
    (elx : FiniteEnergy (wrap W (L*X))) (ely : FiniteEnergy (wrap W (L*Y))) :
    ‖tr (rowR z A U * (X*L*Y-Y*L*X))‖ ≤
    hs (wrap W (A*X-X*A)) * hs (wrap W (L*Y)) +
    hs (wrap W (A*Y-Y*A)) * hs (wrap W (L*X)) := by
  rw [cycle hl hxy,commute ha hx,commute ha hy]
  apply (norm_sub_le _ _).trans
  exact add_le_add
    (hr.cross hr ((hn.mul_right X).sub (hn.mul_left X)) (hl.mul_right Y) ex ely)
    (hr.cross hr ((hn.mul_right Y).sub (hn.mul_left Y)) (hl.mul_right X) ey elx)

theorem trace_sum {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H)
    (hf : ∀ j ∈ s, Nuclear (f j)) : tr (∑ j ∈ s, f j) = ∑ j ∈ s, tr (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have h := fun l hl => hf l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hj,Finset.sum_insert hj,tr_add (hf j (Finset.mem_insert_self _ _))
      (Finset.sum_induction f Nuclear (fun _ _ ha hb => ha.add hb) Nuclear.zero h),ih h]

end Signed
end StrictPolya
end
end

/-! ## Elliptical deformation of the signed first variation -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}
open Multipliers
variable {D : H →L[ℂ] H} {F : Family H} {V : ℂ → H →L[ℂ] H}
variable {u v : ℝ → ℝ}

abbrev arc := ellipse (1/4)

def pay (u : ℝ → ℝ) (θ : ℝ) := ellipseKernel θ / π * u θ

theorem deformation {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f arc.region)
    {g : ℝ → ℝ} (hi : IntervalIntegrable g volume 0 π)
    (h : ∀ θ ∈ Ioo (0:ℝ) π, ellipseKernel θ / π * ‖f (deformedArc (1/4) θ)‖ ≤ g θ) :
    (∫ b : ℝ, extract (f b) ∂shiftLaw) ≤ ∫ θ in 0..π, g θ := by
  simp_rw [extract_apply]
  rw [form_deform hf]
  have hi' : IntervalIntegrable (fun t => g (π-t)) volume 0 π := by
    simpa only [sub_zero,sub_self] using (hi.comp_sub_left π).symm
  have he : (∫ t in (0:ℝ)..π, g (π-t)) = ∫ t in (0:ℝ)..π, g t := by
    rw [intervalIntegral.integral_comp_sub_left,sub_zero,sub_self]
  rw [← he]
  apply intervalIntegral.integral_mono_on_of_le_Ioo arc.le
    ((arc.continuous_weighted hf).im.neg.div_const π).intervalIntegrable hi'
  intro t ht
  change t ∈ Ioo (0:ℝ) π at ht
  refine le_trans ?_ (h (π-t) ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩)
  apply (div_le_div_of_nonneg_right
    ((neg_le_abs _).trans (Complex.abs_im_le_norm _)) pi_pos.le).trans
  rw [norm_mul,Arc.weight,ellipse_arc,Multipliers.ellipse_velocity, mul_neg,norm_neg,ellipseKernel]
  exact le_of_eq (by ring)

structure Deform (F : Family H) (V : ℂ → H →L[ℂ] H) (z : ℂ) : Prop where
  sector : Sector z 1
  regular : AnalyticOnNhd ℂ V arc.region
  real : ∀ b ∈ Icc (-1:ℝ) 1, F.T b * F.T b = V b
  upper : ∀ w ∈ arc.region, UpperForm z (V w)

theorem Deform.mem (h : Deform F V z) (ha : Nuclear A) (hs : IsSelfAdjoint A)
    {w : ℂ} (hw : w ∈ arc.region) : z ∈ resolventSet ℂ (A * V w) :=
  row_mem ha.compact (dissipative_sa hs) h.sector.ne (h.upper w hw)

theorem Deform.rate (h : Deform F V z) (ha : Nuclear A) (hs : IsSelfAdjoint A)
    (hn : Nuclear D) (ht : IsSelfAdjoint D) (s : ℝ)
    {g : ℝ → ℝ} (hi : IntervalIntegrable g volume 0 π)
    (hb : ∀ θ ∈ Ioo (0:ℝ) π,
      ellipseKernel θ / π * ‖tr (rowR z (A+s • D) (V (deformedArc (1/4) θ)) * D)‖ ≤ g θ) :
    (∫ b, F.rate z A D b s ∂shiftLaw) ≤ ∫ θ in 0..π, g θ := by
  let f := fun w => tr (rowR z (A+s • D) (V w) * D)
  have ha' := ha.add (nuclear_real hn s)
  have hs' := hs.add (sa_real ht s)
  have hf : AnalyticOnNhd ℂ f arc.region := fun w hw =>
    ((traceFun hn).analyticAt _).comp
      (analytic_rowR (h.regular w hw) (h.mem ha' hs' hw))
  refine le_trans (le_of_eq ?_) (deformation hf hi hb)
  apply integral_congr_ae
  filter_upwards [ae_shiftLaw] with b hb'
  rw [Family.rate,F.response_eq ha'.compact hs' h.sector.upper hb',h.real b hb']

end Signed
end StrictPolya
end
end

/-! ## From the linear and quadratic estimates to inclusive counts -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}
open Multipliers
variable {D : H →L[ℂ] H} {F : Family H} {V : ℂ → H →L[ℂ] H}
variable {u v : ℝ → ℝ}

def Controls (z : ℂ) (A D : H →L[ℂ] H) (V : ℂ → H →L[ℂ] H)
    (u v : ℝ → ℝ) :=
  ∀ θ ∈ Ioo (0:ℝ) π, ∀ s ∈ Icc (0:ℝ) 1,
    ‖tr (rowR z (A+s • D) (V (deformedArc (1/4) θ)) * D)‖ ≤ u θ + 2*s*v θ

theorem Deform.rate_cost (h : Deform F V z) (ha : Nuclear A) (hs : IsSelfAdjoint A)
    (hn : Nuclear D) (ht : IsSelfAdjoint D) (hb : Controls z A D V u v)
    (hi : IntervalIntegrable (pay u) volume 0 π) (hj : IntervalIntegrable (pay v) volume 0 π)
    {s : ℝ} (hp : s ∈ Icc (0:ℝ) 1) :
    (∫ b, F.rate z A D b s ∂shiftLaw) ≤ (∫ θ in 0..π, pay u θ) + 2*s*(∫ θ in 0..π, pay v θ) := by
  rw [← intervalIntegral.integral_const_mul (2*s),
    ← intervalIntegral.integral_add hi (hj.const_mul (2*s))]
  refine h.rate ha hs hn ht s (hi.add (hj.const_mul _)) ?_
  intro θ hθ
  apply (mul_le_mul_of_nonneg_left (hb θ hθ s hp)
    (div_nonneg (ellipseKernel_nonneg _) pi_pos.le)).trans
  exact le_of_eq (by unfold pay; ring)

theorem linear_mean (a b : ℝ) :
    (∫ s in Icc (0:ℝ) 1, a + 2*s*b) = a+b := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add intervalIntegrable_const
      (show IntervalIntegrable (fun s : ℝ => 2*s*b) volume 0 1 from
        (by fun_prop : Continuous (fun s : ℝ => 2*s*b)).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul,integral_id]
  simp [smul_eq_mul]

theorem Deform.mean (h : Deform F V z) (ha : Nuclear A) (hs : IsSelfAdjoint A)
    (hn : Nuclear D) (ht : IsSelfAdjoint D) (hb : Controls z A D V u v)
    (hi : IntervalIntegrable (pay u) volume 0 π) (hj : IntervalIntegrable (pay v) volume 0 π) :
    (∫ b, regularized z (F.mat (A+D) b) ∂shiftLaw) -
    (∫ b, regularized z (F.mat A b) ∂shiftLaw) ≤
      (∫ θ in 0..π, pay u θ) + ∫ θ in 0..π, pay v θ := by
  have hz := h.sector.upper
  rw [← integral_sub (F.regularized_integrable (ha.add hn) (hs.add ht) hz)
    (F.regularized_integrable ha hs hz),
    integral_congr_ae (F.regularized_increment ha hn hs ht hz),
    integral_integral_swap (F.rate_integrable hn hs ht hz),← linear_mean]
  have hi' (a b : ℝ) : IntegrableOn (fun s => a + 2*s*b) (Icc (0:ℝ) 1) :=
    (by fun_prop : Continuous (fun s => a + 2*s*b)).integrableOn_Icc
  exact setIntegral_mono_on (F.rate_integrable hn hs ht hz).integral_prod_right
    (hi' _ _) measurableSet_Icc (fun _ hp => h.rate_cost ha hs hn ht hb hi hj hp)

theorem inclusive_change (ha : Nuclear A) (hs : IsSelfAdjoint A)
    (hn : Nuclear D) (ht : IsSelfAdjoint D)
    (hd : ∀ z, Sector z 1 → Deform F V z ∧ Controls z A D V u v)
    (hi : IntegrableOn (pay u) (Icc (0:ℝ) π)) (hj : IntegrableOn (pay v) (Icc (0:ℝ) π)) :
    (∫ b, F.n (A+D) 1 b ∂shiftLaw) - (∫ b, F.n A 1 b ∂shiftLaw) ≤
      ∫ θ in Icc (0:ℝ) π, pay u θ + pay v θ := by
  rw [integral_add hi hj,integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le pi_pos.le,
    ← intervalIntegral.integral_of_le pi_pos.le]
  refine le_of_tendsto ((F.tendsto_regularized_mean (ha.add hn) (hs.add ht) zero_lt_one).sub
    (F.tendsto_regularized_mean ha hs zero_lt_one)) ?_
  filter_upwards [edge_sector] with r hr
  exact (hd _ hr).1.mean ha hs hn ht (hd _ hr).2
    ((intervalIntegrable_iff_integrableOn_Icc_of_le pi_pos.le).mpr hi)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le pi_pos.le).mpr hj)

theorem from_factor {U W : H →L[ℂ] H} (ha : z ∈ resolventSet ℂ (A*U)) {s : ℝ} (hp : 0 ≤ s)
    (ha' : z ∈ resolventSet ℂ ((A+s • D)*U))
    (h₀ : Factor W (rowR z A U)) (h₁ : Factor W (rowR z (A+s • D) U))
    (hn : Nuclear D) (he : FiniteEnergy (wrap W D))
    {a b : ℝ} (hl : ‖tr (rowR z A U * D)‖ ≤ a) (hq : energy (wrap W D) ≤ 2*b) :
    ‖tr (rowR z (A+s • D) U * D)‖ ≤ a + 2*s*b := by
  have h := (Factor.remainder ha hp ha' h₀ h₁ hn he).trans (mul_le_mul_of_nonneg_left hq hp)
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add hl
    (by rw [norm_sub_rev]; exact h.trans (le_of_eq (by ring))))

end Signed
end StrictPolya
end
end

/-! ## Analyticity, positivity and reciprocal weights on an early row -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open Multipliers
variable {d : ℕ} {k : Fin (4*d)} {z : ℂ} {θ : ℝ}
variable (p : Line (some k))

include p in
theorem height (hk : Rows.head (some k)) : Channel.height (some k) = 1/4 := by
  have hd : 100000000 ≤ d := by
    exact p.hd
  exact Channel.height_early (show Channel.early (some k) from
    ⟨head_first hd hk,lt_trans (head_axis hd hk) (earlyLength_bounds hd).1⟩)

theorem deform (hk : Rows.head (some k)) (hz : Sector z 1) :
    Deform p.family p.profile.op z := by
  refine ⟨hz,?_,p.profile.family_sq p.real_axis,?_⟩
  · intro w hw
    apply p.profile.op_analytic
    exact Channel.regular p (by rw [height p hk]; exact hw)
  · intro w hw
    apply upperForm
    apply p.amp.upper hz
    intro ξ
    have hh := Channel.phase p (w:=w) (by rw [height p hk]; exact hw) ξ
    exact ⟨hh.1,hh.2.trans (by norm_num)⟩

theorem regular (hk : Rows.head (some k)) (hθ : θ ∈ Icc (0:ℝ) π) :
    p.profile.regular (deformedArc (1/4) θ) := by
  apply Channel.regular
  rw [height p hk]
  have ht : π-θ ∈ Icc (0:ℝ) π := ⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩
  have h := arc.mem_arc ht
  rwa [ellipse_arc,sub_sub_cancel] at h

def amplitude (θ : ℝ) : C(carrier p.hd (some k),ℝ) where
  toFun ξ := levelProfile (p.raw (cos θ) ξ)
  continuous_toFun := continuous_levelProfile.comp
    ((radialGap_continuous d).comp
      (continuous_subtypeVal.add (continuous_const (y:=p.shift (cos θ)))))

def scale (θ : ℝ) : C(carrier p.hd (some k),ℝ) where
  toFun ξ := ellipseGap θ * gamma p.hd (some k) ξ / amplitude p θ ξ
  continuous_toFun := (continuous_const.mul (gamma p.hd (some k)).continuous).div
    (amplitude p θ).continuous (fun _ => (levelProfile_pos _).ne')

theorem scale_pos (hθ : θ ∈ Ioo (0:ℝ) π) (ξ : carrier p.hd (some k)) :
    0 < scale p θ ξ := div_pos (mul_pos (ellipseGap_pos hθ) (gamma_pos ξ)) (levelProfile_pos _)

theorem scale_estimate (hk : Rows.head (some k)) (hj : (axis k).val < 50)
    (hθ : θ ∈ Ioo (0:ℝ) π) (hz : Sector z 1) (ξ : carrier p.hd (some k))
    (hn : p.profile.value (deformedArc (1/4) θ) ξ ≠ 0) :
    scale p θ ξ ≤ (z / p.profile.value (deformedArc (1/4) θ) ξ).im := by
  have hθ' := Ioo_subset_Icc_self hθ
  have hr := regular p hk hθ'
  have he := Early.diagweight_first p hj hθ' (carrier_first (head_first p.hd hk) ξ.2)
    hz.upper.le (by simpa using hz.re) (p.amp.active hr hn) (gamma_pos ξ)
  rw [p.amp.symbol hr,show p.profile.gap (deformedArc (1/4) θ) ξ =
    Early.argument p θ ξ from (Early.argument_eq p θ ξ).symm]
  exact he

end Signed
end StrictPolya
end
end

/-! ## The reciprocal square root and its inverse on the active set -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open Multipliers
variable {d : ℕ} {k : Fin (4*d)} {z : ℂ} {θ : ℝ}

variable {K : Set (Ambient d)} [CompactSpace K]

theorem act_comm (f : C(K,ℂ)) (b : RealSymbol d) :
    act K f * b.op = b.op * act K f := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [act_ae f (b.op x),b.coeFn x,b.coeFn (act K f x),act_ae f x] with ξ h1 h2 h3 h4
  change act K f (b.op x) ξ = b.op (act K f x) ξ
  rw [h1,h2,h3,h4,mul_left_comm]

theorem act_support {f : C(K,ℂ)} {b : RealSymbol d}
    (h : ∀ ξ : K, f ξ ≠ 0 → b ξ = 1) :
    b.op * act K f = act K f := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [b.coeFn (act K f x),act_ae f x] with ξ h1 h2
  change b.op (act K f x) ξ = act K f x ξ
  rw [h1,h2]
  by_cases hk : ξ ∈ K
  · rw [extend_mem _ hk]
    by_cases hf : f ⟨ξ,hk⟩ = 0
    · simp [hf]
    · simp only [show b ξ = 1 from h _ hf,Complex.ofReal_one,one_mul]
  simp [extend_out _ hk]

theorem act_imaginary {f : C(K,ℂ)} {J : RealSymbol d}
    (h : ∀ ξ : K, f ξ ≠ 0 → J ξ ^2 ≤ (z / f ξ).im) (x : Frequency d) :
    ‖J.op (act K f x)‖^2 ≤ (⟪act K f x,z • x⟫_ℂ).im := by
  let y := J.op (act K f x)
  have he : (⟪y,y⟫_ℂ).re = ‖y‖^2 := by
    rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re]
  change ‖y‖^2 ≤ _
  rw [← he,re_inner,im_inner]
  apply integral_mono_ae (L2.integrable_inner (𝕜:=ℂ) y y).re (L2.integrable_inner (𝕜:=ℂ) (act K f x) (z • x)).im
  filter_upwards [act_ae f x,J.coeFn (act K f x),Lp.coeFn_smul z x] with ξ hu hj hx
  simp only [y,hj,hu,hx,Pi.smul_apply,smul_eq_mul,RCLike.re_eq_complex_re,RCLike.im_eq_complex_im,im_div_mul,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re]
  by_cases hk : ξ ∈ K
  · rw [extend_mem _ hk]
    by_cases hf : f ⟨ξ,hk⟩ = 0
    · simp [hf]
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_right (h _ hf) (sq_nonneg _)
  simp [extend_out _ hk]

end Signed
end StrictPolya
end
end

/-! ## Factoring the sandwiched resolvent with support-restricted weights -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open Multipliers
variable {d : ℕ} {k : Fin (4*d)} {z : ℂ} {θ : ℝ}
variable (p : Line (some k))

def inverseScale (hθ : θ ∈ Ioo (0:ℝ) π) : C(carrier p.hd (some k),ℝ) where
  toFun ξ := (scale p θ ξ)⁻¹
  continuous_toFun := (scale p θ).continuous.inv₀ fun ξ => (scale_pos p hθ ξ).ne'

def weight (hθ : θ ∈ Ioo (0:ℝ) π) : RealSymbol d :=
  maskOn (support_measurableSet (some k)) * (realSymbol (inverseScale p hθ)).root

def direct (θ : ℝ) : RealSymbol d := (realSymbol (scale p θ)).root

theorem direct_sq (hθ : θ ∈ Ioo (0:ℝ) π) (ξ : carrier p.hd (some k)) :
    direct p θ ξ ^ 2 = scale p θ ξ := by
  change √(Multipliers.extend (scale p θ) ξ) ^ 2 = _
  rw [extend_mem _ ξ.2,sq_sqrt (scale_pos p hθ ξ).le]

theorem weight_product (hθ : θ ∈ Ioo (0:ℝ) π) (ξ : carrier p.hd (some k))
    (h : (ξ : Ambient d) ∈ Rows.support (some k)) :
    (weight p hθ * direct p θ) ξ = 1 := by
  rw [RealSymbol.mul_apply,weight,RealSymbol.mul_apply,maskOn_val,ite_eq_left h,one_mul]
  change √(Multipliers.extend (inverseScale p hθ) ξ) * √(Multipliers.extend (scale p θ) ξ) = _
  rw [extend_mem _ ξ.2,extend_mem _ ξ.2]
  change √((scale p θ ξ)⁻¹) * √(scale p θ ξ) = _
  rw [sqrt_inv,inv_mul_cancel₀ (sqrt_pos.mpr (scale_pos p hθ ξ)).ne']

theorem weight_identity (hθ : θ ∈ Ioo (0:ℝ) π) (ξ : Ambient d) :
    weight p hθ ξ ^ 2 * rowMajorant ξ =
    if ξ ∈ Rows.support (some k) then levelProfile (p.raw (cos θ) ξ) / ellipseGap θ else 0 := by
  rw [weight,RealSymbol.mul_apply,maskOn_val]
  split_ifs with h
  · have hx : ξ ∈ carrier p.hd (some k) := subset_closure h
    let u : carrier p.hd (some k) := ⟨ξ,hx⟩
    rw [one_mul,RealSymbol.root_apply]
    change √(Multipliers.extend (inverseScale p hθ) ξ) ^ 2 * _ = _
    rw [extend_mem _ hx]
    change √((scale p θ u)⁻¹) ^ 2 * _ = _
    rw [sq_sqrt (inv_nonneg.mpr (scale_pos p hθ u).le)]
    have he : scale p θ u = ellipseGap θ * rowMajorant ξ /
        levelProfile (p.raw (cos θ) ξ) := by
      change ellipseGap θ * gamma p.hd (some k) u / amplitude p θ u = _
      rw [gamma_eq]
      rfl
    rw [he,inv_div]
    have hp : 0 < rowMajorant ξ := (gamma_eq u) ▸ gamma_pos u
    rw [div_mul_eq_div_div,div_mul_cancel₀ _ hp.ne']
  simp

theorem arc_mem (hθ : θ ∈ Icc (0:ℝ) π) : deformedArc (1/4) θ ∈ arc.region := by
  have ht : π-θ ∈ Icc (0:ℝ) π := ⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩
  have h := arc.mem_arc ht
  rwa [ellipse_arc,sub_sub_cancel] at h

theorem row_factor {A : ScalarOp d} (ha : Nuclear A) (hs : IsSelfAdjoint A)
    (hk : Rows.head (some k)) (hj : (axis k).val < 50)
    (hθ : θ ∈ Ioo (0:ℝ) π) (hz : Sector z 1) :
    Factor (weight p hθ).op (rowR z A (p.profile.op (deformedArc (1/4) θ))) := by
  let V := p.profile.op (deformedArc (1/4) θ)
  have hr := regular p hk (Ioo_subset_Icc_self hθ)
  have hw : (weight p hθ).op * (direct p θ).op * V = V := by
    rw [← RealSymbol.op_mul]
    apply act_support
    exact fun ξ hn => weight_product p hθ ξ (p.amp.active hr hn).1
  refine Signed.factor ((deform p hk hz).mem ha hs (arc_mem (Ioo_subset_Icc_self hθ)))
    hz.ne hs hw ?_ ?_
  · rw [RealSymbol.adjoint_op,(RealSymbol.op_commute (direct p θ) (weight p hθ)).eq,
      ← RealSymbol.op_mul,Profile.op,act_comm,RealSymbol.op_mul]
    exact hw
  · apply act_imaginary
    intro ξ hn
    rw [direct_sq p hθ]
    exact scale_estimate p hk hj hθ hz ξ hn

end Signed
end StrictPolya
end
end

/-! ## The perturbation on a signed diagonal block -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

def original (i : Step) : ScalarOp d :=
  pairedFiniteBlockEntry (Diagonal.full hd hs) (row hd i) (row hd i)

def modified (i : Step) : ScalarOp d :=
  pairedFiniteBlockEntry (corrected hs hd (fields hd)) (row hd i) (row hd i)

def delta (i : Step) : ScalarOp d := modified hd hs i - original hd hs i

def center (i : Step) := rotationEntry (system d) (row hd i) none

theorem center_eq (i : Step) (ξ : Ambient d) : center hd i ξ = w hd i ξ := rfl

theorem original_sa (i : Step) : IsSelfAdjoint (original hd hs i) :=
  entry_selfAdjoint (Diagonal.full_sa hd hs) _

theorem modified_sa (i : Step) : IsSelfAdjoint (modified hd hs i) :=
  entry_selfAdjoint (corrected_selfAdjoint hs hd _) _

theorem delta_sa (i : Step) : IsSelfAdjoint (delta hd hs i) :=
  by
    have hm : adjoint (modified hd hs i) = modified hd hs i := modified_sa hd hs i
    have ho : adjoint (original hd hs i) = original hd hs i := original_sa hd hs i
    change adjoint (modified hd hs i - original hd hs i) = _
    rw [map_sub,hm,ho]
    rfl

theorem field_off {j i : Step} (h : j ∉ pairs i) (ξ : Ambient d) : fieldEntry hd j i ξ = 0 := by
  by_contra hn
  exact h (mem_pairs.mpr (field_order hd hn).symm)

theorem op_off {j i : Step} (h : j ∉ pairs i) : (fields hd j i).op = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [(fields hd j i).coeFn x,Lp.coeFn_zero ℂ 2 (angularFrequencyMeasure d)] with ξ hx hz
  change (fields hd j i).op x ξ = (0 : Frequency d) ξ
  rw [hx,hz,fields_apply,field_off hd h,Complex.ofReal_zero,zero_mul]
  rfl

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem original_nuc (i : Step) : Nuclear (original hd hs i) :=
  entry_nuclear (Diagonal.full_nuclear hd hs) _ _

theorem modified_nuc (i : Step) : Nuclear (modified hd hs i) :=
  entry_nuclear (corrected_nuclear hs hd _) _ _

theorem delta_nuc (i : Step) : Nuclear (delta hd hs i) :=
  (modified_nuc hd hs i).sub (original_nuc hd hs i)

def term (j i : Step) : ScalarOp d :=
  (center hd i).op * skew hs hd j * (fields hd j i).op -
    (fields hd j i).op * skew hs hd j * (center hd i).op

theorem term_nuc (j i : Step) : Nuclear (term hd hs j i) :=
  (((skew_nuclear hs hd j).mul_left _).mul_right _).sub
    (((skew_nuclear hs hd j).mul_left _).mul_right _)

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem delta_eq (i : Step) : delta hd hs i = ∑ j ∈ pairs i, term hd hs j i := by
  rw [delta,modified,original,Diagonal.full,← neg_sub,corrected_entry_difference,
    ← Finset.sum_neg_distrib]
  refine Eq.trans (b:=∑ j : Step, term hd hs j i) ?_ ?_
  · apply Finset.sum_congr rfl
    intro j _
    rw [neg_sub]
    rfl
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ h
  simp only [term,op_off hd h,mul_zero,zero_mul,sub_self]

end Signed
end StrictPolya
end
end

/-! ## Squared Hilbert–Schmidt norms on the deformed arc -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000

namespace Signed
open Rows Average Defect Real

open SignedPrice
variable {d : ℕ} {Ω : Set (Ambient d)} {θ : ℝ} {z : ℂ}
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

variable (i : Step) (ω : Random.Sample d) (hθ : θ ∈ Ioo (0:ℝ) π)

def maskWeight (h : θ ∈ Ioo (0:ℝ) π) : RealSymbol d :=
  weight (Random.line hd (some (Rows.step hd i)) ω) h

def kernel (Ω : Set (Ambient d)) (h : θ ∈ Ioo (0:ℝ) π)
    (a : Ambient d → Ambient d → ℝ) : Kernel d :=
  fun ξ η => ((maskWeight hd i ω h ξ : ℂ) * rowKernel Ω (majorant hd) a ξ η) *
    (maskWeight hd i ω h η : ℂ)

variable {a : Ambient d → Ambient d → ℝ} {B : ScalarOp d}

theorem kernel_of (hb : HasKernel B (rowKernel Ω (majorant hd) a)) :
    HasKernel (wrap (maskWeight hd i ω hθ).op B) (kernel hd i ω Ω hθ a) :=
  (hb.mul_left (maskWeight hd i ω hθ)).mul_right _

theorem wrap_finite (hb : Nuclear B) (w : RealSymbol d) : FiniteEnergy (wrap w.op B) :=
  Diagonal.finite_energy ((hb.mul_left _).mul_right _)

theorem mask_sq (ξ : Ambient d) :
    maskWeight hd i ω hθ ξ ^ 2 * rowMajorant ξ =
      if ξ ∈ support (row hd i) then symbol hd i ω θ ξ / ellipseGap θ else 0 :=
  weight_identity _ hθ ξ

theorem kernel_eq (Ω : Set (Ambient d)) (a : Ambient d → Ambient d → ℝ) (ξ η : Ambient d) :
    ‖kernel hd i ω Ω hθ a ξ η‖^2 =
    if ξ ∈ support (row hd i) ∧ η ∈ support (row hd i) then
      symbol hd i ω θ ξ * symbol hd i ω θ η / (ellipseGap θ)^2 *
        ‖domainFourierIndicator Ω (ξ-η)‖^2 * a ξ η ^2 else 0 := by
  simp only [kernel,rowKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs,majorant_root_sq]
  rw [show ∀ r s x y A F : ℝ, r * (x*A*y*F)*s = r*x*(s*y)*F*A by intros; ring,
    mask_sq,mask_sq]
  split_ifs with h l t <;> simp_all only [and_self,not_true_eq_false,and_false,false_and,
    not_false_eq_true,zero_mul,mul_zero]
  rw [div_mul_div_comm,sq (ellipseGap θ)]

theorem energy_eq (hb : HasKernel B (rowKernel Ω (majorant hd) a)) (hn : Nuclear B) :
    energy (wrap (maskWeight hd i ω hθ).op B) =
      price hd Ω i ω θ (fun ξ η => a ξ η ^ 2) := by
  rw [energy,((kernel_of hd i ω hθ hb).energy (wrap_finite hn _)).2]
  simp only [kernel_eq,price]

theorem energy_le {b : Ambient d → Ambient d → ℝ} {C : ScalarOp d}
    (hb : HasKernel B (rowKernel Ω (majorant hd) a)) (hn : Nuclear B)
    (hc : HasKernel C (rowKernel Ω (majorant hd) b)) (hm : Nuclear C)
    (hab : ∀ ξ η, a ξ η ^ 2 ≤ b ξ η ^ 2) :
    energy (wrap (maskWeight hd i ω hθ).op B) ≤
      energy (wrap (maskWeight hd i ω hθ).op C) := by
  have h1 := kernel_of hd i ω hθ hb
  have h2 := kernel_of hd i ω hθ hc
  obtain ⟨ha1,he1⟩ := h1.energy (wrap_finite hn _)
  obtain ⟨ha2,he2⟩ := h2.energy (wrap_finite hm _)
  rw [energy,energy,he1,he2]
  apply integral_mono ha1 ha2
  intro ξ
  apply integral_mono (h1.integrable_sq ξ) (h2.integrable_sq ξ)
  intro η
  simp only [kernel_eq]
  split
  · have hp (v : Ambient d) : 0 < symbol hd i ω θ v := levelProfile_pos _
    exact mul_le_mul_of_nonneg_left (hab ξ η) (mul_nonneg
      (div_nonneg (mul_nonneg (hp _).le (hp _).le) (sq_nonneg _)) (sq_nonneg _))
  exact le_rfl

end Signed
end StrictPolya
end
end
