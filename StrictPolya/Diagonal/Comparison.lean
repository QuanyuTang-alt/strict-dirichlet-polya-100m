/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Average.Regularized
public import StrictPolya.Average.Spectral
public import StrictPolya.Channel.Blocks
public import StrictPolya.Channel.Comparison
public import StrictPolya.Geometry.FrameTail
public import StrictPolya.Geometry.QuadraticIntegral
public import StrictPolya.Pressure.Main
public import StrictPolya.Random.Correction
public import StrictPolya.Rows.BaseKernel
public import StrictPolya.Rows.Energy
public import StrictPolya.Rows.KernelIntegral
public import StrictPolya.Rows.Shift
public import StrictPolya.Trace.Cone
import Mathlib.Tactic

/-! # The separated count from the pressure and diagonal costs -/

/-! ## Triangular averages of inclusive counts as traces -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}

def cdf (A : H →L[ℂ] H) := cfc (p:=IsSelfAdjoint) Level.phi A

theorem cdf_eigen (hc : IsCompactOperator A) (hs : IsSelfAdjoint A) (i : CompactEigenIndex A) :
    cdf A (compactEigenbasis A hc hs i) =
      (Level.phi i.1.re : ℂ) • compactEigenbasis A hc hs i :=
  cfc_real_selfAdjoint_eigen A hs (compactEigenbasis_eigen A hc hs i)
    ((compactEigenbasis A hc hs).orthonormal.ne_zero i) Level.phi_continuous

theorem cut_pos : 0 < 1-Level.radius := by norm_num [Level.radius,levelWidth]

theorem cdf_nuclear (hc : IsCompactOperator A) (hs : IsSelfAdjoint A) : Nuclear (cdf A) := by
  let b := compactEigenbasis A hc hs
  refine Expansion.nuclear (u:=b) (v:=cdf A ∘ b) ⟨?_,?_⟩
  · have h := compact_cutoff_spectral_summable A hc hs (f:=Level.phi) cut_pos
      (fun x hx => Level.phi_zero ((le_abs_self x).trans hx.le))
    simpa only [Function.comp_apply,b,cdf_eigen,norm_smul,Complex.norm_real,
      (compactEigenbasis A hc hs).orthonormal.norm_eq_one,mul_one,one_mul] using h.norm
  intro x y
  simpa only [adjoint_inner_left, Function.comp_apply, mul_comm] using
    b.hasSum_inner_mul_inner (adjoint (cdf A) y) x

theorem cdf_sum (hc : IsCompactOperator A) (hs : IsSelfAdjoint A) :
    HasSum (fun i : CompactEigenIndex A => Level.phi i.1.re) (tr (cdf A)).re := by
  let b := compactEigenbasis A hc hs
  have h := Complex.hasSum_re (hasSum_tr (cdf_nuclear hc hs) b)
  simpa only [b,cdf_eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,
    (compactEigenbasis A hc hs).orthonormal.norm_eq_one,RCLike.ofReal_one,one_pow,mul_one,
    Complex.ofReal_re] using h

def liveLevels (hc : IsCompactOperator A) (hs : IsSelfAdjoint A) :=
  (compactEigenbasis_threshold_finite A hc hs cut_pos).toFinset

def lowerTest (x : ℝ) := (Iic x).indicator (fun _ => (1:ℝ))

theorem lower_int (x : ℝ) : Integrable (lowerTest x) Level.law :=
  (integrable_const _).indicator measurableSet_Iic

theorem count_finite_sum (hc : IsCompactOperator A) (hs : IsSelfAdjoint A) :
    (fun y => (compactInclusiveCount A y : ℝ)) =ᵐ[Level.law]
      fun y => ∑ i ∈ liveLevels hc hs, lowerTest i.1.re y := by
  filter_upwards [Level.ae_law] with y hy
  rw [← Average.count_tsum hc hs (Level.pos hy)]
  change ∑' i : CompactEigenIndex A, lowerTest i.1.re y = _
  apply tsum_eq_sum
  intro i hi
  exact indicator_of_notMem (fun h : y ∈ Iic i.1.re => hi
    ((compactEigenbasis_threshold_finite A hc hs cut_pos).mem_toFinset.mpr (hy.1.trans h))) _

theorem count_integrable (hc : IsCompactOperator A) (hs : IsSelfAdjoint A) :
    Integrable (fun y => (compactInclusiveCount A y : ℝ)) Level.law :=
  (integrable_finsetSum _ (fun i _ => lower_int i.1.re)).congr (count_finite_sum hc hs).symm

theorem count_integral (hc : IsCompactOperator A) (hs : IsSelfAdjoint A) :
    (∫ y, (compactInclusiveCount A y : ℝ) ∂Level.law) = (tr (cdf A)).re := by
  rw [integral_congr_ae (count_finite_sum hc hs),
    integral_finsetSum _ (fun i _ => lower_int i.1.re),← (cdf_sum hc hs).tsum_eq]
  exact (tsum_eq_sum (s:=liveLevels hc hs)
    (fun i hi => Level.phi_zero (le_of_not_ge (fun h => hi ((compactEigenbasis_threshold_finite A hc hs cut_pos).mem_toFinset.mpr h))))).symm

end Diagonal
end StrictPolya
end
end

/-! ## Spectral second moment about the diagonal expectation -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}

variable (hc : IsCompactOperator A) (hs : IsSelfAdjoint A)

include hc hs in
theorem first_moment (u : H) :
    HasSum (fun i : CompactEigenIndex A =>
      i.1.re * ‖⟪compactEigenbasis A hc hs i,u⟫_ℂ‖^2) (⟪u,A u⟫_ℂ).re :=
  Average.diagonal_form _ _ Complex.reCLM (f:=fun i : CompactEigenIndex A => (i.1.re:ℂ))
    (Average.self_eigen hc hs)

include hc hs in
theorem fluctuation (x : ℝ) (u : H) :
    HasSum (fun i : CompactEigenIndex A =>
      (i.1.re-x)^2 * ‖⟪compactEigenbasis A hc hs i,u⟫_ℂ‖^2)
      (‖A u - (x:ℂ) • u‖^2) := by
  let b := compactEigenbasis A hc hs
  refine (Average.parseval b (A u - (x:ℂ) • u)).congr_fun ?_
  intro i
  have he : ⟪b i,A u⟫_ℂ = (i.1.re:ℂ) * ⟪b i,u⟫_ℂ := by
    rw [← adjoint_inner_left,hs.adjoint_eq,show A (b i) = _ from Average.self_eigen hc hs i,
      inner_smul_left,Complex.conj_ofReal]
  rw [inner_sub_right,he,inner_smul_right,← sub_mul,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

include hc hs in
theorem remainder {u : H} {x : ℝ} (hu : ‖u‖ = 1) (he : (⟪u,A u⟫_ℂ).re = x) :
    Level.phi x - (⟪u,cdf A u⟫_ℂ).re ≤
      Level.quadratic x * ‖A u - (x:ℂ) • u‖^2 := by
  have ha := Average.parseval (compactEigenbasis A hc hs) u
  have hb := (first_moment hc hs u).sub (ha.mul_left x)
  have hl := ((ha.mul_left (Level.phi x)).add
    (hb.mul_left (levelWeight levelWidth x))).sub (Average.cfc_form hc hs Level.phi_continuous u)
  have hr := (fluctuation hc hs x u).mul_left (Level.quadratic x)
  rw [hu,he,one_pow,mul_one,mul_one,sub_self,mul_zero,add_zero] at hl
  refine hasSum_le (fun i => ?_) hl hr
  exact (by
    have ht := mul_le_mul_of_nonneg_right (Level.remainder_le x i.1.re)
      (sq_nonneg ‖⟪compactEigenbasis A hc hs i,u⟫_ℂ‖)
    linarith only [ht])

end Diagonal
end StrictPolya
end
end

/-! ## The quadratic error in an individual block column -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows

variable {d n : ℕ} {Ω : Set (Ambient d)}

variable {A : Operator d n} (i : Index n)

def off (A : Operator d n) (i j : Index n) : ScalarOp d :=
  if j = i then 0 else pairedFiniteBlockEntry A i j

def gram (A : Operator d n) (i : Index n) : ScalarOp d :=
  ∑ j, off A i j * adjoint (off A i j)

theorem off_nuclear (ha : Nuclear A) (j : Index n) : Nuclear (off A i j) := by
  rw [off]
  split
  · exact Nuclear.zero
  · exact entry_nuclear ha i j

theorem gram_nuclear (ha : Nuclear A) : Nuclear (gram A i) :=
  nuclear_sum _ fun j => (off_nuclear i ha j).mul_right _

theorem gram_inner (A : Operator d n) (x : Frequency d) :
    (⟪x,gram A i x⟫_ℂ).re = ∑ j, ‖adjoint (off A i j) x‖^2 := by
  rw [gram,sum_apply,inner_sum,Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mul_apply_eq_comp,← adjoint_inner_left,inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re]

theorem block_action (A : Operator d n) (j : Index n) (x : Frequency d) :
    (A (PiLp.single 2 i x)) j = pairedFiniteBlockEntry A j i x := by
  have h : (PiLp.single 2 i x : RowSpace d n) =
      pairedFiniteBlockInclusion (blocks:=fun _ : Index n => Frequency d) i x := by
    rw [pairedFiniteBlockInclusion_apply]
    apply PiLp.ext
    intro l
    by_cases h : l = i
    · subst l; rw [PiLp.single_eq_same,PiLp.single_eq_same]
    · simp only [PiLp.single_apply,ite_eq_right h]
  rw [h]
  rfl

theorem single_inner (A : Operator d n) (x : Frequency d) :
    ⟪(PiLp.single 2 i x : RowSpace d n),A (PiLp.single 2 i x)⟫_ℂ =
      ⟪x,pairedFiniteBlockEntry A i i x⟫_ℂ := by
  rw [PiLp.inner_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [PiLp.single_eq_same,block_action]
  · intro j _ hj
    rw [PiLp.single_eq_of_ne _ hj,inner_zero_left]

theorem second_moment (hs : IsSelfAdjoint A) (x : Frequency d) (t : ℝ)
    (he : pairedFiniteBlockEntry A i i x = (t:ℂ) • x) :
    ‖A (PiLp.single 2 i x) - (t:ℂ) • (PiLp.single 2 i x : RowSpace d n)‖^2 =
      (⟪x,gram A i x⟫_ℂ).re := by
  rw [gram_inner,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.sub_apply,PiLp.smul_apply,PiLp.single_apply,off]
  split
  next h =>
    subst j
    rw [block_action,he,sub_self,map_zero,zero_apply]
  next h =>
    rw [smul_zero,sub_zero,← pairedFiniteBlockEntry_adjoint A j i,hs.adjoint_eq,block_action]

theorem column_estimate (hc : IsCompactOperator A) (hs : IsSelfAdjoint A)
    (x : Frequency d) (t : ℝ) (hx : ‖x‖ = 1)
    (he : pairedFiniteBlockEntry A i i x = (t:ℂ) • x) :
    Level.phi t - (⟪x,pairedFiniteBlockEntry (cdf A) i i x⟫_ℂ).re ≤
      Level.quadratic t * (⟪x,gram A i x⟫_ℂ).re := by
  rw [← second_moment i hs x t he,← single_inner]
  refine remainder hc hs (by rw [PiLp.norm_single,hx]) ?_
  rw [single_inner,he,inner_smul_right,inner_self_eq_norm_sq_to_K,hx,RCLike.ofReal_one,
    one_pow,mul_one,Complex.ofReal_re]

end Diagonal
end StrictPolya
end
end

/-! ## A trace remainder bound for deletion of off-diagonal blocks -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows

variable {d n : ℕ} {Ω : Set (Ambient d)}

variable {A : Operator d n} (ha : Nuclear A) (hs : IsSelfAdjoint A)

def error (A : Operator d n) (i : Index n) : ℝ :=
  (tr (cfc (p:=IsSelfAdjoint) Level.quadratic (pairedFiniteBlockEntry A i i) * gram A i)).re

include ha hs in
theorem trace_block (i : Index n) :
    (tr (cdf (pairedFiniteBlockEntry A i i))).re -
      (tr (pairedFiniteBlockEntry (cdf A) i i)).re ≤ error A i := by
  let B := pairedFiniteBlockEntry A i i
  have hb : IsCompactOperator B := entry_compact ha.compact i i
  have hs' : IsSelfAdjoint B := entry_selfAdjoint hs i
  let b := compactEigenbasis B hb hs'
  let g := cfc (p:=IsSelfAdjoint) Level.quadratic B
  have hg (l : CompactEigenIndex B) : g (b l) = (Level.quadratic l.1.re : ℂ) • b l :=
    cfc_real_selfAdjoint_eigen B hs' (compactEigenbasis_eigen B hb hs' l)
      (b.orthonormal.ne_zero _) Level.quadratic_cont
  have hl := (cdf_sum hb hs').sub (Complex.hasSum_re
    (hasSum_tr (entry_nuclear (cdf_nuclear ha.compact hs) i i) b))
  have hr := Complex.hasSum_re (hasSum_tr ((gram_nuclear i ha).mul_right g) b)
  rw [error,tr_mul_comm (gram_nuclear i ha)]
  refine hasSum_le (fun l => ?_) hl hr
  rw [mul_apply_eq_comp,hg,map_smul,inner_smul_right,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact column_estimate i ha.compact hs (b l) l.1.re (b.orthonormal.norm_eq_one _)
    (Average.self_eigen hb hs' l)

include ha hs in
theorem diagonal_integral :
    (∫ y, (compactInclusiveCount (diagonal A) y : ℝ) ∂Level.law) =
      ∑ i, (tr (cdf (pairedFiniteBlockEntry A i i))).re := by
  have h : (fun y => (compactInclusiveCount (diagonal A) y : ℝ)) =ᵐ[Level.law]
      fun y => ∑ i, (compactInclusiveCount (pairedFiniteBlockEntry A i i) y : ℝ) := by
    filter_upwards [Level.ae_law] with y hy
    rw [diagonal_count ha.compact hs (Level.pos hy),Nat.cast_sum]
  rw [integral_congr_ae h,
    integral_finsetSum _ (fun i _ => count_integrable (entry_compact ha.compact i i)
      (entry_selfAdjoint hs i))]
  exact Finset.sum_congr rfl fun i _ => count_integral (entry_compact ha.compact i i)
    (entry_selfAdjoint hs i)

include ha hs in
theorem trace_bound :
    (∫ y, (compactInclusiveCount (diagonal A) y : ℝ) - compactInclusiveCount A y ∂Level.law) ≤
      ∑ i, error A i := by
  rw [integral_sub (count_integrable (diagonal_compact ha.compact) (diagonal_selfAdjoint hs))
    (count_integrable ha.compact hs),diagonal_integral ha hs,count_integral ha.compact hs,
    Channel.trace_diagonal (cdf_nuclear ha.compact hs),Complex.re_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => trace_block ha hs i

end Diagonal
end StrictPolya
end
end

/-! ## Positivity and monotonicity for the second-moment terms -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}

theorem positive_of_re (hs : IsSelfAdjoint A) (h : ∀ x, 0 ≤ (⟪A x,x⟫_ℂ).re) :
    A.IsPositive := by
  rw [isPositive_iff_complex]
  intro x
  refine ⟨RCLike.conj_eq_iff_re.mp ?_,h x⟩
  rw [inner_conj_symm]
  exact (hs.isSymmetric x x).symm

theorem tr_le {X : H →L[ℂ] H} (ha : Nuclear A) (hb : Nuclear B) (hp : (B-A).IsPositive)
    (hx : ∀ x, 0 ≤ (⟪x,X x⟫_ℂ).re) :
    (tr (X * A)).re ≤ (tr (X * B)).re := by
  have hh := trace_mono (hb.sub ha) hp 0 X
    (fun x => by rw [zero_apply,inner_zero_right,Complex.zero_re];exact hx x)
  rw [zero_mul,mul_sub,tr_sub (hb.mul_left _) (ha.mul_left _),Complex.sub_re,
    show tr (0 : H →L[ℂ] H) = 0 by simp [tr],Complex.zero_re] at hh
  exact sub_nonneg.mp hh

theorem quad_form (hc : IsCompactOperator A) (hs : IsSelfAdjoint A) (x : H) :
    (⟪x,cfc (p:=IsSelfAdjoint) Level.quadratic A x⟫_ℂ).re ∈
      Icc 0 ((3/levelWidth^2) * ‖x‖^2) := by
  have h := Average.cfc_form hc hs Level.quadratic_cont x
  constructor
  · rw [← h.tsum_eq]
    exact tsum_nonneg fun i => mul_nonneg (Level.quadratic_nonneg _) (sq_nonneg _)
  · refine hasSum_le ?_ h ((Average.parseval (compactEigenbasis A hc hs) x).mul_left (3/levelWidth^2))
    intro i
    exact mul_le_mul_of_nonneg_right (Level.quadratic_le _) (sq_nonneg _)

variable {d : ℕ} {u v : RealSymbol d}

theorem symbol_positive (hu : ∀ ξ, 0 ≤ u ξ) : u.op.IsPositive := by
  apply positive_of_re u.selfAdjoint
  intro x
  rw [op_quadratic]
  exact integral_nonneg fun _ => mul_nonneg (hu _) (sq_nonneg _)

theorem symbol_le (h : ∀ ξ, u ξ ≤ v ξ) : (v.op-u.op).IsPositive := by
  apply positive_of_re (v.selfAdjoint.sub u.selfAdjoint)
  intro x
  rw [sub_apply,inner_sub_left,Complex.sub_re,op_quadratic,op_quadratic]
  exact sub_nonneg.mpr (integral_mono (integrable_quadratic ..) (integrable_quadratic ..)
    (fun ξ => mul_le_mul_of_nonneg_right (h ξ) (sq_nonneg _)))

end Diagonal
end StrictPolya
end
end

/-! ## Off-diagonal blocks tested against scalar multipliers -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows

variable {d n : ℕ} {Ω : Set (Ambient d)}

variable {A : Operator d n} (i : Index n)
  {W V : Index n → RealSymbol d}

def covariance (A : Operator d n) (i : Index n) (W : Index n → RealSymbol d) : ScalarOp d :=
  ∑ j, off A i j * (W j).op * adjoint (off A i j)

theorem cov_nuclear (ha : Nuclear A) (W : Index n → RealSymbol d) :
    Nuclear (covariance A i W) :=
  nuclear_sum _ fun j => ((off_nuclear i ha j).mul_right _).mul_right _

theorem cov_pos (A : Operator d n) (h : ∀ j ξ, 0 ≤ W j ξ) : (covariance A i W).IsPositive :=
  isPositive_sum _ fun j _ => (symbol_positive (h j)).conj_adjoint (off A i j)

theorem cov_le (A : Operator d n) (h : ∀ j ξ, W j ξ ≤ V j ξ) :
    (covariance A i V - covariance A i W).IsPositive := by
  rw [covariance,covariance,← Finset.sum_sub_distrib]
  apply isPositive_sum
  intro j _
  rw [← sub_mul,← mul_sub]
  exact (symbol_le (h j)).conj_adjoint (off A i j)

theorem adj_product (a b : ScalarOp d) :
    adjoint (a*b) = adjoint b * adjoint a :=
  adjoint_comp ..

variable (B : Index n → ScalarOp d)

theorem off_weighted (A : Operator d n) (j : Index n) :
    off (pairedFiniteBlockDiagonal B * A * pairedFiniteBlockDiagonal B) i j =
      B i * off A i j * B j := by
  simp only [off,Random.entry_weighted]
  split
  · simp only [mul_zero,zero_mul]
  · rfl

theorem gram_weighted (A : Operator d n) (W : Index n → RealSymbol d) :
    let b := fun i => (W i).op
    gram (pairedFiniteBlockDiagonal b * A * pairedFiniteBlockDiagonal b) i =
      b i * covariance A i (fun j => W j * W j) * b i := by
  dsimp only
  rw [gram,covariance,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [off_weighted]
  simp only [adj_product,RealSymbol.adjoint_op,RealSymbol.op_mul,mul_assoc]

theorem cov_trace (ha : Nuclear A) (W : Index n → RealSymbol d) (X : ScalarOp d) :
    tr (X * covariance A i W) = ∑ j,
      traceFun (off_nuclear i ha j).adj (X * (off A i j * (W j).op)) := by
  rw [covariance,Finset.mul_sum,Channel.sum_trace]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [traceFun_apply,← mul_assoc]
  · exact fun j => (((off_nuclear i ha j).mul_right _).mul_right _).mul_left _

end Diagonal
end StrictPolya
end
end

/-! ## Squared norm of the off-diagonal rotation coefficients -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows

variable {d n : ℕ} {Ω : Set (Ambient d)}

open DiagonalPrice
variable (i : Index (4*d)) (ξ η : Ambient d)

def coefficient (i j : Index (4*d)) (ξ η : Ambient d) :=
  if j = i then 0 else rotationProduct (system d) ξ η i j

theorem product_norm :
    ∑ j, rotationProduct (system d) ξ η i j ^ 2 = 1 := by
  let R := (system d).rotation
  have he : R ξ * (R η).transpose * (R ξ * (R η).transpose).transpose = 1 := by
    have h : (R η).transpose * R η = 1 := mul_eq_one_comm.mp ((system d).orthogonal η)
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,← Matrix.mul_assoc,
      Matrix.mul_assoc (R ξ),h,mul_one]
    exact (system d).orthogonal ξ
  have hh := congrArg (fun M => M i i) he
  simpa only [rotationProduct,R,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.one_apply_eq,sq] using hh

theorem coefficient_sum :
    (∑ j, coefficient i j ξ η ^ 2) + rotationProduct (system d) ξ η i i ^ 2 = 1 := by
  let g := fun j => rotationProduct (system d) ξ η i j ^ 2
  have he : g i = ∑ j, if j = i then g j else 0 := by
    rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ i)]
  conv_lhs =>
    rhs
    change g i
    rw [he]
  rw [← Finset.sum_add_distrib,← product_norm i ξ η]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold coefficient g
  split <;> simp

theorem variance_eq :
    variance i ξ η = 2 - 2 * rotationProduct (system d) ξ η i i := by
  simp only [variance,sub_sq,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,rotation_norm,rotationProduct_apply]
  ring

theorem bessel : ∑ j, coefficient i j ξ η ^ 2 ≤ variance i ξ η := by
  rw [variance_eq]
  linarith only [coefficient_sum i ξ η,sq_nonneg (1-rotationProduct (system d) ξ η i i)]

end Diagonal
end StrictPolya
end
end

/-! ## Product integrability of the price charged for a row -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows

variable {d n : ℕ} {Ω : Set (Ambient d)}

open DiagonalPrice
variable (i : Index (4*d)) (ξ η : Ambient d)

variable {w u : RealSymbol d} (hw : ∀ ξ, 0 ≤ w ξ) (hu : ∀ ξ, 0 ≤ u ξ)

def upper (Ω : Set (Ambient d)) (i : Index (4*d)) (w u : RealSymbol d) (ξ η : Ambient d) :=
  w ξ * rowMajorant ξ * rowMajorant η * u η * ‖domainFourierIndicator Ω (ξ-η)‖^2 * variance i ξ η

include hw hu in
theorem upper_nonneg (Ω : Set (Ambient d)) :
    0 ≤ upper Ω i w u ξ η := by
  have h₁ := hw ξ
  have h₂ := hu η
  have h₃ := rowMajorant_nonneg ξ
  have h₄ := rowMajorant_nonneg η
  have h₅ := variance_nonneg i ξ η
  unfold upper
  positivity

variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]

include hw hu hd hs in
theorem upper_int :
    Integrable (Function.uncurry (upper Ω i w u))
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) := by
  obtain ⟨W,hW⟩ := w.bound
  obtain ⟨U,hU⟩ := u.bound
  have hm : Measurable (Function.uncurry (upper Ω i w u)) :=
    (((((w.meas.comp measurable_fst).mul ((rowMajorant_measurable d).comp measurable_fst)).mul
      ((rowMajorant_measurable d).comp measurable_snd)).mul (u.meas.comp measurable_snd)).mul
        (((domainFourierIndicator_continuous hs (by
          exact lt_top_iff_ne_top.mpr (isFiniteMeasure_restrict.mp (inferInstance : IsFiniteMeasure (volume.restrict Ω))))).measurable.comp
            (measurable_fst.sub measurable_snd)).norm.pow_const 2)).mul
      (variance_measurable i measurable_fst measurable_snd)
  have h := (rowMajorant_integrable hd).mul_prod (rowMajorant_integrable hd)
  refine (h.const_mul (W*U*(realVolume Ω)^2*4)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  dsimp only [Function.uncurry]
  rw [Real.norm_of_nonneg (upper_nonneg i _ _ hw hu Ω),upper]
  have h₁ := hw p.1
  have h₂ := hu p.2
  have h₃ := rowMajorant_nonneg p.1
  have h₄ := rowMajorant_nonneg p.2
  have h₅ := variance_nonneg i p.1 p.2
  have hW' := (le_abs_self _).trans (hW p.1)
  have hU' := (le_abs_self _).trans (hU p.2)
  have hD := domainFourierIndicator_norm_le Ω (p.1-p.2)
  calc
    _ ≤ W * rowMajorant p.1 * rowMajorant p.2 * U * (realVolume Ω)^2 * 4 := by
      have hw' := h₁.trans hW'
      have hu' := h₂.trans hU'
      gcongr
      exact variance_le _ _ _
    _ = _ := by ring

end Diagonal
end StrictPolya
end
end

/-! ## Weighted off-diagonal error and its continuous dependence on the real shifts -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows

variable {d n : ℕ} {Ω : Set (Ambient d)}

open StrictPolya.Random
variable (hd : 100000000 ≤ d) {B : Big d} (i : Index (4*d))

def weight (ω : Sample d) := top hd i ω * top hd i ω

def multiplier (B : Big d) (i : Index (4*d)) :=
  testOp hd i Level.quadratic (pairedFiniteBlockEntry B i i)

def penalty (B : Big d) (i : Index (4*d)) (ω : Sample d) :=
  (tr (multiplier hd B i ω * covariance B i (fun j => weight hd j ω))).re

theorem penalty_eq (hb : Nuclear B) (ω : Sample d) :
    error (sumT hd ω * B * sumT hd ω) i = penalty hd B i ω := by
  have hc := cov_nuclear i hb (fun j => weight hd j ω)
  let b := fun j => (top hd j ω).op
  let D := pairedFiniteBlockDiagonal b
  change error (D * B * D) i = _
  rw [error,show gram (D * B * D) i = b i * covariance B i (fun j => weight hd j ω) * b i
    from gram_weighted i B (fun j => top hd j ω),Random.entry_weighted b]
  let g := cfc (p:=IsSelfAdjoint) Level.quadratic (b i * pairedFiniteBlockEntry B i i * b i)
  rw [← mul_assoc g,← tr_mul_comm ((hc.mul_left (b i)).mul_left g) (b i)]
  simp only [← mul_assoc]
  rfl

theorem weight_cont : Continuous (fun ω => (weight hd i ω).op) := by
  simp only [weight, RealSymbol.op_mul]
  exact (T_cont hd i).mul (T_cont hd i)

theorem multiplier_cont (hs : IsSelfAdjoint B) : Continuous (multiplier hd B i) :=
  testOp_cont hd i (entry_selfAdjoint hs i) Level.quadratic_cont

theorem penalty_cont (hb : Nuclear B) (hs : IsSelfAdjoint B) : Continuous (penalty hd B i) := by
  apply Complex.continuous_re.comp
  simp_rw [cov_trace i hb]
  exact continuous_finsetSum _ fun j _ => (traceFun (off_nuclear i hb j).adj).continuous.comp
    ((multiplier_cont hd i hs).mul (continuous_const.mul (weight_cont hd j)))

theorem penalty_int (hb : Nuclear B) (hs : IsSelfAdjoint B) :
    Integrable (penalty hd B i) (law d) :=
  (penalty_cont hd i hb hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem weight_pos (ω : Sample d) (ξ : Ambient d) : 0 ≤ weight hd i ω ξ :=
  mul_self_nonneg _

theorem weight_le (ω : Sample d) (j : Index (4*d)) (ξ : Ambient d) :
    weight hd j ω ξ ≤ U hd i ω ξ := by
  rw [weight,RealSymbol.mul_apply,← sq]
  exact top_sq_le_U hd i ω j ξ

theorem weight_support (ω : Sample d) (ξ : Ambient d) :
    weight hd i ω ξ ≤ maskOn (support_measurableSet i) ξ := by
  by_cases h : ξ ∈ Rows.support i
  · rw [maskOn_val,ite_eq_left h]
    exact (weight_le hd i ω i ξ).trans (U_bounds hd i ω ξ).2
  obtain ⟨b,hb⟩ := signed_main i ω
  have he := top_eq hd i ω b
  rw [hb] at he
  rw [weight,RealSymbol.mul_apply,he,Multipliers.Line.top_out _ _ _ _ h,zero_mul,
    maskOn_val,ite_eq_right h]

end Diagonal
end StrictPolya
end
end

/-! ## Domination by a multiplier independent of the conditioned variable -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows

variable {d n : ℕ} {Ω : Set (Ambient d)}

open StrictPolya.Random
variable (hd : 100000000 ≤ d) {B : Big d} (i : Index (4*d))

theorem weight_norm (ω : Sample d) (x : Frequency d) :
    ‖T hd i ω x‖^2 ≤ (⟪x,(maskOn (support_measurableSet i)).op x⟫_ℂ).re := by
  have h := (symbol_le (weight_support hd i ω)).re_inner_nonneg_right x
  rw [RCLike.re_to_complex] at h
  rw [sub_apply,inner_sub_right,Complex.sub_re,weight,RealSymbol.op_mul,
    mul_apply_eq_comp,← adjoint_inner_left (top hd i ω).op,RealSymbol.adjoint_op,
    inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.ofReal_re] at h
  exact sub_nonneg.mp h

variable (hb : Nuclear B) (hs : IsSelfAdjoint B)

include hb hs in
theorem multiplier_bound (ω : Sample d) (x : Frequency d) :
    (⟪x,multiplier hd B i ω x⟫_ℂ).re ∈ Icc 0
      ((3/levelWidth^2) * (⟪x,(maskOn (support_measurableSet i)).op x⟫_ℂ).re) := by
  have ha := ((entry_nuclear hb i i).mul_left (T hd i ω)).mul_right (T hd i ω)
  have h := quad_form ha.compact
    (Average.sandwich_sa (T_sa hd i ω) (entry_selfAdjoint hs i)) (T hd i ω x)
  rw [multiplier,testOp,mul_apply_eq_comp,mul_apply_eq_comp,← adjoint_inner_left (T hd i ω),
    (T_sa hd i ω).adjoint_eq]
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left (weight_norm hd i ω x) (by positivity))⟩

include hb hs in
theorem dominate (ω : Sample d) {u : RealSymbol d} (hu : ∀ j ξ, weight hd j ω ξ ≤ u ξ) :
    penalty hd B i ω ≤ (tr (multiplier hd B i ω * covariance B i (fun _ => u))).re :=
  tr_le (cov_nuclear i hb _) (cov_nuclear i hb _) (cov_le i B hu)
    (fun x => (multiplier_bound hd i hb hs ω x).1)

def payment (B : Big d) (i : Index (4*d)) (w u : RealSymbol d) :=
  (tr (w.op * covariance B i (fun _ => u))).re

include hb hs in
theorem nonhead (ω : Sample d) :
    penalty hd B i ω ≤ payment B i (maskOn (support_measurableSet i)) 1 * (3/levelWidth^2) := by
  have h := dominate hd i hb hs ω (u:=1) (fun j ξ =>
    (weight_le hd i ω j ξ).trans (U_bounds hd i ω ξ).2)
  apply h.trans
  rw [payment,mul_comm _ (3/levelWidth^2)]
  exact trace_form_le (cov_nuclear i hb (fun _ => 1))
    (cov_pos i B (fun _ _ => zero_le_one)) (multiplier hd B i ω)
    (maskOn (support_measurableSet i)).op Complex.reCLM ((3/levelWidth^2) • Complex.reCLM)
    (fun x => (multiplier_bound hd i hb hs ω x).2)

end Diagonal
end StrictPolya
end
end

/-! ## Conditioning the weighted trace on one signed main shift -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows

variable {d n : ℕ} {Ω : Set (Ambient d)}

open StrictPolya.Random
variable (hd : 100000000 ≤ d) {B : Big d} (i : Index (4*d))

variable (hb : Nuclear B) (hs : IsSelfAdjoint B)

theorem integral_test : (∫ y, Level.quadratic y / y) ≤ 2.78 / levelWidth := by
  have h : (Ioi (0:ℝ)).indicator (fun x => Level.quadratic x / x) =
      fun x => Level.quadratic x / x := by
    ext x
    by_cases hx : 0 < x
    · exact indicator_of_mem hx _
    have he := Level.quadratic_zero ((not_lt.mp hx).trans cut_pos.le)
    rw [indicator_of_notMem hx,he,zero_div]
  rw [← h,integral_indicator measurableSet_Ioi]
  exact Level.quadratic_integral.2

theorem quadratic_test : Average.Test Level.quadratic (3/levelWidth^2) :=
  ⟨Level.quadratic_cont, Level.quadratic_total.1,
    fun x => by rw [abs_of_nonneg (Level.quadratic_nonneg x)];exact Level.quadratic_le x,
    Level.quadratic_nonneg⟩

include hb hs in
theorem condition_step (ω : Sample d) :
    (∫ b, penalty hd B i (Random.set i ω b) ∂mainLaw) ≤
      payment B i (w hd i ω) (U hd i ω) * (2.78/levelWidth) := by
  let E := covariance B i (fun _ => U hd i ω)
  have he : Nuclear E := cov_nuclear i hb _
  have hp : E.IsPositive := cov_pos i B fun _ ξ => (U_bounds hd i ω ξ).1
  have hc : Continuous (fun b => Random.set i ω b) :=
    (set_cont i).comp (continuous_const.prodMk continuous_id)
  have h := spectral_trace hd i (entry_nuclear hb i i) (entry_selfAdjoint hs i)
    quadratic_test cut_pos (fun _ hx => Level.quadratic_zero hx.le) he hp ω
  apply le_trans (b:=∫ b, (tr (multiplier hd B i (Random.set i ω b) * E)).re ∂mainLaw)
  · apply integral_mono
    · exact ((penalty_cont hd i hb hs).comp hc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · have hm := Complex.continuous_re.comp
        ((traceFun he).continuous.comp ((multiplier_cont hd i hs).comp hc))
      exact hm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    intro b
    exact dominate hd i hb hs _ (u:=U hd i ω) fun j ξ => by
      rw [← U_set hd i ω b]
      exact weight_le hd i _ j ξ
  rw [mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right integral_test
    (trace_nonneg he hp (symbol_positive (w_nonneg hd i ω))))

include hb hs in
theorem conditional (ω : Sample d) :
    (∫ b, penalty hd B i (Random.set i ω b) ∂mainLaw) ≤
      if head i then payment B i (w hd i ω) (U hd i ω) * (2.78/levelWidth)
      else payment B i (maskOn (support_measurableSet i)) 1 * (3/levelWidth^2) := by
  split
  · exact condition_step hd i hb hs ω
  · have hc : Continuous (fun b => Random.set i ω b) :=
      (set_cont i).comp (continuous_const.prodMk continuous_id)
    have hi := ((penalty_cont hd i hb hs).comp hc).integrable_of_hasCompactSupport
      (μ:=mainLaw) (HasCompactSupport.of_compactSpace _)
    simpa using integral_mono hi (integrable_const _) (fun b =>
      nonhead hd i hb hs (Random.set i ω b))

end Diagonal
end StrictPolya
end
end

/-! ## Kernel expression of each off-diagonal error -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows

variable {d n : ℕ} {Ω : Set (Ambient d)}

theorem finite_energy {A : ScalarOp d} (ha : Nuclear A) : FiniteEnergy A := by
  have h := Complex.hasSum_re (hasSum_tr (ha.mul_left (adjoint A)) (referenceBasis (Frequency d)))
  have hh : Summable (fun i => ‖A (referenceBasis (Frequency d) i)‖^2) := by
    refine h.summable.congr fun i => ?_
    rw [mul_apply_eq_comp,adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  exact hh.tsum_ofReal_lt_top

def scaled (w u : RealSymbol d) (k : Kernel d) (ξ η : Ambient d) :=
  (w.root ξ : ℂ) * (k ξ η * (u.root η : ℂ))

variable {w u : RealSymbol d} {k : Kernel d} {A : ScalarOp d}

theorem scaled_kernel (h : HasKernel A k) (w u : RealSymbol d) :
    HasKernel (w.root.op * (A * u.root.op)) (scaled w u k) :=
  (h.mul_right u.root).mul_left w.root

theorem scaled_energy (ha : Nuclear A) (w u : RealSymbol d) :
    FiniteEnergy (w.root.op * (A * u.root.op)) :=
  ((finite_energy ha).comp_right u.root.op).comp_left w.root.op

theorem cost_trace (h : HasKernel A k) (ha : Nuclear A)
    (hw : ∀ ξ, 0 ≤ w ξ) (hu : ∀ ξ, 0 ≤ u ξ) :
    (tr (w.op * (A * u.op * adjoint A))).re =
      ∫ ξ, ∫ η, ‖scaled w u k ξ η‖^2 ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  have he : A * u.op * adjoint A = A * u.root.op * adjoint (A * u.root.op) := by
    rw [adj_product,RealSymbol.adjoint_op,← mul_assoc,mul_assoc A u.root.op u.root.op,← RealSymbol.op_mul,
      u.root_mul_self hu]
  rw [he,trace_weighted_square (A:=A * u.root.op) ((finite_energy ha).comp_right u.root.op) w hw,Complex.ofReal_re]
  exact ((scaled_kernel h w u).energy (scaled_energy ha w u)).2

def scaledKernel (hd : 100000000 ≤ d) (Ω : Set (Ambient d)) (i j : Index (4*d))
    (w u : RealSymbol d) :=
  scaled w u (rowKernel Ω (majorant hd) (coefficient i j))

variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (i j : Index (4*d))

def full : Random.Big d := base hs (majorant hd) (system d)

theorem full_sa : IsSelfAdjoint (full hd hs) := (base_positive ..).isSelfAdjoint

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem full_nuclear : Nuclear (full hd hs) :=
  base_nuclear hs (majorant hd) rowMajorant_nonneg (rowMajorant_integrable hd) _

theorem off_kernel :
    HasKernel (off (full hd hs) i j) (rowKernel Ω (majorant hd) (coefficient i j)) := by
  by_cases h : j = i
  · rw [off,ite_eq_left h]
    apply HasKernel.zero.congr
    intro ξ η
    simp [rowKernel,coefficient,h]
  rw [off,ite_eq_right h]
  apply (base_entry_kernel hs (majorant hd) (system d) i j).congr
  intro ξ η
  simp only [rowKernel,coefficient,ite_eq_right h]

end Diagonal
end StrictPolya
end
end

/-! ## Converting the trace charge to the geometric price -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows

variable {d n : ℕ} {Ω : Set (Ambient d)}

open DiagonalPrice
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (i : Index (4*d))
  {w u : RealSymbol d} (hw : ∀ ξ, 0 ≤ w ξ) (hu : ∀ ξ, 0 ≤ u ξ)

include hw hu in
theorem square (Ω : Set (Ambient d)) (ξ η : Ambient d) (j : Index (4*d)) :
    ‖scaledKernel hd Ω i j w u ξ η‖^2 =
      w ξ * rowMajorant ξ * rowMajorant η * u η *
        ‖domainFourierIndicator Ω (ξ-η)‖^2 * coefficient i j ξ η ^ 2 := by
  simp only [scaledKernel,scaled,rowKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,RealSymbol.root_apply,Real.sq_sqrt (hw _),Real.sq_sqrt (hu _),
    show ∀ x, (majorant hd) x = rowMajorant x from fun _ => rfl,Real.sq_sqrt (rowMajorant_nonneg _)]
  ring

include hw hu in
theorem pointwise (Ω : Set (Ambient d)) (ξ η : Ambient d) :
    ∑ j, ‖scaledKernel hd Ω i j w u ξ η‖^2 ≤ upper Ω i w u ξ η := by
  simp only [square hd i hw hu,← Finset.mul_sum,upper]
  have h₁ := hw ξ
  have h₂ := hu η
  have h₃ := rowMajorant_nonneg ξ
  have h₄ := rowMajorant_nonneg η
  exact mul_le_mul_of_nonneg_left (bessel i ξ η) (by positivity)

variable [IsFiniteMeasure (volume.restrict Ω)]

include hw hu in
theorem payment_eq :
    payment (full hd hs) i w u = ∑ j,
      ∫ ξ, ∫ η, ‖scaledKernel hd Ω i j w u ξ η‖^2
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  rw [payment,covariance,Finset.mul_sum,Channel.sum_trace,Complex.re_sum]
  · exact Finset.sum_congr rfl fun j _ =>
      cost_trace (off_kernel hd hs i j) (off_nuclear i (full_nuclear hd hs) j) hw hu
  · exact fun j => (((off_nuclear i (full_nuclear hd hs) j).mul_right _).mul_right _).mul_left _

include hw hu in
theorem payment_le :
    payment (full hd hs) i w u ≤ price Ω i w u := by
  have h (j : Index (4*d)) := scaled_kernel (off_kernel hd hs i j) w u
  have he (j : Index (4*d)) := scaled_energy (off_nuclear i (full_nuclear hd hs) j) w u
  have hi (j : Index (4*d)) : Integrable (fun ξ => ∫ η,
      ‖scaledKernel hd Ω i j w u ξ η‖^2 ∂angularFrequencyMeasure d)
      (angularFrequencyMeasure d) := ((h j).energy (he j)).1
  have hp := upper_int i hw hu hd hs
  rw [payment_eq hd hs i hw hu,← integral_finsetSum _ (fun j _ => hi j)]
  refine integral_mono_ae (integrable_finsetSum Finset.univ (fun j _ => hi j))
    hp.integral_prod_left ?_
  filter_upwards [hp.prod_right_ae] with ξ hξ
  have hi' (j) : Integrable (fun η => ‖scaledKernel hd Ω i j w u ξ η‖^2)
      (angularFrequencyMeasure d) := (h j).integrable_sq ξ
  rw [← integral_finsetSum _ (fun j _ => hi' j)]
  exact integral_mono (integrable_finsetSum Finset.univ (fun j _ => hi' j)) hξ
    (pointwise hd i hw hu Ω ξ)

end Diagonal
end StrictPolya
end
end

/-! ## Total diagonal error before integration in the frames -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows

variable {d n : ℕ} {Ω : Set (Ambient d)}

open StrictPolya.Random
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

variable (hf : volume Ω < ⊤)

include hf in
theorem penalty_le (i : Index (4*d)) :
    (∫ ω, penalty hd (full hd hs) i ω ∂law d) ≤ DiagonalPrice.cost hd Ω i := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hf.ne
  have hn := full_nuclear hd hs
  have hp := full_sa hd hs
  have hc := (penalty_cont hd i hn hp).comp (set_cont i)
  have hi := (hc.integrable_of_hasCompactSupport
    (μ:=(law d).prod mainLaw) (HasCompactSupport.of_compactSpace _)).integral_prod_left
  rw [condition (penalty_int hd i hn hp) i,DiagonalPrice.cost]
  split
  next h =>
    rw [← integral_mul_const]
    apply integral_mono hi ((DiagonalPrice.integrable hd hs hf i).mul_const _)
    intro ω
    have he := conditional hd i hn hp ω
    rw [ite_eq_left h] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (payment_le hd hs i (w_nonneg hd i ω) (fun ξ => (U_bounds hd i ω ξ).1))
      (by unfold levelWidth; positivity))
  next h =>
    have he : ∀ ξ, 0 ≤ maskOn (support_measurableSet i) ξ := by
      intro ξ;rw [maskOn_val];split <;> norm_num
    have hq := (integral_mono (penalty_int hd i hn hp)
      (integrable_const _) (fun ω => nonhead hd i hn hp ω))
    rw [integral_const,probReal_univ,one_smul,condition (penalty_int hd i hn hp) i] at hq
    exact hq.trans (mul_le_mul_of_nonneg_right (payment_le hd hs i he (u:=1)
      (fun _ => zero_le_one)) (by positivity))

def difference (hd : 100000000 ≤ d) (B : Big d) (ω : Sample d) (y : ℝ) :=
  N hd (fun _ => diagonal B) y ω - N hd (fun _ => B) y ω

theorem estimate {B : Big d} (hb : Nuclear B) (h : IsSelfAdjoint B) (ω : Sample d) :
    (∫ y, difference hd B ω y ∂Level.law) ≤ ∑ i, penalty hd B i ω := by
  have hc := (hb.mul_left (sumT hd ω)).mul_right (sumT hd ω)
  have ha := (realized hd ω).weights.weighted_selfAdjoint (system d) h
  have ht := trace_bound hc ha
  simp_rw [penalty_eq hd _ hb ω] at ht
  unfold difference N Weights.count
  simp_rw [Weights.weighted_diagonal]
  exact ht

end Diagonal
end StrictPolya
end
end

/-! ## Joint integrability of the counts in the level and all real shifts -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {z : ℂ}

open StrictPolya.Random
variable {d : ℕ}

theorem levels_mono (hc : IsCompactOperator A) (hs : IsSelfAdjoint A)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    compactInclusiveCount A y ≤ compactInclusiveCount A x := by
  have h : {i : CompactEigenIndex A | y ≤ i.1.re} ⊆ {i : CompactEigenIndex A | x ≤ i.1.re} :=
    fun _ hi => hxy.trans hi
  exact Nat.card_mono (compactEigenbasis_threshold_finite A hc hs hx) h

theorem two_variables {F : Sample d → H →L[ℂ] H} (h : Continuous F)
    (hc : ∀ ω, IsCompactOperator (F ω)) (hs : ∀ ω, IsSelfAdjoint (F ω)) :
    Integrable (fun p : Sample d × ℝ => (compactInclusiveCount (F p.1) p.2 : ℝ))
      ((law d).prod Level.law) := by
  let l := fun p : Sample d × ℝ => max 0.999 p.2
  have hpos : ∀ p, 0 < l p := fun p => lt_of_lt_of_le (by norm_num) (le_max_left ..)
  have hm := measurable_pairedCompactCountAbove_of_continuous true (fun p : Sample d × ℝ => F p.1) l
    (h.comp continuous_fst) (continuous_const.max continuous_snd)
    (fun p => hc p.1) (fun p => hs p.1) hpos
  have hp : (0:ℝ) < 0.999 := by norm_num
  obtain ⟨m,hm'⟩ := count_bounded h (continuous_const (y:=0.999)) hc hs (fun _ => hp)
  have hi : Integrable (fun p : Sample d × ℝ => (compactInclusiveCount (F p.1) (l p) : ℝ))
      ((law d).prod Level.law) := by
    have hh : Measurable (fun p : Sample d × ℝ => (compactInclusiveCount (F p.1) (l p) : ℝ)) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hm
    apply (integrable_const (m:ℝ)).mono' hh.aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr ((levels_mono (hc p.1) (hs p.1) hp (le_max_left 0.999 p.2)).trans (hm' p.1).le)
  apply hi.congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae Level.ae_law] with p hy
  rw [show l p = p.2 from max_eq_right (Level.lower hy)]

variable (hd : 100000000 ≤ d) {B : Big d}

theorem joint_N (hb : Nuclear B) (hs : IsSelfAdjoint B) :
    Integrable (fun p : Sample d × ℝ => N hd (fun _ => B) p.2 p.1)
      ((law d).prod Level.law) :=
  two_variables (F:=fun ω => sumT hd ω * B * sumT hd ω)
    (((sumT_cont hd).mul (continuous_const (y:=B))).mul (sumT_cont hd))
    (fun ω => ((hb.mul_left (sumT hd ω)).mul_right (sumT hd ω)).compact)
    (fun ω => (realized hd ω).weights.weighted_selfAdjoint (system d) hs)

theorem joint (hb : Nuclear B) (hs : IsSelfAdjoint B) :
    Integrable (Function.uncurry (difference hd B)) ((law d).prod Level.law) :=
  (joint_N hd (diagonal_nuclear hb) (diagonal_selfAdjoint hs)).sub (joint_N hd hb hs)

end Diagonal
end StrictPolya
end
end

/-! ## Comparison with the averaged Gaussian pressure -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows

variable {d n : ℕ} {Ω : Set (Ambient d)}

open StrictPolya.Random
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

theorem width_le : levelWidth ≤ 0.0022 := by norm_num [levelWidth]

def gaussianError (y : ℝ) := Pressure.countingError hs (levelInverse y)

theorem gaussian_int (hf : volume Ω < ⊤) : Integrable (gaussianError hs) Level.law := by
  rw [Level.law,integrable_withDensity_iff_integrable_smul'
    (levelWeight_continuous _).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (levelWeight_nonneg Level.width_pos.le _),smul_eq_mul]
  exact Pressure.averaged_pressure_integrable hs hf Level.width_pos width_le

def pressureCost (Ω : Set (Ambient d)) :=
  -0.9975 * heatLoss Ω (1/4) + 65 / ((d:ℝ)*levelWidth^2) * upperLoss Ω

include hd in
theorem gaussian_le (hb : Bornology.IsBounded Ω) (hf : volume Ω < ⊤) :
    (∫ y, gaussianError hs y ∂Level.law) ≤ pressureCost Ω := by
  have h := Pressure.averaged_pressure hd hs hb hf Level.width_pos width_le
    (shortTime_pos hd) (by linarith [shortTime_lt hd])
  rw [Level.avg_eq] at h
  exact h

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem difference_int {y : ℝ} (hy : y ∈ Level.band) :
    Integrable (fun ω => difference hd (full hd hs) ω y) (law d) := by
  have ha := full_nuclear hd hs
  have hp := full_sa hd hs
  exact (N_integrable hd continuous_const (fun _ => (diagonal_nuclear ha).compact)
    (fun _ => diagonal_selfAdjoint hp) (Level.pos hy)).sub
      (N_integrable hd continuous_const (fun _ => ha.compact) (fun _ => hp) (Level.pos hy))

theorem point {y : ℝ} (hy : y ∈ Level.band) (ω : Sample d) :
    Channel.counts hd hs y ω ≤ gaussianError hs y + difference hd (full hd hs) ω y := by
  have hl := levelInverse_window Level.width_pos width_le (Level.mem_band.mp hy)
  have he := (realized hd ω).relative_bound hs (hl.le.trans width_le)
  rw [levelProfile_levelInverse (Level.pos hy)] at he
  rw [Channel.counts,show system d = (masks d).system from rfl,
    Weights.separated_eq _ _ _ (Level.pos hy),add_sub_assoc]
  exact add_le_add_left he _

theorem average {y : ℝ} (hy : y ∈ Level.band) :
    Channel.averageCount hd hs y ≤
      gaussianError hs y + ∫ ω, difference hd (full hd hs) ω y ∂law d := by
  have hi := difference_int hd hs hy
  have hg := integrable_const (μ:=law d) (gaussianError hs y)
  have h := integral_mono (Channel.counts_int hd hs hy) (hg.add hi) (point hd hs hy)
  rw [integral_add' hg hi,integral_const,probReal_univ,one_smul] at h
  exact h

end Diagonal
end StrictPolya
end
end

/-! ## The separated count from the pressure and the geometric diagonal price -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 180000

namespace Diagonal
open Rows

variable {d n : ℕ} {Ω : Set (Ambient d)}

open StrictPolya.Random
variable (hd : 100000000 ≤ d) (hs : MeasurableSet Ω)

variable (hb : Bornology.IsBounded Ω) (hf : volume Ω < ⊤)

include hf in
theorem discrepancy :
    (∫ y, ∫ ω, difference hd (full hd hs) ω y ∂law d ∂Level.law) ≤
      ∑ i, DiagonalPrice.cost hd Ω i := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hf.ne
  have ha := full_nuclear hd hs
  have hp := full_sa hd hs
  have h := joint hd ha hp
  have hi := fun i => penalty_int hd i ha hp
  rw [← integral_integral_swap h]
  apply le_trans (integral_mono h.integral_prod_left
    (integrable_finsetSum Finset.univ (fun i _ => hi i)) (estimate hd ha hp))
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_le_sum fun i _ => penalty_le hd hs hf i

include hf hb in
theorem averaged :
    (∫ y, Channel.averageCount hd hs y ∂Level.law) ≤
      pressureCost Ω + ∑ i, DiagonalPrice.cost hd Ω i := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hf.ne
  have hg := gaussian_int hs hf
  have h := (joint hd (full_nuclear hd hs) (full_sa hd hs)).integral_prod_right
  apply le_trans (integral_mono_ae (Channel.average_int hd hs) (hg.add h)
    (Level.ae_law.mono fun _ hy => average hd hs hy))
  rw [integral_add' hg h]
  exact add_le_add (gaussian_le hd hs hb hf) (discrepancy hd hs hf)

open Frames
include hb in
theorem bounded (U : Frame d) : Bornology.IsBounded (domain U Ω) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R,fun x hx => ?_⟩
  simpa only [Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map] using
    (show iso U x ∈ Metric.closedBall 0 R from hR hx)

def expense (hd : 100000000 ≤ d) (Ω : Set (Ambient d)) (U : Frame d) :=
  ∑ i, DiagonalPrice.cost hd (domain U Ω) i

def separated (U : Frame d) := Channel.averageCount hd (Channel.measurable hs U) 1

include hf hb in
theorem comparison {b : ℝ} (h : Expected (Frames.law d) (expense hd Ω) b) :
    Expected (Frames.law d) (separated hd hs)
      (0.049 * heatLoss Ω (1/4) + (pressureCost Ω + b)) := by
  apply ((Channel.comparison hd hs hf).add ((Expected.of_const _).add h)).mono
  intro U
  have hq := averaged hd (Channel.measurable hs U) (bounded hb U)
    (by rw [volume_domain U hs];exact hf)
  have he : pressureCost (domain U Ω) = pressureCost Ω := by
    rw [pressureCost,pressureCost,loss_preserved,upper_preserved]
  rw [he] at hq
  apply sub_le_iff_le_add.mp
  apply le_trans _ (le_abs_self _)
  unfold Level.deviation separated
  exact sub_le_sub_left hq _

end Diagonal
end StrictPolya
end
end
