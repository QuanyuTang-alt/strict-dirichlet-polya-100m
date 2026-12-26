/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.Defs
public import StrictPolya.Geometry.SignedSum
public import StrictPolya.Rows.FieldBand
import Mathlib.Tactic

/-! # Pointwise bounds for the four angular factors -/

/-! ## The gate on the retained coordinate space -/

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

theorem gate_ge {k : Fin d} {ξ : Ambient d} {a : ℝ} (ha : a ≤ 1)
    (h : ∀ l < k, a ≤ gateScalar |ξ l|) : a ≤ gate k ξ := by
  rw [gate,Finset.inf'_apply]
  apply Finset.le_inf'
  intro l _
  cases l with
  | none => exact ha
  | some l =>
    rw [gateEntry]
    split
    · exact h _ ‹_›
    · exact ha

theorem gate_proj (hd : 100000000 ≤ d) (j : Step) (ξ : Ambient d) :
    gate (ax j) (proj hd ξ) = gate (axis (step hd j)) ξ := by
  apply le_antisymm
  · apply gate_ge (gate_bounds _ _).2
    intro l hl
    rw [← embed_ax] at hl
    let k : Fin 50 := ⟨l.val, lt_trans (show l.val < (ax j).val from hl) (ax j).isLt⟩
    exact gate_le (j:=k) hl _
  · apply gate_ge (gate_bounds _ _).2
    intro l hl
    rw [proj_apply]
    exact gate_le (by rw [← embed_ax]; exact hl) _

theorem gate_scalar_lip (x y : ℝ) :
    |gateScalar x - gateScalar y| ≤ 500 * |x-y| := by
  have h := lipschitzWith_iff_norm_sub_le.mp clipUnit_lipschitz
    ((0.8135-x)/0.002) ((0.8135-y)/0.002)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,NNReal.coe_one,one_mul,
    ← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.002),
    abs_sub_comm y x] at h
  exact h.trans_eq (by ring)

private theorem gate_le_add (k : Fin 50) (x y : P) :
    gate k x - gate k y ≤ 500 * ‖x-y‖ := by
  rw [sub_le_comm]
  have hp : 0 ≤ 500 * ‖x-y‖ := by positivity
  apply gate_ge ((sub_le_self _ hp).trans (gate_bounds _ _).2)
  intro l hl
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  apply (gate_le hl x).trans
  rw [← sub_le_iff_le_add]
  apply (le_abs_self _).trans
  apply (gate_scalar_lip _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_abs_sub_abs_le _ _).trans
  rw [← PiLp.sub_apply,← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

theorem gate_lip (k : Fin 50) : LipschitzWith 500 (gate k) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [Real.norm_eq_abs,abs_le,NNReal.coe_ofNat]
  refine ⟨?_,gate_le_add _ _ _⟩
  rw [neg_le,neg_sub,norm_sub_rev]
  exact gate_le_add _ _ _

theorem gate_abs (k : Fin 50) (x : P) : |gate k x| ≤ 1 := by
  rw [abs_of_nonneg (gate_bounds k x).1]
  exact (gate_bounds k x).2

theorem gate_eq {k : Fin 50} {x y : P} (h : ∀ l < k, x l = y l) :
    gate k x = gate k y := by
  apply le_antisymm
  · apply gate_ge (gate_bounds _ _).2
    intro l hl
    rw [← h l hl]
    exact gate_le hl _
  · apply gate_ge (gate_bounds _ _).2
    intro l hl
    rw [h l hl]
    exact gate_le hl _


end SignedPrice

end StrictPolya
end
end

/-! ## Lipschitz extensions of the normalized correction fields -/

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

/-- The phase of the first ramp, continued constantly on each side. -/
def phase (j : Step) (x : P) := ramp (coord j x - 0.830001)

/-- The cutoff varies only in the excluded part of an earlier coordinate. -/
def cutoff (j : Step) (x : P) := clipUnit ((1.8 - coord j x) / 0.5)

def cosine (j : Step) (x : P) := cos (phase j x)

def sine (j : Step) (x : P) := sin (phase j x) * cutoff j x

def onsite (i : Step) (x : P) := gate (ax i) x * cosine i x

def preceding (j i : Step) (x : P) := -(gate (ax j) x * sine j x * later j i x)

def extension (j i : Step) := if j = i then onsite i else preceding j i

theorem phase_lip (j : Step) : LipschitzWith rate (phase j) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [Real.norm_eq_abs,rate_val]
  apply (ramp_lipschitz _ _).trans
  rw [sub_sub_sub_cancel_right]
  have h := lipschitzWith_iff_norm_sub_le.mp (coord_lip j) x y
  rw [Real.norm_eq_abs,NNReal.coe_one,one_mul] at h
  exact mul_le_mul_of_nonneg_left h turnRate_pos.le

theorem cutoff_lip (j : Step) : LipschitzWith 2 (cutoff j) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  apply (lipschitzWith_iff_norm_sub_le.mp clipUnit_lipschitz _ _).trans
  rw [NNReal.coe_one,one_mul,Real.norm_eq_abs,← sub_div,sub_sub_sub_cancel_left,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 0.5),abs_sub_comm,NNReal.coe_ofNat]
  have h := lipschitzWith_iff_norm_sub_le.mp (coord_lip j) x y
  rw [Real.norm_eq_abs,NNReal.coe_one,one_mul] at h
  norm_num; linarith only [h]

theorem cutoff_bounds (j : Step) (x : P) : 0 ≤ cutoff j x ∧ cutoff j x ≤ 1 := clipUnit_bounds _

theorem cutoff_abs (j : Step) (x : P) : |cutoff j x| ≤ 1 := by
  rw [abs_of_nonneg (cutoff_bounds j x).1]
  exact (cutoff_bounds j x).2

theorem cutoff_one {x : P} (h : coord j x ≤ 1.3) : cutoff j x = 1 :=
  clipUnit_one ((le_div_iff₀ (by norm_num)).mpr (by linarith only [h]))

theorem cutoff_zero {x : P} (h : 1.8 ≤ coord j x) : cutoff j x = 0 :=
  clipUnit_zero (div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (by norm_num))

theorem sine_abs (j : Step) (x : P) : |sine j x| ≤ 1 := by
  rw [sine,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (cutoff_abs _ _)).trans (abs_sin_le_one _)

theorem extension_abs (j i : Step) (x : P) : |extension j i x| ≤ 1 := by
  unfold extension
  split
  · rw [onsite,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (gate_abs _ _)).trans (abs_cos_le_one _)
  · rw [preceding,abs_neg,abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (component_abs _ _ _)).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (gate_abs _ _)).trans (sine_abs _ _))

theorem cosine_lip (j : Step) : LipschitzWith rate (cosine j) := by
  simpa only [one_mul] using! Real.lipschitzWith_cos.comp (phase_lip j)

theorem sine_lip (j : Step) : LipschitzWith (rate+2) (sine j) := by
  simpa only [one_mul] using! mul_lip (Real.lipschitzWith_sin.comp (phase_lip j)) (cutoff_lip j)
    (fun _ => abs_sin_le_one _) (cutoff_abs j)

theorem onsite_lip (i : Step) : LipschitzWith (500+rate) (onsite i) :=
  mul_lip (gate_lip _) (cosine_lip _) (gate_abs _) (fun _ => abs_cos_le_one _)

theorem preceding_lip (j i : Step) : LipschitzWith (500+(rate+2)+rate) (preceding j i) := by
  have h := mul_lip (gate_lip (ax j)) (sine_lip j) (gate_abs _) (sine_abs _)
  exact (mul_lip h (later_lip _ _) (fun x => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (gate_abs _ _)).trans (sine_abs _ _))
      (component_abs _ _)).neg

theorem extension_lip (j i : Step) : LipschitzWith (500+(rate+2)+rate) (extension j i) := by
  unfold extension
  split
  · exact (onsite_lip i).weaken ((add_le_add_right (le_self_add) _).trans (le_self_add))
  · exact preceding_lip j i


end SignedPrice

end StrictPolya
end
end

/-! ## Agreement of the extensions with the original row kernels -/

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

theorem phase_zero {x : P} (h : coord j x ≤ 0.830001) : phase j x = 0 :=
  ramp_zero (sub_nonpos.mpr h)

theorem phase_full {x : P} (h : 0.920001 ≤ coord j x) : phase j x = π/2 :=
  ramp_full (by linarith only [h])

theorem phase_eq {x : P} (h : coord j x ≤ 1.6) : phase j x = spin j x := by
  rw [spin,polar,min_eq_left (by linarith only [h] : coord j x - 0.830001 ≤ 2.399999-coord j x)]
  rfl

theorem prior_miss {x : P} (h : ax j < ax i) (hx : x ∈ allowed i) :
    coord j x < 0.920002 ∨ 2.309998 < coord j x := by
  have he := axisMiss_iff.mp (hx.2 _ h)
  rw [← coord_abs j x] at he
  rcases he with h|h
  · exact Or.inl ((le_abs_self _).trans_lt h)
  rcases lt_abs.mp h with h|h
  · exact Or.inr h
  · exact Or.inl (by linarith)

theorem sine_lower {x : P} (h : coord j x ≤ 0.830001) : sine j x = 0 := by
  rw [sine,phase_zero h,sin_zero,zero_mul]

theorem sine_upper {x : P} (h : 1.8 ≤ coord j x) : sine j x = 0 := by
  rw [sine,cutoff_zero h,mul_zero]

theorem sine_mem {x : P} (h : ax j < ax i) (hx : x ∈ allowed i) (hs : sine j x ≠ 0) :
    coord j x ∈ Icc (0.830001:ℝ) 0.920002 := by
  have hl : 0.830001 < coord j x := lt_of_not_ge (mt sine_lower hs)
  exact ⟨hl.le,((prior_miss h hx).resolve_right
    (fun b => hs (sine_upper (by linarith)))).le⟩

theorem cosine_mem {x : P} (hx : x ∈ allowed i) (hs : cosine i x ≠ 0) :
    coord i x ∈ Icc (0.83:ℝ) 0.920001 := by
  refine ⟨hx.1.le,(lt_of_not_ge ?_).le⟩
  intro h
  exact hs (by rw [cosine,phase_full h,cos_pi_div_two])

theorem cosine_proj (hd : 100000000 ≤ d) {ξ : Ambient d} (hx : proj hd ξ ∈ allowed i) :
    cosine i (proj hd ξ) = lowerCos hd i ξ := by
  rw [lowerCos,← coord_proj]
  split
  next h =>
    rw [cosine,phase_eq (h.2.trans (by norm_num)),spin_proj]
    rfl
  next h => exact not_ne_iff.mp (mt (cosine_mem hx) h)

theorem sine_proj (hd : 100000000 ≤ d) (h : ax j < ax i) {ξ : Ambient d}
    (hx : proj hd ξ ∈ allowed i) : sine j (proj hd ξ) = lowerSin hd j ξ := by
  rw [lowerSin,← coord_proj]
  split
  next hu =>
    rw [sine,cutoff_one (hu.2.trans (by norm_num)),mul_one,
      phase_eq (hu.2.trans (by norm_num)),spin_proj]
    rfl
  next hu => exact not_ne_iff.mp (mt (sine_mem h hx) hu)

theorem extension_proj (hd : 100000000 ≤ d) (h : eligible j i) {ξ : Ambient d}
    (hx : proj hd ξ ∈ allowed i) : extension j i (proj hd ξ) = c hd j i ξ := by
  rw [c,eq_div_iff turnRate_pos.ne',fieldEntry]
  rcases eligible_iff.mp h with h|h
  · subst j
    rw [extension,ite_eq_left rfl,onsite,gate_proj,cosine_proj hd hx,
      ite_eq_left rfl,after_zero hd le_rfl]
    ring
  · rw [extension,ite_eq_right (step_lt h).ne,preceding,gate_proj,
      ite_eq_right (step_lt h).ne',← sine_proj hd h hx]
    by_cases hs : sine j (proj hd ξ) = 0
    · rw [hs]; ring
    rw [later_proj hd h ((by norm_num : (0:ℝ) ≤ 0.830001).trans (sine_mem h hx hs).1)]
    ring

theorem onsite_strip {x : P} (hx : x ∈ allowed i) :
    cosine i x ^ 2 = currentBand (coord i x) := by
  rw [currentBand]
  by_cases h : coord i x ∈ Icc (0.83:ℝ) 0.920001
  · rw [indicator_of_mem h]; rfl
  rw [indicator_of_notMem h,not_ne_iff.mp (mt (cosine_mem hx) h),zero_pow (by decide : 2 ≠ 0)]

theorem preceding_strip {x : P} (h : ax j < ax i) (hx : x ∈ allowed i) :
    sine j x ^ 2 = earlierBand (coord j x) := by
  rw [earlierBand]
  by_cases hu : coord j x ∈ Icc (0.830001:ℝ) 0.920002
  · rw [indicator_of_mem hu,sine,cutoff_one (hu.2.trans (by norm_num)),mul_one]; rfl
  rw [indicator_of_notMem hu,not_ne_iff.mp (mt (sine_mem h hx) hu),zero_pow (by decide : 2 ≠ 0)]


end SignedPrice

end StrictPolya
end
end

/-! ## Gradients of retained scalar factors -/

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

open InnerProductSpace
variable {f g : P → ℝ} {x : P} {K : ℝ≥0}

theorem grad_measurable (f : P → ℝ) : Measurable (gradient f) :=
  (toDual ℝ P).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

theorem grad_le (hf : LipschitzWith K f) (x : P) : ‖gradient f x‖ ≤ K := by
  rw [← (toDual ℝ P).norm_map,toDual_gradient]
  exact norm_fderiv_le_of_lipschitz ℝ hf

theorem grad_inner (f : P → ℝ) (x v : P) :
    ⟪gradient f x,v⟫_ℝ = fderiv ℝ f x v := by
  rw [← toDual_apply_apply,toDual_gradient]

theorem grad_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x = f x • gradient g x + g x • gradient f x := by
  apply (toDual ℝ P).injective
  rw [toDual_gradient,map_add,map_smulₛₗ,map_smulₛₗ,toDual_gradient,toDual_gradient]
  exact fderiv_mul hf hg

theorem grad_neg (f : P → ℝ) (x : P) :
    gradient (fun y => -f y) x = -gradient f x := by
  apply (toDual ℝ P).injective
  rw [toDual_gradient,map_neg,toDual_gradient]
  exact fderiv_neg

theorem grad_sin (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => sin (f y)) x = cos (f x) • gradient f x := by
  apply (toDual ℝ P).injective
  rw [toDual_gradient,map_smulₛₗ,toDual_gradient]
  exact hf.hasFDerivAt.sin.fderiv

theorem grad_cos (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => cos (f y)) x = -sin (f x) • gradient f x := by
  apply (toDual ℝ P).injective
  rw [toDual_gradient,map_smulₛₗ,toDual_gradient]
  exact hf.hasFDerivAt.cos.fderiv

theorem grad_fixed {l : Fin 50} (h : ∀ t : ℝ, f (x + t • coordinate l) = f x) :
    gradient f x l = 0 := by
  by_cases hf : DifferentiableAt ℝ f x
  · rw [← inner_coordinate_real,grad_inner]
    have h₁ : HasDerivAt (fun t : ℝ => f (x + t • coordinate l))
        (fderiv ℝ f x (coordinate l)) 0 :=
      hf.hasFDerivAt.hasLineDerivAt (coordinate l)
    rw [show (fun t : ℝ => f (x + t • coordinate l)) = (fun _ : ℝ => f x) from funext h] at h₁
    exact h₁.unique (hasDerivAt_const _ _)
  · rw [gradient_eq_zero_of_not_differentiableAt hf, PiLp.zero_apply]

theorem grad_constant {a : ℝ} (h : ∀ᶠ y in 𝓝 x, f y = a) : gradient f x = 0 := by
  have he : f =ᶠ[𝓝 x] Function.const P a := h
  rw [he.gradient_eq,gradient_const]

theorem grad_orthogonal {u v : P}
    (h : ∀ l : Fin 50, u l = 0 ∨ v l = 0) : ⟪u,v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro l _
  rcases h l with h|h <;> simp [h]

theorem grad_mul_sq (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : ⟪gradient f x,gradient g x⟫_ℝ = 0) :
    ‖gradient (fun y => f y * g y) x‖^2 =
      f x^2 * ‖gradient g x‖^2 + g x^2 * ‖gradient f x‖^2 := by
  rw [grad_mul hf hg,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (gradient f x),h,mul_zero,mul_zero,mul_zero,add_zero,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]

theorem coordinate_fixed {l k : Fin 50} (hne : l ≠ k) (x : P) (t : ℝ) :
    (x + t • coordinate l) k = x k := by
  simp [coordinate,EuclideanSpace.single,hne.symm]


end SignedPrice

end StrictPolya
end
end

/-! ## Support and orthogonality of the gate derivative -/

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

variable {x : P} {k l : Fin 50}

theorem gate_fixed (h : k ≤ l) (x : P) : gradient (gate k) x l = 0 := by
  apply grad_fixed
  intro t
  exact gate_eq (fun _ hu => coordinate_fixed (ne_of_gt (hu.trans_le h)) _ _)

theorem phase_fixed (h : l ≠ ax j) (x : P) : gradient (phase j) x l = 0 := by
  apply grad_fixed
  intro t
  rw [phase,phase,coord,coordinate_fixed h,coord]

theorem cosine_fixed (h : l ≠ ax j) (x : P) : gradient (cosine j) x l = 0 := by
  apply grad_fixed
  intro t
  rw [cosine,cosine,phase,phase,coord,coordinate_fixed h,coord]

theorem sine_fixed (h : l ≠ ax j) (x : P) : gradient (sine j) x l = 0 := by
  apply grad_fixed
  intro t
  simp only [sine,phase,cutoff,coord,coordinate_fixed h]

theorem spin_fixed (h : l ≠ ax j) (x : P) (t : ℝ) :
    spin j (x + t • coordinate l) = spin j x := by
  rw [spin,spin,coord,coordinate_fixed h,coord]

theorem later_fixed (h : ax j < ax i) (hl : l ≤ ax j) (x : P) :
    gradient (later j i) x l = 0 := by
  apply grad_fixed
  intro t
  rw [later,component,component,spin_fixed (ne_of_lt (hl.trans_lt h))]
  refine congrArg (fun b => sin (spin i x) * b) ?_
  refine Finset.prod_congr rfl fun e he => ?_
  rw [spin_fixed (ne_of_lt (hl.trans_lt (Finset.mem_filter.mp he).2))]

theorem gate_cos_orth (j : Step) (x : P) :
    ⟪gradient (gate (ax j)) x, gradient (cosine j) x⟫_ℝ = 0 := by
  apply grad_orthogonal
  intro l
  rcases le_or_gt (ax j) l with h|h
  · exact Or.inl (gate_fixed h x)
  · exact Or.inr (cosine_fixed h.ne x)

theorem gate_sin_orth (j : Step) (x : P) :
    ⟪gradient (gate (ax j)) x, gradient (sine j) x⟫_ℝ = 0 := by
  apply grad_orthogonal
  intro l
  rcases le_or_gt (ax j) l with h|h
  · exact Or.inl (gate_fixed h x)
  · exact Or.inr (sine_fixed h.ne x)

theorem later_orth (h : ax j < ax i) (x : P) :
    ⟪gradient (fun y => gate (ax j) y * sine j y) x, gradient (later j i) x⟫_ℝ = 0 := by
  apply grad_orthogonal
  intro l
  rcases le_or_gt l (ax j) with hl|hl
  · exact Or.inr (later_fixed h hl x)
  left
  apply grad_fixed
  intro t
  have he : gate (ax j) (x+t • coordinate l) = gate (ax j) x :=
    gate_eq fun _ hu => coordinate_fixed (ne_of_gt (hu.trans hl)) _ _
  simp only [he,sine,phase,cutoff,coord,coordinate_fixed hl.ne']

theorem gate_active (h : gate k x ≠ 0) (l : Fin 50) (hl : l < k) : |x l| ≤ 0.8135 :=
  (gate_pos.mp (lt_of_le_of_ne (gate_bounds k x).1 h.symm) _ hl).le

theorem gate_grad_active (hg : gradient (gate k) x ≠ 0) (l : Fin 50) (hl : l < k) :
    |x l| ≤ 0.8135 := by
  by_contra! he
  apply hg
  apply grad_constant (a:=0)
  filter_upwards [((PiLp.continuous_apply 2 (fun _ : Fin 50 => ℝ) l).abs.continuousAt
    (lt_mem_nhds he))] with y hy
  exact not_ne_iff.mp fun h => (gate_active h l hl).not_gt hy

theorem gate_grad_edge (hg : gradient (gate k) x ≠ 0) :
    ∃ l < k, |x l| ∈ Icc (0.8115:ℝ) 0.8135 := by
  by_contra h
  have hs (l : Fin 50) (hl : l < k) : |x l| < 0.8115 :=
    lt_of_not_ge fun he => h ⟨l,hl,he,gate_grad_active hg l hl⟩
  apply hg
  apply grad_constant (a:=1)
  have he : ∀ᶠ y in 𝓝 x, ∀ l ∈ Finset.Iio k, |y l| < 0.8115 := by
    refine (eventually_all_finset _).mpr fun l hl => ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin 50 => ℝ) l).abs.continuousAt.eventually
      (gt_mem_nhds (hs l (Finset.mem_Iio.mp hl)))
  filter_upwards [he] with y hy
  exact gate_one fun l hl => (hy l (Finset.mem_Iio.mpr hl)).le


end SignedPrice

end StrictPolya
end
end

/-! ## Sharp complementary sine and cosine strip bounds -/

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

variable {x : P}

theorem grad_phase_small (h : coord j x < 0.830001) : gradient (phase j) x = 0 := by
  apply grad_constant (a:=0)
  filter_upwards [(coord_cont j).continuousAt.eventually (gt_mem_nhds h)] with y hy
  exact phase_zero (le_of_lt hy)

theorem grad_phase_large (h : 0.920001 < coord j x) : gradient (phase j) x = 0 := by
  apply grad_constant (a:=π/2)
  filter_upwards [(coord_cont j).continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact phase_full (le_of_lt hy)

theorem grad_cutoff (h : ax j < ax i) (hx : x ∈ allowed i) :
    gradient (cutoff j) x = 0 := by
  rcases prior_miss h hx with h|h
  · apply grad_constant (a:=1)
    filter_upwards [(coord_cont j).continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact cutoff_one ((le_of_lt hy).trans (by norm_num))
  · apply grad_constant (a:=0)
    filter_upwards [(coord_cont j).continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact cutoff_zero ((by norm_num : (1.8:ℝ) ≤ 2.309998).trans (le_of_lt hy))

theorem grad_phase_le (j : Step) (x : P) : ‖gradient (phase j) x‖^2 ≤ turnRate^2 :=
  pow_le_pow_left₀ (norm_nonneg _) (grad_le (phase_lip j) x) 2

theorem grad_cos_bound (hp : DifferentiableAt ℝ (phase j) x) :
    ‖gradient (cosine j) x‖^2 ≤ turnRate^2 * earlierBand (coord j x) := by
  unfold cosine
  rw [grad_cos hp,norm_smul,Real.norm_eq_abs,abs_neg,mul_pow,sq_abs]
  by_cases hs : coord j x ∈ Icc (0.830001:ℝ) 0.920002
  · rw [earlierBand,indicator_of_mem hs,mul_comm _ (‖gradient _ _‖^2)]
    exact mul_le_mul_of_nonneg_right (grad_phase_le _ _) (sq_nonneg _)
  have hz : gradient (phase j) x = 0 := by
    by_cases hu : coord j x < 0.830001
    · exact grad_phase_small hu
    apply grad_phase_large
    exact lt_of_le_of_lt (by norm_num : (0.920001:ℝ) ≤ 0.920002)
      (lt_of_not_ge (fun e => hs ⟨le_of_not_gt hu,e⟩))
  rw [earlierBand,indicator_of_notMem hs,hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]

theorem grad_sin_bound (h : ax j < ax i) (hx : x ∈ allowed i)
    (hp : DifferentiableAt ℝ (phase j) x) (hc : DifferentiableAt ℝ (cutoff j) x) :
    ‖gradient (sine j) x‖^2 ≤ turnRate^2 * currentBand (coord j x) := by
  unfold sine
  rw [grad_mul hp.sin hc,grad_cutoff h hx,smul_zero,zero_add,grad_sin hp,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  apply le_trans (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (cutoff_bounds _ _).1 (cutoff_bounds _ _).2))
  by_cases hs : coord j x ∈ Icc (0.83:ℝ) 0.920001
  · rw [currentBand,indicator_of_mem hs,mul_comm _ (‖gradient _ _‖^2)]
    exact mul_le_mul_of_nonneg_right (grad_phase_le _ _) (sq_nonneg _)
  have hz : gradient (phase j) x = 0 := by
    by_cases hu : coord j x < 0.83
    · exact grad_phase_small (hu.trans (by norm_num))
    exact grad_phase_large (lt_of_not_ge (fun e => hs ⟨le_of_not_gt hu,e⟩))
  rw [currentBand,indicator_of_notMem hs,hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]


end SignedPrice

end StrictPolya
end
end

/-! ## Signed Pointwise -/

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

variable {x : P}

def strip (b : Bool) := if b then currentBand else earlierBand

theorem strip_nonneg (b : Bool) (x : ℝ) : 0 ≤ strip b x := by
  cases b
  · exact earlierBand_nonneg _
  · exact currentBand_nonneg _

theorem rotation_sq (i : Step) (x : P) : rotation i x ^ 2 ≤ 1 :=
  (sq_le_sq.mpr ((component_abs _ _ _).trans_eq (abs_one (α:=ℝ)).symm)).trans_eq (one_pow _)

theorem rotation_grad_sq (i : Step) (x : P) : ‖gradient (rotation i) x‖^2 ≤ turnRate^2 :=
  pow_le_pow_left₀ (norm_nonneg _) (grad_le (rotation_lip i) _) 2

theorem extension_sq (h : eligible j i) (hx : x ∈ allowed i) :
    extension j i x ^ 2 ≤ gate (ax j) x ^ 2 * strip (decide (j=i)) (coord j x) := by
  rcases eligible_iff.mp h with h|h
  · subst j
    rw [extension,ite_eq_left rfl,onsite,mul_pow,onsite_strip hx,decide_eq_true rfl]
    exact le_rfl
  · rw [extension,ite_eq_right (step_lt h).ne,preceding,neg_sq,mul_pow,mul_pow,
      preceding_strip h hx,decide_eq_false (step_lt h).ne]
    exact mul_le_of_le_one_right
      (mul_nonneg (sq_nonneg _) (earlierBand_nonneg _)) ((sq_le_sq.mpr
        ((component_abs _ _ _).trans_eq (abs_one (α:=ℝ)).symm)).trans_eq (one_pow _))

theorem onsite_grad (hx : x ∈ allowed i) (hg : DifferentiableAt ℝ (gate (ax i)) x)
    (hp : DifferentiableAt ℝ (phase i) x) :
    ‖gradient (onsite i) x‖^2 ≤
      turnRate^2 * (gate (ax i) x ^ 2 * earlierBand (coord i x)) +
      ‖gradient (gate (ax i)) x‖^2 * currentBand (coord i x) := by
  unfold onsite
  have hc : DifferentiableAt ℝ (cosine i) x := hp.cos
  rw [grad_mul_sq hg hc (gate_cos_orth i x),onsite_strip hx,mul_comm (currentBand _),
    mul_left_comm (turnRate^2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (grad_cos_bound hp) (sq_nonneg _)) le_rfl

theorem preceding_grad (h : ax j < ax i) (hx : x ∈ allowed i)
    (hg : DifferentiableAt ℝ (gate (ax j)) x)
    (hp : DifferentiableAt ℝ (phase j) x) (hc : DifferentiableAt ℝ (cutoff j) x)
    (ha : DifferentiableAt ℝ (later j i) x) :
    ‖gradient (preceding j i) x‖^2 ≤ turnRate^2 *
      (gate (ax j) x ^ 2 * earlierBand (coord j x) +
       gate (ax j) x ^ 2 * currentBand (coord j x)) +
      ‖gradient (gate (ax j)) x‖^2 * earlierBand (coord j x) := by
  have hs : DifferentiableAt ℝ (sine j) x := hp.sin.mul hc
  have hu : DifferentiableAt ℝ (fun y => gate (ax j) y * sine j y) x := hg.mul hs
  have ha₁ : later j i x ^ 2 ≤ 1 := (sq_le_sq.mpr
    ((component_abs _ _ _).trans_eq (abs_one (α:=ℝ)).symm)).trans_eq (one_pow _)
  have ha₂ : ‖gradient (later j i) x‖^2 ≤ turnRate^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (grad_le (later_lip _ _) _) 2
  unfold preceding
  rw [grad_neg,norm_neg,grad_mul_sq hu ha (later_orth h x)]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left ha₂ (sq_nonneg _))
    (mul_le_of_le_one_left (sq_nonneg _) ha₁))
  rw [grad_mul_sq hg hs (gate_sin_orth j x),mul_pow,preceding_strip h hx]
  apply le_trans (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left
    (grad_sin_bound h hx hp hc) (sq_nonneg _)) le_rfl))
  exact le_of_eq (by ring)

theorem extension_grad (h : eligible j i) :
    ∀ᵐ x : P, x ∈ allowed i → ‖gradient (extension j i) x‖^2 ≤ turnRate^2 *
      (gate (ax j) x ^ 2 * earlierBand (coord j x) +
       if j = i then 0 else gate (ax j) x ^ 2 * currentBand (coord j x)) +
      ‖gradient (gate (ax j)) x‖^2 * strip (decide (j=i)) (coord j x) := by
  filter_upwards [(gate_lip (ax j)).ae_differentiableAt, (phase_lip j).ae_differentiableAt,
    (cutoff_lip j).ae_differentiableAt,(later_lip j i).ae_differentiableAt] with x hg hp hc ha
  intro hx
  rcases eligible_iff.mp h with h|h
  · subst j
    rw [extension,ite_eq_left rfl,ite_eq_left rfl,add_zero,decide_eq_true rfl]
    exact onsite_grad hx hg hp
  · rw [extension,ite_eq_right (step_lt h).ne,ite_eq_right (step_lt h).ne,
      decide_eq_false (step_lt h).ne]
    exact preceding_grad h hx hg hp hc ha


end SignedPrice

end StrictPolya
end
end
