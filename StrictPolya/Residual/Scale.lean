/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import StrictPolya.Average.Regularized
public import StrictPolya.Geometry.Levels
public import StrictPolya.Geometry.OuterArc
public import StrictPolya.Residual.Diagonal
import Mathlib.Tactic

/-! # Translation averages and the determinant test -/

/-! ## Differentiation of a compactly supported translate average -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000


set_option backward.isDefEq.respectTransparency false
open Set
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def translateMean (μ : Measure X) (p : X → V) (F : V → ℂ) (w : V) :=
  ∫ x, F (w + p x) ∂μ

def dval (v : V) (F : V → ℂ) (w : V) := fderiv ℂ F w v

omit [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] in
lemma translate_open {p : X → V} {F : V → ℂ} {w : V} (hp : Continuous p)
    (h : ∀ x, ContDiffAt ℂ 1 F (w + p x)) :
    ∃ U : Set V, w ∈ U ∧ IsOpen U ∧ ∀ z ∈ U, ∀ x, ContDiffAt ℂ 1 F (z + p x) := by
  have ho : IsOpen {z | ContDiffAt ℂ 1 F z} := by
    apply isOpen_iff_mem_nhds.mpr
    exact fun z hz => ContDiffAt.eventually hz (by simp)
  have hc : Continuous (fun y : V × X => y.1 + p y.2) :=
    continuous_fst.add (hp.comp continuous_snd)
  obtain ⟨U,W,hU,_,hw,hW,hl⟩ := generalized_tube_lemma
    (isCompact_singleton (x := w)) (isCompact_univ (X := X)) (ho.preimage hc) (by
      rintro ⟨z,x⟩ ⟨hz,_⟩
      change z = w at hz
      exact hz.symm ▸ h x)
  exact ⟨U,hw (mem_singleton _),hU,fun z hz x => hl (show (z,x) ∈ U ×ˢ W from
    ⟨hz,hW (mem_univ x)⟩)⟩

lemma translate_derivative_on {p : X → V} {F : V → ℂ} {U : Set V} (hp : Continuous p)
    (hU : IsOpen U) (h : ∀ z ∈ U, ∀ x, ContDiffAt ℂ 1 F (z + p x)) :
    ContinuousOn (fun z => ∫ x, fderiv ℂ F (z + p x) ∂μ) U ∧
    ∀ z ∈ U, HasFDerivAt (translateMean μ p F) (∫ x, fderiv ℂ F (z + p x) ∂μ) z := by
  have hc : Continuous (fun y : V × X => y.1 + p y.2) :=
    continuous_fst.add (hp.comp continuous_snd)
  have hd : ContinuousOn (fun y : V × X => fderiv ℂ F (y.1 + p y.2)) (U ×ˢ univ) := by
    intro y hy
    exact (((h y.1 hy.1 y.2).continuousAt_fderiv (by simp)).comp_of_eq (hc.continuousAt (x := y)) rfl).continuousWithinAt
  refine ⟨continuousOn_integral_of_compact_support (μ := μ) isCompact_univ hd
    (fun _ x _ hx => (hx (mem_univ x)).elim),?_⟩
  intro z hz
  have h₁ : ContinuousOn (Function.uncurry (fun z x => F (z + p x))) (U ×ˢ univ) := by
    intro y hy
    exact ((h y.1 hy.1 y.2).continuousAt.comp_of_eq (hc.continuousAt (x := y)) rfl).continuousWithinAt
  have h₂ : ∀ x ∈ (univ : Set X), DifferentiableOn ℂ (fun z => F (z + p x)) U := by
    intro x _ v hv
    exact (((h v hv x).differentiableAt (by simp)).comp v
      (differentiableAt_id.add_const _)).differentiableWithinAt
  have h₃ := hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space (μ := μ)
    (hU.mem_nhds hz) isCompact_univ (measure_ne_top _ univ) Subset.rfl h₁ h₂
    (by simpa only [fderiv_comp_add_right] using hd)
  simp only [Measure.restrict_univ,fderiv_comp_add_right] at h₃
  exact h₃

lemma translate_smooth (μ : Measure X) [IsFiniteMeasure μ]
    {p : X → V} {F : V → ℂ} {w : V} (hp : Continuous p)
    (h : ∀ x, ContDiffAt ℂ 1 F (w + p x)) :
    ContDiffAt ℂ 1 (translateMean μ p F) w := by
  obtain ⟨U,hw,hU,hl⟩ := translate_open hp h
  obtain ⟨h₁,h₂⟩ := translate_derivative_on (μ := μ) hp hU hl
  exact contDiffAt_one_iff.mpr ⟨_,U,hU.mem_nhds hw,h₁,h₂⟩

lemma dval_translate (μ : Measure X) [IsFiniteMeasure μ] (v : V)
    {p : X → V} {F : V → ℂ} {w : V} (hp : Continuous p)
    (h : ∀ x, ContDiffAt ℂ 1 F (w + p x)) :
    dval v (translateMean μ p F) w = translateMean μ p (dval v F) w := by
  obtain ⟨U,hw,hU,hl⟩ := translate_open hp h
  have hc : Continuous (fun x => fderiv ℂ F (w + p x)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact ((h x).continuousAt_fderiv (by simp)).comp_of_eq
      ((continuous_const (y := w)).add hp).continuousAt rfl
  rw [dval, ((translate_derivative_on (μ := μ) hp hU hl).2 w hw).fderiv,
    ContinuousLinearMap.integral_apply (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  rfl

end StrictPolya.Residual
end
end

/-! ## Averaging one derivative over one uniform summand -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000


set_option backward.isDefEq.respectTransparency false
open Set
namespace Box
abbrev V := ℂ × ℂ

def shift (v : V) (t : ℝ) := ((t - 1/2)/3) • v
def move (v : V) (x : unitInterval) := shift v x.val
def avg (v : V) := translateMean (volume : Measure unitInterval) (move v)
def ends (v : V) (F : V → ℂ) (z : V) :=
  (3:ℂ) * (F (z + move v 1) - F (z + move v 0))

lemma continuous_shift (v : V) : Continuous (shift v) := by unfold shift; fun_prop
lemma continuous_move (v : V) : Continuous (move v) :=
  (continuous_shift v).comp continuous_subtypeVal

lemma hasDerivAt_shift (v : V) (t : ℝ) : HasDerivAt (shift v) ((1/3:ℝ) • v) t := by
  exact (((hasDerivAt_id' t).sub_const (1/2)).div_const 3).smul_const v

variable {z v u : V} {F : V → ℂ}

lemma smooth_avg (h : ∀ x, ContDiffAt ℂ 1 F (z + move v x)) :
    ContDiffAt ℂ 1 (avg v F) z := translate_smooth volume (continuous_move v) h

lemma smooth_shift (h : ContDiffAt ℂ 1 F (z + v)) :
    ContDiffAt ℂ 1 (fun w => F (w + v)) z :=
  h.comp z (contDiffAt_id.add contDiffAt_const)

lemma smooth_ends (h : ∀ x, ContDiffAt ℂ 1 F (z + move v x)) :
    ContDiffAt ℂ 1 (ends v F) z :=
  contDiffAt_const.mul ((smooth_shift (h 1)).sub (smooth_shift (h 0)))

lemma dval_avg (u : V) (h : ∀ x, ContDiffAt ℂ 1 F (z + move v x)) :
    dval u (avg v F) z = avg v (dval u F) z :=
  dval_translate volume u (continuous_move v) h

lemma dval_ends (u : V) (h : ∀ x, ContDiffAt ℂ 1 F (z + move v x)) :
    dval u (ends v F) z = ends v (dval u F) z := by
  have h₁ := (smooth_shift (h 1)).differentiableAt (by simp)
  have h₀ := (smooth_shift (h 0)).differentiableAt (by simp)
  unfold dval ends
  have ha := ((h₁.hasFDerivAt.sub h₀.hasFDerivAt).const_mul (3:ℂ)).fderiv
  rw [fderiv_comp_add_right,fderiv_comp_add_right] at ha
  exact congrArg (fun L : V →L[ℂ] ℂ => L u) ha

lemma dval_integral (h : ∀ x, ContDiffAt ℂ 1 F (z + move v x)) :
    dval v (avg v F) z = ends v F z := by
  let A := fun t : ℝ => z + shift v t
  let f := fun t : ℝ => F (A t)
  let g := fun t : ℝ => dval v F (A t)
  have hs : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℂ 1 F (A t) := fun t ht => h ⟨t,ht⟩
  have ha : Continuous A := continuous_const.add (continuous_shift v)
  have hg : ContinuousOn g (Icc 0 1) := by
    intro t ht
    exact ((((hs t ht).continuousAt_fderiv (by simp)).comp_of_eq
      (ha.continuousAt (x := t)) rfl).clm_apply continuousAt_const).continuousWithinAt
  have hf : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun r => (3:ℂ) * f r) (g t) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hd : HasDerivAt A ((1/3:ℝ) • v) t := (hasDerivAt_shift v t).const_add _
    have h' : HasDerivAt f (fderiv ℂ F (A t) ((1/3:ℝ) • v)) t :=
      (((hs t ht).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hd
    have h'' := h'.const_mul (3:ℂ)
    rw [map_smul_of_tower,Complex.real_smul,← mul_assoc] at h''
    norm_num at h''
    exact h''
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hf
    (hg.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc,← mul_sub] at he
  rw [dval_avg v h]
  exact he
end Box

end StrictPolya.Residual
end
end

/-! ## The directional boundary operator for a square -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set
namespace Box


structure Direction where
  x : ℝ
  y : ℝ
  unit : x^2+y^2 = 1

def e : V := (1,0)
def f : V := (0,1)

def Direction.α (u : Direction) : ℂ := Complex.I * u.x
def Direction.β (u : Direction) : ℂ := Complex.I * u.y
def Direction.vector (u : Direction) : V := u.α • e + u.β • f

def mean (F : V → ℂ) := avg e (avg f F)
def edge (u : Direction) (F : V → ℂ) (w : V) :=
  u.α * ends e (avg f F) w + u.β * avg e (ends f F) w

def squareAt (P : V → Prop) (z : V) := ∀ x y, P (z + move e x + move f y)

variable {z : V} {F G : V → ℂ} (u : Direction)

lemma smooth_mean (h : squareAt (ContDiffAt ℂ 1 F) z) :
    ContDiffAt ℂ 1 (mean F) z := smooth_avg fun x => smooth_avg (h x)

lemma smooth_edge (h : squareAt (ContDiffAt ℂ 1 F) z) :
    ContDiffAt ℂ 1 (edge u F) z :=
  (contDiffAt_const.mul (smooth_ends fun x => smooth_avg (h x))).add
    (contDiffAt_const.mul (smooth_avg fun x => smooth_ends (h x)))

lemma avg_congr {v : V} (h : ∀ x, F (z + move v x) = G (z + move v x)) :
    avg v F z = avg v G z :=
  integral_congr_ae (Eventually.of_forall h)

lemma ends_congr {v : V} (h : ∀ x, F (z + move v x) = G (z + move v x)) :
    ends v F z = ends v G z := by rw [ends,ends,h,h]

lemma edge_congr (h : squareAt (fun w => F w = G w) z) :
    edge u F z = edge u G z := by
  have h₁ := ends_congr (v := e) (F := avg f F) (G := avg f G) (z := z)
    (fun x => avg_congr (h x))
  have h₂ := avg_congr (v := e) (F := ends f F) (G := ends f G) (z := z)
    (fun x => ends_congr (h x))
  rw [edge,edge,h₁,h₂]

lemma dval_mean (h : squareAt (ContDiffAt ℂ 1 F) z) :
    dval u.vector (mean F) z = edge u F z := by
  have h₁ : dval e (mean F) z = ends e (avg f F) z :=
    dval_integral fun x => smooth_avg (h x)
  have h₂ : dval f (mean F) z = avg e (ends f F) z := by
    rw [mean,dval_avg f (fun x => smooth_avg (h x))]
    exact avg_congr fun x => dval_integral (h x)
  rw [edge,← h₁,← h₂,Direction.vector]
  simp only [dval,map_add,map_smul,smul_eq_mul]

lemma dval_edge (v : V) (h : squareAt (ContDiffAt ℂ 1 F) z) :
    dval v (edge u F) z = edge u (dval v F) z := by
  have h₁ : dval v (ends e (avg f F)) z = ends e (avg f (dval v F)) z := by
    rw [dval_ends v (fun x => smooth_avg (h x))]
    exact ends_congr fun x => dval_avg v (h x)
  have h₂ : dval v (avg e (ends f F)) z = avg e (ends f (dval v F)) z := by
    rw [dval_avg v (fun x => smooth_ends (h x))]
    exact avg_congr fun x => dval_ends v (h x)
  have hg₁ := (smooth_ends fun x => smooth_avg (h x)).differentiableAt (by simp)
  have hg₂ := (smooth_avg fun x => smooth_ends (h x)).differentiableAt (by simp)
  have hg := ((hg₁.hasFDerivAt.const_mul u.α).add
    (hg₂.hasFDerivAt.const_mul u.β)).fderiv
  conv_rhs => rw [edge,← h₁,← h₂]
  exact congrArg (fun L : V →L[ℂ] ℂ => L v) hg
end Box


namespace Box
variable {z v : V} {F : V → ℂ} {C : ℝ}

lemma norm_avg (h : ∀ x, ‖F (z + move v x)‖ ≤ C) : ‖avg v F z‖ ≤ C := by
  simpa only [avg,translateMean,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := (volume : Measure unitInterval))
      (f := fun x => F (z + move v x)) (Eventually.of_forall h)

lemma norm_ends (h : ∀ x, ‖F (z + move v x)‖ ≤ C) : ‖ends v F z‖ ≤ 6*C := by
  rw [ends,norm_mul,Complex.norm_ofNat]
  linarith only [norm_sub_le (F (z + move v 1)) (F (z + move v 0)),h 1,h 0]

lemma norm_mean (h : squareAt (fun w => ‖F w‖ ≤ C) z) : ‖mean F z‖ ≤ C :=
  norm_avg fun x => norm_avg (h x)

lemma Direction.one_norm (u : Direction) : ‖u.α‖ + ‖u.β‖ ≤ Real.sqrt 2 := by
  simp only [α,β,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by norm_num)]
  have h : |u.x|^2+|u.y|^2=1 := by simp only [sq_abs,u.unit]
  linarith only [h,sq_nonneg (|u.x| - |u.y|)]

def cost : ℝ := 6 * Real.sqrt 2
lemma cost_nonneg : 0 ≤ cost := by unfold cost; positivity

lemma norm_edge (u : Direction) (h : squareAt (fun w => ‖F w‖ ≤ C) z) :
    ‖edge u F z‖ ≤ cost*C := by
  have hc := le_trans (norm_nonneg _) (norm_mean h)
  unfold edge
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul,norm_mul]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (norm_ends (fun x => norm_avg (h x))) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_avg (fun x => norm_ends (h x))) (norm_nonneg _))) ?_
  rw [← add_mul,cost,mul_assoc,mul_left_comm (6:ℝ)]
  exact mul_le_mul_of_nonneg_right u.one_norm (by positivity)
end Box

end StrictPolya.Residual
end
end

/-! ## Three uniform layers and three vertical derivatives -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set
namespace Box


def tripleAt (P : V → Prop) (z : V) := squareAt (squareAt (squareAt P)) z

def axis (u : Direction) (s : ℝ) := s • u.vector

variable (u : Direction) {F : V → ℂ} {s : ℝ} {z : V}

lemma vertical (h : ContDiffAt ℂ 1 F (axis u s)) :
    HasDerivAt (fun t => F (axis u t)) (dval u.vector F (axis u s)) s := by
  have ha : HasDerivAt (axis u) u.vector s := by
    unfold axis
    simpa only [one_smul] using (hasDerivAt_id' s).smul_const u.vector
  exact (((h.differentiableAt (by simp)).hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt s ha

def tower₀ (F : V → ℂ) (t : ℝ) := mean (mean (mean F)) (axis u t)
def tower₁ (F : V → ℂ) (t : ℝ) := edge u (mean (mean F)) (axis u t)
def tower₂ (F : V → ℂ) (t : ℝ) := edge u (edge u (mean F)) (axis u t)
def tower₃ (F : V → ℂ) (t : ℝ) := edge u (edge u (edge u F)) (axis u t)

lemma square_smooth_mean (h : squareAt (squareAt (ContDiffAt ℂ 1 F)) z) :
    squareAt (ContDiffAt ℂ 1 (mean F)) z := fun x y => smooth_mean (h x y)

lemma square_smooth_edge (h : squareAt (squareAt (ContDiffAt ℂ 1 F)) z) :
    squareAt (ContDiffAt ℂ 1 (edge u F)) z := fun x y => smooth_edge u (h x y)

lemma double_smooth_mean (h : tripleAt (ContDiffAt ℂ 1 F) z) :
    squareAt (squareAt (ContDiffAt ℂ 1 (mean F))) z := fun x y => square_smooth_mean (h x y)

lemma tower₀_deriv (h : tripleAt (ContDiffAt ℂ 1 F) (axis u s)) :
    HasDerivAt (tower₀ u F) (tower₁ u F s) s := by
  have h₁ := square_smooth_mean (double_smooth_mean h)
  rw [tower₁,← dval_mean u h₁]
  exact vertical u (smooth_mean h₁)

lemma tower₁_deriv (h : tripleAt (ContDiffAt ℂ 1 F) (axis u s)) :
    HasDerivAt (tower₁ u F) (tower₂ u F s) s := by
  have h₁ := square_smooth_mean (double_smooth_mean h)
  have hd := vertical u (smooth_edge u h₁)
  rw [dval_edge u _ h₁,edge_congr u (G := edge u (mean F))
    (fun x y => dval_mean u (double_smooth_mean h x y))] at hd
  exact hd

lemma tower₂_deriv (h : tripleAt (ContDiffAt ℂ 1 F) (axis u s)) :
    HasDerivAt (tower₂ u F) (tower₃ u F s) s := by
  have h₁ := square_smooth_edge u (double_smooth_mean h)
  have hd := vertical u (smooth_edge u h₁)
  have he : squareAt (fun w => dval u.vector (edge u (mean F)) w = edge u (edge u F) w)
      (axis u s) := by
    intro x y
    rw [dval_edge u _ (double_smooth_mean h x y)]
    exact edge_congr u (fun a b => dval_mean u (h x y a b))
  rw [dval_edge u _ h₁,edge_congr u he] at hd
  exact hd

lemma tower₃_cont (h : tripleAt (ContDiffAt ℂ 1 F) (axis u s)) :
    ContinuousAt (tower₃ u F) s := by
  have h₁ := smooth_edge u (square_smooth_edge u
    (show squareAt (squareAt (ContDiffAt ℂ 1 (edge u F))) (axis u s)
      from fun x y => square_smooth_edge u (h x y)))
  exact h₁.continuousAt.comp_of_eq (show ContinuousAt (axis u) s by unfold axis; fun_prop) rfl

lemma tower_bounds {C : ℝ} (h : tripleAt (fun w => ‖F w‖ ≤ C) (axis u s)) :
    ‖tower₀ u F s‖ ≤ C ∧ ‖tower₁ u F s‖ ≤ cost*C ∧
      ‖tower₂ u F s‖ ≤ cost^2*C ∧ ‖tower₃ u F s‖ ≤ cost^3*C := by
  rw [sq,show cost^3 = cost*(cost*cost) by ring, mul_assoc cost cost C,
    mul_assoc cost (cost*cost),mul_assoc cost cost C]
  exact ⟨norm_mean (fun x y => norm_mean (fun a b => norm_mean (h x y a b))),
    norm_edge u (fun x y => norm_mean (fun a b => norm_mean (h x y a b))),
    norm_edge u (fun x y => norm_edge u (fun a b => norm_mean (h x y a b))),
    norm_edge u (fun x y => norm_edge u (fun a b => norm_edge u (h x y a b)))⟩
end Box

end StrictPolya.Residual
end
end

/-! ## Averaging with a second-order boundary singularity -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set
namespace Box


def gain : ℝ := 16 + 24 * Real.sqrt 2 + 36 + 54 * Real.sqrt 2
lemma gain_pos : 0 < gain := by unfold gain; positivity

variable (u : Direction) {F : V → ℂ} {M s : ℝ}

def corrected (F : V → ℂ) (s : ℝ) :=
  tower₀ u F s - s • tower₁ u F s + (s^2/2) • tower₂ u F s

lemma corrected_deriv (h : tripleAt (ContDiffAt ℂ 1 F) (axis u s)) :
    HasDerivAt (corrected u F) ((s^2/2) • tower₃ u F s) s := by
  have h₁ := (hasDerivAt_id' s).smul (tower₁_deriv u h)
  have h₂ := (((hasDerivAt_id' s).pow 2).div_const 2).smul (tower₂_deriv u h)
  have hd := ((tower₀_deriv u h).sub h₁).add h₂
  convert hd using 1 <;> try rfl
  simp only [Pi.pow_apply,Complex.real_smul]
  push_cast
  ring

lemma remainder_bound (hm : 0 ≤ M) (hs : 0 ≤ s)
    (h : 0 < s → ‖tower₃ u F s‖ ≤ cost^3*(M/s^2)) :
    ‖(s^2/2) • tower₃ u F s‖ ≤ cost^3*M/2 := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  rcases hs.eq_or_lt with h₀|h₀
  · have := cost_nonneg
    rw [← h₀]
    simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,zero_mul] using
      div_nonneg (mul_nonneg (pow_nonneg cost_nonneg 3) hm) (by norm_num : (0:ℝ) ≤ 2)
  refine le_trans (mul_le_mul_of_nonneg_left (h h₀) (by positivity)) (le_of_eq ?_)
  field_simp

lemma corrected_bound (h : tripleAt (fun w => ‖F w‖ ≤ M/((1/4:ℝ)^2)) (axis u (1/4))) :
    ‖corrected u F (1/4)‖ ≤ (16 + 4*cost + cost^2/2)*M := by
  obtain ⟨h₀,h₁,h₂,_⟩ := tower_bounds u h
  unfold corrected
  refine le_trans (norm_add_le _ _) ?_
  refine le_trans (add_le_add_left (norm_sub_le _ _) _) ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonneg (by norm_num)]
  norm_num [div_eq_mul_inv] at h₀ h₁ h₂ ⊢
  linarith only [h₀,h₁,h₂]

lemma factor_eq : 16 + 4*cost + cost^2/2 + cost^3/8 = gain := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [gain,cost, mul_pow,mul_pow,pow_succ (Real.sqrt 2) 2,h]
  ring

lemma taylor (hm : 0 ≤ M)
    (h : ∀ s ∈ Icc (0:ℝ) (1/4), tripleAt (ContDiffAt ℂ 1 F) (axis u s))
    (hb : ∀ s ∈ Ioc (0:ℝ) (1/4), tripleAt (fun w => ‖F w‖ ≤ M/s^2) (axis u s)) :
    ‖mean (mean (mean F)) 0‖ ≤ gain*M := by
  have hd := norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun s => (s^2/2) • tower₃ u F s)
    (fun s hs => (corrected_deriv u (h s hs)).hasDerivWithinAt)
    (fun s hs => remainder_bound u hm hs.1
      (fun h₀ => (tower_bounds u (hb s ⟨h₀,hs.2.le⟩)).2.2.2))
    (1/4) (by norm_num)
  have ht := corrected_bound u (hb (1/4) (by norm_num))
  have he : corrected u F 0 = mean (mean (mean F)) 0 := by
    simp [corrected,tower₀,axis]
  rw [← he,← factor_eq]
  linarith only [hd,ht,norm_sub_norm_le (corrected u F (1/4)) (corrected u F 0),
    norm_sub_norm_le (corrected u F 0) (corrected u F (1/4)),
    norm_sub_rev (corrected u F 0) (corrected u F (1/4))]
end Box

end StrictPolya.Residual
end
end

/-! ## Three independent layers for two centered means -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set
namespace Box


abbrev Triple := Fin 3 → unitInterval
abbrev Draw := Triple × Triple
abbrev Layer := unitInterval × unitInterval
abbrev Cube := Layer × Layer × Layer

def separate : Draw ≃ᵐ Cube :=
  (MeasurableEquiv.arrowProdEquivProdArrow unitInterval unitInterval (Fin 3)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Layer) 0).trans
      ((MeasurableEquiv.refl Layer).prodCongr (MeasurableEquiv.piFinTwo (fun _ => Layer))))

lemma separate_preserving : MeasurePreserving separate volume volume :=
  ((MeasurePreserving.id (volume : Measure Layer)).prod
    (volume_preserving_piFinTwo (fun _ => Layer))).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Layer) 0).comp
        (volume_measurePreserving_arrowProdEquivProdArrow unitInterval unitInterval (Fin 3)).symm)

lemma separate_apply (p : Draw) :
    separate p = ((p.1 0,p.2 0),(p.1 1,p.2 1),(p.1 2,p.2 2)) := rfl

def center (x : Triple) : ℝ := (∑ i, (x i).val)/3 - 1/2
def centered (p : Draw) : V := (center p.1,center p.2)

def layer (p : Layer) (w : V) := w + move e p.1 + move f p.2
def cubePoint (p : Cube) := layer p.2.2 (layer p.2.1 (layer p.1 0))

lemma continuous_layer : Continuous (Function.uncurry layer) :=
  (continuous_snd.add ((continuous_move e).comp (continuous_fst.fst))).add
    ((continuous_move f).comp continuous_fst.snd)

lemma continuous_cubePoint : Continuous cubePoint := by
  unfold cubePoint layer
  have := continuous_move e
  have := continuous_move f
  fun_prop

lemma center_bound (x : Triple) : |center x| ≤ 1/2 := by
  rw [center, Fin.sum_univ_three]
  exact abs_le.mpr (by constructor <;> linarith [(x 0).property.1,(x 0).property.2,
    (x 1).property.1,(x 1).property.2,(x 2).property.1,(x 2).property.2])

lemma continuous_center : Continuous center := by unfold center; fun_prop
lemma continuous_centered : Continuous centered :=
  ((Complex.continuous_ofReal.comp continuous_center).comp continuous_fst).prodMk
    ((Complex.continuous_ofReal.comp continuous_center).comp continuous_snd)

lemma centered_eq (p : Draw) : centered p = cubePoint (separate p) := by
  rw [separate_apply]
  ext <;> simp only [centered,center,Fin.sum_univ_three,cubePoint,layer,e,f,move,shift,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_zero,Prod.snd_zero,
    Complex.real_smul] <;> push_cast <;> ring

lemma int_cube {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [MeasureSpace A] [MeasureSpace B]
    [IsFiniteMeasure (volume : Measure A)] [IsFiniteMeasure (volume : Measure B)]
    [SecondCountableTopology A] [SecondCountableTopology B]
    [OpensMeasurableSpace A] [OpensMeasurableSpace B] {g : A × B → ℂ} (hg : Continuous g) :
    ∫ p, g p = ∫ x, ∫ y, g (x,y) := by
  rw [Measure.volume_eq_prod]
  exact integral_prod _ (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
end Box


namespace Box
variable {F : V → ℂ} {z : V}

lemma int_layer (h : squareAt (ContDiffAt ℂ 1 F) z) :
    ∫ p, F (layer p z) = mean F z := by
  have hc : Continuous (fun p => layer p z) :=
    (continuous_const.add ((continuous_move e).comp continuous_fst)).add
      ((continuous_move f).comp continuous_snd)
  have hf : Continuous (fun p => F (layer p z)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (h p.1 p.2).continuousAt.comp_of_eq (hc.continuousAt (x := p)) rfl
  exact int_cube hf

lemma continuous_integrand (h : tripleAt (ContDiffAt ℂ 1 F) 0) :
    Continuous (fun p => F (cubePoint p)) :=
  continuous_iff_continuousAt.mpr fun p =>
    (h p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2).continuousAt.comp_of_eq
      (continuous_cubePoint.continuousAt (x := p)) rfl

lemma int_cubePoint (h : tripleAt (ContDiffAt ℂ 1 F) 0) :
    ∫ p, F (cubePoint p) = mean (mean (mean F)) 0 := by
  have hc := continuous_integrand h
  rw [int_cube hc, ← int_layer (square_smooth_mean (double_smooth_mean h))]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have hc' : Continuous (fun p => F (cubePoint (a,p))) :=
    hc.comp (continuous_const.prodMk continuous_id)
  change ∫ p, F (cubePoint (a,p)) = mean (mean F) (layer a 0)
  rw [int_cube hc', ← int_layer (z := layer a 0) (square_smooth_mean (h a.1 a.2))]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  change ∫ p, F (layer p (layer b (layer a 0))) = mean F (layer b (layer a 0))
  exact int_layer (z := layer b (layer a 0)) (F := F) (h a.1 a.2 b.1 b.2)

lemma int_centered (h : tripleAt (ContDiffAt ℂ 1 F) 0) :
    ∫ p, F (centered p) = mean (mean (mean F)) 0 := by
  simp_rw [centered_eq]
  exact (separate_preserving.integral_comp' (fun p => F (cubePoint p))).trans
    (int_cubePoint h)

lemma integrable_centered (h : tripleAt (ContDiffAt ℂ 1 F) 0) :
    Integrable (fun p => F (centered p)) := by
  simp_rw [centered_eq]
  exact separate_preserving.integrable_comp_of_integrable
    ((continuous_integrand h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
end Box

end StrictPolya.Residual
end
end

/-! ## Integration along a common imaginary direction -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Set
namespace Box


def point (u : Direction) (s : ℝ) (p : Draw) := axis u s + centered p

lemma point_zero (u : Direction) (p : Draw) : point u 0 p = centered p := by
  simp [point,axis]

lemma point_fst (u : Direction) (s : ℝ) (p : Draw) :
    (point u s p).1 = (center p.1 : ℂ) + Complex.I * (↑s * u.x) := by
  simp only [point,axis,centered,Direction.vector,Direction.α,Direction.β,e,f,
    Prod.fst_add,Prod.smul_fst,Complex.real_smul,smul_eq_mul]
  ring

lemma point_snd (u : Direction) (s : ℝ) (p : Draw) :
    (point u s p).2 = (center p.2 : ℂ) + Complex.I * (↑s * u.y) := by
  simp only [point,axis,centered,Direction.vector,Direction.α,Direction.β,e,f,
    Prod.snd_add,Prod.smul_snd,Complex.real_smul,smul_eq_mul]
  ring

lemma triple_of_forall {P : V → Prop} {w : V} (h : ∀ p, P (w+centered p)) :
    tripleAt P w := by
  intro a b c d e' f'
  let p := separate.symm ((a,b),(c,d),(e',f'))
  specialize h p
  unfold p at h
  rw [centered_eq,MeasurableEquiv.apply_symm_apply] at h
  simpa only [cubePoint,layer,zero_add,add_assoc] using h

structure Tube (u : Direction) (F : V → ℂ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  smooth : ∀ s ∈ Icc (0:ℝ) (1/4), ∀ p, ContDiffAt ℂ 1 F (point u s p)
  bound : ∀ s ∈ Ioc (0:ℝ) (1/4), ∀ p, ‖F (point u s p)‖ ≤ M/s^2

namespace Tube
variable {u : Direction} {F : V → ℂ} {M : ℝ} (h : Tube u F M)
include h

lemma at_zero : tripleAt (ContDiffAt ℂ 1 F) 0 := by
  apply triple_of_forall
  intro p
  simpa only [point_zero,zero_add] using h.smooth 0 (by norm_num) p

lemma integrable : Integrable (fun p => F (centered p)) :=
  integrable_centered h.at_zero

theorem average : ‖∫ p, F (centered p)‖ ≤ gain*M := by
  rw [int_centered h.at_zero]
  exact taylor u h.nonneg (fun s hs => triple_of_forall (h.smooth s hs))
    (fun s hs => triple_of_forall (h.bound s hs))

end Tube
end Box

end StrictPolya.Residual
end
end

/-! ## Trace products of two Hilbert–Schmidt operators -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
open Rows

omit [CompleteSpace G] in
lemma energy_sum {T : H →L[ℂ] G} (hT : FiniteEnergy T) :
    ∑' i, ‖T (referenceBasis H i)‖^2 = energy T := by
  unfold energy hilbertSchmidtEnergy
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
    (hs_summable_columns T (referenceBasis H) hT),
    ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))]

lemma product_expansion {A B : H →L[ℂ] G} (ha : FiniteEnergy A) (hb : FiniteEnergy B) :
    Expansion (A.comp (adjoint B)) (B ∘ referenceBasis H) (A ∘ referenceBasis H) := by
  constructor
  · refine .of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
      ((hs_summable_columns A (referenceBasis H) ha).add
        (hs_summable_columns B (referenceBasis H) hb))
    simp only [Function.comp_apply]
    nlinarith [sq_nonneg (‖A (referenceBasis H i)‖ - ‖B (referenceBasis H i)‖)]
  intro x y
  rw [comp_apply, ← adjoint_inner_left]
  have h := (referenceBasis H).hasSum_inner_mul_inner (adjoint A y) (adjoint B x)
  simpa only [Function.comp_apply,mul_comm,adjoint_inner_right,adjoint_inner_left] using h

lemma product_trace_norm {A B : H →L[ℂ] G} (ha : FiniteEnergy A) (hb : FiniteEnergy B)
    {m : ℝ} (hm : 0 < m) (hle : energy A ≤ m^2 * energy B) :
    ‖tr (A.comp (adjoint B))‖ ≤ m * energy B := by
  let X := A ∘ referenceBasis H
  let Y := B ∘ referenceBasis H
  have h : Summable (fun i => ‖Y i‖*‖X i‖) := (product_expansion ha hb).summable
  rw [(product_expansion ha hb).trace_eq]
  refine le_trans (norm_tsum_le_tsum_norm
    ((h.of_norm_bounded (fun i => norm_inner_le_norm (Y i) (X i))).norm)) ?_
  refine le_trans (Summable.tsum_le_tsum (fun i => norm_inner_le_norm (Y i) (X i))
    ((h.of_norm_bounded (fun i => norm_inner_le_norm (Y i) (X i))).norm) h) ?_
  have hx : Summable (fun i => ‖X i‖^2) := hs_summable_columns _ _ ha
  have hy : Summable (fun i => ‖Y i‖^2) := hs_summable_columns _ _ hb
  apply le_of_mul_le_mul_left _ (show 0 < 2*m by positivity)
  rw [← tsum_mul_left]
  refine le_trans
    (Summable.tsum_le_tsum (g := fun i => ‖X i‖^2 + m^2*‖Y i‖^2)
      (fun i => ?_) (h.mul_left _) (hx.add (hy.mul_left _))) ?_
  · linarith only [sq_nonneg (‖X i‖ - m*‖Y i‖)]
  rw [hx.tsum_add (hy.mul_left _),tsum_mul_left,show ∑' i, ‖X i‖^2 = _ from energy_sum ha,
    show ∑' i, ‖Y i‖^2 = _ from energy_sum hb]
  linarith only [hle]

lemma energy_left {E : H →L[ℂ] H} (he : FiniteEnergy E) (A : H →L[ℂ] H) :
    energy (A*E) ≤ ‖A‖^2*energy E := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt he))
    (hilbertSchmidtEnergy_comp_left A E (referenceBasis H))
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] at h

lemma energy_right {E : H →L[ℂ] H} (he : FiniteEnergy E) (A : H →L[ℂ] H) :
    energy (E*A) ≤ energy E * ‖A‖^2 := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ne_of_lt he) ENNReal.ofReal_ne_top)
    (hilbertSchmidtEnergy_comp_right E A (referenceBasis H) (referenceBasis H))
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] at h


def pairTrace (E A B : H →L[ℂ] H) := tr (A*E*B*star E)

lemma pairTrace_nuclear {E : H →L[ℂ] H} (he : FiniteEnergy E) (A B : H →L[ℂ] H) :
    Nuclear (A*E*B*star E) :=
  (product_expansion ((he.comp_left A).comp_right B) he).nuclear

lemma norm_pairTrace {E : H →L[ℂ] H} (he : FiniteEnergy E) (A B : H →L[ℂ] H) :
    ‖pairTrace E A B‖ ≤ energy E * ‖A‖ * ‖B‖ := by
  rcases eq_or_ne A 0 with h | h
  · simp [h,pairTrace]
  rcases eq_or_ne B 0 with h' | h'
  · simp [h',pairTrace]
  have hm := mul_pos (norm_pos_iff.mpr h) (norm_pos_iff.mpr h')
  rw [mul_assoc, mul_comm (energy E)]
  refine product_trace_norm ((he.comp_left A).comp_right B) he hm ?_
  refine (energy_right (E := A*E) (he.comp_left A) B).trans ?_
  rw [mul_pow,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (energy_left he A) (sq_nonneg _)

end StrictPolya.Residual
end
end

/-! ## Bilinear trace form and resolvent signs -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Rows

def bilinearTrace {E : H →L[ℂ] H} (he : FiniteEnergy E) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ (pairTrace E)
    (by
      intro A B C
      rw [pairTrace,add_mul,add_mul,add_mul,tr_add (pairTrace_nuclear he _ _)
        (pairTrace_nuclear he _ _)]
      rfl)
    (by
      intro c A B
      rw [pairTrace,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,tr_smul]
      rfl)
    (by
      intro A B C
      rw [pairTrace,mul_add,add_mul,tr_add (pairTrace_nuclear he _ _) (pairTrace_nuclear he _ _)]
      rfl)
    (by
      intro c A B
      rw [pairTrace,mul_smul_comm,smul_mul_assoc,tr_smul]
      rfl)) (energy E) (norm_pairTrace he)

lemma bilinearTrace_apply {E : H →L[ℂ] H} (he : FiniteEnergy E) (A B : H →L[ℂ] H) :
    bilinearTrace he A B = pairTrace E A B := rfl

lemma joint_trace (R S : Response H) {E : H →L[ℂ] H} (he : FiniteEnergy E) :
    (joint R S E : ℂ) = pairTrace E R.G S.G := by
  have h : FiniteEnergy (star R.factor * E * S.factor) :=
    (he.comp_left _).comp_right _
  have h' : Nuclear (E*S.G*star E*R.factor) :=
    ((product_expansion (he.comp_right S.G) he).nuclear).mul_right _
  rw [joint,energy,← h.gram_trace,← ContinuousLinearMap.mul_def, ← star_eq_adjoint,
    star_mul,star_mul,star_star]
  unfold pairTrace
  simp only [mul_assoc]
  rw [show S.G = S.factor * star S.factor from rfl]
  have heq := tr_mul_comm h' (star R.factor)
  simp only [Response.G,mul_assoc] at heq
  rw [heq]
  have h'' : Nuclear (E*S.G*star E) := (product_expansion (he.comp_right S.G) he).nuclear
  have hcycle := tr_mul_comm h'' R.G
  simp only [Response.G,mul_assoc] at hcycle ⊢
  exact hcycle.symm

lemma joint_expand (R S : Response H) {E : H →L[ℂ] H} (he : FiniteEnergy E) :
    (joint R S E : ℂ) = (1/4:ℂ) *
      (pairTrace E R.value (star S.value) + pairTrace E (star R.value) S.value -
        pairTrace E R.value S.value - pairTrace E (star R.value) (star S.value)) := by
  rw [joint_trace _ _ he, ← bilinearTrace_apply he, R.G_eq_diff, S.G_eq_diff]
  simp only [map_smul,map_sub,smul_apply,sub_apply]
  simp only [bilinearTrace_apply,smul_eq_mul]
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

end StrictPolya.Residual
end
end

/-! ## Two-sided weighted resolvent trace estimate -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Rows Average

lemma pairTrace_conjugate {E : H →L[ℂ] H} (he : FiniteEnergy E)
    {P Q : H →L[ℂ] H} (hp : IsSelfAdjoint P) (hq : IsSelfAdjoint Q)
    (A B : H →L[ℂ] H) :
    pairTrace E (P*A*P) (Q*B*Q) = pairTrace (P*E*Q) A B := by
  have hl : FiniteEnergy (A*P*E*(Q*B*Q)) := (he.comp_left _).comp_right _
  have ht := tr_mul_comm (product_expansion hl he).nuclear P
  rw [← ContinuousLinearMap.mul_def,← star_eq_adjoint] at ht
  simp only [pairTrace,star_mul,hp.star_eq,hq.star_eq,mul_assoc] at ht ⊢
  exact ht

lemma pairTrace_weighted {E : H →L[ℂ] H} (he : FiniteEnergy E)
    {P Q X Y : H →L[ℂ] H} (hp : IsSelfAdjoint P) (hq : IsSelfAdjoint Q)
    (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y) (hpx : P*X = 1) (hqy : Q*Y = 1)
    {A B : H →L[ℂ] H} {k : ℝ} (ha : ‖X*A*X‖ ≤ k) (hb : ‖Y*B*Y‖ ≤ k) :
    ‖pairTrace E A B‖ ≤ energy (P*E*Q) * k^2 := by
  have hxp : X*P = 1 := by
    simpa only [star_mul,hp.star_eq,hx.star_eq,star_one]
      using congrArg star hpx
  have hyq : Y*Q = 1 := by
    simpa only [star_mul,hq.star_eq,hy.star_eq,star_one]
      using congrArg star hqy
  have h₁ : P*(X*A*X)*P = A := by rw [← mul_assoc,← mul_assoc,hpx,one_mul,mul_assoc,hxp,mul_one]
  have h₂ : Q*(Y*B*Y)*Q = B := by rw [← mul_assoc,← mul_assoc,hqy,one_mul,mul_assoc,hyq,mul_one]
  rw [← h₁, ← h₂, pairTrace_conjugate he hp hq]
  refine le_trans (norm_pairTrace ((he.comp_left P).comp_right Q) _ _) ?_
  rw [mul_assoc,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (norm_nonneg _)
    ((norm_nonneg _).trans ha)) (energy_nonneg _)

lemma rowR_weighted {U D : H →L[ℂ] H} {z : ℂ} (hc : IsCompactOperator D) (hs : Dissipative D)
    (hz : z ≠ 0) (hu : UpperForm z U) {k : ℝ} (hk : 0 < k)
    {X : H →L[ℂ] H} (hx : IsSelfAdjoint X)
    (h : ∀ v, k * ‖X (U v)‖^2 ≤ (⟪U v,z • v⟫_ℂ).im) :
    ‖X * rowR z D U * X‖ ≤ k⁻¹ := by
  let L := Real.sqrt k • X
  have hl : IsSelfAdjoint L := (IsSelfAdjoint.all _).smul hx
  have hb : ∀ v, ‖L (U v)‖^2 ≤ (⟪U v,z • v⟫_ℂ).im := by
    intro v
    rw [show L = _ from rfl,smul_apply,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,Real.sq_sqrt hk.le]
    exact h v
  have ht := rowR_contraction (row_mem hc hs hz hu) hs L hb
  rw [hl.adjoint_eq] at ht
  dsimp [L] at ht
  rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
    Real.mul_self_sqrt hk.le,norm_smul,Real.norm_of_nonneg hk.le,mul_comm] at ht
  rwa [← one_div, le_div_iff₀ hk]

end StrictPolya.Residual
end
end

/-! ## Signed holomorphic resolvents -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Rows Average

def sign (s : Bool) : ℝ := if s then -1 else 1
def signed (s : Bool) (A : H →L[ℂ] H) := if s then star A else A
def scalarSign (s : Bool) : ℂ := ↑(sign s)

lemma sign_abs (s : Bool) : |sign s| = 1 := by cases s <;> norm_num [sign]
lemma sign_sq (s : Bool) : sign s^2 = 1 := by cases s <;> norm_num [sign]
lemma scalarSign_norm (s : Bool) : ‖scalarSign s‖ = 1 := by
  rw [scalarSign, Complex.norm_real,Real.norm_eq_abs,sign_abs]

namespace Response
variable (R : Response H) (s : Bool)

def zSign := scalarSign s + Complex.I * R.r
def DSign := (sign s) • R.S - Complex.I • R.K
def signedR (U : H →L[ℂ] H) := scalarSign s • rowR (R.zSign s) (R.DSign s) U

lemma zSign_pos : 0 < (R.zSign s).im := by simpa [zSign,scalarSign] using R.hr
lemma zSign_ne : R.zSign s ≠ 0 := by
  intro h
  have := R.zSign_pos s
  simp [h] at this

lemma DSign_diss : Dissipative (R.DSign s) :=
  dissipative_shift ((IsSelfAdjoint.all _).smul R.sS) R.pK

lemma DSign_compact : IsCompactOperator (R.DSign s) :=
  (R.hS.smul _).sub (R.hK.smul _)

lemma signed_mem {U : H →L[ℂ] H} (hu : UpperForm (R.zSign s) U) :
    R.zSign s ∈ resolventSet ℂ (R.DSign s * U) :=
  row_mem (R.DSign_compact s) (R.DSign_diss s) (R.zSign_ne s) hu

lemma signed_negative :
    R.signedR true (R.T*R.T) = star R.value := by
  have h : R.zSign true ∈ resolventSet ℂ (R.T * R.DSign true * R.T) := by
    have h₁ : IsCompactOperator (R.T * R.DSign true * R.T) :=
      ((R.DSign_compact _).comp_clm R.T).clm_comp R.T
    have h₂ := dissipative_sandwich (R.DSign_diss true) R.sT
    simpa only [mul_one] using row_mem h₁ h₂ (R.zSign_ne true)
      (upper_sq (IsSelfAdjoint.one _) (R.zSign_pos true))
  have hd : R.zSign true • (1 : H →L[ℂ] H) - R.T * R.DSign true * R.T =
      -(R.A - Complex.I • R.V) := by
    simp only [zSign,scalarSign,sign,ite_true,Complex.ofReal_neg,Complex.ofReal_one,
      add_smul,neg_smul,one_smul,mul_smul,Complex.coe_smul,DSign,
      mul_sub,mul_smul_comm,sub_mul,smul_mul_assoc,mul_neg,neg_mul,A,V,smul_add]
    abel
  have hi := operator_resolvent_left_inverse _ h
  rw [hd,mul_neg,neg_eq_iff_eq_neg] at hi
  have he : resolvent (R.T * R.DSign true * R.T) (R.zSign true) = -star R.inverse := by
    calc
      _ = (resolvent (R.T * R.DSign true * R.T) (R.zSign true) * (R.A - Complex.I • R.V)) * star R.inverse := by
        rw [mul_assoc _ (R.A - Complex.I • R.V),R.adjoint_inverse_right,mul_one]
      _ = _ := by rw [hi,neg_mul,one_mul]
  rw [signedR,rowR_sandwich h (R.signed_mem true (upper_sq R.sT (R.zSign_pos true))),
    he,R.value_eq,star_mul,star_mul,R.sT.star_eq]
  simp only [scalarSign,sign,ite_true,Complex.ofReal_neg,Complex.ofReal_one,
    neg_smul,one_smul,mul_neg,neg_mul,neg_neg,mul_assoc]

lemma signed_real : R.signedR s (R.T*R.T) = signed s R.value := by
  cases s
  · simp [signedR,zSign,DSign,scalarSign,sign,signed,Z,spectralPoint,value,D]
  · exact R.signed_negative

lemma signed_weighted {U : H →L[ℂ] H} (hu : UpperForm (R.zSign s) U)
    {k : ℝ} (hk : 0 < k) {X : H →L[ℂ] H} (hx : IsSelfAdjoint X)
    (h : ∀ v, k * ‖X (U v)‖^2 ≤ (⟪U v,R.zSign s • v⟫_ℂ).im) :
    ‖X * R.signedR s U * X‖ ≤ k⁻¹ := by
  rw [signedR,mul_smul_comm,smul_mul_assoc,norm_smul,scalarSign_norm,one_mul]
  exact rowR_weighted (R.DSign_compact s) (R.DSign_diss s) (R.zSign_ne s) hu hk hx h
end Response

end StrictPolya.Residual
end
end

/-! ## Reciprocal phase control for both signs -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000


open Set
variable {k σ : ℝ} {z w : ℂ} {a : Bool}

/-- A signed small phase with a determinant-based lower bound. -/
structure Phase (a : Bool) (k : ℝ) (w : ℂ) : Prop where
  nonneg : 0 ≤ k
  phase : 0.84*k ≤ sign a * (-w.im)
  small : |w.im| ≤ 0.02

lemma cos_small {x : ℝ} (h : |x| ≤ 0.04) : 0 < cos x := by
  have ht : x^2 ≤ (0.04:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  linarith only [Real.one_sub_sq_div_two_le_cos (x := x),ht]

lemma sin_small {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 0.04) : 0.999*x ≤ sin x := by
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 2) hx
  linarith only [Real.sin_ge_sub_cube hx,ht,hx]

lemma sin_sign (a : Bool) (x : ℝ) : sin (sign a * x) = sign a * sin x := by
  cases a <;> simp [sign]

namespace Phase
variable (h : Phase a k w)
include h

lemma term_abs (hσ : σ ∈ Icc (0.35:ℝ) 2) : |σ*(-w.im)| ≤ 0.04 := by
  rw [abs_mul,abs_neg,abs_of_nonneg (by linarith only [hσ.1] : 0 ≤ σ)]
  linarith only [mul_le_mul hσ.2 h.small (abs_nonneg _) (by norm_num)]

lemma term_lower (hσ : σ ∈ Icc (0.35:ℝ) 2) (hr : z.re = sign a) (hi : 0 < z.im) :
    (0.29*k) * exp (-σ*w.re) < (z * continuedTerm σ w).im := by
  have h₁ : 0.294*k ≤ sign a*(σ*(-w.im)) := by
    rw [mul_left_comm]
    have hk := h.nonneg
    have hm := mul_le_mul hσ.1 h.phase (by positivity : 0 ≤ 0.84*k)
      (by linarith only [hσ.1] : 0 ≤ σ)
    linarith only [hm]
  have h₂ : sign a*(σ*(-w.im)) ≤ 0.04 :=
    (le_abs_self _).trans (by rw [abs_mul,sign_abs,one_mul]; exact h.term_abs hσ)
  have hk := h.nonneg
  have h₃ := sin_small (le_trans (by positivity : 0 ≤ 0.294*k) h₁) h₂
  rw [sin_sign] at h₃
  rw [continuedTerm_mul_im,hr,mul_comm (0.29*k)]
  exact mul_lt_mul_of_pos_left (by
    linarith only [h₁,h₃,hk,mul_pos hi (cos_small (h.term_abs hσ))]) (exp_pos _)

lemma mixture_lower (hr : z.re = sign a) (hi : 0 < z.im) :
    (0.29*k) / levelProfile w.re < (z * complexMixture w).im := by
  rw [complexMixture_mul_im,levelProfile,div_inv_eq_mul]
  linarith only [h.term_lower (σ := 0.35) (by norm_num) hr hi,
    h.term_lower (σ := 2) (by norm_num) hr hi]

lemma regular : complexMixture w ≠ 0 := by
  have hr : (scalarSign a + Complex.I).re = sign a := by simp [scalarSign]
  have hi : 0 < (scalarSign a + Complex.I).im := by simp [scalarSign]
  have hm := h.mixture_lower hr hi
  intro hh
  rw [hh,mul_zero,Complex.zero_im] at hm
  have hk := h.nonneg
  exact (not_lt.mpr (div_nonneg (by positivity) (levelProfile_pos _).le)) hm

lemma reciprocal {m M c : ℝ} (hm : m ∈ Ioc (0:ℝ) 1) (hM : 0 < M) (hc : levelProfile w.re ≤ c)
    (hr : z.re = sign a) (hi : 0 < z.im) :
    0.29*k * (M/c) < (z/continuedSymbol m M w).im := by
  rw [continuedSymbol_div_im, ← mul_div_assoc, mul_comm (0.29*k), mul_div_assoc]
  have hk := h.nonneg
  have hle : M ≤ M/m := le_div_iff₀ hm.1 |>.mpr (mul_le_of_le_one_right hM.le hm.2)
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left
    (h.mixture_lower hr hi) (div_pos hM hm.1))
  exact mul_le_mul hle (div_le_div_of_nonneg_left (by positivity)
    (levelProfile_pos w.re) hc) (div_nonneg (by positivity) ((levelProfile_pos _).le.trans hc))
      (div_pos hM hm.1).le

end Phase

lemma profile_perturb {x y : ℝ} (h : y ≤ x+0.012) :
    levelProfile y ≤ 1.03 * levelProfile x := by
  rw [← div_le_iff₀ (levelProfile_pos x)]
  refine (levelProfile_ratio_le_exp y x).trans ?_
  have hl := mul_le_mul_of_nonneg_left (show y-x ≤ 0.012 by linarith only [h]) (levelSlope_pos x).le
  refine (exp_le_exp.mpr (show levelSlope x * (y-x) ≤ 0.024 by
    linarith only [hl,(levelSlope_bounds x).2])).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

end StrictPolya.Residual
end
end

/-! ## A common real direction for the two assigned squares -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000


open Box
abbrev Planar := ℝ × ℝ

def radius (x : Planar) : ℝ := Real.sqrt (x.1^2 + x.2^2)
def determinant (x y : Planar) : ℝ := x.1*y.2 - x.2*y.1
def scalar (u : Direction) (x : Planar) : ℝ := u.x*x.1+u.y*x.2
def assigned (ℓ : ℝ) (x y : Planar) := ℓ * (radius x + radius y) < |determinant x y|

lemma radius_nonneg (x : Planar) : 0 ≤ radius x := Real.sqrt_nonneg _
lemma radius_sq (x : Planar) : radius x ^ 2 = x.1^2 + x.2^2 :=
  Real.sq_sqrt (by positivity)

lemma planar_inner_le (x y : Planar) : |x.1*y.1 + x.2*y.2| ≤ radius x * radius y := by
  apply le_of_sq_le_sq _ (mul_nonneg (radius_nonneg x) (radius_nonneg y))
  rw [sq_abs,mul_pow,radius_sq,radius_sq]
  linarith only [sq_nonneg (x.1*y.2 - x.2*y.1)]

lemma radius_sub (x y : Planar) : radius (x-y) ≤ radius x + radius y := by
  apply le_of_sq_le_sq _ (add_nonneg (radius_nonneg x) (radius_nonneg y))
  rw [radius_sq,add_sq,radius_sq,radius_sq,Prod.fst_sub,Prod.snd_sub]
  linarith only [(abs_le.mp (planar_inner_le x y)).1]

lemma radius_sign (a : Bool) (x : Planar) : radius (sign a • x) = radius x := by
  simp only [radius,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,sign_sq,one_mul]

lemma determinant_sign (a b : Bool) (x y : Planar) :
    |determinant (sign a • x) (sign b • y)| = |determinant x y| := by
  have he : determinant (sign a • x) (sign b • y) = sign a * sign b * determinant x y := by
    simp only [determinant,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
  rw [he,abs_mul,abs_mul,sign_abs,sign_abs,one_mul,one_mul]

lemma scalar_sign (u : Direction) (a : Bool) (x : Planar) :
    scalar u (sign a • x) = sign a*scalar u x := by
  simp only [scalar,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma scalar_orientation {x y : Planar} {ℓ : ℝ} (hl : 0 ≤ ℓ) (h : assigned ℓ x y) :
    ∃ u, ℓ < scalar u x ∧ ℓ < scalar u y := by
  let L := radius (x-y)
  have hd : 0 < |determinant x y| :=
    (mul_nonneg hl (add_nonneg (radius_nonneg x) (radius_nonneg y))).trans_lt h
  have hL : 0 < L := by
    have hh : 0 < (x.1-y.1)^2 + (x.2-y.2)^2 := by
      by_contra! he
      have he₁ : x.1 = y.1 := by nlinarith [sq_nonneg (x.2-y.2)]
      have he₂ : x.2 = y.2 := by nlinarith [sq_nonneg (x.1-y.1)]
      simp only [determinant,he₁,he₂,mul_comm,sub_self,abs_zero,lt_self_iff_false] at hd
    exact Real.sqrt_pos.mpr hh
  let c : ℝ := if determinant x y < 0 then -1 else 1
  have hc : c^2 = 1 := by unfold c; split <;> norm_num
  have he : c * determinant x y = |determinant x y| := by
    unfold c
    split
    · rw [neg_one_mul,abs_of_neg (by assumption)]
    · rw [one_mul,abs_of_nonneg (le_of_not_gt (by assumption))]
  let u : Direction := ⟨c*(y.2-x.2)/L,c*(x.1-y.1)/L,by
    rw [div_pow,div_pow,mul_pow,mul_pow,hc,one_mul,one_mul,← add_div,
      div_eq_iff (pow_ne_zero 2 hL.ne')]
    unfold L
    rw [radius_sq,Prod.fst_sub,Prod.snd_sub]
    ring⟩
  have hu : ℓ < (c * determinant x y)/L := by
    rw [he,lt_div_iff₀ hL]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (radius_sub x y) hl) h
  refine ⟨u,hu.trans_eq ?_,hu.trans_eq ?_⟩ <;> simp only [u,scalar,determinant] <;> ring

theorem common_direction {x y : Planar} {ℓ : ℝ} (hl : 0 ≤ ℓ)
    (h : assigned ℓ x y) (a b : Bool) :
    ∃ u, ℓ < sign a * scalar u x ∧ ℓ < sign b * scalar u y := by
  have hh : assigned ℓ (sign a • x) (sign b • y) := by
    rwa [assigned,determinant_sign,radius_sign,radius_sign]
  simpa only [scalar_sign] using scalar_orientation hl hh


lemma direction_abs (u : Direction) : |u.x| + |u.y| ≤ 1.415 := by
  have h₁ : |u.x|+|u.y| ≤ Real.sqrt 2 := by
    simpa only [Direction.α,Direction.β,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs] using u.one_norm
  exact h₁.trans ((Real.sqrt_le_iff).mpr (by norm_num))

lemma scalar_abs (u : Direction) {x : Planar} {c : ℝ}
    (h₁ : |x.1| ≤ c) (h₂ : |x.2| ≤ c) : |scalar u x| ≤ 1.415 * c := by
  unfold scalar
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (direction_abs u) ((abs_nonneg _).trans h₁)

lemma scalar_change (u : Direction) (a : Bool) {x y : Planar} {c : ℝ}
    (h₁ : |x.1-y.1| ≤ c) (h₂ : |x.2-y.2| ≤ c) :
    sign a*scalar u x - 1.415*c ≤ sign a*scalar u y := by
  have h : |sign a * scalar u (x-y)| ≤ 1.415*c := by
    rw [abs_mul,sign_abs,one_mul]
    exact scalar_abs u h₁ h₂
  rw [show scalar u (x-y) = scalar u x - scalar u y from
    by simp only [scalar,Prod.fst_sub,Prod.snd_sub]; ring] at h
  linarith only [(abs_le.mp h).2]

end StrictPolya.Residual
end
end

/-! ## Dyadic patch parameters and the perturbed determinant margin -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000


open Box

def dyadic (n : ℕ) := (1/2 : ℝ)^n
def mesh (n : ℕ) := 0.00045 * dyadic n
def ell (n : ℕ) := 0.002272 * dyadic n
def span (n : ℕ) := 0.0005 * dyadic n
def slope (n : ℕ) := 0.29 * ell n * span n
def side (n : ℕ) := 44500 * 2^n
def beta (n : ℕ) : ℝ := (side n : ℝ) / 2
def weight (k : ℕ) : ℝ := max (0.93^k) (1/1500)
def tau (n k : ℕ) : ℝ := (1/100000000) * weight k * (dyadic n)^2 * Real.sqrt (dyadic n)

lemma dyadic_pos (n : ℕ) : 0 < dyadic n := by unfold dyadic; positivity
lemma dyadic_le (n : ℕ) : dyadic n ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
lemma mesh_pos (n : ℕ) : 0 < mesh n := mul_pos (by norm_num) (dyadic_pos n)
lemma ell_pos (n : ℕ) : 0 < ell n := mul_pos (by norm_num) (dyadic_pos n)
lemma span_pos (n : ℕ) : 0 < span n := mul_pos (by norm_num) (dyadic_pos n)
lemma slope_pos (n : ℕ) : 0 < slope n :=
  mul_pos (mul_pos (by norm_num) (ell_pos _)) (span_pos _)
lemma span_le (n : ℕ) : span n ≤ 0.0005 := by unfold span; linarith only [dyadic_le n]
lemma side_pos (n : ℕ) : 0 < side n := by unfold side; positivity
lemma beta_pos (n : ℕ) : 0 < beta n := by unfold beta side; positivity
lemma weight_pos (k : ℕ) : 0 < weight k := by unfold weight; positivity
lemma tau_pos (n k : ℕ) : 0 < tau n k := by
  have := weight_pos k
  have := dyadic_pos n
  unfold tau
  positivity

def moved (n : ℕ) (x : Planar) (p : Draw) : Planar :=
  (x.1 + span n * center p.1,x.2 + span n * center p.2)

lemma move_bound (n : ℕ) (x : Triple) : |span n * center x| ≤ 0.00025 * dyadic n := by
  rw [abs_mul,abs_of_pos (span_pos _)]
  exact (mul_le_mul_of_nonneg_left (center_bound x) (span_pos _).le).trans_eq
    (by unfold span; ring)

lemma move_coarse (n : ℕ) (x : Triple) : |span n * center x| ≤ 0.00025 :=
  (move_bound n x).trans (by linarith only [dyadic_le n])

structure Margin (n : ℕ) (a : Bool) (u : Direction) (x : Planar) : Prop where
  x_bound : |x.1| ≤ 10.7
  y_bound : |x.2| ≤ 10.7
  lower : ell n - 1.415*(1.5*mesh n) ≤ sign a*scalar u x

namespace Margin
variable {n : ℕ} {a : Bool} {u : Direction} {x : Planar} (h : Margin n a u x)
include h

lemma shifted_abs (p : Draw) : |scalar u (moved n x p)| ≤ 16 := by
  refine (scalar_abs u (c := 11) ?_ ?_).trans (by norm_num)
  · exact (abs_add_le _ _).trans (by linarith only [h.x_bound,move_coarse n p.1])
  exact (abs_add_le _ _).trans (by linarith only [h.y_bound,move_coarse n p.2])

lemma shifted_lower (p : Draw) : 0.42 * ell n ≤ sign a * scalar u (moved n x p) := by
  have hi : ∀ v t, |v - (v + span n * center t)| ≤ 0.00025 * dyadic n := by
    intro v t
    rw [sub_add_cancel_left,abs_neg]
    exact move_bound _ _
  refine le_trans ?_ (scalar_change u a (x := x) (y := moved n x p) (hi _ p.1) (hi _ p.2))
  have h' := h.lower
  unfold ell mesh at *
  linarith only [h',dyadic_pos n]
end Margin

end StrictPolya.Residual
end
end
