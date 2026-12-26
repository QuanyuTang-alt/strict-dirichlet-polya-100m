/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Operators.CompactSpectrum
public import StrictPolya.Frames.Integration
public import StrictPolya.Residual.Kernel
public import StrictPolya.Residual.TotalCost
public import StrictPolya.Rows.FrameTranslation
import Mathlib.Tactic

/-! # Comparison of the damped and the translated kernels -/

/-! ## Explicit commutator majorants for the diagonal correction -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {ι : Type} {F G : Sample d → Ops d}

namespace Direct
variable (hd : 100000000 ≤ d) (a : Label)


def center (A : Ops d) : Ops d := pull A (χ hd a) + A

def J (A : Ops d) : Ops d := shape a • center hd a A

def K (A : Ops d) : Ops d := (shape a)⁻¹ • center hd a A

def item (A : Ops d) (a : Label) : Ops d :=
  labelMass a • (pull (J hd a A) (χ hd a) + K hd a A)

def total (A : Ops d) : Ops d := ∑' a, item hd A a

lemma center_pos (h : TracePos A) : TracePos (center hd a A) := (h.conjugate _).add h

lemma J_pos (h : TracePos A) : TracePos (J hd a A) :=
  (center_pos hd a h).scale (shape_pos _).le

lemma K_pos (h : TracePos A) : TracePos (K hd a A) :=
  (center_pos hd a h).scale (inv_nonneg.mpr (shape_pos _).le)

lemma item_pos (h : TracePos A) : TracePos (item hd A a) :=
  (((J_pos hd a h).conjugate _).add (K_pos hd a h)).scale (labelMass_pos _).le

lemma block (h : TracePos A) (x y : Vector d) :
    2 * (⟪χ hd a (A x) - A (χ hd a x), y⟫_ℂ).re ≤
      form (J hd a A) y + form (K hd a A) x := by
  have hab (z : Vector d) : |form A z| ≤ form A z := (abs_of_nonneg (form_pos h.positive z)).le
  have h₁ := weighted_domination h.positive.isSelfAdjoint hab (shape_pos a) x (χ hd a y)
  have h₂ := phase_domination h.positive.isSelfAdjoint hab (shape_pos a)
    (α := -1) (by simp) (χ hd a x) y
  rw [neg_one_smul,inner_neg_left,Complex.neg_re] at h₂
  simp only [inner_sub_left,Complex.sub_re,symm_inner (χ_sa hd a),J,K,center,form_smul,
    form_add,form_pull]
  linarith only [h₁,h₂]

lemma J_rows (h : Rowwise F) : Rowwise (fun ω => J hd a (F ω)) :=
  ((h.compress _).add h).scale _

lemma item_rows (h : Rowwise F) : Rowwise (fun ω => item hd (F ω) a) :=
  (((J_rows hd a h).compress _).add (((h.compress _).add h).scale _)).scale _

lemma account_item (h : TracePos A) (W : Ops d) :
    account W (item hd A a) =
      load a * account W (pull A (χ hd a * χ hd a)) +
      load a * account W (pull A (χ hd a)) +
      labelMass a * (shape a)⁻¹ * (account W (pull A (χ hd a)) + account W A) := by
  have he : pull (J hd a A) (χ hd a) =
      shape a • (pull A (χ hd a * χ hd a) + pull A (χ hd a)) := by
    simp only [J,center,pull,star_mul,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_assoc]
  rw [item,he,account_scale,account_add W
    ((((h.conjugate _).add (h.conjugate _)).scale (shape_pos a).le).nuclear)
    (K_pos hd a h).nuclear,K,center,account_scale,account_scale,
    account_add _ (h.conjugate _).nuclear (h.conjugate _).nuclear,
    account_add _ (h.conjugate _).nuclear h.nuclear]
  unfold load
  ring

lemma budget (h : TracePos A) (hw : Weight W) :
    BoundedSum (fun a => account W (item hd A a)) (1.04 * account W A) := by
  have hp := h.account_nonneg hw.positive
  have hc := ((hw.fourth h hd).add (hw.overlap h hd)).add
    (reciprocal_sum.mul_right (add_nonneg hp hp))
  refine (hc.bound (g := fun a => account W (item hd A a))
    (fun a => (item_pos hd a h).account_nonneg hw.positive) (fun a => ?_)).mono
      (le_of_eq (by ring))
  rw [account_item hd a h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (hw.χ_pull h hd a) le_rfl)
    (reciprocal_sum.nonneg a))

lemma items (h : TracePos A) : PositiveSeries (item hd A) := by
  refine ⟨fun a => item_pos hd a h,?_⟩
  simpa only [account_one] using (budget hd h (Weight.one d)).summable

lemma bound (h : TracePos A) (hw : Weight W) :
    account W (total hd A) ≤ 1.04 * account W A :=
  ((items hd h).account_sum W).tsum_eq.symm.trans_le (budget hd h hw).total

lemma positive (h : PositiveRows F) : PositiveRows (fun ω => total hd (F ω)) := by
  refine h.by_bound (c := 1.04) ?_ (fun ω => (items hd (h.positive ω)).total)
    (by norm_num) (fun ω => ?_)
  · exact Rowwise.series (X := fun a ω => item hd (F ω) a)
      (fun a => item_rows hd a h.toRowwise) (fun ω => (items hd (h.positive ω)).summable)
  · simpa only [account_one] using bound hd (h.positive ω) (Weight.one d)

lemma cost (h : PositiveRows F) :
    averageCost hd (fun ω => total hd (F ω)) ≤ 1.04 * averageCost hd F :=
  averageCost_le (positive hd h).control h.control (fun ω =>
    bound hd (h.positive ω) (active_weight hd ω))

end Direct

end StrictPolya.Residual
end
end

/-! ## The damped row families for the exact-level argument -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {Ω : Set (Ambient d)} {hs : MeasurableSet Ω}


structure Scheme (hs : MeasurableSet Ω) (hd : 100000000 ≤ d) where
  hf : volume Ω < ⊤
  M : Motion hs hd
  G : Ops d
  hG : TracePos G
  g : diagonal G = G
  C : Sample d → Ops d
  hC : PositiveRows C

namespace Scheme
variable (P : Scheme hs hd) (ω : Sample d) (a : Label)

def init : Ops d := P.G + P.M.total + Direct.total hd (P.C ω)
def B : Ops d := Iteration.solution hd (P.init ω)
def S : Ops d := core hs hd + P.C ω
def J : Ops d := P.M.J a + Direct.J hd a (P.C ω)
def K : Ops d := P.M.K a + Direct.K hd a (P.C ω)

lemma init_positive : PositiveRows P.init :=
  ((PositiveRows.const P.g P.hG).add (.const P.M.total_blocks P.M.total_pos)).add
    (Direct.positive hd P.hC)

lemma B_positive : PositiveRows P.B := P.init_positive.solution hd

lemma S_control : Controlled P.S := by
  let := isFiniteMeasure_restrict.mpr P.hf.ne
  exact (Controlled.const (core_nuclear hs hd)).add P.hC.control

lemma S_rows : Rowwise P.S := (Rowwise.const (core_diagonal hs hd)).add P.hC.toRowwise

lemma S_sa : IsSelfAdjoint (P.S ω) :=
  (core_sa hs hd).add (P.hC.positive ω).positive.isSelfAdjoint

lemma J_pos : TracePos (P.J ω a) :=
  (P.M.J_pos a).add (Direct.J_pos hd a (P.hC.positive ω))

lemma J_rows : Rowwise (fun ω => P.J ω a) :=
  (Rowwise.const (P.M.J_blocks a)).add (Direct.J_rows hd a P.hC.toRowwise)

lemma G_le (x : Vector d) : form P.G x ≤ form (P.B ω) x := by
  refine le_trans ?_ (Iteration.dominates hd (P.init_positive.positive ω) x)
  rw [init,form_add,form_add]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (form_pos P.M.total_pos.positive x))
    (form_pos ((Direct.items hd (P.hC.positive ω)).total.positive) x)

lemma block (x y : Vector d) :
    2 * (⟪χ hd a (P.S ω x) - P.S ω (χ hd a x), y⟫_ℂ).re ≤
      form (P.J ω a) y + form (P.K ω a) x := by
  have h₁ := P.M.plane_block a x y
  have h₂ := Direct.block hd a (P.hC.positive ω) x y
  simp only [S,J,K,add_apply,map_add,inner_sub_left,inner_add_left,Complex.sub_re,Complex.add_re,
    form_add] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

lemma init_cost : averageCost hd P.init ≤
    totalPrice hd P.G + Motion.modulationCost hd Ω + 1.04 * averageCost hd P.C := by
  have h : Controlled (fun _ : Sample d => P.G) := .const P.hG.nuclear
  have k : Controlled (fun _ : Sample d => P.M.total) := .const P.M.total_pos.nuclear
  have he := averageCost_add hd (h.add k) (Direct.positive hd P.hC).control
  change averageCost hd P.init =
    averageCost hd (fun _ => P.G + P.M.total) +
      averageCost hd (fun ω => Direct.total hd (P.C ω)) at he
  rw [he,averageCost_const hd (P.hG.nuclear.add P.M.total_pos.nuclear),
    totalPrice_add hd P.hG.nuclear P.M.total_pos.nuclear,
    ← account_average hd P.M.total_pos.nuclear]
  exact add_le_add (add_le_add le_rfl (P.M.total_price P.hf)) (Direct.cost hd P.hC)

lemma B_cost : averageCost hd P.B ≤ 0.74⁻¹ *
    (totalPrice hd P.G + Motion.modulationCost hd Ω + 1.04 * averageCost hd P.C) :=
  (averageCost_solution hd P.init_positive).trans
    (mul_le_mul_of_nonneg_left P.init_cost (by norm_num))

def global : Base (Vector d) where
  S := P.S ω
  B := P.B ω
  T := sumT hd ω
  hS := (P.S_control.nuclear ω).compact
  hB := (P.B_positive.positive ω).nuclear.compact
  sS := P.S_sa ω
  sT := mulOp_selfadjoint ((realized hd ω).weights.rootWeight (system d))
  pB := (P.B_positive.positive ω).positive

def patch : Patch (Vector d) where
  χ := χ hd a
  T := a.2.1.localT hd a.2.2 (realized hd ω)
  J := P.J ω a
  K := P.K ω a
  β := shape a
  τ := labelMass a
  sχ := χ_sa _ _
  sT := Board.localT_sa _ _ _ _
  hJ := (P.J_pos ω a).nuclear.compact
  pJ := (P.J_pos ω a).positive
  β_pos := shape_pos _
  τ_pos := labelMass_pos _
  contraction := χ_contract _ _

end Scheme

end StrictPolya.Residual
end
end

/-! ## Local damping budgets and compatibility -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {Ω : Set (Ambient d)} {hs : MeasurableSet Ω}

namespace Scheme
variable (P : Scheme hs hd) (ω : Sample d) (a : Label)


lemma compatible : (P.patch ω a).Compatible (P.global ω) := by
  refine ⟨intertwine hd a (realized hd ω),fun x y => ?_⟩
  have ht := P.block ω a x (a.2.1.localT hd a.2.2 (realized hd ω) y)
  simp only [patch,global]
  simp only [Vector,Ops] at ht ⊢
  convert! ht using 5

end Scheme

end StrictPolya.Residual
end
end

/-! ## Finite damping estimates for the constructed patches -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {Ω : Set (Ambient d)} {hs : MeasurableSet Ω}

namespace Scheme
variable (P : Scheme hs hd) (ω : Sample d) (a : Label)


lemma patch_cost (x : Vector d) :
    (P.patch ω a).τ * (P.patch ω a).cost (P.global ω) x =
      load a * form (P.B ω) (χ hd a (χ hd a x)) +
        form (P.M.item a) x + form (Direct.item hd (P.C ω) a) x := by
  rw [Patch.cost,Patch.damping_form]
  simp only [patch,global,J,K,Motion.item,Direct.item,form_add,form_smul,form_pull,load]
  ring

lemma charge_le (s : Finset Label) (x : Vector d) :
    ∑ a ∈ s, (P.patch ω a).τ * (P.patch ω a).cost (P.global ω) x ≤ form (P.B ω) x := by
  simp_rw [P.patch_cost ω]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have h₁ := P.M.items.dominates s x
  have h₂ := (Direct.items hd (P.hC.positive ω)).dominates s x
  have h₃ := Iteration.form_le hd (P.init_positive.positive ω) s x
  change (∑ a ∈ s, form (P.M.item a) x) ≤ form P.M.total x at h₁
  change (∑ a ∈ s, form (Direct.item hd (P.C ω) a) x) ≤ form (Direct.total hd (P.C ω)) x at h₂
  change form (P.init ω) x +
    ∑ a ∈ s, load a * form (P.B ω) (χ hd a (χ hd a x)) ≤ form (P.B ω) x at h₃
  rw [init,form_add,form_add] at h₃
  linarith only [h₁,h₂,h₃,form_pos P.hG.positive x]

lemma budget (s : Finset Label) :
    Budget (fun i : s => P.patch ω i) (P.global ω) 0.26 := by
  refine ⟨fun i => P.compatible ω i,reciprocal_sum.subtype s,fun x => ?_,fun x => ?_⟩
  · exact ((overlap_sum hd x).subtype s).trans
      (mul_le_of_le_one_left (sq_nonneg _) (by norm_num))
  · rw [Finset.univ_eq_attach,Finset.sum_attach s
      (fun a => (P.patch ω a).τ * (P.patch ω a).cost (P.global ω) x)]
    exact P.charge_le ω s x

end Scheme

end StrictPolya.Residual
end
end

/-! ## Application of the abstract exact-level index estimate -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {Ω : Set (Ambient d)} {hs : MeasurableSet Ω}

namespace Scheme
variable (P : Scheme hs hd) (ω : Sample d) (a : Label)


def localDamping : Ops d := shape a • (χ hd a * P.B ω * χ hd a) + P.J ω a

lemma localDamping_meas : StronglyMeasurable (fun ω => P.localDamping ω a) :=
  (((P.B_positive.meas.const_mul (χ hd a)).mul_const (χ hd a)).const_smul
      (shape a)).add (P.J_rows a).meas

lemma localDamping_fixed (ω ω' : Sample d) (he : ω.2 = ω'.2) :
    P.localDamping ω a = P.localDamping ω' a := by
  unfold localDamping
  rw [P.B_positive.fixed ω ω' he,(P.J_rows a).fixed ω ω' he]

lemma local_of_data (hd : 100000000 ≤ d) (a : Label)
    (R : Sample d → Response (Vector d)) (F G : Sample d → Ops d) (c : ℝ)
    (hs : ∀ u, (R u).S = F u) (hk : ∀ u, (R u).K = G u)
    (ht : ∀ u, (R u).T = a.2.1.localT hd a.2.2 (realized hd u))
    (hr : ∀ u, (R u).r = c)
    (hm : StronglyMeasurable F) (hn : StronglyMeasurable G)
    (hi : ∀ u v : Sample d, u.2 = v.2 → F u = F v)
    (hj : ∀ u v : Sample d, u.2 = v.2 → G u = G v) : Local hd a R := by
  let : SecondCountableTopologyEither (Sample d) (Operator d (4*d)) := ⟨Or.inl inferInstance⟩
  refine ⟨⟨?_,?_,?_,?_⟩,ht,?_⟩
  · simp_rw [hs]; exact hm
  · simp_rw [hk]; exact hn
  · simp_rw [ht]; exact (Board.localT_cont _ _ _).stronglyMeasurable
  · simp_rw [hr]; exact stronglyMeasurable_const
  intro u v he
  rw [hs,hs,hk,hk,hr,hr]
  exact ⟨hi _ _ he,hj _ _ he,rfl⟩

lemma local_response {η : ℝ} (hη : 0 < η) :
    Local hd a (fun ω => (P.patch ω a).response (P.global ω) hη) := by
  exact local_of_data hd a (fun ω => (P.patch ω a).response (P.global ω) hη)
    P.S (fun ω => P.localDamping ω a) (shape a * η)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    P.S_rows.meas (P.localDamping_meas a) P.S_rows.fixed (P.localDamping_fixed a)

variable {D : Ops d} {k : MatrixField d (4*d)}

lemma localization (h : Input hd D k) (hg : ∀ x, |form D x| ≤ form P.G x) :
    h.Localization P.global P.patch :=
  ⟨fun _ _ => rfl,P.budget,h.cutoffs,fun ω x => (hg x).trans (P.G_le ω x),
    fun hη a => P.local_response a hη⟩

def adjusted (a : ℝ) (ω : Sample d) := P.S ω + a • P.B ω
def perturbed (D : Ops d) (ω : Sample d) := P.S ω + D

lemma index (h : Input hd D k) (hg : ∀ x, |form D x| ≤ form P.G x)
    (hc : IsCompactOperator D) (hsD : IsSelfAdjoint D)
    {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (ha' : a < η⁻¹) :
    (∫⁻ ω, ENNReal.ofReal ((N hd (P.perturbed D) 1 ω - N hd (P.adjusted a) (1-a*η) ω)
      * a^2) ∂law d) ≤ ENNReal.ofReal (1.26^2 * pairConstant) * expected hd k :=
  h.index_estimate (P.localization h hg) hc hsD hη ha ha'

end Scheme

end StrictPolya.Residual
end
end

/-! ## Indicator translations averaged over orthogonal frames -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Frames Cutoff
variable {Ω : Set (Ambient d)}


lemma translationLoss_add (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (p q : Ambient d) :
    translationLoss Ω (p+q) ≤ translationLoss Ω p + translationLoss Ω q := by
  have hi := (translationDifference_integrable hs hf p).norm
  have hj := ((translationDifference_integrable hs hf q).norm.comp_add_right p)
  unfold translationLoss
  rw [← integral_add_right_eq_self (fun x => ‖translationDifference Ω q x‖) p,
    ← integral_add hi hj]
  refine integral_mono (translationDifference_integrable hs hf _).norm (hi.add hj) (fun x => ?_)
  simp only [translationDifference,← add_assoc]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

lemma translationLoss_steps (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (q : Ambient d) (n : ℕ) : translationLoss Ω (n • q) ≤ (n:ℝ) * translationLoss Ω q := by
  induction n with
  | zero => simp [translationLoss,translationDifference]
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (translationLoss_add hs hf _ _).trans (add_le_add ih le_rfl)

lemma split_translation (hd : 100000000 ≤ d) (q : Ambient d) :
    ∃ (n : ℕ) (p : Ambient d), n • p = q ∧ (n:ℝ) ≤ 1 + 0.00015 * ‖q‖ ∧
      ‖p‖^2 / (2*(d:ℝ)) ≤ 1/4 := by
  let n := ⌊0.00015 * ‖q‖⌋₊ + 1
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.succ_pos _
  have hu : (n:ℝ) ≤ 1 + 0.00015 * ‖q‖ := by
    rw [show n = _ from rfl,Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add le_rfl (Nat.floor_le (by positivity))
  have hl : 0.00015 * ‖q‖ < (n:ℝ) := by
    simp only [n,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  refine ⟨n,(n:ℝ)⁻¹ • q,?_,hu,?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  have hp : ‖(n:ℝ)⁻¹ • q‖ ≤ 6700 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hn]
    linarith only [hl,hn]
  have hd' : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*d)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hp 2,hd']

lemma displacement_small (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    {q : Ambient d} (hq : ‖q‖^2 / (2*(d:ℝ)) ≤ 1/4) :
    phaseDensity d * (∫ U, displacementCost Ω q U ∂law d) ≤ 2.001 * heatLoss Ω (1/4) := by
  rw [displacementCost_mean hs hf]
  let a := ‖q‖^2 / (2*(d:ℝ))
  have ha : 0 ≤ a := by unfold a; positivity
  have hl : (∫ v, ‖domainFourierIndicator Ω v‖^2 *
      (∫ U, 1 - cos ⟪iso U q,v⟫_ℝ ∂law d) ∂angularFrequencyMeasure d) ≤
      1.000001 * ∫ v, ‖domainFourierIndicator Ω v‖^2 * (1 - exp (-a * ‖v‖^2))
        ∂angularFrequencyMeasure d := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ ((integrable_heatLoss hs hf ha).const_mul (1.000001:ℝ)) ?_
    · filter_upwards with v
      exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sub_nonneg.mpr (cos_le_one _))
    · filter_upwards with v
      simp only [LinearIsometryEquiv.inner_map_eq_flip]
      rw [mul_left_comm (1.000001:ℝ)]
      exact mul_le_mul_of_nonneg_left (mean_cos hd v q) (sq_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (by norm_num : (0:ℝ) ≤ 2)) (phaseDensity_nonneg d)) ?_
  refine Eq.trans_le (b := 2.000002 * heatLoss Ω a) (by unfold heatLoss; ring) ?_
  exact mul_le_mul (by norm_num) (heatLoss_mono hs hf ha hq) (heatLoss_nonneg _ ha) (by norm_num)

lemma translation_expected (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (q : Ambient d) :
    Expected (law d) (fun U => translationPrice (domain U Ω) q)
      ((1 + 0.00015 * ‖q‖) * (2401.2 * heatLoss Ω (1/4))) := by
  obtain ⟨n,p,he,hn,hp⟩ := split_translation hd q
  have hU (U : Frame d) : displacementCost Ω q U ≤ (n:ℝ) * displacementCost Ω p U := by
    rw [← he]
    exact translationLoss_steps (hs.preimage (iso U).continuous.measurable) (finite_domain U hs hf) p n
  have hi := displacementCost_integrable hs hf
  apply Expected.of_integral ((hi q).const_mul (1200*phaseDensity d))
  rw [integral_const_mul]
  have hl := integral_mono (hi q) ((hi p).const_mul (n:ℝ)) hU
  rw [integral_const_mul] at hl
  have h₁ := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1200) (phaseDensity_nonneg d))
  have h₂ := mul_le_mul_of_nonneg_left (displacement_small hd hs hf hp)
    (show (0:ℝ) ≤ 1200 * n by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hn (heatLoss_nonneg Ω (by norm_num : (0:ℝ) ≤ 1/4))
  linarith only [h₁,h₂,h₃]

end StrictPolya.Residual
end
end

/-! ## Summable modulation expenditure in random frames -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Frames Cutoff
variable {Ω : Set (Ambient d)}


lemma expected_series {ι X : Type} [Countable ι] [MeasurableSpace X] {μ : Measure X}
    {F : ι → X → ℝ} {a : ι → ℝ} {C : ℝ} (h : BoundedSum a C)
    (he : ∀ i, Expected μ (F i) (a i)) (hp : ∀ i x, 0 ≤ F i x)
    (hs : ∀ x, Summable (fun i => F i x)) :
    Expected μ (fun x => ∑' i, F i x) C := by
  obtain ⟨s,ht⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset ι))
  refine Expected.limit_const (F := fun n x => ∑ i ∈ s n, F i x)
    (fun n => (Expected.sum _ _ _ (fun i _ => he i)).le (h.finite _))
    (fun n x => Finset.sum_nonneg fun i _ => hp i x) (fun x => ?_)
  exact (hs x).hasSum.comp ht

namespace Motion

lemma moment_budget (d n : ℕ) :
    BoundedSum (fun l => mass (period d n) l * |Triangle.shift (period d n) l|) 2 :=
  ⟨fun _ => mul_nonneg (mass_nonneg _ _) (abs_nonneg _),moment_summable (period_ge d n),
    moment_le (period_ge d n)⟩

lemma wave_budget (n : ℕ) (j : Fin d) :
    BoundedSum (fun l => mass (period d n) l * (1 + 0.00015 * ‖waveVector n j l‖))
      (6 + 0.0003 * Cutoff.scale n) := by
  have h := (mass_budget d n).add ((moment_budget d n).mul_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.00015) (scale_pos n).le))
  refine (h.bound (g := fun l => mass (period d n) l * (1 + 0.00015 * ‖waveVector n j l‖))
    (fun l => mul_nonneg (mass_nonneg _ _) (by positivity)) (fun l => ?_)).mono
      (le_of_eq (by ring))
  rw [wave_norm,frequency,abs_mul,abs_of_nonneg (scale_pos n).le]
  exact le_of_eq (by ring)

def lineAllowance (Ω : Set (Ambient d)) (n : ℕ) : ℝ :=
  (6 + 0.0003 * Cutoff.scale n) * (2401.2 * heatLoss Ω (1/4))

lemma line_expected (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (n : ℕ) (j : Fin d) :
    Expected (law d) (fun U => linePrice (domain U Ω) n j) (lineAllowance Ω n) := by
  have hh := heatLoss_nonneg Ω (by norm_num : (0:ℝ) ≤ 1/4)
  refine expected_series (F := fun l U => mass (period d n) l *
    translationPrice (domain U Ω) (waveVector n j l))
    ((wave_budget n j).mul_right (show 0 ≤ 2401.2 * heatLoss Ω (1/4) by positivity))
    (fun l => ?_) (fun l U => mul_nonneg (mass_nonneg _ _) (translationPrice_nonneg _ _))
    (fun U => linePrice_terms (hs.preimage (iso U).continuous.measurable)
      (finite_domain U hs hf) n j)
  rw [mul_assoc]
  exact (translation_expected hd hs hf _).scale (mass_nonneg _ _)

lemma allowance_budget (Ω : Set (Ambient d)) :
    BoundedSum (fun p => planePrice p * (2 * (lineAllowance Ω p.1 + lineAllowance Ω p.1)))
      (29400 * heatLoss Ω (1/4)) := by
  have hh := heatLoss_nonneg Ω (by norm_num : (0:ℝ) ≤ 1/4)
  have hc := (planePrice_sum.mul_right (show (0:ℝ) ≤ 6 by norm_num)).add
    (planePrice_scale_sum.mul_right (show (0:ℝ) ≤ 0.0003 by norm_num))
  have hg := hc.mul_right
    (show 0 ≤ 4 * (2401.2 * heatLoss Ω (1/4)) by positivity)
  refine (hg.bound (g := fun p =>
    planePrice p * (2 * (lineAllowance Ω p.1 + lineAllowance Ω p.1)))
    (fun p => ?_) (fun p => ?_)).mono ?_
  · have hs := scale_pos p.1
    have hp := planePrice_pos p
    unfold lineAllowance
    positivity
  · exact le_of_eq (by unfold lineAllowance; ring)
  · linarith only [hh]

theorem modulation_expected (hd : 100000000 ≤ d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Expected (law d) (fun U => modulationCost hd (domain U Ω)) (29400 * heatLoss Ω (1/4)) := by
  refine expected_series (F := fun p U => planeCharge hd (domain U Ω) p) (allowance_budget Ω)
    (fun p => ?_) (fun p U => planeCharge_nonneg _ _ _)
    (fun U => planeCharge_series hd (hs.preimage (iso U).continuous.measurable)
      (finite_domain U hs hf))
  exact (((line_expected hd hs hf p.1 (p.2.j hd)).add
    (line_expected hd hs hf p.1 (p.2.i hd))).scale (by norm_num : (0:ℝ) ≤ 2)).scale
      (planePrice_pos p).le

end Motion

end StrictPolya.Residual
end
end

/-! ## Left continuity at the inclusive threshold -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma inclusive_stable {A : H →L[ℂ] H} (hc : IsCompactOperator A) (hs : IsSelfAdjoint A)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 1)) (hl : ∀ i, t i ≤ 1) :
    ∀ᶠ i in atTop, compactInclusiveCount A (t i) = compactInclusiveCount A 1 := by
  have hf := compactEigenbasis_threshold_finite A hc hs (show (0:ℝ) < 1/2 by norm_num)
  have he : ∀ᶠ i in atTop, ∀ j : CompactEigenIndex A, j ∈ {j | (1:ℝ)/2 ≤ j.1.re} →
      (t i ≤ j.1.re ↔ 1 ≤ j.1.re) := by
    apply hf.eventually_all.mpr
    intro j _
    by_cases hj : 1 ≤ j.1.re
    · exact Eventually.of_forall fun i => iff_of_true ((hl i).trans hj) hj
    filter_upwards [ht.eventually (lt_mem_nhds (not_le.mp hj))] with i hi
    exact iff_of_false (not_le.mpr hi) hj
  filter_upwards [he,ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with i hi ht'
  have hs' : {j : CompactEigenIndex A | t i ≤ j.1.re} = {j | 1 ≤ j.1.re} := by
    ext j
    by_cases hj : (1:ℝ)/2 ≤ j.1.re
    · exact hi j hj
    exact iff_of_false (fun hh => hj (ht'.le.trans hh)) (fun hh => hj (ht'.le.trans ((hl i).trans hh)))
  rw [compactInclusiveCount,compactInclusiveCount,hs']

lemma shifted_threshold {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ η : ℕ → ℝ, (∀ n, 0 < η n) ∧ (∀ n, a < (η n)⁻¹) ∧
      (∀ n, 0 < 1-a*η n) ∧ (∀ n, 1-a*η n ≤ 1) ∧
      Tendsto (fun n => 1-a*η n) atTop (𝓝 1) := by
  let η := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hp (n : ℕ) : 0 < η n := by unfold η; positivity
  have hl (n : ℕ) : η n ≤ 1 := (div_le_self (by norm_num) (by simp))
  refine ⟨η,hp,fun n => ?_,fun n => ?_,fun n => ?_,?_⟩
  · simp only [η,one_div,inv_inv]
    exact ha'.trans_le (by simp)
  · exact sub_pos.mpr ((mul_le_of_le_one_right ha.le (hl n)).trans_lt ha')
  · exact sub_le_self _ (mul_pos ha (hp _)).le
  simpa only [mul_zero,sub_zero] using
    ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a))

end StrictPolya.Residual
end
end

/-! ## Passing the averaged index cost to the inclusive endpoint -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {ι : Type} {F G : Sample d → Ops d}


lemma integral_cost {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ}
    (h : Integrable F μ) :
    ENNReal.ofReal (∫ x, F x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (F x) ∂μ := by
  have hp := h.pos_part
  have hl := integral_mono h hp (fun _ => le_max_left _ _)
  refine (ENNReal.ofReal_le_ofReal hl).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ (fun _ => le_max_right _ _))]
  apply lintegral_congr_ae
  filter_upwards with x
  rw [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left (show 0 ≤ ENNReal.ofReal (F x) from bot_le)]

lemma limit_cost {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : ℕ → X → ℝ} {G : X → ℝ}
    {C : ℝ≥0∞} (hi : ∀ n, Integrable (F n) μ) (hg : Integrable G μ)
    (ht : ∀ x, ∀ᶠ n in atTop, F n x = G x)
    (hc : ∀ n, (∫⁻ x, ENNReal.ofReal (F n x) ∂μ) ≤ C) :
    ENNReal.ofReal (∫ x, G x ∂μ) ≤ C := by
  let f := fun n x => ENNReal.ofReal (F n x)
  have hm : ∀ n, AEMeasurable (f n) μ := fun n => (hi n).aemeasurable.ennreal_ofReal
  have he (x : X) : liminf (fun n => f n x) atTop = ENNReal.ofReal (G x) := by
    apply Tendsto.liminf_eq
    exact EventuallyEq.tendsto ((ht x).mono (fun n hn => congrArg ENNReal.ofReal hn))
  refine (integral_cost hg).trans ?_
  simp_rw [← he]
  exact (lintegral_liminf_le' hm).trans
    ((liminf_le_liminf (Eventually.of_forall hc)).trans_eq (liminf_const C))

lemma count_cost_limit {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hf : Integrable (N hd F 1) (law d)) (hg : Controlled G)
    (hgs : ∀ ω, IsSelfAdjoint (G ω)) {C : ℝ≥0∞}
    (hc : ∀ η : ℝ, 0 < η → a < η⁻¹ →
      (∫⁻ ω, ENNReal.ofReal ((N hd F 1 ω - N hd G (1-a*η) ω)*a^2) ∂law d) ≤ C) :
    ENNReal.ofReal ((∫ ω, N hd F 1 ω - N hd G 1 ω ∂law d)*a^2) ≤ C := by
  obtain ⟨η,hp,hu,h₁,h₂,ht⟩ := shifted_threshold ha ha'
  rw [← integral_mul_const]
  refine limit_cost (F := fun n ω => (N hd F 1 ω - N hd G (1-a*η n) ω) * a^2)
    (fun n => (hf.sub (hg.N_int hd hgs (h₁ n))).mul_const _)
    ((hf.sub (hg.N_int hd hgs zero_lt_one)).mul_const _)
    (fun ω => ?_) (fun n => hc (η n) (hp n) (hu n))
  have h₀ := inclusive_stable ((realized hd ω).weights.weighted_compact (system d)
    (hg.nuclear ω).compact) ((realized hd ω).weights.weighted_selfAdjoint (system d) (hgs ω)) ht h₂
  filter_upwards [h₀] with n hh
  simp only [N,Weights.count,hh]

end StrictPolya.Residual
end
end

/-! ## The residual count bound after averaging the shifts -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

open StrictPolya.Random
variable {Ω : Set (Ambient d)} {hs : MeasurableSet Ω}


def slopeCost : ℝ := 0.00000016

lemma slopeCost_pos : 0 < slopeCost := by norm_num [slopeCost]
lemma slopeCost_lt : slopeCost < 1 := by norm_num [slopeCost]

def chargeIndex (hd : 100000000 ≤ d) (k : MatrixField d (4*d)) : ℝ≥0∞ :=
  ENNReal.ofReal (1.26^2 * pairConstant) * expected hd k

def increment (hs : MeasurableSet Ω) (hd : 100000000 ≤ d)
    (C : Sample d → Ops d) (D : Ops d) : ℝ :=
  ∫ ω, N hd (fun u => derivativeDiagonal hs hd + C u + D) 1 ω -
    N hd (fun u => derivativeDiagonal hs hd + C u) 1 ω ∂law d

namespace Scheme
variable (P : Scheme hs hd) {D : Ops d} {k : MatrixField d (4*d)}

lemma adjusted_control (P : Scheme hs hd) : Controlled (P.adjusted slopeCost) :=
  P.S_control.add (P.B_positive.scale slopeCost_pos.le).control

lemma adjusted_sa (ω : Sample d) : IsSelfAdjoint (P.adjusted slopeCost ω) :=
  count_sum_sa P.S_sa (P.B_positive.scale slopeCost_pos.le) ω

lemma perturbed_integrable (hn : Nuclear D) (hD : IsSelfAdjoint D) :
    Integrable (N hd (P.perturbed D) 1) (law d) :=
  (P.S_control.add (.const hn)).N_int hd (fun ω => by
    rw [Pi.add_apply,isSelfAdjoint_iff',map_add,(P.S_sa ω).adjoint_eq,hD.adjoint_eq]) zero_lt_one

lemma shifted_index (h : Input hd D k) (hg : ∀ x, |form D x| ≤ form P.G x)
    (hn : Nuclear D) (hD : IsSelfAdjoint D) :
    ENNReal.ofReal ((∫ ω, N hd (P.perturbed D) 1 ω - N hd (P.adjusted slopeCost) 1 ω
      ∂law d) * slopeCost^2) ≤ chargeIndex hd k :=
  count_cost_limit slopeCost_pos slopeCost_lt (P.perturbed_integrable hn hD)
    P.adjusted_control P.adjusted_sa (fun _ hη ha' =>
      P.index h hg hn.compact hD slopeCost_pos hη ha')

lemma adjusted_cost :
    (∫ ω, N hd (P.adjusted slopeCost) 1 ω - N hd P.S 1 ω ∂law d) ≤
      slopeCost * averageCost hd P.B := by
  rw [← averageCost_scale]
  exact (P.B_positive.scale slopeCost_pos.le).increase hd P.S_rows P.S_control P.S_sa

lemma increment_eq (D : Ops d) :
    increment hs hd P.C D = ∫ ω, N hd (P.perturbed D) 1 ω - N hd P.S 1 ω ∂law d := by
  apply integral_congr_ae
  filter_upwards with ω
  simp only [N,Weights.count,perturbed,S,mul_add,add_mul,core_weighted]

lemma increment_bound (h : Input hd D k) (hg : ∀ x, |form D x| ≤ form P.G x)
    (hn : Nuclear D) (hD : IsSelfAdjoint D) {b : ℝ} (hb : 0 ≤ b)
    (hk : chargeIndex hd k ≤ ENNReal.ofReal (b * slopeCost^2)) :
    increment hs hd P.C D ≤ b + slopeCost * averageCost hd P.B := by
  have hi := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb (sq_nonneg _))).mp
    ((P.shifted_index h hg hn hD).trans hk)
  have h₁ := le_of_mul_le_mul_right hi (pow_pos slopeCost_pos 2)
  have h₂ := P.adjusted_cost
  have hp := P.perturbed_integrable hn hD
  have ha := P.adjusted_control.N_int hd P.adjusted_sa zero_lt_one
  have hs' := P.S_control.N_int hd P.S_sa zero_lt_one
  rw [P.increment_eq,integral_sub hp hs']
  rw [integral_sub hp ha] at h₁
  rw [integral_sub ha hs'] at h₂
  linarith only [h₁,h₂]

end Scheme

theorem shift_bound (hf : volume Ω < ⊤)
    (hm : ∀ q, OrderBound hd (modulationDifference hs hd q) (translationPrice Ω q))
    {C : Sample d → Ops d} (hC : PositiveRows C) {D : Ops d} {k : MatrixField d (4*d)}
    (h : Input hd D k) (hD : IsSelfAdjoint D) {c : ℝ} (ho : OrderBound hd D c)
    {b : ℝ} (hb : 0 ≤ b) (hk : chargeIndex hd k ≤ ENNReal.ofReal (b * slopeCost^2)) :
    increment hs hd C D ≤ b + slopeCost * (0.74⁻¹ *
      (c + Motion.modulationCost hd Ω + 1.04 * averageCost hd C)) := by
  obtain ⟨M⟩ := Motion.exists_majorant hf hm
  obtain ⟨hn,G,hg,hp,hgd,hb',he⟩ := ho
  let P : Scheme hs hd := ⟨hf,M,G,⟨hg,hp⟩,hgd,C,hC⟩
  refine (P.increment_bound h hb' hn hD hb hk).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.B_cost.trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add he le_rfl) le_rfl)
      (by norm_num))) slopeCost_pos.le)

end StrictPolya.Residual
end
end

/-! ## Combining shift and frame expectations for the residual count -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Frames Cutoff
variable {Ω : Set (Ambient d)}

open StrictPolya.Random (Sample)
variable {hd : 100000000 ≤ d}


def indexBudget (hd : 100000000 ≤ d) (Ω : Set (Ambient d)) : Prop :=
  ∃ f : Frame d → ℝ, Expected (law d) f (0.018 * heatLoss Ω (1/4)) ∧
    ∀ᵐ U ∂law d, 0 ≤ f U ∧
      chargeIndex hd (residualField hd (domain U Ω)) ≤ ENNReal.ofReal (f U * slopeCost^2)

lemma indexBudget_of_lintegral {g : Frame d → ℝ≥0∞} (hm : AEMeasurable g (law d))
    (hi : (∫⁻ U, g U ∂law d) ≤ ENNReal.ofReal ((0.018 * heatLoss Ω (1/4)) * slopeCost^2))
    (hb : ∀ᵐ U ∂law d, chargeIndex hd (residualField hd (domain U Ω)) ≤ g U) :
    indexBudget hd Ω := by
  have hf := (hi.trans_lt ENNReal.ofReal_lt_top).ne
  have hp := heatLoss_nonneg Ω (by norm_num : (0:ℝ) ≤ 1/4)
  have hs := pow_pos slopeCost_pos 2
  have hg : Expected (law d) (fun U => (g U).toReal) ((0.018 * heatLoss Ω (1/4)) * slopeCost^2) :=
    Expected.of_lintegral hm (by positivity) hi (ae_of_all _ (fun _ => ENNReal.ofReal_toReal_le))
  refine ⟨fun U => (slopeCost^2)⁻¹ * (g U).toReal,(hg.scale (inv_pos.mpr hs).le).le ?_,?_⟩
  · rw [mul_comm _ (slopeCost^2),inv_mul_cancel_left₀ hs.ne']
  filter_upwards [hb,ae_lt_top' hm hf] with U hu hU
  refine ⟨by positivity,?_⟩
  rw [mul_comm _ (slopeCost^2),← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul,
    ENNReal.ofReal_toReal hU.ne]
  exact hu

lemma domain_measurable (hs : MeasurableSet Ω) (U : Frame d) :
    MeasurableSet (domain U Ω) := hs.preimage (iso U).continuous.measurable

def frameIncrement (hs : MeasurableSet Ω) (hd : 100000000 ≤ d)
    (C : Frame d → Sample d → Ops d) (U : Frame d) :=
  increment (domain_measurable hs U) hd (C U) (residual (domain_measurable hs U) hd)

theorem frame_bound (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hd : 100000000 ≤ d)
    (hm : ∀ U q, OrderBound hd (modulationDifference (domain_measurable hs U) hd q)
      (translationPrice (domain U Ω) q))
    {C : Frame d → Sample d → Ops d} (hC : ∀ᵐ U ∂law d, PositiveRows (C U))
    (he : Expected (law d) (fun U => averageCost hd (C U)) (100 * heatLoss Ω (1/4)))
    {g : Frame d → ℝ} (hg : Expected (law d) g (80000 * heatLoss Ω (1/4)))
    (ho : ∀ᵐ U ∂law d, OrderBound hd (residual (domain_measurable hs U) hd) (g U))
    (h : indexBudget hd Ω) :
    Expected (law d) (frameIncrement hs hd C) (0.043 * heatLoss Ω (1/4)) := by
  obtain ⟨f,hf',hb⟩ := h
  have h₁ := hg.add (Motion.modulation_expected hd hs hf)
  have h₂ := h₁.add (he.scale (by norm_num : (0:ℝ) ≤ 1.04))
  have h₃ := hf'.add ((h₂.scale (by norm_num : (0:ℝ) ≤ 0.74⁻¹)).scale slopeCost_pos.le)
  refine (h₃.mono_ae (g := frameIncrement hs hd C) ?_).le ?_
  · filter_upwards [hC,ho,hb] with U hU hD hk
    exact shift_bound (finite_domain U hs hf) (hm U) hU
      (actual_input (domain_measurable hs U) (finite_domain U hs hf) hd hD.nuclear)
      (residual_sa (domain_measurable hs U) (finite_domain U hs hf) hd) hD hk.1 hk.2
  · unfold slopeCost
    linarith only [heatLoss_nonneg Ω (by norm_num : (0:ℝ) ≤ 1/4)]

end StrictPolya.Residual
end
end
