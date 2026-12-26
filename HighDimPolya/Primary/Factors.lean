/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Primary.Translations
import Mathlib.Tactic

/-! # Rotation factors and products of rows -/

/-! ## Translation-uniform Fourier mass for every rotation entry

The signed off-diagonal entry is retained. Only the positive width is
fixed; the threshold translates the derivative Schwartz map.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

lemma flatSplitAngle_translate (b δ x : ℝ) :
    flatSplitAngle b δ x=flatSplitAngle 0 δ (x-b) := by
  unfold flatSplitAngle
  congr 3
  ring

lemma flatSplitRotation_translate (b δ x : ℝ) (i j : Fin 2) :
    flatSplitRotation b δ x i j=flatSplitRotation 0 δ (x-b) i j := by
  unfold flatSplitRotation
  rw [flatSplitAngle_translate b δ x]

lemma contDiff_flatRotationEntry (b δ : ℝ) (i j : Fin 2) {n : ℕ∞} :
    ContDiff ℝ n (fun x => flatSplitRotation b δ x i j) :=
  (contDiff_pi.mp ((contDiff_pi.mp (contDiff_flatSplitRotation b δ)) i)) j

def flatRotationDerivativeSchwartz (b δ : ℝ) (hδ : 0<δ) (i j : Fin 2) : 𝓢(ℝ,ℂ) :=
  (hasCompactSupport_deriv_of_constant_tails
    (fun x => (flatSplitRotation b δ x i j:ℂ)) (b-δ/2) (b+δ/2)
    (flatSplitRotation b δ (b-δ/2) i j) (flatSplitRotation b δ (b+δ/2) i j)
    (fun x hx => by
      simp only [flatSplitRotation,flatSplitAngle_low hδ hx,
        flatSplitAngle_low hδ (le_refl (b-δ/2))])
    (fun x hx => by
      simp only [flatSplitRotation,flatSplitAngle_high hδ hx,
        flatSplitAngle_high hδ (le_refl (b+δ/2))])).toSchwartzMap
      (contDiff_infty_iff_deriv.mp
        (Complex.ofRealCLM.contDiff.comp (contDiff_flatRotationEntry b δ i j) :
          ContDiff ℝ ∞ (fun x => (flatSplitRotation b δ x i j:ℂ)))).2

lemma flatRotationDerivativeSchwartz_hasDerivAt
    (b δ : ℝ) (hδ : 0<δ) (i j : Fin 2) (x : ℝ) :
    HasDerivAt (fun s => (flatSplitRotation b δ s i j:ℂ))
      (flatRotationDerivativeSchwartz b δ hδ i j x) x :=
  ((contDiff_infty_iff_deriv.mp
    (Complex.ofRealCLM.contDiff.comp (contDiff_flatRotationEntry b δ i j) :
      ContDiff ℝ ∞ (fun x => (flatSplitRotation b δ x i j:ℂ)))).1 x).hasDerivAt

theorem flatRotationDerivativeSchwartz_translate
    (b δ : ℝ) (hδ : 0<δ) (i j : Fin 2) :
    flatRotationDerivativeSchwartz b δ hδ i j=
      (flatRotationDerivativeSchwartz 0 δ hδ i j).compSubConstCLM ℂ b := by
  ext x
  have hid : HasDerivAt (fun y : ℝ => y-b) 1 x := by
    simpa only [id_eq] using (hasDerivAt_id x).sub_const b
  have ht := (flatRotationDerivativeSchwartz_hasDerivAt 0 δ hδ i j (x-b)).scomp x hid
  simp only [one_smul] at ht
  have he : (fun y : ℝ => (flatSplitRotation 0 δ (y-b) i j:ℂ))=
      (fun y : ℝ => (flatSplitRotation b δ y i j:ℂ)) := by
    funext y
    rw [flatSplitRotation_translate b δ y i j]
  change HasDerivAt (fun y : ℝ => (flatSplitRotation 0 δ (y-b) i j:ℂ))
    (flatRotationDerivativeSchwartz 0 δ hδ i j (x-b)) x at ht
  rw [he] at ht
  exact (flatRotationDerivativeSchwartz_hasDerivAt b δ hδ i j x).unique ht

theorem flatRotationDerivativeSchwartz_fourier_mass
    (b δ : ℝ) (hδ : 0<δ) (i j : Fin 2) :
    (∫ τ,‖lineAngularFourierCoefficient (flatRotationDerivativeSchwartz b δ hδ i j) τ‖)=
      ∫ τ,‖lineAngularFourierCoefficient (flatRotationDerivativeSchwartz 0 δ hδ i j) τ‖ := by
  rw [flatRotationDerivativeSchwartz_translate]
  simp_rw [lineAngularFourierCoefficient_translate_norm]

def flatRotationCoordinateSign (ε : Bool) : ℝ := if ε then 1 else -1

def signedFlatRotationEntry (ε : Bool) (b δ : ℝ) (i j : Fin 2) (s : ℝ) : ℝ :=
  flatSplitRotation b δ (flatRotationCoordinateSign ε*s) i j

lemma contDiff_signedFlatRotationEntry (ε : Bool) (b δ : ℝ) (i j : Fin 2) {n : ℕ∞} :
    ContDiff ℝ n (signedFlatRotationEntry ε b δ i j) :=
  (contDiff_flatRotationEntry b δ i j).comp (contDiff_const.mul contDiff_id)

lemma signedFlatRotationEntry_norm_le_one (ε : Bool) (b δ s : ℝ) (i j : Fin 2) :
    ‖signedFlatRotationEntry ε b δ i j s‖ ≤ 1 :=
  flatSplitRotation_norm_le_one b δ _ i j

lemma signedFlatRotationEntry_translate (ε : Bool) (b δ s : ℝ) (i j : Fin 2) :
    signedFlatRotationEntry ε b δ i j s=
      signedFlatRotationEntry ε 0 δ i j (s-flatRotationCoordinateSign ε*b) := by
  unfold signedFlatRotationEntry
  rw [flatSplitRotation_translate b δ]
  congr 1
  cases ε <;> simp [flatRotationCoordinateSign]; ring

lemma signedFlatRotationEntry_deriv_compact
    (ε : Bool) (b δ : ℝ) (hδ : 0<δ) (i j : Fin 2) :
    HasCompactSupport (deriv (fun s => (signedFlatRotationEntry ε b δ i j s:ℂ))) := by
  cases ε with
  | true =>
    simpa only [signedFlatRotationEntry,flatRotationCoordinateSign,ite_true,one_mul] using
      hasCompactSupport_deriv_of_constant_tails
        (fun x => (flatSplitRotation b δ x i j:ℂ)) (b-δ/2) (b+δ/2)
        (flatSplitRotation b δ (b-δ/2) i j) (flatSplitRotation b δ (b+δ/2) i j)
        (fun x hx => by simp only [flatSplitRotation,flatSplitAngle_low hδ hx,
          flatSplitAngle_low hδ (le_refl (b-δ/2))])
        (fun x hx => by simp only [flatSplitRotation,flatSplitAngle_high hδ hx,
          flatSplitAngle_high hδ (le_refl (b+δ/2))])
  | false =>
    change HasCompactSupport (deriv (fun s => (flatSplitRotation b δ (-1*s) i j:ℂ)))
    apply hasCompactSupport_deriv_of_constant_tails _ (-b-δ/2) (-b+δ/2)
      (flatSplitRotation b δ (b+δ/2) i j) (flatSplitRotation b δ (b-δ/2) i j)
    · intro x hx
      simp only [flatSplitRotation,flatSplitAngle_high hδ (show b+δ/2 ≤ -1*x by linarith),
        flatSplitAngle_high hδ (le_refl (b+δ/2))]
    · intro x hx
      simp only [flatSplitRotation,flatSplitAngle_low hδ (show -1*x ≤ b-δ/2 by linarith),
        flatSplitAngle_low hδ (le_refl (b-δ/2))]

def signedFlatRotationDerivativeSchwartz
    (ε : Bool) (b δ : ℝ) (hδ : 0<δ) (i j : Fin 2) : 𝓢(ℝ,ℂ) :=
  (signedFlatRotationEntry_deriv_compact ε b δ hδ i j).toSchwartzMap
    (contDiff_infty_iff_deriv.mp
      (Complex.ofRealCLM.contDiff.comp (contDiff_signedFlatRotationEntry ε b δ i j) :
        ContDiff ℝ ∞ (fun s => (signedFlatRotationEntry ε b δ i j s:ℂ)))).2

lemma signedFlatRotationDerivativeSchwartz_hasDerivAt
    (ε : Bool) (b δ : ℝ) (hδ : 0<δ) (i j : Fin 2) (s : ℝ) :
    HasDerivAt (fun x => (signedFlatRotationEntry ε b δ i j x:ℂ))
      (signedFlatRotationDerivativeSchwartz ε b δ hδ i j s) s :=
  ((contDiff_infty_iff_deriv.mp
    (Complex.ofRealCLM.contDiff.comp (contDiff_signedFlatRotationEntry ε b δ i j) :
      ContDiff ℝ ∞ (fun s => (signedFlatRotationEntry ε b δ i j s:ℂ)))).1 s).hasDerivAt

theorem signedFlatRotationDerivativeSchwartz_translate
    (ε : Bool) (b δ : ℝ) (hδ : 0<δ) (i j : Fin 2) :
    signedFlatRotationDerivativeSchwartz ε b δ hδ i j=
      (signedFlatRotationDerivativeSchwartz ε 0 δ hδ i j).compSubConstCLM ℂ
        (flatRotationCoordinateSign ε*b) := by
  ext x
  have hid : HasDerivAt (fun y : ℝ => y-flatRotationCoordinateSign ε*b) 1 x := by
    simpa only [id_eq] using (hasDerivAt_id x).sub_const (flatRotationCoordinateSign ε*b)
  have ht := (signedFlatRotationDerivativeSchwartz_hasDerivAt ε 0 δ hδ i j
    (x-flatRotationCoordinateSign ε*b)).scomp x hid
  simp only [one_smul] at ht
  have he : (fun y : ℝ =>
      (signedFlatRotationEntry ε 0 δ i j (y-flatRotationCoordinateSign ε*b):ℂ))=
      (fun y : ℝ => (signedFlatRotationEntry ε b δ i j y:ℂ)) := by
    funext y
    rw [signedFlatRotationEntry_translate ε b δ y i j]
  change HasDerivAt (fun y : ℝ =>
    (signedFlatRotationEntry ε 0 δ i j (y-flatRotationCoordinateSign ε*b):ℂ))
    (signedFlatRotationDerivativeSchwartz ε 0 δ hδ i j
      (x-flatRotationCoordinateSign ε*b)) x at ht
  rw [he] at ht
  exact (signedFlatRotationDerivativeSchwartz_hasDerivAt ε b δ hδ i j x).unique ht

theorem signedFlatRotationDerivativeSchwartz_fourier_mass
    (ε : Bool) (b δ : ℝ) (hδ : 0<δ) (i j : Fin 2) :
    (∫ τ,‖lineAngularFourierCoefficient
      (signedFlatRotationDerivativeSchwartz ε b δ hδ i j) τ‖)=
    ∫ τ,‖lineAngularFourierCoefficient
      (signedFlatRotationDerivativeSchwartz ε 0 δ hδ i j) τ‖ := by
  rw [signedFlatRotationDerivativeSchwartz_translate]
  simp_rw [lineAngularFourierCoefficient_translate_norm]

end HighDimPolya

end
end

/-! ## Finite programs of count-preserving splits

A program starts at the scalar weight one. It may split any current row
at each step. Evaluation uses only the previously proved literal split
constructor, so all overlap inputs and multiplicities survive iteration.
The path interface selects one output of the same full program.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

def FlatPartitionIndex : ℕ → Type
  | 0 => Unit
  | n+1 => Option (FlatPartitionIndex n)

instance flatPartitionIndexFintype : (n : ℕ) → Fintype (FlatPartitionIndex n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => by
      letI := flatPartitionIndexFintype n
      exact inferInstanceAs (Fintype (Option (FlatPartitionIndex n)))

instance flatPartitionIndexDecidableEq : (n : ℕ) → DecidableEq (FlatPartitionIndex n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => by
      letI := flatPartitionIndexDecidableEq n
      exact inferInstanceAs (DecidableEq (Option (FlatPartitionIndex n)))

lemma flatPartitionIndex_card (n : ℕ) : Fintype.card (FlatPartitionIndex n)=n+1 := by
  induction n with
  | zero => simp [FlatPartitionIndex]
  | succ n hn =>
    change Fintype.card (Option (FlatPartitionIndex n))=n+1+1
    rw [Fintype.card_option,hn]

inductive FlatSplitProgram (d : ℕ) : ℕ → Type
  | initial : FlatSplitProgram d 0
  | split {n : ℕ} (previous : FlatSplitProgram d n) (selected : FlatPartitionIndex n)
      (level width : ℝ) (width_pos : 0<width)
      (x : Ambient d → ℝ) (hx : Measurable x) :
        FlatSplitProgram d (n+1)

namespace FlatSplitProgram
variable {d n : ℕ}

def evaluate : {n : ℕ} → FlatSplitProgram d n → FlatPartitionSystem d (FlatPartitionIndex n)
  | _,.initial => FlatPartitionSystem.initial d
  | _,.split p k c δ hδ x hx => p.evaluate.split k c δ hδ x hx

theorem evaluate_inclusive_count (p : FlatSplitProgram d n) (ξ : Ambient d) (q E : ℝ) :
    (∑ i,if E≤q*p.evaluate.input ξ i^2 then 1 else 0 : ℕ)=
      ∑ i,if E≤q*p.evaluate.output ξ i^2 then 1 else 0 :=
  p.evaluate.inclusive_count ξ q E

theorem evaluate_conjugates (p : FlatSplitProgram d n) (ξ : Ambient d) :
    p.evaluate.rotation ξ*Matrix.diagonal (fun i => p.evaluate.input ξ i^2)*
      (p.evaluate.rotation ξ).transpose=
        Matrix.diagonal (fun i => p.evaluate.output ξ i^2) :=
  p.evaluate.conjugates ξ

end FlatSplitProgram

structure FlatPathCut (d : ℕ) where
  level : ℝ
  width : ℝ
  width_pos : 0<width
  coordinateFn : Ambient d → ℝ
  coordinate_measurable : Measurable coordinateFn
  high : Bool

def FlatPathCut.factor {d : ℕ} (a : FlatPathCut d) (ξ : Ambient d) : ℝ :=
  if a.high then flatSplitHigh a.level a.width (a.coordinateFn ξ)
    else flatSplitLow a.level a.width (a.coordinateFn ξ)

structure FlatSplitPath (d : ℕ) where
  length : ℕ
  program : FlatSplitProgram d length
  selected : FlatPartitionIndex length

namespace FlatSplitPath
variable {d : ℕ}

def initial (d : ℕ) : FlatSplitPath d :=
  ⟨0,FlatSplitProgram.initial,()⟩

def system (p : FlatSplitPath d) := p.program.evaluate

def weight (p : FlatSplitPath d) (ξ : Ambient d) : ℝ := p.system.output ξ p.selected

def step (p : FlatSplitPath d) (a : FlatPathCut d) : FlatSplitPath d where
  length := p.length+1
  program := .split p.program p.selected a.level a.width a.width_pos
    a.coordinateFn a.coordinate_measurable
  selected := if a.high then some p.selected else none

lemma step_weight (p : FlatSplitPath d) (a : FlatPathCut d) (ξ : Ambient d) :
    (p.step a).weight ξ=p.weight ξ*a.factor ξ := by
  cases ha : a.high
  all_goals simp [weight,system,step,FlatSplitProgram.evaluate,ha,FlatPathCut.factor]

def run (p : FlatSplitPath d) (cuts : List (FlatPathCut d)) : FlatSplitPath d :=
  cuts.foldl step p

theorem run_weight (p : FlatSplitPath d) (cuts : List (FlatPathCut d)) (ξ : Ambient d) :
    (p.run cuts).weight ξ=p.weight ξ*(cuts.map (fun a => a.factor ξ)).prod := by
  induction cuts generalizing p with
  | nil => simp [run]
  | cons a cuts ih =>
    rw [run,List.foldl_cons]
    change ((p.step a).run cuts).weight ξ=_
    rw [ih,step_weight]
    simp only [List.map_cons,List.prod_cons]
    ring

theorem run_length (p : FlatSplitPath d) (cuts : List (FlatPathCut d)) :
    (p.run cuts).length=p.length+cuts.length := by
  induction cuts generalizing p with
  | nil => simp [run]
  | cons a cuts ih =>
    rw [run,List.foldl_cons]
    change ((p.step a).run cuts).length=_
    rw [ih]
    simp [step]
    omega

def fromCuts (cuts : List (FlatPathCut d)) : FlatSplitPath d := (initial d).run cuts

theorem fromCuts_weight (cuts : List (FlatPathCut d)) (ξ : Ambient d) :
    (fromCuts cuts).weight ξ=(cuts.map (fun a => a.factor ξ)).prod := by
  rw [fromCuts,run_weight]
  simp [weight,system,initial,FlatSplitProgram.evaluate,FlatPartitionSystem.initial]

end FlatSplitPath
end HighDimPolya

end
end

/-! ## Rows of the iterated partition

Only the selected row and the new row rotate. This supplies the source
path recursion, including its fixed signed-coordinate endpoint on the
positive support outside the transition strips.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Matrix MeasureTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace FlatPartitionSystem
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (S : FlatPartitionSystem d ι) (k : ι) (c δ : ℝ) (hδ : 0<δ)
  (x : Ambient d → ℝ) (hx : Measurable x) (ξ : Ambient d)

lemma split_row_high_old (j : ι) :
    (S.split k c δ hδ x hx).rotation ξ (some k) (some j)=
      Real.cos (flatSplitAngle c δ (x ξ))*S.rotation ξ k j := by
  simp [split,Matrix.mul_apply,partitionGivens,appendRotation,Fintype.sum_option]

lemma split_row_high_new :
    (S.split k c δ hδ x hx).rotation ξ (some k) none=
      Real.sin (flatSplitAngle c δ (x ξ)) := by
  simp [split,Matrix.mul_apply,partitionGivens,appendRotation,Fintype.sum_option]

lemma split_row_low_old (j : ι) :
    (S.split k c δ hδ x hx).rotation ξ none (some j)=
      -Real.sin (flatSplitAngle c δ (x ξ))*S.rotation ξ k j := by
  simp [split,Matrix.mul_apply,partitionGivens,appendRotation,Fintype.sum_option]

lemma split_row_low_new :
    (S.split k c δ hδ x hx).rotation ξ none none=
      Real.cos (flatSplitAngle c δ (x ξ)) := by
  simp [split,Matrix.mul_apply,partitionGivens,appendRotation,Fintype.sum_option]

lemma split_row_unchanged (i : ι) (hi : i≠k) (j : ι) :
    (S.split k c δ hδ x hx).rotation ξ (some i) (some j)=S.rotation ξ i j := by
  simp [split,Matrix.mul_apply,partitionGivens,appendRotation,Fintype.sum_option,hi]

end FlatPartitionSystem

namespace FlatSplitProgram
variable {d : ℕ}

def originalColumn : {n : ℕ} → FlatSplitProgram d n → FlatPartitionIndex n
  | _,.initial => ()
  | _,.split p _ _ _ _ _ _ => some p.originalColumn

end FlatSplitProgram

namespace FlatPathCut
variable {d : ℕ}

def OffTransition (a : FlatPathCut d) (ξ : Ambient d) : Prop :=
  a.coordinateFn ξ≤a.level-a.width ∨ a.level+a.width≤a.coordinateFn ξ

def endpointSign (a : FlatPathCut d) : ℝ := if a.high then 1 else -1

lemma angle_of_high (a : FlatPathCut d) (ξ : Ambient d)
    (hh : a.high=true) (hn : a.factor ξ≠0) (ho : a.OffTransition ξ) :
    flatSplitAngle a.level a.width (a.coordinateFn ξ)=0 := by
  have hf : flatSplitHigh a.level a.width (a.coordinateFn ξ)≠0 := by
    simpa only [factor,hh,ite_true] using hn
  rcases ho with h | h
  · exact (hf (flatSplitHigh_eq_zero a.width_pos h)).elim
  · exact flatSplitAngle_high a.width_pos (by linarith [a.width_pos])

lemma angle_of_low (a : FlatPathCut d) (ξ : Ambient d)
    (hh : a.high=false) (hn : a.factor ξ≠0) (ho : a.OffTransition ξ) :
    flatSplitAngle a.level a.width (a.coordinateFn ξ)=Real.pi/2 := by
  have hf : flatSplitLow a.level a.width (a.coordinateFn ξ)≠0 := by
    simpa only [factor,hh,Bool.false_eq_true,ite_false] using hn
  rcases ho with h | h
  · exact flatSplitAngle_low a.width_pos (by linarith [a.width_pos])
  · exact (hf (flatSplitLow_eq_zero a.width_pos h)).elim

end FlatPathCut

namespace FlatSplitPath
variable {d : ℕ}

def RowAtOrigin (p : FlatSplitPath d) (σ : ℝ) (ξ : Ambient d) : Prop :=
  ∀ j,p.system.rotation ξ p.selected j=
    if j=p.program.originalColumn then σ else 0

lemma initial_rowAtOrigin (ξ : Ambient d) : (initial d).RowAtOrigin 1 ξ := by
  intro j
  cases j
  simp [system,initial,FlatSplitProgram.evaluate,
    FlatPartitionSystem.initial,FlatSplitProgram.originalColumn]

lemma step_rowAtOrigin (p : FlatSplitPath d) (a : FlatPathCut d) (σ : ℝ)
    (ξ : Ambient d) (hrow : p.RowAtOrigin σ ξ)
    (hn : a.factor ξ≠0) (ho : a.OffTransition ξ) :
    (p.step a).RowAtOrigin (σ*a.endpointSign) ξ := by
  intro j
  change (p.system.split p.selected a.level a.width a.width_pos
    a.coordinateFn a.coordinate_measurable).rotation ξ
      (if a.high then some p.selected else none) j=
        if j=some p.program.originalColumn then σ*a.endpointSign else 0
  cases ha : a.high
  · have hangle := a.angle_of_low ξ ha hn ho
    cases j with
    | none =>
      simp [
        FlatPartitionSystem.split_row_low_new,hangle]
    | some j =>
      simp only [ha,Bool.false_eq_true,ite_false,FlatPathCut.endpointSign,
        FlatPartitionSystem.split_row_low_old,hangle,Real.sin_pi_div_two,neg_mul,
        one_mul,mul_neg_one]
      convert! congr_arg Neg.neg (hrow j) using 1
      by_cases hj : j=p.program.originalColumn
      · subst j
        simp
      · have hs : (some j:Option (FlatPartitionIndex p.length))≠
            some p.program.originalColumn := fun h => hj (Option.some.inj h)
        simp only [ite_eq_right hj,ite_eq_right hs,neg_zero]
  · have hangle := a.angle_of_high ξ ha hn ho
    cases j with
    | none =>
      simp [
        FlatPartitionSystem.split_row_high_new,hangle]
    | some j =>
      simp only [ha,ite_true,FlatPathCut.endpointSign,
        FlatPartitionSystem.split_row_high_old,hangle,Real.cos_zero,one_mul,mul_one]
      convert! hrow j using 1
      by_cases hj : j=p.program.originalColumn
      · subst j
        simp
      · have hs : (some j:Option (FlatPartitionIndex p.length))≠
            some p.program.originalColumn := fun h => hj (Option.some.inj h)
        simp only [ite_eq_right hj,ite_eq_right hs]

theorem run_rowAtOrigin (p : FlatSplitPath d) (cuts : List (FlatPathCut d))
    (σ : ℝ) (ξ : Ambient d) (hrow : p.RowAtOrigin σ ξ)
    (hn : (p.run cuts).weight ξ≠0) (ho : ∀ a∈cuts,a.OffTransition ξ) :
    (p.run cuts).RowAtOrigin (σ*(cuts.map FlatPathCut.endpointSign).prod) ξ := by
  induction cuts generalizing p σ with
  | nil => simpa [run] using hrow
  | cons a cuts ih =>
    have hstep : (p.step a).weight ξ≠0 := by
      have hh := hn
      change ((p.step a).run cuts).weight ξ≠0 at hh
      rw [run_weight] at hh
      exact (mul_ne_zero_iff.mp hh).1
    have ha : a.factor ξ≠0 := by
      rw [step_weight] at hstep
      exact (mul_ne_zero_iff.mp hstep).2
    have hs := step_rowAtOrigin p a σ ξ hrow ha (ho a (by simp))
    have hh := ih (p.step a) (σ*a.endpointSign) hs hn
      (fun b hb => ho b (List.mem_cons_of_mem _ hb))
    simpa [run,List.map_cons,List.prod_cons,mul_assoc] using hh

theorem fromCuts_rowAtOrigin (cuts : List (FlatPathCut d)) (ξ : Ambient d)
    (hn : (fromCuts cuts).weight ξ≠0) (ho : ∀ a∈cuts,a.OffTransition ξ) :
    (fromCuts cuts).RowAtOrigin (cuts.map FlatPathCut.endpointSign).prod ξ := by
  simpa only [fromCuts,one_mul] using
    run_rowAtOrigin (initial d) cuts 1 ξ (initial_rowAtOrigin ξ) hn ho

theorem fromCuts_rows_eq (cuts : List (FlatPathCut d)) (ξ η : Ambient d)
    (hξ : (fromCuts cuts).weight ξ≠0) (hη : (fromCuts cuts).weight η≠0)
    (hoξ : ∀ a∈cuts,a.OffTransition ξ) (hoη : ∀ a∈cuts,a.OffTransition η)
    (j : FlatPartitionIndex (fromCuts cuts).length) :
    (fromCuts cuts).system.rotation ξ (fromCuts cuts).selected j=
      (fromCuts cuts).system.rotation η (fromCuts cuts).selected j := by
  rw [fromCuts_rowAtOrigin cuts ξ hξ hoξ j,fromCuts_rowAtOrigin cuts η hη hoη j]

end FlatSplitPath
end HighDimPolya

end
end

/-! ## The existing primary main weight is a partition output

The path passes the two signed low branches of each preceding coordinate,
then the optional positive low branch, the paired high cuts of the active
ray, and its final low cut. Its full evaluated program retains every
auxiliary input; the selected weight is exactly `primaryMainWeight`.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

def coordinateFlatPathCut {d : ℕ} (i : Fin d) (σ c δ : ℝ) (hδ : 0<δ)
    (high : Bool) : FlatPathCut d where
  level := c
  width := δ
  width_pos := hδ
  coordinateFn := fun ξ => σ*ξ i
  coordinate_measurable := measurable_const.mul (PiLp.continuous_apply 2 _ i).measurable
  high := high

def primaryPreviousCuts (J : ℕ) (ρ : ℝ) (hρ : 0<ρ) : List (FlatPathCut (J+1)) :=
  (List.ofFn fun i : Fin J =>
    [coordinateFlatPathCut i.castSucc 1 (3/40-ρ) (ρ/8) (by positivity) false,
      coordinateFlatPathCut i.castSucc (-1) (3/40-ρ) (ρ/8) (by positivity) false]).flatten

def primaryActiveCuts (J m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ) : List (FlatPathCut (J+1)) :=
  (List.ofFn fun k : Fin (m+1) =>
    [coordinateFlatPathCut (Fin.last J) σ (3/40+(k.val:ℝ)-ρ) (ρ/8) (by positivity) true,
      coordinateFlatPathCut (Fin.last J) σ (3/40+(k.val:ℝ)+ρ) (ρ/8) (by positivity) true]).flatten

def primaryMainCuts (J m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ) : List (FlatPathCut (J+1)) :=
  primaryPreviousCuts J ρ hρ ++
    (if σ=1 then [] else
      [coordinateFlatPathCut (Fin.last J) 1 (3/40-ρ) (ρ/8) (by positivity) false]) ++
    primaryActiveCuts J m ρ σ hρ ++
      [coordinateFlatPathCut (Fin.last J) σ (3/40+((m+1:ℕ):ℝ)-ρ)
        (ρ/8) (by positivity) false]

lemma primaryPreviousCuts_product (J : ℕ) (ρ : ℝ) (hρ : 0<ρ) (u : Ambient (J+1)) :
    ((primaryPreviousCuts J ρ hρ).map (fun a => a.factor u)).prod=
      primaryPreviousWeight J ρ u := by
  simp [primaryPreviousCuts,List.map_flatten,List.map_ofFn,
    List.prod_flatten,List.prod_ofFn,FlatPathCut.factor,coordinateFlatPathCut,
    primaryPreviousWeight,primaryRayLow]

lemma primaryActiveCuts_product (J m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ) (u : Ambient (J+1)) :
    ((primaryActiveCuts J m ρ σ hρ).map (fun a => a.factor u)).prod=
      ∏ k ∈ Finset.range (m+1),primaryRayHigh ρ k (σ*u (Fin.last J)) := by
  simp only [primaryActiveCuts,List.map_flatten,List.map_ofFn,
    List.prod_flatten,List.prod_ofFn,Function.comp_apply,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,FlatPathCut.factor,coordinateFlatPathCut,ite_true,mul_one]
  exact Fin.prod_univ_eq_prod_range
    (fun k => primaryRayHigh ρ k (σ*u (Fin.last J))) (m+1)

def primaryMainFlatPath (J m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ) : FlatSplitPath (J+1) :=
  FlatSplitPath.fromCuts (primaryMainCuts J m ρ σ hρ)

theorem primaryMainFlatPath_weight (J m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ) (u : Ambient (J+1)) :
    (primaryMainFlatPath J m ρ σ hρ).weight u=primaryMainWeight J m ρ σ u := by
  rw [primaryMainFlatPath,FlatSplitPath.fromCuts_weight]
  simp only [primaryMainCuts,List.map_append,List.prod_append,
    primaryPreviousCuts_product,primaryActiveCuts_product]
  by_cases hσ : σ=1 <;>
    simp [hσ,primaryMainWeight,FlatPathCut.factor,coordinateFlatPathCut,primaryRayLow]

theorem primaryMainFlatPath_inclusive_count (J m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ)
    (u : Ambient (J+1)) (q E : ℝ) :
    (∑ i,if E≤q*(primaryMainFlatPath J m ρ σ hρ).system.input u i^2 then 1 else 0 : ℕ)=
      ∑ i,if E≤q*(primaryMainFlatPath J m ρ σ hρ).system.output u i^2 then 1 else 0 :=
  (primaryMainFlatPath J m ρ σ hρ).system.inclusive_count u q E

theorem primaryMainFlatPath_support {J m : ℕ} {ρ σ : ℝ} (hρ : 0<ρ)
    (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1) {u : Ambient (J+1)}
    (hb : (primaryMainFlatPath J m ρ σ hρ).weight u≠0) :
    u∈primaryBandBox J m σ 0 := by
  rw [primaryMainFlatPath_weight] at hb
  exact primaryMainWeight_mem_band hρ hρ' hσ hb

end HighDimPolya

end
end

/-! ## Rotation entries are products of bounded scalar factors

The recursion follows every evaluated row, including all auxiliary
columns. Each entry uses at most the number of executed splits.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Matrix ContinuousLinearMap
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def flatRotationCosMask {d : ℕ} (c δ : ℝ) (x : Ambient d → ℝ) (hx : Measurable x) :
    EndpointUnitMask d :=
  EndpointUnitMask.ofReal (fun ξ => Real.cos (flatSplitAngle c δ (x ξ)))
    (Real.continuous_cos.measurable.comp
      ((contDiff_flatSplitAngle c δ (n := 0)).continuous.measurable.comp hx))
    (fun ξ => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (flatSplitAngle c δ (x ξ)))

def flatRotationSinMask {d : ℕ} (c δ : ℝ) (x : Ambient d → ℝ) (hx : Measurable x) :
    EndpointUnitMask d :=
  EndpointUnitMask.ofReal (fun ξ => Real.sin (flatSplitAngle c δ (x ξ)))
    (Real.continuous_sin.measurable.comp
      ((contDiff_flatSplitAngle c δ (n := 0)).continuous.measurable.comp hx))
    (fun ξ => by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (flatSplitAngle c δ (x ξ)))

namespace FlatPartitionSystem
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma split_row_unchanged_new (S : FlatPartitionSystem d ι) (k : ι)
    (c δ : ℝ) (hδ : 0<δ) (x : Ambient d → ℝ) (hx : Measurable x)
    (ξ : Ambient d) (i : ι) (hi : i≠k) :
    (S.split k c δ hδ x hx).rotation ξ (some i) none=0 := by
  simp [split,Matrix.mul_apply,partitionGivens,appendRotation,Fintype.sum_option,hi]

end FlatPartitionSystem

namespace FlatSplitProgram
variable {d n : ℕ}

def rowFactors : {n : ℕ} → (p : FlatSplitProgram d n) →
    FlatPartitionIndex n → FlatPartitionIndex n → List (EndpointUnitMask d)
  | _,.initial,_,_ => []
  | _,.split p k c δ _ x hx,some i,some j =>
      if i=k then flatRotationCosMask c δ x hx::p.rowFactors i j else p.rowFactors i j
  | _,.split _ k c δ _ x hx,some i,none =>
      if i=k then [flatRotationSinMask c δ x hx] else [EndpointUnitMask.zero]
  | _,.split p k c δ _ x hx,none,some j =>
      (flatRotationSinMask c δ x hx).neg::p.rowFactors k j
  | _,.split _ _ c δ _ x hx,none,none => [flatRotationCosMask c δ x hx]

theorem rowFactors_actual (p : FlatSplitProgram d n)
    (i j : FlatPartitionIndex n) (ξ : Ambient d) :
    (EndpointUnitMask.product (p.rowFactors i j)).weight ξ=(p.evaluate.rotation ξ i j:ℂ) := by
  induction p with
  | initial =>
    cases i
    cases j
    simp [rowFactors,EndpointUnitMask.product,EndpointUnitMask.one,evaluate,
      FlatPartitionSystem.initial]
  | @split n p k c δ hδ x hx ih =>
    cases i with
    | none =>
      cases j with
      | none =>
        simp only [rowFactors,EndpointUnitMask.product,EndpointUnitMask.mul,
          EndpointUnitMask.one,flatRotationCosMask,EndpointUnitMask.ofReal,mul_one,evaluate,
          FlatPartitionSystem.split_row_low_new]
      | some j =>
        simp only [rowFactors,EndpointUnitMask.product,EndpointUnitMask.mul,
          EndpointUnitMask.neg,flatRotationSinMask,EndpointUnitMask.ofReal,ih,evaluate,
          FlatPartitionSystem.split_row_low_old,Complex.ofReal_mul,Complex.ofReal_neg]
    | some i =>
      cases j with
      | none =>
        by_cases hi : i=k
        · subst i
          simp only [rowFactors,ite_true,EndpointUnitMask.product,EndpointUnitMask.mul,
            EndpointUnitMask.one,flatRotationSinMask,EndpointUnitMask.ofReal,mul_one,evaluate,
            FlatPartitionSystem.split_row_high_new]
        · simp only [rowFactors,ite_eq_right hi,EndpointUnitMask.product,EndpointUnitMask.mul,
            EndpointUnitMask.one,EndpointUnitMask.zero,zero_mul,evaluate,
            FlatPartitionSystem.split_row_unchanged_new _ _ _ _ _ _ _ _ _ hi,Complex.ofReal_zero]
      | some j =>
        by_cases hi : i=k
        · subst i
          simp only [rowFactors,ite_true,EndpointUnitMask.product,EndpointUnitMask.mul,
            flatRotationCosMask,EndpointUnitMask.ofReal,ih,evaluate,
            FlatPartitionSystem.split_row_high_old,Complex.ofReal_mul]
        · simp only [rowFactors,ite_eq_right hi,ih,evaluate,
            FlatPartitionSystem.split_row_unchanged _ _ _ _ _ _ _ _ _ hi]

theorem rowFactors_length_le (p : FlatSplitProgram d n) (i j : FlatPartitionIndex n) :
    (p.rowFactors i j).length ≤ n := by
  induction p with
  | initial => simp [rowFactors]
  | @split n p k c δ hδ x hx ih =>
    cases i <;> cases j
    · simp [rowFactors]
    · simpa only [rowFactors,List.length_cons] using Nat.succ_le_succ (ih k _)
    · simp only [rowFactors]
      split <;> simp
    · simp only [rowFactors]
      split
      · exact Nat.succ_le_succ (ih _ _)
      · exact (ih _ _).trans (Nat.le_succ _)

def rowDifferenceTerms (p : FlatSplitProgram d n) (i j : FlatPartitionIndex n) :=
  EndpointUnitMask.differenceTerms (p.rowFactors i j)

def rowMultiplier (p : FlatSplitProgram d n) (i j : FlatPartitionIndex n) :=
  (EndpointUnitMask.product (p.rowFactors i j)).multiplier

lemma rowMultiplier_actual (p : FlatSplitProgram d n) (i j : FlatPartitionIndex n)
    (u : Lp ℂ 2 (angularFrequencyMeasure d)) :
    (p.rowMultiplier i j u : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => (p.evaluate.rotation ξ i j:ℂ)*u ξ := by
  apply ((EndpointUnitMask.product (p.rowFactors i j)).multiplier_actual u).trans
  exact Filter.Eventually.of_forall fun ξ => by
    dsimp only
    rw [p.rowFactors_actual i j ξ]

theorem row_difference (p : FlatSplitProgram d n) (i j : FlatPartitionIndex n)
    (ξ η : Ambient d) :
    (p.evaluate.rotation η i j:ℂ)-(p.evaluate.rotation ξ i j:ℂ)=
      ((p.rowDifferenceTerms i j).map fun r => r.value ξ η).sum := by
  rw [← p.rowFactors_actual i j η,← p.rowFactors_actual i j ξ]
  exact EndpointUnitMask.product_difference _ ξ η

theorem row_position_difference (p : FlatSplitProgram d n) (i j : FlatPartitionIndex n)
    (P : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) :
    P.comp (EndpointUnitMask.product (p.rowFactors i j)).multiplier-
      (EndpointUnitMask.product (p.rowFactors i j)).multiplier.comp P=
        ((p.rowDifferenceTerms i j).map fun r => r.operator P).sum :=
  EndpointUnitMask.product_position_difference P _

theorem row_position_difference_traceNorm_le (p : FlatSplitProgram d n)
    (i j : FlatPartitionIndex n)
    (P : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) :
    extendedTraceNorm (P.comp (p.rowMultiplier i j)-(p.rowMultiplier i j).comp P) ≤
      ((p.rowDifferenceTerms i j).map fun r => extendedTraceNorm (r.operator P)).sum :=
  EndpointUnitMask.product_position_difference_traceNorm_le P _

theorem row_pair_difference (p : FlatSplitProgram d n) (i k : FlatPartitionIndex n)
    (ξ η : Ambient d) :
    (∑ j,(p.evaluate.rotation ξ i j:ℂ)*(p.evaluate.rotation η k j:ℂ))-
      (if i=k then 1 else 0 : ℂ)=
        ∑ j,(p.evaluate.rotation ξ i j:ℂ)*
          ((p.rowDifferenceTerms k j).map fun r => r.value ξ η).sum := by
  have hdot : (∑ j,(p.evaluate.rotation ξ i j:ℂ)*(p.evaluate.rotation ξ k j:ℂ))=
      (if i=k then 1 else 0 : ℂ) := by
    have hr : (∑ j,p.evaluate.rotation ξ i j*p.evaluate.rotation ξ k j)=
        if i=k then 1 else 0 := by
      have h := congr_fun (congr_fun (p.evaluate.orthogonal ξ) i) k
      simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using h
    have h := congrArg Complex.ofReal hr
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul,apply_ite,Complex.ofReal_one,
      Complex.ofReal_zero] using h
  rw [← hdot,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← p.row_difference k j ξ η]
  ring

theorem rowDifferenceTerms_length_le (p : FlatSplitProgram d n) (i j : FlatPartitionIndex n) :
    (p.rowDifferenceTerms i j).length ≤ n := by
  rw [rowDifferenceTerms,EndpointUnitMask.differenceTerms_length]
  exact p.rowFactors_length_le i j

theorem rowDifferenceTerms_total_le (p : FlatSplitProgram d n) (i : FlatPartitionIndex n) :
    (∑ j,(p.rowDifferenceTerms i j).length) ≤ n*(n+1) := by
  calc
    (∑ j,(p.rowDifferenceTerms i j).length) ≤ ∑ _ : FlatPartitionIndex n,n :=
      Finset.sum_le_sum fun j _ => p.rowDifferenceTerms_length_le i j
    _=n*(n+1) := by simp [flatPartitionIndex_card,mul_comm]

end FlatSplitProgram

namespace FlatSplitPath
variable {d : ℕ}

theorem fromCuts_rowTerms_total_le (cuts : List (FlatPathCut d)) :
    (∑ j,((fromCuts cuts).program.rowDifferenceTerms (fromCuts cuts).selected j).length) ≤
      cuts.length*(cuts.length+1) := by
  have h := (fromCuts cuts).program.rowDifferenceTerms_total_le (fromCuts cuts).selected
  have hn : (fromCuts cuts).length=cuts.length := by
    simpa only [fromCuts,initial,zero_add] using run_length (initial d) cuts
  simpa only [hn] using h

end FlatSplitPath

lemma primaryMainCuts_length_le (J m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ) :
    (primaryMainCuts J m ρ σ hρ).length ≤ 2*J+2*m+4 := by
  have hp : (primaryPreviousCuts J ρ hρ).length=2*J := by
    simp [primaryPreviousCuts,List.length_flatten,List.map_ofFn,List.sum_ofFn]
    omega
  have ha : (primaryActiveCuts J m ρ σ hρ).length=2*(m+1) := by
    simp [primaryActiveCuts,List.length_flatten,List.map_ofFn,List.sum_ofFn]
    omega
  unfold primaryMainCuts
  rw [List.length_append,List.length_append,List.length_append,hp,ha]
  by_cases hs : σ=1 <;> simp only [hs,ite_true,ite_false,List.length_nil,List.length_singleton]
  all_goals omega

theorem primaryMainFlatPath_rowTerms_total_le (J m : ℕ) (ρ σ : ℝ) (hρ : 0<ρ) :
    (∑ j,((primaryMainFlatPath J m ρ σ hρ).program.rowDifferenceTerms
      (primaryMainFlatPath J m ρ σ hρ).selected j).length) ≤
        (2*J+2*m+4)*(2*J+2*m+5) := by
  apply (FlatSplitPath.fromCuts_rowTerms_total_le (primaryMainCuts J m ρ σ hρ)).trans
  have h := primaryMainCuts_length_le J m ρ σ hρ
  exact (Nat.mul_le_mul h (Nat.succ_le_succ h)).trans_eq (by
    simp only [Nat.succ_eq_add_one])

end HighDimPolya

end
end

/-! ## The signed rotation factors in the two-primary trace bound

Both signs of every coordinate and all four rotation entries are covered.
The fixed constant does not contain thresholds, primary labels, the
dimension, the domain, or endpoint multipliers.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primaryRotationTraceConstant (t : ℝ) (M : ℕ) (S c δ : ℝ)
    (hc : 0<c) (hδ : 0<δ) : ℝ :=
  ∑ ε : Bool,∑ p : Fin 2,∑ q : Fin 2,primaryPrimitiveTraceConstant t M S c hc
    (signedFlatRotationDerivativeSchwartz ε 0 δ hδ p q)

lemma primaryRotationTraceConstant_nonneg (t : ℝ) (M : ℕ) (S c δ : ℝ)
    (hc : 0<c) (hδ : 0<δ) : 0 ≤ primaryRotationTraceConstant t M S c δ hc hδ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => primaryPrimitiveTraceConstant_nonneg t M S c hc _

lemma primaryRotationTraceConstant_entry_le (t : ℝ) (M : ℕ) (S c δ : ℝ)
    (hc : 0<c) (hδ : 0<δ) (ε : Bool) (p q : Fin 2) :
    primaryPrimitiveTraceConstant t M S c hc
      (signedFlatRotationDerivativeSchwartz ε 0 δ hδ p q) ≤
        primaryRotationTraceConstant t M S c δ hc hδ := by
  let A := fun (ε : Bool) (p q : Fin 2) => primaryPrimitiveTraceConstant t M S c hc
    (signedFlatRotationDerivativeSchwartz ε 0 δ hδ p q)
  have hA : ∀ ε p q,0 ≤ A ε p q := fun ε p q =>
    primaryPrimitiveTraceConstant_nonneg t M S c hc _
  change A ε p q ≤ ∑ ε,∑ p,∑ q,A ε p q
  calc
    A ε p q ≤ ∑ q,A ε p q :=
      Finset.single_le_sum (fun q _ => hA ε p q) (Finset.mem_univ q)
    _ ≤ ∑ p,∑ q,A ε p q :=
      Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun q _ => hA ε p q)
        (Finset.mem_univ p)
    _ ≤ ∑ ε,∑ p,∑ q,A ε p q :=
      Finset.single_le_sum (fun ε _ => Finset.sum_nonneg fun p _ =>
        Finset.sum_nonneg fun q _ => hA ε p q) (Finset.mem_univ ε)

variable {n K J L b m : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (hJ : 4*(J+3)≤(n+K)+1) (hL : 4*(L+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
  (h : Fin (L+1) → Fin ((n+K)+1)) (hh : Function.Injective h)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (ρ σ σ' : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  (hσ : σ=1 ∨ σ=-1) (hσ' : σ'=1 ∨ σ'=-1)
  (i : Fin ((n+K)+1)) (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryShiftRotation_global_traceNorm
    (ε : Bool) (b₀ δ : ℝ) (hδ : 0<δ) (p q : Fin 2)
    (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    extendedTraceNorm (primaryShiftMaskedSmoothCommutator (b := b) (m := m) hK t R M hR
      hscale hd e he g h a ha S hS hsum ρ σ σ' i φ ψ (signedFlatRotationEntry ε b₀ δ p q)
        (contDiff_signedFlatRotationEntry ε b₀ δ p q (n := 0)).continuous
        (fun s => signedFlatRotationEntry_norm_le_one ε b₀ δ s p q) Ω hf) ≤
      ENNReal.ofReal (radialWeylDensity ((n+K)+1)*primaryRotationTraceConstant t M S c δ hc hδ*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*
          (∫ x,|smoothHeatGradient Ω x i|)) := by
  have ht := primaryShiftPrimitive_global_traceNorm (b := b) (m := m) hn hK t R M hR
    hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
    (signedFlatRotationEntry ε b₀ δ p q)
    (contDiff_signedFlatRotationEntry ε b₀ δ p q (n := 0)).continuous
    (fun s => signedFlatRotationEntry_norm_le_one ε b₀ δ s p q)
    (signedFlatRotationDerivativeSchwartz ε b₀ δ hδ p q)
    (signedFlatRotationDerivativeSchwartz_hasDerivAt ε b₀ δ hδ p q) φ ψ Ω hs hf
  have heq : primaryPrimitiveTraceConstant t M S c hc
      (signedFlatRotationDerivativeSchwartz ε b₀ δ hδ p q)=
      primaryPrimitiveTraceConstant t M S c hc
        (signedFlatRotationDerivativeSchwartz ε 0 δ hδ p q) := by
    unfold primaryPrimitiveTraceConstant
    rw [signedFlatRotationDerivativeSchwartz_fourier_mass]
  rw [heq] at ht
  apply ht.trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => abs_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  exact mul_le_mul_of_nonneg_left (primaryRotationTraceConstant_entry_le t M S c δ hc hδ ε p q)
    (radialWeylDensity_pos (d := (n+K)+1) (by omega)).le

/-- This is the Γ-weighted smooth position product with both original
primary weights. It is not a substitute for a Dirichlet operator. -/
def primaryShiftSmoothPositionProduct
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤) :
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) :=
  let f := sourceShiftMajorantSqrtL2 hK t R M hR hd e he a ha S hS hsum hscale
  (primaryBandMainMultiplier g b ρ σ).comp
    (((smoothHeatPositionData Ω hf).fourierProduct f f).comp (primaryBandMainMultiplier h m ρ σ'))

def coordinateRotationMask {d : ℕ} (i : Fin d) (ε : Bool) (b₀ δ : ℝ) (p q : Fin 2) :
    EndpointUnitMask d :=
  EndpointUnitMask.ofReal (fun ξ => signedFlatRotationEntry ε b₀ δ p q (ξ i))
    ((contDiff_signedFlatRotationEntry ε b₀ δ p q (n := 0)).continuous.measurable.comp
      (PiLp.continuous_apply 2 _ i).measurable)
    (fun ξ => signedFlatRotationEntry_norm_le_one ε b₀ δ (ξ i) p q)

lemma coordinateRotationMask_multiplier (ε : Bool) (b₀ δ : ℝ) (p q : Fin 2) :
    (coordinateRotationMask i ε b₀ δ p q).multiplier=
      boundedMultiplier (angularFrequencyMeasure ((n+K)+1))
        (coordinateRealUnitClass i (signedFlatRotationEntry ε b₀ δ p q)
          (contDiff_signedFlatRotationEntry ε b₀ δ p q (n := 0)).continuous
          (fun s => signedFlatRotationEntry_norm_le_one ε b₀ δ s p q)) := rfl

lemma primaryShiftRotation_endpoint_operator
    (ε : Bool) (b₀ δ : ℝ) (p q : Fin 2)
    (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤) :
    EndpointDifferenceTerm.operator
      (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
        g h a ha S hS hsum ρ σ σ' Ω hf) ⟨φ,coordinateRotationMask i ε b₀ δ p q,ψ⟩=
      -(primaryShiftMaskedSmoothCommutator (b := b) (m := m) hK t R M hR hscale hd
        e he g h a ha S hS hsum ρ σ σ' i φ ψ.conjugate
        (signedFlatRotationEntry ε b₀ δ p q)
        (contDiff_signedFlatRotationEntry ε b₀ δ p q (n := 0)).continuous
        (fun s => signedFlatRotationEntry_norm_le_one ε b₀ δ s p q) Ω hf) := by
  let Z := (coordinateRotationMask i ε b₀ δ p q).multiplier
  let X := primaryBandMainMultiplier g b ρ σ
  let Y := primaryBandMainMultiplier h m ρ σ'
  let f := sourceShiftMajorantSqrtL2 hK t R M hR hd e he a ha S hS hsum hscale
  let P := (smoothHeatPositionData Ω hf).fourierProduct f f
  have hX : Z.comp X=X.comp Z := boundedMultiplier_comp_comm _ _ _
  have hY : Z.comp Y=Y.comp Z := boundedMultiplier_comp_comm _ _ _
  have hXu (u) := congrArg (fun T : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) => T u) hX
  have hYu (u) := congrArg (fun T : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) => T u) hY
  change ∀ u,Z (X u)=X (Z u) at hXu
  change ∀ u,Z (Y u)=Y (Z u) at hYu
  rw [primaryShiftMaskedSmoothCommutator,EndpointUnitMask.multiplier_conjugate,
    adjoint_adjoint]
  simp only [EndpointDifferenceTerm.operator,primaryShiftSmoothPositionProduct,
    primaryShiftSmoothCommutator,actualShiftSmoothCommutator]
  rw [← coordinateRotationMask_multiplier]
  apply ContinuousLinearMap.ext
  intro u
  simp only [comp_apply,sub_apply,neg_apply]
  change φ.multiplier (X (P (Y (Z (ψ.multiplier u))))-Z (X (P (Y (ψ.multiplier u)))))=
    -(φ.multiplier (X (Z (P (Y (ψ.multiplier u)))-P (Z (Y (ψ.multiplier u))))))
  rw [hXu,hYu]
  simp only [map_sub]
  abel

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryShiftRotation_endpoint_traceNorm
    (ε : Bool) (b₀ δ : ℝ) (hδ : 0<δ) (p q : Fin 2)
    (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    extendedTraceNorm (EndpointDifferenceTerm.operator
      (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
        g h a ha S hS hsum ρ σ σ' Ω hf) ⟨φ,coordinateRotationMask i ε b₀ δ p q,ψ⟩) ≤
      ENNReal.ofReal (radialWeylDensity ((n+K)+1)*primaryRotationTraceConstant t M S c δ hc hδ*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*
          (∫ x,|smoothHeatGradient Ω x i|)) := by
  rw [primaryShiftRotation_endpoint_operator,extendedTraceNorm_neg]
  exact primaryShiftRotation_global_traceNorm (b := b) (m := m) hn hK t R M hR hscale
    hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
    ε b₀ δ hδ p q φ ψ.conjugate Ω hs hf

end HighDimPolya

end
end

/-! ## Two-primary exponential trace estimate

The constant is chosen before the dimension, primary labels, coordinate,
exponential parameter and domain. The estimate is linear in the absolute
exponential parameter and is proved for arbitrary bounded endpoints.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primaryExponentialTraceConstant (t : ℝ) (M : ℕ) (S c : ℝ) (hc : 0<c) : ℝ :=
  ((2*Real.pi)/Real.sqrt Real.pi)*primaryShiftMajorantSliceConstant t M S*
    (‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖)

lemma primaryExponentialTraceConstant_nonneg (t : ℝ) (M : ℕ) (S c : ℝ) (hc : 0<c) :
    0 ≤ primaryExponentialTraceConstant t M S c hc := by
  unfold primaryExponentialTraceConstant
  positivity [primaryShiftMajorantSliceConstant_nonneg t M S]

variable {n K J L b m : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (hJ : 4*(J+3)≤(n+K)+1) (hL : 4*(L+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
  (h : Fin (L+1) → Fin ((n+K)+1)) (hh : Function.Injective h)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (ρ σ σ' : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  (hσ : σ=1 ∨ σ=-1) (hσ' : σ'=1 ∨ σ'=-1)
  (i : Fin ((n+K)+1)) (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)

theorem primaryExponentialLine_masked_traceNorm
    (τ : ℝ) (x y : Ambient (n+K)) (φ ψ : EndpointUnitMask ((n+K)+1))
    (σu : Lp ℂ ⊤ (volume : Measure (Ambient 1))) (u du : ℝ → ℂ)
    (hσu : (σu : Ambient 1 → ℂ)=ᵐ[volume] fun z => u (z 0))
    (hu : Integrable u) (hdu : Integrable du) (hderiv : ∀ s,HasDerivAt u (du s) s) :
    extendedTraceNorm (φ.multiplier.comp
      ((liftedSmoothPositionCommutator
        (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hJ
          e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall x)
        (primaryShiftMajorantCoordinateWeight (b := m) hn hK t R M hR hscale hd hL
          e he h hh a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y) i i
        (lineGaussianClass c hc) (lineGaussianClass c hc) (lineExponentialClass τ) σu).comp
          (adjoint ψ.multiplier))) ≤
      ENNReal.ofReal (radialWeylDensity ((n+K)+1)*primaryExponentialTraceConstant t M S c hc*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*|τ| * (∫ s,‖du s‖)) := by
  have ht := liftedSmoothPositionExponential_masked_traceNorm_le
    (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hJ
      e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall x)
    (primaryShiftMajorantCoordinateWeight (b := m) hn hK t R M hR hscale hd hL
      e he h hh a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y) i i φ ψ _ _ _ _
    (lineGaussianClass_eq_L2 c hc) (lineGaussianClass_eq_L2 c hc)
    τ σu u du hσu hu hdu hderiv
  rw [primaryShiftMajorantCoordinateWeight_bound,primaryShiftMajorantCoordinateWeight_bound] at ht
  apply ht.trans_eq
  congr 1
  let D := |τ| * ‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖
  change (Real.sqrt (angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S)*
    Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16))*
      (Real.sqrt (angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S)*
        Real.exp (-(L:ℝ)/8-(m:ℝ)^2/16))*D*(∫ s,‖du s‖)=_
  have hexp : Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16)*Real.exp (-(L:ℝ)/8-(m:ℝ)^2/16)=
      Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16) := by
    rw [← Real.exp_add]; congr 1; ring
  have hs := Real.sq_sqrt (mul_nonneg (angularSliceDensity_nonneg (d := (n+K)+1) (by omega))
    (primaryShiftMajorantSliceConstant_nonneg t M S))
  change _=radialWeylDensity ((n+K)+1)*
    (((2*Real.pi)/Real.sqrt Real.pi)*primaryShiftMajorantSliceConstant t M S*
      (‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖))*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*|τ| * (∫ s,‖du s‖)
  dsimp only [angularSliceDensity] at hs ⊢
  dsimp only [D]
  linear_combination (|τ| * ‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖)*(∫ s,‖du s‖)*
    (Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16)*Real.exp (-(L:ℝ)/8-(m:ℝ)^2/16))*hs+
    (radialWeylDensity ((n+K)+1)*((2*Real.pi)/Real.sqrt Real.pi)*
      primaryShiftMajorantSliceConstant t M S*(|τ| * ‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖)*
        (∫ s,‖du s‖))*hexp

def primaryShiftMaskedExponentialCommutator
    (τ : ℝ) (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤) :
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) :=
  φ.multiplier.comp ((primaryShiftComplexSmoothCommutator (b := b) (m := m) hK t R M
    hR hscale hd e he g h a ha S hS hsum ρ σ σ' (coordinateExponentialMask i τ).linfty Ω hf).comp
      (adjoint ψ.multiplier))

theorem primaryExponentialHeatLine_masked_traceNorm
    (τ : ℝ) (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    ∀ᵐ y ∂volume,
    extendedTraceNorm (φ.multiplier.comp
      ((primaryShiftComplexSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale
        hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
          (lineExponentialClass τ) y (smoothHeatLineClass Ω hf i y)).comp
            (adjoint ψ.multiplier))) ≤
      ENNReal.ofReal (radialWeylDensity ((n+K)+1)*primaryExponentialTraceConstant t M S c hc*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*|τ| *
          (∫ s,‖smoothHeatLineDerivative Ω i y s‖)) := by
  filter_upwards [smoothHeatLine_integrable_ae hs hf i] with y hy
  exact primaryExponentialLine_masked_traceNorm (b := b) (m := m) hn hK t R M hR hscale hd hJ hL
    e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall τ y y φ ψ
    (smoothHeatLineClass Ω hf i y) _ _ (smoothHeatLineClass_actual Ω hf i y)
    hy.1 hy.2 (smoothHeatLine_hasDerivAt hf i y)

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryShiftExponential_global_traceNorm
    (τ : ℝ) (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    extendedTraceNorm (primaryShiftMaskedExponentialCommutator (b := b) (m := m) hK t R M
      hR hscale hd e he g h a ha S hS hsum ρ σ σ' i τ φ ψ Ω hf) ≤
      ENNReal.ofReal (radialWeylDensity ((n+K)+1)*primaryExponentialTraceConstant t M S c hc*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*|τ| *
          (∫ x,|smoothHeatGradient Ω x i|)) := by
  let T := primaryShiftMaskedExponentialCommutator (b := b) (m := m) hK t R M
    hR hscale hd e he g h a ha S hS hsum ρ σ σ' i τ φ ψ Ω hf
  let D := fun y : Ambient (n+K) => φ.multiplier.comp
    ((primaryShiftComplexSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale
      hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
        (lineExponentialClass τ) y (smoothHeatLineClass Ω hf i y)).comp (adjoint ψ.multiplier))
  let C := radialWeylDensity ((n+K)+1)*primaryExponentialTraceConstant t M S c hc*
    Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*|τ|
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity [radialWeylDensity_pos (d := (n+K)+1) (by omega),
      primaryExponentialTraceConstant_nonneg t M S c hc]
  let B := fun y : Ambient (n+K) => C*(∫ s,‖smoothHeatLineDerivative Ω i y s‖)
  have hB : ∀ y,0 ≤ B y := fun y => mul_nonneg hC (integral_nonneg fun _ => norm_nonneg _)
  have hBi : Integrable B :=
    (smoothHeatLineDerivative_joint_integrable hs hf i).norm.integral_prod_right.const_mul _
  have htrace := primaryExponentialHeatLine_masked_traceNorm (b := b) (m := m) hn hK t R M hR hscale
    hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall τ φ ψ Ω hs hf
  change ∀ᵐ y ∂volume,extendedTraceNorm (D y) ≤ ENNReal.ofReal (B y) at htrace
  have hidentity (u v) : ⟪v,T u⟫_ℂ=∫ y,⟪v,D y u⟫_ℂ := by
    dsimp only [T,D,primaryShiftMaskedExponentialCommutator,comp_apply]
    rw [← adjoint_inner_left φ.multiplier,
      primaryShiftComplexSmoothCommutator_transverse_inner (b := b) (m := m) hn hK t R M
        hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
        i c hc hsmall (lineExponentialClass τ) (coordinateExponentialMask i τ).linfty
        (fun s => Complex.exp ((τ*s:ℝ)*Complex.I)) (lineExponentialClass_coeFn τ)
        (coordinateExponentialMask i τ).linfty_actual]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      dsimp only
      rw [adjoint_inner_left]
  have hint (u v) : Integrable (fun y => ⟪v,D y u⟫_ℂ) := by
    have hi := primaryShiftComplexSmoothLineCommutator_inner_integrable (b := b) (m := m)
      hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
      i c hc hsmall (lineExponentialClass τ) (coordinateExponentialMask i τ).linfty
      (fun s => Complex.exp ((τ*s:ℝ)*Complex.I)) (lineExponentialClass_coeFn τ)
      (coordinateExponentialMask i τ).linfty_actual Ω hf
      (adjoint ψ.multiplier u) (adjoint φ.multiplier v)
    apply hi.congr
    exact Filter.Eventually.of_forall fun y => by
      dsimp only [D,comp_apply]
      rw [adjoint_inner_left]
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro k v hv w hw
  apply ENNReal.ofReal_le_ofReal
  have hfinite : ∀ᵐ y ∂volume,(∑ r : Fin k,‖⟪w r,D y (v r)⟫_ℂ‖) ≤ B y := by
    filter_upwards [htrace] with y hy
    have ht := (finite_orthonormal_trace_le (D y) hv hw).trans hy
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    change (ENNReal.ofReal (∑ r : Fin k,‖⟪w r,D y (v r)⟫_ℂ‖)).toReal ≤
      (ENNReal.ofReal (B y)).toReal at hr
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      ENNReal.toReal_ofReal (hB y)] using hr
  calc
    (∑ r : Fin k,‖⟪w r,T (v r)⟫_ℂ‖) ≤ ∑ r : Fin k,∫ y,‖⟪w r,D y (v r)⟫_ℂ‖ := by
      apply Finset.sum_le_sum
      intro r _
      rw [hidentity]
      exact norm_integral_le_integral_norm _
    _=∫ y,∑ r : Fin k,‖⟪w r,D y (v r)⟫_ℂ‖ := by
      rw [integral_finsetSum _ (fun r _ => (hint (v r) (w r)).norm)]
    _ ≤ ∫ y,B y := integral_mono_ae
      (integrable_finsetSum _ (fun r _ => (hint (v r) (w r)).norm)) hBi hfinite
    _=_ := by
      dsimp only [B]
      rw [integral_const_mul,smoothHeatLineDerivative_L1_identity hs hf i]

lemma primaryShiftExponential_endpoint_operator
    (τ : ℝ) (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤) :
    EndpointDifferenceTerm.operator
      (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
        g h a ha S hS hsum ρ σ σ' Ω hf) ⟨φ,coordinateExponentialMask i τ,ψ⟩=
      -(primaryShiftMaskedExponentialCommutator (b := b) (m := m) hK t R M hR hscale hd
        e he g h a ha S hS hsum ρ σ σ' i τ φ ψ.conjugate Ω hf) := by
  let Z := (coordinateExponentialMask i τ).multiplier
  let X := primaryBandMainMultiplier g b ρ σ
  let Y := primaryBandMainMultiplier h m ρ σ'
  let f := sourceShiftMajorantSqrtL2 hK t R M hR hd e he a ha S hS hsum hscale
  let P := (smoothHeatPositionData Ω hf).fourierProduct f f
  have hXu (u) := congrArg (fun T : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) => T u)
      (boundedMultiplier_comp_comm _ (coordinateExponentialMask i τ).linfty (primaryBandMainClass g b ρ σ))
  have hYu (u) := congrArg (fun T : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) => T u)
      (boundedMultiplier_comp_comm _ (coordinateExponentialMask i τ).linfty (primaryBandMainClass h m ρ σ'))
  change ∀ u,Z (X u)=X (Z u) at hXu
  change ∀ u,Z (Y u)=Y (Z u) at hYu
  rw [primaryShiftMaskedExponentialCommutator,EndpointUnitMask.multiplier_conjugate,adjoint_adjoint]
  simp only [EndpointDifferenceTerm.operator,primaryShiftSmoothPositionProduct,
    primaryShiftComplexSmoothCommutator,actualShiftComplexSmoothCommutator]
  apply ContinuousLinearMap.ext
  intro u
  simp only [comp_apply,sub_apply,neg_apply]
  change φ.multiplier (X (P (Y (Z (ψ.multiplier u))))-Z (X (P (Y (ψ.multiplier u)))))=
    -(φ.multiplier (X (Z (P (Y (ψ.multiplier u)))-P (Z (Y (ψ.multiplier u))))))
  rw [hXu,hYu]
  simp only [map_sub]
  abel

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryShiftExponential_endpoint_traceNorm
    (τ : ℝ) (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    extendedTraceNorm (EndpointDifferenceTerm.operator
      (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
        g h a ha S hS hsum ρ σ σ' Ω hf) ⟨φ,coordinateExponentialMask i τ,ψ⟩) ≤
      ENNReal.ofReal (radialWeylDensity ((n+K)+1)*primaryExponentialTraceConstant t M S c hc*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*|τ| *
          (∫ x,|smoothHeatGradient Ω x i|)) := by
  rw [primaryShiftExponential_endpoint_operator,extendedTraceNorm_neg]
  exact primaryShiftExponential_global_traceNorm (b := b) (m := m) hn hK t R M hR hscale
    hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
    τ φ ψ.conjugate Ω hs hf

end HighDimPolya

end
end

/-! ## Coordinate factors in every row of a coordinate split program

The predicate checks the existing program's literal cuts. It does not
provide a trace bound or replace the evaluated rotation.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def IsCoordinateRotationFactor {d : ℕ} (δ : ℝ) (a : EndpointUnitMask d) : Prop :=
  (∀ ξ,a.weight ξ=0) ∨
    ∃ i : Fin d,∃ ε : Bool,∃ b : ℝ,∃ p q : Fin 2,
      ∀ ξ,a.weight ξ=(coordinateRotationMask i ε b δ p q).weight ξ

lemma zero_isCoordinateRotationFactor {d : ℕ} (δ : ℝ) :
    IsCoordinateRotationFactor δ (EndpointUnitMask.zero : EndpointUnitMask d) :=
  Or.inl fun _ => rfl

lemma cos_isCoordinateRotationFactor {d : ℕ} (δ b : ℝ)
    (x : Ambient d → ℝ) (hx : Measurable x)
    (i : Fin d) (ε : Bool) (he : x=fun ξ => flatRotationCoordinateSign ε*ξ i) :
    IsCoordinateRotationFactor δ (flatRotationCosMask b δ x hx) := by
  refine Or.inr ⟨i,ε,b,0,0,?_⟩
  intro ξ
  dsimp only [flatRotationCosMask,coordinateRotationMask,EndpointUnitMask.ofReal,
    signedFlatRotationEntry]
  rw [he]
  simp [flatSplitRotation]

lemma sin_isCoordinateRotationFactor {d : ℕ} (δ b : ℝ)
    (x : Ambient d → ℝ) (hx : Measurable x)
    (i : Fin d) (ε : Bool) (he : x=fun ξ => flatRotationCoordinateSign ε*ξ i) :
    IsCoordinateRotationFactor δ (flatRotationSinMask b δ x hx) := by
  refine Or.inr ⟨i,ε,b,0,1,?_⟩
  intro ξ
  dsimp only [flatRotationSinMask,coordinateRotationMask,EndpointUnitMask.ofReal,
    signedFlatRotationEntry]
  rw [he]
  simp [flatSplitRotation]

lemma negSin_isCoordinateRotationFactor {d : ℕ} (δ b : ℝ)
    (x : Ambient d → ℝ) (hx : Measurable x)
    (i : Fin d) (ε : Bool) (he : x=fun ξ => flatRotationCoordinateSign ε*ξ i) :
    IsCoordinateRotationFactor δ (flatRotationSinMask b δ x hx).neg := by
  refine Or.inr ⟨i,ε,b,1,0,?_⟩
  intro ξ
  dsimp only [flatRotationSinMask,coordinateRotationMask,EndpointUnitMask.ofReal,
    EndpointUnitMask.neg,signedFlatRotationEntry]
  rw [he]
  simp [flatSplitRotation]

namespace FlatSplitProgram
variable {d n : ℕ}

def UsesCoordinateSplits (δ : ℝ) : {n : ℕ} → FlatSplitProgram d n → Prop
  | _,.initial => True
  | _,.split p _ _ width _ x _ =>
      p.UsesCoordinateSplits δ ∧ width=δ ∧
        ∃ i : Fin d,∃ ε : Bool,x=fun ξ => flatRotationCoordinateSign ε*ξ i

theorem rowFactors_coordinate (p : FlatSplitProgram d n) (δ : ℝ)
    (hp : p.UsesCoordinateSplits δ) (i j : FlatPartitionIndex n) :
    ∀ a∈p.rowFactors i j,IsCoordinateRotationFactor δ a := by
  induction p with
  | initial => simp [rowFactors]
  | @split n p k b width hwidth x hx ih =>
    rcases hp with ⟨hp,hw,z,ε,he⟩
    subst width
    have hcos := cos_isCoordinateRotationFactor δ b x hx z ε he
    have hsin := sin_isCoordinateRotationFactor δ b x hx z ε he
    have hneg := negSin_isCoordinateRotationFactor δ b x hx z ε he
    cases i with
    | none =>
      cases j with
      | none => simpa only [rowFactors,List.mem_singleton] using
          (fun a (ha : a=flatRotationCosMask b δ x hx) => ha ▸ hcos)
      | some j =>
        simp only [rowFactors,List.mem_cons]
        intro a ha
        rcases ha with rfl | ha
        · exact hneg
        · exact ih hp k j a ha
    | some i =>
      cases j with
      | none =>
        by_cases hi : i=k
        · simp only [rowFactors,hi,ite_true,List.mem_singleton]
          intro a ha
          subst a
          exact hsin
        · simp only [rowFactors,ite_eq_right hi,List.mem_singleton]
          intro a ha
          subst a
          exact zero_isCoordinateRotationFactor δ
      | some j =>
        by_cases hi : i=k
        · subst i
          simp only [rowFactors,ite_true,List.mem_cons]
          intro a ha
          rcases ha with rfl | ha
          · exact hcos
          · exact ih hp k j a ha
        · simpa only [rowFactors,ite_eq_right hi] using ih hp i j

end FlatSplitProgram

namespace EndpointUnitMask
variable {d : ℕ}

lemma differenceTerms_active_mem (as : List (EndpointUnitMask d))
    (r : EndpointDifferenceTerm d) (hr : r∈differenceTerms as) : r.active∈as := by
  induction as generalizing r with
  | nil => simp [differenceTerms] at hr
  | cons a as ih =>
    simp only [differenceTerms,List.mem_cons,List.mem_map] at hr
    rcases hr with rfl | ⟨s,hs,rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih s hs)

end EndpointUnitMask

namespace FlatSplitPath
variable {d : ℕ}

lemma step_usesCoordinateSplits (p : FlatSplitPath d) (δ : ℝ)
    (hp : p.program.UsesCoordinateSplits δ) (a : FlatPathCut d)
    (hw : a.width=δ)
    (hx : ∃ i : Fin d,∃ ε : Bool,a.coordinateFn=fun ξ => flatRotationCoordinateSign ε*ξ i) :
    (p.step a).program.UsesCoordinateSplits δ :=
  ⟨hp,hw,hx⟩

lemma run_usesCoordinateSplits (p : FlatSplitPath d) (δ : ℝ)
    (hp : p.program.UsesCoordinateSplits δ) (cuts : List (FlatPathCut d))
    (hcuts : ∀ a∈cuts,a.width=δ ∧
      ∃ i : Fin d,∃ ε : Bool,a.coordinateFn=fun ξ => flatRotationCoordinateSign ε*ξ i) :
    (p.run cuts).program.UsesCoordinateSplits δ := by
  induction cuts generalizing p with
  | nil => exact hp
  | cons a cuts ih =>
    have ha := hcuts a (List.mem_cons_self)
    exact ih (p.step a) (step_usesCoordinateSplits p δ hp a ha.1 ha.2)
      (fun b hb => hcuts b (List.mem_cons_of_mem _ hb))

lemma fromCuts_usesCoordinateSplits (δ : ℝ) (cuts : List (FlatPathCut d))
    (hcuts : ∀ a∈cuts,a.width=δ ∧
      ∃ i : Fin d,∃ ε : Bool,a.coordinateFn=fun ξ => flatRotationCoordinateSign ε*ξ i) :
    (fromCuts cuts).program.UsesCoordinateSplits δ :=
  run_usesCoordinateSplits (initial d) δ trivial cuts hcuts

end FlatSplitPath
end HighDimPolya

end
end

/-! ## Row products have deterministic coordinate trace coefficients

The coefficients are chosen before the domain. Each active factor comes
from the existing evaluated split program. The total coefficient mass
uses its actual path length, rather than an assumed row trace bound.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace EndpointUnitMask
variable {d : ℕ}

lemma multiplier_eq_of_weight_eq (a b : EndpointUnitMask d)
    (h : ∀ ξ,a.weight ξ=b.weight ξ) : a.multiplier=b.multiplier := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [a.multiplier_actual u,b.multiplier_actual u] with ξ ha hb
  rw [ha,hb,h]

lemma multiplier_zero : (zero : EndpointUnitMask d).multiplier=0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [(zero : EndpointUnitMask d).multiplier_actual u,
    (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := angularFrequencyMeasure d))] with ξ h h₀
  change (zero : EndpointUnitMask d).multiplier u ξ=(0 : Lp ℂ 2 (angularFrequencyMeasure d)) ξ
  rw [h,h₀]
  simp [zero]

end EndpointUnitMask

namespace EndpointDifferenceTerm
variable {d : ℕ}

def masked (φ ψ : EndpointUnitMask d) (r : EndpointDifferenceTerm d) :
    EndpointDifferenceTerm d :=
  ⟨φ.mul r.left,r.active,r.right.mul ψ⟩

lemma masked_operator (φ ψ : EndpointUnitMask d) (r : EndpointDifferenceTerm d)
    (T : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) :
    (r.masked φ ψ).operator T=φ.multiplier.comp ((r.operator T).comp ψ.multiplier) := by
  simp only [masked,operator,EndpointUnitMask.multiplier_mul]
  apply ContinuousLinearMap.ext
  intro u
  rfl

end EndpointDifferenceTerm

def primaryCoordinateGradientCost {d : ℕ} (Ω : Set (Ambient d)) (β : Fin d → ℝ) : ℝ :=
  ∑ i,β i*(∫ x,|smoothHeatGradient Ω x i|)

lemma primaryCoordinateGradientCost_nonneg {d : ℕ} (Ω : Set (Ambient d))
    (β : Fin d → ℝ) (hβ : ∀ i,0 ≤ β i) : 0 ≤ primaryCoordinateGradientCost Ω β :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hβ i) (integral_nonneg fun _ => abs_nonneg _)

lemma primaryCoordinateGradientCost_add {d : ℕ} (Ω : Set (Ambient d)) (β γ : Fin d → ℝ) :
    primaryCoordinateGradientCost Ω (fun i => β i+γ i)=
      primaryCoordinateGradientCost Ω β+primaryCoordinateGradientCost Ω γ := by
  simp only [primaryCoordinateGradientCost,add_mul,Finset.sum_add_distrib]

variable {n K J L b m : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (hJ : 4*(J+3)≤(n+K)+1) (hL : 4*(L+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
  (h : Fin (L+1) → Fin ((n+K)+1)) (hh : Function.Injective h)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (ρ σ σ' : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  (hσ : σ=1 ∨ σ=-1) (hσ' : σ'=1 ∨ σ'=-1)
  (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)
  (δ : ℝ) (hδ : 0<δ)

def primaryCoordinateTraceMass : ℝ :=
  radialWeylDensity ((n+K)+1)*primaryRotationTraceConstant t M S c δ hc hδ*
    Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)

lemma primaryCoordinateTraceMass_nonneg :
    0 ≤ primaryCoordinateTraceMass (n := n) (K := K) (J := J) (L := L) (b := b) (m := m)
      t M S c hc δ hδ := by
  unfold primaryCoordinateTraceMass
  exact mul_nonneg (mul_nonneg (radialWeylDensity_pos (d := (n+K)+1) (by omega)).le
    (primaryRotationTraceConstant_nonneg t M S c δ hc hδ)) (Real.exp_pos _).le

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryCoordinateFactor_coefficients
    (r : EndpointDifferenceTerm ((n+K)+1))
    (hr : IsCoordinateRotationFactor δ r.active) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ i,0 ≤ β i) ∧
      (∑ i,β i) ≤ primaryCoordinateTraceMass (n := n) (K := K)
        (J := J) (L := L) (b := b) (m := m)
        t M S c hc δ hδ ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        extendedTraceNorm (r.operator
          (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
            g h a ha S hS hsum ρ σ σ' Ω hf)) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  let C := primaryCoordinateTraceMass (n := n) (K := K) (J := J) (L := L) (b := b) (m := m)
    t M S c hc δ hδ
  have hC : 0 ≤ C := primaryCoordinateTraceMass_nonneg t M S c hc δ hδ
  rcases hr with hz | ⟨i,ε,b₀,p,q,heq⟩
  · refine ⟨fun _ => 0,fun _ => le_rfl,?_,?_⟩
    · simpa using hC
    · intro Ω hs hf
      have hm : r.active.multiplier=0 := by
        rw [← EndpointUnitMask.multiplier_zero]
        exact r.active.multiplier_eq_of_weight_eq EndpointUnitMask.zero hz
      simp [EndpointDifferenceTerm.operator,hm,extendedTraceNorm_zero,primaryCoordinateGradientCost]
  · let β : Fin ((n+K)+1) → ℝ := fun j => if j=i then C else 0
    have hβ : ∀ j,0 ≤ β j := fun j => by dsimp only [β]; split; exact hC; exact le_rfl
    refine ⟨β,hβ,?_,?_⟩
    · change (∑ j,if j=i then C else 0) ≤ C
      simp
    · intro Ω hs hf
      have hm := r.active.multiplier_eq_of_weight_eq (coordinateRotationMask i ε b₀ δ p q) heq
      have ht := primaryShiftRotation_endpoint_traceNorm (b := b) (m := m) hn hK t R M hR
        hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
        ε b₀ δ hδ p q r.left r.right Ω hs hf
      have hop : r.operator
          (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
            g h a ha S hS hsum ρ σ σ' Ω hf)=
          EndpointDifferenceTerm.operator
          (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
            g h a ha S hS hsum ρ σ σ' Ω hf) ⟨r.left,coordinateRotationMask i ε b₀ δ p q,r.right⟩ := by
        simp only [EndpointDifferenceTerm.operator,hm]
      rw [hop]
      apply ht.trans_eq
      congr 1
      change C*(∫ x,|smoothHeatGradient Ω x i|)=∑ j,β j*(∫ x,|smoothHeatGradient Ω x j|)
      simp [β]

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryCoordinateTerms_coefficients
    (rs : List (EndpointDifferenceTerm ((n+K)+1)))
    (hrs : ∀ r∈rs,IsCoordinateRotationFactor δ r.active) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ i,0 ≤ β i) ∧
      (∑ i,β i) ≤ (rs.length:ℝ)*primaryCoordinateTraceMass
        (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        ((rs.map fun r => extendedTraceNorm (r.operator
          (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
            g h a ha S hS hsum ρ σ σ' Ω hf))).sum) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  induction rs with
  | nil =>
    refine ⟨fun _ => 0,fun _ => le_rfl,?_,?_⟩
    · simp
    · intro Ω hs hf
      simp [primaryCoordinateGradientCost]
  | cons r rs ih =>
    obtain ⟨β,hβ,hβsum,hβtrace⟩ := primaryCoordinateFactor_coefficients (b := b) (m := m)
      hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
      c hc hsmall δ hδ r (hrs r (List.mem_cons_self))
    obtain ⟨γ,hγ,hγsum,hγtrace⟩ := ih (fun s hs => hrs s (List.mem_cons_of_mem _ hs))
    refine ⟨fun i => β i+γ i,fun i => add_nonneg (hβ i) (hγ i),?_,?_⟩
    · rw [Finset.sum_add_distrib]
      have ht := add_le_add hβsum hγsum
      apply ht.trans_eq
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
    · intro Ω hs hf
      simp only [List.map_cons,List.sum_cons]
      apply (add_le_add (hβtrace Ω hs hf) (hγtrace Ω hs hf)).trans_eq
      rw [← ENNReal.ofReal_add (primaryCoordinateGradientCost_nonneg Ω β hβ)
        (primaryCoordinateGradientCost_nonneg Ω γ hγ),primaryCoordinateGradientCost_add]

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryCoordinateRow_coefficients
    {N : ℕ} (p : FlatSplitProgram ((n+K)+1) N) (hp : p.UsesCoordinateSplits δ)
    (i j : FlatPartitionIndex N) (φ ψ : EndpointUnitMask ((n+K)+1)) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ k,0 ≤ β k) ∧
      (∑ k,β k) ≤ (N:ℝ)*primaryCoordinateTraceMass
        (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        let T := primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
          g h a ha S hS hsum ρ σ σ' Ω hf
        extendedTraceNorm (φ.multiplier.comp
          ((T.comp (p.rowMultiplier i j)-(p.rowMultiplier i j).comp T).comp ψ.multiplier)) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  let rs := (p.rowDifferenceTerms i j).map fun r => r.masked φ ψ
  have hrs : ∀ r∈rs,IsCoordinateRotationFactor δ r.active := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact p.rowFactors_coordinate δ hp i j s.active
      (EndpointUnitMask.differenceTerms_active_mem _ s hs)
  obtain ⟨β,hβ,hβsum,hβtrace⟩ := primaryCoordinateTerms_coefficients (b := b) (m := m)
    hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
    c hc hsmall δ hδ rs hrs
  refine ⟨β,hβ,?_,?_⟩
  · apply hβsum.trans
    apply mul_le_mul_of_nonneg_right _ (primaryCoordinateTraceMass_nonneg t M S c hc δ hδ)
    exact_mod_cast (show rs.length ≤ N by
      simpa only [rs,List.length_map] using p.rowDifferenceTerms_length_le i j)
  · intro Ω hs hf
    dsimp only
    let T := primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
      g h a ha S hS hsum ρ σ σ' Ω hf
    have heq :
        φ.multiplier.comp
          ((T.comp (p.rowMultiplier i j)-(p.rowMultiplier i j).comp T).comp ψ.multiplier)=
          ((rs.map fun r => r.operator T).sum) := by
      have hdifference := p.row_position_difference i j T
      change T.comp (p.rowMultiplier i j)-(p.rowMultiplier i j).comp T=
        ((p.rowDifferenceTerms i j).map fun r => r.operator T).sum at hdifference
      rw [hdifference]
      simp only [rs,List.map_map]
      induction p.rowDifferenceTerms i j with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons,List.sum_cons,add_comp,comp_add,ih]
        congr 1
        exact (r.masked_operator φ ψ T).symm
    rw [heq]
    apply le_trans _ (hβtrace Ω hs hf)
    induction rs with
    | nil => simp [extendedTraceNorm_zero]
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (extendedTraceNorm_add_le _ _).trans (add_le_add le_rfl ih)

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryCoordinateWholeRow_coefficients
    {N : ℕ} (p : FlatSplitProgram ((n+K)+1) N) (hp : p.UsesCoordinateSplits δ)
    (i : FlatPartitionIndex N)
    (φ ψ : FlatPartitionIndex N → EndpointUnitMask ((n+K)+1)) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ k,0 ≤ β k) ∧
      (∑ k,β k) ≤ (N:ℝ)*((N:ℝ)+1)*primaryCoordinateTraceMass
        (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        let T := primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
          g h a ha S hS hsum ρ σ σ' Ω hf
        (∑ j,extendedTraceNorm ((φ j).multiplier.comp
          ((T.comp (p.rowMultiplier i j)-(p.rowMultiplier i j).comp T).comp
            (ψ j).multiplier))) ≤ ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  have hrows (j : FlatPartitionIndex N) :=
    primaryCoordinateRow_coefficients (b := b) (m := m) hn hK t R M hR hscale hd hJ hL
      e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' c hc hsmall δ hδ p hp i j (φ j) (ψ j)
  choose β hβ hβsum hβtrace using hrows
  let γ : Fin ((n+K)+1) → ℝ := fun k => ∑ j,β j k
  have hγ : ∀ k,0 ≤ γ k := fun k => Finset.sum_nonneg fun j _ => hβ j k
  refine ⟨γ,hγ,?_,?_⟩
  · dsimp only [γ]
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum fun j _ => hβsum j).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,flatPartitionIndex_card,Nat.cast_add,
      Nat.cast_one]
    ring
  · intro Ω hs hf
    dsimp only
    apply (Finset.sum_le_sum fun j _ => hβtrace j Ω hs hf).trans_eq
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      primaryCoordinateGradientCost_nonneg Ω (β j) (hβ j))]
    congr 1
    dsimp only [primaryCoordinateGradientCost,γ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]

def FlatSplitProgram.rowPairCommutator {d N : ℕ} (p : FlatSplitProgram d N)
    (i k : FlatPartitionIndex N)
    (T : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) :=
  ∑ j,(p.rowMultiplier i j).comp
    (T.comp (p.rowMultiplier k j)-(p.rowMultiplier k j).comp T)

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryCoordinateRowPair_coefficients
    {N : ℕ} (p : FlatSplitProgram ((n+K)+1) N) (hp : p.UsesCoordinateSplits δ)
    (i k : FlatPartitionIndex N) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ j,0 ≤ β j) ∧
      (∑ j,β j) ≤ (N:ℝ)*((N:ℝ)+1)*primaryCoordinateTraceMass
        (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        extendedTraceNorm (p.rowPairCommutator i k
          (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
            g h a ha S hS hsum ρ σ σ' Ω hf)) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  obtain ⟨β,hβ,hβsum,htrace⟩ := primaryCoordinateWholeRow_coefficients (b := b) (m := m)
    hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
    c hc hsmall δ hδ p hp k
    (fun j => EndpointUnitMask.product (p.rowFactors i j)) (fun _ => EndpointUnitMask.one)
  refine ⟨β,hβ,hβsum,?_⟩
  intro Ω hs hf
  have ht := htrace Ω hs hf
  simp only [EndpointUnitMask.multiplier_one] at ht
  apply le_trans _ ht
  exact extendedTraceNorm_sum_le _ _

end HighDimPolya

end
end

/-! ## Products of coordinate exponentials

There is one commutator contribution per original exponential. The
coordinate coefficients are deterministic and chosen before the domain.
This is the product step needed for the added-split Fourier integrals.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace EndpointDifferenceTerm
variable {d : ℕ}

lemma product_cons_operator
    (T : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    (a : EndpointUnitMask d) (as : List (EndpointUnitMask d))
    (φ ψ : EndpointUnitMask d) :
    operator T ⟨φ,EndpointUnitMask.product (a::as),ψ⟩=
      operator T ⟨φ.mul (EndpointUnitMask.product as),a,ψ⟩+
        operator T ⟨φ,EndpointUnitMask.product as,a.mul ψ⟩ := by
  simp only [operator,EndpointUnitMask.product,EndpointUnitMask.multiplier_mul]
  have hc := EndpointUnitMask.multiplier_commute a (EndpointUnitMask.product as)
  have hcu (u) := congrArg (fun L : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
    Lp ℂ 2 (angularFrequencyMeasure d) => L u) hc
  change ∀ u,a.multiplier ((EndpointUnitMask.product as).multiplier u)=
    (EndpointUnitMask.product as).multiplier (a.multiplier u) at hcu
  apply ContinuousLinearMap.ext
  intro u
  simp only [comp_apply,sub_apply,add_apply,map_sub]
  rw [hcu,hcu]
  abel

end EndpointDifferenceTerm

def coordinateExponentialProduct {d : ℕ} (qs : List (Fin d × ℝ)) : EndpointUnitMask d :=
  EndpointUnitMask.product (qs.map fun q => coordinateExponentialMask q.1 q.2)

def exponentialProductCoefficients {d : ℕ} (C : ℝ) (qs : List (Fin d × ℝ)) (i : Fin d) : ℝ :=
  (qs.map fun q => if i=q.1 then C*|q.2| else 0).sum

lemma exponentialProductCoefficients_nonneg {d : ℕ} (C : ℝ) (hC : 0 ≤ C)
    (qs : List (Fin d × ℝ)) (i : Fin d) : 0 ≤ exponentialProductCoefficients C qs i := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  split
  · exact mul_nonneg hC (abs_nonneg _)
  · exact le_rfl

lemma exponentialProductCoefficients_mass {d : ℕ} (C : ℝ) (qs : List (Fin d × ℝ)) :
    (∑ i,exponentialProductCoefficients C qs i)=C*(qs.map fun q => |q.2|).sum := by
  induction qs with
  | nil => simp [exponentialProductCoefficients]
  | cons q qs ih =>
    simp only [exponentialProductCoefficients,List.map_cons,List.sum_cons,Finset.sum_add_distrib]
    change (∑ i,if i=q.1 then C*|q.2| else 0)+
      (∑ i,exponentialProductCoefficients C qs i)=_
    rw [ih]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring

lemma exponentialProductCoefficients_cost {d : ℕ} (C : ℝ) (qs : List (Fin d × ℝ))
    (Ω : Set (Ambient d)) :
    primaryCoordinateGradientCost Ω (exponentialProductCoefficients C qs)=
      (qs.map fun q => C*|q.2| * (∫ x,|smoothHeatGradient Ω x q.1|)).sum := by
  induction qs with
  | nil => simp [primaryCoordinateGradientCost,exponentialProductCoefficients]
  | cons q qs ih =>
    change (∑ i,((if i=q.1 then C*|q.2| else 0)+exponentialProductCoefficients C qs i)*
      (∫ x,|smoothHeatGradient Ω x i|))=_
    simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
    change (∑ i,if i=q.1 then C*|q.2| * (∫ x,|smoothHeatGradient Ω x i|) else 0)+
      primaryCoordinateGradientCost Ω (exponentialProductCoefficients C qs)=_
    rw [ih]
    simp

variable {n K J L b m : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (hJ : 4*(J+3)≤(n+K)+1) (hL : 4*(L+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
  (h : Fin (L+1) → Fin ((n+K)+1)) (hh : Function.Injective h)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (ρ σ σ' : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  (hσ : σ=1 ∨ σ=-1) (hσ' : σ'=1 ∨ σ'=-1)
  (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)

def primaryExponentialTraceMass : ℝ :=
  radialWeylDensity ((n+K)+1)*primaryExponentialTraceConstant t M S c hc*
    Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)

lemma primaryExponentialTraceMass_nonneg :
    0 ≤ primaryExponentialTraceMass (n := n) (K := K) (J := J) (L := L)
      (b := b) (m := m) t M S c hc := by
  unfold primaryExponentialTraceMass
  positivity [radialWeylDensity_pos (d := (n+K)+1) (by omega),
    primaryExponentialTraceConstant_nonneg t M S c hc]

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryExponentialProduct_endpoint_traceNorm
    (qs : List (Fin ((n+K)+1) × ℝ))
    (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    extendedTraceNorm (EndpointDifferenceTerm.operator
      (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
        g h a ha S hS hsum ρ σ σ' Ω hf) ⟨φ,coordinateExponentialProduct qs,ψ⟩) ≤
      ENNReal.ofReal (primaryCoordinateGradientCost Ω
        (exponentialProductCoefficients (primaryExponentialTraceMass
          (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc) qs)) := by
  let C := primaryExponentialTraceMass (n := n) (K := K) (J := J) (L := L)
    (b := b) (m := m) t M S c hc
  have hC : 0 ≤ C := primaryExponentialTraceMass_nonneg t M S c hc
  rw [exponentialProductCoefficients_cost]
  change _ ≤ ENNReal.ofReal ((qs.map fun q => C*|q.2| * (∫ x,|smoothHeatGradient Ω x q.1|)).sum)
  induction qs generalizing φ ψ with
  | nil =>
    have hzero : EndpointDifferenceTerm.operator
        (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
          g h a ha S hS hsum ρ σ σ' Ω hf) ⟨φ,coordinateExponentialProduct [],ψ⟩=0 := by
      apply ContinuousLinearMap.ext
      intro u
      simp [coordinateExponentialProduct,EndpointUnitMask.product,EndpointDifferenceTerm.operator,
        EndpointUnitMask.multiplier_one,comp_apply]
    rw [hzero,extendedTraceNorm_zero]
    simp
  | cons q qs ih =>
    change extendedTraceNorm (EndpointDifferenceTerm.operator _
      ⟨φ,EndpointUnitMask.product ((coordinateExponentialMask q.1 q.2)::
        (qs.map fun q => coordinateExponentialMask q.1 q.2)),ψ⟩) ≤ _
    rw [EndpointDifferenceTerm.product_cons_operator]
    apply (extendedTraceNorm_add_le _ _).trans
    have hfirst := primaryShiftExponential_endpoint_traceNorm (b := b) (m := m)
      hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
      q.1 c hc hsmall q.2 (φ.mul (coordinateExponentialProduct qs)) ψ Ω hs hf
    change _ ≤ ENNReal.ofReal (C*|q.2| * (∫ x,|smoothHeatGradient Ω x q.1|)) at hfirst
    apply (add_le_add hfirst (ih φ ((coordinateExponentialMask q.1 q.2).mul ψ))).trans_eq
    rw [← ENNReal.ofReal_add (by positivity [hC])
      (List.sum_nonneg (by
        intro x hx
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
        positivity [hC]))]
    rfl

end HighDimPolya

end
end
