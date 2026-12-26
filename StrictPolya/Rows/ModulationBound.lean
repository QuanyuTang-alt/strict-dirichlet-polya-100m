/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.FrameTranslation
public import StrictPolya.Rows.SampleLaw
public import StrictPolya.Rows.TailMarginals
public import StrictPolya.Rows.Unitary
import Mathlib.Tactic

/-! # Diagonal majorant for modulation of the corrected operator -/

/-! ## Separated kernels for orthogonal rows and the two field components -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real

theorem Separated.real_sum {α : Type*} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {a : α → X → ℝ} {b : α → Y → ℝ} (s : Finset α)
    (ha : ∀ j, Measurable (a j)) (hb : ∀ j, Measurable (b j)) :
    Separated (fun x y => ((∑ j ∈ s, a j x*b j y : ℝ) : ℂ))
      (fun x => ∑ j ∈ s, a j x ^ 2) (fun y => ∑ j ∈ s, b j y ^ 2) := by
  simp_rw [Complex.ofReal_sum]
  exact Separated.sum (F:=fun j x y => ((a j x*b j y:ℝ):ℂ))
    (P:=fun j x => a j x ^ 2) (Q:=fun j y => b j y ^ 2)
    s (fun j _ => Separated.scalar (ha j) (hb j))

variable {d n : ℕ} {i l : Fin (4*d)} {K : Kernel d} {p q : Ambient d → ℝ}

theorem rotation_row_sq (S : System d n) (i : Index n) (ξ : Ambient d) :
    ∑ k, S.rotation ξ i k ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix (Index n) (Index n) ℝ => M i i) (S.orthogonal ξ)
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,sq] using h

theorem Separated.rotation (S : System d n) (i l : Index n) :
    Separated (fun ξ η => (rotationProduct S ξ η i l : ℂ)) (fun _ => 1) (fun _ => 1) := by
  simp_rw [rotationProduct_apply]
  exact (Separated.real_sum Finset.univ (a := fun k ξ => S.rotation ξ i k)
    (b := fun k η => S.rotation η l k) (S.rotation_measurable i)
      (S.rotation_measurable l)).mono
        (fun ξ => (rotation_row_sq S i ξ).le) (fun η => (rotation_row_sq S l η).le)

theorem Separated.right_rotation (h : Separated K p q) (S : System d n) (l : Index n) :
    Separated (fun ξ η => K ξ η * S.rotation η l none) p q := by
  have h' := h.weighted (a := fun _ => 1) measurable_const (S.rotation_measurable l none)
  refine (h'.mono ?_ ?_).congr ?_
  · intro ξ
    simp
  · intro η
    apply mul_le_of_le_one_left (h.right_nonneg η)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (rotation_bound S η l none)
  · intro ξ η
    simp [mul_comm]

variable (hd : 100000000 ≤ d)

theorem Separated.own_field (k : Step) :
    Separated (fun ξ (_ : Ambient d) => (fieldAction hd (fields hd) k ξ ξ : ℂ))
      (fun ξ => 0.921^2 * fieldPower hd k ξ) (fun _ => 1) := by
  have h := Separated.scalar (fieldAction_self_measurable hd k)
    (b := fun _ : Ambient d => 1) measurable_const
  exact (h.mono (fieldAction_bound hd k) (fun _ => (one_pow _).le)).congr
    (fun _ _ => by rw [mul_one])

theorem Separated.through_field (k : Step) :
    Separated (fun ξ η => (fieldAction hd (fields hd) k ξ η : ℂ))
      (fieldPower hd k) (through hd k) := by
  have h := Separated.real_sum (Finset.Iic (stepHead k)) (combined_measurable hd k)
    (b := fun j (η : Ambient d) => η (headEmbed hd j))
    (fun j => (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) (headEmbed hd j)).measurable)
  simp_rw [combined_action,combined_sum_sq] at h
  exact h

theorem head_mass_sq (hi : head (some i)) :
    Mass hd (some i) (fun _ => 1) (rootMass d (axis i) ^ 2) := by
  rw [rootMass_sq]
  exact head_mass hd hi

theorem rotation_bound_head (hi : head (some i)) (hl : head (some l)) :
    SeparatedBound hd (some i) (some l)
      (fun ξ η => (rotationProduct (system d) ξ η (some i) (some l) : ℂ))
        (rootMass d (axis i) * rootMass d (axis l)) :=
  (Separated.rotation _ _ _).balanced (head_mass_sq hd hi) (head_mass_sq hd hl)
    (rootMass_pos _ _) (rootMass_pos _ _)

theorem field_bound_head (k : Step) (hl : head (some l)) :
    SeparatedBound hd (row hd k) (some l)
      (fun ξ η => ((fieldAction hd (fields hd) k ξ (ξ-η) *
        (system d).rotation η (some l) none : ℝ) : ℂ))
      (fieldMagnitude (k.val/2) * rootMass d (axis l)) := by
  let a := √(fieldBudget (k.val/2))
  let b := √(momentBound (k.val/2))
  let w := rootMass d (axis l)
  have ha : 0 < a := sqrt_pos.mpr (fieldBudget_pos _)
  have hb : 0 < b := sqrt_pos.mpr (momentBound_pos _)
  have hw : 0 < w := rootMass_pos _ _
  have hp : Mass hd (row hd k) (fieldPower hd k) (a^2) := by
    rw [show a^2 = _ from sq_sqrt (fieldBudget_pos (k.val/2)).le]
    exact field_mass hd k
  have hp' : Mass hd (row hd k) (fun ξ => 0.921^2 * fieldPower hd k ξ) ((0.921 * a)^2) := by
    rw [mul_pow]
    exact hp.scale (sq_nonneg _)
  have hq : Mass hd (some l) (through hd k) ((b*w)^2) := by
    rw [mul_pow,show b^2 = _ from sq_sqrt (momentBound_pos (k.val/2)).le,
      show w^2 = _ from rootMass_sq d (axis l)]
    exact through_mass hd hl k
  have h₁ := ((Separated.own_field hd k).right_rotation (system d) (some l)).balanced
    hp' (head_mass_sq hd hl) (mul_pos (by norm_num) ha) hw
  have h₂ := ((Separated.through_field hd k).right_rotation (system d) (some l)).balanced
    hp hq ha (mul_pos hb hw)
  apply (h₁.sub h₂).mono
    (c := fieldMagnitude (k.val/2) * rootMass d (axis l)) (le_of_eq ?_) |>.congr
  · intro ξ η
    rw [fieldAction_sub,sub_mul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul]
  · change 0.921 * a * w + a * (b*w) = (0.921+b)*a*w
    ring


end StrictPolya.Rows
end
end

/-! ## Separated majorants on the full head rows -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Multipliers

def fieldPrice (j : ℕ) := if j < 50 then fieldMagnitude j else 0

theorem fieldPrice_nonneg (j : ℕ) : 0 ≤ fieldPrice j := by
  unfold fieldPrice
  split
  · exact fieldMagnitude_nonneg _
  · exact le_rfl

theorem fieldPrice_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, fieldPrice j ≤ 417 := by
  unfold fieldPrice
  rw [← Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun j _ _ => fieldMagnitude_nonneg j)) fieldMagnitude_sum
  exact fun _ hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2

theorem fieldPrice_diagonal (d n : ℕ) :
    ∑ j ∈ Finset.range n, fieldPrice j * rootMass d j ≤ 210 := by
  simp only [fieldPrice,ite_mul,zero_mul]
  rw [← Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun j _ _ => mul_nonneg (fieldMagnitude_nonneg j) (rootMass_pos _ _).le))
      (fieldMagnitude_diagonal d)
  exact fun _ hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2

def blockPrice (d i l : ℕ) :=
  rootMass d i * rootMass d l + fieldPrice i * rootMass d l + fieldPrice l * rootMass d i

theorem blockPrice_nonneg (d i l : ℕ) : 0 ≤ blockPrice d i l :=
  add_nonneg (add_nonneg (mul_nonneg (rootMass_pos _ _).le (rootMass_pos _ _).le)
    (mul_nonneg (fieldPrice_nonneg _) (rootMass_pos _ _).le))
      (mul_nonneg (fieldPrice_nonneg _) (rootMass_pos _ _).le)

theorem blockPrice_diagonal (d : ℕ) :
    (∑ j ∈ Finset.range 1500, blockPrice d j j) ≤ 600 := by
  unfold blockPrice
  simp_rw [← sq,rootMass_sq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  linarith only [baseMass_sum d,fieldPrice_diagonal d 1500]

variable {d : ℕ} {i l : Fin (4*d)} (hd : 100000000 ≤ d)

def crossCoefficient (i l : Index (4*d)) (ξ η : Ambient d) :=
  rowAction hd (fields hd) i ξ (ξ-η) * (system d).rotation η l none

theorem cross_bound_head (hi : head (some i)) (hl : head (some l)) :
    SeparatedBound hd (some i) (some l)
      (fun ξ η => (crossCoefficient hd (some i) (some l) ξ η : ℂ))
      (fieldPrice (axis i) * rootMass d (axis l)) := by
  by_cases h : i.val < 100
  · let k : Step := ⟨i.val,h⟩
    have he : row hd k = some i := rfl
    have ha : (axis i).val = k.val/2 := step_axis hd k
    rw [← he,fieldPrice,ha,ite_eq_left (show k.val/2 < 50 from stepHead_lt k)]
    exact (field_bound_head hd k hl).congr (fun ξ η => by rw [crossCoefficient,rowAction_row])
  have hi' : some i ∉ Set.range (row hd) := by
    rintro ⟨k,hk⟩
    exact h ((congrArg Fin.val (Option.some.inj hk)) ▸ (show (step hd k).val < 100 from k.isLt))
  have ha : ¬(axis i).val < 50 := by
    rw [axes_per_list i (head_first hd hi)]
    omega
  rw [fieldPrice,ite_eq_right ha,zero_mul]
  apply SeparatedBound.zero.congr
  intro ξ η
  rw [crossCoefficient,rowAction_other hd _ hi',zero_mul,Complex.ofReal_zero]

theorem corrected_eq (i l : Index (4*d)) (ξ η : Ambient d) :
    correctedCoefficient hd (fields hd) i l ξ η =
      rotationProduct (system d) ξ η i l - crossCoefficient hd i l ξ η -
        crossCoefficient hd l i η ξ := by
  have h : rowAction hd (fields hd) l η (η-ξ) = -rowAction hd (fields hd) l η (ξ-η) := by
    simp only [rowAction,fieldAction_sub,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split <;> ring
  rw [correctedCoefficient,crossCoefficient,crossCoefficient,h]
  ring

theorem corrected_bound_head (hi : head (some i)) (hl : head (some l)) :
    SeparatedBound hd (some i) (some l)
      (fun ξ η => (correctedCoefficient hd (fields hd) (some i) (some l) ξ η : ℂ))
      (blockPrice d (axis i) (axis l)) := by
  apply (((rotation_bound_head hd hi hl).sub (cross_bound_head hd hi hl)).sub
    (cross_bound_head hd hl hi).flip).congr
  intro ξ η
  rw [corrected_eq,Complex.ofReal_sub,Complex.ofReal_sub,Complex.conj_ofReal]


end StrictPolya.Rows
end
end

/-! ## Counting signed rows in finite sums -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open StrictPolya.Random

theorem sum_signed_range (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (n*2), f (i/2) = 2 * ∑ j ∈ Finset.range n, f j := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (i/2)),← Fin.sum_univ_eq_sum_range f,
    ← (finProdFinEquiv (m := n) (n := 2)).sum_comp (fun i => f (i.val/2)),
    Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val]
  change f ((0+2*j.val)/2) + f ((1+2*j.val)/2) = _
  rw [show (0+2*j.val)/2 = j.val by omega,show (1+2*j.val)/2 = j.val by omega,two_mul]

theorem sum_signed_filter {m n : ℕ} (h : n*2 ≤ m) (f : ℕ → ℝ) :
    ∑ i : Fin m, (if i.val < n*2 then f (i.val/2) else 0) =
      2 * ∑ j ∈ Finset.range n, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n*2 then f (i/2) else 0),
    ← Finset.sum_filter]
  have he : (Finset.range m).filter (fun i => i < n*2) = Finset.range (n*2) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_iff_right_of_imp (fun hi => hi.trans_le h)
  rw [he,sum_signed_range]

def signedPrice (d : ℕ) (p : ℕ → ℝ) : Index (4*d) → ℝ
  | none => 0
  | some i => if i.val < 3000 then p (axis i) else 0

variable {d : ℕ}

theorem signedPrice_head {i : Fin (4*d)} (hi : head (some i)) (p : ℕ → ℝ) :
    signedPrice d p (some i) = p (axis i) := by
  rw [signedPrice,ite_eq_left (show i.val < 3000 from hi)]

theorem signedPrice_off {i : Index (4*d)} (hi : ¬head i) (p : ℕ → ℝ) :
    signedPrice d p i = 0 := by
  cases i with
  | none => rfl
  | some i => exact ite_eq_right hi

theorem sum_signedPrice (hd : 100000000 ≤ d) (p : ℕ → ℝ) :
    ∑ i, signedPrice d p i = 2 * ∑ j ∈ Finset.range 1500, p j := by
  rw [Fintype.sum_option,signedPrice,zero_add,← sum_signed_filter (m := 4*d) (by omega)]
  apply Finset.sum_congr rfl
  intro i _
  rw [signedPrice]
  change (if i.val < 3000 then _ else _) = if i.val < 3000 then _ else _
  split
  next hi => rw [axes_per_list i (head_first hd hi)]
  · rfl

theorem OrderBound.of_entries {hd : 100000000 ≤ d} {A : Big d} {p : Index (4*d) → Index (4*d) → ℝ}
    (h : ∀ i l, OrderBound hd (place i l (pairedFiniteBlockEntry A i l)) (p i l)) :
    OrderBound hd A (∑ i, ∑ l, p i l) := by
  have h' := OrderBound.sum (L := fun i =>
      ∑ l, place i l (pairedFiniteBlockEntry A i l)) (p := fun i => ∑ l, p i l)
    Finset.univ (fun i _ => OrderBound.sum (L := fun l =>
      place i l (pairedFiniteBlockEntry A i l)) Finset.univ (fun l _ => h i l))
  rwa [sum_places] at h'

theorem OrderBound.diagonal_entries {hd : 100000000 ≤ d} {A : Big d}
    {p : Index (4*d) → ℝ} (h : ∀ i, OrderBound hd
      (place i i (pairedFiniteBlockEntry A i i)) (p i))
    (ho : ∀ i l, i ≠ l → pairedFiniteBlockEntry A i l = 0) :
    OrderBound hd A (∑ i, p i) := by
  have he : (∑ i, ∑ l, if i = l then p i else 0) = ∑ i, p i := by simp
  rw [← he]
  apply OrderBound.of_entries
  intro i l
  by_cases hil : i = l
  · subst l
    rw [ite_eq_left rfl]
    exact h i
  rw [ite_eq_right hil,ho i l hil,place_zero]
  exact OrderBound.zero


end StrictPolya.Rows
end
end

/-! ## The exact translated kernel of the diagonal base -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Complex

variable {d : ℕ} {Ω : Set (Ambient d)} {A : ScalarOp d} {K : Kernel d}

theorem HasKernel.modulate (h : HasKernel A K) (q : Ambient d) :
    HasKernel (Rows.modulate q * A * adjoint (Rows.modulate q))
      (fun ξ η => planeWave q (ξ-η) * K ξ η) := by
  obtain ⟨r,hr,ha,hk⟩ := h
  have hm : Continuous (fun ξ => conj (planeWave q ξ)) := by unfold planeWave; fun_prop
  refine ⟨fun ξ => conj (planeWave q ξ) • Rows.modulate q (r ξ),
    hm.aestronglyMeasurable.smul ((Rows.modulate q).continuous.comp_aestronglyMeasurable hr),
    fun v => ?_,fun ξ => ?_⟩
  · filter_upwards [modulate_coeFn q (A (adjoint (Rows.modulate q) v)),
      ha (adjoint (Rows.modulate q) v)] with ξ h₁ h₂
    rw [mul_apply_eq_comp,mul_apply_eq_comp,h₁,h₂,inner_smul_left,starRingEnd_apply,
      starRingEnd_apply,star_star,adjoint_inner_right]
  · filter_upwards [Lp.coeFn_smul (conj (planeWave q ξ)) (Rows.modulate q (r ξ)),
      modulate_coeFn q (r ξ),hk ξ] with η h₁ h₂ h₃
    rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,h₃,← planeWave_difference,map_mul,map_mul]
    simp [mul_assoc]

def modulationSymbol (Ω : Set (Ambient d)) (q v : Ambient d) : ℂ :=
  (planeWave q v - 1) * domainFourierIndicator Ω v

theorem modulationSymbol_cost (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (q : Ambient d) :
    FourierCost (modulationSymbol Ω q) (translationLoss Ω q) := by
  have h := (translated_fourier_cost hs hf q).scale (-1)
  rw [norm_neg,norm_one,one_mul] at h
  apply h.congr
  intro v
  rw [modulationSymbol,planeWave,real_inner_comm q v]
  ring

variable (hs : MeasurableSet Ω) (hd : 100000000 ≤ d)

theorem modulationDifference_entry (q : Ambient d) (i l : Index (4*d)) :
    pairedFiniteBlockEntry (modulationDifference hs hd q) i l =
      (maskOn (fullHeadSupport_measurable i)).op *
        (modulate q * pairedFiniteBlockEntry (derivativeDiagonal hs hd) i l *
          adjoint (modulate q) - pairedFiniteBlockEntry (derivativeDiagonal hs hd) i l) *
        (maskOn (fullHeadSupport_measurable l)).op := by
  rw [modulationDifference,fullHead,entry_project,entry_sub,adjoint_modulation,
    modulation,modulation,entry_blockDiagonal_right,entry_blockDiagonal_left,adjoint_modulate]

theorem modulationDifference_off (q : Ambient d) (i l : Index (4*d)) (hil : i ≠ l) :
    pairedFiniteBlockEntry (modulationDifference hs hd q) i l = 0 := by
  rw [modulationDifference_entry,derivativeDiagonal,entry_diagonal,ite_eq_right hil]
  simp

theorem modulationDifference_not_head (q : Ambient d) (i : Index (4*d)) (hi : ¬head i) :
    pairedFiniteBlockEntry (modulationDifference hs hd q) i i = 0 := by
  have h : (maskOn (fullHeadSupport_measurable i)).op = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [(maskOn (fullHeadSupport_measurable i)).coeFn v,
      Lp.coeFn_zero ℂ 2 (angularFrequencyMeasure d)] with ξ h₁ h₂
    rw [zero_apply,h₁,h₂]
    simp [fullHeadSupport,hi]
  rw [modulationDifference_entry,h,zero_mul,zero_mul]

theorem modulationDifference_kernel [IsFiniteMeasure (volume.restrict Ω)]
    (q : Ambient d) (i : Index (4*d)) (hi : head i) :
    HasKernel (pairedFiniteBlockEntry (modulationDifference hs hd q) i i)
      (pricedKernel hd i i (modulationSymbol Ω q)
        (fun ξ η => correctedCoefficient hd (fields hd) i i ξ η)) := by
  rw [modulationDifference_entry,derivativeDiagonal,entry_diagonal,ite_eq_left rfl,
    derivativeBase]
  have h := corrected_entry_kernel hs hd (fields hd) i i
  apply HasKernel.congr (((h.modulate q).sub h).project _ _)
  intro ξ η
  simp only [pricedKernel,restrictKernel,fullHeadSupport,Set.mem_ofPred_eq,hi,and_true]
  split
  · simp only [rowKernel,modulationSymbol,ofReal_mul]
    ring
  · rfl

end StrictPolya.Rows
end
end

/-! ## Modulation Bound -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open StrictPolya.Random

variable {d : ℕ} {Ω : Set (Ambient d)}

theorem modulation_bound (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hd : 100000000 ≤ d) (q : Ambient d) :
    OrderBound hd (modulationDifference hs hd q)
      (1200 * phaseDensity d * translationLoss Ω q) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let p (j : ℕ) := blockPrice d j j
  let c := phaseDensity d * translationLoss Ω q
  have hc : 0 ≤ c := mul_nonneg (phaseDensity_nonneg _) (translationLoss_nonneg _ _)
  refine OrderBound.mono (b := ∑ i, c * signedPrice d p i) ?_ ?_
  · refine OrderBound.diagonal_entries ?_ (modulationDifference_off hs hd q)
    intro i
    by_cases hi : head i
    · cases i with
      | none => exact False.elim hi
      | some i =>
        rw [signedPrice_head hi]
        exact ((corrected_bound_head hd hi hi).priced (modulationSymbol_cost hs hf q)).apply
          (modulationDifference_kernel hs hd q _ hi)
    · rw [signedPrice_off hi,mul_zero,modulationDifference_not_head hs hd q i hi,place_zero]
      exact OrderBound.zero
  · rw [← Finset.mul_sum,sum_signedPrice hd]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (blockPrice_diagonal d) (by norm_num : (0:ℝ) ≤ 2)) hc)
    unfold c
    exact le_of_eq (by ring)


end StrictPolya.Rows
end
end
