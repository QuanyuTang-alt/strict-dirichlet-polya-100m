/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.ShortOperator
import Mathlib.Tactic

/-! # The common bound on a head prefix -/

/-! ## Angular residual mass, misses and exceptional strips -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Set

variable {d : ℕ}

abbrev Pair (d : ℕ) := Index (4*d) × Index (4*d)

def Prefix (n : ℕ) : Index (4*d) → Prop
  | none => True
  | some i => head (some i) → (axis i).val < n

def residualMass (hd : 100000000 ≤ d) (ξ η : Ambient d) (s : Finset (Pair d)) : ℝ :=
  ∑ p ∈ s, (residualCoefficient hd p.1 p.2 ξ η)^2

def rampStart (j : ℕ) (upper : Bool) : ℝ :=
  if upper then 2.309999 else lowerEdge j + 0.000001

def activeMid (j : ℕ) (m : ℝ) : Prop :=
  ∃ upper : Bool, |m| ∈ Icc (rampStart j upper - shortRadius)
    (rampStart j upper + 0.09 + shortRadius)

/-- Three intervals of excess width at each end of each transition.
    The third interval accounts for a lost equal-angle collar. -/
def stripStart (j : ℕ) (upper endHigh : Bool) (b : Fin 3) (q : ℝ) : ℝ :=
  let a := rampStart j upper + if endHigh then 0.09 else 0
  let z := max 0 (q-0.01475)
  if b = 0 then a-q/2 else if b = 1 then a+q/2-z
    else if endHigh then a+q/2+0.000001-z else a-q/2-0.000001

def omittedMid (j : ℕ) (m q : ℝ) : Prop :=
  activeMid j m ∧ ∃ (upper endHigh : Bool) (b : Fin 3),
    |m| ∈ Icc (stripStart j upper endHigh b q)
      (stripStart j upper endHigh b q + max 0 (q-0.01475))

def missMid (j : ℕ) (m : ℝ) : Prop :=
  |m| < missEdge j + shortRadius ∨ 2.309998 - shortRadius < |m|

def localError (j : ℕ) (m q : ℝ) : ℝ :=
  18*turnRate^2*(max 0 (q-shortRadius))^2 * (if activeMid j m then 1 else 0) +
    2.2*(turnRate*0.0165)^2 * (if omittedMid j m q then 1 else 0)

theorem localError_nonneg (j : ℕ) (m q : ℝ) : 0 ≤ localError j m q := by
  unfold localError
  split_ifs <;> positivity

theorem activeMid_measurable (j : ℕ) : MeasurableSet {m | activeMid j m} := by
  simp only [activeMid,ofPred_exists]
  exact MeasurableSet.iUnion fun _ => measurableSet_Icc.preimage measurable_id.abs

theorem stripStart_continuous (j : ℕ) (upper endHigh : Bool) (b : Fin 3) :
    Continuous (stripStart j upper endHigh b) := by
  unfold stripStart
  split_ifs <;> fun_prop

theorem omittedMid_measurable (j : ℕ) :
    MeasurableSet {p : ℝ × ℝ | omittedMid j p.1 p.2} := by
  simp only [omittedMid,ofPred_and,ofPred_exists,mem_Icc]
  refine ((activeMid_measurable j).preimage measurable_fst).inter
    (MeasurableSet.iUnion (fun u => MeasurableSet.iUnion (fun h =>
      MeasurableSet.iUnion fun b => ?_)))
  have he := stripStart_continuous j u h b
  exact (measurableSet_le (he.measurable.comp measurable_snd) measurable_fst.abs).inter
    (measurableSet_le measurable_fst.abs (by fun_prop))

theorem localError_measurable (j : ℕ) : Measurable (Function.uncurry (localError j)) := by
  have ha : Measurable fun p : ℝ × ℝ => if activeMid j p.1 then (1:ℝ) else 0 :=
    Measurable.ite ((activeMid_measurable j).preimage measurable_fst) measurable_const measurable_const
  have ho : Measurable fun p : ℝ × ℝ => if omittedMid j p.1 p.2 then (1:ℝ) else 0 :=
    Measurable.ite (omittedMid_measurable j) measurable_const measurable_const
  simp only [Function.uncurry_def,localError]
  exact (Measurable.mul (by fun_prop) ha).add (measurable_const.mul ho)

end StrictPolya.Rows
end
end

/-! ## Necessary support and midpoint conditions for an angular residual -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} {hd : 100000000 ≤ d} {ξ η : Ambient d} {i l : Fin (4*d)}
  {u v : Index (4*d)}

theorem residual_nonzero (h : residualCoefficient hd u v ξ η ≠ 0) :
    ξ ∈ fullHeadSupport u ∧ η ∈ fullHeadSupport v ∧ u ≠ v := by
  by_contra hn
  apply h
  by_cases he : u = v
  · subst v
    simp [residualCoefficient,retainedCoefficient]
  · have he' : ¬(ξ ∈ fullHeadSupport u ∧ η ∈ fullHeadSupport v) :=
      fun ht => hn ⟨ht.1,ht.2,he⟩
    simp only [residualCoefficient,retainedCoefficient,shortCoefficient,ite_eq_right hn,
      ite_eq_right he',sub_self]

theorem residual_prefix_nonzero (h : residualCoefficient hd (some i) (some l) ξ η ≠ 0)
    (hil : i < l) : ∃ j ≤ axis l, shortRadius < |ξ j - η j| := by
  by_contra! hn
  exact h (residualCoefficient_prefix hd hil hn)

theorem residual_prefix_unique {k : Fin d}
    (h : residualCoefficient hd (some i) (some l) ξ η ≠ 0) (hil : i < l)
    (hv : ∀ j : Fin d, j.val < 1500 → j ≠ k → |ξ j-η j| ≤ shortRadius) :
    k ≤ axis l := by
  obtain ⟨j,hj,h'⟩ := residual_prefix_nonzero h hil
  have hl := head_axis hd (residual_nonzero h).2.1.2
  have he : j = k := by_contra fun hn => h'.not_ge (hv j (Nat.lt_of_le_of_lt hj hl) hn)
  exact he ▸ hj

theorem missMid_of_axisMiss {x y : ℝ} {j : ℕ} (h : axisMiss j y)
    (hv : |x-y| < 2*shortRadius) : missMid j ((x+y)/2) := by
  have he : |(x+y)/2-y| < shortRadius := by
    rw [show (x+y)/2-y = (x-y)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hv]
  unfold missMid
  by_contra! hn
  apply h
  exact ⟨by linarith only [hn.1,he,abs_sub_abs_le_abs_sub ((x+y)/2) y],by
    rw [abs_sub_comm] at he
    linarith only [hn.2,he,abs_sub_abs_le_abs_sub y ((x+y)/2)]⟩

theorem residual_miss (h : residualCoefficient hd u (some l) ξ η ≠ 0)
    (hv : ∀ j : Fin d, j.val < 1500 → |ξ j-η j| < 2*shortRadius)
    (j : Fin d) (hj : j < axis l) : missMid j ((ξ j+η j)/2) := by
  have hl := (residual_nonzero h).2.1
  exact missMid_of_axisMiss (firstList_miss hl.1 (head_first hd hl.2) _ hj)
    (hv _ (Nat.lt_trans hj (head_axis hd hl.2)))

theorem residual_miss_left (h : residualCoefficient hd (some i) v ξ η ≠ 0)
    (hv : ∀ j : Fin d, j.val < 1500 → |ξ j-η j| < 2*shortRadius)
    (j : Fin d) (hj : j < axis i) : missMid j ((ξ j+η j)/2) := by
  rw [residualCoefficient_swap] at h
  rw [add_comm]
  exact residual_miss h (fun k hk => by rw [abs_sub_comm]; exact hv k hk) j hj

theorem residual_same_axis_zero (hil : i < l) (ha : axis i = axis l)
    (hv : |ξ (axis i) - η (axis i)| < 2*shortRadius) :
    residualCoefficient hd (some i) (some l) ξ η = 0 := by
  by_contra h
  obtain ⟨hx,hy,_⟩ := residual_nonzero h
  have h₁ := (support_signedCoord i ξ hx.1).1
  have h₂ := (support_signedCoord l η hy.1).1
  have h₃ : |signedCoord i ξ - signedCoord i η| < 2*shortRadius := by
    rw [← signedCoord_sub,abs_signedCoord]
    exact hv
  rw [opposite_axis_coord (head_first hd hy.2) hil ha η] at h₃
  unfold shortRadius at h₃
  linarith only [h₁,h₂,(lowerEdge_bounds (axis i)).1,(lowerEdge_bounds (axis l)).1,
    (abs_lt.mp h₃).2]

end StrictPolya.Rows
end
end

/-! ## Finite Frobenius bounds and the triangle inequality -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {X Y : Type} {s : Finset X} {f g : X → ℝ} {b c : ℝ}

/-- A bound for the Euclidean norm of a finite family. -/
structure SqBound (s : Finset X) (f : X → ℝ) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  sq : (∑ x ∈ s, (f x)^2) ≤ b^2

namespace SqBound

theorem zero (s : Finset X) : SqBound s (fun _ => 0) 0 := ⟨le_rfl,by simp⟩

theorem mono (h : SqBound s f b) (hb : b ≤ c) : SqBound s f c :=
  ⟨h.nonneg.trans hb,h.sq.trans ((sq_le_sq₀ h.nonneg (h.nonneg.trans hb)).mpr hb)⟩

theorem of_le (h : SqBound s f b) (he : ∀ x ∈ s, |g x| ≤ |f x|) : SqBound s g b :=
  ⟨h.nonneg,(Finset.sum_le_sum fun x hx => sq_le_sq.mpr (he x hx)).trans h.sq⟩

theorem congr (h : SqBound s f b) (he : ∀ x ∈ s, f x = g x) : SqBound s g b :=
  h.of_le (fun x hx => le_of_eq (congrArg _ (he x hx).symm))

theorem subset {t : Finset X} (h : SqBound s f b) (ht : t ⊆ s) : SqBound t f b :=
  ⟨h.nonneg,(Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)).trans h.sq⟩

theorem neg (h : SqBound s f b) : SqBound s (fun x => -f x) b :=
  h.of_le (fun _ _ => (abs_neg _).le)

theorem mul (h : SqBound s f b) (hc : 0 ≤ c) : SqBound s (fun x => c*f x) (c*b) := by
  refine ⟨mul_nonneg hc h.nonneg,?_⟩
  simp only [mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h.sq (sq_nonneg _)

theorem add (h : SqBound s f b) (k : SqBound s g c) :
    SqBound s (fun x => f x + g x) (b+c) := by
  have hp : (∑ x ∈ s, f x*g x)^2 ≤ (b*c)^2 := by
    rw [mul_pow]
    exact (Finset.sum_mul_sq_le_sq_mul_sq s f g).trans
      (mul_le_mul h.sq k.sq (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
  have he := (le_abs_self _).trans (sq_le_sq.mp hp)
  rw [abs_of_nonneg (mul_nonneg h.nonneg k.nonneg)] at he
  refine ⟨add_nonneg h.nonneg k.nonneg,?_⟩
  simp only [add_sq,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  linarith only [h.sq,k.sq,he]

theorem sub (h : SqBound s f b) (k : SqBound s g c) :
    SqBound s (fun x => f x - g x) (b+c) := h.add k.neg

theorem sum (t : Finset Y) {F : Y → X → ℝ} {C : Y → ℝ}
    (h : ∀ y ∈ t, SqBound s (F y) (C y)) :
    SqBound s (fun x => ∑ y ∈ t, F y x) (∑ y ∈ t, C y) := by
  induction t using Finset.induction_on with
  | empty => simpa using zero s
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod [Fintype X] [Fintype Y] {f : X → ℝ} {g : Y → ℝ}
    (h : SqBound Finset.univ f b) (k : SqBound Finset.univ g c) :
    SqBound Finset.univ (fun p : X × Y => f p.1*g p.2) (b*c) := by
  refine ⟨mul_nonneg h.nonneg k.nonneg,?_⟩
  rw [Fintype.sum_prod_type]
  simp only [mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_mul h.sq k.sq (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)

theorem sum_card (t : Finset Y) {F : Y → X → ℝ} {C : Y → ℝ} {n : ℕ}
    (h : ∀ y ∈ t, SqBound s (F y) (C y)) (ht : t.card ≤ n) (hb : 0 ≤ b)
    (hc : (∑ y ∈ t, C y ^ 2) ≤ b^2) :
    SqBound s (fun x => ∑ y ∈ t, F y x) (Real.sqrt n * b) := by
  apply (sum t h).mono
  have h₁ := Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) C
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h₁
  apply (le_abs_self _).trans
  rw [← abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hb)]
  apply sq_le_sq.mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact h₁.trans (mul_le_mul (by exact_mod_cast ht) hc
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))

end SqBound

variable {d : ℕ}

theorem pair_mass_le {s : Finset (Pair d)} {f : Pair d → ℝ}
    (h : ∀ p ∈ s, f p ≠ 0 → head p.1 ∧ head p.2) :
    ∑ p ∈ s, (f p)^2 ≤ ∑ i : Fin (4*d), ∑ l : Fin (4*d), (f (some i,some l))^2 := by
  let g (p : Pair d) := if head p.1 ∧ head p.2 then (f p)^2 else 0
  have he : ∑ p ∈ s, (f p)^2 = ∑ p ∈ s, g p := by
    refine Finset.sum_congr rfl ?_
    intro p hp
    by_cases hz : f p = 0
    · simp [g,hz]
    · exact (ite_eq_left (h p hp hz)).symm
  rw [he]
  apply le_trans (b := ∑ p, g p)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
      by unfold g; split <;> positivity)
  · rw [Fintype.sum_prod_type,Fintype.sum_option]
    simp only [g,head,false_and,ite_false,Finset.sum_const_zero,zero_add]
    apply Finset.sum_le_sum
    intro i _
    rw [Fintype.sum_option]
    simp only [and_false,ite_false,zero_add]
    exact Finset.sum_le_sum fun _ _ => by split; exact le_rfl; exact sq_nonneg _

end StrictPolya.Rows
end
end

/-! ## Restriction of Frobenius estimates to the live, noncentral row pairs -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ}

abbrev AuxPair (d : ℕ) := Fin (4*d) × Fin (4*d)

def auxPair (p : AuxPair d) : Pair d := (some p.1,some p.2)

def livePairs (ξ η : Ambient d) (s : Finset (Pair d)) : Finset (AuxPair d) :=
  Finset.univ.filter fun p => auxPair p ∈ s ∧ ξ ∈ fullHeadSupport (some p.1) ∧
    η ∈ fullHeadSupport (some p.2) ∧ p.1 ≠ p.2

theorem mem_livePairs {s : Finset (Pair d)} {ξ η : Ambient d} {p : AuxPair d} :
    p ∈ livePairs ξ η s ↔ auxPair p ∈ s ∧ ξ ∈ fullHeadSupport (some p.1) ∧
      η ∈ fullHeadSupport (some p.2) ∧ p.1 ≠ p.2 := by
  simp [livePairs]

def residualAux (hd : 100000000 ≤ d) (ξ η : Ambient d) (p : AuxPair d) : ℝ :=
  residualCoefficient hd (some p.1) (some p.2) ξ η

theorem residualMass_eq (hd : 100000000 ≤ d) (ξ η : Ambient d) (s : Finset (Pair d)) :
    residualMass hd ξ η s = ∑ p ∈ livePairs ξ η s, (residualAux hd ξ η p)^2 := by
  let f (p : Pair d) := (residualCoefficient hd p.1 p.2 ξ η)^2
  have ht : (livePairs ξ η s).image auxPair ⊆ s := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (mem_livePairs.mp hq).1
  have he : ∑ p ∈ (livePairs ξ η s).image auxPair, f p = ∑ p ∈ s, f p := by
    apply Finset.sum_subset ht
    rintro ⟨u,v⟩ hp hn
    change (residualCoefficient hd u v ξ η)^2 = 0
    suffices residualCoefficient hd u v ξ η = 0 by simp [this]
    by_contra h
    obtain ⟨hx,hy,hne⟩ := residual_nonzero h
    cases u with
    | none => exact False.elim hx.2
    | some i =>
      cases v with
      | none => exact False.elim hy.2
      | some l =>
        exact hn (Finset.mem_image.mpr ⟨(i,l),mem_livePairs.mpr ⟨hp,hx,hy,
          fun h' => hne (congrArg some h')⟩,rfl⟩)
  have hi : Function.Injective (auxPair (d := d)) := by
    rintro ⟨i,l⟩ ⟨j,k⟩ he
    simpa only [auxPair,Prod.mk.injEq,Option.some.injEq] using he
  rw [Finset.sum_image hi.injOn] at he
  exact he.symm

theorem residualAux_swap (hd : 100000000 ≤ d) (ξ η : Ambient d) (p : AuxPair d) :
    residualAux hd η ξ p.swap = residualAux hd ξ η p :=
  residualCoefficient_swap hd _ _ _ _

theorem residualAux_eval (hd : 100000000 ≤ d) {ξ η : Ambient d}
    {s : Finset (Pair d)} {p : AuxPair d} (hp : p ∈ livePairs ξ η s) :
    residualAux hd ξ η p =
      correctedCoefficient hd (fields hd) (some p.1) (some p.2) ξ η -
        (if p.1 < p.2 then shortOrdered p.1 p.2 ξ η else shortOrdered p.2 p.1 η ξ) := by
  obtain ⟨_,hx,hy,hne⟩ := mem_livePairs.mp hp
  rw [residualAux,residualCoefficient,retainedCoefficient,
    ite_eq_left ⟨hx,hy,by simpa using hne⟩,shortCoefficient,ite_eq_left ⟨hx,hy⟩]
  rcases lt_or_gt_of_ne hne with h|h
  · simp [h]
  · simp [h,h.not_gt]

theorem livePairs_prefix {n : ℕ} {ξ η : Ambient d} {s : Finset (Pair d)}
    (hs : ∀ p ∈ s, Prefix n p.1 ∧ Prefix n p.2) {p : AuxPair d} (hp : p ∈ livePairs ξ η s) :
    (axis p.1).val < n ∧ (axis p.2).val < n := by
  obtain ⟨h,hx,hy,_⟩ := mem_livePairs.mp hp
  exact ⟨(hs _ h).1 hx.2,(hs _ h).2 hy.2⟩

def signedPrefix (n : ℕ) (ξ : Ambient d) : Finset (Fin (4*d)) :=
  Finset.univ.filter fun j =>
    firstList j = true ∧ (axis j).val < n ∧ 0 < signedCoord j ξ

theorem mem_signedPrefix {n : ℕ} {ξ : Ambient d} {j : Fin (4*d)} :
    j ∈ signedPrefix n ξ ↔ firstList j = true ∧ (axis j).val < n ∧ 0 < signedCoord j ξ := by
  simp [signedPrefix]

theorem prefix_inj (n : ℕ) (ξ : Ambient d) :
    Set.InjOn axis (signedPrefix n ξ : Set (Fin (4*d))) := by
  intro i hi l hl he
  obtain ⟨h₁,_,h₂⟩ := mem_signedPrefix.mp hi
  obtain ⟨h₃,_,h₄⟩ := mem_signedPrefix.mp hl
  rcases lt_trichotomy i l with h|h|h
  · rw [opposite_axis_coord h₃ h he ξ] at h₂
    linarith only [h₂,h₄]
  · exact h
  · rw [opposite_axis_coord h₁ h he.symm ξ] at h₄
    linarith only [h₂,h₄]

theorem signedPrefix_card (n : ℕ) (ξ : Ambient d) : (signedPrefix n ξ).card ≤ n := by
  let f (j : Fin (4*d)) := (axis j).val
  have h₁ : Set.MapsTo f ↑(signedPrefix n ξ) ↑(Finset.range n) :=
    fun _ hj => Finset.mem_range.mpr (mem_signedPrefix.mp hj).2.1
  have h₂ : Set.InjOn f ↑(signedPrefix n ξ) :=
    fun _ hi _ hl he => prefix_inj n ξ hi hl (Fin.ext he)
  exact (Finset.card_le_card_of_injOn f h₁ h₂).trans_eq (Finset.card_range n)

def headSteps (d : ℕ) : Finset (Fin (4*d)) :=
  Finset.univ.filter (fun j => head (some j))

theorem headSteps_card (d : ℕ) : (headSteps d).card ≤ 3000 := by
  have h₁ : Set.MapsTo (fun j : Fin (4*d) => j.val) (headSteps d) ↑(Finset.range 3000) := by
    intro j hj
    change j ∈ headSteps d at hj
    exact Finset.mem_range.mpr (show head (some j) from (Finset.mem_filter.mp hj).2)
  exact (Finset.card_le_card_of_injOn Fin.val h₁ Fin.val_injective.injOn).trans_eq
    (Finset.card_range 3000)

end StrictPolya.Rows
end
end

/-! ## Frobenius estimates for the two sine orientations and cosine blocks -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} {ξ η : Ambient d} {s : Finset (AuxPair d)}
  {f : AuxPair d → ℝ} {a b : ℝ}

theorem channel_mass (j : Fin (4*d)) (ξ : Ambient d) :
    ∑ i : Fin (4*d), (channel j i ξ)^2 ≤ 1 := by
  have h := (masks d).outgoing_sum_sq ξ j.isLt
  rw [Fintype.sum_option] at h
  unfold channel
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) h.le

theorem channel_sqBound (j : Fin (4*d)) (ξ : Ambient d) :
    SqBound Finset.univ (fun i => channel j i ξ) 1 :=
  ⟨zero_le_one,by simpa only [one_pow] using channel_mass j ξ⟩

theorem central_sqBound (ξ : Ambient d) : SqBound Finset.univ (fun i => central i ξ) 1 := by
  have h := (masks d).outgoing_sum_sq ξ (Nat.zero_le _)
  rw [Fintype.sum_option] at h
  simp only [Masks.outgoing_central] at h
  refine ⟨zero_le_one,?_⟩
  rw [one_pow]
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) h.le

theorem sum_sine_right (w : Fin (4*d) → ℝ) (hw : ∀ i, 0 ≤ w i) (η : Ambient d)
    (s : Finset (AuxPair d)) :
    ∑ p ∈ s, w p.1 * (channel p.1 p.2 η)^2 ≤ ∑ i, w i := by
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun _ _ _ => mul_nonneg (hw _) (sq_nonneg _)))
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  simp only [← Finset.mul_sum]
  exact mul_le_of_le_one_right (hw _) (channel_mass _ _)

theorem sum_sine_left (w : Fin (4*d) → ℝ) (hw : ∀ i, 0 ≤ w i) (ξ : Ambient d)
    (s : Finset (AuxPair d)) :
    ∑ p ∈ s, w p.2 * (channel p.2 p.1 ξ)^2 ≤ ∑ i, w i := by
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun _ _ _ => mul_nonneg (hw _) (sq_nonneg _)))
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  simp only [← Finset.mul_sum]
  exact mul_le_of_le_one_right (hw _) (channel_mass _ _)

theorem sum_sine (w : Fin (4*d) → ℝ) (hw : ∀ i, 0 ≤ w i) (ξ η : Ambient d)
    (s : Finset (AuxPair d)) :
    (∑ p ∈ s, (w p.1 * (channel p.1 p.2 η)^2 + w p.2 * (channel p.2 p.1 ξ)^2)) ≤
      2 * ∑ i, w i := by
  rw [Finset.sum_add_distrib,two_mul]
  exact add_le_add (sum_sine_right w hw η s) (sum_sine_left w hw ξ s)

theorem sum_cosine (j : Fin (4*d)) (ξ η : Ambient d) (s : Finset (AuxPair d)) :
    ∑ p ∈ s, (channel j p.1 ξ * channel j p.2 η)^2 ≤ 1 := by
  have h := (((channel_sqBound j ξ).prod (channel_sqBound j η)).subset
    (Finset.subset_univ s)).sq
  simpa only [mul_one,one_pow] using h

theorem sine_sqBound {w : Fin (4*d) → ℝ}
    (hne : ∀ p ∈ s, p.1 ≠ p.2)
    (h₁ : ∀ p ∈ s, p.1 < p.2 → |f p| ≤ w p.1 * channel p.1 p.2 η)
    (h₂ : ∀ p ∈ s, p.2 < p.1 → |f p| ≤ w p.2 * channel p.2 p.1 ξ)
    (hb : 0 ≤ b) (hw : 2 * (∑ i, (w i)^2) ≤ b^2) : SqBound s f b := by
  refine ⟨hb,le_trans ?_ ((sum_sine (fun i => (w i)^2) (fun _ => sq_nonneg _) ξ η s).trans hw)⟩
  refine Finset.sum_le_sum fun p hp => ?_
  simp only [← mul_pow]
  rcases lt_or_gt_of_ne (hne p hp) with h|h
  · exact (sq_le_sq.mpr ((h₁ p hp h).trans (le_abs_self _))).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · exact (sq_le_sq.mpr ((h₂ p hp h).trans (le_abs_self _))).trans
      (le_add_of_nonneg_left (sq_nonneg _))

theorem cosine_sqBound {j : Fin (4*d)} (hb : 0 ≤ b)
    (h : ∀ p ∈ s, |f p| ≤ b * (channel j p.1 ξ * channel j p.2 η)) :
    SqBound s f b := by
  refine ⟨hb,?_⟩
  apply le_trans (b := ∑ p ∈ s, (b * (channel j p.1 ξ * channel j p.2 η))^2)
  · exact Finset.sum_le_sum fun p hp => sq_le_sq.mpr ((h p hp).trans (le_abs_self _))
  · simp only [mul_pow b,← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (sum_cosine _ _ _ _)

/-- A single varying step has two disjoint orientations of a sine interaction
    and a block of later-by-later cosine interactions. -/
theorem sum_step {j : Fin (4*d)} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ p ∈ s, f p ^ 2 ≤
      ((if p.1 = j then a else 0) * (channel p.1 p.2 η)^2 +
       (if p.2 = j then a else 0) * (channel p.2 p.1 ξ)^2) +
       b * (channel j p.1 ξ * channel j p.2 η)^2) :
    ∑ p ∈ s, f p ^ 2 ≤ 2*a+b := by
  let w (i : Fin (4*d)) := if i = j then a else 0
  have hw : ∀ i, 0 ≤ w i := by intro i; unfold w; split; exact ha; exact le_rfl
  have he : ∑ i, w i = a := by simp [w]
  have hs := sum_sine w hw ξ η s
  rw [he] at hs
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add hs (mul_le_of_le_one_right hb (sum_cosine _ _ _ _))

end StrictPolya.Rows
end
end

/-! ## Frobenius control of the true field correction on arbitrary prefixes -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} (hd : 100000000 ≤ d)

def prefixField (n : ℕ) (ξ v : Ambient d) (i : Fin (4*d)) : ℝ :=
  if (axis i).val < n then rowAction hd (fields hd) (some i) ξ v else 0

theorem prefixField_sum (n : ℕ) (ξ v : Ambient d) :
    (∑ i, (prefixField hd n ξ v i)^2) = ∑ i : Step,
      if (axis (step hd i)).val < n then fieldMoment hd i ξ v else 0 := by
  let t := Finset.univ.image (step hd)
  have he : (∑ i ∈ t, (prefixField hd n ξ v i)^2) = ∑ i, (prefixField hd n ξ v i)^2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hn : (some i : Index (4*d)) ∉ Set.range (row hd) := by
      rintro ⟨j,hj⟩
      exact hi (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,Option.some.inj hj⟩)
    simp [prefixField,rowAction_other hd _ hn]
  rw [← he,show t = _ from rfl,Finset.sum_image (step_injective hd).injOn]
  apply Finset.sum_congr rfl
  intro i _
  rw [prefixField]
  change (if _ then rowAction hd _ (row hd i) _ _ else _) ^ 2 = _
  rw [rowAction_row]
  split
  · exact fieldAction_sq hd i ξ v
  · norm_num

theorem prefixField_sqBound (n : ℕ) (ξ v : Ambient d) {c : ℝ}
    (hc : 0 ≤ c) (hv : ∀ k : Fin d, k.val < n → |v k| ≤ c) :
    SqBound Finset.univ (prefixField hd n ξ v) (turnRate*c) := by
  refine ⟨mul_nonneg turnRate_pos.le hc,?_⟩
  rw [prefixField_sum]
  by_cases ha : ∃ j i : Step, fieldEntry hd j i ξ ≠ 0
  · obtain ⟨j,i,hi⟩ := ha
    rw [mul_pow]
    apply le_trans (b := ∑ k, (fieldEntry hd j k ξ)^2 * c^2)
    · apply Finset.sum_le_sum
      intro k _
      split
      · rename_i hk
        unfold fieldMoment
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · by_cases h : fieldEntry hd j k ξ = 0
          · simp [h]
          · have hj : (axis (step hd j)).val < n := by
              rcases fieldEntry_order hd h with he|rfl
              · exact Nat.lt_trans he hk
              · exact hk
            exact mul_le_mul_of_nonneg_left
              (sq_le_sq.mpr ((hv _ hj).trans (le_abs_self _))) (sq_nonneg _)
        · intro l _ hl
          have h : fieldEntry hd l k ξ = 0 :=
            by_contra fun hn => hl (fieldEntry_disjoint hd hn hi)
          simp [h]
      · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (fieldEntry_sum_sq hd j ξ) (sq_nonneg _)
  · push Not at ha
    simp only [fieldMoment,ha,zero_pow (by norm_num : 2 ≠ 0),zero_mul,
      Finset.sum_const_zero,ite_self]
    exact sq_nonneg _

def fieldPerturbation (ξ η : Ambient d) (p : AuxPair d) : ℝ :=
  central p.1 ξ * rowAction hd (fields hd) (some p.2) η (ξ-η) -
    rowAction hd (fields hd) (some p.1) ξ (ξ-η) * central p.2 η

theorem fieldPerturbation_bound (n : ℕ) (ξ η : Ambient d) {c : ℝ}
    (hc : 0 ≤ c) (hv : ∀ k : Fin d, k.val < n → |ξ k-η k| ≤ c)
    {s : Finset (AuxPair d)} (hs : ∀ p ∈ s, (axis p.1).val < n ∧ (axis p.2).val < n) :
    SqBound s (fieldPerturbation hd ξ η) (2*(turnRate*c)) := by
  have h₁ := prefixField_sqBound hd n ξ (ξ-η) hc hv
  have h₂ := prefixField_sqBound hd n η (ξ-η) hc hv
  have ht := (((central_sqBound ξ).prod h₂).sub (h₁.prod (central_sqBound η))).subset
    (Finset.subset_univ s)
  rw [one_mul,mul_one,← two_mul] at ht
  apply ht.congr
  intro p hp
  simp only [prefixField,ite_eq_left (hs p hp).1,ite_eq_left (hs p hp).2,fieldPerturbation]

theorem corrected_eq_raw_add (ξ η : Ambient d) (p : AuxPair d) :
    correctedCoefficient hd (fields hd) (some p.1) (some p.2) ξ η =
      rotationProduct (system d) ξ η (some p.1) (some p.2) + fieldPerturbation hd ξ η p := by
  rw [correctedCoefficient,fieldPerturbation,central,central]
  ring

end StrictPolya.Rows
end
end

/-! ## Ordering the two orientations and isolating the varying step -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real

variable {d : ℕ}

abbrev OrderedFn (d : ℕ) := Fin (4*d) → Fin (4*d) → Ambient d → Ambient d → ℝ

def orient (a : OrderedFn d) (ξ η : Ambient d) (p : AuxPair d) : ℝ :=
  if p.1 < p.2 then a p.1 p.2 ξ η else a p.2 p.1 η ξ

def rawFirst (i l : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  sin (angle i ξ - angle i η) * channel i l η

def rawLater (j i l : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  if j < i then
    (cos (angle j ξ - angle j η) - 1) * (channel j i ξ * channel j l η)
  else 0

def shortFirst (i l : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  if axis i < axis l then shortSine i l ξ η * sineChannel i l ξ η else 0

def shortLater (j i l : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  if j < i ∧ axis j < axis i ∧ axis i < axis l then
    shortCosine j i l ξ η * cosineChannel j i l ξ η
  else 0

def firstDelta (i l : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  rawFirst i l ξ η - shortFirst i l ξ η

def laterDelta (j i l : Fin (4*d)) (ξ η : Ambient d) : ℝ :=
  rawLater j i l ξ η - shortLater j i l ξ η

def rawAux (ξ η : Ambient d) (p : AuxPair d) : ℝ :=
  rotationProduct (system d) ξ η (some p.1) (some p.2)

theorem rawAux_swap (ξ η : Ambient d) (p : AuxPair d) :
    rawAux η ξ p.swap = rawAux ξ η p := by
  rw [rawAux,rawAux,rotationProduct_apply,rotationProduct_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

variable {i j l : Fin (4*d)} {ξ η : Ambient d} {s : Finset (Pair d)}

theorem rawAux_split (hil : i < l) (ξ η : Ambient d) :
    rawAux ξ η (i,l) = rawFirst i l ξ η + ∑ j, rawLater j i l ξ η := by
  simp only [rawAux,rawFirst,rawLater,← Finset.sum_filter]
  exact (masks d).rotationProduct_ordered ξ η i l hil

theorem shortOrdered_split (i l : Fin (4*d)) (ξ η : Ambient d) :
    shortOrdered i l ξ η = shortFirst i l ξ η + ∑ j, shortLater j i l ξ η := by
  by_cases h : axis i < axis l
  · simp only [shortOrdered,shortFirst,shortLater,h,and_true,ite_true,Finset.sum_filter]
  · simp [shortOrdered,shortFirst,shortLater,h]

theorem ordered_delta_split (hil : i < l) (ξ η : Ambient d) :
    rawAux ξ η (i,l) - shortOrdered i l ξ η =
      firstDelta i l ξ η + ∑ j, laterDelta j i l ξ η := by
  rw [rawAux_split hil,shortOrdered_split,firstDelta]
  simp only [laterDelta,Finset.sum_sub_distrib]
  ring

theorem orient_split (hd : 100000000 ≤ d) {p : AuxPair d} (hp : p ∈ livePairs ξ η s) :
    residualAux hd ξ η p =
      (orient firstDelta ξ η p + ∑ j, orient (laterDelta j) ξ η p) +
        fieldPerturbation hd ξ η p := by
  obtain ⟨i,l⟩ := p
  rw [residualAux_eval hd hp,corrected_eq_raw_add,add_sub_right_comm]
  congr 1
  have hne : i ≠ l := (mem_livePairs.mp hp).2.2.2
  rcases lt_or_gt_of_ne hne with h|h
  · simp only [orient,ite_eq_left h]
    exact ordered_delta_split h ξ η
  · simp only [orient,ite_eq_right h.not_gt]
    change rawAux ξ η (i,l) - _ = _
    rw [← rawAux_swap ξ η (i,l)]
    exact ordered_delta_split h η ξ

theorem orient_outer (hd : 100000000 ≤ d) {p : AuxPair d} (hp : p ∈ livePairs ξ η s) :
    residualAux hd ξ η p =
      (rawAux ξ η p - (orient shortFirst ξ η p + ∑ j ∈ headSteps d, orient (shortLater j) ξ η p)) +
        fieldPerturbation hd ξ η p := by
  have ht : ∑ j ∈ headSteps d, orient (shortLater j) ξ η p =
      ∑ j, orient (shortLater j) ξ η p := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    obtain ⟨_,hx,hy,_⟩ := mem_livePairs.mp hp
    have hn : ¬head (some j) := fun h' => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
    have h₁ : ¬j < p.1 := fun h' => hn (Nat.lt_trans h' hx.2)
    have h₂ : ¬j < p.2 := fun h' => hn (Nat.lt_trans h' hy.2)
    simp [orient,shortLater,h₁,h₂]
  rw [ht,residualAux_eval hd hp,corrected_eq_raw_add,add_sub_right_comm]
  by_cases h : p.1 < p.2
  · simp only [orient,ite_eq_left h,shortOrdered_split,rawAux]
  · simp only [orient,ite_eq_right h,shortOrdered_split,rawAux]

theorem shortFirst_bound (hil : i < l) (ξ η : Ambient d) :
    |shortFirst i l ξ η| ≤ 4 * channel i l η := by
  rw [shortFirst]
  split
  · rw [abs_mul,abs_of_nonneg (sineChannel_nonneg _ _ _ _)]
    exact mul_le_mul (shortSine_uniform _ _ _ _) (sineChannel_le hil _ _)
      (sineChannel_nonneg _ _ _ _) (by norm_num)
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) (channel_nonneg _ _ _)

theorem shortLater_bound (hil : i < l) (j : Fin (4*d)) (ξ η : Ambient d) :
    |shortLater j i l ξ η| ≤ 4 * (channel j i ξ * channel j l η) := by
  rw [shortLater]
  split
  · rename_i h
    rw [abs_mul,abs_of_nonneg (cosineChannel_nonneg _ _ _ _ _)]
    exact mul_le_mul (shortCosine_uniform _ _ _ _ _) (cosineChannel_le h.1 hil _ _)
      (cosineChannel_nonneg _ _ _ _ _) (by norm_num)
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (channel_nonneg _ _ _) (channel_nonneg _ _ _))

end StrictPolya.Rows
end
end

/-! ## A dimension-free bound for outer displacements -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} {ξ η : Ambient d}

theorem rotationProduct_orthogonal (S : System d n) (ξ η : Ambient d) :
    rotationProduct S ξ η * (rotationProduct S ξ η).transpose = 1 := by
  rw [rotationProduct,Matrix.transpose_mul,Matrix.transpose_transpose,← Matrix.mul_assoc,
    Matrix.mul_assoc (S.rotation ξ),mul_eq_one_comm.mp (S.orthogonal η),Matrix.mul_one,
    S.orthogonal]

theorem rawAux_mass (ξ η : Ambient d) (i : Fin (4*d)) :
    (∑ l, (rawAux ξ η (i,l))^2) ≤ 1 := by
  have he := congrArg (fun M : Matrix (Index (4*d)) (Index (4*d)) ℝ => M (some i) (some i))
    (rotationProduct_orthogonal (system d) ξ η)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,← sq] at he
  rw [Fintype.sum_option] at he
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans he.le

theorem rawAux_bound (ξ η : Ambient d) (s : Finset (Pair d)) :
    SqBound (livePairs ξ η s) (rawAux ξ η) 55 := by
  refine ⟨by norm_num,?_⟩
  have hs : livePairs ξ η s ⊆ headSteps d ×ˢ Finset.univ := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(mem_livePairs.mp hp).2.1.2⟩,Finset.mem_univ _⟩
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_product]
  apply le_trans (Finset.sum_le_sum fun i _ => rawAux_mass ξ η i)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  exact (show ((headSteps d).card : ℝ) ≤ 3000 by exact_mod_cast headSteps_card d).trans
    (by norm_num)

theorem shortFirst_outer (ξ η : Ambient d) (s : Finset (Pair d)) :
    SqBound (livePairs ξ η s) (orient shortFirst ξ η) 320 := by
  let w (i : Fin (4*d)) : ℝ := if i ∈ headSteps d then 4 else 0
  apply sine_sqBound (ξ := ξ) (η := η) (w := w) (fun p hp => (mem_livePairs.mp hp).2.2.2)
  · intro p hp h
    have hi : p.1 ∈ headSteps d := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(mem_livePairs.mp hp).2.1.2⟩
    rw [orient,ite_eq_left h,show w p.1 = 4 from ite_eq_left hi]
    exact shortFirst_bound h ξ η
  · intro p hp h
    have hi : p.2 ∈ headSteps d := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(mem_livePairs.mp hp).2.2.1.2⟩
    rw [orient,ite_eq_right h.not_gt,show w p.2 = 4 from ite_eq_left hi]
    exact shortFirst_bound h η ξ
  · norm_num
  · have he : (∑ i, (w i)^2) = ∑ _i ∈ headSteps d, (4:ℝ)^2 := by
      rw [← Finset.sum_filter_of_ne (p := fun i => i ∈ headSteps d)]
      · simp [w]
      · intro i _ hi
        by_contra hn
        simp [w,hn] at hi
    rw [he]
    simp only [Finset.sum_const,nsmul_eq_mul]
    linarith only [show ((headSteps d).card : ℝ) ≤ 3000 by exact_mod_cast headSteps_card d]

theorem shortLater_outer (ξ η : Ambient d) (s : Finset (Pair d)) :
    SqBound (livePairs ξ η s)
      (fun p => ∑ j ∈ headSteps d, orient (shortLater j) ξ η p) 12000 := by
  refine (SqBound.sum (headSteps d) (C := fun _ => 4) ?_).mono ?_
  · intro j _
    apply cosine_sqBound (j := j) (ξ := ξ) (η := η) (by norm_num)
    intro p hp
    rcases lt_or_gt_of_ne (mem_livePairs.mp hp).2.2.2 with h|h
    · rw [orient,ite_eq_left h]
      exact shortLater_bound h j ξ η
    · rw [orient,ite_eq_right h.not_gt,mul_comm (channel j p.1 ξ)]
      exact shortLater_bound h j η ξ
  · simp only [Finset.sum_const,nsmul_eq_mul]
    linarith only [show ((headSteps d).card : ℝ) ≤ 3000 by exact_mod_cast headSteps_card d]

theorem residual_outer (hd : 100000000 ≤ d) (ξ η : Ambient d) (s : Finset (Pair d)) :
    residualMass hd ξ η s ≤ 2*20000^2 + 8*turnRate^2*‖ξ-η‖^2 := by
  have h₁ := (rawAux_bound ξ η s).sub ((shortFirst_outer ξ η s).add (shortLater_outer ξ η s))
  have h₂ := fieldPerturbation_bound hd d ξ η (norm_nonneg (ξ-η))
    (fun k _ => by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (ξ-η) k)
    (s := livePairs ξ η s) (fun p _ => ⟨(axis p.1).isLt,(axis p.2).isLt⟩)
  have h := ((h₁.mono (show (55:ℝ)+(320+12000) ≤ 20000 by norm_num)).add h₂).congr
    (g := residualAux hd ξ η) (fun _ hp => (orient_outer hd hp).symm)
  rw [residualMass_eq]
  exact h.sq.trans (by nlinarith only [sq_nonneg (20000 - 2*(turnRate*‖ξ-η‖))])

end StrictPolya.Rows
end
end

/-! ## Signed support and pointwise estimates for the common prefix bound -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


open Real

variable {d : ℕ} {i j l : Fin (4*d)} {ξ η : Ambient d}

theorem firstDelta_bound (hil : i < l) (hi : firstList i = true) (ξ η : Ambient d) :
    |firstDelta i l ξ η| ≤
      3*(turnRate*|signedCoord i ξ - signedCoord i η|) * channel i l η := by
  have h₁ : |rawFirst i l ξ η| ≤ (turnRate*|signedCoord i ξ - signedCoord i η|) * channel i l η := by
    rw [rawFirst,abs_mul,abs_of_nonneg (channel_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right
      (abs_sin_le_abs.trans (angle_lipschitz hi ξ η)) (channel_nonneg _ _ _)
  have h₂ : |shortFirst i l ξ η| ≤
      2*(turnRate*|signedCoord i ξ - signedCoord i η|) * channel i l η := by
    unfold shortFirst
    split
    · rw [abs_mul,abs_of_nonneg (sineChannel_nonneg _ _ _ _)]
      exact mul_le_mul (shortSine_bound _ _ _ _) (sineChannel_le hil ξ η)
        (sineChannel_nonneg _ _ _ _) (by have := turnRate_pos; positivity)
    · rw [abs_zero]
      exact mul_nonneg (by have := turnRate_pos; positivity) (channel_nonneg _ _ _)
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem angle_cosine_bound (hj : firstList j = true)
    (hv : |signedCoord j ξ - signedCoord j η| < 2*shortRadius) :
    |cos (angle j ξ - angle j η)-1| ≤
      turnRate*shortRadius * (turnRate*|signedCoord j ξ - signedCoord j η|) := by
  apply (cos_sub_one_bound _).trans
  let c := turnRate*|signedCoord j ξ - signedCoord j η|
  have h₁ : |angle j ξ - angle j η| ≤ c := angle_lipschitz hj ξ η
  have h₂ : c ≤ turnRate*(2*shortRadius) := mul_le_mul_of_nonneg_left hv.le turnRate_pos.le
  have h₃ : (angle j ξ - angle j η)^2 ≤ c^2 := sq_le_sq.mpr (h₁.trans (le_abs_self _))
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂ ((abs_nonneg _).trans h₁)]

theorem laterDelta_bound (hil : i < l) (hj : firstList j = true)
    (hv : |signedCoord j ξ - signedCoord j η| < 2*shortRadius) :
    |laterDelta j i l ξ η| ≤
      2.2*(turnRate*|signedCoord j ξ - signedCoord j η|) * (channel j i ξ * channel j l η) := by
  let k := turnRate*|signedCoord j ξ - signedCoord j η|
  let m := channel j i ξ * channel j l η
  have hk : 0 ≤ k := mul_nonneg turnRate_pos.le (abs_nonneg _)
  have hm : 0 ≤ m := mul_nonneg (channel_nonneg _ _ _) (channel_nonneg _ _ _)
  have h₁ : |rawLater j i l ξ η| ≤ turnRate*shortRadius*k*m := by
    unfold rawLater
    split
    · rw [abs_mul,abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_right (angle_cosine_bound hj hv) hm
    · rw [abs_zero]
      have := turnRate_pos
      have := shortRadius_pos
      positivity
  have h₂ : |shortLater j i l ξ η| ≤ (1+1.5*turnRate*shortRadius)*k*m := by
    have := turnRate_pos
    have := shortRadius_pos
    unfold shortLater
    split
    · rename_i h
      rw [abs_mul,abs_of_nonneg (cosineChannel_nonneg _ _ _ _ _)]
      exact mul_le_mul (shortCosine_bound _ _ _ _ _) (cosineChannel_le h.1 hil ξ η)
        (cosineChannel_nonneg _ _ _ _ _) (by positivity)
    · rw [abs_zero]
      positivity
  apply (abs_sub _ _).trans
  apply (add_le_add h₁ h₂).trans
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ hm
  apply mul_le_mul_of_nonneg_right _ hk
  unfold shortRadius
  linarith only [turnRate_lt]

theorem laterDelta_vanish (hx : signedCoord j ξ ≤ 0.05) (hy : signedCoord j η ≤ 0.05)
    (i l : Fin (4*d)) : laterDelta j i l ξ η = 0 := by
  have hs : ¬ TransitionHit j ξ η := fun h => by linarith only [hx,h.positive.1]
  have hlow : 0.05 ≤ lowStart j := by
    unfold lowStart
    linarith only [(lowerEdge_bounds (axis j)).1]
  simp [laterDelta,rawLater,angle_below (hx.trans hlow),angle_below (hy.trans hlow),
    shortLater,shortCosine_vanish hs]

theorem signedCoord_dist (j : Fin (4*d)) (ξ η : Ambient d) :
    |signedCoord j ξ - signedCoord j η| = |ξ (axis j) - η (axis j)| := by
  rw [← signedCoord_sub,abs_signedCoord]
  rfl

theorem signedCoord_live (hi : ξ ∈ fullHeadSupport (some i)) :
    0 < signedCoord i ξ :=
  lt_trans (by linarith only [(lowerEdge_bounds (axis i)).1]) (support_signedCoord i ξ hi.1).1

theorem signedCoord_live_other (hd : 100000000 ≤ d) (hi : η ∈ fullHeadSupport (some i))
    (hv : ∀ k : Fin d, k.val < 1500 → |ξ k - η k| < 2*shortRadius) :
    0 < signedCoord i ξ := by
  have h := hv _ (head_axis hd hi.2)
  rw [← signedCoord_dist i] at h
  unfold shortRadius at h
  linarith only [(abs_lt.mp h).1,(support_signedCoord i η hi.1).1,
    (lowerEdge_bounds (axis i)).1]

theorem orient_later_vanish (hd : 100000000 ≤ d) {n : ℕ} {p : AuxPair d}
    (hp : head (some p.1) ∧ head (some p.2))
    (hn : (axis p.1).val < n ∧ (axis p.2).val < n)
    (hv : ∀ k : Fin d, k.val < 1500 → |ξ k - η k| < 2*shortRadius)
    (hj : j ∉ signedPrefix n ξ) : orient (laterDelta j) ξ η p = 0 := by
  have vanish (u : Fin (4*d)) (hu : head (some u)) (hn' : (axis u).val < n) (hju : j < u) :
      signedCoord j ξ ≤ 0.05 ∧ signedCoord j η ≤ 0.05 := by
    have hjh : head (some j) := Nat.lt_trans hju hu
    have hja := axis_first_mono (head_first hd hu) hju.le
    have h₀ : signedCoord j ξ ≤ 0 :=
      le_of_not_gt (fun h' => hj (mem_signedPrefix.mpr
        ⟨head_first hd hjh,Nat.lt_of_le_of_lt hja hn',h'⟩))
    have h := hv _ (head_axis hd hjh)
    rw [← signedCoord_dist j] at h
    unfold shortRadius at h
    exact ⟨by linarith only [h₀],by linarith only [h₀,(abs_lt.mp h).1]⟩
  unfold orient
  split
  · by_cases h : j < p.1
    · exact laterDelta_vanish (vanish _ hp.1 hn.1 h).1 (vanish _ hp.1 hn.1 h).2 _ _
    · simp [laterDelta,rawLater,shortLater,h]
  · by_cases h : j < p.2
    · exact laterDelta_vanish (vanish _ hp.2 hn.2 h).2 (vanish _ hp.2 hn.2 h).1 _ _
    · simp [laterDelta,rawLater,shortLater,h]

end StrictPolya.Rows
end
end

/-! ## Residual Common -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000


variable {d : ℕ} {ξ η : Ambient d} {n : ℕ} {s : Finset (Pair d)}

def prefixLength (n : ℕ) (ξ η : Ambient d) : ℝ :=
  Real.sqrt (∑ k : Fin d with k.val < n, (ξ k-η k)^2)

theorem prefixLength_nonneg (n : ℕ) (ξ η : Ambient d) : 0 ≤ prefixLength n ξ η :=
  Real.sqrt_nonneg _

theorem prefixLength_sq (n : ℕ) (ξ η : Ambient d) :
    prefixLength n ξ η ^ 2 = ∑ k : Fin d with k.val < n, (ξ k-η k)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem prefixLength_coord (n : ℕ) (ξ η : Ambient d) (k : Fin d) (hk : k.val < n) :
    |ξ k - η k| ≤ prefixLength n ξ η := by
  apply (sq_le_sq₀ (abs_nonneg _) (prefixLength_nonneg _ _ _)).mp
  rw [sq_abs,prefixLength_sq]
  exact Finset.single_le_sum (s := Finset.univ.filter (fun j : Fin d => j.val < n))
    (f := fun j => (ξ j - η j)^2) (a := k) (fun _ _ => sq_nonneg _) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hk⟩)

theorem prefixLength_signed (n : ℕ) (ξ η : Ambient d) (c : ℝ) :
    ∑ j ∈ signedPrefix n ξ, (c*|signedCoord j ξ - signedCoord j η|)^2 ≤
      (c*prefixLength n ξ η)^2 := by
  simp only [signedCoord_dist,mul_pow,sq_abs,← Finset.mul_sum,prefixLength_sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.sum_le_sum_of_injOn axis (prefix_inj n ξ)
  · intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_signedPrefix.mp hj).2.1⟩
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => sq_nonneg _

variable (hd : 100000000 ≤ d)
  (hv : ∀ k : Fin d, k.val < 1500 → |ξ k - η k| < 2*shortRadius)
  (hs : ∀ p ∈ s, Prefix n p.1 ∧ Prefix n p.2)

include hd hv hs in
theorem orient_first_bound :
    SqBound (livePairs ξ η s) (orient firstDelta ξ η) (5*turnRate*prefixLength n ξ η) := by
  let w (i : Fin (4*d)) := if i ∈ signedPrefix n ξ then
    3*(turnRate*|signedCoord i ξ - signedCoord i η|) else 0
  apply sine_sqBound (ξ := ξ) (η := η) (w := w) (fun p hp => (mem_livePairs.mp hp).2.2.2)
  · intro p hp h
    have hx := (mem_livePairs.mp hp).2.1
    have hi : p.1 ∈ signedPrefix n ξ := mem_signedPrefix.mpr
      ⟨head_first hd hx.2,(livePairs_prefix hs hp).1,signedCoord_live hx⟩
    unfold w
    rw [orient,ite_eq_left h,ite_eq_left hi]
    exact firstDelta_bound h (head_first hd hx.2) ξ η
  · intro p hp h
    have hy := (mem_livePairs.mp hp).2.2.1
    have hi : p.2 ∈ signedPrefix n ξ := mem_signedPrefix.mpr
      ⟨head_first hd hy.2,(livePairs_prefix hs hp).2,signedCoord_live_other hd hy hv⟩
    unfold w
    rw [orient,ite_eq_right h.not_gt,ite_eq_left hi,abs_sub_comm]
    exact firstDelta_bound h (head_first hd hy.2) η ξ
  · exact mul_nonneg (mul_nonneg (by norm_num) turnRate_pos.le) (prefixLength_nonneg _ _ _)
  · have h₁ : ∑ i, (w i)^2 ≤ (3*turnRate*prefixLength n ξ η)^2 := by
      rw [← Finset.sum_filter_of_ne (p := fun i => i ∈ signedPrefix n ξ)]
      · simpa [w,mul_assoc] using prefixLength_signed n ξ η (3*turnRate)
      · intro i _ hi
        by_contra hn
        simp [w,hn] at hi
    nlinarith only [h₁,sq_nonneg (turnRate*prefixLength n ξ η)]

include hd hv hs in
theorem orient_later_bound (hn : n ≤ 1500) :
    SqBound (livePairs ξ η s) (fun p => ∑ j, orient (laterDelta j) ξ η p)
      (Real.sqrt n * (2.2*turnRate*prefixLength n ξ η)) := by
  let w (j : Fin (4*d)) := 2.2*turnRate*|signedCoord j ξ - signedCoord j η|
  have h₁ (j) (hj : j ∈ signedPrefix n ξ) :
      SqBound (livePairs ξ η s) (orient (laterDelta j) ξ η) (w j) := by
    obtain ⟨hj',hj'',_⟩ := mem_signedPrefix.mp hj
    have hz := hv _ (hj''.trans_le hn)
    rw [← signedCoord_dist j] at hz
    have hp := turnRate_pos
    apply cosine_sqBound (j := j) (ξ := ξ) (η := η) (by unfold w; positivity)
    intro p hp'
    unfold w
    rw [mul_assoc (2.2:ℝ) turnRate]
    rcases lt_or_gt_of_ne (mem_livePairs.mp hp').2.2.2 with h|h
    · rw [orient,ite_eq_left h]
      exact laterDelta_bound h hj' hz
    · rw [orient,ite_eq_right h.not_gt,mul_comm (channel j p.1 ξ),abs_sub_comm]
      rw [abs_sub_comm] at hz
      exact laterDelta_bound h hj' hz
  apply (SqBound.sum_card (signedPrefix n ξ) h₁ (signedPrefix_card n ξ)
    (mul_nonneg (mul_nonneg (by norm_num) turnRate_pos.le) (prefixLength_nonneg n ξ η))
    (prefixLength_signed n ξ η (2.2*turnRate))).congr
  intro p hp
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  obtain ⟨_,hx,hy,_⟩ := mem_livePairs.mp hp
  exact orient_later_vanish hd ⟨hx.2,hy.2⟩ (livePairs_prefix hs hp) hv hj

theorem residual_common (hd : 100000000 ≤ d) (ξ η : Ambient d) (n : ℕ) (hn : n ≤ 1500)
    (hv : ∀ k : Fin d, k.val < 1500 → |ξ k - η k| < 2*shortRadius)
    (s : Finset (Pair d)) (hs : ∀ p ∈ s, Prefix n p.1 ∧ Prefix n p.2) :
    residualMass hd ξ η s ≤ (7+2.2*Real.sqrt n)^2 * turnRate^2 *
      ∑ k : Fin d with k.val < n, (ξ k-η k)^2 := by
  have h₁ := orient_first_bound hd hv hs
  have h₂ := orient_later_bound hd hv hs hn
  have h₃ := fieldPerturbation_bound hd n ξ η (prefixLength_nonneg n ξ η)
    (prefixLength_coord n ξ η) (s := livePairs ξ η s) (fun _ hp => livePairs_prefix hs hp)
  have h := ((h₁.add h₂).add h₃).congr (g := residualAux hd ξ η) (fun _ hp => (orient_split hd hp).symm)
  rw [residualMass_eq,← prefixLength_sq]
  exact h.sq.trans_eq (by ring)

end StrictPolya.Rows
end
end
