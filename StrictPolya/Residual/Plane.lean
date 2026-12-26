/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Multipliers.Polynomial
public import StrictPolya.Residual.Scale
public import StrictPolya.Rows.Unitary
import Mathlib.Tactic

/-! # Quadratic restrictions on moving planes -/

/-! ## A finite grid with half-open cells and bounded overlap -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000


open Set
variable {n : ℕ}

abbrev LineIndex (n : ℕ) := Fin (side n)
abbrev Corner (n : ℕ) := LineIndex n × LineIndex n

def location (i : LineIndex n) := mesh n * ((i.val:ℝ) - (side n:ℝ)/2)
def contains (i : LineIndex n) (x : ℝ) :=
  x ∈ Ico (location i - mesh n/2) (location i + mesh n/2)
def band (i : LineIndex n) (x : ℝ) := |x-location i| ≤ mesh n
def strip (i : LineIndex n) (x : ℝ) := |x-location i| < mesh n

lemma mesh_side (n : ℕ) : mesh n * side n = 20.025 := by
  unfold mesh side dyadic
  push_cast
  rw [div_pow, one_pow]
  field_simp
  norm_num

lemma mesh_le (n : ℕ) : mesh n ≤ 0.00045 := by unfold mesh; linarith only [dyadic_le n]

lemma contains_close {i : LineIndex n} {x : ℝ} (h : contains i x) :
    |x-location i| ≤ mesh n / 2 := by
  rw [contains,mem_Ico] at h
  exact abs_le.mpr (by constructor <;> linarith only [h.1,h.2])

lemma contains_unique {i j : LineIndex n} {x : ℝ} (hi : contains i x) (hj : contains j x) :
    i = j := by
  suffices hu : ∀ a b : LineIndex n, contains a x → contains b x → b.val ≤ a.val by
    exact Fin.ext (Nat.le_antisymm (hu j i hj hi) (hu i j hi hj))
  intro a b ha hb
  by_contra! h
  have hl : (a.val:ℝ) + 1 ≤ b.val := by exact_mod_cast h
  rw [contains,mem_Ico,location] at ha hb
  linarith only [ha.2,hb.1,mul_le_mul_of_nonneg_left hl (mesh_pos n).le]

lemma contains_exists (n : ℕ) {x : ℝ} (hx : |x| ≤ 9.95) :
    ∃ i : LineIndex n, contains i x := by
  let r := x / mesh n + (side n:ℝ)/2 + 1/2
  have hm := mesh_pos n
  have h₀ : 0 ≤ r := by
    apply nonneg_of_mul_nonneg_right _ hm
    dsimp [r]
    rw [mul_add,mul_add,mul_div_cancel₀ _ hm.ne']
    linarith only [mesh_side n,(abs_le.mp hx).1,hm]
  have h₁ : r < side n := by
    apply lt_of_mul_lt_mul_left _ hm.le
    dsimp [r]
    rw [mul_add,mul_add,mul_div_cancel₀ _ hm.ne']
    linarith only [mesh_side n,(abs_le.mp hx).2,mesh_le n]
  let i : LineIndex n := ⟨⌊r⌋₊,Nat.floor_lt h₀ |>.mpr h₁⟩
  refine ⟨i,?_⟩
  have hl : mesh n * i.val ≤ mesh n * r :=
    mul_le_mul_of_nonneg_left (Nat.floor_le h₀) hm.le
  have hu : mesh n * r < mesh n * ((i.val:ℝ) + 1) :=
    mul_lt_mul_of_pos_left (Nat.lt_floor_add_one r) hm
  dsimp only [r] at hl hu
  rw [mul_add,mul_add,mul_div_cancel₀ _ hm.ne'] at hl hu
  rw [contains,mem_Ico,location]
  constructor <;> linarith only [hl,hu]

def parity (i : LineIndex n) : Fin 2 := ⟨i.val%2, Nat.mod_lt _ (by decide)⟩

lemma strip_parity {i j : LineIndex n} {x : ℝ} (hi : strip i x) (hj : strip j x)
    (hp : parity i = parity j) : i = j := by
  have he : i.val % 2 = j.val % 2 := congrArg Fin.val hp
  have h : ∀ a b : LineIndex n, strip a x → strip b x → b.val < a.val+2 := by
    intro a b ha hb
    by_contra! hu
    have hl : (a.val:ℝ) + 2 ≤ b.val := by exact_mod_cast hu
    rw [strip,abs_lt,location] at ha hb
    linarith only [hb.1,ha.2,mul_le_mul_of_nonneg_left hl (mesh_pos n).le]
  have h₁ := h i j hi hj
  have h₂ := h j i hj hi
  exact Fin.ext (by omega)

end StrictPolya.Residual
end
end

/-! ## Cyclic partner planes and frequency cells -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000


open Set
open scoped Classical
variable {d n : ℕ} {ξ ζ : Ambient d}

abbrev Key := Fin 1500
abbrev Partner := Fin 12
abbrev Board := Key × Partner
abbrev Label := Σ n : ℕ, Board × Corner n

def key (hd : 100000000 ≤ d) (k : Key) : Fin d := ⟨k.val, by omega⟩
def mate (k : Key) (j : Partner) : Key :=
  ⟨(k.val+1+j.val)%1500,Nat.mod_lt _ (by decide)⟩

lemma key_injective (hd : 100000000 ≤ d) : Function.Injective (key hd) :=
  fun _ _ h => Fin.ext (congrArg (fun j : Fin d => j.val) h)

lemma mate_ne (k : Key) (j : Partner) : mate k j ≠ k := by
  intro h
  have he : (k.val+1+j.val)%1500 = k.val := congrArg Fin.val h
  omega

lemma mate_injective (k : Key) : Function.Injective (mate k) := by
  intro a b h
  have he : (k.val+1+a.val)%1500 = (k.val+1+b.val)%1500 := congrArg Fin.val h
  exact Fin.ext (by omega)

namespace Board
variable (I : Board) (hd : 100000000 ≤ d)

def i : Fin d := key hd I.1
def j : Fin d := key hd (mate I.1 I.2)

lemma ne : I.i hd ≠ I.j hd := fun h => mate_ne _ _ (key_injective hd h.symm)
lemma i_lt : (I.i hd).val < 1500 := I.1.isLt
lemma j_lt : (I.j hd).val < 1500 := (mate I.1 I.2).isLt

def project (ξ : Ambient d) : Planar := (ξ (I.i hd), ξ (I.j hd))

lemma project_cont : Continuous (I.project hd) :=
  (PiLp.continuous_apply 2 _ _).prodMk (PiLp.continuous_apply 2 _ _)

def square (c : Corner n) (ξ : Ambient d) :=
  contains c.1 (ξ (I.i hd)) ∧ contains c.2 (ξ (I.j hd))

def near (c : Corner n) (ξ : Ambient d) :=
  band c.1 (ξ (I.i hd)) ∧ band c.2 (ξ (I.j hd))

def active (c : Corner n) (ξ : Ambient d) :=
  strip c.1 (ξ (I.i hd)) ∧ strip c.2 (ξ (I.j hd))

lemma square_unique {c c' : Corner n} (h : I.square hd c ξ) (h' : I.square hd c' ξ) :
    c = c' := Prod.ext (contains_unique h.1 h'.1) (contains_unique h.2 h'.2)

lemma square_exists (n : ℕ) (h : ξ ∈ Rows.headWindow d) :
    ∃ c : Corner n, I.square hd c ξ := by
  obtain ⟨i,hi⟩ := contains_exists n (h _ (I.i_lt hd))
  obtain ⟨j,hj⟩ := contains_exists n (h _ (I.j_lt hd))
  exact ⟨(i,j),hi,hj⟩

lemma active_parity {c c' : Corner n} (h : I.active hd c ξ) (h' : I.active hd c' ξ)
    (he : (parity c.1,parity c.2) = (parity c'.1,parity c'.2)) : c = c' :=
  Prod.ext (strip_parity h.1 h'.1 (congrArg Prod.fst he))
    (strip_parity h.2 h'.2 (congrArg Prod.snd he))

lemma overlap (n : ℕ) (ξ : Ambient d) :
    (Finset.univ.filter (fun c : Corner n => I.active hd c ξ)).card ≤ 4 := by
  refine le_trans (Finset.card_le_card_of_injOn (fun c : Corner n => (parity c.1,parity c.2))
      (t := Finset.univ) (by simp) ?_) ?_
  · intro c hc c' hc' he
    exact I.active_parity hd (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hc').2 he
  simp

lemma near_closed (c : Corner n) : IsClosed {ξ | I.near hd c ξ} :=
  (isClosed_le (((PiLp.continuous_apply 2 _ _).sub continuous_const).abs) continuous_const).inter
    (isClosed_le (((PiLp.continuous_apply 2 _ _).sub continuous_const).abs) continuous_const)

lemma square_measurable (c : Corner n) : MeasurableSet {ξ | I.square hd c ξ} :=
  ((PiLp.continuous_apply 2 _ _).measurable measurableSet_Ico).inter
    ((PiLp.continuous_apply 2 _ _).measurable measurableSet_Ico)

end Board

end StrictPolya.Residual
end
end

/-! ## The two-variable quadratic continuation -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000


open Box Set
variable {n : ℕ} {s r : ℝ} {x : Planar} {u : Direction} {a : Bool}

def realGap (n : ℕ) (r : ℝ) (x : Planar) (p : Draw) : ℝ :=
  r + x.1^2 + x.2^2 - (moved n x p).1^2 - (moved n x p).2^2

def polynomial (n : ℕ) (r : ℝ) (x : Planar) (v : V) : ℂ :=
  r - (2:ℂ) * span n * ((x.1:ℂ)*v.1 + (x.2:ℂ)*v.2) -
    (span n:ℂ)^2 * (v.1^2 + v.2^2)

lemma polynomial_real (n : ℕ) (r : ℝ) (x : Planar) (p : Draw) :
    polynomial n r x (centered p) = (realGap n r x p : ℂ) := by
  simp only [polynomial,centered,realGap,moved]
  push_cast
  ring

lemma polynomial_re (n : ℕ) (r : ℝ) (x : Planar) (u : Direction) (s : ℝ) (p : Draw) :
    (polynomial n r x (point u s p)).re = realGap n r x p + (span n * s)^2 := by
  rw [polynomial,point_fst,point_snd,realGap,moved]
  simp only [sq, Complex.add_re,Complex.add_im,Complex.sub_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,show (2:ℂ).re = 2 by norm_num,
    show (2:ℂ).im = 0 by norm_num,mul_zero,zero_mul,zero_add,sub_zero,one_mul]
  have he := congrArg (fun t : ℝ => (span n * s)^2 * t) u.unit
  linarith only [he]

lemma polynomial_im (n : ℕ) (r : ℝ) (x : Planar) (u : Direction) (s : ℝ) (p : Draw) :
    -(polynomial n r x (point u s p)).im = 2 * span n * s * scalar u (moved n x p) := by
  rw [polynomial,point_fst,point_snd,scalar,moved]
  simp only [sq, Complex.add_re,Complex.add_im,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,show (2:ℂ).re = 2 by norm_num,
    show (2:ℂ).im = 0 by norm_num,mul_zero,zero_mul,zero_add,sub_zero,one_mul]
  ring

lemma squared_move {y t : ℝ} (hy : |y| ≤ 10.7) (ht : |t| ≤ 0.00025) :
    |(y+t)^2 - y^2| ≤ 0.0055 := by
  rw [show (y+t)^2 - y^2 = (2*y+t)*t by ring,abs_mul]
  have hv : |2*y+t| ≤ 22 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hy,ht]
  exact (mul_le_mul hv ht (abs_nonneg _) (by norm_num)).trans (by norm_num)

namespace Margin
variable (h : Margin n a u x)
include h

lemma gap_bounds (r : ℝ) (p : Draw) :
    r - 0.011 ≤ realGap n r x p ∧ realGap n r x p ≤ r + 0.011 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (squared_move h.x_bound (move_coarse n p.1))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (squared_move h.y_bound (move_coarse n p.2))
  unfold realGap moved
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

lemma comparison (r : ℝ) (p : Draw) :
    1.03 * levelProfile r ≤ 1.08 * levelProfile (realGap n r x p) := by
  have ht := profile_perturb (show r ≤ realGap n r x p + 0.012 by
    linarith only [(h.gap_bounds r p).1])
  linarith only [ht,levelProfile_pos (realGap n r x p)]

omit h in
lemma height_sq (hs : s ∈ Icc (0:ℝ) (1/4)) :
    (span n * s)^2 ≤ 0.001 := by
  have hi := mul_le_mul (span_le n) hs.2 hs.1 (by norm_num)
  exact (pow_le_pow_left₀ (mul_nonneg (span_pos _).le hs.1) hi 2).trans (by norm_num)

lemma real_bound (r : ℝ) (hs : s ∈ Icc (0:ℝ) (1/4)) (p : Draw) :
    levelProfile (polynomial n r x (point u s p)).re ≤ 1.03*levelProfile r := by
  rw [polynomial_re]
  exact profile_perturb (by linarith only [(h.gap_bounds r p).2,height_sq (n := n) hs])

lemma phase (r : ℝ) (hs : s ∈ Icc (0:ℝ) (1/4)) (p : Draw) :
    Phase a (ell n * span n * s) (polynomial n r x (point u s p)) := by
  have ht := mul_nonneg (span_pos n).le hs.1
  refine ⟨mul_nonneg (mul_pos (ell_pos _) (span_pos _)).le hs.1,?_,?_⟩
  · rw [polynomial_im]
    linarith only [mul_le_mul_of_nonneg_left (h.shifted_lower p) ht]
  rw [← abs_neg,polynomial_im,abs_mul,abs_of_nonneg (by linarith only [ht] : 0 ≤ 2*span n*s)]
  have hi := mul_le_mul (span_le n) hs.2 hs.1 (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_left (h.shifted_abs p) ?_) ?_ <;>
    linarith only [hi,ht]
end Margin

end StrictPolya.Residual
end
end

/-! ## The shifted quadratic restricted to a moving plane -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Average Multipliers Box Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K]
namespace Board
variable (I : Board) (hd : 100000000 ≤ d)


def moves (n : ℕ) (ρ ρ' : Ambient d) (p : Draw) : Prop :=
  ρ' (I.i hd) = ρ (I.i hd) + span n * center p.1 ∧
  ρ' (I.j hd) = ρ (I.j hd) + span n * center p.2 ∧
  ∀ j, j ≠ I.i hd → j ≠ I.j hd → ρ' j = ρ j

omit hd in
lemma squared_delta {ξ ζ : Ambient d} (i j : Fin d) (hne : i ≠ j)
    (he : ∀ k, k ≠ i → k ≠ j → ζ k = ξ k) :
    ‖ζ‖^2 - ‖ξ‖^2 = (ζ i)^2 - (ξ i)^2 + ((ζ j)^2 - (ξ j)^2) := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,← Finset.sum_sub_distrib]
  have h : ∀ k : Fin d, ‖ζ k‖^2 - ‖ξ k‖^2 =
      (if i = k then (ζ i)^2 - (ξ i)^2 else 0) +
      (if j = k then (ζ j)^2 - (ξ j)^2 else 0) := by
    intro k
    by_cases hi : i = k
    · subst k
      simp [hne.symm,Real.norm_eq_abs]
    by_cases hj : j = k
    · subst k
      simp [hne,Real.norm_eq_abs]
    simp [hi,hj,he k (Ne.symm hi) (Ne.symm hj)]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp

lemma moved_gap (ρ ρ' : Ambient d) (p : Draw) (hv : I.moves hd n ρ ρ' p)
    (ξ : Ambient d) (t : ℝ) :
    realGap n (radialGap (ξ+ρ) - t) (I.project hd (ξ+ρ)) p =
      radialGap (ξ+ρ') - t := by
  have hh := squared_delta (ξ := ξ+ρ) (ζ := ξ+ρ') (I.i hd) (I.j hd) (I.ne hd)
    (fun j hi hj => by simp only [PiLp.add_apply,hv.2.2 j hi hj])
  simp only [PiLp.add_apply,hv.1,hv.2.1] at hh
  simp only [realGap,moved,project,PiLp.add_apply,radialGap]
  linarith only [hh]

def window (_d : ℕ) : Set (Ambient _d) :=
  {ξ | -9.69 ≤ radialGap ξ + shiftEnvelope ξ}

lemma window_closed (d : ℕ) : IsClosed (window d) :=
  isClosed_le continuous_const ((radialGap_continuous d).add (shiftEnvelope_continuous d))

include hd in
lemma window_compact : IsCompact (window d) := by
  apply (isCompact_closedBall (0 : Ambient d) (0.708 * Real.sqrt (d:ℝ))).of_isClosed_subset
    (window_closed d)
  intro ξ hξ
  rw [Metric.mem_closedBall,dist_zero_right]
  exact support_radius hd ξ hξ

def localSet (c : Corner n) := window d ∩ {ξ | I.near hd c ξ}

instance localSet_compact (c : Corner n) : CompactSpace (I.localSet hd c) :=
  isCompact_iff_compactSpace.mp ((window_compact hd).inter_right (I.near_closed hd c))

lemma localSet_measurable (c : Corner n) : MeasurableSet (I.localSet hd c) :=
  (Multipliers.compact _).measurableSet
end Board

end StrictPolya.Residual
end
end
