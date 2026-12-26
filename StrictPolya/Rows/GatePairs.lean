/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.FieldBand
public import StrictPolya.Rows.FourierSeparated
public import StrictPolya.Rows.RampBounds
public import StrictPolya.Rows.SampleLaw
public import StrictPolya.Rows.ShortOperator
import Mathlib.Tactic

/-! # Tensor products of the local gate estimates -/

/-! ## Products of coordinate tests on subsets of the first 1500 axes -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}

def slots (s : Finset HeadIndex) (f : HeadIndex → ℝ → ℝ) (z : HeadPoint) : ℝ :=
  ∏ j ∈ s, f j (z j)

def slotIntegral (hd : 100000000 ≤ d) (hi : head (some i)) (s : Finset HeadIndex)
    (f : HeadIndex → ℝ → ℝ) (δ : HeadIndex → ℝ) : ℝ :=
  ∏ j ∈ s, ∫ x, effective hd hi δ j x * f j x

structure SlotCost (hd : 100000000 ≤ d) (hi : head (some i))
    (s : Finset HeadIndex) (f : HeadIndex → ℝ → ℝ) (a : ℝ) : Prop where
  meas : ∀ j ∈ s, Measurable (f j)
  pos : ∀ j ∈ s, ∀ x, 0 ≤ f j x
  int : ∀ δ : HeadIndex → ℝ, (∀ k, |δ k| ≤ 0.00025) →
    ∀ j ∈ s, Integrable (fun x => effective hd hi δ j x * f j x)
  le : ∀ δ : HeadIndex → ℝ, (∀ k, |δ k| ≤ 0.00025) → slotIntegral hd hi s f δ ≤ a

namespace SlotCost

theorem slots_measurable (h : SlotCost hd hi s f a) : Measurable (slots s f) :=
  Finset.measurable_fun_prod (f := fun j (z : HeadPoint) => f j (z j)) _ fun j hj =>
    (h.meas j hj).comp (PiLp.continuous_apply 2 (fun _ : HeadIndex => ℝ) j).measurable

theorem slots_nonneg (h : SlotCost hd hi s f a) (z : HeadPoint) : 0 ≤ slots s f z :=
  Finset.prod_nonneg fun j hj => h.pos j hj _

theorem integral_nonneg (h : SlotCost hd hi s f a) (δ : HeadIndex → ℝ) :
    0 ≤ slotIntegral hd hi s f δ :=
  Finset.prod_nonneg fun j hj => MeasureTheory.integral_nonneg
    (fun x => mul_nonneg (effective_nonneg hd hi δ j x) (h.pos j hj x))

theorem nonneg (h : SlotCost hd hi s f a) : 0 ≤ a :=
  (h.integral_nonneg 0).trans (h.le 0 (by intro k; norm_num))

theorem mono (h : SlotCost hd hi s f a) (hab : a ≤ b) : SlotCost hd hi s f b :=
  ⟨h.meas,h.pos,h.int,fun _ hδ => (h.le _ hδ).trans hab⟩

theorem of_product {B : HeadIndex → ℝ} (hm : ∀ j ∈ s, Measurable (f j))
    (hp : ∀ j ∈ s, ∀ x, 0 ≤ f j x)
    (h : ∀ δ : HeadIndex → ℝ, (∀ k, |δ k| ≤ 0.00025) →
      ∀ j ∈ s, AxisCost (effective hd hi δ j) (f j) (B j)) (hb : ∏ j ∈ s, B j ≤ a) :
    SlotCost hd hi s f a := by
  refine ⟨hm,hp,fun _ hδ j hj => (h _ hδ j hj).1,?_⟩
  intro δ hδ
  exact (Finset.prod_le_prod₀ (fun j hj => MeasureTheory.integral_nonneg
    (fun x => mul_nonneg (effective_nonneg hd hi δ j x) (hp j hj x)))
      (fun j hj => (h _ hδ j hj).2)).trans hb

theorem base (hd : 100000000 ≤ d) (hi : head (some i)) (s : Finset HeadIndex) :
    SlotCost hd hi s (fun _ _ => 1) (∏ j ∈ s, axisBase d (ownIndex hd hi) j) :=
  of_product (fun _ _ => measurable_const) (fun _ _ _ => zero_le_one)
    (fun _ hδ j _ => axisCost_base hd hi hδ j) le_rfl

end SlotCost

end StrictPolya.Rows
end
end

/-! ## Products of tests on disjoint sets of axes -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}

def glueSlots (s : Finset HeadIndex) (f g : HeadIndex → ℝ → ℝ) (j : HeadIndex) :=
  if j ∈ s then f j else g j

theorem glueSlots_left (g : HeadIndex → ℝ → ℝ) {j : HeadIndex} (hj : j ∈ s) :
    glueSlots s f g j = f j := ite_eq_left hj

theorem glueSlots_right (f : HeadIndex → ℝ → ℝ) {j : HeadIndex}
    (hst : Disjoint s t) (hj : j ∈ t) : glueSlots s f g j = g j :=
  ite_eq_right (fun hs => Finset.disjoint_left.mp hst hs hj)

theorem slots_union (hst : Disjoint s t) (f g : HeadIndex → ℝ → ℝ) (z : HeadPoint) :
    slots (s ∪ t) (glueSlots s f g) z = slots s f z * slots t g z := by
  unfold slots
  rw [Finset.prod_union hst]
  apply congrArg₂ (· * ·)
  · exact Finset.prod_congr rfl fun j hj => by rw [glueSlots_left g hj]
  · exact Finset.prod_congr rfl fun j hj => by rw [glueSlots_right f hst hj]

theorem slotIntegral_union (hd : 100000000 ≤ d) (hi : head (some i)) (hst : Disjoint s t)
    (f g : HeadIndex → ℝ → ℝ) (δ : HeadIndex → ℝ) :
    slotIntegral hd hi (s ∪ t) (glueSlots s f g) δ =
      slotIntegral hd hi s f δ * slotIntegral hd hi t g δ := by
  unfold slotIntegral
  rw [Finset.prod_union hst]
  apply congrArg₂ (· * ·)
  · exact Finset.prod_congr rfl fun j hj => by rw [glueSlots_left g hj]
  · exact Finset.prod_congr rfl fun j hj => by rw [glueSlots_right f hst hj]

namespace SlotCost

theorem union (h : SlotCost hd hi s f a) (k : SlotCost hd hi t g b) (hst : Disjoint s t) :
    SlotCost hd hi (s ∪ t) (glueSlots s f g) (a*b) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with hj|hj
    · rw [glueSlots_left g hj]; exact h.meas j hj
    · rw [glueSlots_right f hst hj]; exact k.meas j hj
  · intro j hj
    rcases Finset.mem_union.mp hj with hj|hj
    · rw [glueSlots_left g hj]; exact h.pos j hj
    · rw [glueSlots_right f hst hj]; exact k.pos j hj
  · intro δ hδ j hj
    rcases Finset.mem_union.mp hj with hj|hj
    · rw [glueSlots_left g hj]; exact h.int δ hδ j hj
    · rw [glueSlots_right f hst hj]; exact k.int δ hδ j hj
  · intro δ hδ
    rw [slotIntegral_union hd hi hst]
    exact mul_le_mul (h.le δ hδ) (k.le δ hδ) (k.integral_nonneg δ) h.nonneg

end SlotCost

end StrictPolya.Rows
end
end

/-! ## Factorization of the effective product integral -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}

namespace SlotCost

theorem whole (h : SlotCost hd hi Finset.univ f a)
    (hδ : ∀ j, |δ j| ≤ 0.00025) :
    Integrable (fun z => productTest (effective hd hi δ) z * slots Finset.univ f z) ∧
    (∫ z, productTest (effective hd hi δ) z * slots Finset.univ f z) =
      slotIntegral hd hi Finset.univ f δ := by
  let F (j : HeadIndex) (x : ℝ) := effective hd hi δ j x * f j x
  have he (z : HeadPoint) : productTest (effective hd hi δ) z * slots Finset.univ f z =
      ∏ j, F j (z j) := Finset.prod_mul_distrib.symm
  simp_rw [he]
  exact ⟨ambient_integrable_prod (f:=F) (fun j => h.int δ hδ j (Finset.mem_univ j)),
    ambient_integral_prod F⟩

theorem complement (h : SlotCost hd hi s f a) (k : SlotCost hd hi sᶜ g b)
    (hδ : ∀ j, |δ j| ≤ 0.00025) :
    Integrable (fun z => productTest (effective hd hi δ) z * (slots s f z * slots sᶜ g z)) ∧
    (∫ z, productTest (effective hd hi δ) z * (slots s f z * slots sᶜ g z)) =
      slotIntegral hd hi s f δ * slotIntegral hd hi sᶜ g δ := by
  have he := h.union k disjoint_compl_right
  rw [Finset.union_compl] at he
  have hw := he.whole hδ
  have hp := slots_union (disjoint_compl_right (a:=s)) f g
  have hi' := slotIntegral_union hd hi (disjoint_compl_right (a:=s)) f g δ
  rw [Finset.union_compl] at hp hi'
  simp_rw [hp,hi'] at hw
  exact hw

theorem mass (h : SlotCost hd hi Finset.univ f a) (hm : Measurable p)
    (hp : ∀ ξ, 0 ≤ p ξ)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ slots Finset.univ f (headCoords hd ξ)) :
    Mass hd (some i) p a := by
  refine Mass.of_effective hd hi hm hp h.slots_measurable h.slots_nonneg hle ?_
  intro δ hδ
  exact ⟨(h.whole hδ).1,(h.whole hδ).2.trans_le (h.le δ hδ)⟩

end SlotCost

end StrictPolya.Rows
end
end

/-! ## Tensor majorants for individual row factors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}

structure TensorCost (hd : 100000000 ≤ d) (hi : head (some i)) (s : Finset HeadIndex)
    (p : Ambient d → ℝ) (a : ℝ) : Prop where
  meas : Measurable p
  pos : ∀ ξ, 0 ≤ p ξ
  dom : ∃ f, SlotCost hd hi s f a ∧ ∀ ξ ∈ support (some i), p ξ ≤ slots s f (headCoords hd ξ)

namespace TensorCost

theorem nonneg (h : TensorCost hd hi s p a) : 0 ≤ a := by
  obtain ⟨_,hf,_⟩ := h.dom
  exact hf.nonneg

theorem mono (h : TensorCost hd hi s p a) (hab : a ≤ b) : TensorCost hd hi s p b := by
  obtain ⟨f,hf,hle⟩ := h.dom
  exact ⟨h.meas,h.pos,f,hf.mono hab,hle⟩

theorem dominated (h : TensorCost hd hi s p a) (hm : Measurable q) (hq : ∀ ξ, 0 ≤ q ξ)
    (hle : ∀ ξ ∈ support (some i), q ξ ≤ p ξ) : TensorCost hd hi s q a := by
  obtain ⟨f,hf,hp⟩ := h.dom
  exact ⟨hm,hq,f,hf,fun ξ hξ => (hle ξ hξ).trans (hp ξ hξ)⟩

theorem mul (h : TensorCost hd hi s p a) (k : TensorCost hd hi t q b) (hst : Disjoint s t) :
    TensorCost hd hi (s ∪ t) (fun ξ => p ξ * q ξ) (a*b) := by
  obtain ⟨f,hf,hp⟩ := h.dom
  obtain ⟨g,hg,hq⟩ := k.dom
  refine ⟨h.meas.mul k.meas,fun ξ => mul_nonneg (h.pos ξ) (k.pos ξ),
    _,hf.union hg hst,?_⟩
  intro ξ hξ
  rw [slots_union hst]
  exact mul_le_mul (hp ξ hξ) (hq ξ hξ) (k.pos ξ) (hf.slots_nonneg _)

theorem mass (h : TensorCost hd hi Finset.univ p a) : Mass hd (some i) p a := by
  obtain ⟨_,hf,hp⟩ := h.dom
  exact hf.mass h.meas h.pos hp

theorem base (hd : 100000000 ≤ d) (hi : head (some i)) (s : Finset HeadIndex) :
    TensorCost hd hi s (fun _ => 1) (∏ j ∈ s, axisBase d (ownIndex hd hi) j) := by
  refine ⟨measurable_const,fun _ => zero_le_one,_,SlotCost.base hd hi s,?_⟩
  intro ξ _
  simp [slots]

theorem of_product {B : HeadIndex → ℝ} (hm : Measurable p) (hp : ∀ ξ, 0 ≤ p ξ)
    (hf : ∀ j ∈ s, Measurable (f j)) (hn : ∀ j ∈ s, ∀ x, 0 ≤ f j x)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ slots s f (headCoords hd ξ))
    (h : ∀ δ : HeadIndex → ℝ, (∀ k, |δ k| ≤ 0.00025) →
      ∀ j ∈ s, AxisCost (effective hd hi δ j) (f j) (B j)) (hb : ∏ j ∈ s, B j ≤ a) :
    TensorCost hd hi s p a :=
  ⟨hm,hp,f,SlotCost.of_product hf hn h hb,hle⟩

theorem single {j : HeadIndex} {F : ℝ → ℝ} (hm : Measurable p) (hp : ∀ ξ, 0 ≤ p ξ)
    (hf : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ F (ξ (headEmbed hd j)))
    (h : ∀ δ : HeadIndex → ℝ, (∀ k, |δ k| ≤ 0.00025) →
      AxisCost (effective hd hi δ j) F a) :
    TensorCost hd hi {j} p a := by
  refine of_product (f:=fun _ => F) (B:=fun _ => a) hm hp (fun _ _ => hf)
    (fun _ _ => hn) ?_ ?_ (by simp)
  · simpa only [slots,Finset.prod_singleton,headCoords_apply] using hle
  · intro δ hδ k hk
    rw [Finset.mem_singleton.mp hk]
    exact h δ hδ

end TensorCost

end StrictPolya.Rows
end
end

/-! ## Paired tensor estimates with unbalanced endpoints -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}
  {K L : Ambient d → Ambient d → ℝ}

/-- Keep the two endpoint energies separate until a full block of axes
has been priced. This permits different envelopes at the two endpoints. -/
def TensorPair (hd : 100000000 ≤ d) (hi : head (some i)) (hl : head (some l))
    (s : Finset HeadIndex) (K : Ambient d → Ambient d → ℝ) (c : ℝ) : Prop :=
  ∃ p q a b, Separated (fun ξ η => (K ξ η : ℂ)) p q ∧
    TensorCost hd hi s p a ∧ TensorCost hd hl s q b ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a*b ≤ c^2

namespace TensorPair

theorem of (h : Separated (fun ξ η => (K ξ η : ℂ)) p q)
    (hp : TensorCost hd hi s p a) (hq : TensorCost hd hl s q b)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a*b ≤ c^2) :
    TensorPair hd hi hl s K c := ⟨_,_,_,_,h,hp,hq,ha,hb,hc,hab⟩

theorem positive (h : TensorPair hd hi hl s K c) : 0 < c := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hc,_⟩ := h
  exact hc

theorem mono (h : TensorPair hd hi hl s K a) (hab : a ≤ b) : TensorPair hd hi hl s K b := by
  obtain ⟨_,_,_,_,h,hp,hq,hp',hq',ha,hle⟩ := h
  exact of h hp hq hp' hq' (ha.trans_le hab) (hle.trans (pow_le_pow_left₀ ha.le hab 2))

theorem congr (h : TensorPair hd hi hl s K a) (he : ∀ ξ η, K ξ η = L ξ η) :
    TensorPair hd hi hl s L a :=
  (show K = L from funext (fun ξ => funext (he ξ))) ▸ h

theorem flip (h : TensorPair hd hi hl s K a) :
    TensorPair hd hl hi s (fun ξ η => K η ξ) a := by
  obtain ⟨_,_,_,_,h,hp,hq,hp',hq',ha,hle⟩ := h
  exact of (h.flip.congr fun _ _ => Complex.conj_ofReal _) hq hp hq' hp' ha
    (le_trans (mul_comm _ _).le hle)

theorem mul (h : TensorPair hd hi hl s K a) (k : TensorPair hd hi hl t L b)
    (hst : Disjoint s t) :
    TensorPair hd hi hl (s ∪ t) (fun ξ η => K ξ η * L ξ η) (a*b) := by
  obtain ⟨p,q,u,v,h,hp,hq,hu,hv,ha,huv⟩ := h
  obtain ⟨r,w,x,y,k,hr,hw,hx,hy,hb,hxy⟩ := k
  refine of ((h.mul k).congr fun _ _ => (Complex.ofReal_mul _ _).symm)
    (hp.mul hr hst) (hq.mul hw hst) (mul_pos hu hx) (mul_pos hv hy) (mul_pos ha hb) ?_
  rw [mul_mul_mul_comm u x v y,mul_pow]
  exact mul_le_mul huv hxy (mul_pos hx hy).le (sq_nonneg _)

end TensorPair

end StrictPolya.Rows
end
end

/-! ## Testing a local coefficient against complementary coordinate products -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}

structure LocalCost (hd : 100000000 ≤ d) (hi : head (some i)) (s : Finset HeadIndex)
    (p : Ambient d → ℝ) (a : ℝ) : Prop where
  meas : Measurable p
  pos : ∀ ξ, 0 ≤ p ξ
  nonneg : 0 ≤ a
  test : ∀ {q b}, TensorCost hd hi sᶜ q b →
    Mass hd (some i) (fun ξ => p ξ * q ξ) (a*b)

theorem TensorCost.localCost (h : TensorCost hd hi s p a) : LocalCost hd hi s p a := by
  refine ⟨h.meas,h.pos,h.nonneg,?_⟩
  intro q b k
  have hm := h.mul k disjoint_compl_right
  rw [Finset.union_compl] at hm
  exact hm.mass

namespace LocalCost

theorem mono (h : LocalCost hd hi s p a) (hab : a ≤ b) : LocalCost hd hi s p b :=
  ⟨h.meas,h.pos,h.nonneg.trans hab,fun k =>
    (h.test k).mono (mul_le_mul_of_nonneg_right hab k.nonneg)⟩

theorem dominated (h : LocalCost hd hi s p a) (hm : Measurable q) (hq : ∀ ξ, 0 ≤ q ξ)
    (hle : ∀ ξ ∈ support (some i), q ξ ≤ p ξ) : LocalCost hd hi s q a :=
  ⟨hm,hq,h.nonneg,fun k => (h.test k).dominated (hm.mul k.meas)
    (fun ξ => mul_nonneg (hq ξ) (k.pos ξ))
    (fun ξ hξ => mul_le_mul_of_nonneg_right (hle ξ hξ) (k.pos ξ))⟩

theorem add (h : LocalCost hd hi s p a) (k : LocalCost hd hi s q b) :
    LocalCost hd hi s (fun ξ => p ξ + q ξ) (a+b) := by
  refine ⟨h.meas.add k.meas,fun ξ => add_nonneg (h.pos ξ) (k.pos ξ),
    add_nonneg h.nonneg k.nonneg,?_⟩
  intro r c hr
  simp_rw [add_mul]
  exact (h.test hr).add (k.test hr)

theorem scale (h : LocalCost hd hi s p a) (hc : 0 ≤ c) :
    LocalCost hd hi s (fun ξ => c*p ξ) (c*a) := by
  refine ⟨measurable_const.mul h.meas,fun ξ => mul_nonneg hc (h.pos ξ),
    mul_nonneg hc h.nonneg,?_⟩
  intro r b hr
  simp_rw [mul_assoc]
  exact (h.test hr).scale hc

theorem mul (h : LocalCost hd hi s p a) (k : TensorCost hd hi t q b) (hst : Disjoint s t) :
    LocalCost hd hi (s ∪ t) (fun ξ => p ξ * q ξ) (a*b) := by
  refine ⟨h.meas.mul k.meas,fun ξ => mul_nonneg (h.pos ξ) (k.pos ξ),
    mul_nonneg h.nonneg k.nonneg,?_⟩
  intro r c hr
  have hd' : Disjoint t (s ∪ t)ᶜ :=
    disjoint_compl_right.mono_left Finset.subset_union_right
  have he : t ∪ (s ∪ t)ᶜ = sᶜ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_compl]
    have hst' : j ∈ s → j ∈ t → False := fun hj => Finset.disjoint_left.mp hst hj
    tauto
  have hk := k.mul hr hd'
  rw [he] at hk
  simp_rw [mul_assoc]
  exact h.test hk

theorem mass (h : LocalCost hd hi Finset.univ p a) : Mass hd (some i) p a := by
  simpa using h.test (TensorCost.base hd hi Finset.univᶜ)

end LocalCost

end StrictPolya.Rows
end
end

/-! ## Averaging endpoint estimates over a layer height -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}

theorem LocalCost.average {P : Ambient d → ℝ → ℝ} (hm : Measurable (Function.uncurry P))
    (hp : ∀ ξ u, 0 ≤ P ξ u) (hp' : ∀ ξ u, P ξ u ≤ 1)
    (h : ∀ u ∈ Ico (0:ℝ) 1, LocalCost hd hi s (fun ξ => P ξ u) a) :
    LocalCost hd hi s (fun ξ => ∫ u in Icc (0:ℝ) 1, P ξ u) a := by
  refine ⟨hm.stronglyMeasurable.integral_prod_right.measurable,
    fun ξ => integral_nonneg (hp ξ), (h 0 ⟨le_rfl,zero_lt_one⟩).nonneg,?_⟩
  intro q b hq
  have hq' := (TensorCost.base hd hi s).localCost.test hq
  simp only [one_mul] at hq'
  let μ := rowMeasure hd (some i)
  let ν := volume.restrict (Ico (0:ℝ) 1)
  let F (ξ : Ambient d) (u : ℝ) := P ξ u * q ξ
  have hfm : Measurable (Function.uncurry F) := hm.mul (hq.meas.comp measurable_fst)
  have hfi : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine (hq'.1.comp_fst ν).mono_nonneg hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => mul_nonneg (hp _ _) (hq.pos z.1)) ?_
    exact Filter.Eventually.of_forall fun z => mul_le_of_le_one_left (hq.pos z.1) (hp' _ _)
  have he (ξ : Ambient d) : (∫ u in Icc (0:ℝ) 1, P ξ u) * q ξ = ∫ u, F ξ u ∂ν := by
    rw [integral_Icc_eq_integral_Ico,←integral_mul_const]
  simp_rw [he]
  refine ⟨hfi.integral_prod_left,?_⟩
  rw [integral_integral_swap hfi]
  have hb : (∫ _u in Ico (0:ℝ) 1, a*b) = a*b := by
    rw [setIntegral_const,Real.volume_real_Ico]
    norm_num
  exact (setIntegral_mono_on hfi.integral_prod_right (integrableOn_const (C:=a*b))
    measurableSet_Ico (fun u hu => ((h u hu).test hq).2)).trans_eq hb

end StrictPolya.Rows
end
end

/-! ## Balancing and combining local row kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}
  {K L : Ambient d → Ambient d → ℝ}

def LocalPair (hd : 100000000 ≤ d) (hi : head (some i)) (hl : head (some l))
    (s : Finset HeadIndex) (K : Ambient d → Ambient d → ℝ) (a : ℝ) : Prop :=
  ∃ p q, Separated (fun ξ η => (K ξ η : ℂ)) p q ∧
    LocalCost hd hi s p a ∧ LocalCost hd hl s q a

namespace LocalPair

theorem nonneg (h : LocalPair hd hi hl s K a) : 0 ≤ a := by
  obtain ⟨_,_,_,hp,_⟩ := h
  exact hp.nonneg

theorem mono (h : LocalPair hd hi hl s K a) (hab : a ≤ b) : LocalPair hd hi hl s K b := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  exact ⟨p,q,h,hp.mono hab,hq.mono hab⟩

theorem congr (h : LocalPair hd hi hl s K a) (he : ∀ ξ η, K ξ η = L ξ η) :
    LocalPair hd hi hl s L a :=
  (show K = L from funext (fun ξ => funext (he ξ))) ▸ h

theorem flip (h : LocalPair hd hi hl s K a) :
    LocalPair hd hl hi s (fun ξ η => K η ξ) a := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  exact ⟨q,p,h.flip.congr (fun _ _ => Complex.conj_ofReal _),hq,hp⟩

theorem add (h : LocalPair hd hi hl s K a) (k : LocalPair hd hi hl s L b) :
    LocalPair hd hi hl s (fun ξ η => K ξ η + L ξ η) (a+b) := by
  obtain ⟨_,_,h,hp,hq⟩ := h
  obtain ⟨_,_,k,hr,hw⟩ := k
  exact ⟨_,_,(h.add k).congr (fun _ _ => (Complex.ofReal_add _ _).symm),hp.add hr,hq.add hw⟩

theorem sub (h : LocalPair hd hi hl s K a) (k : LocalPair hd hi hl s L b) :
    LocalPair hd hi hl s (fun ξ η => K ξ η - L ξ η) (a+b) := by
  obtain ⟨_,_,h,hp,hq⟩ := h
  obtain ⟨_,_,k,hr,hw⟩ := k
  exact ⟨_,_,(h.sub k).congr (fun _ _ => (Complex.ofReal_sub _ _).symm),hp.add hr,hq.add hw⟩

theorem of (h : Separated (fun ξ η => (K ξ η : ℂ)) p q)
    (hp : LocalCost hd hi s p a) (hq : LocalCost hd hl s q b)
    (ha : 0 < a) (hc : 0 < c) (hle : a*b ≤ c^2) : LocalPair hd hi hl s K c := by
  have ht := div_pos hc ha
  refine ⟨_,_,h.balance ht,(hp.scale ht.le).mono ?_,(hq.scale (inv_pos.mpr ht).le).mono ?_⟩
  · rw [div_mul_cancel₀ _ ha.ne']
  · rw [inv_div,div_mul_eq_mul_div,div_le_iff₀ hc,← sq]
    exact hle

theorem mul (h : LocalPair hd hi hl s K a) (k : TensorPair hd hi hl t L b)
    (hst : Disjoint s t) :
    LocalPair hd hi hl (s ∪ t) (fun ξ η => K ξ η * L ξ η) (a*b) := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  obtain ⟨r,w,x,y,k,hr,hw,hx,_,hb,hxy⟩ := k
  have ht := div_pos hb hx
  have hh := ((h.mul k).congr fun _ _ => (Complex.ofReal_mul _ _).symm).balance ht
  refine ⟨_,_,hh,((hp.mul hr hst).scale ht.le).mono ?_,
    ((hq.mul hw hst).scale (inv_pos.mpr ht).le).mono ?_⟩
  · rw [mul_left_comm,div_mul_cancel₀ _ hx.ne']
  · rw [inv_div,mul_left_comm,div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mpr (by rwa [←sq])) hq.nonneg

theorem bound (h : LocalPair hd hi hl Finset.univ K a) :
    SeparatedBound hd (some i) (some l) (fun ξ η => (K ξ η : ℂ)) a := by
  obtain ⟨_,_,h,hp,hq⟩ := h
  exact ⟨_,_,h,hp.mass,hq.mass⟩

end LocalPair

theorem TensorPair.localPair (h : TensorPair hd hi hl s K a) : LocalPair hd hi hl s K a := by
  obtain ⟨_,_,_,_,h,hp,hq,hp',_,ha,hle⟩ := h
  exact LocalPair.of h hp.localCost hq.localCost hp' ha hle

end StrictPolya.Rows
end
end

/-! ## Operations with uniformly separated angular factors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}
  {K L : Ambient d → Ambient d → ℝ}

theorem Separated.const_bound {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : X → Y → ℂ} {p : X → ℝ} {q : Y → ℝ} (h : Separated P p q)
    (hp : ∀ x, p x ≤ a) (hq : ∀ y, q y ≤ b) (ha : 0 < a) (hc : 0 < c)
    (hle : a*b ≤ c^2) : Separated P (fun _ => c) (fun _ => c) := by
  have ht := div_pos hc ha
  refine (h.balance ht).mono ?_ ?_
  · intro x
    exact (mul_le_mul_of_nonneg_left (hp x) ht.le).trans_eq (div_mul_cancel₀ _ ha.ne')
  · intro y
    refine (mul_le_mul_of_nonneg_left (hq y) (inv_pos.mpr ht).le).trans ?_
    rw [inv_div,div_mul_eq_mul_div,div_le_iff₀ hc,← sq]
    exact hle

namespace LocalPair

theorem zero : LocalPair hd hi hl s (fun _ _ => 0) 0 := by
  have h0 (k : Fin (4*d)) (hk : head (some k)) : LocalCost hd hk s (fun _ => 0) 0 := by
    refine ⟨measurable_const,fun _ => le_rfl,le_rfl,?_⟩
    intro q b _
    simp [Mass]
  exact ⟨_,_,Separated.zero.congr (fun _ _ => Complex.ofReal_zero.symm),h0 i hi,h0 l hl⟩

theorem neg (h : LocalPair hd hi hl s K a) : LocalPair hd hi hl s (fun ξ η => -K ξ η) a := by
  obtain ⟨_,_,h,hp,hq⟩ := h
  exact ⟨_,_,h.neg.congr (fun _ _ => (Complex.ofReal_neg _).symm),hp,hq⟩

theorem sum {α : Type*} {F : α → Ambient d → Ambient d → ℝ} {B : α → ℝ}
    (u : Finset α) (h : ∀ k ∈ u, LocalPair hd hi hl s (F k) (B k)) :
    LocalPair hd hi hl s (fun ξ η => ∑ k ∈ u, F k ξ η) (∑ k ∈ u, B k) := by
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (hd:=hd) (hi:=hi) (hl:=hl) (s:=s))
  | @insert k u hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem times (h : LocalPair hd hi hl s K a)
    (g : Separated (fun ξ η => (L ξ η : ℂ)) (fun _ => b) (fun _ => b)) (hb : 0 ≤ b) :
    LocalPair hd hi hl s (fun ξ η => K ξ η * L ξ η) (b*a) := by
  obtain ⟨_,_,h,hp,hq⟩ := h
  exact ⟨_,_,(g.mul h).congr (fun ξ η => by rw [mul_comm,Complex.ofReal_mul]),
    hp.scale hb,hq.scale hb⟩

theorem times_unit (h : LocalPair hd hi hl s K a)
    (g : Separated (fun ξ η => (L ξ η : ℂ)) (fun _ => 1) (fun _ => 1)) :
    LocalPair hd hi hl s (fun ξ η => K ξ η * L ξ η) a :=
  (h.times g zero_le_one).mono (one_mul a).le

theorem scalar (hp : Measurable p) (hq : Measurable q)
    (h : LocalCost hd hi s (fun ξ => p ξ ^ 2) a)
    (k : LocalCost hd hl s (fun η => q η ^ 2) b)
    (ha : 0 < a) (hc : 0 < c) (hle : a*b ≤ c^2) :
    LocalPair hd hi hl s (fun ξ η => p ξ * q η) c :=
  of (Separated.scalar hp hq) h k ha hc hle

end LocalPair

end StrictPolya.Rows
end
end

/-! ## Cost of the miss restrictions preceding the varying axis -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}
  {K L : Ambient d → Ambient d → ℝ}
variable {j : HeadIndex}

theorem prod_miss_Iio (j : HeadIndex) : ∏ k ∈ Finset.Iio j, missProb k = preMissProb j := by
  have he : Finset.Iio j = Finset.univ.filter (fun k => k < j) := by
    ext k
    simp
  rw [he,Finset.prod_filter,product_fin_prefix]
  rfl

theorem preMissProb_first (hj : j.val < 50) : preMissProb j = 0.7935^j.val := by
  rw [←prod_miss_Iio]
  calc
    _ = ∏ _k ∈ Finset.Iio j, (0.7935:ℝ) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      exact ite_eq_left ((Fin.lt_def.mp (Finset.mem_Iio.mp hk)).trans hj)
    _ = _ := by rw [Finset.prod_const,Fin.card_Iio]

theorem SlotCost.prior (hj : j ≤ ownIndex hd hi) :
    SlotCost hd hi (Finset.Iio j) (fun _ _ => 1) (preMissProb j) := by
  apply (SlotCost.base hd hi _).mono
  rw [←prod_miss_Iio]
  exact le_of_eq (Finset.prod_congr rfl fun _ hk =>
    axisBase_prior d ((Finset.mem_Iio.mp hk).trans_le hj))

theorem TensorCost.prior (hj : j ≤ ownIndex hd hi) :
    TensorCost hd hi (Finset.Iio j) (fun _ => 1) (preMissProb j) := by
  refine ⟨measurable_const,fun _ => zero_le_one,_,SlotCost.prior hj,?_⟩
  intro ξ _
  simp [slots]

theorem LocalPair.prior (hji : j ≤ ownIndex hd hi) (hjl : j ≤ ownIndex hd hl) :
    LocalPair hd hi hl (Finset.Iio j) (fun _ _ => 1) (preMissProb j) :=
  ⟨_,_,Separated.one.congr (fun _ _ => Complex.ofReal_one.symm),
    (TensorCost.prior hji).localCost,(TensorCost.prior hjl).localCost⟩

theorem LocalPair.first (hji : j ≤ ownIndex hd hi) (hjl : j ≤ ownIndex hd hl)
    (hj : j.val < 50) :
    LocalPair hd hi hl (Finset.Iio j) (fun _ _ => 1) (0.7935^j.val) :=
  (LocalPair.prior hji hjl).mono (preMissProb_first hj).le

end StrictPolya.Rows
end
end

/-! ## Subtracting a central event before estimating the product measure -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}

theorem LocalCost.difference (h : SlotCost hd hi s f a) (k : SlotCost hd hi s g c)
    (hk : ∀ δ : HeadIndex → ℝ, (∀ j, |δ j| ≤ 0.00025) → b ≤ slotIntegral hd hi s g δ)
    (hab : b ≤ a) (he : ∀ z, slots s g z ≤ slots s f z) (hm : Measurable p)
    (hp : ∀ ξ, 0 ≤ p ξ)
    (hle : ∀ ξ ∈ support (some i), p ξ ≤ slots s f (headCoords hd ξ) - slots s g (headCoords hd ξ)) :
    LocalCost hd hi s p (a-b) := by
  refine ⟨hm,hp,sub_nonneg.mpr hab,?_⟩
  intro q v hq
  obtain ⟨u,hu,hqu⟩ := hq.dom
  refine Mass.of_effective hd hi (hm.mul hq.meas) (fun ξ => mul_nonneg (hp ξ) (hq.pos ξ))
    ((h.slots_measurable.sub k.slots_measurable).mul hu.slots_measurable)
    (fun z => mul_nonneg (sub_nonneg.mpr (he z)) (hu.slots_nonneg z))
    (fun ξ hξ => mul_le_mul (hle ξ hξ) (hqu ξ hξ) (hq.pos ξ) (sub_nonneg.mpr (he _))) ?_
  intro δ hδ
  have h₁ := h.complement hu hδ
  have h₂ := k.complement hu hδ
  simp only [Pi.mul_apply,Pi.sub_apply,sub_mul,mul_sub]
  refine ⟨h₁.1.sub h₂.1,?_⟩
  rw [integral_sub h₁.1 h₂.1,h₁.2,h₂.2,← sub_mul,← sub_mul]
  exact mul_le_mul (sub_le_sub (h.le δ hδ) (hk δ hδ)) (hu.le δ hδ)
    (hu.integral_nonneg δ) (sub_nonneg.mpr hab)

end StrictPolya.Rows
end
end

/-! ## Gaussian bounds for the four central gate events -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}
variable {e : ℝ} {j : HeadIndex}

theorem shiftedGauss_clear (he : |e| ≤ 0.00025) :
    (∫ x in Icc (-0.83:ℝ) 0.83, shiftedGauss 0.72 e x) ≤ 0.7439 := by
  rw [shiftedGauss_setIntegral]
  apply (residual_probability_bounds (by norm_num) he).2.1.trans
  have h := (abs_le.mp (gaussian_local_0_83 (s:=0.00025) (by norm_num)).2).2
  norm_num at h
  linarith only [h]

theorem shiftedGauss_central (he : |e| ≤ 0.00025) :
    0.7327 ≤ ∫ x in Icc (-0.8115:ℝ) 0.8115, shiftedGauss 0.72 e x := by
  rw [shiftedGauss_setIntegral]
  refine le_trans ?_ (residual_probability_bounds (by norm_num) he).1
  have h := (abs_le.mp (gaussian_local_0_83 (s:=-0.01875) (by norm_num)).2).1
  rw [show (0.8115:ℝ)-0.00025 = 0.83 + -0.01875 by norm_num]
  norm_num at h
  linarith only [h]

theorem shiftedGauss_inner (he : |e| ≤ 0.00025) :
    0.72285 ≤ ∫ x in Icc (-0.795:ℝ) 0.795, shiftedGauss 0.72 e x := by
  rw [shiftedGauss_setIntegral]
  refine le_trans ?_ (residual_probability_bounds (by norm_num) he).1
  have h := (abs_le.mp (gaussian_local_0_83 (s:=-0.03525) (by norm_num)).2).1
  rw [show (0.795:ℝ)-0.00025 = 0.83 + -0.03525 by norm_num]
  norm_num at h
  linarith only [h]

theorem effective_center (hji : j < ownIndex hd hi) (hj : j.val < 50) (ha : a ≤ 0.83)
    (δ : HeadIndex → ℝ) :
    (∫ x, effective hd hi δ j x * centered a x) =
      ∫ x in Icc (-a) a, shiftedGauss 0.72 (δ j) x := by
  rw [effective_prior hd hi δ hji,shiftWidth,ite_eq_left hj]
  have he : ∀ x, (enlargedMiss j 0).indicator (shiftedGauss 0.72 (δ j)) x * centered a x =
      (Icc (-a) a).indicator (shiftedGauss 0.72 (δ j)) x := by
    intro x
    by_cases hx : x ∈ Icc (-a) a
    · have hz : x ∈ enlargedMiss j 0 := by
        intro hz
        have h := hz.1
        unfold missEdge lowerEdge at h
        rw [ite_eq_left hj] at h
        linarith only [h,(abs_le.mpr hx).trans ha]
      rw [centered,indicator_of_mem hx,indicator_of_mem hz,indicator_of_mem hx,mul_one]
    · rw [centered,indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]
  simp_rw [he]
  exact integral_indicator measurableSet_Icc

theorem axisCost_clear (hji : j < ownIndex hd hi) (hj : j.val < 50)
    (hδ : ∀ k, |δ k| ≤ 0.00025) :
    AxisCost (effective hd hi δ j) (centered 0.83) 0.7439 := by
  have h := AxisCost.restricted measurableSet_Icc
    (shiftedGauss_integrable 0.72 (δ j)).integrableOn (shiftedGauss_clear (hδ j))
  exact h.smaller (effective_measurable hd hi δ j) (effective_nonneg hd hi δ j)
    (effective_axis_first hd hi δ hji hj) (centered_measurable _) (centered_nonneg _)

end StrictPolya.Rows
end
end

/-! ## Upper and lower costs of prefix boxes -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}
variable {j : HeadIndex}

theorem centered_le_one (a x : ℝ) : centered a x ≤ 1 :=
  indicator_le_self' (f:=fun _ : ℝ => (1:ℝ)) (fun _ _ => zero_le_one) x

theorem slots_center (hd : 100000000 ≤ d) (j : HeadIndex) (a : ℝ) (ξ : Ambient d) :
    slots (Finset.Iio j) (fun _ => centered a) (headCoords hd ξ) =
      if ∀ k < headEmbed hd j, |ξ k| ≤ a then 1 else 0 := by
  split_ifs with h
  · refine Finset.prod_eq_one fun k hk => ?_
    have he : headEmbed hd k < headEmbed hd j := show k < j from Finset.mem_Iio.mp hk
    exact indicator_of_mem (abs_le.mp (h _ he)) _
  · push Not at h
    obtain ⟨k,hk,hk'⟩ := h
    let l : HeadIndex := ⟨k.val,lt_trans (show k.val < j.val from hk) j.isLt⟩
    have hl : l ∈ Finset.Iio j := Finset.mem_Iio.mpr (show l < j from hk)
    have hm : headCoords hd ξ l ∉ Icc (-a) a := fun h => not_le.mpr hk' (abs_le.mpr h)
    exact Finset.prod_eq_zero hl (indicator_of_notMem hm _)

theorem SlotCost.center_any (hd : 100000000 ≤ d) (hi : head (some i)) (j : HeadIndex) (a : ℝ) :
    SlotCost hd hi (Finset.Iio j) (fun _ => centered a)
      (∏ k ∈ Finset.Iio j, axisBase d (ownIndex hd hi) k) := by
  refine of_product (fun _ _ => centered_measurable _) (fun _ _ => centered_nonneg _)
    ?_ le_rfl
  intro δ hδ k _
  exact (axisCost_base hd hi hδ k).dominated (effective_measurable hd hi δ k)
    (centered_measurable _) (fun x => mul_nonneg (effective_nonneg hd hi δ k x)
      (centered_nonneg _ _)) (fun x => mul_le_mul_of_nonneg_left (centered_le_one _ x)
      (effective_nonneg hd hi δ k x))

theorem slotIntegral_center_ge (hji : j ≤ ownIndex hd hi) (hj : j.val < 50)
    (ha : a ≤ 0.83) (hb : 0 ≤ b)
    (h : ∀ e : ℝ, |e| ≤ 0.00025 → b ≤ ∫ x in Icc (-a) a, shiftedGauss 0.72 e x)
    (hδ : ∀ k, |δ k| ≤ 0.00025) :
    b^j.val ≤ slotIntegral hd hi (Finset.Iio j) (fun _ => centered a) δ := by
  have he : (∏ _k ∈ Finset.Iio j, b) = b^j.val := by rw [Finset.prod_const,Fin.card_Iio]
  rw [← he]
  refine Finset.prod_le_prod₀ (fun _ _ => hb) ?_
  intro k hk
  have hk' := Finset.mem_Iio.mp hk
  rw [effective_center (hk'.trans_le hji) ((Fin.lt_def.mp hk').trans hj) ha]
  exact h _ (hδ k)

theorem SlotCost.center_le (h : ∀ δ : HeadIndex → ℝ, (∀ k, |δ k| ≤ 0.00025) →
    ∀ k < j, AxisCost (effective hd hi δ k) (centered a) b) :
    SlotCost hd hi (Finset.Iio j) (fun _ => centered a) (b^j.val) := by
  refine of_product (B:=fun _ => b) (fun _ _ => centered_measurable _)
    (fun _ _ => centered_nonneg _) (fun _ hδ _ hk => h _ hδ _ (Finset.mem_Iio.mp hk)) ?_
  rw [Finset.prod_const,Fin.card_Iio]

end StrictPolya.Rows
end
end

/-! ## Prefix event costs for the corrected square and the long crossings -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}
variable {j : HeadIndex}

theorem LocalCost.off_center (hji : j ≤ ownIndex hd hi) (hj : j.val < 50)
    (ha : a ≤ 0.83) (hb : 0 ≤ b) (hb' : b ≤ 0.7935)
    (h : ∀ e : ℝ, |e| ≤ 0.00025 → b ≤ ∫ x in Icc (-a) a, shiftedGauss 0.72 e x)
    (hm : Measurable p) (hp : ∀ ξ, 0 ≤ p ξ) (hp' : ∀ ξ, p ξ ≤ 1)
    (hzero : ∀ ξ, (∀ k < headEmbed hd j, |ξ k| ≤ a) → p ξ = 0) :
    LocalCost hd hi (Finset.Iio j) p (0.7935^j.val-b^j.val) := by
  refine LocalCost.difference ((SlotCost.prior hji).mono (preMissProb_first hj).le)
    (SlotCost.center_any hd hi j a)
    (fun _ hδ => slotIntegral_center_ge hji hj ha hb h hδ)
    (pow_le_pow_left₀ hb hb' _) ?_ hm hp ?_
  · intro z
    exact Finset.prod_le_prod₀ (fun _ _ => centered_nonneg _ _)
      (fun _ _ => centered_le_one _ _)
  · intro ξ _
    rw [slots_center]
    have he : slots (Finset.Iio j) (fun _ _ => 1) (headCoords hd ξ) = 1 :=
      Finset.prod_eq_one (fun _ _ => rfl)
    rw [he]
    split
    next hξ => rw [hzero ξ hξ,sub_self]
    · simpa using hp' ξ

theorem LocalCost.gate_sub (hji : j ≤ ownIndex hd hi) (hj : j.val < 50) :
    LocalCost hd hi (Finset.Iio j) (fun ξ => (1-gate (headEmbed hd j) ξ)^2)
      (0.7935^j.val-0.7327^j.val) := by
  refine off_center hji hj (a:=0.8115) (by norm_num) (by norm_num) (by norm_num)
    (fun _ he => shiftedGauss_central he)
    ((measurable_const.sub (gate_continuous _).measurable).pow_const _) (fun _ => sq_nonneg _)
    ?_ (fun ξ hξ => by rw [gate_one hξ]; norm_num)
  intro ξ
  obtain ⟨h₁,h₂⟩ := gate_bounds (headEmbed hd j) ξ
  exact pow_le_one₀ (sub_nonneg.mpr h₂) (sub_le_self _ h₁)

theorem LocalCost.failure (hji : j ≤ ownIndex hd hi) (hj : j.val < 50) :
    LocalCost hd hi (Finset.Iio j) (fun ξ => (gateFailure (headEmbed hd j) ξ)^2)
      (0.7935^j.val-0.72285^j.val) := by
  refine off_center hji hj (a:=0.795) (by norm_num) (by norm_num) (by norm_num)
    (fun _ he => shiftedGauss_inner he)
    ((gateFailure_measurable _).pow_const _) (fun _ => sq_nonneg _) ?_ ?_
  · intro ξ
    exact pow_le_one₀ (gateFailure_bounds _ ξ).1 (gateFailure_bounds _ ξ).2
  · intro ξ hξ
    rw [gateFailure,ite_eq_left hξ]
    norm_num

theorem TensorCost.gate_sq (hji : j ≤ ownIndex hd hi) (hj : j.val < 50) :
    TensorCost hd hi (Finset.Iio j) (fun ξ => (gate (headEmbed hd j) ξ)^2) (0.7343^j.val) := by
  have hc : SlotCost hd hi (Finset.Iio j) (fun _ => centered 0.8135) (0.7343^j.val) :=
    SlotCost.center_le fun _ hδ _ hk => axisCost_centered hd hi hδ
      (hk.trans_le hji) ((Fin.lt_def.mp hk).trans hj)
  refine ⟨(gate_continuous _).measurable.pow_const _,fun _ => sq_nonneg _,_,hc,?_⟩
  intro ξ _
  rw [slots_center]
  obtain ⟨h₁,h₂⟩ := gate_bounds (headEmbed hd j) ξ
  split
  · exact pow_le_one₀ h₁ h₂
  next hn =>
    have hg : gate (headEmbed hd j) ξ = 0 :=
      le_antisymm (not_lt.mp (fun h => hn (fun k hk => (gate_pos.mp h k hk).le))) h₁
    rw [hg]
    norm_num

theorem TensorCost.clear (hji : j ≤ ownIndex hd hi) (hj : j.val < 50) :
    TensorCost hd hi (Finset.Iio j) (fun ξ => (gateClear (headEmbed hd j) ξ)^2) (0.7439^j.val) := by
  have hc : SlotCost hd hi (Finset.Iio j) (fun _ => centered 0.83) (0.7439^j.val) :=
    SlotCost.center_le fun _ hδ _ hk => axisCost_clear (hk.trans_le hji)
      ((Fin.lt_def.mp hk).trans hj) hδ
  refine ⟨(gateClear_measurable _).pow_const _,fun _ => sq_nonneg _,_,hc,?_⟩
  intro ξ _
  rw [slots_center,gateClear]
  split <;> norm_num

end StrictPolya.Rows
end
end

/-! ## Geometric mean bounds for the two transferred gate pairs -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Set StrictPolya.Random Multipliers

variable {d : ℕ} {i l : Fin (4*d)} {hd : 100000000 ≤ d}
  {hi : head (some i)} {hl : head (some l)}
  {s t : Finset HeadIndex} {f g : HeadIndex → ℝ → ℝ}
  {δ : HeadIndex → ℝ} {p q : Ambient d → ℝ} {a b c : ℝ}
open Real
variable {j : HeadIndex}

def failRate (n : ℕ) := √((0.7935^n-0.7327^n)*(0.7935^n-0.72285^n))

def clearRate (n : ℕ) := √(0.7343^n*0.7439^n)

theorem failRate_nonneg (n : ℕ) : 0 ≤ failRate n := sqrt_nonneg _

theorem clearRate_pos (n : ℕ) : 0 < clearRate n := by unfold clearRate; positivity

theorem LocalPair.failed (hji : j ≤ ownIndex hd hi) (hjl : j ≤ ownIndex hd hl)
    (hj : j.val < 50) :
    LocalPair hd hi hl (Finset.Iio j)
      (fun ξ η => (1-gate (headEmbed hd j) ξ) * gateFailure (headEmbed hd j) η)
      (failRate j.val) := by
  have hx := LocalCost.gate_sub hji hj
  have hy := LocalCost.failure hjl hj
  have hs := Separated.scalar ((measurable_const (a:=(1:ℝ))).sub (gate_continuous (headEmbed hd j)).measurable)
    (gateFailure_measurable (headEmbed hd j))
  rcases Nat.eq_zero_or_pos j.val with h|h
  · exact ⟨_,_,hs,hx.mono (by norm_num [failRate,h]),hy.mono (by norm_num [failRate,h])⟩
  · have hx' : 0 < (0.7935:ℝ)^j.val-0.7327^j.val := sub_pos.mpr
      (pow_lt_pow_left₀ (by norm_num) (by norm_num) h.ne')
    have hy' : 0 < (0.7935:ℝ)^j.val-0.72285^j.val := sub_pos.mpr
      (pow_lt_pow_left₀ (by norm_num) (by norm_num) h.ne')
    have hp := mul_pos hx' hy'
    exact of hs hx hy hx' (sqrt_pos.mpr hp) (sq_sqrt hp.le).ge

theorem LocalPair.cleared (hji : j ≤ ownIndex hd hi) (hjl : j ≤ ownIndex hd hl)
    (hj : j.val < 50) :
    LocalPair hd hi hl (Finset.Iio j)
      (fun ξ η => gate (headEmbed hd j) ξ * gateClear (headEmbed hd j) η)
      (clearRate j.val) := by
  exact scalar (gate_continuous _).measurable (gateClear_measurable _)
    (TensorCost.gate_sq hji hj).localCost (TensorCost.clear hjl hj).localCost
    (by positivity) (clearRate_pos _) (sq_sqrt (by positivity)).ge

end StrictPolya.Rows
end
end
