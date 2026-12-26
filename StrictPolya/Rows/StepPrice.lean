/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Rows.Fields
public import StrictPolya.Rows.FrameTranslation
public import StrictPolya.Rows.PatchDensity
public import StrictPolya.Rows.RampBounds
public import StrictPolya.Rows.RampQuotient
public import StrictPolya.Rows.RetainedBound
public import StrictPolya.Rows.StripCost
public import StrictPolya.Rows.TrigCost
public import StrictPolya.Rows.Unitary
import Mathlib.Tactic

/-! # Fourier filtering and costs of one varying step -/

/-! ## Mean prices at the short heat scale -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Frames Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)}
    {Ω : Set (Ambient d)} {P Q : Ambient d → Ambient d → ℝ} {a b : ℝ}

def ShortEstimate (Ω : Set (Ambient d)) (hd : 100000000 ≤ d) (i l : Index (4*d))
    (P : Ambient d → Ambient d → ℝ) (a : ℝ) : Prop :=
  MeanKernel hd i l (fun U => pricedKernel hd i l (domainFourierIndicator (domain U Ω))
    (restrictKernel (headWindow d) (headWindow d) (fun ξ η => (P ξ η:ℂ)))) (a * (1.000001 * heatLoss Ω (shortTime d)))

namespace ShortEstimate

theorem mono (h : ShortEstimate Ω hd i l P a) (hab : a ≤ b) :
    ShortEstimate Ω hd i l P b :=
  MeanKernel.mono h (mul_le_mul_of_nonneg_right hab (mul_nonneg (by norm_num) (heatLoss_nonneg _ (shortTime_pos hd).le)))

theorem congr (h : ShortEstimate Ω hd i l P a) (he : ∀ ξ η, P ξ η = Q ξ η) :
    ShortEstimate Ω hd i l Q a :=
  (show P = Q from funext fun ξ => funext (he ξ)) ▸ h

theorem add (h : ShortEstimate Ω hd i l P a) (k : ShortEstimate Ω hd i l Q b) :
    ShortEstimate Ω hd i l (fun ξ η => P ξ η + Q ξ η) (a+b) := by
  unfold ShortEstimate at *
  rw [add_mul]
  refine (h.add k).congr ?_
  intro U ξ η
  simp only [pricedKernel,restrictKernel,Complex.ofReal_add]
  split_ifs <;> ring

theorem sub (h : ShortEstimate Ω hd i l P a) (k : ShortEstimate Ω hd i l Q b) :
    ShortEstimate Ω hd i l (fun ξ η => P ξ η - Q ξ η) (a+b) := by
  unfold ShortEstimate at *
  rw [add_mul]
  refine (h.sub k).congr ?_
  intro U ξ η
  simp only [pricedKernel,restrictKernel,Complex.ofReal_sub]
  split_ifs <;> ring

theorem sum {α : Type*} {F : α → Ambient d → Ambient d → ℝ} {c : α → ℝ}
    (s : Finset α) (h : ∀ j ∈ s, ShortEstimate Ω hd i l (F j) (c j)) :
    ShortEstimate Ω hd i l (fun ξ η => ∑ j ∈ s, F j ξ η) (∑ j ∈ s, c j) := by
  unfold ShortEstimate at *
  rw [Finset.sum_mul]
  refine (MeanKernel.sum s (F := fun j U => pricedKernel hd i l (domainFourierIndicator (domain U Ω))
    (restrictKernel (headWindow d) (headWindow d) (fun ξ η => (F j ξ η:ℂ))))
    (c := fun j => c j * (1.000001 * heatLoss Ω (shortTime d))) h).congr ?_
  intro U ξ η
  by_cases hs : ξ ∈ support i ∧ η ∈ support l
  · by_cases ht : ξ ∈ headWindow d ∧ η ∈ headWindow d <;>
      simp only [pricedKernel,restrictKernel,hs,ht,true_and,ite_true,ite_false,
        Complex.ofReal_sum,Finset.mul_sum,mul_zero,Finset.sum_const_zero]
  · simp only [pricedKernel,restrictKernel,hs,ite_false,Finset.sum_const_zero]


theorem zero : ShortEstimate Ω hd i l (fun _ _ => 0) 0 := by
  unfold ShortEstimate
  rw [zero_mul]
  exact MeanKernel.zero.congr fun _ _ _ => by simp [pricedKernel,restrictKernel]

end ShortEstimate

end StrictPolya.Rows
end
end

/-! ## Filtered displacement estimate on a signed coordinate -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Frames Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {i l : Index (4*d)}
    {Ω : Set (Ambient d)} {P Q : Ambient d → Ambient d → ℝ} {a b : ℝ}

def pulse (x y : ℝ) := turnRate * (x-y) * triangleFilter shortRadius (x-y)

def kr : ℝ := turnRate * shortRadius

theorem kr_pos : 0 < kr := mul_pos turnRate_pos shortRadius_pos

theorem ShortEstimate.filtered (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (h : SeparatedBound hd i l (fun ξ η => (P ξ η:ℂ)) b) (hb : 0 ≤ b)
    (j : Fin (4*d)) (e : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ShortEstimate Ω hd i l
      (fun ξ η => pulse (offset j e ξ) (offset j e η)^k * P ξ η) (kr^k*b) := by
  let u := Rows.sign j • coordinate (axis j)
  have hu : ‖u‖ = 1 := by
    rw [show u = Rows.sign j • coordinate (axis j) from rfl, norm_smul,
      Real.norm_eq_abs,sign_abs,coord_norm,one_mul]
  let q := (Real.pi/shortRadius) • u
  have hm : Expected (law d) (fun U => phaseDensity d *
      (shortRadius^k/2 * displacementCost Ω q U))
      (shortRadius^k * (1.000001 * heatLoss Ω (shortTime d))) := by
    refine Expected.of_integral
      (((displacementCost_integrable hs hf q).const_mul _).const_mul _) ?_
    rw [integral_const_mul,integral_const_mul]
    have hle := mul_le_mul_of_nonneg_left (displacementCost_short hd hs hf hu)
      (show 0 ≤ shortRadius^k/2 by have := shortRadius_pos; positivity)
    dsimp only [q]
    linarith only [hle]
  have ht : 0 ≤ turnRate^k := pow_nonneg turnRate_pos.le _
  have hp := (h.scale ht).restrict (headWindow_measurable d) (headWindow_measurable d)
  have ha := MeanKernel.priced (g := fun U => Rows.filtered (domain U Ω) u shortRadius k)
    hp (mul_nonneg ht hb) (fun U => filtered_cost (rotated_measurable hs U)
      (finite_domain U hs hf) shortRadius_pos u k hk) hm
  unfold ShortEstimate
  rw [show kr^k*b * (1.000001 * heatLoss Ω (shortTime d)) =
      shortRadius^k * (1.000001 * heatLoss Ω (shortTime d)) * (turnRate^k*b) by
        rw [kr,mul_pow]; ring]
  refine ha.congr ?_
  intro U ξ η
  have hv : ⟪u,ξ-η⟫_ℝ = signedCoord j (ξ-η) := by
    dsimp only [u]
    rw [real_inner_smul_left,coord_inner,signedCoord]
  simp only [pricedKernel,restrictKernel,pulse,offset_diff,filtered_equation _ _ shortRadius_pos,
    hv,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
  split_ifs <;> ring

end StrictPolya.Rows
end
end

/-! ## Composition of filtered coordinate prices and outgoing tensor factors -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}

def StepPrice (hd : 100000000 ≤ d) (hj : head (some j)) (hi : head (some i))
    (hl : head (some l)) (K : Ambient d → Ambient d → ℝ) (x : ℝ) : Prop :=
  ∀ ⦃L : Ambient d → Ambient d → ℝ⦄ ⦃y : ℝ⦄,
    TensorPair hd hi hl (Finset.Ioi (ownIndex hd hj)) L y →
    ∀ {Ω : Set (Ambient d)}, MeasurableSet Ω → volume Ω < ⊤ →
      ShortEstimate Ω hd (some i) (some l) (fun ξ η => K ξ η * L ξ η) (x*y)

namespace StepPrice

theorem mono (h : StepPrice hd hj hi hl K x) (hle : x ≤ y) :
    StepPrice hd hj hi hl K y := by
  intro _ _ g _ hs hf
  exact (h g hs hf).mono (mul_le_mul_of_nonneg_right hle g.positive.le)

theorem congr (h : StepPrice hd hj hi hl K x) (he : ∀ ξ η, K ξ η = L ξ η) :
    StepPrice hd hj hi hl L x :=
  (show K = L from funext fun ξ => funext (he ξ)) ▸ h

theorem zero : StepPrice hd hj hi hl (fun _ _ => 0) 0 := by
  intro _ _ _ _ _ _
  simp only [zero_mul]
  exact ShortEstimate.zero

theorem add (h : StepPrice hd hj hi hl K x) (g : StepPrice hd hj hi hl L y) :
    StepPrice hd hj hi hl (fun ξ η => K ξ η + L ξ η) (x+y) := by
  intro _ _ p _ hs hf
  rw [add_mul]
  exact ((h p hs hf).add (g p hs hf)).congr (fun _ _ => (add_mul ..).symm)

theorem sub (h : StepPrice hd hj hi hl K x) (g : StepPrice hd hj hi hl L y) :
    StepPrice hd hj hi hl (fun ξ η => K ξ η - L ξ η) (x+y) := by
  intro _ _ p _ hs hf
  rw [add_mul]
  exact ((h p hs hf).sub (g p hs hf)).congr (fun _ _ => (sub_mul ..).symm)

theorem sum {α : Type*} {M : α → Ambient d → Ambient d → ℝ} {f : α → ℝ}
    (s : Finset α) (h : ∀ a ∈ s, StepPrice hd hj hi hl (M a) (f a)) :
    StepPrice hd hj hi hl (fun ξ η => ∑ a ∈ s, M a ξ η) (∑ a ∈ s, f a) := by
  intro L y p Ω hs hf
  rw [Finset.sum_mul]
  exact (ShortEstimate.sum (F := fun a ξ η => M a ξ η * L ξ η)
    (c := fun a => f a * y) s (fun a ha => h a ha p hs hf)).congr
    (fun _ _ => (Finset.sum_mul ..).symm)

theorem filter (h : LocalPair hd hi hl (Finset.Iic (ownIndex hd hj)) K x)
    (e : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    StepPrice hd hj hi hl
      (fun ξ η => pulse (offset j e ξ) (offset j e η)^k * K ξ η) (kr^k*x) := by
  intro L y p Ω hs hf
  have hh := h.mul p (by
    simp only [Finset.disjoint_left,Finset.mem_Iic,Finset.mem_Ioi]
    exact fun _ h₁ h₂ => (not_lt.mpr h₁) h₂)
  have hu : Finset.Iic (ownIndex hd hj) ∪ Finset.Ioi (ownIndex hd hj) = Finset.univ := by
    ext a
    simpa using le_or_gt a (ownIndex hd hj)
  rw [hu] at hh
  rw [mul_assoc]
  exact (ShortEstimate.filtered hs hf hh.bound hh.nonneg j e hk).congr
    (fun _ _ => (mul_assoc ..).symm)

end StepPrice

end StrictPolya.Rows
end
end

/-! ## Prices of the angular kernels on individual rectangles -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}

def FilteredPatch (hd : 100000000 ≤ d) (hj : head (some j)) (hi : head (some i))
    (hl : head (some l)) (e : ℝ) (z : Zone) (K : Ambient d → Ambient d → ℝ) (c : ℝ) :=
  StepPrice hd hj hi hl (patch j e z K) c

namespace FilteredPatch

theorem mono (h : FilteredPatch hd hj hi hl e z K x) (hle : x ≤ y) :
    FilteredPatch hd hj hi hl e z K y := StepPrice.mono h hle

theorem congr (h : FilteredPatch hd hj hi hl e z K x)
    (he : ∀ ξ η, z.Hit (offset j e ξ) (offset j e η) → K ξ η = L ξ η) :
    FilteredPatch hd hj hi hl e z L x := by
  refine StepPrice.congr h ?_
  intro ξ η
  unfold patch
  split
  next h' => exact he _ _ h'
  · rfl

theorem zero (he : ∀ ξ η, z.Hit (offset j e ξ) (offset j e η) → K ξ η = 0)
    (hx : 0 ≤ x) : FilteredPatch hd hj hi hl e z K x := by
  refine (StepPrice.zero.mono hx).congr ?_
  intro ξ η
  unfold patch
  split
  next h' => exact (he _ _ h').symm
  · rfl

theorem add (h : FilteredPatch hd hj hi hl e z K x) (g : FilteredPatch hd hj hi hl e z L y) :
    FilteredPatch hd hj hi hl e z (fun ξ η => K ξ η + L ξ η) (x+y) :=
  (StepPrice.add h g).congr (fun ξ η => by unfold patch; split <;> simp)

theorem sub (h : FilteredPatch hd hj hi hl e z K x) (g : FilteredPatch hd hj hi hl e z L y) :
    FilteredPatch hd hj hi hl e z (fun ξ η => K ξ η - L ξ η) (x+y) :=
  (StepPrice.sub h g).congr (fun ξ η => by unfold patch; split <;> simp)

theorem neg (h : FilteredPatch hd hj hi hl e z K x) :
    FilteredPatch hd hj hi hl e z (fun ξ η => -K ξ η) x := by
  have hz : FilteredPatch hd hj hi hl e z (fun _ _ => 0) 0 :=
    zero (fun _ _ _ => rfl) le_rfl
  simpa only [zero_sub,zero_add] using hz.sub h

end FilteredPatch

theorem PatchCost.filter (h : PatchCost hd hj hi hl e z K x) {k : ℕ} (hk : 1 ≤ k) :
    FilteredPatch hd hj hi hl e z
      (fun ξ η => pulse (offset j e ξ) (offset j e η)^k * K ξ η) (kr^k*x) :=
  (StepPrice.filter h e hk).congr (fun ξ η => by unfold patch; split <;> simp)

theorem PatchCost.once (h : PatchCost hd hj hi hl e z K x) :
    FilteredPatch hd hj hi hl e z
      (fun ξ η => pulse (offset j e ξ) (offset j e η) * K ξ η) (kr*x) := by
  simpa only [pow_one] using h.filter (k := 1) le_rfl

theorem PatchCost.twice (h : PatchCost hd hj hi hl e z K x) :
    FilteredPatch hd hj hi hl e z
      (fun ξ η => pulse (offset j e ξ) (offset j e η)^2 * K ξ η) (kr^2*x) :=
  h.filter (by decide)

def sinePatch (j : Fin (4*d)) (e : ℝ) (z : Zone) (both : Bool)
    (P Q : Ambient d → ℝ) (ξ η : Ambient d) :=
  z.sinePart both (axis j) (offset j e ξ) (offset j e η) (P ξ) (Q η) ξ η

def cosinePatch (j : Fin (4*d)) (e : ℝ) (z : Zone) (both : Bool)
    (P Q : Ambient d → ℝ) (ξ η : Ambient d) :=
  z.cosinePart both (axis j) (offset j e ξ) (offset j e η) (P ξ) (Q η) ξ η

end StrictPolya.Rows
end
end

/-! ## Sine and cosine terms without gate corrections -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}

variable {thin : Bool} {P Q : Ambient d → ℝ}

theorem kr_upper : kr ≤ 0.24784 := by
  unfold kr turnRate shortRadius
  norm_num
  linarith only [pi_lt_d6]

theorem Zone.flat_zero (hf : z.flat) (h : z.Hit x y) : ramp x - ramp y = 0 := by
  rw [phase h]
  cases z <;> first | exact False.elim hf | simp [ratio]

theorem Zone.flat_linear (hf : z.flat) (thin : Bool) : z.linearCharge thin = 0 := by
  cases z <;> first | exact False.elim hf | rfl

theorem Zone.flat_quadratic (hf : z.flat) (thin : Bool) : z.quadraticCharge thin = 0 := by
  cases z <;> first | exact False.elim hf | rfl

theorem offset_phase (j : Fin (4*d)) (e : ℝ) :
    Measurable (fun ξ => ramp (offset j e ξ)) :=
  (ramp_continuous.comp (offset_continuous j e)).measurable

def basicSine (x y : ℝ) := sin (ramp x-ramp y) * triangleFilter shortRadius (x-y)
def basicCosine (x y : ℝ) := (cos (ramp x-ramp y)-1) * triangleFilter shortRadius (x-y)^2

theorem PatchDensity.linear (h : PatchDensity hd hj hi hl e z thin r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c) :
    FilteredPatch hd hj hi hl e z (fun ξ η => basicSine (offset j e ξ) (offset j e η))
      (kr*(c*(r*z.linearCharge thin))) := by
  by_cases hz : z.flat
  · refine FilteredPatch.zero (fun ξ η hh => ?_) ?_
    · simp only [basicSine,Zone.flat_zero hz hh,sin_zero,zero_mul]
    · simp [Zone.flat_linear hz]
  have hf := h.rect g (Zone.ratio_flat thin hz) (Zone.linearCharge_pos hz thin)
  have ha := hf.times_unit (L := fun ξ η => sinc (ramp (offset j e ξ)-ramp (offset j e η)))
    (sinc_separated.comp (offset_phase j e) (offset_phase j e))
  refine ha.once.congr ?_
  intro ξ η hh
  rw [pulse,basicSine,sin_sinc,Zone.phase hh]
  ring

theorem PatchDensity.quadratic (h : PatchDensity hd hj hi hl e z thin r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c) :
    FilteredPatch hd hj hi hl e z (fun ξ η => basicCosine (offset j e ξ) (offset j e η))
      (kr^2*(1/2*(c*(r*z.quadraticCharge thin)))) := by
  by_cases hz : z.flat
  · refine FilteredPatch.zero (fun ξ η hh => ?_) ?_
    · simp [basicCosine,Zone.flat_zero hz hh]
    · simp [Zone.flat_quadratic hz]
  have hf := h.rect g (Zone.ratio_square_flat thin hz) (Zone.quadraticCharge_pos hz thin)
  have ha := hf.times (y := (1:ℝ)/2) (L := fun ξ η => cosCurvature (ramp (offset j e ξ)-ramp (offset j e η)))
    (cosCurvature_separated.comp (offset_phase j e) (offset_phase j e)) (by norm_num)
  refine ha.twice.congr ?_
  intro ξ η hh
  rw [pulse,basicCosine,cosCurvature_eq,Zone.phase hh]
  ring

end StrictPolya.Rows
end
end

/-! ## Combining angular rectangle estimates for a full transition -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}

variable {thin : Bool} {P Q : Ambient d → ℝ}

variable {price : Zone → ℝ} {both : Bool} {thinSet : Zone → Bool}

def sineLayer (j : Fin (4*d)) (e : ℝ) (both : Bool) (P Q : Ambient d → ℝ)
    (ξ η : Ambient d) :=
  filteredSine both (axis j) (offset j e ξ) (offset j e η) (P ξ) (Q η) ξ η

def cosineLayer (j : Fin (4*d)) (e : ℝ) (both : Bool) (P Q : Ambient d → ℝ)
    (ξ η : Ambient d) :=
  filteredCosine both (axis j) (offset j e ξ) (offset j e η) (P ξ) (Q η) ξ η

theorem collect_sine (h : ∀ z : Zone, FilteredPatch hd hj hi hl e z
    (sinePatch j e z both P Q) (price z)) :
    StepPrice hd hj hi hl (sineLayer j e both P Q) (∑ z,price z) :=
  StepPrice.sum (M := fun z => patch j e z (sinePatch j e z both P Q)) Finset.univ
    (fun z _ => h z)

theorem collect_cosine (h : ∀ z : Zone, FilteredPatch hd hj hi hl e z
    (cosinePatch j e z both P Q) (price z)) :
    StepPrice hd hj hi hl (cosineLayer j e both P Q) (∑ z,price z) :=
  StepPrice.sum (M := fun z => patch j e z (cosinePatch j e z both P Q)) Finset.univ
    (fun z _ => h z)

theorem plain_sine (h : ∀ z, PatchDensity hd hj hi hl e z (thinSet z) r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c)
    (hp : Zone.Balanced thinSet) :
    StepPrice hd hj hi hl (sineLayer j e false (fun _ => 0) (fun _ => 0))
      (kr*(c*(r*(0.09+0.01937)))) := by
  refine StepPrice.mono (collect_sine (price := fun z => kr*(c*(r*z.linearCharge (thinSet z))))
    (fun z => ((h z).linear g).congr ?_)) ?_
  · intro ξ η _
    simp [sinePatch,Zone.sinePart,sineLaw,basicSine]
  · rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp.linear (h .square).pos.le) g.nonneg) kr_pos.le

theorem plain_cosine (h : ∀ z, PatchDensity hd hj hi hl e z (thinSet z) r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c)
    (hp : Zone.Balanced thinSet) :
    StepPrice hd hj hi hl (cosineLayer j e false (fun _ => 0) (fun _ => 0))
      (kr^2*(1/2*(c*(r*(0.09+0.01937))))) := by
  refine StepPrice.mono (collect_cosine
    (price := fun z => kr^2*(1/2*(c*(r*z.quadraticCharge (thinSet z)))))
    (fun z => ((h z).quadratic g).congr ?_)) ?_
  · intro ξ η _
    cases z <;> simp [cosinePatch,Zone.cosinePart,cosineLaw,basicCosine]
  · rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp.quadratic
        (h .square).pos.le) g.nonneg) (by norm_num)) (sq_nonneg _)

end StrictPolya.Rows
end
end

/-! ## Bounded measurable factors for gated angular terms -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}

variable {thin : Bool} {P Q : Ambient d → ℝ}

def UnitFactor (P : Ambient d → ℝ) := Measurable P ∧ ∀ ξ, |P ξ| ≤ 1

namespace UnitFactor

theorem gateValue (k : Fin d) : UnitFactor (gate k) :=
  ⟨(gate_continuous k).measurable, fun ξ => by
    rw [abs_of_nonneg (gate_bounds k ξ).1]
    exact (gate_bounds k ξ).2⟩

theorem headValue (j i : Fin (4*d)) : UnitFactor (headGate j i) := by
  refine ⟨headGate_measurable j i,fun ξ => ?_⟩
  unfold headGate
  split
  · exact (gateValue _).2 _
  · norm_num

theorem zero : UnitFactor (fun _ : Ambient d => 0) :=
  ⟨measurable_const,fun _ => by norm_num⟩

theorem mul (hp : UnitFactor P) (hq : UnitFactor Q) :
    UnitFactor (fun ξ => P ξ * Q ξ) := by
  refine ⟨hp.1.mul hq.1,fun ξ => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul (hp.2 ξ) (hq.2 ξ) (abs_nonneg _) zero_le_one).trans (one_mul _).le

theorem cosine (j : Fin (4*d)) (e : ℝ) :
    UnitFactor (fun ξ => cos (ramp (offset j e ξ))) :=
  ⟨(offset_phase j e).cos,fun _ => abs_cos_le_one _⟩

theorem sine (j : Fin (4*d)) (e : ℝ) :
    UnitFactor (fun ξ => sin (ramp (offset j e ξ))) :=
  ⟨(offset_phase j e).sin,fun _ => abs_sin_le_one _⟩

end UnitFactor

namespace PatchCost

theorem product (h : PatchCost hd hj hi hl e z K c) (hp : UnitFactor P) (hq : UnitFactor Q) :
    PatchCost hd hj hi hl e z (fun ξ η => K ξ η * (P ξ * Q η)) c := by
  simpa only [one_mul] using h.weights hp.1 hq.1 zero_lt_one zero_lt_one
    (fun ξ _ => hp.2 ξ) (fun η _ => hq.2 η)

theorem on_left (h : PatchCost hd hj hi hl e z K c) (hp : UnitFactor P) :
    PatchCost hd hj hi hl e z (fun ξ η => K ξ η * P ξ) c := by
  simpa only [one_mul] using h.weight_left hp.1 zero_lt_one (fun ξ _ => hp.2 ξ)

theorem on_right (h : PatchCost hd hj hi hl e z K c) (hq : UnitFactor Q) :
    PatchCost hd hj hi hl e z (fun ξ η => K ξ η * Q η) c := by
  simpa only [one_mul] using h.weight_right hq.1 zero_lt_one (fun η _ => hq.2 η)

end PatchCost

end StrictPolya.Rows
end
end

/-! ## Order-one charges on short crossings and collars -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}

variable {thin : Bool} {P Q : Ambient d → ℝ}

namespace Zone

def massLength : Zone → ℝ
  | square => 0.09
  | lowLong | highLong => 0.01475
  | lowShort | highShort => √(0.01475*0.000001)
  | flatLow | flatHigh => √(0.014751*0.000001)

def collarCharge (z : Zone) := z.linearCharge z.lowerSineThin + z.massLength

def directCharge (z : Zone) :=
  if z = highLong then z.linearCharge z.lowerSineThin else z.collarCharge

theorem massLength_pos (z : Zone) : 0 < z.massLength := by
  cases z <;> unfold massLength <;> positivity

theorem massLength_cost (z : Zone) :
    RectCost (z.xBox z.lowerSineThin) (z.yBox z.lowerSineThin) (fun _ _ => 1) z.massLength := by
  have h := RectCost.one (z.xRange_bounds z.lowerSineThin).2.1
    (z.yRange_bounds z.lowerSineThin).2.1
  refine h.mono ?_
  cases z <;> norm_num [xRange,yRange,lowerSineThin,exterior,massLength]

theorem collarCharge_sum :
    lowShort.collarCharge + highShort.collarCharge +
      flatLow.collarCharge + flatHigh.collarCharge ≤ 0.000870 := by
  simp only [collarCharge,massLength,linearCharge,lineCost,lowerSineThin,ite_true]
  linarith only [collar_sum]

theorem directCharge_sum : ∑ z : Zone, z.directCharge ≤ 2*(0.09+0.01937)+0.000870 := by
  rw [sum_all]
  simp [directCharge]
  have h : square.collarCharge + lowLong.collarCharge +
      highLong.linearCharge highLong.lowerSineThin ≤ 2*(0.09+0.01937) := by
    norm_num [collarCharge,massLength,linearCharge,lineCost,lowerSineThin]
  linarith only [h,collarCharge_sum]

theorem correction_one (hz : z ≠ square) :
    (∀ x y, z.Hit x y → sin (ramp x) * sin (ramp y) = 0) ∨
      (∀ x y, z.Hit x y → cos (ramp x) * cos (ramp y) = 0) := by
  cases z with
  | square => exact False.elim (hz rfl)
  | lowLong | flatLow => left; intro x y h; simp [ramp_zero h.2.2.le]
  | highLong | flatHigh => right; intro x y h; simp [ramp_full h.1.1.le]
  | lowShort => left; intro x y h; simp [ramp_zero h.1.2.le]
  | highShort => right; intro x y h; simp [ramp_full h.2.1.le]

end Zone

end StrictPolya.Rows
end
end

/-! ## The unexpanded order-one sine law and the two short orders -/

@[expose] public section
noncomputable section
namespace StrictPolya.Rows
open HighDimPolya MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000

open Real Set StrictPolya.Random Multipliers

variable {d : ℕ} {hd : 100000000 ≤ d} {j i l : Fin (4*d)}
    {hj : head (some j)} {hi : head (some i)} {hl : head (some l)}
    {h : ℝ} {a b : HeadIndex} {δ : HeadIndex → ℝ}
    {u v e m n c x y r : ℝ} {z : Zone}
    {S T A B : Set ℝ} {p q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    {K L : Ambient d → Ambient d → ℝ}

variable {thin : Bool} {P Q : Ambient d → ℝ}

def sineDirect (x y a b : ℝ) := sineLaw x y a b * triangleFilter shortRadius (x-y)

theorem PatchDensity.sine_direct
    (h : PatchDensity hd hj hi hl e z z.lowerSineThin r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c)
    (hp : UnitFactor P) (hq : UnitFactor Q)
    (hz : z ≠ .square ∨ Q = fun _ => 0) :
    FilteredPatch hd hj hi hl e z
      (fun ξ η => sineDirect (offset j e ξ) (offset j e η) (P ξ) (Q η))
      (kr*c*r*z.collarCharge) := by
  have hb := h.rect g z.massLength_cost z.massLength_pos
  have hpre := h.linear g
  have he : (∀ ξ η, z.Hit (offset j e ξ) (offset j e η) →
      Q η*sin (ramp (offset j e ξ))*sin (ramp (offset j e η)) = 0) ∨
      (∀ x y, z.Hit x y → cos (ramp x)*cos (ramp y) = 0) := by
    rcases hz with hz|rfl
    · rcases Zone.correction_one hz with hs | hc
      · left; intro ξ η hh; rw [mul_assoc,hs _ _ hh,mul_zero]
      · exact Or.inr hc
    · left; intro ξ η _; simp
  rcases he with hs|hc
  · have hw := hb.product (hp.mul (UnitFactor.cosine j e)) (UnitFactor.cosine j e)
    refine ((hpre.sub hw.once).mono (le_of_eq (by rw [Zone.collarCharge]; ring))).congr ?_
    intro ξ η hh
    rw [sineDirect,sineLaw,hs ξ η hh,pulse,basicSine]
    ring
  · have hw := hb.product (UnitFactor.sine j e) (hq.mul (UnitFactor.sine j e))
    refine ((hpre.sub hw.once).mono (le_of_eq (by rw [Zone.collarCharge]; ring))).congr ?_
    intro ξ η hh
    rw [sineDirect,sineLaw,mul_assoc (P ξ),hc _ _ hh,pulse,basicSine]
    ring

theorem PatchDensity.sine_collar
    (h : PatchDensity hd hj hi hl e z z.lowerSineThin r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c)
    (hp : UnitFactor P) (hq : UnitFactor Q)
    (hz : z ≠ .square) (hs : z ≠ .lowLong) (ht : z ≠ .highLong) :
    FilteredPatch hd hj hi hl e z (sinePatch j e z true P Q) (kr*c*r*z.collarCharge) := by
  refine (h.sine_direct g hp hq (Or.inl hz)).congr ?_
  intro ξ η _
  cases z <;> first | rfl | contradiction

theorem PatchDensity.sine_unexpanded
    (h : PatchDensity hd hj hi hl e z z.lowerSineThin r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c)
    (hp : UnitFactor P) :
    FilteredPatch hd hj hi hl e z (sinePatch j e z false P (fun _ => 0))
      (kr*c*r*z.directCharge) := by
  rw [Zone.directCharge]
  split
  · rename_i he
    subst z
    refine ((h.linear g).mono (le_of_eq (by ring))).congr ?_
    intro ξ η hh
    simp [sinePatch,Zone.sinePart,sineLaw,basicSine,ramp_full hh.1.1.le]
  · exact h.sine_direct g hp UnitFactor.zero (Or.inr rfl)

theorem mixed_sine (h : ∀ z : Zone, PatchDensity hd hj hi hl e z z.lowerSineThin r)
    (g : LocalPair hd hi hl (Finset.Iio (ownIndex hd hj)) (fun _ _ => 1) c)
    (hp : UnitFactor P) :
    StepPrice hd hj hi hl (sineLayer j e false P (fun _ => 0))
      (kr*c*r*(2*(0.09+0.01937)+0.000870)) := by
  refine StepPrice.mono (collect_sine (price := fun z => kr*c*r*z.directCharge)
    (fun z => (h z).sine_unexpanded g hp)) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left Zone.directCharge_sum
    (mul_nonneg (mul_nonneg kr_pos.le g.nonneg) (h .square).pos.le)

end StrictPolya.Rows
end
end
