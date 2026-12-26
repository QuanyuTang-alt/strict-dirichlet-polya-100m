/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Random.Correction
public import StrictPolya.Residual.Input
import Mathlib.Tactic

/-! # Single-index estimates for the damping operator -/

/-! ## Strong measurability of the dyadic Hilbert–Schmidt pieces -/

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
variable {d m : ℕ} {X : Type*} [MeasurableSpace X]


lemma measurable_energy_family [SecondCountableTopology H]
    {A : X → H →L[ℂ] H} (ha : ∀ x, FiniteEnergy (A x))
    (h : ∀ v u, Measurable (fun x => ⟪v,A x u⟫_ℂ)) : StronglyMeasurable A := by
  obtain ⟨ι,b⟩ : ∃ ι : Type, Nonempty (HilbertBasis ι ℂ H) := ⟨_,⟨referenceBasis H⟩⟩
  let a := Classical.choice b
  let := Random.basis_countable a
  let c := pairedCountableSection ι
  refine stronglyMeasurable_of_tendsto atTop (fun n => Random.section_measurable a h (c n)) ?_
  apply tendsto_pi_nhds.mpr
  intro x
  exact tendsto_pairedBasisProjection_double_of_energy (A x) a a ((ha x).any_basis _) c c
    (tendsto_pairedCountableSection _) (tendsto_pairedCountableSection _)

lemma measurable_kernel_element {T : X → ScalarOp d} {k : X → Kernel d}
    (hk : ∀ x, HasKernel (T x) (k x))
    (hm : Measurable (fun z : X × Ambient d × Ambient d => k z.1 z.2.1 z.2.2))
    (v u : Frequency d) : Measurable (fun x => ⟪v,T x u⟫_ℂ) := by
  have he : (fun x => ⟪v,T x u⟫_ℂ) =
      fun x => ∫ ξ, ⟪v ξ, ∫ η, k x ξ η * u η ∂angularFrequencyMeasure d⟫_ℂ
        ∂angularFrequencyMeasure d := by
    funext x
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hk x).integral u] with ξ hξ
    rw [hξ]
  rw [he]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply (Lp.stronglyMeasurable v |>.comp_measurable measurable_snd).inner
  apply StronglyMeasurable.integral_prod_right
  exact (hm.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable u).comp_measurable measurable_snd)

lemma measurable_matrix {D : X → Operator d m} {k : X → MatrixField d m}
    (h : ∀ x, MatrixKernel (D x) (k x))
    (hm : ∀ i j, Measurable (fun z : X × Ambient d × Ambient d => k z.1 i j z.2.1 z.2.2)) :
    StronglyMeasurable D := by
  let := Random.frequency_second (d := d)
  apply measurable_energy_family (fun x => (h x).finiteEnergy)
  intro v u
  have he : (fun x => ⟪v,D x u⟫_ℂ) =
      fun x => ∑ i, ∑ j, ⟪v i,pairedFiniteBlockEntry (D x) i j (u j)⟫_ℂ := by
    funext x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← inner_sum,← blocks_apply,MatrixKernel.blocks_eq]
  rw [he]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    measurable_kernel_element (fun x => (h x).kernel i j) (hm i j) _ _

variable {hd : 100000000 ≤ d} {D : Operator d (4*d)} {k : MatrixField d (4*d)}
  (h : Input hd D k)

include h in
lemma Input.piece_meas (a b : Label) (i j : Index (4*d)) :
    Measurable (fun z : Random.Sample d × Ambient d × Ambient d =>
      pieceField hd k z.1 a b i j z.2.1 z.2.2) :=
  Measurable.ite (chosen_meas hd a b) ((h.kernel.meas i j).comp measurable_snd) measurable_const

lemma Input.E_meas (a b : Label) : StronglyMeasurable (fun ω => h.E ω a b) :=
  measurable_matrix (fun ω => h.piece_spec ω a b) (h.piece_meas a b)


end StrictPolya.Residual
end
end

/-! ## Measurability of the joint trace without choosing spectral vectors -/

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
variable {X : Type*} [MeasurableSpace X]


lemma inverse_measurable {A : X → H →L[ℂ] H} (ha : StronglyMeasurable A)
    (hi : ∀ x, IsUnit (A x)) : StronglyMeasurable (fun x => Ring.inverse (A x)) := by
  let : MeasurableSpace (H →L[ℂ] H) := borel _
  let : BorelSpace (H →L[ℂ] H) := ⟨rfl⟩
  let := ha.isSeparable_range.secondCountableTopology
  have hr : Measurable (Set.rangeFactorization A) := ha.measurable.subtype_mk
  have hc : ContinuousOn Ring.inverse (Set.range A) := by
    rintro _ ⟨x,rfl⟩
    exact (NormedRing.inverse_continuousAt (hi x).unit).continuousWithinAt
  exact (continuousOn_iff_continuous_domRestrict.mp hc).comp_stronglyMeasurable hr.stronglyMeasurable

structure Observable (R : X → Response H) : Prop where
  S : StronglyMeasurable (fun x => (R x).S)
  K : StronglyMeasurable (fun x => (R x).K)
  T : StronglyMeasurable (fun x => (R x).T)
  r : StronglyMeasurable (fun x => (R x).r)

namespace Observable
variable {R S : X → Response H} (hr : Observable R)
include hr

lemma numerator : StronglyMeasurable (fun x => (R x).numerator) :=
  (hr.T.mul (hr.S.sub ((stronglyMeasurable_const (b := Complex.I)).smul hr.K))).mul hr.T

lemma inverse : StronglyMeasurable (fun x => (R x).inverse) := by
  have hs : Continuous spectralPoint := by unfold spectralPoint; fun_prop
  have hm := ((continuous_algebraMap ℂ (H →L[ℂ] H)).comp hs).comp_stronglyMeasurable hr.r
  exact inverse_measurable (hm.sub hr.numerator) (fun x => (R x).numerator_mem)

lemma value : StronglyMeasurable (fun x => (R x).value) := by
  simp_rw [Response.value_eq]
  exact (hr.T.mul hr.inverse).mul hr.T

lemma G : StronglyMeasurable (fun x => (R x).G) := by
  simp_rw [Response.G_eq_diff]
  exact (stronglyMeasurable_const (b := (2 * Complex.I)⁻¹)).smul ((hr.value.star).sub hr.value)

lemma joint_meas [SecondCountableTopology H] (hs : Observable S)
    {E : X → H →L[ℂ] H} (he : StronglyMeasurable E) (hf : ∀ x, FiniteEnergy (E x)) :
    Measurable (fun x => joint (R x) (S x) (E x)) := by
  have hu : StronglyMeasurable (fun x => (R x).G * E x * (S x).G * star (E x)) :=
    ((hr.G.mul he).mul hs.G).mul he.star
  have hn (x : X) : Nuclear ((R x).G * E x * (S x).G * star (E x)) :=
    (product_expansion (((hf x).comp_left _).comp_right _) (hf x)).nuclear
  have hm := Complex.measurable_re.comp (Random.measurable_tr hu hn)
  have h : (fun x => joint (R x) (S x) (E x)) =
      Complex.re ∘ (fun x => tr ((R x).G * E x * (S x).G * star (E x))) := by
    funext x
    exact (congrArg Complex.re (joint_trace (R x) (S x) (hf x)))
  rw [h]
  exact hm

end Observable

end StrictPolya.Residual
end
end

/-! ## Conditional six-variable estimate on the shift probability space -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 500000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set Box
open StrictPolya.Random (Sample realized law z main₀ u average3)
variable {d m n : ℕ}
open Rows
variable {a b : Label} {ξ η : Ambient d} {ω : Sample d} {hd : 100000000 ≤ d}
variable {D : Operator d (4*d)} {k : MatrixField d (4*d)}
variable {R S : Sample d → Response (RowSpace d (4*d))}


structure Local (hd : 100000000 ≤ d) (a : Label) (R : Sample d → Response (RowSpace d (4*d)))
    : Prop extends Observable R where
  symbol : ∀ ω, (R ω).T = a.2.1.localT hd a.2.2 (realized hd ω)
  independent : ∀ ω ω', ω.2 = ω'.2 →
    (R ω).S = (R ω').S ∧ (R ω).K = (R ω').K ∧ (R ω).r = (R ω').r

lemma Local.frozen (h : Local hd a R) (I : Board) (n : ℕ) (ω : Sample d) :
    Fixed (fun p => R (I.renew hd n ω p)) :=
  ⟨fun p => (h.independent (I.renew hd n ω p) (I.renew hd n ω 0) rfl).1,
    fun p => (h.independent (I.renew hd n ω p) (I.renew hd n ω 0) rfl).2.1,
    fun p => (h.independent (I.renew hd n ω p) (I.renew hd n ω 0) rfl).2.2⟩

lemma price_meas {A : Sample d → MatrixField d (4*d)}
    (hm : ∀ i j, Measurable (fun z : Sample d × Ambient d × Ambient d =>
      A z.1 i j z.2.1 z.2.2)) :
    Measurable (fun ω => pairCost (A ω) (realized hd ω)) := by
  have hx := (Random.ρ_cont hd).measurable
  have hw : Measurable (fun z : Sample d × Ambient d =>
      levelProfile (radialGap (z.2+(realized hd z.1).ρ)) / rowMajorant z.2) :=
    (continuous_levelProfile.measurable.comp ((radialGap_continuous d).measurable.comp
      (measurable_snd.add (hx.comp measurable_fst)))).div
        ((rowMajorant_measurable d).comp measurable_snd)
  unfold pairCost
  refine Finset.measurable_fun_sum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ => ?_))
  apply Measurable.lintegral_prod_right
  exact ((((hm i j).norm.pow_const 2).mul
    (hw.comp (measurable_fst.prodMk measurable_snd.fst))).mul
      (hw.comp (measurable_fst.prodMk measurable_snd.snd))).ennreal_ofReal

namespace Input
variable (h : Input hd D k)

lemma frozen_const (I : Board) (c c' : Corner n) (hr : Local hd (tile I c) R)
    (hs : Local hd (tile I c') S) (ω : Sample d) :
    (∫⁻ p, ENNReal.ofReal (joint (R (I.renew hd n ω p)) (S (I.renew hd n ω p))
      (h.E ω (tile I c) (tile I c')))) ≤
      ENNReal.ofReal (pairRate n) * ∫⁻ p,
        pairCost (pieceField hd k ω (tile I c) (tile I c'))
          (realized hd (I.renew hd n ω p)) := by
  have hR := hr.frozen I n ω
  have hS := hs.frozen I n ω
  have h₀ := I.pair_price hd (c := c) (c' := c') (ρ := I.originShift hd n ω)
    (h.piece_spec ω (tile I c) (tile I c')) (h.located (ω := ω) I c c')
    (I.origin_cap hd n ω) (h.hit (ω := ω) I c c') (s := fun p => realized hd (I.renew hd n ω p))
    (I.origin_moves hd n ω) (t := main₀ ω) (fun _ => rfl)
    hR hS (fun p => hr.symbol (I.renew hd n ω p)) (fun p => hs.symbol (I.renew hd n ω p))
  exact h₀

lemma frozen (I : Board) (c c' : Corner n) (hr : Local hd (tile I c) R)
    (hs : Local hd (tile I c') S) (ω : Sample d) :
    (∫⁻ p, ENNReal.ofReal (joint (R (I.renew hd n ω p)) (S (I.renew hd n ω p))
      (h.E (I.renew hd n ω p) (tile I c) (tile I c')))) ≤
      ENNReal.ofReal (pairRate n) * ∫⁻ p,
        pairCost (pieceField hd k (I.renew hd n ω p) (tile I c) (tile I c'))
          (realized hd (I.renew hd n ω p)) := by
  have h₀ := h.frozen_const I c c' hr hs ω
  refine le_trans ?_ (h₀.trans ?_)
  · apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [ae_interiorDraw] with p hp
    rw [h.piece_stable I c c' hp]
  apply mul_le_mul_right
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [ae_interiorDraw] with p hp
  simp only [pieceField,tile_stable I c c' hp]


lemma mean_joint_meas (hr : Local hd a R) (hs : Local hd b S) :
    Measurable (fun ω => ENNReal.ofReal (joint (R ω) (S ω) (h.E ω a b))) := by
  let := Random.frequency_second (d := d)
  exact (hr.toObservable.joint_meas hs.toObservable (h.E_meas a b)
    (fun ω => h.piece_finite ω a b)).ennreal_ofReal

lemma mean_joint (hr : Local hd a R) (hs : Local hd b S) :
    (∫⁻ ω, ENNReal.ofReal (joint (R ω) (S ω) (h.E ω a b)) ∂law d) ≤
      ENNReal.ofReal (pairRate a.1) * ∫⁻ ω,
        pairCost (pieceField hd k ω a b) (realized hd ω) ∂law d := by
  by_cases hab : related a b
  · obtain ⟨n,I,c,c',rfl,rfl⟩ := related_tile hab
    have hm := h.mean_joint_meas hr hs
    have hv := price_meas (hd := hd) (A := fun ω => pieceField hd k ω (tile I c) (tile I c'))
      (h.piece_meas _ _)
    rw [I.conditioned hd n hm,I.conditioned hd n hv,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (h.frozen I c c' hr hs)
  simp [h.piece_zero hab,joint,energy,hilbertSchmidtEnergy]

end Input

end StrictPolya.Residual
end
end

/-! ## Combining the dyadic growth and local budget weights -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set Box
open StrictPolya.Random (Sample realized law z main₀ u average3)
variable {d m n : ℕ}
open Rows
variable {a b : Label} {ξ η : Ambient d} {ω : Sample d} {hd : 100000000 ≤ d}
variable {D : Operator d (4*d)} {k : MatrixField d (4*d)}
variable {R S : Sample d → Response (RowSpace d (4*d))}


def labelMass (a : Label) := tau a.1 a.2.1.1
def charge (n : ℕ) (k : Key) := (2:ℝ)^(9*n) / (weight k)^2
def tariff (a : Label) := charge a.1 a.2.1.1
def pairConstant : ℝ := 1800000000000000 * 10^16

lemma labelMass_pos (a : Label) : 0 < labelMass a := tau_pos _ _
lemma charge_pos (n : ℕ) (k : Key) : 0 < charge n k :=
  div_pos (by positivity) (sq_pos_of_pos (weight_pos _))
lemma tariff_pos (a : Label) : 0 < tariff a := charge_pos _ _
lemma pairConstant_pos : 0 < pairConstant := by unfold pairConstant; positivity

lemma price_identity (n : ℕ) (k : Key) :
    (tau n k * tau n k)⁻¹ * pairRate n = pairConstant * charge n k := by
  have h₁ := dyadic_pos n
  have h₂ := weight_pos k
  rw [← sq, tau, mul_pow,mul_pow,mul_pow, Real.sq_sqrt h₁.le,charge,pairConstant,pairRate,
    dyadic,div_pow (1:ℝ) 2 n,one_pow,show 4*n=n*4 by omega,show 9*n=n*9 by omega,
    pow_mul (2:ℝ) n 4,pow_mul (2:ℝ) n 9]
  field_simp
  ring

lemma mass_related (h : related a b) : labelMass b = labelMass a := by
  simp only [labelMass,h.1,h.2]

lemma label_identity (h : related a b) :
    (labelMass a * labelMass b)⁻¹ * pairRate a.1 = pairConstant * tariff a := by
  rw [mass_related h]
  exact price_identity _ _

def quote (hd : 100000000 ≤ d) (k : MatrixField d (4*d)) (a b : Label) (ω : Sample d) :=
  ENNReal.ofReal (tariff a) * pairCost (pieceField hd k ω a b) (realized hd ω)

namespace Input
variable (h : Input hd D k)

include h in
lemma quote_meas (a b : Label) : Measurable (quote hd k a b) :=
  measurable_const.mul (price_meas (hd := hd) (A := fun ω => pieceField hd k ω a b)
    (h.piece_meas _ _))

def bill (a b : Label) (R S : Sample d → Response (RowSpace d (4*d))) (ω : Sample d) :=
  ENNReal.ofReal ((labelMass a * labelMass b)⁻¹ * joint (R ω) (S ω) (h.E ω a b))

lemma bill_eq (a b : Label) (R S : Sample d → Response (RowSpace d (4*d))) (ω : Sample d) :
    h.bill a b R S ω = ENNReal.ofReal ((labelMass a * labelMass b)⁻¹) *
      ENNReal.ofReal (joint (R ω) (S ω) (h.E ω a b)) :=
  ENNReal.ofReal_mul' (joint_nonneg _ _ _)

lemma bill_meas (hr : Local hd a R) (hs : Local hd b S) : Measurable (h.bill a b R S) := by
  simp_rw [show h.bill a b R S = _ from funext (h.bill_eq a b R S)]
  exact measurable_const.mul (h.mean_joint_meas hr hs)

lemma bill_le (hr : Local hd a R) (hs : Local hd b S) :
    (∫⁻ ω, h.bill a b R S ω ∂law d) ≤
      ENNReal.ofReal pairConstant * ∫⁻ ω, quote hd k a b ω ∂law d := by
  simp_rw [bill_eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  by_cases hab : related a b
  · refine le_trans (mul_le_mul_right (h.mean_joint hr hs) _) ?_
    unfold quote
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos (labelMass_pos _) (labelMass_pos _)).le),
      label_identity hab, ENNReal.ofReal_mul pairConstant_pos.le]
  simp [h.piece_zero hab,joint,energy,hilbertSchmidtEnergy]

end Input

end StrictPolya.Residual
end
end

/-! ## Radial mass of a kernel at a single ordered frequency pair -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set Box
open StrictPolya.Random (Sample realized law z main₀ u average3)
variable {d m n : ℕ}
open Rows
variable {a b : Label} {ξ η : Ambient d} {ω : Sample d} {hd : 100000000 ≤ d}
variable {D : Operator d (4*d)} {k : MatrixField d (4*d)}


abbrev Pairs (d : ℕ) := Ambient d × Ambient d

def ratio (ρ ξ : Ambient d) := levelProfile (radialGap (ξ+ρ)) / rowMajorant ξ

def density (k : MatrixField d (4*d)) (ρ : Ambient d) (p : Pairs d) :=
  ∑ i, ∑ j, ‖k i j p.1 p.2‖^2 * ratio ρ p.1 * ratio ρ p.2

lemma ratio_nonneg (ρ ξ : Ambient d) : 0 ≤ ratio ρ ξ :=
  div_nonneg (levelProfile_pos _).le (rowMajorant_nonneg _)

lemma ratio_meas (ρ : Ambient d) : Measurable (ratio ρ) :=
  (continuous_levelProfile.measurable.comp ((radialGap_continuous d).measurable.comp
    (measurable_id.add measurable_const))).div (rowMajorant_measurable _)

lemma density_nonneg (k : MatrixField d (4*d)) (ρ : Ambient d) (p : Pairs d) :
    0 ≤ density k ρ p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (ratio_nonneg _ _)) (ratio_nonneg _ _)

lemma MatrixKernel.density_meas (h : MatrixKernel D k) (ρ : Ambient d) :
    Measurable (density k ρ) :=
  Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    ((((h.meas i j).norm.pow_const 2).mul ((ratio_meas ρ).comp measurable_fst)).mul
      ((ratio_meas ρ).comp measurable_snd))

lemma MatrixKernel.cost_eq (h : MatrixKernel D k) (s : Shift d) :
    pairCost k s = ∫⁻ p, ENNReal.ofReal (density k s.ρ p) ∂pairMeasure d := by
  let f := fun i j (p : Pairs d) => ‖k i j p.1 p.2‖^2 * ratio s.ρ p.1 * ratio s.ρ p.2
  have hm (i j : Index (4*d)) : Measurable (fun p => ENNReal.ofReal (f i j p)) :=
    ((((h.meas i j).norm.pow_const 2).mul ((ratio_meas s.ρ).comp measurable_fst)).mul
      ((ratio_meas s.ρ).comp measurable_snd)).ennreal_ofReal
  have he (p : Pairs d) : ENNReal.ofReal (density k s.ρ p) =
      ∑ i, ∑ j, ENNReal.ofReal (f i j p) := by
    have hp (i j : Index (4*d)) : 0 ≤ f i j p :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (ratio_nonneg _ _)) (ratio_nonneg _ _)
    exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hp i j))).trans
      (Finset.sum_congr rfl (fun i _ => ENNReal.ofReal_sum_of_nonneg (fun j _ => hp i j)))
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_fun_sum _ fun j _ => hm i j)]
  exact Finset.sum_congr rfl (fun i _ => (lintegral_finsetSum _ (fun j _ => hm i j)).symm)

lemma density_piece (k : MatrixField d (4*d)) (ρ : Ambient d) (p : Pairs d) :
    density (pieceField hd k ω a b) ρ p = if chosen hd a b ω p then density k ρ p else 0 := by
  rcases p with ⟨x,y⟩
  by_cases hc : chosen hd a b ω (x,y) <;>
    simp [density,pieceField,MatrixKernel.mask,hc]

def quoteAt (hd : 100000000 ≤ d) (k : MatrixField d (4*d))
    (ω : Sample d) (a b : Label) (p : Pairs d) :=
  ENNReal.ofReal (tariff a) * ENNReal.ofReal (density (pieceField hd k ω a b) (realized hd ω).ρ p)

namespace Input
variable (h : Input hd D k)
include h

lemma quoteAt_meas (ω : Sample d) (a b : Label) : Measurable (quoteAt hd k ω a b) :=
  measurable_const.mul ((h.piece_spec ω a b).density_meas _).ennreal_ofReal

lemma quote_eq (ω : Sample d) (a b : Label) :
    quote hd k a b ω = ∫⁻ p, quoteAt hd k ω a b p ∂pairMeasure d := by
  unfold quote quoteAt
  rw [(h.piece_spec ω a b).cost_eq,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end Input

end StrictPolya.Residual
end
end

/-! ## Allocation of each frequency pair to its unique weighted cost -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set Box
open StrictPolya.Random (Sample realized law z main₀ u average3)
variable {d m n : ℕ}
open Rows
variable {a b : Label} {ξ η : Ambient d} {ω : Sample d} {hd : 100000000 ≤ d}
variable {D : Operator d (4*d)} {k : MatrixField d (4*d)}


def multiplier (hd : 100000000 ≤ d) (ω : Sample d) (p : Pairs d) :=
  ∑' n : ℕ, ∑' I : Board,
    if I.award hd n ω p.1 p.2 then ENNReal.ofReal (charge n I.1) else 0

lemma multiplier_meas (hd : 100000000 ≤ d) :
    Measurable (fun z : Sample d × Pairs d => multiplier hd z.1 z.2) :=
  Measurable.tsum fun n => Measurable.tsum fun I =>
    Measurable.ite (I.award_meas hd n) measurable_const measurable_const

lemma multiplier_eq {I : Board} {p : Pairs d} (h : I.award hd n ω p.1 p.2) :
    multiplier hd ω p = ENNReal.ofReal (charge n I.1) := by
  unfold multiplier
  rw [tsum_eq_single n,tsum_eq_single I,ite_eq_left h]
  · intro J hn
    exact ite_eq_right (fun h' => hn (Board.award_unique h' h).2)
  intro m hn
  exact tsum_eq_zero_iff.mpr fun J =>
    ite_eq_right (fun h' => hn (Board.award_unique h' h).1)

lemma multiplier_short {p : Pairs d} (h : ¬ long hd (p.1-p.2)) : multiplier hd ω p = 0 := by
  apply tsum_eq_zero_iff.mpr
  intro n
  apply tsum_eq_zero_iff.mpr
  intro I
  exact ite_eq_right (fun he => h ⟨I.1,he.1.1.1⟩)

lemma quoteAt_zero {p : Pairs d} (h : ¬ chosen hd a b ω p) :
    quoteAt hd k ω a b p = 0 := by
  rw [quoteAt,density_piece,ite_eq_right h,ENNReal.ofReal_zero,mul_zero]

lemma quoteAt_sum (hd : 100000000 ≤ d) (k : MatrixField d (4*d)) (ω : Sample d) (p : Pairs d) :
    (∑' a, ∑' b, quoteAt hd k ω a b p) ≤
      multiplier hd ω p * ENNReal.ofReal (density k (realized hd ω).ρ p) := by
  by_cases hp : ∃ a b, chosen hd a b ω p
  · obtain ⟨a,b,h⟩ := hp
    rw [tsum_eq_single a,tsum_eq_single b,quoteAt,density_piece,ite_eq_left h,
      multiplier_eq h.2.1]
    · exact le_rfl
    · intro b' hn
      exact quoteAt_zero (fun h' => hn (chosen_unique h' h).2)
    intro a' hn
    exact tsum_eq_zero_iff.mpr (fun b' => quoteAt_zero (fun h' => hn (chosen_unique h' h).1))
  have hz (a b : Label) : ¬ chosen hd a b ω p := fun h => hp ⟨a,b,h⟩
  simp only [quoteAt_zero (hz _ _),tsum_zero,zero_le]

def payment (hd : 100000000 ≤ d) (k : MatrixField d (4*d)) (ω : Sample d) :=
  ∫⁻ p, multiplier hd ω p * ENNReal.ofReal (density k (realized hd ω).ρ p) ∂pairMeasure d

def expected (hd : 100000000 ≤ d) (k : MatrixField d (4*d)) :=
  ∫⁻ ω, payment hd k ω ∂law d

lemma sum_swap {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : Label → Label → X → ℝ≥0∞} (hf : ∀ a b, Measurable (f a b)) :
    (∫⁻ x, ∑' a, ∑' b, f a b x ∂μ) = ∑' a, ∑' b, ∫⁻ x, f a b x ∂μ := by
  rw [lintegral_tsum fun a => (Measurable.tsum (hf a)).aemeasurable]
  exact tsum_congr fun a => lintegral_tsum (fun b => (hf a b).aemeasurable)

namespace Input
variable (h : Input hd D k)

include h in
lemma quote_sum (ω : Sample d) :
    (∑' a, ∑' b, quote hd k a b ω) ≤ payment hd k ω := by
  simp_rw [h.quote_eq ω]
  rw [← sum_swap (h.quoteAt_meas ω)]
  exact lintegral_mono (quoteAt_sum hd k ω)

include h in
lemma quote_average :
    (∑' a, ∑' b, ∫⁻ ω, quote hd k a b ω ∂law d) ≤ expected hd k := by
  rw [← sum_swap h.quote_meas]
  exact lintegral_mono h.quote_sum

lemma total_bill {R : Label → Sample d → Response (RowSpace d (4*d))}
    (hr : ∀ a, Local hd a (R a)) :
    (∫⁻ ω, ∑' a, ∑' b, h.bill a b (R a) (R b) ω ∂law d) ≤
      ENNReal.ofReal pairConstant * expected hd k := by
  rw [sum_swap (f := fun a b => h.bill a b (R a) (R b))
    (fun a b => h.bill_meas (hr a) (hr b))]
  refine le_trans ?_ (mul_le_mul_right h.quote_average _)
  simp_rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun a => tsum_le_tsum fun b => h.bill_le (hr a) (hr b)

end Input

end StrictPolya.Residual
end
end

/-! ## Convergence of finite square truncations of the residual kernel -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set Box
open StrictPolya.Random (Sample realized law z main₀ u average3)
variable {d m n : ℕ}
open Rows
variable {a b : Label} {ξ η : Ambient d} {ω : Sample d} {hd : 100000000 ≤ d}
variable {D : Operator d (4*d)} {k : MatrixField d (4*d)}


def rest (hd : 100000000 ≤ d) (k : MatrixField d (4*d)) (ω : Sample d)
    (s : Finset Label) := k - ∑ a ∈ s, ∑ b ∈ s, pieceField hd k ω a b

lemma rest_zero {s : Finset Label} (ha : a ∈ s) (hb : b ∈ s) (hc : chosen hd a b ω (ξ,η))
    (k : MatrixField d (4*d)) (i j : Index (4*d)) : rest hd k ω s i j ξ η = 0 := by
  simp only [rest,Pi.sub_apply,Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem a ha,Finset.sum_eq_single_of_mem b hb]
  · simp [pieceField,MatrixKernel.mask,hc]
  · intro b' _ hn
    have h : ¬ chosen hd a b' ω (ξ,η) := fun h => hn (chosen_unique h hc).2
    simp [pieceField,MatrixKernel.mask,h]
  intro a' _ hn
  apply Finset.sum_eq_zero
  intro b' _
  have h : ¬ chosen hd a' b' ω (ξ,η) := fun h => hn (chosen_unique h hc).1
  simp [pieceField,MatrixKernel.mask,h]

lemma rest_bound (hd : 100000000 ≤ d) (k : MatrixField d (4*d)) (ω : Sample d)
    (s : Finset Label) (i j : Index (4*d)) (ξ η : Ambient d) :
    ‖rest hd k ω s i j ξ η‖^2 ≤ ‖k i j ξ η‖^2 := by
  by_cases h : ∃ a ∈ s, ∃ b ∈ s, chosen hd a b ω (ξ,η)
  · obtain ⟨a,ha,b,hb,hc⟩ := h
    rw [rest_zero ha hb hc]
    simp
  have hz (a : Label) (ha : a ∈ s) (b : Label) (hb : b ∈ s) : ¬ chosen hd a b ω (ξ,η) :=
    fun hc => h ⟨a,ha,b,hb,hc⟩
  simp only [rest,Pi.sub_apply,Finset.sum_apply]
  rw [Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun b hb => ?_)),sub_zero]
  simp [pieceField,MatrixKernel.mask,hz a ha b hb]

namespace Input
variable (h : Input hd D k)

def errorOp (ω : Sample d) (s : Finset Label) := D - ∑ a ∈ s, ∑ b ∈ s, h.E ω a b

lemma error_kernel (ω : Sample d) (s : Finset Label) :
    MatrixKernel (h.errorOp ω s) (rest hd k ω s) :=
  h.kernel.sub (MatrixKernel.sum s (fun a => MatrixKernel.sum s (h.piece_spec ω a)))

include h in
lemma ae_rest (ω : Sample d) (i j : Index (4*d)) :
    ∀ᵐ p ∂pairMeasure d, ∀ᶠ s in atTop, rest hd k ω s i j p.1 p.2 = 0 := by
  filter_upwards [h.chosen_ae ω] with p hp
  by_cases hn : k i j p.1 p.2 = 0
  · filter_upwards with s
    have he := rest_bound hd k ω s i j p.1 p.2
    simpa [hn] using he
  obtain ⟨a,b,hc⟩ := hp i j hn
  filter_upwards [eventually_ge_atTop ({a,b} : Finset Label)] with s hs
  exact rest_zero (hs (by simp : a ∈ ({a,b} : Finset Label)))
    (hs (by simp : b ∈ ({a,b} : Finset Label))) hc k i j

lemma error_entry (ω : Sample d) (i j : Index (4*d)) :
    Tendsto (fun s => energy (pairedFiniteBlockEntry (h.errorOp ω s) i j)) atTop (𝓝 0) := by
  let f := fun s (p : Ambient d × Ambient d) => ‖rest hd k ω s i j p.1 p.2‖^2
  have hi (s : Finset Label) : Integrable (f s) (pairMeasure d) :=
    ((h.error_kernel ω s).square i j).square
  have he (s : Finset Label) : energy (pairedFiniteBlockEntry (h.errorOp ω s) i j) =
      ∫ p, f s p ∂pairMeasure d := by
    rw [integral_prod _ (hi s)]
    exact (((h.error_kernel ω s).kernel i j).energy ((h.error_kernel ω s).finite i j)).2
  simp_rw [he]
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := f) (f := fun _ => (0:ℝ)) (l := atTop) _
    (Eventually.of_forall fun s => (hi s).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall fun p => by
      simpa [f,Real.norm_eq_abs] using rest_bound hd k ω s i j p.1 p.2)
    (h.kernel.square i j).square
    ((h.ae_rest ω i j).mono fun p hp => tendsto_const_nhds.congr'
      (hp.mono fun s hs => by simp [f,hs]))
  simpa only [integral_zero] using ht

lemma error_energy (ω : Sample d) : Tendsto (fun s => energy (h.errorOp ω s)) atTop (𝓝 0) := by
  simp_rw [fun s => (h.error_kernel ω s).energy_eq]
  have ht := tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ
    (fun j _ => h.error_entry ω i j))
  simpa only [Finset.sum_const_zero] using ht

lemma error_norm (ω : Sample d) : Tendsto (fun s => ‖h.errorOp ω s‖) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => norm_nonneg _) (fun s => opNorm_le_energy (h.error_kernel ω s).finiteEnergy)
  simpa only [sqrt_zero] using (h.error_energy ω).sqrt

end Input

end StrictPolya.Residual
end
end

/-! ## Index estimate averaged over all shift variables -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set Box
open StrictPolya.Random (Sample realized law z main₀ u average3)
variable {d m n : ℕ}
open Rows
variable {a b : Label} {ξ η : Ambient d} {ω : Sample d} {hd : 100000000 ≤ d}
variable {D : Operator d (4*d)} {k : MatrixField d (4*d)}


abbrev Vector (d : ℕ) := RowSpace d (4*d)
abbrev Ops (d : ℕ) := Operator d (4*d)
abbrev Bases (d : ℕ) := Sample d → Base (Vector d)
abbrev Patches (d : ℕ) := Sample d → Label → Patch (Vector d)

namespace Input
variable (h : Input hd D k)

lemma approximation {P : Label → Patch (Vector d)}
    (hm : ∀ a b, (P a).χ * h.E ω a b * (P b).χ = h.E ω a b)
    (T : Ops d) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset Label, ‖D - kernelSum P (h.E ω) s‖ * ‖T‖^2 ≤ ε := by
  have he (s : Finset Label) : D - kernelSum P (h.E ω) s = h.errorOp ω s := by
    unfold kernelSum partialKernel errorOp
    simp only [hm,Finset.univ_eq_attach,Finset.sum_attach]
    rw [Finset.sum_attach s (fun a => ∑ b ∈ s, h.E ω a b)]
  have ht := (h.error_norm ω).mul_const (‖T‖^2)
  rw [zero_mul] at ht
  obtain ⟨s,hs⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨s,by rw [he]; exact hs.le⟩

variable {U : Bases d} {P : Patches d}

structure Localization (h : Input hd D k) (U : Bases d) (P : Patches d) : Prop where
  mass : ∀ ω a, (P ω a).τ = labelMass a
  controlled : ∀ ω s, Budget (fun i : (s : Finset Label) => P ω i) (U ω) 0.26
  pieces : ∀ ω a b, (P ω a).χ * h.E ω a b * (P ω b).χ = h.E ω a b
  majorizes : ∀ ω x, |form D x| ≤ form (U ω).B x
  localize : ∀ {η : ℝ} (hη : 0 < η) a,
    Local hd a (fun ω => (P ω a).response (U ω) hη)

lemma joint_estimate (hP : h.Localization U P) {η : ℝ} (hη : 0 < η) :
    (∫⁻ ω, jointSum (P ω) (U ω) hη (h.E ω) ∂law d) ≤
      ENNReal.ofReal pairConstant * expected hd k := by
  have h₀ := h.total_bill (hP.localize hη)
  simpa only [jointSum,bill,weightedJoint,hP.mass] using h₀

theorem index_estimate (hP : h.Localization U P) (hc : IsCompactOperator D)
    (hs : IsSelfAdjoint D) {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (ha' : a < η⁻¹) :
    (∫⁻ ω, ENNReal.ofReal ((U ω).difference D a η * a^2) ∂law d) ≤
      ENNReal.ofReal (1.26^2 * pairConstant) * expected hd k := by
  have hp (ω : Sample d) := (U ω).joint_index hc hs (hP.majorizes ω) hη ha ha'
    (by norm_num : (0:ℝ) ≤ 0.26) (hP.controlled ω) (h.piece_finite ω)
    (h.approximation (hP.pieces ω) (U ω).T)
  refine le_trans (lintegral_mono hp) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (sq_nonneg _), mul_assoc,show (1:ℝ)+0.26=1.26 by norm_num]
  exact mul_le_mul_right (h.joint_estimate hP hη) _

end Input

end StrictPolya.Residual
end
end
