/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Edges
public import StrictPolya.Residual.Diagonal
public import StrictPolya.Residual.PairPrice
public import StrictPolya.Residual.Plane
public import StrictPolya.Residual.Selection
public import StrictPolya.Rows.KernelIntegral
public import StrictPolya.Rows.Unitary
import Mathlib.Tactic

/-! # Restricted kernels on the first rows -/

/-! ## Building Hilbert–Schmidt operators from restricted kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows
open scoped Classical ComplexOrder ComplexConjugate
variable {d : ℕ}

abbrev pairMeasure (d : ℕ) := (angularFrequencyMeasure d).prod (angularFrequencyMeasure d)

structure SquareKernel (k : Kernel d) : Prop where
  meas : Measurable (Function.uncurry k)
  fiber : ∀ ξ, Integrable (fun η => ‖k ξ η‖^2) (angularFrequencyMeasure d)
  square : Integrable (fun p : Ambient d × Ambient d => ‖k p.1 p.2‖^2) (pairMeasure d)

namespace SquareKernel
variable {k : Kernel d}

lemma of_operator {E : ScalarOp d} (he : FiniteEnergy E) (hk : HasKernel E k)
    (hm : Measurable (Function.uncurry k)) : SquareKernel k :=
  ⟨hm,hk.integrable_sq,hk.product_integrable he hm⟩

lemma indicator (h : SquareKernel k) {P : Ambient d × Ambient d → Prop}
    (hp : MeasurableSet {p | P p}) :
    SquareKernel (fun ξ η => if P (ξ,η) then k ξ η else 0) := by
  refine ⟨Measurable.ite hp h.meas measurable_const,fun ξ => ?_,?_⟩
  · have hs : MeasurableSet {η | P (ξ,η)} :=
      (measurable_const.prodMk measurable_id) hp
    apply ((h.fiber ξ).indicator hs).congr
    filter_upwards with η
    by_cases hh : P (ξ,η) <;> simp [Set.indicator,hh]
  apply (h.square.indicator hp).congr
  filter_upwards with p
  by_cases hh : P p <;> simp [Set.indicator,hh]

lemma mem (h : SquareKernel k) (ξ : Ambient d) :
    MemLp (fun η => conj (k ξ η)) 2 (angularFrequencyMeasure d) := by
  have hm : Measurable (fun η => k ξ η) := h.meas.comp (measurable_const.prodMk measurable_id)
  apply (memLp_two_iff_integrable_sq_norm ((Complex.continuous_conj.measurable.comp hm).aestronglyMeasurable)).mpr
  simp only [Function.comp_apply,Complex.norm_conj]
  exact h.fiber ξ

def row (h : SquareKernel k) (ξ : Ambient d) : Frequency d := (h.mem ξ).toLp _

lemma row_ae (h : SquareKernel k) (ξ : Ambient d) :
    (h.row ξ : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun η => conj (k ξ η) :=
  (h.mem ξ).coeFn_toLp

lemma row_inner (h : SquareKernel k) (v : Frequency d) :
    StronglyMeasurable (fun ξ => ⟪v,h.row ξ⟫_ℂ) := by
  have he : (fun ξ => ⟪v,h.row ξ⟫_ℂ) =
      (fun ξ => ∫ η, ⟪v η,conj (k ξ η)⟫_ℂ ∂angularFrequencyMeasure d) := by
    funext ξ
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.row_ae ξ] with η hy
    rw [hy]
  rw [he]
  apply StronglyMeasurable.integral_prod_right
  exact (((Lp.stronglyMeasurable v).comp_measurable measurable_snd).inner
    (Complex.continuous_conj.measurable.comp h.meas).stronglyMeasurable)

lemma row_measurable (h : SquareKernel k) : StronglyMeasurable h.row := by
  let := frequency_basis_countable d
  let b := referenceBasis (Frequency d)
  let F := fun s : Finset (exists_hilbertBasis ℂ (Frequency d)).choose =>
    fun ξ => ∑ i ∈ s, ⟪b i,h.row ξ⟫_ℂ • b i
  refine stronglyMeasurable_of_tendsto atTop (f := F)
    (fun s => Finset.stronglyMeasurable_fun_sum s
      (fun i _ => (h.row_inner _).smul stronglyMeasurable_const)) ?_
  apply tendsto_pi_nhds.mpr
  intro ξ
  have hx := b.hasSum_repr (h.row ξ)
  simp only [HilbertBasis.repr_apply_apply] at hx
  exact hx

lemma rows_mem (h : SquareKernel k) : MemLp h.row 2 (angularFrequencyMeasure d) := by
  rw [memLp_two_iff_integrable_sq_norm h.row_measurable.aestronglyMeasurable]
  apply h.square.integral_prod_left.congr
  filter_upwards with ξ
  rw [sq_norm_L2_eq_integral]
  apply integral_congr_ae
  filter_upwards [h.row_ae ξ] with η he
  rw [he,Complex.norm_conj]

def op (h : SquareKernel k) : ScalarOp d :=
  l2KernelEvaluation _ h.row h.rows_mem

lemma hasKernel (h : SquareKernel k) : HasKernel h.op k :=
  ⟨h.row, h.row_measurable.aestronglyMeasurable,
    l2KernelEvaluation_coeFn _ _ _,h.row_ae⟩

lemma finite (h : SquareKernel k) : FiniteEnergy h.op := by
  let := frequency_basis_countable d
  exact l2KernelEvaluation_hilbertSchmidtEnergy_lt_top _ h.row h.rows_mem _

end SquareKernel

end StrictPolya.Residual
end
end

/-! ## Square-integrable kernels on finite row sums -/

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
variable {d m : ℕ} {ι : Type} [Fintype ι]

lemma blocks_apply (L : ι → ι → H →L[ℂ] H) (x : Blocks ι H) (i : ι) :
    blocks L x i = ∑ j, L i j (x j) := by
  apply ext_inner_right ℂ
  intro y
  simp only [blocks,stack_apply,adjoint_inner_left,PiLp.inner_apply,adjoint_inner_right,sum_inner]

lemma blocks_entry (L : ι → ι → H →L[ℂ] H) (i j : ι) :
    pairedFiniteBlockEntry (blocks L) i j = L i j := by
  have h : blocks L = pairedBlockFromEntries (spaces := fun _ : ι => H) L := by
    ext x k : 2
    rw [blocks_apply,pairedBlockFromEntries_apply]
  rw [h, pairedBlockFromEntries_entry]

lemma opNorm_le_energy {T : H →L[ℂ] H} (h : FiniteEnergy T) :
    ‖T‖ ≤ Real.sqrt (energy T) := by
  apply opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  intro x hx
  have hv : Orthonormal ℂ (fun _ : Unit => x) :=
    ⟨fun _ => hx,fun i j hn => (hn (Subsingleton.elim i j)).elim⟩
  apply Real.le_sqrt_of_sq_le
  simpa using energy_orthonormal h hv

abbrev MatrixField (d m : ℕ) := Index m → Index m → Kernel d

structure MatrixKernel (D : Operator d m) (k : MatrixField d m) : Prop where
  meas : ∀ i j, Measurable (Function.uncurry (k i j))
  finite : ∀ i j, FiniteEnergy (pairedFiniteBlockEntry D i j)
  kernel : ∀ i j, HasKernel (pairedFiniteBlockEntry D i j) (k i j)

namespace MatrixKernel
variable {D : Operator d m} {k : MatrixField d m} (h : MatrixKernel D k)

include h in
lemma square (i j : Index m) : SquareKernel (k i j) :=
  SquareKernel.of_operator (h.finite i j) (h.kernel i j) (h.meas i j)

omit h in
lemma blocks_eq (D : Operator d m) : blocks (pairedFiniteBlockEntry D) = D :=
  pairedBlock_ext_entries (blocks_entry _)

include h in
lemma finiteEnergy : FiniteEnergy D := by rw [← blocks_eq D]; exact blocks_finite h.finite

include h in
lemma energy_eq : energy D = ∑ i, ∑ j, energy (pairedFiniteBlockEntry D i j) :=
  (congrArg energy (blocks_eq D)).symm.trans (blocks_energy h.finite)

def assemble {k : MatrixField d m} (hk : ∀ i j, SquareKernel (k i j)) : Operator d m :=
  blocks (fun i j => (hk i j).op)

lemma of_assemble (hk : ∀ i j, SquareKernel (k i j)) : MatrixKernel (assemble hk) k := by
  refine ⟨fun i j => (hk i j).meas,?_,?_⟩
  · intro i j
    rw [assemble,blocks_entry]
    exact (hk i j).finite
  intro i j
  rw [assemble,blocks_entry]
  exact (hk i j).hasKernel

def mask (k : MatrixField d m) (P : Ambient d × Ambient d → Prop) : MatrixField d m :=
  fun i j ξ η => if P (ξ,η) then k i j ξ η else 0

def piece {P : Ambient d × Ambient d → Prop} (hp : MeasurableSet {p | P p}) :
    Operator d m := assemble (k := mask k P) (fun i j => (h.square i j).indicator hp)

include h in
lemma piece_spec {P : Ambient d × Ambient d → Prop} (hp : MeasurableSet {p | P p}) :
    MatrixKernel (h.piece hp) (mask k P) := of_assemble _

end MatrixKernel

end StrictPolya.Residual
end
end

/-! ## Weighted Hilbert–Schmidt mass for a matrix of kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows
open scoped Classical ComplexOrder ComplexConjugate
variable {d : ℕ} {m : ℕ}
namespace MatrixKernel
variable {D : Operator d m} {k : MatrixField d m} (h : MatrixKernel D k)
include h

lemma energy_lintegral :
    ENNReal.ofReal (energy D) =
      ∑ i, ∑ j, ∫⁻ p : Ambient d × Ambient d,
        ENNReal.ofReal (‖k i j p.1 p.2‖^2) ∂pairMeasure d := by
  have hn (i j : Index m) := energy_nonneg (pairedFiniteBlockEntry D i j)
  rw [h.energy_eq,ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hn i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hn i j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hk := (h.square i j).square
  rw [← ofReal_integral_eq_lintegral_ofReal hk (Eventually.of_forall fun _ => sq_nonneg _),
    integral_prod _ hk]
  exact congrArg _ ((h.kernel i j).energy (h.finite i j)).2

lemma mul (a b : RealSymbol d) :
    MatrixKernel (repeatOp (Index m) a.op * D * repeatOp (Index m) b.op)
      (fun i j ξ η => (a ξ : ℂ) * k i j ξ η * (b η : ℂ)) := by
  have he (i j : Index m) :
      pairedFiniteBlockEntry (repeatOp (Index m) a.op * D * repeatOp (Index m) b.op) i j =
        a.op * pairedFiniteBlockEntry D i j * b.op := by
    change pairedFiniteBlockEntry (pairedFiniteBlockDiagonal (fun _ => a.op) * D *
      pairedFiniteBlockDiagonal (fun _ => b.op)) i j = _
    rw [entry_blockDiagonal_right,entry_blockDiagonal_left]
  refine ⟨fun i j => ?_,fun i j => ?_,fun i j => ?_⟩
  · exact ((Complex.measurable_ofReal.comp (a.meas.comp measurable_fst)).mul
      (h.meas i j)).mul (Complex.measurable_ofReal.comp (b.meas.comp measurable_snd))
  · rw [he]
    exact ((h.finite i j).comp_left a.op).comp_right b.op
  rw [he]
  exact ((h.kernel i j).mul_left a).mul_right b

end MatrixKernel


end StrictPolya.Residual
end
end

/-! ## Arithmetic and uniqueness of square-integrable block kernels -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows
open scoped Classical ComplexOrder ComplexConjugate
variable {d : ℕ} {m : ℕ}
namespace MatrixKernel
variable {D E : Operator d m} {k l : MatrixField d m}


lemma zero : MatrixKernel (0 : Operator d m) 0 := by
  refine ⟨fun _ _ => measurable_const,fun i j => ?_,fun i j => ?_⟩
  · simpa [show pairedFiniteBlockEntry (0 : Operator d m) i j = 0 from rfl] using
      (FiniteEnergy.zero (H := Frequency d) (G := Frequency d))
  exact HasKernel.zero

lemma add (h : MatrixKernel D k) (h' : MatrixKernel E l) : MatrixKernel (D+E) (k+l) := by
  refine ⟨fun i j => (h.meas i j).add (h'.meas i j),fun i j => ?_,fun i j => ?_⟩
  · rw [entry_add]
    exact (h.finite i j).add (h'.finite i j)
  rw [entry_add]
  exact (h.kernel i j).add (h'.kernel i j)

lemma sub (h : MatrixKernel D k) (h' : MatrixKernel E l) : MatrixKernel (D-E) (k-l) := by
  refine ⟨fun i j => (h.meas i j).sub (h'.meas i j),fun i j => ?_,fun i j => ?_⟩
  · rw [entry_sub]
    exact (h.finite i j).sub (h'.finite i j)
  rw [entry_sub]
  exact (h.kernel i j).sub (h'.kernel i j)

lemma sum {ι : Type*} {A : ι → Operator d m} {f : ι → MatrixField d m}
    (s : Finset ι) (h : ∀ i, MatrixKernel (A i) (f i)) :
    MatrixKernel (∑ i ∈ s, A i) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (d := d) (m := m))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

lemma eq_zero (h : MatrixKernel D k) (hk : ∀ i j ξ η, k i j ξ η = 0) : D = 0 := by
  have hz : energy D ≤ 0 := by
    rw [← ENNReal.ofReal_eq_zero, h.energy_lintegral]
    simp [hk]
  have hx := opNorm_le_energy h.finiteEnergy
  rw [Real.sqrt_eq_zero_of_nonpos hz] at hx
  exact norm_le_zero_iff.mp hx

lemma eq (h : MatrixKernel D k) (h' : MatrixKernel E l)
    (he : ∀ i j ξ η, k i j ξ η = l i j ξ η) : D = E := by
  apply sub_eq_zero.mp
  apply (h.sub h').eq_zero
  exact fun i j ξ η => sub_eq_zero.mpr (he i j ξ η)

end MatrixKernel

end StrictPolya.Residual
end
end

/-! ## Realizing the chart on the angular row space -/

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
variable (c : Corner n) (ρ : Ambient d) (t : ℝ)

def lower (ξ : Ambient d) := radialGap (ξ + ρ) - 0.1 * (1+t)*centerTaper ξ

lemma lower_cont : Continuous (lower ρ t) :=
  ((radialGap_continuous d).comp (continuous_id.add continuous_const)).sub
    (continuous_const.mul (centerTaper_continuous d))

def radialBound (ξ : Ambient d) := 3 * levelProfile (radialGap ξ + shiftEnvelope ξ)

lemma radialBound_cont (d : ℕ) : Continuous (radialBound (d := d)) :=
  (continuous_const (y := (3:ℝ))).mul (continuous_levelProfile.comp
    ((radialGap_continuous d).add (shiftEnvelope_continuous d)))

def chart : Chart (I.localSet hd c) where
  r := ⟨fun ξ => lower ρ t ξ, (lower_cont ρ t).comp continuous_subtypeVal⟩
  x := ⟨fun ξ => I.project hd (ξ.val + ρ),
    (I.project_cont hd).comp (continuous_subtypeVal.add (continuous_const (y := ρ)))⟩
  M := ⟨fun ξ => radialBound ξ.val,(radialBound_cont d).comp continuous_subtypeVal⟩
  b := fun i => ⟨fun ξ => factor i ξ, (factor_cont i).comp continuous_subtypeVal⟩
  pos := fun _ => mul_pos (by norm_num) (levelProfile_pos _)
  bounds := fun i ξ => factor_bounds i ξ

lemma window_eq (ξ : Ambient d) (hx : ξ ∈ window d) : radialBound ξ = rowMajorant ξ := by
  change -9.69 ≤ radialGap ξ + shiftEnvelope ξ at hx
  rw [rowMajorant,ite_eq_left hx]
  rfl

lemma chart_M (ξ : I.localSet hd c) : (I.chart hd c ρ t).M ξ = rowMajorant ξ.val := by
  change radialBound ξ.val = rowMajorant ξ.val
  exact window_eq ξ.val ξ.property.1

lemma chart_real (p : Draw) (ξ : I.localSet hd c) (a : Shift d)
    (hp : I.moves hd n ρ a.ρ p) (ht : a.z₀ = t) :
    (I.chart hd c ρ t).gap n (centered p) ξ =
      (lower a.ρ a.z₀ ξ : ℂ) := by
  rw [Chart.gap_apply,polynomial_real,ht]
  apply congrArg Complex.ofReal
  change realGap n (lower ρ t ξ.val) (I.project hd (ξ.val + ρ)) p = _
  unfold lower
  exact I.moved_gap hd ρ a.ρ p hp ξ.val (0.1 * (1+t)*centerTaper ξ.val)

lemma real_regular (p : Draw) :
    (I.chart hd c ρ t).regular n (centered p) := by
  intro ξ
  rw [Chart.gap_apply,polynomial_real]
  exact complexMixture_ne_zero (by norm_num)

def windowSymbol (a : Shift d) (i : Index (4*d)) :=
  maskOn (I.localSet_measurable hd c) * a.weights.rootWeight (system d) i

def localT (a : Shift d) : Operator d (4*d) :=
  diagonalOp (fun i => (I.windowSymbol hd c a i).op)

lemma localT_sa (a : Shift d) : IsSelfAdjoint (I.localT hd c a) :=
  pairedFiniteBlockDiagonal_isSelfAdjoint _ fun _ => RealSymbol.selfAdjoint _

lemma chart_value (p : Draw) (a : Shift d)
    (hp : I.moves hd n ρ a.ρ p) (ht : a.z₀ = t) (i : Index (4*d)) (ξ : Ambient d) :
    Multipliers.extend ((I.chart hd c ρ t).value n (centered p) i) ξ =
      (((I.windowSymbol hd c a i) * (I.windowSymbol hd c a i)) ξ : ℂ) := by
  by_cases hx : ξ ∈ I.localSet hd c
  · rw [extend_mem _ hx,Chart.value,continued_apply _ _ (I.real_regular hd c ρ t p),
      I.chart_real hd c ρ t p _ a hp ht,continuedProfile_real]
    let ξ' : I.localSet hd c := ⟨ξ,hx⟩
    change (((factor i ξ / (I.chart hd c ρ t).M ξ' : ℝ) : ℂ) * _) = _
    rw [chart_M,← Complex.ofReal_mul,RealSymbol.mul_apply,← sq,windowSymbol,
      RealSymbol.mul_apply,maskOn_val,ite_eq_left hx,one_mul]
    change ((factor i ξ / rowMajorant ξ * levelProfile (lower a.ρ a.z₀ ξ) : ℝ) : ℂ) =
      (((system d).output ξ i * Real.sqrt (a.weights.Q ξ / a.weights.Γ ξ))^2 : ℝ)
    rw [mul_pow,Real.sq_sqrt (a.weights.ratio_bounds ξ).1,Shift.weights_Q,
      Shift.weights_majorant]
    change _ = ((((system d).output ξ i)^2 * (rowMultiplier a.ρ a.z₀ ξ / rowMajorant ξ) : ℝ) : ℂ)
    rw [Multipliers.factor,rowMultiplier,lower]
    push_cast
    ring
  rw [extend_out _ hx,RealSymbol.mul_apply,windowSymbol,RealSymbol.mul_apply,maskOn_val,
    ite_eq_right hx,zero_mul,zero_mul,Complex.ofReal_zero]

lemma chart_op (p : Draw) (a : Shift d)
    (hp : I.moves hd n ρ a.ρ p) (ht : a.z₀ = t) :
    (I.chart hd c ρ t).op n (centered p) = I.localT hd c a * I.localT hd c a := by
  rw [Chart.op,localT,diagonal_mul]
  congr 1
  funext i
  rw [← RealSymbol.op_mul]
  exact act_eq (I.chart_value hd c ρ t p a hp ht i)
end Board

end StrictPolya.Residual
end
end

/-! ## Transfer of an assignment to both compact patches -/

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
variable {c c' : Corner n} {ρ ξ ξ' : Ambient d}

lemma coordinate_change {k : LineIndex n} {x y t : ℝ}
    (hx : contains k x) (hy : band k y) :
    |x+t - (y+t)| ≤ 1.5 * mesh n := by
  rw [add_sub_add_right_eq_sub,← sub_sub_sub_cancel_right _ _ (location k)]
  exact (abs_sub _ _).trans (by unfold band at hy; linarith only [contains_close hx,hy])

lemma translated_bound {k : LineIndex n} {x y t : ℝ}
    (hx : contains k x) (hy : band k y) (ha : |x| ≤ 9.95) (ht : |t| ≤ 0.7204) :
    |y+t| ≤ 10.7 := by
  have h' := coordinate_change (t := t) hx hy
  rw [abs_le] at h' ha ht ⊢
  constructor <;> linarith only [h'.1,h'.2,ha.1,ha.2,ht.1,ht.2,mesh_le n]

lemma aligned_of_square (hρ : ∀ j : Fin d, |ρ j| ≤ shiftCap d j)
    (hξ : ξ ∈ headWindow d) (hc : I.square hd c ξ) (t : ℝ) {u : Direction} {a : Bool}
    (ha : ell n < sign a * scalar u (I.project hd (ξ+ρ))) :
    (I.chart hd c ρ t).Aligned n u a := by
  intro ζ
  have hz : I.near hd c ζ := ζ.2.2
  have h' (j : Fin d) : |ρ j| ≤ 0.7204 := (hρ j).trans (shiftCap_le hd _)
  change Margin n a u (I.project hd (ζ.val+ρ))
  refine ⟨translated_bound hc.1 hz.1 (hξ _ (I.i_lt hd)) (h' _),
    translated_bound hc.2 hz.2 (hξ _ (I.j_lt hd)) (h' _),?_⟩
  exact le_trans (sub_le_sub ha.le le_rfl) (scalar_change u a
    (x := I.project hd (ξ+ρ)) (y := I.project hd (ζ.val+ρ))
    (coordinate_change hc.1 hz.1) (coordinate_change hc.2 hz.2))
end Board


namespace Board
variable (I : Board) (hd : 100000000 ≤ d)
variable {c c' : Corner n} {ρ : Ambient d}

/-- An assigned pair of frequency points inside the two cells. -/
def Hit (c c' : Corner n) (ρ : Ambient d) :=
  ∃ ξ ξ' : Ambient d, ξ ∈ headWindow d ∧ ξ' ∈ headWindow d ∧
    I.square hd c ξ ∧ I.square hd c' ξ' ∧
    assigned (ell n) (I.project hd (ξ+ρ)) (I.project hd (ξ'+ρ))

lemma aligned (hρ : ∀ j : Fin d, |ρ j| ≤ shiftCap d j) (h : I.Hit hd c c' ρ)
    (t : ℝ) (a b : Bool) :
    ∃ u, (I.chart hd c ρ t).Aligned n u a ∧ (I.chart hd c' ρ t).Aligned n u b := by
  obtain ⟨ξ,ξ',hξ,hξ',hc,hc',ha⟩ := h
  obtain ⟨u,h₁,h₂⟩ := common_direction (ell_pos n).le ha a b
  exact ⟨u,I.aligned_of_square hd hρ hξ hc t h₁,I.aligned_of_square hd hρ hξ' hc' t h₂⟩

lemma real_comparison {t : ℝ} {u : Direction} {b : Bool} {a : Shift d}
    (h : (I.chart hd c ρ t).Aligned n u b)
    (p : Draw) (hp : I.moves hd n ρ a.ρ p) (ht : a.z₀ = t)
    (ξ : I.localSet hd c) :
    ((I.chart hd c ρ t).up ξ)^2 ≤
      1.08 * (levelProfile (radialGap (ξ.val+a.ρ)) / rowMajorant ξ.val) := by
  let D := I.chart hd c ρ t
  have h₁ := (h ξ).comparison (D.r ξ) p
  have he : realGap n (D.r ξ) (D.x ξ) p = lower a.ρ a.z₀ ξ.val := by
    have hh := I.chart_real hd c ρ t p ξ a hp ht
    rw [Chart.gap_apply,polynomial_real] at hh
    exact Complex.ofReal_injective hh
  rw [he] at h₁
  have h₂ : lower a.ρ a.z₀ ξ.val ≤ radialGap (ξ.val+a.ρ) := by
    have ht' : 0 ≤ 1+a.z₀ := by linarith only [(abs_le.mp a.hz).1]
    exact sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) ht')
      (centerTaper_bounds ξ.val).1)
  rw [Chart.up_sq,chart_M,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h₁.trans
    (mul_le_mul_of_nonneg_left (strictMono_levelProfile.monotone h₂) (by norm_num)))
      (rowMajorant_nonneg _)
end Board

end StrictPolya.Residual
end
end

/-! ## Controlling the two-sided chart weight on a kernel -/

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

def pairCost (k : MatrixField d (4*d)) (a : Shift d) :=
  ∑ i, ∑ j, ∫⁻ p : Ambient d × Ambient d, ENNReal.ofReal
    (‖k i j p.1 p.2‖^2 * (levelProfile (radialGap (p.1+a.ρ)) / rowMajorant p.1) *
      (levelProfile (radialGap (p.2+a.ρ)) / rowMajorant p.2)) ∂pairMeasure d

lemma square_product_le {v x x' y y' : ℝ}
    (hx : x^2 ≤ 1.08*x') (hy : y^2 ≤ 1.08*y') :
    (|x| * v * |y|)^2 ≤ 1.08^2 * (v^2*x'*y') := by
  calc
    _ = x^2 * y^2 * v^2 := by rw [mul_pow,mul_pow,sq_abs,sq_abs]; ring
    _ ≤ 1.08*x' * (1.08*y') * v^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hx hy (sq_nonneg _) ((sq_nonneg _).trans hx))
        (sq_nonneg _)
    _ = _ := by ring

namespace Board

variable (I : Board) (hd : 100000000 ≤ d)
  {c c' : Corner n} {ρ : Ambient d} {t : ℝ}
  {E : Operator d (4*d)} {k : MatrixField d (4*d)}
  {a : Shift d} {p : Draw}

def Located (c c' : Corner n) (k : MatrixField d (4*d)) :=
  ∀ i j ξ η, k i j ξ η ≠ 0 → ξ ∈ I.localSet hd c ∧ η ∈ I.localSet hd c'

lemma chart_cost (he : MatrixKernel E k) (hl : I.Located hd c c' k)
    {u : Direction} {b b' : Bool}
    (h : (I.chart hd c ρ t).Aligned n u b) (h' : (I.chart hd c' ρ t).Aligned n u b')
    (hp : I.moves hd n ρ a.ρ p) (ht : a.z₀ = t) :
    ENNReal.ofReal (energy ((I.chart hd c ρ t).P * E * (I.chart hd c' ρ t).P)) ≤
      ENNReal.ofReal (1.08^2)*pairCost k a := by
  rw [Chart.P, Chart.P,(he.mul _ _).energy_lintegral,pairCost,Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  rintro ⟨ξ,η⟩
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hn : k i j ξ η = 0
  · simp [hn]
  obtain ⟨hx,hy⟩ := hl i j ξ η hn
  rw [← ENNReal.ofReal_mul (sq_nonneg _),
    show fill (I.chart hd c ρ t).up ξ = (I.chart hd c ρ t).up ⟨ξ,hx⟩ from fill_mem _ ⟨ξ,hx⟩,
    show fill (I.chart hd c' ρ t).up η = (I.chart hd c' ρ t).up ⟨η,hy⟩ from fill_mem _ ⟨η,hy⟩]
  exact ENNReal.ofReal_le_ofReal (square_product_le (v := ‖k i j ξ η‖)
    (I.real_comparison hd h p hp ht ⟨ξ,hx⟩) (I.real_comparison hd h' p hp ht ⟨η,hy⟩))


lemma pair_price (he : MatrixKernel E k) (hl : I.Located hd c c' k)
    (hρ : ∀ j, |ρ j| ≤ shiftCap d j)
    (hit : ∀ i j ξ η, k i j ξ η ≠ 0 → I.Hit hd c c' ρ)
    {s : Draw → Shift d} (hp : ∀ p, I.moves hd n ρ (s p).ρ p) (ht : ∀ p, (s p).z₀ = t)
    {R S : Draw → Response (RowSpace d (4*d))} (hr : Fixed R) (hs : Fixed S)
    (hR : ∀ p, (R p).T = I.localT hd c (s p))
    (hS : ∀ p, (S p).T = I.localT hd c' (s p)) :
    ∫⁻ p, ENNReal.ofReal (joint (R p) (S p) E) ≤
      ENNReal.ofReal (pairRate n) * ∫⁻ p, pairCost k (s p) := by
  by_cases hh : I.Hit hd c c' ρ
  · obtain ⟨u,h,h'⟩ := I.aligned hd hρ hh t true true
    apply chart_pair_price he.finiteEnergy hr hs (I.chart hd c ρ t) (I.chart hd c' ρ t)
    · intro p
      rw [hR,I.chart_op hd c ρ t p (s p) (hp p) (ht p)]
    · intro p
      rw [hS,I.chart_op hd c' ρ t p (s p) (hp p) (ht p)]
    · exact I.aligned hd hρ hh t
    exact fun p => I.chart_cost hd he hl h h' (hp p) (ht p)
  have hk (i j : Index (4*d)) (ξ η : Ambient d) : k i j ξ η = 0 :=
    by_contra fun hn => hh (hit _ _ _ _ hn)
  have hz : energy E ≤ 0 := by
    rw [← ENNReal.ofReal_eq_zero, he.energy_lintegral]
    simp [hk]
  have hx := opNorm_le_energy he.finiteEnergy
  rw [Real.sqrt_eq_zero_of_nonpos hz] at hx
  have : E = 0 := norm_le_zero_iff.mp hx
  simp [this,joint, energy, hilbertSchmidtEnergy]

end Board

end StrictPolya.Residual
end
end

/-! ## Almost-everywhere success of the determinant tests -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 150000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Set Box
open StrictPolya.Random (Sample realized law z main₀ u average3)
variable {d m n : ℕ}


lemma nondegenerate {L : Ambient d →ₗ[ℝ] ℝ} (hL : L ≠ 0) (ρ : Ambient d) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d, L (ξ+ρ) ≠ 0 := by
  have h : ∀ᵐ ξ, L ξ ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) (mt LinearMap.ker_eq_top.mp hL)
  have h' := (measurePreserving_add_right volume ρ).quasiMeasurePreserving.ae h
  exact Measure.ae_smul_measure h' (ENNReal.ofReal ((2 * π) ^ d)⁻¹)

lemma det_cont : Continuous (Function.uncurry determinant) := by
  unfold Function.uncurry determinant
  fun_prop

namespace Board
variable (I : Board) (hd : 100000000 ≤ d)

lemma ae_det (ρ : Ambient d) :
    ∀ᵐ p ∂pairMeasure d, determinant (I.project hd (p.1+ρ)) (I.project hd (p.2+ρ)) ≠ 0 := by
  have hx : Continuous (fun p : Ambient d × Ambient d => I.project hd (p.1+ρ)) :=
    (I.project_cont hd).comp (continuous_fst.add continuous_const)
  have hy : Continuous (fun p : Ambient d × Ambient d => I.project hd (p.2+ρ)) :=
    (I.project_cont hd).comp (continuous_snd.add continuous_const)
  apply (Measure.ae_prod_iff_ae_ae
    ((measurableSet_eq_fun ((det_cont.comp (hx.prodMk hy)).measurable)
      (measurable_const (a := 0))).compl)).mpr
  let A : Ambient d →ₗ[ℝ] ℝ := PiLp.projₗ 2 _ (I.i hd)
  let B : Ambient d →ₗ[ℝ] ℝ := PiLp.projₗ 2 _ (I.j hd)
  have ha : A ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (PiLp.single 2 (I.i hd) 1)
    change (PiLp.single 2 (I.i hd) (1:ℝ) : Ambient d) (I.i hd) = 0 at he
    simp at he
  filter_upwards [nondegenerate ha ρ] with ξ hξ
  let L : Ambient d →ₗ[ℝ] ℝ := A (ξ+ρ) • B - B (ξ+ρ) • A
  have hL : L ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (PiLp.single 2 (I.j hd) 1)
    change A (ξ+ρ) * ((PiLp.single 2 (I.j hd) (1:ℝ) : Ambient d) (I.j hd)) -
      B (ξ+ρ) * ((PiLp.single 2 (I.j hd) (1:ℝ) : Ambient d) (I.i hd)) = 0 at he
    apply hξ
    simpa [I.ne hd] using he
  exact nondegenerate hL ρ

lemma projected_limit (ω : Sample d) (ξ : Ambient d) :
    Tendsto (fun n => I.project hd (ξ+rounded hd n ω)) atTop
      (𝓝 (I.project hd (ξ+(realized hd ω).ρ))) :=
  (tendsto_const_nhds.add (rounded_limit hd ω (I.i hd))).prodMk_nhds
    (tendsto_const_nhds.add (rounded_limit hd ω (I.j hd)))

lemma eventually_passes (ω : Sample d) (ξ η : Ambient d)
    (h : determinant (I.project hd (ξ+(realized hd ω).ρ))
      (I.project hd (η+(realized hd ω).ρ)) ≠ 0) :
    ∀ᶠ n in atTop, I.passes hd n ω ξ η := by
  have hx := I.projected_limit hd ω ξ
  have hy := I.projected_limit hd ω η
  have hℓ : Tendsto ell atTop (𝓝 0) := by
    unfold ell
    simpa only [mul_zero] using dyadic_limit.const_mul (0.002272:ℝ)
  have hr : Continuous radius := by unfold radius; fun_prop
  have h₁ := hℓ.mul ((hr.continuousAt.tendsto.comp hx).add (hr.continuousAt.tendsto.comp hy))
  rw [zero_mul] at h₁
  have h₂ := (det_cont.continuousAt.tendsto.comp (hx.prodMk_nhds hy)).abs
  exact h₁.eventually_lt h₂ (abs_pos.mpr h)

lemma ae_award (ω : Sample d) :
    ∀ᵐ p ∂pairMeasure d, long hd (p.1-p.2) → ∃ n : ℕ, ∃ J : Board, J.award hd n ω p.1 p.2 := by
  filter_upwards [ae_all_iff.mpr (fun J : Board => J.ae_det hd (realized hd ω).ρ)] with p hp
  intro h
  obtain ⟨i,hi⟩ := peak_exists hd h
  obtain ⟨n,hn⟩ := (Board.eventually_passes (i,0) hd ω _ _ (hp (i,0))).exists
  exact award_of_passes hi hn

end Board

end StrictPolya.Residual
end
end

/-! ## Disjoint assignment to ordered pairs of localization labels -/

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


def tile {n : ℕ} (I : Board) (c : Corner n) : Label := ⟨n,I,c⟩

def related (a b : Label) := a.1 = b.1 ∧ a.2.1 = b.2.1

def chosen (hd : 100000000 ≤ d) (a b : Label) (ω : Sample d) (p : Ambient d × Ambient d) :=
  related a b ∧ a.2.1.award hd a.1 ω p.1 p.2 ∧
  a.2.1.square hd a.2.2 p.1 ∧ b.2.1.square hd b.2.2 p.2

lemma chosen_tile (I : Board) (c c' : Corner n) :
    chosen hd (tile I c) (tile I c') ω (ξ,η) ↔
    I.award hd n ω ξ η ∧ I.square hd c ξ ∧ I.square hd c' η :=
  ⟨fun h => h.2,fun h => ⟨⟨rfl,rfl⟩,h⟩⟩

lemma tile_stable (I : Board) (c c' : Corner n) {p : Draw} (hp : interiorDraw p) :
    chosen hd (tile I c) (tile I c') (I.renew hd n ω p) = chosen hd (tile I c) (tile I c') ω := by
  funext ⟨x,y⟩
  exact propext (by rw [chosen_tile,chosen_tile,I.award_stable hd n ω p hp])

lemma related_tile (h : related a b) :
    ∃ n, ∃ I : Board, ∃ c c' : Corner n, a = tile I c ∧ b = tile I c' := by
  rcases a with ⟨n,I,c⟩
  rcases b with ⟨m,J,c'⟩
  obtain ⟨hn,hI⟩ := h
  change n = m at hn
  change I = J at hI
  subst m J
  exact ⟨n,I,c,c',rfl,rfl⟩

lemma chosen_unique {a' b' : Label} {p : Ambient d × Ambient d}
    (h : chosen hd a b ω p) (h' : chosen hd a' b' ω p) : a = a' ∧ b = b' := by
  obtain ⟨n,I,c,c',rfl,rfl⟩ := related_tile h.1
  obtain ⟨m,J,r,r',rfl,rfl⟩ := related_tile h'.1
  rcases p with ⟨x,y⟩
  rw [chosen_tile] at h h'
  obtain ⟨rfl,rfl⟩ := Board.award_unique h.1 h'.1
  rw [I.square_unique hd h.2.1 h'.2.1,I.square_unique hd h.2.2 h'.2.2]
  exact ⟨rfl,rfl⟩

lemma chosen_meas (hd : 100000000 ≤ d) (a b : Label) :
    MeasurableSet {z : Sample d × Ambient d × Ambient d | chosen hd a b z.1 z.2} := by
  unfold chosen
  refine msAnd (MeasurableSet.const _) (msAnd (a.2.1.award_meas hd a.1) (msAnd ?_ ?_))
  · exact measurable_snd.fst (a.2.1.square_measurable hd _)
  exact measurable_snd.snd (b.2.1.square_measurable hd _)

lemma chosen_pair_meas (hd : 100000000 ≤ d) (a b : Label) (ω : Sample d) :
    MeasurableSet {p | chosen hd a b ω p} :=
  (measurable_const.prodMk measurable_id) (chosen_meas hd a b)

lemma ae_chosen (hd : 100000000 ≤ d) (ω : Sample d) :
    ∀ᵐ p ∂pairMeasure d, p.1 ∈ headWindow d → p.2 ∈ headWindow d → long hd (p.1-p.2) →
      ∃ a b, chosen hd a b ω p := by
  filter_upwards [Board.ae_award hd ω] with p hp
  intro h₁ h₂ h
  obtain ⟨n,I,hi⟩ := hp h
  obtain ⟨c,hc⟩ := I.square_exists hd n h₁
  obtain ⟨c',hc'⟩ := I.square_exists hd n h₂
  exact ⟨tile I c,tile I c',⟨rfl,rfl⟩,hi,hc,hc'⟩


end StrictPolya.Residual
end
end

/-! ## Head-supported residual inputs and their disjoint pieces -/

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


structure Input (hd : 100000000 ≤ d) (D : Operator d (4*d)) (k : MatrixField d (4*d)) : Prop where
  kernel : MatrixKernel D k
  location : ∀ i j ξ η, k i j ξ η ≠ 0 →
    ξ ∈ headSupport i ∧ η ∈ headSupport j ∧ long hd (ξ-η)

lemma window_mem {i : Index (4*d)} (h : ξ ∈ headSupport i) : ξ ∈ Board.window d :=
  ((taper_pos_iff ξ).mp ((mem_support_iff i ξ).mp h.1).2).le

lemma local_mem {I : Board} {c : Corner n} (hx : ξ ∈ Board.window d)
    (h : I.square hd c ξ) : ξ ∈ I.localSet hd c :=
  ⟨hx,(contains_close h.1).trans (half_le_self (mesh_pos _).le),
    (contains_close h.2).trans (half_le_self (mesh_pos _).le)⟩

def pieceField (hd : 100000000 ≤ d) (k : MatrixField d (4*d))
    (ω : Sample d) (a b : Label) : MatrixField d (4*d) :=
  MatrixKernel.mask k (chosen hd a b ω)

lemma piece_ne {i j : Index (4*d)} (h : pieceField hd k ω a b i j ξ η ≠ 0) :
    chosen hd a b ω (ξ,η) ∧ k i j ξ η ≠ 0 := by
  unfold pieceField MatrixKernel.mask at h
  split at h
  · exact ⟨by assumption,h⟩
  contradiction

namespace Input
variable (h : Input hd D k)

def E (ω : Sample d) (a b : Label) : Operator d (4*d) :=
  h.kernel.piece (chosen_pair_meas hd a b ω)

lemma piece_spec (ω : Sample d) (a b : Label) :
    MatrixKernel (h.E ω a b) (pieceField hd k ω a b) :=
  h.kernel.piece_spec _

lemma piece_finite (ω : Sample d) (a b : Label) : FiniteEnergy (h.E ω a b) :=
  (h.piece_spec ω a b).finiteEnergy

lemma piece_zero (hn : ¬ related a b) : h.E ω a b = 0 := by
  apply (h.piece_spec ω a b).eq_zero
  exact fun _ _ _ _ => by_contra fun he => hn (piece_ne he).1.1

lemma piece_stable (I : Board) (c c' : Corner n) {p : Draw} (hp : interiorDraw p) :
    h.E (I.renew hd n ω p) (tile I c) (tile I c') = h.E ω (tile I c) (tile I c') := by
  apply (h.piece_spec _ _ _).eq (h.piece_spec _ _ _)
  intro i j x y
  unfold pieceField
  rw [tile_stable I c c' hp]

include h in
lemma chosen_ae (ω : Sample d) :
    ∀ᵐ p ∂pairMeasure d, ∀ i j, k i j p.1 p.2 ≠ 0 → ∃ a b, chosen hd a b ω p := by
  filter_upwards [ae_chosen hd ω] with p hp
  intro i j hne
  obtain ⟨h₁,h₂,h₃⟩ := h.location _ _ _ _ hne
  exact hp h₁.2.1 h₂.2.1 h₃

include h in
lemma located (I : Board) (c c' : Corner n) :
    I.Located hd c c' (pieceField hd k ω (tile I c) (tile I c')) := by
  intro i j x y hne
  obtain ⟨hs,hk⟩ := piece_ne hne
  obtain ⟨hx,hy,_⟩ := h.location _ _ _ _ hk
  exact ⟨local_mem (window_mem hx) hs.2.2.1,local_mem (window_mem hy) hs.2.2.2⟩

include h in
lemma hit (I : Board) (c c' : Corner n) (i j : Index (4*d)) (ξ η : Ambient d)
    (hne : pieceField hd k ω (tile I c) (tile I c') i j ξ η ≠ 0) :
    I.Hit hd c c' (I.originShift hd n ω) := by
  obtain ⟨hs,hk⟩ := piece_ne hne
  obtain ⟨hx,hy,_⟩ := h.location _ _ _ _ hk
  refine ⟨ξ,η,hx.2.1,hy.2.1,hs.2.2.1,hs.2.2.2,?_⟩
  rw [I.origin_project,I.origin_project]
  exact hs.2.1.2.1

end Input

end StrictPolya.Residual
end
end
