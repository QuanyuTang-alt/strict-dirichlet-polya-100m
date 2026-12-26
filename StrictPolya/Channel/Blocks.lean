/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Defect.Path
public import StrictPolya.Multipliers.Criterion
public import StrictPolya.Rows.Shift
import Mathlib.Tactic

/-! # Isometric channels and compressed trace identities -/

/-! ## A frequency-dependent unit vector as an isometric channel -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}


structure Channel (d n : ℕ) where
  row : Index n → RealSymbol d
  norm : ∀ ξ : Ambient d, ∑ j, (row j ξ)^2 = 1

namespace Channel
variable (L : Channel d n)

def embed : Frequency d →L[ℂ] RowSpace d n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Index n => Frequency d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => (L.row i).op))

@[simp] theorem embed_apply (x : Frequency d) (i : Index n) :
    L.embed x i = (L.row i).op x := rfl

theorem adjoint_apply (x : RowSpace d n) :
    adjoint L.embed x = ∑ j, (L.row j).op (x j) := by
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right,PiLp.inner_apply,inner_sum]
  simp only [embed_apply,← adjoint_inner_right,RealSymbol.adjoint_op]

theorem complete :
    ∑ i, (L.row i).op * (L.row i).op = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [sum_apply,one_apply_eq_self]
  simp_rw [← RealSymbol.op_mul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (L.row i * L.row i).op x),
    ae_all_iff.mpr fun i => (L.row i * L.row i).coeFn x] with ξ hs hv
  rw [hs]
  simp only [Finset.sum_apply,hv,← Finset.sum_mul,← Complex.ofReal_sum,
    RealSymbol.mul_apply,← sq,L.norm,Complex.ofReal_one,one_mul]

theorem identity : (adjoint L.embed).comp L.embed = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [comp_apply,adjoint_apply,← L.complete,sum_apply]
  rfl

def raise : ScalarOp d →L[ℂ] Operator d n :=
  ((compL ℂ _ _ _) L.embed).comp ((compL ℂ _ _ _).flip (adjoint L.embed))

theorem raise_def (A : ScalarOp d) : L.raise A = L.embed.comp (A.comp (adjoint L.embed)) := rfl

theorem raise_mul (A B : ScalarOp d) :
    L.raise (A*B) = L.raise A * L.raise B := by
  have he (v) : adjoint L.embed (L.embed v) = v :=
    DFunLike.congr_fun L.identity v
  ext x : 1
  simp only [raise_def,mul_apply_eq_comp,comp_apply,he]

theorem raise_adj (A : ScalarOp d) : adjoint (L.raise A) = L.raise (adjoint A) := by
  rw [raise_def,adjoint_comp,adjoint_comp,adjoint_adjoint]
  rfl

theorem entry (A : ScalarOp d) (i j : Index n) :
    pairedFiniteBlockEntry (L.raise A) i j = (L.row i).op * A * (L.row j).op := by
  apply ContinuousLinearMap.ext
  intro x
  rw [pairedFiniteBlockEntry_apply,raise_def,comp_apply,comp_apply,adjoint_apply,embed_apply,
    Fintype.sum_eq_single j]
  · rw [PiLp.single_eq_same]
    rfl
  · intro k hk
    rw [PiLp.single_apply,ite_eq_right hk,map_zero]

end Channel
end StrictPolya
end
end

/-! ## Localized scalar multipliers on a single varying channel -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
variable (L : Channel d n)

theorem symbol_adjoint (g : C(K,ℂ)) : adjoint (act K g) = act K (star g) := by
  change adjoint (boundedMultiplier _ (symbol g)) = boundedMultiplier _ (symbol (star g))
  rw [boundedMultiplier_adjoint]
  congr 1
  apply Lp.ext
  filter_upwards [symbol_ae (star g),Lp.coeFn_star (symbol g),symbol_ae g] with ξ ha hb hc
  rw [ha,hb,Pi.star_apply,hc]
  by_cases h : ξ ∈ K
  · rw [extend_mem _ h,extend_mem _ h,ContinuousMap.star_apply]
  · rw [extend_out _ h,extend_out _ h,star_zero]

def lift (K : Set (Ambient d)) [CompactSpace K] : C(K,ℂ) →L[ℂ] Operator d n :=
  L.raise.comp (act K)

theorem lift_def (f : C(K,ℂ)) : L.lift K f = L.raise (act K f) := rfl

theorem lift_mul (f g : C(K,ℂ)) : L.lift K (f*g) = L.lift K f * L.lift K g := by
  rw [lift_def,act_mul,L.raise_mul]
  rfl

theorem lift_adj (f : C(K,ℂ)) : adjoint (L.lift K f) = L.lift K (star f) := by
  rw [lift_def,L.raise_adj,symbol_adjoint]; rfl

theorem lift_normal (f : C(K,ℂ)) :
    adjoint (L.lift K f) * L.lift K f = L.lift K f * adjoint (L.lift K f) := by
  rw [L.lift_adj,← L.lift_mul,← L.lift_mul,mul_comm]

theorem clipped (f : C(K,ℂ)) : Defect.Clipped (L.lift K 1) (L.lift K f) :=
  ⟨by rw [L.lift_adj,star_one], by rw [← L.lift_mul,one_mul], by rw [← L.lift_mul,mul_one]⟩

def inclusion (hs : MeasurableSet Ω) (n : ℕ) : DomainRows Ω n →ₗᵢ[ℂ] RowSpace d n :=
  (pairedFiniteBlockMap (fun _ : Index n =>
    (domainFourierIsometry hs).toContinuousLinearMap)).toLinearMap.isometryOfInner (by
      intro x y
      rw [PiLp.inner_apply,PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => (domainFourierIsometry hs).inner_map_map (x i) (y i))

variable (hs : MeasurableSet Ω)
local notation "U" => LinearIsometry.toContinuousLinearMap (inclusion hs n)

@[simp] theorem inclusion_apply (x : DomainRows Ω n) (i : Index n) :
    U x i = domainFourierIsometry hs (x i) := rfl

theorem inclusion_eq (n : ℕ) :
    (inclusion hs n).toContinuousLinearMap =
      pairedFiniteBlockMap (fun _ : Index n => (domainFourierIsometry hs).toContinuousLinearMap) := rfl

theorem projection (n : ℕ) :
    (inclusion hs n).toContinuousLinearMap.comp (adjoint (inclusion hs n).toContinuousLinearMap) =
      pairedFiniteBlockDiagonal (fun _ : Index n => domainFourierProjection hs) := by
  rw [inclusion_eq,adjoint_pairedFiniteBlockMap]
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  rfl

def localized (K : Set (Ambient d)) [CompactSpace K] :=
  (L.lift K 1).comp U

theorem sand (f : C(K,ℂ)) :
    Defect.sand (L.localized hs K) (L.lift K f) =
    isometricCompression (inclusion hs n) (L.lift K f) :=
  (L.clipped f).sandwich_eq (inclusion hs n)

end Channel
end StrictPolya
end
end

/-! ## Finite energy of the frequency localization -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
variable (L : Channel d n)

variable (hs : MeasurableSet Ω)
local notation "U" => LinearIsometry.toContinuousLinearMap (inclusion hs n)
local notation "V" => LinearIsometry.toContinuousLinearMap (domainFourierIsometry hs)


theorem act_commute (f : C(K,ℂ)) (b : RealSymbol d) : Commute (act K f) b.op := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [act_ae f (b.op v),b.coeFn (act K f v),b.coeFn v,act_ae f v]
    with ξ h₁ h₂ h₃ h₄
  change (act K f (b.op v)) ξ = b.op (act K f v) ξ
  rw [h₁,h₂,h₃,h₄,mul_left_comm]

theorem one_real (K : Set (Ambient d)) [CompactSpace K] :
    act K 1 = (realSymbol (1 : C(K,ℝ))).op := by
  apply act_eq
  intro ξ
  change extend (1 : C(K,ℂ)) ξ = ↑(extend (1 : C(K,ℝ)) ξ)
  by_cases h : ξ ∈ K
  · rw [extend_mem _ h,extend_mem _ h];simp
  · rw [extend_out _ h,extend_out _ h,Complex.ofReal_zero]

theorem angular_lt (K : Set (Ambient d)) [CompactSpace K] :
    angularFrequencyMeasure d K < ⊤ := by
  rw [angularFrequencyMeasure,_root_.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (compact K).measure_lt_top

theorem compact_int (f : C(K,ℂ)) :
    Integrable (extend f) (angularFrequencyMeasure d) := by
  have h := (integrable_indicator_iff (μ:=angularFrequencyMeasure d)
    (f:=fun _ => ‖f‖) (compact K).measurableSet).mpr
      (integrableOn_const (angular_lt K).ne)
  apply h.mono' (extend_measurable f).aestronglyMeasurable
  filter_upwards with ξ
  by_cases h : ξ ∈ K
  · rw [indicator_of_mem h]; exact extend_norm _ _
  · simp [h,extend_out _ h]

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem scalar_finite (K : Set (Ambient d)) [CompactSpace K] :
    FiniteEnergy ((act K 1).comp V) := by
  let b := realSymbol (1 : C(K,ℝ))
  have hb (ξ : Ambient d) : b ξ = if ξ ∈ K then 1 else 0 := by
    change extend (1 : C(K,ℝ)) ξ = _
    by_cases h : ξ ∈ K <;> simp [Multipliers.extend,h]
  have hi : Integrable b.val (angularFrequencyMeasure d) := by
    have he : b.val = K.indicator fun _ => (1:ℝ) := by
      funext ξ
      rw [hb];rfl
    rw [he,integrable_indicator_iff (compact K).measurableSet]
    exact integrableOn_const (angular_lt K).ne
  have hr : b.root = b := by
    ext ξ
    rw [RealSymbol.root_apply,hb]
    split <;> simp
  have he := factor_energy hs b (fun ξ => by rw [hb];split <;> norm_num) hi
  rw [Rows.factor,hr] at he
  rw [one_real]
  exact he

theorem finite (K : Set (Ambient d)) [CompactSpace K] :
    FiniteEnergy (L.localized hs K) := by
  let T := (act K 1).comp ((adjoint L.embed).comp U)
  have he : T = ∑ i, (L.row i).op.comp (((act K 1).comp V).comp
      (PiLp.proj 2 (fun _ : Index n => ComplexDomainL2 Ω) i)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [T,comp_apply,adjoint_apply,map_sum,sum_apply,PiLp.proj_apply,inclusion_apply]
    exact Finset.sum_congr rfl fun i _ =>
      DFunLike.congr_fun (act_commute 1 (L.row i)).eq (domainFourierIsometry hs (v i))
  change FiniteEnergy (L.embed.comp T)
  rw [he]
  apply FiniteEnergy.comp_left
  exact FiniteEnergy.sum _ fun i => ((scalar_finite hs K).comp_right _).comp_left _

theorem lift_finite (f : C(K,ℂ)) : FiniteEnergy ((L.lift K f).comp U) := by
  have he : (L.lift K f).comp (L.localized hs K) = (L.lift K f).comp U := by
    rw [localized,← comp_assoc,← mul_def,← L.lift_mul,mul_one]
  rw [← he]
  exact (L.finite hs K).comp_left _

theorem lift_localized (f : C(K,ℂ)) : Defect.Localized (inclusion hs n) (L.lift K f) :=
  ⟨L.lift_normal f,L.lift_finite hs f,by rw [L.lift_adj]; exact L.lift_finite hs _⟩

end Channel
end StrictPolya
end
end

/-! ## Partial trace over the finite row label -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} [CompactSpace K] {Ω : Set (Ambient d)}

namespace Channel
variable (L : Channel d n)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι]

theorem sum_trace (f : ι → H →L[ℂ] H) (h : ∀ i, Nuclear (f i)) :
    tr (∑ i, f i) = ∑ i, tr (f i) := by
  rw [tr_eq (nuclear_sum f h) (referenceBasis H)]
  simp only [sum_apply,inner_sum]
  exact (hasSum_sum (s:=Finset.univ) fun i _ => hasSum_tr (h i) (referenceBasis H)).tsum_eq

abbrev Blocks (H : Type) [NormedAddCommGroup H] (n : ℕ) :=
  PiLp 2 (fun _ : Index n => H)

def inj (i : Index n) : H →L[ℂ] Blocks H n :=
  pairedFiniteBlockInclusion (blocks:=fun _ : Index n => H) i

def pr (i : Index n) : Blocks H n →L[ℂ] H := PiLp.proj 2 _ i

omit [CompleteSpace H] in
theorem resolution (n : ℕ) :
    (∑ i : Index n, (inj i).comp (pr i)) = (1 : Blocks H n →L[ℂ] Blocks H n) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp [inj,pr,-Fintype.sum_option]

theorem trace_diagonal {A : Blocks H n →L[ℂ] Blocks H n} (h : Nuclear A) :
    tr A = ∑ i, tr (pairedFiniteBlockEntry A i i) := by
  calc
    tr A = traceFun h 1 := by rw [traceFun_apply,one_mul]
    _ = _ := by
      rw [← resolution n,map_sum]
      exact Finset.sum_congr rfl fun i _ => tr_comp_comm (h.comp_left (pr i)) (inj i)

theorem entry_nuclear {A : Blocks H n →L[ℂ] Blocks H n} (h : Nuclear A) (i j : Index n) :
    Nuclear (pairedFiniteBlockEntry A i j) :=
  (h.comp_left (pr i)).comp_right (inj j)

theorem partial_trace {A : Blocks H n →L[ℂ] Blocks H n} (h : Nuclear A) :
    tr A = tr (∑ i, pairedFiniteBlockEntry A i i) := by
  rw [sum_trace _ (fun i => entry_nuclear h i i),trace_diagonal h]

end Channel
end StrictPolya
end
end
