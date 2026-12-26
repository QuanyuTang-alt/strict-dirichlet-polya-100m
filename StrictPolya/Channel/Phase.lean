/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Resolvent.Trace
public import StrictPolya.Channel.Blocks
public import StrictPolya.Defect.Path
public import StrictPolya.Geometry.EllipseWeight
public import StrictPolya.Geometry.ResolventComparison
public import StrictPolya.Multipliers.Cost
public import StrictPolya.Random.Continuity
import Mathlib.Tactic

/-! # Rank-one symbols and contour phases -/

/-! ## Trace formula for a scalar symbol times a varying rank-one projection -/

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

theorem inclusion_single [inst : DecidableEq (Index n)] (i : Index n) (x : ComplexDomainL2 Ω) :
    U (PiLp.single 2 i x) = PiLp.single 2 i (V x) := by
  apply PiLp.ext
  intro j
  change V ((PiLp.single 2 i x : DomainRows Ω n) j) = _
  by_cases h : j = i
  · subst j;rw [PiLp.single_eq_same,PiLp.single_eq_same]
  · rw [PiLp.single_apply,ite_eq_right h,map_zero,PiLp.single_apply,ite_eq_right h]

theorem entry_compress (A : Operator d n) (i j : Index n) :
    pairedFiniteBlockEntry (isometricCompression (inclusion hs n) A) i j =
      (adjoint V).comp ((pairedFiniteBlockEntry A i j).comp V) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [pairedFiniteBlockEntry_apply,isometricCompression,comp_apply,comp_apply,
    inclusion_eq hs n,adjoint_pairedFiniteBlockMap,pairedFiniteBlockMap_apply,
    comp_apply,comp_apply,pairedFiniteBlockEntry_apply]
  apply congrArg (adjoint V)
  exact congrArg (fun z : RowSpace d n => A z i) (inclusion_single (inst:=fun a b => Classical.propDecidable (a = b)) hs j x)

theorem sum_entry (f : C(K,ℂ)) :
    (∑ i, pairedFiniteBlockEntry (L.lift K f) i i) = act K f := by
  simp_rw [lift_def,entry,← (act_commute f _).eq, mul_assoc]
  rw [← Finset.mul_sum,L.complete,mul_one]

theorem compression_sum (f : C(K,ℂ)) :
    (∑ i, pairedFiniteBlockEntry (isometricCompression (inclusion hs n) (L.lift K f)) i i) =
      domainMultiplierCompression hs (symbol f) := by
  change _ = (adjoint V).comp ((act K f).comp V)
  rw [← L.sum_entry f]
  apply ContinuousLinearMap.ext
  intro x
  simp only [sum_apply, entry_compress, comp_apply,map_sum]

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem nuclear (f : C(K,ℂ)) :
    Nuclear (isometricCompression (inclusion hs n) (L.lift K f)) := by
  rw [← sand]
  exact Defect.sand_nuclear (L.finite hs K) _

theorem trace (f : C(K,ℂ)) :
    tr (isometricCompression (inclusion hs n) (L.lift K f)) =
      (realVolume Ω:ℂ) * ∫ ξ, Multipliers.extend f ξ ∂angularFrequencyMeasure d := by
  have h := L.nuclear hs f
  rw [partial_trace h,tr_eq (nuclear_sum _ (fun i => entry_nuclear h i i))
    (referenceBasis (ComplexDomainL2 Ω)),L.compression_sum]
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have := hilbertBasis_countable_of_separable (referenceBasis (ComplexDomainL2 Ω))
  exact (measurable_complex_compression_trace hs _ (compact_int f) (symbol f) (symbol_ae f) _).2

end Channel
end StrictPolya
end
end

/-! ## Resolvent distance from the numerical range in a lower sector -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 180000

open Real

namespace Sector
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

variable {A : H →L[ℂ] H} {z : ℂ} {ρ Δ : ℝ}


def Contains (ρ : ℝ) (w : ℂ) := ‖w‖ * ρ ≤ -w.im

def Range (ρ : ℝ) (A : H →L[ℂ] H) := ∀ x, Contains ρ ⟪x,A x⟫_ℂ

theorem Contains.nonpos {w : ℂ} (h : Contains ρ w) (hp : 0 ≤ ρ) : w.im ≤ 0 :=
  neg_nonneg.mp ((mul_nonneg (norm_nonneg _) hp).trans h)

theorem Contains.distance {w : ℂ} (h : Contains ρ w) (hp : ρ ∈ Icc 0 1)
    (hz : 0 ≤ z.re) (hi : 0 ≤ z.im) : z.re * ρ ≤ ‖z-w‖ := by
  obtain ⟨hl,hr⟩ := hp
  have he := sin_arcsin (by linarith : -1 ≤ ρ) hr
  have hb := cone_distance (ψ:=arcsin ρ) (w:=w) (by rw [he];exact h)
    (by rw [he];exact hl) (by rw [cos_arcsin];positivity) hz hi
  rw [he] at hb
  exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans hb) (norm_nonneg _)

theorem Range.compress (U : G →ₗᵢ[ℂ] H) (h : Range ρ A) :
    Range ρ (isometricCompression U A) := by
  intro x
  rw [isometricCompression,comp_apply,comp_apply,adjoint_inner_right]
  exact h _

theorem Range.mem (h : Range ρ A) (hr : 0 ≤ ρ) (hc : IsCompactOperator A) (hi : 0 < z.im) :
    z ∈ resolventSet ℂ A := by
  have hz : z ≠ 0 := by intro he;rw [he] at hi; exact lt_irrefl _ hi
  rcases hc.hasEigenvalue_or_mem_resolventSet hz with he | h'
  · obtain ⟨x,hx⟩ := he.exists_hasEigenvector
    have hl := (h x).nonpos hr
    rw [show A x = z • x from hx.apply_eq_smul,inner_smul_right,inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,mul_zero,zero_add] at hl
    exact (not_le.mpr (mul_pos hi (pow_pos (norm_pos_iff.mpr hx.2) 2)) hl).elim
  exact h'

omit [CompleteSpace H] in
theorem Range.resolvent (h : Range ρ A) (hr : ρ ∈ Icc 0 1)
    (hz : 0 ≤ z.re) (hi : 0 ≤ z.im) (hm : z ∈ resolventSet ℂ A)
    (hd : 0 < Δ) (hle : Δ ≤ z.re * ρ) : ‖_root_.resolvent A z‖ ≤ Δ⁻¹ := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  let v := _root_.resolvent A z x
  change ‖v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv,norm_zero]; positivity
  have hn := norm_pos_iff.mpr hv
  have he : z • v - A v = x :=
    DFunLike.congr_fun (operator_resolvent_right_inverse A hm) x
  have he' : z * ↑(‖v‖^2) - ⟪v,A v⟫_ℂ = ⟪v,x⟫_ℂ := by
    conv_rhs => rw [← he,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow]
  have hl := (h v).distance (z:=z * ↑(‖v‖^2)) hr
    (by simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero];positivity)
    (by simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add];positivity)
  rw [he',Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero] at hl
  have hq := hl.trans (norm_inner_le_norm v x)
  rw [le_inv_mul_iff₀ hd]
  apply le_of_mul_le_mul_left _ hn
  apply le_trans _ hq
  linarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)]

end Sector
end StrictPolya
end
end

/-! ## Passage from scalar sectors to numerical ranges -/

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

open Sector
variable {ρ : ℝ} {f : C(K,ℂ)} {z : ℂ}

theorem contains_mul {w : ℂ} (hw : Contains ρ w) (v : ℂ) :
    Contains ρ ⟪v,w*v⟫_ℂ := by
  rw [RCLike.inner_apply,mul_assoc,Complex.mul_conj',← Complex.ofReal_pow]
  unfold Contains at *
  rw [norm_mul,Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),mul_right_comm,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,← neg_mul]
  exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

theorem act_range (hρ : 0 ≤ ρ) (h : ∀ ξ, Contains ρ (f ξ)) : Range ρ (act K f) := by
  intro x
  let F := fun ξ => ⟪x ξ,act K f x ξ⟫_ℂ
  have hi : Integrable F (angularFrequencyMeasure d) := L2.integrable_inner _ _
  have he := Complex.imCLM.integral_comp_comm hi
  simp only [Complex.imCLM_apply] at he
  unfold Contains
  rw [L2.inner_def]
  change ‖∫ ξ, F ξ ∂angularFrequencyMeasure d‖ * ρ ≤ - _
  rw [← he,← integral_neg]
  apply (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) hρ).trans
  rw [← integral_mul_const]
  apply integral_mono_ae (hi.norm.mul_const _) hi.im.neg
  filter_upwards [act_ae f x] with ξ hx
  have hw : Contains ρ (Multipliers.extend f ξ) := by
    by_cases hk : ξ ∈ K
    · rw [extend_mem _ hk]; exact h _
    · rw [extend_out _ hk];simp [Contains]
  dsimp only [F,Pi.neg_apply]
  rw [hx]
  exact contains_mul hw (x ξ)

theorem lift_range (hρ : 0 ≤ ρ) (h : ∀ ξ, Contains ρ (f ξ)) : Range ρ (L.lift K f) := by
  intro x
  rw [lift_def,raise_def,comp_apply,comp_apply,← adjoint_inner_left]
  exact act_range hρ h _

theorem compressed_mem [IsFiniteMeasure (volume.restrict Ω)] (hi : 0 < z.im)
    (h : ∀ ξ, (f ξ).im ≤ 0) :
    z ∈ resolventSet ℂ (isometricCompression (inclusion hs n) (L.lift K f)) :=
  ((L.lift_range le_rfl (f:=f) (fun ξ => by simpa [Contains] using h ξ)).compress
    (inclusion hs n)).mem le_rfl (L.nuclear hs f).compact hi

end Channel
end StrictPolya
end
end

/-! ## Resolvents on the active and inactive frequency fibers -/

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

variable {f g : C(K,ℂ)} {z : ℂ}

theorem commute (f g : C(K,ℂ)) : Commute (L.lift K f) (L.lift K g) := by
  show _ * _ = _ * _
  rw [← L.lift_mul,← L.lift_mul,mul_comm]

theorem inverse_pair (hz : z ≠ 0) (h : ∀ ξ, (z-f ξ)*g ξ = z⁻¹*f ξ) :
    z ∈ resolventSet ℂ (L.lift K f) ∧
    resolvent (L.lift K f) z = z⁻¹ • 1 + L.lift K g := by
  let M := L.lift K f
  let N := L.lift K g
  have he : z • g - f*g = z⁻¹ • f := by
    ext ξ
    simpa only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,
      _root_.mul_apply,sub_mul] using h ξ
  have hd : z • N - M*N = z⁻¹ • M := by
    simpa only [map_sub,map_smul,L.lift_mul] using congrArg (L.lift K) he
  have hm : (z • 1 - M) * (z⁻¹ • 1 + N) = 1 := by
    rw [sub_mul,smul_mul_assoc,one_mul,smul_add,smul_inv_smul₀ hz,mul_add,mul_smul_comm,
      mul_one,← hd]
    abel
  have hc : Commute (z • 1 - M) (z⁻¹ • 1 + N) :=
    ((Commute.one_left _).smul_left z).sub_left
      (((Commute.one_right M).smul_right z⁻¹).add_right (L.commute f g))
  let u : (Operator d n)ˣ := ⟨z • 1 - M,z⁻¹ • 1 + N,hm,hc.eq.symm.trans hm⟩
  exact ⟨u.isUnit,Ring.inverse_unit u⟩

omit [CompactSpace K] in
theorem ne (hi : 0 < z.im) (h : ∀ ξ, (f ξ).im ≤ 0) (ξ : K) : z-f ξ ≠ 0 := by
  intro he
  rw [sub_eq_zero.mp he] at hi
  exact (h ξ).not_gt hi

theorem lift_mem (hi : 0 < z.im) (h : ∀ ξ, (f ξ).im ≤ 0) :
    z ∈ resolventSet ℂ (L.lift K f) := by
  have hz : z ≠ 0 := by intro he;rw [he] at hi;exact lt_irrefl _ hi
  let g : C(K,ℂ) := ⟨fun ξ => f ξ / (z*(z-f ξ)),f.continuous.div (by fun_prop)
    (fun ξ => mul_ne_zero hz (ne hi h ξ))⟩
  refine (L.inverse_pair (f:=f) (g:=g) hz ?_).1
  intro ξ
  change _ * (f ξ / _) = _
  have hs := ne hi h ξ
  field_simp

theorem scaled_eq (hi : 0 < z.im) (h : ∀ ξ, (f ξ).im ≤ 0)
    {Δ : ℝ} (hg : ∀ ξ, g ξ = ↑(Δ^2)*f ξ / (z*(z-f ξ))) :
    Defect.scaled z Δ (resolvent (L.lift K f) z) = L.lift K g := by
  have hz : z ≠ 0 := by intro he;rw [he] at hi;exact lt_irrefl _ hi
  let w : C(K,ℂ) := ⟨fun ξ => f ξ / (z*(z-f ξ)),f.continuous.div (by fun_prop)
    (fun ξ => mul_ne_zero hz (ne hi h ξ))⟩
  have he (ξ : K) : (z-f ξ)*w ξ = z⁻¹*f ξ := by
    change _ * (f ξ / _) = _
    have hs := ne hi h ξ
    field_simp
  rw [Defect.scaled,(L.inverse_pair hz he).2,add_sub_cancel_left,← map_smul]
  congr 1
  ext ξ
  rw [_root_.smul_apply,smul_eq_mul,hg,mul_div_assoc]
  rfl

theorem resolvent_mul (hm : z ∈ resolventSet ℂ (L.lift K f)) {b : C(K,ℂ)}
    (hg : ∀ ξ, (z-f ξ)*g ξ = b ξ) :
    resolvent (L.lift K f) z * L.lift K b = L.lift K g := by
  have he : b = z • g - f*g := by
    ext ξ
    simpa only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,
      _root_.mul_apply,sub_mul] using (hg ξ).symm
  rw [he,map_sub,map_smul,L.lift_mul,← one_mul (L.lift K g),← smul_mul_assoc,
    one_mul,← sub_mul,← mul_assoc, operator_resolvent_left_inverse _ hm,one_mul]

end Channel
end StrictPolya
end
end

/-! ## The deformed relative trace at a separated frequency multiplier -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000

open Rows Multipliers
variable {d n : ℕ} {K : Set (Ambient d)} {Ω : Set (Ambient d)}

namespace Channel
variable (L : Channel d n)

variable (hs : MeasurableSet Ω)
local notation "U" => LinearIsometry.toContinuousLinearMap (inclusion hs n)
local notation "V" => LinearIsometry.toContinuousLinearMap (domainFourierIsometry hs)

open Sector
variable {f : C(K,ℂ)} {z : ℂ} {Δ : ℝ}

structure Separated (Δ : ℝ) (f : C(K,ℂ)) : Prop where
  pos : 0 < Δ
  small : Δ ≤ 0.9988
  angle : ∀ ξ, Contains (Δ/0.9988) (f ξ)

theorem Separated.ratio (h : Separated Δ f) : Δ/0.9988 ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg h.pos.le (by norm_num),(div_le_iff₀ (by norm_num : (0:ℝ) < 0.9988)).mpr
    (by rw [one_mul];exact h.small)⟩

theorem Separated.neg (h : Separated Δ f) (ξ : K) : (f ξ).im ≤ 0 :=
  (h.angle _).nonpos h.ratio.1

theorem Separated.factor (h : Separated Δ f) (hz : 0.9988 ≤ z.re) :
    Δ ≤ z.re * (Δ/0.9988) := by
  calc
    Δ = 0.9988 * (Δ/0.9988) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hz h.ratio.1

theorem Separated.dist (h : Separated Δ f) (hz : 0.9988 ≤ z.re) (hi : 0 ≤ z.im)
    (ξ : Ambient d) : Δ ≤ ‖z-Multipliers.extend f ξ‖ := by
  by_cases hx : ξ ∈ K
  · rw [extend_mem _ hx]
    exact (h.factor hz).trans ((h.angle _).distance h.ratio (by linarith) hi)
  rw [extend_out _ hx,sub_zero]
  exact h.small.trans (hz.trans (Complex.re_le_norm z))

def transform (z : ℂ) (Δ : ℝ) (w : ℂ) := ↑(Δ^2)*w / (z*(z-w))

def Separated.second (h : Separated Δ f) (hi : 0 < z.im) : C(K,ℂ) where
  toFun ξ := transform z Δ (f ξ)
  continuous_toFun := by
    have hz : z ≠ 0 := by intro he;rw [he] at hi;exact lt_irrefl _ hi
    exact (continuous_const.mul f.continuous).div (by fun_prop) fun ξ =>
      mul_ne_zero hz (ne hi h.neg ξ)

theorem Separated.second_apply (h : Separated Δ f) (hi : 0 < z.im) (ξ : Ambient d) :
    Multipliers.extend (h.second hi) ξ = transform z Δ (Multipliers.extend f ξ) := by
  by_cases hx : ξ ∈ K
  · rw [extend_mem _ hx,extend_mem _ hx];rfl
  · rw [extend_out _ hx,extend_out _ hx];simp [transform]

variable [CompactSpace K] [IsFiniteMeasure (volume.restrict Ω)]

def magnitude (f : C(K,ℂ)) :=
  Defect.hs (Defect.comm (inclusion hs n) (L.lift K f))

theorem bound (h : Separated Δ f) (hz : 0.9988 ≤ z.re) (hi : 0 < z.im) :
    ‖Defect.curvature (L.localized hs K) (L.lift K f) z‖ ≤
      3 / (2*Δ^4) * L.magnitude hs f * L.magnitude hs (h.second hi) := by
  have h₁ := L.lift_mem hi h.neg
  have h₂ := L.compressed_mem hs hi h.neg
  have hn : z ≠ 0 := by intro he;rw [he] at hi;exact lt_irrefl _ hi
  have hr := L.lift_range h.ratio.1 h.angle
  have he := L.scaled_eq (g:=h.second hi) (Δ:=Δ) hi h.neg (fun _ => rfl)
  rw [localized,Defect.curvature_eq (L.finite hs K) (L.clipped f) hn h₁ h₂,norm_neg]
  unfold magnitude
  rw [← he]
  have hz' : 0 ≤ z.re := by linarith
  exact Defect.commutator_bound h.pos h₁ h₂ (L.lift_localized hs f)
    (by rw [he];exact L.lift_localized hs _) (hr.resolvent h.ratio hz' hi.le h₁ h.pos (h.factor hz))
    ((hr.compress (inclusion hs n)).resolvent h.ratio hz' hi.le h₂ h.pos (h.factor hz))

end Channel
end StrictPolya
end
end

/-! ## Incoming and outgoing scalar profiles on the same compact support -/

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
open Average StrictPolya.Random
variable {i : Index (4*d)} {k : Fin (4*d)} (p : Line i) (out : Bool)


def mask (i : Index (4*d)) (out : Bool) (ξ : Ambient d) :=
  if out then Multipliers.factor i ξ else
  i.elim 0 (fun k => Multipliers.factor i ξ * (masks d).g k ξ)

theorem mask_out (i : Index (4*d)) (ξ : Ambient d) :
    mask i true ξ = (system d).output ξ i ^ 2 * taper ξ := rfl

theorem mask_in (k : Fin (4*d)) (ξ : Ambient d) :
    mask (some k) false ξ = (system d).input ξ (some k) ^ 2 * taper ξ := by
  change (system d).output ξ (some k) ^ 2 * taper ξ * (masks d).g k ξ = _
  unfold system
  rw [Masks.output_sq,Masks.input_sq,Masks.remaining_succ]; ring

theorem mask_eq (k : Fin (4*d)) (out : Bool) (ξ : Ambient d) :
    mask (some k) out ξ = Early.angular k out ξ * taper ξ := by
  cases out
  · exact mask_in _ _
  · exact mask_out _ _

theorem mask_cont (i : Index (4*d)) (out : Bool) : Continuous (mask i out) := by
  cases out with
  | true => exact factor_cont _
  | false => cases i with
    | none => exact continuous_const
    | some k => exact (factor_cont _).mul ((maskG_continuous _ _).comp (signed_cont k))

theorem mask_bounds (i : Index (4*d)) (out : Bool) (ξ : Ambient d) :
    mask i out ξ ∈ Icc (0:ℝ) (Multipliers.factor i ξ) := by
  have hf := (factor_bounds i ξ).1
  cases out with
  | true => exact ⟨hf,le_rfl⟩
  | false => cases i with
    | none => exact ⟨le_rfl,hf⟩
    | some k => exact ⟨mul_nonneg hf ((masks d).g_bounds k ξ).1,
        mul_le_of_le_one_right hf ((masks d).g_bounds k ξ).2⟩

theorem mask_zero (out : Bool) {hd : 100000000 ≤ d} {ξ : Ambient d} (h : ξ ∉ carrier hd i) :
    mask i out ξ = 0 :=
  le_antisymm ((mask_bounds i out ξ).2.trans_eq (factor_out (mt (in_carrier hd) h)))
    (mask_bounds i out ξ).1

def arg (w : ℂ) (ξ : Ambient d) : ℂ :=
  ↑(p.constantPart ξ) - w * ↑(p.slope ξ) - w^2 * ↑(Line.curvature i)

def scalar (w : ℂ) (ξ : Ambient d) :=
  ↑(mask i out ξ) * continuedProfile (arg p w ξ)

theorem arg_re (w : ℂ) (ξ : Ambient d) :
    (arg p w ξ).re = p.lowered w.re ξ + Line.curvature i * w.im ^ 2 := by
  rw [arg,Line.lowered_poly,sq w]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem arg_im (w : ℂ) (ξ : Ambient d) :
    -(arg p w ξ).im = w.im * (p.slope ξ + 2 * Line.curvature i * w.re) := by
  rw [arg,sq w]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem scalar_early (p : Line (some k)) (out : Bool) (θ : ℝ) :
    scalar p out (deformedArc (1/4) θ) = Early.scalar p out θ := by
  funext ξ
  by_cases hx : ξ ∈ carrier p.hd (some k)
  · rw [scalar,Early.scalar,mask_eq,Early.argument_eq p θ ⟨ξ,hx⟩];rfl
  rw [scalar,Early.scalar,← mask_eq,mask_zero out hx,Complex.ofReal_zero,zero_mul,zero_mul]

def data : Profile (carrier p.hd i) where
  gap := p.polynomial
  analytic := p.polynomial_analytic
  amplitude := complexify _ ⟨fun ξ => mask i out ξ, (mask_cont i out).comp continuous_subtypeVal⟩

theorem extend_data {w : ℂ} (hw : p.profile.regular w) (ξ : Ambient d) :
    Multipliers.extend ((data p out).value w) ξ = scalar p out w ξ := by
  by_cases h : ξ ∈ carrier p.hd i
  · rw [extend_mem _ h, (data p out).value_apply (show (data p out).regular w from hw)]
    rfl
  rw [extend_out _ h, scalar,mask_zero out h,Complex.ofReal_zero,zero_mul]

end Channel
end StrictPolya
end
end

/-! ## Choice of the contours for the separated rows -/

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
open Average StrictPolya.Random
variable {i : Index (4*d)} {k : Fin (4*d)} (p : Line i) (out : Bool)

open Real


def early (i : Index (4*d)) : Prop := match i with
  | none => False
  | some k => firstList k = true ∧ (axis k).val < earlyLength d

def height (i : Index (4*d)) : ℝ :=
  if early i then 1/4 else i.elim 1 (fun k => if firstList k then 1 else ellipseRatio d)

def separation (i : Index (4*d)) (θ : ℝ) : ℝ :=
  if early i then i.elim 0 (fun k => Early.gap k θ) else lateCoefficient d * sin θ

theorem height_early (h : early i) : height i = 1/4 := ite_eq_left h

theorem height_none : height (d:=d) none = 1 := by
  simp [height,early]

theorem height_late (h : ¬early (some k)) (hk : firstList k = true) :
    height (some k) = 1 := by
  simp [height,h,hk]

theorem height_second (hk : firstList k ≠ true) :
    height (some k) = ellipseRatio d := by
  simp [height,early,hk]

theorem separation_early (h : early (some k)) (θ : ℝ) :
    separation (some k) θ = Early.gap k θ := ite_eq_left h

theorem separation_late (h : ¬ early i) (θ : ℝ) :
    separation i θ = lateCoefficient d * sin θ := ite_eq_right h

theorem outer (h : ¬early i) :
    p.profile.Outer (gamma p.hd i) (height i) (lateCoefficient d) := by
  cases i with
  | none => rw [height_none]; exact p.central
  | some k =>
    by_cases hk : firstList k = true
    · rw [height_late h hk]
      exact p.first_late hk ((earlyLength_bounds p.hd).1.le.trans (le_of_not_gt
        (fun hj => h ⟨hk,hj⟩)))
    rw [height_second hk]
    exact p.second

theorem height_bounds (hd : 100000000 ≤ d) (i : Index (4*d)) : height i ∈ Icc (0:ℝ) 1 := by
  unfold height
  split
  · norm_num
  · cases i with
    | none => exact right_mem_Icc.mpr zero_le_one
    | some k =>
      change (if firstList k then (1:ℝ) else ellipseRatio d) ∈ _
      split
      · exact right_mem_Icc.mpr zero_le_one
      · exact Ioc_subset_Icc_self (ellipseRatio_mem hd)

theorem separation_bounds (hd : 100000000 ≤ d) (i : Index (4*d)) {θ : ℝ}
    (hθ : θ ∈ Ioo (0:ℝ) π) : separation i θ ∈ Ioc (0:ℝ) 0.2 := by
  by_cases h : early i
  · cases i with
    | none => exact False.elim h
    | some k =>
      rw [separation_early h]
      exact ⟨Early.gap_pos hd k hθ,(Early.gap_lt hd k (Ioo_subset_Icc_self hθ)).le.trans (by norm_num)⟩
  rw [separation_late h]
  refine ⟨mul_pos (lateCoefficient_pos hd) (sin_pos_of_mem_Ioo hθ),
    (mul_le_of_le_one_right (lateCoefficient_pos hd).le (sin_le_one _)).trans ?_⟩
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  exact (div_le_self (by norm_num : (0:ℝ) ≤ 0.1) (one_le_pow₀ hd')).trans (by norm_num)

end Channel
end StrictPolya
end
end

/-! ## Sector clearance on each ellipse and analyticity in its interior -/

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
open Average StrictPolya.Random
variable {i : Index (4*d)} {k : Fin (4*d)} (p : Line i) (out : Bool)

open Real


theorem ellipse_disk {a : ℝ} {w : ℂ} (hw : w ∈ (ellipse a).region) :
    ∃ Y, w.im = a*Y ∧ 0 ≤ Y ∧ w.re^2 + Y^2 ≤ 1 := by
  obtain ⟨s,hs,t,ht,rfl⟩ := hw
  change t ∈ Icc (0:ℝ) π at ht
  rw [ellipse_lift]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add]
  have hp := sin_nonneg_of_mem_Icc (show π-t ∈ Icc (0:ℝ) π from
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
  refine ⟨s*sin (π-t),rfl,mul_nonneg hs.1 hp,?_⟩
  linarith only [sin_sq_add_cos_sq (π-t),pow_le_pow_left₀ (mul_nonneg hs.1 hp)
    (mul_le_of_le_one_left hp hs.2) 2]

theorem phase {w : ℂ} (hw : w ∈ (ellipse (height i)).region) (ξ : carrier p.hd i) :
    -(p.polynomial w ξ).im ∈ Icc (0:ℝ) 0.903 := by
  by_cases h : early i
  · cases i with
    | none => exact False.elim h
    | some k =>
      rw [height_early h] at hw
      obtain ⟨Y,he,hp,hd⟩ := ellipse_disk hw
      have ha := Early.ellipse_phase p.hd (carrier_first h.1 ξ.2) p.residual_le hp hd
      rw [p.polynomial_axis,he,← mul_assoc]
      exact ha
  obtain ⟨hx,q,hq,he⟩ := ellipse_region hw
  have hh := ((outer p h).gap w.re hx q hq ξ).1
  rw [show (⟨w.re,height i*q⟩ : ℂ) = w by rw [← he]] at hh
  exact ⟨hh.1,hh.2.trans (by norm_num)⟩

theorem regular {w : ℂ} (hw : w ∈ (ellipse (height i)).region) : p.profile.regular w :=
  fun ξ => ellipse_mixture_ne (phase p hw ξ)

theorem value_im {w : ℂ} (hw : w ∈ (ellipse (height i)).region) (ξ : carrier p.hd i) :
    ((data p out).value w ξ).im ≤ 0 := by
  have he : (data p out).value w ξ =
      ↑(mask i out ξ) * continuedProfile (p.polynomial w ξ) :=
    (data p out).value_apply (regular p hw) _
  rw [he]
  exact neg_nonneg.mp ((mul_nonneg (norm_nonneg _) (ellipse_sin_nonneg (phase p hw ξ))).trans
    (cone_smul (continuedProfile_cone (phase p hw ξ)) (mask_bounds i out ξ.val).1))

theorem clearance {θ : ℝ} (ht : θ ∈ Icc (0:ℝ) π) (ξ : carrier p.hd i) :
    2 * separation i θ ≤ 0.68 * -(p.polynomial (deformedArc (height i) θ) ξ).im := by
  by_cases h : early i
  · cases i with
    | none => exact False.elim h
    | some k =>
      rw [separation_early h,height_early h,← Early.argument_eq,Early.argument_im]
      exact Early.phase_gap p ht (carrier_coord ξ.2)
  have hu := (outer p h).gap (cos θ) ⟨neg_one_le_cos _,cos_le_one _⟩
    (sin θ) ⟨sin_nonneg_of_mem_Icc ht,sin_le_one _⟩ ξ
  have he : deformedArc (height i) θ = ⟨cos θ,height i * sin θ⟩ := by
    apply Complex.ext <;> simp only [deformedArc,Complex.add_re, Complex.add_im,
      Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, add_zero, zero_add]
  rw [he,separation_late h]
  change _ ≤ 0.68 * -(p.profile.gap _ ξ).im
  linarith only [hu.1.1,hu.2.1]

theorem separated {θ : ℝ} (ht : θ ∈ Ioo (0:ℝ) π) :
    Separated (separation i θ) ((data p out).value (deformedArc (height i) θ)) := by
  have hg := separation_bounds p.hd i ht
  have hu := Ioo_subset_Icc_self ht
  have hw := Defect.ellipse_mem (height i) hu
  refine ⟨hg.1,hg.2.trans (by norm_num),fun ξ => ?_⟩
  have he : (data p out).value (deformedArc (height i) θ) ξ =
      ↑(mask i out ξ) * continuedProfile (p.polynomial (deformedArc (height i) θ) ξ) :=
    (data p out).value_apply (regular p hw) _
  have hc := phase p hw ξ
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    (cone_smul (continuedProfile_cone hc) (mask_bounds i out ξ.val).1)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.9988)]
  linarith only [ellipse_sin_lower hc,clearance p hu ξ]

end Channel
end StrictPolya
end
end
