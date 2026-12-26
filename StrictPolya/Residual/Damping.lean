/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Residual.Kernel
public import StrictPolya.Residual.Resolvents
public import StrictPolya.Residual.Scale
public import StrictPolya.Trace.Cone
public import StrictPolya.Trace.Uniform
import Mathlib.Tactic

/-! # The geometric expansion of the damping operator -/

/-! ## Summable nonnegative families with a specified budget -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical
variable {ι κ : Type} {a b : ℝ} {f g : ι → ℝ}


structure BoundedSum (f : ι → ℝ) (a : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ f i
  summable : Summable f
  total : ∑' i, f i ≤ a

namespace BoundedSum

lemma of_finite (hf : ∀ i, 0 ≤ f i) (h : ∀ s : Finset ι, ∑ i ∈ s, f i ≤ a) :
    BoundedSum f a :=
  ⟨hf,summable_of_sum_le hf h,(summable_of_sum_le hf h).tsum_le_of_sum_le h⟩

lemma of_sum [Fintype ι] (hf : ∀ i, 0 ≤ f i) (h : ∑ i, f i ≤ a) : BoundedSum f a :=
  ⟨hf,(hasSum_fintype f).summable,(tsum_fintype _).trans_le h⟩

lemma finite (h : BoundedSum f a) (s : Finset ι) : ∑ i ∈ s, f i ≤ a :=
  (h.summable.sum_le_tsum _ (fun i _ => h.nonneg i)).trans h.total

lemma subtype (h : BoundedSum f a) (s : Finset ι) : ∑ i : s, f i ≤ a := by
  rw [Finset.univ_eq_attach,Finset.sum_attach]
  exact h.finite _

lemma pos (h : BoundedSum f a) : 0 ≤ a := (tsum_nonneg h.nonneg).trans h.total

lemma mono (h : BoundedSum f a) (hab : a ≤ b) : BoundedSum f b :=
  ⟨h.nonneg,h.summable,h.total.trans hab⟩

lemma bound (h : BoundedSum f a) (hg : ∀ i, 0 ≤ g i) (hle : ∀ i, g i ≤ f i) :
    BoundedSum g a :=
  of_finite hg (fun s => (Finset.sum_le_sum (fun i _ => hle i)).trans (h.finite s))

lemma mul_left (h : BoundedSum f a) (hb : 0 ≤ b) : BoundedSum (fun i => b * f i) (b*a) :=
  of_finite (fun i => mul_nonneg hb (h.nonneg i)) fun s => by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.finite s) hb

lemma mul_right (h : BoundedSum f a) (hb : 0 ≤ b) : BoundedSum (fun i => f i * b) (a*b) :=
  of_finite (fun i => mul_nonneg (h.nonneg i) hb) fun s => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.finite s) hb

lemma add (h : BoundedSum f a) (k : BoundedSum g b) :
    BoundedSum (fun i => f i+g i) (a+b) :=
  of_finite (fun i => add_nonneg (h.nonneg i) (k.nonneg i)) fun s => by
    rw [Finset.sum_add_distrib]
    exact add_le_add (h.finite s) (k.finite s)

lemma sigma {β : ι → Type} {A : ι → ℝ} {F : (i : ι) → β i → ℝ}
    (h : BoundedSum A a) (k : ∀ i, BoundedSum (F i) (A i)) :
    BoundedSum (fun p : Σ i, β i => F p.1 p.2) a := by
  have hn : ∀ p : Σ i, β i, 0 ≤ F p.1 p.2 := fun p => (k p.1).nonneg p.2
  have ht := h.bound (g := fun i => ∑' j, F i j)
    (fun i => tsum_nonneg (k i).nonneg) (fun i => (k i).total)
  have hsum := (summable_sigma_of_nonneg hn).mpr ⟨fun i => (k i).summable,ht.summable⟩
  exact ⟨hn,hsum,hsum.tsum_sigma.trans_le ht.total⟩

lemma prod {A : ι → ℝ} {F : ι → κ → ℝ} (h : BoundedSum A a)
    (k : ∀ i, BoundedSum (F i) (A i)) :
    BoundedSum (fun p : ι × κ => F p.1 p.2) a := by
  have hn : ∀ p : ι × κ, 0 ≤ F p.1 p.2 := fun p => (k p.1).nonneg p.2
  have ht := h.bound (g := fun i => ∑' j, F i j)
    (fun i => tsum_nonneg (k i).nonneg) (fun i => (k i).total)
  have hsum := (summable_prod_of_nonneg (f := fun p : ι × κ => F p.1 p.2) hn).mpr
    ⟨fun i => (k i).summable,ht.summable⟩
  exact ⟨hn,hsum,hsum.tsum_prod.trans_le ht.total⟩

lemma geom {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    BoundedSum (fun i : ℕ => r^i) (1-r)⁻¹ :=
  ⟨fun i => pow_nonneg hr i,(hasSum_geometric_of_lt_one hr hr').summable,
    (hasSum_geometric_of_lt_one hr hr').tsum_eq.le⟩

end BoundedSum

end StrictPolya.Residual
end
end

/-! ## Positive nuclear forms and weighted trace accounting -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B W : H →L[ℂ] H} {ι : Type}


def account (W A : H →L[ℂ] H) := (tr (W*A)).re
def traceMass (A : H →L[ℂ] H) := (tr A).re
def pull (A V : H →L[ℂ] H) := star V * A * V

structure TracePos (A : H →L[ℂ] H) : Prop where
  nuclear : Nuclear A
  positive : A.IsPositive

lemma pull_self (A : H →L[ℂ] H) (hB : IsSelfAdjoint B) :
    pull A B = B * A * B := by rw [pull,hB.star_eq]

lemma form_pull (A V : H →L[ℂ] H) (x : H) : form (pull A V) x = form A (V x) := by
  simp only [form,pull,star_eq_adjoint,mul_apply_eq_comp,adjoint_inner_left]

lemma account_one (A : H →L[ℂ] H) : account 1 A = traceMass A := by
  rw [account,one_mul,traceMass]

lemma account_add (W : H →L[ℂ] H) (ha : Nuclear A) (hb : Nuclear B) :
    account W (A+B) = account W A + account W B := by
  rw [account,mul_add,tr_add (ha.mul_left _) (hb.mul_left _),Complex.add_re]
  rfl

lemma account_scale (W A : H →L[ℂ] H) (c : ℝ) :
    account W (c • A) = c * account W A := by
  rw [account,mul_smul_comm,← Complex.coe_smul,tr_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,account]

lemma account_cycle (W V : H →L[ℂ] H) (ha : Nuclear A) :
    account W (pull A V) = account (V*W*star V) A := by
  unfold account pull
  have h := tr_mul_comm ((ha.mul_left (star V)).mul_left W) V
  simp only [mul_assoc] at h ⊢
  rw [h]

lemma account_pull_unitary (W : H →L[ℂ] H) (ha : Nuclear A) (hu : B ∈ unitary (H →L[ℂ] H))
    (hc : Commute B W) : account W (pull A B) = account W A := by
  rw [account_cycle _ _ ha,hc.eq,mul_assoc,hu.2,mul_one]

namespace TracePos

omit [CompleteSpace H] in
lemma zero : TracePos (0 : H →L[ℂ] H) := ⟨Nuclear.zero,isPositive_zero⟩

omit [CompleteSpace H] in
lemma add (h : TracePos A) (h' : TracePos B) : TracePos (A+B) :=
  ⟨h.nuclear.add h'.nuclear,h.positive.add h'.positive⟩

omit [CompleteSpace H] in
lemma scale (h : TracePos A) {c : ℝ} (hc : 0 ≤ c) : TracePos (c • A) := by
  refine ⟨?_,positive_scale h.positive hc⟩
  rw [← Complex.coe_smul]
  exact h.nuclear.smul _

lemma conjugate (h : TracePos A) (V : H →L[ℂ] H) : TracePos (pull A V) := by
  refine ⟨(h.nuclear.mul_left _).mul_right _,?_⟩
  rw [pull,star_eq_adjoint]
  have hp := h.positive.conj_adjoint (adjoint V)
  rw [adjoint_adjoint] at hp
  exact hp

omit [CompleteSpace H] in
lemma finite (s : Finset ι) {F : ι → H →L[ℂ] H} (h : ∀ i, TracePos (F i)) :
    TracePos (∑ i ∈ s, F i) :=
  Finset.sum_induction _ TracePos (fun _ _ hx hy => hx.add hy) zero (fun i _ => h i)

lemma account_nonneg (h : TracePos A) (hw : W.IsPositive) : 0 ≤ account W A :=
  trace_nonneg h.nuclear h.positive hw

lemma nonneg (h : TracePos A) : 0 ≤ traceMass A :=
  (h.account_nonneg isPositive_one).trans_eq (account_one A)

lemma expansion (h : TracePos A) :
    ∃ (κ : Type) (u v : κ → H), Expansion A u v ∧
      HasSum (fun i => ‖u i‖ * ‖v i‖) (traceMass A) := by
  let b := compactEigenbasis A h.nuclear.compact h.positive.isSelfAdjoint
  refine ⟨_,b,A ∘ b,spectral_expansion h.nuclear.traceClass _ _,?_⟩
  refine (Complex.hasSum_re (hasSum_tr h.nuclear b)).congr_fun ?_
  intro i
  have hnorm : ‖i.1‖ = i.1.re := by
    calc
      _ = ‖(i.1.re:ℂ)‖ := congrArg norm (Complex.conj_eq_iff_re.mp
        (compactEigenbasis_conj A h.nuclear.compact h.positive.isSelfAdjoint i)).symm
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (eigen_nonneg h.nuclear.compact h.positive i)]
  have he := compactEigenbasis_eigen A h.nuclear.compact h.positive.isSelfAdjoint i
  change A (b i) = i.1 • b i at he
  simp only [Function.comp_apply,he,norm_smul,b.orthonormal.norm_eq_one,mul_one,one_mul,
    inner_smul_right,inner_self_eq_norm_sq_to_K,one_pow,RCLike.ofReal_one,hnorm]

lemma norm_le (h : TracePos A) : ‖A‖ ≤ traceMass A := by
  obtain ⟨κ,u,v,he,ht⟩ := h.expansion
  apply opNorm_le_of_unit_norm h.nonneg
  intro x hx
  by_cases hz : ‖A x‖ = 0
  · exact hz.trans_le h.nonneg
  have hp := (he.pairing x (A x)).norm_le_of_bounded (ht.mul_right ‖A x‖) (fun i => by
    rw [norm_mul]
    refine le_trans (mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      (norm_nonneg _) (by positivity)) ?_
    rw [hx]
    exact le_of_eq (by ring))
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq] at hp
  exact le_of_mul_le_mul_right hp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

lemma uniform {X : Type*} {F : X → H →L[ℂ] H} (h : ∀ x, TracePos (F x))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, traceMass (F x) ≤ C) : UniformNuclear F := by
  refine ⟨C,hc,fun x => ?_⟩
  obtain ⟨κ,u,v,he,ht⟩ := (h x).expansion
  exact ⟨κ,u,v,he,ht.tsum_eq.trans_le (hb x)⟩

end TracePos

end StrictPolya.Residual
end
end

/-! ## Summation of positive trace-class operators -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B W : H →L[ℂ] H} {ι : Type}
variable {F : ι → H →L[ℂ] H}


omit [CompleteSpace H] in
lemma pairing_series (h : HasSum F A) (x y : H) :
    HasSum (fun i => ⟪y,F i x⟫_ℂ) ⟪y,A x⟫_ℂ :=
  (innerSL ℂ y).hasSum ((ContinuousLinearMap.apply ℂ H x).hasSum h)

omit [CompleteSpace H] in
lemma form_series (h : HasSum F A) (x : H) : HasSum (fun i => form (F i) x) (form A x) := by
  have he (B : H →L[ℂ] H) : form B x = (⟪x,B x⟫_ℂ).re := by
    rw [form,← inner_conj_symm,Complex.conj_re]
  simp_rw [he]
  exact Complex.hasSum_re (pairing_series h x x)

lemma positive_tsum (hf : ∀ i, (F i).IsPositive) (hs : Summable F) :
    (∑' i, F i).IsPositive := by
  refine ⟨(IsSelfAdjoint.tsum (fun i => (hf i).isSelfAdjoint)).isSymmetric,fun x => ?_⟩
  exact (form_series hs.hasSum x).nonneg (fun i => form_pos (hf i) x)

structure PositiveSeries (F : ι → H →L[ℂ] H) : Prop where
  term : ∀ i, TracePos (F i)
  finite : Summable (fun i => traceMass (F i))

namespace PositiveSeries
variable (h : PositiveSeries F)
include h

lemma summable : Summable F :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => (h.term i).norm_le)
    h.finite)

lemma expansion :
    ∃ (κ : ι → Type) (u v : (i : ι) → κ i → H),
      (∀ i, Expansion (F i) (u i) (v i)) ∧
      Expansion (∑' i, F i) (fun p : Σ i, κ i => u p.1 p.2) (fun p => v p.1 p.2) := by
  choose κ u v he ht using fun i => (h.term i).expansion
  have hs : Summable (fun p : Σ i, κ i => ‖u p.1 p.2‖ * ‖v p.1 p.2‖) := by
    apply (summable_sigma_of_nonneg (fun _ => by positivity)).mpr
    refine ⟨fun i => (ht i).summable,?_⟩
    simp_rw [fun i => (ht i).tsum_eq]
    exact h.finite
  refine ⟨κ,u,v,he,hs,?_⟩
  intro x y
  have hp : Summable (fun p : Σ i, κ i => ⟪u p.1 p.2,x⟫_ℂ * ⟪y,v p.1 p.2⟫_ℂ) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hs.mul_right (‖x‖ * ‖y‖))
    intro p
    rw [norm_mul]
    exact (mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hp.hasSum_iff,hp.tsum_sigma]
  simp_rw [fun i => ((he i).pairing x y).tsum_eq]
  exact (pairing_series h.summable.hasSum x y).tsum_eq

lemma total : TracePos (∑' i, F i) := by
  obtain ⟨_,_,_,_,he⟩ := h.expansion
  exact ⟨he.nuclear,positive_tsum (fun i => (h.term i).positive) h.summable⟩

lemma account_sum (W : H →L[ℂ] H) :
    HasSum (fun i => account W (F i)) (account W (∑' i, F i)) := by
  obtain ⟨κ,u,v,he,hG⟩ := h.expansion
  apply Complex.hasSum_re
  have ht := (hG.comp_left W).hasSum_trace
  exact ht.sigma (g := fun i => tr (W * F i)) (fun i => ((he i).comp_left W).hasSum_trace)

lemma mass_sum : HasSum (fun i => traceMass (F i)) (traceMass (∑' i, F i)) := by
  simpa only [account_one] using h.account_sum 1

lemma form_sum (x : H) : HasSum (fun i => form (F i) x) (form (∑' i, F i) x) :=
  form_series h.summable.hasSum _

lemma dominates (s : Finset ι) (x : H) :
    ∑ i ∈ s, form (F i) x ≤ form (∑' i, F i) x := by
  rw [← (h.form_sum x).tsum_eq]
  exact (h.form_sum x).summable.sum_le_tsum s (fun i _ => form_pos (h.term i).positive x)

end PositiveSeries

end StrictPolya.Residual
end
end

/-! ## Weighted estimates for sums of quadratic compressions -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B W : H →L[ℂ] H} {ι : Type}
variable {F : ι → H →L[ℂ] H}


omit [CompleteSpace H] in
lemma form_finset (s : Finset ι) (F : ι → H →L[ℂ] H) (x : H) :
    form (∑ i ∈ s, F i) x = ∑ i ∈ s, form (F i) x := by
  simp only [form,sum_apply,sum_inner,Complex.re_sum]

omit [CompleteSpace H] in
lemma form_right (A : H →L[ℂ] H) (x : H) : form A x = (⟪x,A x⟫_ℂ).re := by
  rw [form,← inner_conj_symm,Complex.conj_re]

lemma account_test (h : TracePos A) (B W : H →L[ℂ] H) (hb : ∀ x, form B x ≤ form W x) :
    account B A ≤ account W A :=
  trace_mono h.nuclear h.positive B W (fun x => by rw [← form_right,← form_right]; exact hb x)

lemma account_finset (h : Nuclear A) (s : Finset ι) (F : ι → H →L[ℂ] H) :
    account (∑ i ∈ s, F i) A = ∑ i ∈ s, account (F i) A := by
  simpa only [account,traceFun_apply,Complex.re_sum] using
    congrArg Complex.re (map_sum (traceFun h) F s)

lemma account_linear (A W : H →L[ℂ] H) (c : ℝ) :
    account (c • W) A = c * account W A := by
  rw [account,smul_mul_assoc,← Complex.coe_smul,tr_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,account]

def factorSquare (Q : H →L[ℂ] H) := star Q * Q

lemma factorSquare_form (Q : H →L[ℂ] H) (x : H) : form (factorSquare Q) x = ‖Q x‖^2 := by
  rw [show factorSquare Q = pull 1 Q by rw [pull,mul_one,factorSquare],form_pull,form_one]

lemma factorSquare_pos (Q : H →L[ℂ] H) : (factorSquare Q).IsPositive :=
  isPositive_adjoint_comp_self Q

lemma account_rearrange (h : Nuclear A) (W : H →L[ℂ] H) (hb : IsSelfAdjoint B) :
    account W (pull A B) = account (pull W B) A := by
  rw [account_cycle W _ h,pull_self W hb,hb.star_eq]

theorem weighted_sum {c : ι → ℝ} {C : ℝ} (h : TracePos A)
    (hc : ∀ i, 0 ≤ c i) (hs : ∀ i, IsSelfAdjoint (F i))
    (hv : ∀ s : Finset ι, ∀ x : H, ∑ i ∈ s, c i * ‖F i x‖^2 ≤ C * ‖x‖^2)
    (Q : H →L[ℂ] H) (hQ : ∀ i, Commute (F i) Q) :
    BoundedSum (fun i => c i * account (factorSquare Q) (pull A (F i)))
      (C * account (factorSquare Q) A) := by
  apply BoundedSum.of_finite (fun i => mul_nonneg (hc i)
    ((h.conjugate _).account_nonneg (factorSquare_pos _)))
  intro s
  have h₀ (x : H) :
      form (∑ i ∈ s, c i • pull (factorSquare Q) (F i)) x ≤
        form (C • factorSquare Q) x := by
    simp only [form_finset,form_smul,form_pull,factorSquare_form]
    have he (i : ι) : Q (F i x) = F i (Q x) := DFunLike.congr_fun (hQ i).eq.symm x
    simp_rw [he]
    exact hv s _
  have ht := account_test h _ _ h₀
  simp only [account_finset h.nuclear,account_linear] at ht
  simp_rw [fun i => account_rearrange h.nuclear (factorSquare Q) (hs i)]
  exact ht

theorem mass_weighted_sum {c : ι → ℝ} {C : ℝ} (h : TracePos A)
    (hc : ∀ i, 0 ≤ c i) (hs : ∀ i, IsSelfAdjoint (F i))
    (hv : ∀ s : Finset ι, ∀ x : H, ∑ i ∈ s, c i * ‖F i x‖^2 ≤ C * ‖x‖^2) :
    BoundedSum (fun i => traceMass (c i • pull A (F i))) (C * traceMass A) := by
  have ht := weighted_sum h hc hs hv 1 (fun _ => Commute.one_right _)
  simp only [factorSquare,star_one,mul_one] at ht
  simp_rw [← account_one,account_scale]
  exact ht

lemma account_pull_le (h : TracePos A) (hs : IsSelfAdjoint B) (hb : ∀ x, ‖B x‖ ≤ ‖x‖)
    (Q : H →L[ℂ] H) (hQ : Commute B Q) :
    account (factorSquare Q) (pull A B) ≤ account (factorSquare Q) A := by
  rw [account_rearrange h.nuclear _ hs]
  apply account_test h
  intro x
  rw [form_pull,factorSquare_form,factorSquare_form,
    show Q (B x) = B (Q x) from DFunLike.congr_fun hQ.eq.symm x]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb _) _

lemma traceMass_pull_le (h : TracePos A) (hs : IsSelfAdjoint B) (hb : ∀ x, ‖B x‖ ≤ ‖x‖) :
    traceMass (pull A B) ≤ traceMass A := by
  simpa only [factorSquare,star_one,mul_one,account_one] using
    account_pull_le h hs hb 1 (Commute.one_right _)


end StrictPolya.Residual
end
end

/-! ## The two geometric sums controlling all dyadic planes -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}


abbrev PlaneIndex := ℕ × Board

def planePrice (p : PlaneIndex) : ℝ := 2 * (side p.1:ℝ) * tau p.1 p.2.1
def priceAt (n : ℕ) (I : Board) := planePrice (n,I)

lemma planePrice_pos (p : PlaneIndex) : 0 < planePrice p :=
  mul_pos (mul_pos (by norm_num) (by exact_mod_cast side_pos p.1)) (tau_pos _ _)

lemma priceAt_pos (n : ℕ) (I : Board) : 0 < priceAt n I := planePrice_pos _

lemma key_weight_sum : ∑ i : Key, weight i ≤ (1-(0.93:ℝ))⁻¹ + 1 := by
  apply le_trans (b := ∑ i : Key, (0.93^(i.val) + 1/1500 : ℝ))
  · exact Finset.sum_le_sum fun i _ => max_le (le_add_of_nonneg_right (by norm_num))
      (le_add_of_nonneg_left (by positivity))
  rw [Finset.sum_add_distrib,Finset.sum_const,Fin.sum_univ_eq_sum_range
    (fun j => (0.93:ℝ)^j)]
  refine add_le_add ((BoundedSum.geom (r := 0.93) (by norm_num) (by norm_num)).finite _) ?_
  norm_num [Key]

lemma plane_weights : BoundedSum (fun I : Board => weight I.1) 184 := by
  apply BoundedSum.of_sum (fun I => (weight_pos _).le)
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,
    ← Finset.mul_sum]
  linarith only [key_weight_sum]

lemma dyadic_sqrt (n : ℕ) : Real.sqrt (dyadic n) ≤ 0.708^n := by
  rw [Real.sqrt_le_iff,← pow_mul,mul_comm n,pow_mul]
  exact ⟨by positivity,pow_le_pow_left₀ (by norm_num) (by norm_num) n⟩

lemma side_dyadic (n : ℕ) : (side n:ℝ) * dyadic n = 44500 := by
  unfold side dyadic
  push_cast
  rw [mul_assoc,← mul_pow]
  norm_num

lemma priceAt_eq (n : ℕ) (I : Board) : priceAt n I =
    (2*44500*(1/100000000)) * (dyadic n * Real.sqrt (dyadic n)) * weight I.1 := by
  unfold priceAt planePrice tau
  change 2 * (side n:ℝ) * ((1/100000000) * weight I.1 * dyadic n ^ 2 * Real.sqrt (dyadic n)) = _
  rw [← side_dyadic n]
  ring

lemma priceAt_scale (n : ℕ) (I : Board) : priceAt n I * Cutoff.scale n =
    (2*44500*(1/100000000)*(4/0.00045)) * Real.sqrt (dyadic n) * weight I.1 := by
  rw [priceAt_eq,Cutoff.scale,mesh]
  have := dyadic_pos n
  field_simp

lemma priceAt_bound (n : ℕ) (I : Board) : priceAt n I ≤
    (2*44500*(1/100000000)) * 0.354^n * weight I.1 := by
  rw [priceAt_eq]
  apply mul_le_mul_of_nonneg_right _ (weight_pos _).le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (mul_le_mul_of_nonneg_left (dyadic_sqrt n) (dyadic_pos n).le).trans_eq
    (by rw [dyadic,← mul_pow]; norm_num)

lemma priceAt_scale_bound (n : ℕ) (I : Board) : priceAt n I * Cutoff.scale n ≤
    (2*44500*(1/100000000)*(4/0.00045)) * 0.708^n * weight I.1 := by
  rw [priceAt_scale]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dyadic_sqrt n)
    (by norm_num)) (weight_pos _).le

lemma planePrice_sum : BoundedSum planePrice 0.26 := by
  have h := ((BoundedSum.geom (r := 0.354) (by norm_num) (by norm_num)).mul_left
    (by norm_num : (0:ℝ) ≤ 2*44500*(1/100000000))).mul_right (by norm_num : (0:ℝ) ≤ 184)
  apply BoundedSum.prod (F := priceAt) (h.mono (b := 0.26) (by norm_num))
  intro n
  exact (plane_weights.mul_left (by positivity)).bound (fun I => (priceAt_pos n I).le)
    (priceAt_bound n)

lemma planePrice_scale_sum : BoundedSum (fun p => planePrice p * Cutoff.scale p.1) 5000 := by
  have h := ((BoundedSum.geom (r := 0.708) (by norm_num) (by norm_num)).mul_left
    (by norm_num : (0:ℝ) ≤ 2*44500*(1/100000000)*(4/0.00045))).mul_right
      (by norm_num : (0:ℝ) ≤ 184)
  apply BoundedSum.prod (F := fun n I => priceAt n I * Cutoff.scale n)
    (h.mono (b := 5000) (by norm_num))
  intro n
  exact (plane_weights.mul_left (by positivity)).bound
    (fun I => (mul_pos (priceAt_pos n I) (Cutoff.scale_pos _)).le) (priceAt_scale_bound n)


end StrictPolya.Residual
end
end

/-! ## Global overlap and reciprocal budgets on all labels -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}


def shape (a : Label) := beta a.1
def load (a : Label) := labelMass a * shape a

lemma shape_pos (a : Label) : 0 < shape a := beta_pos _
lemma load_pos (a : Label) : 0 < load a := mul_pos (labelMass_pos _) (shape_pos _)

lemma BoundedSum.labels {P : PlaneIndex → ℝ} {f : Label → ℝ} {C : ℝ}
    (h : BoundedSum P C) (hn : ∀ a, 0 ≤ f a)
    (hs : ∀ n (I : Board), ∑ c : Corner n, f (tile I c) ≤ P (n,I)) :
    BoundedSum f C := by
  have hg : BoundedSum (fun n => ∑' I, P (n,I)) C :=
    ⟨fun n => tsum_nonneg (fun i => h.nonneg _),h.summable.prod,
      h.summable.tsum_prod.symm.trans_le h.total⟩
  apply hg.sigma (F := fun n p => f ⟨n,p⟩)
  intro n
  apply BoundedSum.of_sum (fun p => hn _)
  rw [Fintype.sum_prod_type,tsum_fintype]
  exact Finset.sum_le_sum fun I _ => hs n I

lemma reciprocal_price (I : Board) (n : ℕ) :
    ∑ c : Corner n, labelMass (tile I c) * (shape (tile I c))⁻¹ = priceAt n I := by
  simp only [labelMass,tile,shape,beta,priceAt,planePrice,Finset.sum_const,Finset.card_univ,
    Corner,LineIndex,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  have hn : (0:ℝ) < side n := by exact_mod_cast side_pos n
  field_simp

lemma load_price (I : Board) (n : ℕ) :
    tau n I.1 * beta n * 4 = priceAt n I := by
  unfold beta priceAt planePrice
  ring

lemma reciprocal_sum : BoundedSum (fun a => labelMass a * (shape a)⁻¹) 0.26 :=
  planePrice_sum.labels (fun a => mul_nonneg (labelMass_pos a).le
    (inv_nonneg.mpr (shape_pos a).le)) (fun n I => (reciprocal_price I n).le)

lemma BoundedSum.scaled_labels {P : PlaneIndex → ℝ} {f : Label → ℝ} {C : ℝ}
    (h : BoundedSum (fun p => planePrice p * P p) C) (hn : ∀ a, 0 ≤ f a)
    (hs : ∀ n (I : Board), ∑ c : Corner n, f (tile I c) ≤ 4 * P (n,I)) :
    BoundedSum (fun a => load a * f a) C := by
  refine h.labels (fun a => mul_nonneg (load_pos a).le (hn a)) ?_
  intro n I
  have he (c : Corner n) : load (tile I c) = tau n I.1 * beta n := rfl
  simp_rw [he]
  rw [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (hs n I)
    (mul_pos (tau_pos n I.1) (beta_pos n)).le)
  rw [← mul_assoc,load_price]
  exact le_rfl

lemma overlap_sum (hd : 100000000 ≤ d) (u : Vector d) :
    BoundedSum (fun a => load a * ‖Cutoff.χ hd a u‖^2) (0.26 * ‖u‖^2) :=
  (planePrice_sum.mul_right (sq_nonneg ‖u‖)).scaled_labels (P := fun _ => ‖u‖^2)
    (fun _ => sq_nonneg _) (fun n I => Cutoff.overlap hd I n u)

lemma fourth_sum (hd : 100000000 ≤ d) (u : Vector d) :
    BoundedSum (fun a => load a * ‖(Cutoff.χ hd a * Cutoff.χ hd a) u‖^2) (0.26 * ‖u‖^2) :=
  (overlap_sum hd u).bound (fun a => mul_nonneg (load_pos a).le (sq_nonneg _))
    (fun a => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (Cutoff.χ_contract hd a _) 2) (load_pos a).le)


end StrictPolya.Residual
end
end

/-! ## Positive diagonal trace weights -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}


/-- Weights for which all row multipliers commute with the square root. -/
def Weight (W : Ops d) : Prop :=
  ∃ Q : Ops d, W = factorSquare Q ∧ ∀ u : RowSymbol d, Commute (mulOp u) Q

namespace Weight

lemma one (d : ℕ) : Weight (1 : Ops d) :=
  ⟨1,by simp [factorSquare],fun u => Commute.one_right _⟩

lemma symbol (w : RowSymbol d) (hw : ∀ i ξ, 0 ≤ w i ξ) : Weight (mulOp w) := by
  let v : RowSymbol d := fun i => (w i).root
  have hv : v*v = w := funext (fun i => RealSymbol.root_mul_self _ (hw i))
  exact ⟨mulOp v,by rw [factorSquare,(mulOp_selfadjoint v).star_eq,mulOp_mul,hv],
    fun u => mulOp_comm u v⟩

lemma positive (h : Weight W) : W.IsPositive := by
  obtain ⟨Q,rfl,_⟩ := h
  exact factorSquare_pos _

lemma symbol_pull (h : Weight W) (ha : TracePos A) {u : RowSymbol d}
    (hu : ∀ x, ‖mulOp u x‖ ≤ ‖x‖) : account W (pull A (mulOp u)) ≤ account W A := by
  obtain ⟨Q,rfl,hq⟩ := h
  exact account_pull_le ha (mulOp_selfadjoint _) hu Q (hq _)

lemma χ_pull (h : Weight W) (ha : TracePos A) (hd : 100000000 ≤ d) (a : Label) :
    account W (pull A (χ hd a)) ≤ account W A :=
  h.symbol_pull ha (χ_contract hd a)

lemma line_pull (h : Weight W) (ha : TracePos A) (j : Fin d) (i : LineIndex n) :
    account W (pull A (line j i)) ≤ account W A :=
  h.symbol_pull (u := axisSymbol j i) ha (line_contract j i)

lemma overlap (h : Weight W) (ha : TracePos A) (hd : 100000000 ≤ d) :
    BoundedSum (fun a => load a * account W (pull A (χ hd a))) (0.26 * account W A) := by
  obtain ⟨Q,rfl,hq⟩ := h
  exact weighted_sum ha (fun a => (load_pos a).le) (χ_sa hd)
    (fun s x => (overlap_sum hd x).finite s) Q (fun a => hq _)

lemma fourth (h : Weight W) (ha : TracePos A) (hd : 100000000 ≤ d) :
    BoundedSum (fun a => load a * account W (pull A (χ hd a * χ hd a)))
      (0.26 * account W A) := by
  obtain ⟨Q,rfl,hq⟩ := h
  exact weighted_sum ha (fun a => (load_pos a).le)
    (fun a => show IsSelfAdjoint (χ hd a * χ hd a) from by
      rw [IsSelfAdjoint,star_mul,(χ_sa hd a).star_eq])
    (fun s x => (fourth_sum hd x).finite s) Q
    (fun a => (hq _).mul_left (hq _))

lemma tiles (h : Weight W) (ha : TracePos A) (hd : 100000000 ≤ d)
    (I : Board) (n : ℕ) :
    ∑ c : Corner n, account W (pull A (χ hd (tile I c))) ≤ 4 * account W A := by
  obtain ⟨Q,rfl,hq⟩ := h
  have hs := weighted_sum (c := fun _ : Corner n => (1:ℝ)) (C := 4)
    ha (fun _ => zero_le_one) (fun c => χ_sa hd (tile I c)) (fun s x => by
      simp only [one_mul]
      exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans
        (Cutoff.overlap hd I n x)) Q (fun c => hq _)
  simpa only [one_mul] using hs.finite Finset.univ

end Weight

end StrictPolya.Residual
end
end

/-! ## The positive damping operator and its geometric expansion -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open Rows Set
open scoped Classical ComplexOrder ComplexConjugate
variable {d n : ℕ}
open Cutoff
variable {A B W : Ops d} {hd : 100000000 ≤ d}

namespace Iteration
variable (hd : 100000000 ≤ d)


def piece (A : Ops d) (a : Label) : Ops d := load a • pull A (χ hd a * χ hd a)
def step (A : Ops d) : Ops d := ∑' a, piece hd A a
def term (A : Ops d) (n : ℕ) : Ops d := (step hd)^[n] A
def solution (A : Ops d) : Ops d := ∑' n, term hd A n

lemma piece_pos (ha : TracePos A) (a : Label) : TracePos (piece hd A a) :=
  (ha.conjugate _).scale (load_pos a).le

lemma piece_bound (ha : TracePos A) (hw : Weight W) :
    BoundedSum (fun a => account W (piece hd A a)) (0.26 * account W A) := by
  simp only [piece,account_scale]
  exact hw.fourth ha hd

lemma pieces (ha : TracePos A) : PositiveSeries (piece hd A) := by
  refine ⟨piece_pos hd ha,?_⟩
  simpa only [account_one] using (piece_bound hd ha (Weight.one d)).summable

lemma step_pos (ha : TracePos A) : TracePos (step hd A) := (pieces hd ha).total

lemma step_bound (ha : TracePos A) (hw : Weight W) :
    account W (step hd A) ≤ 0.26 * account W A :=
  ((pieces hd ha).account_sum W).tsum_eq.symm.trans_le (piece_bound hd ha hw).total

lemma step_form (ha : TracePos A) (s : Finset Label) (x : Vector d) :
    ∑ a ∈ s, load a * form A (χ hd a (χ hd a x)) ≤ form (step hd A) x := by
  simpa only [step,piece,form_smul,form_pull,mul_apply_eq_comp] using
    (pieces hd ha).dominates s x

lemma term_zero (A : Ops d) : term hd A 0 = A := rfl
lemma term_succ (A : Ops d) (m : ℕ) : term hd A (m+1) = step hd (term hd A m) :=
  Function.iterate_succ_apply' _ _ _

lemma term_pos (ha : TracePos A) (n : ℕ) : TracePos (term hd A n) := by
  induction n with
  | zero => exact ha
  | succ m ih => rw [term_succ]; exact step_pos hd ih

lemma term_le (ha : TracePos A) (hw : Weight W) (n : ℕ) :
    account W (term hd A n) ≤ 0.26^n * account W A := by
  induction n with
  | zero => rw [term_zero,pow_zero,one_mul]
  | succ m ih =>
    rw [term_succ,pow_succ',mul_assoc]
    exact (step_bound hd (term_pos hd ha m) hw).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

lemma term_bound (ha : TracePos A) (hw : Weight W) :
    BoundedSum (fun m => account W (term hd A m)) (0.74⁻¹ * account W A) := by
  have hgeom := (BoundedSum.geom (show (0:ℝ) ≤ 0.26 by norm_num)
    (by norm_num)).mul_right (ha.account_nonneg hw.positive)
  rw [show (1:ℝ)-0.26 = 0.74 by norm_num] at hgeom
  exact hgeom.bound (fun m => (term_pos hd ha m).account_nonneg hw.positive)
    (term_le hd ha hw)

lemma terms (ha : TracePos A) : PositiveSeries (term hd A) := by
  refine ⟨term_pos hd ha,?_⟩
  simpa only [account_one] using (term_bound hd ha (Weight.one d)).summable

lemma positive (ha : TracePos A) : TracePos (solution hd A) := (terms hd ha).total

lemma bound (ha : TracePos A) (hw : Weight W) :
    account W (solution hd A) ≤ 0.74⁻¹ * account W A :=
  ((terms hd ha).account_sum W).tsum_eq.symm.trans_le (term_bound hd ha hw).total

lemma form_le (ha : TracePos A) (s : Finset Label) (x : Vector d) :
    form A x + ∑ a ∈ s, load a * form (solution hd A) (χ hd a (χ hd a x)) ≤
      form (solution hd A) x := by
  have ht : HasSum (fun m => form (term hd A (m+1)) x)
      (form (solution hd A) x - form A x) := by
    rw [hasSum_nat_add_iff (f := fun m => form (term hd A m) x) 1,Finset.sum_range_one,term_zero,sub_add_cancel]
    exact (terms hd ha).form_sum x
  rw [add_comm,← le_sub_iff_add_le]
  refine hasSum_le (fun m => ?_) (hasSum_sum (f := fun a m =>
    load a * form (term hd A m) (χ hd a (χ hd a x)))
    (fun a _ => ((terms hd ha).form_sum _).mul_left _)) ht
  rw [term_succ]
  exact step_form hd (term_pos hd ha m) s x

lemma dominates (ha : TracePos A) (x : Vector d) : form A x ≤ form (solution hd A) x := by
  simpa only [Finset.sum_empty,add_zero] using form_le hd ha ∅ x

end Iteration

end StrictPolya.Residual
end
end
