/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Multipliers.Criterion
public import StrictPolya.Residual.Diagonal
public import StrictPolya.Residual.Plane
public import StrictPolya.Residual.Scale
public import StrictPolya.Rows.Unitary
import Mathlib.Tactic

/-! # Conditional pair cost at an arbitrary scale -/

/-! ## Holomorphy of the pair trace -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Rows Average
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

lemma analytic_rowR_at {z : ℂ} {D : H →L[ℂ] H} {U : V → H →L[ℂ] H}
    {w : V} (h : AnalyticAt ℂ U w) (hu : z ∈ resolventSet ℂ (D*U w)) :
    AnalyticAt ℂ (fun v => rowR z D (U v)) w := by
  have h₀ : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - D*U w) := hu
  have h₁ : AnalyticAt ℂ (fun v => resolvent (D*U v) z) w :=
    (analyticAt_inverse (𝕜 := ℂ) h₀.unit).comp_of_eq
      ((analyticAt_const (v := algebraMap ℂ _ z)).sub
        ((analyticAt_const (v := D)).mul h)) rfl
  exact h.mul h₁

lemma Response.signed_analytic (R : Response H) (s : Bool)
    {U : V → H →L[ℂ] H} {w : V} (h : AnalyticAt ℂ U w)
    (hu : UpperForm (R.zSign s) (U w)) :
    AnalyticAt ℂ (fun v => R.signedR s (U v)) w :=
  (analyticAt_const (v := scalarSign s)).smul
    (analytic_rowR_at h (R.signed_mem s hu))

lemma pairTrace_smooth {E : H →L[ℂ] H} (he : FiniteEnergy E)
    {A B : V → H →L[ℂ] H} {w : V} (ha : AnalyticAt ℂ A w) (hb : AnalyticAt ℂ B w) :
    ContDiffAt ℂ 1 (fun v => pairTrace E (A v) (B v)) w :=
  (((bilinearTrace he).analyticAt _).comp ha).contDiffAt.clm_apply hb.contDiffAt

def signedPair (E : H →L[ℂ] H) (R S : Response H) (s t : Bool)
    (U W : V → H →L[ℂ] H) (v : V) :=
  pairTrace E (R.signedR s (U v)) (S.signedR t (W v))

lemma signedPair_smooth {E : H →L[ℂ] H} (he : FiniteEnergy E)
    (R S : Response H) (s t : Bool) {U W : V → H →L[ℂ] H} {w : V}
    (h₁ : AnalyticAt ℂ U w) (h₂ : UpperForm (R.zSign s) (U w))
    (h₃ : AnalyticAt ℂ W w) (h₄ : UpperForm (S.zSign t) (W w)) :
    ContDiffAt ℂ 1 (signedPair E R S s t U W) w :=
  pairTrace_smooth he (R.signed_analytic s h₁ h₂) (S.signed_analytic t h₃ h₄)

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
lemma signedPair_bound {E : H →L[ℂ] H} (he : FiniteEnergy E)
    (R S : Response H) (s t : Bool) {U W : V → H →L[ℂ] H} {w : V}
    {P Q X Y : H →L[ℂ] H} (hp : IsSelfAdjoint P) (hq : IsSelfAdjoint Q)
    (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y) (hpx : P*X = 1) (hqy : Q*Y = 1)
    {k : ℝ} (hk : 0 < k) (h₁ : UpperForm (R.zSign s) (U w))
    (h₂ : ∀ v, k * ‖X (U w v)‖^2 ≤ (⟪U w v,R.zSign s • v⟫_ℂ).im)
    (h₃ : UpperForm (S.zSign t) (W w))
    (h₄ : ∀ v, k * ‖Y (W w v)‖^2 ≤ (⟪W w v,S.zSign t • v⟫_ℂ).im) :
    ‖signedPair E R S s t U W w‖ ≤ energy (P*E*Q) / k^2 := by
  rw [div_eq_mul_inv, ← inv_pow]
  exact pairTrace_weighted he hp hq hx hy hpx hqy
    (R.signed_weighted s h₁ hk hx h₂) (S.signed_weighted t h₃ hk hy h₄)

end StrictPolya.Residual
end
end

/-! ## Combining the four averaged resolvent signs -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Rows Box

def extendsTube (f : Draw → ℂ) (M : ℝ) := ∃ u F, Tube u F M ∧ ∀ p, F (centered p) = f p

lemma extendsTube.average {f : Draw → ℂ} {M : ℝ} (h : extendsTube f M) :
    Integrable f ∧ ‖∫ p, f p‖ ≤ gain * M := by
  obtain ⟨u,F,ht,he⟩ := h
  rw [show f = (fun p => F (centered p)) from (funext he).symm]
  exact ⟨ht.integrable,ht.average⟩

lemma average_four {f g h k : Draw → ℂ} {C : ℝ}
    (hf : Integrable f ∧ ‖∫ p, f p‖ ≤ C) (hg : Integrable g ∧ ‖∫ p, g p‖ ≤ C)
    (hh : Integrable h ∧ ‖∫ p, h p‖ ≤ C) (hk : Integrable k ∧ ‖∫ p, k p‖ ≤ C)
    {L : Draw → ℝ} (he : ∀ p, (L p : ℂ) = (1/4:ℂ) * (f p + g p - h p - k p)) :
    Integrable L ∧ ∫ p, L p ≤ C := by
  have hi : Integrable (fun p => (L p : ℂ)) := by
    simp_rw [he]
    exact (((hf.1.add hg.1).sub hh.1).sub hk.1).const_mul _
  refine ⟨hi.re, ?_⟩
  refine le_trans (Real.le_norm_self _) ?_
  rw [← Complex.norm_real, ← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_const_mul,integral_sub (f := fun p => f p + g p - h p) ((hf.1.add hg.1).sub hh.1) hk.1,
    integral_sub (f := fun p => f p + g p) (hf.1.add hg.1) hh.1,integral_add hf.1 hg.1,norm_mul,norm_div,norm_one,
    Complex.norm_ofNat]
  have h₁ := (norm_add_le _ _).trans (add_le_add hf.2 hg.2)
  have h₂ := (norm_sub_le _ _).trans (add_le_add h₁ hh.2)
  have h₃ := (norm_sub_le _ _).trans (add_le_add h₂ hk.2)
  linarith only [h₃]

theorem joint_mean {E : H →L[ℂ] H} (he : FiniteEnergy E)
    (R S : Draw → Response H) {M : ℝ}
    (h : ∀ s t, extendsTube (fun p => pairTrace E
      (signed s (R p).value) (signed t (S p).value)) M) :
    Integrable (fun p => joint (R p) (S p) E) ∧
      ∫ p, joint (R p) (S p) E ≤ gain*M :=
  average_four (h false true).average (h true false).average
    (h false false).average (h true true).average (fun p => joint_expand (R p) (S p) he)

end StrictPolya.Residual
end
end

/-! ## Local analytic data giving a conditional pair estimate -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

set_option backward.isDefEq.respectTransparency false
open scoped Classical ComplexOrder ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open Rows Box Average

/-- Only the outer multipliers vary in a residual box. -/
structure Fixed (R : Draw → Response H) : Prop where
  S : ∀ p, (R p).S = (R 0).S
  K : ∀ p, (R p).K = (R 0).K
  r : ∀ p, (R p).r = (R 0).r

lemma Fixed.zSign {R : Draw → Response H} (h : Fixed R) (p : Draw) (a : Bool) :
    (R p).zSign a = (R 0).zSign a := by rw [Response.zSign, h.r]; rfl

lemma Fixed.DSign {R : Draw → Response H} (h : Fixed R) (p : Draw) (a : Bool) :
    (R p).DSign a = (R 0).DSign a := by rw [Response.DSign, h.S, h.K]; rfl

lemma Fixed.signedR {R : Draw → Response H} (h : Fixed R) (p : Draw) (a : Bool) :
    (R 0).signedR a ((R p).T*(R p).T) = signed a (R p).value := by
  rw [← Response.signed_real,Response.signedR,Response.signedR,h.zSign p,h.DSign p]

structure Continuation (R : Draw → Response H) (u : Direction) (a : Bool)
    (P : H →L[ℂ] H) (k : ℝ) where
  U : V → H →L[ℂ] H
  X : H →L[ℂ] H
  fixed : Fixed R
  sP : IsSelfAdjoint P
  sX : IsSelfAdjoint X
  inverse : P*X = 1
  real : ∀ p, U (centered p) = (R p).T * (R p).T
  analytic : ∀ s ∈ Set.Icc (0:ℝ) (1/4), ∀ p, AnalyticAt ℂ U (point u s p)
  upper : ∀ s ∈ Set.Icc (0:ℝ) (1/4), ∀ p, UpperForm ((R 0).zSign a) (U (point u s p))
  slope : ∀ s ∈ Set.Ioc (0:ℝ) (1/4), ∀ p v,
    k*s * ‖X (U (point u s p) v)‖^2 ≤ (⟪U (point u s p) v,(R 0).zSign a • v⟫_ℂ).im

theorem pair_tube {E : H →L[ℂ] H} (he : FiniteEnergy E)
    {R S : Draw → Response H} {u : Direction} {a b : Bool} {P Q : H →L[ℂ] H}
    {k : ℝ} (hk : 0 < k)
    (A : Continuation R u a P k) (B : Continuation S u b Q k) :
    extendsTube (fun p => pairTrace E (signed a (R p).value) (signed b (S p).value))
      (energy (P*E*Q) / k^2) := by
  refine ⟨u, signedPair E (R 0) (S 0) a b A.U B.U,
    ⟨div_nonneg (energy_nonneg _) (sq_nonneg _),?_,?_⟩,?_⟩
  · intro s hs p
    exact signedPair_smooth he _ _ _ _ (A.analytic s hs p) (A.upper s hs p)
      (B.analytic s hs p) (B.upper s hs p)
  · intro s hs p
    rw [show energy (P*E*Q)/k^2/s^2 = energy (P*E*Q)/(k*s)^2 by ring]
    exact signedPair_bound he _ _ _ _ A.sP B.sP A.sX B.sX A.inverse B.inverse (mul_pos hk hs.1)
      (A.upper s (Set.Ioc_subset_Icc_self hs) p) (A.slope s hs p)
      (B.upper s (Set.Ioc_subset_Icc_self hs) p) (B.slope s hs p)
  intro p
  rw [signedPair,A.real,B.real,A.fixed.signedR,B.fixed.signedR]

theorem pair_average {E : H →L[ℂ] H} (he : FiniteEnergy E)
    {R S : Draw → Response H} {P Q : H →L[ℂ] H} {k : ℝ} (hk : 0 < k)
    (h : ∀ a b, ∃ u, Nonempty (Continuation R u a P k) ∧ Nonempty (Continuation S u b Q k)) :
    Integrable (fun p => joint (R p) (S p) E) ∧
      ∫ p, joint (R p) (S p) E ≤ gain*(energy (P*E*Q) / k^2) := by
  refine joint_mean he R S fun a b => ?_
  obtain ⟨_,⟨A⟩,⟨B⟩⟩ := h a b
  exact pair_tube he hk A B

end StrictPolya.Residual
end
end

/-! ## Positive slope for a weighted frequency multiplier -/

@[expose] public section
noncomputable section
namespace StrictPolya.Residual
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000


set_option backward.isDefEq.respectTransparency false
open Rows Average Multipliers
open scoped Classical ComplexOrder ComplexConjugate
variable {d : ℕ} {K : Set (Ambient d)} [CompactSpace K]

lemma act_slope {f : C(K,ℂ)} (b : RealSymbol d) {k : ℝ} {z : ℂ}
    (h : ∀ ξ : K, f ξ ≠ 0 → k * (b ξ)^2 ≤ (z / f ξ).im)
    (x : Frequency d) :
    k * ‖b.op (act K f x)‖^2 ≤ (⟪act K f x,z • x⟫_ℂ).im := by
  let y := b.op (act K f x)
  have hy : ‖y‖^2 = (⟪y,y⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) y).symm
  rw [hy, re_inner,im_inner, ← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℂ) y y).re.const_mul _)
    (L2.integrable_inner (𝕜 := ℂ) (act K f x) (z • x)).im
  filter_upwards [act_ae f x, b.coeFn (act K f x), Lp.coeFn_smul z x] with ξ hf hb hz
  simp only [RCLike.re_to_complex,RCLike.im_to_complex, y,hb,hf,hz, Pi.smul_apply, smul_eq_mul,
    im_div_mul]
  rw [show (⟪(b ξ:ℂ) * (extend f ξ * x ξ),(b ξ:ℂ) * (extend f ξ * x ξ)⟫_ℂ).re =
    _ from inner_self_eq_norm_sq (𝕜 := ℂ) ((b ξ:ℂ) * (extend f ξ * x ξ)),norm_mul (b ξ:ℂ),Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs,← mul_assoc]
  by_cases hv : extend f ξ = 0
  · simp [hv]
  have hl : ξ ∈ K := by by_contra hn; exact hv (extend_out _ hn)
  rw [extend_mem f hl] at hv ⊢
  exact mul_le_mul_of_nonneg_right (h ⟨ξ,hl⟩ hv) (sq_nonneg _)

def fill (g : C(K,ℝ)) : RealSymbol d where
  val ξ := if ξ ∈ K then extend g ξ else 1
  meas := Measurable.ite (Multipliers.compact K).measurableSet (extend_measurable _) measurable_const
  bound := by
    refine ⟨max ‖g‖ 1, fun ξ => ?_⟩
    split
    · rw [← Real.norm_eq_abs]
      exact (extend_norm g _).trans (le_max_left _ _)
    exact abs_one.le.trans (le_max_right _ _)

lemma fill_mem (g : C(K,ℝ)) (ξ : K) : fill g ξ = g ξ := by
  simp [fill,ξ.2]

lemma fill_inverse (g h : C(K,ℝ)) (he : ∀ ξ, g ξ * h ξ = 1) :
    (fill g).op * (fill h).op = 1 := by
  rw [← RealSymbol.op_mul,← RealSymbol.op_one]
  congr 1
  ext ξ
  by_cases hξ : ξ ∈ K
  · exact (congrArg₂ (· * ·) (fill_mem g ⟨ξ,hξ⟩) (fill_mem h ⟨ξ,hξ⟩)).trans (he _)
  change fill g ξ * fill h ξ = 1
  simp [fill,hξ]

end StrictPolya.Residual
end
end

/-! ## Bivariate analytic multipliers on a compact chart -/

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

lemma analytic_inverse_profile {f : V → C(K,ℂ)} {w : V} (hf : AnalyticAt ℂ f w)
    (h : ∀ ξ : K, complexMixture (f w ξ) ≠ 0) :
    AnalyticAt ℂ (fun z => Ring.inverse (denom (f z))) w := by
  have hu : IsUnit (denom (f w)) := by
    rw [ContinuousMap.isUnit_iff_forall_isUnit]
    intro x
    rw [denom_apply,isUnit_iff_ne_zero]
    exact h x
  have hh (σ : ℝ) : AnalyticAt ℂ (fun z => NormedSpace.exp ((-↑σ:ℂ) • f z)) w :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp
      ((analyticAt_const (v := (-↑σ:ℂ))).smul hf)
  have hd : AnalyticAt ℂ (fun z => denom (f z)) w :=
    ((analyticAt_const (v := (↑(0.938:ℝ):ℂ))).smul (hh 0.35)).add
      ((analyticAt_const (v := (↑(0.062:ℝ):ℂ))).smul (hh 2))
  exact (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp_of_eq hd rfl

structure Chart (K : Set (Ambient d)) where
  r : C(K,ℝ)
  x : C(K,Planar)
  M : C(K,ℝ)
  b : Index (4*d) → C(K,ℝ)
  pos : ∀ ξ, 0 < M ξ
  bounds : ∀ i ξ, b i ξ ∈ Icc (0:ℝ) 1

namespace Chart
variable (D : Chart K)

def gap (n : ℕ) (v : V) : C(K,ℂ) :=
  complexify K D.r -
    ((2:ℂ) * span n) •
      (v.1 • complexify K (ContinuousMap.fst.comp D.x) +
       v.2 • complexify K (ContinuousMap.snd.comp D.x)) -
    ((span n:ℂ)^2 * (v.1^2+v.2^2)) • (1 : C(K,ℂ))

omit [CompactSpace K] in
lemma gap_apply (n : ℕ) (v : V) (ξ : K) :
    D.gap n v ξ = polynomial n (D.r ξ) (D.x ξ) v := by
  change (D.r ξ:ℂ) - (2:ℂ) * span n *
      (v.1 * (D.x ξ).1 + v.2 * (D.x ξ).2) -
    (span n:ℂ)^2 * (v.1^2+v.2^2) * 1 = _
  rw [polynomial]
  ring

lemma gap_analytic (n : ℕ) (v : V) : AnalyticAt ℂ (D.gap n) v := by
  have h₁ : AnalyticAt ℂ (fun w : V => w.1) v :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt v
  have h₂ : AnalyticAt ℂ (fun w : V => w.2) v :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt v
  have a₀ := analyticAt_const (𝕜 := ℂ) (x := v) (v := complexify K D.r)
  have a₁ := h₁.smul (analyticAt_const (v := complexify K (ContinuousMap.fst.comp D.x)))
  have a₂ := h₂.smul (analyticAt_const (v := complexify K (ContinuousMap.snd.comp D.x)))
  have b₁ := (analyticAt_const (v := (2:ℂ)*span n)).smul (a₁.add a₂)
  have b₂ := ((analyticAt_const (v := (span n:ℂ)^2)).mul
    ((h₁.pow 2).add (h₂.pow 2))).smul (analyticAt_const (v := (1:C(K,ℂ))))
  exact (a₀.sub b₁).sub b₂

def amplitude (i : Index (4*d)) : C(K,ℂ) :=
  complexify K ⟨fun ξ => D.b i ξ / D.M ξ,
    (D.b i).continuous.div D.M.continuous (fun ξ => (D.pos ξ).ne')⟩

def value (n : ℕ) (v : V) (i : Index (4*d)) := continued (D.amplitude i) (D.gap n v)

def op (n : ℕ) (v : V) : Operator d (4*d) :=
  diagonalOp (fun i => act K (D.value n v i))

def regular (n : ℕ) (v : V) := ∀ ξ : K, complexMixture (D.gap n v ξ) ≠ 0

lemma value_apply {n : ℕ} {v : V} (h : D.regular n v) (i : Index (4*d)) (ξ : K) :
    D.value n v i ξ = continuedSymbol (D.b i ξ) (D.M ξ)
      (polynomial n (D.r ξ) (D.x ξ) v) := by
  rw [value,continued_apply _ _ h,gap_apply]
  rfl

lemma op_analytic {n : ℕ} {v : V} (h : D.regular n v) :
    AnalyticAt ℂ (D.op n) v := by
  let L := (repeatOp (Index (4*d))).comp (act K)
  let A := diagonalOp (fun i => act K (D.amplitude i))
  have he : D.op n = fun w => A * L (Ring.inverse (denom (D.gap n w))) := by
    funext w
    unfold op
    change _ = diagonalOp _ * diagonalOp (fun _ => act K _)
    rw [diagonal_mul]
    simp only [value,continued,act_mul]
  rw [he]
  exact (analyticAt_const (v := A)).mul
    ((L.analyticAt _).comp (analytic_inverse_profile (D.gap_analytic n v) h))
end Chart

end StrictPolya.Residual
end
end

/-! ## A reciprocal weight on the compact chart -/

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

namespace Chart
variable (D : Chart K)

def envelope : C(K,ℝ) :=
  ⟨fun ξ => 1.03 * levelProfile (D.r ξ),
    continuous_const.mul (continuous_levelProfile.comp D.r.continuous)⟩

omit [CompactSpace K] in
lemma envelope_pos (ξ : K) : 0 < D.envelope ξ := mul_pos (by norm_num) (levelProfile_pos _)

def up : C(K,ℝ) :=
  ⟨fun ξ => Real.sqrt (D.envelope ξ / D.M ξ),
    (D.envelope.continuous.div D.M.continuous (fun ξ => (D.pos ξ).ne')).sqrt⟩

def down : C(K,ℝ) :=
  ⟨fun ξ => Real.sqrt (D.M ξ / D.envelope ξ),
    (D.M.continuous.div D.envelope.continuous (fun ξ => (D.envelope_pos ξ).ne')).sqrt⟩

omit [CompactSpace K] in
lemma up_down (ξ : K) : D.up ξ * D.down ξ = 1 := by
  change Real.sqrt (D.envelope ξ / D.M ξ) * Real.sqrt (D.M ξ / D.envelope ξ) = 1
  rw [← Real.sqrt_mul (div_pos (D.envelope_pos ξ) (D.pos ξ)).le,div_mul_div_cancel₀ (D.pos ξ).ne',
    div_self (D.envelope_pos ξ).ne',Real.sqrt_one]

omit [CompactSpace K] in
lemma down_sq (ξ : K) : (D.down ξ)^2 = D.M ξ / D.envelope ξ :=
  Real.sq_sqrt (div_pos (D.pos ξ) (D.envelope_pos ξ)).le

omit [CompactSpace K] in
lemma up_sq (ξ : K) : (D.up ξ)^2 = D.envelope ξ / D.M ξ :=
  Real.sq_sqrt (div_pos (D.envelope_pos ξ) (D.pos ξ)).le

def P : Operator d (4*d) := repeatOp _ (fill D.up).op
def X : Operator d (4*d) := repeatOp _ (fill D.down).op

lemma P_sa : IsSelfAdjoint D.P := repeat_sa _ (fill D.up).selfAdjoint
lemma X_sa : IsSelfAdjoint D.X := repeat_sa _ (fill D.down).selfAdjoint

lemma inverse : D.P * D.X = 1 := by
  change diagonalOp (fun _ : Index (4*d) => (fill D.up).op) *
    diagonalOp (fun _ => (fill D.down).op) = 1
  rw [diagonal_mul]
  simp only [fill_inverse D.up D.down D.up_down,diagonal_one]

def Aligned (n : ℕ) (u : Direction) (a : Bool) := ∀ ξ : K, Margin n a u (D.x ξ)

namespace Aligned
variable {D} {a : Bool} {u : Direction} {s : ℝ} (h : D.Aligned n u a)
include h

omit [CompactSpace K] in
lemma regular (hs : s ∈ Icc (0:ℝ) (1/4)) (p : Draw) : D.regular n (point u s p) := by
  intro ξ
  rw [gap_apply]
  exact ((h ξ).phase _ hs _).regular

lemma coefficient (hs : s ∈ Icc (0:ℝ) (1/4)) (p : Draw) (i : Index (4*d)) (ξ : K)
    (hn : D.value n (point u s p) i ξ ≠ 0) : 0 < D.b i ξ := by
  apply lt_of_le_of_ne (D.bounds _ _).1
  intro he
  rw [value_apply _ (h.regular hs p),continuedSymbol,← he] at hn
  simp at hn

lemma reciprocal {z : ℂ} (hz : z.re = sign a) (hi : 0 < z.im)
    (hs : s ∈ Icc (0:ℝ) (1/4)) (p : Draw) (i : Index (4*d)) (ξ : K)
    (hn : D.value n (point u s p) i ξ ≠ 0) :
    slope n * s * (fill D.down ξ)^2 < (z / D.value n (point u s p) i ξ).im := by
  rw [value_apply _ (h.regular hs p),fill_mem,D.down_sq,
    show slope n * s = 0.29 * (ell n * span n * s) by unfold slope; ring]
  exact ((h ξ).phase _ hs _).reciprocal
    ⟨h.coefficient hs p i ξ hn,(D.bounds i ξ).2⟩ (D.pos ξ) ((h ξ).real_bound _ hs p) hz hi

lemma upper {z : ℂ} (hz : z.re = sign a) (hi : 0 < z.im)
    (hs : s ∈ Icc (0:ℝ) (1/4)) (p : Draw) : UpperForm z (D.op n (point u s p)) := by
  apply diagonal_upper
  intro i
  apply upperForm
  intro ξ hn
  exact lt_of_le_of_lt (mul_nonneg (mul_nonneg (slope_pos _).le hs.1) (sq_nonneg _))
    (h.reciprocal hz hi hs p i ξ hn)

lemma lower {z : ℂ} (hz : z.re = sign a) (hi : 0 < z.im)
    (hs : s ∈ Ioc (0:ℝ) (1/4)) (p : Draw) (v : RowSpace d (4*d)) :
    slope n*s*‖D.X (D.op n (point u s p) v)‖^2 ≤ (⟪D.op n (point u s p) v,z • v⟫_ℂ).im :=
  diagonal_slope (A := fun i => act K (D.value n (point u s p) i))
    (X := fun _ => (fill D.down).op)
    (fun i => act_slope _ (fun ξ hn => (h.reciprocal hz hi (Ioc_subset_Icc_self hs) p i ξ hn).le)) v

end Aligned
end Chart


lemma Response.zSign_re {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : Response H) (a : Bool) : (R.zSign a).re = sign a := by
  simp [Response.zSign,scalarSign]

def Chart.continuation {D : Chart K} {a : Bool} {u : Direction} (h : D.Aligned n u a)
    {R : Draw → Response (RowSpace d (4*d))} (hf : Fixed R)
    (he : ∀ p, D.op n (centered p) = (R p).T * (R p).T) :
    Continuation R u a D.P (slope n) where
  U := D.op n
  X := D.X
  fixed := hf
  sP := D.P_sa
  sX := D.X_sa
  inverse := D.inverse
  real := he
  analytic := fun _ hs p => D.op_analytic (h.regular hs p)
  upper := fun _ hs p => h.upper ((R 0).zSign_re a) ((R 0).zSign_pos a) hs p
  slope := fun _ hs p => h.lower ((R 0).zSign_re a) ((R 0).zSign_pos a) hs p

end StrictPolya.Residual
end
end

/-! ## Pair Price -/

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

def pairRate (n : ℕ) := 1800000000000000 * (2:ℝ)^(4*n)
def decayRate (n : ℕ) := gain / (slope n)^2

lemma gain_bound : gain ≤ 163 := by
  have h : Real.sqrt 2 ≤ 1.415 := (Real.sqrt_le_iff).mpr (by norm_num)
  unfold gain
  linarith only [h]

lemma decayRate_pos (n : ℕ) : 0 < decayRate n :=
  div_pos gain_pos (pow_pos (slope_pos _) _)

lemma decayRate_le (n : ℕ) : decayRate n * 1.08^2 ≤ pairRate n := by
  have he : slope n = 0.29 * 0.002272 * 0.0005 / (2:ℝ)^(2*n) := by
    rw [slope,ell,span,dyadic,mul_comm (2:ℕ),pow_mul,div_pow]
    ring
  rw [decayRate, he, pairRate,show 4*n = 2*n*2 by omega, pow_mul _ (2*n) 2,
    div_pow,div_div_eq_mul_div]
  apply le_trans (b := (163*1.08^2 / (0.29 * 0.002272 * 0.0005)^2) *
      ((2:ℝ)^(2*n))^2)
  · have h := mul_le_mul_of_nonneg_right gain_bound (sq_nonneg ((2:ℝ)^(2*n)))
    norm_num [div_eq_mul_inv] at h ⊢
    linarith only [h]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg ((2:ℝ)^(2*n)))

lemma abstract_nn_price {f : Draw → ℝ} {B : ℝ} {g : Draw → ℝ≥0∞}
    (hi : Integrable f) (hn : ∀ p, 0 ≤ f p)
    (h : ∫ p, f p ≤ gain * (B / (slope n)^2))
    (hb : ∀ p, ENNReal.ofReal B ≤ ENNReal.ofReal (1.08^2) * g p) :
    ∫⁻ p, ENNReal.ofReal (f p) ≤ ENNReal.ofReal (pairRate n) * ∫⁻ p, g p := by
  have hu := lintegral_mono (μ := volume) (f := fun _ : Draw => ENNReal.ofReal B)
    (g := fun p => ENNReal.ofReal (1.08^2)*g p) hb
  rw [lintegral_const,measure_univ,mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hu
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
  refine le_trans (ENNReal.ofReal_le_ofReal h) ?_
  rw [show gain * (B / (slope n)^2) = decayRate n * B by rw [decayRate]; ring,
    ENNReal.ofReal_mul (decayRate_pos n).le]
  refine le_trans (mul_le_mul_right hu _) ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (decayRate_pos n).le]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (decayRate_le n)) _

theorem chart_pair_price {K' : Set (Ambient d)} [CompactSpace K']
    {E : Operator d (4*d)} (he : FiniteEnergy E)
    {R S : Draw → Response (RowSpace d (4*d))} (hr : Fixed R) (hs : Fixed S)
    (D : Chart K) (D' : Chart K')
    (hD : ∀ p, D.op n (centered p) = (R p).T * (R p).T)
    (hD' : ∀ p, D'.op n (centered p) = (S p).T * (S p).T)
    (ha : ∀ a b, ∃ u, D.Aligned n u a ∧ D'.Aligned n u b)
    {g : Draw → ℝ≥0∞}
    (hb : ∀ p, ENNReal.ofReal (energy (D.P*E*D'.P)) ≤ ENNReal.ofReal (1.08^2)*g p) :
    ∫⁻ p, ENNReal.ofReal (joint (R p) (S p) E) ≤ ENNReal.ofReal (pairRate n) * ∫⁻ p, g p := by
  have h := pair_average he (R := R) (S := S) (P := D.P) (Q := D'.P) (slope_pos n)
    (fun a b => by
      obtain ⟨u,h₁,h₂⟩ := ha a b
      exact ⟨u, ⟨Chart.continuation h₁ hr hD⟩, ⟨Chart.continuation h₂ hs hD'⟩⟩)
  exact abstract_nn_price h.1 (fun _ => joint_nonneg _ _ _) h.2 hb

end StrictPolya.Residual
end
end
