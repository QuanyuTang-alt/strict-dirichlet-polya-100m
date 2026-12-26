/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Average.Spectral
public import StrictPolya.Geometry.OuterArc
public import StrictPolya.Rows.Energy

/-! # Compact frequency support and conditional averaging -/

/-! ## Multipliers supported in a compact frequency region

Continuous functions on that region are extended by zero, with no
continuity condition imposed across its boundary. The extension and
the resulting multiplication operator are complex linear and bounded.
-/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Multipliers
open Rows
variable {d : ℕ} {K : Set (Ambient d)} [CompactSpace K]


theorem compact (K : Set (Ambient d)) [CompactSpace K] : IsCompact K :=
  isCompact_iff_compactSpace.mpr inferInstance

variable {E : Type} [NormedAddCommGroup E]

/-- Pointwise extension by zero. -/
def extend (f : C(K,E)) (ξ : Ambient d) : E := if h : ξ ∈ K then f ⟨ξ,h⟩ else 0

omit [CompactSpace K] in
lemma extend_mem (f : C(K,E)) {ξ : Ambient d} (h : ξ ∈ K) : extend f ξ = f ⟨ξ,h⟩ :=
  dite_eq_left h

omit [CompactSpace K] in
@[simp] lemma extend_coe (f : C(K,E)) (ξ : K) : extend f ξ = f ξ := extend_mem f ξ.2

omit [CompactSpace K] in
lemma extend_out (f : C(K,E)) {ξ : Ambient d} (h : ξ ∉ K) : extend f ξ = 0 := dite_eq_right h

lemma extend_measurable [MeasurableSpace E] [BorelSpace E] (f : C(K,E)) :
    Measurable (extend f) :=
  f.continuous.measurable.dite (g := fun _ => 0) measurable_const (compact K).measurableSet

lemma extend_norm (f : C(K,E)) (ξ : Ambient d) : ‖extend f ξ‖ ≤ ‖f‖ := by
  by_cases h : ξ ∈ K
  · rw [extend_mem f h]
    exact f.norm_coe_le_norm _
  rw [extend_out f h, norm_zero]
  exact norm_nonneg _

lemma extend_memLp (f : C(K,ℂ)) : MemLp (extend f) ⊤ (angularFrequencyMeasure d) :=
  memLp_top_of_bound (extend_measurable f).aestronglyMeasurable ‖f‖
    (Eventually.of_forall (extend_norm f))

def symbol (f : C(K,ℂ)) : Lp ℂ ⊤ (angularFrequencyMeasure d) := (extend_memLp f).toLp _

theorem symbol_ae (f : C(K,ℂ)) :
    (symbol f : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] extend f :=
  (extend_memLp f).coeFn_toLp

theorem symbol_add (f g : C(K,ℂ)) : symbol (f+g) = symbol f + symbol g := by
  apply Lp.ext
  filter_upwards [symbol_ae (f+g), symbol_ae f, symbol_ae g, Lp.coeFn_add (symbol f) (symbol g)]
    with ξ hs hf hg he
  rw [hs, he, Pi.add_apply, hf, hg]
  by_cases h : ξ ∈ K <;> simp [extend,h]

theorem symbol_smul (c : ℂ) (f : C(K,ℂ)) : symbol (c • f) = c • symbol f := by
  apply Lp.ext
  filter_upwards [symbol_ae (c • f), symbol_ae f, Lp.coeFn_smul c (symbol f)]
    with ξ hs hf he
  rw [hs, he, Pi.smul_apply, hf]
  by_cases h : ξ ∈ K <;> simp [extend,h]

def toSymbol (K : Set (Ambient d)) [CompactSpace K] :
    C(K,ℂ) →L[ℂ] Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  ({ toFun := symbol
     map_add' := symbol_add
     map_smul' := symbol_smul } : C(K,ℂ) →ₗ[ℂ] Lp ℂ ⊤ (angularFrequencyMeasure d)).mkContinuous
    1 (fun f => by
      rw [one_mul]
      apply Lp.norm_le_of_ae_bound_top (norm_nonneg f)
      filter_upwards [symbol_ae f] with ξ he
      change ‖symbol f ξ‖ ≤ _
      rw [he]
      exact extend_norm f ξ)

/-- The complex-linear multiplication operator on the full Fourier side. -/
def act (K : Set (Ambient d)) [CompactSpace K] : C(K,ℂ) →L[ℂ] ScalarOp d :=
  (boundedMultiplierComplexMap (angularFrequencyMeasure d)).comp (toSymbol K)

theorem act_ae (f : C(K,ℂ)) (x : Frequency d) :
    (act K f x : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => extend f ξ * x ξ := by
  filter_upwards [symbol_ae f, boundedMultiplier_coeFn _ (symbol f) x] with ξ he hv
  exact hv.trans (congrArg (· * x ξ) he)

theorem act_mul (f g : C(K,ℂ)) : act K (f*g) = act K f * act K g := by
  ext x
  filter_upwards [act_ae (f*g) x, act_ae f (act K g x), act_ae g x] with ξ he h h'
  change act K (f*g) x ξ = act K f (act K g x) ξ
  rw [he,h,h']
  by_cases hx : ξ ∈ K <;> simp [extend,hx,mul_assoc]

theorem act_eq {f : C(K,ℂ)} {b : RealSymbol d} (h : ∀ ξ, extend f ξ = (b ξ:ℂ)) :
    act K f = b.op := by
  ext x
  filter_upwards [act_ae f x, b.coeFn x] with ξ he hb
  exact he.trans ((congrArg (· * x ξ) (h ξ)).trans hb.symm)

theorem act_bound {f : C(K,ℂ)} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ ξ, ‖f ξ‖ ≤ c) :
    ‖act K f‖ ≤ c := by
  apply boundedMultiplier_norm_le _ (symbol f) hc
  filter_upwards [symbol_ae f] with ξ h
  rw [h]
  by_cases he : ξ ∈ K
  · rw [extend_mem _ he]
    exact hf _
  rwa [extend_out _ he, norm_zero]

end Multipliers
end StrictPolya
end
end

/-! ## Passing pointwise sector bounds to quadratic forms -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Multipliers
open Rows
variable {d : ℕ} {K : Set (Ambient d)} [CompactSpace K]

open Average

lemma re_mul (a x : ℂ) : (⟪x,a*x⟫_ℂ).re = a.re * ‖x‖^2 := by
  rw [← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

lemma im_mul (a x : ℂ) : (⟪x,a*x⟫_ℂ).im = a.im * ‖x‖^2 := by
  rw [← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

lemma im_div_mul (a z y : ℂ) : (⟪a*y,z*y⟫_ℂ).im = (z/a).im * ‖a*y‖^2 := by
  by_cases h : a = 0
  · simp [h]
  rw [← im_mul, ← mul_assoc, div_mul_cancel₀ _ h]

lemma scalar_reciprocal {a z w : ℂ} (hw : 0 ≤ w.re)
    (h : a ≠ 0 → 1 ≤ w.re * (z/a).im) (x y : ℂ) :
    2 * (⟪x,a*y⟫_ℂ).re ≤ (⟪x,w*x⟫_ℂ).re + (⟪a*y,z*y⟫_ℂ).im := by
  rw [re_mul, im_div_mul]
  by_cases ha : a = 0
  · simpa [ha] using (mul_nonneg hw (sq_nonneg ‖x‖))
  have hp : 0 < w.re := lt_of_le_of_ne hw (by
    intro he
    have ht := h ha
    rw [← he,zero_mul] at ht
    linarith)
  have he := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x (a*y))
  apply (mul_le_mul_iff_right₀ hp).mp
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    hw).trans (by nlinarith only [sq_nonneg (w.re * ‖x‖ - ‖a*y‖),
      mul_le_mul_of_nonneg_right (h ha) (sq_nonneg ‖a*y‖)])

lemma re_inner (x y : Frequency d) : (⟪x,y⟫_ℂ).re =
    ∫ ξ, (⟪x ξ,y ξ⟫_ℂ).re ∂angularFrequencyMeasure d := by
  rw [L2.inner_def]
  exact (integral_re (L2.integrable_inner (𝕜 := ℂ) x y)).symm

lemma im_inner (x y : Frequency d) : (⟪x,y⟫_ℂ).im =
    ∫ ξ, (⟪x ξ,y ξ⟫_ℂ).im ∂angularFrequencyMeasure d := by
  rw [L2.inner_def]
  exact (integral_im (L2.integrable_inner (𝕜 := ℂ) x y)).symm

theorem form_nonneg {f : C(K,ℂ)} (h : ∀ ξ, 0 ≤ (f ξ).re) (x : Frequency d) :
    0 ≤ (⟪x,act K f x⟫_ℂ).re := by
  rw [re_inner]
  apply integral_nonneg_of_ae
  filter_upwards [act_ae f x] with ξ he
  rw [he,re_mul]
  apply mul_nonneg _ (sq_nonneg _)
  by_cases hk : ξ ∈ K
  · rw [extend_mem f hk]
    exact h _
  simp [extend_out f hk]

theorem upperForm {f : C(K,ℂ)} {z : ℂ}
    (h : ∀ ξ, f ξ ≠ 0 → 0 < (z / f ξ).im) : UpperForm z (act K f) := by
  intro x hx
  let U := act K f
  have he : (fun ξ => (⟪U x ξ,(z • x : Frequency d) ξ⟫_ℂ).im) =ᵐ[angularFrequencyMeasure d]
      (fun ξ => (z / extend f ξ).im * ‖U x ξ‖^2) := by
    filter_upwards [act_ae f x,Lp.coeFn_smul z x] with ξ h1 h2
    simp only [U,h1,h2,Pi.smul_apply,smul_eq_mul,im_div_mul]
  have hn (ξ : Ambient d) (hξ : extend f ξ ≠ 0) : 0 < (z / extend f ξ).im := by
    by_cases hk : ξ ∈ K
    · rw [extend_mem _ hk] at hξ ⊢
      exact h _ hξ
    exact (hξ (extend_out _ hk)).elim
  have hp : 0 ≤ᵐ[angularFrequencyMeasure d] (fun ξ => (⟪U x ξ,(z • x : Frequency d) ξ⟫_ℂ).im) := by
    filter_upwards [he] with ξ ht
    change 0 ≤ _
    rw [ht]
    by_cases hξ : extend f ξ = 0
    · simp [hξ]
    exact mul_nonneg (hn ξ hξ).le (sq_nonneg _)
  rw [im_inner]
  refine lt_of_le_of_ne (integral_nonneg_of_ae hp) ?_
  intro hh
  apply hx
  have hi := (L2.integrable_inner (𝕜 := ℂ) (U x) (z • x)).im
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp hh.symm
  apply Lp.ext
  filter_upwards [hz,he,act_ae f x,Lp.coeFn_zero ℂ 2 (angularFrequencyMeasure d)]
    with ξ hz' he' hf h0
  change U x ξ = _
  rw [h0]
  change U x ξ = 0
  by_cases hn' : extend f ξ = 0
  · simp [U,hf,hn']
  have hs : (z / extend f ξ).im * ‖U x ξ‖^2 = 0 := he'.symm.trans hz'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hs).resolve_left (hn ξ hn').ne'))

theorem reciprocalBound {f w : C(K,ℂ)} {z : ℂ}
    (hw : ∀ ξ, 0 ≤ (w ξ).re)
    (h : ∀ ξ, f ξ ≠ 0 → 1 ≤ (w ξ).re * (z / f ξ).im) (x : Frequency d) :
    ReciprocalBound z (act K f) x (⟪x,act K w x⟫_ℂ).re := by
  intro y
  rw [re_inner, re_inner, im_inner, ← integral_const_mul]
  refine le_trans ?_ (integral_add
    (L2.integrable_inner (𝕜 := ℂ) x (act K w x)).re
    (L2.integrable_inner (𝕜 := ℂ) (act K f y) (z • y)).im).le
  apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℂ) x (act K f y)).re.const_mul _)
    ((L2.integrable_inner (𝕜 := ℂ) x (act K w x)).re.add
      (L2.integrable_inner (𝕜 := ℂ) (act K f y) (z • y)).im)
  filter_upwards [act_ae f y, act_ae w x, Lp.coeFn_smul z y] with ξ hf hw' hz
  simp only [Pi.add_apply, RCLike.re_to_complex, RCLike.im_to_complex, hf,hw',hz,Pi.smul_apply,smul_eq_mul]
  by_cases hk : ξ ∈ K
  · rw [extend_mem _ hk,extend_mem _ hk]
    exact scalar_reciprocal (hw _) (h _) _ _
  simp [extend_out _ hk]

end Multipliers
end StrictPolya
end
end

/-! ## Analytic continuation with compact frequency support

Evaluating analytic Banach algebra expressions on a compact region
gives the scalar continuation everywhere, including the boundary.
-/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Multipliers
open Rows
variable {d : ℕ} {K : Set (Ambient d)} [CompactSpace K]


section Algebra
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

lemma exp_apply (f : C(X,ℂ)) (x : X) : NormedSpace.exp f x = Complex.exp (f x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
    (ContinuousMap.evalCLM ℂ x).continuous f

omit [CompactSpace X] in
lemma inverse_apply (f : C(X,ℂ)) (h : ∀ x, f x ≠ 0) (x : X) :
    Ring.inverse f x = (f x)⁻¹ := by
  have hu := f.isUnit_iff_forall_isUnit.mpr (fun x => isUnit_iff_ne_zero.mpr (h x))
  apply eq_inv_of_mul_eq_one_left
  exact congrArg (fun g : C(X,ℂ) => g x) (Ring.inverse_mul_cancel f hu)

/-- The denominator in the algebra of continuous functions. -/
def denom (f : C(X,ℂ)) : C(X,ℂ) :=
  (↑(0.938:ℝ):ℂ) • NormedSpace.exp ((-↑(0.35:ℝ):ℂ) • f) +
  (↑(0.062:ℝ):ℂ) • NormedSpace.exp ((-↑(2:ℝ):ℂ) • f)

theorem denom_apply (f : C(X,ℂ)) (x : X) : denom f x = complexMixture (f x) := by
  simp only [denom, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    exp_apply, complexMixture, continuedTerm]

def continued (m f : C(X,ℂ)) : C(X,ℂ) := m * Ring.inverse (denom f)

theorem continued_apply (m f : C(X,ℂ)) (h : ∀ x, complexMixture (f x) ≠ 0) (x : X) :
    continued m f x = m x * continuedProfile (f x) := by
  have hu (x : X) : denom f x ≠ 0 := by rw [denom_apply]; exact h x
  rw [continued, _root_.mul_apply, inverse_apply _ hu, denom_apply, continuedProfile]

theorem denom_analytic {f : ℂ → C(X,ℂ)} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => denom (f z)) w := by
  have hh (σ : ℝ) : AnalyticAt ℂ (fun z => NormedSpace.exp ((-↑σ:ℂ) • f z)) w :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp
      ((analyticAt_const (v := (-↑σ:ℂ))).smul hf)
  exact ((analyticAt_const (v := (↑(0.938:ℝ):ℂ))).smul (hh 0.35)).add
    ((analyticAt_const (v := (↑(0.062:ℝ):ℂ))).smul (hh 2))

theorem continued_analytic (m : C(X,ℂ)) {f : ℂ → C(X,ℂ)} {w : ℂ} (hf : AnalyticAt ℂ f w)
    (h : ∀ x, complexMixture (f w x) ≠ 0) :
    AnalyticAt ℂ (fun z => continued m (f z)) w := by
  have hu : IsUnit (denom (f w)) := by
    rw [ContinuousMap.isUnit_iff_forall_isUnit]
    intro x
    rw [denom_apply, isUnit_iff_ne_zero]
    exact h x
  exact (analyticAt_const (v := m)).mul
    ((analyticAt_inverse (𝕜 := ℂ) hu.unit).comp_of_eq (denom_analytic hf) rfl)

end Algebra

/-- A compactly supported symbol with a fixed amplitude and an analytic argument. -/
structure Profile (K : Set (Ambient d)) [CompactSpace K] where
  amplitude : C(K,ℂ)
  gap : ℂ → C(K,ℂ)
  analytic : ∀ w, AnalyticAt ℂ gap w

namespace Profile
variable (p : Profile K)

/-- The set on which the reciprocal is regular, uniformly on K. -/
def regular (w : ℂ) : Prop := ∀ ξ, complexMixture (p.gap w ξ) ≠ 0

def value (w : ℂ) : C(K,ℂ) := continued p.amplitude (p.gap w)
def op (w : ℂ) := act K (p.value w)
def sym (w : ℂ) := symbol (p.value w)

theorem value_apply {w : ℂ} (hw : p.regular w) (ξ : K) :
    p.value w ξ = p.amplitude ξ * continuedProfile (p.gap w ξ) :=
  continued_apply _ _ hw _

theorem value_analytic {w : ℂ} (hw : p.regular w) : AnalyticAt ℂ p.value w :=
  continued_analytic _ (p.analytic w) hw

theorem op_analytic {w : ℂ} (hw : p.regular w) : AnalyticAt ℂ p.op w :=
  ((act K).analyticAt _).comp (p.value_analytic hw)

theorem sym_analytic {w : ℂ} (hw : p.regular w) : AnalyticAt ℂ p.sym w :=
  ((toSymbol K).analyticAt _).comp (p.value_analytic hw)

end Profile
end Multipliers
end StrictPolya
end
end

/-! ## Real multipliers, square roots and averaged weights -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Multipliers
open Rows
variable {d : ℕ} {K : Set (Ambient d)} [CompactSpace K]

open Average

def complexify (K : Set (Ambient d)) : C(K,ℝ) →L[ℝ] C(K,ℂ) :=
  (ContinuousLinearMap.compLeftContinuous ℝ K) Complex.ofRealCLM

omit [CompactSpace K] in
@[simp] theorem complexify_apply (f : C(K,ℝ)) (ξ : K) : complexify K f ξ = (f ξ : ℂ) := rfl

def actR (K : Set (Ambient d)) [CompactSpace K] : C(K,ℝ) →L[ℝ] ScalarOp d :=
  ((act K).restrictScalars ℝ).comp (complexify K)

def realSymbol (f : C(K,ℝ)) : RealSymbol d where
  val := extend f
  meas := extend_measurable f
  bound := ⟨‖f‖, fun ξ => by rw [← Real.norm_eq_abs]; exact extend_norm f ξ⟩

theorem actR_eq (f : C(K,ℝ)) : actR K f = (realSymbol f).op := by
  apply act_eq
  intro ξ
  change extend (complexify K f) ξ = ↑(extend f ξ : ℝ)
  by_cases h : ξ ∈ K <;> simp [extend,h]

theorem actR_sa (f : C(K,ℝ)) : IsSelfAdjoint (actR K f) := by
  rw [actR_eq]
  exact RealSymbol.selfAdjoint _

theorem actR_nonneg {g : C(K,ℝ)} (hg : ∀ ξ, 0 ≤ g ξ) (x : Frequency d) :
    0 ≤ (⟪x,actR K g x⟫_ℂ).re := form_nonneg (f := complexify K g) (fun ξ => hg ξ) x

/-- Diagonal scalar matrix element of a real multiplier. -/
def qform (x : Frequency d) : C(K,ℝ) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ (Frequency d) x)).restrictScalars ℝ).comp (actR K))

theorem qform_apply (x : Frequency d) (g : C(K,ℝ)) :
    qform x g = (⟪x,actR K g x⟫_ℂ).re := rfl

def realRoot (K : Set (Ambient d)) (f : C(K,ℂ)) : C(K,ℝ) :=
  ⟨fun ξ => Real.sqrt (f ξ).re, f.continuous.re.sqrt⟩

theorem realRoot_continuous (K : Set (Ambient d)) [CompactSpace K] :
    Continuous (realRoot K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (show Continuous (fun p : C(K,ℂ) × K => p.1 p.2) by fun_prop).re.sqrt

theorem root_sq (f : C(K,ℂ)) (h : ∀ ξ, 0 ≤ (f ξ).re ∧ (f ξ).im = 0) :
    actR K (realRoot K f) * actR K (realRoot K f) = act K f := by
  change act K (complexify K (realRoot K f)) * act K (complexify K (realRoot K f)) = _
  rw [← act_mul]
  congr 1
  ext ξ : 1
  change (Real.sqrt (f ξ).re:ℂ) * Real.sqrt (f ξ).re = f ξ
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h ξ).1]
  exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (h ξ).2)

theorem root_bound (f : C(K,ℂ)) (h : ∀ ξ, (f ξ).re ≤ 1) :
    ‖actR K (realRoot K f)‖ ≤ 1 := by
  apply act_bound (f := complexify K (realRoot K f)) zero_le_one
  intro ξ
  change ‖(Real.sqrt (f ξ).re:ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt (h ξ)).trans_eq Real.sqrt_one

namespace Profile

variable (p : Profile K)

structure RealAxis : Prop where
  reg : ∀ b ∈ Icc (-1:ℝ) 1, p.regular b
  re : ∀ b ∈ Icc (-1:ℝ) 1, ∀ ξ, (p.value b ξ).re ∈ Icc (0:ℝ) 1
  im : ∀ b ∈ Icc (-1:ℝ) 1, ∀ ξ, (p.value b ξ).im = 0

def family (h : p.RealAxis) : Family (Frequency d) where
  T b := actR K (realRoot K (p.value b))
  cont := ((actR K).continuous.comp (realRoot_continuous K)).comp_continuousOn
    (fun b hb => ((p.value_analytic (h.reg b hb)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt)
  sa := fun _ _ => actR_sa _
  bound := fun b hb => root_bound _ (fun ξ => (h.re b hb ξ).2)

theorem family_sq (h : p.RealAxis) (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) :
    (p.family h).T b * (p.family h).T b = p.op b :=
  root_sq _ (fun ξ => ⟨(h.re b hb ξ).1,h.im b hb ξ⟩)

end Profile
end Multipliers
end StrictPolya
end
end

/-! ## The pointwise multiplier criterion for conditional averaging -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Multipliers
open Rows
variable {d : ℕ} {K : Set (Ambient d)} [CompactSpace K]

open Average

theorem qform_mono {f g : C(K,ℝ)} (h : ∀ ξ, f ξ ≤ g ξ) (x : Frequency d) :
    qform x f ≤ qform x g := by
  rw [← sub_nonneg, ← map_sub]
  exact actR_nonneg (fun ξ => sub_nonneg.mpr (h ξ)) _

/-- A common range of spectral parameters covering both uses of averaging. -/
structure Sector (z : ℂ) (c : ℝ) : Prop where
  upper : 0 < z.im
  pos : 0 < c
  re : 0.9999 * c ≤ z.re - 2*z.im

theorem Sector.ne {z : ℂ} {c : ℝ} (h : Sector z c) : z ≠ 0 := by
  intro hz
  have hs := h.upper
  rw [hz,Complex.zero_im] at hs
  exact lt_irrefl _ hs

theorem edge_sector : ∀ᶠ r in 𝓝[>] 0, Sector (edge 1 r) 1 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 0.00005))] with r h h'
  change 0 < r at h
  exact ⟨edge_upper _ h, zero_lt_one, by rw [edge_re,edge_im]; nlinarith⟩

theorem point_sector {a : ℝ} (ha : 0 < a) :
    ∀ᶠ η in 𝓝[>] 0, ∀ y, a ≤ y → Sector (point y η) y := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by positivity : 0 < a / 20000))] with η h h' y hy
  exact ⟨h, ha.trans_le hy, by rw [point_re,point_im]; linarith⟩

/-- The scalar comparison on the open arc. The function r is an upper
bound on the reciprocal imaginary part, scaled by c. -/
def Accepts (Z : Arc) (f : C(K,ℂ)) (z : ℂ) (c t : ℝ) (g : C(K,ℝ)) : Prop :=
  ∃ r : C(K,ℝ), (∀ ξ, 0 ≤ r ξ) ∧
    (∀ ξ, f ξ ≠ 0 → c ≤ r ξ * (z / f ξ).im) ∧
    ∀ ξ, (‖Z.weight t‖ + (Z.weight t).re) / 2 / Real.pi * r ξ ≤ g ξ

theorem Accepts.form {Z : Arc} {f : C(K,ℂ)} {z : ℂ} {c t : ℝ} {g : C(K,ℝ)}
    (h : Accepts Z f z c t g) (hc : 0 < c) (x : Frequency d) :
    ∃ q, 0 ≤ q ∧ ReciprocalBound z (act K f) x q ∧
      (‖Z.weight t‖ + (Z.weight t).re) / 2 * q / Real.pi ≤ c⁻¹ * qform x g := by
  obtain ⟨r,hr,hi,hb⟩ := h
  have hn : ∀ ξ, 0 ≤ (c⁻¹ • r) ξ := fun ξ => mul_nonneg (inv_nonneg.mpr hc.le) (hr ξ)
  refine ⟨qform x (c⁻¹ • r),actR_nonneg hn x,?_,?_⟩
  · apply reciprocalBound (w := complexify K (c⁻¹ • r)) (fun ξ => hn ξ)
    intro ξ hξ
    change 1 ≤ c⁻¹ * r ξ * _
    rw [mul_assoc, le_inv_mul_iff₀ hc, mul_one]
    exact hi ξ hξ
  let k := (‖Z.weight t‖ + (Z.weight t).re) / 2 / Real.pi
  have hh := qform_mono (f := k • r) hb x
  rw [map_smul,smul_eq_mul] at hh ⊢
  exact le_trans (le_of_eq (show _ = c⁻¹ * (k * qform x r) by unfold k; ring))
    (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hc.le))

namespace Profile
variable {p : Profile K} {Z : Arc} {g : ℝ → C(K,ℝ)} {w : C(K,ℝ)}

structure Control (p : Profile K) (Z : Arc) (g : ℝ → C(K,ℝ)) (w : C(K,ℝ)) : Prop where
  regular : ∀ v ∈ Z.region, p.regular v
  upper : ∀ z c, Sector z c → ∀ v ∈ Z.region, ∀ ξ,
    p.value v ξ ≠ 0 → 0 < (z / p.value v ξ).im
  arc : ∀ z c, Sector z c → ∀ t ∈ Ioo Z.a Z.b,
    Accepts Z (p.value (Z.lift 1 t)) z c t (g t)
  int : IntervalIntegrable g volume Z.a Z.b
  bound : ∀ ξ, (∫ t in Z.a..Z.b, g t ξ) ≤ w ξ

theorem Control.resolvent (hc : Control p Z g w) (ha : p.RealAxis)
    {z : ℂ} {c : ℝ} (hz : Sector z c) :
    (p.family ha).Bound z (actR K w) c⁻¹ := by
  intro A hn hs x
  have hU : AnalyticOnNhd ℂ p.op Z.region := fun v hv => p.op_analytic (hc.regular v hv)
  have hu (v : ℂ) (hv : v ∈ Z.region) := upperForm (hc.upper _ _ hz v hv)
  have he : (fun b => extract ⟪x,(p.family ha).response z A b x⟫_ℂ) =ᵐ[shiftLaw]
      (fun b : ℝ => -(⟪x,rowR z A (p.op b) x⟫_ℂ).im / Real.pi) := by
    filter_upwards [ae_shiftLaw] with b hb
    rw [extract_apply, Family.response_eq _ hn.compact hs hz.upper hb,p.family_sq ha b hb]
  let L : C(K,ℝ) →L[ℝ] ℝ := c⁻¹ • qform x
  have hi : IntervalIntegrable (fun t => L (g t)) volume Z.a Z.b :=
    ⟨L.integrable_comp hc.int.1,L.integrable_comp hc.int.2⟩
  rw [integral_congr_ae he]
  apply (contour_bound hn.compact (dissipative_sa hs) hz.ne hU hu x hi
    (fun t ht => (hc.arc _ _ hz t ht).form hz.pos x)).trans
  rw [L.intervalIntegral_comp_comm hc.int]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hz.pos.le)
  apply qform_mono (g := w)
  intro ξ
  have h := (ContinuousMap.evalCLM ℝ ξ).intervalIntegral_comp_comm hc.int
  exact h.symm.trans_le (hc.bound ξ)

theorem Control.criterion (hc : Control p Z g w) (ha : p.RealAxis) :
    (p.family ha).Criterion (actR K w) := by
  constructor
  · filter_upwards [edge_sector] with r hr
    simpa only [inv_one] using hc.resolvent ha hr
  intro a ha'
  exact (point_sector ha').mono fun _ h y hy => hc.resolvent ha (h y hy)

end Profile
end Multipliers
end StrictPolya
end
end
