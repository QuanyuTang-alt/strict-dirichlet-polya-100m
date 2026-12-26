/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Geometry.OuterArc
public import StrictPolya.Multipliers.Criterion
public import StrictPolya.Rows.Energy
public import StrictPolya.Rows.Shift

/-! # Dependence of the Fourier symbol on one coordinate -/

/-! ## A fixed compact region for each row -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Multipliers
open Rows Average
variable {d : ℕ} {i : Index (4*d)}


theorem signed_cont (k : Fin (4*d)) : Continuous (signedCoord k) :=
  continuous_const.mul (PiLp.continuous_apply _ _ _)

theorem remaining_cont (n : ℕ) : Continuous ((masks d).remaining n) := by
  apply continuous_finsetProd
  intro k _
  by_cases h : k.val < n
  · simp only [ite_eq_left h]
    exact (maskG_continuous _ _).comp (signed_cont k)
  simp only [ite_eq_right h]
  exact continuous_const

theorem output_sq_cont (i : Index (4*d)) :
    Continuous (fun ξ => (system d).output ξ i ^ 2) := by
  cases i with
  | none =>
    simp only [system,Masks.output_sq_none]
    exact remaining_cont _
  | some k =>
    simp only [system,Masks.output_sq]
    exact (remaining_cont _).mul ((maskH_continuous _ _).comp (signed_cont k))

/-- Masks and taper without the radial profile. -/
def factor (i : Index (4*d)) (ξ : Ambient d) := (system d).output ξ i ^ 2 * taper ξ

theorem factor_cont (i : Index (4*d)) : Continuous (factor i) :=
  (output_sq_cont _).mul (taper_continuous d)

theorem factor_bounds (i : Index (4*d)) (ξ : Ambient d) : factor i ξ ∈ Icc (0:ℝ) 1 := by
  have h := (system d).output_bounds ξ i
  exact ⟨mul_nonneg (sq_nonneg _) (taper_bounds ξ).1,
    (mul_le_of_le_one_right (sq_nonneg _) (taper_bounds ξ).2).trans (pow_le_one₀ h.1 h.2)⟩

theorem factor_out {ξ : Ambient d} (h : ξ ∉ Rows.support i) : factor i ξ = 0 :=
  le_antisymm (le_of_not_gt h) (factor_bounds i ξ).1

/-- The compact frequency set, independent of all shifts. -/
def carrier (_hd : 100000000 ≤ d) (i : Index (4*d)) := closure (Rows.support i)

variable {hd : 100000000 ≤ d} {ξ : Ambient d}

theorem in_carrier (hd : 100000000 ≤ d) (h : ξ ∈ Rows.support i) : ξ ∈ carrier hd i :=
  subset_closure h

theorem carrier_envelope (h : ξ ∈ carrier hd i) : -9.69 ≤ radialGap ξ + shiftEnvelope ξ := by
  apply closure_minimal (s := Rows.support i)
    (t := {ξ | -9.69 ≤ radialGap ξ + shiftEnvelope ξ}) _ (isClosed_le continuous_const
      ((radialGap_continuous d).add (shiftEnvelope_continuous d))) h
  intro v hv
  exact ((taper_pos_iff v).mp ((mem_support_iff _ _).mp hv).2).le

theorem carrier_radius (h : ξ ∈ carrier hd i) : ‖ξ‖ ≤ 0.708 * Real.sqrt (d:ℝ) :=
  support_radius hd ξ (carrier_envelope h)

instance carrier_compact (hd : 100000000 ≤ d) (i : Index (4*d)) : CompactSpace (carrier hd i) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0:Ambient d) (0.708 * Real.sqrt (d:ℝ))).of_isClosed_subset
    isClosed_closure
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right]
  exact carrier_radius (hd := hd) hv

lemma carrier_coord {k : Fin (4*d)} (h : ξ ∈ carrier hd (some k)) :
    lowerEdge (axis k) ≤ signedCoord k ξ := by
  apply closure_minimal (s := Rows.support (some k))
    (t := {v | lowerEdge (axis k) ≤ signedCoord k v}) _
    (isClosed_le continuous_const (signed_cont k)) h
  exact fun v hv => (support_signedCoord k v hv).1.le

lemma carrier_first {k : Fin (4*d)} (hk : firstList k = true)
    (h : ξ ∈ carrier hd (some k)) :
    signedCoord k ξ ∈ Icc (lowerEdge (axis k)) 2.4 := by
  refine ⟨carrier_coord h, ?_⟩
  apply closure_minimal (s := Rows.support (some k)) (t := {v | signedCoord k v ≤ 2.4}) _
    (isClosed_le (signed_cont k) continuous_const) h
  exact fun v hv => ((support_signedCoord k v hv).2 hk).le

lemma carrier_center (h : ξ ∈ carrier hd none) : centerTaper ξ = 1 := by
  apply closure_minimal (s := Rows.support none) (t := {v | centerTaper v = 1}) _
    (isClosed_eq (centerTaper_continuous d) continuous_const) h
  exact fun _ hv => central_taper hd hv

lemma sign_sq (k : Fin (4*d)) : Rows.sign k ^ 2 = 1 := by
  unfold Rows.sign
  split <;> norm_num

lemma sign_abs (k : Fin (4*d)) : |Rows.sign k| = 1 := by
  unfold Rows.sign
  split <;> norm_num

lemma signed_abs (k : Fin (4*d)) (ξ : Ambient d) : |signedCoord k ξ| = |ξ (axis k)| := by
  rw [signedCoord,abs_mul,sign_abs,one_mul]

lemma carrier_coord_upper {k : Fin (4*d)} (h : ξ ∈ carrier hd (some k)) :
    signedCoord k ξ ≤ 0.708 * Real.sqrt (d:ℝ) := by
  apply (le_abs_self _).trans
  rw [signed_abs, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le ξ _).trans (carrier_radius h)

def gamma (hd : 100000000 ≤ d) (i : Index (4*d)) : C(carrier hd i,ℝ) :=
  ⟨fun v => 3 * levelProfile (radialGap v.val + shiftEnvelope v.val),
   continuous_const.mul (continuous_levelProfile.comp
    (((radialGap_continuous d).add (shiftEnvelope_continuous d)).comp continuous_subtypeVal))⟩

theorem gamma_eq (v : carrier hd i) : gamma hd i v = rowMajorant v.val := by
  rw [rowMajorant,ite_eq_left (carrier_envelope v.2)]
  rfl

theorem gamma_pos (v : carrier hd i) : 0 < gamma hd i v :=
  mul_pos (by norm_num) (levelProfile_pos _)

end Multipliers
end StrictPolya
end
end

/-! ## The two families of contours used for row averaging -/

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

open Average Real

def parabola : Arc where
  a := -1
  b := 1
  le := by norm_num
  x b := b
  y b := (1-b^2)/3
  dx _ := 1
  dy b := -2*b/3
  hx := hasDerivAt_id'
  hy b := by
    simpa [neg_mul] using (((hasDerivAt_id' b).pow 2).const_sub 1).div_const 3
  hdx := continuous_const
  hdy := by fun_prop
  xa := rfl
  xb := rfl
  ya := by norm_num
  yb := by norm_num

theorem parabola_lift (s b : ℝ) :
    parabola.lift s b = (b:ℂ) + ↑(s * (1-b^2)/3 : ℝ) * Complex.I := by
  simp only [Arc.lift,parabola]
  push_cast
  ring

theorem parabola_arc (b : ℝ) : parabola.lift 1 b = parabolicArc b := by
  rw [parabola_lift,parabolicArc]
  push_cast
  ring

theorem parabola_velocity (b : ℝ) : parabola.vel 1 b = parabolicVelocity b := by
  simp only [Arc.vel,parabola,parabolicVelocity]
  push_cast
  ring

theorem parabola_weight (b : ℝ) :
    parabola.weight b = shiftKernel (parabolicArc b) * parabolicVelocity b := by
  rw [Arc.weight,parabola_arc,parabola_velocity]

theorem parabola_region {v : ℂ} (h : v ∈ parabola.region) :
    v.re ∈ Icc (-1:ℝ) 1 ∧ v.im ∈ Icc (0:ℝ) ((1-v.re^2)/3) := by
  obtain ⟨s,hs,b,hb,rfl⟩ := h
  change b ∈ Icc (-1:ℝ) 1 at hb
  rw [parabola_lift]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add]
  have hx : 0 ≤ 1-b^2 := by nlinarith [hb.1,hb.2]
  exact ⟨hb, div_nonneg (mul_nonneg hs.1 hx) (by norm_num),
    div_le_div_of_nonneg_right (mul_le_of_le_one_left hx hs.2) (by norm_num)⟩

/-- The reflected parameter keeps the orientation from −1 to 1. -/
def ellipse (a : ℝ) : Arc where
  a := 0
  b := π
  le := pi_pos.le
  x t := cos (π-t)
  y t := a * sin (π-t)
  dx t := sin (π-t)
  dy t := -a * cos (π-t)
  hx t := by
    simpa using ((hasDerivAt_id' t).const_sub π).cos
  hy t := by
    simpa using (((hasDerivAt_id' t).const_sub π).sin.const_mul a)
  hdx := by fun_prop
  hdy := by fun_prop
  xa := by simp
  xb := by simp
  ya := by simp
  yb := by simp

theorem ellipse_lift (a s t : ℝ) :
    (ellipse a).lift s t = (cos (π-t) : ℂ) + ↑(a * (s * sin (π-t))) * Complex.I := by
  simp only [Arc.lift,ellipse]
  push_cast
  ring

theorem ellipse_arc (a t : ℝ) :
    (ellipse a).lift 1 t = deformedArc a (π-t) := by
  rw [ellipse_lift,one_mul,deformedArc]

theorem ellipse_velocity (a t : ℝ) :
    (ellipse a).vel 1 t = -deformedVelocity a (π-t) := by
  simp only [Arc.vel,ellipse,deformedVelocity]
  push_cast
  ring

theorem ellipse_region {a : ℝ} {v : ℂ} (h : v ∈ (ellipse a).region) :
    v.re ∈ Icc (-1:ℝ) 1 ∧ ∃ q ∈ Icc (0:ℝ) 1, v.im = a*q := by
  obtain ⟨s,hs,t,ht,rfl⟩ := h
  change t ∈ Icc (0:ℝ) π at ht
  rw [ellipse_lift]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add]
  have hn : 0 ≤ sin (π-t) := sin_nonneg_of_nonneg_of_le_pi
    (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1)
  exact ⟨⟨neg_one_le_cos _, cos_le_one _⟩, s * sin (π-t), ⟨mul_nonneg hs.1 hn,
    (mul_le_of_le_one_left hn hs.2).trans (sin_le_one _)⟩, rfl⟩

theorem ellipse_cost {a t r : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) π) (hr : 0 < r) :
    let k := (ellipse a).weight t
    (‖k‖ + k.re) / 2 / (0.9999 * r * sin (π-t)) ≤ 100 / (0.9999*r) := by
  intro k
  have hp : π-t ∈ Ioo (0:ℝ) π := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hs := sin_pos_of_pos_of_lt_pi hp.1 hp.2
  have hk : ‖k‖ ≤ 100 * sin (π-t)^6 := by
    unfold k
    rw [Arc.weight,ellipse_arc,ellipse_velocity,mul_neg,norm_neg]
    exact deformedArc_kernel_le ha (Ioo_subset_Icc_self hp)
  have hle := pow_le_of_le_one hs.le (sin_le_one (π-t)) (by decide : 6 ≠ (0:ℕ))
  rw [mul_assoc (0.9999:ℝ) r, div_le_div_iff₀ (by positivity) (by positivity)]
  have hl : (‖k‖+k.re)/2 ≤ 100 * sin (π-t) := by linarith [Complex.re_le_norm k]
  linarith only [mul_le_mul_of_nonneg_right hl hr.le]

end Multipliers
end StrictPolya
end
end

/-! ## A contour bound for every row off the head -/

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

open Average Real

namespace Profile
variable {p : Profile K} {a : K → ℝ} {M : C(K,ℝ)}


/-- Conditions on the fixed amplitude. They allow the cutoff to
vanish even inside the compact region. -/
structure Amplitude (p : Profile K) (a : K → ℝ) (M : C(K,ℝ)) : Prop where
  bound : ∀ ξ, a ξ ∈ Icc (0:ℝ) 1
  pos : ∀ ξ, 0 < M ξ
  eq : ∀ ξ, p.amplitude ξ = ↑(a ξ / M ξ)

theorem Amplitude.symbol (h : Amplitude p a M) {w : ℂ} (hw : p.regular w) (ξ : K) :
    p.value w ξ = continuedSymbol (a ξ) (M ξ) (p.gap w ξ) := by
  rw [p.value_apply hw, h.eq]
  rfl

theorem Amplitude.active (h : Amplitude p a M) {w : ℂ} (hw : p.regular w) {ξ : K}
    (hn : p.value w ξ ≠ 0) : a ξ ∈ Ioc (0:ℝ) 1 := by
  refine ⟨lt_of_le_of_ne (h.bound ξ).1 ?_,(h.bound ξ).2⟩
  intro he
  exact hn (by simp [h.symbol hw, continuedSymbol, ← he])

theorem Amplitude.upper (h : Amplitude p a M) {w z : ℂ} {c : ℝ}
    (hz : Sector z c) (hw : ∀ ξ, -(p.gap w ξ).im ∈ Icc (0:ℝ) (2.357/2)) (ξ : K)
    (hn : p.value w ξ ≠ 0) : 0 < (z / p.value w ξ).im := by
  have hr : p.regular w := fun ξ => complexMixture_ne_zero (hw ξ)
  rw [h.symbol hr]
  exact continuedSymbol_div_im_pos (h.active hr hn).1 (h.pos ξ) (hw ξ)
    hz.upper (by linarith only [hz.pos,hz.re])

/-- Conditions on the phase and real part inside an ellipse. -/
structure Outer (p : Profile K) (M : C(K,ℝ)) (l r : ℝ) : Prop where
  axis : l ∈ Icc (0:ℝ) 1
  rate : 0 < r
  gap : ∀ b ∈ Icc (-1:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1, ∀ ξ,
    let w := p.gap ⟨b,l*q⟩ ξ
    (-w.im) ∈ Icc (0:ℝ) 0.62 ∧ r*q ≤ 0.21*(-w.im) ∧
      ∃ s, w.re ≤ s + 0.2 ∧ 3 * levelProfile s ≤ M ξ

variable {l r : ℝ}

theorem Outer.phase (h : Outer p M l r) {v : ℂ} (hv : v ∈ (ellipse l).region)
    (ξ : K) : -(p.gap v ξ).im ∈ Icc (0:ℝ) (2.357/2) := by
  obtain ⟨hb,q,hq,he⟩ := ellipse_region hv
  have hh := (h.gap v.re hb q hq ξ).1
  rw [← he] at hh
  exact ⟨hh.1,hh.2.trans (by norm_num)⟩

theorem Outer.reg (h : Outer p M l r) {v : ℂ} (hv : v ∈ (ellipse l).region) :
    p.regular v := fun ξ => complexMixture_ne_zero (h.phase hv ξ)

theorem Outer.on_arc (h : Outer p M l r) (ha : Amplitude p a M)
    {z : ℂ} {c : ℝ} (hz : Sector z c) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) π) (ξ : K)
    (hn : p.value ((ellipse l).lift 1 t) ξ ≠ 0) :
    c * (0.9999 * r * sin (π-t)) ≤ (z / p.value ((ellipse l).lift 1 t) ξ).im := by
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.2) (sub_lt_self _ ht.1)
  have he : (ellipse l).lift 1 t = ⟨cos (π-t),l * sin (π-t)⟩ := by
    rw [ellipse_arc]
    apply Complex.ext <;> simp only [deformedArc, Complex.add_re, Complex.add_im,
      Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re,
      neg_zero, add_zero, zero_add]
  have hreg := h.reg ((ellipse l).mem_arc (Ioo_subset_Icc_self ht))
  have hpos := ha.active hreg hn
  rw [ha.symbol hreg,he]
  obtain ⟨hθ,hr,s,h1,h2⟩ := h.gap _ ⟨neg_one_le_cos _,cos_le_one _⟩ _
    ⟨hs.le,sin_le_one _⟩ ξ
  have hp : 0.9999*c ≤ z.re := by linarith only [hz.upper,hz.re]
  have hc := hz.pos
  have hu := h.rate
  have hx : 0 ≤ z.re := (by positivity : 0 ≤ 0.9999*c).trans hp
  apply le_trans _ (offHead_symbol_div_im hθ h1 h2 hpos hz.upper.le hx)
  rw [show c * (0.9999 * r * sin (π-t)) = 0.9999*c * (r * sin (π-t)) by ring]
  exact mul_le_mul hp hr (by positivity) hx

theorem Outer.control (h : Outer p M l r) (ha : Amplitude p a M) {W : ℝ}
    (hw : 100 / (0.9999 * r) ≤ W) :
    Control p (ellipse l) (fun _ => ContinuousMap.const K (W/π)) (ContinuousMap.const K W) := by
  refine ⟨fun _ hv => h.reg hv,fun _ _ hz _ hv => ha.upper hz (h.phase hv),
    ?_,intervalIntegrable_const,?_⟩
  · intro z c hz t ht
    change t ∈ Ioo (0:ℝ) π at ht
    have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.2) (sub_lt_self _ ht.1)
    have hr := h.rate
    let D := 0.9999 * r * sin (π-t)
    have hd : 0 < D := by unfold D; positivity
    refine ⟨ContinuousMap.const K D⁻¹,fun _ => inv_nonneg.mpr hd.le,?_,?_⟩
    · intro ξ hn
      rw [ContinuousMap.const_apply, le_inv_mul_iff₀ hd, mul_comm D]
      exact h.on_arc ha hz ht ξ hn
    intro ξ
    have hcost := (ellipse_cost h.axis ht hr).trans hw
    rw [ContinuousMap.const_apply, ContinuousMap.const_apply, ← div_eq_mul_inv, div_right_comm]
    exact div_le_div_of_nonneg_right hcost pi_pos.le
  intro ξ
  change (∫ _ in (0:ℝ)..π, W/π) ≤ W
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_div_cancel₀ _ pi_pos.ne']

theorem Outer.criterion (h : Outer p M l r) (ha : Amplitude p a M) (hx : p.RealAxis)
    {W : ℝ} (hw : 100 / (0.9999*r) ≤ W) :
    (p.family hx).Criterion (actR K (ContinuousMap.const K W)) :=
  (h.control ha hw).criterion hx

end Profile
end Multipliers
end StrictPolya
end
end

/-! ## The operator weight on a head row -/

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

open Average Real

namespace Profile
variable {p : Profile K} {a : K → ℝ} {M : C(K,ℝ)}


/-- Geometric data on a compact part of a head row. The real, unlowered
gap S is kept separate from the continued, lowered argument of p. -/
structure Head (p : Profile K) (M : C(K,ℝ)) where
  t : ℝ
  T : ℝ
  c : ℝ
  e : ℝ
  x : C(K,ℝ)
  S : ℝ → K → ℝ
  data : HeadData t T c
  residual : e ∈ Icc (-0.00025:ℝ) 0.00025
  coord : ∀ ξ, x ξ ∈ Icc c 2.4
  majorant : ∀ ξ, 0 < M ξ
  cont : Continuous (Function.uncurry S)
  phase : ∀ v ∈ parabola.region, ∀ ξ,
    -(p.gap v ξ).im = 2 * (t*v.im) * (x ξ + t*v.re + e)
  real : ∀ b ∈ Icc (-1:ℝ) 1, ∀ ξ,
    (p.gap (parabolicArc b) ξ).re ≤ S b ξ + parabolicHeight t b ^ 2

namespace Head
variable (h : Head p M)

def density (b : ℝ) (ξ : K) :=
  1 / widthRatio h.t * (parabolicWeight b * parabolicProfile h.t b (h.x ξ) (h.S b ξ) /
    ((h.x ξ+h.t*b+h.e)*M ξ))

def divisor (b : ℝ) (ξ : K) :=
  0.9999 * (2 * parabolicHeight h.t b * (h.x ξ+h.t*b+h.e)) * M ξ /
    parabolicProfile h.t b (h.x ξ) (h.S b ξ)

lemma translated (ξ : K) {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) :
    0 < h.x ξ + h.t*b + h.e :=
  h.data.translated_pos (h.coord ξ).1 hb h.residual.1

lemma divisor_pos {b : ℝ} (hb : b ∈ Ioo (-1:ℝ) 1) (ξ : K) : 0 < h.divisor b ξ := by
  have hc := Ioo_subset_Icc_self hb
  have h1 : 0 < 1-b^2 := by nlinarith only [hb.1,hb.2]
  have ht := h.data.pos
  have hp := h.data.profile_pos (h.coord ξ) hc (h.S b ξ)
  have hx := h.translated ξ hc
  have hm := h.majorant ξ
  unfold divisor parabolicHeight
  positivity

lemma profile_continuous :
    ContinuousOn (fun u : ℝ × K => parabolicProfile h.t u.1 (h.x u.2) (h.S u.1 u.2))
      (Icc (-1:ℝ) 1 ×ˢ univ) := by
  have hc : Continuous (fun u : ℝ × K => h.x u.2) := h.x.continuous.comp continuous_snd
  have hu := parabolicCoeff_continuous (s := Icc (-1:ℝ) 1 ×ˢ univ) 0.35 h.t
    continuous_fst.continuousOn hc.continuousOn
  have hv := parabolicCoeff_continuous (s := Icc (-1:ℝ) 1 ×ˢ univ) 2 h.t
    continuous_fst.continuousOn hc.continuousOn
  have hs : Continuous (fun u : ℝ × K => h.S u.1 u.2) := h.cont
  have hf (k : ℝ) := Real.continuous_exp.comp ((continuous_const (y := k)).mul hs)
  have h1 := ((continuousOn_const (c := (0.938:ℝ))).mul hu).mul (hf (-0.35)).continuousOn
  have h2 := ((continuousOn_const (c := (0.062:ℝ))).mul hv).mul (hf (-2)).continuousOn
  refine (h1.add h2).inv₀ ?_
  intro u hu'
  dsimp only [Pi.mul_apply,Pi.add_apply, Function.comp_apply]
  have h1 := h.data.coeff_slow (h.coord u.2) hu'.1
  have h2 := h.data.coeff_fast (h.coord u.2) hu'.1
  positivity

lemma density_continuous : ContinuousOn (Function.uncurry h.density)
    (Icc (-1:ℝ) 1 ×ˢ univ) := by
  have hf : Continuous (fun u : ℝ × K => (h.x u.2 + h.t*u.1 + h.e)*M u.2) := by fun_prop
  exact continuousOn_const.mul (((parabolicWeight_continuous.comp continuous_fst).continuousOn.mul
    h.profile_continuous).div hf.continuousOn (fun u hu =>
      (mul_pos (h.translated u.2 hu.1) (h.majorant _)).ne'))

omit [CompactSpace K] in
lemma continuous_slice {f : ℝ → K → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc (-1:ℝ) 1 ×ˢ univ))
    {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) : Continuous (f b) :=
  continuousOn_univ.mp (hf.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hx => ⟨hb,hx⟩)

lemma divisor_continuous {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) : Continuous (h.divisor b) := by
  have hp : Continuous (fun ξ => parabolicProfile h.t b (h.x ξ) (h.S b ξ)) :=
    continuous_slice (f := fun s ξ => parabolicProfile h.t s (h.x ξ) (h.S s ξ))
      h.profile_continuous hb
  unfold divisor
  have hc : Continuous (fun ξ => 0.9999 * (2 * parabolicHeight h.t b *
      (h.x ξ+h.t*b+h.e)) * M ξ) := by fun_prop
  exact hc.div hp (fun ξ => (h.data.profile_pos (h.coord ξ) hb _).ne')

def cost (b : ℝ) : C(K,ℝ) :=
  if hb : b ∈ Icc (-1:ℝ) 1 then ⟨h.density b,continuous_slice h.density_continuous hb⟩ else 0

lemma cost_eq {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (ξ : K) : h.cost b ξ = h.density b ξ := by
  rw [cost,dite_eq_left hb]
  rfl

lemma cost_continuous : ContinuousOn h.cost (Icc (-1:ℝ) 1) := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  exact h.density_continuous.congr fun u hu => h.cost_eq hu.1 u.2

lemma cost_integrable : IntervalIntegrable h.cost volume (-1) 1 :=
  h.cost_continuous.intervalIntegrable_of_Icc (by norm_num)

def weight : C(K,ℝ) := ∫ b in (-1:ℝ)..1, h.cost b

theorem weight_apply (ξ : K) :
    h.weight ξ = headWeight h.t (h.x ξ) h.e (M ξ) (fun b => h.S b ξ) := by
  refine ((ContinuousMap.evalCLM ℝ ξ).intervalIntegral_comp_comm h.cost_integrable).symm.trans ?_
  rw [headWeight, ← integral_const_mul, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun b hb => h.cost_eq hb ξ

end Head
end Profile
end Multipliers
end StrictPolya
end
end

/-! ## Conditional averaging on a head row -/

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

open Average Real

namespace Profile
variable {p : Profile K} {a : K → ℝ} {M : C(K,ℝ)}

namespace Head
variable (h : Head p M)
include h

theorem phase_range {v : ℂ} (hv : v ∈ parabola.region) (ξ : K) :
    -(p.gap v ξ).im ∈ Icc (0:ℝ) (2.357/2) := by
  obtain ⟨hb,hy⟩ := parabola_region hv
  have hh : h.t * v.im ∈ Icc (0:ℝ) (parabolicHeight h.t v.re) := by
    refine ⟨mul_nonneg h.data.pos.le hy.1, ?_⟩
    rw [parabolicHeight, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hy.2 h.data.pos.le
  exact h.data.phase_range (h.coord ξ) hb h.residual hh (h.phase v hv ξ)

lemma reg {v : ℂ} (hv : v ∈ parabola.region) : p.regular v :=
  fun ξ => complexMixture_ne_zero (h.phase_range hv ξ)

lemma im_arc {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (ξ : K) :
    -(p.gap (parabolicArc b) ξ).im =
      2 * parabolicHeight h.t b * (h.x ξ + h.t*b + h.e) := by
  have hv : parabolicArc b ∈ parabola.region := by
    rw [← parabola_arc]
    exact parabola.mem_arc hb
  rw [h.phase _ hv, ← parabola_arc, parabola_lift]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add, one_mul,
    parabolicHeight]
  ring

lemma arc_lower (ha : Amplitude p a M) {z : ℂ} {c b : ℝ} (hz : Sector z c)
    (hb : b ∈ Icc (-1:ℝ) 1) (ξ : K) (hn : p.value (parabola.lift 1 b) ξ ≠ 0) :
    c * h.divisor b ξ ≤ (z / p.value (parabola.lift 1 b) ξ).im := by
  have hr := h.reg (parabola.mem_arc hb)
  rw [ha.symbol hr,parabola_arc]
  have hh := h.data.symbol_im_lower (h.coord ξ) hb h.residual (h.im_arc hb ξ) (h.real b hb ξ)
    hz.upper.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.9999) hz.pos.le) hz.re
    (ha.active hr hn) (h.majorant ξ)
  exact le_trans (le_of_eq (by unfold divisor; ring)) hh

theorem accepts (ha : Amplitude p a M) {z : ℂ} {c b : ℝ} (hz : Sector z c)
    (hb : b ∈ Ioo (-1:ℝ) 1) :
    Accepts parabola (p.value (parabola.lift 1 b)) z c b (h.cost b) := by
  have hc := Ioo_subset_Icc_self hb
  let r : C(K,ℝ) := ⟨fun ξ => (h.divisor b ξ)⁻¹,
    (h.divisor_continuous hc).inv₀ fun ξ => (h.divisor_pos hb ξ).ne'⟩
  refine ⟨r,fun ξ => inv_nonneg.mpr (h.divisor_pos hb ξ).le,?_,?_⟩
  · intro ξ hn
    change c ≤ (h.divisor b ξ)⁻¹ * _
    rw [le_inv_mul_iff₀ (h.divisor_pos hb ξ), mul_comm]
    exact h.arc_lower ha hz hc ξ hn
  intro ξ
  rw [h.cost_eq hc,parabola_weight]
  change _ * (h.divisor b ξ)⁻¹ ≤ _
  rw [← div_eq_mul_inv]
  exact h.data.parabolic_cost_bound (h.coord ξ) hb h.residual.1 (h.majorant ξ) _

theorem control (ha : Amplitude p a M) : Control p parabola h.cost h.weight := by
  refine ⟨fun _ hv => h.reg hv, fun _ _ hz _ hv => ha.upper hz (h.phase_range hv),
    fun _ _ hz _ ht => h.accepts ha hz ht,h.cost_integrable,?_⟩
  intro ξ
  exact ((ContinuousMap.evalCLM ℝ ξ).intervalIntegral_comp_comm h.cost_integrable).le

theorem criterion (ha : Amplitude p a M) (hx : p.RealAxis) :
    (p.family hx).Criterion (actR K h.weight) :=
  (h.control ha).criterion hx

theorem weight_pos (ξ : K) : 0 < h.weight ξ := by
  rw [h.weight_apply]
  exact h.data.weight_positive (h.coord ξ) h.residual.1 (h.majorant ξ)
    (h.cont.comp (continuous_id.prodMk continuous_const)).continuousOn

theorem weight_le (ξ : K) (hu : ∀ b ∈ Icc (-1:ℝ) 1, 3 * levelProfile (h.S b ξ) ≤ M ξ) :
    h.weight ξ ≤ 2 / widthRatio h.t := by
  rw [h.weight_apply]
  exact h.data.weight_upper (h.coord ξ) h.residual.1 (h.majorant ξ)
    (h.cont.comp (continuous_id.prodMk continuous_const)).continuousOn hu

end Head
end Profile
end Multipliers
end StrictPolya
end
end

/-! ## Conditioning on all but the main shift -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Multipliers
open Rows Average
variable {d : ℕ} {i : Index (4*d)}


/-- A realization with the main variable of the indicated row set to zero. -/
structure Line {d : ℕ} (i : Index (4*d)) extends Shift d where
  center : i = none → z₀ = 0
  residual : ∀ k, i = some k →
    |ρ (axis k)| ≤ if (axis k).val < 1500 then (0.00025:ℝ) else 0

namespace Line
variable (p : Line i)

def delta (i : Index (4*d)) (b : ℝ) : Ambient d :=
  match i with
  | none => 0
  | some k => EuclideanSpace.single (axis k) (Rows.sign k * (shiftWidth d (axis k) * b))

def shift (b : ℝ) := p.ρ + delta i b

def centerShift (b : ℝ) := if i = none then b else p.z₀

lemma delta_apply (k : Fin (4*d)) (b : ℝ) :
    delta (some k) b (axis k) = Rows.sign k * (shiftWidth d (axis k) * b) :=
  PiLp.single_eq_same 2 _ _

lemma delta_other {k : Fin (4*d)} (b : ℝ) {j : Fin d} (hj : j ≠ axis k) :
    delta (some k) b j = 0 :=
  PiLp.single_eq_of_ne 2 hj _

theorem shift_bound {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (j : Fin d) :
    |p.shift b j| ≤ shiftCap d j := by
  cases i with
  | none => simpa only [shift,delta,add_zero] using p.hρ j
  | some k =>
    rw [shift,PiLp.add_apply]
    by_cases hj : j = axis k
    · subst j
      apply (abs_add_le _ _).trans
      rw [delta_apply, abs_mul, sign_abs, one_mul, abs_mul, abs_of_pos (shiftWidth_pos _ _),
        shiftCap,add_comm]
      exact add_le_add (mul_le_of_le_one_right (shiftWidth_pos _ _).le (abs_le.mpr hb))
        (p.residual k rfl)
    rw [delta_other _ hj,add_zero]
    exact p.hρ _

theorem center_bound {b : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) : |p.centerShift b| ≤ 1 := by
  unfold centerShift
  split
  · exact abs_le.mpr hb
  exact p.hz

def atShift (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) : Shift d :=
  ⟨p.hd,p.shift b,p.centerShift b,p.shift_bound hb,p.center_bound hb⟩

lemma residual_le {k : Fin (4*d)} (p : Line (some k)) :
    signedCoord k p.ρ ∈ Icc (-0.00025:ℝ) 0.00025 := by
  apply abs_le.mp
  rw [signed_abs]
  exact (p.residual k rfl).trans (by split <;> norm_num)

lemma residual_zero {k : Fin (4*d)} (p : Line (some k)) (h : 1500 ≤ (axis k).val) :
    signedCoord k p.ρ = 0 := by
  apply abs_nonpos_iff.mp
  rw [signed_abs]
  simpa only [ite_eq_right (not_lt.mpr h)] using p.residual k rfl

def raw (b : ℝ) (ξ : Ambient d) := radialGap (ξ + p.shift b)

def lowered (b : ℝ) (ξ : Ambient d) := p.raw b ξ - 0.1 * (1 + p.centerShift b) * centerTaper ξ

lemma delta_gap (k : Fin (4*d)) (b : ℝ) (ξ : Ambient d) :
    radialGap (ξ + delta (some k) b) = radialGap ξ -
      2 * shiftWidth d (axis k) * b * signedCoord k ξ - (shiftWidth d (axis k) * b)^2 := by
  rw [radialGap, radialGap, norm_add_sq_real, delta, EuclideanSpace.inner_single_right,
    EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, sq_abs, mul_pow, sign_sq]
  simp only [starRingEnd_apply,star_trivial,signedCoord]
  ring

lemma raw_axis {k : Fin (4*d)} (p : Line (some k)) (b : ℝ) (ξ : Ambient d) :
    p.raw b ξ = radialGap (ξ+p.ρ) - 2 * shiftWidth d (axis k) * b *
      (signedCoord k ξ + signedCoord k p.ρ) - (shiftWidth d (axis k) * b)^2 := by
  rw [raw,shift,← add_assoc,delta_gap]
  simp only [signedCoord, PiLp.add_apply,mul_add]

theorem raw_cont : Continuous (Function.uncurry p.raw) := by
  change Continuous (fun q : ℝ × Ambient d => p.raw q.1 q.2)
  cases i with
  | none =>
    simp only [raw,shift,delta,add_zero]
    exact (radialGap_continuous _).comp (continuous_snd.add continuous_const)
  | some k =>
    simp only [raw_axis]
    have hr := radialGap_continuous d
    have hs := signed_cont k
    fun_prop

theorem lowered_le (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) (ξ : Ambient d) :
    p.lowered b ξ ≤ p.raw b ξ := by
  apply sub_le_self
  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [(abs_le.mp (p.center_bound hb)).1]))
    (centerTaper_bounds _).1

theorem raw_le (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) (ξ : carrier p.hd i) :
    p.raw b ξ ≤ radialGap ξ.val + shiftEnvelope ξ.val :=
  radialGap_add_le (p.shift_bound hb) _

theorem profile_le (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) (ξ : carrier p.hd i) :
    3 * levelProfile (p.raw b ξ) ≤ gamma p.hd i ξ :=
  mul_le_mul_of_nonneg_left (strictMono_levelProfile.monotone (p.raw_le b hb ξ)) (by norm_num)

end Line
end Multipliers
end StrictPolya
end
end

/-! ## The bilinear square along a signed frequency coordinate -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Multipliers
open Rows Average
variable {d : ℕ} {i : Index (4*d)}

namespace Line
variable (p : Line i)


def constantPart (ξ : Ambient d) :=
  radialGap (ξ + p.ρ) - 0.1 * (1+p.z₀) * centerTaper ξ

def slope (ξ : Ambient d) := match i with
  | none => 0.1 * centerTaper ξ
  | some k => 2 * shiftWidth d (axis k) * (signedCoord k ξ + signedCoord k p.ρ)

def curvature (i : Index (4*d)) := match i with
  | none => (0:ℝ)
  | some k => shiftWidth d (axis k) ^ 2

lemma constantPart_cont : Continuous p.constantPart :=
  ((radialGap_continuous d).comp (continuous_id.add continuous_const)).sub
    (continuous_const.mul (centerTaper_continuous d))

lemma slope_cont : Continuous p.slope := by
  cases i with
  | none => exact continuous_const.mul (centerTaper_continuous d)
  | some k => exact continuous_const.mul ((signed_cont k).add continuous_const)

lemma lowered_poly (b : ℝ) (ξ : Ambient d) :
    p.lowered b ξ = p.constantPart ξ - b * p.slope ξ - b^2 * curvature i := by
  cases i with
  | none =>
    simp only [lowered, raw, shift, delta, add_zero, centerShift, ite_true, constantPart,
      p.center rfl, slope, curvature]
    ring
  | some k =>
    simp only [lowered, raw_axis, centerShift, reduceCtorEq, ite_false, constantPart,
      slope, curvature]
    ring

def polynomial (z : ℂ) : C(carrier p.hd i,ℂ) :=
  complexify (carrier p.hd i) ⟨fun ξ => p.constantPart ξ, p.constantPart_cont.comp continuous_subtypeVal⟩ -
    z • complexify (carrier p.hd i) ⟨fun ξ => p.slope ξ, p.slope_cont.comp continuous_subtypeVal⟩ -
    z^2 • ContinuousMap.const (carrier p.hd i) (↑(curvature i) : ℂ)

theorem polynomial_analytic (z : ℂ) : AnalyticAt ℂ p.polynomial z := by
  unfold polynomial
  exact (analyticAt_const.sub (analyticAt_id.smul analyticAt_const)).sub
    ((analyticAt_id.pow 2).smul analyticAt_const)

theorem polynomial_apply (z : ℂ) (ξ : carrier p.hd i) :
    p.polynomial z ξ = (p.constantPart ξ:ℂ) - z * (p.slope ξ:ℂ) - z^2 * (curvature i:ℂ) := rfl

theorem polynomial_real (b : ℝ) (ξ : carrier p.hd i) :
    p.polynomial b ξ = (p.lowered b ξ:ℂ) := by
  rw [polynomial_apply,lowered_poly]
  push_cast
  rfl

theorem polynomial_re (z : ℂ) (ξ : carrier p.hd i) :
    (p.polynomial z ξ).re = p.lowered z.re ξ + curvature i * z.im ^ 2 := by
  rw [polynomial_apply,lowered_poly,sq z]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem polynomial_im (z : ℂ) (ξ : carrier p.hd i) :
    -(p.polynomial z ξ).im = z.im * (p.slope ξ + 2 * curvature i * z.re) := by
  rw [polynomial_apply,sq z]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem polynomial_axis {k : Fin (4*d)} (p : Line (some k)) (z : ℂ)
    (ξ : carrier p.hd (some k)) :
    -(p.polynomial z ξ).im = 2 * (shiftWidth d (axis k) * z.im) *
      (signedCoord k ξ + shiftWidth d (axis k) * z.re + signedCoord k p.ρ) := by
  rw [polynomial_im,slope,curvature]
  ring

theorem polynomial_center (p : Line (d := d) none) (z : ℂ)
    (ξ : carrier p.hd none) :
    -(p.polynomial z ξ).im = 0.1 * z.im := by
  rw [polynomial_im,slope,curvature,carrier_center ξ.2]
  ring

/-- Complex amplitude with arbitrary fixed mask. -/
def scaled {K : Set (Ambient d)} [CompactSpace K] (m M : C(K,ℝ)) (hm : ∀ ξ, 0 < M ξ) :
    C(K,ℂ) :=
  complexify K ⟨fun ξ => m ξ / M ξ, m.continuous.div M.continuous (fun ξ => (hm ξ).ne')⟩

def factorMap (hd : 100000000 ≤ d) (i : Index (4*d)) : C(carrier hd i,ℝ) :=
  ⟨fun ξ => factor i ξ, (factor_cont i).comp continuous_subtypeVal⟩

def profile : Profile (carrier p.hd i) where
  amplitude := scaled (factorMap p.hd i) (gamma p.hd i) (gamma_pos (hd := p.hd) (i := i))
  gap := p.polynomial
  analytic := p.polynomial_analytic

theorem amp : p.profile.Amplitude (factorMap p.hd i) (gamma p.hd i) :=
  ⟨fun ξ => factor_bounds i ξ.val,fun ξ => gamma_pos (hd := p.hd) (i := i) ξ,fun _ => rfl⟩

end Line
end Multipliers
end StrictPolya
end
end
