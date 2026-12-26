/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Heat
public import StrictPolya.Pressure.Sandwich
import Mathlib.Tactic

/-! # Radial pressure identities and midpoint overlap -/

/-! ## An exact finite-dimensional radial pressure identity -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 1600000

variable {d : ℕ} {Ω : Set (Ambient d)}

open Set

lemma half_dimension {d : ℕ} (hd : 100000000 ≤ d) : (50000000:ℝ) ≤ d / 2 := by
  have h : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  linarith

@[fun_prop] lemma continuous_D (p : ℝ) : Continuous (D p) := by unfold D; fun_prop

@[fun_prop] lemma continuous_level : Continuous level := by unfold level; fun_prop

lemma D_pos {p s : ℝ} (hp : 0 < p) (hs : s < p) : 0 < D p s :=
  sub_pos.mpr ((div_lt_one hp).mpr hs)

lemma D_nonneg {p s : ℝ} (hp : 0 < p) (hs : s ≤ p) : 0 ≤ D p s :=
  sub_nonneg.mpr ((div_le_one hp).mpr hs)

lemma D_self {p : ℝ} (hp : 0 < p) : D p p = 0 := by
  rw [D, div_self hp.ne', sub_self]

lemma D_sub {p : ℝ} (hp : 0 < p) (s : ℝ) : D p s = (p - s) / p := by
  rw [D, sub_div, div_self hp.ne']

lemma angular_gap (hd : 0 < d) (g : ℝ → ℝ) :
    (∫ ξ, g (radialGap ξ) ∂angularFrequencyMeasure d) =
      phaseDensity d * ∫ s, radialDensity ((d:ℝ)/2) (-s) * g s := by
  have h := angular_integral_radialDensity hd (fun s => g (-s))
  simp only [neg_sub] at h
  rw [← integral_neg_eq_self (fun s => radialDensity ((d:ℝ)/2) (-s) * g s) volume]
  simp only [neg_neg]
  exact h

lemma radialDensity_neg_of_lt {p s : ℝ} (hs : s < p) :
    radialDensity p (-s) = D p s ^ (p-1) := by
  rw [radialDensity, ite_eq_left (neg_lt_neg hs), neg_div, ← sub_eq_add_neg, D]

lemma radialDensity_neg_of_le {p s : ℝ} (hs : p ≤ s) :
    radialDensity p (-s) = 0 := by
  rw [radialDensity, ite_eq_right (not_lt.mpr (neg_le_neg hs))]

lemma angular_interval (hd : 0 < d) {ℓ : ℝ} (hℓ : ℓ ≤ (d:ℝ)/2)
    (g : ℝ → ℝ) (hz : ∀ s < ℓ, g s = 0) :
    (∫ ξ, g (radialGap ξ) ∂angularFrequencyMeasure d) =
      phaseDensity d * ∫ s in ℓ..(d:ℝ)/2, D ((d:ℝ)/2) s ^ ((d:ℝ)/2 - 1) * g s := by
  let p := (d:ℝ)/2
  rw [angular_gap hd, intervalIntegral.integral_of_le hℓ]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc ℓ p)
    (f := fun s => radialDensity p (-s) * g s) (by
      intro s hs
      rcases lt_or_ge s ℓ with h|h
      · rw [hz _ h, mul_zero]
      have hsp := lt_of_not_ge (fun h' => hs ⟨h,h'⟩)
      rw [radialDensity_neg_of_le hsp.le, zero_mul]), integral_Icc_eq_integral_Ioc,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs =>
    congrArg (· * g s) (radialDensity_neg_of_lt hs.2)

lemma phaseDensity_mul_D {ℓ : ℝ} (hd : 0 < d) (hℓ : ℓ ≤ (d:ℝ)/2)
    (Ω : Set (Ambient d)) :
    realVolume Ω * (phaseDensity d * D ((d:ℝ)/2) ℓ ^ ((d:ℝ)/2)) =
      weylTerm Ω ((d:ℝ)/2 - ℓ) := by
  have hp : 0 < (d:ℝ)/2 := by positivity
  rw [phaseDensity, D_sub hp, Real.div_rpow (sub_nonneg.mpr hℓ) hp.le, weylTerm]
  have h := Real.rpow_pos_of_pos hp ((d:ℝ)/2)
  field_simp

/-- Primitive on the upper side of the crossing, continued algebraically
across the lower endpoint for differentiating on the closed interval. -/
def radialPrimitive (p ℓ s : ℝ) : ℝ :=
  A p ℓ * (level (s - ℓ) - 1) + B p ℓ / 2 * (level (s - ℓ) - 1)^2

lemma radialPrimitive_eq {ℓ s : ℝ} (hs : ℓ ≤ s) (p : ℝ) :
    primitive p ℓ (level ℓ) (level s) = radialPrimitive p ℓ s := by
  rw [primitive, ramp_of_le (level_pos _) (level_le_level.mpr hs), level_div, radialPrimitive]

lemma radialPrimitive_deriv {ℓ s : ℝ} (hs : ℓ ≤ s) (p : ℝ) :
    HasDerivAt (radialPrimitive p ℓ)
      (slope p ℓ (level ℓ) (level s) * (level s / level ℓ) / M) s := by
  have hd : HasDerivAt (fun s => level (s-ℓ) - 1) (level (s-ℓ) / M) s := by
    convert ((((hasDerivAt_id s).sub_const ℓ).div_const M).exp.sub_const 1) using 1
    · rfl
    · simp only [level, id_eq]
      ring
  convert (hd.const_mul (A p ℓ)).add ((hd.pow 2).const_mul (B p ℓ/2)) using 1
  · rfl
  · rw [slope, cut_of_le (level_le_level.mpr hs),
      ramp_of_le (level_pos _) (level_le_level.mpr hs), level_div]
    norm_num
    ring


lemma freeTerm_zero {ℓ s : ℝ} (p : ℝ) (hs : s < ℓ) :
    freeTerm p ℓ (level ℓ) (level s) = 0 := by
  rw [freeTerm, slope_of_lt (level_pos _) (level_mono hs), mul_zero]

lemma freeTerm_continuous (p ℓ : ℝ) :
    Continuous (fun s => freeTerm p ℓ (level ℓ) (level s)) := by
  have he : (fun s => freeTerm p ℓ (level ℓ) (level s)) = fun s =>
      if ℓ ≤ s then (D p ℓ - D p s) * level (s - ℓ) *
        (A p ℓ + B p ℓ * (level (s - ℓ) - 1)) else 0 := by
    funext s
    split
    · rename_i h
      rw [freeTerm, logMoment_level, slope, cut_of_le (level_le_level.mpr h),
        ramp_of_le (level_pos _) (level_le_level.mpr h), level_div, mul_one]
    · rename_i h
      exact freeTerm_zero _ (lt_of_not_ge h)
  rw [he]
  exact Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id
    (fun x h => by change ℓ = x at h; subst x; simp)

lemma ramp_continuous (q : ℝ) : Continuous (ramp q) := by unfold ramp; fun_prop

lemma ramp_level_zero {ℓ s : ℝ} (hs : s < ℓ) :
    ramp (level ℓ) (level s) = 0 :=
  ramp_of_lt (level_pos _) (level_mono hs)

lemma angular_gap_integrable {g : ℝ → ℝ} (hc : Continuous g) {ℓ : ℝ}
    (hz : ∀ s < ℓ, g s = 0) :
    Integrable (fun ξ : Ambient d => g (radialGap ξ)) (angularFrequencyMeasure d) := by
  have h : Continuous (fun ξ : Ambient d => g (radialGap ξ)) :=
    hc.comp (by unfold radialGap; fun_prop)
  apply Integrable.smul_measure (μ := volume) _ ENNReal.ofReal_ne_top
  apply (h.continuousOn.integrableOn_compact
    (isCompact_closedBall 0 (√((d:ℝ)/2 - ℓ)))).integrable_of_forall_notMem_eq_zero
  intro ξ hξ
  apply hz
  exact lt_of_not_ge (fun h' => hξ (by
    rw [Metric.mem_closedBall, dist_zero_right]
    apply le_sqrt_of_sq_le
    unfold radialGap at h'
    linarith))

lemma freeTerm_integrable (p ℓ : ℝ) :
    Integrable (fun ξ : Ambient d => freeTerm p ℓ (level ℓ) (pressureSymbol ξ))
      (angularFrequencyMeasure d) :=
  angular_gap_integrable (freeTerm_continuous p ℓ) (fun _ hs => freeTerm_zero p hs)

lemma ramp_integrable (ℓ : ℝ) :
    Integrable (fun ξ : Ambient d => ramp (level ℓ) (pressureSymbol ξ))
      (angularFrequencyMeasure d) :=
  angular_gap_integrable ((ramp_continuous _).comp continuous_level)
    (fun _ hs => ramp_level_zero hs)

lemma ramp_sq_integrable (ℓ : ℝ) :
    Integrable (fun ξ : Ambient d => ramp (level ℓ) (pressureSymbol ξ)^2)
      (angularFrequencyMeasure d) :=
  angular_gap_integrable (ℓ := ℓ) (((ramp_continuous _).comp continuous_level).pow 2)
    (fun _ hs => by simp [ramp_level_zero hs])

/-- Free term combined with the quadratic deficit. -/
def radialTest (p ℓ s : ℝ) : ℝ :=
  freeTerm p ℓ (level ℓ) (level s) + C p ℓ * ramp (level ℓ) (level s)^2

lemma radialTest_continuous (p ℓ : ℝ) : Continuous (radialTest p ℓ) :=
  (freeTerm_continuous p ℓ).add
    (continuous_const.mul (((ramp_continuous _).comp continuous_level).pow 2))

lemma radialTest_zero {ℓ s : ℝ} (p : ℝ) (hs : s < ℓ) : radialTest p ℓ s = 0 := by
  simp [radialTest, freeTerm_zero p hs, ramp_level_zero hs]

lemma D_pow_deriv {p : ℝ} (hp : 1 ≤ p) (s : ℝ) :
    HasDerivAt (fun t => D p t ^ p) (-(D p s ^ (p-1))) s := by
  have hp' : 0 < p := by linarith
  have h : HasDerivAt (D p) (-(1/p)) s :=
    ((hasDerivAt_id s).div_const p).const_sub 1
  apply (h.rpow_const (p := p) (Or.inr hp)).congr_deriv
  field_simp

/-- The antiderivative has a finite value at the level and vanishes at
the origin of frequency space, where the radial variable reaches p. -/
lemma radialTest_deriv {p ℓ s : ℝ} (hp : 1 ≤ p) (hℓ : ℓ < p) (hs : ℓ ≤ s) (hs' : s < p) :
    HasDerivAt (fun t => -(D p t ^ p) * (1 + M * radialPrimitive p ℓ t))
      (D p s ^ (p - 1) * radialTest p ℓ s) s := by
  have hp' : 0 < p := by linarith
  have hD := (D_pos hp' hℓ).ne'
  have hpow : D p s ^ p = D p s ^ (p-1) * D p s := by
    rw [← Real.rpow_add_one (D_pos hp' hs').ne', sub_add_cancel]
  apply ((D_pow_deriv hp s).neg.mul
    (((radialPrimitive_deriv hs p).const_mul M).const_add 1)).congr_deriv
  change - - (D p s ^ (p-1)) * _ + -(D p s ^ p) * _ = _
  rw [hpow, radialTest, freeTerm_level hD, cut_of_le (level_le_level.mpr hs),
    radialPrimitive_eq hs, M]
  ring


lemma radialTest_integral {p ℓ : ℝ} (hp : 1 ≤ p) (hℓ : ℓ < p) :
    (∫ s in ℓ..p, D p s ^ (p - 1) * radialTest p ℓ s) = D p ℓ ^ p := by
  have hp' : 0 < p := by linarith
  have hc : Continuous (fun s => -(D p s ^ p) * (1 + M * radialPrimitive p ℓ s)) := by
    unfold radialPrimitive
    fun_prop
  have hc' := ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp
    (continuous_D p)).mul (radialTest_continuous p ℓ)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hℓ.le hc.continuousOn
    (fun _ hs => radialTest_deriv hp hℓ hs.1.le hs.2) (hc'.intervalIntegrable ℓ p)
  have hzero : radialPrimitive p ℓ ℓ = 0 := by
    have h0 : level 0 = 1 := by rw [level, zero_div, exp_zero]
    simp [radialPrimitive, h0]
  rw [hi, D_self hp', Real.zero_rpow hp'.ne', hzero]
  ring

theorem free_integral_identity (hd : 100000000 ≤ d) {ℓ : ℝ} (hℓ : |ℓ| ≤ 0.0022)
    (Ω : Set (Ambient d)) :
    let p := (d:ℝ)/2
    realVolume Ω * (∫ ξ, freeTerm p ℓ (level ℓ) (pressureSymbol ξ)
      ∂angularFrequencyMeasure d) + C p ℓ * (realVolume Ω *
      ∫ ξ, ramp (level ℓ) (pressureSymbol ξ)^2 ∂angularFrequencyMeasure d) =
      weylTerm Ω (p - ℓ) := by
  dsimp only
  let p := (d:ℝ)/2
  have hp : 50000000 ≤ p := half_dimension hd
  have hd' : 0 < d := by omega
  have hℓ' : ℓ < p := by linarith [(abs_le.mp hℓ).2]
  have h := angular_interval hd' hℓ'.le (radialTest p ℓ) (fun _ hs => radialTest_zero p hs)
  rw [radialTest_integral (by linarith : 1 ≤ p) hℓ'] at h
  change (∫ ξ, freeTerm p ℓ (level ℓ) (pressureSymbol ξ) +
    C p ℓ * ramp (level ℓ) (pressureSymbol ξ)^2 ∂angularFrequencyMeasure d) = _ at h
  rw [integral_add (freeTerm_integrable p ℓ) ((ramp_sq_integrable ℓ).const_mul _),
    integral_const_mul] at h
  rw [← phaseDensity_mul_D hd' hℓ'.le Ω, ← h]
  ring

end StrictPolya.Pressure
end
end

/-! ## Explicit radial decay and a square-mass lower bound -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

open Set
variable {d : ℕ} {Ω : Set (Ambient d)}

/-- Logarithmic comparison for a radius at most halfway to the origin. -/
lemma D_log_lower {p s : ℝ} (hp : 2 ≤ p) (hs : 0 ≤ s) (hsp : s ≤ p/2) :
    -s - 2*s^2/p ≤ log (D p s) * (p-1) := by
  have hp' : 0 < p := by linarith
  have hsp' : 0 < p-s := by linarith
  have hd := D_pos hp' (by linarith : s < p)
  have h := log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [log_inv] at h
  have h₁ : -(s/(p-s)) ≤ log (D p s) := by
    have he : (D p s)⁻¹ - 1 = s / (p-s) := by rw [D_sub hp']; field_simp; ring
    rw [he] at h
    linarith
  have h₂ : -s - 2*s^2/p ≤ -(s/(p-s))*p := by
    field_simp
    nlinarith [mul_nonneg (sq_nonneg s) (by linarith : 0 ≤ p - 2*s)]
  exact h₂.trans ((mul_le_mul_of_nonpos_left (sub_le_self p zero_le_one)
    (neg_nonpos.mpr (div_nonneg hs hsp'.le))).trans
      (mul_le_mul_of_nonneg_right h₁ (by linarith)))

/-- Lower envelope of the radial density, with a quadratic error which
is integrable against the squared truncated Gaussian. -/
lemma radial_lower {p ℓ u : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022) (hu : 0 ≤ u) :
    exp (-u) * (1 - 0.0022 - (4*u^2 + 1)/p) ≤ radialDensity p (-(ℓ + u)) := by
  have hp' : 0 < p := by linarith
  obtain ⟨hl,hr⟩ := abs_le.mp hℓ
  have hn : 0 ≤ (4*u^2+1)/p := by positivity
  rcases lt_or_ge (ℓ+u) 0 with h|h
  · rw [radialDensity_neg_of_lt (h.trans hp')]
    have he : exp (-u) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    apply (mul_le_of_le_one_right (exp_pos _).le (by linarith : 1-0.0022-(4*u^2+1)/p ≤ 1)).trans
    apply he.trans
    exact Real.one_le_rpow
      (by rw [D]; linarith [div_nonpos_of_nonpos_of_nonneg h.le hp'.le])
      (by linarith)
  rcases le_or_gt (ℓ+u) (p/2) with hsp|hsp
  · have hd := D_pos hp' (by linarith : ℓ+u < p)
    rw [radialDensity_neg_of_lt (by linarith : ℓ+u < p), Real.rpow_def_of_pos hd]
    have hsq : 2*ℓ^2 ≤ 1 := by
      have hl' : ℓ^2 ≤ (0.0022:ℝ)^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ℓ) hℓ 2
      linarith
    have hu' : 2*(ℓ+u)^2 ≤ 4*u^2 + 1 := by
      nlinarith [sq_nonneg (ℓ-u), sq_nonneg (ℓ+u), sq_nonneg (ℓ-0.0022),
        mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ ℓ + 0.0022 by linarith)]
    have he : 1 - 0.0022 - (4*u^2+1)/p ≤ exp (-0.0022 - (4*u^2+1)/p) := by
      linarith only [add_one_le_exp (-0.0022 - (4*u^2+1)/p)]
    apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp]
    apply le_trans _ (D_log_lower (by linarith : 2 ≤ p) h hsp)
    linarith only [hr, div_le_div_of_nonneg_right hu' hp'.le]
  · have hsize : p ≤ 4*u^2 + 1 := by
      nlinarith [sq_nonneg (u-1)]
    have hg := (one_le_div hp').mpr hsize
    exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (by linarith : 1 - 0.0022 - (4*u^2+1)/p ≤ 0)).trans
        (radialDensity_bounds (by linarith : 2 ≤ p) _).1

/-- Uniform decay in the excess radius over the level. -/
lemma radial_decay {p ℓ u a : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022)
    (hu : 0 ≤ u) (ha : 0 ≤ a) :
    radialDensity p (-(ℓ+a+u)) ≤ exp (-0.9999999*a) * radialDensity p (-(ℓ+u)) := by
  have hp' : 0 < p := by linarith
  rcases lt_or_ge (ℓ+a+u) p with h|h
  · have hs : ℓ + u < p := by linarith
    have hD := D_pos hp' hs
    have hD' := D_pos hp' h
    have hdiff : 0 < p-(ℓ+u) := sub_pos.mpr hs
    have he : D p (ℓ+a+u) / D p (ℓ+u) - 1 = -a / (p-(ℓ+u)) := by
      rw [D_sub hp', D_sub hp']
      field_simp
      ring
    have hlog := log_le_sub_one_of_pos (div_pos hD' hD)
    rw [he, log_div hD'.ne' hD.ne'] at hlog
    have hrate : 0.9999999 ≤ (p-1)/(p-(ℓ+u)) := by
      rw [le_div_iff₀ hdiff]
      linarith [(abs_le.mp hℓ).1]
    have hr := mul_le_mul_of_nonpos_left hrate (neg_nonpos.mpr ha)
    rw [radialDensity_neg_of_lt h, radialDensity_neg_of_lt hs, Real.rpow_def_of_pos hD',
      Real.rpow_def_of_pos hD, ← exp_add, exp_le_exp]
    have h' := mul_le_mul_of_nonneg_right hlog (by linarith : 0 ≤ p-1)
    rw [div_mul_eq_mul_div] at h'
    rw [← mul_div_assoc] at hr
    linarith only [hr,h']
  · rw [radialDensity_neg_of_le h]
    exact mul_nonneg (exp_pos _).le (radialDensity_bounds (by linarith : 2 ≤ p) _).1


/-- Shifted radial square per unit phase volume. -/
def radialMass (p ℓ : ℝ) : ℝ :=
  ∫ u in Ioi (0:ℝ), radialDensity p (-(ℓ+u)) * (level u - 1)^2

lemma radialMass_integrable {p : ℝ} (hp : 2 ≤ p) (ℓ : ℝ) :
    IntegrableOn (fun u => radialDensity p (-(ℓ+u)) * (level u - 1)^2) (Ioi 0) := by
  let f (u : ℝ) := D p (ℓ+u) ^ (p-1) * (level u - 1)^2
  have hc : Continuous f := by
    have h : 0 ≤ p-1 := by linarith
    exact ((Real.continuous_rpow_const h).comp ((continuous_D p).comp
      (continuous_const.add continuous_id))).mul ((continuous_level.sub continuous_const).pow 2)
  have hi : Integrable (Set.indicator (Ioo 0 (p-ℓ)) f) := by
    exact ((hc.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := p-ℓ))).mono_set
      Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  refine hi.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro u hu
  dsimp only
  by_cases h : ℓ+u < p
  · rw [indicator_of_mem (show u ∈ Ioo 0 (p-ℓ) from ⟨hu,by linarith⟩), radialDensity_neg_of_lt h]
  · rw [indicator_of_notMem (show u ∉ Ioo 0 (p-ℓ) from fun h' => h (by linarith [h'.2])),
      radialDensity_neg_of_le (not_lt.mp h), zero_mul]

lemma radialMass_eq (hd : 0 < d) (ℓ : ℝ) :
    (∫ ξ, ramp (level ℓ) (pressureSymbol ξ)^2 ∂angularFrequencyMeasure d) =
      phaseDensity d * radialMass ((d:ℝ)/2) ℓ := by
  let p := (d:ℝ)/2
  have h := angular_gap hd (fun s => ramp (level ℓ) (level s)^2)
  refine h.trans (congrArg (phaseDensity d * ·) ?_)
  rw [← integral_add_left_eq_self (fun s => radialDensity p (-s) * ramp (level ℓ) (level s)^2) ℓ,
    radialMass, ← integral_Ici_eq_integral_Ioi]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (0:ℝ))
     (f := fun u => radialDensity p (-(ℓ+u)) * ramp (level ℓ) (level (ℓ+u))^2)
     (by
       intro u hu
       have h' : ℓ + u < ℓ := by linarith [show u < 0 from lt_of_not_ge hu]
       rw [ramp_level_zero h', zero_pow (by decide : 2 ≠ 0), mul_zero])]
  apply setIntegral_congr_fun measurableSet_Ici
  intro u hu
  dsimp only
  have h' := level_le_level.mpr (show ℓ ≤ ℓ+u from le_add_of_nonneg_right hu)
  rw [ramp_of_le (level_pos _) h', level_div, add_sub_cancel_left]

lemma radialMass_decay {p ℓ a : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022)
    (ha : 0 ≤ a) :
    radialMass p (ℓ+a) ≤ exp (-0.9999999*a) * radialMass p ℓ := by
  have hp' : 2 ≤ p := by linarith
  rw [radialMass, radialMass, ← integral_const_mul]
  apply integral_mono_ae (radialMass_integrable hp' (ℓ+a))
    (Integrable.const_mul (radialMass_integrable hp' ℓ) _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (radial_decay hp hℓ (le_of_lt hu) ha) (sq_nonneg _)

lemma decay_to_heat (a : ℝ) :
    0.9999999 * (1 - exp (-a)) ≤ 1 - exp (-0.9999999*a) := by
  have he := convexOn_exp.2 (mem_univ (-a)) (mem_univ 0)
    (by norm_num : (0:ℝ) ≤ 0.9999999) (by norm_num : (0:ℝ) ≤ 0.0000001) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, exp_zero,
    mul_neg, ← neg_mul] at he
  linarith

end StrictPolya.Pressure
end
end

/-! ## Explicit radial square mass -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

open Set
variable {d : ℕ} {Ω : Set (Ambient d)}

/-- Limiting integrand of the squared ramp, including the exponential density. -/
def model (u : ℝ) : ℝ := exp (-u) * (level u - 1)^2

lemma model_eq (u : ℝ) :
    model u = exp ((-1/11)*u) - 2 * exp ((-6/11)*u) + exp ((-1)*u) := by
  have h₁ : (-1/11)*u = -u + (u / M + u / M) := by rw [M]; ring
  have h₂ : (-6/11)*u = -u + u / M := by rw [M]; ring
  rw [model, level, h₁, h₂, exp_add, exp_add, exp_add, neg_one_mul]
  ring

lemma model_le {u : ℝ} (hu : 0 ≤ u) : model u ≤ exp ((-1/11)*u) := by
  rw [model_eq]
  have h := exp_le_exp.mpr (show -1*u ≤ -6/11*u by linarith)
  linarith [exp_pos (-6/11*u)]

lemma model_integrable : IntegrableOn model (Ioi 0) := by
  have h₁ := integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)/11 < 0) 0
  have h₂ := integrableOn_exp_mul_Ioi (by norm_num : (-6:ℝ)/11 < 0) 0
  have h₃ := integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0) 0
  exact ((h₁.sub (Integrable.const_mul h₂ 2)).add h₃).congr_fun
    (fun u _ => (model_eq u).symm) measurableSet_Ioi

lemma model_integral : (∫ u in Ioi 0, model u) = (25:ℝ) / 3 := by
  have h₁ := integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)/11 < 0) 0
  have h₂ := integrableOn_exp_mul_Ioi (by norm_num : (-6:ℝ)/11 < 0) 0
  have h₃ := integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0) 0
  simp_rw [model_eq]
  have hsub : IntegrableOn (fun u => exp ((-1/11)*u) - 2 * exp ((-6/11)*u)) (Ioi 0) :=
    h₁.sub (Integrable.const_mul h₂ 2)
  rw [integral_add hsub h₃,
    integral_sub h₁ (Integrable.const_mul h₂ 2), integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : (-1:ℝ)/11 < 0),
    integral_exp_mul_Ioi (by norm_num : (-6:ℝ)/11 < 0),
    integral_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0)]
  norm_num

/-- Envelope for the quadratic error in the radial density. -/
def errorEnvelope (u : ℝ) : ℝ := u^2 * exp ((-1/11)*u)

lemma error_integrable : IntegrableOn errorEnvelope (Ioi 0) := by
  have ht := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 2)
    (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1/11)
  unfold errorEnvelope
  simpa only [Real.rpow_two, Real.rpow_one, neg_div] using ht

lemma error_integral : (∫ u in Ioi 0, errorEnvelope u) = (2662:ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by norm_num : (0:ℝ) < (↑(2:ℕ):ℝ)+1) (by norm_num : (0:ℝ) < 1/11)
  rw [Real.Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast] at h
  norm_num [errorEnvelope, Real.rpow_two, Nat.factorial, neg_div, neg_mul] at h ⊢
  exact h

lemma radial_integrand_lower {p ℓ u : ℝ} (hp : 50000000 ≤ p)
    (hℓ : |ℓ| ≤ 0.0022) (hu : 0 ≤ u) :
    (1 - 0.0022 - 1/p)*model u - (4/p)*errorEnvelope u ≤
      radialDensity p (-(ℓ+u)) * (level u - 1)^2 := by
  have hp' : 0 < p := by linarith
  have he : u^2 * model u ≤ errorEnvelope u :=
    mul_le_mul_of_nonneg_left (model_le hu) (sq_nonneg _)
  calc
    _ ≤ (1 - 0.0022 - 1/p)*model u - (4/p) * (u^2 * model u) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left he (by positivity)) _
    _ = exp (-u) * (1 - 0.0022 - (4*u^2+1)/p) * (level u - 1)^2 := by rw [model]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (radial_lower hp hℓ hu) (sq_nonneg _)

lemma radial_mass_lower {p ℓ : ℝ} (hp : 50000000 ≤ p) (hℓ : |ℓ| ≤ 0.0022) :
    8.314 ≤ radialMass p ℓ := by
  have hp' : 0 < p := by linarith
  have hf := Integrable.const_mul model_integrable (1 - 0.0022 - 1/p)
  have hg := Integrable.const_mul error_integrable (4/p)
  have h := integral_mono_ae (hf.sub hg) (radialMass_integrable (by linarith : 2 ≤ p) ℓ)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => radial_integrand_lower hp hℓ
      (le_of_lt hu))
  simp only [Pi.sub_apply] at h
  rw [integral_sub hf hg, integral_const_mul, integral_const_mul, model_integral,
    error_integral] at h
  apply le_trans _ h
  field_simp
  linarith

end StrictPolya.Pressure
end
end

/-! ## A midpoint bound and the free second-moment loss -/

@[expose] public section
noncomputable section
namespace StrictPolya.Pressure
open HighDimPolya Real MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 600000

variable {d : ℕ} {Ω : Set (Ambient d)}

lemma midpoint_ramp {a b c : ℝ} (hc : 0 < c) (he : a*b = c^2) :
    max (a-1) 0 * max (b-1) 0 ≤ max (c-1) 0 ^ 2 := by
  rcases le_total a 1 with ha | ha
  · rw [max_eq_right (by linarith : a-1 ≤ 0), zero_mul]
    exact sq_nonneg _
  rcases le_total b 1 with hb | hb
  · rw [max_eq_right (by linarith : b-1 ≤ 0), mul_zero]
    exact sq_nonneg _
  have hcc : 1 ≤ c := by
    nlinarith [one_le_mul_of_one_le_of_one_le ha hb]
  have ht : 2*c ≤ a+b := by
    have h : (2*c)^2 ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
    exact le_of_sq_le_sq h (by linarith)
  rw [max_eq_left (sub_nonneg.mpr ha), max_eq_left (sub_nonneg.mpr hb),
    max_eq_left (sub_nonneg.mpr hcc)]
  nlinarith

lemma midpoint_gap (η v : Ambient d) :
    radialGap (η + v) + radialGap η =
      2 * (radialGap (η + (1/2:ℝ) • v) - ‖v‖^2/4) := by
  unfold radialGap
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

lemma midpoint_symbol (ℓ : ℝ) (η v : Ambient d) :
    ramp (level ℓ) (pressureSymbol (η+v)) * ramp (level ℓ) (pressureSymbol η) ≤
      ramp (level (ℓ+‖v‖^2/4)) (pressureSymbol (η+(1/2:ℝ) • v))^2 := by
  apply midpoint_ramp (div_pos (symbol_pos _) (level_pos _))
  change (exp (radialGap (η+v)/M) / exp (ℓ/M)) * (exp (radialGap η/M) / exp (ℓ/M)) =
    (exp (radialGap (η+(1/2:ℝ) • v)/M) / exp ((ℓ+‖v‖^2/4)/M))^2
  rw [← exp_sub, ← exp_sub, ← exp_sub, ← exp_add, pow_two, ← exp_add]
  congr 1
  linear_combination (norm := ring) (1/M) * midpoint_gap η v

/-- The mass retained by a shift, with the error kept proportional to the heat loss. -/
def retained (v : Ambient d) : ℝ :=
  1 - 0.9999999 * (1 - exp (-(1/4) * ‖v‖^2))

lemma retained_lower (v : Ambient d) :
    exp (-0.9999999 * (‖v‖^2/4)) ≤ retained v := by
  unfold retained
  have h := decay_to_heat (‖v‖^2 / 4)
  rw [show -(‖v‖ ^ 2 / 4) = -(1/4)*‖v‖^2 by ring] at h
  linarith

lemma retained_nonneg (v : Ambient d) : 0 ≤ retained v :=
  (exp_pos _).le.trans (retained_lower v)

lemma translated_overlap (hd : 100000000 ≤ d) {ℓ : ℝ} (hℓ : |ℓ| ≤ 0.0022) (v : Ambient d) :
    (∫⁻ η, ENNReal.ofReal (ramp (level ℓ) (pressureSymbol (η+v)) *
      ramp (level ℓ) (pressureSymbol η)) ∂angularFrequencyMeasure d) ≤
    ENNReal.ofReal (phaseDensity d * radialMass ((d:ℝ)/2) ℓ * retained v) := by
  have hd' : 0 < d := by omega
  have hp := half_dimension hd
  refine (lintegral_mono fun η => ENNReal.ofReal_le_ofReal (midpoint_symbol ℓ η v)).trans ?_
  rw [lintegral_add_right_eq_self (fun η : Ambient d =>
    ENNReal.ofReal (ramp (level (ℓ+‖v‖^2/4)) (pressureSymbol η)^2)),
    ← ofReal_integral_eq_lintegral_ofReal (ramp_sq_integrable _) (Eventually.of_forall
      fun _ => sq_nonneg _), radialMass_eq hd']
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc, mul_comm (radialMass _ _)]
  apply mul_le_mul_of_nonneg_left _ (phaseDensity_pos hd').le
  exact (radialMass_decay hp hℓ (by positivity)).trans
    (mul_le_mul_of_nonneg_right (retained_lower v) ((by norm_num : (0:ℝ) ≤ 8.314).trans
      (radial_mass_lower hp hℓ)))

lemma retained_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Integrable (fun v => ‖domainFourierIndicator Ω v‖^2 * retained v)
      (angularFrequencyMeasure d) := by
  have h := (integrable_domainFourierIndicator_sq hs hf).sub
    ((integrable_heatLoss hs hf (show (0:ℝ) ≤ 1/4 by norm_num)).const_mul 0.9999999)
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp only [Pi.sub_apply, retained]
  ring

lemma retained_integral (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    phaseDensity d * (∫ v, ‖domainFourierIndicator Ω v‖^2 * retained v
      ∂angularFrequencyMeasure d) =
      phaseDensity d * realVolume Ω - 0.9999999 * heatLoss Ω (1/4) := by
  have he (v : Ambient d) : ‖domainFourierIndicator Ω v‖^2 * retained v =
      ‖domainFourierIndicator Ω v‖^2 -
        0.9999999 * (‖domainFourierIndicator Ω v‖^2 * (1 - exp (-(1/4) * ‖v‖^2))) := by
    unfold retained
    ring
  simp_rw [he]
  rw [integral_sub (integrable_domainFourierIndicator_sq hs hf)
    ((integrable_heatLoss hs hf (show (0:ℝ) ≤ 1/4 by norm_num)).const_mul _),
    integral_const_mul, integral_domainFourierIndicator_sq hs hf, heatLoss]
  ring

lemma overlap_integral (hd : 100000000 ≤ d) {ℓ : ℝ} (hℓ : |ℓ| ≤ 0.0022)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    (∫⁻ v, ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2) *
      (∫⁻ η, ENNReal.ofReal (ramp (level ℓ) (pressureSymbol (η+v)) *
        ramp (level ℓ) (pressureSymbol η)) ∂angularFrequencyMeasure d)
        ∂angularFrequencyMeasure d) ≤
    ENNReal.ofReal (phaseDensity d * radialMass ((d:ℝ)/2) ℓ *
      (∫ v, ‖domainFourierIndicator Ω v‖^2 * retained v ∂angularFrequencyMeasure d)) := by
  have hr : 0 ≤ radialMass ((d:ℝ)/2) ℓ :=
    (by norm_num : (0:ℝ) ≤ 8.314).trans (radial_mass_lower (half_dimension hd) hℓ)
  have hφ := mul_nonneg (phaseDensity_nonneg d) hr
  rw [ENNReal.ofReal_mul hφ, ofReal_integral_eq_lintegral_ofReal (retained_integrable hs hf)
    (Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (retained_nonneg v)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  dsimp only
  rw [ENNReal.ofReal_mul (sq_nonneg _), mul_left_comm, ← ENNReal.ofReal_mul hφ]
  exact mul_le_mul_right (translated_overlap hd hℓ v) _

theorem second_moment_loss (hd : 100000000 ≤ d) {ℓ : ℝ} (hℓ : |ℓ| ≤ 0.0022)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) {S : ℝ}
    (hS : ENNReal.ofReal S ≤
      ∫⁻ v, ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2) *
        (∫⁻ η, ENNReal.ofReal (ramp (level ℓ) (pressureSymbol (η+v)) *
          ramp (level ℓ) (pressureSymbol η)) ∂angularFrequencyMeasure d)
          ∂angularFrequencyMeasure d) :
    0.9975 * heatLoss Ω (1/4) ≤ C ((d:ℝ)/2) ℓ *
      (realVolume Ω * (∫ ξ, ramp (level ℓ) (pressureSymbol ξ)^2 ∂angularFrequencyMeasure d)
        - S) := by
  have hd' : 0 < d := by omega
  have hp := half_dimension hd
  have hr := radial_mass_lower hp hℓ
  have hc := C_lower hp hℓ
  have hi : 0 ≤ (∫ v, ‖domainFourierIndicator Ω v‖^2 * retained v
      ∂angularFrequencyMeasure d) :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg _) (retained_nonneg v)
  have h := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (mul_nonneg (phaseDensity_nonneg d) (show 0 ≤ radialMass ((d:ℝ)/2) ℓ by linarith))
      hi)).mp (hS.trans (overlap_integral hd hℓ hs hf))
  rw [mul_comm (phaseDensity _), mul_assoc, retained_integral hs hf] at h
  rw [radialMass_eq hd']
  calc
    _ ≤ (C ((d:ℝ)/2) ℓ * radialMass ((d:ℝ)/2) ℓ * 0.9999999) * heatLoss Ω (1/4) := by
      apply mul_le_mul_of_nonneg_right _ (heatLoss_nonneg Ω (by norm_num))
      nlinarith [mul_le_mul hc hr (by norm_num) (by linarith)]
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith

end StrictPolya.Pressure
end
end
