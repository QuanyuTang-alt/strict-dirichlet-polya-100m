/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-! # The scalar profile and Euclidean geometry -/

/-!
## The scalar profile in the manuscript

The definition is `f(x) = log(1 + exp(4*x))/4`. This module proves
its positivity, derivative, monotonicity, convexity, and inverse formula.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya

/-- The manuscript's scalar profile. -/
def profile (x : ℝ) : ℝ := Real.log (1 + Real.exp (4 * x)) / 4

/-- The derivative of the manuscript's scalar profile. -/
def profileSlope (x : ℝ) : ℝ := Real.exp (4 * x) / (1 + Real.exp (4 * x))

/-- The explicit inverse, used only at positive arguments. -/
def profileInverse (y : ℝ) : ℝ := Real.log (Real.exp (4 * y) - 1) / 4

/-- The function denoted by `m(y)` in the final section. -/
def profileWeight (y : ℝ) : ℝ := Real.exp (-profileInverse y)

theorem profile_pos (x : ℝ) : 0 < profile x := by
  unfold profile
  exact div_pos (Real.log_pos (by linarith [Real.exp_pos (4 * x)])) (by norm_num)

theorem profileSlope_pos (x : ℝ) : 0 < profileSlope x := by
  unfold profileSlope
  exact div_pos (Real.exp_pos _) (by positivity)

theorem profileSlope_lt_one (x : ℝ) : profileSlope x < 1 := by
  unfold profileSlope
  apply (div_lt_one (by positivity)).2
  linarith

theorem hasDerivAt_profile (x : ℝ) : HasDerivAt profile (profileSlope x) x := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (4 * t))
      (Real.exp (4 * x) * 4) x :=
    (Real.hasDerivAt_exp (4 * x)).comp x
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul 4)
  have hl := (he.const_add 1).log (show 1 + Real.exp (4 * x) ≠ 0 by positivity)
  convert hl.div_const 4 using 1
  · rfl
  · dsimp [profileSlope]
    field_simp

theorem deriv_profile (x : ℝ) : deriv profile x = profileSlope x :=
  (hasDerivAt_profile x).deriv

theorem differentiable_profile : Differentiable ℝ profile :=
  fun x => (hasDerivAt_profile x).differentiableAt

theorem continuous_profile : Continuous profile := differentiable_profile.continuous

theorem strictMono_profile : StrictMono profile := by
  apply strictMono_of_deriv_pos
  intro x
  rw [deriv_profile]
  exact profileSlope_pos x

theorem hasDerivAt_profileSlope (x : ℝ) :
    HasDerivAt profileSlope (4 * Real.exp (4 * x) / (1 + Real.exp (4 * x)) ^ 2) x := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (4 * t))
      (Real.exp (4 * x) * 4) x :=
    (Real.hasDerivAt_exp (4 * x)).comp x
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul 4)
  convert he.div (he.const_add 1) (show 1 + Real.exp (4 * x) ≠ 0 by positivity)
    using 1
  · rfl
  · ring

theorem strictMono_profileSlope : StrictMono profileSlope := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_profileSlope x).deriv]
  positivity

theorem convexOn_profile : ConvexOn ℝ Set.univ profile := by
  apply MonotoneOn.convexOn_of_deriv convex_univ continuous_profile.continuousOn
    differentiable_profile.differentiableOn
  intro x _ y _ hxy
  rw [deriv_profile, deriv_profile]
  exact strictMono_profileSlope.monotone hxy

theorem profile_profileInverse {y : ℝ} (hy : 0 < y) :
    profile (profileInverse y) = y := by
  have he : 0 < Real.exp (4 * y) - 1 := by
    have := Real.one_lt_exp_iff.mpr (show 0 < 4 * y by linarith)
    linarith
  unfold profile profileInverse
  have hm : 4 * (Real.log (Real.exp (4 * y) - 1) / 4) =
      Real.log (Real.exp (4 * y) - 1) := by ring
  rw [hm, Real.exp_log he]
  have ha : 1 + (Real.exp (4 * y) - 1) = Real.exp (4 * y) := by ring
  rw [ha, Real.log_exp]
  ring

theorem profileInverse_profile (x : ℝ) : profileInverse (profile x) = x := by
  apply strictMono_profile.injective
  rw [profile_profileInverse (profile_pos x)]

theorem profileWeight_pos (y : ℝ) : 0 < profileWeight y := Real.exp_pos _

/-- The branch of the lifted profile in equation (q) for `B ≤ 1`. See
`largeLiftedProfile` for the complementary range. -/
def smallLiftedProfile (t B s : ℝ) : ℝ := profile (t - s / B)

theorem smallLiftedProfile_pos (t B s : ℝ) : 0 < smallLiftedProfile t B s :=
  profile_pos _

theorem smallLiftedProfile_zero (t B : ℝ) : smallLiftedProfile t B 0 = profile t := by
  simp only [smallLiftedProfile, zero_div, sub_zero]

/-- The inclusive threshold is exactly `s ≤ 0`, not `s < 0`. -/
theorem smallLiftedProfile_ge_iff (t : ℝ) {B s : ℝ} (hB : 0 < B) :
    profile t ≤ smallLiftedProfile t B s ↔ s ≤ 0 := by
  unfold smallLiftedProfile
  rw [strictMono_profile.le_iff_le]
  constructor
  · intro h
    have hd : s / B ≤ 0 := by linarith
    have hm : s / B * B ≤ 0 * B := mul_le_mul_of_nonneg_right hd hB.le
    simpa only [div_mul_cancel₀ s hB.ne', zero_mul] using hm
  · intro h
    have hd : s / B ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hB.le
    linarith

/-- The supporting-line inequality needed by the first-derivative trial space. -/
theorem profile_tangent (t x : ℝ) :
    profile t + profileSlope t * (x - t) ≤ profile x := by
  rcases lt_trichotomy t x with h | h | h
  · have hs := convexOn_profile.le_slope_of_hasDerivAt (Set.mem_univ t)
      (Set.mem_univ x) h (hasDerivAt_profile t)
    rw [slope_def_field] at hs
    have hm := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    linarith
  · subst x
    simp only [sub_self, mul_zero, add_zero, le_refl]
  · have hs := convexOn_profile.slope_le_of_hasDerivAt (Set.mem_univ x)
      (Set.mem_univ t) h (hasDerivAt_profile t)
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    nlinarith

/-- The pointwise weighted tangent inequality for the small branch of (q). -/
theorem smallLiftedProfile_tangent (t : ℝ) {B : ℝ} (hB : 0 < B) (s : ℝ) :
    -profileSlope t * s ≤ B * (smallLiftedProfile t B s - profile t) := by
  have ht := profile_tangent t (t - s / B)
  have hm := mul_le_mul_of_nonneg_left ht hB.le
  have hid : B * (profileSlope t * ((t - s / B) - t)) =
      -profileSlope t * s := by
    field_simp
    ring
  dsimp [smallLiftedProfile]
  nlinarith [hid]

/-- The strict upper logarithm bound used in the ratio derivative. -/
theorem profile_log_lt_exp (x : ℝ) :
    Real.log (1 + Real.exp (4 * x)) < Real.exp (4 * x) := by
  have hpos : 0 < 1 + Real.exp (4 * x) := by positivity
  have hne : 1 + Real.exp (4 * x) ≠ 1 := by linarith [Real.exp_pos (4 * x)]
  have h := Real.log_lt_sub_one_of_pos hpos hne
  linarith

/-- The logarithmic derivative used to define t_B. -/
def profileRatio (x : ℝ) : ℝ := profileSlope x / profile x

theorem profileRatio_pos (x : ℝ) : 0 < profileRatio x :=
  div_pos (profileSlope_pos x) (profile_pos x)

theorem hasDerivAt_profileRatio (x : ℝ) :
    HasDerivAt profileRatio
      ((4 * Real.exp (4 * x) / (1 + Real.exp (4 * x)) ^ 2 * profile x -
          profileSlope x ^ 2) / profile x ^ 2) x := by
  convert (hasDerivAt_profileSlope x).div (hasDerivAt_profile x) (profile_pos x).ne'
    using 1
  · rfl
  · ring

theorem strictAnti_profileRatio : StrictAnti profileRatio := by
  apply strictAnti_of_deriv_neg
  intro x
  rw [(hasDerivAt_profileRatio x).deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (profile_pos x))
  have he := Real.exp_pos (4 * x)
  have hlog := profile_log_lt_exp x
  have hm := mul_lt_mul_of_pos_left hlog he
  unfold profile profileSlope
  have hden : 0 < (1 + Real.exp (4 * x)) ^ 2 := by positivity
  have hid :
      (1 + Real.exp (4 * x)) ^ 2 *
          (4 * Real.exp (4 * x) / (1 + Real.exp (4 * x)) ^ 2 *
            (Real.log (1 + Real.exp (4 * x)) / 4) -
            (Real.exp (4 * x) / (1 + Real.exp (4 * x))) ^ 2) =
      Real.exp (4 * x) * Real.log (1 + Real.exp (4 * x)) - Real.exp (4 * x) ^ 2 := by
    field_simp
  nlinarith

theorem continuous_profileRatio : Continuous profileRatio := by
  have hd : Differentiable ℝ profileRatio :=
    fun x => (hasDerivAt_profileRatio x).differentiableAt
  exact hd.continuous

theorem lt_profile (x : ℝ) : x < profile x := by
  have hlog : 4 * x < Real.log (1 + Real.exp (4 * x)) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith
  unfold profile
  linarith

/-- Existence and uniqueness of the parameter t_B; no assumed
existence and no default branch is used. -/
theorem existsUnique_liftedParameter (t : ℝ) {B : ℝ} (hB : 1 ≤ B) :
    ∃! u : ℝ, profileRatio u = profileRatio t / B := by
  let r := profileRatio t / B
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hr : 0 < r := div_pos (profileRatio_pos t) hBpos
  have hrle : r ≤ profileRatio t := by
    dsimp [r]
    apply (div_le_iff₀ hBpos).2
    nlinarith [profileRatio_pos t]
  let b := 1 / r + |t| + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have htb : t ≤ b := by
    have ht := le_abs_self t
    have hinv : 0 < 1 / r := by positivity
    dsimp [b]
    linarith
  have hrb : 1 < r * b := by
    have hinv : r * (1 / r) = 1 := by field_simp
    have habs := abs_nonneg t
    dsimp [b]
    nlinarith
  have hrf : 1 < r * profile b := by
    have hm := mul_lt_mul_of_pos_left (lt_profile b) hr
    linarith
  have hratio : profileRatio b < r := by
    unfold profileRatio
    apply (div_lt_iff₀ (profile_pos b)).2
    nlinarith [profileSlope_lt_one b]
  have hmem : r ∈ Set.Icc (profileRatio b) (profileRatio t) :=
    ⟨hratio.le, hrle⟩
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc' htb
    continuous_profileRatio.continuousOn hmem
  refine ⟨u, hue, ?_⟩
  intro v hv
  exact strictAnti_profileRatio.injective (hv.trans hue.symm)

/-- t_B on its actual domain B≥1, constructed from proved unique existence. -/
def liftedParameter (t : ℝ) (B : {b : ℝ // 1 ≤ b}) : ℝ :=
  Classical.choose (existsUnique_liftedParameter t B.property)

theorem liftedParameter_spec (t : ℝ) (B : {b : ℝ // 1 ≤ b}) :
    profileRatio (liftedParameter t B) = profileRatio t / B.val :=
  (Classical.choose_spec (existsUnique_liftedParameter t B.property)).1

theorem liftedParameter_ge (t : ℝ) (B : {b : ℝ // 1 ≤ b}) :
    t ≤ liftedParameter t B := by
  by_contra h
  have ht := strictAnti_profileRatio (lt_of_not_ge h)
  rw [liftedParameter_spec] at ht
  have hr : profileRatio t / B.val ≤ profileRatio t := by
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one B.property)).2
    exact le_mul_of_one_le_right (profileRatio_pos t).le B.property
  linarith

theorem liftedParameter_one (t : ℝ) : liftedParameter t ⟨1, le_refl 1⟩ = t := by
  apply strictAnti_profileRatio.injective
  rw [liftedParameter_spec, div_one]

/-- The B≥1 branch of the manuscript's lifted multiplier. -/
def largeLiftedProfile (t : ℝ) (B : {b : ℝ // 1 ≤ b}) (s : ℝ) : ℝ :=
  profile t * profile (liftedParameter t B - s) / profile (liftedParameter t B)

theorem largeLiftedProfile_pos (t : ℝ) (B : {b : ℝ // 1 ≤ b}) (s : ℝ) :
    0 < largeLiftedProfile t B s :=
  div_pos (mul_pos (profile_pos _) (profile_pos _)) (profile_pos _)

theorem largeLiftedProfile_zero (t : ℝ) (B : {b : ℝ // 1 ≤ b}) :
    largeLiftedProfile t B 0 = profile t := by
  unfold largeLiftedProfile
  rw [sub_zero, mul_div_cancel_right₀ _ (profile_pos _).ne']

theorem largeLiftedProfile_one (t s : ℝ) :
    largeLiftedProfile t ⟨1, le_refl 1⟩ s = smallLiftedProfile t 1 s := by
  unfold largeLiftedProfile smallLiftedProfile
  rw [liftedParameter_one, div_one]
  exact mul_div_cancel_left₀ _ (profile_pos _).ne'

theorem largeLiftedProfile_ge_iff (t : ℝ) (B : {b : ℝ // 1 ≤ b}) (s : ℝ) :
    profile t ≤ largeLiftedProfile t B s ↔ s ≤ 0 := by
  unfold largeLiftedProfile
  rw [le_div_iff₀ (profile_pos _), mul_le_mul_iff_right₀ (profile_pos t),
    strictMono_profile.le_iff_le]
  constructor <;> intro h <;> linarith

/-- The defining ratio gives exactly the intended slope, without an extra
hypothesis supplying this identity. -/
theorem liftedParameter_slope (t : ℝ) (B : {b : ℝ // 1 ≤ b}) :
    B.val * profile t * profileSlope (liftedParameter t B) =
      profileSlope t * profile (liftedParameter t B) := by
  have h := liftedParameter_spec t B
  unfold profileRatio at h
  have hB : B.val ≠ 0 := (lt_of_lt_of_le zero_lt_one B.property).ne'
  have ht : profile t ≠ 0 := (profile_pos t).ne'
  have hu : profile (liftedParameter t B) ≠ 0 := (profile_pos _).ne'
  field_simp at h
  nlinarith

/-- The weighted tangent estimate for the B≥1 branch of (q). -/
theorem largeLiftedProfile_tangent (t : ℝ) (B : {b : ℝ // 1 ≤ b}) (s : ℝ) :
    -profileSlope t * s ≤ B.val * (largeLiftedProfile t B s - profile t) := by
  have ht := profile_tangent (liftedParameter t B) (liftedParameter t B - s)
  have hB : 0 < B.val := lt_of_lt_of_le zero_lt_one B.property
  have hp : 0 < profile (liftedParameter t B) := profile_pos _
  have hm := mul_le_mul_of_nonneg_left ht (mul_nonneg hB.le (profile_pos t).le)
  have hs := liftedParameter_slope t B
  unfold largeLiftedProfile
  have hid : B.val * (profile t * profile (liftedParameter t B - s) /
      profile (liftedParameter t B) - profile t) =
      (B.val * profile t * profile (liftedParameter t B - s) -
        B.val * profile t * profile (liftedParameter t B)) /
        profile (liftedParameter t B) := by
    field_simp
  rw [hid]
  apply (le_div_iff₀ hp).2
  have hss := congrArg (fun x : ℝ => x * s) hs
  nlinarith

/-- The complete piecewise symbol in equation (q), on its actual domain B>0.
The branch is the manuscript's piecewise formula, not a fallback value. -/
def liftedProfile (t : ℝ) (B : {b : ℝ // 0 < b}) (s : ℝ) : ℝ :=
  if h : B.val ≤ 1 then smallLiftedProfile t B.val s
  else largeLiftedProfile t ⟨B.val, (lt_of_not_ge h).le⟩ s

theorem liftedProfile_pos (t : ℝ) (B : {b : ℝ // 0 < b}) (s : ℝ) :
    0 < liftedProfile t B s := by
  unfold liftedProfile
  split
  · exact smallLiftedProfile_pos _ _ _
  · exact largeLiftedProfile_pos _ _ _

theorem liftedProfile_zero (t : ℝ) (B : {b : ℝ // 0 < b}) :
    liftedProfile t B 0 = profile t := by
  unfold liftedProfile
  split
  · exact smallLiftedProfile_zero _ _
  · exact largeLiftedProfile_zero _ _

theorem liftedProfile_ge_iff (t : ℝ) (B : {b : ℝ // 0 < b}) (s : ℝ) :
    profile t ≤ liftedProfile t B s ↔ s ≤ 0 := by
  unfold liftedProfile
  split
  · exact smallLiftedProfile_ge_iff _ B.property
  · exact largeLiftedProfile_ge_iff _ _ _

theorem liftedProfile_tangent (t : ℝ) (B : {b : ℝ // 0 < b}) (s : ℝ) :
    -profileSlope t * s ≤ B.val * (liftedProfile t B s - profile t) := by
  unfold liftedProfile
  split
  · exact smallLiftedProfile_tangent _ B.property _
  · rename_i h
    exact largeLiftedProfile_tangent t ⟨B.val, (lt_of_not_ge h).le⟩ s

/-- The small branch is strictly decreasing in the squared-radius offset. -/
theorem strictAnti_smallLiftedProfile (t : ℝ) {B : ℝ} (hB : 0 < B) :
    StrictAnti (smallLiftedProfile t B) := by
  intro x y hxy
  unfold smallLiftedProfile
  apply strictMono_profile
  have hdiv := (div_lt_div_iff_of_pos_right hB).mpr hxy
  linarith

/-- The large branch is strictly decreasing in the squared-radius offset. -/
theorem strictAnti_largeLiftedProfile (t : ℝ) (B : {b : ℝ // 1 ≤ b}) :
    StrictAnti (largeLiftedProfile t B) := by
  intro x y hxy
  unfold largeLiftedProfile
  apply (div_lt_div_iff_of_pos_right (profile_pos _)).mpr
  apply mul_lt_mul_of_pos_left _ (profile_pos t)
  apply strictMono_profile
  linarith

theorem strictAnti_liftedProfile (t : ℝ) (B : {b : ℝ // 0 < b}) :
    StrictAnti (liftedProfile t B) := by
  intro x y hxy
  unfold liftedProfile
  split
  · exact strictAnti_smallLiftedProfile t B.property hxy
  · rename_i h
    exact strictAnti_largeLiftedProfile t ⟨B.val, (lt_of_not_ge h).le⟩ hxy

/-- Derivative with respect to s of the small branch. -/
theorem hasDerivAt_smallLiftedProfile (t B s : ℝ) :
    HasDerivAt (smallLiftedProfile t B) (-profileSlope (t - s / B) / B) s := by
  have hl : HasDerivAt (fun x : ℝ => t - x / B) (-1 / B) s := by
    convert ((hasDerivAt_id s).div_const B).const_sub t using 1 <;>
      simp [div_eq_mul_inv]
  convert (hasDerivAt_profile (t - s / B)).comp s hl using 1
  · rfl
  · ring

/-- Derivative with respect to s of the large branch. -/
theorem hasDerivAt_largeLiftedProfile (t : ℝ) (B : {b : ℝ // 1 ≤ b}) (s : ℝ) :
    HasDerivAt (largeLiftedProfile t B)
      (-profile t * profileSlope (liftedParameter t B - s) /
        profile (liftedParameter t B)) s := by
  have hl : HasDerivAt (fun x : ℝ => liftedParameter t B - x) (-1) s := by
    simpa only [id_eq] using (hasDerivAt_id s).const_sub (liftedParameter t B)
  have hp := ((hasDerivAt_profile (liftedParameter t B - s)).comp s hl).const_mul
    (profile t)
  convert hp.div_const (profile (liftedParameter t B)) using 1
  · rfl
  · ring

/-- Both branches have exactly the manuscript's derivative at the threshold. -/
theorem hasDerivAt_liftedProfile_zero (t : ℝ) (B : {b : ℝ // 0 < b}) :
    HasDerivAt (liftedProfile t B) (-profileSlope t / B.val) 0 := by
  by_cases h : B.val ≤ 1
  · have hf : liftedProfile t B = smallLiftedProfile t B.val := by
      funext s
      simp only [liftedProfile, dite_eq_left h]
    rw [hf]
    simpa only [zero_div, sub_zero] using hasDerivAt_smallLiftedProfile t B.val 0
  · let B' : {b : ℝ // 1 ≤ b} := ⟨B.val, (lt_of_not_ge h).le⟩
    have hf : liftedProfile t B = largeLiftedProfile t B' := by
      funext s
      simp only [liftedProfile, dite_eq_right h, B']
    rw [hf]
    have hs := liftedParameter_slope t B'
    have he : -profile t * profileSlope (liftedParameter t B') /
        profile (liftedParameter t B') = -profileSlope t / B.val := by
      have hp : profile (liftedParameter t B') ≠ 0 := (profile_pos _).ne'
      have hB : B.val ≠ 0 := B.property.ne'
      apply (div_eq_div_iff hp hB).2
      dsimp [B'] at hs
      nlinarith
    rw [← he]
    simpa only [sub_zero] using hasDerivAt_largeLiftedProfile t B' 0

end HighDimPolya

end
end

/-!
## Geometric and variational objects in arbitrary dimension

These are genuine Euclidean smooth-core objects, not freely supplied spectra.
The eigenvalues in the statement use the completed form domain. The
identification with the spectrum is proved in StatementBridge.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory

/-- The Euclidean ambient space with its Euclidean norm. -/
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Real smooth compactly supported test functions with closed support in Ω. -/
def smoothCore {d : ℕ} (Ω : Set (Ambient d)) : Submodule ℝ (Ambient d → ℝ) where
  carrier := {u | ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := by
    rintro u v ⟨hu, huc, hus⟩ ⟨hv, hvc, hvs⟩
    exact ⟨hu.add hv, huc.add hvc,
      (tsupport_add u v).trans (Set.union_subset hus hvs)⟩
  smul_mem' := by
    rintro c u ⟨hu, huc, hus⟩
    exact ⟨hu.const_smul c, HasCompactSupport.smul_left (f := fun _ => c) huc,
      (tsupport_smul_subset_right (fun _ => c) u).trans hus⟩

/-- The integral of squared norm of the differential; for scalar functions on
Euclidean space this is the squared gradient norm. -/
def smoothEnergy {d : ℕ} (u : Ambient d → ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2)

/-- Squared L² norm on Euclidean space. -/
def smoothMass {d : ℕ} (u : Ambient d → ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (u x ^ 2)

/-- Rayleigh quotient on the smooth core. -/
def smoothRayleigh {d : ℕ} (u : Ambient d → ℝ) : ENNReal :=
  smoothEnergy u / smoothMass u

/-- Smooth-core variational min-max with actual finite-dimensional trial
subspaces. The explicit finite-dimensional restriction prevents infinite
subspaces with `finrank = 0` from entering the zero-index convention. -/
def smoothMinmax {d : ℕ} (Ω : Set (Ambient d)) (j : ℕ) : ENNReal :=
  ⨅ (V : Submodule ℝ (Ambient d → ℝ)) (_ : V ≤ smoothCore Ω)
    (_ : FiniteDimensional ℝ V) (_ : Module.finrank ℝ V = j),
    ⨆ (u : Ambient d → ℝ) (_ : u ∈ V) (_ : u ≠ 0), smoothRayleigh u

/-- Lebesgue volume, retained as an extended real until finiteness is supplied. -/
def domainVolume {d : ℕ} (Ω : Set (Ambient d)) : ENNReal := volume Ω

/-- Real volume for finite-volume domains. -/
def realVolume {d : ℕ} (Ω : Set (Ambient d)) : ℝ := (domainVolume Ω).toReal

/-- Volume of the Euclidean unit ball. -/
def unitBallVolume (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Ambient d) 1)).toReal

/-- The Weyl expression exactly as in the manuscript. -/
def weylTerm {d : ℕ} (Ω : Set (Ambient d)) (E : ℝ) : ℝ :=
  realVolume Ω * unitBallVolume d * E ^ ((d : ℝ) / 2) / (2 * Real.pi) ^ d

/-- The Gaussian kernel of free heat evolution at a positive time. -/
def freeHeatKernel (d : ℕ) (t : ℝ) (v : Ambient d) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (4 * t))

/-- Free heat content of the indicator of Ω, as a genuine double integral.
This does not assume a semigroup or a claimed spectral identity. -/
def freeHeatContent {d : ℕ} (Ω : Set (Ambient d)) (t : ℝ) : ℝ :=
  ∫ x in Ω, ∫ y in Ω, freeHeatKernel d t (x - y)

/-- The normalized deficit at the manuscript's time d/(8E). -/
def heatDeficit {d : ℕ} (Ω : Set (Ambient d)) (E : ℝ) : ℝ :=
  1 - freeHeatContent Ω ((d : ℝ) / (8 * E)) / realVolume Ω

theorem mem_smoothCore_iff {d : ℕ} {Ω : Set (Ambient d)} {u : Ambient d → ℝ} :
    u ∈ smoothCore Ω ↔ ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω :=
  Iff.rfl

theorem smoothCore_mono {d : ℕ} {Ω Ω' : Set (Ambient d)} (h : Ω ⊆ Ω') :
    smoothCore Ω ≤ smoothCore Ω' := by
  intro u hu
  exact ⟨hu.1, hu.2.1, hu.2.2.trans h⟩

theorem smoothEnergy_zero (d : ℕ) : smoothEnergy (0 : Ambient d → ℝ) = 0 := by
  simp [smoothEnergy]

theorem smoothMass_zero (d : ℕ) : smoothMass (0 : Ambient d → ℝ) = 0 := by
  simp [smoothMass]

theorem freeHeatKernel_pos (d : ℕ) {t : ℝ} (ht : 0 < t) (v : Ambient d) :
    0 < freeHeatKernel d t v := by
  unfold freeHeatKernel
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem freeHeatKernel_neg (d : ℕ) (t : ℝ) (v : Ambient d) :
    freeHeatKernel d t (-v) = freeHeatKernel d t v := by
  simp only [freeHeatKernel, norm_neg]

theorem realVolume_pos {d : ℕ} {Ω : Set (Ambient d)}
    (hpos : 0 < domainVolume Ω) (hfin : domainVolume Ω < ⊤) : 0 < realVolume Ω := by
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

theorem heatTime_pos {d : ℕ} (hd : 0 < d) {E : ℝ} (hE : 0 < E) :
    0 < (d : ℝ) / (8 * E) := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

end HighDimPolya

end
end

/-! ## The manuscript's log-concavity and midpoint correlation bound -/

public section
noncomputable section
namespace HighDimPolya
open Set
open scoped InnerProductSpace

lemma hasDerivAt_logProfile (x : ℝ) :
    HasDerivAt (fun y => Real.log (profile y)) (profileRatio x) x := by
  exact (hasDerivAt_profile x).log (profile_pos x).ne'

/-- Log-concavity of the scalar profile, derived from its proved
logarithmic derivative rather than assumed as a profile condition. -/
lemma concaveOn_logProfile : ConcaveOn ℝ univ (fun x => Real.log (profile x)) := by
  have hd : Differentiable ℝ (fun x => Real.log (profile x)) :=
    fun x => (hasDerivAt_logProfile x).differentiableAt
  apply AntitoneOn.concaveOn_of_deriv convex_univ hd.continuous.continuousOn hd.differentiableOn
  intro x _ y _ hxy
  rw [(hasDerivAt_logProfile x).deriv, (hasDerivAt_logProfile y).deriv]
  exact strictAnti_profileRatio.antitone hxy

/-- Midpoint product bound used in the lower variance estimate. -/
lemma profile_midpoint_product (x y : ℝ) :
    profile x * profile y ≤ profile ((x+y)/2) ^ 2 := by
  have hc := concaveOn_logProfile.2 (mem_univ x) (mem_univ y)
    (show 0 ≤ (1:ℝ)/2 by norm_num) (show 0 ≤ (1:ℝ)/2 by norm_num)
    (show (1:ℝ)/2 + (1:ℝ)/2 = 1 by norm_num)
  simp only [smul_eq_mul] at hc
  have harg : (1:ℝ)/2*x + (1:ℝ)/2*y = (x+y)/2 := by ring
  rw [harg] at hc
  have he := Real.exp_le_exp.mpr (show Real.log (profile x) + Real.log (profile y) ≤
    2 * Real.log (profile ((x+y)/2)) by linarith only [hc])
  rw [Real.exp_add, Real.exp_log (profile_pos x), Real.exp_log (profile_pos y),
    two_mul, Real.exp_add, Real.exp_log (profile_pos ((x+y)/2))] at he
  simpa only [pow_two] using he

/-- Exact Euclidean midpoint identity; it keeps the normed Euclidean carrier,
not the supremum norm of a product of coordinates. -/
lemma norm_sq_midpoint_shift {d : ℕ} (ξ v : Ambient d) :
    (‖ξ‖ ^ 2 + ‖ξ+v‖ ^ 2)/2 = ‖ξ + (1/2:ℝ) • v‖ ^ 2 + ‖v‖ ^ 2/4 := by
  rw [norm_add_sq (𝕜 := ℝ), norm_add_sq (𝕜 := ℝ), inner_smul_right, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  simp only [RCLike.re_to_real, mul_pow]
  ring

/-- The radial symbol correlation has the manuscript's midpoint
majorant and the exact shift `|v|²/4`. -/
lemma radial_profile_correlation_le {d : ℕ} (p : ℝ) (ξ v : Ambient d) :
    profile (p - ‖ξ‖ ^ 2) * profile (p - ‖ξ+v‖ ^ 2) ≤
      profile (p - ‖ξ + (1/2:ℝ) • v‖ ^ 2 - ‖v‖ ^ 2/4) ^ 2 := by
  have he : ((p-‖ξ‖ ^ 2) + (p-‖ξ+v‖ ^ 2))/2 =
      p - ‖ξ + (1/2:ℝ) • v‖ ^ 2 - ‖v‖ ^ 2/4 := by
    have hh := norm_sq_midpoint_shift ξ v
    linarith only [hh]
  have hb := profile_midpoint_product (p-‖ξ‖ ^ 2) (p-‖ξ+v‖ ^ 2)
  rw [he] at hb
  exact hb

end HighDimPolya

end
end

/-! ## The normalized high-dimensional radial density

The parameter `p = d/2` is real, so odd dimensions are included. -/

@[expose] public section

noncomputable section
namespace HighDimPolya
open Filter
open scoped Topology

/-- Density in the shifted squared-radius variable `s`, normalized by the
volume of the ball of radius `√p`. -/
def radialDensity (p s : ℝ) : ℝ :=
  if -p < s then (1 + s / p) ^ (p - 1) else 0

/-- A single exponential envelope, with the manuscript's rate on each half-line. -/
theorem radialDensity_bounds {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    0 ≤ radialDensity p s ∧
      radialDensity p s ≤ Real.exp (if s ≤ 0 then s / 2 else s) := by
  by_cases h : -p < s
  · have hp0 : 0 < p := by linarith
    have hb : 0 < 1 + s / p := by
      have hh : -1 < s / p := (lt_div_iff₀ hp0).2 (by linarith)
      linarith
    rw [radialDensity, ite_eq_left h, Real.rpow_def_of_pos hb]
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
    have hlog : Real.log (1 + s / p) ≤ s / p := by
      linarith only [Real.log_le_sub_one_of_pos hb]
    have hmul := mul_le_mul_of_nonneg_right hlog (show 0 ≤ p - 1 by linarith)
    have heq : s / p * (p - 1) = s * ((p - 1) / p) := by ring
    rw [heq] at hmul
    have hlo : (1 : ℝ) / 2 ≤ (p - 1) / p := (le_div_iff₀ hp0).2 (by linarith)
    have hhi : (p - 1) / p ≤ 1 := (div_le_iff₀ hp0).2 (by linarith)
    apply hmul.trans
    by_cases hs : s ≤ 0
    · rw [ite_eq_left hs]
      calc s * ((p - 1) / p) ≤ s * (1 / 2) := mul_le_mul_of_nonpos_left hlo hs
           _ = s / 2 := by ring
    · rw [ite_eq_right hs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hhi (le_of_lt (lt_of_not_ge hs))
  · rw [radialDensity, ite_eq_right h]
    exact ⟨le_rfl, (Real.exp_pos _).le⟩

/-- Pointwise convergence of the normalized densities on the full real line. -/
theorem radialDensity_tendsto (s : ℝ) :
    Tendsto (fun p : ℝ => radialDensity p s) atTop (𝓝 (Real.exp s)) := by
  have hb : Tendsto (fun p : ℝ => 1 + s / p) atTop (𝓝 1) := by
    have hi : Tendsto (fun p : ℝ => p⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hi.const_mul s)
  have ht := (Real.tendsto_one_add_div_rpow_exp s).div hb one_ne_zero
  have hdiv : Tendsto (fun p : ℝ => (1 + s / p) ^ p / (1 + s / p)) atTop (𝓝 (Real.exp s)) := by
    have ht' : Tendsto ((fun p : ℝ => (1 + s / p) ^ p) / (fun p : ℝ => 1 + s / p))
        atTop (𝓝 (Real.exp s)) := by simpa only [div_one] using ht
    exact ht'.congr (fun _ => rfl)
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (max (0 : ℝ) (-s))] with p hp
  have hp0 : 0 < p := (le_max_left 0 (-s)).trans_lt hp
  have hs : -p < s := by linarith [(le_max_right 0 (-s)).trans_lt hp]
  have hbase : 0 < 1 + s / p := by
    have h := (lt_div_iff₀ hp0).2 (show -1 * p < s by linarith)
    linarith
  rw [radialDensity, ite_eq_left hs, Real.rpow_sub hbase, Real.rpow_one]

end HighDimPolya

end
end

/-! ## Explicit integrable radial profile majorants

The estimates retain the profile and real parameter p. They are
ingredients of the manuscript's radial dominated-convergence argument.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology

lemma profile_le_exp (x : ℝ) : profile x ≤ Real.exp (4*x) := by
  have hl := profile_log_lt_exp x
  unfold profile
  linarith only [hl, (Real.exp_pos (4*x)).le]

lemma profile_le_add_one {x : ℝ} (hx : 0 ≤ x) : profile x ≤ x + 1 := by
  have he : 1 ≤ Real.exp (4*x) := Real.one_le_exp_iff.mpr (by linarith)
  have hl := Real.log_le_log (by positivity : 0 < 1 + Real.exp (4*x))
    (show 1 + Real.exp (4*x) ≤ 2 * Real.exp (4*x) by linarith only [he])
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at hl
  have hlog2 : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold profile
  linarith only [hl, hlog2]

lemma profile_le_exp_eighth {x : ℝ} (hx : 0 ≤ x) :
    profile x ≤ 8 * Real.exp (x/8) := by
  have he := Real.add_one_le_exp (x/8)
  have hx1 : x+1 ≤ 8 * Real.exp (x/8) := by linarith only [he]
  exact (profile_le_add_one hx).trans hx1

/-- A fixed integrable majorant, independent of p ≥ 2. -/
def profileRadialEnvelope (s : ℝ) : ℝ :=
  if s ≤ 0 then 64 * Real.exp (s/4) else Real.exp (-7*s)

lemma profileRadialEnvelope_nonneg (s : ℝ) : 0 ≤ profileRadialEnvelope s := by
  unfold profileRadialEnvelope
  split <;> positivity

lemma radialDensity_profile_sq_le {p : ℝ} (hp : 2 ≤ p) (s : ℝ) :
    radialDensity p s * profile (-s) ^ 2 ≤ profileRadialEnvelope s := by
  have hρ := (radialDensity_bounds hp s).2
  by_cases hs : s ≤ 0
  · rw [ite_eq_left hs] at hρ
    rw [profileRadialEnvelope, ite_eq_left hs]
    have hg := profile_le_exp_eighth (show 0 ≤ -s by linarith only [hs])
    have hsq := pow_le_pow_left₀ (profile_pos (-s)).le hg 2
    have he : Real.exp (s/2) * (8 * Real.exp (-s/8)) ^ 2 = 64 * Real.exp (s/4) := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, ← mul_assoc, mul_comm (Real.exp (s/2)) (8^2),
        mul_assoc, ← Real.exp_add]
      congr 1 <;> ring_nf
    exact (mul_le_mul hρ hsq (sq_nonneg _) (Real.exp_pos _).le).trans_eq he
  · rw [ite_eq_right hs] at hρ
    rw [profileRadialEnvelope, ite_eq_right hs]
    have hsq := pow_le_pow_left₀ (profile_pos (-s)).le (profile_le_exp (-s)) 2
    have he : Real.exp s * Real.exp (4*(-s)) ^ 2 = Real.exp (-7*s) := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    exact (mul_le_mul hρ hsq (sq_nonneg _) (Real.exp_pos _).le).trans_eq he

lemma exp_profile_sq_le (s : ℝ) :
    Real.exp s * profile (-s) ^ 2 ≤ profileRadialEnvelope s := by
  have hsmall : s ≤ 0 → Real.exp s ≤ Real.exp (s/2) := by
    intro hs
    exact Real.exp_le_exp.mpr (by linarith only [hs])
  by_cases hs : s ≤ 0
  · rw [profileRadialEnvelope, ite_eq_left hs]
    have hg := profile_le_exp_eighth (show 0 ≤ -s by linarith only [hs])
    have hb := mul_le_mul (hsmall hs) (pow_le_pow_left₀ (profile_pos (-s)).le hg 2)
      (sq_nonneg _) (Real.exp_pos _).le
    have he : Real.exp (s/2) * (8 * Real.exp (-s/8)) ^ 2 = 64 * Real.exp (s/4) := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, ← mul_assoc, mul_comm (Real.exp (s/2)) (8^2),
        mul_assoc, ← Real.exp_add]
      congr 1 <;> ring_nf
    exact hb.trans_eq he
  · rw [profileRadialEnvelope, ite_eq_right hs]
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (profile_pos (-s)).le (profile_le_exp (-s)) 2) (Real.exp_pos s).le
    have he : Real.exp s * Real.exp (4*(-s)) ^ 2 = Real.exp (-7*s) := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    exact hb.trans_eq he

/-- Integrability of the explicit envelope on the entire real line. -/
lemma integrable_profileRadialEnvelope : Integrable profileRadialEnvelope := by
  have hright : IntegrableOn (fun s : ℝ => Real.exp (-7*s)) (Ioi 0) := by
    have hi := (integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ => Real.exp (-s)) 0
      (by norm_num : (0:ℝ) < 7)).mpr (by simpa using integrableOn_exp_neg_Ioi 0)
    simpa only [neg_mul] using hi
  have hleft0 : IntegrableOn (fun s : ℝ => Real.exp (-s/4)) (Ioi 0) := by
    have hi := (integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ => Real.exp (-s)) 0
      (by norm_num : (0:ℝ) < 1/4)).mpr (by simpa using integrableOn_exp_neg_Ioi 0)
    simpa only [neg_mul, div_eq_mul_inv, mul_comm, one_mul] using hi
  have hleft : IntegrableOn (fun s : ℝ => Real.exp (s/4)) (Iic 0) := by
    have hi : IntegrableOn (fun s : ℝ => Real.exp (-s/4)) (Ici 0) :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hleft0
    have hi' : IntegrableOn (fun s : ℝ => Real.exp (-s/4)) (Ici (-0)) := by
      simpa only [neg_zero] using hi
    simpa only [neg_neg] using hi'.comp_neg_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun s : ℝ => 64 * Real.exp (s/4)) (Iic 0) := hleft.const_mul 64
    apply hi.congr_fun _ measurableSet_Iic
    intro s hs
    simp only [profileRadialEnvelope, ite_eq_left (show s ≤ 0 from hs)]
  · apply hright.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [profileRadialEnvelope, ite_eq_right (not_le.mpr (show 0 < s from hs))]

lemma measurable_radialDensity (p : ℝ) : Measurable (radialDensity p) := by
  unfold radialDensity
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((measurable_const.add (measurable_id.div_const p)).pow_const (p-1)) measurable_const

/-- Radial square-profile integral, without any assumed asymptotic. -/
def radialProfileSquare (p : ℝ) : ℝ := ∫ s, radialDensity p s * profile (-s) ^ 2

/-- The exact limiting constant J from the manuscript. -/
def profileSquareMass : ℝ := ∫ s, Real.exp s * profile (-s) ^ 2

lemma integrable_radialProfileSquare {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun s => radialDensity p s * profile (-s) ^ 2) := by
  apply integrable_profileRadialEnvelope.mono' ((measurable_radialDensity p).mul
    ((continuous_profile.comp continuous_neg).pow 2).measurable).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  change ‖radialDensity p s * profile (-s)^2‖ ≤ profileRadialEnvelope s
  rw [Real.norm_of_nonneg (mul_nonneg (radialDensity_bounds hp s).1 (sq_nonneg _))]
  exact radialDensity_profile_sq_le hp s

lemma integrable_profileSquareMass : Integrable (fun s => Real.exp s * profile (-s) ^ 2) := by
  apply integrable_profileRadialEnvelope.mono'
    (Real.continuous_exp.mul ((continuous_profile.comp continuous_neg).pow 2)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  change ‖Real.exp s * profile (-s)^2‖ ≤ profileRadialEnvelope s
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  exact exp_profile_sq_le s

/-- Dominated convergence proves the manuscript's square-profile mass limit
for the real parameter p, so no parity restriction is introduced. -/
lemma radialProfileSquare_tendsto :
    Tendsto radialProfileSquare atTop (𝓝 profileSquareMass) := by
  apply tendsto_integral_filter_of_dominated_convergence profileRadialEnvelope
  · exact Filter.Eventually.of_forall fun p => ((measurable_radialDensity p).mul
      ((continuous_profile.comp continuous_neg).pow 2).measurable).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with p hp
    apply Filter.Eventually.of_forall
    intro s
    rw [Real.norm_of_nonneg (mul_nonneg (radialDensity_bounds hp s).1 (sq_nonneg _))]
    exact radialDensity_profile_sq_le hp s
  · exact integrable_profileRadialEnvelope
  · exact Filter.Eventually.of_forall fun s => (radialDensity_tendsto s).mul_const (profile (-s)^2)

/-- Identification with the original manuscript formula for J. -/
lemma profileSquareMass_eq : profileSquareMass = ∫ x, Real.exp (-x) * profile x ^ 2 := by
  have he := integral_neg_eq_self (fun x : ℝ => Real.exp x * profile (-x)^2) volume
  simpa only [neg_neg, profileSquareMass] using he.symm

lemma profileSquareMass_pos : 0 < profileSquareMass := by
  apply integral_pos_of_integrable_nonneg_ne_zero
    (Real.continuous_exp.mul ((continuous_profile.comp continuous_neg).pow 2))
    integrable_profileSquareMass
  · intro s
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · exact (mul_pos (Real.exp_pos (0:ℝ)) (sq_pos_of_pos (profile_pos (-0)))).ne'

/-- Shifted actual mass in the manuscript's radial variable. -/
def radialProfileSquareShift (p a : ℝ) : ℝ :=
  ∫ s, radialDensity p s * profile (-s-a)^2

lemma shifted_profile_sq_le (s : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    profile (-s-a)^2 ≤ profile (-s)^2 :=
  pow_le_pow_left₀ (profile_pos _).le (strictMono_profile.monotone (by linarith only [ha])) 2

lemma integrable_radialProfileSquareShift {p a : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) :
    Integrable (fun s => radialDensity p s * profile (-s-a)^2) := by
  apply (integrable_radialProfileSquare hp).mono'
    ((measurable_radialDensity p).mul
      (((continuous_profile.comp (continuous_neg.sub continuous_const)).pow 2).measurable)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  change ‖radialDensity p s * profile (-s-a)^2‖ ≤ radialDensity p s * profile (-s)^2
  rw [Real.norm_of_nonneg (mul_nonneg (radialDensity_bounds hp s).1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (shifted_profile_sq_le s ha) (radialDensity_bounds hp s).1

lemma integrable_profileSquareShift {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun s => Real.exp s * profile (-s-a)^2) := by
  apply integrable_profileSquareMass.mono'
    (Real.continuous_exp.mul ((continuous_profile.comp (continuous_neg.sub continuous_const)).pow 2)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  change ‖Real.exp s * profile (-s-a)^2‖ ≤ Real.exp s * profile (-s)^2
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (shifted_profile_sq_le s ha) (Real.exp_pos _).le

lemma integral_profileSquareShift (a : ℝ) :
    (∫ s, Real.exp s * profile (-s-a)^2) = Real.exp (-a) * profileSquareMass := by
  have he := integral_add_right_eq_self (fun s : ℝ => Real.exp (s-a) * profile (-s)^2) a
    (μ := volume)
  have he' : (∫ s, Real.exp s * profile (-s-a)^2) =
      ∫ s, Real.exp (s-a) * profile (-s)^2 := by
    convert he using 1
    congr 1
    funext s
    congr 1
    · congr 1; ring
    · congr 2; ring
  rw [he']
  simp_rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
  rw [show (fun s : ℝ => Real.exp s * Real.exp (-a) * profile (-s)^2) =
      fun s => Real.exp (-a) * (Real.exp s * profile (-s)^2) by funext s; ring,
    integral_const_mul]
  rfl

/-- Fixed-shift high-dimensional convergence with the exact J exp(-a) limit. -/
lemma radialProfileSquareShift_tendsto {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun p => radialProfileSquareShift p a) atTop (𝓝 (Real.exp (-a) * profileSquareMass)) := by
  rw [← integral_profileSquareShift a]
  apply tendsto_integral_filter_of_dominated_convergence profileRadialEnvelope
  · exact Filter.Eventually.of_forall fun p => ((measurable_radialDensity p).mul
      ((continuous_profile.comp (continuous_neg.sub continuous_const)).pow 2).measurable).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with p hp
    apply Filter.Eventually.of_forall
    intro s
    rw [Real.norm_of_nonneg (mul_nonneg (radialDensity_bounds hp s).1 (sq_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (shifted_profile_sq_le s ha) (radialDensity_bounds hp s).1).trans
      (radialDensity_profile_sq_le hp s)
  · exact integrable_profileRadialEnvelope
  · exact Filter.Eventually.of_forall fun s => (radialDensity_tendsto s).mul_const (profile (-s-a)^2)

/-- The profile derivative is bounded by four times the profile. -/
lemma profileSlope_le_four_profile (x : ℝ) : profileSlope x ≤ 4 * profile x := by
  have he := Real.exp_pos (4*x)
  have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + Real.exp (4*x) by positivity)
  have hden : 1 + Real.exp (4*x) ≠ 0 := by positivity
  have hid : 1 - (1 + Real.exp (4*x))⁻¹ = Real.exp (4*x) / (1 + Real.exp (4*x)) := by
    field_simp
    ring
  rw [hid] at hlog
  unfold profileSlope profile
  linarith only [hlog]

/-- Common dominator for every nonnegative shift in the derivative integral. -/
lemma radial_profile_derivative_le {p : ℝ} (hp : 2 ≤ p) (s : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    radialDensity p s * (2 * profile (-s-a) * profileSlope (-s-a)) ≤
      8 * profileRadialEnvelope s := by
  have hf := profile_pos (-s-a)
  have hd := profileSlope_le_four_profile (-s-a)
  have hprod : 2 * profile (-s-a) * profileSlope (-s-a) ≤ 8 * profile (-s-a)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hd hf.le]
  calc
    _ ≤ radialDensity p s * (8 * profile (-s-a)^2) :=
      mul_le_mul_of_nonneg_left hprod (radialDensity_bounds hp s).1
    _ = 8 * (radialDensity p s * profile (-s-a)^2) := by ring
    _ ≤ 8 * (radialDensity p s * profile (-s)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (shifted_profile_sq_le s ha)
        (radialDensity_bounds hp s).1) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (radialDensity_profile_sq_le hp s) (by norm_num)

/-- L¹ error of the radial density measured against f². -/
def radialProfileDensityError (p : ℝ) : ℝ :=
  ∫ s, |radialDensity p s - Real.exp s| * profile (-s)^2

lemma radialProfileDensityError_tendsto : Tendsto radialProfileDensityError atTop (𝓝 0) := by
  have he : (0:ℝ) = ∫ s : ℝ, (0:ℝ) := by simp only [integral_zero]
  rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun s => 2 * profileRadialEnvelope s)
  · exact Filter.Eventually.of_forall fun p =>
      (((measurable_radialDensity p).sub Real.continuous_exp.measurable).abs.mul
        ((continuous_profile.comp continuous_neg).pow 2).measurable).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with p hp
    apply Filter.Eventually.of_forall
    intro s
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    have hρ := (radialDensity_bounds hp s).1
    have htri : |radialDensity p s - Real.exp s| ≤ radialDensity p s + Real.exp s := by
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hρ, abs_of_pos (Real.exp_pos _)])
    have hb := mul_le_mul_of_nonneg_right htri (sq_nonneg (profile (-s)))
    nlinarith only [hb, radialDensity_profile_sq_le hp s, exp_profile_sq_le s]
  · exact integrable_profileRadialEnvelope.const_mul 2
  · apply Filter.Eventually.of_forall
    intro s
    have hh := ((radialDensity_tendsto s).sub_const (Real.exp s)).abs.mul_const (profile (-s)^2)
    simpa only [sub_self, abs_zero, zero_mul] using hh

end HighDimPolya

end
end

/-! Layer-cake evaluation of the scalar mass. Integrating the subgraph of
the profile in either order avoids taking boundary limits in integration by
parts. The exponential is integrated on a negative half-line. -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000

def profileLayer (s y : ℝ) : ℝ :=
  (Ioc 0 (profile (-s))).indicator (fun z => Real.exp s * (2*z)) y

lemma profileLayer_nonneg (s y : ℝ) : 0 ≤ profileLayer s y := by
  unfold profileLayer
  by_cases hy : y ∈ Ioc 0 (profile (-s))
  · rw [indicator_of_mem hy]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [hy.1])
  rw [indicator_of_notMem hy]

lemma profileLayer_integrable (s : ℝ) : Integrable (profileLayer s) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  exact (continuous_const.mul (continuous_const.mul continuous_id')).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

lemma profileLayer_moment (s : ℝ) :
    (∫ y,profileLayer s y) = Real.exp s * profile (-s)^2 := by
  unfold profileLayer
  rw [integral_indicator measurableSet_Ioc,integral_const_mul,integral_const_mul,
    ← intervalIntegral.integral_of_le (profile_pos (-s)).le,integral_id]
  ring

lemma profileLayer_product : Integrable (Function.uncurry profileLayer) (volume.prod volume) := by
  have hm : Measurable (Function.uncurry profileLayer) := by
    have he : Function.uncurry profileLayer =
        {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ profile (-p.1)}.indicator
          (fun p => Real.exp p.1*(2*p.2)) := by
      ext ⟨s,y⟩
      simp [Function.uncurry,profileLayer,Set.indicator]
    rw [he]
    apply Measurable.indicator (by fun_prop)
    exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
      (measurableSet_le measurable_snd (continuous_profile.measurable.comp measurable_fst.neg))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨.of_forall profileLayer_integrable,?_⟩
  simp only [Function.uncurry,Real.norm_of_nonneg (profileLayer_nonneg _ _),
    profileLayer_moment]
  exact integrable_profileSquareMass

lemma profileLayer_weight (y : ℝ) :
    (∫ s,profileLayer s y) =
      (Ioi 0).indicator (fun z => 2*z*profileWeight z) y := by
  by_cases hy : 0 < y
  · have he : (fun s => profileLayer s y) =
        (Iic (-profileInverse y)).indicator (fun s => Real.exp s * (2*y)) := by
      funext s
      have hiff : y ≤ profile (-s) ↔ s ≤ -profileInverse y := by
        rw [← neg_le_neg_iff (b:=s) (a:=-profileInverse y),neg_neg,← strictMono_profile.le_iff_le (a:=profileInverse y) (b:=-s),profile_profileInverse hy]
      simp [profileLayer,Set.indicator,hy,hiff]
    rw [he,integral_indicator measurableSet_Iic,integral_mul_const,integral_exp_Iic,
      indicator_of_mem (mem_Ioi.mpr hy)]
    exact mul_comm _ _
  simp [profileLayer,Set.indicator,hy]

theorem profileWeight_layer :
    IntegrableOn (fun y => 2*y*profileWeight y) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ),2*y*profileWeight y) = profileSquareMass := by
  constructor
  · apply (integrable_indicator_iff measurableSet_Ioi).mp
    have hi := profileLayer_product.integral_prod_right
    simpa only [Function.uncurry,profileLayer_weight] using hi
  have he := integral_integral_swap (f:=profileLayer) profileLayer_product
  simp_rw [profileLayer_moment,profileLayer_weight] at he
  rw [integral_indicator measurableSet_Ioi] at he
  exact he.symm

end HighDimPolya

end
end

/-! Smooth compact tests approximating twice the identity on the positive
half-line. The derivative is bounded independently of both cutoff scales. -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000

def testRamp (x : ℝ) : ℝ := 2*x*Real.smoothTransition (x-1)

lemma testRamp_smooth : ContDiff ℝ ∞ testRamp :=
  (contDiff_const.mul contDiff_id).mul (Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const))

lemma testRamp_flat {x : ℝ} (hx : x < 1) : deriv testRamp x = 0 := by
  have he : testRamp =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [eventually_lt_nhds hx] with y hy
    rw [testRamp,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le),mul_zero]
  rw [he.deriv_eq,deriv_const]

lemma testRamp_linear {x : ℝ} (hx : 2 < x) : deriv testRamp x = 2 := by
  have he : testRamp =ᶠ[𝓝 x] fun y => 2*y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [testRamp,Real.smoothTransition.one_of_one_le (by linarith),mul_one]
  rw [he.deriv_eq]
  simpa only [id_eq,mul_one] using ((hasDerivAt_id x).const_mul 2).deriv

theorem testRamp_bound : ∃ B : ℝ, 2 ≤ B ∧ ∀ x, |deriv testRamp x| ≤ B := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn
    (testRamp_smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max 2 C,le_max_left _ _,fun x => ?_⟩
  rcases lt_or_ge x 1 with h|h
  · rw [testRamp_flat h,abs_zero]
    exact le_trans (by norm_num : (0:ℝ) ≤ 2) (le_max_left _ _)
  rcases lt_or_ge 2 x with h'|h'
  · rw [testRamp_linear h',abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact le_max_left _ _
  exact (Real.norm_eq_abs _).symm.trans_le ((hC x ⟨h,h'⟩).trans (le_max_right _ _))

def scaledRamp (r y : ℝ) : ℝ := r * testRamp (y/r)

lemma scaledRamp_smooth (r : ℝ) : ContDiff ℝ ∞ (scaledRamp r) :=
  contDiff_const.mul (testRamp_smooth.comp (contDiff_id.div_const r))

lemma scaledRamp_deriv {r : ℝ} (hr : 0<r) (y : ℝ) :
    deriv (scaledRamp r) y = deriv testRamp (y/r) := by
  have hd := ((testRamp_smooth.differentiable (by simp) (y/r)).hasDerivAt.comp y
    ((hasDerivAt_id y).div_const r)).const_mul r
  change deriv (fun z => r * (testRamp ∘ fun x => id x/r) z) y = _
  rw [hd.deriv]
  field_simp

def momentTest (r R : ℝ) : ℝ → ℝ := scaledRamp r - scaledRamp R

lemma momentTest_smooth (r R : ℝ) : ContDiff ℝ ∞ (momentTest r R) :=
  (scaledRamp_smooth r).sub (scaledRamp_smooth R)

variable {r R : ℝ}

lemma momentTest_deriv (hr : 0<r) (hR : 0<R) (y : ℝ) :
    deriv (momentTest r R) y = deriv testRamp (y/r) - deriv testRamp (y/R) := by
  rw [momentTest,deriv_sub ((scaledRamp_smooth _).differentiable (by simp) y)
    ((scaledRamp_smooth _).differentiable (by simp) y),scaledRamp_deriv hr,scaledRamp_deriv hR]

lemma momentTest_eq (hr : 0<r) (hR : 0<R) (y : ℝ) :
    momentTest r R y =
      2*y*(Real.smoothTransition (y/r-1)-Real.smoothTransition (y/R-1)) := by
  simp only [momentTest,Pi.sub_apply,scaledRamp,testRamp]
  field_simp

lemma momentTest_support (hr : 0<r) (hrR : r≤R) :
    tsupport (momentTest r R) ⊆ Icc r (2*R) := by
  have hR := hr.trans_le hrR
  apply closure_minimal _ isClosed_Icc
  intro y hy
  change momentTest r R y ≠ 0 at hy
  rw [momentTest_eq hr hR] at hy
  constructor
  · by_contra! h
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hr).mpr h.le)),
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hR).mpr (h.le.trans hrR))),
      sub_self,mul_zero] at hy
    contradiction
  · by_contra! h
    have h1 : 2 ≤ y/r := (le_div_iff₀ hr).mpr (by linarith)
    have h2 : 2 ≤ y/R := (le_div_iff₀ hR).mpr h.le
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ y/r-1 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ y/R-1 by linarith),sub_self,mul_zero] at hy
    contradiction

lemma momentTest_compact (hr : 0<r) (hrR : r≤R) : HasCompactSupport (momentTest r R) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (momentTest_support hr hrR)

lemma momentTest_nonneg (hr : 0<r) (hrR : r≤R) (y : ℝ) : 0 ≤ momentTest r R y := by
  by_cases h : momentTest r R y = 0
  · exact h.ge
  have hy : r ≤ y := (momentTest_support hr hrR (subset_tsupport _ h)).1
  rw [momentTest_eq hr (hr.trans_le hrR)]
  exact mul_nonneg (by linarith) (sub_nonneg.mpr (Real.smoothTransition.monotone
    (sub_le_sub (div_le_div_of_nonneg_left (hr.le.trans hy) hr hrR) le_rfl)))

lemma momentTest_weight (hr : 0<r) (hrR : r≤R) :
    (∫ y,momentTest r R y * profileWeight y) ≤ profileSquareMass := by
  rw [← profileWeight_layer.2,← integral_indicator measurableSet_Ioi]
  have hi := profileWeight_layer.1.integrable_indicator measurableSet_Ioi
  have h (y : ℝ) : momentTest r R y * profileWeight y ≤
      (Ioi (0:ℝ)).indicator (fun z => 2*z*profileWeight z) y := by
    by_cases hy : 0<y
    · rw [indicator_of_mem (mem_Ioi.mpr hy),momentTest_eq hr (hr.trans_le hrR)]
      apply mul_le_mul_of_nonneg_right _ (profileWeight_pos y).le
      exact mul_le_of_le_one_right (by positivity)
        ((sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _))
    have hz : momentTest r R y = 0 := by
      by_contra hn
      exact hy (hr.trans_le (momentTest_support hr hrR (subset_tsupport _ hn)).1)
    rw [indicator_of_notMem (show y ∉ Ioi (0:ℝ) from hy),hz,zero_mul]
  refine integral_mono_of_nonneg ?_ hi (Filter.Eventually.of_forall h)
  exact .of_forall fun y => mul_nonneg (momentTest_nonneg hr hrR _) (profileWeight_pos _).le

end HighDimPolya

end
end
