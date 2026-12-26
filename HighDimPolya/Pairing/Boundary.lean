/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Filters
import Mathlib.Tactic

/-! # Boundary averages and singular systems -/

/-! ## The almost analytic extension of the averaging density

This is the finite Taylor extension used in the manuscript's analytic
averaging argument. Its Green derivative is computed from actual real
Fréchet derivatives, rather than supplied as an averaging hypothesis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Complex Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

def densityJetTerm (k : ℕ) (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  (I*z.im)^k/(k.factorial:ℂ)*((iteratedDeriv k φ z.re:ℝ):ℂ)

def densityJet (n : ℕ) (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n+1),densityJetTerm k φ z

/-- The numerator in the rectangle Green formula: `2i ∂̄F`. -/
def greenDerivative (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  I*fderiv ℝ F z 1-fderiv ℝ F z I

def densityJetTermDerivative (k : ℕ) (φ : ℝ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight ((I*z.im)^k/(k.factorial:ℂ)*((iteratedDeriv (k+1) φ z.re:ℝ):ℂ))+
    imCLM.smulRight ((k:ℂ)*(I*z.im)^(k-1)*I/(k.factorial:ℂ)*
      ((iteratedDeriv k φ z.re:ℝ):ℂ))

lemma densityJetTerm_hasFDerivAt (k : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (z : ℂ) :
    HasFDerivAt (densityJetTerm k φ) (densityJetTermDerivative k φ z) z := by
  have hd := (hφ.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _) z.re).hasDerivAt
  rw [← iteratedDeriv_succ] at hd
  have hx := hd.ofReal_comp.hasFDerivAt.comp z reCLM.hasFDerivAt
  have hy := ((ofRealCLM.hasFDerivAt.comp z imCLM.hasFDerivAt).const_mul I).pow k
  have hall := (hy.const_mul (k.factorial:ℂ)⁻¹).mul hx
  convert hall using 1
  · funext w
    simp [densityJetTerm,div_eq_inv_mul,Function.comp_def]
  ext w
  simp only [densityJetTermDerivative,add_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    smul_apply,
    reCLM_apply,imCLM_apply,ofRealCLM_apply]
  simp [smul_eq_mul,div_eq_mul_inv]
  ring

lemma densityJet_differentiable {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) :
    Differentiable ℝ (densityJet n φ) := by
  intro z
  change DifferentiableAt ℝ (fun a : ℂ =>
    ∑ k ∈ Finset.range (n+1),densityJetTerm k φ a) z
  exact (HasFDerivAt.fun_sum (u := Finset.range (n+1))
    fun k _ => densityJetTerm_hasFDerivAt k hφ z).differentiableAt

lemma densityJetTerm_green (k : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (z : ℂ) :
    greenDerivative (densityJetTerm k φ) z=
      I*(I*z.im)^k/(k.factorial:ℂ)*((iteratedDeriv (k+1) φ z.re:ℝ):ℂ)-
        (k:ℂ)*(I*z.im)^(k-1)*I/(k.factorial:ℂ)*((iteratedDeriv k φ z.re:ℝ):ℂ) := by
  rw [greenDerivative,(densityJetTerm_hasFDerivAt k hφ z).fderiv]
  simp [densityJetTermDerivative]
  ring

lemma greenDerivative_add {F G : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    greenDerivative (fun w => F w+G w) z=greenDerivative F z+greenDerivative G z := by
  simp only [greenDerivative,fderiv_fun_add hF hG,add_apply]
  ring

lemma densityJet_succ (n : ℕ) (φ : ℝ → ℝ) :
    densityJet (n+1) φ=fun z => densityJet n φ z+densityJetTerm (n+1) φ z := by
  funext z
  exact Finset.sum_range_succ _ _

/-- The exact telescoping cancellation. At order five the defect
vanishes to order five at the real axis. -/
theorem densityJet_green (n : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (z : ℂ) :
    greenDerivative (densityJet n φ) z=
      I*(I*z.im)^n/(n.factorial:ℂ)*((iteratedDeriv (n+1) φ z.re:ℝ):ℂ) := by
  induction n with
  | zero =>
    have he : densityJet 0 φ=densityJetTerm 0 φ := by
      funext w
      simp only [densityJet,Nat.zero_add,Finset.sum_range_one]
    rw [he,densityJetTerm_green 0 hφ z]
    simp
  | succ n ih =>
    rw [densityJet_succ,greenDerivative_add (densityJet_differentiable hφ n z)
      (densityJetTerm_hasFDerivAt (n+1) hφ z).differentiableAt,ih,
      densityJetTerm_green (n+1) hφ z]
    have hf : (n.factorial:ℂ)≠0 := by exact_mod_cast n.factorial_ne_zero
    have hn : (n+1:ℂ)≠0 := by exact_mod_cast (Nat.succ_ne_zero n)
    simp only [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    ; ring

lemma densityJet_real (n : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    densityJet n φ x=φ x := by
  unfold densityJet
  rw [Finset.sum_eq_single 0]
  · simp [densityJetTerm]
  · intro k hk hk0
    simp [densityJetTerm,zero_pow hk0]
  · simp

/-- Extension, with the smooth vertical cutoff rescaled by u₀. -/
def averagingDensityExtension (κ φ : ℝ → ℝ) (u₀ : ℝ) (z : ℂ) : ℂ :=
  (κ (z.im/u₀):ℂ)*densityJet 5 φ z

lemma densityCutoff_hasFDerivAt {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (u₀ : ℝ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ => (κ (w.im/u₀):ℂ))
      (imCLM.smulRight ((deriv κ (z.im/u₀)/u₀:ℝ):ℂ)) z := by
  have hd : HasFDerivAt (fun w : ℂ => w.im/u₀) (u₀⁻¹ • imCLM) z := by
    convert imCLM.hasFDerivAt.const_smul u₀⁻¹ using 1
    funext w
    simp [div_eq_inv_mul]
  have hh := (((hκ.differentiable (by simp) (z.im/u₀)).hasDerivAt).ofReal_comp.hasFDerivAt).comp
    z hd
  convert hh using 1
  · funext w
    simp [div_eq_inv_mul]
  ext w
  simp [div_eq_mul_inv]
  ring

/-- Exact Green derivative of the manuscript's order-five extension. -/
theorem averagingDensityExtension_green {κ φ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hφ : ContDiff ℝ ∞ φ) (u₀ : ℝ) (z : ℂ) :
    greenDerivative (averagingDensityExtension κ φ u₀) z=
      (κ (z.im/u₀):ℂ)*(I*(I*z.im)^5/((5:ℕ).factorial:ℂ)*((iteratedDeriv 6 φ z.re:ℝ):ℂ))-
        ((deriv κ (z.im/u₀)/u₀:ℝ):ℂ)*densityJet 5 φ z := by
  have hc := densityCutoff_hasFDerivAt hκ u₀ z
  have hj := (densityJet_differentiable hφ 5 z).hasFDerivAt
  have hh := hc.mul hj
  change HasFDerivAt (averagingDensityExtension κ φ u₀) _ z at hh
  rw [greenDerivative,hh.fderiv]
  have hg := densityJet_green 5 hφ z
  unfold greenDerivative at hg
  simp [smul_eq_mul] at *
  linear_combination (κ (z.im/u₀):ℂ)*hg

lemma smooth_iteratedDeriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k φ) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hφ
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

lemma densityJet_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) :
    ContDiff ℝ ∞ (densityJet n φ) := by
  apply ContDiff.sum
  intro k hk
  have hd := smooth_iteratedDeriv hφ k
  have hx := ofRealCLM.contDiff.comp (hd.comp reCLM.contDiff)
  have hy : ContDiff ℝ ∞ (fun z : ℂ => (I*z.im)^k) :=
    (contDiff_const.mul (ofRealCLM.contDiff.comp imCLM.contDiff)).pow k
  exact (hy.div_const (k.factorial:ℂ)).mul hx

lemma averagingDensityExtension_contDiff {κ φ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hφ : ContDiff ℝ ∞ φ) (u₀ : ℝ) :
    ContDiff ℝ ∞ (averagingDensityExtension κ φ u₀) :=
  (ofRealCLM.contDiff.comp (hκ.comp (imCLM.contDiff.div_const u₀))).mul
    (densityJet_contDiff hφ 5)

lemma compactSupport_iteratedDeriv {φ : ℝ → ℝ} (hc : HasCompactSupport φ) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k φ) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hc
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- A bound on the first seven derivatives of the fixed density.
It is chosen before any holomorphic function or strip height. -/
theorem density_derivatives_bounded {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ,0≤C ∧ ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x|≤C := by
  have hb (k : ℕ) : ∃ C : ℝ,0≤C ∧ ∀ x,|iteratedDeriv k φ x|≤C := by
    obtain ⟨C,hC⟩ := (hφ.continuous_iteratedDeriv k (by simp)).bounded_above_of_compact_support
      (compactSupport_iteratedDeriv hc k)
    refine ⟨C,(norm_nonneg _).trans (hC 0),?_⟩
    simpa only [Real.norm_eq_abs] using hC
  choose B hB hbound using hb
  refine ⟨∑ k ∈ Finset.range 7,B k,Finset.sum_nonneg (fun k _ => hB k),?_⟩
  intro k hk x
  exact (hbound k x).trans (Finset.single_le_sum (fun j _ => hB j)
    (Finset.mem_range.mpr (by omega)))

lemma densityJet_norm_le {φ : ℝ → ℝ} {C : ℝ}
    (_hC : 0≤C) (hb : ∀ k ≤ 5,∀ x,|iteratedDeriv k φ x|≤C)
    {z : ℂ} (hz : |z.im|≤1) :
    ‖densityJet 5 φ z‖≤6*C := by
  unfold densityJet
  calc
    _ ≤ ∑ k ∈ Finset.range 6,‖densityJetTerm k φ z‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range 6,C := by
      apply Finset.sum_le_sum
      intro k hk
      have hf : (1:ℝ)≤k.factorial := by exact_mod_cast (Nat.factorial_pos k)
      have hp : |z.im|^k≤1 := pow_le_one₀ (abs_nonneg _) hz
      simp only [densityJetTerm,norm_mul,norm_div,norm_pow,norm_I,Complex.norm_real,
        Real.norm_eq_abs,one_mul,Complex.norm_natCast]
      have hdiv : |z.im|^k/(k.factorial:ℝ)≤(1:ℝ) :=
        (div_le_one (by positivity)).mpr (hp.trans hf)
      exact (mul_le_mul hdiv
        (hb k (by simp only [Finset.mem_range] at hk; omega) z.re)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
    _ = 6*C := by simp

def densityVerticalBump : ContDiffBump (0:ℝ) :=
  ⟨1/2,3/4,by norm_num,by norm_num⟩

lemma densityVerticalBump_deriv_zero {x : ℝ} (hx : |x|<1/2) :
    deriv (densityVerticalBump : ℝ → ℝ) x=0 := by
  have hn : ∀ᶠ y in nhds x,|y|<1/2 :=
    (continuous_abs.tendsto x).eventually_lt_const hx
  have he : (densityVerticalBump : ℝ → ℝ)=ᶠ[nhds x] fun _ => 1 := by
    filter_upwards [hn] with y hy
    apply densityVerticalBump.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,densityVerticalBump] using hy.le
  simpa only [deriv_const] using he.deriv_eq

lemma densityVerticalBump_derivative_bounded :
    ∃ D : ℝ,0≤D ∧ ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x|≤D := by
  have hc : ContDiff ℝ ∞ (densityVerticalBump : ℝ → ℝ) := densityVerticalBump.contDiff
  obtain ⟨D,hD⟩ := (hc.continuous_deriv (by simp)).bounded_above_of_compact_support
    densityVerticalBump.hasCompactSupport.deriv
  exact ⟨D,(norm_nonneg _).trans (hD 0),by simpa only [Real.norm_eq_abs] using hD⟩

/-- Uniform order-five decay, including the transition of the actual
cutoff. This gives the polynomial dependence on reciprocal strip height. -/
theorem averagingDensityExtension_bound {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x|≤C)
    (hd : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x|≤D)
    {u₀ : ℝ} (hu₀ : 0<u₀) (hu₁ : u₀≤1) {z : ℂ} (hz : z.im ∈ Icc 0 u₀) :
    ‖greenDerivative (averagingDensityExtension densityVerticalBump φ u₀) z‖≤
      (C+192*C*D/u₀^6)*z.im^5 := by
  have hc : ContDiff ℝ ∞ (densityVerticalBump : ℝ → ℝ) := densityVerticalBump.contDiff
  have hy0 : 0≤z.im := hz.1
  rw [averagingDensityExtension_green hc hφ]
  have hy : |z.im|≤1 := by rw [abs_of_nonneg hz.1]; exact hz.2.trans hu₁
  have hj := densityJet_norm_le hC (fun k hk => hb k (by omega)) hy
  have hk : ‖(densityVerticalBump (z.im/u₀):ℝ)‖≤1 := by
    rw [Real.norm_of_nonneg densityVerticalBump.nonneg]
    exact densityVerticalBump.le_one
  have ht : ‖(densityVerticalBump (z.im/u₀):ℂ)*
      (I*(I*z.im)^5/((5:ℕ).factorial:ℂ)*((iteratedDeriv 6 φ z.re:ℝ):ℂ))‖≤C*z.im^5 := by
    simp only [norm_mul,norm_div,norm_pow,norm_I,Complex.norm_real,
      Real.norm_eq_abs,one_mul,abs_of_nonneg hz.1,Complex.norm_natCast]
    have hs : z.im^5/((5:ℕ).factorial:ℝ)≤z.im^5 := by
      norm_num
      nlinarith [pow_nonneg hz.1 5]
    have hkabs : |densityVerticalBump (z.im/u₀)|≤1 := by
      simpa only [Real.norm_eq_abs] using hk
    have hi := mul_le_mul hs (hb 6 le_rfl z.re)
      (abs_nonneg _) (pow_nonneg hz.1 5)
    exact (mul_le_mul hkabs hi
      (mul_nonneg (div_nonneg (pow_nonneg hz.1 5) (by positivity)) (abs_nonneg _))
      zero_le_one).trans_eq (by rw [one_mul,mul_comm])
  have htail : ‖((deriv (densityVerticalBump : ℝ → ℝ) (z.im/u₀)/u₀:ℝ):ℂ)*
      densityJet 5 φ z‖≤192*C*D/u₀^6*z.im^5 := by
    by_cases hsmall : |z.im/u₀|<1/2
    · rw [densityVerticalBump_deriv_zero hsmall]
      simp only [zero_div,Complex.ofReal_zero,zero_mul,norm_zero]
      positivity
    · have hlow : u₀/2≤z.im := by
        rw [abs_of_nonneg (div_nonneg hz.1 hu₀.le)] at hsmall
        have hs : 1/2≤z.im/u₀ := le_of_not_gt hsmall
        have hm := (le_div_iff₀ hu₀).mp hs
        linarith
      have hp : u₀^5≤32*z.im^5 := by
        have h := pow_le_pow_left₀ (by positivity : (0:ℝ)≤u₀/2) hlow 5
        norm_num [div_pow] at h
        linarith
      have he : D/u₀*(6*C)≤192*C*D/u₀^6*z.im^5 := by
        have he' : D/u₀*(6*C)≤(192*C*D*z.im^5)/u₀^6 := by
          apply (le_div_iff₀ (pow_pos hu₀ 6)).mpr
          field_simp
          nlinarith only [mul_nonneg (mul_nonneg hC hD) (sub_nonneg.mpr hp)]
        exact he'.trans_eq (by ring)
      calc
        _ = |deriv (densityVerticalBump : ℝ → ℝ) (z.im/u₀)|/u₀*‖densityJet 5 φ z‖ := by
          simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hu₀]
        _ ≤ D/u₀*(6*C) := mul_le_mul
          (div_le_div_of_nonneg_right (hd _) hu₀.le) hj (norm_nonneg _) (by positivity)
        _ ≤ _ := he
  exact (norm_sub_le _ _).trans ((add_le_add ht htail).trans_eq (by ring))

end HighDimPolya

end
end

/-! ## Cauchy–Green on the upper strip

The finite-height formula uses the averaging extension and an
arbitrary holomorphic function. It is an analytic ingredient, not a
quantum count or a trace-log estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Complex Set MeasureTheory Filter
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

lemma greenDerivative_mul_holomorphic {Φ G : ℂ → ℂ} {z : ℂ}
    (hΦ : DifferentiableAt ℝ Φ z) (hG : DifferentiableAt ℂ G z) :
    greenDerivative (fun w => Φ w*G w) z=G z*greenDerivative Φ z := by
  have hg := hG.hasDerivAt.complexToReal_fderiv
  have hh := hΦ.hasFDerivAt.mul hg
  change HasFDerivAt (fun w => Φ w*G w) _ z at hh
  rw [greenDerivative,hh.fderiv]
  simp only [add_apply,smul_apply,one_apply_eq_self,smul_eq_mul]
  unfold greenDerivative
  ring

lemma greenDerivative_averagingDensity_continuous {κ φ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hφ : ContDiff ℝ ∞ φ) (u₀ : ℝ) :
    Continuous (greenDerivative (averagingDensityExtension κ φ u₀)) := by
  change Continuous (fun z => greenDerivative (averagingDensityExtension κ φ u₀) z)
  simp_rw [averagingDensityExtension_green hκ hφ]
  have hkd := hκ.continuous_deriv (by simp)
  have hφd := hφ.continuous_iteratedDeriv 6 (by simp)
  have hj := (densityJet_contDiff hφ 5).continuous
  fun_prop

lemma averagingDensityExtension_top (φ : ℝ → ℝ) {u₀ : ℝ}
    (hu₀ : 0<u₀) (x : ℝ) :
    averagingDensityExtension densityVerticalBump φ u₀ (x+u₀*I)=0 := by
  have hk : densityVerticalBump (1:ℝ)=0 :=
    densityVerticalBump.zero_of_le_dist (by norm_num [densityVerticalBump])
  simp [averagingDensityExtension,hu₀.ne',hk]

lemma tsupport_iteratedDeriv_subset (φ : ℝ → ℝ) (k : ℕ) :
    tsupport (iteratedDeriv k φ) ⊆ tsupport φ := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]; exact Subset.rfl
  | succ k ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

lemma averagingDensityExtension_side (φ : ℝ → ℝ) {x : ℝ}
    (hx : x∉tsupport φ) (u₀ y : ℝ) :
    averagingDensityExtension densityVerticalBump φ u₀ (x+y*I)=0 := by
  have hd (k : ℕ) : iteratedDeriv k φ x=0 :=
    image_eq_zero_of_notMem_tsupport (fun hk => hx (tsupport_iteratedDeriv_subset φ k hk))
  simp [averagingDensityExtension,densityJet,densityJetTerm,hd]

/-- The source Cauchy--Green identity at every positive lower height.
The three other sides vanish because of the density support
and the vertical cutoff. -/
theorem averagingDensity_cauchyGreen {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {a b u₀ η : ℝ}
    (hab : a≤b) (hu₀ : 0<u₀) (_hη : 0<η) (hηu : η≤u₀)
    (ha : a∉tsupport φ) (hb : b∉tsupport φ)
    (G : ℂ → ℂ) (hGc : ContinuousOn G (Icc a b ×ℂ Icc η u₀))
    (hGd : ∀ z ∈ Ioo a b ×ℂ Ioo η u₀,DifferentiableAt ℂ G z) :
    (∫ x in a..b,averagingDensityExtension densityVerticalBump φ u₀ (x+η*I)*G (x+η*I))=
      ∫ x in a..b,∫ y in η..u₀,
        G (x+y*I)*greenDerivative
          (averagingDensityExtension densityVerticalBump φ u₀) (x+y*I) := by
  let Φ := averagingDensityExtension densityVerticalBump φ u₀
  have hκ : ContDiff ℝ ∞ (densityVerticalBump : ℝ → ℝ) := densityVerticalBump.contDiff
  have hΦ := averagingDensityExtension_contDiff hκ hφ u₀
  have hgreen := greenDerivative_averagingDensity_continuous hκ hφ u₀
  have hrect : (uIcc (a+η*I:ℂ).re (b+u₀*I:ℂ).re ×ℂ
      uIcc (a+η*I:ℂ).im (b+u₀*I:ℂ).im)=Icc a b ×ℂ Icc η u₀ := by
    simp [uIcc_of_le hab,uIcc_of_le hηu]
  have hd (z : ℂ) (hz : z∈Ioo a b ×ℂ Ioo η u₀) :
      HasFDerivAt (fun w => Φ w*G w)
        ((G z) • fderiv ℝ Φ z+(Φ z) • ((deriv G z) • (1:ℂ →L[ℝ] ℂ))) z := by
    convert (hΦ.differentiable (by simp) z).hasFDerivAt.mul
      (hGd z hz).hasDerivAt.complexToReal_fderiv using 1
    ext v
    simp only [add_apply,smul_apply]
    abel
  have hdef (z : ℂ) :
      I*(((G z) • fderiv ℝ Φ z+(Φ z) • ((deriv G z) • (1:ℂ →L[ℝ] ℂ))) 1)-
        (((G z) • fderiv ℝ Φ z+(Φ z) • ((deriv G z) • (1:ℂ →L[ℝ] ℂ))) I)=
      G z*greenDerivative Φ z := by
    simp only [add_apply,smul_apply,one_apply_eq_self,smul_eq_mul,
      greenDerivative]
    ring
  have hi : IntegrableOn (fun z => G z*greenDerivative Φ z)
      (Icc a b ×ℂ Icc η u₀) :=
    (hGc.mul hgreen.continuousOn).integrableOn_compact
      (isCompact_Icc.reProdIm isCompact_Icc)
  have H := integral_boundary_rect_of_continuousOn_of_hasFDerivAt_real
    (fun z => Φ z*G z)
    (fun z => (G z) • fderiv ℝ Φ z+(Φ z) • ((deriv G z) • (1:ℂ →L[ℝ] ℂ)))
    (a+η*I) (b+u₀*I)
    (by rw [hrect]; exact hΦ.continuous.continuousOn.mul hGc)
    (by simpa only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,
      zero_mul,sub_zero,add_im,mul_im,mul_one,zero_add,add_zero,min_eq_left hab,
      max_eq_right hab,min_eq_left hηu,max_eq_right hηu] using hd)
    (by simp only [hrect,smul_eq_mul,hdef]; exact hi)
  simp only [smul_eq_mul,hdef] at H
  simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,
    zero_mul,sub_zero,add_im,mul_im,mul_one,zero_add,add_zero,
    Φ,averagingDensityExtension_top φ hu₀,averagingDensityExtension_side φ ha,
    averagingDensityExtension_side φ hb,intervalIntegral.integral_zero,
    sub_zero,add_zero] at H
  exact H

end HighDimPolya

end
end

/-! ## Regular Boundary Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Complex Filter MeasureTheory Set
open scoped Topology Interval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

theorem averagingDensity_boundary_norm_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {C D M N : ℝ} (hC : 0≤C) (hD : 0≤D) (hM : 0≤M) (_hN : 0≤N)
    (hφbd : ∀ k ≤ 6,∀ x, |iteratedDeriv k φ x|≤C)
    (hκbd : ∀ x, |deriv (densityVerticalBump : ℝ → ℝ) x|≤D)
    {a b u₀ : ℝ} (hab : a≤b) (hu₀ : 0<u₀) (hu₁ : u₀≤1)
    (ha : a∉tsupport φ) (hb : b∉tsupport φ)
    {O : Set ℂ} (hO : IsOpen O) (hstrip : Icc a b ×ℂ Ioc 0 u₀ ⊆ O)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F O)
    (hNbd : ∀ z∈Icc a b ×ℂ Ioc 0 u₀, ‖F z‖≤N)
    (j : ℕ) (hj : j≤5)
    (hMbd : ∀ z∈Icc a b ×ℂ Ioc 0 u₀, z.im^j * ‖F z‖≤M)
    (hlim : ∀ᵐ x : ℝ ∂volume.restrict (Icc a b),
      Tendsto (fun u : ℝ => F ((x:ℂ)+(u:ℂ)*I)) (𝓝[>] 0) (𝓝 (F (x:ℂ)))) :
    IntegrableOn (fun x : ℝ => (φ x:ℂ)*F (x:ℂ)) (Icc a b) volume ∧
      ‖∫ x in Icc a b,(φ x:ℂ)*F (x:ℂ)‖ ≤ M*(C+192*C*D/u₀^6)*(b-a)*u₀ := by
  let μ := volume.restrict (Icc a b)
  let Φ := averagingDensityExtension densityVerticalBump φ u₀
  let B := C+192*C*D/u₀^6
  let L : Filter ℝ := 𝓝[>] (0:ℝ)
  let integrand := fun (u x : ℝ) => Φ ((x:ℂ)+(u:ℂ)*I)*F ((x:ℂ)+(u:ℂ)*I)
  let boundary := fun x : ℝ => (φ x:ℂ)*F (x:ℂ)
  have hΦ : Continuous Φ :=
    (averagingDensityExtension_contDiff densityVerticalBump.contDiff hφ u₀).continuous
  have hB : 0≤B := by dsimp only [B]; positivity
  have hzxy (x u : ℝ) : ((x:ℂ)+(u:ℂ)*I).re=x ∧ ((x:ℂ)+(u:ℂ)*I).im=u := by
    constructor <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hrect (η : ℝ) (hη : 0<η) :
      Icc a b ×ℂ Icc η u₀ ⊆ Icc a b ×ℂ Ioc 0 u₀ := by
    intro z hz
    exact mem_reProdIm.mpr ⟨hz.1,hη.trans_le hz.2.1,hz.2.2⟩
  have hBulk (η : ℝ) (hη : 0<η) (hη₀ : η≤u₀) :
      ‖∫ x in Icc a b, integrand η x‖≤M*B*(b-a)*u₀ := by
    have he := averagingDensity_cauchyGreen hφ hab hu₀ hη hη₀ ha hb F
      (hF.continuousOn.mono ((hrect η hη).trans hstrip))
      (fun z hz => by
        have hz' : z∈O := hstrip (mem_reProdIm.mpr
          ⟨⟨hz.1.1.le,hz.1.2.le⟩,hη.trans hz.2.1,hz.2.2.le⟩)
        exact (hF z hz').differentiableAt (hO.mem_nhds hz'))
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at he
    change ‖∫ x in Icc a b, Φ ((x:ℂ)+(η:ℂ)*I)*F ((x:ℂ)+(η:ℂ)*I)‖≤_
    rw [he]
    have hi (x : ℝ) (hx : x∈Icc a b) (u : ℝ) (hu : u∈Ioc η u₀) :
        ‖F ((x:ℂ)+(u:ℂ)*I)*greenDerivative Φ ((x:ℂ)+(u:ℂ)*I)‖≤M*B := by
      let z := (x:ℂ)+(u:ℂ)*I
      have ht : z∈Icc a b ×ℂ Ioc 0 u₀ := mem_reProdIm.mpr (by
        dsimp only [z]
        rw [(hzxy x u).1,(hzxy x u).2]
        exact ⟨hx,hη.trans hu.1,hu.2⟩)
      have hz0 : 0≤z.im := ht.2.1.le
      have hz1 : z.im≤1 := ht.2.2.trans hu₁
      have hgreen := averagingDensityExtension_bound hφ hC hD hφbd hκbd hu₀ hu₁
        (show z.im∈Icc 0 u₀ from ⟨hz0,ht.2.2⟩)
      change ‖F z*greenDerivative Φ z‖≤_
      rw [norm_mul]
      calc
        _ ≤ ‖F z‖*(B*z.im^5) := mul_le_mul_of_nonneg_left hgreen (norm_nonneg _)
        _ = (z.im^j*‖F z‖)*B*z.im^(5-j) := by
          have hp : z.im^5=z.im^j*z.im^(5-j) := by rw [← pow_add,Nat.add_sub_of_le hj]
          rw [hp]
          ring
        _ ≤ (M*B)*1 := mul_le_mul (mul_le_mul_of_nonneg_right (hMbd z ht) hB)
          (pow_le_one₀ hz0 hz1) (pow_nonneg hz0 _) (mul_nonneg hM hB)
        _ = _ := mul_one _
    have hin (x : ℝ) (hx : x∈Icc a b) :
        ‖∫ u in η..u₀,F ((x:ℂ)+(u:ℂ)*I)*greenDerivative Φ ((x:ℂ)+(u:ℂ)*I)‖≤M*B*u₀ := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := η) (b := u₀)
        (C := M*B) (fun u hu => hi x hx u (by rwa [uIoc_of_le hη₀] at hu))
      rw [abs_of_nonneg (sub_nonneg.mpr hη₀)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM hB))
    have ho := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := M*B*u₀) (fun x hx => hin x (Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at hx)))
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at ho
    exact ho.trans_eq (by ring)
  have hsmall : ∀ᶠ u : ℝ in L,0<u ∧ u≤u₀ := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
      (gt_mem_nhds hu₀).filter_mono (show L≤𝓝 0 from nhdsWithin_le_nhds)] with u hu hu'
    exact ⟨hu,hu'.le⟩
  have hcont (u : ℝ) (hu : 0<u) (hu' : u≤u₀) : ContinuousOn (integrand u) (Icc a b) := by
    have hv : Continuous (fun x : ℝ => (x:ℂ)+(u:ℂ)*I) := by fun_prop
    exact (hΦ.comp hv).continuousOn.mul (hF.continuousOn.comp hv.continuousOn (fun x hx =>
      hstrip (mem_reProdIm.mpr (by rw [(hzxy x u).1,(hzxy x u).2]; exact ⟨hx,hu,hu'⟩))))
  have hCbound (u : ℝ) (hu : 0<u) (hu' : u≤u₀) (x : ℝ) (hx : x∈Icc a b) :
      ‖integrand u x‖≤6*C*N := by
    let z := (x:ℂ)+(u:ℂ)*I
    have hnorm : ‖Φ z‖≤6*C := by
      have hjet : ‖densityJet 5 φ z‖≤6*C := densityJet_norm_le hC
        (fun k hk => hφbd k (hk.trans (by norm_num))) (by
          dsimp only [z]
          rw [(hzxy x u).2,abs_of_pos hu]
          exact hu'.trans hu₁)
      have hcut : ‖(densityVerticalBump (z.im/u₀):ℂ)‖≤1 := by
        rw [Complex.norm_real,Real.norm_of_nonneg densityVerticalBump.nonneg]
        exact densityVerticalBump.le_one
      dsimp only [Φ,averagingDensityExtension]
      rw [norm_mul]
      exact (mul_le_mul hcut hjet (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [show integrand u x=Φ z*F z from rfl,norm_mul]
    exact mul_le_mul hnorm (hNbd _ (mem_reProdIm.mpr (by
      dsimp only [z]
      rw [(hzxy x u).1,(hzxy x u).2]
      exact ⟨hx,hu,hu'⟩))) (norm_nonneg _) (by positivity)
  have hφreal (x : ℝ) : Φ (x:ℂ)=(φ x:ℂ) := by
    have he : densityVerticalBump 0=1 := densityVerticalBump.one_of_mem_closedBall (by
      norm_num [Metric.mem_closedBall,Real.dist_eq,densityVerticalBump])
    simp only [Φ,averagingDensityExtension,Complex.ofReal_im,zero_div,he,Complex.ofReal_one,one_mul,
      densityJet_real]
  have hlim' : ∀ᵐ x : ℝ ∂μ,Tendsto (fun u => integrand u x) L (𝓝 (boundary x)) := by
    filter_upwards [hlim] with x hx
    have hvc : ContinuousAt (fun u : ℝ => (x:ℂ)+(u:ℂ)*I) (0:ℝ) :=
      (show Continuous (fun u : ℝ => (x:ℂ)+(u:ℂ)*I) by fun_prop).continuousAt
    have hv : Tendsto (fun u : ℝ => (x:ℂ)+(u:ℂ)*I) L (𝓝 (x:ℂ)) := by
      simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hvc.tendsto.mono_left nhdsWithin_le_nhds
    have hh := (hΦ.continuousAt.tendsto.comp hv).mul hx
    simpa only [integrand,boundary,hφreal,Function.comp_def] using hh
  have hm : ∀ᶠ u : ℝ in L,AEStronglyMeasurable (integrand u) μ :=
    hsmall.mono fun u hu => (hcont u hu.1 hu.2).integrableOn_Icc.aestronglyMeasurable
  have hd : ∀ᶠ u : ℝ in L, ∀ᵐ x ∂μ,‖integrand u x‖≤(6*C*N:ℝ) := by
    filter_upwards [hsmall] with u hu
    exact (ae_restrict_mem measurableSet_Icc).mono (hCbound u hu.1 hu.2)
  have hint : Integrable (fun _ : ℝ => (6*C*N:ℝ)) μ := integrable_const _
  let clip := fun u : ℝ => if 0<u ∧ u≤u₀ then u else u₀
  have hclip (u : ℝ) : 0<clip u ∧ clip u≤u₀ := by
    dsimp only [clip]
    split_ifs with h
    · exact h
    · exact ⟨hu₀,le_rfl⟩
  have hm' (u : ℝ) : AEStronglyMeasurable (integrand (clip u)) μ :=
    (hcont _ (hclip u).1 (hclip u).2).integrableOn_Icc.aestronglyMeasurable
  have hlimc : ∀ᵐ x ∂μ, Tendsto (fun u => integrand (clip u) x) L (𝓝 (boundary x)) := by
    filter_upwards [hlim'] with x hx
    apply hx.congr'
    filter_upwards [hsmall] with u hu
    simp only [clip,ite_eq_left hu]
  have hmeas := aestronglyMeasurable_of_tendsto_ae L hm' hlimc
  have hfbd : ∀ᵐ x ∂μ,‖boundary x‖≤(6*C*N:ℝ) := by
    filter_upwards [hlim',ae_restrict_mem measurableSet_Icc] with x hx hx'
    exact le_of_tendsto hx.norm (hsmall.mono fun u hu => hCbound u hu.1 hu.2 x hx')
  have hlimI := tendsto_integral_filter_of_dominated_convergence (fun _ => (6*C*N:ℝ)) hm hd hint hlim'
  refine ⟨hint.mono' hmeas hfbd,?_⟩
  exact le_of_tendsto hlimI.norm (hsmall.mono fun u hu => hBulk u hu.1 hu.2)

end HighDimPolya

end
end

/-! ## Finite Trace Continuous -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

def finiteOperatorTraceCLM : (H →L[ℂ] H) →L[ℂ] ℂ :=
  let b := stdOrthonormalBasis ℂ H
  ∑ i : Fin (Module.finrank ℂ H), (innerSL ℂ (b i)).comp (ContinuousLinearMap.apply ℂ H (b i))

lemma finiteOperatorTraceCLM_sum (A : H →L[ℂ] H) :
    let b := stdOrthonormalBasis ℂ H
    finiteOperatorTraceCLM A = ∑ i,⟪b i,A (b i)⟫_ℂ := by
  simp only [finiteOperatorTraceCLM,sum_apply,comp_apply,apply_apply,innerSL_apply_apply]

theorem finiteOperatorTraceCLM_apply (A : H →L[ℂ] H) :
    finiteOperatorTraceCLM A = LinearMap.trace ℂ H A.toLinearMap := by
  classical
  let b := stdOrthonormalBasis ℂ H
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis,Matrix.trace,finiteOperatorTraceCLM_sum]
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis,OrthonormalBasis.repr_apply_apply,ContinuousLinearMap.coe_coe]
  rfl

theorem finiteOperatorTrace_norm_le_dim_mul (A : H →L[ℂ] H) :
    ‖finiteOperatorTraceCLM A‖≤(Module.finrank ℂ H:ℝ)*‖A‖ := by
  let b := stdOrthonormalBasis ℂ H
  rw [finiteOperatorTraceCLM_sum]
  change ‖∑ i,⟪b i,A (b i)⟫_ℂ‖≤_
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin (Module.finrank ℂ H),‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hn : ‖b i‖=1 := b.orthonormal.norm_eq_one i
      exact (norm_inner_le_norm _ _).trans (by
        rw [hn,one_mul]
        simpa only [hn,mul_one] using A.le_opNorm (b i))
    _ = _ := by simp [nsmul_eq_mul]

theorem finiteOperatorTrace_norm_le_traceNorm (A : H →L[ℂ] H) :
    ENNReal.ofReal ‖finiteOperatorTraceCLM A‖≤extendedTraceNorm A := by
  let b := stdOrthonormalBasis ℂ H
  rw [finiteOperatorTraceCLM_sum]
  exact (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans
    (finite_orthonormal_trace_le A b.orthonormal b.orthonormal)

end HighDimPolya

end
end

/-! ## Paired YBoundary Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Complex Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

theorem SupportedDirectionalMultiplierPath.sectionY_trace_average_bound {d : ℕ}
    {support : Set (Ambient d)} {f : ℂ → Ambient d → ℂ} {T : Set ℂ} {sign : Bool} {rate : ℝ}
    (path : SupportedDirectionalMultiplierPath support f T sign rate) (hT : IsOpen T)
    {H G ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (L : G →L[ℂ] H) (basis : HilbertBasis ι ℂ G)
    {l a : ℝ} (hl : 0<l) (hrate : 0<rate) (ha : 0≤a)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hφbd : ∀ k ≤ 6,∀ x, |iteratedDeriv k φ x|≤C)
    (hκbd : ∀ x, |deriv (densityVerticalBump : ℝ → ℝ) x|≤D)
    {x₀ x₁ u₀ : ℝ} (hxx : x₀≤x₁) (hu : 0<u₀) (hsmall : u₀≤1)
    (hx₀ : x₀∉tsupport φ) (hx₁ : x₁∉tsupport φ)
    (hrect : Icc x₀ x₁ ×ℂ Icc 0 u₀ ⊆ T) :
    let Y := path.sectionY V S L l a
    let F := fun z => LinearMap.trace ℂ G (Y z).toLinearMap
    IntegrableOn (fun x : ℝ => (φ x:ℂ)*F (x:ℂ)) (Icc x₀ x₁) volume ∧
      ‖∫ x in Icc x₀ x₁,(φ x:ℂ)*F (x:ℂ)‖ ≤
        (a*(hilbertSchmidtEnergy L basis).toReal/(l*rate))*(C+192*C*D/u₀^6)*(x₁-x₀)*u₀ := by
  let Y := path.sectionY V S L l a
  let F := fun z => finiteOperatorTraceCLM (Y z)
  let O : Set ℂ := T∩{z | 0<z.im}
  let N : ℝ := 2*(Module.finrank ℂ G:ℝ)
  let M : ℝ := a*(hilbertSchmidtEnergy L basis).toReal/(l*rate)
  have hO : IsOpen O := hT.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hstrip : Icc x₀ x₁ ×ℂ Ioc 0 u₀ ⊆ O := by
    intro z hz
    exact ⟨hrect (mem_reProdIm.mpr ⟨hz.1,hz.2.1.le,hz.2.2⟩),hz.2.1⟩
  obtain ⟨hYhol,hYcost⟩ := path.finite_Y_holomorphic_costs V S hS L basis hl hrate ha
  have hF : DifferentiableOn ℂ F O := by
    change DifferentiableOn ℂ ((finiteOperatorTraceCLM : (G →L[ℂ] G) →L[ℂ] ℂ) ∘ Y) O
    exact finiteOperatorTraceCLM.differentiable.comp_differentiableOn hYhol
  have hNbd (z : ℂ) (hz : z∈Icc x₀ x₁ ×ℂ Ioc 0 u₀) : ‖F z‖≤N := by
    exact (finiteOperatorTrace_norm_le_dim_mul (Y z)).trans
      ((mul_le_mul_of_nonneg_left (hYcost z (hstrip hz).1 hz.2.1).1 (Nat.cast_nonneg _)).trans_eq
        (by dsimp only [N]; ring))
  have hMbd (z : ℂ) (hz : z∈Icc x₀ x₁ ×ℂ Ioc 0 u₀) : z.im^1*‖F z‖≤M := by
    let E := (hilbertSchmidtEnergy L basis).toReal
    have hpos : 0<z.im := hz.2.1
    have hcost := (finiteOperatorTrace_norm_le_traceNorm (Y z)).trans (hYcost z (hstrip hz).1 hpos).2.2
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost
    have hbound : ‖F z‖≤a*(l*(rate*z.im))⁻¹*E := by
      simpa only [F,E,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_ofReal
        (by positivity [show 0≤E from ENNReal.toReal_nonneg] : 0≤a*(l*(rate*z.im))⁻¹*E)] using hreal
    rw [pow_one]
    calc
      _ ≤ z.im*(a*(l*(rate*z.im))⁻¹*E) := mul_le_mul_of_nonneg_left hbound hpos.le
      _ = M := by
        change _=a*E/(l*rate)
        field_simp [hl.ne',hrate.ne',hpos.ne']
  have hreal (x : ℝ) (hx : x∈Icc x₀ x₁) : (x:ℂ)∈T := by
    apply hrect
    exact mem_reProdIm.mpr (by simpa only [Complex.ofReal_re,Complex.ofReal_im] using
      (show x∈Icc x₀ x₁ ∧ (0:ℝ)∈Icc 0 u₀ from ⟨hx,le_rfl,hu.le⟩))
  have hlim : ∀ᵐ x : ℝ ∂volume.restrict (Icc x₀ x₁),
      Tendsto (fun u : ℝ => F ((x:ℂ)+(u:ℂ)*I)) (𝓝[>] 0) (𝓝 (F (x:ℂ))) := by
    filter_upwards [path.sectionY_ae_real_boundary_on_compact V hT S hS hl hrate L ha isCompact_Icc hreal]
      with x hx
    exact finiteOperatorTraceCLM.continuous.continuousAt.tendsto.comp hx
  have h := averagingDensity_boundary_norm_le hφ hC hD
    (by dsimp only [M]; exact div_nonneg (mul_nonneg ha ENNReal.toReal_nonneg) (mul_nonneg hl.le hrate.le))
    (by dsimp only [N]; positivity) hφbd hκbd hxx hu hsmall hx₀ hx₁ hO hstrip F hF hNbd 1
    (by decide) hMbd hlim
  simpa only [F,M,finiteOperatorTraceCLM_apply] using h

end HighDimPolya

end
end

/-! ## Paired YProduct Trace -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

section Sandwich
variable {G H ι : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem extendedTraceNorm_adjoint_sandwich (L : G →L[ℂ] H) (basis : HilbertBasis ι ℂ G)
    (C : H →L[ℂ] H) (R : G →L[ℂ] G) (hL : hilbertSchmidtEnergy L basis<⊤) :
    extendedTraceNorm ((adjoint L).comp (C.comp (L.comp R)))≤
      ENNReal.ofReal (‖C‖*‖R‖*(hilbertSchmidtEnergy L basis).toReal) := by
  by_cases hr : R=0
  · simp [hr,extendedTraceNorm_zero]
  let C' := (‖R‖:ℂ) • C
  let R' := ((‖R‖⁻¹:ℝ):ℂ) • R
  have hRpos : 0<‖R‖ := norm_pos_iff.mpr hr
  have hR' : ‖R'‖≤1 := by
    dsimp only [R']
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hRpos.le),
      inv_mul_cancel₀ hRpos.ne']
  have he : (adjoint L).comp (C.comp (L.comp R))=(adjoint L).comp (C'.comp (L.comp R')) := by
    ext v
    simp only [C',R',comp_apply,smul_apply,map_smul,smul_smul]
    rw [← Complex.ofReal_mul,inv_mul_cancel₀ hRpos.ne',Complex.ofReal_one,one_smul]
  rw [he]
  refine (extendedTraceNorm_adjoint_sandwich_contraction L basis C' R' hL hR').trans_eq ?_
  congr 1
  dsimp only [C']
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg R)]
  ring

theorem pairedDampedResponse_mul_traceNorm_le [FiniteDimensional ℂ G]
    (sign : ℝ) {a : ℝ} (ha : 0≤a) (L : G →L[ℂ] H) (basis : HilbertBasis ι ℂ G)
    (C : H →L[ℂ] H) (hL : hilbertSchmidtEnergy L basis<⊤) (B : G →L[ℂ] G)
    (hZ : ∀ v, 0 ≤ -sign*(⟪v,(adjoint L).comp (C.comp L) v⟫_ℂ).im) :
    extendedTraceNorm (pairedDampedResponse sign a ((adjoint L).comp (C.comp L))*B)≤
      ENNReal.ofReal (a*‖C‖*‖B‖*(hilbertSchmidtEnergy L basis).toReal) := by
  let Z := (adjoint L).comp (C.comp L)
  let R := Ring.inverse (pairedDamping sign a Z)
  have hR : ‖R‖≤1 := (pairedDamping_inverse_contraction sign ha Z hZ).2
  have he : pairedDampedResponse sign a Z*B=(adjoint L).comp (((a:ℂ) • C).comp (L.comp (R*B))) := by
    ext v
    change (a:ℂ) • (adjoint L) (C (L (R (B v)))) = (adjoint L) (((a:ℂ) • C) (L (R (B v))))
    simp only [smul_apply,map_smul]
  change extendedTraceNorm (pairedDampedResponse sign a Z*B)≤_
  rw [he]
  have hb : ‖R*B‖≤‖B‖ :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hR (norm_nonneg B)).trans_eq (one_mul _))
  refine (extendedTraceNorm_adjoint_sandwich L basis ((a:ℂ) • C) (R*B) hL).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (mul_nonneg ha (norm_nonneg _)))
    ENNReal.toReal_nonneg

end Sandwich

theorem finite_trace_damped_pair_le {Gi Gj H ι : Type*}
    [NormedAddCommGroup Gi] [InnerProductSpace ℂ Gi] [CompleteSpace Gi] [FiniteDimensional ℂ Gi]
    [NormedAddCommGroup Gj] [InnerProductSpace ℂ Gj] [CompleteSpace Gj] [FiniteDimensional ℂ Gj]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Yi : Gi →L[ℂ] Gi) (J : Gj →L[ℂ] Gi)
    (sign : ℝ) {a : ℝ} (ha : 0≤a) (L : Gj →L[ℂ] H) (basis : HilbertBasis ι ℂ Gj)
    (C : H →L[ℂ] H) (hL : hilbertSchmidtEnergy L basis<⊤)
    (hZ : ∀ v, 0 ≤ -sign*(⟪v,(adjoint L).comp (C.comp L) v⟫_ℂ).im) :
    let Yj := pairedDampedResponse sign a ((adjoint L).comp (C.comp L))
    ‖finiteOperatorTraceCLM (Yi.comp (J.comp (Yj.comp (adjoint J))))‖≤
      a*‖C‖*(hilbertSchmidtEnergy L basis).toReal*‖Yi‖*‖J‖^2 := by
  let Yj := pairedDampedResponse sign a ((adjoint L).comp (C.comp L))
  let B := (adjoint J).comp (Yi.comp J)
  have he : finiteOperatorTraceCLM (Yi.comp (J.comp (Yj.comp (adjoint J)))) =
      finiteOperatorTraceCLM (Yj*B) := by
    rw [finiteOperatorTraceCLM_apply,finiteOperatorTraceCLM_apply]
    have h := LinearMap.trace_comp_comm' (Yj.comp (adjoint J)).toLinearMap (Yi.comp J).toLinearMap
    exact h
  have hb : ‖B‖≤‖Yi‖*‖J‖^2 := calc
    _ ≤ ‖adjoint J‖*(‖Yi‖*‖J‖) := (opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ = _ := by rw [LinearIsometryEquiv.norm_map]; ring
  change ‖finiteOperatorTraceCLM (Yi.comp (J.comp (Yj.comp (adjoint J))))‖≤_
  rw [he]
  have ht := (finiteOperatorTrace_norm_le_traceNorm (Yj*B)).trans
    (pairedDampedResponse_mul_traceNorm_le sign ha L basis C hL B hZ)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_ofReal
    (by positivity [show 0≤(hilbertSchmidtEnergy L basis).toReal from ENNReal.toReal_nonneg])] at hr
  refine hr.trans ?_
  calc
    _ = a*‖C‖*(hilbertSchmidtEnergy L basis).toReal*‖B‖ := by ring
    _ ≤ _ := by
      rw [mul_assoc (a*‖C‖*(hilbertSchmidtEnergy L basis).toReal)]
      exact mul_le_mul_of_nonneg_left hb (by positivity [show 0≤(hilbertSchmidtEnergy L basis).toReal
        from ENNReal.toReal_nonneg])

end HighDimPolya

end
end

/-! ## Paired YProduct Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Complex ContinuousLinearMap Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4350000

private lemma pairedProduct_norm_le {G₁ G₂ : Type*}
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂]
    (Y₁ : G₁ →L[ℂ] G₁) (Y₂ : G₂ →L[ℂ] G₂) (J : G₂ →L[ℂ] G₁) :
    ‖Y₁.comp (J.comp (Y₂.comp (adjoint J)))‖≤‖Y₁‖*‖Y₂‖*‖J‖^2 := by
  calc
    _ ≤ ‖Y₁‖*‖J.comp (Y₂.comp (adjoint J))‖ := opNorm_comp_le _ _
    _ ≤ ‖Y₁‖*(‖J‖*‖Y₂.comp (adjoint J)‖) :=
      mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖Y₁‖*(‖J‖*(‖Y₂‖*‖adjoint J‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [LinearIsometryEquiv.norm_map]; ring

theorem paired_sectionY_product_trace_average_bound {d : ℕ}
    {support₁ support₂ : Set (Ambient d)} {f₁ f₂ : ℂ → Ambient d → ℂ} {T : Set ℂ}
    {sign₁ sign₂ : Bool} {rate₁ rate₂ : ℝ}
    (path₁ : SupportedDirectionalMultiplierPath support₁ f₁ T sign₁ rate₁)
    (path₂ : SupportedDirectionalMultiplierPath support₂ f₂ T sign₂ rate₂) (hT : IsOpen T)
    {H₁ H₂ G₁ G₂ ι₁ ι₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁] [FiniteDimensional ℂ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂] [FiniteDimensional ℂ G₂]
    (V₁ : H₁ →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support₁))
    (V₂ : H₂ →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support₂))
    (S₁ : H₁ →L[ℂ] H₁) (hS₁ : IsSelfAdjoint S₁) (L₁ : G₁ →L[ℂ] H₁) (b₁ : HilbertBasis ι₁ ℂ G₁)
    (S₂ : H₂ →L[ℂ] H₂) (hS₂ : IsSelfAdjoint S₂) (L₂ : G₂ →L[ℂ] H₂) (b₂ : HilbertBasis ι₂ ℂ G₂)
    (J : G₂ →L[ℂ] G₁) {l a : ℝ} (hl : 0<l) (hr₁ : 0<rate₁) (hr₂ : 0<rate₂) (ha : 0≤a)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hφbd : ∀ k ≤ 6,∀ x, |iteratedDeriv k φ x|≤C)
    (hκbd : ∀ x, |deriv (densityVerticalBump : ℝ → ℝ) x|≤D)
    {x₀ x₁ u₀ : ℝ} (hxx : x₀≤x₁) (hu : 0<u₀) (hsmall : u₀≤1)
    (hx₀ : x₀∉tsupport φ) (hx₁ : x₁∉tsupport φ)
    (hrect : Icc x₀ x₁ ×ℂ Icc 0 u₀ ⊆ T) :
    let Y₁ := path₁.sectionY V₁ S₁ L₁ l a
    let Y₂ := path₂.sectionY V₂ S₂ L₂ l a
    let F := fun z => LinearMap.trace ℂ G₁ ((Y₁ z).comp (J.comp ((Y₂ z).comp (adjoint J)))).toLinearMap
    let M := a^2*‖L₁‖^2*(hilbertSchmidtEnergy L₂ b₂).toReal*‖J‖^2/(l^2*rate₁*rate₂)
    IntegrableOn (fun x : ℝ => (φ x:ℂ)*F (x:ℂ)) (Icc x₀ x₁) volume ∧
      ‖∫ x in Icc x₀ x₁,(φ x:ℂ)*F (x:ℂ)‖ ≤ M*(C+192*C*D/u₀^6)*(x₁-x₀)*u₀ := by
  let Y₁ := path₁.sectionY V₁ S₁ L₁ l a
  let Y₂ := path₂.sectionY V₂ S₂ L₂ l a
  let B := fun z => (Y₁ z).comp (J.comp ((Y₂ z).comp (adjoint J)))
  let F := fun z => finiteOperatorTraceCLM (B z)
  let O : Set ℂ := T∩{z | 0<z.im}
  let E := (hilbertSchmidtEnergy L₂ b₂).toReal
  let M := a^2*‖L₁‖^2*E*‖J‖^2/(l^2*rate₁*rate₂)
  let N := (Module.finrank ℂ G₁:ℝ)*4*‖J‖^2
  have hE : 0≤E := ENNReal.toReal_nonneg
  have hO : IsOpen O := hT.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hstrip : Icc x₀ x₁ ×ℂ Ioc 0 u₀ ⊆ O := by
    intro z hz
    exact ⟨hrect (mem_reProdIm.mpr ⟨hz.1,hz.2.1.le,hz.2.2⟩),hz.2.1⟩
  obtain ⟨hY₁hol,hY₁cost⟩ := path₁.finite_Y_holomorphic_costs V₁ S₁ hS₁ L₁ b₁ hl hr₁ ha
  obtain ⟨hY₂hol,hY₂cost⟩ := path₂.finite_Y_holomorphic_costs V₂ S₂ hS₂ L₂ b₂ hl hr₂ ha
  have hB : DifferentiableOn ℂ B O :=
    hY₁hol.clm_comp ((differentiableOn_const (c := J)).clm_comp
      (hY₂hol.clm_comp (differentiableOn_const (c := adjoint J))))
  have hF : DifferentiableOn ℂ F O := by
    change DifferentiableOn ℂ ((finiteOperatorTraceCLM : (G₁ →L[ℂ] G₁) →L[ℂ] ℂ) ∘ B) O
    exact finiteOperatorTraceCLM.differentiable.comp_differentiableOn hB
  have hNbd (z : ℂ) (hz : z∈Icc x₀ x₁ ×ℂ Ioc 0 u₀) : ‖F z‖≤N := by
    have h₁ := (hY₁cost z (hstrip hz).1 hz.2.1).1
    have h₂ := (hY₂cost z (hstrip hz).1 hz.2.1).1
    have hnorm : ‖B z‖≤4*‖J‖^2 := (pairedProduct_norm_le (Y₁ z) (Y₂ z) J).trans (by
      have hp := mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num : 0≤(2:ℝ))
      exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans_eq (by ring))
    exact (finiteOperatorTrace_norm_le_dim_mul (B z)).trans
      ((mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)).trans_eq (by dsimp only [N]; ring))
  have hfin : hilbertSchmidtEnergy L₂ b₂<⊤ := by
    let : Finite ι₂ := b₂.orthonormal.linearIndependent.finite
    let : Fintype ι₂ := Fintype.ofFinite ι₂
    rw [hilbertSchmidtEnergy,tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
  have hMbd (z : ℂ) (hz : z∈Icc x₀ x₁ ×ℂ Ioc 0 u₀) : z.im^2*‖F z‖≤M := by
    let Aj := path₂.sectionPencil V₂ S₂ l z
    let Cj := Ring.inverse Aj
    have hzi : 0<z.im := hz.2.1
    have hTz : z∈T := (hstrip hz).1
    have hZ := ((path₂.finite_Z_holomorphic_bounds V₂ S₂ hS₂ L₂ hl hr₂).2 z hTz hzi).2
    have hInv : ‖Cj‖≤(l*(rate₂*z.im))⁻¹ := (path₂.finite_resolvent V₂ S₂ hS₂ hl hr₂ hTz hzi).2.2.2
    have hY : ‖Y₁ z‖≤a*‖L₁‖^2*(l*(rate₁*z.im))⁻¹ := (hY₁cost z hTz hzi).2.1
    have htr : ‖F z‖≤a*‖Cj‖*E*‖Y₁ z‖*‖J‖^2 :=
      finite_trace_damped_pair_le (Y₁ z) J (primaryLabelSign sign₂) ha L₂ b₂ Cj hfin hZ
    have ht : ‖F z‖≤a*(l*(rate₂*z.im))⁻¹*E*(a*‖L₁‖^2*(l*(rate₁*z.im))⁻¹)*‖J‖^2 := by
      apply htr.trans
      gcongr
    calc
      _ ≤ z.im^2*(a*(l*(rate₂*z.im))⁻¹*E*(a*‖L₁‖^2*(l*(rate₁*z.im))⁻¹)*‖J‖^2) :=
        mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ = M := by
        dsimp only [M]
        field_simp [hl.ne',hr₁.ne',hr₂.ne',hzi.ne']
  have hreal (x : ℝ) (hx : x∈Icc x₀ x₁) : (x:ℂ)∈T :=
    hrect (mem_reProdIm.mpr (by simpa only [Complex.ofReal_re,Complex.ofReal_im] using
      (show x∈Icc x₀ x₁ ∧ (0:ℝ)∈Icc 0 u₀ from ⟨hx,le_rfl,hu.le⟩)))
  have hcont : Continuous (fun pq : (G₁ →L[ℂ] G₁) × (G₂ →L[ℂ] G₂) =>
      finiteOperatorTraceCLM (pq.1.comp (J.comp (pq.2.comp (adjoint J))))) :=
    finiteOperatorTraceCLM.continuous.comp
      (continuous_fst.clm_comp (continuous_const.clm_comp (continuous_snd.clm_comp continuous_const)))
  have hlim : ∀ᵐ x : ℝ ∂volume.restrict (Icc x₀ x₁),
      Tendsto (fun u : ℝ => F ((x:ℂ)+(u:ℂ)*I)) (𝓝[>] 0) (𝓝 (F (x:ℂ))) := by
    filter_upwards [path₁.sectionY_ae_real_boundary_on_compact V₁ hT S₁ hS₁ hl hr₁ L₁ ha isCompact_Icc hreal,
      path₂.sectionY_ae_real_boundary_on_compact V₂ hT S₂ hS₂ hl hr₂ L₂ ha isCompact_Icc hreal] with x h₁ h₂
    simpa only [F,B,Function.comp_def] using hcont.continuousAt.tendsto.comp (h₁.prodMk_nhds h₂)
  have h := averagingDensity_boundary_norm_le hφ hC hD (by dsimp only [M]; positivity)
    (by dsimp only [N]; positivity) hφbd hκbd hxx hu hsmall hx₀ hx₁ hO hstrip F hF hNbd 2
    (by decide) hMbd hlim
  simpa only [F,B,M,E,finiteOperatorTraceCLM_apply] using h

end HighDimPolya

end
end

/-! ## Paired Real Shift Transport -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

theorem actualDirectionalNormalizedProfile_real_shift_congr {d K : ℕ}
    (E t R l γ : ℝ) (e : Fin K → Fin d) (M : ℕ) (a : Fin d → ℝ)
    (r₁ r₂ v₁ v₂ : Ambient d) (x₁ x₂ : ℝ) (he : r₁+x₁ • v₁=r₂+x₂ • v₂) :
    (fun ξ => actualDirectionalNormalizedProfile E t R l γ e M a r₁ ξ v₁ (x₁:ℂ)) =
      (fun ξ => actualDirectionalNormalizedProfile E t R l γ e M a r₂ ξ v₂ (x₂:ℂ)) := by
  funext ξ
  rw [actualDirectionalNormalizedProfile_ofReal,actualDirectionalNormalizedProfile_ofReal,he]

namespace SupportedDirectionalMultiplierPath
section Agreement
variable {d : ℕ} {support : Set (Ambient d)}
  {f₁ f₂ : ℂ → Ambient d → ℂ} {T₁ T₂ : Set ℂ} {s₁ s₂ : Bool} {k₁ k₂ : ℝ}
  (p₁ : SupportedDirectionalMultiplierPath support f₁ T₁ s₁ k₁)
  (p₂ : SupportedDirectionalMultiplierPath support f₂ T₂ s₂ k₂)
  {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))

omit [FiniteDimensional ℂ H] in
theorem sectionOperator_eq_of_ae {z₁ z₂ : ℂ} (hz₁ : z₁∈T₁) (hz₂ : z₂∈T₂)
    (he : f₁ z₁ =ᵐ[(angularFrequencyMeasure d).restrict support] f₂ z₂) :
    p₁.sectionOperator V z₁=p₂.sectionOperator V z₂ := by
  have heq : p₁.symbol z₁=p₂.symbol z₂ :=
    Lp.ext ((p₁.agrees z₁ hz₁).trans (he.trans (p₂.agrees z₂ hz₂).symm))
  simp only [sectionOperator,heq]

omit [FiniteDimensional ℂ H] in
theorem sectionZ_eq_of_ae (S : H →L[ℂ] H) (L : G →L[ℂ] H) (l : ℝ)
    {z₁ z₂ : ℂ} (hz₁ : z₁∈T₁) (hz₂ : z₂∈T₂)
    (he : f₁ z₁ =ᵐ[(angularFrequencyMeasure d).restrict support] f₂ z₂) :
    p₁.sectionZ V S L l z₁=p₂.sectionZ V S L l z₂ := by
  simp only [sectionZ,sectionPencil,sectionOperator_eq_of_ae p₁ p₂ V hz₁ hz₂ he]

end Agreement

theorem real_shift_section_agreement {d K : ℕ} {support : Set (Ambient d)}
    {T₁ T₂ : Set ℂ} {s₁ s₂ : Bool} {k₁ k₂ : ℝ}
    (E t R threshold γ : ℝ) (e : Fin K → Fin d) (M : ℕ) (a : Fin d → ℝ)
    (r₁ r₂ v₁ v₂ : Ambient d)
    (p₁ : SupportedDirectionalMultiplierPath support
      (fun z ξ => actualDirectionalNormalizedProfile E t R threshold γ e M a r₁ ξ v₁ z) T₁ s₁ k₁)
    (p₂ : SupportedDirectionalMultiplierPath support
      (fun z ξ => actualDirectionalNormalizedProfile E t R threshold γ e M a r₂ ξ v₂ z) T₂ s₂ k₂)
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (S : H →L[ℂ] H) (L : G →L[ℂ] H) (l : ℝ)
    {x₁ x₂ : ℝ} (hx₁ : (x₁:ℂ)∈T₁) (hx₂ : (x₂:ℂ)∈T₂) (he : r₁+x₁ • v₁=r₂+x₂ • v₂) :
    p₁.sectionPencil V S l (x₁:ℂ)=p₂.sectionPencil V S l (x₂:ℂ) ∧
      p₁.sectionZ V S L l (x₁:ℂ)=p₂.sectionZ V S L l (x₂:ℂ) := by
  have hOp := sectionOperator_eq_of_ae p₁ p₂ V hx₁ hx₂
    (Filter.Eventually.of_forall (congrFun (actualDirectionalNormalizedProfile_real_shift_congr
      E t R threshold γ e M a r₁ r₂ v₁ v₂ x₁ x₂ he)))
  exact ⟨by rw [sectionPencil,sectionPencil,hOp],by rw [sectionZ,sectionZ,sectionPencil,sectionPencil,hOp]⟩

theorem real_shift_filter_of_opposite_paths {d K : ℕ} {support : Set (Ambient d)}
    {Tm Tp : Set ℂ} {km kp : ℝ}
    (E t R threshold γ : ℝ) (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ)
    (rm rp vm vp : Ambient d)
    (pm : SupportedDirectionalMultiplierPath support
      (fun z ξ => actualDirectionalNormalizedProfile E t R threshold γ e M width rm ξ vm z) Tm false km)
    (pp : SupportedDirectionalMultiplierPath support
      (fun z ξ => actualDirectionalNormalizedProfile E t R threshold γ e M width rp ξ vp z) Tp true kp)
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (L : G →L[ℂ] H) (l : ℝ) {a : ℝ} (ha : 0≤a)
    {xm xp : ℝ} (hxm : (xm:ℂ)∈Tm) (hxp : (xp:ℂ)∈Tp) (he : rm+xm • vm=rp+xp • vp)
    (hunit : IsUnit (pm.sectionPencil V S l (xm:ℂ))) :
    ((2:ℂ)*Complex.I)⁻¹ • (pm.sectionY V S L l a (xm:ℂ)-pp.sectionY V S L l a (xp:ℂ)) =
      pairedRealFilter a (pm.sectionZ V S L l (xm:ℂ)) := by
  have hZ := (real_shift_section_agreement E t R threshold γ e M width rm rp vm vp pm pp V S L l hxm hxp he).2
  have hsZ := (pm.finite_pencil_real V S hS L l hxm (by simp)).2.2.2 hunit
  rw [sectionY,sectionY,← hZ]
  exact pairedRealFilter_eq_damped_difference ha _ hsZ

end SupportedDirectionalMultiplierPath
end HighDimPolya

end
end

/-! ## Paired Four Sign Trace -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3150000

section Positive
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem pairedRealFilter_positive [FiniteDimensional ℂ H] {a : ℝ} (ha : 0≤a)
    (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) : (pairedRealFilter a Z).IsPositive := by
  let B := (a:ℂ) • Z
  let Q := B*B
  let P := 1+Q
  have hB : IsSelfAdjoint B := by
    dsimp only [B]
    rw [isSelfAdjoint_iff,star_smul,hZ.star_eq]
    change conj (a:ℂ) • Z=(a:ℂ) • Z
    rw [Complex.conj_ofReal]
  have hQ : 0≤Q := by simpa only [Q,hB.star_eq] using star_mul_self_nonneg B
  have hP : IsUnit P := pairedRealFilter_denominator_isUnit ha Z hZ
  have hInv : 0≤Ring.inverse P :=
    (CFC.ringInverse_nonneg_iff_nonneg_of_isUnit hP).mpr (add_nonneg zero_le_one hQ)
  have he : Q*P=P*Q := by dsimp only [P]; rw [mul_add,add_mul,mul_one,one_mul,add_comm]
  have hc : Commute Q (Ring.inverse P) := by
    show Q*Ring.inverse P=Ring.inverse P*Q
    calc
      _ = Ring.inverse P*((P*Q)*Ring.inverse P) := by
        rw [← mul_assoc (Ring.inverse P),← mul_assoc (Ring.inverse P),Ring.inverse_mul_cancel P hP,one_mul]
      _ = _ := by rw [← he,mul_assoc Q,Ring.mul_inverse_cancel P hP,mul_one]
  exact nonneg_iff_isPositive.mp (Commute.mul_nonneg hQ hInv hc)

omit [CompleteSpace H] in
theorem finiteOperatorTrace_re_nonneg_of_positive [FiniteDimensional ℂ H]
    (A : H →L[ℂ] H) (hA : A.IsPositive) : 0≤(finiteOperatorTraceCLM A).re := by
  rw [finiteOperatorTraceCLM_sum,Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => hA.re_inner_nonneg_right ((stdOrthonormalBasis ℂ H) i)

def pairedBlockTrace [FiniteDimensional ℂ H]
    (J : G →L[ℂ] H) (X : H →L[ℂ] H) (Y : G →L[ℂ] G) : ℂ :=
  finiteOperatorTraceCLM (X.comp (J.comp (Y.comp (adjoint J))))

theorem pairedBlockTrace_re_nonneg [FiniteDimensional ℂ H] [FiniteDimensional ℂ G]
    (J : G →L[ℂ] H) (X : H →L[ℂ] H) (Y : G →L[ℂ] G)
    (hX : X.IsPositive) (hY : Y.IsPositive) : 0≤(pairedBlockTrace J X Y).re := by
  let R := CFC.sqrt Y
  let B := J.comp R
  have hr := isSelfAdjoint_iff'.mp (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Y)).isSelfAdjoint
  have he : R.comp R=Y := CFC.sqrt_mul_sqrt_self Y (nonneg_iff_isPositive.mpr hY)
  have hOp : X.comp (J.comp (Y.comp (adjoint J)))=(X.comp B).comp (adjoint B) := by
    dsimp only [B]
    rw [adjoint_comp,hr]
    simp only [comp_assoc]
    rw [← comp_assoc R R (adjoint J),he]
  have hTrace : pairedBlockTrace J X Y=finiteOperatorTraceCLM ((adjoint B).comp (X.comp B)) := by
    rw [pairedBlockTrace,hOp,finiteOperatorTraceCLM_apply,finiteOperatorTraceCLM_apply]
    exact LinearMap.trace_comp_comm' (adjoint B).toLinearMap (X.comp B).toLinearMap
  rw [hTrace]
  exact finiteOperatorTrace_re_nonneg_of_positive _ (hX.adjoint_conj B)

theorem pairedRealFilter_trace_nonneg [FiniteDimensional ℂ H] [FiniteDimensional ℂ G]
    {a : ℝ} (ha : 0≤a) (J : G →L[ℂ] H) (Z₁ : H →L[ℂ] H) (Z₂ : G →L[ℂ] G)
    (h₁ : IsSelfAdjoint Z₁) (h₂ : IsSelfAdjoint Z₂) :
    0 ≤ (pairedBlockTrace J (pairedRealFilter a Z₁) (pairedRealFilter a Z₂)).re :=
  pairedBlockTrace_re_nonneg _ _ _ (pairedRealFilter_positive ha Z₁ h₁) (pairedRealFilter_positive ha Z₂ h₂)

theorem pairedBlockTrace_four_term (J : G →L[ℂ] H) [FiniteDimensional ℂ H]
    (Xm Xp : H →L[ℂ] H) (Ym Yp : G →L[ℂ] G) (scale : ℂ) :
    pairedBlockTrace J (scale • (Xm-Xp)) (scale • (Ym-Yp)) =
      scale^2 * (pairedBlockTrace J Xm Ym-pairedBlockTrace J Xm Yp-
        pairedBlockTrace J Xp Ym+pairedBlockTrace J Xp Yp) := by
  simp only [pairedBlockTrace,smul_comp,comp_smul,sub_comp,comp_sub,map_smul,map_sub,smul_eq_mul]
  ring

theorem pairedRealFilter_trace_four_signs [FiniteDimensional ℂ H] [FiniteDimensional ℂ G]
    {a : ℝ} (ha : 0≤a) (J : G →L[ℂ] H) (Z₁ : H →L[ℂ] H) (Z₂ : G →L[ℂ] G)
    (h₁ : IsSelfAdjoint Z₁) (h₂ : IsSelfAdjoint Z₂) :
    let Ym₁ := pairedDampedResponse (-1) a Z₁
    let Yp₁ := pairedDampedResponse 1 a Z₁
    let Ym₂ := pairedDampedResponse (-1) a Z₂
    let Yp₂ := pairedDampedResponse 1 a Z₂
    pairedBlockTrace J (pairedRealFilter a Z₁) (pairedRealFilter a Z₂) =
      (((2:ℂ)*Complex.I)⁻¹)^2*(pairedBlockTrace J Ym₁ Ym₂-pairedBlockTrace J Ym₁ Yp₂-
        pairedBlockTrace J Yp₁ Ym₂+pairedBlockTrace J Yp₁ Yp₂) := by
  dsimp only
  rw [← pairedRealFilter_eq_damped_difference ha Z₁ h₁,← pairedRealFilter_eq_damped_difference ha Z₂ h₂]
  exact pairedBlockTrace_four_term J _ _ _ _ _

end Positive
end HighDimPolya

end
end

/-! ## Paired Spectral Cutoff -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexOrder ComplexConjugate InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

section Diagonal
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι]

def pairedOrthogonalDiagonal (b : OrthonormalBasis ι ℂ H) (c : ι → ℝ) : H →L[ℂ] H :=
  ∑ i,(c i:ℂ) • rankOne ℂ (b i) (b i)

omit [CompleteSpace H] in
theorem pairedOrthogonalDiagonal_apply_basis (b : OrthonormalBasis ι ℂ H) (c : ι → ℝ)
    (j : ι) :
    pairedOrthogonalDiagonal b c (b j)=(c j:ℂ) • b j := by
  simp only [pairedOrthogonalDiagonal,sum_apply,smul_apply,rankOne_apply,
    orthonormal_iff_ite.mp b.orthonormal,ite_smul,zero_smul,one_smul]
  simp

omit [CompleteSpace H] in
private theorem pairedOrthogonalDiagonal_positive (b : OrthonormalBasis ι ℂ H) (c : ι → ℝ)
    (hc : ∀ i,0≤c i) : (pairedOrthogonalDiagonal b c).IsPositive :=
  isPositive_sum _ fun i _ => (isPositive_rankOne_self _).smul_of_nonneg (by
    rw [← Complex.ofReal_zero,Complex.real_le_real]
    exact hc i)

theorem pairedOrthogonalDiagonal_selfAdjoint (b : OrthonormalBasis ι ℂ H) (c : ι → ℝ) :
    IsSelfAdjoint (pairedOrthogonalDiagonal b c) := by
  rw [isSelfAdjoint_iff]
  simp only [pairedOrthogonalDiagonal,star_sum,star_smul,star_eq_adjoint,adjoint_rankOne]
  apply Finset.sum_congr rfl
  intro i _
  change conj (c i:ℂ) • rankOne ℂ (b i) (b i)=(c i:ℂ) • rankOne ℂ (b i) (b i)
  rw [Complex.conj_ofReal]

theorem pairedOrthogonalDiagonal_mul (b : OrthonormalBasis ι ℂ H) (c d : ι → ℝ) :
    pairedOrthogonalDiagonal b c*pairedOrthogonalDiagonal b d =
      pairedOrthogonalDiagonal b (fun i => c i*d i) := by
  apply hilbertBasis_ext_operator b.toHilbertBasis
  intro i
  simp only [OrthonormalBasis.coe_toHilbertBasis]
  change pairedOrthogonalDiagonal b c (pairedOrthogonalDiagonal b d (b i))=_
  rw [pairedOrthogonalDiagonal_apply_basis,map_smul,pairedOrthogonalDiagonal_apply_basis,
    pairedOrthogonalDiagonal_apply_basis,smul_smul,Complex.ofReal_mul,mul_comm]

theorem pairedOrthogonalDiagonal_norm_le (basis : OrthonormalBasis ι ℂ H) (coeff : ι → ℝ)
    {bound : ℝ} (hbound : 0 ≤ bound) (hcoeff : ∀ idx, |coeff idx| ≤ bound) :
    ‖pairedOrthogonalDiagonal basis coeff‖ ≤ bound := by
  let operator := pairedOrthogonalDiagonal basis coeff
  have hadj : adjoint operator = operator :=
    isSelfAdjoint_iff'.mp (pairedOrthogonalDiagonal_selfAdjoint basis coeff)
  apply opNorm_le_bound _ hbound
  intro point
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hbound (norm_nonneg _))).mp
  change ‖operator point‖^2 ≤ (bound * ‖point‖)^2
  rw [mul_pow,← basis.sum_sq_norm_inner_right (operator point),
    ← basis.sum_sq_norm_inner_right point,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro idx _
  rw [← adjoint_inner_left operator,hadj,show operator (basis idx) = (coeff idx:ℂ) • basis idx from
    pairedOrthogonalDiagonal_apply_basis basis coeff idx,inner_smul_left,
    Complex.conj_ofReal,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hcoeff idx) 2) (sq_nonneg _)

private theorem pairedOrthogonalDiagonal_scale_sub (b : OrthonormalBasis ι ℂ H) (c d : ι → ℝ)
    (s : ℝ) :
    (s:ℂ) • pairedOrthogonalDiagonal b c-pairedOrthogonalDiagonal b d =
      pairedOrthogonalDiagonal b (fun i => s*c i-d i) := by
  apply hilbertBasis_ext_operator b.toHilbertBasis
  intro i
  simp only [OrthonormalBasis.coe_toHilbertBasis,sub_apply,smul_apply,pairedOrthogonalDiagonal_apply_basis,
    smul_smul,← sub_smul,Complex.ofReal_sub,Complex.ofReal_mul]

omit [CompleteSpace H] in
private theorem pairedOrthogonalDiagonal_toMatrix [DecidableEq ι] (b : OrthonormalBasis ι ℂ H) (c : ι → ℝ) :
    LinearMap.toMatrix b.toBasis b.toBasis (pairedOrthogonalDiagonal b c).toLinearMap =
      Matrix.diagonal (fun i => (c i:ℂ)) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change b.toBasis.repr (pairedOrthogonalDiagonal b c (b j)) i=_
  rw [pairedOrthogonalDiagonal_apply_basis,map_smul]
  by_cases hij : i=j
  · subst j
    simp
  · simp [hij]

end Diagonal

section Cutoff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

def pairedSelfAdjointBasis (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) :
    OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H :=
  (isSelfAdjoint_iff_isSymmetric.mp hZ).eigenvectorBasis rfl

def pairedSpectralCutoff (T : ℝ) (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) : H →L[ℂ] H :=
  let eigs := pairedFiniteEigenvalues Z hZ
  pairedOrthogonalDiagonal (pairedSelfAdjointBasis Z hZ) (fun i => if |eigs i|≤T then eigs i else 0)

theorem pairedSpectralCutoff_isSelfAdjoint (T : ℝ) (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) :
    IsSelfAdjoint (pairedSpectralCutoff T Z hZ) := pairedOrthogonalDiagonal_selfAdjoint _ _

theorem pairedSpectralCutoff_norm_le {cutoff : ℝ} (hcut : 0 ≤ cutoff)
    (operator : H →L[ℂ] H) (hself : IsSelfAdjoint operator) :
    ‖pairedSpectralCutoff cutoff operator hself‖ ≤ cutoff := by
  unfold pairedSpectralCutoff
  apply pairedOrthogonalDiagonal_norm_le _ _ hcut
  intro idx
  split
  · assumption
  · simpa only [abs_zero] using hcut

theorem finrank_range_sub_pairedSpectralCutoff {T : ℝ} (hT : 0≤T) (Z : H →L[ℂ] H)
    (hZ : IsSelfAdjoint Z) :
    Module.finrank ℂ (LinearMap.range (Z-pairedSpectralCutoff T Z hZ).toLinearMap) =
      (Finset.univ.filter (fun i => T < |pairedFiniteEigenvalues Z hZ i|)).card := by
  let b := pairedSelfAdjointBasis Z hZ
  let eigs := pairedFiniteEigenvalues Z hZ
  let removed := fun i => if T < |eigs i| then eigs i else 0
  have hdiff : Z-pairedSpectralCutoff T Z hZ=pairedOrthogonalDiagonal b removed := by
    apply hilbertBasis_ext_operator b.toHilbertBasis
    intro i
    simp only [OrthonormalBasis.coe_toHilbertBasis,sub_apply,pairedOrthogonalDiagonal_apply_basis]
    have heig : Z (b i)=(eigs i:ℂ) • b i :=
      (isSelfAdjoint_iff_isSymmetric.mp hZ).apply_eigenvectorBasis rfl i
    have hcut : pairedSpectralCutoff T Z hZ (b i)=((if |eigs i|≤T then eigs i else 0:ℝ):ℂ) • b i :=
      pairedOrthogonalDiagonal_apply_basis b (fun j => if |eigs j|≤T then eigs j else 0) i
    rw [heig,hcut]
    by_cases h : |eigs i|≤T
    · simp only [ite_eq_left h,removed,ite_eq_right (not_lt.mpr h),Complex.ofReal_zero,zero_smul,sub_self]
    · simp only [ite_eq_right h,removed,ite_eq_left (lt_of_not_ge h),Complex.ofReal_zero,zero_smul,sub_zero]
  have hpred (i : Fin (Module.finrank ℂ H)) : (removed i:ℂ)≠0 ↔ T < |eigs i| := by
    rw [Complex.ofReal_ne_zero]
    by_cases hi : T < |eigs i|
    · have he : eigs i≠0 := by
        intro hz
        rw [hz,abs_zero] at hi
        exact (not_lt_of_ge hT) hi
      simp [removed,hi,he]
    · simp [removed,hi]
  calc
    _ = (LinearMap.toMatrix b.toBasis b.toBasis (pairedOrthogonalDiagonal b removed).toLinearMap).rank := by
      rw [hdiff,Matrix.rank_eq_finrank_range_toLin _ b.toBasis b.toBasis,Matrix.toLin_toMatrix]
    _ = (Matrix.diagonal (fun i => (removed i:ℂ))).rank :=
      congrArg Matrix.rank (pairedOrthogonalDiagonal_toMatrix b removed)
    _ = _ := by
      rw [Matrix.rank_diagonal,Fintype.card_subtype]
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,hpred,eigs]

theorem finrank_range_sub_pairedSpectralCutoff_le_filter_trace {T : ℝ} (hT : 0<T) (Z : H →L[ℂ] H)
    (hZ : IsSelfAdjoint Z) :
    (Module.finrank ℂ (LinearMap.range (Z-pairedSpectralCutoff T Z hZ).toLinearMap):ℝ)≤
      2*(LinearMap.trace ℂ H (pairedRealFilter T⁻¹ Z).toLinearMap).re := by
  rw [finrank_range_sub_pairedSpectralCutoff hT.le Z hZ]
  exact pairedRealFilter_large_count_le_trace Z hZ hT

private lemma paired_cutoff_scalar_square_le (T x : ℝ) :
    (if |x|≤T then x else 0)^2≤(1+T^2)*(x^2/(1+x^2)) := by
  by_cases hx : |x|≤T
  · rw [ite_eq_left hx,← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).2
    have hsq : x^2≤T^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
    calc
      _ = (1+x^2)*x^2 := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hsq) (sq_nonneg _)
  · rw [ite_eq_right hx,zero_pow (by decide : 2≠0)]
    positivity

theorem pairedSpectralCutoff_square_le_filter (T : ℝ) (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) :
    pairedSpectralCutoff T Z hZ * pairedSpectralCutoff T Z hZ ≤
      ((1+T^2:ℝ):ℂ) • pairedRealFilter 1 Z := by
  let b := pairedSelfAdjointBasis Z hZ
  let eigs := pairedFiniteEigenvalues Z hZ
  let keep := fun i => if |eigs i|≤T then eigs i else 0
  let filtr := fun i => (eigs i)^2/(1+(eigs i)^2)
  have hdiag : pairedRealFilter 1 Z = pairedOrthogonalDiagonal b filtr := by
    apply hilbertBasis_ext_operator b.toHilbertBasis
    intro i
    simp only [OrthonormalBasis.coe_toHilbertBasis,pairedOrthogonalDiagonal_apply_basis]
    exact (pairedRealFilter_on_eigenvector zero_le_one Z hZ (b i) (eigs i)
      ((isSelfAdjoint_iff_isSymmetric.mp hZ).apply_eigenvectorBasis rfl i)).trans
        (by simp only [filtr,one_mul])
  rw [ContinuousLinearMap.le_def,hdiag]
  change (((1+T^2:ℝ):ℂ) • pairedOrthogonalDiagonal b filtr -
    pairedOrthogonalDiagonal b keep*pairedOrthogonalDiagonal b keep).IsPositive
  rw [pairedOrthogonalDiagonal_mul,pairedOrthogonalDiagonal_scale_sub]
  exact pairedOrthogonalDiagonal_positive b _ (fun i => by
    have h := paired_cutoff_scalar_square_le T (eigs i)
    dsimp only [keep,filtr]
    rw [← pow_two,sub_nonneg]
    exact h)

end Cutoff

section Paired
variable {G₁ G₂ : Type*}
  [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁] [FiniteDimensional ℂ G₁]
  [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂] [FiniteDimensional ℂ G₂]

theorem pairedBlockTrace_re_mono (J : G₂ →L[ℂ] G₁)
    {X X' : G₁ →L[ℂ] G₁} {Y Y' : G₂ →L[ℂ] G₂}
    (hX : X≤X') (hY : Y≤Y') (hX' : X'.IsPositive) (hY₀ : Y.IsPositive) :
    (pairedBlockTrace J X Y).re≤(pairedBlockTrace J X' Y').re := by
  have ht₁ := pairedBlockTrace_re_nonneg J (X'-X) Y (ContinuousLinearMap.le_def.mp hX) hY₀
  have ht₂ := pairedBlockTrace_re_nonneg J X' (Y'-Y) hX' (ContinuousLinearMap.le_def.mp hY)
  simp only [pairedBlockTrace,sub_comp,comp_sub,map_sub,Complex.sub_re] at ht₁ ht₂ ⊢
  linarith only [ht₁,ht₂]

theorem pairedSpectralCutoff_trace_square_le (T : ℝ) (J : G₂ →L[ℂ] G₁)
    (Z₁ : G₁ →L[ℂ] G₁) (h₁ : IsSelfAdjoint Z₁)
    (Z₂ : G₂ →L[ℂ] G₂) (h₂ : IsSelfAdjoint Z₂) :
    let cut₁ := pairedSpectralCutoff T Z₁ h₁
    let cut₂ := pairedSpectralCutoff T Z₂ h₂
    (pairedBlockTrace J (cut₁*cut₁) (cut₂*cut₂)).re ≤
      (1+T^2)^2*(pairedBlockTrace J (pairedRealFilter 1 Z₁) (pairedRealFilter 1 Z₂)).re := by
  let cut₁ := pairedSpectralCutoff T Z₁ h₁
  let cut₂ := pairedSpectralCutoff T Z₂ h₂
  let c := 1+T^2
  have hc : (0:ℂ)≤(c:ℂ) := by
    rw [← Complex.ofReal_zero,Complex.real_le_real]
    dsimp only [c]
    positivity
  have hx := (pairedRealFilter_positive zero_le_one Z₁ h₁).smul_of_nonneg hc
  have hy : (cut₂*cut₂).IsPositive := by
    have hcut₂ : IsSelfAdjoint cut₂ := pairedSpectralCutoff_isSelfAdjoint T Z₂ h₂
    have hn := star_mul_self_nonneg cut₂
    rw [hcut₂.star_eq] at hn
    exact ContinuousLinearMap.nonneg_iff_isPositive.mp hn
  change (pairedBlockTrace J (cut₁*cut₁) (cut₂*cut₂)).re≤_
  calc
    _ ≤ (pairedBlockTrace J ((c:ℂ) • pairedRealFilter 1 Z₁) ((c:ℂ) • pairedRealFilter 1 Z₂)).re :=
      pairedBlockTrace_re_mono J (pairedSpectralCutoff_square_le_filter T Z₁ h₁)
        (pairedSpectralCutoff_square_le_filter T Z₂ h₂) hx hy
    _ = _ := by
      simp only [pairedBlockTrace,comp_smul,smul_comp,map_smul,smul_eq_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,c]
      ring

end Paired
end HighDimPolya

end
end

/-! ## Paired Singular System -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ComplexConjugate ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {source target : Type*}
  [NormedAddCommGroup source] [InnerProductSpace ℂ source] [CompleteSpace source]
  [FiniteDimensional ℂ source]
  [NormedAddCommGroup target] [InnerProductSpace ℂ target] [CompleteSpace target]

def pairedEdgeGram (operator : source →L[ℂ] target) : source →L[ℂ] source :=
  (adjoint operator).comp operator

omit [FiniteDimensional ℂ source] in
theorem pairedEdgeGram_isPositive (operator : source →L[ℂ] target) :
    (pairedEdgeGram operator).IsPositive :=
  isPositive_adjoint_comp_self operator

def pairedRightSingularBasis (operator : source →L[ℂ] target) :
    OrthonormalBasis (Fin (Module.finrank ℂ source)) ℂ source :=
  pairedSelfAdjointBasis (pairedEdgeGram operator) (pairedEdgeGram_isPositive operator).isSelfAdjoint

def pairedEdgeGramEigenvalue (operator : source →L[ℂ] target)
    (idx : Fin (Module.finrank ℂ source)) : ℝ :=
  pairedFiniteEigenvalues (pairedEdgeGram operator) (pairedEdgeGram_isPositive operator).isSelfAdjoint idx

def pairedEdgeSingularValue (operator : source →L[ℂ] target)
    (idx : Fin (Module.finrank ℂ source)) : ℝ :=
  Real.sqrt (pairedEdgeGramEigenvalue operator idx)

theorem pairedEdgeGram_on_rightSingularBasis (operator : source →L[ℂ] target)
    (idx : Fin (Module.finrank ℂ source)) :
    pairedEdgeGram operator (pairedRightSingularBasis operator idx) =
      (pairedEdgeGramEigenvalue operator idx:ℂ) • pairedRightSingularBasis operator idx :=
  (isSelfAdjoint_iff_isSymmetric.mp (pairedEdgeGram_isPositive operator).isSelfAdjoint).apply_eigenvectorBasis rfl idx

theorem inner_pairedRightSingularImages (operator : source →L[ℂ] target)
    (row col : Fin (Module.finrank ℂ source)) :
    ⟪operator (pairedRightSingularBasis operator row),operator (pairedRightSingularBasis operator col)⟫_ℂ =
      if row=col then (pairedEdgeGramEigenvalue operator col:ℂ) else 0 := by
  rw [← adjoint_inner_right]
  change ⟪pairedRightSingularBasis operator row,pairedEdgeGram operator (pairedRightSingularBasis operator col)⟫_ℂ=_
  rw [pairedEdgeGram_on_rightSingularBasis,inner_smul_right,orthonormal_iff_ite.mp
    (pairedRightSingularBasis operator).orthonormal]
  split_ifs <;> simp

theorem pairedEdgeGramEigenvalue_eq_norm_sq (operator : source →L[ℂ] target)
    (idx : Fin (Module.finrank ℂ source)) :
    pairedEdgeGramEigenvalue operator idx=‖operator (pairedRightSingularBasis operator idx)‖^2 := by
  let point := operator (pairedRightSingularBasis operator idx)
  have h : (⟪point,point⟫_ℂ).re=pairedEdgeGramEigenvalue operator idx := by
    dsimp only [point]
    rw [inner_pairedRightSingularImages,ite_eq_left rfl,Complex.ofReal_re]
  exact h.symm.trans (inner_self_eq_norm_sq (𝕜 := ℂ) point)

theorem pairedEdgeSingularValue_eq_norm (operator : source →L[ℂ] target)
    (idx : Fin (Module.finrank ℂ source)) :
    pairedEdgeSingularValue operator idx=‖operator (pairedRightSingularBasis operator idx)‖ := by
  rw [pairedEdgeSingularValue,pairedEdgeGramEigenvalue_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem pairedEdgeSingularValue_nonneg (operator : source →L[ℂ] target)
    (idx : Fin (Module.finrank ℂ source)) : 0≤pairedEdgeSingularValue operator idx :=
  Real.sqrt_nonneg _

theorem pairedEdgeSingularValue_le_opNorm (operator : source →L[ℂ] target)
    (idx : Fin (Module.finrank ℂ source)) : pairedEdgeSingularValue operator idx≤‖operator‖ := by
  rw [pairedEdgeSingularValue_eq_norm]
  simpa only [(pairedRightSingularBasis operator).orthonormal.norm_eq_one idx,mul_one] using
    operator.le_opNorm (pairedRightSingularBasis operator idx)

abbrev PairedPositiveSingularIndex (operator : source →L[ℂ] target) :=
  {idx : Fin (Module.finrank ℂ source) // 0<pairedEdgeSingularValue operator idx}

def pairedLeftSingularVector (operator : source →L[ℂ] target) (idx : PairedPositiveSingularIndex operator) :
    target :=
  ((pairedEdgeSingularValue operator idx.val:ℂ)⁻¹) • operator (pairedRightSingularBasis operator idx.val)

theorem pairedLeftSingularVector_mul (operator : source →L[ℂ] target) (idx : PairedPositiveSingularIndex operator) :
    (pairedEdgeSingularValue operator idx.val:ℂ) • pairedLeftSingularVector operator idx =
      operator (pairedRightSingularBasis operator idx.val) := by
  have hne := Complex.ofReal_ne_zero.mpr (ne_of_gt idx.property)
  rw [pairedLeftSingularVector,smul_smul,mul_inv_cancel₀ hne,one_smul]

theorem orthonormal_pairedLeftSingularVector (operator : source →L[ℂ] target) :
    Orthonormal ℂ (pairedLeftSingularVector operator) := by
  rw [orthonormal_iff_ite]
  intro row col
  rw [pairedLeftSingularVector,pairedLeftSingularVector,inner_smul_left,inner_smul_right,
    inner_pairedRightSingularImages]
  by_cases heq : row=col
  · subst col
    simp only [ite_true,map_inv₀,Complex.conj_ofReal]
    have hval : (pairedEdgeGramEigenvalue operator row.val:ℂ) =
        ((pairedEdgeSingularValue operator row.val:ℝ):ℂ)^2 := by
      rw [pairedEdgeGramEigenvalue_eq_norm_sq,pairedEdgeSingularValue_eq_norm,Complex.ofReal_pow]
    rw [hval]
    have hne := Complex.ofReal_ne_zero.mpr (ne_of_gt row.property)
    field_simp [hne]
  · have hne : row.val≠col.val := fun hv => heq (Subtype.ext hv)
    simp only [ite_eq_right heq,ite_eq_right hne,mul_zero]

theorem pairedEdge_rankOne_sum (operator : source →L[ℂ] target) :
    operator=∑ idx : PairedPositiveSingularIndex operator,
      (pairedEdgeSingularValue operator idx.val:ℂ) •
        rankOne ℂ (pairedLeftSingularVector operator idx) (pairedRightSingularBasis operator idx.val) := by
  apply ContinuousLinearMap.coe_injective
  apply (pairedRightSingularBasis operator).toBasis.ext
  intro coord
  simp only [OrthonormalBasis.coe_toBasis,ContinuousLinearMap.coe_coe,sum_apply]
  have hterm (idx : PairedPositiveSingularIndex operator) :
      ((pairedEdgeSingularValue operator idx.val:ℂ) • rankOne ℂ (pairedLeftSingularVector operator idx)
        (pairedRightSingularBasis operator idx.val)) (pairedRightSingularBasis operator coord) =
      if idx.val=coord then operator (pairedRightSingularBasis operator coord) else 0 := by
    rw [smul_apply,rankOne_apply,orthonormal_iff_ite.mp (pairedRightSingularBasis operator).orthonormal]
    by_cases hidx : idx.val=coord
    · rw [ite_eq_left hidx,one_smul,pairedLeftSingularVector_mul,hidx,ite_eq_left rfl]
    · rw [ite_eq_right hidx,zero_smul,smul_zero,ite_eq_right hidx]
  simp only [hterm]
  by_cases hpos : 0<pairedEdgeSingularValue operator coord
  · let active : PairedPositiveSingularIndex operator := ⟨coord,hpos⟩
    rw [Fintype.sum_eq_single active]
    · simp [active]
    · intro other hother
      rw [ite_eq_right]
      exact fun heq => hother (Subtype.ext heq)
  · have hzero : operator (pairedRightSingularBasis operator coord)=0 := by
      apply norm_eq_zero.mp
      rw [← pairedEdgeSingularValue_eq_norm]
      exact le_antisymm (le_of_not_gt hpos) (pairedEdgeSingularValue_nonneg operator coord)
    simp [hzero]

abbrev PairedEdgeAuxiliary (operator : source →L[ℂ] target) :=
  EuclideanSpace ℂ (PairedPositiveSingularIndex operator)

def pairedEdgeWeightedColumns {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work]
    (operator : source →L[ℂ] target) (weight : PairedPositiveSingularIndex operator → ℝ)
    (images : PairedPositiveSingularIndex operator → work) :
    PairedEdgeAuxiliary operator →L[ℂ] work :=
  ∑ idx, (Real.sqrt (weight idx):ℂ) •
    rankOne ℂ (images idx) (EuclideanSpace.basisFun (PairedPositiveSingularIndex operator) ℂ idx)

def pairedEdgeColumns {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work]
    (operator : source →L[ℂ] target) (images : PairedPositiveSingularIndex operator → work) :
    PairedEdgeAuxiliary operator →L[ℂ] work :=
  pairedEdgeWeightedColumns operator (fun idx => pairedEdgeSingularValue operator idx.val) images

theorem pairedEdgeWeightedColumns_on_basis {work : Type*} [NormedAddCommGroup work]
    [InnerProductSpace ℂ work] (operator : source →L[ℂ] target)
    (weight : PairedPositiveSingularIndex operator → ℝ)
    (images : PairedPositiveSingularIndex operator → work) (idx : PairedPositiveSingularIndex operator) :
    pairedEdgeWeightedColumns operator weight images
        (EuclideanSpace.basisFun (PairedPositiveSingularIndex operator) ℂ idx) =
      (Real.sqrt (weight idx):ℂ) • images idx := by
  simp only [pairedEdgeWeightedColumns,sum_apply,smul_apply,rankOne_apply,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (PairedPositiveSingularIndex operator) ℂ).orthonormal,
    ite_smul,zero_smul,one_smul,smul_ite,smul_zero]
  simp

def pairedEdgeLeftFactor (operator : source →L[ℂ] target) :
    PairedEdgeAuxiliary operator →L[ℂ] target :=
  pairedEdgeColumns operator (pairedLeftSingularVector operator)

def pairedEdgeRightFactor (operator : source →L[ℂ] target) :
    PairedEdgeAuxiliary operator →L[ℂ] source :=
  pairedEdgeColumns operator (fun idx => pairedRightSingularBasis operator idx.val)

theorem pairedEdgeWeightedColumns_comp_adjoint_right (operator : source →L[ℂ] target)
    (weight : PairedPositiveSingularIndex operator → ℝ) (hweight : ∀ idx, 0 ≤ weight idx) :
    (pairedEdgeWeightedColumns operator weight (pairedLeftSingularVector operator)).comp
        (adjoint (pairedEdgeWeightedColumns operator weight (fun idx => pairedRightSingularBasis operator idx.val))) =
      ∑ idx : PairedPositiveSingularIndex operator,
        (weight idx:ℂ) • rankOne ℂ (pairedLeftSingularVector operator idx)
          (pairedRightSingularBasis operator idx.val) := by
  apply ContinuousLinearMap.ext
  intro point
  let basis := EuclideanSpace.basisFun (PairedPositiveSingularIndex operator) ℂ
  let coeff := fun idx : PairedPositiveSingularIndex operator =>
    (Real.sqrt (weight idx):ℂ)
  let right := fun idx : PairedPositiveSingularIndex operator => pairedRightSingularBasis operator idx.val
  have hadj : adjoint (pairedEdgeWeightedColumns operator weight right) point =
      ∑ idx, (coeff idx*⟪right idx,point⟫_ℂ) • basis idx := by
    simp only [pairedEdgeWeightedColumns,map_sum,map_smulₛₗ,
      adjoint_rankOne,sum_apply,smul_apply,rankOne_apply,smul_smul]
    apply Finset.sum_congr rfl
    intro idx _
    change (conj (coeff idx)*⟪right idx,point⟫_ℂ) • basis idx =
      (coeff idx*⟪right idx,point⟫_ℂ) • basis idx
    dsimp only [coeff]
    rw [Complex.conj_ofReal]
  rw [comp_apply,hadj,map_sum,sum_apply]
  apply Finset.sum_congr rfl
  intro idx _
  have hcoeff : coeff idx^2=(weight idx:ℂ) := by
    dsimp only [coeff]
    rw [← Complex.ofReal_pow,Real.sq_sqrt (hweight idx)]
  rw [map_smul,pairedEdgeWeightedColumns_on_basis,smul_smul,smul_apply,rankOne_apply,smul_smul]
  congr 1
  change coeff idx * ⟪right idx,point⟫_ℂ * coeff idx =
    (weight idx:ℂ) * ⟪right idx,point⟫_ℂ
  rw [← hcoeff]
  ring

theorem pairedEdgeLeftFactor_comp_adjoint_right (operator : source →L[ℂ] target) :
    (pairedEdgeLeftFactor operator).comp (adjoint (pairedEdgeRightFactor operator))=operator :=
  (pairedEdgeWeightedColumns_comp_adjoint_right operator _
    (fun idx => pairedEdgeSingularValue_nonneg operator idx.val)).trans (pairedEdge_rankOne_sum operator).symm

theorem hilbertSchmidtEnergy_pairedEdgeWeightedColumns_toReal {work ι : Type*}
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
    (operator : source →L[ℂ] target) (weight : PairedPositiveSingularIndex operator → ℝ)
    (hweight : ∀ idx, 0 ≤ weight idx) (images : PairedPositiveSingularIndex operator → work)
    (himages : Orthonormal ℂ images) (basis : HilbertBasis ι ℂ (PairedEdgeAuxiliary operator)) :
    (hilbertSchmidtEnergy (pairedEdgeWeightedColumns operator weight images) basis).toReal =
      ∑ idx, weight idx := by
  let standard := EuclideanSpace.basisFun (PairedPositiveSingularIndex operator) ℂ
  rw [hilbertSchmidtEnergy_basis_independent _ basis standard.toHilbertBasis,
    hilbertSchmidtEnergy,tsum_fintype,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro idx _
  rw [ENNReal.toReal_ofReal (sq_nonneg _),OrthonormalBasis.coe_toHilbertBasis]
  change ‖pairedEdgeWeightedColumns operator weight images (standard idx)‖^2=_
  rw [pairedEdgeWeightedColumns_on_basis,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),himages.norm_eq_one idx,mul_one,
    Real.sq_sqrt (hweight idx)]

theorem hilbertSchmidtEnergy_pairedEdgeLeftFactor_toReal {ι : Type*}
    (operator : source →L[ℂ] target) (basis : HilbertBasis ι ℂ (PairedEdgeAuxiliary operator)) :
    (hilbertSchmidtEnergy (pairedEdgeLeftFactor operator) basis).toReal =
      ∑ idx : PairedPositiveSingularIndex operator,pairedEdgeSingularValue operator idx.val :=
  hilbertSchmidtEnergy_pairedEdgeWeightedColumns_toReal operator _
    (fun idx => pairedEdgeSingularValue_nonneg operator idx.val) _
    (orthonormal_pairedLeftSingularVector operator) basis

theorem hilbertSchmidtEnergy_pairedEdgeRightFactor_toReal {ι : Type*}
    (operator : source →L[ℂ] target) (basis : HilbertBasis ι ℂ (PairedEdgeAuxiliary operator)) :
    (hilbertSchmidtEnergy (pairedEdgeRightFactor operator) basis).toReal =
      ∑ idx : PairedPositiveSingularIndex operator,pairedEdgeSingularValue operator idx.val :=
  hilbertSchmidtEnergy_pairedEdgeWeightedColumns_toReal operator _
    (fun idx => pairedEdgeSingularValue_nonneg operator idx.val) _
    ((pairedRightSingularBasis operator).orthonormal.comp _ Subtype.val_injective) basis

theorem pairedEdgeWeightedColumns_norm_sq_le {work : Type*}
    [NormedAddCommGroup work] [InnerProductSpace ℂ work]
    (operator : source →L[ℂ] target) (weight : PairedPositiveSingularIndex operator → ℝ)
    (hweight : ∀ idx, 0 ≤ weight idx) (images : PairedPositiveSingularIndex operator → work)
    (himages : Orthonormal ℂ images) {bound : ℝ} (hb : 0 ≤ bound)
    (hbound : ∀ idx, weight idx ≤ bound) :
    ‖pairedEdgeWeightedColumns operator weight images‖^2≤bound := by
  let standard := EuclideanSpace.basisFun (PairedPositiveSingularIndex operator) ℂ
  have hpoint (point : PairedEdgeAuxiliary operator) :
      ‖pairedEdgeWeightedColumns operator weight images point‖^2 ≤ bound*‖point‖^2 := by
    let coeff := fun idx : PairedPositiveSingularIndex operator =>
      ⟪standard idx,point⟫_ℂ*(Real.sqrt (weight idx):ℂ)
    have happly : pairedEdgeWeightedColumns operator weight images point=∑ idx,coeff idx • images idx := by
      calc
        _ = pairedEdgeWeightedColumns operator weight images (∑ idx,⟪standard idx,point⟫_ℂ • standard idx) :=
          congrArg (pairedEdgeWeightedColumns operator weight images) (standard.sum_repr' point).symm
        _ = _ := by simp only [map_sum,map_smul,standard,pairedEdgeWeightedColumns_on_basis,smul_smul,coeff]
    calc
      _ = (⟪pairedEdgeWeightedColumns operator weight images point,
          pairedEdgeWeightedColumns operator weight images point⟫_ℂ).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ = ∑ idx,‖coeff idx‖^2 := by
        rw [happly,himages.inner_sum,Complex.re_sum]
        apply Finset.sum_congr rfl
        intro idx _
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.mul_re,Complex.normSq_apply]
      _ ≤ ∑ idx,bound*‖⟪standard idx,point⟫_ℂ‖^2 := by
        apply Finset.sum_le_sum
        intro idx _
        dsimp only [coeff]
        rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hweight idx)]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hbound idx) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum,standard.sum_sq_norm_inner_right]
  have hnorm : ‖pairedEdgeWeightedColumns operator weight images‖ ≤ Real.sqrt bound := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro point
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hb]
    exact hpoint point
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hb)

theorem pairedEdgeLeftFactor_norm_sq_le (operator : source →L[ℂ] target) :
    ‖pairedEdgeLeftFactor operator‖^2≤‖operator‖ :=
  pairedEdgeWeightedColumns_norm_sq_le operator _
    (fun idx => pairedEdgeSingularValue_nonneg operator idx.val) _
    (orthonormal_pairedLeftSingularVector operator) (norm_nonneg _)
    (fun idx => pairedEdgeSingularValue_le_opNorm operator idx.val)

theorem pairedEdgeRightFactor_norm_sq_le (operator : source →L[ℂ] target) :
    ‖pairedEdgeRightFactor operator‖^2≤‖operator‖ :=
  pairedEdgeWeightedColumns_norm_sq_le operator _
    (fun idx => pairedEdgeSingularValue_nonneg operator idx.val) _
    ((pairedRightSingularBasis operator).orthonormal.comp _ Subtype.val_injective) (norm_nonneg _)
    (fun idx => pairedEdgeSingularValue_le_opNorm operator idx.val)

omit [CompleteSpace source] [CompleteSpace target] in
theorem pairedEdge_extendedTraceNorm_lt_top (operator : source →L[ℂ] target) :
    extendedTraceNorm operator<⊤ := by
  refine lt_of_le_of_lt
    ((extendedTraceNorm_le_iff operator (ENNReal.ofReal ((Module.finrank ℂ source:ℝ)*‖operator‖))).mpr ?_)
    ENNReal.ofReal_lt_top
  intro count right hright left hleft
  apply ENNReal.ofReal_le_ofReal
  have hcount := hright.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcount
  calc
    _ ≤ ∑ _ : Fin count,‖operator‖ := by
      apply Finset.sum_le_sum
      intro idx _
      calc
        _ ≤ ‖left idx‖*‖operator (right idx)‖ := norm_inner_le_norm _ _
        _ = ‖operator (right idx)‖ := by rw [hleft.norm_eq_one idx,one_mul]
        _ ≤ _ := by
          simpa only [hright.norm_eq_one idx,mul_one] using operator.le_opNorm (right idx)
    _ = (count:ℝ)*‖operator‖ := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (norm_nonneg _)

theorem pairedEdge_sum_singularValue_le_traceNorm (operator : source →L[ℂ] target) :
    (∑ idx : PairedPositiveSingularIndex operator,pairedEdgeSingularValue operator idx.val)≤
      (extendedTraceNorm operator).toReal := by
  let order := (Fintype.equivFin (PairedPositiveSingularIndex operator)).symm
  let right := fun idx : PairedPositiveSingularIndex operator => pairedRightSingularBasis operator idx.val
  let left := pairedLeftSingularVector operator
  have hright : Orthonormal ℂ right :=
    (pairedRightSingularBasis operator).orthonormal.comp _ Subtype.val_injective
  have hleft : Orthonormal ℂ left := orthonormal_pairedLeftSingularVector operator
  have hentry (idx : PairedPositiveSingularIndex operator) :
      ‖⟪left idx,operator (right idx)⟫_ℂ‖=pairedEdgeSingularValue operator idx.val := by
    change ‖⟪left idx,operator (pairedRightSingularBasis operator idx.val)⟫_ℂ‖=_
    have hn := (orthonormal_iff_ite.mp hleft) idx idx
    rw [ite_eq_left rfl] at hn
    rw [← pairedLeftSingularVector_mul operator idx,inner_smul_right,← show left idx =
      pairedLeftSingularVector operator idx from rfl,hn,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (pairedEdgeSingularValue_nonneg operator idx.val)]
  have hfin := finite_orthonormal_trace_le operator
    (hright.comp order order.injective) (hleft.comp order order.injective)
  simp only [Function.comp_apply,hentry] at hfin
  rw [order.sum_comp (fun idx => pairedEdgeSingularValue operator idx.val)] at hfin
  exact (ENNReal.toReal_ofReal (Finset.sum_nonneg fun idx _ => pairedEdgeSingularValue_nonneg operator idx.val)).symm.trans_le
    (ENNReal.toReal_mono (pairedEdge_extendedTraceNorm_lt_top operator).ne hfin)

end HighDimPolya

end
end
