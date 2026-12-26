/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Moments.Radial
import Mathlib.Tactic

/-! # The Dirichlet form, its resolution and compactness -/

/-! ## The retained-coordinate density in the manuscript

The Gamma factor is proved for every integer number of retained coordinates.
Neither the ambient dimension nor that number is assumed even.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya

lemma Gamma_half_step_le {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x+1/2) ≤ Real.sqrt x * Real.Gamma x := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    hx (show 0 < x+1 by linarith)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2+1/2=1)
  rw [show (1/2:ℝ)*x+(1/2)*(x+1) = x+1/2 by ring,
    Real.Gamma_add_one hx.ne', Real.mul_rpow hx.le (Real.Gamma_pos_of_pos hx).le] at h
  have he : Real.Gamma x^(1/2:ℝ)*(x^(1/2:ℝ)*Real.Gamma x^(1/2:ℝ)) =
      Real.sqrt x * Real.Gamma x := by
    rw [mul_left_comm, ← Real.rpow_add (Real.Gamma_pos_of_pos hx),
      show (1/2:ℝ)+1/2=1 by norm_num, Real.rpow_one, Real.sqrt_eq_rpow]
  exact h.trans_eq he

lemma Gamma_half_integer_step_le {x p : ℝ} (hx : 0 < x) (n : ℕ)
    (hxp : x+(n:ℝ)/2 ≤ p) :
    Real.Gamma (x+(n:ℝ)/2) ≤ p^((n:ℝ)/2)*Real.Gamma x := by
  have hp : 0 < p := by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
      have h := Gamma_half_step_le hx
      have hxp' : x ≤ p := by norm_num at hxp; linarith
      have hm := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxp')
        (Real.Gamma_pos_of_pos hx).le
      simpa [Real.sqrt_eq_rpow] using h.trans hm
  | more n ih _ =>
      have hn : x+(n:ℝ)/2 ≤ p := by
        simp only [Nat.cast_add, Nat.cast_ofNat] at hxp
        linarith
      have hxn : 0 < x+(n:ℝ)/2 := by positivity
      have hi := ih hn
      have hstep : x+(n:ℝ)/2 ≤ p := hn
      rw [show x+((n+2:ℕ):ℝ)/2 = (x+(n:ℝ)/2)+1 by push_cast; ring,
        Real.Gamma_add_one hxn.ne']
      calc
        _ ≤ p*(p^((n:ℝ)/2)*Real.Gamma x) :=
          mul_le_mul hstep hi (Real.Gamma_pos_of_pos hxn).le hp.le
        _ = p^(((n+2:ℕ):ℝ)/2)*Real.Gamma x := by
          rw [show ((n+2:ℕ):ℝ)/2 = (n:ℝ)/2+1 by push_cast; ring,
            Real.rpow_add hp, Real.rpow_one]
          ring

def retainedGammaFactor (p : ℝ) (K : ℕ) : ℝ :=
  Real.Gamma (p+1)/(p^(1+(K:ℝ)/2)*Real.Gamma (p-(K:ℝ)/2))

lemma retainedGammaFactor_bounds {p : ℝ} {K : ℕ} (h : (K:ℝ)/2 < p) :
    0 < retainedGammaFactor p K ∧ retainedGammaFactor p K ≤ 1 := by
  have hp : 0 < p := lt_of_le_of_lt (by positivity : (0:ℝ) ≤ (K:ℝ)/2) h
  have hx : 0 < p-(K:ℝ)/2 := sub_pos.mpr h
  -- Use p, rather than p+1, as the bound on each recurrence factor.
  have hg' : Real.Gamma (p+1) ≤ p^(1+(K:ℝ)/2)*Real.Gamma (p-(K:ℝ)/2) := by
    have hbase := Gamma_half_integer_step_le hx K
      (show p-(K:ℝ)/2+(K:ℝ)/2 ≤ p by linarith)
    rw [show p-(K:ℝ)/2+(K:ℝ)/2=p by ring] at hbase
    rw [Real.Gamma_add_one hp.ne']
    have hm := mul_le_mul_of_nonneg_left hbase hp.le
    convert hm using 1
    rw [Real.rpow_add hp, Real.rpow_one]
    ring
  unfold retainedGammaFactor
  exact ⟨by positivity, (div_le_one (by positivity)).mpr hg'⟩

/-- Squared-radius density, normalized by the full d-dimensional Weyl ball.
The Fourier factor of the retained coordinates is accounted for separately. -/
def retainedRadialDensity (p : ℝ) (K : ℕ) (u : ℝ) : ℝ :=
  retainedGammaFactor p K *
    if 0 < u then (u/p)^(p-(K:ℝ)/2-1) else 0

def retainedRadialRate (p : ℝ) (K : ℕ) : ℝ := 1-((K:ℝ)/2+1)/p

lemma retainedRadialRate_bounds {p : ℝ} {K : ℕ} (h : (K:ℝ)/2+1 ≤ p) :
    0 ≤ retainedRadialRate p K ∧ retainedRadialRate p K < 1 := by
  have hp : 0 < p := by have : (0:ℝ) ≤ K := Nat.cast_nonneg K; linarith
  unfold retainedRadialRate
  constructor
  · linarith [(div_le_one hp).mpr h]
  · have : 0 < ((K:ℝ)/2+1)/p := by positivity
    linarith

/-- The exact exponential envelope from eq:rho, with its Gamma factor retained. -/
theorem retainedRadialDensity_envelope {p : ℝ} {K : ℕ}
    (h : (K:ℝ)/2+1 ≤ p) (u : ℝ) :
    0 ≤ retainedRadialDensity p K u ∧
      retainedRadialDensity p K u ≤
        Real.exp (retainedRadialRate p K*(u-p)) := by
  have hp : 0 < p := by have : (0:ℝ) ≤ K := Nat.cast_nonneg K; linarith
  have hg := retainedGammaFactor_bounds (show (K:ℝ)/2 < p by linarith)
  unfold retainedRadialDensity
  by_cases hu : 0 < u
  · rw [ite_eq_left hu]
    have hb : 0 < u/p := div_pos hu hp
    have hex : 0 ≤ p-(K:ℝ)/2-1 := by linarith
    have hl := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hb) hex
    have he : (u/p-1)*(p-(K:ℝ)/2-1) = retainedRadialRate p K*(u-p) := by
      unfold retainedRadialRate
      field_simp
      ring
    rw [he] at hl
    have hr : (u/p)^(p-(K:ℝ)/2-1) ≤ Real.exp (retainedRadialRate p K*(u-p)) := by
      rw [Real.rpow_def_of_pos hb]
      exact Real.exp_le_exp.mpr hl
    exact ⟨mul_nonneg hg.1.le (Real.rpow_nonneg hb.le _),
      (mul_le_mul_of_nonneg_right hg.2 (Real.rpow_nonneg hb.le _)).trans
        (by simpa using hr)⟩
  · rw [ite_eq_right hu, mul_zero]
    exact ⟨le_rfl, (Real.exp_pos _).le⟩

end HighDimPolya

end
end

/-! ## Exact retained-coordinate integration

The ambient Lebesgue integral is identified with the Gamma density.
The normalization is the full-dimensional Weyl ball, including odd dimensions.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real

lemma unitBallVolume_gamma {n : ℕ} (hn : 0 < n) :
    unitBallVolume n = Real.sqrt π^n / Real.Gamma ((n:ℝ)/2+1) := by
  let : NeZero n := ⟨hn.ne'⟩
  unfold unitBallVolume
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.toReal_ofReal (by positivity)

lemma radialDensity_shift {q u : ℝ} (hq : 0 < q) :
    radialDensity q (u-q) = if 0 < u then (u/q)^(q-1) else 0 := by
  have he : 1+(u-q)/q = u/q := by field_simp; ring
  simp only [radialDensity, show (-q < u-q) ↔ 0 < u by constructor <;> intro h <;> linarith, he]

set_option maxHeartbeats 800000 in
lemma retainedRadialDensity_normalization {n K : ℕ} (hn : 0 < n) (u : ℝ) :
    let q : ℝ := (n:ℝ)/2
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    (unitBallVolume n*q^q)*radialDensity q (u-q) =
      (unitBallVolume (n+K)*p^p/Real.sqrt π^K)*retainedRadialDensity p K u := by
  dsimp only
  let q : ℝ := (n:ℝ)/2
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  have hq : 0 < q := by dsimp [q]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hpq : p-(K:ℝ)/2=q := by dsimp [p,q]; push_cast; ring
  have hqpow : q^q = q*q^(q-1) := by
    calc
      q^q = q^(q-1+1) := by congr 1; ring
      _ = q*q^(q-1) := by rw [Real.rpow_add hq, Real.rpow_one]; ring
  have hppow : p^p = p^(1+(K:ℝ)/2)*p^(q-1) := by
    rw [← Real.rpow_add hp]
    congr 1
    linarith only [hpq]
  change (unitBallVolume n*q^q)*radialDensity q (u-q) =
    (unitBallVolume (n+K)*p^p/Real.sqrt π^K)*retainedRadialDensity p K u
  rw [radialDensity_shift hq]
  unfold retainedRadialDensity
  by_cases hu : 0 < u
  · rw [ite_eq_left hu, ite_eq_left hu]
    unfold retainedGammaFactor
    rw [hpq, unitBallVolume_gamma hn, unitBallVolume_gamma (show 0 < n+K by omega)]
    change (Real.sqrt π^n / Real.Gamma (q+1)*q^q)*(u/q)^(q-1) =
      (Real.sqrt π^(n+K) / Real.Gamma (p+1)*p^p/Real.sqrt π^K)*
        (Real.Gamma (p+1)/(p^(1+(K:ℝ)/2)*Real.Gamma q)*(u/p)^(q-1))
    rw [Real.Gamma_add_one hq.ne', Real.div_rpow hu.le hq.le,
      Real.div_rpow hu.le hp.le, hqpow, hppow, pow_add]
    have hπ : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hGq := (Real.Gamma_pos_of_pos hq).ne'
    have hGp := (Real.Gamma_pos_of_pos (show 0 < p+1 by linarith)).ne'
    have hqp := (Real.rpow_pos_of_pos hq (q-1)).ne'
    have hpp := (Real.rpow_pos_of_pos hp (q-1)).ne'
    have hpk := (Real.rpow_pos_of_pos hp (1+(K:ℝ)/2)).ne'
    field_simp
  · rw [ite_eq_right hu, ite_eq_right hu]
    ring

set_option maxHeartbeats 800000 in
/-- Exact integration of the n-dimensional squared radius with K
coordinates retained. No estimate or asymptotic is a premise. -/
theorem volume_integral_retainedRadialDensity {n K : ℕ} (hn : 0 < n) (g : ℝ → ℝ) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    (∫ y : Ambient n, g (‖y‖^2)) =
      (unitBallVolume (n+K)*p^p/Real.sqrt π^K)*
        ∫ u, retainedRadialDensity p K u*g u := by
  dsimp only
  let q : ℝ := (n:ℝ)/2
  let p : ℝ := ((n+K:ℕ):ℝ)/2
  have hq : 0 < q := by dsimp [q]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have ha := angular_integral_radialDensity hn (fun s => g (s+q))
  dsimp only at ha
  change (∫ y : Ambient n, g (‖y‖^2-q+q) ∂angularFrequencyMeasure n) =
    (unitBallVolume n*q^q/(2*π)^n)*∫ s, radialDensity q s*g (s+q) at ha
  simp only [sub_add_cancel] at ha
  rw [angularFrequencyMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)] at ha
  have hvol : (∫ y : Ambient n, g (‖y‖^2)) =
      (unitBallVolume n*q^q)*∫ s, radialDensity q s*g (s+q) := by
    have hπ : (2*π:ℝ)^n ≠ 0 := by positivity
    have hm := congrArg (fun x : ℝ => (2*π)^n*x) ha
    simp only [smul_eq_mul] at hm
    field_simp at hm
    exact hm
  rw [hvol]
  have hshift := integral_add_right_eq_self
    (fun u : ℝ => radialDensity q (u-q)*g u) q (μ := volume)
  simp only [add_sub_cancel_right] at hshift
  rw [hshift, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    have h := retainedRadialDensity_normalization (K := K) hn u
    dsimp only at h
    change (unitBallVolume n*q^q)*(radialDensity q (u-q)*g u) =
      (unitBallVolume (n+K)*p^p/Real.sqrt π^K)*(retainedRadialDensity p K u*g u)
    rw [← mul_assoc, h, mul_assoc]

/-- Same identity in the manuscript's angular frequency measure, expressed
using the full d-dimensional Weyl density. -/
theorem angular_integral_retainedRadialDensity {n K : ℕ} (hn : 0 < n) (g : ℝ → ℝ) :
    let p : ℝ := ((n+K:ℕ):ℝ)/2
    (∫ y : Ambient n, g (‖y‖^2) ∂angularFrequencyMeasure n) =
      (radialWeylDensity (n+K)*(2*π)^K/Real.sqrt π^K)*
        ∫ u, retainedRadialDensity p K u*g u := by
  dsimp only
  rw [angularFrequencyMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), volume_integral_retainedRadialDensity (K := K) hn]
  unfold radialWeylDensity
  rw [pow_add]
  simp only [smul_eq_mul]
  field_simp

end HighDimPolya

end
end

/-! ## The real Dirichlet form domain as a closure of smooth jets -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory

abbrev WholeL2 (d : ℕ) := Lp ℝ 2 (volume : Measure (Ambient d))

/-- Slot zero is the value, and the successor slots are the coordinate derivatives. -/
abbrev JetL2 (d : ℕ) := PiLp 2 (fun _ : Fin (d+1) => WholeL2 d)

/-- The unit coordinate vector in the Euclidean norm. -/
def coordinate {d : ℕ} (i : Fin d) : Ambient d := EuclideanSpace.single i 1

theorem smoothCore_memLp {d : ℕ} {Ω : Set (Ambient d)} (u : smoothCore Ω) :
    MemLp (u : Ambient d → ℝ) 2 volume :=
  u.property.1.continuous.memLp_of_hasCompactSupport u.property.2.1

theorem smoothCore_deriv_memLp {d : ℕ} {Ω : Set (Ambient d)} (u : smoothCore Ω)
    (v : Ambient d) : MemLp (fun x => fderiv ℝ (u : Ambient d → ℝ) x v) 2 volume := by
  apply Continuous.memLp_of_hasCompactSupport
  · exact (u.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  · exact (u.property.2.1.fderiv (𝕜 := ℝ)).comp_left
      (g := fun T : Ambient d →L[ℝ] ℝ => T v) (by simp)

/-- The zero-extended value of a smooth test function, as an L² class. -/
def smoothValue {d : ℕ} (Ω : Set (Ambient d)) : smoothCore Ω →ₗ[ℝ] WholeL2 d where
  toFun u := (smoothCore_memLp u).toLp (u : Ambient d → ℝ)
  map_add' u w := MemLp.toLp_add (smoothCore_memLp u) (smoothCore_memLp w)
  map_smul' c u := MemLp.toLp_const_smul c (smoothCore_memLp u)

/-- The directional derivative of a test function, as an L² class. -/
def smoothDeriv {d : ℕ} (Ω : Set (Ambient d)) (v : Ambient d) :
    smoothCore Ω →ₗ[ℝ] WholeL2 d where
  toFun u := (smoothCore_deriv_memLp u v).toLp _
  map_add' u w := by
    apply Lp.ext
    filter_upwards [(smoothCore_deriv_memLp (u+w) v).coeFn_toLp,
      Lp.coeFn_add ((smoothCore_deriv_memLp u v).toLp _)
        ((smoothCore_deriv_memLp w v).toLp _),
      (smoothCore_deriv_memLp u v).coeFn_toLp,
      (smoothCore_deriv_memLp w v).coeFn_toLp] with x huw hadd hu hw
    rw [huw, hadd]
    simp only [Pi.add_apply]
    rw [hu, hw]
    change fderiv ℝ ((u : Ambient d → ℝ) + (w : Ambient d → ℝ)) x v = _
    rw [fderiv_add (u.property.1.differentiable (by simp) x)
      (w.property.1.differentiable (by simp) x)]
    rfl
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(smoothCore_deriv_memLp (c • u) v).coeFn_toLp,
      Lp.coeFn_smul c ((smoothCore_deriv_memLp u v).toLp _),
      (smoothCore_deriv_memLp u v).coeFn_toLp] with x hcu hsmul hu
    simp only [RingHom.id_apply]
    rw [hcu, hsmul]
    simp only [Pi.smul_apply]
    rw [hu]
    change fderiv ℝ (c • (u : Ambient d → ℝ)) x v = _
    rw [fderiv_const_smul (u.property.1.differentiable (by simp) x) c]
    rfl

/-- A smooth function and all its coordinate derivatives as a single jet. -/
def smoothJet {d : ℕ} (Ω : Set (Ambient d)) : smoothCore Ω →ₗ[ℝ] JetL2 d where
  toFun u := WithLp.toLp 2 (Fin.cases (smoothValue Ω u) (fun i => smoothDeriv Ω (coordinate i) u))
  map_add' u w := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [map_add]
    · simp [map_add]
  map_smul' c u := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [map_smul]
    · simp [map_smul]

/-- Closure of the smooth jets supported in Ω. -/
def dirichletGraph {d : ℕ} (Ω : Set (Ambient d)) : Submodule ℝ (JetL2 d) :=
  (smoothJet Ω).range.topologicalClosure

instance {d : ℕ} (Ω : Set (Ambient d)) : CompleteSpace (dirichletGraph Ω) :=
  inferInstanceAs (CompleteSpace (smoothJet Ω).range.topologicalClosure)

/-- The smooth jets map into the closed form domain. -/
def smoothToGraph {d : ℕ} (Ω : Set (Ambient d)) : smoothCore Ω →ₗ[ℝ] dirichletGraph Ω :=
  (smoothJet Ω).codRestrict (dirichletGraph Ω)
    (fun u => (smoothJet Ω).range.le_topologicalClosure ⟨u, rfl⟩)

theorem denseRange_smoothToGraph {d : ℕ} (Ω : Set (Ambient d)) : DenseRange (smoothToGraph Ω) := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hu : (u : JetL2 d) ∈ closure ((smoothJet Ω).range : Set (JetL2 d)) := u.property
  obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.1 hu ε hε
  obtain ⟨w, rfl⟩ := hx
  exact ⟨smoothToGraph Ω w, ⟨w, rfl⟩, hdist⟩

/-- Value projection on the completion. -/
def graphValue {d : ℕ} (Ω : Set (Ambient d)) : dirichletGraph Ω →L[ℝ] WholeL2 d :=
  (PiLp.proj 2 (fun _ : Fin (d+1) => WholeL2 d) 0).comp (dirichletGraph Ω).subtypeL

/-- Coordinate gradient projection on the completion. -/
def graphDeriv {d : ℕ} (Ω : Set (Ambient d)) (i : Fin d) :
    dirichletGraph Ω →L[ℝ] WholeL2 d :=
  (PiLp.proj 2 (fun _ : Fin (d+1) => WholeL2 d) i.succ).comp (dirichletGraph Ω).subtypeL

@[simp] theorem graphValue_smoothToGraph {d : ℕ} (Ω : Set (Ambient d)) (u : smoothCore Ω) :
    graphValue Ω (smoothToGraph Ω u) = smoothValue Ω u := rfl

@[simp] theorem graphDeriv_smoothToGraph {d : ℕ} (Ω : Set (Ambient d)) (i : Fin d)
    (u : smoothCore Ω) : graphDeriv Ω i (smoothToGraph Ω u) = smoothDeriv Ω (coordinate i) u := rfl

end HighDimPolya

end
end

/-! ## Weak gradients on the completed Dirichlet graph -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace

lemma inner_wholeL2 {d : ℕ} (f g : WholeL2 d) :
    ⟪f, g⟫_ℝ = ∫ x, f x * g x := by
  rw [L2.inner_def]
  simp [mul_comm]

lemma inner_smoothValue_smoothDeriv {d : ℕ} {Ω Δ : Set (Ambient d)}
    (u : smoothCore Ω) (w : smoothCore Δ) (v : Ambient d) :
    ⟪smoothValue Ω u, smoothDeriv Δ v w⟫_ℝ =
      ∫ x, (u : Ambient d → ℝ) x * fderiv ℝ (w : Ambient d → ℝ) x v := by
  rw [inner_wholeL2]
  apply integral_congr_ae
  filter_upwards [(smoothCore_memLp u).coeFn_toLp, (smoothCore_deriv_memLp w v).coeFn_toLp]
    with x hu hw
  change (smoothCore_memLp u).toLp _ x * (smoothCore_deriv_memLp w v).toLp _ x = _
  rw [hu, hw]

/-- Continuous linear functional that tests the weak-derivative identity. -/
def weakTest {d : ℕ} (i : Fin d) (φ : smoothCore (Set.univ : Set (Ambient d))) :
    JetL2 d →L[ℝ] ℝ :=
  (innerSL ℝ (smoothValue Set.univ φ)).comp (PiLp.proj 2 (fun _ : Fin (d+1) => WholeL2 d) i.succ) +
  (innerSL ℝ (smoothDeriv Set.univ (coordinate i) φ)).comp
    (PiLp.proj 2 (fun _ : Fin (d+1) => WholeL2 d) 0)

lemma weakTest_smoothJet {d : ℕ} (Ω : Set (Ambient d)) (i : Fin d)
    (φ : smoothCore (Set.univ : Set (Ambient d))) (u : smoothCore Ω) :
    weakTest i φ (smoothJet Ω u) = 0 := by
  change ⟪smoothValue Set.univ φ, smoothDeriv Ω (coordinate i) u⟫_ℝ +
    ⟪smoothDeriv Set.univ (coordinate i) φ, smoothValue Ω u⟫_ℝ = 0
  rw [real_inner_comm (smoothValue Ω u) (smoothDeriv Set.univ (coordinate i) φ),
    inner_smoothValue_smoothDeriv, inner_smoothValue_smoothDeriv]
  let a : Ambient d → ℝ := φ
  let b : Ambient d → ℝ := u
  let v : Ambient d := coordinate i
  have ha : Continuous a := φ.property.1.continuous
  have hb : Continuous b := u.property.1.continuous
  have had : Continuous (fun x => fderiv ℝ a x v) :=
    (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hbd : Continuous (fun x => fderiv ℝ b x v) :=
    (u.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : HasCompactSupport a := φ.property.2.1
  have hd : HasCompactSupport b := u.property.2.1
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := a) (g := b) (v := v)
    ((had.mul hb).integrable_of_hasCompactSupport hd.mul_left)
    ((ha.mul hbd).integrable_of_hasCompactSupport hc.mul_right)
    ((ha.mul hb).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => (φ.property.1.differentiable (by simp)).differentiableAt)
    (fun x _ => (u.property.1.differentiable (by simp)).differentiableAt)
  change (∫ x, a x * fderiv ℝ b x v) + (∫ x, b x * fderiv ℝ a x v) = 0
  rw [h]
  simp_rw [mul_comm (b _) (fderiv ℝ a _ v)]
  exact neg_add_cancel _

/-- Every completed jet satisfies the distributional weak-derivative identity. -/
theorem graph_weak_derivative {d : ℕ} (Ω : Set (Ambient d)) (i : Fin d)
    (φ : smoothCore (Set.univ : Set (Ambient d))) (u : dirichletGraph Ω) :
    ⟪smoothValue Set.univ φ, graphDeriv Ω i u⟫_ℝ +
      ⟪smoothDeriv Set.univ (coordinate i) φ, graphValue Ω u⟫_ℝ = 0 := by
  change weakTest i φ (u : JetL2 d) = 0
  have hcore : (smoothJet Ω).range ≤ (weakTest i φ).ker := by
    rintro x ⟨w, rfl⟩
    exact weakTest_smoothJet Ω i φ w
  exact (smoothJet Ω).range.topologicalClosure_minimal hcore (weakTest i φ).isClosed_ker u.property

/-- The completed graph has no nonzero jet whose value is zero. -/
theorem graphValue_eq_zero_imp {d : ℕ} (Ω : Set (Ambient d))
    (u : dirichletGraph Ω) (hu : graphValue Ω u = 0) : u = 0 := by
  have hgrad (i : Fin d) : graphDeriv Ω i u = 0 := by
    apply (Lp.eq_zero_iff_ae_eq_zero).2
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp (graphDeriv Ω i u)).locallyIntegrable (by norm_num))
    intro g hg hgc
    let φ : smoothCore (Set.univ : Set (Ambient d)) := ⟨g, hg, hgc, subset_univ _⟩
    have hw := graph_weak_derivative Ω i φ u
    rw [hu, inner_zero_right, add_zero, inner_wholeL2] at hw
    change (∫ x, g x * graphDeriv Ω i u x) = 0
    rw [← hw]
    apply integral_congr_ae
    filter_upwards [(smoothCore_memLp φ).coeFn_toLp] with x hx
    change g x * graphDeriv Ω i u x = (smoothCore_memLp φ).toLp _ x * _
    rw [hx]
  apply Subtype.ext
  apply PiLp.ext
  intro k
  refine Fin.cases ?_ (fun i => ?_) k
  · exact hu
  · exact hgrad i

/-- The natural value embedding of the Dirichlet form domain is injective. -/
theorem graphValue_injective {d : ℕ} (Ω : Set (Ambient d)) : Function.Injective (graphValue Ω) := by
  intro u w huw
  apply sub_eq_zero.mp
  apply graphValue_eq_zero_imp Ω (u-w)
  rw [map_sub, huw, sub_self]

end HighDimPolya

end
end

/-! ## The injective dense embedding into the domain L² space -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory
open scoped InnerProductSpace

abbrev DomainL2 {d : ℕ} (Ω : Set (Ambient d)) := Lp ℝ 2 (volume.restrict Ω)

/-- Restriction is defined on actual L² classes and has norm at most one. -/
def restrictL2 {d : ℕ} (Ω : Set (Ambient d)) : WholeL2 d →L[ℝ] DomainL2 Ω := by
  let T : WholeL2 d →ₗ[ℝ] DomainL2 Ω :=
    { toFun := fun f => ((Lp.memLp f).restrict Ω).toLp f
      map_add' := fun f g => Lp_toLp_restrict_add f g Ω
      map_smul' := fun c f => Lp_toLp_restrict_smul c f Ω }
  exact T.mkContinuous 1 (fun f => by simpa [T] using norm_Lp_toLp_restrict_le Ω f)

lemma restrictL2_coeFn {d : ℕ} (Ω : Set (Ambient d)) (f : WholeL2 d) :
    (restrictL2 Ω f : Ambient d → ℝ) =ᵐ[volume.restrict Ω] f :=
  ((Lp.memLp f).restrict Ω).coeFn_toLp

lemma smoothCore_zero_outside {d : ℕ} {Ω : Set (Ambient d)} (u : smoothCore Ω)
    {x : Ambient d} (hx : x ∉ Ω) : (u : Ambient d → ℝ) x = 0 := by
  by_contra h
  exact hx (u.property.2.2 (subset_closure h))

lemma smoothDeriv_zero_outside {d : ℕ} {Ω : Set (Ambient d)} (u : smoothCore Ω)
    (v : Ambient d) {x : Ambient d} (hx : x ∉ Ω) :
    fderiv ℝ (u : Ambient d → ℝ) x v = 0 := by
  have hn : x ∉ tsupport (u : Ambient d → ℝ) := fun h => hx (u.property.2.2 h)
  have hz : fderiv ℝ (u : Ambient d → ℝ) x = 0 := by
    by_contra hc
    exact hn (support_fderiv_subset ℝ hc)
  rw [hz, zero_apply]

lemma restrictL2_compl_smoothValue {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (u : smoothCore Ω) : restrictL2 Ωᶜ (smoothValue Ω u) = 0 := by
  apply (Lp.eq_zero_iff_ae_eq_zero).2
  filter_upwards [restrictL2_coeFn Ωᶜ (smoothValue Ω u),
    ae_restrict_of_ae (smoothCore_memLp u).coeFn_toLp, ae_restrict_mem hs.compl]
    with x hr hv hx
  rw [hr]
  change (smoothCore_memLp u).toLp _ x = 0
  rw [hv]
  exact smoothCore_zero_outside u hx

lemma restrictL2_compl_smoothDeriv {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (u : smoothCore Ω) (v : Ambient d) : restrictL2 Ωᶜ (smoothDeriv Ω v u) = 0 := by
  apply (Lp.eq_zero_iff_ae_eq_zero).2
  filter_upwards [restrictL2_coeFn Ωᶜ (smoothDeriv Ω v u),
    ae_restrict_of_ae (smoothCore_deriv_memLp u v).coeFn_toLp, ae_restrict_mem hs.compl]
    with x hr hv hx
  rw [hr]
  change (smoothCore_deriv_memLp u v).toLp _ x = 0
  rw [hv]
  exact smoothDeriv_zero_outside u v hx

/-- The value of a completed jet vanishes almost everywhere off the domain. -/
theorem restrictL2_compl_graphValue {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (u : dirichletGraph Ω) : restrictL2 Ωᶜ (graphValue Ω u) = 0 := by
  let T : JetL2 d →L[ℝ] DomainL2 Ωᶜ :=
    (restrictL2 Ωᶜ).comp (PiLp.proj 2 (fun _ : Fin (d+1) => WholeL2 d) 0)
  have hcore : (smoothJet Ω).range ≤ T.ker := by
    rintro x ⟨w, rfl⟩
    exact restrictL2_compl_smoothValue hs w
  exact (smoothJet Ω).range.topologicalClosure_minimal hcore T.isClosed_ker u.property

/-- The same support property holds for all weak first derivatives. -/
theorem restrictL2_compl_graphDeriv {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (u : dirichletGraph Ω) (i : Fin d) : restrictL2 Ωᶜ (graphDeriv Ω i u) = 0 := by
  let T : JetL2 d →L[ℝ] DomainL2 Ωᶜ :=
    (restrictL2 Ωᶜ).comp (PiLp.proj 2 (fun _ : Fin (d+1) => WholeL2 d) i.succ)
  have hcore : (smoothJet Ω).range ≤ T.ker := by
    rintro x ⟨w, rfl⟩
    exact restrictL2_compl_smoothDeriv hs w (coordinate i)
  exact (smoothJet Ω).range.topologicalClosure_minimal hcore T.isClosed_ker u.property

/-- The canonical embedding of the form domain into L²(Ω). -/
def domainEmbedding {d : ℕ} (Ω : Set (Ambient d)) : dirichletGraph Ω →L[ℝ] DomainL2 Ω :=
  (restrictL2 Ω).comp (graphValue Ω)

lemma domainEmbedding_smooth_coeFn {d : ℕ} (Ω : Set (Ambient d)) (u : smoothCore Ω) :
    (domainEmbedding Ω (smoothToGraph Ω u) : Ambient d → ℝ) =ᵐ[volume.restrict Ω]
      (u : Ambient d → ℝ) := by
  refine (restrictL2_coeFn Ω (graphValue Ω (smoothToGraph Ω u))).trans ?_
  rw [graphValue_smoothToGraph]
  exact ae_restrict_of_ae (smoothCore_memLp u).coeFn_toLp

theorem domainEmbedding_injective {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) :
    Function.Injective (domainEmbedding Ω) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply graphValue_eq_zero_imp Ω
  have hz : domainEmbedding Ω (u-v) = 0 := by rw [map_sub, huv, sub_self]
  apply (Lp.eq_zero_iff_ae_eq_zero).2
  apply ae_of_ae_restrict_of_ae_restrict_compl Ω
  · exact (restrictL2_coeFn Ω _).symm.trans ((Lp.eq_zero_iff_ae_eq_zero).1 hz)
  · exact (restrictL2_coeFn Ωᶜ _).symm.trans
      ((Lp.eq_zero_iff_ae_eq_zero).1 (restrictL2_compl_graphValue hs (u-v)))

lemma inner_domainL2 {d : ℕ} (Ω : Set (Ambient d)) (f g : DomainL2 Ω) :
    ⟪f,g⟫_ℝ = ∫ x in Ω, f x * g x := by
  rw [L2.inner_def]
  simp [mul_comm]

theorem domainEmbedding_denseRange {d : ℕ} {Ω : Set (Ambient d)} (hs : IsOpen Ω) :
    DenseRange (domainEmbedding Ω) := by
  have hperp : (domainEmbedding Ω).rangeᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    apply (Lp.eq_zero_iff_ae_eq_zero).2
    let F : Ambient d → ℝ := Ω.indicator (f : Ambient d → ℝ)
    have hF : MemLp F 2 volume :=
      (memLp_indicator_iff_restrict hs.measurableSet.nullMeasurableSet).2 (Lp.memLp f)
    have htest : ∀ (g : Ambient d → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
        tsupport g ⊆ Ω → ∫ x, g x • F x = 0 := by
      intro g hg hgc hgs
      let φ : smoothCore Ω := ⟨g, hg, hgc, hgs⟩
      have horth : ⟪domainEmbedding Ω (smoothToGraph Ω φ), f⟫_ℝ = 0 :=
        ((domainEmbedding Ω).range.mem_orthogonal f).1 hf
          (domainEmbedding Ω (smoothToGraph Ω φ)) ⟨smoothToGraph Ω φ, rfl⟩
      rw [inner_domainL2] at horth
      have hind : (fun x => g x • F x) = Ω.indicator (fun x => g x * f x) := by
        funext x
        by_cases hx : x ∈ Ω <;> simp [F, hx, smul_eq_mul]
      rw [hind, integral_indicator hs.measurableSet]
      calc (∫ x in Ω, g x * f x) = ∫ x in Ω, domainEmbedding Ω (smoothToGraph Ω φ) x * f x := by
            apply integral_congr_ae
            filter_upwards [domainEmbedding_smooth_coeFn Ω φ] with x hx
            rw [hx]
        _ = 0 := horth
    have hae : ∀ᵐ x ∂volume, x ∈ Ω → F x = 0 :=
      hs.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hF.locallyIntegrable (by norm_num)).locallyIntegrableOn Ω) htest
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hs.measurableSet] with x hx hmem
    simpa [F, hmem] using hx hmem
  change Dense ((domainEmbedding Ω).range : Set (DomainL2 Ω))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure, hperp, Submodule.bot_orthogonal_eq_top]

end HighDimPolya

end
end

/-! ## Shifted resolvent of the real Dirichlet form

The form-domain inner product is the mass plus the sum of coordinate
Dirichlet energies. Its Riesz solution operator on `L²(Ω)` is `J J*`.
No compactness or spectral enumeration is assumed in the construction.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace BigOperators

/-- The shifted form solution operator on the domain L² space. -/
def dirichletResolvent {d : ℕ} (Ω : Set (Ambient d)) : DomainL2 Ω →L[ℝ] DomainL2 Ω :=
  (domainEmbedding Ω).comp (adjoint (domainEmbedding Ω))

/-- Riesz characterization of the weak solution of the shifted equation. -/
theorem shiftedFormIdentity {d : ℕ} (Ω : Set (Ambient d)) (f : DomainL2 Ω)
    (v : dirichletGraph Ω) :
    ⟪adjoint (domainEmbedding Ω) f, v⟫_ℝ = ⟪f, domainEmbedding Ω v⟫_ℝ :=
  adjoint_inner_left (domainEmbedding Ω) v f

/-- The inclusion has dense range, so the shifted solution operator is injective. -/
theorem dirichletResolvent_injective {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω) :
    Function.Injective (dirichletResolvent Ω) := by
  let J := domainEmbedding Ω
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mp
    (show Dense (J.range : Set (DomainL2 Ω)) from domainEmbedding_denseRange ho)
  have hker : (adjoint J).ker = ⊥ := by
    rw [← J.orthogonal_range, ← Submodule.orthogonal_closure, hd,
      Submodule.top_orthogonal_eq_bot]
  have hj : Function.Injective (adjoint J) := LinearMap.ker_eq_bot.mp hker
  exact (self_comp_adjoint_injective_iff J).2 hj

theorem dirichletResolvent_isSelfAdjoint {d : ℕ} (Ω : Set (Ambient d)) :
    IsSelfAdjoint (dirichletResolvent Ω) := by
  apply isSelfAdjoint_iff'.2
  simp only [dirichletResolvent, adjoint_comp, adjoint_adjoint]

theorem dirichletResolvent_inner_self {d : ℕ} (Ω : Set (Ambient d)) (f : DomainL2 Ω) :
    ⟪f, dirichletResolvent Ω f⟫_ℝ = ‖adjoint (domainEmbedding Ω) f‖ ^ 2 := by
  let J := domainEmbedding Ω
  change ⟪f, J (adjoint J f)⟫_ℝ = _
  calc
    ⟪f, J (adjoint J f)⟫_ℝ = ⟪adjoint J f, adjoint J f⟫_ℝ :=
      (adjoint_inner_left J (adjoint J f) f).symm
    _ = ‖adjoint J f‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- On the graph, the inner product splits as mass plus gradient energy. -/
theorem graph_inner_sum {d : ℕ} (Ω : Set (Ambient d)) (u v : dirichletGraph Ω) :
    ⟪u, v⟫_ℝ = ⟪graphValue Ω u, graphValue Ω v⟫_ℝ +
      ∑ i : Fin d, ⟪graphDeriv Ω i u, graphDeriv Ω i v⟫_ℝ := by
  change ⟪(u : JetL2 d), (v : JetL2 d)⟫_ℝ = _
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  rfl

/-- The Dirichlet energy pairing on the completed form domain. -/
def graphEnergy {d : ℕ} (Ω : Set (Ambient d)) (u v : dirichletGraph Ω) : ℝ :=
  ∑ i : Fin d, ⟪graphDeriv Ω i u, graphDeriv Ω i v⟫_ℝ

/-- The whole-space mass pairing is unchanged by restriction because the
functions in the form domain are zero almost everywhere off Ω. -/
theorem graphValue_inner_eq_domain {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (u v : dirichletGraph Ω) :
    ⟪graphValue Ω u, graphValue Ω v⟫_ℝ = ⟪domainEmbedding Ω u, domainEmbedding Ω v⟫_ℝ := by
  rw [inner_wholeL2, inner_domainL2]
  have hi := (Lp.memLp (graphValue Ω u)).integrable_mul (Lp.memLp (graphValue Ω v))
  have haux := integral_add_compl hs hi
  have hzero : ∫ x in Ωᶜ, graphValue Ω u x * graphValue Ω v x = 0 := by
    have h := (Lp.eq_zero_iff_ae_eq_zero).1 (restrictL2_compl_graphValue hs u)
    have hu := (restrictL2_coeFn Ωᶜ (graphValue Ω u)).symm.trans h
    rw [← integral_zero (μ := volume.restrict Ωᶜ) (α := Ambient d) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    simp only [Pi.zero_apply] at hx
    rw [hx, zero_mul]
  change (∫ x in Ω, graphValue Ω u x * graphValue Ω v x) +
    (∫ x in Ωᶜ, graphValue Ω u x * graphValue Ω v x) =
    ∫ x, graphValue Ω u x * graphValue Ω v x at haux
  rw [hzero, add_zero] at haux
  rw [← haux]
  apply integral_congr_ae
  filter_upwards [restrictL2_coeFn Ω (graphValue Ω u), restrictL2_coeFn Ω (graphValue Ω v)] with x hu hv
  change graphValue Ω u x * graphValue Ω v x = restrictL2 Ω (graphValue Ω u) x *
    restrictL2 Ω (graphValue Ω v) x
  rw [hu, hv]

/-- Weak equation for the canonical shifted Dirichlet resolvent. -/
theorem dirichletResolvent_formEq {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (f : DomainL2 Ω) (v : dirichletGraph Ω) :
    graphEnergy Ω (adjoint (domainEmbedding Ω) f) v =
      ⟪f - dirichletResolvent Ω f, domainEmbedding Ω v⟫_ℝ := by
  have h := shiftedFormIdentity Ω f v
  rw [graph_inner_sum, graphValue_inner_eq_domain hs] at h
  change ⟪dirichletResolvent Ω f, domainEmbedding Ω v⟫_ℝ +
    graphEnergy Ω (adjoint (domainEmbedding Ω) f) v = ⟪f, domainEmbedding Ω v⟫_ℝ at h
  calc
    graphEnergy Ω (adjoint (domainEmbedding Ω) f) v =
        ⟪f, domainEmbedding Ω v⟫_ℝ - ⟪dirichletResolvent Ω f, domainEmbedding Ω v⟫_ℝ :=
      eq_sub_of_add_eq (by rw [add_comm]; exact h)
    _ = ⟪f - dirichletResolvent Ω f, domainEmbedding Ω v⟫_ℝ := (inner_sub_left ..).symm

end HighDimPolya

end
end

/-! ## The operator associated with the Dirichlet form -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

/-- The full-domain partial map for the bounded shifted solution operator. -/
def resolventPMap {d : ℕ} (Ω : Set (Ambient d)) : DomainL2 Ω →ₗ.[ℝ] DomainL2 Ω :=
  (dirichletResolvent Ω).toLinearMap.toPMap ⊤

/-- The inverse has domain precisely the range of the shifted resolvent. -/
def shiftedDirichletOperator {d : ℕ} (Ω : Set (Ambient d)) : DomainL2 Ω →ₗ.[ℝ] DomainL2 Ω :=
  (resolventPMap Ω).inverse

/-- Subtract the identity on that same domain to undo the shift. -/
def realDirichletOperator {d : ℕ} (Ω : Set (Ambient d)) : DomainL2 Ω →ₗ.[ℝ] DomainL2 Ω where
  domain := (shiftedDirichletOperator Ω).domain
  toFun := (shiftedDirichletOperator Ω).toFun - (shiftedDirichletOperator Ω).domain.subtype

theorem realDirichletOperator_domain {d : ℕ} (Ω : Set (Ambient d)) :
    (realDirichletOperator Ω).domain = (dirichletResolvent Ω).range := by
  change (resolventPMap Ω).inverse.domain = (dirichletResolvent Ω).range
  rw [LinearPMap.inverse_domain]
  ext f
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(v : DomainL2 Ω), hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨⟨v, Submodule.mem_top⟩, hv⟩

def resolventDomainVector {d : ℕ} (Ω : Set (Ambient d)) (f : DomainL2 Ω) :
    (realDirichletOperator Ω).domain :=
  ⟨dirichletResolvent Ω f, by rw [realDirichletOperator_domain]; exact ⟨f, rfl⟩⟩

lemma resolventPMap_ker_eq_bot {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω) :
    (resolventPMap Ω).ker = ⊥ := by
  rw [LinearPMap.ker_eq_bot']
  intro f hf
  apply Subtype.ext
  apply dirichletResolvent_injective ho
  change dirichletResolvent Ω (f : DomainL2 Ω) = 0 at hf
  change dirichletResolvent Ω (f : DomainL2 Ω) = dirichletResolvent Ω 0
  rw [map_zero]
  exact hf

theorem realDirichletOperator_resolvent {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (f : DomainL2 Ω) : realDirichletOperator Ω (resolventDomainVector Ω f) =
      f - dirichletResolvent Ω f := by
  have h := LinearPMap.inverse_apply_eq (f := resolventPMap Ω)
    (resolventPMap_ker_eq_bot ho) (y := resolventDomainVector Ω f)
    (x := f) (resolventDomainVector Ω f).property Submodule.mem_top rfl
  change (resolventPMap Ω).inverse (resolventDomainVector Ω f) - dirichletResolvent Ω f = _
  exact congrArg (fun y : DomainL2 Ω => y - dirichletResolvent Ω f) h

/-- An element is in the operator graph exactly when its form action is
represented by its given right-hand side in the domain L² pairing. -/
theorem realDirichletOperator_graph_iff {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (u : dirichletGraph Ω) (g : DomainL2 Ω) :
    (∃ v : (realDirichletOperator Ω).domain,
      (v : DomainL2 Ω) = domainEmbedding Ω u ∧ realDirichletOperator Ω v = g) ↔
      ∀ w : dirichletGraph Ω, graphEnergy Ω u w = ⟪g, domainEmbedding Ω w⟫_ℝ := by
  constructor
  · rintro ⟨v, hv, hAv⟩ w
    obtain ⟨f, hf⟩ : ∃ f : DomainL2 Ω, dirichletResolvent Ω f = (v : DomainL2 Ω) := by
      have hm : (v : DomainL2 Ω) ∈ (dirichletResolvent Ω).range :=
        (realDirichletOperator_domain Ω) ▸ v.property
      exact hm
    have hve : v = resolventDomainVector Ω f := Subtype.ext hf.symm
    rw [hve, realDirichletOperator_resolvent ho] at hAv
    have hu : adjoint (domainEmbedding Ω) f = u := by
      apply domainEmbedding_injective ho.measurableSet
      exact hf.trans hv
    rw [← hu, ← hAv]
    exact dirichletResolvent_formEq ho.measurableSet f w
  · intro h
    let f := g + domainEmbedding Ω u
    have hu : adjoint (domainEmbedding Ω) f = u := by
      apply ext_inner_right ℝ
      intro w
      rw [shiftedFormIdentity, graph_inner_sum, graphValue_inner_eq_domain ho.measurableSet]
      change ⟪g + domainEmbedding Ω u, domainEmbedding Ω w⟫_ℝ =
        ⟪domainEmbedding Ω u, domainEmbedding Ω w⟫_ℝ + graphEnergy Ω u w
      rw [inner_add_left, h w, add_comm]
    have hR : dirichletResolvent Ω f = domainEmbedding Ω u := by
      exact congrArg (domainEmbedding Ω) hu
    refine ⟨resolventDomainVector Ω f, hR, ?_⟩
    rw [realDirichletOperator_resolvent ho, hR]
    exact add_sub_cancel_right g _

/-- Every point of the operator domain comes from the shifted resolvent. -/
theorem resolventDomainVector_surjective {d : ℕ} (Ω : Set (Ambient d)) :
    Function.Surjective (resolventDomainVector Ω) := by
  intro v
  have hv : (v : DomainL2 Ω) ∈ (dirichletResolvent Ω).range :=
    (realDirichletOperator_domain Ω) ▸ v.property
  obtain ⟨f, hf⟩ := hv
  exact ⟨f, Subtype.ext hf⟩

theorem realDirichletOperator_denseDomain {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω) :
    Dense ((realDirichletOperator Ω).domain : Set (DomainL2 Ω)) := by
  have hR := (isSelfAdjoint_iff'.1 (dirichletResolvent_isSelfAdjoint Ω))
  rw [realDirichletOperator_domain, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range,
    hR, LinearMap.ker_eq_bot]
  exact dirichletResolvent_injective ho

/-- The real Dirichlet operator is self-adjoint on its actual L² domain. -/
theorem realDirichletOperator_isSelfAdjoint {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω) :
    IsSelfAdjoint (realDirichletOperator Ω) := by
  let A := realDirichletOperator Ω
  let R := dirichletResolvent Ω
  have hR (f g : DomainL2 Ω) : ⟪R f, g⟫_ℝ = ⟪f, R g⟫_ℝ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (dirichletResolvent_isSelfAdjoint Ω)) f g
  have hd : Dense (A.domain : Set (DomainL2 Ω)) := realDirichletOperator_denseDomain ho
  have happ (f : DomainL2 Ω) : A (resolventDomainVector Ω f) = f - R f :=
    realDirichletOperator_resolvent ho f
  have hsym : A.IsFormalAdjoint A := by
    intro u v
    obtain ⟨f, rfl⟩ := resolventDomainVector_surjective Ω u
    obtain ⟨g, rfl⟩ := resolventDomainVector_surjective Ω v
    change ⟪A (resolventDomainVector Ω f), R g⟫_ℝ =
      ⟪R f, A (resolventDomainVector Ω g)⟫_ℝ
    rw [happ, happ, inner_sub_left, inner_sub_right, hR f g]
  have hrec (u : A.adjoint.domain) : R ((u : DomainL2 Ω) + A.adjoint u) = (u : DomainL2 Ω) := by
    apply ext_inner_right ℝ
    intro f
    have h := LinearPMap.adjoint_isFormalAdjoint (hT := hd) u (resolventDomainVector Ω f)
    change ⟪A.adjoint u, R f⟫_ℝ = ⟪(u : DomainL2 Ω), A (resolventDomainVector Ω f)⟫_ℝ at h
    rw [happ, inner_sub_right] at h
    rw [hR, inner_add_left, h, add_sub_cancel]
  change A.adjoint = A
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro x hx
      have he := hrec ⟨x, hx⟩
      change R (x + A.adjoint ⟨x, hx⟩) = x at he
      exact he ▸ (resolventDomainVector Ω (x + A.adjoint ⟨x, hx⟩)).property
    · intro u v huv
      let f := (u : DomainL2 Ω) + A.adjoint u
      have hv : v = resolventDomainVector Ω f := Subtype.ext (huv.symm.trans (hrec u).symm)
      rw [hv, happ]
      change A.adjoint u = f - R f
      rw [show R f = (u : DomainL2 Ω) from hrec u]
      exact (add_sub_cancel_left _ _).symm
  · exact LinearPMap.IsFormalAdjoint.le_adjoint hd hsym

/-- Every vector in the operator domain is represented by an actual form vector. -/
theorem realDirichletOperator_representative {d : ℕ} (Ω : Set (Ambient d))
    (v : (realDirichletOperator Ω).domain) :
    ∃ u : dirichletGraph Ω, domainEmbedding Ω u = (v : DomainL2 Ω) := by
  obtain ⟨f, rfl⟩ := resolventDomainVector_surjective Ω v
  exact ⟨adjoint (domainEmbedding Ω) f, rfl⟩

/-- The operator is nonnegative, with quadratic form equal to gradient energy. -/
theorem realDirichletOperator_inner_nonneg {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (v : (realDirichletOperator Ω).domain) :
    0 ≤ ⟪realDirichletOperator Ω v, (v : DomainL2 Ω)⟫_ℝ := by
  obtain ⟨u, hu⟩ := realDirichletOperator_representative Ω v
  have h := (realDirichletOperator_graph_iff ho u (realDirichletOperator Ω v)).1
    ⟨v, hu.symm, rfl⟩ u
  rw [hu] at h
  rw [← h]
  unfold graphEnergy
  exact Finset.sum_nonneg (fun _ _ => real_inner_self_nonneg)

/-- A positive or negative weak eigenvalue relation is an actual operator graph
relation, and conversely, with the same form representative. -/
theorem realDirichletOperator_weakEigen_iff {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (u : dirichletGraph Ω) (lam : ℝ) :
    (∃ v : (realDirichletOperator Ω).domain, (v : DomainL2 Ω) = domainEmbedding Ω u ∧
      realDirichletOperator Ω v = lam • (v : DomainL2 Ω)) ↔
      ∀ w : dirichletGraph Ω,
        graphEnergy Ω u w = lam * ⟪domainEmbedding Ω u, domainEmbedding Ω w⟫_ℝ := by
  have h := realDirichletOperator_graph_iff ho u (lam • domainEmbedding Ω u)
  constructor
  · rintro ⟨v, hv, he⟩ w
    rw [hv] at he
    have hw := h.mp ⟨v, hv, he⟩ w
    simpa only [real_inner_smul_left] using hw
  · intro hweak
    obtain ⟨v, hv, he⟩ := h.mpr (fun w => by rw [real_inner_smul_left]; exact hweak w)
    exact ⟨v, hv, he.trans (congrArg (fun z : DomainL2 Ω => lam • z) hv.symm)⟩

end HighDimPolya

end
end

/-! ## The derivative identity and high frequency estimate on the Schwartz core -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Metric FourierTransform LineDeriv
open scoped InnerProductSpace SchwartzMap Real

/-- The angular Fourier transform of a directional derivative has symbol `i ξ · v`. -/
theorem angularFourier_lineDeriv {d : ℕ} (f : 𝓢(Ambient d, ℂ)) (v ξ : Ambient d) :
    angularFourier (∂_{v} f : 𝓢(Ambient d, ℂ)) ξ = (↑(⟪ξ, v⟫_ℝ) * Complex.I) * angularFourier f ξ := by
  have hp : (2 * π : ℝ) ≠ 0 := ne_of_gt (by positivity)
  let η : Ambient d := (2 * π : ℝ)⁻¹ • ξ
  rw [angularFourier_eq_fourier, angularFourier_eq_fourier]
  change (𝓕 ((∂_{v} f : 𝓢(Ambient d, ℂ)) : Ambient d → ℂ)) η =
    (↑(⟪ξ, v⟫_ℝ) * Complex.I) * (𝓕 (f : Ambient d → ℂ)) η
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe,
    SchwartzMap.fourier_lineDerivOp_eq]
  have hg : (fun x : Ambient d => ⟪x, v⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  change (2 * (π : ℂ) * Complex.I) * (SchwartzMap.smulLeftCLM ℂ _ (𝓕 f)) η = _
  rw [SchwartzMap.smulLeftCLM_apply_apply hg]
  have hη : ⟪η, v⟫_ℝ = (2 * π : ℝ)⁻¹ * ⟪ξ, v⟫_ℝ := by
    simp only [η, real_inner_smul_left]
  rw [hη, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  change 2 * (π : ℂ) * Complex.I * (((2 * (π : ℂ))⁻¹ * ↑⟪ξ, v⟫_ℝ) * 𝓕 f η) = _
  have hp' : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast hp
  calc
    _ = ((2 * (π : ℂ)) * (2 * (π : ℂ))⁻¹) * (↑⟪ξ, v⟫_ℝ * Complex.I) * 𝓕 f η := by ring
    _ = _ := by rw [mul_inv_cancel₀ hp', one_mul]

set_option maxHeartbeats 800000 in
/-- Parseval turns the sum of the squared coordinate derivatives into the
actual shifted-resolvent energy weight `‖ξ‖²`, in every dimension. -/
theorem angularFourier_weighted_norm_sq {d : ℕ} (f : 𝓢(Ambient d, ℂ)) :
    (∫ ξ, ‖ξ‖ ^ 2 * ‖angularFourier f ξ‖ ^ 2 ∂angularFrequencyMeasure d) =
      ∑ i : Fin d, ∫ x, ‖(∂_{coordinate i} f) x‖ ^ 2 := by
  have hpoint (ξ : Ambient d) :
      ‖ξ‖ ^ 2 * ‖angularFourier f ξ‖ ^ 2 =
        ∑ i : Fin d, ‖angularFourier (∂_{coordinate i} f : 𝓢(Ambient d, ℂ)) ξ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [angularFourier_lineDeriv, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_pow,
      coordinate, EuclideanSpace.inner_single_right]
    simp
  simp_rw [hpoint]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    exact integral_norm_sq_angularFourier (∂_{coordinate i} f : 𝓢(Ambient d, ℂ))
  · intro i _
    let g : 𝓢(Ambient d, ℂ) := ∂_{coordinate i} f
    let G : Lp ℂ 2 (angularFrequencyMeasure d) := angularFourierL2 d (g.toLp 2 volume)
    have h : MemLp (G : Ambient d → ℂ) 2 (angularFrequencyMeasure d) := Lp.memLp G
    have he : (G : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] angularFourier g :=
      angularFourierL2_coeFn_schwartz g
    have h' : MemLp (angularFourier g) 2 (angularFrequencyMeasure d) := (memLp_congr_ae he).mp h
    exact h'.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)

/-- On the complement of the frequency ball the derivative norm controls the
Fourier mass with sharp factor `R⁻²` on the Schwartz core. -/
theorem angularFourier_tail_integral_le {d : ℕ} (f : 𝓢(Ambient d, ℂ)) {R : ℝ}
    (hR : 0 < R) :
    (∫ ξ in (closedBall (0 : Ambient d) R)ᶜ, ‖angularFourier f ξ‖ ^ 2
      ∂angularFrequencyMeasure d) ≤
      (R ^ 2)⁻¹ * ∑ i : Fin d, ∫ x, ‖(∂_{coordinate i} f) x‖ ^ 2 := by
  let μ := angularFrequencyMeasure d
  let s := (closedBall (0 : Ambient d) R)ᶜ
  let F (ξ : Ambient d) := ‖angularFourier f ξ‖ ^ 2
  have hi (g : 𝓢(Ambient d, ℂ)) : Integrable (fun ξ => ‖angularFourier g ξ‖ ^ 2) μ := by
    let G : Lp ℂ 2 μ := angularFourierL2 d (g.toLp 2 volume)
    have he : (G : Ambient d → ℂ) =ᵐ[μ] angularFourier g := angularFourierL2_coeFn_schwartz g
    have hm : MemLp (angularFourier g) 2 μ := (memLp_congr_ae he).mp (Lp.memLp G)
    exact hm.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hiw : Integrable (fun ξ => ‖ξ‖ ^ 2 * F ξ) μ := by
    have he : (fun ξ : Ambient d => ‖ξ‖ ^ 2 * F ξ) =
        fun ξ => ∑ i : Fin d, ‖angularFourier (∂_{coordinate i} f : 𝓢(Ambient d, ℂ)) ξ‖ ^ 2 := by
      funext ξ
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [angularFourier_lineDeriv, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_pow,
        coordinate, EuclideanSpace.inner_single_right]
      simp [F]
    rw [he]
    exact integrable_finsetSum _ (fun i _ => hi (∂_{coordinate i} f))
  have hmono : (∫ ξ in s, R ^ 2 * F ξ ∂μ) ≤ ∫ ξ in s, ‖ξ‖ ^ 2 * F ξ ∂μ := by
    apply setIntegral_mono_on ((hi f).const_mul _).integrableOn hiw.integrableOn
      measurableSet_closedBall.compl
    intro ξ hξ
    have hξ' : R < ‖ξ‖ := lt_of_not_ge (fun h => hξ (mem_closedBall_zero_iff.mpr h))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hξ'.le 2) (sq_nonneg _)
  have hwhole : (∫ ξ in s, ‖ξ‖ ^ 2 * F ξ ∂μ) ≤ ∫ ξ, ‖ξ‖ ^ 2 * F ξ ∂μ :=
    setIntegral_le_integral hiw (Filter.Eventually.of_forall fun ξ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have h := hmono.trans hwhole
  rw [integral_const_mul, angularFourier_weighted_norm_sq] at h
  change (∫ ξ in s, F ξ ∂μ) ≤ _
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (sq_pos_of_pos hR)).mpr (by simpa only [mul_comm] using h)

end HighDimPolya

end
end

/-! ## Compactness of the Dirichlet embedding on finite-volume open sets -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory Metric ContinuousLinearMap Filter LineDeriv
open scoped SchwartzMap InnerProductSpace Topology

/-- Pointwise complexification of a real L² class. -/
def complexifyL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := Complex.ofRealCLM.compLpL 2 μ

theorem complexifyL2_coeFn {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : Lp ℝ 2 μ) :
    (complexifyL2 μ u : X → ℂ) =ᵐ[μ] fun x => (u x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL u

/-- Squared norm expressed as an integral, for any complex L² class. -/
theorem complexL2_norm_sq {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  simp_rw [inner_self_eq_norm_sq]

/-- The support-preserving complex Schwartz test function. -/
def complexSmoothCore {d : ℕ} {Ω : Set (Ambient d)} (u : smoothCore Ω) : 𝓢(Ambient d, ℂ) :=
  (u.property.2.1.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp u.property.1)

lemma complexSmoothCore_apply {d : ℕ} {Ω : Set (Ambient d)} (u : smoothCore Ω) (x : Ambient d) :
    complexSmoothCore u x = ((u : Ambient d → ℝ) x : ℂ) := rfl

lemma complexSmoothCore_toLp {d : ℕ} {Ω : Set (Ambient d)} (u : smoothCore Ω) :
    (complexSmoothCore u).toLp 2 volume = complexifyL2 volume (smoothValue Ω u) := by
  apply Lp.ext
  filter_upwards [(complexSmoothCore u).coeFn_toLp (p := 2) two_ne_zero volume,
    complexifyL2_coeFn volume (smoothValue Ω u), (smoothCore_memLp u).coeFn_toLp] with x h₁ h₂ h₃
  rw [h₁, h₂]
  change complexSmoothCore u x = (((smoothCore_memLp u).toLp _ : Ambient d → ℝ) x : ℂ)
  rw [h₃, complexSmoothCore_apply]

lemma complexSmoothCore_deriv_norm_sq {d : ℕ} {Ω : Set (Ambient d)} (u : smoothCore Ω) (i : Fin d) :
    (∫ x, ‖(∂_{coordinate i} (complexSmoothCore u) : 𝓢(Ambient d, ℂ)) x‖ ^ 2) =
      ‖smoothDeriv Ω (coordinate i) u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_wholeL2]
  apply integral_congr_ae
  filter_upwards [(smoothCore_deriv_memLp u (coordinate i)).coeFn_toLp] with x hx
  change ‖(∂_{coordinate i} (complexSmoothCore u) : 𝓢(Ambient d, ℂ)) x‖ ^ 2 =
    ((smoothCore_deriv_memLp u (coordinate i)).toLp _ : Ambient d → ℝ) x *
      ((smoothCore_deriv_memLp u (coordinate i)).toLp _ : Ambient d → ℝ) x
  rw [hx, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd : HasFDerivAt (complexSmoothCore u : Ambient d → ℂ)
      (Complex.ofRealCLM.comp (fderiv ℝ (u : Ambient d → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (u.property.1.differentiable (by simp) x).hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, pow_two]

/-- The inclusion followed by complexification and the angular Fourier transform. -/
def formFourier {d : ℕ} (Ω : Set (Ambient d)) : dirichletGraph Ω →L[ℝ]
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  ((angularFourierL2 d).toContinuousLinearMap.restrictScalars ℝ).comp
    ((complexifyL2 volume).comp (graphValue Ω))

/-- Complexification of the inclusion agrees with restricting the complex value. -/
lemma complexify_domainEmbedding {d : ℕ} (Ω : Set (Ambient d)) (u : dirichletGraph Ω) :
    complexifyL2 (volume.restrict Ω) (domainEmbedding Ω u) =
      LpToLpRestrictCLM (Ambient d) ℂ ℂ volume 2 Ω (complexifyL2 volume (graphValue Ω u)) := by
  apply Lp.ext
  filter_upwards [complexifyL2_coeFn (volume.restrict Ω) (domainEmbedding Ω u),
    restrictL2_coeFn Ω (graphValue Ω u),
    LpToLpRestrictCLM_coeFn ℂ Ω (complexifyL2 volume (graphValue Ω u)),
    (complexifyL2_coeFn volume (graphValue Ω u)).restrict (s := Ω)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄]
  exact congrArg Complex.ofReal h₂

/-- Restriction of the form-domain Fourier transform to a finite frequency ball is compact. -/
theorem formFourier_low_compact {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (R : ℝ) :
    IsCompactOperator (((angularFrequencyRestrict d R).restrictScalars ℝ).comp (formFourier Ω)) := by
  let T := ((angularFrequencyRestrict d R).restrictScalars ℝ).comp (formFourier Ω)
  let K := ((compactFourierCutoff Ω R).restrictScalars ℝ).comp
      ((complexifyL2 (volume.restrict Ω)).comp (domainEmbedding Ω))
  have he (u : dirichletGraph Ω) : T u = K u := by
    refine (denseRange_smoothToGraph Ω).induction_on (p := fun w => T w = K w) u
      (isClosed_eq T.continuous K.continuous) ?_
    intro w
    change angularFrequencyRestrict d R (angularFourierL2 d
      (complexifyL2 volume (graphValue Ω (smoothToGraph Ω w)))) =
      compactFourierCutoff Ω R (complexifyL2 (volume.restrict Ω) (domainEmbedding Ω (smoothToGraph Ω w)))
    rw [complexify_domainEmbedding, graphValue_smoothToGraph, ← complexSmoothCore_toLp]
    exact (compactFourierCutoff_schwartz Ω hs R (complexSmoothCore w)
      (fun x hx => by rw [complexSmoothCore_apply, smoothCore_zero_outside w hx, Complex.ofReal_zero])).symm
  have hK : IsCompactOperator K :=
    (compactFourierCutoff_isCompactOperator Ω R).comp_clm
      ((complexifyL2 (volume.restrict Ω)).comp (domainEmbedding Ω))
  change IsCompactOperator T
  rw [show T = K from ContinuousLinearMap.ext he]
  exact hK

/-- Isometric pullback from restricted angular measure to the frequency ball. -/
def frequencyBallPull (d : ℕ) (R : ℝ) :
    Lp ℂ 2 ((angularFrequencyMeasure d).restrict (closedBall 0 R)) →ₗᵢ[ℂ]
      Lp ℂ 2 (ballFrequencyMeasure d R) :=
  Lp.compMeasurePreservingₗᵢ ℂ Subtype.val
    (measurePreserving_subtypeVal (μa := angularFrequencyMeasure d) measurableSet_closedBall)

/-- Extend the compact low frequency part back to the whole frequency space. -/
def formFourierLow {d : ℕ} (Ω : Set (Ambient d)) (R : ℝ) : dirichletGraph Ω →L[ℝ]
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  (((zeroExtendL2 measurableSet_closedBall).toContinuousLinearMap.comp
    (adjoint (frequencyBallPull d R).toContinuousLinearMap)).restrictScalars ℝ).comp
    (((angularFrequencyRestrict d R).restrictScalars ℝ).comp (formFourier Ω))

theorem formFourierLow_compact {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (R : ℝ) : IsCompactOperator (formFourierLow Ω R) := by
  unfold formFourierLow
  exact (formFourier_low_compact hs R).clm_comp
    (((zeroExtendL2 measurableSet_closedBall).toContinuousLinearMap.comp
      (adjoint (frequencyBallPull d R).toContinuousLinearMap)).restrictScalars ℝ)

/-- The error is exactly the high-frequency restriction, extended by zero. -/
theorem formFourier_sub_low {d : ℕ} (Ω : Set (Ambient d)) (R : ℝ) (u : dirichletGraph Ω) :
    formFourier Ω u - formFourierLow Ω R u =
      zeroExtendL2 (measurableSet_closedBall (x := (0 : Ambient d)) (ε := R)).compl
        (LpToLpRestrictCLM (Ambient d) ℂ ℂ (angularFrequencyMeasure d) 2 (closedBall 0 R)ᶜ
          (formFourier Ω u)) := by
  let L := (frequencyBallPull d R).toContinuousLinearMap
  have hL := (ContinuousLinearMap.isometry_iff_adjoint_comp_self L).mp (frequencyBallPull d R).isometry
  let s := closedBall (0 : Ambient d) R
  let F := formFourier Ω u
  let G := LpToLpRestrictCLM (Ambient d) ℂ ℂ (angularFrequencyMeasure d) 2 s F
  have he : adjoint L (L G) = G := congrArg (fun T : _ →L[ℂ] _ => T G) hL
  change F - zeroExtendL2 measurableSet_closedBall (adjoint L (L G)) = _
  rw [he]
  exact sub_zeroExtend_restrict measurableSet_closedBall F

set_option maxHeartbeats 1000000 in
/-- Squared Fourier tail controlled by the gradient seminorm, without a mass term. -/
theorem formFourier_error_sq_le {d : ℕ} (Ω : Set (Ambient d)) {R : ℝ} (hR : 0 < R)
    (u : dirichletGraph Ω) : ‖formFourier Ω u - formFourierLow Ω R u‖ ^ 2 ≤
      (R ^ 2)⁻¹ * ∑ i : Fin d, ‖graphDeriv Ω i u‖ ^ 2 := by
  let T := formFourier Ω - formFourierLow Ω R
  refine (denseRange_smoothToGraph Ω).induction_on
    (p := fun w => ‖T w‖ ^ 2 ≤ (R ^ 2)⁻¹ * ∑ i : Fin d, ‖graphDeriv Ω i w‖ ^ 2) u
    (isClosed_le (T.continuous.norm.pow 2)
      (continuous_const.mul (continuous_finsetSum _ fun i _ => (graphDeriv Ω i).continuous.norm.pow 2))) ?_
  intro w
  let v := smoothToGraph Ω w
  change ‖formFourier Ω v - formFourierLow Ω R v‖ ^ 2 ≤
    (R ^ 2)⁻¹ * ∑ i : Fin d, ‖graphDeriv Ω i v‖ ^ 2
  rw [formFourier_sub_low, LinearIsometry.norm_map]
  let s := (closedBall (0 : Ambient d) R)ᶜ
  let μ := angularFrequencyMeasure d
  let F := angularFourierL2 d ((complexSmoothCore w).toLp 2 volume)
  have hF : formFourier Ω v = F := by
    change angularFourierL2 d (complexifyL2 volume (graphValue Ω (smoothToGraph Ω w))) = F
    rw [graphValue_smoothToGraph, ← complexSmoothCore_toLp]
  rw [hF]
  let G := LpToLpRestrictCLM (Ambient d) ℂ ℂ μ 2 s F
  change ‖G‖ ^ 2 ≤ (R ^ 2)⁻¹ * ∑ i : Fin d, ‖graphDeriv Ω i v‖ ^ 2
  have he : ‖G‖ ^ 2 = ∫ ξ in s, ‖angularFourier (complexSmoothCore w) ξ‖ ^ 2 ∂μ := by
    rw [complexL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [(LpToLpRestrictCLM_coeFn ℂ s F).trans
      (angularFourierL2_coeFn_schwartz (complexSmoothCore w)).restrict] with ξ hξ
    change G ξ = angularFourier (complexSmoothCore w) ξ at hξ
    rw [hξ]
  rw [he]
  simpa only [complexSmoothCore_deriv_norm_sq, v, graphDeriv_smoothToGraph] using
    angularFourier_tail_integral_le (complexSmoothCore w) hR

/-- The high frequency error is uniformly bounded on the form unit ball. -/
theorem formFourier_error_le {d : ℕ} (Ω : Set (Ambient d)) {R : ℝ} (hR : 0 < R)
    (u : dirichletGraph Ω) : ‖formFourier Ω u - formFourierLow Ω R u‖ ≤ R⁻¹ * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hR.le) (norm_nonneg _))).mp
  rw [mul_pow, inv_pow]
  refine (formFourier_error_sq_le Ω hR u).trans ?_
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg R))
  have hgraph := graph_inner_sum Ω u u
  simp_rw [real_inner_self_eq_norm_sq] at hgraph
  rw [hgraph]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The Fourier image of the form embedding is compact on every finite-volume set. -/
theorem formFourier_compact {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : IsCompactOperator (formFourier Ω) := by
  let V := dirichletGraph Ω
  let H := Lp ℂ 2 (angularFrequencyMeasure d)
  have hz : Tendsto (fun R : ℝ => formFourierLow Ω R - formFourier Ω) atTop
      (𝓝 (0 : V →L[ℝ] H)) := by
    rw [ContinuousLinearMap.hasBasis_nhds_zero_of_basis (show (𝓝 (0 : H)).HasBasis (fun r : ℝ => 0 < r) (Metric.ball 0) from Metric.nhds_basis_ball) |>.tendsto_right_iff]
    rintro ⟨S, ε⟩ ⟨hS, hε⟩
    obtain ⟨M, hM⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp hS
    have hlim : Tendsto (fun R : ℝ => R⁻¹ * max M 0) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (max M 0)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlim (Iio_mem_nhds hε)] with R hR hr
    intro u hu
    rw [Metric.mem_ball, dist_zero_right, sub_apply, norm_sub_rev]
    exact (formFourier_error_le Ω hR u).trans_lt
      ((mul_le_mul_of_nonneg_left ((hM u hu).trans (le_max_left _ _)) (inv_nonneg.mpr hR.le)).trans_lt hr)
  have ht := hz.add (tendsto_const_nhds (x := formFourier Ω))
  have ht' : Tendsto (formFourierLow Ω) atTop (𝓝 (formFourier Ω)) := by
    rw [zero_add] at ht
    exact ht.congr (fun R => sub_add_cancel (formFourierLow Ω R) (formFourier Ω))
  exact isCompactOperator_of_tendsto ht' (Eventually.of_forall (formFourierLow_compact hs))

/-- Real part on L² is a left inverse of pointwise complexification. -/
theorem realPart_complexifyL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : Lp ℝ 2 μ) :
    Complex.reCLM.compLpL 2 μ (complexifyL2 μ u) = u := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (complexifyL2 μ u), complexifyL2_coeFn μ u]
    with x h₁ h₂
  rw [h₁, h₂]
  rfl

/-- The canonical Dirichlet inclusion is compact, without assuming Ω bounded. -/
theorem domainEmbedding_isCompactOperator {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) : IsCompactOperator (domainEmbedding Ω) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let F := (angularFourierL2 d).toContinuousLinearMap
  have hF := (ContinuousLinearMap.isometry_iff_adjoint_comp_self F).mp (angularFourierL2 d).isometry
  let U := ((restrictL2 Ω).comp (Complex.reCLM.compLpL 2 volume)).comp ((adjoint F).restrictScalars ℝ)
  have he : U.comp (formFourier Ω) = domainEmbedding Ω := by
    ext1 u
    let x := complexifyL2 volume (graphValue Ω u)
    have hh : adjoint F (F x) = x := congrArg (fun T : _ →L[ℂ] _ => T x) hF
    change restrictL2 Ω (Complex.reCLM.compLpL 2 volume (adjoint F (F x))) = _
    rw [hh, show x = complexifyL2 volume (graphValue Ω u) from rfl, realPart_complexifyL2]
    rfl
  have hc : IsCompactOperator (U.comp (formFourier Ω)) := (formFourier_compact hs).clm_comp U
  rwa [he] at hc

/-- The resolvent of the Dirichlet form is compact on all finite-volume open sets. -/
theorem dirichletResolvent_isCompactOperator {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) : IsCompactOperator (dirichletResolvent Ω) :=
  (domainEmbedding_isCompactOperator ho.measurableSet hf).comp_clm (adjoint (domainEmbedding Ω))

end HighDimPolya

end
end
