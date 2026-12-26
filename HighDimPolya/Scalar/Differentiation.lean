/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Scalar.DividedDifference
public import HighDimPolya.Scalar.LayerTrace
import Mathlib.Tactic

/-! # Differentiability under translation -/

/-! ## Differentiation of the scalar coordinate translations

The paths translate both g and xi_j g, with the same coordinate
unit vector. The companion ActualScalarMultiplierDerivative module
consumes these scalar bounds to prove operator-norm derivatives.
Trace-norm / Hilbert--Schmidt differentiation and the CFC derivative
identification are separate tasks, not consequences asserted here.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option backward.isDefEq.respectTransparency false

def scalarCoordinateSquareSlope {d : ℕ} (E t : ℝ) (r : Ambient d)
    (j : Fin d) (x : Ambient d) : ℝ :=
  ((x+r) j)^2*profileSlope (t-(‖x+r‖^2-E))

lemma norm_sq_le_exp_norm_sq {d : ℕ} (x : Ambient d) :
    ‖x‖^2 ≤ Real.exp (‖x‖^2) := by
  linarith only [Real.add_one_le_exp (‖x‖^2)]

lemma coordinate_square_gaussian {d : ℕ} (x : Ambient d) (j : Fin d)
    (a c : ℝ) (ha : 0 ≤ a) (hb : a ≤ Real.exp (4*(c-‖x‖^2))) :
    |(x j)^2*a| ≤ Real.exp (4*c)*Real.exp (-3*‖x‖^2) := by
  have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hs' : (x j)^2 ≤ ‖x‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hj 2
  have hs : (x j)^2 ≤ Real.exp (‖x‖^2) := hs'.trans (norm_sq_le_exp_norm_sq x)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg ha]
  calc
    _ ≤ Real.exp (‖x‖^2)*Real.exp (4*(c-‖x‖^2)) :=
      mul_le_mul hs hb ha (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

lemma scalarCoordinateSquareSlope_gaussian {d : ℕ} (E t : ℝ) (r x : Ambient d)
    (j : Fin d) :
    |scalarCoordinateSquareSlope E t r j x| ≤
      Real.exp (4*(t+E))*Real.exp (-3*‖x+r‖^2) := by
  apply coordinate_square_gaussian (x+r) j _ (t+E) (profileSlope_pos _).le
  convert profileSlope_le_exp (t-(‖x+r‖^2-E)) using 1; congr 1; ring

lemma scalarCoordinateSquareSlope_memLp {d : ℕ} (E t : ℝ) (r : Ambient d)
    (j : Fin d) :
    MemLp (fun x => (scalarCoordinateSquareSlope E t r j x:ℂ)) 2 (angularFrequencyMeasure d) ∧
      MemLp (fun x => (scalarCoordinateSquareSlope E t r j x:ℂ)) ⊤ (angularFrequencyMeasure d) :=
  gaussianBound_memLp_two_top _
    ((((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp
      (continuous_id.add continuous_const)).pow 2).mul
        (continuous_profileSlope.comp (by fun_prop))) r (t+E)
    (fun x => scalarCoordinateSquareSlope_gaussian E t r x j)

def scalarCoordinateSquareSlopeTop {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d) :
    Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (scalarCoordinateSquareSlope_memLp E t r j).2.toLp _

lemma scalarCoordinateSquareSlopeTop_coeFn {d : ℕ} (E t : ℝ) (r : Ambient d)
    (j : Fin d) :
    (scalarCoordinateSquareSlopeTop E t r j : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun x => (scalarCoordinateSquareSlope E t r j x:ℂ) := MemLp.coeFn_toLp _

lemma hasDerivAt_scalar_shift_argument {d : ℕ} (E t : ℝ) (r x : Ambient d)
    (j : Fin d) (u : ℝ) :
    HasDerivAt (fun z : ℝ =>
      t-(‖x+(r+z • EuclideanSpace.single j (1:ℝ))‖^2-E))
      (-2*(x+(r+u • EuclideanSpace.single j (1:ℝ))) j) u := by
  have h := (((hasDerivAt_id u).smul_const (EuclideanSpace.single j (1:ℝ))).const_add r).const_add x
  have hs := (h.norm_sq.sub_const E).const_sub t
  convert hs using 1 <;>
    simp only [id_eq,one_smul,EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul]; ring

lemma hasDerivAt_scalar_shift_coordinate {d : ℕ} (r x : Ambient d) (j : Fin d) (u : ℝ) :
    HasDerivAt (fun z : ℝ => (x+(r+z • EuclideanSpace.single j (1:ℝ))) j) 1 u := by
  convert (hasDerivAt_id u).const_add ((x+r) j) using 1
  funext z
  simp [EuclideanSpace.single]
  ring

lemma hasDerivAt_scalarProfile_translation {d : ℕ} (E t : ℝ) (r x : Ambient d)
    (j : Fin d) (u : ℝ) :
    HasDerivAt (fun z : ℝ => profile
      (t-(‖x+(r+z • EuclideanSpace.single j (1:ℝ))‖^2-E)))
      (-2*scalarCoordinateSlope E t (r+u • EuclideanSpace.single j (1:ℝ)) j x) u := by
  have h := (hasDerivAt_profile _).comp u (hasDerivAt_scalar_shift_argument E t r x j u)
  convert h using 1
  · rfl
  · change -2*((x+(r+u • EuclideanSpace.single j (1:ℝ))) j*
      profileSlope (t-(‖x+(r+u • EuclideanSpace.single j (1:ℝ))‖^2-E)))=_
    ring

lemma hasDerivAt_scalarCoordinateProfile_translation {d : ℕ} (E t : ℝ)
    (r x : Ambient d) (j : Fin d) (u : ℝ) :
    HasDerivAt (fun z : ℝ =>
      scalarCoordinateProfile E t (r+z • EuclideanSpace.single j (1:ℝ)) j x)
      (profile (t-(‖x+(r+u • EuclideanSpace.single j (1:ℝ))‖^2-E))-
        2*scalarCoordinateSquareSlope E t (r+u • EuclideanSpace.single j (1:ℝ)) j x) u := by
  have h := (hasDerivAt_scalar_shift_coordinate r x j u).mul
    (hasDerivAt_scalarProfile_translation E t r x j u)
  convert h using 1
  · rfl
  · dsimp [scalarCoordinateSlope,scalarCoordinateSquareSlope]
    ring

lemma profileSlope_derivative_le_exp (a : ℝ) :
    0 ≤ 4*Real.exp (4*a)/(1+Real.exp (4*a))^2 ∧
      4*Real.exp (4*a)/(1+Real.exp (4*a))^2 ≤ 4*Real.exp (4*a) := by
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < (1+Real.exp (4*a))^2)).mpr
    have hden : 1 ≤ (1+Real.exp (4*a))^2 := by
      nlinarith only [(Real.exp_pos (4*a)).le,sq_nonneg (Real.exp (4*a))]
    exact le_mul_of_one_le_right (by positivity) hden

lemma coordinate_cube_gaussian_bound {d : ℕ} (x : Ambient d) (j : Fin d)
    (a c : ℝ) (ha : 0 ≤ a) (hb : a ≤ Real.exp (4*(c-‖x‖^2))) :
    |(x j)^3*a| ≤ Real.exp (4*c) := by
  have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hnorm : ‖x‖ ≤ Real.exp (‖x‖^2) := by
    nlinarith only [Real.add_one_le_exp (‖x‖^2),sq_nonneg (‖x‖-1/2)]
  have hs' : (x j)^2 ≤ ‖x‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hj 2
  have hsq : (x j)^2 ≤ Real.exp (‖x‖^2) := hs'.trans (norm_sq_le_exp_norm_sq x)
  have hcube : |(x j)^3| ≤ Real.exp (2*‖x‖^2) := by
    rw [pow_succ,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul hsq (hj.trans hnorm) (abs_nonneg _) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  rw [abs_mul,abs_of_nonneg ha]
  calc
    _ ≤ Real.exp (2*‖x‖^2)*Real.exp (4*(c-‖x‖^2)) :=
      mul_le_mul hcube hb ha (Real.exp_pos _).le
    _ = Real.exp (4*c)*Real.exp (-2*‖x‖^2) := by
      rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (4*c) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg ‖x‖])) (Real.exp_pos _).le

def scalarProfileCurvature (a : ℝ) : ℝ :=
  4*Real.exp (4*a)/(1+Real.exp (4*a))^2

lemma scalar_curvature_coordinate_bounds {d : ℕ} (E t : ℝ)
    (r x : Ambient d) (j : Fin d) :
    let a := t-(‖x+r‖^2-E)
    |profileSlope a| ≤ Real.exp (4*(t+E)) ∧
    |((x+r) j)^2*scalarProfileCurvature a| ≤ 4*Real.exp (4*(t+E)) ∧
    |((x+r) j)^3*scalarProfileCurvature a| ≤ 4*Real.exp (4*(t+E)) := by
  dsimp only
  let a := t-(‖x+r‖^2-E)
  let C := Real.exp (4*(t+E))
  have hexp : Real.exp (4*a)=Real.exp (4*((t+E)-‖x+r‖^2)) := by
    dsimp [a]; congr 1; ring
  have hsmall : Real.exp (4*a) ≤ C := by
    dsimp [a,C]
    apply Real.exp_le_exp.mpr
    nlinarith only [sq_nonneg ‖x+r‖]
  have hsq := coordinate_square_gaussian (x+r) j (Real.exp (4*a)) (t+E)
    (Real.exp_pos _).le hexp.le
  have hsq' : |((x+r) j)^2*Real.exp (4*a)| ≤ C := by
    exact hsq.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg ‖x+r‖])) (Real.exp_pos _).le)
  have hcu := coordinate_cube_gaussian_bound (x+r) j (Real.exp (4*a)) (t+E)
    (Real.exp_pos _).le hexp.le
  have hb := profileSlope_derivative_le_exp a
  have hpow (n : ℕ) : |((x+r) j)^n*scalarProfileCurvature a| ≤
      4*|((x+r) j)^n*Real.exp (4*a)| := by
    rw [scalarProfileCurvature,abs_mul,abs_of_nonneg hb.1,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)).trans_eq (by ring)
  refine ⟨?_,(hpow 2).trans (mul_le_mul_of_nonneg_left hsq' (by norm_num)),
    (hpow 3).trans (mul_le_mul_of_nonneg_left hcu (by norm_num))⟩
  rw [abs_of_pos (profileSlope_pos a)]
  exact (profileSlope_le_exp a).trans hsmall

lemma scalarCoordinateSlope_bound {d : ℕ} (E t : ℝ) (r x : Ambient d) (j : Fin d) :
    |scalarCoordinateSlope E t r j x| ≤ Real.exp (4*(t+E)) :=
  (scalarCoordinateSlope_gaussian E t r x j).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg ‖x+r‖])) (Real.exp_pos _).le)

lemma hasDerivAt_scalarCoordinateSlope_translation {d : ℕ} (E t : ℝ)
    (r x : Ambient d) (j : Fin d) (u : ℝ) :
    HasDerivAt (fun z : ℝ =>
      scalarCoordinateSlope E t (r+z • EuclideanSpace.single j (1:ℝ)) j x)
      (let w := x+(r+u • EuclideanSpace.single j (1:ℝ))
       let a := t-(‖w‖^2-E)
       profileSlope a-2*(w j)^2*scalarProfileCurvature a) u := by
  have hb := (hasDerivAt_profileSlope _).comp u (hasDerivAt_scalar_shift_argument E t r x j u)
  have h := (hasDerivAt_scalar_shift_coordinate r x j u).mul hb
  convert h using 1
  · rfl
  · dsimp [scalarProfileCurvature]
    ring

lemma hasDerivAt_scalarCoordinateSquareSlope_translation {d : ℕ} (E t : ℝ)
    (r x : Ambient d) (j : Fin d) (u : ℝ) :
    HasDerivAt (fun z : ℝ =>
      scalarCoordinateSquareSlope E t (r+z • EuclideanSpace.single j (1:ℝ)) j x)
      (let w := x+(r+u • EuclideanSpace.single j (1:ℝ))
       let a := t-(‖w‖^2-E)
       2*w j*profileSlope a-2*(w j)^3*scalarProfileCurvature a) u := by
  have hb := (hasDerivAt_profileSlope _).comp u (hasDerivAt_scalar_shift_argument E t r x j u)
  have h := ((hasDerivAt_scalar_shift_coordinate r x j u).pow 2).mul hb
  convert h using 1
  · rfl
  · dsimp [scalarProfileCurvature]
    ring

lemma scalarProfile_translation_derivative_lipschitz {d : ℕ} (E t : ℝ)
    (r x : Ambient d) (j : Fin d) :
    LipschitzWith ⟨18*Real.exp (4*(t+E)),by positivity⟩
      (fun z : ℝ => -2*scalarCoordinateSlope E t
        (r+z • EuclideanSpace.single j (1:ℝ)) j x) := by
  let f := fun z : ℝ => -2*scalarCoordinateSlope E t
    (r+z • EuclideanSpace.single j (1:ℝ)) j x
  have hd (z : ℝ) := (hasDerivAt_scalarCoordinateSlope_translation E t r x j z).const_mul (-2)
  apply lipschitzWith_of_nnNorm_deriv_le (fun z => (hd z).differentiableAt)
  intro z
  apply NNReal.coe_le_coe.mp
  change ‖deriv f z‖ ≤ 18*Real.exp (4*(t+E))
  rw [(hd z).deriv]
  dsimp only
  let w := x+(r+z • EuclideanSpace.single j (1:ℝ))
  let a := t-(‖w‖^2-E)
  have hb := scalar_curvature_coordinate_bounds E t (r+z • EuclideanSpace.single j (1:ℝ)) x j
  dsimp only at hb
  have hb2 : |(w j)^2| * |scalarProfileCurvature a| ≤ 4*Real.exp (4*(t+E)) := by
    simpa only [abs_mul] using hb.2.1
  change |(-2)*(profileSlope a-2*(w j)^2*scalarProfileCurvature a)| ≤ _
  have he : (-2)*(profileSlope a-2*(w j)^2*scalarProfileCurvature a)=
      -2*profileSlope a+4*((w j)^2*scalarProfileCurvature a) := by ring
  rw [he]
  calc
    _ ≤ |-2*profileSlope a|+|4*((w j)^2*scalarProfileCurvature a)| := abs_add_le _ _
    _ ≤ 2*Real.exp (4*(t+E))+4*(4*Real.exp (4*(t+E))) := by
      norm_num only [abs_mul,abs_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left hb.1 (by norm_num))
        (mul_le_mul_of_nonneg_left hb2 (by norm_num))
    _ = _ := by ring

lemma scalarCoordinateProfile_translation_derivative_lipschitz {d : ℕ} (E t : ℝ)
    (r x : Ambient d) (j : Fin d) :
    LipschitzWith ⟨22*Real.exp (4*(t+E)),by positivity⟩
      (fun z : ℝ => profile (t-(‖x+(r+z • EuclideanSpace.single j (1:ℝ))‖^2-E))-
        2*scalarCoordinateSquareSlope E t (r+z • EuclideanSpace.single j (1:ℝ)) j x) := by
  let f := fun z : ℝ => profile (t-(‖x+(r+z • EuclideanSpace.single j (1:ℝ))‖^2-E))-
    2*scalarCoordinateSquareSlope E t (r+z • EuclideanSpace.single j (1:ℝ)) j x
  have hd (z : ℝ) := (hasDerivAt_scalarProfile_translation E t r x j z).sub
    ((hasDerivAt_scalarCoordinateSquareSlope_translation E t r x j z).const_mul 2)
  apply lipschitzWith_of_nnNorm_deriv_le (fun z => (hd z).differentiableAt)
  intro z
  apply NNReal.coe_le_coe.mp
  change ‖deriv f z‖ ≤ 22*Real.exp (4*(t+E))
  have hdz := hd z
  change HasDerivAt f _ z at hdz
  rw [hdz.deriv]
  dsimp only
  let w := x+(r+z • EuclideanSpace.single j (1:ℝ))
  let a := t-(‖w‖^2-E)
  have hb := scalar_curvature_coordinate_bounds E t (r+z • EuclideanSpace.single j (1:ℝ)) x j
  dsimp only at hb
  have hy := scalarCoordinateSlope_bound E t (r+z • EuclideanSpace.single j (1:ℝ)) x j
  have hy' : |w j| * |profileSlope a| ≤ Real.exp (4*(t+E)) := by
    simpa only [scalarCoordinateSlope,abs_mul] using hy
  have hb3 : |(w j)^3| * |scalarProfileCurvature a| ≤ 4*Real.exp (4*(t+E)) := by
    simpa only [abs_mul] using hb.2.2
  change |(-2)*(w j*profileSlope a)-2*(2*w j*profileSlope a-2*(w j)^3*scalarProfileCurvature a)| ≤ _
  have he : (-2)*(w j*profileSlope a)-2*(2*w j*profileSlope a-2*(w j)^3*scalarProfileCurvature a)=
      -6*(w j*profileSlope a)+4*((w j)^3*scalarProfileCurvature a) := by ring
  rw [he]
  calc
    _ ≤ |-6*(w j*profileSlope a)|+|4*((w j)^3*scalarProfileCurvature a)| := abs_add_le _ _
    _ ≤ 6*Real.exp (4*(t+E))+4*(4*Real.exp (4*(t+E))) := by
      norm_num only [abs_mul,abs_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left hy' (by norm_num))
        (mul_le_mul_of_nonneg_left hb3 (by norm_num))
    _ = _ := by ring

end HighDimPolya

end
end

/-! ## Operator-norm derivatives of scalar translated compressions

Uniform scalar Taylor remainders prove the multiplier derivatives.
The constants here serve fixed-parameter differentiation only; they are
not the dimension-uniform commutator constants in the source.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace NNReal ENNReal Topology
set_option backward.isDefEq.respectTransparency false

def boundedMultiplierRealMap {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Lp ℂ ⊤ μ →L[ℝ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  ({ toFun := boundedMultiplier μ
     map_add' := boundedMultiplier_add μ
     map_smul' := fun c h => boundedMultiplier_real_smul μ h c } :
       Lp ℂ ⊤ μ →ₗ[ℝ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).mkContinuous 1 (fun h => by
         rw [one_mul]
         exact opNorm_le_bound _ (norm_nonneg h) (fun u => Lp.norm_smul_le h u))

lemma boundedMultiplier_hasDerivAt_of_uniform_taylor
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℝ → X → ℝ) (f' : X → ℝ) (Q : ℝ → Lp ℂ ⊤ μ) (D : Lp ℂ ⊤ μ)
    (hQ : ∀ z,(Q z : X → ℂ)=ᵐ[μ] fun x => (f z x:ℂ))
    (hD : (D : X → ℂ)=ᵐ[μ] fun x => (f' x:ℂ)) (u C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ z x,|f z x-f u x-(z-u)*f' x| ≤ C*(z-u)^2) :
    HasDerivAt (fun z => boundedMultiplier μ (Q z)) (boundedMultiplier μ D) u := by
  let T := boundedMultiplierRealMap μ
  have hmap (z : ℝ) :
      boundedMultiplier μ (Q z)-boundedMultiplier μ (Q u)-(z-u) • boundedMultiplier μ D =
        boundedMultiplier μ (Q z-Q u-(z-u) • D) := by
    change T (Q z)-T (Q u)-(z-u) • T D=T (Q z-Q u-(z-u) • D)
    rw [map_sub,map_sub,map_smul]
  have hn (z : ℝ) : ‖boundedMultiplier μ (Q z)-boundedMultiplier μ (Q u)-
      (z-u) • boundedMultiplier μ D‖ ≤ C*(z-u)^2 := by
    rw [hmap]
    apply boundedMultiplier_norm_le μ _ (mul_nonneg hC (sq_nonneg _))
    filter_upwards [Lp.coeFn_sub (Q z-Q u) ((z-u) • D),Lp.coeFn_sub (Q z) (Q u),
      Lp.coeFn_smul (z-u) D,hQ z,hQ u,hD] with x hsub hdiff hsm hz hu hd
    rw [hsub,Pi.sub_apply,hdiff,Pi.sub_apply,hsm,Pi.smul_apply,hz,hu,hd]
    simpa only [Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] using hb z x
  apply HasDerivAt.of_isLittleO
  have hbigo : (fun z => boundedMultiplier μ (Q z)-boundedMultiplier μ (Q u)-
      (z-u) • boundedMultiplier μ D) =O[𝓝 u] (fun z : ℝ => ‖z-u‖^2) := by
    apply Asymptotics.IsBigO.of_bound C
    exact Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs,sq_abs,abs_of_nonneg (sq_nonneg (z-u))] using hn z
  exact hbigo.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub u (by norm_num : 1 < 2))

set_option maxHeartbeats 1000000 in
theorem actualScalarMultiplier_translation_hasDerivAt {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (j : Fin d) (u : ℝ) :
    HasDerivAt (fun z : ℝ => boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop E t R e (r+z • EuclideanSpace.single j (1:ℝ)) 0))
      ((-2:ℝ) • boundedMultiplier (angularFrequencyMeasure d)
        (scalarCoordinateSlopeTop E t (r+u • EuclideanSpace.single j (1:ℝ)) j)) u := by
  let μ := angularFrequencyMeasure d
  let r₀ := r+u • EuclideanSpace.single j (1:ℝ)
  let D : Lp ℂ ⊤ μ := (-2:ℝ) • scalarCoordinateSlopeTop E t r₀ j
  have hD : (D : Ambient d → ℂ)=ᵐ[μ] fun x => (-2*scalarCoordinateSlope E t r₀ j x:ℝ) := by
    filter_upwards [Lp.coeFn_smul (-2:ℝ) (scalarCoordinateSlopeTop E t r₀ j),
      scalarCoordinateSlopeTop_coeFn E t r₀ j] with x hx hy
    rw [hx,Pi.smul_apply,hy]
    simp only [Complex.real_smul,Complex.ofReal_mul]
  have hQ (z : ℝ) : (liftedInterpolationSymbolTop E t R e
      (r+z • EuclideanSpace.single j (1:ℝ)) 0 : Ambient d → ℂ)=ᵐ[μ] fun x =>
        (profile (t-(‖x+(r+z • EuclideanSpace.single j (1:ℝ))‖^2-E)):ℂ) := by
    filter_upwards [liftedInterpolationSymbolTop_coeFn E t R e
      (r+z • EuclideanSpace.single j (1:ℝ)) 0] with x hx
    simpa only [liftedInterpolationSymbol_zero] using hx
  have hb (z : ℝ) (x : Ambient d) := scalar_taylor_error_half
    (fun v => hasDerivAt_scalarProfile_translation E t r x j v)
    (scalarProfile_translation_derivative_lipschitz E t r x j) z u
  have ht := boundedMultiplier_hasDerivAt_of_uniform_taylor μ _ _
    (fun z => liftedInterpolationSymbolTop E t R e (r+z • EuclideanSpace.single j (1:ℝ)) 0)
    D hQ hD u (18*Real.exp (4*(t+E))/2) (by positivity) hb
  change HasDerivAt _ (boundedMultiplier μ ((-2:ℝ) • _)) u at ht
  rw [boundedMultiplier_real_smul] at ht
  exact ht

set_option maxHeartbeats 1000000 in
theorem actualScalarCoordinateMultiplier_translation_hasDerivAt {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (r : Ambient d) (j : Fin d) (u : ℝ) :
    HasDerivAt (fun z : ℝ => boundedMultiplier (angularFrequencyMeasure d)
      (scalarCoordinateProfileTop E t (r+z • EuclideanSpace.single j (1:ℝ)) j))
      (boundedMultiplier (angularFrequencyMeasure d)
        (liftedInterpolationSymbolTop E t R e (r+u • EuclideanSpace.single j (1:ℝ)) 0)-
        (2:ℝ) • boundedMultiplier (angularFrequencyMeasure d)
          (scalarCoordinateSquareSlopeTop E t (r+u • EuclideanSpace.single j (1:ℝ)) j)) u := by
  let μ := angularFrequencyMeasure d
  let r₀ := r+u • EuclideanSpace.single j (1:ℝ)
  let Q₀ := liftedInterpolationSymbolTop E t R e r₀ 0
  let S := scalarCoordinateSquareSlopeTop E t r₀ j
  let D : Lp ℂ ⊤ μ := Q₀-(2:ℝ) • S
  have hD : (D : Ambient d → ℂ)=ᵐ[μ] fun x =>
      ((profile (t-(‖x+r₀‖^2-E))-2*scalarCoordinateSquareSlope E t r₀ j x:ℝ):ℂ) := by
    filter_upwards [Lp.coeFn_sub Q₀ ((2:ℝ) • S),Lp.coeFn_smul (2:ℝ) S,
      liftedInterpolationSymbolTop_coeFn E t R e r₀ 0,
      scalarCoordinateSquareSlopeTop_coeFn E t r₀ j] with x hx hy hz hw
    rw [hx,Pi.sub_apply,hy,Pi.smul_apply,hz,hw,liftedInterpolationSymbol_zero]
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub]
  have hQ (z : ℝ) := scalarCoordinateProfileTop_coeFn E t
    (r+z • EuclideanSpace.single j (1:ℝ)) j
  have hb (z : ℝ) (x : Ambient d) := scalar_taylor_error_half
    (fun v => hasDerivAt_scalarCoordinateProfile_translation E t r x j v)
    (scalarCoordinateProfile_translation_derivative_lipschitz E t r x j) z u
  have ht := boundedMultiplier_hasDerivAt_of_uniform_taylor μ _ _
    (fun z => scalarCoordinateProfileTop E t (r+z • EuclideanSpace.single j (1:ℝ)) j)
    D hQ hD u (22*Real.exp (4*(t+E))/2) (by positivity) hb
  have he : boundedMultiplier μ D=boundedMultiplier μ Q₀-(2:ℝ) • boundedMultiplier μ S := by
    change boundedMultiplierRealMap μ (Q₀-(2:ℝ) • S)=
      boundedMultiplierRealMap μ Q₀-(2:ℝ) • boundedMultiplierRealMap μ S
    rw [map_sub,map_smul]
  rw [he] at ht
  exact ht

theorem actualScalarCompression_translation_hasDerivAt {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (E t R : ℝ) (e : Fin K → Fin d)
    (r : Ambient d) (j : Fin d) (u : ℝ) :
    let P := domainFourierProjection hs
    HasDerivAt (fun z : ℝ => P*boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop E t R e (r+z • EuclideanSpace.single j (1:ℝ)) 0)*P)
      ((-2:ℝ) • (P*boundedMultiplier (angularFrequencyMeasure d)
        (scalarCoordinateSlopeTop E t (r+u • EuclideanSpace.single j (1:ℝ)) j)*P)) u := by
  dsimp only
  let P := domainFourierProjection hs
  let Y := boundedMultiplier (angularFrequencyMeasure d)
    (scalarCoordinateSlopeTop E t (r+u • EuclideanSpace.single j (1:ℝ)) j)
  have ht := ((actualScalarMultiplier_translation_hasDerivAt E t R e r j u).const_mul
    (domainFourierProjection hs)).mul_const (domainFourierProjection hs)
  change HasDerivAt _ ((P.comp ((-2:ℝ) • Y)).comp P) u at ht
  rw [comp_smul,smul_comp] at ht
  exact ht

theorem actualScalarCoordinateCompression_translation_hasDerivAt {d K : ℕ}
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (E t R : ℝ) (e : Fin K → Fin d)
    (r : Ambient d) (j : Fin d) (u : ℝ) :
    let P := domainFourierProjection hs
    HasDerivAt (fun z : ℝ => P*boundedMultiplier (angularFrequencyMeasure d)
      (scalarCoordinateProfileTop E t (r+z • EuclideanSpace.single j (1:ℝ)) j)*P)
      (P*boundedMultiplier (angularFrequencyMeasure d)
        (liftedInterpolationSymbolTop E t R e (r+u • EuclideanSpace.single j (1:ℝ)) 0)*P-
        (2:ℝ) • (P*boundedMultiplier (angularFrequencyMeasure d)
          (scalarCoordinateSquareSlopeTop E t (r+u • EuclideanSpace.single j (1:ℝ)) j)*P)) u := by
  dsimp only
  let P := domainFourierProjection hs
  let G := boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop E t R e (r+u • EuclideanSpace.single j (1:ℝ)) 0)
  let S := boundedMultiplier (angularFrequencyMeasure d)
    (scalarCoordinateSquareSlopeTop E t (r+u • EuclideanSpace.single j (1:ℝ)) j)
  have ht := ((actualScalarCoordinateMultiplier_translation_hasDerivAt E t R e r j u).const_mul
    (domainFourierProjection hs)).mul_const (domainFourierProjection hs)
  change HasDerivAt _ ((P.comp (G-(2:ℝ) • S)).comp P) u at ht
  rw [comp_sub,sub_comp,comp_smul,smul_comp] at ht
  exact ht

end HighDimPolya

end
end

/-! ## Simultaneous translation of the scalar product trace

Frequency translation is a unitary on the entire angular Fourier L²
space. It preserves the domain Fourier projection. The product
trace below is absolutely convergent in every Hilbert basis, and is
invariant in a fixed basis, not merely in the transported basis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

lemma frequencyTranslation_add {d : ℕ} (r s : Ambient d)
    (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    frequencyTranslation d r (frequencyTranslation d s v)=frequencyTranslation d (r+s) v := by
  apply Lp.ext
  filter_upwards [frequencyTranslation_coeFn r (frequencyTranslation d s v),
    frequencyTranslation_coeFn (r+s) v,
    (measurePreserving_add_right (angularFrequencyMeasure d) r).quasiMeasurePreserving.ae
      (frequencyTranslation_coeFn s v)] with x hr hrs hs
  rw [hr,hs,hrs,add_assoc]

lemma frequencyTranslation_zero {d : ℕ} (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    frequencyTranslation d 0 v=v := by
  apply Lp.ext
  filter_upwards [frequencyTranslation_coeFn 0 v] with x hx
  simpa only [add_zero] using hx

/-- The inverse uses the negative frequency translation on the whole space. -/
def frequencyTranslationEquiv (d : ℕ) (r : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) ≃ₗᵢ[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  LinearIsometryEquiv.ofLinearIsometry (frequencyTranslation d r)
    (frequencyTranslation d (-r)).toLinearMap
    (by
      apply LinearMap.ext
      intro v
      change frequencyTranslation d r (frequencyTranslation d (-r) v)=v
      rw [frequencyTranslation_add,add_neg_cancel,frequencyTranslation_zero])
    (by
      apply LinearMap.ext
      intro v
      change frequencyTranslation d (-r) (frequencyTranslation d r v)=v
      rw [frequencyTranslation_add,neg_add_cancel,frequencyTranslation_zero])

@[simp] lemma frequencyTranslationEquiv_apply {d : ℕ} (r : Ambient d)
    (v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    frequencyTranslationEquiv d r v=frequencyTranslation d r v := rfl

lemma domainFourier_adjoint_translation {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    (u : Lp ℂ 2 (angularFrequencyMeasure d)) :
    adjoint (domainFourierIsometry hs).toContinuousLinearMap (frequencyTranslation d r u)=
      domainModulation Ω r (adjoint (domainFourierIsometry hs).toContinuousLinearMap u) := by
  apply ext_inner_right ℂ
  intro v
  obtain ⟨v,rfl⟩ := (domainModulationEquiv Ω r).surjective v
  change ⟪adjoint (domainFourierIsometry hs).toContinuousLinearMap
      (frequencyTranslation d r u),domainModulationEquiv Ω r v⟫_ℂ =
    ⟪domainModulationEquiv Ω r
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap u),
      domainModulationEquiv Ω r v⟫_ℂ
  rw [adjoint_inner_left]
  change ⟪frequencyTranslation d r u,domainFourierIsometry hs (domainModulation Ω r v)⟫_ℂ =
    ⟪domainModulationEquiv Ω r
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap u),
      domainModulationEquiv Ω r v⟫_ℂ
  rw [domainModulation_fourier,(frequencyTranslation d r).inner_map_map,
    (domainModulationEquiv Ω r).inner_map_map,adjoint_inner_left]
  rfl

lemma domainFourierProjection_translation {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    (u : Lp ℂ 2 (angularFrequencyMeasure d)) :
    domainFourierProjection hs (frequencyTranslation d r u)=
      frequencyTranslation d r (domainFourierProjection hs u) := by
  change domainFourierIsometry hs
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap (frequencyTranslation d r u)) =
    frequencyTranslation d r
      (domainFourierIsometry hs (adjoint (domainFourierIsometry hs).toContinuousLinearMap u))
  rw [domainFourier_adjoint_translation,domainModulation_fourier]

lemma domainFourierProjection_eq_translation_conjugate {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d) :
    domainFourierProjection hs=
      (frequencyTranslationEquiv d r).conjStarAlgEquiv (domainFourierProjection hs) := by
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨u,rfl⟩ := (frequencyTranslationEquiv d r).surjective u
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,frequencyTranslationEquiv_apply]
  exact domainFourierProjection_translation hs r u

lemma translatedMultiplier_eq_frequency_conjugate {d : ℕ} (r : Ambient d)
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    boundedMultiplier (angularFrequencyMeasure d) (translatedSymbolTop r h)=
      (frequencyTranslationEquiv d r).conjStarAlgEquiv
        (boundedMultiplier (angularFrequencyMeasure d) h) := by
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨u,rfl⟩ := (frequencyTranslationEquiv d r).surjective u
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,frequencyTranslationEquiv_apply]
  exact frequencyTranslation_boundedMultiplier r h u

lemma translatedFrequencyCompression_eq_conjugate {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (r : Ambient d)
    (h : Lp ℂ ⊤ (angularFrequencyMeasure d)) :
    domainFourierProjection hs*boundedMultiplier (angularFrequencyMeasure d) (translatedSymbolTop r h)*
      domainFourierProjection hs=
    (frequencyTranslationEquiv d r).conjStarAlgEquiv
      (domainFourierProjection hs*boundedMultiplier (angularFrequencyMeasure d) h*
        domainFourierProjection hs) := by
  rw [map_mul,map_mul,← domainFourierProjection_eq_translation_conjugate hs r,
    ← translatedMultiplier_eq_frequency_conjugate]

lemma scalarProfileTop_eq_translation {d K : ℕ} (E t R : ℝ) (e : Fin K → Fin d)
    (r : Ambient d) :
    liftedInterpolationSymbolTop E t R e r 0=
      translatedSymbolTop r (liftedInterpolationSymbolTop E t R e 0 0) := by
  apply Lp.ext
  filter_upwards [liftedInterpolationSymbolTop_coeFn E t R e r 0,
    translatedSymbolTop_coeFn r (liftedInterpolationSymbolTop E t R e 0 0),
    (measurePreserving_add_right (angularFrequencyMeasure d) r).quasiMeasurePreserving.ae
      (liftedInterpolationSymbolTop_coeFn E t R e 0 0)] with x hr ht h0
  rw [hr,ht,h0,liftedInterpolationSymbol_zero,liftedInterpolationSymbol_zero,add_zero]

lemma scalarCoordinateProfileTop_eq_translation {d : ℕ} (E t : ℝ)
    (r : Ambient d) (j : Fin d) :
    scalarCoordinateProfileTop E t r j=translatedSymbolTop r (scalarCoordinateProfileTop E t 0 j) := by
  apply Lp.ext
  filter_upwards [scalarCoordinateProfileTop_coeFn E t r j,
    translatedSymbolTop_coeFn r (scalarCoordinateProfileTop E t 0 j),
    (measurePreserving_add_right (angularFrequencyMeasure d) r).quasiMeasurePreserving.ae
      (scalarCoordinateProfileTop_coeFn E t 0 j)] with x hr ht h0
  rw [hr,ht,h0]
  simp only [scalarCoordinateProfile,add_zero]

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def unitaryHilbertBasis (U : H ≃ₗᵢ[ℂ] H) (b : HilbertBasis ι ℂ H) :
    HilbertBasis ι ℂ H :=
  HilbertBasis.ofRepr (U.symm.trans b.repr)

omit [CompleteSpace H] in
lemma unitaryHilbertBasis_apply (U : H ≃ₗᵢ[ℂ] H) (b : HilbertBasis ι ℂ H) (i : ι) :
    unitaryHilbertBasis U b i=U (b i) := by
  classical
  change U (b.repr.symm (lp.single 2 i (1:ℂ)))=_
  rw [b.repr_symm_single]

lemma hilbertSchmidtEnergy_unitary_conjugate (U : H ≃ₗᵢ[ℂ] H)
    (A : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) :
    hilbertSchmidtEnergy (U.conjStarAlgEquiv A) b=hilbertSchmidtEnergy A b := by
  rw [hilbertSchmidtEnergy_basis_independent _ b (unitaryHilbertBasis U b)]
  simp only [hilbertSchmidtEnergy,unitaryHilbertBasis_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,U.norm_map]

/-- This is a fixed-basis equality of absolutely convergent complex series. -/
theorem hilbertSchmidt_pair_trace_unitary_conjugate (U : H ≃ₗᵢ[ℂ] H)
    (A B : H →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    (hA : hilbertSchmidtEnergy A b < ⊤) (hB : hilbertSchmidtEnergy B b < ⊤) :
    Summable (fun i => ‖⟪b i,(U.conjStarAlgEquiv (A*B)) (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,(U.conjStarAlgEquiv (A*B)) (b i)⟫_ℂ)=
      ∑' i,⟪b i,(A*B) (b i)⟫_ℂ := by
  have hUA : hilbertSchmidtEnergy (U.conjStarAlgEquiv A) b < ⊤ := by
    rwa [hilbertSchmidtEnergy_unitary_conjugate]
  have hUB : hilbertSchmidtEnergy (U.conjStarAlgEquiv B) b < ⊤ := by
    rwa [hilbertSchmidtEnergy_unitary_conjugate]
  refine ⟨?_,?_⟩
  · rw [map_mul]
    exact (hilbertSchmidt_pair_absolute_trace_sq_le _ _ b hUA hUB).1
  · let c := unitaryHilbertBasis U b
    have hAadj : hilbertSchmidtEnergy (adjoint (U.conjStarAlgEquiv A)) b < ⊤ := by
      rwa [hilbertSchmidtEnergy_adjoint _ b b]
    have he := hsProductTrace_basis_independent
      (adjoint (U.conjStarAlgEquiv A)) (U.conjStarAlgEquiv B) b c hAadj hUB
    simp only [hsProductTrace,← hilbertSchmidt_pair_diagonal] at he
    change (∑' i,⟪b i,(U.conjStarAlgEquiv A*U.conjStarAlgEquiv B) (b i)⟫_ℂ)=
      ∑' i,⟪c i,(U.conjStarAlgEquiv A*U.conjStarAlgEquiv B) (c i)⟫_ℂ at he
    rw [← map_mul] at he
    refine he.trans ?_
    apply tsum_congr
    intro i
    change ⟪unitaryHilbertBasis U b i,
      U.conjStarAlgEquiv (A*B) (unitaryHilbertBasis U b i)⟫_ℂ=_
    rw [unitaryHilbertBasis_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply,U.inner_map_map]

local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

lemma cfc_unitary_conjugate (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) {f : ℝ → ℝ} (hf : Continuous f) :
    cfc (p := IsSelfAdjoint) f (U.conjStarAlgEquiv A)=
      U.conjStarAlgEquiv (cfc (p := IsSelfAdjoint) f A) := by
  exact (StarAlgHom.map_cfc (R := ℝ) (p := IsSelfAdjoint) (q := IsSelfAdjoint)
    U.conjStarAlgEquiv.toStarAlgHom f A hf.continuousOn (by fun_prop) hA
    (hA.map U.conjStarAlgEquiv.toStarAlgHom)).symm

set_option maxHeartbeats 1000000 in
/-- The simultaneous scalar translation in the manuscript. The
cutoff is the scalar test's vanishing near zero, not a spectral-gap
assumption on the operator or the Dirichlet Laplacian. -/
theorem actualScalar_product_trace_translation {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) (j : Fin d)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) {s : ℝ} (hs0 : 0 < s)
    (hzero : ∀ x,|x| < s → φ x=0) :
    let P := domainFourierProjection hs
    let M (v : Ambient d) := P*boundedMultiplier (angularFrequencyMeasure d)
      (liftedInterpolationSymbolTop E t R e v 0)*P
    let X (v : Ambient d) := P*boundedMultiplier (angularFrequencyMeasure d)
      (scalarCoordinateProfileTop E t v j)*P
    Summable (fun i => ‖⟪b i,(cfc (p := IsSelfAdjoint) φ (M r)*X r) (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,(cfc (p := IsSelfAdjoint) φ (M r)*X r) (b i)⟫_ℂ)=
      ∑' i,⟪b i,(cfc (p := IsSelfAdjoint) φ (M 0)*X 0) (b i)⟫_ℂ := by
  dsimp only
  let P := domainFourierProjection hs
  let M (v : Ambient d) := P*boundedMultiplier (angularFrequencyMeasure d)
    (liftedInterpolationSymbolTop E t R e v 0)*P
  let X (v : Ambient d) := P*boundedMultiplier (angularFrequencyMeasure d)
    (scalarCoordinateProfileTop E t v j)*P
  let U := frequencyTranslationEquiv d r
  have hM : IsSelfAdjoint (M 0) :=
    (liftedInterpolationMultiplier_isSelfAdjoint E t R e 0 0).conjugate_self
      (domainFourierProjection_isSelfAdjoint hs)
  have hcM : IsCompactOperator (M 0) :=
    isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b
      (actualScalar_compression_HS hs E t R e 0 b)
  have hF := compact_cutoff_cfc_energy_lt_top (M 0) hcM hM hφ hs0 hzero b
  have hX := (scalarCoordinate_compressions_HS hs E t 0 j b).1
  have hMr : M r=U.conjStarAlgEquiv (M 0) := by
    change P*boundedMultiplier _ _*P=_
    rw [scalarProfileTop_eq_translation]
    exact translatedFrequencyCompression_eq_conjugate hs r _
  have hXr : X r=U.conjStarAlgEquiv (X 0) := by
    change P*boundedMultiplier _ _*P=_
    rw [scalarCoordinateProfileTop_eq_translation]
    exact translatedFrequencyCompression_eq_conjugate hs r _
  change Summable (fun i => ‖⟪b i,(cfc (p := IsSelfAdjoint) φ (M r)*X r) (b i)⟫_ℂ‖) ∧
    (∑' i,⟪b i,(cfc (p := IsSelfAdjoint) φ (M r)*X r) (b i)⟫_ℂ)=_
  rw [hMr,hXr,cfc_unitary_conjugate U (M 0) hM hφ,← map_mul]
  exact hilbertSchmidt_pair_trace_unitary_conjugate U _ _ b hF hX

end HighDimPolya

end
end

/-! ## Integrable local Taylor bounds for the same scalar translations

The Gaussian constants are for fixed-parameter differentiation. They
make no assertion about the manuscript's dimension-uniform error.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Metric
open scoped NNReal InnerProductSpace Topology
set_option backward.isDefEq.respectTransparency false

lemma coordinate_abs_le_exp_norm_sq {d : ℕ} (x : Ambient d) (j : Fin d) :
    |x j| ≤ Real.exp (‖x‖^2) := by
  have hx : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hn : ‖x‖ ≤ Real.exp (‖x‖^2) := by
    nlinarith only [Real.add_one_le_exp (‖x‖^2),sq_nonneg (‖x‖-1/2)]
  exact hx.trans hn

lemma coordinate_power_gaussian {d : ℕ} (x : Ambient d) (j : Fin d)
    (n : ℕ) (hn : n ≤ 3) (a c : ℝ) (ha : 0 ≤ a)
    (hb : a ≤ Real.exp (4*(c-‖x‖^2))) :
    |(x j)^n*a| ≤ Real.exp (4*c)*Real.exp (-‖x‖^2) := by
  have hp : |(x j)^n| ≤ Real.exp ((n:ℝ)*‖x‖^2) := by
    rw [abs_pow,Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (coordinate_abs_le_exp_norm_sq x j) n
  rw [abs_mul,abs_of_nonneg ha]
  calc
    _ ≤ Real.exp ((n:ℝ)*‖x‖^2)*Real.exp (4*(c-‖x‖^2)) :=
      mul_le_mul hp hb ha (Real.exp_pos _).le
    _ = Real.exp (4*c)*Real.exp (((n:ℝ)-4)*‖x‖^2) := by
      rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have hn' : (n:ℝ) ≤ 3 := by exact_mod_cast hn
      nlinarith only [sq_nonneg ‖x‖,mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg ‖x‖)]

lemma scalar_profile_slope_curvature_gaussian {d : ℕ} (E t : ℝ)
    (r x : Ambient d) (j : Fin d) (n : ℕ) (hn : n ≤ 3) :
    let w := x+r
    let a := t-(‖w‖^2-E)
    |(w j)^n*profile a| ≤ Real.exp (4*(t+E))*Real.exp (-‖w‖^2) ∧
    |(w j)^n*profileSlope a| ≤ Real.exp (4*(t+E))*Real.exp (-‖w‖^2) ∧
    |(w j)^n*scalarProfileCurvature a| ≤ 4*(Real.exp (4*(t+E))*Real.exp (-‖w‖^2)) := by
  dsimp only
  let a := t-(‖x+r‖^2-E)
  have he : Real.exp (4*a)=Real.exp (4*((t+E)-‖x+r‖^2)) := by
    dsimp [a]; congr 1; ring
  have hp := coordinate_power_gaussian (x+r) j n hn (profile a) (t+E)
    (profile_pos _).le ((profile_le_exp a).trans_eq he)
  have hb := coordinate_power_gaussian (x+r) j n hn (profileSlope a) (t+E)
    (profileSlope_pos _).le ((profileSlope_le_exp a).trans_eq he)
  have hc := coordinate_power_gaussian (x+r) j n hn (Real.exp (4*a)) (t+E)
    (Real.exp_pos _).le he.le
  refine ⟨hp,hb,?_⟩
  have hcurv := profileSlope_derivative_le_exp a
  change 0 ≤ scalarProfileCurvature a ∧ scalarProfileCurvature a ≤ 4*Real.exp (4*a) at hcurv
  rw [abs_mul,abs_of_nonneg hcurv.1]
  calc
    _ ≤ |((x+r) j)^n| * (4*Real.exp (4*a)) :=
      mul_le_mul_of_nonneg_left hcurv.2 (abs_nonneg _)
    _ = 4*|((x+r) j)^n*Real.exp (4*a)| := by
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by norm_num)

lemma scalarProfile_secondDerivative_gaussian {d : ℕ} (E t : ℝ)
    (r x : Ambient d) (j : Fin d) :
    let w := x+r
    let a := t-(‖w‖^2-E)
    |(-2)*(profileSlope a-2*(w j)^2*scalarProfileCurvature a)| ≤
      18*Real.exp (4*(t+E))*Real.exp (-‖w‖^2) := by
  dsimp only
  let w := x+r
  let a := t-(‖w‖^2-E)
  let G := Real.exp (4*(t+E))*Real.exp (-‖w‖^2)
  have h0 := (scalar_profile_slope_curvature_gaussian E t r x j 0 (by norm_num)).2.1
  have h2 := (scalar_profile_slope_curvature_gaussian E t r x j 2 (by norm_num)).2.2
  simp only [pow_zero,one_mul] at h0
  simp only [abs_mul] at h2
  change |(-2)*(profileSlope a-2*(w j)^2*scalarProfileCurvature a)| ≤ _
  have he : (-2)*(profileSlope a-2*(w j)^2*scalarProfileCurvature a)=
      -2*profileSlope a+4*((w j)^2*scalarProfileCurvature a) := by ring
  rw [he]
  calc
    _ ≤ |-2*profileSlope a|+|4*((w j)^2*scalarProfileCurvature a)| := abs_add_le _ _
    _ ≤ 2*G+4*(4*G) := by
      norm_num only [abs_mul,abs_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left h0 (by norm_num))
        (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = _ := by dsimp [G]; ring

lemma scalarCoordinateProfile_secondDerivative_gaussian {d : ℕ} (E t : ℝ)
    (r x : Ambient d) (j : Fin d) :
    let w := x+r
    let a := t-(‖w‖^2-E)
    |(-2)*(w j*profileSlope a)-2*(2*w j*profileSlope a-
      2*(w j)^3*scalarProfileCurvature a)| ≤
      22*Real.exp (4*(t+E))*Real.exp (-‖w‖^2) := by
  dsimp only
  let w := x+r
  let a := t-(‖w‖^2-E)
  let G := Real.exp (4*(t+E))*Real.exp (-‖w‖^2)
  have h1 := (scalar_profile_slope_curvature_gaussian E t r x j 1 (by norm_num)).2.1
  have h3 := (scalar_profile_slope_curvature_gaussian E t r x j 3 (by norm_num)).2.2
  simp only [pow_one] at h1
  simp only [abs_mul] at h1 h3
  have he : (-2)*(w j*profileSlope a)-2*(2*w j*profileSlope a-
      2*(w j)^3*scalarProfileCurvature a)=
      -6*(w j*profileSlope a)+4*((w j)^3*scalarProfileCurvature a) := by ring
  rw [he]
  calc
    _ ≤ |-6*(w j*profileSlope a)|+|4*((w j)^3*scalarProfileCurvature a)| := abs_add_le _ _
    _ ≤ 6*G+4*(4*G) := by
      norm_num only [abs_mul,abs_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
        (mul_le_mul_of_nonneg_left h3 (by norm_num))
    _ = _ := by dsimp [G]; ring

lemma gaussian_coordinate_translation_local {d : ℕ} (x r : Ambient d)
    (j : Fin d) (u z : ℝ) (hz : |z-u| ≤ 1) :
    Real.exp (-‖x+(r+z • EuclideanSpace.single j (1:ℝ))‖^2) ≤
      Real.exp 1*Real.exp (-‖x+(r+u • EuclideanSpace.single j (1:ℝ))‖^2/2) := by
  let w := x+(r+z • EuclideanSpace.single j (1:ℝ))
  let v := x+(r+u • EuclideanSpace.single j (1:ℝ))
  have hn : ‖v‖ ≤ ‖w‖+1 := by
    have he : v=w+(u-z) • EuclideanSpace.single j (1:ℝ) := by dsimp [v,w]; module
    rw [he]
    have hb : ‖(u-z) • EuclideanSpace.single j (1:ℝ)‖ ≤ 1 := by
      rw [norm_smul,EuclideanSpace.orthonormal_single.norm_eq_one j,mul_one,
        Real.norm_eq_abs,abs_sub_comm]
      exact hz
    exact (norm_add_le _ _).trans (by linarith only [hb])
  have hsq : ‖v‖^2/2-1 ≤ ‖w‖^2 := by
    nlinarith only [hn,norm_nonneg v,norm_nonneg w,sq_nonneg (‖w‖-1)]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -‖w‖^2 ≤ 1+(-‖v‖^2/2)
  linarith only [hsq]

/-- A local quadratic remainder suffices for L² differentiation; the
constant remains an integrable function of frequency. -/
lemma scalar_taylor_error_local {f f' : ℝ → ℝ} {C : ℝ≥0}
    (hd : ∀ z,HasDerivAt f (f' z) z) (u z : ℝ)
    (hl : LipschitzOnWith C f' (closedBall u 1)) (hz : |z-u| ≤ 1) :
    |f z-f u-(z-u)*f' u| ≤ (C:ℝ)*(z-u)^2 := by
  let R := fun v : ℝ => f v-f u-(v-u)*f' u
  have hR (v : ℝ) : HasDerivAt R (f' v-f' u) v := by
    have ht := ((hd v).sub_const (f u)).sub (((hasDerivAt_id v).sub_const u).mul_const (f' u))
    change HasDerivAt R (f' v-1*f' u) v at ht
    rw [one_mul] at ht
    exact ht
  have hu : u ∈ closedBall u 1 := by simp
  have hb (v : ℝ) (hv : v ∈ uIcc u z) : ‖deriv R v‖ ≤ (C:ℝ)*|z-u| := by
    rw [(hR v).deriv]
    have hdist : |v-u| ≤ |z-u| := abs_sub_left_of_mem_uIcc hv
    have hv' : v ∈ closedBall u 1 := by
      rw [mem_closedBall,Real.dist_eq]
      exact hdist.trans hz
    have ht := hl.dist_le_mul v hv' u hu
    simpa only [dist_eq_norm,Real.norm_eq_abs] using
      ht.trans (mul_le_mul_of_nonneg_left hdist C.coe_nonneg)
  have ht := (convex_uIcc u z).norm_image_sub_le_of_norm_deriv_le
    (fun v _ => (hR v).differentiableAt) hb left_mem_uIcc right_mem_uIcc
  simpa only [R,sub_self,zero_mul,sub_zero,Real.norm_eq_abs,mul_assoc,← pow_two,sq_abs]
    using ht

def scalarTranslationGaussianMajorant {d : ℕ} (E t : ℝ) (r : Ambient d)
    (j : Fin d) (u : ℝ) (x : Ambient d) : ℝ :=
  22*Real.exp (4*(t+E))*Real.exp 1*
    Real.exp (-‖x+(r+u • EuclideanSpace.single j (1:ℝ))‖^2/2)

lemma scalarTranslationGaussianMajorant_memLp {d : ℕ} (E t : ℝ) (r : Ambient d)
    (j : Fin d) (u : ℝ) :
    MemLp (fun x => (scalarTranslationGaussianMajorant E t r j u x:ℂ))
      2 (angularFrequencyMeasure d) := by
  have hi := ((integrable_angular_gaussian (d := d) (by norm_num : (0:ℝ) < 1)).comp_add_right
    (r+u • EuclideanSpace.single j (1:ℝ))).const_mul
      ((22*Real.exp (4*(t+E))*Real.exp 1)^2)
  apply (memLp_two_iff_integrable_sq_norm (by
    exact (Complex.continuous_ofReal.comp (by
      unfold scalarTranslationGaussianMajorant
      fun_prop)).aestronglyMeasurable)).mpr
  convert hi using 1
  funext x
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  dsimp [scalarTranslationGaussianMajorant]
  rw [mul_pow,pow_two (Real.exp _),← Real.exp_add]
  congr 1; ring_nf

lemma scalar_translation_gaussian_taylor {d : ℕ} (E t : ℝ)
    (r x : Ambient d) (j : Fin d) (u z : ℝ)
    {f f' f'' : ℝ → ℝ}
    (hd : ∀ v,HasDerivAt f (f' v) v) (hdd : ∀ v,HasDerivAt f' (f'' v) v)
    (hb : ∀ v,|f'' v| ≤ 22*Real.exp (4*(t+E))*
      Real.exp (-‖x+(r+v • EuclideanSpace.single j (1:ℝ))‖^2))
    (hz : |z-u| ≤ 1) :
    |f z-f u-(z-u)*f' u| ≤ scalarTranslationGaussianMajorant E t r j u x*(z-u)^2 := by
  let C : ℝ≥0 := ⟨scalarTranslationGaussianMajorant E t r j u x,by
    unfold scalarTranslationGaussianMajorant; positivity⟩
  apply scalar_taylor_error_local hd u z (C := C) ?_ hz
  apply (convex_closedBall u 1).lipschitzOnWith_of_nnNorm_deriv_le
    (fun v _ => (hdd v).differentiableAt)
  intro v hv
  apply NNReal.coe_le_coe.mp
  change ‖deriv f' v‖ ≤ scalarTranslationGaussianMajorant E t r j u x
  rw [(hdd v).deriv,Real.norm_eq_abs]
  have hv' : |v-u| ≤ 1 := by simpa only [mem_closedBall,Real.dist_eq] using hv
  calc
    _ ≤ _ := hb v
    _ ≤ (22*Real.exp (4*(t+E)))*
        (Real.exp 1*Real.exp (-‖x+(r+u • EuclideanSpace.single j (1:ℝ))‖^2/2)) :=
      mul_le_mul_of_nonneg_left (gaussian_coordinate_translation_local x r j u v hv') (by positivity)
    _ = _ := by unfold scalarTranslationGaussianMajorant; ring

theorem scalarProfile_translation_local_taylor {d : ℕ} (E t : ℝ)
    (r x : Ambient d) (j : Fin d) (u z : ℝ) (hz : |z-u| ≤ 1) :
    |profile (t-(‖x+(r+z • EuclideanSpace.single j (1:ℝ))‖^2-E))-
      profile (t-(‖x+(r+u • EuclideanSpace.single j (1:ℝ))‖^2-E))-
      (z-u)*(-2*scalarCoordinateSlope E t (r+u • EuclideanSpace.single j (1:ℝ)) j x)| ≤
        scalarTranslationGaussianMajorant E t r j u x*(z-u)^2 := by
  apply scalar_translation_gaussian_taylor E t r x j u z
    (fun v => hasDerivAt_scalarProfile_translation E t r x j v)
    (fun v => (hasDerivAt_scalarCoordinateSlope_translation E t r x j v).const_mul (-2)) ?_ hz
  intro v
  have hb := scalarProfile_secondDerivative_gaussian E t
    (r+v • EuclideanSpace.single j (1:ℝ)) x j
  dsimp only at hb ⊢
  exact hb.trans (by
    have hn := Real.exp_pos (4*(t+E))
    have hn' := Real.exp_pos (-‖x+(r+v • EuclideanSpace.single j (1:ℝ))‖^2)
    nlinarith only [mul_pos hn hn'])

theorem scalarCoordinateProfile_translation_local_taylor {d : ℕ} (E t : ℝ)
    (r x : Ambient d) (j : Fin d) (u z : ℝ) (hz : |z-u| ≤ 1) :
    |scalarCoordinateProfile E t (r+z • EuclideanSpace.single j (1:ℝ)) j x-
      scalarCoordinateProfile E t (r+u • EuclideanSpace.single j (1:ℝ)) j x-
      (z-u)*(profile (t-(‖x+(r+u • EuclideanSpace.single j (1:ℝ))‖^2-E))-
        2*scalarCoordinateSquareSlope E t (r+u • EuclideanSpace.single j (1:ℝ)) j x)| ≤
          scalarTranslationGaussianMajorant E t r j u x*(z-u)^2 := by
  apply scalar_translation_gaussian_taylor E t r x j u z
    (fun v => hasDerivAt_scalarCoordinateProfile_translation E t r x j v)
    (fun v => (hasDerivAt_scalarProfile_translation E t r x j v).sub
      ((hasDerivAt_scalarCoordinateSquareSlope_translation E t r x j v).const_mul 2)) ?_ hz
  intro v
  exact scalarCoordinateProfile_secondDerivative_gaussian E t
    (r+v • EuclideanSpace.single j (1:ℝ)) x j

end HighDimPolya

end
end

/-! ## L² derivatives of the scalar translated symbols -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Filter
open scoped Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def scalarProfileTwo {d : ℕ} (E t : ℝ) (r : Ambient d) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  (shiftedScalarProfile_memLp_two E t r).toLp _

def scalarCoordinateProfileTwo {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  (scalarCoordinateProfile_memLp E t r j).1.toLp _

def scalarCoordinateSlopeTwo {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  (scalarCoordinateSlope_memLp E t r j).1.toLp _

def scalarCoordinateSquareSlopeTwo {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  (scalarCoordinateSquareSlope_memLp E t r j).1.toLp _

lemma scalarProfileTwo_coeFn {d : ℕ} (E t : ℝ) (r : Ambient d) :
    (scalarProfileTwo E t r : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun x => (profile (t-(‖x+r‖^2-E)):ℂ) := MemLp.coeFn_toLp _

lemma scalarCoordinateProfileTwo_coeFn {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d) :
    (scalarCoordinateProfileTwo E t r j : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun x => (scalarCoordinateProfile E t r j x:ℂ) := MemLp.coeFn_toLp _

lemma scalarCoordinateSlopeTwo_coeFn {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d) :
    (scalarCoordinateSlopeTwo E t r j : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun x => (scalarCoordinateSlope E t r j x:ℂ) := MemLp.coeFn_toLp _

lemma scalarCoordinateSquareSlopeTwo_coeFn {d : ℕ} (E t : ℝ) (r : Ambient d) (j : Fin d) :
    (scalarCoordinateSquareSlopeTwo E t r j : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun x => (scalarCoordinateSquareSlope E t r j x:ℂ) := MemLp.coeFn_toLp _

lemma lp_hasDerivAt_of_local_taylor {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℝ → X → ℝ) (f' G : X → ℝ) (Q : ℝ → Lp ℂ 2 μ) (D B : Lp ℂ 2 μ)
    (hQ : ∀ z,(Q z : X → ℂ)=ᵐ[μ] fun x => (f z x:ℂ))
    (hD : (D : X → ℂ)=ᵐ[μ] fun x => (f' x:ℂ))
    (hB : (B : X → ℂ)=ᵐ[μ] fun x => (G x:ℂ)) (u : ℝ)
    (hG : ∀ x,0 ≤ G x)
    (hb : ∀ z x,|z-u| ≤ 1 → |f z x-f u x-(z-u)*f' x| ≤ G x*(z-u)^2) :
    HasDerivAt Q D u := by
  have hn (z : ℝ) (hz : |z-u| ≤ 1) :
      ‖Q z-Q u-(z-u) • D‖ ≤ (z-u)^2*‖B‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (Q z-Q u) ((z-u) • D),Lp.coeFn_sub (Q z) (Q u),
      Lp.coeFn_smul (z-u) D,hQ z,hQ u,hD,hB] with x hsub hdiff hsm hz' hu hd hg
    rw [hsub,Pi.sub_apply,hdiff,Pi.sub_apply,hsm,Pi.smul_apply,hz',hu,hd,hg]
    simpa only [Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hG x),mul_comm] using hb z x hz
  apply HasDerivAt.of_isLittleO
  have hbigo : (fun z => Q z-Q u-(z-u) • D) =O[𝓝 u] (fun z : ℝ => ‖z-u‖^2) := by
    apply Asymptotics.IsBigO.of_bound ‖B‖
    filter_upwards [Metric.ball_mem_nhds u (by norm_num : (0:ℝ) < 1)] with z hz
    have hz' : |z-u| ≤ 1 := by
      have ht : |z-u| < 1 := by simpa only [Metric.mem_ball,Real.dist_eq] using hz
      exact ht.le
    simpa only [Real.norm_eq_abs,sq_abs,abs_of_nonneg (sq_nonneg (z-u)),mul_comm] using hn z hz'
  exact hbigo.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub u (by norm_num : 1 < 2))

theorem scalarProfileTwo_translation_hasDerivAt {d : ℕ} (E t : ℝ)
    (r : Ambient d) (j : Fin d) (u : ℝ) :
    HasDerivAt (fun z : ℝ => scalarProfileTwo E t
      (r+z • EuclideanSpace.single j (1:ℝ)))
      ((-2:ℝ) • scalarCoordinateSlopeTwo E t (r+u • EuclideanSpace.single j (1:ℝ)) j) u := by
  let μ := angularFrequencyMeasure d
  let r₀ := r+u • EuclideanSpace.single j (1:ℝ)
  let D := (-2:ℝ) • scalarCoordinateSlopeTwo E t r₀ j
  let B := (scalarTranslationGaussianMajorant_memLp E t r j u).toLp _
  have hD : (D : Ambient d → ℂ)=ᵐ[μ] fun x =>
      (-2*scalarCoordinateSlope E t r₀ j x:ℝ) := by
    filter_upwards [Lp.coeFn_smul (-2:ℝ) (scalarCoordinateSlopeTwo E t r₀ j),
      scalarCoordinateSlopeTwo_coeFn E t r₀ j] with x hx hy
    rw [hx,Pi.smul_apply,hy]
    simp only [Complex.real_smul,Complex.ofReal_mul]
  exact lp_hasDerivAt_of_local_taylor μ _ _ _
    (fun z => scalarProfileTwo E t (r+z • EuclideanSpace.single j (1:ℝ))) D B
    (fun z => scalarProfileTwo_coeFn E t _) hD (MemLp.coeFn_toLp _) u
    (fun x => by unfold scalarTranslationGaussianMajorant; positivity)
    (fun z x hz => scalarProfile_translation_local_taylor E t r x j u z hz)

theorem scalarCoordinateProfileTwo_translation_hasDerivAt {d : ℕ} (E t : ℝ)
    (r : Ambient d) (j : Fin d) (u : ℝ) :
    HasDerivAt (fun z : ℝ => scalarCoordinateProfileTwo E t
      (r+z • EuclideanSpace.single j (1:ℝ)) j)
      (scalarProfileTwo E t (r+u • EuclideanSpace.single j (1:ℝ))-
        (2:ℝ) • scalarCoordinateSquareSlopeTwo E t (r+u • EuclideanSpace.single j (1:ℝ)) j) u := by
  let μ := angularFrequencyMeasure d
  let r₀ := r+u • EuclideanSpace.single j (1:ℝ)
  let D := scalarProfileTwo E t r₀-(2:ℝ) • scalarCoordinateSquareSlopeTwo E t r₀ j
  let B := (scalarTranslationGaussianMajorant_memLp E t r j u).toLp _
  have hD : (D : Ambient d → ℂ)=ᵐ[μ] fun x =>
      (profile (t-(‖x+r₀‖^2-E))-2*scalarCoordinateSquareSlope E t r₀ j x:ℝ) := by
    filter_upwards [Lp.coeFn_sub (scalarProfileTwo E t r₀)
      ((2:ℝ) • scalarCoordinateSquareSlopeTwo E t r₀ j),
      Lp.coeFn_smul (2:ℝ) (scalarCoordinateSquareSlopeTwo E t r₀ j),
      scalarProfileTwo_coeFn E t r₀,scalarCoordinateSquareSlopeTwo_coeFn E t r₀ j]
      with x hx hy hz hw
    rw [hx,Pi.sub_apply,hy,Pi.smul_apply,hz,hw]
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub]
  exact lp_hasDerivAt_of_local_taylor μ _ _ _
    (fun z => scalarCoordinateProfileTwo E t (r+z • EuclideanSpace.single j (1:ℝ)) j) D B
    (fun z => scalarCoordinateProfileTwo_coeFn E t _ j) hD (MemLp.coeFn_toLp _) u
    (fun x => by unfold scalarTranslationGaussianMajorant; positivity)
    (fun z x hz => scalarCoordinateProfile_translation_local_taylor E t r x j u z hz)

end HighDimPolya

end
end

/-! ## Hilbert–Schmidt derivatives of the same scalar compressions

Square-summable columns give the Hilbert--Schmidt topology.
Their reconstructed operators equal the Fourier compressions.
No finite norm is assigned to an operator with infinite energy.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Topology lp
set_option backward.isDefEq.respectTransparency false

lemma weightedDomainFourier_add {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)]
    (q v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    weightedDomainFourier Ω (q+v)=weightedDomainFourier Ω q+weightedDomainFourier Ω v := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [weightedDomainFourier_coeFn Ω (q+v) u,
    weightedDomainFourier_coeFn Ω q u,weightedDomainFourier_coeFn Ω v u,
    Lp.coeFn_add q v,Lp.coeFn_add (weightedDomainFourier Ω q u) (weightedDomainFourier Ω v u)]
    with x hsum hq hv ha hb
  change weightedDomainFourier Ω (q+v) u x=
    (weightedDomainFourier Ω q u+weightedDomainFourier Ω v u) x
  rw [hsum,ha,Pi.add_apply,hb,Pi.add_apply,hq,hv,add_mul]

lemma weightedDomainFourier_real_smul {d : ℕ} (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (q : Lp ℂ 2 (angularFrequencyMeasure d)) (c : ℝ) :
    weightedDomainFourier Ω (c • q)=c • weightedDomainFourier Ω q := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [weightedDomainFourier_coeFn Ω (c • q) u,weightedDomainFourier_coeFn Ω q u,
    Lp.coeFn_smul c q,Lp.coeFn_smul c (weightedDomainFourier Ω q u)]
    with x hsm hq ha hb
  change weightedDomainFourier Ω (c • q) u x=(c • weightedDomainFourier Ω q u) x
  rw [hsm,ha,Pi.smul_apply,hb,Pi.smul_apply,hq,Complex.real_smul,Complex.real_smul,mul_assoc]

def hsOperatorColumns {H G ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace H] [CompleteSpace G]
    (A : H →L[ℂ] G) (b : HilbertBasis ι ℂ H) (hA : hilbertSchmidtEnergy A b < ⊤) :
    ℓ²(ι,G) :=
  ⟨fun i => A (b i),memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs_summable_columns A b hA)⟩

lemma hsOperatorColumns_norm_sq {H G ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace H] [CompleteSpace G]
    (A : H →L[ℂ] G) (b : HilbertBasis ι ℂ H) (hA : hilbertSchmidtEnergy A b < ⊤) :
    ‖hsOperatorColumns A b hA‖^2=(hilbertSchmidtEnergy A b).toReal := by
  rw [hilbertSchmidtEnergy_toReal_eq_tsum A b hA]
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,hsOperatorColumns,lp.coe_mk] using
    (lp.hasSum_norm (p := 2) (by norm_num) (hsOperatorColumns A b hA)).tsum_eq.symm

lemma columnOperator_hsOperatorColumns {H G ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace H] [CompleteSpace G]
    (A : H →L[ℂ] G) (b : HilbertBasis ι ℂ H) (hA : hilbertSchmidtEnergy A b < ⊤) :
    columnOperator b (hsOperatorColumns A b hA)=A := by
  ext u
  rw [columnOperator_apply]
  exact (by simpa only [hsOperatorColumns,lp.coe_mk,b.repr_apply_apply,map_smul] using
    ((b.hasSum_repr u).mapL A).tsum_eq)

def scalarL2FrequencyCompression {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (domainFourierProjection hs).comp (weightedFourierProjection hs q)

lemma scalarL2FrequencyCompression_eq_bounded {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (q : Lp ℂ 2 (angularFrequencyMeasure d)) (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : (q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] Q) :
    scalarL2FrequencyCompression hs q=
      domainFourierProjection hs*boundedMultiplier (angularFrequencyMeasure d) Q*
        domainFourierProjection hs := by
  rw [scalarL2FrequencyCompression,weightedFourierProjection_eq_bounded hs q Q hQ,← comp_assoc]
  rfl

lemma scalarL2FrequencyCompression_add {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (q v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    scalarL2FrequencyCompression hs (q+v)=
      scalarL2FrequencyCompression hs q+scalarL2FrequencyCompression hs v := by
  simp only [scalarL2FrequencyCompression,weightedFourierProjection,
    weightedDomainFourier_add,add_comp,comp_add]

lemma scalarL2FrequencyCompression_real_smul {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (q : Lp ℂ 2 (angularFrequencyMeasure d)) (c : ℝ) :
    scalarL2FrequencyCompression hs (c • q)=c • scalarL2FrequencyCompression hs q := by
  simp only [scalarL2FrequencyCompression,weightedFourierProjection,
    weightedDomainFourier_real_smul,smul_comp,comp_smul]

lemma scalarL2FrequencyCompression_energy_le {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (q : Lp ℂ 2 (angularFrequencyMeasure d)) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (scalarL2FrequencyCompression hs q) b ≤
      ENNReal.ofReal (‖domainFourierProjection hs‖^2)*(volume Ω*ENNReal.ofReal (‖q‖^2)) := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ,c,_⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable κ := hilbertBasis_countable_of_separable c
  have ht := hilbertSchmidtEnergy_comp_left (domainFourierProjection hs) (weightedFourierProjection hs q) b
  rw [weightedFourierProjection_energy hs q c b] at ht
  exact ht

lemma scalarL2FrequencyCompression_HS {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (q : Lp ℂ 2 (angularFrequencyMeasure d)) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (scalarL2FrequencyCompression hs q) b < ⊤ :=
  (scalarL2FrequencyCompression_energy_le hs q b).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) Set.univ)
        ENNReal.ofReal_lt_top))

def scalarL2CompressionColumns {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d)) :=
  hsOperatorColumns _ b (scalarL2FrequencyCompression_HS hs q b)

lemma scalarL2CompressionColumns_norm_le {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ‖scalarL2CompressionColumns hs b q‖ ≤
      (‖domainFourierProjection hs‖*Real.sqrt (realVolume Ω))*‖q‖ := by
  have he := scalarL2FrequencyCompression_energy_le hs q b
  have hfinite : ENNReal.ofReal (‖domainFourierProjection hs‖^2)*
      (volume Ω*ENNReal.ofReal (‖q‖^2)) ≠ ⊤ := by
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) Set.univ)
        ENNReal.ofReal_lt_top)).ne
  have hr := ENNReal.toReal_mono hfinite he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _)] at hr
  have hc : ‖scalarL2CompressionColumns hs b q‖^2=
      (hilbertSchmidtEnergy (scalarL2FrequencyCompression hs q) b).toReal :=
    hsOperatorColumns_norm_sq _ b _
  have hV : 0 ≤ realVolume Ω := ENNReal.toReal_nonneg
  have hsqrt := Real.sq_sqrt hV
  have hn : 0 ≤ (‖domainFourierProjection hs‖*Real.sqrt (realVolume Ω))*‖q‖ := by positivity
  change (hilbertSchmidtEnergy (scalarL2FrequencyCompression hs q) b).toReal ≤
    ‖domainFourierProjection hs‖^2*(realVolume Ω*‖q‖^2) at hr
  have hp : ((‖domainFourierProjection hs‖*Real.sqrt (realVolume Ω))*‖q‖)^2=
      ‖domainFourierProjection hs‖^2*(realVolume Ω*‖q‖^2) := by
    rw [mul_pow,mul_pow,hsqrt]
    ring
  nlinarith only [hc,hr,hp,hn,norm_nonneg (scalarL2CompressionColumns hs b q)]

def scalarL2CompressionColumnMap {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℝ] ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d)) :=
  ({ toFun := scalarL2CompressionColumns hs b
     map_add' := fun q v => by
       apply lp.ext
       funext i
       change scalarL2FrequencyCompression hs (q+v) (b i)=
         scalarL2FrequencyCompression hs q (b i)+scalarL2FrequencyCompression hs v (b i)
       rw [scalarL2FrequencyCompression_add,add_apply]
     map_smul' := fun c q => by
       apply lp.ext
       funext i
       change scalarL2FrequencyCompression hs (c • q) (b i)=c • scalarL2FrequencyCompression hs q (b i)
       rw [scalarL2FrequencyCompression_real_smul,_root_.smul_apply] } :
        Lp ℂ 2 (angularFrequencyMeasure d) →ₗ[ℝ] ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d))).mkContinuous
    (‖domainFourierProjection hs‖*Real.sqrt (realVolume Ω))
    (scalarL2CompressionColumns_norm_le hs b)

lemma scalarL2CompressionColumns_apply {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (q : Lp ℂ 2 (angularFrequencyMeasure d)) (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : (q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] Q) (i : ι) :
    scalarL2CompressionColumns hs b q i=
      (domainFourierProjection hs*boundedMultiplier (angularFrequencyMeasure d) Q*
        domainFourierProjection hs) (b i) := by
  change scalarL2FrequencyCompression hs q (b i)=_
  rw [scalarL2FrequencyCompression_eq_bounded hs q Q hQ]

lemma columnOperator_scalarL2CompressionColumns {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    columnOperator b (scalarL2CompressionColumns hs b q)=scalarL2FrequencyCompression hs q :=
  columnOperator_hsOperatorColumns _ b _

lemma actualScalarCompression_columns_operator {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (E t R : ℝ) (e : Fin K → Fin d) (r : Ambient d) :
    columnOperator b (scalarL2CompressionColumns hs b (scalarProfileTwo E t r))=
      domainFourierProjection hs*boundedMultiplier (angularFrequencyMeasure d)
        (liftedInterpolationSymbolTop E t R e r 0)*domainFourierProjection hs := by
  rw [columnOperator_scalarL2CompressionColumns]
  apply scalarL2FrequencyCompression_eq_bounded
  filter_upwards [scalarProfileTwo_coeFn E t r,liftedInterpolationSymbolTop_coeFn E t R e r 0]
    with x hx hy
  rw [hx,hy,liftedInterpolationSymbol_zero]

lemma actualScalarCoordinateCompression_columns_operator {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (E t : ℝ) (r : Ambient d) (j : Fin d) :
    columnOperator b (scalarL2CompressionColumns hs b (scalarCoordinateProfileTwo E t r j))=
      domainFourierProjection hs*boundedMultiplier (angularFrequencyMeasure d)
        (scalarCoordinateProfileTop E t r j)*domainFourierProjection hs := by
  rw [columnOperator_scalarL2CompressionColumns]
  exact scalarL2FrequencyCompression_eq_bounded hs _ _
    ((scalarCoordinateProfileTwo_coeFn E t r j).trans (scalarCoordinateProfileTop_coeFn E t r j).symm)

lemma actualScalarSlopeCompression_columns_operator {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (E t : ℝ) (r : Ambient d) (j : Fin d) :
    columnOperator b (scalarL2CompressionColumns hs b (scalarCoordinateSlopeTwo E t r j))=
      domainFourierProjection hs*boundedMultiplier (angularFrequencyMeasure d)
        (scalarCoordinateSlopeTop E t r j)*domainFourierProjection hs := by
  rw [columnOperator_scalarL2CompressionColumns]
  exact scalarL2FrequencyCompression_eq_bounded hs _ _
    ((scalarCoordinateSlopeTwo_coeFn E t r j).trans (scalarCoordinateSlopeTop_coeFn E t r j).symm)

lemma actualScalarSquareSlopeCompression_columns_operator {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (E t : ℝ) (r : Ambient d) (j : Fin d) :
    columnOperator b (scalarL2CompressionColumns hs b (scalarCoordinateSquareSlopeTwo E t r j))=
      domainFourierProjection hs*boundedMultiplier (angularFrequencyMeasure d)
        (scalarCoordinateSquareSlopeTop E t r j)*domainFourierProjection hs := by
  rw [columnOperator_scalarL2CompressionColumns]
  exact scalarL2FrequencyCompression_eq_bounded hs _ _
    ((scalarCoordinateSquareSlopeTwo_coeFn E t r j).trans
      (scalarCoordinateSquareSlopeTop_coeFn E t r j).symm)

/-- The same M(r) as in the divided-trace module, in the HS topology. -/
theorem actualScalarCompression_columns_hasDerivAt {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (E t : ℝ) (r : Ambient d) (j : Fin d) (u : ℝ) :
    HasDerivAt (fun z : ℝ => scalarL2CompressionColumns hs b
      (scalarProfileTwo E t (r+z • EuclideanSpace.single j (1:ℝ))))
      ((-2:ℝ) • scalarL2CompressionColumns hs b
        (scalarCoordinateSlopeTwo E t (r+u • EuclideanSpace.single j (1:ℝ)) j)) u := by
  have ht := (scalarL2CompressionColumnMap hs b).hasFDerivAt.comp_hasDerivAt u
    (scalarProfileTwo_translation_hasDerivAt E t r j u)
  change HasDerivAt _ (scalarL2CompressionColumnMap hs b ((-2:ℝ) • _)) u at ht
  rw [map_smul] at ht
  exact ht

/-- The same X_j(r) has derivative M(r)-2[xi_j² b](r) in HS topology. -/
theorem actualScalarCoordinateCompression_columns_hasDerivAt {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (E t : ℝ) (r : Ambient d) (j : Fin d) (u : ℝ) :
    HasDerivAt (fun z : ℝ => scalarL2CompressionColumns hs b
      (scalarCoordinateProfileTwo E t (r+z • EuclideanSpace.single j (1:ℝ)) j))
      (scalarL2CompressionColumns hs b (scalarProfileTwo E t (r+u • EuclideanSpace.single j (1:ℝ)))-
        (2:ℝ) • scalarL2CompressionColumns hs b
          (scalarCoordinateSquareSlopeTwo E t (r+u • EuclideanSpace.single j (1:ℝ)) j)) u := by
  have ht := (scalarL2CompressionColumnMap hs b).hasFDerivAt.comp_hasDerivAt u
    (scalarCoordinateProfileTwo_translation_hasDerivAt E t r j u)
  change HasDerivAt _ (scalarL2CompressionColumnMap hs b (_-(2:ℝ) • _)) u at ht
  rw [map_sub,map_smul] at ht
  exact ht

end HighDimPolya

end
end
