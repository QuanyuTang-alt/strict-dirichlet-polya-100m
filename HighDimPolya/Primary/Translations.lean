/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Localization.Symbols
public import HighDimPolya.Primary.Moments
import Mathlib.Tactic

/-! # Shift majorants and masked trace estimates -/

/-! ## The all-shift majorant on a primary band

A scalar exponential balance combines the small unweighted primary
mass with the full-space exponential mass. The shift supremum stays
inside the integral throughout.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

lemma exp_scalar_balance (x q : ℝ) :
    Real.exp x ≤ Real.exp q+Real.exp (-q)*Real.exp (2*x) := by
  have hh := mul_le_mul_of_nonneg_left (exp_product_le_double x q) (Real.exp_pos (-q)).le
  simp_rw [mul_add,← Real.exp_add] at hh
  rw [show -q+(x+q)=x by ring,show -q+2*q=q by ring,Real.exp_add] at hh
  simpa only [add_comm] using hh

lemma exp_weighted_product_balanced {d : ℕ} (w : Fin d → ℝ)
    (hw : ∀ i,0 ≤ w i) (hsum : ∑ i,w i ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (y : Fin d → ℝ) (q : ℝ) :
    Real.exp x*(1+∑ i,w i*Real.exp (y i)) ≤
      2*Real.exp q+Real.exp (-q)*(2*Real.exp (4*x)+∑ i,w i*Real.exp (4*y i)) := by
  have h₀ : Real.exp x ≤ Real.exp q+Real.exp (-q)*Real.exp (4*x) := by
    have he : Real.exp (2*x) ≤ Real.exp (4*x) :=
      Real.exp_le_exp.mpr (by linarith only [hx])
    exact (exp_scalar_balance x q).trans (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left he (Real.exp_pos (-q)).le))
  have h₁ (i : Fin d) : Real.exp x*Real.exp (y i) ≤
      Real.exp q+Real.exp (-q)*(Real.exp (4*x)+Real.exp (4*y i)) := by
    rw [← Real.exp_add]
    apply (exp_scalar_balance (x+y i) q).trans
    apply add_le_add (le_refl _)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos (-q)).le
    have hh := exp_product_le_double (2*x) (2*y i)
    rw [← Real.exp_add] at hh
    convert hh using 1 <;> congr 1 <;> ring_nf
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h₁ i) (hw i)
  have he : (∑ i,w i*(Real.exp q+Real.exp (-q)*
      (Real.exp (4*x)+Real.exp (4*y i)))) =
      (∑ i,w i)*(Real.exp q+Real.exp (-q)*Real.exp (4*x))+
        Real.exp (-q)*∑ i,w i*Real.exp (4*y i) := by
    calc
      _ = (∑ i,w i*(Real.exp q+Real.exp (-q)*Real.exp (4*x)))+
          ∑ i,Real.exp (-q)*(w i*Real.exp (4*y i)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum]
  rw [he] at hh
  have hc : 0 ≤ Real.exp q+Real.exp (-q)*Real.exp (4*x) := by positivity
  have hm := mul_le_mul_of_nonneg_right hsum hc
  simp only [one_mul] at hm
  have hsum' : (∑ i,w i*(Real.exp x*Real.exp (y i))) ≤
      Real.exp q+Real.exp (-q)*Real.exp (4*x)+
        Real.exp (-q)*∑ i,w i*Real.exp (4*y i) := by linarith only [hh,hm]
  have hleft : Real.exp x*(1+∑ i,w i*Real.exp (y i)) =
      Real.exp x+∑ i,w i*(Real.exp x*Real.exp (y i)) := by
    rw [mul_add,mul_one,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hleft]
  linarith only [add_le_add h₀ hsum']

def primaryShiftMajorantMassConstant (t : ℝ) (M : ℕ) (S : ℝ) : ℝ :=
  shiftMajorantConstant t M*
    (4*fixedPowerShellMass M*Real.exp (1/4)+
      2*retainedFixedPowerMassConstant (4*shiftMajorantLiftExponent t M) M+
        coordinateExponentialMassConstant (8*((M:ℝ)+4)*S) M)

lemma primaryShiftMajorantMassConstant_nonneg (t : ℝ) (M : ℕ) (S : ℝ) :
    0 ≤ primaryShiftMajorantMassConstant t M S := by
  unfold primaryShiftMajorantMassConstant
  exact mul_nonneg (shiftMajorantConstant_nonneg _ _) (add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (fixedPowerShellMass_nonneg _))
      (Real.exp_pos _).le) (mul_nonneg (by norm_num) (retainedFixedPowerMassConstant_nonneg _ _)))
    (coordinateExponentialMassConstant_nonneg _ _))

set_option maxHeartbeats 900000 in
theorem sourceShiftMajorant_balanced_bound {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) (M : ℕ) (a : Fin d → ℝ) (ha : ∀ i,0 ≤ a i)
    (S : ℝ) (hS : 0 < S) (hsum : ∑ i,a i ≤ S) (q : ℝ) (ξ : Ambient d) :
    sourceShiftMajorant E t R e M a ξ ≤
      shiftMajorantConstant t M*
        (2*Real.exp q*fixedPowerShell M (‖ξ‖^2-E)+Real.exp (-q)*
          (2*(Real.exp (4*shiftMajorantLiftExponent t M*gradientLiftWeight R e ξ)*
            fixedPowerShell M (‖ξ‖^2-E))+
          ∑ i,(a i/S)*(Real.exp (8*((M:ℝ)+4)*S*|ξ i|)*
            fixedPowerShell M (‖ξ‖^2-E)))) := by
  let w := fun i : Fin d => a i/S
  have hw : ∀ i,0 ≤ w i := fun i => div_nonneg (ha i) hS.le
  have htotal : ∑ i,w i ≤ 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact (div_le_one hS).mpr hsum
  have hp := exp_weighted_product_balanced w hw htotal
    (shiftMajorantLiftExponent t M*gradientLiftWeight R e ξ)
    (mul_nonneg (shiftMajorantLiftExponent_nonneg _ _) (gradientLiftWeight_pos _ _ _).le)
    (fun i => 2*((M:ℝ)+4)*S*|ξ i|) q
  have hm := mul_le_mul_of_nonneg_left hp (mul_nonneg (shiftMajorantConstant_nonneg t M)
    (fixedPowerShell_pos M (‖ξ‖^2-E)).le)
  have he (i : Fin d) : 4*(2*((M:ℝ)+4)*S*|ξ i|)=8*((M:ℝ)+4)*S*|ξ i| := by ring
  simp_rw [he] at hm
  apply (sourceShiftMajorant_coordinate_bound E t R e M a ha S hS hsum ξ).trans
  convert hm using 1
  · dsimp only [shiftMajorantLiftExponent]
    ring
  · rw [show (∑ i,(a i/S)*(Real.exp (8*((M:ℝ)+4)*S*|ξ i|)*
        fixedPowerShell M (‖ξ‖^2-E)))=
        (∑ i,(a i/S)*Real.exp (8*((M:ℝ)+4)*S*|ξ i|))*fixedPowerShell M (‖ξ‖^2-E) by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring]
    dsimp only [w]
    ring_nf
    simp only [mul_comm (S⁻¹)]

set_option maxHeartbeats 1500000 in
/-- Primary mass of the all-shift sSup. The only
premises are frame, scale, width and band geometry conditions. -/
theorem angular_primary_sourceShiftMajorant_mass {n J K b : ℕ}
    (hn : 0 < n) (hK : 1 ≤ K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2)
    (hscale : 32*shiftMajorantLiftExponent t M ≤ (K:ℝ))
    (hdim : 4*K*(K+3) ≤ n+((J+1)+K))
    (hretain : 4*(J+K+3) ≤ n+((J+1)+K))
    (f : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (hf : Function.Injective f)
    (a : Fin (n+((J+1)+K)) → ℝ) (ha : ∀ i,0 ≤ a i)
    (S : ℝ) (hS : 0 < S) (hsum : ∑ i,a i ≤ S)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1))
    (hr : |r (Fin.last J)| ≤ 1/1000) :
    let e := fun i : Fin K => f (Fin.natAdd (J+1) i)
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame f hf ξ).1.2 ∈ primaryBandBox J b σ r then
        sourceShiftMajorant (((n+((J+1)+K):ℕ):ℝ)/2) t R e M a ξ else 0
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryShiftMajorantMassConstant t M S*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/4) := by
  dsimp only
  let d := n+((J+1)+K)
  let e := fun i : Fin K => f (Fin.natAdd (J+1) i)
  let μ := angularFrequencyMeasure d
  let p : ℝ := (d:ℝ)/2
  let L := shiftMajorantLiftExponent t M
  let U := 8*((M:ℝ)+4)*S
  let w := fun i : Fin d => a i/S
  let q : ℝ := (J:ℝ)/8+(b:ℝ)^2/4
  let B := fun ξ : Ambient d => (primarySupportFrame f hf ξ).1.2 ∈ primaryBandBox J b σ r
  let H := fun ξ : Ambient d => Real.exp (4*L*gradientLiftWeight R e ξ)*
    fixedPowerShell M (‖ξ‖^2-p)
  let Z := fun i (ξ : Ambient d) => Real.exp (U*|ξ i|)*fixedPowerShell M (‖ξ‖^2-p)
  let V := fun ξ : Ambient d => if B ξ then fixedPowerShell M (‖ξ‖^2-p) else 0
  let F := fun ξ : Ambient d => if B ξ then sourceShiftMajorant p t R e M a ξ else 0
  let G := fun ξ : Ambient d => shiftMajorantConstant t M*
    (2*Real.exp q*V ξ+Real.exp (-q)*(2*H ξ+∑ i,w i*Z i ξ))
  have he : Function.Injective e := hf.comp (Fin.natAdd_injective K (J+1))
  have hdim' : 4*K*(K+2) ≤ d := by dsimp [d]; nlinarith only [hdim]
  have h6 : 6 ≤ d := by nlinarith only [hdim',hK]
  have hL : 0 ≤ 4*L := mul_nonneg (by norm_num) (shiftMajorantLiftExponent_nonneg _ _)
  have hH := angular_retainedFrame_fixedPowerMass_bound hK (4*L) R M hL hR
    (by dsimp [L]; linarith only [hscale]) hdim' e he 0 (by simp)
  simp only [add_zero] at hH
  have hZ := fun i : Fin d => angular_coordinateExponentialShell_mass h6 U M i
  have hV := primary_frame_band_fixedPower_mass (m := b) hn hK f hf M
    (A := 0) (L := 0) (by norm_num) (by norm_num) (by simp)
    hdim hretain hσ r hr
  dsimp only at hV
  simp only [zero_mul,Real.exp_zero,one_mul,add_zero] at hV
  have hVi : Integrable V μ := hV.1
  have hHi : Integrable H μ := hH.1
  have hZi : ∀ i,Integrable (fun ξ => w i*Z i ξ) μ := fun i => (hZ i).1.const_mul (w i)
  have hsumI := integrable_finsetSum Finset.univ (fun i _ => hZi i)
  have hGi : Integrable G μ :=
    ((hV.1.const_mul (2*Real.exp q)).add
      (((hH.1.const_mul (2:ℝ)).add hsumI).const_mul (Real.exp (-q)))).const_mul
        (shiftMajorantConstant t M)
  have hw : ∀ i,0 ≤ w i := fun i => div_nonneg (ha i) hS.le
  have htotal : ∑ i,w i ≤ 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact (div_le_one hS).mpr hsum
  have hnonneg (ξ : Ambient d) : 0 ≤ 2*H ξ+∑ i,w i*Z i ξ := by
    have hH0 : 0 ≤ H ξ := mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le
    have hZ0 : ∀ i,0 ≤ Z i ξ := fun i =>
      mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le
    exact add_nonneg (mul_nonneg (by norm_num) hH0)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hZ0 i))
  have hFG (ξ : Ambient d) : F ξ ≤ G ξ := by
    dsimp only [F,G,V]
    by_cases hξ : B ξ
    · rw [ite_eq_left hξ,ite_eq_left hξ]
      exact sourceShiftMajorant_balanced_bound p t R e M a ha S hS hsum q ξ
    · rw [ite_eq_right hξ,ite_eq_right hξ,mul_zero,zero_add]
      exact mul_nonneg (shiftMajorantConstant_nonneg _ _) (mul_nonneg (Real.exp_pos _).le (hnonneg ξ))
  have hB : MeasurableSet {ξ : Ambient d | B ξ} :=
    (measurableSet_euclideanBox (primaryBandLower J b σ r) (primaryBandUpper J b σ r)).preimage
      (by fun_prop)
  have hFi : Integrable F μ := hGi.mono'
    ((continuous_sourceShiftMajorant p t R e M a ha).measurable.ite hB measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (show 0 ≤ F ξ by
        dsimp only [F]; split
        · exact sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _
        · exact le_rfl)]
      exact hFG ξ)
  have hZmass : (∫ ξ : Ambient d,∑ i,w i*Z i ξ ∂μ) ≤
      radialWeylDensity d*coordinateExponentialMassConstant U M := by
    rw [integral_finsetSum Finset.univ (fun i _ => hZi i)]
    simp only [integral_const_mul]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hZ i).2 (hw i)
    rw [← Finset.sum_mul] at hh
    exact hh.trans (by
      have hm := mul_le_mul_of_nonneg_right htotal
        (mul_nonneg (radialWeylDensity_pos (d := d) (by omega)).le
          (coordinateExponentialMassConstant_nonneg U M))
      simpa only [one_mul] using hm)
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  change (∫ ξ : Ambient d,shiftMajorantConstant t M*
    (2*Real.exp q*V ξ+Real.exp (-q)*(2*H ξ+∑ i,w i*Z i ξ)) ∂μ) ≤ _
  rw [integral_const_mul,integral_add
    (f := fun ξ => 2*Real.exp q*V ξ)
    (g := fun ξ => Real.exp (-q)*(2*H ξ+∑ i,w i*Z i ξ))
    (hVi.const_mul (2*Real.exp q))
    (((hHi.const_mul (2:ℝ)).add hsumI).const_mul (Real.exp (-q))),
    integral_const_mul,integral_const_mul,
    integral_add (f := fun ξ => 2*H ξ) (g := fun ξ => ∑ i,w i*Z i ξ)
      (hHi.const_mul (2:ℝ)) hsumI,integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hV.2 (show 0 ≤ 2*Real.exp q by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0:ℝ) ≤ 2)) hZmass)
      (Real.exp_pos (-q)).le)) (shiftMajorantConstant_nonneg t M)
  apply hh.trans_eq
  have hdecay : Real.exp q*Real.exp (-(J:ℝ)/4-(b:ℝ)^2/2) =
      Real.exp (-q) := by rw [← Real.exp_add]; congr 1; dsimp [q]; ring
  rw [show Real.exp (-(J:ℝ)/8-(b:ℝ)^2/4)=Real.exp (-q) by
    congr 1; dsimp [q]; ring]
  dsimp only [primaryShiftMajorantMassConstant,L,U,d]
  linear_combination (4*shiftMajorantConstant t M*
    radialWeylDensity (n+((J+1)+K))*fixedPowerShellMass M*Real.exp (1/4))*hdecay

end HighDimPolya

end
end

/-! ## The all-shift supremum on every primary-band slice

Exponential balance uses the proved small primary shell slice and
the proved full transverse exponential moments.  Γ remains inside the
integral.  The constant is independent of the primary label and dimension.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primaryShiftMajorantSliceConstant (t : ℝ) (M : ℕ) (S : ℝ) : ℝ :=
  shiftMajorantConstant t M*
    (12*fixedPowerShellMass M+
      2*retainedFixedPowerSliceConstant (4*shiftMajorantLiftExponent t M) M+
        coordinateExponentialSliceConstant (8*((M:ℝ)+4)*S) M)

lemma primaryShiftMajorantSliceConstant_nonneg (t : ℝ) (M : ℕ) (S : ℝ) :
    0≤primaryShiftMajorantSliceConstant t M S := by
  unfold primaryShiftMajorantSliceConstant
  positivity [shiftMajorantConstant_nonneg t M,fixedPowerShellMass_nonneg M,
    retainedFixedPowerSliceConstant_nonneg (4*shiftMajorantLiftExponent t M) M,
    coordinateExponentialSliceConstant_nonneg (8*((M:ℝ)+4)*S) M]

theorem angular_primary_sourceShiftMajorant_slice {n K J b : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1) (hretain : 4*(J+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
    (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1))
    (hr : |r (Fin.last J)|≤1/1000) (i : Fin ((n+K)+1)) (s : Ambient 1) :
    let Q := coordinateFrequencySplit i
    let F := fun y : Ambient (n+K) =>
      if primaryBandCoordinates g (Q.symm (s,y))∈primaryBandBox J b σ r then
        sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a (Q.symm (s,y)) else 0
    Integrable F (angularFrequencyMeasure (n+K)) ∧
      (∫ y,F y ∂angularFrequencyMeasure (n+K))≤
        angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
          Real.exp (-(J:ℝ)/4-(b:ℝ)^2/8-(s 0)^2/4) := by
  dsimp only
  let d := (n+K)+1
  let Q := coordinateFrequencySplit i
  let p : ℝ := (d:ℝ)/2
  let μ := angularFrequencyMeasure (n+K)
  let L := shiftMajorantLiftExponent t M
  let U := 8*((M:ℝ)+4)*S
  let w := fun j : Fin d => a j/S
  let q : ℝ := (J:ℝ)/4+(b:ℝ)^2/8
  let B := fun y : Ambient (n+K) =>
    primaryBandCoordinates g (Q.symm (s,y))∈primaryBandBox J b σ r
  let H := fun y : Ambient (n+K) => Real.exp (4*L*gradientLiftWeight R e (Q.symm (s,y)))*
    fixedPowerShell M (‖Q.symm (s,y)‖^2-p)
  let Z := fun j (y : Ambient (n+K)) =>
    Real.exp (U*|Q.symm (s,y) j|)*fixedPowerShell M (‖Q.symm (s,y)‖^2-p)
  let V := fun y : Ambient (n+K) => if B y then fixedPowerShell M (‖Q.symm (s,y)‖^2-p) else 0
  let F := fun y : Ambient (n+K) => if B y then sourceShiftMajorant p t R e M a (Q.symm (s,y)) else 0
  let G := fun y : Ambient (n+K) => shiftMajorantConstant t M*
    (2*Real.exp q*V y+Real.exp (-q)*(2*H y+∑ j,w j*Z j y))
  have hL : 0≤4*L := mul_nonneg (by norm_num) (shiftMajorantLiftExponent_nonneg _ _)
  have h16 : 16≤d := by dsimp [d]; nlinarith only [hd,hK]
  have hH := angular_actualLift_fixedPowerSlice hn hK (4*L) R M hL hR
    (by dsimp [L]; linarith only [hscale]) hd e he i s
  have hZ := fun j : Fin d => angular_coordinateExponentialSlice h16 U M i j s
  have hV := angular_primaryBand_fixedPowerSlice (m := b) hretain M g hg hσ r hr i s
  have hZi : ∀ j,Integrable (fun y => w j*Z j y) μ := fun j => (hZ j).1.const_mul (w j)
  have hsumI := integrable_finsetSum Finset.univ (fun j _ => hZi j)
  have hGi : Integrable G μ := ((hV.1.const_mul (2*Real.exp q)).add
    (((hH.1.const_mul (2:ℝ)).add hsumI).const_mul (Real.exp (-q)))).const_mul _
  have hw : ∀ j,0≤w j := fun j => div_nonneg (ha j) hS.le
  have htotal : ∑ j,w j≤1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact (div_le_one hS).mpr hsum
  have hrest (y : Ambient (n+K)) : 0≤2*H y+∑ j,w j*Z j y := by
    have hH0 : 0≤H y := mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le
    have hZ0 : ∀ j,0≤Z j y := fun j => mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le
    exact add_nonneg (mul_nonneg (by norm_num) hH0)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hZ0 j))
  have hFG (y : Ambient (n+K)) : F y≤G y := by
    dsimp only [F,G,V]
    by_cases hy : B y
    · rw [ite_eq_left hy,ite_eq_left hy]
      exact sourceShiftMajorant_balanced_bound p t R e M a ha S hS hsum q (Q.symm (s,y))
    · rw [ite_eq_right hy,ite_eq_right hy,mul_zero,zero_add]
      exact mul_nonneg (shiftMajorantConstant_nonneg _ _)
        (mul_nonneg (Real.exp_pos _).le (hrest y))
  have hB : MeasurableSet {y : Ambient (n+K) | B y} :=
    (measurableSet_euclideanBox (primaryBandLower J b σ r) (primaryBandUpper J b σ r)).preimage
      ((continuous_primaryBandCoordinates g).comp
        (Q.symm.continuous.comp (continuous_const.prodMk continuous_id))).measurable
  have hFi : Integrable F μ := hGi.mono'
    ((((continuous_sourceShiftMajorant p t R e M a ha).comp
      (Q.symm.continuous.comp (continuous_const.prodMk continuous_id))).measurable).ite
        hB measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (show 0≤F y by
        dsimp only [F]; split
        · exact sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _
        · exact le_rfl)]
      exact hFG y)
  have hZmass : (∫ y : Ambient (n+K),∑ j,w j*Z j y ∂μ)≤
      angularSliceDensity d*coordinateExponentialSliceConstant U M*Real.exp (-(s 0)^2/2) := by
    rw [integral_finsetSum Finset.univ (fun j _ => hZi j)]
    simp only [integral_const_mul]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_left (hZ j).2 (hw j)
    rw [← Finset.sum_mul] at hh
    exact hh.trans (by
      have hm := mul_le_mul_of_nonneg_right htotal (mul_nonneg (mul_nonneg
        (angularSliceDensity_nonneg (d := d) (by dsimp [d]; omega))
        (coordinateExponentialSliceConstant_nonneg U M)) (Real.exp_pos (-(s 0)^2/2)).le)
      simpa only [one_mul] using hm)
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  change (∫ y : Ambient (n+K),shiftMajorantConstant t M*
    (2*Real.exp q*V y+Real.exp (-q)*(2*H y+∑ j,w j*Z j y)) ∂μ)≤_
  rw [integral_const_mul,integral_add (f := fun y => 2*Real.exp q*V y)
    (g := fun y => Real.exp (-q)*(2*H y+∑ j,w j*Z j y))
    (hV.1.const_mul (2*Real.exp q))
    (((hH.1.const_mul (2:ℝ)).add hsumI).const_mul (Real.exp (-q))),
    integral_const_mul,integral_const_mul,integral_add (f := fun y => 2*H y)
      (g := fun y => ∑ j,w j*Z j y) (hH.1.const_mul (2:ℝ)) hsumI,integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hV.2 (show 0≤2*Real.exp q by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0:ℝ)≤2)) hZmass)
        (Real.exp_pos (-q)).le)) (shiftMajorantConstant_nonneg t M)
  apply hh.trans
  have he₁ : Real.exp q*Real.exp (-(J:ℝ)/2-(b:ℝ)^2/4-(s 0)^2/4)=
      Real.exp (-(J:ℝ)/4-(b:ℝ)^2/8-(s 0)^2/4) := by
    rw [← Real.exp_add]; congr 1; dsimp [q]; ring
  have he₂ : Real.exp (-q)*Real.exp (-(s 0)^2/2)≤
      Real.exp (-(J:ℝ)/4-(b:ℝ)^2/8-(s 0)^2/4) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [q]
    nlinarith only [sq_nonneg (s 0)]
  have hcoef : 0≤angularSliceDensity d*
      (2*retainedFixedPowerSliceConstant (4*L) M+coordinateExponentialSliceConstant U M) := by
    positivity [angularSliceDensity_nonneg (d := d) (by dsimp [d]; omega),
      retainedFixedPowerSliceConstant_nonneg (4*L) M,
      coordinateExponentialSliceConstant_nonneg U M]
  have hm := mul_le_mul_of_nonneg_left he₂ hcoef
  have heq : 2*Real.exp q*(angularSliceDensity d*(6*fixedPowerShellMass M)*
      Real.exp (-(J:ℝ)/2-(b:ℝ)^2/4-(s 0)^2/4))=
      angularSliceDensity d*(12*fixedPowerShellMass M)*
        Real.exp (-(J:ℝ)/4-(b:ℝ)^2/8-(s 0)^2/4) := by
    linear_combination (12*angularSliceDensity d*fixedPowerShellMass M)*he₁
  rw [heq]
  convert mul_le_mul_of_nonneg_left (add_le_add
    (le_refl (angularSliceDensity d*(12*fixedPowerShellMass M)*
      Real.exp (-(J:ℝ)/4-(b:ℝ)^2/8-(s 0)^2/4))) hm)
    (shiftMajorantConstant_nonneg t M) using 1 <;>
      (dsimp only [primaryShiftMajorantSliceConstant,L,U,d]) <;> ring

end HighDimPolya

end
end

/-! ## Primary-weighted Γ lifts with label decay

The multiplier is the original main-band path times the original Γ
square root, Gaussian compensation and transverse Fourier phase.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped Real InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primaryBandMainWeight {d J : ℕ} (g : Fin (J+1) → Fin d)
    (b : ℕ) (ρ σ : ℝ) (ξ : Ambient d) : ℝ :=
  primaryMainWeight J b ρ σ (primaryBandCoordinates g ξ)

@[fun_prop] lemma continuous_primaryBandMainWeight {d J : ℕ}
    (g : Fin (J+1) → Fin d) (b : ℕ) (ρ σ : ℝ) :
    Continuous (primaryBandMainWeight g b ρ σ) :=
  (contDiff_primaryMainWeight J b ρ σ (n := 0)).continuous.comp
    (continuous_primaryBandCoordinates g)

lemma primaryBandMainWeight_norm_le_one {d J : ℕ}
    (g : Fin (J+1) → Fin d) (b : ℕ) (ρ σ : ℝ) (ξ : Ambient d) :
    ‖primaryBandMainWeight g b ρ σ ξ‖≤1 := by
  unfold primaryBandMainWeight
  rw [Real.norm_of_nonneg (primaryMainWeight_bounds J b ρ σ _).1]
  exact (primaryMainWeight_bounds J b ρ σ _).2

theorem primaryBandMainWeight_eq_primaryAmbientMainWeight {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (b : ℕ) (ρ σ : ℝ) (ξ : Ambient (n+((J+1)+K))) :
    primaryBandMainWeight (fun j => e (Fin.castAdd K j)) b ρ σ ξ=
      primaryAmbientMainWeight e he b ρ σ ξ := by
  unfold primaryBandMainWeight primaryAmbientMainWeight
  congr 1
  apply PiLp.ext
  intro j
  exact (primarySupportFrame_band_coordinate e he ξ j).symm

theorem angular_primaryMain_sourceShiftMajorant_slice {n K J b : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1) (hretain : 4*(J+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
    (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (i : Fin ((n+K)+1)) (s : Ambient 1) :
    let Q := coordinateFrequencySplit i
    let F := fun y : Ambient (n+K) => primaryBandMainWeight g b ρ σ (Q.symm (s,y))^2*
      sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a (Q.symm (s,y))
    Integrable F (angularFrequencyMeasure (n+K)) ∧
      (∫ y,F y ∂angularFrequencyMeasure (n+K))≤
        angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
          Real.exp (-(J:ℝ)/4-(b:ℝ)^2/8-(s 0)^2/4) := by
  dsimp only
  let Q := coordinateFrequencySplit i
  let p : ℝ := (((n+K)+1:ℕ):ℝ)/2
  let β := primaryBandMainWeight g b ρ σ
  let F := fun y : Ambient (n+K) => β (Q.symm (s,y))^2*
    sourceShiftMajorant p t R e M a (Q.symm (s,y))
  let G := fun y : Ambient (n+K) =>
    if primaryBandCoordinates g (Q.symm (s,y))∈primaryBandBox J b σ 0 then
      sourceShiftMajorant p t R e M a (Q.symm (s,y)) else 0
  have hG := angular_primary_sourceShiftMajorant_slice (b := b) hn hK t R M hR
    hscale hd hretain e he g hg a ha S hS hsum hσ 0 (by simp) i s
  have hpoint (y : Ambient (n+K)) : F y≤G y := by
    have hβ := primaryBandMainWeight_norm_le_one g b ρ σ (Q.symm (s,y))
    have hβsq : β (Q.symm (s,y))^2≤1 := by
      have hh := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr hβ
      simpa only [Real.norm_eq_abs,sq_abs,one_pow] using hh
    dsimp only [F,G]
    split
    · exact mul_le_of_le_one_left
        (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _) hβsq
    · have hz : β (Q.symm (s,y))=0 := by
        by_contra h
        exact ‹¬primaryBandCoordinates g (Q.symm (s,y))∈primaryBandBox J b σ 0›
          (primaryMainWeight_mem_band hρ hρ' hσ h)
      rw [hz,zero_pow (by norm_num),zero_mul]
  have hmap : Continuous (fun y : Ambient (n+K) => Q.symm (s,y)) :=
    Q.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hFc : Continuous F := ((continuous_primaryBandMainWeight g b ρ σ).comp hmap).pow 2 |>.mul
    ((continuous_sourceShiftMajorant p t R e M a ha).comp hmap)
  have hFi : Integrable F (angularFrequencyMeasure (n+K)) := hG.1.mono'
    hFc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _))]
      exact hpoint y)
  exact ⟨hFi,(integral_mono hFi hG.1 hpoint).trans hG.2⟩

def primaryShiftMajorantLiftWeight {N K J : ℕ} (t R : ℝ)
    (e : Fin K → Fin (N+1)) (M : ℕ) (a : Fin (N+1) → ℝ)
    (g : Fin (J+1) → Fin (N+1)) (b : ℕ) (ρ σ : ℝ)
    (i : Fin (N+1)) (c : ℝ) (x : Ambient N) (q : Ambient 1 × Ambient N) : ℂ :=
  (primaryBandMainWeight g b ρ σ ((coordinateFrequencySplit i).symm q):ℂ)*
    shiftMajorantLiftWeight t R e M a i c x q

lemma primaryShiftMajorantLiftWeight_norm_sq {N K J : ℕ} (t R : ℝ)
    (e : Fin K → Fin (N+1)) (M : ℕ) (a : Fin (N+1) → ℝ) (ha : ∀ j,0≤a j)
    (g : Fin (J+1) → Fin (N+1)) (b : ℕ) (ρ σ : ℝ)
    (i : Fin (N+1)) (c : ℝ) (x : Ambient N) (s : Ambient 1) (y : Ambient N) :
    ‖primaryShiftMajorantLiftWeight t R e M a g b ρ σ i c x (s,y)‖^2=
      (primaryBandMainWeight g b ρ σ ((coordinateFrequencySplit i).symm (s,y)))^2*
        sourceShiftMajorant (((N+1:ℕ):ℝ)/2) t R e M a
          ((coordinateFrequencySplit i).symm (s,y))*Real.exp (2*c*(s 0)^2) := by
  rw [primaryShiftMajorantLiftWeight,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,shiftMajorantLiftWeight_norm_sq t R e M a ha]
  ring

def primaryShiftMajorantCoordinateWeight {n K J b : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1) (hretain : 4*(J+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
    (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
    (ρ σ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (i : Fin ((n+K)+1)) (c : ℝ) (hc : 2*c≤1/4) (x : Ambient (n+K)) :
    CoordinateSliceWeight (n+K) where
  weight := primaryShiftMajorantLiftWeight t R e M a g b ρ σ i c x
  measurable_weight := ((Complex.continuous_ofReal.comp
    ((continuous_primaryBandMainWeight g b ρ σ).comp (coordinateFrequencySplit i).symm.continuous)).mul
      (shiftMajorantLiftWeight_continuous t R e M a ha i c x)).measurable
  bound := Real.sqrt (angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
    Real.exp (-(J:ℝ)/4-(b:ℝ)^2/8))
  bound_nonneg := Real.sqrt_nonneg _
  slice_integrable := fun s => by
    simp_rw [primaryShiftMajorantLiftWeight_norm_sq t R e M a ha]
    exact (angular_primaryMain_sourceShiftMajorant_slice (b := b) hn hK t R M hR hscale
      hd hretain e he g hg a ha S hS hsum hρ hρ' hσ i s).1.mul_const _
  slice_mass_le := fun s => by
    simp_rw [primaryShiftMajorantLiftWeight_norm_sq t R e M a ha]
    have hC : 0≤angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S :=
      mul_nonneg (angularSliceDensity_nonneg (by omega)) (primaryShiftMajorantSliceConstant_nonneg _ _ _)
    rw [integral_mul_const,Real.sq_sqrt (mul_nonneg hC (Real.exp_pos _).le)]
    have hh := mul_le_mul_of_nonneg_right
      (angular_primaryMain_sourceShiftMajorant_slice (b := b) hn hK t R M hR hscale
        hd hretain e he g hg a ha S hS hsum hρ hρ' hσ i s).2 (Real.exp_pos (2*c*(s 0)^2)).le
    apply hh.trans
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (s 0))]

theorem primaryShiftMajorantCoordinateWeight_bound {n K J b : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1) (hretain : 4*(J+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
    (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
    (ρ σ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (i : Fin ((n+K)+1)) (c : ℝ) (hc : 2*c≤1/4) (x : Ambient (n+K)) :
    (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hretain
      e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hc x).bound=
        Real.sqrt (angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S)*
          Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16) := by
  change Real.sqrt (_*Real.exp (-(J:ℝ)/4-(b:ℝ)^2/8))=_
  rw [Real.sqrt_mul (mul_nonneg (angularSliceDensity_nonneg (by omega))
    (primaryShiftMajorantSliceConstant_nonneg _ _ _)),← Real.exp_half]
  congr 2
  ring

theorem primaryShiftMajorantCoordinateLift_norm {n K J b : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1) (hretain : 4*(J+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
    (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
    (ρ σ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (i : Fin ((n+K)+1)) (c : ℝ) (hc : 2*c≤1/4) (x : Ambient (n+K)) :
    ‖(primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hretain
      e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hc x).lift i‖≤
        Real.sqrt (angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S)*
          Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16) := by
  have hh := (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hretain
    e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hc x).lift_norm_le i
  rw [primaryShiftMajorantCoordinateWeight_bound] at hh
  exact hh

theorem primaryShiftMajorantLift_actual {n K J b : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1) (hretain : 4*(J+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
    (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
    (ρ σ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (i : Fin ((n+K)+1)) (c : ℝ) (hc : 2*c≤1/4) (x : Ambient (n+K))
    (v : Lp ℂ 2 (angularFrequencyMeasure 1)) :
    ((primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hretain
      e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hc x).lift i v :
        Ambient ((n+K)+1) → ℂ)=ᵐ[angularFrequencyMeasure ((n+K)+1)] fun ξ =>
      (primaryBandMainWeight g b ρ σ ξ:ℂ)*
        shiftMajorantLiftWeight t R e M a i c x (coordinateFrequencySplit i ξ)*
          v (coordinateFrequencySplit i ξ).1 := by
  apply ((primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hretain
    e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hc x).lift_coeFn i v).trans
  exact Filter.Eventually.of_forall fun ξ => by
    change primaryShiftMajorantLiftWeight t R e M a g b ρ σ i c x (coordinateFrequencySplit i ξ)*_=_
    rw [primaryShiftMajorantLiftWeight,(coordinateFrequencySplit i).symm_apply_apply]

end HighDimPolya

end
end

/-! ## The multidimensional smooth-position commutator

The global operator is the commutator of the original signed Fourier
factorization and the coordinate multiplier.  Its transverse
lift integral is proved for all L² inputs and tests.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 8*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (i : Fin ((n+K)+1)) (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/2)
  (θ : ℝ → ℝ) (hθ : Continuous θ) (hb : ∀ s,‖θ s‖≤1)

def actualShiftSmoothCommutator
    (hglobal : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤) :
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) :=
  let f := sourceShiftMajorantSqrtL2 hK t R M hR hd e he a ha S hS hsum hglobal
  let P := (smoothHeatPositionData Ω hf).fourierProduct f f
  let Z := boundedMultiplier (angularFrequencyMeasure ((n+K)+1))
    (coordinateRealUnitClass i θ hθ hb)
  Z.comp P-P.comp Z

def actualShiftSmoothLineCommutator (y : Ambient (n+K))
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) :=
  let A := actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd
    e he a ha S hS hsum i c hsmall y
  liftedSmoothPositionCommutator A A i i (lineGaussianClass c hc)
    (lineGaussianClass c hc) (lineRealUnitClass θ hθ hb) σ

theorem actualShiftSmoothLineCommutator_eq
    (y : Ambient (n+K)) (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    actualShiftSmoothLineCommutator hn hK t R M hR hscale hd e he a ha S hS hsum
      i c hc hsmall θ hθ hb y σ=
      (boundedMultiplier (angularFrequencyMeasure ((n+K)+1))
        (coordinateRealUnitClass i θ hθ hb)).comp
          (actualShiftPositionLift hn hK t R M hR hscale hd e he a ha S hS hsum
            i c hc hsmall y σ)-
      (actualShiftPositionLift hn hK t R M hR hscale hd e he a ha S hS hsum
        i c hc hsmall y σ).comp
          (boundedMultiplier (angularFrequencyMeasure ((n+K)+1))
            (coordinateRealUnitClass i θ hθ hb)) :=
  (actualShiftMajorantCoordinateWeight hn hK t R M hR hscale hd
    e he a ha S hS hsum i c hsmall y).liftedSmoothPositionCommutator_eq_coordinate
      i θ hθ hb c hc σ

theorem actualShiftSmoothLineCommutator_inner_integrable
    (hglobal : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤)
    (u v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))) :
    Integrable (fun y : Ambient (n+K) =>
      ⟪v,actualShiftSmoothLineCommutator hn hK t R M hR hscale hd e he a ha S hS hsum
        i c hc hsmall θ hθ hb y (smoothHeatLineClass Ω hf i y) u⟫_ℂ) := by
  let Z := boundedMultiplier (angularFrequencyMeasure ((n+K)+1)) (coordinateRealUnitClass i θ hθ hb)
  have h₁ := actualShiftPositionLift_inner_integrable hn hK t R M hR hscale hd e he a ha
    S hS hsum i c hc hsmall hglobal Ω hf u (adjoint Z v)
  have h₂ := actualShiftPositionLift_inner_integrable hn hK t R M hR hscale hd e he a ha
    S hS hsum i c hc hsmall hglobal Ω hf (Z u) v
  apply (h₁.sub h₂).congr
  exact Filter.Eventually.of_forall fun y => by
    change ⟪adjoint Z v,actualShiftPositionLift hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hc hsmall y (smoothHeatLineClass Ω hf i y) u⟫_ℂ-
      ⟪v,actualShiftPositionLift hn hK t R M hR hscale hd e he a ha
        S hS hsum i c hc hsmall y (smoothHeatLineClass Ω hf i y) (Z u)⟫_ℂ=
      ⟪v,actualShiftSmoothLineCommutator hn hK t R M hR hscale hd e he a ha S hS hsum
        i c hc hsmall θ hθ hb y (smoothHeatLineClass Ω hf i y) u⟫_ℂ
    rw [actualShiftSmoothLineCommutator_eq,sub_apply,comp_apply,comp_apply,
      inner_sub_right,adjoint_inner_left Z]

theorem actualShiftSmoothCommutator_transverse_inner
    (hglobal : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤)
    (u v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))) :
    ⟪v,actualShiftSmoothCommutator hK t R M hR hd e he a ha S hS hsum i θ hθ hb
      hglobal Ω hf u⟫_ℂ=
      ∫ y : Ambient (n+K),
        ⟪v,actualShiftSmoothLineCommutator hn hK t R M hR hscale hd e he a ha S hS hsum
          i c hc hsmall θ hθ hb y (smoothHeatLineClass Ω hf i y) u⟫_ℂ := by
  let Z := boundedMultiplier (angularFrequencyMeasure ((n+K)+1)) (coordinateRealUnitClass i θ hθ hb)
  rw [actualShiftSmoothCommutator,sub_apply,comp_apply,comp_apply,inner_sub_right,
    ← adjoint_inner_left,
    actualShiftSmoothPosition_transverse_integral hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hc hsmall hglobal Ω hf,
    actualShiftSmoothPosition_transverse_integral hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hc hsmall hglobal Ω hf]
  rw [← integral_sub
    (actualShiftPositionLift_inner_integrable hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hc hsmall hglobal Ω hf u (adjoint Z v))
    (actualShiftPositionLift_inner_integrable hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hc hsmall hglobal Ω hf (Z u) v)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change ⟪adjoint Z v,actualShiftPositionLift hn hK t R M hR hscale hd e he a ha
      S hS hsum i c hc hsmall y (smoothHeatLineClass Ω hf i y) u⟫_ℂ-
      ⟪v,actualShiftPositionLift hn hK t R M hR hscale hd e he a ha
        S hS hsum i c hc hsmall y (smoothHeatLineClass Ω hf i y) (Z u)⟫_ℂ=
      ⟪v,actualShiftSmoothLineCommutator hn hK t R M hR hscale hd e he a ha S hS hsum
        i c hc hsmall θ hθ hb y (smoothHeatLineClass Ω hf i y) u⟫_ℂ
    rw [actualShiftSmoothLineCommutator_eq,sub_apply,comp_apply,comp_apply,
      inner_sub_right,adjoint_inner_left Z]

end HighDimPolya

end
end

/-! ## Primary multipliers identify the weighted Γ lifts

The equality is on the original frequency Hilbert space.  It consumes
the representatives of both lifts and the real multiplier adjoint.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primaryBandMainClass {d J : ℕ} (g : Fin (J+1) → Fin d)
    (b : ℕ) (ρ σ : ℝ) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (memLp_top_of_bound
    (Complex.continuous_ofReal.comp
      (continuous_primaryBandMainWeight g b ρ σ)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun ξ => by
      change ‖(primaryBandMainWeight g b ρ σ ξ:ℂ)‖≤1
      rw [Complex.norm_real]
      exact primaryBandMainWeight_norm_le_one g b ρ σ ξ)).toLp
        (fun ξ => (primaryBandMainWeight g b ρ σ ξ:ℂ))

theorem primaryBandMainClass_actual {d J : ℕ} (g : Fin (J+1) → Fin d)
    (b : ℕ) (ρ σ : ℝ) :
    (primaryBandMainClass g b ρ σ : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => (primaryBandMainWeight g b ρ σ ξ:ℂ) :=
  MemLp.coeFn_toLp _

def primaryBandMainMultiplier {d J : ℕ} (g : Fin (J+1) → Fin d)
    (b : ℕ) (ρ σ : ℝ) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  boundedMultiplier (angularFrequencyMeasure d) (primaryBandMainClass g b ρ σ)

theorem primaryBandMainMultiplier_adjoint {d J : ℕ} (g : Fin (J+1) → Fin d)
    (b : ℕ) (ρ σ : ℝ) :
    adjoint (primaryBandMainMultiplier g b ρ σ)=primaryBandMainMultiplier g b ρ σ :=
  boundedMultiplier_real_adjoint _ _ _ (primaryBandMainClass_actual g b ρ σ)

lemma primaryShiftWeakScale {t : ℝ} {M K : ℕ}
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) :
    8*shiftMajorantLiftExponent t M≤(K:ℝ) := by
  linarith [shiftMajorantLiftExponent_nonneg t M]

lemma primaryShiftWeakGaussian {c : ℝ} (hc : 2*c≤1/4) : 2*c≤1/2 := by
  linarith

variable {n K J b : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1) (hretain : 4*(J+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (ρ σ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
  (i : Fin ((n+K)+1)) (c : ℝ) (hc : 2*c≤1/4) (x : Ambient (n+K))

theorem primaryShiftMajorantLift_eq_multiplier :
    (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hretain
      e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hc x).lift i=
      (primaryBandMainMultiplier g b ρ σ).comp
        ((actualShiftMajorantCoordinateWeight hn hK t R M hR (primaryShiftWeakScale hscale)
          hd e he a ha S hS hsum i c (primaryShiftWeakGaussian hc) x).lift i) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [
    primaryShiftMajorantLift_actual (b := b) hn hK t R M hR hscale hd hretain e he g hg
      a ha S hS hsum ρ σ hρ hρ' hσ i c hc x v,
    boundedMultiplier_coeFn (angularFrequencyMeasure ((n+K)+1))
      (primaryBandMainClass g b ρ σ)
      ((actualShiftMajorantCoordinateWeight hn hK t R M hR (primaryShiftWeakScale hscale)
        hd e he a ha S hS hsum i c (primaryShiftWeakGaussian hc) x).lift i v),
    primaryBandMainClass_actual g b ρ σ,
    (actualShiftMajorantCoordinateWeight hn hK t R M hR (primaryShiftWeakScale hscale)
      hd e he a ha S hS hsum i c (primaryShiftWeakGaussian hc) x).lift_coeFn i v]
      with ξ hp hmul hβ hA
  change _=boundedMultiplier (angularFrequencyMeasure ((n+K)+1))
    (primaryBandMainClass g b ρ σ)
      ((actualShiftMajorantCoordinateWeight hn hK t R M hR (primaryShiftWeakScale hscale)
        hd e he a ha S hS hsum i c (primaryShiftWeakGaussian hc) x).lift i v) ξ
  rw [hp,hmul,hβ,hA]
  change _=(primaryBandMainWeight g b ρ σ ξ:ℂ)*
    (shiftMajorantLiftWeight t R e M a i c x (coordinateFrequencySplit i ξ)*
      v (coordinateFrequencySplit i ξ).1)
  ring

theorem primaryShiftMajorantLift_adjoint :
    adjoint ((primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hretain
      e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hc x).lift i)=
      (adjoint ((actualShiftMajorantCoordinateWeight hn hK t R M hR
        (primaryShiftWeakScale hscale) hd e he a ha S hS hsum i c
          (primaryShiftWeakGaussian hc) x).lift i)).comp
            (primaryBandMainMultiplier g b ρ σ) := by
  rw [primaryShiftMajorantLift_eq_multiplier,adjoint_comp,primaryBandMainMultiplier_adjoint]

theorem liftedSmoothPositionCommutator_eq_sandwich {N : ℕ}
    (A B A' B' : CoordinateSliceWeight N) (i : Fin (N+1))
    (X Y : Lp ℂ 2 (angularFrequencyMeasure (N+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure (N+1)))
    (hA : A'.lift i=X.comp (A.lift i)) (hB : B'.lift i=Y.comp (B.lift i))
    (hY : adjoint Y=Y)
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (σu : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    liftedSmoothPositionCommutator A' B' i i G F Θ σu=
      X.comp ((liftedSmoothPositionCommutator A B i i G F Θ σu).comp Y) := by
  simp only [liftedSmoothPositionCommutator,hA,hB,adjoint_comp,hY]
  apply ContinuousLinearMap.ext
  intro u
  rfl

end HighDimPolya

end
end

/-! ## Two original primary weights for complex Γ commutators

The primary lift equalities transport the transverse integral;
the complex symbol is not required to be self-adjoint.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {n K J L b m : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (hJ : 4*(J+3)≤(n+K)+1) (hL : 4*(L+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
  (h : Fin (L+1) → Fin ((n+K)+1)) (hh : Function.Injective h)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (ρ σ σ' : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  (hσ : σ=1 ∨ σ=-1) (hσ' : σ'=1 ∨ σ'=-1)
  (i : Fin ((n+K)+1)) (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)
  (Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
  (Ξ : Lp ℂ ⊤ (angularFrequencyMeasure ((n+K)+1))) (θ : ℝ → ℂ)
  (hΘ : (Θ : Ambient 1 → ℂ)=ᵐ[angularFrequencyMeasure 1] fun s => θ (s 0))
  (hΞ : (Ξ : Ambient ((n+K)+1) → ℂ)=ᵐ[angularFrequencyMeasure ((n+K)+1)]
    fun ξ => θ (ξ i))

def primaryShiftComplexSmoothCommutator
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤) :
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) :=
  (primaryBandMainMultiplier g b ρ σ).comp
    ((actualShiftComplexSmoothCommutator hK t R M hR hd e he a ha S hS hsum Ξ
      hscale Ω hf).comp (primaryBandMainMultiplier h m ρ σ'))

def primaryShiftComplexSmoothLineCommutator (y : Ambient (n+K))
    (σu : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) :=
  liftedSmoothPositionCommutator
    (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hJ e he g hg
      a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall y)
    (primaryShiftMajorantCoordinateWeight (b := m) hn hK t R M hR hscale hd hL e he h hh
      a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y) i i
    (lineGaussianClass c hc) (lineGaussianClass c hc) Θ σu

theorem primaryShiftComplexSmoothLineCommutator_eq_sandwich
    (y : Ambient (n+K)) (σu : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    primaryShiftComplexSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale hd hJ hL
      e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall Θ y σu=
      (primaryBandMainMultiplier g b ρ σ).comp
        ((actualShiftComplexSmoothLineCommutator hn hK t R M hR (primaryShiftWeakScale hscale)
          hd e he a ha S hS hsum i c hc (primaryShiftWeakGaussian hsmall) Θ y σu).comp
            (primaryBandMainMultiplier h m ρ σ')) :=
  liftedSmoothPositionCommutator_eq_sandwich _ _ _ _ i _ _
    (primaryShiftMajorantLift_eq_multiplier (b := b) hn hK t R M hR hscale hd hJ
      e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall y)
    (primaryShiftMajorantLift_eq_multiplier (b := m) hn hK t R M hR hscale hd hL
      e he h hh a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y)
    (primaryBandMainMultiplier_adjoint h m ρ σ') _ _ _ σu

include hΘ hΞ in
theorem primaryShiftComplexSmoothLineCommutator_inner_integrable
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤)
    (u v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))) :
    Integrable (fun y : Ambient (n+K) =>
      ⟪v,primaryShiftComplexSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale
        hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
        i c hc hsmall Θ y (smoothHeatLineClass Ω hf i y) u⟫_ℂ) := by
  have hi := actualShiftComplexSmoothLineCommutator_inner_integrable hn hK t R M hR
    (primaryShiftWeakScale hscale) hd e he a ha S hS hsum i c hc
    (primaryShiftWeakGaussian hsmall) Θ Ξ θ hΘ hΞ hscale Ω hf
    (primaryBandMainMultiplier h m ρ σ' u) (primaryBandMainMultiplier g b ρ σ v)
  apply hi.congr
  exact Filter.Eventually.of_forall fun y => by
    change ⟪primaryBandMainMultiplier g b ρ σ v,
      actualShiftComplexSmoothLineCommutator hn hK t R M hR (primaryShiftWeakScale hscale)
        hd e he a ha S hS hsum i c hc (primaryShiftWeakGaussian hsmall) Θ
          y (smoothHeatLineClass Ω hf i y) (primaryBandMainMultiplier h m ρ σ' u)⟫_ℂ=
      ⟪v,primaryShiftComplexSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale
        hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
        i c hc hsmall Θ y (smoothHeatLineClass Ω hf i y) u⟫_ℂ
    rw [primaryShiftComplexSmoothLineCommutator_eq_sandwich,comp_apply,comp_apply,
      ← adjoint_inner_left (primaryBandMainMultiplier g b ρ σ),primaryBandMainMultiplier_adjoint]

include hΘ hΞ in
theorem primaryShiftComplexSmoothCommutator_transverse_inner
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤)
    (u v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))) :
    ⟪v,primaryShiftComplexSmoothCommutator (b := b) (m := m) hK t R M hR hscale hd e he
      g h a ha S hS hsum ρ σ σ' Ξ Ω hf u⟫_ℂ=
      ∫ y : Ambient (n+K),
        ⟪v,primaryShiftComplexSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale
          hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
          i c hc hsmall Θ y (smoothHeatLineClass Ω hf i y) u⟫_ℂ := by
  rw [primaryShiftComplexSmoothCommutator,comp_apply,comp_apply,
    ← adjoint_inner_left (primaryBandMainMultiplier g b ρ σ),primaryBandMainMultiplier_adjoint,
    actualShiftComplexSmoothCommutator_transverse_inner hn hK t R M hR (primaryShiftWeakScale hscale)
      hd e he a ha S hS hsum i c hc (primaryShiftWeakGaussian hsmall) Θ Ξ θ hΘ hΞ hscale Ω hf]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change ⟪primaryBandMainMultiplier g b ρ σ v,
      actualShiftComplexSmoothLineCommutator hn hK t R M hR (primaryShiftWeakScale hscale)
        hd e he a ha S hS hsum i c hc (primaryShiftWeakGaussian hsmall) Θ
          y (smoothHeatLineClass Ω hf i y) (primaryBandMainMultiplier h m ρ σ' u)⟫_ℂ=
      ⟪v,primaryShiftComplexSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale
        hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
        i c hc hsmall Θ y (smoothHeatLineClass Ω hf i y) u⟫_ℂ
    rw [primaryShiftComplexSmoothLineCommutator_eq_sandwich,comp_apply,comp_apply,
      ← adjoint_inner_left (primaryBandMainMultiplier g b ρ σ),primaryBandMainMultiplier_adjoint]

end HighDimPolya

end
end

/-! ## The two-primary weighted global commutator

Its transverse identity holds for every original L² input and test.
The weighted line operator is identified by the proved lift equalities.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {n K J L b m : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (hJ : 4*(J+3)≤(n+K)+1) (hL : 4*(L+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
  (h : Fin (L+1) → Fin ((n+K)+1)) (hh : Function.Injective h)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (ρ σ σ' : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  (hσ : σ=1 ∨ σ=-1) (hσ' : σ'=1 ∨ σ'=-1)
  (i : Fin ((n+K)+1)) (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)
  (θ : ℝ → ℝ) (hθ : Continuous θ) (hb : ∀ s,‖θ s‖≤1)

def primaryShiftSmoothCommutator
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤) :
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) :=
  (primaryBandMainMultiplier g b ρ σ).comp
    ((actualShiftSmoothCommutator hK t R M hR hd e he a ha S hS hsum i θ hθ hb
      hscale Ω hf).comp (primaryBandMainMultiplier h m ρ σ'))

def primaryShiftSmoothLineCommutator (y : Ambient (n+K))
    (σu : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) :=
  liftedSmoothPositionCommutator
    (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hJ e he g hg
      a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall y)
    (primaryShiftMajorantCoordinateWeight (b := m) hn hK t R M hR hscale hd hL e he h hh
      a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y) i i
    (lineGaussianClass c hc) (lineGaussianClass c hc) (lineRealUnitClass θ hθ hb) σu

theorem primaryShiftSmoothLineCommutator_eq_sandwich
    (y : Ambient (n+K)) (σu : Lp ℂ ⊤ (volume : Measure (Ambient 1))) :
    primaryShiftSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale hd hJ hL
      e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall θ hθ hb y σu=
      (primaryBandMainMultiplier g b ρ σ).comp
        ((actualShiftSmoothLineCommutator hn hK t R M hR (primaryShiftWeakScale hscale)
          hd e he a ha S hS hsum i c hc (primaryShiftWeakGaussian hsmall) θ hθ hb y σu).comp
            (primaryBandMainMultiplier h m ρ σ')) := by
  exact liftedSmoothPositionCommutator_eq_sandwich _ _ _ _ i _ _
    (primaryShiftMajorantLift_eq_multiplier (b := b) hn hK t R M hR hscale hd hJ
      e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall y)
    (primaryShiftMajorantLift_eq_multiplier (b := m) hn hK t R M hR hscale hd hL
      e he h hh a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y)
    (primaryBandMainMultiplier_adjoint h m ρ σ') _ _ _ σu

theorem primaryShiftSmoothLineCommutator_inner_integrable
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤)
    (u v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))) :
    Integrable (fun y : Ambient (n+K) =>
      ⟪v,primaryShiftSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale
        hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
        i c hc hsmall θ hθ hb y (smoothHeatLineClass Ω hf i y) u⟫_ℂ) := by
  have hi := actualShiftSmoothLineCommutator_inner_integrable hn hK t R M hR
    (primaryShiftWeakScale hscale) hd e he a ha S hS hsum i c hc
    (primaryShiftWeakGaussian hsmall) θ hθ hb hscale Ω hf
    (primaryBandMainMultiplier h m ρ σ' u) (primaryBandMainMultiplier g b ρ σ v)
  apply hi.congr
  exact Filter.Eventually.of_forall fun y => by
    change ⟪primaryBandMainMultiplier g b ρ σ v,
      actualShiftSmoothLineCommutator hn hK t R M hR (primaryShiftWeakScale hscale)
        hd e he a ha S hS hsum i c hc (primaryShiftWeakGaussian hsmall) θ hθ hb
          y (smoothHeatLineClass Ω hf i y) (primaryBandMainMultiplier h m ρ σ' u)⟫_ℂ=
      ⟪v,primaryShiftSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale
        hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
        i c hc hsmall θ hθ hb y (smoothHeatLineClass Ω hf i y) u⟫_ℂ
    rw [primaryShiftSmoothLineCommutator_eq_sandwich,comp_apply,comp_apply,
      ← adjoint_inner_left (primaryBandMainMultiplier g b ρ σ),
      primaryBandMainMultiplier_adjoint]

theorem primaryShiftSmoothCommutator_transverse_inner
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤)
    (u v : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))) :
    ⟪v,primaryShiftSmoothCommutator (b := b) (m := m) hK t R M hR hscale hd e he
      g h a ha S hS hsum ρ σ σ' i θ hθ hb Ω hf u⟫_ℂ=
      ∫ y : Ambient (n+K),
        ⟪v,primaryShiftSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale
          hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
          i c hc hsmall θ hθ hb y (smoothHeatLineClass Ω hf i y) u⟫_ℂ := by
  rw [primaryShiftSmoothCommutator,comp_apply,comp_apply,
    ← adjoint_inner_left (primaryBandMainMultiplier g b ρ σ),
    primaryBandMainMultiplier_adjoint,
    actualShiftSmoothCommutator_transverse_inner hn hK t R M hR (primaryShiftWeakScale hscale)
      hd e he a ha S hS hsum i c hc (primaryShiftWeakGaussian hsmall) θ hθ hb hscale Ω hf]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change ⟪primaryBandMainMultiplier g b ρ σ v,
      actualShiftSmoothLineCommutator hn hK t R M hR (primaryShiftWeakScale hscale)
        hd e he a ha S hS hsum i c hc (primaryShiftWeakGaussian hsmall) θ hθ hb
          y (smoothHeatLineClass Ω hf i y) (primaryBandMainMultiplier h m ρ σ' u)⟫_ℂ=
      ⟪v,primaryShiftSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale
        hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
        i c hc hsmall θ hθ hb y (smoothHeatLineClass Ω hf i y) u⟫_ℂ
    rw [primaryShiftSmoothLineCommutator_eq_sandwich,comp_apply,comp_apply,
      ← adjoint_inner_left (primaryBandMainMultiplier g b ρ σ),
      primaryBandMainMultiplier_adjoint]

end HighDimPolya

end
end

/-! ## Threshold-independent Fourier mass for the original flat high cutoff

Only the width is fixed.  Moving the threshold translates the literal
derivative Schwartz function and changes its Fourier coefficient by a phase.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory FourierTransform
open scoped SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem flatSplitHigh_translate (b δ x : ℝ) :
    flatSplitHigh b δ x=flatSplitHigh 0 δ (x-b) := by
  unfold flatSplitHigh
  congr 1
  ring

def flatHighDerivativeSchwartz (b δ : ℝ) (hδ : 0<δ) : 𝓢(ℝ,ℂ) :=
  (hasCompactSupport_deriv_of_constant_tails
    (fun x => (flatSplitHigh b δ x:ℂ)) (b-δ) (b-δ/2) 0 1
    (fun x hx => by rw [flatSplitHigh_eq_zero hδ hx,Complex.ofReal_zero])
    (fun x hx => by rw [flatSplitHigh_eq_one hδ hx,Complex.ofReal_one])).toSchwartzMap
      (contDiff_infty_iff_deriv.mp
        (Complex.ofRealCLM.contDiff.comp (contDiff_flatSplitHigh b δ) :
          ContDiff ℝ ∞ (fun x => (flatSplitHigh b δ x:ℂ)))).2

theorem flatHighDerivativeSchwartz_hasDerivAt (b δ : ℝ) (hδ : 0<δ) (x : ℝ) :
    HasDerivAt (fun s => (flatSplitHigh b δ s:ℂ))
      (flatHighDerivativeSchwartz b δ hδ x) x :=
  ((contDiff_infty_iff_deriv.mp
    (Complex.ofRealCLM.contDiff.comp (contDiff_flatSplitHigh b δ) :
      ContDiff ℝ ∞ (fun x => (flatSplitHigh b δ x:ℂ)))).1 x).hasDerivAt

theorem flatHighDerivativeSchwartz_translate (b δ : ℝ) (hδ : 0<δ) :
    flatHighDerivativeSchwartz b δ hδ=
      (flatHighDerivativeSchwartz 0 δ hδ).compSubConstCLM ℂ b := by
  ext x
  have hid : HasDerivAt (fun y : ℝ => y-b) 1 x := by
    simpa only [id_eq] using (hasDerivAt_id x).sub_const b
  have ht := (flatHighDerivativeSchwartz_hasDerivAt 0 δ hδ (x-b)).scomp x
    hid
  simp only [one_smul] at ht
  have he : (fun y : ℝ => (flatSplitHigh 0 δ (y-b):ℂ))=
      (fun y : ℝ => (flatSplitHigh b δ y:ℂ)) := by
    funext y
    rw [flatSplitHigh_translate b δ y]
  change HasDerivAt (fun y : ℝ => (flatSplitHigh 0 δ (y-b):ℂ))
    (flatHighDerivativeSchwartz 0 δ hδ (x-b)) x at ht
  rw [he] at ht
  exact (flatHighDerivativeSchwartz_hasDerivAt b δ hδ x).unique ht

theorem schwartzFourier_translate_norm (φ : 𝓢(ℝ,ℂ)) (b w : ℝ) :
    ‖(𝓕 (φ.compSubConstCLM ℂ b)) w‖=‖(𝓕 φ) w‖ := by
  change ‖VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
    ((φ : ℝ → ℂ) ∘ (fun x => x+(-b))) w‖=
      ‖VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) (φ : ℝ → ℂ) w‖
  rw [VectorFourier.fourierIntegral_comp_add_right]
  exact Circle.norm_smul _ _

theorem lineAngularFourierCoefficient_translate_norm (φ : 𝓢(ℝ,ℂ)) (b τ : ℝ) :
    ‖lineAngularFourierCoefficient (φ.compSubConstCLM ℂ b) τ‖=
      ‖lineAngularFourierCoefficient φ τ‖ := by
  rw [lineAngularFourierCoefficient_apply,lineAngularFourierCoefficient_apply,
    norm_mul,norm_mul,schwartzFourier_translate_norm]

theorem flatHighDerivativeSchwartz_fourier_mass (b δ : ℝ) (hδ : 0<δ) :
    (∫ τ,‖lineAngularFourierCoefficient (flatHighDerivativeSchwartz b δ hδ) τ‖)=
      ∫ τ,‖lineAngularFourierCoefficient (flatHighDerivativeSchwartz 0 δ hδ) τ‖ := by
  rw [flatHighDerivativeSchwartz_translate]
  simp_rw [lineAngularFourierCoefficient_translate_norm]

end HighDimPolya

end
end

/-! ## Smooth-position trace bounds with two primary weights

The two Γ lifts supply exponential decay at both endpoints.
The width is fixed before the constant; the threshold, labels and dimensions
are all quantified after it.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Real InnerProductSpace Classical ENNReal SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem sourceShiftMajorantPrimarySmoothFlatHigh_widthUniform_traceNorm
    (t : ℝ) (M : ℕ) (S : ℝ) (hS : 0<S)
    (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4) (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ (b₀ : ℝ) (n K J L b m : ℕ) (hn : 0<n) (hK : 1≤K)
      (R : ℝ) (hR : R^2=(K:ℝ)/2)
      (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
      (hd : 4*K*(K+3)≤(n+K)+1)
      (hJ : 4*(J+3)≤(n+K)+1) (hL : 4*(L+3)≤(n+K)+1)
      (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
      (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
      (h : Fin (L+1) → Fin ((n+K)+1)) (hh : Function.Injective h)
      (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j) (hsum : ∑ j,a j≤S)
      (ρ σ σ' : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
      (hσ : σ=1 ∨ σ=-1) (hσ' : σ'=1 ∨ σ'=-1)
      (i : Fin ((n+K)+1)) (x y : Ambient (n+K))
      (σu : Lp ℂ ⊤ (volume : Measure (Ambient 1))) (u du : ℝ → ℂ)
      (hσu : (σu : Ambient 1 → ℂ)=ᵐ[volume] fun z => u (z 0))
      (hu : Integrable u) (hdu : Integrable du) (hderiv : ∀ s,HasDerivAt u (du s) s),
      extendedTraceNorm (liftedSmoothPositionCommutator
        (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hJ
          e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall x)
        (primaryShiftMajorantCoordinateWeight (b := m) hn hK t R M hR hscale hd hL
          e he h hh a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y) i i
        (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatHighClass b₀ δ) σu)≤
          ENNReal.ofReal (radialWeylDensity ((n+K)+1)*C*
            Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*(∫ s,‖du s‖)) := by
  let D := (∫ τ,‖lineAngularFourierCoefficient (flatHighDerivativeSchwartz 0 δ hδ) τ‖)*
    ‖lineGaussianL2 c hc‖*
    ‖lineGaussianL2 c hc‖
  refine ⟨((2*π)/Real.sqrt π)*primaryShiftMajorantSliceConstant t M S*D,
    by dsimp only [D]; positivity [primaryShiftMajorantSliceConstant_nonneg t M S],
    fun b₀ n K J L b m hn hK R hR hscale hd hJ hL e he g hg h hh a ha hsum
      ρ σ σ' hρ hρ' hσ hσ' i x y σu u du hσu hu hdu hderiv => ?_⟩
  have ht := liftedSmoothPositionPrimitive_traceNorm_le
    (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hJ
      e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall x)
    (primaryShiftMajorantCoordinateWeight (b := m) hn hK t R M hR hscale hd hL
      e he h hh a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y) i i
    _ _ (lineFlatHighClass b₀ δ) _ _
    (lineGaussianClass_eq_L2 c hc) (lineGaussianClass_eq_L2 c hc)
    (lineGaussianClass_coordinate_memLp_top c hc) (lineGaussianClass_coordinate_memLp_top c hc)
    (fun s => (flatSplitHigh b₀ δ s:ℂ)) (lineRealUnitClass_coeFn _ _ _)
    (flatHighDerivativeSchwartz b₀ δ hδ)
    (flatHighDerivativeSchwartz_hasDerivAt b₀ δ hδ) σu u du hσu hu hdu hderiv
  rw [flatHighDerivativeSchwartz_fourier_mass] at ht
  rw [primaryShiftMajorantCoordinateWeight_bound,primaryShiftMajorantCoordinateWeight_bound] at ht
  apply ht.trans_eq
  congr 1
  change (Real.sqrt (angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S)*
    Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16))*
      (Real.sqrt (angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S)*
        Real.exp (-(L:ℝ)/8-(m:ℝ)^2/16))*D*(∫ s,‖du s‖)=_
  have he : Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16)*
      Real.exp (-(L:ℝ)/8-(m:ℝ)^2/16)=
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16) := by
    rw [← Real.exp_add]; congr 1; ring
  have hs := Real.sq_sqrt (mul_nonneg (angularSliceDensity_nonneg (d := (n+K)+1) (by omega))
    (primaryShiftMajorantSliceConstant_nonneg t M S))
  dsimp only [angularSliceDensity] at hs ⊢
  linear_combination D*(∫ s,‖du s‖)*
    (Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16)*Real.exp (-(L:ℝ)/8-(m:ℝ)^2/16))*hs+
    (radialWeylDensity ((n+K)+1)*((2*π)/Real.sqrt π)*primaryShiftMajorantSliceConstant t M S*
      D*(∫ s,‖du s‖))*he

theorem sourceShiftMajorantPrimaryHeatFlatHigh_widthUniform_line_traceNorm
    (t : ℝ) (M : ℕ) (S : ℝ) (hS : 0<S)
    (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4) (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ (b₀ : ℝ) (n K J L b m : ℕ) (hn : 0<n) (hK : 1≤K)
      (R : ℝ) (hR : R^2=(K:ℝ)/2)
      (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
      (hd : 4*K*(K+3)≤(n+K)+1)
      (hJ : 4*(J+3)≤(n+K)+1) (hL : 4*(L+3)≤(n+K)+1)
      (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
      (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
      (h : Fin (L+1) → Fin ((n+K)+1)) (hh : Function.Injective h)
      (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j) (hsum : ∑ j,a j≤S)
      (ρ σ σ' : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
      (hσ : σ=1 ∨ σ=-1) (hσ' : σ'=1 ∨ σ'=-1)
      (i : Fin ((n+K)+1))
      (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
      ∀ᵐ y ∂volume,
      extendedTraceNorm (liftedSmoothPositionCommutator
        (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hJ
          e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall y)
        (primaryShiftMajorantCoordinateWeight (b := m) hn hK t R M hR hscale hd hL
          e he h hh a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y) i i
        (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatHighClass b₀ δ)
        (smoothHeatLineClass Ω hf i y))≤
          ENNReal.ofReal (radialWeylDensity ((n+K)+1)*C*
            Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*
              (∫ s,‖smoothHeatLineDerivative Ω i y s‖)) := by
  obtain ⟨C,hC,hbound⟩ := sourceShiftMajorantPrimarySmoothFlatHigh_widthUniform_traceNorm
    t M S hS c hc hsmall δ hδ
  refine ⟨C,hC,fun b₀ n K J L b m hn hK R hR hscale hd hJ hL e he g hg h hh a ha hsum
    ρ σ σ' hρ hρ' hσ hσ' i Ω hs hf => ?_⟩
  filter_upwards [smoothHeatLine_integrable_ae hs hf i] with y hy
  exact hbound b₀ n K J L b m hn hK R hR hscale hd hJ hL e he g hg h hh a ha hsum
    ρ σ σ' hρ hρ' hσ hσ' i y y (smoothHeatLineClass Ω hf i y) _ _
    (smoothHeatLineClass_actual Ω hf i y) hy.1 hy.2 (smoothHeatLine_hasDerivAt hf i y)

/-- The earlier fixed-threshold interface, now a specialization of the uniform result. -/
theorem sourceShiftMajorantPrimarySmoothFlatHigh_uniform_traceNorm
    (t : ℝ) (M : ℕ) (S : ℝ) (hS : 0<S)
    (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4) (b₀ δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ (n K J L b m : ℕ) (hn : 0<n) (hK : 1≤K)
      (R : ℝ) (hR : R^2=(K:ℝ)/2)
      (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
      (hd : 4*K*(K+3)≤(n+K)+1)
      (hJ : 4*(J+3)≤(n+K)+1) (hL : 4*(L+3)≤(n+K)+1)
      (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
      (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
      (h : Fin (L+1) → Fin ((n+K)+1)) (hh : Function.Injective h)
      (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j) (hsum : ∑ j,a j≤S)
      (ρ σ σ' : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
      (hσ : σ=1 ∨ σ=-1) (hσ' : σ'=1 ∨ σ'=-1)
      (i : Fin ((n+K)+1)) (x y : Ambient (n+K))
      (σu : Lp ℂ ⊤ (volume : Measure (Ambient 1))) (u du : ℝ → ℂ)
      (hσu : (σu : Ambient 1 → ℂ)=ᵐ[volume] fun z => u (z 0))
      (hu : Integrable u) (hdu : Integrable du) (hderiv : ∀ s,HasDerivAt u (du s) s),
      extendedTraceNorm (liftedSmoothPositionCommutator
        (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hJ
          e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall x)
        (primaryShiftMajorantCoordinateWeight (b := m) hn hK t R M hR hscale hd hL
          e he h hh a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y) i i
        (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatHighClass b₀ δ) σu)≤
          ENNReal.ofReal (radialWeylDensity ((n+K)+1)*C*
            Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*(∫ s,‖du s‖)) := by
  obtain ⟨C,hC,hbound⟩ := sourceShiftMajorantPrimarySmoothFlatHigh_widthUniform_traceNorm
    t M S hS c hc hsmall δ hδ
  exact ⟨C,hC,hbound b₀⟩

theorem sourceShiftMajorantPrimaryHeatFlatHigh_line_traceNorm
    (t : ℝ) (M : ℕ) (S : ℝ) (hS : 0<S)
    (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4) (b₀ δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ (n K J L b m : ℕ) (hn : 0<n) (hK : 1≤K)
      (R : ℝ) (hR : R^2=(K:ℝ)/2)
      (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
      (hd : 4*K*(K+3)≤(n+K)+1)
      (hJ : 4*(J+3)≤(n+K)+1) (hL : 4*(L+3)≤(n+K)+1)
      (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
      (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
      (h : Fin (L+1) → Fin ((n+K)+1)) (hh : Function.Injective h)
      (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j) (hsum : ∑ j,a j≤S)
      (ρ σ σ' : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
      (hσ : σ=1 ∨ σ=-1) (hσ' : σ'=1 ∨ σ'=-1)
      (i : Fin ((n+K)+1))
      (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
      ∀ᵐ y ∂volume,
      extendedTraceNorm (liftedSmoothPositionCommutator
        (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hJ
          e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall y)
        (primaryShiftMajorantCoordinateWeight (b := m) hn hK t R M hR hscale hd hL
          e he h hh a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y) i i
        (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatHighClass b₀ δ)
        (smoothHeatLineClass Ω hf i y))≤
          ENNReal.ofReal (radialWeylDensity ((n+K)+1)*C*
            Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*
              (∫ s,‖smoothHeatLineDerivative Ω i y s‖)) := by
  obtain ⟨C,hC,hbound⟩ := sourceShiftMajorantPrimaryHeatFlatHigh_widthUniform_line_traceNorm
    t M S hS c hc hsmall δ hδ
  exact ⟨C,hC,hbound b₀⟩

end HighDimPolya

end
end

/-! ## Global two-primary Γ trace bounds

Finite orthonormal tests consume the proved transverse identity and
the heat-line trace bound.  No trace-class integral is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem sourceShiftMajorantPrimaryHeatFlatHigh_widthUniform_global_traceNorm
    (t : ℝ) (M : ℕ) (S : ℝ) (hS : 0<S)
    (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4) (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ (b₀ : ℝ) (n K J L b m : ℕ) (_hn : 0<n) (hK : 1≤K)
      (R : ℝ) (hR : R^2=(K:ℝ)/2)
      (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
      (hd : 4*K*(K+3)≤(n+K)+1)
      (_hJ : 4*(J+3)≤(n+K)+1) (_hL : 4*(L+3)≤(n+K)+1)
      (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
      (g : Fin (J+1) → Fin ((n+K)+1)) (_hg : Function.Injective g)
      (h : Fin (L+1) → Fin ((n+K)+1)) (_hh : Function.Injective h)
      (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j) (hsum : ∑ j,a j≤S)
      (ρ σ σ' : ℝ) (_hρ : 0<ρ) (_hρ' : ρ<1/200)
      (_hσ : σ=1 ∨ σ=-1) (_hσ' : σ'=1 ∨ σ'=-1)
      (i : Fin ((n+K)+1))
      (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
      extendedTraceNorm (primaryShiftSmoothCommutator (b := b) (m := m)
        hK t R M hR hscale hd e he g h a ha S hS hsum ρ σ σ' i
        (flatSplitHigh b₀ δ) (contDiff_flatSplitHigh b₀ δ (n := 0)).continuous
          (flatSplitHigh_norm_le_one b₀ δ) Ω hf)≤
        ENNReal.ofReal (radialWeylDensity ((n+K)+1)*C*
          Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*
            (∫ x,|smoothHeatGradient Ω x i|)) := by
  obtain ⟨C,hC,hbound⟩ := sourceShiftMajorantPrimaryHeatFlatHigh_widthUniform_line_traceNorm
    t M S hS c hc hsmall δ hδ
  refine ⟨C,hC,fun b₀ n K J L b m hn hK R hR hscale hd hJ hL e he g hg h hh a ha hsum
    ρ σ σ' hρ hρ' hσ hσ' i Ω hs hf => ?_⟩
  let T := primaryShiftSmoothCommutator (b := b) (m := m)
    hK t R M hR hscale hd e he g h a ha S hS hsum ρ σ σ' i
      (flatSplitHigh b₀ δ) (contDiff_flatSplitHigh b₀ δ (n := 0)).continuous
        (flatSplitHigh_norm_le_one b₀ δ) Ω hf
  let D := fun y : Ambient (n+K) =>
    primaryShiftSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale
      hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
        (flatSplitHigh b₀ δ) (contDiff_flatSplitHigh b₀ δ (n := 0)).continuous
          (flatSplitHigh_norm_le_one b₀ δ) y (smoothHeatLineClass Ω hf i y)
  let B := fun y : Ambient (n+K) =>
    radialWeylDensity ((n+K)+1)*C*
      Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*
        (∫ s,‖smoothHeatLineDerivative Ω i y s‖)
  have hB : ∀ y,0≤B y := fun y => by
    dsimp only [B]
    positivity [radialWeylDensity_pos (d := (n+K)+1) (by omega)]
  have hBi : Integrable B :=
    (smoothHeatLineDerivative_joint_integrable hs hf i).norm.integral_prod_right.const_mul _
  have htrace := hbound b₀ n K J L b m hn hK R hR hscale hd hJ hL e he g hg h hh a ha hsum
    ρ σ σ' hρ hρ' hσ hσ' i Ω hs hf
  change ∀ᵐ y ∂volume,extendedTraceNorm (D y)≤ENNReal.ofReal (B y) at htrace
  have hidentity (u v) : ⟪v,T u⟫_ℂ=∫ y,⟪v,D y u⟫_ℂ :=
    primaryShiftSmoothCommutator_transverse_inner (b := b) (m := m) hn hK t R M hR hscale
      hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
        (flatSplitHigh b₀ δ) (contDiff_flatSplitHigh b₀ δ (n := 0)).continuous
          (flatSplitHigh_norm_le_one b₀ δ) Ω hf u v
  have hint (u v) : Integrable (fun y => ⟪v,D y u⟫_ℂ) :=
    primaryShiftSmoothLineCommutator_inner_integrable (b := b) (m := m) hn hK t R M hR hscale
      hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
        (flatSplitHigh b₀ δ) (contDiff_flatSplitHigh b₀ δ (n := 0)).continuous
          (flatSplitHigh_norm_le_one b₀ δ) Ω hf u v
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro k v hv w hw
  apply ENNReal.ofReal_le_ofReal
  have hfinite : ∀ᵐ y ∂volume,(∑ r : Fin k,‖⟪w r,D y (v r)⟫_ℂ‖)≤B y := by
    filter_upwards [htrace] with y hy
    have ht := (finite_orthonormal_trace_le (D y) hv hw).trans hy
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    change (ENNReal.ofReal (∑ r : Fin k,‖⟪w r,D y (v r)⟫_ℂ‖)).toReal≤
      (ENNReal.ofReal (B y)).toReal at hr
    simpa only [ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun _ _ => norm_nonneg _),ENNReal.toReal_ofReal (hB y)] using hr
  calc
    (∑ r : Fin k,‖⟪w r,T (v r)⟫_ℂ‖)
      ≤∑ r : Fin k,∫ y,‖⟪w r,D y (v r)⟫_ℂ‖ := by
        apply Finset.sum_le_sum
        intro r _
        rw [hidentity]
        exact norm_integral_le_integral_norm _
    _=∫ y,∑ r : Fin k,‖⟪w r,D y (v r)⟫_ℂ‖ := by
        rw [integral_finsetSum _ (fun r _ => (hint (v r) (w r)).norm)]
    _≤∫ y,B y :=
        integral_mono_ae (integrable_finsetSum _ (fun r _ => (hint (v r) (w r)).norm))
          hBi hfinite
    _=radialWeylDensity ((n+K)+1)*C*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*
          (∫ x,|smoothHeatGradient Ω x i|) := by
        dsimp only [B]
        rw [integral_const_mul,smoothHeatLineDerivative_L1_identity hs hf i]

end HighDimPolya

end
end

/-! ## Two arbitrary bounded endpoints in the primary trace bound

The displayed constant depends only on the fixed analytic parameters.
The threshold, dimension, labels and endpoint functions occur afterwards.
The global result is proved by finite orthonormal tests of the actual
weak transverse integral.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primarySmoothTraceConstant (t : ℝ) (M : ℕ) (S c δ : ℝ)
    (hc : 0<c) (hδ : 0<δ) : ℝ :=
  ((2*Real.pi)/Real.sqrt Real.pi)*primaryShiftMajorantSliceConstant t M S*
    ((∫ τ,‖lineAngularFourierCoefficient (flatHighDerivativeSchwartz 0 δ hδ) τ‖)*
      ‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖)

lemma primarySmoothTraceConstant_nonneg (t : ℝ) (M : ℕ) (S c δ : ℝ)
    (hc : 0<c) (hδ : 0<δ) : 0 ≤ primarySmoothTraceConstant t M S c δ hc hδ := by
  unfold primarySmoothTraceConstant
  positivity [primaryShiftMajorantSliceConstant_nonneg t M S]

variable {n K J L b m : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (hJ : 4*(J+3)≤(n+K)+1) (hL : 4*(L+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
  (h : Fin (L+1) → Fin ((n+K)+1)) (hh : Function.Injective h)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (ρ σ σ' : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  (hσ : σ=1 ∨ σ=-1) (hσ' : σ'=1 ∨ σ'=-1)
  (i : Fin ((n+K)+1)) (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)

theorem primarySmoothLine_masked_traceNorm
    (b₀ δ : ℝ) (hδ : 0<δ) (x y : Ambient (n+K))
    (φ ψ : EndpointUnitMask ((n+K)+1))
    (σu : Lp ℂ ⊤ (volume : Measure (Ambient 1))) (u du : ℝ → ℂ)
    (hσu : (σu : Ambient 1 → ℂ)=ᵐ[volume] fun z => u (z 0))
    (hu : Integrable u) (hdu : Integrable du) (hderiv : ∀ s,HasDerivAt u (du s) s) :
    extendedTraceNorm (φ.multiplier.comp
      ((liftedSmoothPositionCommutator
        (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hJ
          e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall x)
        (primaryShiftMajorantCoordinateWeight (b := m) hn hK t R M hR hscale hd hL
          e he h hh a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y) i i
        (lineGaussianClass c hc) (lineGaussianClass c hc) (lineFlatHighClass b₀ δ) σu).comp
          (adjoint ψ.multiplier))) ≤
      ENNReal.ofReal (radialWeylDensity ((n+K)+1)*primarySmoothTraceConstant t M S c δ hc hδ*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*(∫ s,‖du s‖)) := by
  have ht := liftedSmoothPositionPrimitive_masked_traceNorm_le
    (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hJ
      e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall x)
    (primaryShiftMajorantCoordinateWeight (b := m) hn hK t R M hR hscale hd hL
      e he h hh a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y) i i φ ψ
    _ _ (lineFlatHighClass b₀ δ) _ _
    (lineGaussianClass_eq_L2 c hc) (lineGaussianClass_eq_L2 c hc)
    (lineGaussianClass_coordinate_memLp_top c hc) (lineGaussianClass_coordinate_memLp_top c hc)
    (fun s => (flatSplitHigh b₀ δ s:ℂ)) (lineRealUnitClass_coeFn _ _ _)
    (flatHighDerivativeSchwartz b₀ δ hδ)
    (flatHighDerivativeSchwartz_hasDerivAt b₀ δ hδ) σu u du hσu hu hdu hderiv
  rw [flatHighDerivativeSchwartz_fourier_mass] at ht
  rw [primaryShiftMajorantCoordinateWeight_bound,primaryShiftMajorantCoordinateWeight_bound] at ht
  apply ht.trans_eq
  congr 1
  let D := (∫ τ,‖lineAngularFourierCoefficient (flatHighDerivativeSchwartz 0 δ hδ) τ‖)*
    ‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖
  change (Real.sqrt (angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S)*
    Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16))*
      (Real.sqrt (angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S)*
        Real.exp (-(L:ℝ)/8-(m:ℝ)^2/16))*D*(∫ s,‖du s‖)=_
  have he : Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16)*Real.exp (-(L:ℝ)/8-(m:ℝ)^2/16)=
      Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16) := by
    rw [← Real.exp_add]; congr 1; ring
  have hs := Real.sq_sqrt (mul_nonneg (angularSliceDensity_nonneg (d := (n+K)+1) (by omega))
    (primaryShiftMajorantSliceConstant_nonneg t M S))
  change _=radialWeylDensity ((n+K)+1)*
    (((2*Real.pi)/Real.sqrt Real.pi)*primaryShiftMajorantSliceConstant t M S*D)*
      Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*(∫ s,‖du s‖)
  dsimp only [angularSliceDensity] at hs ⊢
  linear_combination D*(∫ s,‖du s‖)*
    (Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16)*Real.exp (-(L:ℝ)/8-(m:ℝ)^2/16))*hs+
    (radialWeylDensity ((n+K)+1)*((2*Real.pi)/Real.sqrt Real.pi)*
      primaryShiftMajorantSliceConstant t M S*D*(∫ s,‖du s‖))*he

def primaryShiftMaskedSmoothCommutator
    (φ ψ : EndpointUnitMask ((n+K)+1)) (θ : ℝ → ℝ)
    (hθ : Continuous θ) (hb : ∀ s,‖θ s‖≤1)
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤) :
    Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) :=
  φ.multiplier.comp ((primaryShiftSmoothCommutator (b := b) (m := m) hK t R M hR hscale hd
    e he g h a ha S hS hsum ρ σ σ' i θ hθ hb Ω hf).comp (adjoint ψ.multiplier))

theorem primaryHeatLine_masked_traceNorm (b₀ δ : ℝ) (hδ : 0<δ)
    (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    ∀ᵐ y ∂volume,
    extendedTraceNorm (φ.multiplier.comp
      ((primaryShiftSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale
        hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
          (flatSplitHigh b₀ δ) (contDiff_flatSplitHigh b₀ δ (n := 0)).continuous
            (flatSplitHigh_norm_le_one b₀ δ) y (smoothHeatLineClass Ω hf i y)).comp
              (adjoint ψ.multiplier))) ≤
      ENNReal.ofReal (radialWeylDensity ((n+K)+1)*primarySmoothTraceConstant t M S c δ hc hδ*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*
          (∫ s,‖smoothHeatLineDerivative Ω i y s‖)) := by
  filter_upwards [smoothHeatLine_integrable_ae hs hf i] with y hy
  exact primarySmoothLine_masked_traceNorm (b := b) (m := m) hn hK t R M hR hscale hd hJ hL
    e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall b₀ δ hδ
    y y φ ψ (smoothHeatLineClass Ω hf i y) _ _ (smoothHeatLineClass_actual Ω hf i y)
    hy.1 hy.2 (smoothHeatLine_hasDerivAt hf i y)

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryShiftMaskedSmoothCommutator_global_traceNorm (b₀ δ : ℝ) (hδ : 0<δ)
    (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    extendedTraceNorm (primaryShiftMaskedSmoothCommutator (b := b) (m := m) hK t R M hR
      hscale hd e he g h a ha S hS hsum ρ σ σ' i φ ψ (flatSplitHigh b₀ δ)
        (contDiff_flatSplitHigh b₀ δ (n := 0)).continuous (flatSplitHigh_norm_le_one b₀ δ) Ω hf) ≤
      ENNReal.ofReal (radialWeylDensity ((n+K)+1)*primarySmoothTraceConstant t M S c δ hc hδ*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*
          (∫ x,|smoothHeatGradient Ω x i|)) := by
  let T := primaryShiftMaskedSmoothCommutator (b := b) (m := m) hK t R M hR
    hscale hd e he g h a ha S hS hsum ρ σ σ' i φ ψ (flatSplitHigh b₀ δ)
      (contDiff_flatSplitHigh b₀ δ (n := 0)).continuous (flatSplitHigh_norm_le_one b₀ δ) Ω hf
  let D := fun y : Ambient (n+K) => φ.multiplier.comp
    ((primaryShiftSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale hd hJ hL
      e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall (flatSplitHigh b₀ δ)
        (contDiff_flatSplitHigh b₀ δ (n := 0)).continuous (flatSplitHigh_norm_le_one b₀ δ)
          y (smoothHeatLineClass Ω hf i y)).comp (adjoint ψ.multiplier))
  let C := radialWeylDensity ((n+K)+1)*primarySmoothTraceConstant t M S c δ hc hδ*
    Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity [radialWeylDensity_pos (d := (n+K)+1) (by omega),
      primarySmoothTraceConstant_nonneg t M S c δ hc hδ]
  let B := fun y : Ambient (n+K) => C*(∫ s,‖smoothHeatLineDerivative Ω i y s‖)
  have hB : ∀ y,0 ≤ B y := fun y => mul_nonneg hC (integral_nonneg fun _ => norm_nonneg _)
  have hBi : Integrable B :=
    (smoothHeatLineDerivative_joint_integrable hs hf i).norm.integral_prod_right.const_mul _
  have htrace := primaryHeatLine_masked_traceNorm (b := b) (m := m) hn hK t R M hR hscale
    hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
    b₀ δ hδ φ ψ Ω hs hf
  change ∀ᵐ y ∂volume,extendedTraceNorm (D y) ≤ ENNReal.ofReal (B y) at htrace
  have hidentity (u v) : ⟪v,T u⟫_ℂ=∫ y,⟪v,D y u⟫_ℂ := by
    dsimp only [T,D,primaryShiftMaskedSmoothCommutator,comp_apply]
    rw [← adjoint_inner_left φ.multiplier,
      primaryShiftSmoothCommutator_transverse_inner (b := b) (m := m) hn hK t R M hR hscale
        hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      dsimp only
      rw [adjoint_inner_left]
  have hint (u v) : Integrable (fun y => ⟪v,D y u⟫_ℂ) := by
    have hi := primaryShiftSmoothLineCommutator_inner_integrable (b := b) (m := m) hn hK t R M
      hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
      (flatSplitHigh b₀ δ) (contDiff_flatSplitHigh b₀ δ (n := 0)).continuous
        (flatSplitHigh_norm_le_one b₀ δ) Ω hf (adjoint ψ.multiplier u) (adjoint φ.multiplier v)
    apply hi.congr
    exact Filter.Eventually.of_forall fun y => by
      dsimp only [D,comp_apply]
      rw [adjoint_inner_left]
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro k v hv w hw
  apply ENNReal.ofReal_le_ofReal
  have hfinite : ∀ᵐ y ∂volume,(∑ r : Fin k,‖⟪w r,D y (v r)⟫_ℂ‖) ≤ B y := by
    filter_upwards [htrace] with y hy
    have ht := (finite_orthonormal_trace_le (D y) hv hw).trans hy
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    change (ENNReal.ofReal (∑ r : Fin k,‖⟪w r,D y (v r)⟫_ℂ‖)).toReal ≤
      (ENNReal.ofReal (B y)).toReal at hr
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      ENNReal.toReal_ofReal (hB y)] using hr
  calc
    (∑ r : Fin k,‖⟪w r,T (v r)⟫_ℂ‖) ≤ ∑ r : Fin k,∫ y,‖⟪w r,D y (v r)⟫_ℂ‖ := by
      apply Finset.sum_le_sum
      intro r _
      rw [hidentity]
      exact norm_integral_le_integral_norm _
    _=∫ y,∑ r : Fin k,‖⟪w r,D y (v r)⟫_ℂ‖ := by
      rw [integral_finsetSum _ (fun r _ => (hint (v r) (w r)).norm)]
    _ ≤ ∫ y,B y := integral_mono_ae
      (integrable_finsetSum _ (fun r _ => (hint (v r) (w r)).norm)) hBi hfinite
    _=_ := by
      dsimp only [B]
      rw [integral_const_mul,smoothHeatLineDerivative_L1_identity hs hf i]

end HighDimPolya

end
end

/-! ## Primary trace bound with a proved Schwartz derivative

The derivative Fourier mass is displayed explicitly. This interface is
used by the rotation entries, rather than by an assumed trace
or averaging estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primaryPrimitiveTraceConstant (t : ℝ) (M : ℕ) (S c : ℝ)
    (hc : 0<c) (f : 𝓢(ℝ,ℂ)) : ℝ :=
  ((2*Real.pi)/Real.sqrt Real.pi)*primaryShiftMajorantSliceConstant t M S*
    ((∫ τ,‖lineAngularFourierCoefficient f τ‖)*
      ‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖)

lemma primaryPrimitiveTraceConstant_nonneg (t : ℝ) (M : ℕ) (S c : ℝ)
    (hc : 0<c) (f : 𝓢(ℝ,ℂ)) : 0 ≤ primaryPrimitiveTraceConstant t M S c hc f := by
  unfold primaryPrimitiveTraceConstant
  positivity [primaryShiftMajorantSliceConstant_nonneg t M S]

variable {n K J L b m : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
  (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+3)≤(n+K)+1)
  (hJ : 4*(J+3)≤(n+K)+1) (hL : 4*(L+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (g : Fin (J+1) → Fin ((n+K)+1)) (hg : Function.Injective g)
  (h : Fin (L+1) → Fin ((n+K)+1)) (hh : Function.Injective h)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ j,0≤a j)
  (S : ℝ) (hS : 0<S) (hsum : ∑ j,a j≤S)
  (ρ σ σ' : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  (hσ : σ=1 ∨ σ=-1) (hσ' : σ'=1 ∨ σ'=-1)
  (i : Fin ((n+K)+1)) (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)
  (θ : ℝ → ℝ) (hθ : Continuous θ) (hb : ∀ s,‖θ s‖≤1)
  (f : 𝓢(ℝ,ℂ)) (hderivθ : ∀ s,HasDerivAt (fun x => (θ x:ℂ)) (f s) s)

include hderivθ in
theorem primaryPrimitiveLine_masked_traceNorm
    (x y : Ambient (n+K)) (φ ψ : EndpointUnitMask ((n+K)+1))
    (σu : Lp ℂ ⊤ (volume : Measure (Ambient 1))) (u du : ℝ → ℂ)
    (hσu : (σu : Ambient 1 → ℂ)=ᵐ[volume] fun z => u (z 0))
    (hu : Integrable u) (hdu : Integrable du) (hderiv : ∀ s,HasDerivAt u (du s) s) :
    extendedTraceNorm (φ.multiplier.comp
      ((liftedSmoothPositionCommutator
        (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hJ
          e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall x)
        (primaryShiftMajorantCoordinateWeight (b := m) hn hK t R M hR hscale hd hL
          e he h hh a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y) i i
        (lineGaussianClass c hc) (lineGaussianClass c hc) (lineRealUnitClass θ hθ hb) σu).comp
          (adjoint ψ.multiplier))) ≤
      ENNReal.ofReal (radialWeylDensity ((n+K)+1)*primaryPrimitiveTraceConstant t M S c hc f*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*(∫ s,‖du s‖)) := by
  have ht := liftedSmoothPositionPrimitive_masked_traceNorm_le
    (primaryShiftMajorantCoordinateWeight (b := b) hn hK t R M hR hscale hd hJ
      e he g hg a ha S hS hsum ρ σ hρ hρ' hσ i c hsmall x)
    (primaryShiftMajorantCoordinateWeight (b := m) hn hK t R M hR hscale hd hL
      e he h hh a ha S hS hsum ρ σ' hρ hρ' hσ' i c hsmall y) i i φ ψ
    _ _ (lineRealUnitClass θ hθ hb) _ _
    (lineGaussianClass_eq_L2 c hc) (lineGaussianClass_eq_L2 c hc)
    (lineGaussianClass_coordinate_memLp_top c hc) (lineGaussianClass_coordinate_memLp_top c hc)
    (fun s => (θ s:ℂ)) (lineRealUnitClass_coeFn θ hθ hb)
    f hderivθ σu u du hσu hu hdu hderiv
  rw [primaryShiftMajorantCoordinateWeight_bound,primaryShiftMajorantCoordinateWeight_bound] at ht
  apply ht.trans_eq
  congr 1
  let D := (∫ τ,‖lineAngularFourierCoefficient f τ‖)*‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖
  change (Real.sqrt (angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S)*
    Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16))*
      (Real.sqrt (angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S)*
        Real.exp (-(L:ℝ)/8-(m:ℝ)^2/16))*D*(∫ s,‖du s‖)=_
  have hexp : Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16)*Real.exp (-(L:ℝ)/8-(m:ℝ)^2/16)=
      Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16) := by
    rw [← Real.exp_add]; congr 1; ring
  have hs := Real.sq_sqrt (mul_nonneg (angularSliceDensity_nonneg (d := (n+K)+1) (by omega))
    (primaryShiftMajorantSliceConstant_nonneg t M S))
  change _=radialWeylDensity ((n+K)+1)*
    (((2*Real.pi)/Real.sqrt Real.pi)*primaryShiftMajorantSliceConstant t M S*D)*
      Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*(∫ s,‖du s‖)
  dsimp only [angularSliceDensity] at hs ⊢
  linear_combination D*(∫ s,‖du s‖)*
    (Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16)*Real.exp (-(L:ℝ)/8-(m:ℝ)^2/16))*hs+
    (radialWeylDensity ((n+K)+1)*((2*Real.pi)/Real.sqrt Real.pi)*
      primaryShiftMajorantSliceConstant t M S*D*(∫ s,‖du s‖))*hexp

include hderivθ in
theorem primaryPrimitiveHeatLine_masked_traceNorm
    (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    ∀ᵐ y ∂volume,
    extendedTraceNorm (φ.multiplier.comp
      ((primaryShiftSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale
        hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
          θ hθ hb y (smoothHeatLineClass Ω hf i y)).comp (adjoint ψ.multiplier))) ≤
      ENNReal.ofReal (radialWeylDensity ((n+K)+1)*primaryPrimitiveTraceConstant t M S c hc f*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*
          (∫ s,‖smoothHeatLineDerivative Ω i y s‖)) := by
  filter_upwards [smoothHeatLine_integrable_ae hs hf i] with y hy
  exact primaryPrimitiveLine_masked_traceNorm (b := b) (m := m) hn hK t R M hR hscale hd hJ hL
    e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall θ hθ hb f hderivθ
    y y φ ψ (smoothHeatLineClass Ω hf i y) _ _ (smoothHeatLineClass_actual Ω hf i y)
    hy.1 hy.2 (smoothHeatLine_hasDerivAt hf i y)

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall hderivθ in
theorem primaryShiftPrimitive_global_traceNorm
    (φ ψ : EndpointUnitMask ((n+K)+1))
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hf : volume Ω<⊤) :
    extendedTraceNorm (primaryShiftMaskedSmoothCommutator (b := b) (m := m) hK t R M hR
      hscale hd e he g h a ha S hS hsum ρ σ σ' i φ ψ θ hθ hb Ω hf) ≤
      ENNReal.ofReal (radialWeylDensity ((n+K)+1)*primaryPrimitiveTraceConstant t M S c hc f*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)*
          (∫ x,|smoothHeatGradient Ω x i|)) := by
  let T := primaryShiftMaskedSmoothCommutator (b := b) (m := m) hK t R M hR
    hscale hd e he g h a ha S hS hsum ρ σ σ' i φ ψ θ hθ hb Ω hf
  let D := fun y : Ambient (n+K) => φ.multiplier.comp
    ((primaryShiftSmoothLineCommutator (b := b) (m := m) hn hK t R M hR hscale hd hJ hL
      e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall θ hθ hb
        y (smoothHeatLineClass Ω hf i y)).comp (adjoint ψ.multiplier))
  let C := radialWeylDensity ((n+K)+1)*primaryPrimitiveTraceConstant t M S c hc f*
    Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity [radialWeylDensity_pos (d := (n+K)+1) (by omega),
      primaryPrimitiveTraceConstant_nonneg t M S c hc f]
  let B := fun y : Ambient (n+K) => C*(∫ s,‖smoothHeatLineDerivative Ω i y s‖)
  have hB : ∀ y,0 ≤ B y := fun y => mul_nonneg hC (integral_nonneg fun _ => norm_nonneg _)
  have hBi : Integrable B :=
    (smoothHeatLineDerivative_joint_integrable hs hf i).norm.integral_prod_right.const_mul _
  have htrace := primaryPrimitiveHeatLine_masked_traceNorm (b := b) (m := m) hn hK t R M hR hscale
    hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
    θ hθ hb f hderivθ φ ψ Ω hs hf
  change ∀ᵐ y ∂volume,extendedTraceNorm (D y) ≤ ENNReal.ofReal (B y) at htrace
  have hidentity (u v) : ⟪v,T u⟫_ℂ=∫ y,⟪v,D y u⟫_ℂ := by
    dsimp only [T,D,primaryShiftMaskedSmoothCommutator,comp_apply]
    rw [← adjoint_inner_left φ.multiplier,
      primaryShiftSmoothCommutator_transverse_inner (b := b) (m := m) hn hK t R M hR hscale
        hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      dsimp only
      rw [adjoint_inner_left]
  have hint (u v) : Integrable (fun y => ⟪v,D y u⟫_ℂ) := by
    have hi := primaryShiftSmoothLineCommutator_inner_integrable (b := b) (m := m) hn hK t R M
      hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' i c hc hsmall
      θ hθ hb Ω hf (adjoint ψ.multiplier u) (adjoint φ.multiplier v)
    apply hi.congr
    exact Filter.Eventually.of_forall fun y => by
      dsimp only [D,comp_apply]
      rw [adjoint_inner_left]
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro k v hv w hw
  apply ENNReal.ofReal_le_ofReal
  have hfinite : ∀ᵐ y ∂volume,(∑ r : Fin k,‖⟪w r,D y (v r)⟫_ℂ‖) ≤ B y := by
    filter_upwards [htrace] with y hy
    have ht := (finite_orthonormal_trace_le (D y) hv hw).trans hy
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    change (ENNReal.ofReal (∑ r : Fin k,‖⟪w r,D y (v r)⟫_ℂ‖)).toReal ≤
      (ENNReal.ofReal (B y)).toReal at hr
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      ENNReal.toReal_ofReal (hB y)] using hr
  calc
    (∑ r : Fin k,‖⟪w r,T (v r)⟫_ℂ‖) ≤ ∑ r : Fin k,∫ y,‖⟪w r,D y (v r)⟫_ℂ‖ := by
      apply Finset.sum_le_sum
      intro r _
      rw [hidentity]
      exact norm_integral_le_integral_norm _
    _=∫ y,∑ r : Fin k,‖⟪w r,D y (v r)⟫_ℂ‖ := by
      rw [integral_finsetSum _ (fun r _ => (hint (v r) (w r)).norm)]
    _ ≤ ∫ y,B y := integral_mono_ae
      (integrable_finsetSum _ (fun r _ => (hint (v r) (w r)).norm)) hBi hfinite
    _=_ := by
      dsimp only [B]
      rw [integral_const_mul,smoothHeatLineDerivative_L1_identity hs hf i]

end HighDimPolya

end
end
