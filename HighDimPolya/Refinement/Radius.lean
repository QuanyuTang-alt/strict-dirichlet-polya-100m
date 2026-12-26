/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Refinement.Cells
import Mathlib.Tactic

/-! # Retained radii and angular estimates -/

/-! ## Retained Shift Envelope -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Real InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def retainedFrameComplement {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) (i : Fin n) : Fin (n+K) :=
  retainedFramePermutation e he (Fin.castAdd K i)

lemma retainedFrameSplit_snd {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) (ξ : Ambient (n+K)) (i : Fin n) :
    (retainedFrameSplit e he ξ).2 i=ξ (retainedFrameComplement e he i) := rfl

lemma retainedFrameComplement_injective {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) : Function.Injective (retainedFrameComplement e he) :=
  (retainedFramePermutation e he).injective.comp (Fin.castAdd_injective n K)

theorem retainedFrame_coordinate_cases {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) (i : Fin (n+K)) :
    (∃ j,retainedFrameComplement e he j=i) ∨ ∃ k,e k=i := by
  obtain ⟨i,rfl⟩ := (retainedFramePermutation e he).surjective i
  refine Fin.addCases (fun j => Or.inl ⟨j,rfl⟩)
    (fun k => Or.inr ⟨k,(retainedFramePermutation_apply e he k).symm⟩) i

theorem retainedFrame_sum {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) (f : Fin (n+K) → ℝ) :
    (∑ i,f i)=(∑ i,f (retainedFrameComplement e he i))+(∑ k,f (e k)) := by
  rw [← Equiv.sum_comp (retainedFramePermutation e he) f,Fin.sum_univ_add]
  simp only [retainedFrameComplement,retainedFramePermutation_apply]

def retainedFrameYWidths {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) (a : Fin (n+K) → ℝ) (i : Fin n) : ℝ :=
  a (retainedFrameComplement e he i)

lemma retainedFrameYWidths_sum_le {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) (a : Fin (n+K) → ℝ) (ha : ∀ i,0≤a i) :
    (∑ i,retainedFrameYWidths e he a i)≤∑ i,a i := by
  rw [retainedFrame_sum e he a]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => ha (e k))

theorem boxLinearLoss_retained_bound {n K : ℕ} (hK : 0<K)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (a : Fin (n+K) → ℝ)
    (hwidth : ∀ k,a (e k)≤1/(K:ℝ)) (ξ : Ambient (n+K)) :
    let Q := retainedFrameSplit e he ξ
    boxLinearLoss a ξ≤2*((∑ i,retainedFrameYWidths e he a i*|Q.2 i|)+1+‖Q.1‖^2/(K:ℝ)) := by
  dsimp only
  let z := (retainedFrameSplit e he ξ).1
  have hK' : (0:ℝ)<K := Nat.cast_pos.mpr hK
  have hz :
      (∑ k : Fin K,a (e k)*|z k|)≤1+‖z‖^2/(K:ℝ) := by
    calc
      _ ≤ ∑ k : Fin K,(1/(K:ℝ))*(1+(z k)^2) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        apply (mul_le_mul_of_nonneg_right (hwidth k) (abs_nonneg _)).trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [sq_nonneg (|z k|-1/2),sq_abs (z k)]
      _ = (∑ k : Fin K,((1:ℝ)+(z k)^2))/(K:ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          mul_one,← EuclideanSpace.real_norm_sq_eq]
        field_simp

  unfold boxLinearLoss
  rw [retainedFrame_sum e he (fun i => a i*|ξ i|)]
  simp only [← retainedFrameSplit_fst e he ξ,← retainedFrameSplit_snd e he ξ]
  exact mul_le_mul_of_nonneg_left (by
    change (∑ i,retainedFrameYWidths e he a i*|(retainedFrameSplit e he ξ).2 i|)+
      (∑ k,a (e k)*|z k|)≤_
    linarith only [hz]) (by norm_num)

def retainedShiftYExponent (M : ℕ) : ℝ :=
  2*((M:ℝ)+4)

def retainedShiftExponent (t : ℝ) (M : ℕ) : ℝ :=
  shiftMajorantLiftExponent t M+retainedShiftYExponent M

def retainedShiftConstant (t : ℝ) (M : ℕ) : ℝ :=
  shiftMajorantConstant t M*Real.exp (shiftMajorantLiftExponent t M/2+retainedShiftYExponent M)

lemma retainedShiftConstant_nonneg (t : ℝ) (M : ℕ) : 0≤retainedShiftConstant t M :=
  mul_nonneg (shiftMajorantConstant_nonneg _ _) (Real.exp_pos _).le

lemma retainedShiftExponent_nonneg (t : ℝ) (M : ℕ) : 0≤retainedShiftExponent t M :=
  add_nonneg (shiftMajorantLiftExponent_nonneg _ _) (by unfold retainedShiftYExponent; positivity)

theorem sourceShiftMajorant_retained_envelope {n K : ℕ} (hK : 0<K)
    (E t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (e : Fin K → Fin (n+K)) (he : Function.Injective e)
    (a : Fin (n+K) → ℝ) (ha : ∀ i,0≤a i)
    (hwidth : ∀ k,a (e k)≤1/(K:ℝ)) (ξ : Ambient (n+K)) :
    let Q := retainedFrameSplit e he ξ
    sourceShiftMajorant E t R e M a ξ≤
      retainedShiftConstant t M*Real.exp ((retainedShiftExponent t M/(K:ℝ))*‖Q.1‖^2)*
        (Real.exp (retainedShiftYExponent M*∑ i,retainedFrameYWidths e he a i*|Q.2 i|)*
          fixedPowerShell M (‖Q.2‖^2-E+‖Q.1‖^2)) := by
  dsimp only
  let Q := retainedFrameSplit e he ξ
  let L := shiftMajorantLiftExponent t M
  let U := retainedShiftYExponent M
  let Y := ∑ i,retainedFrameYWidths e he a i*|Q.2 i|
  have hB : gradientLiftWeight R e ξ=1/2+‖Q.1‖^2/(K:ℝ) := by
    rw [gradientLiftWeight,retainedFrameSplit_selection e he ξ,hR]
    have hK' : (0:ℝ)<K := Nat.cast_pos.mpr hK
    change _=1/2+‖Q.1‖^2/(K:ℝ)
    congr 1
    ring
  have hn := retainedFrameSplit_norm_sq e he ξ
  have hs : ‖ξ‖^2-E = ‖Q.2‖^2-E+‖Q.1‖^2 := by
    change ‖ξ‖^2=‖Q.1‖^2+‖Q.2‖^2 at hn
    linarith only [hn]
  have hb := mul_le_mul_of_nonneg_left (boxLinearLoss_retained_bound hK e he a hwidth ξ)
    (show 0≤(M:ℝ)+4 by positivity)
  have harg :
      L*gradientLiftWeight R e ξ+((M:ℝ)+4)*boxLinearLoss a ξ≤
        (L/2+U)+(L+U)/(K:ℝ)*‖Q.1‖^2+U*Y := by
    rw [hB]
    change ((M:ℝ)+4)*boxLinearLoss a ξ≤((M:ℝ)+4)*(2*(Y+1+‖Q.1‖^2/(K:ℝ))) at hb
    calc
      _ ≤ L*(1/2+‖Q.1‖^2/(K:ℝ))+((M:ℝ)+4)*(2*(Y+1+‖Q.1‖^2/(K:ℝ))) :=
        add_le_add (le_refl _) hb
      _ = _ := by dsimp [U,retainedShiftYExponent]; ring
  have hc := sourceShiftMajorant_common_bound E t R e M a ha ξ
  apply hc.trans
  rw [hs]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr harg) (shiftMajorantConstant_nonneg t M))
    (fixedPowerShell_pos M (‖Q.2‖^2-E+‖Q.1‖^2)).le
  apply h.trans_eq
  unfold retainedShiftConstant retainedShiftExponent
  rw [Real.exp_add,Real.exp_add]
  dsimp only [L,U,Y,Q]
  ring

end HighDimPolya

end
end

/-! ## Retained Coordinate Exponential Mass -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def retainedShellNormalization (d K : ℕ) : ℝ :=
  radialWeylDensity d*(2*π)^K/Real.sqrt π^K

lemma retainedShellNormalization_nonneg {d : ℕ} (hd : 0<d) (K : ℕ) :
    0≤retainedShellNormalization d K := by
  unfold retainedShellNormalization
  positivity [radialWeylDensity_pos hd]

lemma retainedShellNormalization_add (d K J : ℕ) :
    retainedShellNormalization d (K+J)*((2*π:ℝ)^J)⁻¹*Real.sqrt π^J=
      retainedShellNormalization d K := by
  unfold retainedShellNormalization
  rw [pow_add,pow_add]
  have hπ : (2*π:ℝ)≠0 := by positivity
  have hs : Real.sqrt π≠0 := by positivity
  field_simp [hπ,hs]

theorem integrable_angular_coordinateExp_fixedShell {N : ℕ} {T : ℝ} (hT : 0≤T)
    (M : ℕ) (i : Fin N) (p H : ℝ) :
    Integrable (fun y : Ambient N => Real.exp (T*|y i|)*
      fixedPowerShell M (‖y‖^2-p+H)) (angularFrequencyMeasure N) := by
  let C := fixedPowerShellConstant M*Real.exp (2*T^2+(p-H)/4)
  apply ((integrable_angular_gaussian (d := N) (by norm_num : (0:ℝ)<1/8)).const_mul C).mono'
  · exact (((by fun_prop : Continuous (fun y : Ambient N => Real.exp (T*|y i|))).mul
      ((continuous_fixedPowerShell M).comp (by fun_prop))).aestronglyMeasurable)
  · exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos M _).le)]
      have hy : |y i|≤‖y‖ := by
        simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) y i)
      have ht : T*|y i|≤2*T^2+‖y‖^2/8 :=
        (mul_le_mul_of_nonneg_left hy hT).trans (by nlinarith only [sq_nonneg (‖y‖-4*T)])
      apply (mul_le_mul_of_nonneg_left (fixedPowerShell_gaussian M _) (Real.exp_pos _).le).trans
      change _≤C*Real.exp (-(1/8:ℝ)*‖y‖^2)
      calc
        _ = fixedPowerShellConstant M*Real.exp (T*|y i|-(‖y‖^2-p+H)/4) := by
          rw [show T*|y i|-(‖y‖^2-p+H)/4=T*|y i|+(-(‖y‖^2-p+H)/4) by ring,Real.exp_add]
          ring
        _ ≤ fixedPowerShellConstant M*Real.exp ((2*T^2+(p-H)/4)+(-(1/8:ℝ)*‖y‖^2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht]))
            (fixedPowerShellConstant_pos M).le
        _ = _ := by rw [Real.exp_add]; dsimp [C]; ring

theorem angular_coordinateExp_retainedShell_bound {n K : ℕ} (hn : 0<n)
    (hρ : 1/2≤retainedRadialRate ((((n+1)+K:ℕ):ℝ)/2) (K+1))
    {T : ℝ} (hT : 0≤T) (M : ℕ) (i : Fin (n+1)) (H : ℝ) :
    let d := (n+1)+K
    let p : ℝ := (d:ℝ)/2
    let ρ := retainedRadialRate p (K+1)
    (∫ y : Ambient (n+1),Real.exp (T*|y i|)*fixedPowerShell M (‖y‖^2-p+H)
      ∂angularFrequencyMeasure (n+1))≤
      retainedShellNormalization d K*coordinateExponentialMassConstant T M*Real.exp (-ρ*H) := by
  dsimp only
  let d := (n+1)+K
  let p : ℝ := (d:ℝ)/2
  let ρ := retainedRadialRate p (K+1)
  let C := retainedShellNormalization d (K+1)*fixedPowerShellMass M*Real.exp (-ρ*H)
  let F := fun y : Ambient (n+1) => Real.exp (T*|y i|)*fixedPowerShell M (‖y‖^2-p+H)
  let Q := coordinateFrequencySplit i
  let G := fun sy : Ambient 1 × Ambient n => F (Q.symm sy)
  let V := fun s : Ambient 1 => Real.exp (T*|s 0|-ρ*‖s‖^2)
  have hFi : Integrable F (angularFrequencyMeasure (n+1)) :=
    integrable_angular_coordinateExp_fixedShell hT M i p H
  have hm := (coordinateFrequencySplit_measurePreserving i).symm Q.toHomeomorph.toMeasurableEquiv
  have hGi : Integrable G ((angularFrequencyMeasure 1).prod (angularFrequencyMeasure n)) :=
    hm.integrable_comp_of_integrable hFi
  have hC : 0≤C := mul_nonneg (mul_nonneg (retainedShellNormalization_nonneg (by dsimp [d]; omega) _)
    (fixedPowerShellMass_nonneg M)) (Real.exp_pos _).le
  have hupper (s : Ambient 1) : (∫ y : Ambient n,G (s,y) ∂angularFrequencyMeasure n)≤C*V s := by
    have hident (y : Ambient n) : G (s,y)=
        Real.exp (T*|s 0|)*fixedPowerShell M (‖y‖^2-p+(H+‖s‖^2)) := by
      have hcoord := coordinateFrequencySplit_first i (Q.symm (s,y))
      change (Q (Q.symm (s,y))).1 0=(Q.symm (s,y)) i at hcoord
      rw [Q.apply_symm_apply] at hcoord
      have hnorm := coordinateFrequencySplit_norm_sq i (Q.symm (s,y))
      change ‖Q.symm (s,y)‖^2=((Q.symm (s,y)) i)^2+‖(Q (Q.symm (s,y))).2‖^2 at hnorm
      rw [Q.apply_symm_apply,← hcoord] at hnorm
      have hs : ‖s‖^2=(s 0)^2 := by simp [EuclideanSpace.real_norm_sq_eq]
      dsimp only [G,F]
      rw [← hcoord,hnorm,hs]
      congr 2
      ring
    simp_rw [hident]
    rw [integral_const_mul]
    have hd : n+(K+1)=d := by dsimp [d]; omega
    have h := angular_fixedPowerShell_retained_bound (K := K+1) hn M
      (by rw [hd]; exact hρ) (H+‖s‖^2)
    rw [hd] at h
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
    change Real.exp (T*|s 0|)*(retainedShellNormalization d (K+1)*
      (Real.exp (-ρ*(H+‖s‖^2))*fixedPowerShellMass M))=C*V s
    dsimp only [C,V]
    rw [show -ρ*(H+‖s‖^2)= -ρ*H+(-ρ*‖s‖^2) by ring,
      show T*|s 0|-ρ*‖s‖^2=T*|s 0|+(-ρ*‖s‖^2) by ring]
    simp only [Real.exp_add]
    ring
  have hρ₀ : 0<ρ := by change 1/2≤ρ at hρ; linarith
  have hρ₁ : ρ≤1 := by
    unfold ρ retainedRadialRate
    exact sub_le_self _ (by positivity)
  have hvector (s : Ambient 1) : ⟪s,coordinate (0:Fin 1)⟫_ℝ=s 0 := by
    simp only [coordinate,EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,star_trivial]
  have hVi : Integrable V (angularFrequencyMeasure 1) := by
    have h := (retainedGaussian_linear_bound hρ₀ T (coordinate (0:Fin 1))).1
    exact (by simpa only [hvector] using h : Integrable V).smul_measure ENNReal.ofReal_ne_top
  have hmass :
      (∫ s : Ambient 1,V s)/Real.sqrt π≤2*Real.exp (T^2/2+1) := by
    have hrho_lo : (1/2:ℝ)≤ρ := hρ
    have h := normalized_retainedGaussian_linear_le (L := 1) (C := 1) hrho_lo hρ₁
      (by simp only [Nat.cast_one]; linarith only [hρ₀]) T (coordinate (0:Fin 1)) (by simp [coordinate])
    simpa only [hvector,pow_one] using h
  have hcomp : (∫ y : Ambient (n+1),F y ∂angularFrequencyMeasure (n+1))=
      ∫ sy : Ambient 1 × Ambient n,G sy ∂((angularFrequencyMeasure 1).prod (angularFrequencyMeasure n)) :=
    (hm.integral_comp Q.toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding F).symm
  change (∫ y : Ambient (n+1),F y ∂angularFrequencyMeasure (n+1))≤_
  rw [hcomp,integral_prod G hGi]
  apply (integral_mono hGi.integral_prod_left (hVi.const_mul C) hupper).trans
  rw [integral_const_mul,angularFrequencyMeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul,pow_one]
  have hx := mul_le_mul_of_nonneg_left hmass
    (show 0≤C*(2*π:ℝ)⁻¹*Real.sqrt π by positivity)
  apply le_trans _ (hx.trans_eq ?_)
  · apply le_of_eq
    have hs : Real.sqrt π≠0 := by positivity
    field_simp
  · dsimp only [C]
    unfold coordinateExponentialMassConstant
    have hnorm := retainedShellNormalization_add d K 1
    simp only [pow_one] at hnorm
    linear_combination (fixedPowerShellMass M*Real.exp (-ρ*H)*(2*Real.exp (T^2/2+1)))*hnorm

end HighDimPolya

end
end

/-! ## Primary Retained Shell Cut -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

lemma retainedRadialRate_antitone {p : ℝ} (hp : 0≤p) {J L : ℕ} (hJL : J≤L) :
    retainedRadialRate p L≤retainedRadialRate p J := by
  unfold retainedRadialRate
  have h : (J:ℝ)≤L := by exact_mod_cast hJL
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith only [h]) hp) 1

def retainedPrimaryExpConstant (T : ℝ) (M : ℕ) : ℝ :=
  2*fixedPowerShellMass M*Real.exp (T^2+1)

lemma retainedPrimaryExpConstant_nonneg (T : ℝ) (M : ℕ) : 0≤retainedPrimaryExpConstant T M :=
  mul_nonneg (mul_nonneg (by norm_num) (fixedPowerShellMass_nonneg M)) (Real.exp_pos _).le

theorem angular_retainedPrimary_coordinateExp_bound {n J K : ℕ} (hn : 0<n)
    (hρ : 1/2≤retainedRadialRate (((((n+1)+J)+K:ℕ):ℝ)/2) ((J+K)+1))
    {T : ℝ} (hT : 0≤T) (M : ℕ) (i : Fin ((n+1)+J)) {H : ℝ} (hH : 0≤H)
    (g : Fin J → Fin ((n+1)+J)) (hg : Function.Injective g)
    (B : Set (Ambient J)) (hB : MeasurableSet B) :
    let d := ((n+1)+J)+K
    let p : ℝ := (d:ℝ)/2
    let ρ := retainedRadialRate p ((J+K)+1)
    let Q := retainedFrameSplit g hg
    (∫ y in Q ⁻¹' (B ×ˢ (univ : Set (Ambient (n+1)))),
      Real.exp (T*|y i|)*fixedPowerShell M (‖y‖^2-p+H) ∂angularFrequencyMeasure ((n+1)+J))≤
        retainedShellNormalization d (J+K)*retainedPrimaryExpConstant T M*Real.exp (-ρ*H)*
          (∫ u in B,Real.exp (-(1/4:ℝ)*‖u‖^2) ∂angularFrequencyMeasure J) := by
  dsimp only
  let d := ((n+1)+J)+K
  let p : ℝ := (d:ℝ)/2
  let ρ := retainedRadialRate p ((J+K)+1)
  let σ := retainedRadialRate p (J+K)
  let Q := retainedFrameSplit g hg
  let C := retainedShellNormalization d (J+K)
  let D := C*retainedPrimaryExpConstant T M*Real.exp (-ρ*H)
  let F₀ := fun y : Ambient ((n+1)+J) =>
    Real.exp (T*|y i|)*fixedPowerShell M (‖y‖^2-p+H)
  let E := Q ⁻¹' (B ×ˢ (univ : Set (Ambient (n+1))))
  let F := E.indicator F₀
  let G := fun uv : Ambient J × Ambient (n+1) => F (Q.symm uv)
  let V := B.indicator (fun u : Ambient J => Real.exp (-(1/4:ℝ)*‖u‖^2))
  have hd : (n+1)+(J+K)=d := by dsimp [d]; omega
  have hC : 0≤C := retainedShellNormalization_nonneg (by dsimp [d]; omega) _
  have hD : 0≤D := mul_nonneg (mul_nonneg hC (retainedPrimaryExpConstant_nonneg _ _)) (Real.exp_pos _).le
  have hrho : (1/2:ℝ)≤ρ := hρ
  have hrs : ρ≤σ := retainedRadialRate_antitone (by dsimp [p]; positivity) (by omega)
  have hσ : (1/2:ℝ)≤σ := hrho.trans hrs
  have hE : MeasurableSet E := (hB.prod MeasurableSet.univ).preimage Q.continuous.measurable
  have hFi : Integrable F (angularFrequencyMeasure ((n+1)+J)) :=
    (integrable_angular_coordinateExp_fixedShell hT M i p H).indicator hE
  have hm := (retainedFrameSplit_angular_measurePreserving g hg).symm
    Q.toHomeomorph.toMeasurableEquiv
  have hGi : Integrable G ((angularFrequencyMeasure J).prod (angularFrequencyMeasure (n+1))) :=
    hm.integrable_comp_of_integrable hFi
  have hV : Integrable V (angularFrequencyMeasure J) :=
    (integrable_angular_gaussian (by norm_num : (0:ℝ)<1/4)).indicator hB
  have hinner (u : Ambient J) :
      (∫ v : Ambient (n+1),G (u,v) ∂angularFrequencyMeasure (n+1))≤D*V u := by
    have hnorm (v : Ambient (n+1)) : ‖Q.symm (u,v)‖^2=‖u‖^2+‖v‖^2 := by
      have hh := retainedFrameSplit_norm_sq g hg (Q.symm (u,v))
      change ‖Q.symm (u,v)‖^2=‖(Q (Q.symm (u,v))).1‖^2+‖(Q (Q.symm (u,v))).2‖^2 at hh
      rwa [Q.apply_symm_apply] at hh
    have hmem (v : Ambient (n+1)) : Q.symm (u,v)∈E ↔ u∈B := by
      change Q (Q.symm (u,v))∈B ×ˢ (univ : Set (Ambient (n+1))) ↔ _
      rw [Q.apply_symm_apply]
      simp
    by_cases hu : u∈B
    · have hG (v : Ambient (n+1)) : G (u,v)=F₀ (Q.symm (u,v)) := by
        exact indicator_of_mem ((hmem v).mpr hu) _
      simp_rw [hG]
      rw [show V u=Real.exp (-(1/4:ℝ)*‖u‖^2) from indicator_of_mem hu _]
      rcases retainedFrame_coordinate_cases g hg i with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · have hF (v : Ambient (n+1)) :
          F₀ (Q.symm (u,v))=
            Real.exp (T*|v j|)*fixedPowerShell M (‖v‖^2-p+(H+‖u‖^2)) := by
          have hcoord := retainedFrameSplit_snd g hg (Q.symm (u,v)) j
          change (Q (Q.symm (u,v))).2 j=Q.symm (u,v) (retainedFrameComplement g hg j) at hcoord
          rw [Q.apply_symm_apply] at hcoord
          dsimp only [F₀]
          rw [← hcoord,hnorm v]
          congr 2
          ring
        simp_rw [hF]
        have hh := angular_coordinateExp_retainedShell_bound (n := n) (K := J+K) hn
          (by rw [hd]; exact hrho) hT M j (H+‖u‖^2)
        rw [hd] at hh
        apply hh.trans
        have hconst : coordinateExponentialMassConstant T M≤retainedPrimaryExpConstant T M := by
          unfold coordinateExponentialMassConstant retainedPrimaryExpConstant
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (mul_nonneg (by norm_num) (fixedPowerShellMass_nonneg M))
          linarith only [sq_nonneg T]
        have he : Real.exp (-ρ*(H+‖u‖^2))≤
            Real.exp (-ρ*H)*Real.exp (-(1/4:ℝ)*‖u‖^2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_le_mul_of_nonneg_right hrho (sq_nonneg ‖u‖),sq_nonneg ‖u‖]
        change C*coordinateExponentialMassConstant T M*Real.exp (-ρ*(H+‖u‖^2))≤_
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hconst hC) he (Real.exp_pos _).le
          (mul_nonneg hC (retainedPrimaryExpConstant_nonneg T M))).trans_eq (by dsimp [D]; ring)
      · have hF (v : Ambient (n+1)) :
          F₀ (Q.symm (u,v))=
            Real.exp (T*|u j|)*fixedPowerShell M (‖v‖^2-p+(H+‖u‖^2)) := by
          have hcoord := retainedFrameSplit_fst g hg (Q.symm (u,v)) j
          change (Q (Q.symm (u,v))).1 j=Q.symm (u,v) (g j) at hcoord
          rw [Q.apply_symm_apply] at hcoord
          dsimp only [F₀]
          rw [← hcoord,hnorm v]
          congr 2
          ring
        simp_rw [hF]
        rw [integral_const_mul]
        have hh := angular_fixedPowerShell_retained_bound (n := n+1) (K := J+K) (by omega) M
          (by rw [hd]; exact hσ) (H+‖u‖^2)
        rw [hd] at hh
        have huj : |u j|≤‖u‖ := by
          simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) u j)
        have ht : T*|u j|≤T^2+‖u‖^2/4 :=
          (mul_le_mul_of_nonneg_left huj hT).trans (by nlinarith only [sq_nonneg (‖u‖/2-T)])
        have harg : T*|u j|+(-σ*(H+‖u‖^2))≤
            T^2+1+(-ρ*H)+(-(1/4:ℝ)*‖u‖^2) := by
          nlinarith only [ht,mul_le_mul_of_nonneg_right hrs hH,
            mul_le_mul_of_nonneg_right hσ (sq_nonneg ‖u‖),sq_nonneg ‖u‖]
        have hx := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg)
          (mul_nonneg hC (fixedPowerShellMass_nonneg M))
        apply (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
        change Real.exp (T*|u j|)*(C*(Real.exp (-σ*(H+‖u‖^2))*fixedPowerShellMass M))≤_
        simp only [Real.exp_add] at hx
        apply (show _ ≤ C*fixedPowerShellMass M*(Real.exp (T^2+1)*
          Real.exp (-ρ*H)*Real.exp (-(1/4:ℝ)*‖u‖^2)) from by
          convert hx using 1 <;> simp only [Real.exp_add]; ring).trans
        unfold D retainedPrimaryExpConstant
        have hz : 0≤C*fixedPowerShellMass M*(Real.exp (T^2+1)*
            Real.exp (-ρ*H)*Real.exp (-(1/4:ℝ)*‖u‖^2)) := by
          exact mul_nonneg (mul_nonneg hC (fixedPowerShellMass_nonneg M)) (by positivity)
        linarith only [hz]
    · have hG (v : Ambient (n+1)) : G (u,v)=0 :=
        indicator_of_notMem (fun h => hu ((hmem v).mp h)) _
      simp [hG,V,hu]
  rw [← integral_indicator hE]
  change (∫ y : Ambient ((n+1)+J),F y ∂angularFrequencyMeasure ((n+1)+J))≤_
  have hcomp : (∫ y : Ambient ((n+1)+J),F y ∂angularFrequencyMeasure ((n+1)+J))=
      ∫ uv : Ambient J × Ambient (n+1),G uv
        ∂((angularFrequencyMeasure J).prod (angularFrequencyMeasure (n+1))) :=
    (hm.integral_comp Q.toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding F).symm
  rw [hcomp,integral_prod G hGi]
  apply (integral_mono hGi.integral_prod_left (hV.const_mul D) hinner).trans_eq
  rw [integral_const_mul]
  congr 1
  exact integral_indicator hB

end HighDimPolya

end
end

/-! ## Primary Retained Shift Mass -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

def retainedPrimaryShiftConstant (t : ℝ) (M : ℕ) (S : ℝ) : ℝ :=
  2*retainedShiftConstant t M*retainedPrimaryExpConstant (retainedShiftYExponent M*S) M

lemma retainedPrimaryShiftConstant_nonneg (t : ℝ) (M : ℕ) (S : ℝ) :
    0≤retainedPrimaryShiftConstant t M S :=
  mul_nonneg (mul_nonneg (by norm_num) (retainedShiftConstant_nonneg _ _))
    (retainedPrimaryExpConstant_nonneg _ _)

def retainedPrimaryShiftRate (d J K : ℕ) (t : ℝ) (M : ℕ) : ℝ :=
  retainedRadialRate ((d:ℝ)/2) ((J+K)+1)-retainedShiftExponent t M/(K:ℝ)

theorem angular_sourceShiftMajorant_at_retained_cut {n J K : ℕ} (hn : 0<n) (hK : 0<K)
    (hρ : 1/2≤retainedRadialRate (((((n+1)+J)+K:ℕ):ℝ)/2) ((J+K)+1))
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (e : Fin K → Fin (((n+1)+J)+K)) (he : Function.Injective e)
    (a : Fin (((n+1)+J)+K) → ℝ) (ha : ∀ i,0≤a i)
    (hwidth : ∀ k,a (e k)≤1/(K:ℝ)) (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
    (g : Fin J → Fin ((n+1)+J)) (hg : Function.Injective g)
    (B : Set (Ambient J)) (hB : MeasurableSet B) (z : Ambient K) :
    let d := ((n+1)+J)+K
    let p := (d:ℝ)/2
    let Q := retainedFrameSplit e he
    let P := retainedFrameSplit g hg
    let F := fun y : Ambient ((n+1)+J) => sourceShiftMajorant p t R e M a (Q.symm (z,y))
    Integrable F (angularFrequencyMeasure ((n+1)+J)) ∧
    (∫ y in P ⁻¹' (B ×ˢ (univ : Set (Ambient (n+1)))),F y ∂angularFrequencyMeasure ((n+1)+J))≤
      retainedShellNormalization d (J+K)*retainedPrimaryShiftConstant t M S*
        (∫ u in B,Real.exp (-(1/4:ℝ)*‖u‖^2) ∂angularFrequencyMeasure J)*
        Real.exp (-retainedPrimaryShiftRate d J K t M*‖z‖^2) := by
  dsimp only
  let N := (n+1)+J
  let d := N+K
  let p : ℝ := (d:ℝ)/2
  let ρ := retainedRadialRate p ((J+K)+1)
  let Q := retainedFrameSplit e he
  let P := retainedFrameSplit g hg
  let D := P ⁻¹' (B ×ˢ (univ : Set (Ambient (n+1))))
  let μ := angularFrequencyMeasure N
  let F := fun y : Ambient N => sourceShiftMajorant p t R e M a (Q.symm (z,y))
  let U := retainedShiftYExponent M
  let T := U*S
  let w := fun i : Fin N => retainedFrameYWidths e he a i/S
  let f := fun y : Ambient N => fixedPowerShell M (‖y‖^2-p+‖z‖^2)
  let f' := fun (i : Fin N) (y : Ambient N) => Real.exp (T*|y i|)*f y
  let C := retainedShiftConstant t M*Real.exp ((retainedShiftExponent t M/(K:ℝ))*‖z‖^2)
  let G := fun y : Ambient N => f y+∑ i,w i*f' i y
  let Bmass := ∫ u in B,Real.exp (-(1/4:ℝ)*‖u‖^2) ∂angularFrequencyMeasure J
  let L := retainedShellNormalization d (J+K)*
    retainedPrimaryExpConstant T M*Real.exp (-ρ*‖z‖^2)*Bmass
  have hC : 0≤C := mul_nonneg (retainedShiftConstant_nonneg _ _) (Real.exp_pos _).le
  have hU : 0≤U := by dsimp [U,retainedShiftYExponent]; positivity
  have hT : 0≤T := mul_nonneg hU hS.le
  have hw (i : Fin N) : 0≤w i := div_nonneg (ha _) hS.le
  have hwSum : (∑ i:Fin N,w i)≤1 := by
    change (∑ i,retainedFrameYWidths e he a i/S)≤1
    rw [← Finset.sum_div]
    exact (div_le_one hS).mpr ((retainedFrameYWidths_sum_le e he a ha).trans hsum)
  have hf : Integrable f μ := integrable_angular_fixedPowerShell M p (‖z‖^2)
  have hfi (i : Fin N) : Integrable (f' i) μ :=
    integrable_angular_coordinateExp_fixedShell hT M i p (‖z‖^2)
  have hsumI : Integrable (fun y : Ambient N => ∑ i,w i*f' i y) μ :=
    integrable_finsetSum _ (fun i _ => (hfi i).const_mul (w i))
  have hGi : Integrable G μ := hf.add hsumI
  have hF_le (y : Ambient N) : F y≤C*G y := by
    have h := sourceShiftMajorant_retained_envelope hK p t R M hR e he a ha hwidth (Q.symm (z,y))
    change F y≤retainedShiftConstant t M*Real.exp ((retainedShiftExponent t M/(K:ℝ))*
      ‖(Q (Q.symm (z,y))).1‖^2)*(Real.exp (U*∑ i,retainedFrameYWidths e he a i*
        |(Q (Q.symm (z,y))).2 i|)*fixedPowerShell M
          (‖(Q (Q.symm (z,y))).2‖^2-p+‖(Q (Q.symm (z,y))).1‖^2)) at h
    rw [Q.apply_symm_apply] at h
    apply h.trans
    have hj := exp_weighted_coordinates_le (retainedFrameYWidths e he a) (fun i => ha _)
      S hS ((retainedFrameYWidths_sum_le e he a ha).trans hsum) U y
    have hJ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hj (fixedPowerShell_pos M (‖y‖^2-p+‖z‖^2)).le) hC
    have heq : (1+∑ i : Fin N,w i*Real.exp (T*|y i|))*f y=G y := by
      unfold G f'
      rw [add_mul,one_mul,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    exact hJ.trans_eq (congrArg (fun s : ℝ => C*s) heq)
  have hF_nonneg (y : Ambient N) : 0≤F y :=
    sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _
  have hFi : Integrable F μ := by
    apply (hGi.const_mul C).mono'
      (((continuous_sourceShiftMajorant p t R e M a ha).comp
        (Q.symm.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun y => by
      change ‖F y‖≤C*G y
      rw [Real.norm_of_nonneg (hF_nonneg y)]
      exact hF_le y
  refine ⟨hFi,?_⟩
  have hL : 0≤L := mul_nonneg (mul_nonneg (mul_nonneg (retainedShellNormalization_nonneg (by
    dsimp [d,N]; omega) _) (retainedPrimaryExpConstant_nonneg _ _)) (Real.exp_pos _).le)
      (integral_nonneg (fun _ => (Real.exp_pos _).le))
  have hi (i : Fin N) : (∫ y in D,f' i y ∂μ)≤L :=
    angular_retainedPrimary_coordinateExp_bound hn hρ hT M i (sq_nonneg ‖z‖) g hg B hB
  let i₀ : Fin N := ⟨0,by dsimp [N]; omega⟩
  have hz : (∫ y in D,f y ∂μ)≤L := by
    have hh := angular_retainedPrimary_coordinateExp_bound hn hρ (T := 0) le_rfl M i₀
      (sq_nonneg ‖z‖) g hg B hB
    simp only [zero_mul,Real.exp_zero,one_mul] at hh
    apply hh.trans
    have he : retainedPrimaryExpConstant 0 M≤retainedPrimaryExpConstant T M := by
      unfold retainedPrimaryExpConstant
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg T]))
        (mul_nonneg (by norm_num) (fixedPowerShellMass_nonneg M))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (retainedShellNormalization_nonneg (d := d)
        (by dsimp [d,N]; omega) _)) (Real.exp_pos _).le)
      (integral_nonneg (fun _ => (Real.exp_pos _).le))
  have hgmass : (∫ y in D,G y ∂μ)≤2*L := by
    unfold G
    rw [integral_add hf.integrableOn hsumI.integrableOn,
      integral_finsetSum _ (fun i _ => ((hfi i).const_mul (w i)).integrableOn)]
    simp_rw [integral_const_mul]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw i))
    rw [← Finset.sum_mul] at hh
    exact (add_le_add hz (hh.trans (mul_le_of_le_one_left hL hwSum))).trans_eq (by ring)
  have hcmp := integral_mono hFi.integrableOn (hGi.const_mul C).integrableOn hF_le
    (μ := μ.restrict D)
  rw [integral_const_mul] at hcmp
  apply hcmp.trans ((mul_le_mul_of_nonneg_left hgmass hC).trans_eq ?_)
  dsimp only [C,L,retainedPrimaryShiftConstant,retainedPrimaryShiftRate]
  rw [show -(ρ-retainedShiftExponent t M/(K:ℝ))*‖z‖^2=
    (retainedShiftExponent t M/(K:ℝ))*‖z‖^2+(-ρ*‖z‖^2) by ring,Real.exp_add]
  ring

end HighDimPolya

end
end

/-! ## Primary Localized Gamma -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

def normalizedGaussianCut {K : ℕ} (β : ℝ) (Z : Set (Ambient K)) : ℝ :=
  (∫ z in Z,Real.exp (-β*‖z‖^2))/Real.sqrt π^K

lemma normalizedGaussianCut_nonneg {K : ℕ} (β : ℝ) (Z : Set (Ambient K)) :
    0≤normalizedGaussianCut β Z :=
  div_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le)) (by positivity)

lemma angular_setIntegral_to_volume {K : ℕ} (Z : Set (Ambient K)) (f : Ambient K → ℝ) :
    (∫ z in Z,f z ∂angularFrequencyMeasure K)=((2*π:ℝ)^K)⁻¹*(∫ z in Z,f z) := by
  rw [angularFrequencyMeasure,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]; rfl

def retainedPrimaryDomain {n J K : ℕ} (e : Fin K → Fin ((n+J)+K)) (he : Function.Injective e)
    (g : Fin J → Fin (n+J)) (hg : Function.Injective g)
    (B : Set (Ambient J)) (Z : Set (Ambient K)) : Set (Ambient ((n+J)+K)) :=
  (retainedFrameSplit e he) ⁻¹'
    (Z ×ˢ ((retainedFrameSplit g hg) ⁻¹' (B ×ˢ (univ : Set (Ambient n)))))

theorem measurableSet_retainedPrimaryDomain {n J K : ℕ}
    (e : Fin K → Fin ((n+J)+K)) (he : Function.Injective e)
    (g : Fin J → Fin (n+J)) (hg : Function.Injective g)
    {B : Set (Ambient J)} (hB : MeasurableSet B) {Z : Set (Ambient K)} (hZ : MeasurableSet Z) :
    MeasurableSet (retainedPrimaryDomain e he g hg B Z) := by
  have hY := (hB.prod (MeasurableSet.univ : MeasurableSet (univ : Set (Ambient n)))).preimage
    (retainedFrameSplit g hg).continuous.measurable
  exact (hZ.prod hY).preimage (retainedFrameSplit e he).continuous.measurable

theorem retainedPrimaryShiftRate_bounds {d J K : ℕ} (hK : 0<K)
    (t : ℝ) (M : ℕ) (hlarge : 8*retainedShiftExponent t M≤(K:ℝ))
    (hd : 8*(J+K+3)≤d) (hdk : K*(J+K+3)≤d) :
    1/2≤retainedRadialRate ((d:ℝ)/2) ((J+K)+1) ∧
    3/4≤retainedPrimaryShiftRate d J K t M ∧ retainedPrimaryShiftRate d J K t M≤1 ∧
    (K:ℝ)*(1-retainedPrimaryShiftRate d J K t M)≤1+retainedShiftExponent t M := by
  let A := retainedShiftExponent t M
  let X := (J:ℝ)+(K:ℝ)+3
  have hd₀ : (0:ℝ)<d := Nat.cast_pos.mpr (by omega)
  have hK₀ : (0:ℝ)<K := Nat.cast_pos.mpr hK
  have hA : 0≤A := retainedShiftExponent_nonneg _ _
  have hρ : retainedRadialRate ((d:ℝ)/2) ((J+K)+1)=1-X/(d:ℝ) := by
    unfold retainedRadialRate
    dsimp [X]
    push_cast
    field_simp
    ring
  have hX : X/(d:ℝ)≤1/8 := by
    apply (div_le_iff₀ hd₀).mpr
    have hh : (8:ℝ)*((J:ℝ)+(K:ℝ)+3)≤d := by exact_mod_cast hd
    dsimp [X]
    linarith only [hh]
  have hAk : A/(K:ℝ)≤1/8 := by
    apply (div_le_iff₀ hK₀).mpr
    linarith only [hlarge]
  have hXK : (K:ℝ)*(X/(d:ℝ))≤1 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd₀).mpr
    have hh : (K:ℝ)*((J:ℝ)+(K:ℝ)+3)≤d := by exact_mod_cast hdk
    simpa only [X,one_mul] using hh
  unfold retainedPrimaryShiftRate
  rw [hρ]
  change 1/2≤1-X/(d:ℝ) ∧
    3/4≤1-X/(d:ℝ)-A/(K:ℝ) ∧ 1-X/(d:ℝ)-A/(K:ℝ)≤1 ∧
    (K:ℝ)*(1-(1-X/(d:ℝ)-A/(K:ℝ)))≤1+A
  refine ⟨by linarith only [hX],by linarith only [hX,hAk],?_,?_⟩
  · exact (sub_le_self _ (div_nonneg hA hK₀.le)).trans
      (sub_le_self _ (div_nonneg (by dsimp [X]; positivity) hd₀.le))
  · have he : (K:ℝ)*(1-(1-X/(d:ℝ)-A/(K:ℝ)))=(K:ℝ)*(X/(d:ℝ))+A := by
      field_simp
      ring
    rw [he]
    exact add_le_add hXK (le_refl _)

theorem angular_sourceShiftMajorant_localized {n J K : ℕ} (hn : 0<n) (hK : 1≤K)
    (hρ : 1/2≤retainedRadialRate (((((n+1)+J)+K:ℕ):ℝ)/2) ((J+K)+1))
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+2)≤((n+1)+J)+K)
    (hβ : 0<retainedPrimaryShiftRate (((n+1)+J)+K) J K t M)
    (e : Fin K → Fin (((n+1)+J)+K)) (he : Function.Injective e)
    (a : Fin (((n+1)+J)+K) → ℝ) (ha : ∀ i,0≤a i)
    (hwidth : ∀ k,a (e k)≤1/(K:ℝ)) (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
    (g : Fin J → Fin ((n+1)+J)) (hg : Function.Injective g)
    (B : Set (Ambient J)) (hB : MeasurableSet B)
    (Z : Set (Ambient K)) (hZ : MeasurableSet Z) :
    let d := ((n+1)+J)+K
    (∫ ξ in retainedPrimaryDomain e he g hg B Z,sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure d)≤
      radialWeylDensity d*retainedPrimaryShiftConstant t M S*
        normalizedGaussianCut (1/4) B*normalizedGaussianCut (retainedPrimaryShiftRate d J K t M) Z := by
  dsimp only
  let N := (n+1)+J
  let d := N+K
  let p := (d:ℝ)/2
  let β := retainedPrimaryShiftRate d J K t M
  let Q := retainedFrameSplit e he
  let P := retainedFrameSplit g hg
  let Y := P ⁻¹' (B ×ˢ (univ : Set (Ambient (n+1))))
  let D := retainedPrimaryDomain e he g hg B Z
  let Γ := sourceShiftMajorant p t R e M a
  let F := D.indicator Γ
  let G := fun zy : Ambient K × Ambient N => F (Q.symm zy)
  let C := retainedShellNormalization d (J+K)*retainedPrimaryShiftConstant t M S*
    (∫ u in B,Real.exp (-(1/4:ℝ)*‖u‖^2) ∂angularFrequencyMeasure J)
  let V := Z.indicator (fun z : Ambient K => Real.exp (-β*‖z‖^2))
  have hD : MeasurableSet D := measurableSet_retainedPrimaryDomain e he g hg hB hZ
  have hY : MeasurableSet Y := (hB.prod MeasurableSet.univ).preimage P.continuous.measurable
  have hΓ : Integrable Γ (angularFrequencyMeasure d) :=
    (angular_sourceShiftMajorant_mass hK t R M hR hscale hd e he a ha S hS hsum).1
  have hFi : Integrable F (angularFrequencyMeasure d) := hΓ.indicator hD
  have hm := (retainedFrameSplit_angular_measurePreserving e he).symm Q.toHomeomorph.toMeasurableEquiv
  have hGi : Integrable G ((angularFrequencyMeasure K).prod (angularFrequencyMeasure N)) :=
    hm.integrable_comp_of_integrable hFi
  have hVi : Integrable V (angularFrequencyMeasure K) := (integrable_angular_gaussian hβ).indicator hZ
  have hinner (z : Ambient K) : (∫ y : Ambient N,G (z,y) ∂angularFrequencyMeasure N)≤C*V z := by
    have hmem (y : Ambient N) : Q.symm (z,y)∈D ↔ z∈Z ∧ y∈Y := by
      change Q (Q.symm (z,y))∈Z ×ˢ Y ↔ _
      rw [Q.apply_symm_apply]; rfl
    by_cases hz : z∈Z
    · have heq (y : Ambient N) : G (z,y)=Y.indicator (fun v => Γ (Q.symm (z,v))) y := by
        by_cases hy : y∈Y
        · exact (indicator_of_mem ((hmem y).2 ⟨hz,hy⟩) _).trans
            (indicator_of_mem hy (fun v : Ambient N => Γ (Q.symm (z,v)))).symm
        · exact (indicator_of_notMem (fun h => hy ((hmem y).1 h).2) _).trans
            (indicator_of_notMem hy _).symm
      simp_rw [heq]
      rw [integral_indicator hY,show V z=Real.exp (-β*‖z‖^2) from indicator_of_mem hz _]
      exact (angular_sourceShiftMajorant_at_retained_cut hn (by omega) hρ t R M hR e he a ha
        hwidth S hS hsum g hg B hB z).2
    · have heq (y : Ambient N) : G (z,y)=0 :=
        indicator_of_notMem (fun h => hz ((hmem y).1 h).1) _
      simp [heq,V,hz]
  rw [← integral_indicator hD]
  change (∫ ξ,F ξ ∂angularFrequencyMeasure d)≤_
  have hcomp : (∫ ξ,F ξ ∂angularFrequencyMeasure d)=
      ∫ zy,G zy ∂((angularFrequencyMeasure K).prod (angularFrequencyMeasure N)) :=
    (hm.integral_comp Q.toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding F).symm
  rw [hcomp,integral_prod G hGi]
  apply (integral_mono hGi.integral_prod_left (hVi.const_mul C) hinner).trans_eq
  rw [integral_const_mul]
  change C*(∫ z,Z.indicator (fun z => Real.exp (-β*‖z‖^2)) z ∂angularFrequencyMeasure K)=_
  rw [integral_indicator hZ]
  dsimp only [C,normalizedGaussianCut,retainedShellNormalization]
  rw [angular_setIntegral_to_volume,angular_setIntegral_to_volume,pow_add,pow_add]
  have hπ : (2*π:ℝ)≠0 := by positivity
  have hs : Real.sqrt π≠0 := by positivity
  field_simp [hπ,hs]
  ring

end HighDimPolya

end
end

/-! ## Source Angular Fractions -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set Metric MeasureTheory Function
open scoped Classical ENNReal Pointwise InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace SourceAngularNet
variable {K : ℕ} {δ : ℝ} (P : SourceAngularNet K δ)

theorem smul_mem_cell_iff (a : ↥P.sites) {r : ℝ} (hr : 0<r) (z : Ambient K) :
    r • z∈P.cell a ↔ z∈P.cell a := by
  constructor
  · intro h b hb
    have h' := h b hb
    rw [real_inner_smul_left,real_inner_smul_left] at h'
    exact lt_of_mul_lt_mul_left h' hr.le
  · intro h b hb
    simpa only [real_inner_smul_left] using mul_lt_mul_of_pos_left (h b hb) hr

def sphereCell (a : ↥P.sites) : Set (sphere (0:Ambient K) 1) :=
  Subtype.val ⁻¹' P.cell a

def areaFraction (a : ↥P.sites) : ℝ≥0∞ :=
  (volume : Measure (Ambient K)).toSphere (P.sphereCell a) /
    (volume : Measure (Ambient K)).toSphere univ

theorem volume_sector_eq_ball_sdiff (a : ↥P.sites) :
    Ioo (0:ℝ) 1 • (Subtype.val '' P.sphereCell a) =
      ((ball (0:Ambient K) 1) ∩ P.cell a)\{0} := by
  ext z
  constructor
  · intro hz
    obtain ⟨r,hr,y,⟨u,hu,rfl⟩,rfl⟩ := Set.mem_smul.mp hz
    have he : ‖(u : Ambient K)‖=1 := by simpa only [mem_sphere,dist_zero_right] using u.2
    have hzr : ‖r • (u : Ambient K)‖=r := by
      rw [norm_smul,Real.norm_of_nonneg hr.1.le,he,mul_one]
    refine ⟨⟨?_,(P.smul_mem_cell_iff a hr.1 _).2 hu⟩,?_⟩
    · simpa only [mem_ball,dist_zero_right,hzr] using hr.2
    · intro h
      have hzero : r • (u : Ambient K)=0 := h
      rw [hzero,norm_zero] at hzr
      exact hr.1.ne' hzr.symm
  · rintro ⟨⟨hb,hc⟩,hz⟩
    have hr : ‖z‖∈Ioo (0:ℝ) 1 := ⟨norm_pos_iff.mpr hz,by simpa only [mem_ball,dist_zero_right] using hb⟩
    have hunit : sourceUnitDirection z∈sphere (0:Ambient K) 1 := by
      simpa only [mem_sphere,dist_zero_right] using norm_sourceUnitDirection hz
    have hsc : sourceUnitDirection z∈P.cell a :=
      (P.smul_mem_cell_iff a (inv_pos.mpr hr.1) _).2 hc
    refine Set.mem_smul.mpr ⟨‖z‖,hr,sourceUnitDirection z,⟨⟨_,hunit⟩,hsc,rfl⟩,?_⟩
    rw [sourceUnitDirection,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]

theorem areaFraction_eq_ball_ratio (hK : 0<K) (a : ↥P.sites) :
    P.areaFraction a=volume (ball (0:Ambient K) 1 ∩ P.cell a)/volume (ball (0:Ambient K) 1) := by
  have hdim : 0<Module.finrank ℝ (Ambient K) := by simpa [Ambient] using hK
  let : Nontrivial (Ambient K) := Module.nontrivial_of_finrank_pos hdim
  have hs : MeasurableSet (P.sphereCell a) :=
    (P.isOpen_cell a).measurableSet.preimage measurable_subtypeVal
  rw [areaFraction,Measure.toSphere_apply' _ hs,Measure.toSphere_apply_univ,P.volume_sector_eq_ball_sdiff,
    measure_sdiff_null (measure_singleton (0:Ambient K))]
  exact ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hdim.ne') (ENNReal.natCast_ne_top _)

theorem areaFraction_opposite (hK : 0<K) (a : ↥P.sites) :
    P.areaFraction (P.opposite a)=P.areaFraction a := by
  let B := ball (0:Ambient K) 1
  have hm : MeasurableSet (B∩P.cell (P.opposite a)) :=
    measurableSet_ball.inter (P.isOpen_cell _).measurableSet
  have hp : (fun z : Ambient K => -z) ⁻¹' (B∩P.cell (P.opposite a))=B∩P.cell a := by
    ext z
    change (-z∈B ∧ -z∈P.cell (P.opposite a)) ↔ (z∈B ∧ z∈P.cell a)
    simp only [B,mem_ball,dist_zero_right,norm_neg,P.neg_mem_cell_iff]
  have he : volume (B∩P.cell (P.opposite a))=volume (B∩P.cell a) := by
    calc
      _ = ((volume : Measure (Ambient K)).map Neg.neg) (B∩P.cell (P.opposite a)) := by
        rw [Measure.map_neg_eq_self]
      _ = _ := by rw [Measure.map_apply continuous_neg.measurable hm,hp]
  rw [P.areaFraction_eq_ball_ratio hK,P.areaFraction_eq_ball_ratio hK]
  exact congrArg (fun x : ℝ≥0∞ => x/volume B) he

theorem sum_areaFraction (hK : 0<K) : (∑ a : ↥P.sites,P.areaFraction a)=1 := by
  let B := ball (0:Ambient K) 1
  have hb₀ : volume B≠0 := isOpen_ball.measure_ne_zero _ (nonempty_ball.mpr one_pos)
  have hbtop : volume B≠⊤ := measure_ball_lt_top.ne
  have ha : ∀ᵐ z : Ambient K ∂volume,z∈⋃ a : ↥P.sites,P.cell a :=
    ae_iff.mpr (P.volume_compl_cells hK)
  have hu : volume (⋃ a : ↥P.sites,B∩P.cell a)=volume B := by
    rw [← inter_iUnion]
    apply measure_congr
    filter_upwards [ha] with z hz
    exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩
  have hdisj : Pairwise (Disjoint on fun a : ↥P.sites => B∩P.cell a) :=
    fun _ _ hab => (P.cell_pairwise hab).mono inter_subset_right inter_subset_right
  rw [measure_iUnion hdisj (fun a => measurableSet_ball.inter (P.isOpen_cell a).measurableSet),
    tsum_fintype] at hu
  simp only [P.areaFraction_eq_ball_ratio hK,div_eq_mul_inv,← Finset.sum_mul]
  change (∑ a : ↥P.sites,volume (B∩P.cell a))*(volume B)⁻¹=1
  rw [hu,ENNReal.mul_inv_cancel hb₀ hbtop]

end SourceAngularNet

theorem lintegral_source_cone_radial {K : ℕ} (hK : 0<K)
    (C : Set (Ambient K)) (hC : MeasurableSet C)
    (hscale : ∀ (r : ℝ),0<r → ∀ z : Ambient K,r • z∈C ↔ z∈C)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in C,f ‖z‖)=
      (volume : Measure (Ambient K)).toSphere (Subtype.val ⁻¹' C)*
        ∫⁻ r : Ioi (0:ℝ),f r.1 ∂Measure.volumeIoiPow (K-1) := by
  have hdim : Module.finrank ℝ (Ambient K)=K := by simp [Ambient]
  have hpos : 0<Module.finrank ℝ (Ambient K) := by simpa only [hdim] using hK
  let : Nontrivial (Ambient K) := Module.nontrivial_of_finrank_pos hpos
  let p := homeomorphUnitSphereProd (Ambient K)
  let S : Set (sphere (0:Ambient K) 1) := Subtype.val ⁻¹' C
  let χ := S.indicator (fun _ => (1:ℝ≥0∞))
  let H := fun x : sphere (0:Ambient K) 1 × Ioi (0:ℝ) => χ x.1*f x.2.1
  have hS : MeasurableSet S := hC.preimage measurable_subtypeVal
  have hp (z : ({0}ᶜ : Set (Ambient K))) :
      (p z).1∈S ↔ (z:Ambient K)∈C := by
    change ((p z).1 : Ambient K)∈C ↔ (z:Ambient K)∈C
    have hn : (z:Ambient K)≠0 := z.2
    simpa [p,homeomorphUnitSphereProd_apply_fst_coe] using
      hscale ‖(z:Ambient K)‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hn)) z.1
  have he (z : ({0}ᶜ : Set (Ambient K))) :
      H (p z)=C.indicator (fun y : Ambient K => f ‖y‖) z := by
    have hr : ((p z).2 : ℝ)=‖(z:Ambient K)‖ := homeomorphUnitSphereProd_apply_snd_coe _ _
    by_cases hz : (z:Ambient K)∈C
    · simp only [H,χ,indicator_of_mem ((hp z).2 hz),indicator_of_mem hz,one_mul,hr]
    · simp only [H,χ,indicator_of_notMem (fun h => hz ((hp z).1 h)),indicator_of_notMem hz,zero_mul]
  have hpolar := (volume : Measure (Ambient K)).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hpolar
  calc
    _ = ∫⁻ z,C.indicator (fun y : Ambient K => f ‖y‖) z := (lintegral_indicator hC _).symm
    _ = ∫⁻ z : ({0}ᶜ : Set (Ambient K)),
        C.indicator (fun y : Ambient K => f ‖y‖) z ∂(volume.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton (0:Ambient K)).compl,
        restrict_compl_singleton]
    _ = ∫⁻ z : ({0}ᶜ : Set (Ambient K)),H (p z) ∂(volume.comap Subtype.val) :=
      lintegral_congr (fun z => (he z).symm)
    _ = ∫⁻ x,H x ∂((volume : Measure (Ambient K)).toSphere.prod (Measure.volumeIoiPow (K-1))) :=
      hpolar.lintegral_comp_emb p.measurableEmbedding H
    _ = _ := by
      have hχ : Measurable χ := measurable_const.indicator hS
      have hfr : Measurable (fun r : Ioi (0:ℝ) => f r.1) := hf.comp measurable_subtypeVal
      calc
        _ = (∫⁻ v,χ v ∂(volume : Measure (Ambient K)).toSphere)*
            (∫⁻ r : Ioi (0:ℝ),f r.1 ∂Measure.volumeIoiPow (K-1)) :=
          lintegral_prod_mul hχ.aemeasurable hfr.aemeasurable
        _ = _ := by simp [χ,lintegral_indicator hS,S]

theorem SourceAngularNet.radial_lintegral_eq_areaFraction {K : ℕ} {δ : ℝ} (P : SourceAngularNet K δ)
    (hK : 0<K) (a : ↥P.sites) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in P.cell a,f ‖z‖)=P.areaFraction a*(∫⁻ z : Ambient K,f ‖z‖) := by
  have hcone := lintegral_source_cone_radial hK (P.cell a) (P.isOpen_cell a).measurableSet
    (fun r hr z => P.smul_mem_cell_iff a hr z) f hf
  have hfull := lintegral_source_cone_radial hK (univ : Set (Ambient K)) MeasurableSet.univ
    (fun _ _ _ => by simp) f hf
  simp only [Measure.restrict_univ,preimage_univ] at hfull
  let ν := (volume : Measure (Ambient K)).toSphere
  have hν₀ : ν univ ≠ 0 := by
    change (volume : Measure (Ambient K)).toSphere univ≠0
    rw [Measure.toSphere_apply_univ,show Module.finrank ℝ (Ambient K)=K by simp [Ambient]]
    exact mul_ne_zero (by exact_mod_cast hK.ne') (isOpen_ball.measure_ne_zero _ (nonempty_ball.mpr one_pos))
  have hνtop : ν univ ≠ ⊤ := by
    change (volume : Measure (Ambient K)).toSphere univ≠⊤
    rw [Measure.toSphere_apply_univ,show Module.finrank ℝ (Ambient K)=K by simp [Ambient]]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
  rw [hcone,hfull,areaFraction,← mul_assoc,ENNReal.div_mul_cancel hν₀ hνtop]; rfl

end HighDimPolya

end
end

/-! ## Source Conical Angular Mass -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory
open scoped ENNReal Classical
set_option backward.isDefEq.respectTransparency false

theorem SourceAngularNet.radial_restriction_lintegral_eq_areaFraction {K : ℕ} {δ : ℝ}
    (P : SourceAngularNet K δ) (hK : 0<K) (a : ↥P.sites)
    (B : Set ℝ) (hB : MeasurableSet B) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in P.cell a ∩ (fun z : Ambient K => ‖z‖) ⁻¹' B,f ‖z‖)=
      P.areaFraction a*(∫⁻ z in (fun z : Ambient K => ‖z‖) ⁻¹' B,f ‖z‖) := by
  let D := (fun z : Ambient K => ‖z‖) ⁻¹' B
  have hD : MeasurableSet D := hB.preimage continuous_norm.measurable
  have he : (fun z : Ambient K => B.indicator f ‖z‖)=D.indicator (fun z => f ‖z‖) := by
    funext z
    by_cases hz : ‖z‖∈B
    · rw [indicator_of_mem hz,indicator_of_mem (show z∈D from hz)]
    · rw [indicator_of_notMem hz,indicator_of_notMem (show z∉D from hz)]
  have hm := P.radial_lintegral_eq_areaFraction hK a (B.indicator f) (hf.indicator hB)
  rw [he,lintegral_indicator hD,lintegral_indicator hD,Measure.restrict_restrict hD,
    inter_comm D (P.cell a)] at hm
  exact hm

theorem SourceAngularNet.conical_lintegral_eq_areaFraction {K : ℕ} {δ : ℝ}
    (P : SourceAngularNet K δ) (hK : 0<K) (l h : ℝ) (i : ↥P.sites × SourceRadialBand)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in P.conical l h i,f ‖z‖)=
      P.areaFraction i.1*(∫⁻ z in (i.2.region l h : Set (Ambient K)),f ‖z‖) := by
  rcases i with ⟨a,r⟩
  cases r
  · exact P.radial_restriction_lintegral_eq_areaFraction hK a (Ioo 0 l) measurableSet_Ioo f hf
  · exact P.radial_restriction_lintegral_eq_areaFraction hK a (Ioo l h) measurableSet_Ioo f hf
  · exact P.radial_restriction_lintegral_eq_areaFraction hK a (Ioi h) measurableSet_Ioi f hf

end HighDimPolya

end
end

/-! ## Source Radius Concentration -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem source_nonprincipal_sq_deviation {K : ℕ} {R τ : ℝ}
    (hR : 0<R) (hR₂ : R^2=(K:ℝ)/2) (hτ : 0<τ) (hτ' : τ<1)
    {z : Ambient K} (hz : z∉SourceRadialBand.principal.region ((1-τ)*R) ((1+τ)*R)) :
    τ*((K:ℝ)/2)≤|‖z‖^2-(K:ℝ)/2| := by
  by_cases hl : ‖z‖≤(1-τ)*R
  · have hlsq := pow_le_pow_left₀ (norm_nonneg z) hl 2
    rw [mul_pow,hR₂] at hlsq
    have hp : (1-τ)^2≤1-τ := by
      nlinarith only [mul_nonneg hτ.le (sub_nonneg.mpr hτ'.le)]
    have hh := hlsq.trans (mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ)≤(K:ℝ)/2))
    exact (by linarith only [hh] : τ*((K:ℝ)/2)≤ -(‖z‖^2-(K:ℝ)/2)).trans (neg_le_abs _)
  · have hu : (1+τ)*R≤‖z‖ := by
      by_contra! hlt
      exact hz ⟨lt_of_not_ge hl,hlt⟩
    have husq := pow_le_pow_left₀ (show 0≤(1+τ)*R by positivity) hu 2
    rw [mul_pow,hR₂] at husq
    have hp : 1+τ≤(1+τ)^2 := by nlinarith only [hτ,sq_nonneg τ]
    have hh := (mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ)≤(K:ℝ)/2)).trans husq
    exact (by linarith only [hh] : τ*((K:ℝ)/2)≤ ‖z‖^2-(K:ℝ)/2).trans (le_abs_self _)

theorem source_nonprincipal_gaussian_bound {K : ℕ} (hK : 1≤K) {R τ β C : ℝ}
    (hR : 0<R) (hR₂ : R^2=(K:ℝ)/2) (hτ : 0<τ) (hτ' : τ<1)
    (hβ : 1/2≤β) (hβ' : β≤1) (hC : (K:ℝ)*(1-β)≤C) :
    (∫ z in (SourceRadialBand.principal.region ((1-τ)*R) ((1+τ)*R) : Set (Ambient K))ᶜ,
      Real.exp (-β*‖z‖^2))/Real.sqrt π^K≤128*(64+C^4)*Real.exp C/(τ^4*(K:ℝ)^2) := by
  let D : Set (Ambient K) := (SourceRadialBand.principal.region ((1-τ)*R) ((1+τ)*R))ᶜ
  let t := τ*((K:ℝ)/2)
  let g := fun z : Ambient K => Real.exp (-β*‖z‖^2)
  let f := fun z : Ambient K => (‖z‖^2-(K:ℝ)/2)^4*g z
  have hk : (0:ℝ)<K := Nat.cast_pos.mpr hK
  have ht : 0<t := by dsimp [t]; positivity
  have hβpos : 0<β := by linarith
  have hD : MeasurableSet D :=
    (SourceRadialBand.principal.isOpen_region ((1-τ)*R) ((1+τ)*R)).measurableSet.compl
  have hi : Integrable g := integrable_volume_gaussian hβpos
  have hfi : Integrable f :=
    integrable_retainedGaussian_centered_fourth (by omega) hβpos ((K:ℝ)/2)
  have hle : (∫ z in D,g z)≤(t^4)⁻¹*(∫ z,f z) := by
    rw [← integral_indicator hD,← integral_const_mul]
    apply integral_mono (hi.indicator hD) (hfi.const_mul _)
    intro z
    have hpow : 0≤(‖z‖^2-(K:ℝ)/2)^4 := by positivity
    by_cases hz : z∈D
    · rw [indicator_of_mem hz]
      have hdev := source_nonprincipal_sq_deviation hR hR₂ hτ hτ' hz
      have hdev₄ := pow_le_pow_left₀ ht.le hdev 4
      rw [← abs_pow,abs_of_nonneg hpow] at hdev₄
      have hc : 1≤(t^4)⁻¹*(‖z‖^2-(K:ℝ)/2)^4 := by
        rw [← inv_mul_cancel₀ (pow_pos ht 4).ne']
        exact mul_le_mul_of_nonneg_left hdev₄ (by positivity)
      calc
        g z = 1*g z := (one_mul _).symm
        _ ≤ ((t^4)⁻¹*(‖z‖^2-(K:ℝ)/2)^4)*g z :=
          mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
        _ = (t^4)⁻¹*f z := by dsimp [f]; ring
    · rw [indicator_of_notMem hz]
      exact mul_nonneg (by positivity) (mul_nonneg hpow (Real.exp_pos _).le)
  have hmoment := retainedGaussian_centered_fourth_le hK hβ hβ' hC
  calc
    _ ≤ (t^4)⁻¹*(∫ z,f z)/Real.sqrt π^K :=
      div_le_div_of_nonneg_right hle (by positivity)
    _ = (t^4)⁻¹*((∫ z,f z)/Real.sqrt π^K) := mul_div_assoc _ _ _
    _ ≤ (t^4)⁻¹*(8*(64+C^4)*Real.exp C*(K:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = _ := by
      dsimp [t]
      field_simp [hτ.ne',hk.ne']
      ring

end HighDimPolya

end
end
