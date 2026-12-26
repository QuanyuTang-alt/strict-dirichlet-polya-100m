/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Localization.Slices
import Mathlib.Tactic

/-! # Fixed-power moments in the primary frame -/

/-! ## A geometric box bound on a coordinate slice

The retained transverse coordinates are original coordinates.  A
measurable support may impose further restrictions; only its actual
box containment and squared-radius lower bound are used.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem angular_box_fixedPowerSlice {n q : ℕ} (hn : 0<n)
    (M : ℕ) (i : Fin ((n+q)+1)) (s : Ambient 1)
    (f : Fin q → Fin (n+q)) (hf : Function.Injective f)
    (a b : Fin q → ℝ) (H : ℝ)
    (hρ : 1/2≤retainedRadialRate ((((n+q)+1:ℕ):ℝ)/2) (q+1))
    (S : Set (Ambient (n+q))) (hS : MeasurableSet S)
    (hbox : ∀ y∈S,(retainedFrameSplit f hf y).1∈euclideanBox a b)
    (hradius : ∀ y∈S,H≤(s 0)^2+‖(retainedFrameSplit f hf y).1‖^2) :
    let Q := coordinateFrequencySplit i
    let F := fun y : Ambient (n+q) =>
      if y∈S then fixedPowerShell M (‖Q.symm (s,y)‖^2-(((n+q)+1:ℕ):ℝ)/2) else 0
    Integrable F (angularFrequencyMeasure (n+q)) ∧
      (∫ y,F y ∂angularFrequencyMeasure (n+q))≤
        angularSliceDensity ((n+q)+1)*fixedPowerShellMass M*
          ((volume (euclideanBox a b)).toReal/Real.sqrt π^q)*
            Real.exp (-(s 0)^2/4-H/4) := by
  dsimp only
  let Q := coordinateFrequencySplit i
  let P := retainedFrameSplit f hf
  let p : ℝ := (((n+q)+1:ℕ):ℝ)/2
  let ρ := retainedRadialRate p (q+1)
  let B := euclideanBox a b
  let F := fun y : Ambient (n+q) =>
    if y∈S then fixedPowerShell M (‖Q.symm (s,y)‖^2-p) else 0
  let G := fun zy : Ambient q × Ambient n =>
    if zy.1∈B ∧ H≤(s 0)^2+‖zy.1‖^2 then
      fixedPowerShell M (‖zy.2‖^2-p+((s 0)^2+‖zy.1‖^2)) else 0
  have hnorm (y : Ambient (n+q)) :
      ‖Q.symm (s,y)‖^2=(s 0)^2+‖y‖^2 := by
    have hh := coordinateFrequencySplit_norm_sq i (Q.symm (s,y))
    have hi := coordinateFrequencySplit_first i (Q.symm (s,y))
    simp only [Q,Q.apply_symm_apply] at hi hh
    rw [← hi] at hh
    exact hh
  have hFbase : Integrable (fun y : Ambient (n+q) =>
      fixedPowerShell M (‖Q.symm (s,y)‖^2-p)) (angularFrequencyMeasure (n+q)) := by
    have hh := integrable_angular_fixedPowerShell (n := n+q) M p ((s 0)^2)
    apply hh.congr
    exact Filter.Eventually.of_forall fun y => by
      change fixedPowerShell M (‖y‖^2-p+(s 0)^2)=
        fixedPowerShell M (‖Q.symm (s,y)‖^2-p)
      rw [hnorm]
      congr 1
      ring
  have hFi : Integrable F (angularFrequencyMeasure (n+q)) := hFbase.indicator hS
  have hGbase : Integrable (fun zy : Ambient q × Ambient n =>
      fixedPowerShell M (‖zy.2‖^2-p+((s 0)^2+‖zy.1‖^2)))
      ((angularFrequencyMeasure q).prod (angularFrequencyMeasure n)) := by
    have hh := integrable_angular_fixedPowerShell (n := n+q) M p ((s 0)^2)
    apply ((retainedFrameSplit_angular_measurePreserving f hf).integrable_comp_emb
      P.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp
    apply hh.congr
    exact Filter.Eventually.of_forall fun y => by
      change fixedPowerShell M (‖y‖^2-p+(s 0)^2)=_
      rw [retainedFrameSplit_norm_sq f hf]
      congr 1
      ring
  have hBG : MeasurableSet {zy : Ambient q × Ambient n |
      zy.1∈B ∧ H≤(s 0)^2+‖zy.1‖^2} :=
    ((measurableSet_euclideanBox a b).preimage measurable_fst).inter
      (isClosed_le continuous_const (by
        fun_prop : Continuous (fun zy : Ambient q × Ambient n =>
          (s 0)^2+‖zy.1‖^2))).measurableSet
  have hGi : Integrable G ((angularFrequencyMeasure q).prod (angularFrequencyMeasure n)) := by
    apply (hGbase.indicator hBG).congr
    exact Filter.Eventually.of_forall fun zy => by
      by_cases hz : zy.1∈B ∧ H≤(s 0)^2+‖zy.1‖^2
      · rw [Set.indicator_of_mem hz]; exact (ite_eq_left hz).symm
      · rw [Set.indicator_of_notMem hz]; exact (ite_eq_right hz).symm
  have hFG (y : Ambient (n+q)) : F y≤G (P y) := by
    dsimp only [F,G]
    by_cases hy : y∈S
    · rw [ite_eq_left hy,ite_eq_left ⟨hbox y hy,hradius y hy⟩,hnorm,
        retainedFrameSplit_norm_sq f hf]
      exact le_of_eq (by congr 1; ring)
    · rw [ite_eq_right hy]
      split
      · exact (fixedPowerShell_pos _ _).le
      · exact le_rfl
  have hcmp := integral_mono hFi
    ((retainedFrameSplit_angular_measurePreserving f hf).integrable_comp_of_integrable hGi) hFG
  change (∫ y,F y ∂angularFrequencyMeasure (n+q))≤
    ∫ y,G (P y) ∂angularFrequencyMeasure (n+q) at hcmp
  rw [(retainedFrameSplit_angular_measurePreserving f hf).integral_comp
    P.toHomeomorph.toMeasurableEquiv.measurableEmbedding G,integral_prod G hGi] at hcmp
  let C := radialWeylDensity ((n+q)+1)*(2*π)^(q+1)/Real.sqrt π^(q+1)*
    fixedPowerShellMass M
  let D := C*Real.exp (-(s 0)^2/4-H/4)
  have hC : 0≤C := by
    dsimp [C]
    positivity [radialWeylDensity_pos (d := (n+q)+1) (by omega),
      fixedPowerShellMass_nonneg M]
  have hinner (z : Ambient q) :
      (∫ y : Ambient n,G (z,y) ∂angularFrequencyMeasure n)≤
        B.indicator (fun _ => D) z := by
    dsimp only [G]
    by_cases hz : z∈B ∧ H≤(s 0)^2+‖z‖^2
    · simp only [ite_eq_left hz,Set.indicator_of_mem hz.1]
      have hh := angular_fixedPowerShell_retained_bound (K := q+1) hn M hρ
        ((s 0)^2+‖z‖^2)
      simp only [← Nat.add_assoc] at hh
      have he : -ρ*((s 0)^2+‖z‖^2)≤-(s 0)^2/4-H/4 := by
        have hρ' : 1/2≤ρ := hρ
        nlinarith only [hρ',hz.2,sq_nonneg (s 0),sq_nonneg ‖z‖,
          mul_le_mul_of_nonneg_right hρ' (add_nonneg (sq_nonneg (s 0)) (sq_nonneg ‖z‖))]
      apply hh.trans
      convert mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC using 1;
        dsimp only [C,D,ρ,p]; ring
    · simp only [ite_eq_right hz,integral_zero]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg hC (Real.exp_pos _).le) z
  have hDi : Integrable (B.indicator (fun _ => D)) (angularFrequencyMeasure q) := by
    apply (integrable_indicator_iff (measurableSet_euclideanBox a b)).mpr
    exact integrableOn_const (by
      apply ne_of_lt
      rw [angularFrequencyMeasure,smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_euclideanBox_lt_top a b))
  refine ⟨hFi,hcmp.trans ((integral_mono hGi.integral_prod_left hDi hinner).trans_eq ?_)⟩
  rw [integral_indicator (measurableSet_euclideanBox a b),integral_const,
    Measure.real,Measure.restrict_apply_univ,angularFrequencyMeasure,
    smul_apply,smul_eq_mul]
  change (ENNReal.ofReal (((2*π:ℝ)^q)⁻¹)*volume (euclideanBox a b)).toReal*D=_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  dsimp only [D,C,angularSliceDensity,B]
  rw [pow_succ,pow_succ]
  have hπ : (2*π:ℝ)^q≠0 := by positivity
  have hsπ : Real.sqrt π≠0 := by positivity
  have hsqπ : Real.sqrt π^q≠0 := by positivity
  field_simp

end HighDimPolya

end
end

/-! ## Original primary coordinates after removing one slice coordinate

At most one primary coordinate is removed.  Every remaining coordinate
is retained literally, including the active coordinate when distinct.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem exists_primarySliceCoordinates {N J : ℕ}
    (g : Fin (J+1) → Fin (N+1)) (hg : Function.Injective g) (i : Fin (N+1)) :
    ∃ (q : ℕ) (u : Fin q → Fin (J+1)) (f : Fin q → Fin N),
      J≤q ∧ q≤J+1 ∧ Function.Injective u ∧ Function.Injective f ∧
      (∀ k,coordinateComplement i (f k)=g (u k)) ∧
      (∀ j,g j≠i → ∃ k,u k=j) := by
  let S := Finset.univ.filter (fun j : Fin (J+1) => g j≠i)
  let T := Finset.univ.filter (fun j : Fin (J+1) => g j=i)
  have hT : T.card≤1 := Finset.card_le_one.mpr fun j hj k hk =>
    hg ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)
  have htotal : S.card+T.card=J+1 := by
    simpa only [S,T,not_ne_iff,Finset.card_univ,Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j => g j≠i)
  let v : Fin S.card ≃ S := (Fintype.equivFinOfCardEq
    (by simp : Fintype.card S=S.card)).symm
  let u : Fin S.card → Fin (J+1) := fun k => (v k).val
  have hu : Function.Injective u := Subtype.val_injective.comp v.injective
  have hne (k : Fin S.card) : g (u k)≠i := (Finset.mem_filter.mp (v k).property).2
  let f : Fin S.card → Fin N := fun k => (coordinateComplement_exists i (g (u k)) (hne k)).choose
  have hfcoord (k : Fin S.card) : coordinateComplement i (f k)=g (u k) :=
    (coordinateComplement_exists i (g (u k)) (hne k)).choose_spec
  have hf : Function.Injective f := fun j k h => hu (hg (by
    rw [← hfcoord j,← hfcoord k,h]))
  refine ⟨S.card,u,f,by omega,by omega,hu,hf,hfcoord,?_⟩
  intro j hj
  let jS : S := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  refine ⟨v.symm jS,?_⟩
  change (v (v.symm jS)).val=j
  rw [v.apply_symm_apply]

lemma primaryBandBox_active_sq {J m : ℕ} {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1)) (hr : |r (Fin.last J)|≤1/1000)
    {u : Ambient (J+1)} (hu : u∈primaryBandBox J m σ r) :
    (m:ℝ)^2≤(u (Fin.last J))^2 := by
  have hlo := hu.1 (Fin.last J)
  have hhi := hu.2 (Fin.last J)
  change primaryBandLower J m σ r (Fin.last J)≤u (Fin.last J) at hlo
  change u (Fin.last J)≤primaryBandUpper J m σ r (Fin.last J) at hhi
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  rcases hσ with rfl | rfl
  · simp [primaryBandLower] at hlo
    nlinarith [(abs_le.mp hr).1]
  · norm_num [primaryBandUpper] at hhi
    nlinarith [(abs_le.mp hr).2]

lemma primarySliceBox_normalized_volume {q J m : ℕ}
    (u : Fin q → Fin (J+1)) (hu : Function.Injective u) (hJ : J≤q)
    (σ : ℝ) (r : Ambient (J+1)) :
    (volume (euclideanBox (fun k => primaryBandLower J m σ r (u k))
      (fun k => primaryBandUpper J m σ r (u k)))).toReal/Real.sqrt π^q≤
        6*Real.exp (-(J:ℝ)/2) := by
  let a := fun k => primaryBandLower J m σ r (u k)
  let b := fun k => primaryBandUpper J m σ r (u k)
  let t := fun k => if u k=Fin.last J then (43/8:ℝ) else 1
  have hwidth (k : Fin q) : b k-a k=(1/5:ℝ)*t k := by
    by_cases hk : u k=Fin.last J
    · dsimp only [a,b,t]
      rw [hk]
      by_cases hs : σ=1 <;> simp [primaryBandLower,primaryBandUpper,hs] <;> ring
    · have hv : (u k).val≠J := by
        intro hv
        exact hk (Fin.ext hv)
      simp [a,b,t,hk,primaryBandLower,primaryBandUpper,hv]
      ring
  have ht (k : Fin q) : 0≤t k := by dsimp [t]; split <;> norm_num
  have hprod : (∏ k,t k)≤6 := by
    by_cases hex : ∃ k,u k=Fin.last J
    · obtain ⟨k,hk⟩ := hex
      rw [Finset.prod_eq_single k]
      · norm_num [t,hk]
      · intro j _ hj
        have hj' : u j≠Fin.last J := fun h => hj (hu (h.trans hk.symm))
        simp [t,hj']
      · simp
    · have ht1 (k : Fin q) : t k=1 := by simp [t,not_exists.mp hex k]
      simp only [ht1,Finset.prod_const_one]
      norm_num
  have hv : (volume (euclideanBox a b)).toReal≤6*(1/5:ℝ)^q := by
    rw [volume_euclideanBox,ENNReal.toReal_prod]
    have hreal (k : Fin q) :
        (ENNReal.ofReal (b k-a k)).toReal=(1/5:ℝ)*t k := by
      rw [hwidth,ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (ht k))]
    simp_rw [hreal]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left hprod (by positivity : (0:ℝ)≤(1/5:ℝ)^q)).trans_eq
      (by ring)
  have hden : 1≤Real.sqrt π^q := one_le_pow₀
    (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
  have hv' : (volume (euclideanBox a b)).toReal/Real.sqrt π^q≤6*(1/5:ℝ)^q := by
    apply (div_le_iff₀ (by positivity : 0<Real.sqrt π^q)).mpr
    exact hv.trans (le_mul_of_one_le_right (by positivity) hden)
  have he : Real.exp (-(q:ℝ)/2)≤Real.exp (-(J:ℝ)/2) := by
    apply Real.exp_le_exp.mpr
    have hJ' : (J:ℝ)≤q := by exact_mod_cast hJ
    linarith
  exact hv'.trans (mul_le_mul_of_nonneg_left ((fifth_pow_le_exp q).trans he) (by norm_num))

end HighDimPolya

end
end

/-! ## Primary-band decay on every original fixed Fourier coordinate

The active coordinate may equal the slice coordinate.  Removing it
leaves its decay in the fixed coordinate instead of discarding it.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primaryBandCoordinates {d J : ℕ} (g : Fin (J+1) → Fin d)
    (ξ : Ambient d) : Ambient (J+1) :=
  WithLp.toLp 2 (fun j => ξ (g j))

@[fun_prop] lemma continuous_primaryBandCoordinates {d J : ℕ}
    (g : Fin (J+1) → Fin d) : Continuous (primaryBandCoordinates g) := by
  unfold primaryBandCoordinates
  fun_prop

theorem angular_primaryBand_fixedPowerSlice {N J m : ℕ}
    (hretain : 4*(J+3)≤N+1) (M : ℕ)
    (g : Fin (J+1) → Fin (N+1)) (hg : Function.Injective g)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1))
    (hr : |r (Fin.last J)|≤1/1000) (i : Fin (N+1)) (s : Ambient 1) :
    let Q := coordinateFrequencySplit i
    let F := fun y : Ambient N =>
      if primaryBandCoordinates g (Q.symm (s,y))∈primaryBandBox J m σ r then
        fixedPowerShell M (‖Q.symm (s,y)‖^2-((N+1:ℕ):ℝ)/2) else 0
    Integrable F (angularFrequencyMeasure N) ∧
      (∫ y,F y ∂angularFrequencyMeasure N)≤
        angularSliceDensity (N+1)*(6*fixedPowerShellMass M)*
          Real.exp (-(J:ℝ)/2-(m:ℝ)^2/4-(s 0)^2/4) := by
  dsimp only
  obtain ⟨q,u,f,hJ,hq,hu,hf,hcoord,hcover⟩ := exists_primarySliceCoordinates g hg i
  obtain ⟨n,hn,rfl⟩ : ∃ n : ℕ,0<n ∧ N=n+q := by
    refine ⟨N-q,by omega,by omega⟩
  let Q := coordinateFrequencySplit i
  let P := retainedFrameSplit f hf
  let a := fun k => primaryBandLower J m σ r (u k)
  let b := fun k => primaryBandUpper J m σ r (u k)
  let S := {y : Ambient (n+q) |
    primaryBandCoordinates g (Q.symm (s,y))∈primaryBandBox J m σ r}
  have hS : MeasurableSet S :=
    (measurableSet_euclideanBox (primaryBandLower J m σ r)
      (primaryBandUpper J m σ r)).preimage
        ((continuous_primaryBandCoordinates g).comp
          (Q.symm.continuous.comp (continuous_const.prodMk continuous_id))).measurable
  have hsel (y : Ambient (n+q)) (k : Fin q) :
      (P y).1 k=Q.symm (s,y) (g (u k)) := by
    have hh := coordinateFrequencySplit_second i (Q.symm (s,y)) (f k)
    change (Q (Q.symm (s,y))).2 (f k)=Q.symm (s,y) (coordinateComplement i (f k)) at hh
    rw [Q.apply_symm_apply,hcoord k] at hh
    exact (retainedFrameSplit_fst f hf y k).trans hh
  have hbox (y : Ambient (n+q)) (hy : y∈S) : (P y).1∈euclideanBox a b := by
    constructor <;> intro k
    · change a k≤(P y).1 k
      rw [hsel]
      exact hy.1 (u k)
    · change (P y).1 k≤b k
      rw [hsel]
      exact hy.2 (u k)
  have hfixed (y : Ambient (n+q)) : Q.symm (s,y) i=s 0 := by
    have hh := coordinateFrequencySplit_first i (Q.symm (s,y))
    change (Q (Q.symm (s,y))).1 0=Q.symm (s,y) i at hh
    rw [Q.apply_symm_apply] at hh
    exact hh.symm
  have hradius (y : Ambient (n+q)) (hy : y∈S) :
      (m:ℝ)^2≤(s 0)^2+‖(P y).1‖^2 := by
    have hh := primaryBandBox_active_sq hσ r hr hy
    change (m:ℝ)^2≤(Q.symm (s,y) (g (Fin.last J)))^2 at hh
    by_cases hi : g (Fin.last J)=i
    · rw [hi,hfixed] at hh
      exact hh.trans (le_add_of_nonneg_right (sq_nonneg _))
    · obtain ⟨k,hk⟩ := hcover (Fin.last J) hi
      have hnorm : ((P y).1 k)^2≤‖(P y).1‖^2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ((P y).1 j)) (Finset.mem_univ k)
      rw [hsel,hk] at hnorm
      exact (hh.trans hnorm).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hρ : 1/2≤retainedRadialRate ((((n+q)+1:ℕ):ℝ)/2) (q+1) := by
    have hd : (0:ℝ)<((n+q)+1:ℕ) := by positivity
    have he : retainedRadialRate ((((n+q)+1:ℕ):ℝ)/2) (q+1)=
        1-((q:ℝ)+3)/(((n+q)+1:ℕ):ℝ) := by
      unfold retainedRadialRate
      push_cast
      field_simp
      ring
    have hd' : 4*((J:ℝ)+3)≤((n+q)+1:ℕ) := by exact_mod_cast hretain
    have hq' : (q:ℝ)≤(J:ℝ)+1 := by exact_mod_cast hq
    have hdiv : ((q:ℝ)+3)/(((n+q)+1:ℕ):ℝ)≤1/2 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith only [hd',hq',Nat.cast_nonneg (α := ℝ) J]
    rw [he]
    linarith only [hdiv]
  have hbound := angular_box_fixedPowerSlice hn M i s f hf a b ((m:ℝ)^2) hρ S hS hbox hradius
  refine ⟨hbound.1,hbound.2.trans ?_⟩
  have hvol := primarySliceBox_normalized_volume u hu hJ σ r (m := m)
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvol (mul_nonneg
      (angularSliceDensity_nonneg (d := (n+q)+1) (by omega)) (fixedPowerShellMass_nonneg M)))
        (Real.exp_pos (-(s 0)^2/4-(m:ℝ)^2/4)).le
  apply hh.trans_eq
  rw [show -(J:ℝ)/2-(m:ℝ)^2/4-(s 0)^2/4 =
    -(J:ℝ)/2+(-(s 0)^2/4-(m:ℝ)^2/4) by ring,Real.exp_add]
  ring

end HighDimPolya

end
end

/-! ## Profile powers on the original frequency space

Product integrability precedes all coordinate changes and Fubini.
The Gaussian majorant below is used only to establish integrability;
the mass bound uses the retained radial estimate with its original
full-dimensional Weyl constant.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

def primaryWeightedProfileChart {n J K : ℕ} (hK : 1≤K)
    (p t : ℝ) (M N k : ℕ) (q : (Ambient K × Ambient (J+1)) × Ambient n) : ℝ :=
  let s := ‖q.2‖^2-p+‖q.1.2‖^2+‖q.1.1‖^2
  (1+(primaryPowerLift hK q.1.1).val)^M*(1+|s|)^N*
    liftedProfile t (primaryPowerLift hK q.1.1) s^k

lemma primaryWeightedProfileChart_nonneg {n J K : ℕ} (hK : 1≤K)
    (p t : ℝ) (M N k : ℕ) (q : (Ambient K × Ambient (J+1)) × Ambient n) :
    0≤primaryWeightedProfileChart hK p t M N k q := by
  unfold primaryWeightedProfileChart
  exact mul_nonneg (mul_nonneg
    (pow_nonneg (by linarith [(primaryPowerLift hK q.1.1).property]) M) (by positivity))
    (pow_nonneg (liftedProfile_pos _ _ _).le k)

lemma measurable_primaryWeightedProfileChart {n J K : ℕ} (hK : 1≤K)
    (p t : ℝ) (M N k : ℕ) :
    Measurable (primaryWeightedProfileChart (n := n) (J := J) hK p t M N k) := by
  have hB : Continuous (fun q : (Ambient K × Ambient (J+1)) × Ambient n =>
      (primaryPowerLift hK q.1.1).val) := by
    dsimp only [primaryPowerLift]
    fun_prop
  have hs : Continuous (fun q : (Ambient K × Ambient (J+1)) × Ambient n =>
      ‖q.2‖^2-p+‖q.1.2‖^2+‖q.1.1‖^2) := by fun_prop
  exact (((continuous_const.add hB).pow M).mul
    ((continuous_const.add hs.abs).pow N)).measurable.mul
      ((measurable_liftedProfile t
        (fun q : (Ambient K × Ambient (J+1)) × Ambient n => primaryPowerLift hK q.1.1)
        (fun q : (Ambient K × Ambient (J+1)) × Ambient n =>
          ‖q.2‖^2-p+‖q.1.2‖^2+‖q.1.1‖^2) hB.measurable hs.measurable).pow_const k)

set_option maxHeartbeats 400000 in
lemma primaryWeightedProfileChart_integrable {n J K : ℕ} (hK : 1≤K)
    (p t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K) :
    Integrable (primaryWeightedProfileChart (n := n) (J := J) hK p t M N k)
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) := by
  let L : ℝ := (M:ℝ)+4*(k:ℝ)/profileRatio t
  let A : ℝ := L/(K:ℝ)
  let C : ℝ := liftedEnvelopeConstant t^k*Real.exp (L/2)*
    fixedPowerShellConstant (N+k)*Real.exp (p/4)
  let g (q : (Ambient K × Ambient (J+1)) × Ambient n) : ℝ :=
    C*(Real.exp (-(1/8:ℝ)*‖q.1.1‖^2)*
      Real.exp (-(1/8:ℝ)*‖q.1.2‖^2)*Real.exp (-(1/8:ℝ)*‖q.2‖^2))
  have hi : Integrable g
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) :=
    (((integrable_angular_gaussian (d := K) (by norm_num : (0:ℝ)<1/8)).mul_prod
      (integrable_angular_gaussian (d := J+1) (by norm_num : (0:ℝ)<1/8))).mul_prod
        (integrable_angular_gaussian (d := n) (by norm_num : (0:ℝ)<1/8))).const_mul C
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hA : A≤1/8 := by
    apply (div_le_iff₀ hK0).mpr
    change 8*L≤(K:ℝ) at hscale
    linarith
  apply hi.mono' (measurable_primaryWeightedProfileChart hK p t M N k).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun q => by
    rw [Real.norm_of_nonneg (primaryWeightedProfileChart_nonneg hK p t M N k q)]
    let s := ‖q.2‖^2-p+‖q.1.2‖^2+‖q.1.1‖^2
    have hb := liftedProfile_weighted_power_shell t (primaryPowerLift hK q.1.1)
      (primaryPowerLift_half hK q.1.1) s M N hk
    have hh := mul_le_mul_of_nonneg_left (fixedPowerShell_gaussian (N+k) s)
      (show 0≤liftedEnvelopeConstant t^k*Real.exp (L*(primaryPowerLift hK q.1.1).val)
        from mul_nonneg (pow_nonneg (liftedEnvelopeConstant_pos t).le k) (Real.exp_pos _).le)
    apply hb.trans (hh.trans _)
    have he : L*(primaryPowerLift hK q.1.1).val-s/4 ≤
        L/2+p/4-(1/8:ℝ)*‖q.1.1‖^2-(1/8:ℝ)*‖q.1.2‖^2-(1/8:ℝ)*‖q.2‖^2 := by
      have hAz := mul_le_mul_of_nonneg_right hA (sq_nonneg ‖q.1.1‖)
      have hrewrite : L*(primaryPowerLift hK q.1.1).val-s/4 =
          L/2+p/4+(L/(K:ℝ))*‖q.1.1‖^2-
            ‖q.1.1‖^2/4-‖q.1.2‖^2/4-‖q.2‖^2/4 := by
        dsimp [primaryPowerLift,s]; ring
      rw [hrewrite]
      change (L/(K:ℝ))*‖q.1.1‖^2≤(1/8:ℝ)*‖q.1.1‖^2 at hAz
      nlinarith only [hAz,sq_nonneg ‖q.1.2‖,sq_nonneg ‖q.2‖]
    have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (mul_nonneg (pow_nonneg (liftedEnvelopeConstant_pos t).le k)
        (fixedPowerShellConstant_pos (N+k)).le)
    convert hm using 1
    · rw [sub_eq_add_neg,Real.exp_add]; ring_nf
    · dsimp [g,C]
      simp only [sub_eq_add_neg,Real.exp_add]
      ring_nf

def primaryProfileChartFunction {n J K : ℕ} (hK : 1≤K)
    (p t : ℝ) (M N k : ℕ) (S : Set (Ambient (J+1)))
    (q : (Ambient K × Ambient (J+1)) × Ambient n) : ℝ :=
  if q.1.2 ∈ S then primaryWeightedProfileChart hK p t M N k q else 0

lemma primaryProfileChartFunction_integrable {n J K : ℕ} (hK : 1≤K)
    (p t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    {S : Set (Ambient (J+1))} (hS : MeasurableSet S) :
    Integrable (primaryProfileChartFunction (n := n) (J := J) hK p t M N k S)
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) := by
  exact (primaryWeightedProfileChart_integrable (n := n) (J := J)
    hK p t M N hk hscale).indicator
      (hS.preimage (by fun_prop : Measurable
        (fun q : (Ambient K × Ambient (J+1)) × Ambient n => q.1.2)))

/-- Pointwise identification with the manuscript’s actual ambient symbol. -/
lemma primaryWeightedProfileChart_comp_frame {n J K : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (p t : ℝ) (M N k : ℕ) (ξ : Ambient (n+((J+1)+K))) :
    primaryWeightedProfileChart hK p t M N k (primarySupportFrame e he ξ) =
      (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
        (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*(1+|‖ξ‖^2-p|)^N*
          liftedTrialSymbol p t (Real.sqrt ((K:ℝ)/2))
            (fun i => e (Fin.natAdd (J+1) i)) 0 ξ^k := by
  dsimp only [primaryWeightedProfileChart]
  rw [primaryPowerProfile_eq_actual hK e he p t,primaryPowerLift_eq_actual hK e he]
  have hn := primarySupportFrame_norm_sq e he ξ
  have hs : ‖(primarySupportFrame e he ξ).2‖^2-p+
      ‖(primarySupportFrame e he ξ).1.2‖^2+‖(primarySupportFrame e he ξ).1.1‖^2 =
        ‖ξ‖^2-p := by linarith only [hn]
  rw [hs]

/-- The profile on the full original Euclidean space is integrable. -/
lemma primary_frame_profile_integrable {n J K : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (p t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K) :
    Integrable (fun ξ : Ambient (n+((J+1)+K)) =>
      (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
        (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*(1+|‖ξ‖^2-p|)^N*
          liftedTrialSymbol p t (Real.sqrt ((K:ℝ)/2))
            (fun i => e (Fin.natAdd (J+1) i)) 0 ξ^k)
      (angularFrequencyMeasure (n+((J+1)+K))) := by
  have h := (primarySupportFrame_measurePreserving e he).integrable_comp_of_integrable
    (primaryWeightedProfileChart_integrable (n := n) (J := J) hK p t M N hk hscale)
  apply h.congr
  exact Filter.Eventually.of_forall fun ξ => primaryWeightedProfileChart_comp_frame hK e he p t M N k ξ

lemma primary_frame_profile_indicator_integrable {n J K : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (p t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    {S : Set (Ambient (J+1))} (hS : MeasurableSet S) :
    Integrable (fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2 ∈ S then
        (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
          (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*(1+|‖ξ‖^2-p|)^N*
            liftedTrialSymbol p t (Real.sqrt ((K:ℝ)/2))
              (fun i => e (Fin.natAdd (J+1) i)) 0 ξ^k
      else 0) (angularFrequencyMeasure (n+((J+1)+K))) :=
  (primary_frame_profile_integrable hK e he p t M N hk hscale).indicator
    (hS.preimage (by fun_prop : Measurable
      (fun ξ : Ambient (n+((J+1)+K)) => (primarySupportFrame e he ξ).1.2)))

set_option maxHeartbeats 400000 in
/-- The original ambient integral equals the iterated integral,
with the Euclidean radius, genuine gradient lift, and angular measure. -/
theorem primary_frame_profile_integral {n J K : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (p t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    {S : Set (Ambient (J+1))} (hS : MeasurableSet S) :
    (∫ ξ : Ambient (n+((J+1)+K)),
      if (primarySupportFrame e he ξ).1.2 ∈ S then
        (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
          (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*(1+|‖ξ‖^2-p|)^N*
            liftedTrialSymbol p t (Real.sqrt ((K:ℝ)/2))
              (fun i => e (Fin.natAdd (J+1) i)) 0 ξ^k
      else 0 ∂angularFrequencyMeasure (n+((J+1)+K))) =
    ∫ u in S,∫ z : Ambient K,∫ y : Ambient n,
      let s := ‖y‖^2-p+‖u‖^2+‖z‖^2
      (1+(primaryPowerLift hK z).val)^M*(1+|s|)^N*
        liftedProfile t (primaryPowerLift hK z) s^k
      ∂angularFrequencyMeasure n ∂angularFrequencyMeasure K ∂angularFrequencyMeasure (J+1) := by
  let Q := primarySupportFrame e he
  let G := primaryProfileChartFunction (n := n) (J := J) hK p t M N k S
  have hG := primaryProfileChartFunction_integrable (n := n) (J := J)
    hK p t M N hk hscale hS
  have hmaps (ξ : Ambient (n+((J+1)+K))) :
      (if (Q ξ).1.2 ∈ S then
        (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
          (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*(1+|‖ξ‖^2-p|)^N*
            liftedTrialSymbol p t (Real.sqrt ((K:ℝ)/2))
              (fun i => e (Fin.natAdd (J+1) i)) 0 ξ^k
        else 0)=G (Q ξ) := by
    dsimp only [G,primaryProfileChartFunction,Q]
    split
    · rw [primaryWeightedProfileChart_comp_frame hK e he]
    · rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall hmaps),
    (primarySupportFrame_measurePreserving e he).integral_comp
      Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding G,
    integral_prod G hG]
  rw [integral_prod_symm _ hG.integral_prod_left,← integral_indicator hS]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    by_cases hu : u ∈ S
    · simp only [Set.indicator_of_mem hu]
      dsimp [G,primaryProfileChartFunction,primaryWeightedProfileChart]
      simp only [ite_eq_left hu]
    · simp only [Set.indicator_of_notMem hu]
      dsimp [G,primaryProfileChartFunction]
      simp only [ite_eq_right hu,integral_zero]

set_option maxHeartbeats 400000 in
/-- Higher powers on a genuine primary support in the original
frequency space. There is no mass, lift, or comparison premise. -/
theorem primary_frame_band_profile_mass {n J K m : ℕ} (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1)) (hr : |r (Fin.last J)|≤1/1000) :
    (∫ ξ : Ambient (n+((J+1)+K)),
      if (primarySupportFrame e he ξ).1.2 ∈ primaryBandBox J m σ r then
        (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
          (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*
            (1+|‖ξ‖^2-((n+((J+1)+K):ℕ):ℝ)/2|)^N*
              liftedTrialSymbol (((n+((J+1)+K):ℕ):ℝ)/2) t (Real.sqrt ((K:ℝ)/2))
                (fun i => e (Fin.natAdd (J+1) i)) 0 ξ^k
      else 0 ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryPowerMassConstant t M N k*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
  rw [primary_frame_profile_integral (S := primaryBandBox J m σ r) hK e he
    (((n+((J+1)+K):ℕ):ℝ)/2) t M N hk hscale
    (measurableSet_euclideanBox (primaryBandLower J m σ r) (primaryBandUpper J m σ r))]
  exact primaryBand_profile_weighted_power_mass hn hK t M N hk hscale hdim hretain hσ r hr

end HighDimPolya

end
end

/-! ## The spherical fourth moment for a radial integrand

Orthogonal changes of variables and the parallelogram polynomial
identify the fourth moment. All integrands are proved integrable from
the fourth radial moment before finite sums are interchanged.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real InnerProductSpace
set_option backward.isDefEq.respectTransparency false

lemma integrable_radial_direction_fourth {d : ℕ} (h : ℝ → ℝ) (hh : Measurable h)
    (hi : Integrable (fun ξ : Ambient d => h (‖ξ‖^2)*‖ξ‖^4) (angularFrequencyMeasure d))
    (v : Ambient d) :
    Integrable (fun ξ => h (‖ξ‖^2)*⟪ξ,v⟫_ℝ^4) (angularFrequencyMeasure d) := by
  apply (hi.norm.const_mul (‖v‖^4)).mono'
    (((hh.comp (continuous_norm.pow 2).measurable).mul
      ((continuous_id.inner continuous_const).pow 4).measurable).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ξ => by
    change ‖h (‖ξ‖^2)*⟪ξ,v⟫_ℝ^4‖≤‖v‖^4*‖h (‖ξ‖^2)*‖ξ‖^4‖
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤⟪ξ,v⟫_ℝ^4)]
    have hb := pow_le_pow_left₀ (abs_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) ξ v) 4
    rw [Real.norm_eq_abs,← abs_pow,abs_of_nonneg (by positivity : 0≤⟪ξ,v⟫_ℝ^4),
      mul_pow] at hb
    have hm := mul_le_mul_of_nonneg_left hb (abs_nonneg (h (‖ξ‖^2)))
    simpa only [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0≤‖ξ‖^4)]
      using (hm.trans_eq (by ring))

lemma radial_direction_fourth_eq_of_norm_eq {d : ℕ} (h : ℝ → ℝ)
    {v w : Ambient d} (hv : ‖v‖=‖w‖) :
    (∫ ξ,h (‖ξ‖^2)*⟪ξ,v⟫_ℝ^4 ∂angularFrequencyMeasure d) =
      ∫ ξ,h (‖ξ‖^2)*⟪ξ,w⟫_ℝ^4 ∂angularFrequencyMeasure d := by
  rw [angularFrequencyMeasure,integral_smul_measure,integral_smul_measure]
  congr 1
  exact volume_radial_direction_fourth_eq_of_norm_eq h hv

set_option maxHeartbeats 600000 in
/-- Exact fourth spherical moment, in every positive dimension. -/
theorem radial_direction_fourth_moment {d : ℕ} (hd : 0<d) (h : ℝ → ℝ) (hh : Measurable h)
    (hi : Integrable (fun ξ : Ambient d => h (‖ξ‖^2)*‖ξ‖^4) (angularFrequencyMeasure d))
    (v : Ambient d) :
    (d:ℝ)*((d:ℝ)+2)*(∫ ξ,h (‖ξ‖^2)*⟪ξ,v⟫_ℝ^4 ∂angularFrequencyMeasure d) =
      3*‖v‖^4*∫ ξ,h (‖ξ‖^2)*‖ξ‖^4 ∂angularFrequencyMeasure d := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let j0 : Fin d := ⟨0,hd⟩
  let A : ℝ := ∫ ξ,h (‖ξ‖^2)*⟪ξ,b j0⟫_ℝ^4 ∂angularFrequencyMeasure d
  let F (w : Ambient d) : ℝ := ∫ ξ,h (‖ξ‖^2)*⟪ξ,w⟫_ℝ^4 ∂angularFrequencyMeasure d
  have hscale (w : Ambient d) : F w=‖w‖^4*A := by
    have hn : ‖w‖=‖‖w‖ • b j0‖ := by
      rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),b.orthonormal.norm_eq_one,mul_one]
    have he := radial_direction_fourth_eq_of_norm_eq h hn
    simp_rw [inner_smul_right,mul_pow] at he
    rw [← integral_const_mul]
    convert he using 1; apply integral_congr_ae;
      exact Filter.Eventually.of_forall fun ξ => by ring
  have hb (i : Fin d) : F (b i)=A := by
    rw [hscale,b.orthonormal.norm_eq_one,one_pow,one_mul]
  let T (i j : Fin d) : ℝ :=
    ∫ ξ,h (‖ξ‖^2)*(⟪ξ,b i⟫_ℝ^2*⟪ξ,b j⟫_ℝ^2) ∂angularFrequencyMeasure d
  have hTi (i j : Fin d) : Integrable
      (fun ξ => h (‖ξ‖^2)*(⟪ξ,b i⟫_ℝ^2*⟪ξ,b j⟫_ℝ^2))
      (angularFrequencyMeasure d) := by
    apply hi.norm.mono' (((hh.comp (continuous_norm.pow 2).measurable).mul
      (by fun_prop : Measurable (fun ξ : Ambient d =>
        ⟪ξ,b i⟫_ℝ^2*⟪ξ,b j⟫_ℝ^2))).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun ξ => by
      change ‖h (‖ξ‖^2)*(⟪ξ,b i⟫_ℝ^2*⟪ξ,b j⟫_ℝ^2)‖≤‖h (‖ξ‖^2)*‖ξ‖^4‖
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤⟪ξ,b i⟫_ℝ^2*⟪ξ,b j⟫_ℝ^2)]
      have h₁ := pow_le_pow_left₀ (abs_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) ξ (b i)) 2
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) ξ (b j)) 2
      simp only [Real.norm_eq_abs,sq_abs,b.orthonormal.norm_eq_one,mul_one] at h₁ h₂
      have hm := mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)
      have hh' := mul_le_mul_of_nonneg_left hm (abs_nonneg (h (‖ξ‖^2)))
      simpa only [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0≤‖ξ‖^4)]
        using (hh'.trans_eq (by ring))
  have hT (i j : Fin d) : T i j=A/3+(if i=j then 2*A/3 else 0) := by
    by_cases hij : i=j
    · subst j
      have ht : T i i=F (b i) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ξ => by ring
      rw [ht,hb,ite_eq_left rfl]
      ring
    · have hinner : ⟪b i,b j⟫_ℝ=0 := b.orthonormal.inner_eq_zero hij
      have hplus : ‖b i+b j‖^4=4 := by
        have hn := norm_add_sq_real (b i) (b j)
        rw [b.orthonormal.norm_eq_one,b.orthonormal.norm_eq_one,hinner] at hn
        nlinarith only [hn]
      have hminus : ‖b i-b j‖^4=4 := by
        have hn := norm_sub_sq_real (b i) (b j)
        rw [b.orthonormal.norm_eq_one,b.orthonormal.norm_eq_one,hinner] at hn
        nlinarith only [hn]
      have hid : F (b i+b j)+F (b i-b j)=2*F (b i)+2*F (b j)+12*T i j := by
        have hip (w : Ambient d) := integrable_radial_direction_fourth h hh hi w
        have heval := integral_add ((hip (b i)).const_mul 2 |>.add ((hip (b j)).const_mul 2))
          ((hTi i j).const_mul 12)
        simp only [Pi.add_apply] at heval
        rw [integral_add ((hip (b i)).const_mul 2) ((hip (b j)).const_mul 2)] at heval
        simp only [integral_const_mul] at heval
        calc
          _ = ∫ ξ,h (‖ξ‖^2)*⟪ξ,b i+b j⟫_ℝ^4+
              h (‖ξ‖^2)*⟪ξ,b i-b j⟫_ℝ^4 ∂angularFrequencyMeasure d :=
            (integral_add (hip _) (hip _)).symm
          _ = ∫ ξ,(2*(h (‖ξ‖^2)*⟪ξ,b i⟫_ℝ^4)+
              2*(h (‖ξ‖^2)*⟪ξ,b j⟫_ℝ^4))+
                12*(h (‖ξ‖^2)*(⟪ξ,b i⟫_ℝ^2*⟪ξ,b j⟫_ℝ^2))
              ∂angularFrequencyMeasure d := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun ξ => by
              dsimp only
              rw [inner_add_right,inner_sub_right]
              ring
          _ = _ := heval
      rw [hscale,hscale,hplus,hminus,hb,hb] at hid
      rw [ite_eq_right hij]
      linarith only [hid]
  have hradius :
      (∫ ξ,h (‖ξ‖^2)*‖ξ‖^4 ∂angularFrequencyMeasure d) =
        ∑ i : Fin d,∑ j : Fin d,T i j := by
    calc
      _ = ∫ ξ,∑ i : Fin d,∑ j : Fin d,
          h (‖ξ‖^2)*(⟪ξ,b i⟫_ℝ^2*⟪ξ,b j⟫_ℝ^2) ∂angularFrequencyMeasure d := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ξ => by
          dsimp only
          rw [show ‖ξ‖^4=‖ξ‖^2*‖ξ‖^2 by ring,← b.sum_sq_inner_left ξ]
          simp_rw [Finset.mul_sum,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hTi i j))]
        apply Finset.sum_congr rfl
        intro i _
        exact integral_finsetSum _ (fun j _ => hTi i j)
  have hsum : (∑ i : Fin d,∑ j : Fin d,T i j) =
      (d:ℝ)*(((d:ℝ)+2)*A/3) := by
    simp_rw [hT,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_eq_left]
    ring
  rw [hradius,hsum]
  change (d:ℝ)*((d:ℝ)+2)*F v=_
  rw [hscale]
  ring

end HighDimPolya

end
end

/-! ## Unretained directional fourth moments on a primary band

The spherical fourth moment is consumed on each radial slice.
Its dimension denominator cancels the radial fourth moment cost.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

lemma radial_shift_radius_fourth_le {n : ℕ} {p H : ℝ} (hp : 0≤p) (hH : 0≤H)
    (y : Ambient n) :
    ‖y‖^4≤(p+1)^2*(1+|‖y‖^2-p+H|)^2 := by
  have hs : ‖y‖^2≤p+|‖y‖^2-p+H| := by
    linarith only [le_abs_self (‖y‖^2-p+H),hH]
  have hh : p+|‖y‖^2-p+H|≤(p+1)*(1+|‖y‖^2-p+H|) := by
    nlinarith only [mul_nonneg hp (abs_nonneg (‖y‖^2-p+H))]
  have hm := pow_le_pow_left₀ (sq_nonneg ‖y‖) (hs.trans hh) 2
  convert hm using 1 <;> ring

def primaryProfileRadialSlice {n : ℕ} (t : ℝ) (B : {b : ℝ // 0<b})
    (p H : ℝ) (M N k : ℕ) (y : Ambient n) : ℝ :=
  (1+B.val)^M*(1+|‖y‖^2-p+H|)^N*liftedProfile t B (‖y‖^2-p+H)^k

lemma primaryProfileRadialSlice_nonneg {n : ℕ} (t : ℝ) (B : {b : ℝ // 0<b})
    (p H : ℝ) (M N k : ℕ) (y : Ambient n) :
    0≤primaryProfileRadialSlice t B p H M N k y := by
  exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith [B.property]) M) (by positivity))
    (pow_nonneg (liftedProfile_pos _ _ _).le k)

lemma measurable_primaryProfileRadialSlice {n : ℕ} (t : ℝ) (B : {b : ℝ // 0<b})
    (p H : ℝ) (M N k : ℕ) :
    Measurable (primaryProfileRadialSlice (n := n) t B p H M N k) :=
  (by fun_prop : Measurable (fun y : Ambient n => (1+B.val)^M*(1+|‖y‖^2-p+H|)^N)).mul
    ((measurable_liftedProfile t (fun _ : Ambient n => B)
      (fun y => ‖y‖^2-p+H) measurable_const (by fun_prop)).pow_const k)

lemma primaryProfileRadialSlice_integrable {n : ℕ} (t : ℝ) (B : {b : ℝ // 0<b})
    (hB : (1:ℝ)/2≤B.val) (p H : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k) :
    Integrable (primaryProfileRadialSlice (n := n) t B p H M N k) (angularFrequencyMeasure n) := by
  apply ((integrable_angular_fixedPowerShell (n := n) (N+k) p H).const_mul
    (liftedEnvelopeConstant t^k*Real.exp (((M:ℝ)+4*(k:ℝ)/profileRatio t)*B.val))).mono'
      (measurable_primaryProfileRadialSlice t B p H M N k).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (primaryProfileRadialSlice_nonneg t B p H M N k y)]
    exact liftedProfile_weighted_power_shell t B hB _ M N hk

lemma primaryProfileRadialSlice_radius_fourth_le {n : ℕ} (t : ℝ) (B : {b : ℝ // 0<b})
    {p H : ℝ} (hp : 0≤p) (hH : 0≤H) (M N k : ℕ) (y : Ambient n) :
    primaryProfileRadialSlice t B p H M N k y*‖y‖^4 ≤
      (p+1)^2*primaryProfileRadialSlice t B p H M (N+2) k y := by
  have hh := mul_le_mul_of_nonneg_left (radial_shift_radius_fourth_le hp hH y)
    (primaryProfileRadialSlice_nonneg t B p H M N k y)
  apply hh.trans_eq
  unfold primaryProfileRadialSlice
  rw [pow_add]
  ring

set_option maxHeartbeats 400000 in
/-- Profile fourth directional moments on every retained slice.
The bound has no growing dimension constant. -/
theorem primaryProfileRadialSlice_direction_fourth {n : ℕ} (hn : 0<n) (t : ℝ)
    (B : {b : ℝ // 0<b}) (hB : (1:ℝ)/2≤B.val) {p H : ℝ}
    (hp : 0≤p) (hH : 0≤H) (hpn : p+1≤(n:ℝ))
    (M N : ℕ) {k : ℕ} (hk : 1≤k) (v : Ambient n) :
    Integrable (fun y => primaryProfileRadialSlice t B p H M N k y*⟪y,v⟫_ℝ^4)
      (angularFrequencyMeasure n) ∧
    (∫ y,primaryProfileRadialSlice t B p H M N k y*⟪y,v⟫_ℝ^4
      ∂angularFrequencyMeasure n) ≤
        3*‖v‖^4*∫ y,primaryProfileRadialSlice t B p H M (N+2) k y
          ∂angularFrequencyMeasure n := by
  let h (u : ℝ) := (1+B.val)^M*(1+|u-p+H|)^N*liftedProfile t B (u-p+H)^k
  have hh : Measurable h := by
    exact (by fun_prop : Measurable (fun u : ℝ => (1+B.val)^M*(1+|u-p+H|)^N)).mul
      ((measurable_liftedProfile t (fun _ : ℝ => B) (fun u => u-p+H)
        measurable_const (by fun_prop)).pow_const k)
  have hri : Integrable (fun y : Ambient n => h (‖y‖^2)*‖y‖^4)
      (angularFrequencyMeasure n) := by
    apply ((primaryProfileRadialSlice_integrable (n := n) t B hB p H M (N+2) hk).const_mul
      ((p+1)^2)).mono' (hh.comp (continuous_norm.pow 2).measurable |>.mul
        (continuous_norm.pow 4).measurable).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => by
      change ‖primaryProfileRadialSlice t B p H M N k y*‖y‖^4‖≤_
      rw [Real.norm_of_nonneg (mul_nonneg (primaryProfileRadialSlice_nonneg _ _ _ _ _ _ _ y)
        (by positivity))]
      exact primaryProfileRadialSlice_radius_fourth_le t B hp hH M N k y
  have hdi := integrable_radial_direction_fourth h hh hri v
  have heq := radial_direction_fourth_moment hn h hh hri v
  have hrad := integral_mono hri
    ((primaryProfileRadialSlice_integrable (n := n) t B hB p H M (N+2) hk).const_mul ((p+1)^2))
      (primaryProfileRadialSlice_radius_fourth_le t B hp hH M N k)
  rw [integral_const_mul] at hrad
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hfac : (p+1)^2≤(n:ℝ)*((n:ℝ)+2) := by
    nlinarith only [hpn,hp,hnR]
  have hI : 0≤∫ y : Ambient n,primaryProfileRadialSlice t B p H M (N+2) k y
      ∂angularFrequencyMeasure n := integral_nonneg (primaryProfileRadialSlice_nonneg _ _ _ _ _ _ _)
  have hm := mul_le_mul_of_nonneg_left hrad (show 0≤3*‖v‖^4 by positivity)
  have hf := mul_le_mul_of_nonneg_left hfac
    (mul_nonneg (show 0≤3*‖v‖^4 by positivity) hI)
  refine ⟨hdi,?_⟩
  apply (mul_le_mul_iff_of_pos_left (mul_pos hnR (by linarith : (0:ℝ)<(n:ℝ)+2))).mp
  calc
    _ = 3*‖v‖^4*∫ y,h (‖y‖^2)*‖y‖^4 ∂angularFrequencyMeasure n := by
      simpa only [mul_assoc,h,primaryProfileRadialSlice] using! heq
    _ ≤ 3*‖v‖^4*((p+1)^2*∫ y : Ambient n,
        primaryProfileRadialSlice t B p H M (N+2) k y ∂angularFrequencyMeasure n) := hm
    _ ≤ _ := by convert hf using 1 <;> ring

lemma primaryWeightedProfileChart_direction_slice {n J K : ℕ} (hn : 0<n) (hK : 1≤K)
    {p : ℝ} (hp : 0≤p) (hpn : p+1≤(n:ℝ)) (t : ℝ)
    (M N : ℕ) {k : ℕ} (hk : 1≤k) (v : Ambient n) (zu : Ambient K × Ambient (J+1)) :
    Integrable (fun y => primaryWeightedProfileChart hK p t M N k (zu,y)*⟪y,v⟫_ℝ^4)
      (angularFrequencyMeasure n) ∧
    (∫ y,primaryWeightedProfileChart hK p t M N k (zu,y)*⟪y,v⟫_ℝ^4
      ∂angularFrequencyMeasure n) ≤
        3*‖v‖^4*∫ y,primaryWeightedProfileChart hK p t M (N+2) k (zu,y)
          ∂angularFrequencyMeasure n := by
  have hs := primaryProfileRadialSlice_direction_fourth hn t (primaryPowerLift hK zu.1)
    (primaryPowerLift_half hK zu.1) hp (by positivity : 0≤‖zu.2‖^2+‖zu.1‖^2)
      hpn M N hk v
  simpa only [primaryWeightedProfileChart,primaryProfileRadialSlice,← add_assoc] using! hs

set_option maxHeartbeats 400000 in
lemma primaryWeightedProfileChart_direction_integrable {n J K : ℕ} (hn : 0<n) (hK : 1≤K)
    {p : ℝ} (hp : 0≤p) (hpn : p+1≤(n:ℝ)) (t : ℝ)
    (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K) (v : Ambient n) :
    Integrable (fun q : (Ambient K × Ambient (J+1)) × Ambient n =>
      primaryWeightedProfileChart hK p t M N k q*⟪q.2,v⟫_ℝ^4)
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) := by
  let f (q : (Ambient K × Ambient (J+1)) × Ambient n) :=
    primaryWeightedProfileChart hK p t M N k q*⟪q.2,v⟫_ℝ^4
  have hf0 (q : (Ambient K × Ambient (J+1)) × Ambient n) : 0≤f q :=
    mul_nonneg (primaryWeightedProfileChart_nonneg hK p t M N k q) (by positivity)
  have hsm : StronglyMeasurable f := ((measurable_primaryWeightedProfileChart hK p t M N k).mul
    (by fun_prop : Measurable (fun q : (Ambient K × Ambient (J+1)) × Ambient n =>
      ⟪q.2,v⟫_ℝ^4))).stronglyMeasurable
  have hi := (primaryWeightedProfileChart_integrable (n := n) (J := J)
    hK p t M (N+2) hk hscale).integral_prod_left.const_mul (3*‖v‖^4)
  apply (integrable_prod_iff hsm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun zu =>
    (primaryWeightedProfileChart_direction_slice hn hK hp hpn t M N hk v zu).1),?_⟩
  apply hi.mono' (hsm.norm.integral_prod_right' (ν := angularFrequencyMeasure n)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun zu => by
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg (f (zu,y)))]
    have heq : (∫ y,‖f (zu,y)‖ ∂angularFrequencyMeasure n) =
        ∫ y,f (zu,y) ∂angularFrequencyMeasure n := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => Real.norm_of_nonneg (hf0 (zu,y))
    rw [heq]
    exact (primaryWeightedProfileChart_direction_slice hn hK hp hpn t M N hk v zu).2

lemma primary_frame_profile_direction_integrable {n J K : ℕ} (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    {p : ℝ} (hp : 0≤p) (hpn : p+1≤(n:ℝ)) (t : ℝ)
    (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    {S : Set (Ambient (J+1))} (hS : MeasurableSet S) (v : Ambient n) :
    Integrable (fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2 ∈ S then
        (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
          (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*(1+|‖ξ‖^2-p|)^N*
            liftedTrialSymbol p t (Real.sqrt ((K:ℝ)/2))
              (fun i => e (Fin.natAdd (J+1) i)) 0 ξ^k*
                ⟪(primarySupportFrame e he ξ).2,v⟫_ℝ^4
      else 0) (angularFrequencyMeasure (n+((J+1)+K))) := by
  let G (q : (Ambient K × Ambient (J+1)) × Ambient n) :=
    if q.1.2∈S then primaryWeightedProfileChart hK p t M N k q*⟪q.2,v⟫_ℝ^4 else 0
  have hG : Integrable G
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) :=
    (primaryWeightedProfileChart_direction_integrable hn hK hp hpn t M N hk hscale v).indicator
      (hS.preimage (by fun_prop : Measurable
        (fun q : (Ambient K × Ambient (J+1)) × Ambient n => q.1.2)))
  apply ((primarySupportFrame_measurePreserving e he).integrable_comp_of_integrable hG).congr
  exact Filter.Eventually.of_forall fun ξ => by
    dsimp only [Function.comp_apply,G]
    split
    · rw [primaryWeightedProfileChart_comp_frame hK e he]
    · rfl

set_option maxHeartbeats 400000 in
/-- The unretained part of any original direction has fourth primary
mass with the full-dimensional normalization and band decay. -/
theorem primary_frame_band_profile_direction_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1)) (hr : |r (Fin.last J)|≤1/1000)
    (v : Ambient n) :
    (∫ ξ : Ambient (n+((J+1)+K)),
      if (primarySupportFrame e he ξ).1.2 ∈ primaryBandBox J m σ r then
        (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
          (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*
            (1+|‖ξ‖^2-((n+((J+1)+K):ℕ):ℝ)/2|)^N*
              liftedTrialSymbol (((n+((J+1)+K):ℕ):ℝ)/2) t (Real.sqrt ((K:ℝ)/2))
                (fun i => e (Fin.natAdd (J+1) i)) 0 ξ^k*
                  ⟪(primarySupportFrame e he ξ).2,v⟫_ℝ^4
      else 0 ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*(3*‖v‖^4*primaryPowerMassConstant t M (N+2) k)*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
  let p : ℝ := (((n+((J+1)+K):ℕ):ℝ)/2)
  let Q := primarySupportFrame e he
  let S := primaryBandBox J m σ r
  have hS : MeasurableSet S := measurableSet_euclideanBox _ _
  have hp : 0≤p := by dsimp [p]; positivity
  have hpn : p+1≤(n:ℝ) := by
    have h : 4*((J:ℝ)+(K:ℝ)+3)≤((n+((J+1)+K):ℕ):ℝ) := by exact_mod_cast hretain
    dsimp [p]
    push_cast at h ⊢
    linarith
  let G (q : (Ambient K × Ambient (J+1)) × Ambient n) :=
    if q.1.2∈S then primaryWeightedProfileChart hK p t M N k q*⟪q.2,v⟫_ℝ^4 else 0
  let H := primaryProfileChartFunction (n := n) (J := J) hK p t M (N+2) k S
  have hG : Integrable G
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) :=
    (primaryWeightedProfileChart_direction_integrable hn hK hp hpn t M N hk hscale v).indicator
      (hS.preimage (by fun_prop : Measurable
        (fun q : (Ambient K × Ambient (J+1)) × Ambient n => q.1.2)))
  have hH := primaryProfileChartFunction_integrable (n := n) (J := J)
    hK p t M (N+2) hk hscale hS
  have hcmp : (∫ q,G q ∂(((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
      (angularFrequencyMeasure n))) ≤
    3*‖v‖^4*∫ q,H q ∂(((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
      (angularFrequencyMeasure n)) := by
    have hi := integral_mono hG.integral_prod_left
      (hH.integral_prod_left.const_mul (3*‖v‖^4)) (fun zu => by
        by_cases hu : zu.2∈S
        · simpa only [G,H,primaryProfileChartFunction,ite_eq_left hu] using
            (primaryWeightedProfileChart_direction_slice hn hK hp hpn t M N hk v zu).2
        · simp only [G,primaryProfileChartFunction,ite_eq_right hu,integral_zero,mul_zero,le_refl])
    rw [integral_const_mul] at hi
    rw [integral_prod G hG,integral_prod H hH]
    exact hi
  have hactual : (∫ ξ,G (Q ξ) ∂angularFrequencyMeasure (n+((J+1)+K))) =
      ∫ q,G q ∂(((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) :=
    (primarySupportFrame_measurePreserving e he).integral_comp
      Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding G
  have hbase : (∫ ξ,H (Q ξ) ∂angularFrequencyMeasure (n+((J+1)+K))) =
      ∫ q,H q ∂(((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) :=
    (primarySupportFrame_measurePreserving e he).integral_comp
      Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding H
  have hmass := primary_frame_band_profile_mass (m := m) hn hK e he t M (N+2) hk
    hscale hdim hretain hσ r hr
  have hmass' : (∫ ξ,H (Q ξ) ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryPowerMassConstant t M (N+2) k*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
    simpa only [H,primaryProfileChartFunction,Q,primaryWeightedProfileChart_comp_frame hK e he,p,S]
      using! hmass
  have hi := hactual.le.trans (hcmp.trans
    (mul_le_mul_of_nonneg_left (hbase.symm.le.trans hmass') (show 0≤3*‖v‖^4 by positivity)))
  convert hi using 1
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ => by
      dsimp only [G,Q]
      split
      · rw [primaryWeightedProfileChart_comp_frame hK e he]
      · rfl
  · ring

end HighDimPolya

end
end

/-! ## Retained directional fourth moments

The profile is radial also in the retained lift coordinates.
The spherical denominator cancels the factor K² in the lift radius.
No Gaussian moment estimate is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

def primaryRetainedSliceLift {K : ℕ} (hK : 1≤K) (u : ℝ) : {b : ℝ // 0<b} :=
  ⟨1/2+max u 0/(K:ℝ),by positivity⟩

lemma primaryRetainedSliceLift_norm_eq {K : ℕ} (hK : 1≤K) (z : Ambient K) :
    primaryRetainedSliceLift hK (‖z‖^2)=primaryPowerLift hK z := by
  apply Subtype.ext
  exact congrArg (fun u : ℝ => 1/2+u/(K:ℝ)) (max_eq_left (sq_nonneg ‖z‖))

def primaryRetainedSliceProfile {K : ℕ} (hK : 1≤K) (t H : ℝ)
    (M N k : ℕ) (u : ℝ) : ℝ :=
  (1+(primaryRetainedSliceLift hK u).val)^M*(1+|u+H|)^N*
    liftedProfile t (primaryRetainedSliceLift hK u) (u+H)^k

lemma measurable_primaryRetainedSliceProfile {K : ℕ} (hK : 1≤K) (t H : ℝ)
    (M N k : ℕ) :
    Measurable (primaryRetainedSliceProfile hK t H M N k) := by
  unfold primaryRetainedSliceProfile
  have hB : Measurable (fun u : ℝ => (primaryRetainedSliceLift hK u).val) := by
    dsimp [primaryRetainedSliceLift]
    fun_prop
  exact (by fun_prop : Measurable (fun u : ℝ =>
    (1+(primaryRetainedSliceLift hK u).val)^M*(1+|u+H|)^N)).mul
      ((measurable_liftedProfile t (primaryRetainedSliceLift hK)
        (fun u => u+H) hB (by fun_prop)).pow_const k)

lemma primaryRetainedSliceProfile_nonneg {K : ℕ} (hK : 1≤K) (t H : ℝ)
    (M N k : ℕ) (u : ℝ) :
    0≤primaryRetainedSliceProfile hK t H M N k u := by
  unfold primaryRetainedSliceProfile
  exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith
    [(primaryRetainedSliceLift hK u).property]) _) (by positivity))
      (pow_nonneg (liftedProfile_pos _ _ _).le _)

set_option maxHeartbeats 400000 in
lemma primaryRetainedSliceProfile_integrable {K : ℕ} (hK : 1≤K) (t H : ℝ)
    (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K) :
    Integrable (fun z : Ambient K =>
      primaryRetainedSliceProfile hK t H M N k (‖z‖^2)) (angularFrequencyMeasure K) := by
  let L : ℝ := (M:ℝ)+4*(k:ℝ)/profileRatio t
  let C : ℝ := liftedEnvelopeConstant t^k*fixedPowerShellConstant (N+k)*
    Real.exp (L/2-H/4)
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hA : L/(K:ℝ)≤1/8 := by
    apply (div_le_iff₀ hK0).mpr
    change 8*L≤(K:ℝ) at hscale
    linarith
  have hsm : Measurable (fun z : Ambient K =>
      primaryRetainedSliceProfile hK t H M N k (‖z‖^2)) := by
    exact (measurable_primaryRetainedSliceProfile hK t H M N k).comp
      (continuous_norm.pow 2).measurable
  apply ((integrable_angular_gaussian (d := K) (by norm_num : (0:ℝ)<1/8)).const_mul C).mono'
    hsm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    change ‖primaryRetainedSliceProfile hK t H M N k (‖z‖^2)‖≤
      C*Real.exp (-(1/8:ℝ)*‖z‖^2)
    rw [Real.norm_of_nonneg (primaryRetainedSliceProfile_nonneg hK t H M N k _)]
    have hB : (1:ℝ)/2≤(primaryRetainedSliceLift hK (‖z‖^2)).val := by
      dsimp [primaryRetainedSliceLift]
      exact le_add_of_nonneg_right (by positivity)
    have hb := liftedProfile_weighted_power_shell t (primaryRetainedSliceLift hK (‖z‖^2))
      hB (‖z‖^2+H) M N hk
    have hh := mul_le_mul_of_nonneg_left (fixedPowerShell_gaussian (N+k) (‖z‖^2+H))
      (show 0≤liftedEnvelopeConstant t^k*
        Real.exp (L*(primaryRetainedSliceLift hK (‖z‖^2)).val) by
          exact mul_nonneg (pow_nonneg (liftedEnvelopeConstant_pos t).le _) (Real.exp_pos _).le)
    apply hb.trans (hh.trans _)
    have he : L*(primaryRetainedSliceLift hK (‖z‖^2)).val-(‖z‖^2+H)/4 ≤
        L/2-H/4-(1/8:ℝ)*‖z‖^2 := by
      have hz := mul_le_mul_of_nonneg_right hA (sq_nonneg ‖z‖)
      have hre : L*(primaryRetainedSliceLift hK (‖z‖^2)).val-(‖z‖^2+H)/4 =
          L/2-H/4+(L/(K:ℝ))*‖z‖^2-‖z‖^2/4 := by
        dsimp [primaryRetainedSliceLift]
        rw [max_eq_left (sq_nonneg ‖z‖)]
        ring
      rw [hre]
      linarith only [hz]
    have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (mul_nonneg (pow_nonneg (liftedEnvelopeConstant_pos t).le k)
        (fixedPowerShellConstant_pos (N+k)).le)
    convert hm using 1
    · rw [sub_eq_add_neg,Real.exp_add]; ring_nf
    · dsimp [C]; simp only [sub_eq_add_neg,Real.exp_add]; ring_nf

lemma primaryRetainedSliceProfile_radius_fourth_le {K : ℕ} (hK : 1≤K) (t H : ℝ)
    (M N k : ℕ) (z : Ambient K) :
    primaryRetainedSliceProfile hK t H M N k (‖z‖^2)*‖z‖^4 ≤
      (K:ℝ)^2*primaryRetainedSliceProfile hK t H (M+2) N k (‖z‖^2) := by
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hz : ‖z‖^2≤(K:ℝ)*(1+(primaryRetainedSliceLift hK (‖z‖^2)).val) := by
    dsimp [primaryRetainedSliceLift]
    rw [max_eq_left (sq_nonneg ‖z‖),mul_add,mul_add,mul_div_cancel₀ _ hK0.ne']
    linarith
  have hs := pow_le_pow_left₀ (sq_nonneg ‖z‖) hz 2
  have hm := mul_le_mul_of_nonneg_left hs
    (primaryRetainedSliceProfile_nonneg hK t H M N k (‖z‖^2))
  convert hm using 1
  · ring
  · unfold primaryRetainedSliceProfile
    rw [pow_add,mul_pow]
    ring

set_option maxHeartbeats 400000 in
/-- No dimension factor remains in the retained directional estimate. -/
theorem primaryRetainedSliceProfile_direction_fourth {K : ℕ} (hK : 1≤K) (t H : ℝ)
    (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*(((M+2:ℕ):ℝ)+4*(k:ℝ)/profileRatio t)≤K) (v : Ambient K) :
    Integrable (fun z : Ambient K =>
      primaryRetainedSliceProfile hK t H M N k (‖z‖^2)*⟪z,v⟫_ℝ^4)
        (angularFrequencyMeasure K) ∧
    (∫ z : Ambient K,primaryRetainedSliceProfile hK t H M N k (‖z‖^2)*⟪z,v⟫_ℝ^4
      ∂angularFrequencyMeasure K) ≤
      3*‖v‖^4*∫ z : Ambient K,primaryRetainedSliceProfile hK t H (M+2) N k (‖z‖^2)
        ∂angularFrequencyMeasure K := by
  let h := primaryRetainedSliceProfile hK t H M N k
  have hh := measurable_primaryRetainedSliceProfile hK t H M N k
  have hi := primaryRetainedSliceProfile_integrable hK t H (M+2) N hk hscale
  have hri : Integrable (fun z : Ambient K => h (‖z‖^2)*‖z‖^4)
      (angularFrequencyMeasure K) := by
    apply (hi.const_mul ((K:ℝ)^2)).mono'
      ((hh.comp (continuous_norm.pow 2).measurable).mul
        (continuous_norm.pow 4).measurable).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      change ‖primaryRetainedSliceProfile hK t H M N k (‖z‖^2)*‖z‖^4‖≤_
      rw [Real.norm_of_nonneg (mul_nonneg
        (primaryRetainedSliceProfile_nonneg hK t H M N k _) (by positivity))]
      exact primaryRetainedSliceProfile_radius_fourth_le hK t H M N k z
  have heq := radial_direction_fourth_moment (by omega : 0<K) h hh hri v
  have hrad := integral_mono hri (hi.const_mul ((K:ℝ)^2))
    (primaryRetainedSliceProfile_radius_fourth_le hK t H M N k)
  rw [integral_const_mul] at hrad
  have hI : 0≤∫ z : Ambient K,primaryRetainedSliceProfile hK t H (M+2) N k (‖z‖^2)
      ∂angularFrequencyMeasure K :=
    integral_nonneg fun z => primaryRetainedSliceProfile_nonneg hK t H (M+2) N k _
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hm := mul_le_mul_of_nonneg_left hrad (show 0≤3*‖v‖^4 by positivity)
  have hf := mul_le_mul_of_nonneg_left (show (K:ℝ)^2≤(K:ℝ)*((K:ℝ)+2) by
    nlinarith only [hK0]) (mul_nonneg (show 0≤3*‖v‖^4 by positivity) hI)
  refine ⟨integrable_radial_direction_fourth h hh hri v,?_⟩
  apply (mul_le_mul_iff_of_pos_left (mul_pos hK0 (by linarith : (0:ℝ)<(K:ℝ)+2))).mp
  calc
    _ = 3*‖v‖^4*∫ z : Ambient K,h (‖z‖^2)*‖z‖^4 ∂angularFrequencyMeasure K := by
      simpa only [mul_assoc] using! heq
    _ ≤ 3*‖v‖^4*((K:ℝ)^2*∫ z : Ambient K,
        primaryRetainedSliceProfile hK t H (M+2) N k (‖z‖^2)
          ∂angularFrequencyMeasure K) := hm
    _ ≤ _ := by convert hf using 1 <;> ring

lemma primaryRetainedSliceProfile_eq_chart {n J K : ℕ} (hK : 1≤K) (p t : ℝ)
    (M N k : ℕ) (z : Ambient K) (uy : Ambient (J+1) × Ambient n) :
    primaryRetainedSliceProfile hK t (‖uy.2‖^2-p+‖uy.1‖^2) M N k (‖z‖^2) =
      primaryWeightedProfileChart hK p t M N k ((z,uy.1),uy.2) := by
  unfold primaryRetainedSliceProfile primaryWeightedProfileChart
  rw [primaryRetainedSliceLift_norm_eq]
  dsimp only
  congr 2 <;> ring_nf

lemma primaryWeightedProfileChart_retained_slice {n J K : ℕ} (hK : 1≤K) (p t : ℝ)
    (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*(((M+2:ℕ):ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (v : Ambient K) (uy : Ambient (J+1) × Ambient n) :
    Integrable (fun z : Ambient K =>
      primaryWeightedProfileChart hK p t M N k ((z,uy.1),uy.2)*⟪z,v⟫_ℝ^4)
        (angularFrequencyMeasure K) ∧
    (∫ z : Ambient K,primaryWeightedProfileChart hK p t M N k ((z,uy.1),uy.2)*⟪z,v⟫_ℝ^4
      ∂angularFrequencyMeasure K) ≤
      3*‖v‖^4*∫ z : Ambient K,
        primaryWeightedProfileChart hK p t (M+2) N k ((z,uy.1),uy.2)
          ∂angularFrequencyMeasure K := by
  have hs := primaryRetainedSliceProfile_direction_fourth hK t
    (‖uy.2‖^2-p+‖uy.1‖^2) M N hk hscale v
  simpa only [primaryRetainedSliceProfile_eq_chart] using! hs

lemma primaryWeightedProfileChart_retained_direction_le {n J K : ℕ} (hK : 1≤K) (p t : ℝ)
    (M N k : ℕ) (v : Ambient K) (q : (Ambient K × Ambient (J+1)) × Ambient n) :
    primaryWeightedProfileChart hK p t M N k q*⟪q.1.1,v⟫_ℝ^4 ≤
      (‖v‖^4*(K:ℝ)^2)*primaryWeightedProfileChart hK p t (M+2) N k q := by
  have hb := primaryRetainedSliceProfile_radius_fourth_le hK t
    (‖q.2‖^2-p+‖q.1.2‖^2) M N k q.1.1
  rw [primaryRetainedSliceProfile_eq_chart hK p t M N k q.1.1 (q.1.2,q.2),
    primaryRetainedSliceProfile_eq_chart hK p t (M+2) N k q.1.1 (q.1.2,q.2)] at hb
  have hdir := pow_le_pow_left₀ (abs_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) q.1.1 v) 4
  rw [Real.norm_eq_abs,← abs_pow,abs_of_nonneg (by positivity : 0≤⟪q.1.1,v⟫_ℝ^4),
    mul_pow] at hdir
  have hh := mul_le_mul_of_nonneg_left hdir (primaryWeightedProfileChart_nonneg hK p t M N k q)
  have hm := mul_le_mul_of_nonneg_left hb (show 0≤‖v‖^4 by positivity)
  exact hh.trans (by convert hm using 1 <;> ring)

lemma primaryWeightedProfileChart_retained_direction_integrable {n J K : ℕ} (hK : 1≤K)
    (p t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*(((M+2:ℕ):ℝ)+4*(k:ℝ)/profileRatio t)≤K) (v : Ambient K) :
    Integrable (fun q : (Ambient K × Ambient (J+1)) × Ambient n =>
      primaryWeightedProfileChart hK p t M N k q*⟪q.1.1,v⟫_ℝ^4)
        (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
          (angularFrequencyMeasure n)) := by
  have hsm : Measurable (fun q : (Ambient K × Ambient (J+1)) × Ambient n =>
      primaryWeightedProfileChart hK p t M N k q*⟪q.1.1,v⟫_ℝ^4) :=
    (measurable_primaryWeightedProfileChart hK p t M N k).mul (by fun_prop)
  apply ((primaryWeightedProfileChart_integrable (n := n) (J := J) hK p t (M+2) N hk hscale).const_mul
    (‖v‖^4*(K:ℝ)^2)).mono' hsm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun q => by
    change ‖primaryWeightedProfileChart hK p t M N k q*⟪q.1.1,v⟫_ℝ^4‖≤_
    rw [Real.norm_of_nonneg (mul_nonneg (primaryWeightedProfileChart_nonneg hK p t M N k q)
      (by positivity))]
    exact primaryWeightedProfileChart_retained_direction_le hK p t M N k v q

lemma primary_frame_profile_retained_direction_integrable {n J K : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (p t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*(((M+2:ℕ):ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    {S : Set (Ambient (J+1))} (hS : MeasurableSet S) (v : Ambient K) :
    Integrable (fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2∈S then
        (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2)) (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*
          (1+|‖ξ‖^2-p|)^N*liftedTrialSymbol p t (Real.sqrt ((K:ℝ)/2))
            (fun i => e (Fin.natAdd (J+1) i)) 0 ξ^k*
              ⟪(primarySupportFrame e he ξ).1.1,v⟫_ℝ^4
      else 0) (angularFrequencyMeasure (n+((J+1)+K))) := by
  let G (q : (Ambient K × Ambient (J+1)) × Ambient n) :=
    if q.1.2∈S then primaryWeightedProfileChart hK p t M N k q*⟪q.1.1,v⟫_ℝ^4 else 0
  have hG : Integrable G
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) :=
    (primaryWeightedProfileChart_retained_direction_integrable hK p t M N hk hscale v).indicator
      (hS.preimage (by fun_prop : Measurable
        (fun q : (Ambient K × Ambient (J+1)) × Ambient n => q.1.2)))
  apply ((primarySupportFrame_measurePreserving e he).integrable_comp_of_integrable hG).congr
  exact Filter.Eventually.of_forall fun ξ => by
    dsimp only [Function.comp_apply,G]
    split
    · rw [primaryWeightedProfileChart_comp_frame hK e he]
    · rfl

set_option maxHeartbeats 600000 in
/-- Retained directional fourth mass on the original genuine primary band.
The constant depends only on the profile and fixed powers. -/
theorem primary_frame_band_profile_retained_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*(((M+2:ℕ):ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1)) (hr : |r (Fin.last J)|≤1/1000)
    (v : Ambient K) :
    (∫ ξ : Ambient (n+((J+1)+K)),
      if (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ r then
        (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2)) (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*
          (1+|‖ξ‖^2-((n+((J+1)+K):ℕ):ℝ)/2|)^N*
            liftedTrialSymbol (((n+((J+1)+K):ℕ):ℝ)/2) t (Real.sqrt ((K:ℝ)/2))
              (fun i => e (Fin.natAdd (J+1) i)) 0 ξ^k*
                ⟪(primarySupportFrame e he ξ).1.1,v⟫_ℝ^4
      else 0 ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*(3*‖v‖^4*primaryPowerMassConstant t (M+2) N k)*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
  let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
  let Q := primarySupportFrame e he
  let S := primaryBandBox J m σ r
  have hS : MeasurableSet S := measurableSet_euclideanBox _ _
  let G (q : (Ambient K × Ambient (J+1)) × Ambient n) :=
    if q.1.2∈S then primaryWeightedProfileChart hK p t M N k q*⟪q.1.1,v⟫_ℝ^4 else 0
  let H := primaryProfileChartFunction (n := n) (J := J) hK p t (M+2) N k S
  have hG : Integrable G
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) :=
    (primaryWeightedProfileChart_retained_direction_integrable hK p t M N hk hscale v).indicator
      (hS.preimage (by fun_prop : Measurable
        (fun q : (Ambient K × Ambient (J+1)) × Ambient n => q.1.2)))
  have hH := primaryProfileChartFunction_integrable (n := n) (J := J)
    hK p t (M+2) N hk hscale hS
  let G' (q : Ambient K × (Ambient (J+1) × Ambient n)) := G ((q.1,q.2.1),q.2.2)
  let H' (q : Ambient K × (Ambient (J+1) × Ambient n)) := H ((q.1,q.2.1),q.2.2)
  have hmp := measurePreserving_prodAssoc (angularFrequencyMeasure K)
    (angularFrequencyMeasure (J+1)) (angularFrequencyMeasure n)
  have hG' : Integrable G' ((angularFrequencyMeasure K).prod
      ((angularFrequencyMeasure (J+1)).prod (angularFrequencyMeasure n))) :=
    (hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hG
  have hH' : Integrable H' ((angularFrequencyMeasure K).prod
      ((angularFrequencyMeasure (J+1)).prod (angularFrequencyMeasure n))) :=
    (hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hH
  have hcmp' := integral_mono hG'.integral_prod_right
    (hH'.integral_prod_right.const_mul (3*‖v‖^4)) (fun uy => by
      by_cases hu : uy.1∈S
      · simpa only [G',H',G,H,primaryProfileChartFunction,ite_eq_left hu] using
          (primaryWeightedProfileChart_retained_slice hK p t M N hk hscale v uy).2
      · simp only [G',H',G,H,primaryProfileChartFunction,ite_eq_right hu,
          integral_zero,mul_zero,le_refl])
  rw [integral_const_mul] at hcmp'
  have hcmp : (∫ q,G q ∂(((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
      (angularFrequencyMeasure n))) ≤
      3*‖v‖^4*∫ q,H q ∂(((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) := by
    have heG : (∫ q,G q ∂(((angularFrequencyMeasure K).prod
        (angularFrequencyMeasure (J+1))).prod (angularFrequencyMeasure n))) =
        ∫ q,G' q ∂((angularFrequencyMeasure K).prod
          ((angularFrequencyMeasure (J+1)).prod (angularFrequencyMeasure n))) :=
      hmp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding G'
    have heH : (∫ q,H q ∂(((angularFrequencyMeasure K).prod
        (angularFrequencyMeasure (J+1))).prod (angularFrequencyMeasure n))) =
        ∫ q,H' q ∂((angularFrequencyMeasure K).prod
          ((angularFrequencyMeasure (J+1)).prod (angularFrequencyMeasure n))) :=
      hmp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding H'
    rw [heG,heH,integral_prod_symm G' hG',integral_prod_symm H' hH']
    exact hcmp'
  have hactual := (primarySupportFrame_measurePreserving e he).integral_comp
    Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding G
  have hbase := (primarySupportFrame_measurePreserving e he).integral_comp
    Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding H
  have hmass := primary_frame_band_profile_mass (m := m) hn hK e he t (M+2) N hk
    hscale hdim hretain hσ r hr
  have hmass' : (∫ ξ,H (Q ξ) ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryPowerMassConstant t (M+2) N k*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
    simpa only [H,primaryProfileChartFunction,Q,primaryWeightedProfileChart_comp_frame hK e he,p,S]
      using! hmass
  have hi := hactual.le.trans (hcmp.trans
    (mul_le_mul_of_nonneg_left (hbase.symm.le.trans hmass') (show 0≤3*‖v‖^4 by positivity)))
  convert hi using 1
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ => by
      dsimp only [G,Q]
      split
      · rw [primaryWeightedProfileChart_comp_frame hK e he]
      · rfl
  · ring

end HighDimPolya

end
end

/-! ## Bounded primary coordinates in the fourth moment

The preceding and active coordinates have their box bounds.
Their polynomial cost is absorbed by decreasing the exponential rate.
The real shift is bounded in Euclidean norm, rather than coordinatewise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

lemma primaryBandBox_shifted_norm_sq {J m : ℕ} (σ : ℝ) (r : Ambient (J+1))
    {u : Ambient (J+1)} (hu : u∈primaryBandBox J m σ r) :
    ‖u-r‖^2≤(J:ℝ)+2*(m:ℝ)^2+3 := by
  have hfirst (i : Fin J) : (u i.castSucc-r i.castSucc)^2≤1 := by
    have hlo := hu.1 i.castSucc
    have hhi := hu.2 i.castSucc
    change primaryBandLower J m σ r i.castSucc≤u i.castSucc at hlo
    change u i.castSucc≤primaryBandUpper J m σ r i.castSucc at hhi
    have hi : i.val≠J := by omega
    simp only [primaryBandLower,primaryBandUpper,Fin.val_castSucc,ite_eq_right hi] at hlo hhi
    nlinarith
  have hlast : |u (Fin.last J)-r (Fin.last J)|≤(m:ℝ)+11/10 := by
    have hlo := hu.1 (Fin.last J)
    have hhi := hu.2 (Fin.last J)
    change primaryBandLower J m σ r (Fin.last J)≤u (Fin.last J) at hlo
    change u (Fin.last J)≤primaryBandUpper J m σ r (Fin.last J) at hhi
    by_cases hs : σ=1
    · simp [primaryBandLower,primaryBandUpper,hs] at hlo hhi
      apply abs_le.mpr
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    · simp [primaryBandLower,primaryBandUpper,hs] at hlo hhi
      apply abs_le.mpr
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlastsq : (u (Fin.last J)-r (Fin.last J))^2≤2*(m:ℝ)^2+3 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hlast 2
    rw [sq_abs] at hh
    nlinarith only [hh,sq_nonneg ((m:ℝ)-11/10)]
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_castSucc]
  simp only [PiLp.sub_apply]
  have hsum := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hfirst i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  linarith only [hsum,hlastsq]

lemma primaryBandBox_norm_sq {J m : ℕ} (σ : ℝ) (r : Ambient (J+1))
    (hr : ‖r‖≤1) {u : Ambient (J+1)} (hu : u∈primaryBandBox J m σ r) :
    ‖u‖^2≤8*(1+(J:ℝ)+(m:ℝ)^2) := by
  have hb := primaryBandBox_shifted_norm_sq σ r hu
  have htri : ‖u‖≤‖u-r‖+‖r‖ := by
    simpa only [sub_add_cancel] using norm_add_le (u-r) r
  have hs := pow_le_pow_left₀ (norm_nonneg u) htri 2
  have hrs := pow_le_pow_left₀ (norm_nonneg r) hr 2
  nlinarith only [hb,hs,hrs,sq_nonneg (‖u-r‖-‖r‖),
    Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]

lemma primaryBandBox_direction_fourth {J m : ℕ} (σ : ℝ) (r : Ambient (J+1))
    (hr : ‖r‖≤1) {u : Ambient (J+1)} (hu : u∈primaryBandBox J m σ r)
    (v : Ambient (J+1)) :
    ⟪u,v⟫_ℝ^4≤64*‖v‖^4*(1+(J:ℝ)+(m:ℝ)^2)^2 := by
  have hn := pow_le_pow_left₀ (sq_nonneg ‖u‖) (primaryBandBox_norm_sq σ r hr hu) 2
  have hi := pow_le_pow_left₀ (abs_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) u v) 4
  rw [Real.norm_eq_abs,← abs_pow,abs_of_nonneg (by positivity : 0≤⟪u,v⟫_ℝ^4),
    mul_pow] at hi
  have hm := mul_le_mul_of_nonneg_right hn (show 0≤‖v‖^4 by positivity)
  exact hi.trans (by convert hm using 1 <;> ring)

lemma primary_band_quadratic_decay (J m : ℕ) :
    (1+(J:ℝ)+(m:ℝ)^2)^2*Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) ≤
      4*fixedPowerShellConstant 2*Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  let s : ℝ := (J:ℝ)/2+(m:ℝ)^2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hp := fixedPowerShell_polynomial 2 s
  rw [abs_of_nonneg hs] at hp
  have hb : 1+(J:ℝ)+(m:ℝ)^2≤2*(1+s) := by
    dsimp [s]; nlinarith only [sq_nonneg (m:ℝ)]
  have hsq := pow_le_pow_left₀
    (by positivity : 0≤1+(J:ℝ)+(m:ℝ)^2) hb 2
  have hmul := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤4)
  have hpoly : (1+(J:ℝ)+(m:ℝ)^2)^2≤
      4*fixedPowerShellConstant 2*Real.exp (s/4) :=
    hsq.trans (by convert hmul using 1 <;> ring)
  have h := mul_le_mul_of_nonneg_right hpoly
    (Real.exp_pos (-(J:ℝ)/4-(m:ℝ)^2/2)).le
  apply h.trans_eq
  rw [mul_assoc,← Real.exp_add]
  congr 1
  dsimp [s]
  ring_nf

set_option maxHeartbeats 600000 in
/-- Bounded-coordinate fourth mass. All profile and mass estimates
are proved for the original symbol; none is a premise here. -/
theorem primary_frame_band_profile_bounded_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1))
    (hr : |r (Fin.last J)|≤1/1000) (hrnorm : ‖r‖≤1) (v : Ambient (J+1)) :
    Integrable (fun ξ : Ambient (n+((J+1)+K)) =>
      (primaryProfileChartFunction hK (((n+((J+1)+K):ℕ):ℝ)/2) t M N k
        (primaryBandBox J m σ r) (primarySupportFrame e he ξ))*
          ⟪(primarySupportFrame e he ξ).1.2,v⟫_ℝ^4)
        (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ : Ambient (n+((J+1)+K)),
      (primaryProfileChartFunction hK (((n+((J+1)+K):ℕ):ℝ)/2) t M N k
        (primaryBandBox J m σ r) (primarySupportFrame e he ξ))*
          ⟪(primarySupportFrame e he ξ).1.2,v⟫_ℝ^4
      ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*
        (256*fixedPowerShellConstant 2*‖v‖^4*primaryPowerMassConstant t M N k)*
          Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
  let Q := primarySupportFrame e he
  let S := primaryBandBox J m σ r
  let F (ξ : Ambient (n+((J+1)+K))) :=
    primaryProfileChartFunction hK p t M N k S (Q ξ)
  let C : ℝ := 64*‖v‖^4*(1+(J:ℝ)+(m:ℝ)^2)^2
  have hS : MeasurableSet S := measurableSet_euclideanBox _ _
  have hF : Integrable F (angularFrequencyMeasure (n+((J+1)+K))) :=
    (primarySupportFrame_measurePreserving e he).integrable_comp_of_integrable
      (primaryProfileChartFunction_integrable (n := n) (J := J)
        hK p t M N hk hscale hS)
  have hF0 (ξ : Ambient (n+((J+1)+K))) : 0≤F ξ := by
    dsimp [F,primaryProfileChartFunction]
    split
    · exact primaryWeightedProfileChart_nonneg hK p t M N k _
    · exact le_rfl
  have hsm : AEStronglyMeasurable (fun ξ : Ambient (n+((J+1)+K)) =>
      F ξ*⟪(Q ξ).1.2,v⟫_ℝ^4) (angularFrequencyMeasure (n+((J+1)+K))) :=
    hF.aestronglyMeasurable.mul
      ((by fun_prop : Continuous (fun ξ : Ambient (n+((J+1)+K)) =>
        ⟪(Q ξ).1.2,v⟫_ℝ^4)).aestronglyMeasurable)
  have hpoint (ξ : Ambient (n+((J+1)+K))) :
      F ξ*⟪(Q ξ).1.2,v⟫_ℝ^4≤C*F ξ := by
    by_cases hu : (Q ξ).1.2∈S
    · have hb := mul_le_mul_of_nonneg_left
        (primaryBandBox_direction_fourth σ r hrnorm hu v) (hF0 ξ)
      convert hb using 1; dsimp [C]; ring
    · simp only [F,primaryProfileChartFunction,ite_eq_right hu,zero_mul,mul_zero,le_refl]
  have hi : Integrable (fun ξ : Ambient (n+((J+1)+K)) =>
      F ξ*⟪(Q ξ).1.2,v⟫_ℝ^4) (angularFrequencyMeasure (n+((J+1)+K))) := by
    apply (hF.const_mul C).mono' hsm
    exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (mul_nonneg (hF0 ξ) (by positivity))]
      exact hpoint ξ
  have hcmp := integral_mono hi (hF.const_mul C) hpoint
  rw [integral_const_mul] at hcmp
  have hmass := primary_frame_band_profile_mass (m := m) hn hK e he t M N hk
    hscale hdim hretain hσ r hr
  have hmass' : (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*primaryPowerMassConstant t M N k*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
    simpa only [F,primaryProfileChartFunction,Q,primaryWeightedProfileChart_comp_frame hK e he,p,S]
      using! hmass
  have hdec := mul_le_mul_of_nonneg_left (primary_band_quadratic_decay J m)
    (show 0≤radialWeylDensity (n+((J+1)+K))*primaryPowerMassConstant t M N k*
      (64*‖v‖^4) from mul_nonneg
        (mul_nonneg (radialWeylDensity_pos (by omega)).le
          (primaryPowerMassConstant_nonneg t M N k)) (by positivity))
  refine ⟨hi,(hcmp.trans (mul_le_mul_of_nonneg_left hmass' (by dsimp [C]; positivity))).trans ?_⟩
  convert hdec using 1 <;> (try dsimp only [C]) <;> ring

end HighDimPolya

end
end

/-! ## Fourth moments of every ambient direction

The real inner product splits into its three actual coordinate blocks.
The two radial fourth moments and the bounded band coordinates are then
consumed together. The normalization remains the original Weyl density.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

lemma primarySupportFrame_inner {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (ξ v : Ambient (n+((J+1)+K))) :
    ⟪ξ,v⟫_ℝ =
      ⟪(primarySupportFrame e he ξ).1.1,(primarySupportFrame e he v).1.1⟫_ℝ+
      ⟪(primarySupportFrame e he ξ).1.2,(primarySupportFrame e he v).1.2⟫_ℝ+
      ⟪(primarySupportFrame e he ξ).2,(primarySupportFrame e he v).2⟫_ℝ := by
  have ha := primarySupportFrame_norm_sq e he (ξ+v)
  have hξ := primarySupportFrame_norm_sq e he ξ
  have hv := primarySupportFrame_norm_sq e he v
  simp only [map_add,Prod.fst_add,Prod.snd_add,norm_add_sq_real] at ha
  linarith only [ha,hξ,hv]

lemma primarySupportFrame_component_norms {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (v : Ambient (n+((J+1)+K))) :
    ‖(primarySupportFrame e he v).1.1‖≤‖v‖ ∧
    ‖(primarySupportFrame e he v).1.2‖≤‖v‖ ∧
    ‖(primarySupportFrame e he v).2‖≤‖v‖ := by
  have h := primarySupportFrame_norm_sq e he v
  constructor
  · nlinarith only [h,norm_nonneg v,norm_nonneg (primarySupportFrame e he v).1.1,
      sq_nonneg ‖(primarySupportFrame e he v).1.2‖,sq_nonneg ‖(primarySupportFrame e he v).2‖]
  constructor
  · nlinarith only [h,norm_nonneg v,norm_nonneg (primarySupportFrame e he v).1.2,
      sq_nonneg ‖(primarySupportFrame e he v).1.1‖,sq_nonneg ‖(primarySupportFrame e he v).2‖]
  · nlinarith only [h,norm_nonneg v,norm_nonneg (primarySupportFrame e he v).2,
      sq_nonneg ‖(primarySupportFrame e he v).1.1‖,sq_nonneg ‖(primarySupportFrame e he v).1.2‖]

lemma real_three_fourth_le (a b c : ℝ) :
    (a+b+c)^4≤64*(a^4+b^4+c^4) := by
  have h₁ := real_add_fourth_le (a+b) c
  have h₂ := real_add_fourth_le a b
  nlinarith only [h₁,h₂,show 0≤c^4 by positivity]

def primaryFullDirectionalMassConstant (t : ℝ) (M N k : ℕ) : ℝ :=
  64*(3*primaryPowerMassConstant t (M+2) N k+
    256*fixedPowerShellConstant 2*primaryPowerMassConstant t M N k+
      3*primaryPowerMassConstant t M (N+2) k)

lemma primaryFullDirectionalMassConstant_nonneg (t : ℝ) (M N k : ℕ) :
    0≤primaryFullDirectionalMassConstant t M N k := by
  unfold primaryFullDirectionalMassConstant
  exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (primaryPowerMassConstant_nonneg _ _ _ _))
    (mul_nonneg (mul_nonneg (by norm_num) (fixedPowerShellConstant_pos 2).le)
      (primaryPowerMassConstant_nonneg _ _ _ _)))
    (mul_nonneg (by norm_num) (primaryPowerMassConstant_nonneg _ _ _ _)))

set_option maxHeartbeats 1000000 in
/-- All three proved coordinate estimates consumed for an arbitrary
direction in the original Euclidean space. -/
theorem primary_frame_band_profile_full_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*(((M+2:ℕ):ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1))
    (hr : |r (Fin.last J)|≤1/1000) (hrnorm : ‖r‖≤1)
    (v : Ambient (n+((J+1)+K))) :
    Integrable (fun ξ : Ambient (n+((J+1)+K)) =>
      (primaryProfileChartFunction hK (((n+((J+1)+K):ℕ):ℝ)/2) t M N k
        (primaryBandBox J m σ r) (primarySupportFrame e he ξ))*⟪ξ,v⟫_ℝ^4)
        (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ : Ambient (n+((J+1)+K)),
      (primaryProfileChartFunction hK (((n+((J+1)+K):ℕ):ℝ)/2) t M N k
        (primaryBandBox J m σ r) (primarySupportFrame e he ξ))*⟪ξ,v⟫_ℝ^4
      ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*‖v‖^4*primaryFullDirectionalMassConstant t M N k*
        Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
  let Q := primarySupportFrame e he
  let S := primaryBandBox J m σ r
  let F (ξ : Ambient (n+((J+1)+K))) :=
    primaryProfileChartFunction hK p t M N k S (Q ξ)
  let Z (ξ : Ambient (n+((J+1)+K))) := F ξ*⟪(Q ξ).1.1,(Q v).1.1⟫_ℝ^4
  let U (ξ : Ambient (n+((J+1)+K))) := F ξ*⟪(Q ξ).1.2,(Q v).1.2⟫_ℝ^4
  let Y (ξ : Ambient (n+((J+1)+K))) := F ξ*⟪(Q ξ).2,(Q v).2⟫_ℝ^4
  let w := radialWeylDensity (n+((J+1)+K))
  let D := Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)
  have hscale₀ : 8*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K := by
    push_cast at hscale
    linarith only [hscale]
  have hS : MeasurableSet S := measurableSet_euclideanBox _ _
  have hp : 0≤p := by dsimp [p]; positivity
  have hpn : p+1≤(n:ℝ) := by
    have hh : 4*((J:ℝ)+(K:ℝ)+3)≤((n+((J+1)+K):ℕ):ℝ) := by exact_mod_cast hretain
    dsimp [p]
    push_cast at hh ⊢
    linarith only [hh]
  have hF : Integrable F (angularFrequencyMeasure (n+((J+1)+K))) :=
    (primarySupportFrame_measurePreserving e he).integrable_comp_of_integrable
      (primaryProfileChartFunction_integrable (n := n) (J := J) hK p t M N hk hscale₀ hS)
  have hF0 (ξ : Ambient (n+((J+1)+K))) : 0≤F ξ := by
    dsimp [F,primaryProfileChartFunction]
    split
    · exact primaryWeightedProfileChart_nonneg hK p t M N k _
    · exact le_rfl
  have hZ : Integrable Z (angularFrequencyMeasure (n+((J+1)+K))) := by
    simpa only [Z,F,primaryProfileChartFunction,Q,primaryWeightedProfileChart_comp_frame hK e he,
      ite_mul,zero_mul] using!
        primary_frame_profile_retained_direction_integrable hK e he p t M N hk hscale hS (Q v).1.1
  have hY : Integrable Y (angularFrequencyMeasure (n+((J+1)+K))) := by
    simpa only [Y,F,primaryProfileChartFunction,Q,primaryWeightedProfileChart_comp_frame hK e he,
      ite_mul,zero_mul] using!
        primary_frame_profile_direction_integrable hn hK e he hp hpn t M N hk hscale₀ hS (Q v).2
  have hUbound := primary_frame_band_profile_bounded_fourth_mass (m := m) hn hK e he t M N hk hscale₀
    hdim hretain hσ r hr hrnorm (Q v).1.2
  have hU : Integrable U (angularFrequencyMeasure (n+((J+1)+K))) := hUbound.1
  have hpoint (ξ : Ambient (n+((J+1)+K))) :
      F ξ*⟪ξ,v⟫_ℝ^4≤64*(Z ξ+U ξ+Y ξ) := by
    rw [primarySupportFrame_inner e he]
    have hh := mul_le_mul_of_nonneg_left
      (real_three_fourth_le ⟪(Q ξ).1.1,(Q v).1.1⟫_ℝ
        ⟪(Q ξ).1.2,(Q v).1.2⟫_ℝ ⟪(Q ξ).2,(Q v).2⟫_ℝ) (hF0 ξ)
    convert hh using 1; dsimp only [Z,U,Y,Q]; ring
  have hsm : AEStronglyMeasurable (fun ξ : Ambient (n+((J+1)+K)) => F ξ*⟪ξ,v⟫_ℝ^4)
      (angularFrequencyMeasure (n+((J+1)+K))) :=
    hF.aestronglyMeasurable.mul ((by fun_prop : Continuous
      (fun ξ : Ambient (n+((J+1)+K)) => ⟪ξ,v⟫_ℝ^4)).aestronglyMeasurable)
  have hi : Integrable (fun ξ : Ambient (n+((J+1)+K)) => F ξ*⟪ξ,v⟫_ℝ^4)
      (angularFrequencyMeasure (n+((J+1)+K))) := by
    apply (((hZ.add hU).add hY).const_mul (64:ℝ)).mono' hsm
    exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (mul_nonneg (hF0 ξ) (by positivity))]
      exact hpoint ξ
  have hcmp := integral_mono hi (((hZ.add hU).add hY).const_mul (64:ℝ)) hpoint
  simp only [Pi.add_apply] at hcmp
  have hsum₁ := integral_add (hZ.add hU) hY
  have hsum₂ := integral_add hZ hU
  simp only [Pi.add_apply] at hsum₁ hsum₂
  rw [integral_const_mul,hsum₁,hsum₂] at hcmp
  have hdec : Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2)≤D := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hnorm := primarySupportFrame_component_norms e he v
  have hZn := pow_le_pow_left₀ (norm_nonneg (Q v).1.1) hnorm.1 4
  have hUn := pow_le_pow_left₀ (norm_nonneg (Q v).1.2) hnorm.2.1 4
  have hYn := pow_le_pow_left₀ (norm_nonneg (Q v).2) hnorm.2.2 4
  have hw : 0≤w := (radialWeylDensity_pos (by omega)).le
  have hZm := primary_frame_band_profile_retained_fourth_mass (m := m) hn hK e he t M N hk
    hscale hdim hretain hσ r hr (Q v).1.1
  have hYm := primary_frame_band_profile_direction_fourth_mass (m := m) hn hK e he t M N hk
    hscale₀ hdim hretain hσ r hr (Q v).2
  have hZmass : (∫ ξ,Z ξ ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      w*(3*‖(Q v).1.1‖^4*primaryPowerMassConstant t (M+2) N k)*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
    simpa only [Z,F,primaryProfileChartFunction,Q,primaryWeightedProfileChart_comp_frame hK e he,
      ite_mul,zero_mul,p,S,w] using! hZm
  have hYmass : (∫ ξ,Y ξ ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      w*(3*‖(Q v).2‖^4*primaryPowerMassConstant t M (N+2) k)*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
    simpa only [Y,F,primaryProfileChartFunction,Q,primaryWeightedProfileChart_comp_frame hK e he,
      ite_mul,zero_mul,p,S,w] using! hYm
  have hZfin : (∫ ξ,Z ξ ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      w*(3*‖v‖^4*primaryPowerMassConstant t (M+2) N k)*D := by
    apply hZmass.trans
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hZn (by norm_num : (0:ℝ)≤3))
        (primaryPowerMassConstant_nonneg _ _ _ _)) hw) hdec (Real.exp_pos _).le (by
          exact mul_nonneg hw (mul_nonneg (by positivity) (primaryPowerMassConstant_nonneg _ _ _ _)))
  have hYfin : (∫ ξ,Y ξ ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      w*(3*‖v‖^4*primaryPowerMassConstant t M (N+2) k)*D := by
    apply hYmass.trans
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hYn (by norm_num : (0:ℝ)≤3))
        (primaryPowerMassConstant_nonneg _ _ _ _)) hw) hdec (Real.exp_pos _).le (by
          exact mul_nonneg hw (mul_nonneg (by positivity) (primaryPowerMassConstant_nonneg _ _ _ _)))
  have hUfin : (∫ ξ,U ξ ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      w*(256*fixedPowerShellConstant 2*‖v‖^4*primaryPowerMassConstant t M N k)*D := by
    apply hUbound.2.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hUn (mul_nonneg (by norm_num)
          (fixedPowerShellConstant_pos 2).le)) (primaryPowerMassConstant_nonneg _ _ _ _)) hw)
      (Real.exp_pos _).le
  refine ⟨hi,hcmp.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add hZfin hUfin) hYfin)
    (by norm_num : (0:ℝ)≤64)).trans_eq ?_)⟩
  dsimp only [w,D,primaryFullDirectionalMassConstant]
  ring

/-- The preceding theorem with the original multiplier and
gradient lift displayed, so its source semantics is directly inspectable. -/
theorem primary_frame_band_actual_full_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*(((M+2:ℕ):ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1))
    (hr : |r (Fin.last J)|≤1/1000) (hrnorm : ‖r‖≤1)
    (v : Ambient (n+((J+1)+K))) :
    Integrable (fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ r then
        (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2)) (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*
          (1+|‖ξ‖^2-((n+((J+1)+K):ℕ):ℝ)/2|)^N*
            liftedTrialSymbol (((n+((J+1)+K):ℕ):ℝ)/2) t (Real.sqrt ((K:ℝ)/2))
              (fun i => e (Fin.natAdd (J+1) i)) 0 ξ^k*⟪ξ,v⟫_ℝ^4
      else 0) (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ : Ambient (n+((J+1)+K)),
      if (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ r then
        (1+gradientLiftWeight (Real.sqrt ((K:ℝ)/2)) (fun i => e (Fin.natAdd (J+1) i)) ξ)^M*
          (1+|‖ξ‖^2-((n+((J+1)+K):ℕ):ℝ)/2|)^N*
            liftedTrialSymbol (((n+((J+1)+K):ℕ):ℝ)/2) t (Real.sqrt ((K:ℝ)/2))
              (fun i => e (Fin.natAdd (J+1) i)) 0 ξ^k*⟪ξ,v⟫_ℝ^4
      else 0 ∂angularFrequencyMeasure (n+((J+1)+K))) ≤
      radialWeylDensity (n+((J+1)+K))*‖v‖^4*primaryFullDirectionalMassConstant t M N k*
        Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  simpa only [primaryProfileChartFunction,primaryWeightedProfileChart_comp_frame hK e he,
    ite_mul,zero_mul] using! primary_frame_band_profile_full_fourth_mass
      hn hK e he t M N hk hscale hdim hretain hσ r hr hrnorm v

end HighDimPolya

end
end

/-! ## Fixed-power primary mass on the original frequency space

The exact frame change consumes integrability before applying Fubini.
The sharp retained radial bound keeps the full angular normalization.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

lemma primary_frame_integral_of_integrable {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    {F : Ambient (n+((J+1)+K)) → ℝ}
    (hF : Integrable F (angularFrequencyMeasure (n+((J+1)+K)))) :
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K))) =
      ∫ u : Ambient (J+1),∫ z : Ambient K,∫ y : Ambient n,
        F ((primarySupportFrame e he).symm ((z,u),y))
        ∂angularFrequencyMeasure n ∂angularFrequencyMeasure K
          ∂angularFrequencyMeasure (J+1) := by
  let Q := primarySupportFrame e he
  let G := fun q : (Ambient K × Ambient (J+1)) × Ambient n => F (Q.symm q)
  have hQ : MeasurePreserving Q (angularFrequencyMeasure (n+((J+1)+K)))
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) := primarySupportFrame_measurePreserving e he
  have hG : Integrable G
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) := by
    apply (hQ.integrable_comp_emb
      Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp
    simpa only [Function.comp_def,G,Q.symm_apply_apply] using hF
  have heq := hQ.integral_comp
    Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding G
  simp only [G,Q.symm_apply_apply] at heq
  rw [heq,integral_prod G hG,integral_prod_symm _ hG.integral_prod_left]

set_option maxHeartbeats 500000 in
lemma primary_frame_fixedPower_integrable {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (p : ℝ) (M : ℕ) {A : ℝ} (hA : A≤1/8) :
    Integrable (fun ξ : Ambient (n+((J+1)+K)) =>
      Real.exp (A*‖(primarySupportFrame e he ξ).1.1‖^2)*
        fixedPowerShell M (‖ξ‖^2-p))
      (angularFrequencyMeasure (n+((J+1)+K))) := by
  let C := fixedPowerShellConstant M*Real.exp (p/4)
  have hg := (integrable_angular_gaussian (d := n+((J+1)+K))
    (by norm_num : (0:ℝ)<1/8)).const_mul C
  apply hg.mono' ((by
    apply Continuous.mul
    · exact Real.continuous_exp.comp (continuous_const.mul
        (((primarySupportFrame e he).continuous.fst.fst).norm.pow 2))
    · exact (continuous_fixedPowerShell M).comp (by fun_prop)
    : Continuous
    (fun ξ : Ambient (n+((J+1)+K)) =>
      Real.exp (A*‖(primarySupportFrame e he ξ).1.1‖^2)*
        fixedPowerShell M (‖ξ‖^2-p))).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos M _).le)]
    have hnorm := (primarySupportFrame_component_norms e he ξ).1
    have hsq : ‖(primarySupportFrame e he ξ).1.1‖^2≤‖ξ‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hex : A*‖(primarySupportFrame e he ξ).1.1‖^2-(‖ξ‖^2-p)/4≤
        p/4-(1/8:ℝ)*‖ξ‖^2 := by
      nlinarith only [hsq,mul_le_mul_of_nonneg_right hA
        (sq_nonneg ‖(primarySupportFrame e he ξ).1.1‖)]
    have h₁ := mul_le_mul_of_nonneg_left (fixedPowerShell_gaussian M (‖ξ‖^2-p))
      (Real.exp_pos (A*‖(primarySupportFrame e he ξ).1.1‖^2)).le
    have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex)
      (fixedPowerShellConstant_pos M).le
    apply h₁.trans
    convert h₂ using 1
    · rw [show A*‖(primarySupportFrame e he ξ).1.1‖^2-(‖ξ‖^2-p)/4 =
        A*‖(primarySupportFrame e he ξ).1.1‖^2+(-(‖ξ‖^2-p)/4) by ring,
        Real.exp_add]
      ring
    · dsimp [C]
      rw [show p/4-(1/8:ℝ)*‖ξ‖^2=p/4+(-(1/8:ℝ)*‖ξ‖^2) by ring,
        Real.exp_add]
      ring

set_option maxHeartbeats 500000 in
theorem primary_frame_fixedPower_integral {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (p : ℝ) (M : ℕ) {A : ℝ} (hA : A≤1/8)
    {S : Set (Ambient (J+1))} (hS : MeasurableSet S) :
    (∫ ξ : Ambient (n+((J+1)+K)),
      if (primarySupportFrame e he ξ).1.2 ∈ S then
        Real.exp (A*‖(primarySupportFrame e he ξ).1.1‖^2)*
          fixedPowerShell M (‖ξ‖^2-p) else 0
      ∂angularFrequencyMeasure (n+((J+1)+K))) =
      ∫ u in S,∫ z : Ambient K,Real.exp (A*‖z‖^2)*
        (∫ y : Ambient n,fixedPowerShell M (‖y‖^2-p+‖u‖^2+‖z‖^2)
          ∂angularFrequencyMeasure n) ∂angularFrequencyMeasure K
            ∂angularFrequencyMeasure (J+1) := by
  let Q := primarySupportFrame e he
  have hi := (primary_frame_fixedPower_integrable e he p M hA).indicator
    (hS.preimage (by fun_prop : Measurable (fun ξ => (Q ξ).1.2)))
  change Integrable (fun ξ => if (primarySupportFrame e he ξ).1.2∈S then
    Real.exp (A*‖(primarySupportFrame e he ξ).1.1‖^2)*
      fixedPowerShell M (‖ξ‖^2-p) else 0) _ at hi
  rw [primary_frame_integral_of_integrable e he hi,← integral_indicator hS]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    by_cases hu : u∈S
    · simp only [Set.indicator_of_mem hu]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        change (∫ y : Ambient n,
          (if (Q (Q.symm ((z,u),y))).1.2∈S then
            Real.exp (A*‖(Q (Q.symm ((z,u),y))).1.1‖^2)*
              fixedPowerShell M (‖Q.symm ((z,u),y)‖^2-p) else 0)
            ∂angularFrequencyMeasure n)=
          Real.exp (A*‖z‖^2)*(∫ y : Ambient n,
            fixedPowerShell M (‖y‖^2-p+‖u‖^2+‖z‖^2) ∂angularFrequencyMeasure n)
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          have hnorm := primarySupportFrame_norm_sq e he (Q.symm ((z,u),y))
          change ‖Q.symm ((z,u),y)‖^2 =
            ‖(Q (Q.symm ((z,u),y))).1.1‖^2+
              ‖(Q (Q.symm ((z,u),y))).1.2‖^2+
                ‖(Q (Q.symm ((z,u),y))).2‖^2 at hnorm
          change (if (Q (Q.symm ((z,u),y))).1.2∈S then
            Real.exp (A*‖(Q (Q.symm ((z,u),y))).1.1‖^2)*
              fixedPowerShell M (‖Q.symm ((z,u),y)‖^2-p) else 0)=_
          simp only [Q.apply_symm_apply] at hnorm ⊢
          rw [ite_eq_left hu,hnorm]
          congr 2
          ring
    · simp only [Set.indicator_of_notMem hu]
      have hzero (z : Ambient K) (y : Ambient n) :
          (if (Q (Q.symm ((z,u),y))).1.2∈S then
            Real.exp (A*‖(Q (Q.symm ((z,u),y))).1.1‖^2)*
              fixedPowerShell M (‖Q.symm ((z,u),y)‖^2-p) else 0)=0 := by
        simp only [Q.apply_symm_apply,ite_eq_right hu]
      change (∫ z : Ambient K,∫ y : Ambient n,
        (if (Q (Q.symm ((z,u),y))).1.2∈S then
          Real.exp (A*‖(Q (Q.symm ((z,u),y))).1.1‖^2)*
            fixedPowerShell M (‖Q.symm ((z,u),y)‖^2-p) else 0)
          ∂angularFrequencyMeasure n ∂angularFrequencyMeasure K)=0
      simp only [hzero,integral_zero]

set_option maxHeartbeats 500000 in
theorem primary_frame_band_fixedPower_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (M : ℕ) {A L : ℝ} (hA0 : 0≤A) (hA : A≤1/8) (hL : (K:ℝ)*A≤L)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1))
    (hr : |r (Fin.last J)|≤1/1000) :
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ r then
        Real.exp (A*‖(primarySupportFrame e he ξ).1.1‖^2)*
          fixedPowerShell M (‖ξ‖^2-((n+((J+1)+K):ℕ):ℝ)/2) else 0
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*
        (2*fixedPowerShellMass M*Real.exp (1/4+L))*
          Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
  dsimp only
  have hS : MeasurableSet (primaryBandBox J m σ r) :=
    measurableSet_euclideanBox (primaryBandLower J m σ r) (primaryBandUpper J m σ r)
  refine ⟨(primary_frame_fixedPower_integrable e he _ M hA).indicator
    (hS.preimage (by fun_prop)),?_⟩
  rw [primary_frame_fixedPower_integral (S := primaryBandBox J m σ r) e he
    (((n+((J+1)+K):ℕ):ℝ)/2) M hA hS]
  exact primaryBand_fixedPowerShell_mass_coefficient hn hK M hA0 hA hL
    hdim hretain hσ r hr

end HighDimPolya

end
end
