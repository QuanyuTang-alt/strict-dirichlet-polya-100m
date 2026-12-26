/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Refinement.Grafting
import Mathlib.Tactic

/-! # Diagonal strips and exceptional labels -/

/-! ## Primary Bad Mask Child Mass -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

section
variable {n J K : ℕ} (hn : 0<n) (hK : 1≤K)
  (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+2)≤((n+1)+(J+1))+K)
  (hlarge : 8*retainedShiftExponent t M≤(K:ℝ))
  (hd₁ : 8*((J+1)+K+3)≤((n+1)+(J+1))+K)
  (hd₂ : K*((J+1)+K+3)≤((n+1)+(J+1))+K)
  (e : Fin K → Fin (((n+1)+(J+1))+K)) (he : Function.Injective e)
  (a : Fin (((n+1)+(J+1))+K) → ℝ) (ha : ∀ k,0≤a k)
  (hwidth : ∀ k,a (e k)≤1/(K:ℝ)) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin (((n+1)+(J+1))+K))) (hnd : coords.Nodup)
  (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  (ss : List (SourceCellMask K)) (hs : SourceCellMask.DisjointFamily ss)
  (p : PrimaryGlobalLabel) (hpJ : p.1.1=J) (hpcount : p.2.1<count)
  (hY : ∀ k∈coords.take (J+1),∀ l,e l≠k)

local notation "d" => (((n+1)+(J+1))+K)
local notation "β" => retainedPrimaryShiftRate d (J+1) K t M
local notation "T" => primaryGlobalFlatTree coords count ρ hρ
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss

include hn hK hR hscale hd hlarge hd₁ hd₂ he ha hwidth hS hsum hnd hρ' hs hpJ hpcount hY in
theorem primaryLabeledChild_maskExceptional_mass (i : (T).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (hp : primaryGlobalLeafCode coords count ρ hρ 0 i=some p)
    (j : Option (Fin ss.length)) {ζ : ℝ} (hζ : 0≤ζ)
    (hZmass : sourceRetainedGaussian K (SourceCellMask.exceptionalSet ss)≤ENNReal.ofReal ζ) :
    let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi j
    let Q := (U).fromOne.program.evaluate
    (∫ ξ in selectedCoordinates e ⁻¹' SourceCellMask.exceptionalSet ss,
      (Q.output ξ row)^2*sourceShiftMajorant (((d:ℕ):ℝ)/2) t R e M a ξ ∂angularFrequencyMeasure d)≤
        radialWeylDensity d*retainedPrimaryShiftConstant t M S*retainedLabelGaussianBound p ρ*
          (Real.exp (1+retainedShiftExponent t M)*Real.sqrt ζ) := by
  dsimp only
  let Z := SourceCellMask.exceptionalSet ss
  let A := selectedCoordinates e ⁻¹' Z
  let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi j
  let Q := (U).fromOne.program.evaluate
  let u := fun ξ => Q.output ξ row
  let w := A.indicator u
  let Γ := sourceShiftMajorant (((d:ℕ):ℝ)/2) t R e M a
  have hZ : MeasurableSet Z := (SourceCellMask.isOpen_exceptionalSet ss).measurableSet
  have hA : MeasurableSet A := hZ.preimage (continuous_selectedCoordinates e).measurable
  have hw : Measurable w := (Q.output_measurable row).indicator hA
  have hbound (ξ : Ambient d) : |w ξ|≤1 := by
    by_cases hξ : ξ∈A
    · change |A.indicator u ξ|≤1
      rw [indicator_of_mem hξ]
      have hu := Q.output_bounds ξ row
      change |Q.output ξ row|≤1
      rw [abs_of_nonneg hu.1]
      exact hu.2
    · simp [w,indicator_of_notMem hξ]
  obtain ⟨g,hg,hy⟩ := exists_primaryRetainedBand_chart e he coords hnd count ρ hρ hρ'
    p hpJ hpcount i hp hY
  let B := retainedBandBox J (primaryLabelSign p.1.2) (retainedBandLower p ρ) (retainedBandUpper p ρ)
  have hB : MeasurableSet B := measurableSet_retainedBandBox _ _ _ _
  have hsupp (ξ : Ambient d) (hξ : w ξ≠0) : ξ∈retainedPrimaryDomain e he g hg B Z := by
    have hξA : ξ∈A := by
      by_contra h
      exact hξ (indicator_of_notMem h u)
    have hnz : Q.output ξ row≠0 := by
      change A.indicator u ξ≠0 at hξ
      rwa [indicator_of_mem hξA] at hξ
    change (U).fromOne.program.evaluate.output ξ
      (primaryCellChildIndex coords count J₂ ρ hρ e ss i hi j)≠0 at hnz
    rw [primaryCellChildIndex_weight coords count J₂ ρ hρ e ss hs i hi j ξ] at hnz
    have hcoord : (retainedFrameSplit e he ξ).1=selectedCoordinates e ξ := by
      apply PiLp.ext
      intro k
      exact retainedFrameSplit_fst e he ξ k
    change (retainedFrameSplit e he ξ).1∈Z ∧
      ((retainedFrameSplit g hg (retainedFrameSplit e he ξ).2).1∈B ∧
        (retainedFrameSplit g hg (retainedFrameSplit e he ξ).2).2∈univ)
    exact ⟨hcoord.symm ▸ hξA,hy ξ (mul_ne_zero_iff.mp hnz).1,mem_univ _⟩
  have hrs := retainedPrimaryShiftRate_bounds (J := J+1) (by omega : 0<K) t M hlarge hd₁ hd₂
  have hβ₀ : 0<β := (by norm_num : (0:ℝ)<3/4).trans_le hrs.2.1
  have hmass := (angular_weighted_sourceShiftMajorant_localized hn hK hrs.1 t R M hR hscale hd hβ₀
    e he a ha hwidth S hS hsum g hg B hB Z hZ w hw hbound hsupp).2
  have hInt : (∫ ξ,(w ξ)^2*Γ ξ ∂angularFrequencyMeasure d)=
      ∫ ξ in A,(u ξ)^2*Γ ξ ∂angularFrequencyMeasure d := by
    rw [← integral_indicator hA]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro ξ
    by_cases hξ : ξ∈A <;> simp [w,hξ]
  have hcut : normalizedGaussianCut (1/4) B≤retainedLabelGaussianBound p ρ := by
    have heq := congrArg (fun q => normalizedGaussianCut (1/4)
      (retainedBandBox q (primaryLabelSign p.1.2) (retainedBandLower p ρ) (retainedBandUpper p ρ))) hpJ
    change normalizedGaussianCut (1/4) (retainedBandBox J (primaryLabelSign p.1.2)
      (retainedBandLower p ρ) (retainedBandUpper p ρ))≤_
    rw [← heq]
    exact normalizedGaussianCut_retainedLabel p ρ hρ hρ'
  have hcost := normalizedGaussianCut_le_sqrt_retainedGaussian hrs.2.1 hrs.2.2.1 hrs.2.2.2 hZ
  have hz := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZmass
  rw [ENNReal.toReal_ofReal hζ] at hz
  have hz' := hcost.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz) (Real.exp_pos _).le)
  have hfac : 0≤radialWeylDensity d*retainedPrimaryShiftConstant t M S :=
    mul_nonneg (radialWeylDensity_pos (by omega)).le (retainedPrimaryShiftConstant_nonneg _ _ _)
  change (∫ ξ in A,(u ξ)^2*Γ ξ ∂angularFrequencyMeasure d)≤_
  rw [← hInt]
  exact hmass.trans (mul_le_mul (mul_le_mul_of_nonneg_left hcut hfac) hz'
    (normalizedGaussianCut_nonneg _ _) (mul_nonneg hfac (retainedLabelGaussianBound_nonneg _ hρ.le)))

end
end HighDimPolya

end
end

/-! ## Primary Refined Diagonal Transition -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2650000

lemma setIntegral_union_le_of_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) (hf₀ : ∀ x,0≤f x)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ x in A∪B,f x ∂μ)≤(∫ x in A,f x ∂μ)+(∫ x in B,f x ∂μ) := by
  rw [← integral_indicator (hA.union hB),← integral_indicator hA,← integral_indicator hB,
    ← integral_add (hf.indicator hA) (hf.indicator hB)]
  apply integral_mono (hf.indicator (hA.union hB)) ((hf.indicator hA).add (hf.indicator hB))
  intro x
  by_cases hx : x∈A <;> by_cases hy : x∈B <;> simp [hx,hy,hf₀ x]

theorem primaryRefinedDiagonal_rough_traceNorm_le_primary_and_mask {n K : ℕ}
    (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ)
    (ss : List (SourceCellMask K))
    (i : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (j : (primaryCellGraft coords count J₂ ρ hρ e ss i).Leaf)
    (Ω : Set (Ambient ((n+K)+1))) (hΩ : MeasurableSet Ω) (hpos : 0<volume Ω) (hf : volume Ω<⊤) :
    let d := (n+K)+1
    let T := primaryGlobalFlatTree coords count ρ hρ
    let U := primaryCellRefinedTree coords count J₂ ρ hρ e ss
    let Q := U.fromOne.program.evaluate
    let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss ⟨i,j⟩
    let A := (flatPathStableSet (T.leafCuts i))ᶜ
    let B := selectedCoordinates e ⁻¹' SourceCellMask.exceptionalSet ss
    let f := fun ξ => (Q.output ξ row)^2*sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ
    let mPrimary := ∫ ξ in A,f ξ ∂angularFrequencyMeasure d
    let mMask := ∫ ξ in B,f ξ ∂angularFrequencyMeasure d
    extendedTraceNorm (sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      U.fromOne.program (actualRoughPositionData hΩ hf) row row)≤
      ENNReal.ofReal ((32*realVolume Ω*heatDeficit Ω ((d:ℝ)/2))*
        Real.sqrt (mPrimary+mMask)*Real.sqrt (Q.sourceOutputMass t R M e a row)) := by
  dsimp only
  let d := (n+K)+1
  let T := primaryGlobalFlatTree coords count ρ hρ
  let G := primaryCellGraft coords count J₂ ρ hρ e ss
  let U := primaryCellRefinedTree coords count J₂ ρ hρ e ss
  let Q := U.fromOne.program.evaluate
  let leaf := T.bindLeaf G i j
  let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss ⟨i,j⟩
  let A := (flatPathStableSet (T.leafCuts i))ᶜ
  let B := selectedCoordinates e ⁻¹' SourceCellMask.exceptionalSet ss
  let C := (flatPathStableSet (U.leafCuts leaf))ᶜ
  let μ := angularFrequencyMeasure d
  let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
  let f := fun ξ => (Q.output ξ row)^2*Γ ξ
  let G₀ := 32*realVolume Ω*heatDeficit Ω ((d:ℝ)/2)
  have hAB : C⊆A∪B := primaryCellRefined_pathTransition_subset coords count J₂ ρ hρ e ss i j
  have hA : MeasurableSet A := (flatPathStableSet_measurable _).compl
  have hB : MeasurableSet B := (SourceCellMask.isOpen_exceptionalSet ss).measurableSet.preimage
    (continuous_selectedCoordinates e).measurable
  have hΓ : Integrable Γ μ := (angular_sourceShiftMajorant_mass hK t R M hR hscale
    (by nlinarith only [hd,Nat.zero_le K]) e he a ha S hS hsum).1
  have hnonneg (ξ : Ambient d) : 0≤f ξ :=
    mul_nonneg (sq_nonneg _) (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _)
  have hfI : Integrable f μ := by
    have hmf := ((Q.output_measurable row).pow_const 2).mul
      (continuous_sourceShiftMajorant ((d:ℝ)/2) t R e M a ha).measurable
    apply hΓ.mono' hmf.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ξ => by
      change ‖f ξ‖≤Γ ξ
      rw [Real.norm_of_nonneg (hnonneg ξ)]
      have h := Q.output_bounds ξ row
      exact mul_le_of_le_one_left (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _)
        ((pow_le_pow_left₀ h.1 h.2 2).trans_eq (one_pow _))
  have hcut : (∫ ξ in C,f ξ ∂μ)≤(∫ ξ in A,f ξ ∂μ)+(∫ ξ in B,f ξ ∂μ) :=
    (setIntegral_mono_set hfI.integrableOn (Filter.Eventually.of_forall hnonneg)
      (Filter.Eventually.of_forall hAB)).trans (setIntegral_union_le_of_nonneg hfI hnonneg hA hB)
  have hh := sourceActualLeafDiagonal_rough_traceNorm_le_transition hK t R M hR hscale hd e he a ha
    S hS hsum U leaf Ω hΩ hpos hf
  change extendedTraceNorm (sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
    U.fromOne.program (actualRoughPositionData hΩ hf) row row)≤
    ENNReal.ofReal (G₀*Real.sqrt (∫ ξ in C,f ξ ∂μ)*Real.sqrt (Q.sourceOutputMass t R M e a row)) at hh
  apply hh.trans
  apply ENNReal.ofReal_le_ofReal
  have hG : 0≤G₀ := mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    (heatDeficit_bounds (by omega) hΩ hpos hf (by positivity)).1.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcut) hG)
    (Real.sqrt_nonneg _)

end HighDimPolya

end
end

/-! ## Primary Retained Strip Geometry -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

lemma normalizedGaussianCut_euclideanBox_inter_coordinate {J : ℕ}
    (a b : Fin (J+1) → ℝ) (k : Fin (J+1)) {lo hi r : ℝ} (hl : lo≤hi)
    (hwidth : ∀ l,b l-a l≤2) (hr : ∀ u∈euclideanBox a b,r≤‖u‖^2) :
    normalizedGaussianCut (1/4) (euclideanBox a b ∩ {u | u k∈Icc lo hi})≤
      (hi-lo)*(2:ℝ)^J*Real.exp (-r/4) := by
  let A := euclideanBox a b ∩ {u : Ambient (J+1) | u k∈Icc lo hi}
  let a' := Function.update a k lo
  let b' := Function.update b k hi
  let B := euclideanBox a' b'
  have hA : MeasurableSet A := (measurableSet_euclideanBox _ _).inter
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ k).measurable)
  have hsub : A⊆B := by
    intro u hu
    constructor <;> intro l
    · by_cases h : l=k
      · subst l
        simpa only [a',Function.update_self] using hu.2.1
      · simpa only [a',Function.update_of_ne h] using hu.1.1 l
    · by_cases h : l=k
      · subst l
        simpa only [b',Function.update_self] using hu.2.2
      · simpa only [b',Function.update_of_ne h] using hu.1.2 l
  have hB : volume B<⊤ := volume_euclideanBox_lt_top _ _
  have hvol : (volume B).toReal≤(hi-lo)*(2:ℝ)^J := by
    change (volume (euclideanBox a' b')).toReal≤_
    rw [volume_euclideanBox,ENNReal.toReal_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    rw [show b' k-a' k=hi-lo by simp [a',b'], ENNReal.toReal_ofReal (sub_nonneg.mpr hl)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hl)
    have hprod := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin (J+1))).erase k)
      (f := fun l => ENNReal.ofReal (b' l-a' l)) (g := fun _ => (2:ℝ≥0∞))
      (fun l hl => by
        have hne := (Finset.mem_erase.mp hl).1
        rw [show b' l-a' l=b l-a l by simp [a',b',Function.update_of_ne hne]]
        simpa using ENNReal.ofReal_le_ofReal (hwidth l))
    rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ,
      Fintype.card_fin,Nat.add_sub_cancel] at hprod
    rw [← ENNReal.toReal_prod]
    have hreal := ENNReal.toReal_mono (show (2:ℝ≥0∞)^J≠⊤ by finiteness) hprod
    simpa [ENNReal.toReal_pow] using hreal
  have hSA : volume A<⊤ := (measure_mono hsub).trans_lt hB
  have hi : IntegrableOn (fun u : Ambient (J+1) => Real.exp (-(1/4:ℝ)*‖u‖^2)) A :=
    (integrable_volume_gaussian (by norm_num : (0:ℝ)<1/4)).integrableOn
  have hc : IntegrableOn (fun _ : Ambient (J+1) => Real.exp (-r/4)) A :=
    integrableOn_const hSA.ne
  have hmass := integral_mono_ae hi hc (by
    filter_upwards [ae_restrict_mem hA] with u hu
    exact Real.exp_le_exp.mpr (by linarith only [hr u hu.1]))
  have hraw : (∫ u in A, Real.exp (-(1/4:ℝ)*‖u‖^2))≤
      (volume A).toReal*Real.exp (-r/4) := by
    simpa only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul] using hmass
  have hden : 1≤Real.sqrt π^(J+1) :=
    one_le_pow₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
  change (∫ u in A, Real.exp (-(1/4:ℝ)*‖u‖^2))/Real.sqrt π^(J+1)≤_
  apply (div_le_div_of_nonneg_right hraw (by positivity)).trans
  apply (div_le_self (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hden).trans
  exact mul_le_mul_of_nonneg_right ((ENNReal.toReal_mono hB.ne (measure_mono hsub)).trans hvol)
    (Real.exp_pos _).le

def retainedCoordinateStrip {J : ℕ} (k : Fin (J+1)) (σ c δ : ℝ) : Set (Ambient (J+1)) :=
  {u | σ*u k∈Icc (c-δ) (c+δ)}

lemma measurableSet_retainedCoordinateStrip {J : ℕ} (k : Fin (J+1)) (σ c δ : ℝ) :
    MeasurableSet (retainedCoordinateStrip k σ c δ) :=
  measurableSet_Icc.preimage (continuous_const.mul (PiLp.continuous_apply 2 _ k)).measurable

theorem normalizedGaussianCut_retainedBand_strip (p : PrimaryGlobalLabel) (J : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (k : Fin (J+1))
    (σ c : ℝ) (hσ : σ=1 ∨ σ=-1) :
    normalizedGaussianCut (1/4) (retainedBandBox J (primaryLabelSign p.1.2)
      (retainedBandLower p ρ) (retainedBandUpper p ρ) ∩ retainedCoordinateStrip k σ c (ρ/8))≤
        (ρ/4)*(2:ℝ)^J*Real.exp (-(p.2.1:ℝ)^2/4) := by
  let lo := retainedBandLower p ρ
  let hi := retainedBandUpper p ρ
  let τ := primaryLabelSign p.1.2
  let a : Fin (J+1) → ℝ := Fin.lastCases (if τ=1 then lo else -hi) (fun _ : Fin J => -(1/10:ℝ))
  let b : Fin (J+1) → ℝ := Fin.lastCases (if τ=1 then hi else -lo) (fun _ : Fin J => (1/10:ℝ))
  have hw : hi-lo≤2 := by
    cases hb : p.2.2 <;> simp [lo,hi,retainedBandLower,retainedBandUpper,hb] <;> linarith
  have hwidth (l : Fin (J+1)) : b l-a l≤2 := by
    refine Fin.lastCases ?_ (fun j => ?_) l
    · by_cases hτ : τ=1 <;> simp [a,b,hτ] <;> linarith
    · norm_num [a,b]
  have hr (u : Ambient (J+1)) (hu : u∈euclideanBox a b) : (p.2.1:ℝ)^2≤‖u‖^2 := by
    have hlo : (p.2.1:ℝ)≤lo := by cases hb : p.2.2 <;> simp [lo,retainedBandLower,hb]; linarith
    have h := hlo.trans ((mem_retainedBandBox (primaryLabelSign_cases p.1.2) u).mp hu).2.1
    have hcoord : (p.2.1:ℝ)≤|u (Fin.last J)| := by
      rcases primaryLabelSign_cases p.1.2 with hpos | hneg
      · rw [hpos,one_mul] at h
        exact h.trans (le_abs_self _)
      · rw [hneg,neg_one_mul] at h
        exact h.trans (neg_le_abs _)
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcoord 2
    rw [sq_abs] at hsq
    apply hsq.trans
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  change normalizedGaussianCut (1/4)
      (euclideanBox a b ∩ retainedCoordinateStrip k σ c (ρ/8))≤_
  rcases hσ with rfl | rfl
  · have h := normalizedGaussianCut_euclideanBox_inter_coordinate a b k
      (lo := c-ρ/8) (hi := c+ρ/8) (by linarith only [hρ]) hwidth hr
    rw [show c+ρ/8-(c-ρ/8)=ρ/4 by ring] at h
    simpa only [retainedCoordinateStrip,one_mul] using h
  · have h := normalizedGaussianCut_euclideanBox_inter_coordinate a b k
      (lo := -(c+ρ/8)) (hi := -(c-ρ/8)) (by linarith only [hρ]) hwidth hr
    rw [show -(c-ρ/8)-(-(c+ρ/8))=ρ/4 by ring] at h
    have he : retainedCoordinateStrip k (-1) c (ρ/8)=
        {u : Ambient (J+1) | u k∈Icc (-(c+ρ/8)) (-(c-ρ/8))} := by
      ext u
      simp only [retainedCoordinateStrip,mem_ofPred_eq,neg_one_mul,mem_Icc]
      constructor <;> intro h <;> exact ⟨by linarith only [h.2],by linarith only [h.1]⟩
    rw [he]
    exact h

lemma normalizedGaussianCut_iUnion_le {D : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → Set (Ambient D)) (hm : ∀ i,MeasurableSet (F i)) :
    normalizedGaussianCut (1/4) (⋃ i,F i)≤∑ i,normalizedGaussianCut (1/4) (F i) := by
  let g := fun u : Ambient D => Real.exp (-(1/4:ℝ)*‖u‖^2)
  have hg : Integrable g := integrable_volume_gaussian (by norm_num : (0:ℝ)<1/4)
  have h₀ : ∀ u,0≤g u := fun _ => (Real.exp_pos _).le
  have hs (s : Finset ι) :
      normalizedGaussianCut (1/4) (⋃ i∈s,F i)≤∑ i∈s,normalizedGaussianCut (1/4) (F i) := by
    induction s using Finset.induction_on with
    | empty => simp [normalizedGaussianCut]
    | @insert i s hnot ih =>
      have he : (⋃ j∈insert i s,F j)=F i ∪ ⋃ j∈s,F j := by ext x; simp [Finset.mem_insert]
      rw [he,Finset.sum_insert hnot]
      have hM : MeasurableSet (⋃ j∈s,F j) := MeasurableSet.biUnion s.finite_toSet.countable
        (fun j _ => hm j)
      have hu := setIntegral_union_le_of_nonneg hg h₀ (hm i) hM
      have hd : 0≤Real.sqrt π^D := by positivity
      apply (div_le_div_of_nonneg_right hu hd).trans
      rw [add_div]
      exact add_le_add le_rfl ih
  simpa only [Finset.mem_univ,iUnion_true] using hs Finset.univ

def primaryTransitionBandBound (p : PrimaryGlobalLabel) (ρ : ℝ) : ℝ :=
  (2*(p.1.1:ℝ)+2*(p.2.1:ℝ)+4)*((ρ/4)*(2:ℝ)^p.1.1*Real.exp (-(p.2.1:ℝ)^2/4))

theorem exists_primaryRetainedTransition_chart {n J K : ℕ}
    (e : Fin K → Fin ((n+(J+1))+K)) (he : Function.Injective e)
    (coords : List (Fin ((n+(J+1))+K))) (hnd : coords.Nodup) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (p : PrimaryGlobalLabel) (hJ : p.1.1=J) (hcount : p.2.1<count)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (hj : primaryGlobalLeafCode coords count ρ hρ 0 j=some p)
    (hY : ∀ i∈coords.take (J+1),∀ k,e k≠i) :
    ∃ (g : Fin (J+1) → Fin (n+(J+1))) (hg : Function.Injective g) (B : Set (Ambient (J+1))),
      MeasurableSet B ∧ normalizedGaussianCut (1/4) B≤primaryTransitionBandBound p ρ ∧
      ∀ ξ,SourceCellMask.outputWeight (primaryGlobalFlatTree coords count ρ hρ) j ξ≠0 →
        ξ∉flatPathStableSet ((primaryGlobalFlatTree coords count ρ hρ).leafCuts j) →
          (retainedFrameSplit g hg ((retainedFrameSplit e he ξ).2)).1∈B := by
  obtain ⟨g,hg,hgcoords,hgBand⟩ := exists_primaryRetainedBand_chart_coordinates e he coords hnd count ρ hρ hρ'
    p hJ hcount j hj hY
  let T := primaryGlobalFlatTree coords count ρ hρ
  let cuts := T.leafCuts j
  let Y := fun ξ => (retainedFrameSplit g hg ((retainedFrameSplit e he ξ).2)).1
  let Band := retainedBandBox J (primaryLabelSign p.1.2) (retainedBandLower p ρ) (retainedBandUpper p ρ)
  have hCut (l : Fin cuts.length) :
      ∃ (k : Fin (J+1)) (σ : ℝ), (σ=1 ∨ σ=-1) ∧
        (cuts.get l).width=ρ/8 ∧ ∀ ξ,(cuts.get l).coordinateFn ξ=σ*Y ξ k := by
    obtain ⟨q,hq,σ,b,upper,high,hσ,ha⟩ :=
      primaryGlobalLeaf_cut_provenance coords count ρ hρ 0 j p hj (cuts.get l) (List.get_mem _ _)
    have hq' : (q:ℕ)<J+1 := by omega
    have hmem : coords.get q∈coords.take (J+1) := by
      rw [List.get_eq_getElem,List.getElem_take' q.isLt hq']
      exact List.getElem_mem _
    obtain ⟨k,hk⟩ := hgcoords _ hmem
    have he (ξ : Ambient ((n+(J+1))+K)) : Y ξ k=ξ (coords.get q) := by
      dsimp only [Y]
      rw [retainedFrameSplit_fst,retainedFrameSplit_snd,hk]
    refine ⟨k,σ,hσ,?_,?_⟩
    · rw [ha]; rfl
    · intro ξ
      rw [ha,he]
      rfl
  choose k σ hσ hw hx using hCut
  let F := fun l : Fin cuts.length =>
    Band ∩ retainedCoordinateStrip (k l) (σ l) (cuts.get l).level (ρ/8)
  have hFm (l : Fin cuts.length) : MeasurableSet (F l) :=
    (measurableSet_retainedBandBox _ _ _ _).inter (measurableSet_retainedCoordinateStrip _ _ _ _)
  refine ⟨g,hg,⋃ l,F l,MeasurableSet.iUnion hFm,?_,?_⟩
  · apply (normalizedGaussianCut_iUnion_le F hFm).trans
    have hbound := Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
      normalizedGaussianCut_retainedBand_strip p J ρ hρ hρ' (k l) (σ l) (cuts.get l).level (hσ l))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hbound
    apply hbound.trans
    have hlen := primaryGlobalLeafCode_depth coords count ρ hρ 0 j
    rw [hj] at hlen
    have hlen' : (cuts.length:ℝ)≤2*(p.1.1:ℝ)+2*(p.2.1:ℝ)+4 := by
      exact_mod_cast (show cuts.length≤2*p.1.1+2*p.2.1+4 by simpa [cuts,T] using hlen)
    unfold primaryTransitionBandBound
    rw [hJ] at hlen' ⊢
    exact mul_le_mul_of_nonneg_right hlen' (by positivity)
  · intro ξ hξ hbad
    change ¬(∀ a∈cuts,a.OffTransition ξ) at hbad
    push Not at hbad
    obtain ⟨a,ha,hnot⟩ := hbad
    obtain ⟨l,hl,he⟩ := List.getElem_of_mem ha
    let l' : Fin cuts.length := ⟨l,hl⟩
    have he' : cuts.get l'=a := by simpa only [List.get_eq_getElem] using he
    rw [← he'] at hnot
    change ¬((cuts.get l').coordinateFn ξ≤(cuts.get l').level-(cuts.get l').width ∨
      (cuts.get l').level+(cuts.get l').width≤(cuts.get l').coordinateFn ξ) at hnot
    rw [hw l',hx l' ξ] at hnot
    exact mem_iUnion.mpr ⟨l',hgBand ξ hξ,(lt_of_not_ge (fun h => hnot (Or.inl h))).le,
      (lt_of_not_ge (fun h => hnot (Or.inr h))).le⟩

end HighDimPolya

end
end

/-! ## Primary Transition Gamma Mass -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

section
variable {n J K : ℕ} (hn : 0<n) (hK : 1≤K)
  (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
  (hd : 4*K*(K+2)≤((n+1)+(J+1))+K)
  (hlarge : 8*retainedShiftExponent t M≤(K:ℝ))
  (hd₁ : 8*((J+1)+K+3)≤((n+1)+(J+1))+K)
  (hd₂ : K*((J+1)+K+3)≤((n+1)+(J+1))+K)
  (e : Fin K → Fin (((n+1)+(J+1))+K)) (he : Function.Injective e)
  (a : Fin (((n+1)+(J+1))+K) → ℝ) (ha : ∀ i,0≤a i)
  (hwidth : ∀ k,a (e k)≤1/(K:ℝ)) (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
  (coords : List (Fin (((n+1)+(J+1))+K))) (hnd : coords.Nodup)
  (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  (ss : List (SourceCellMask K)) (hs : SourceCellMask.DisjointFamily ss)
  (p : PrimaryGlobalLabel) (hpJ : p.1.1=J) (hpcount : p.2.1<count)
  (hY : ∀ k∈coords.take (J+1),∀ l,e l≠k)

local notation "d" => (((n+1)+(J+1))+K)
local notation "β" => retainedPrimaryShiftRate d (J+1) K t M
local notation "T" => primaryGlobalFlatTree coords count ρ hρ
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss

include hn hK hR hscale hd hlarge hd₁ hd₂ he ha hwidth hS hsum hnd hρ' hs hpJ hpcount hY in
theorem primaryLabeledChild_primaryTransition_mass (i : (T).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (hp : primaryGlobalLeafCode coords count ρ hρ 0 i=some p)
    (j : Option (Fin ss.length)) (Z : Set (Ambient K)) (hZ : MeasurableSet Z)
    (hz : ∀ z,SourceCellMask.localFactor ss j z≠0 → z∈Z) :
    let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi j
    let Q := (U).fromOne.program.evaluate
    (∫ ξ in (flatPathStableSet ((T).leafCuts i))ᶜ,
      (Q.output ξ row)^2*sourceShiftMajorant (((d:ℕ):ℝ)/2) t R e M a ξ ∂angularFrequencyMeasure d)≤
        radialWeylDensity d*retainedPrimaryShiftConstant t M S*primaryTransitionBandBound p ρ*
          normalizedGaussianCut β Z := by
  dsimp only
  let A := (flatPathStableSet ((T).leafCuts i))ᶜ
  let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi j
  let Q := (U).fromOne.program.evaluate
  let u := fun ξ => Q.output ξ row
  let w := A.indicator u
  let Γ := sourceShiftMajorant (((d:ℕ):ℝ)/2) t R e M a
  have hA : MeasurableSet A := (flatPathStableSet_measurable _).compl
  have hw : Measurable w := (Q.output_measurable row).indicator hA
  have hbound (ξ : Ambient d) : |w ξ|≤1 := by
    by_cases hξ : ξ∈A
    · change |A.indicator u ξ|≤1
      rw [indicator_of_mem hξ]
      have hu := Q.output_bounds ξ row
      change |Q.output ξ row|≤1
      rw [abs_of_nonneg hu.1]
      exact hu.2
    · simp [w,indicator_of_notMem hξ]
  obtain ⟨g,hg,B,hB,hBmass,hy⟩ := exists_primaryRetainedTransition_chart e he coords hnd count ρ hρ hρ'
    p hpJ hpcount i hp hY
  have hsupp (ξ : Ambient d) (hξ : w ξ≠0) : ξ∈retainedPrimaryDomain e he g hg B Z := by
    have hξA : ξ∈A := by
      by_contra h
      exact hξ (indicator_of_notMem h u)
    have hnz : Q.output ξ row≠0 := by
      change A.indicator u ξ≠0 at hξ
      rwa [indicator_of_mem hξA] at hξ
    change (U).fromOne.program.evaluate.output ξ
      (primaryCellChildIndex coords count J₂ ρ hρ e ss i hi j)≠0 at hnz
    rw [primaryCellChildIndex_weight coords count J₂ ρ hρ e ss hs i hi j ξ] at hnz
    have hcoord : (retainedFrameSplit e he ξ).1=selectedCoordinates e ξ := by
      apply PiLp.ext
      intro k
      exact retainedFrameSplit_fst e he ξ k
    change (retainedFrameSplit e he ξ).1∈Z ∧
      ((retainedFrameSplit g hg (retainedFrameSplit e he ξ).2).1∈B ∧
        (retainedFrameSplit g hg (retainedFrameSplit e he ξ).2).2∈univ)
    exact ⟨hcoord.symm ▸ hz _ (mul_ne_zero_iff.mp hnz).2,
      hy ξ (mul_ne_zero_iff.mp hnz).1 hξA,mem_univ _⟩
  have hrs := retainedPrimaryShiftRate_bounds (J := J+1) (by omega : 0<K) t M hlarge hd₁ hd₂
  have hβ₀ : 0<β := (by norm_num : (0:ℝ)<3/4).trans_le hrs.2.1
  have hmass := (angular_weighted_sourceShiftMajorant_localized hn hK hrs.1 t R M hR hscale hd hβ₀
    e he a ha hwidth S hS hsum g hg B hB Z hZ w hw hbound hsupp).2
  have hInt : (∫ ξ,(w ξ)^2*Γ ξ ∂angularFrequencyMeasure d)=
      ∫ ξ in A,(u ξ)^2*Γ ξ ∂angularFrequencyMeasure d := by
    rw [← integral_indicator hA]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro ξ
    by_cases hξ : ξ∈A <;> simp [w,hξ]
  have hfac : 0≤radialWeylDensity d*retainedPrimaryShiftConstant t M S :=
    mul_nonneg (radialWeylDensity_pos (by omega)).le (retainedPrimaryShiftConstant_nonneg _ _ _)
  change (∫ ξ in A,(u ξ)^2*Γ ξ ∂angularFrequencyMeasure d)≤_
  rw [← hInt]
  exact hmass.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBmass hfac)
    (normalizedGaussianCut_nonneg _ _))

include hn hK hR hscale hd hlarge hd₁ hd₂ he ha hwidth hS hsum hnd hρ' hs hpJ hpcount hY in
theorem primaryLabeledChild_primaryTransition_conical_mass
    {τ : ℝ} (hτ : 0<τ) (hτ' : τ<1) (hR₀ : 0<R)
    (i : (T).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (hp : primaryGlobalLeafCode coords count ρ hρ 0 i=some p)
    (j : Fin ss.length) {δ : ℝ} (P : SourceAngularNet K δ) (k : ↥P.sites × SourceRadialBand)
    (hm : tsupport (ss.get j).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) k) :
    let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi (some j)
    let Q := (U).fromOne.program.evaluate
    (∫ ξ in (flatPathStableSet ((T).leafCuts i))ᶜ,
      (Q.output ξ row)^2*sourceShiftMajorant (((d:ℕ):ℝ)/2) t R e M a ξ ∂angularFrequencyMeasure d)≤
        radialWeylDensity d*retainedPrimaryShiftConstant t M S*primaryTransitionBandBound p ρ*
          ((P.areaFraction k.1).toReal*retainedBandGaussianBound K τ (1+retainedShiftExponent t M) k.2) := by
  let Z := P.conical ((1-τ)*R) ((1+τ)*R) k
  have hz (z : Ambient K) (hz : SourceCellMask.localFactor ss (some j) z≠0) : z∈Z :=
    hm (subset_tsupport _ (show (ss.get j).mask z≠0 from fun hzero => hz ((ss.get j).high_eq_zero hzero)))
  have hh := primaryLabeledChild_primaryTransition_mass hn hK t R M hR hscale hd hlarge hd₁ hd₂ e he a ha
    hwidth S hS hsum coords hnd count J₂ ρ hρ hρ' ss hs p hpJ hpcount hY i hi hp (some j) Z
    (P.isOpen_conical _ _ k).measurableSet hz
  have hrs := (retainedPrimaryShiftRate_bounds (J := J+1) (by omega : 0<K) t M hlarge hd₁ hd₂).2
  have hb : 0<β := (by norm_num : (0:ℝ)<3/4).trans_le hrs.1
  have heq : normalizedGaussianCut β Z=(P.areaFraction k.1).toReal*
      normalizedGaussianCut β (k.2.region ((1-τ)*R) ((1+τ)*R) : Set (Ambient K)) :=
    P.normalizedGaussianCut_conical (by omega) _ _ k hb
  dsimp only at hh ⊢
  rw [heq] at hh
  have hβlo : 1/2≤β := (by norm_num : (1/2:ℝ)≤3/4).trans hrs.1
  have hrad := normalizedGaussianCut_sourceRadialBand hK hR₀ hR hτ hτ' hβlo hrs.2.1 hrs.2.2 k.2
  have hC : 0≤radialWeylDensity d*retainedPrimaryShiftConstant t M S*primaryTransitionBandBound p ρ :=
    mul_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
      (retainedPrimaryShiftConstant_nonneg t M S)) (by unfold primaryTransitionBandBound; positivity)
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad ENNReal.toReal_nonneg) hC)

end
end HighDimPolya

end
end

/-! ## Primary Main Diagonal Mass -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

def primaryTransitionWidthConstant (J₀ : ℕ) : ℝ :=
  ((J₀:ℝ)+1)*(2:ℝ)^J₀*Real.exp ((J₀:ℝ)/2)

lemma primaryTransitionWidthConstant_nonneg (J₀ : ℕ) : 0≤primaryTransitionWidthConstant J₀ := by
  unfold primaryTransitionWidthConstant
  positivity

theorem primaryTransitionBandBound_le_main (p : PrimaryGlobalLabel)
    (J₀ : ℕ) (hj : p.1.1≤J₀) (hn : p.2.1≤J₀) (hm : p.2.2=true)
    {ρ : ℝ} (hρ : 0≤ρ) :
    primaryTransitionBandBound p ρ≤ρ*primaryTransitionWidthConstant J₀*retainedLabelGaussianBound p ρ := by
  have hj' : (p.1.1:ℝ)≤J₀ := by exact_mod_cast hj
  have hn' : (p.2.1:ℝ)≤J₀ := by exact_mod_cast hn
  have hnum : 2*(p.1.1:ℝ)+2*(p.2.1:ℝ)+4≤4*((J₀:ℝ)+1) := by linarith
  have hpow : (2:ℝ)^p.1.1≤(2:ℝ)^J₀ := pow_le_pow_right₀ (by norm_num) hj
  have he : 1≤Real.exp ((J₀:ℝ)/2)*Real.exp (-(p.1.1:ℝ)/2) := by
    rw [←Real.exp_add,←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  let w := Real.exp (-(p.2.1:ℝ)^2/4)
  have hw : 0≤w := (Real.exp_pos _).le
  have hprod : primaryTransitionBandBound p ρ≤(ρ*((J₀:ℝ)+1)*(2:ℝ)^J₀)*w := by
    have h := mul_le_mul
      (mul_le_mul_of_nonneg_right hnum (by positivity : 0≤ρ/4)) hpow
      (by positivity : 0≤(2:ℝ)^p.1.1) (by positivity : 0≤4*((J₀:ℝ)+1)*(ρ/4))
    have hh := mul_le_mul_of_nonneg_right h hw
    simpa only [primaryTransitionBandBound,show
      4*((J₀:ℝ)+1)*(ρ/4)=ρ*((J₀:ℝ)+1) by ring,mul_assoc,w] using hh
  apply hprod.trans
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hw)
    (show 0≤ρ*((J₀:ℝ)+1)*(2:ℝ)^J₀ by positivity)
  have hp : 0≤ρ*((J₀:ℝ)+1)*(2:ℝ)^J₀*(Real.exp ((J₀:ℝ)/2)*Real.exp (-(p.1.1:ℝ)/2)*w) :=
    by positivity
  calc
    _ ≤ ρ*((J₀:ℝ)+1)*(2:ℝ)^J₀*(Real.exp ((J₀:ℝ)/2)*Real.exp (-(p.1.1:ℝ)/2)*w) :=
      by simpa only [one_mul] using hh
    _ ≤ 2*(ρ*((J₀:ℝ)+1)*(2:ℝ)^J₀*(Real.exp ((J₀:ℝ)/2)*Real.exp (-(p.1.1:ℝ)/2)*w)) :=
      by linarith only [hp]
    _ = _ := by
      simp only [primaryTransitionWidthConstant,retainedLabelGaussianBound,hm,ite_true]
      dsimp only [w]
      rw [show -(p.1.1:ℝ)/2-(p.2.1:ℝ)^2/4= -(p.1.1:ℝ)/2+(-(p.2.1:ℝ)^2/4) by ring,
        Real.exp_add]
      ring

lemma sqrt_transition_product_le {A p t s x y z : ℝ}
    (hA : 0≤A) (hp : 0≤p) (hp₁ : p≤1) (ht : 0≤t) (hs : 0 ≤ s) (_hx : 0≤x) (_hy : 0≤y)
    (h₁ : x≤A*t*p) (h₂ : y≤A*s) (h₃ : z≤A*p) :
    Real.sqrt (x+y)*Real.sqrt z≤A*(Real.sqrt t*p+Real.sqrt s) := by
  have ha := add_le_add h₁ h₂
  have hh := mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt h₃)
    (Real.sqrt_nonneg z) (Real.sqrt_nonneg _)
  have htp : 0≤t*p := mul_nonneg ht hp
  have hsplit : Real.sqrt (t*p+s)≤Real.sqrt (t*p)+Real.sqrt s := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith only [Real.sq_sqrt (add_nonneg htp hs), Real.sq_sqrt htp, Real.sq_sqrt hs,
      mul_nonneg (Real.sqrt_nonneg (t*p)) (Real.sqrt_nonneg s)]
  have hP : Real.sqrt p≤1 := by simpa using Real.sqrt_le_sqrt hp₁
  calc
    _ ≤ Real.sqrt (A*t*p+A*s)*Real.sqrt (A*p) := hh
    _ = A*(Real.sqrt (t*p+s)*Real.sqrt p) := by
      rw [show A*t*p+A*s=A*(t*p+s) by ring,Real.sqrt_mul hA,Real.sqrt_mul hA]
      linear_combination (Real.sqrt (t*p+s)*Real.sqrt p)*Real.sq_sqrt hA
    _ ≤ A*((Real.sqrt (t*p)+Real.sqrt s)*Real.sqrt p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsplit (Real.sqrt_nonneg _)) hA
    _ = A*(Real.sqrt t*p+Real.sqrt s*Real.sqrt p) := by
      rw [Real.sqrt_mul ht]
      linear_combination (A*Real.sqrt t)*Real.sq_sqrt hp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_of_le_one_right (Real.sqrt_nonneg _) hP)) hA

theorem primaryPrincipalChild_phase_masses_at_dimension {d K : ℕ} (hK : 1≤K)
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+2)≤d)
    (hlarge : 8*retainedShiftExponent t M≤(K:ℝ))
    (e : Fin K → Fin d) (he : Function.Injective e)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (hwidth : ∀ k,a (e k)≤1/(K:ℝ))
    (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
    (coords : List (Fin d)) (hnd : coords.Nodup) (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (ss : List (SourceCellMask K)) (hs : SourceCellMask.DisjointFamily ss)
    (p : PrimaryGlobalLabel) (hpcount : p.2.1<count)
    (hd₁ : 8*((p.1.1+1)+K+3)≤d) (hd₂ : K*((p.1.1+1)+K+3)≤d)
    (hY : ∀ k∈coords.take (p.1.1+1),∀ l,e l≠k)
    (hR₀ : 0<R) {τ : ℝ} (hτ : 0<τ) (hτ' : τ<1)
    (i : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (hp : primaryGlobalLeafCode coords count ρ hρ 0 i=some p)
    (j : Fin ss.length) {δ : ℝ} (P : SourceAngularNet K δ) (ω : ↥P.sites)
    (hm : tsupport (ss.get j).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) (ω,.principal))
    {ζ : ℝ} (hζ : 0≤ζ)
    (hZ : sourceRetainedGaussian K (SourceCellMask.exceptionalSet ss)≤ENNReal.ofReal ζ)
    (J₀ : ℕ) (hJ : p.1.1≤J₀) (hN : p.2.1≤J₀) (hmain : p.2.2=true) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi (some j)
    let Q := (primaryCellRefinedTree coords count J₂ ρ hρ e ss).fromOne.program.evaluate
    let f := fun ξ => (Q.output ξ row)^2*sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ
    let W := radialWeylDensity d*principalChildLabelFactor t M S p ρ
    let area := (P.areaFraction ω).toReal
    (∫ ξ in (flatPathStableSet (T.leafCuts i))ᶜ,f ξ ∂angularFrequencyMeasure d)≤
      W*(ρ*primaryTransitionWidthConstant J₀)*area ∧
    (∫ ξ in selectedCoordinates e ⁻¹' SourceCellMask.exceptionalSet ss,f ξ ∂angularFrequencyMeasure d)≤
      W*Real.sqrt ζ ∧ Q.sourceOutputMass t R M e a row≤W*area := by
  obtain ⟨n,hn,rfl⟩ : ∃ n : ℕ,0<n ∧ d=((n+1)+(p.1.1+1))+K :=
    ⟨d-((p.1.1+1)+K+1),by omega,by omega⟩
  have hpri := primaryLabeledChild_primaryTransition_conical_mass hn hK t R M hR hscale
    hd hlarge hd₁ hd₂ e he a ha hwidth S hS hsum coords hnd count J₂ ρ hρ hρ' ss hs p rfl hpcount hY
    hτ hτ' hR₀ i hi hp j P (ω,.principal) hm
  have hmask := primaryLabeledChild_maskExceptional_mass hn hK t R M hR hscale
    hd hlarge hd₁ hd₂ e he a ha hwidth S hS hsum coords hnd count J₂ ρ hρ hρ' ss hs p rfl hpcount hY
    i hi hp (some j) hζ hZ
  have hfull := primaryLabeledChild_conical_radial_bound hn hK t R M hR hscale
    hd hlarge hd₁ hd₂ e he a ha hwidth S hS hsum coords hnd count J₂ ρ hρ hρ' ss hs p rfl hpcount hY
    hR₀ hτ hτ' i hi hp j P (ω,.principal) hm
  simp only [retainedBandGaussianBound,ite_true] at hpri hfull
  have hD : 0≤radialWeylDensity (((n+1)+(p.1.1+1))+K)*retainedPrimaryShiftConstant t M S :=
    mul_nonneg (radialWeylDensity_pos (by omega)).le (retainedPrimaryShiftConstant_nonneg _ _ _)
  refine ⟨?_,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (primaryTransitionBandBound_le_main p J₀ hJ hN hmain hρ.le) hD)
      (mul_nonneg (ENNReal.toReal_nonneg (a := P.areaFraction ω))
        (Real.exp_pos (1+retainedShiftExponent t M)).le)
    simpa only [Nat.cast_add,Nat.cast_one] using
      hpri.trans (hh.trans_eq (by simp only [principalChildLabelFactor]; ring))
  · simpa only [Nat.cast_add,Nat.cast_one] using
      hmask.trans_eq (by simp only [principalChildLabelFactor]; ring)
  · exact hfull.trans_eq (by simp only [principalChildLabelFactor]; ring)

end HighDimPolya

end
end

/-! ## Primary Main Diagonal Total -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000

section
variable {n K : ℕ} (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (hlarge : 8*retainedShiftExponent t M≤(K:ℝ))
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k) (hwidth : ∀ k,a (e k)≤1/(K:ℝ))
  (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup)
  (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  {τ : ℝ} (hτ : 0<τ) (hτ' : τ<1) (hR₀ : 0<R)
  (P : SourceAngularNet K (τ/2)) (m : ↥P.sites × SourceRadialBand → SourceCellMask K)
  (hm : ∀ q,tsupport (m q).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) q)

local notation "d" => ((n+K)+1)
local notation "I" => PrimarySelectedLeaf coords count J₂ ρ hρ
local notation "tag" => primarySelectedLabel coords count J₂ ρ hρ
local notation "T" => primaryGlobalFlatTree coords count ρ hρ
local notation "ss" => SourceCellMask.familyList m
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e (ss)

include hlarge hwidth hnd hρ' hτ hτ' hR₀ hm in
theorem primaryMainPrincipalDiagonals_weighted_cost
    (hcut : J₂<count) (h₁ : 8*((J₂+1)+K+3)≤d) (h₂ : K*((J₂+1)+K+3)≤d)
    (hY : ∀ k∈coords.take (J₂+1),∀ l,e l≠k)
    (J₀ : ℕ) {ζ : ℝ} (hζ : 0≤ζ)
    (hbad : sourceRetainedGaussian K (SourceCellMask.exceptionalSet (ss))≤ENNReal.ofReal ζ)
    (A : ℕ) (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hpos : 0<volume Ω) (hf : volume Ω<⊤) :
    let k := fun ω : ↥P.sites => SourceCellMask.familyListIndex m (ω,.principal)
    let row := fun (i : I) ω => primaryCellChildIndex coords count J₂ ρ hρ e (ss) i.1 i.2 (some (k ω))
    let D := fun i ω => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (actualRoughPositionData hΩ hf) (row i ω) (row i ω)
    let L := fun i : I => (primaryGlobalLengthCost d 1 (some (tag i))+
      primaryGlobalLengthCost d 1 (some (tag i)))^A
    let chosen := (Finset.univ : Finset I).filter fun i =>
      (tag i).1.1≤J₀ ∧ (tag i).2.1≤J₀ ∧ (tag i).2.2=true
    (∀ i ω,IsTraceClass (D i ω)) ∧
    (∑ i∈chosen,∑ ω : ↥P.sites,L i*(extendedTraceNorm (D i ω)).toReal)≤
      (32*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)*radialWeylDensity d)*(2:ℝ)^A*
        (Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTotalMass (1/8) A))^2*
          (Real.sqrt (ρ*primaryTransitionWidthConstant J₀)+
            (Fintype.card ↥P.sites:ℝ)*Real.sqrt (Real.sqrt ζ)) := by
  dsimp only
  let k := fun ω : ↥P.sites => SourceCellMask.familyListIndex m (ω,.principal)
  let row := fun (i : I) ω => primaryCellChildIndex coords count J₂ ρ hρ e (ss) i.1 i.2 (some (k ω))
  let D := fun i ω => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
    (U).fromOne.program (actualRoughPositionData hΩ hf) (row i ω) (row i ω)
  let L := fun i : I => (primaryGlobalLengthCost d 1 (some (tag i))+
    primaryGlobalLengthCost d 1 (some (tag i)))^A
  let chosen := (Finset.univ : Finset I).filter fun i =>
    (tag i).1.1≤J₀ ∧ (tag i).2.1≤J₀ ∧ (tag i).2.2=true
  let Q := (U).fromOne.program.evaluate
  let density := fun i ω ξ => (Q.output ξ (row i ω))^2*sourceShiftMajorant (((d:ℕ):ℝ)/2) t R e M a ξ
  let m₁ := fun i ω => ∫ ξ in (flatPathStableSet ((T).leafCuts i.1))ᶜ,density i ω ξ ∂angularFrequencyMeasure d
  let m₂ := fun i ω => ∫ ξ in selectedCoordinates e ⁻¹' SourceCellMask.exceptionalSet (ss),
    density i ω ξ ∂angularFrequencyMeasure d
  let m₀ := fun i ω => Q.sourceOutputMass t R M e a (row i ω)
  let α := 32*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)
  let V := radialWeylDensity d
  let f := fun i : I => principalChildLabelFactor t M S (tag i) ρ
  let W := fun i : I => primaryGlobalLengthCost d A (some (tag i))*Real.sqrt (f i)
  let H := fun ω : ↥P.sites => (P.areaFraction ω).toReal
  let Y := fun ω : ↥P.sites => Real.sqrt (ρ*primaryTransitionWidthConstant J₀)*H ω+
    Real.sqrt (Real.sqrt ζ)
  let G := (α*V)*(2:ℝ)^A
  have hα : 0≤α := mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    (heatDeficit_bounds (by omega) hΩ hpos hf (by positivity : 0<((d:ℕ):ℝ)/2)).1.le
  have hV : 0≤V := (radialWeylDensity_pos (by omega)).le
  have hf₀ (i : I) : 0≤f i := principalChildLabelFactor_nonneg _ _ _ _ hρ.le
  have hW (i : I) : 0≤W i :=
    mul_nonneg (primaryGlobalLengthCost_nonneg _ _ _) (Real.sqrt_nonneg _)
  have hH₀ (ω : ↥P.sites) : 0≤H ω := ENNReal.toReal_nonneg
  have hH : (∑ ω : ↥P.sites,H ω)=1 := P.sum_areaFraction_toReal (by omega)
  have hH₁ (ω : ↥P.sites) : H ω≤1 :=
    (Finset.single_le_sum (fun ν _ => hH₀ ν) (Finset.mem_univ ω)).trans_eq hH
  have hs : SourceCellMask.DisjointFamily (ss) :=
    SourceCellMask.familyList_disjoint m _ (P.conical_pairwise (by nlinarith only [mul_pos hτ hR₀])) hm
  have htrace (i : I) (ω : ↥P.sites) :
      extendedTraceNorm (D i ω)≤ENNReal.ofReal (α*Real.sqrt (m₁ i ω+m₂ i ω)*Real.sqrt (m₀ i ω)) := by
    let Graft := primaryCellGraft coords count J₂ ρ hρ e (ss)
    let q : (Graft i.1).Leaf := cast (congrArg FlatCutTree.Leaf
      (primaryCellGraft_at_selected coords count J₂ ρ hρ e (ss) i.1 i.2).symm)
        (SourceCellMask.leafEquiv e (ss) (some (k ω)))
    exact primaryRefinedDiagonal_rough_traceNorm_le_primary_and_mask hK t R M hR hscale hd e he a ha
      S hS hsum coords count J₂ ρ hρ (ss) i.1 q Ω hΩ hpos hf
  have hmass (i : I) (hi : i∈chosen) (ω : ↥P.sites) :
      m₁ i ω≤V*f i*(ρ*primaryTransitionWidthConstant J₀)*H ω ∧
        m₂ i ω≤V*f i*Real.sqrt ζ ∧ m₀ i ω≤V*f i*H ω := by
    have hi' := primarySelectedLabel_bounds coords count J₂ ρ hρ i
    have hc := (Finset.mem_filter.mp hi).2
    have hiY : ∀ k∈coords.take ((tag i).1.1+1),∀ l,e l≠k :=
      fun u hu => hY u ((List.take_sublist_take_left (by omega)).subset hu)
    have hiK : K*((tag i).1.1+1+K+3)≤d := (Nat.mul_le_mul_left K (by omega)).trans h₂
    have hmask : tsupport ((ss).get (k ω)).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) (ω,.principal) := by
      change tsupport ((ss).get (SourceCellMask.familyListIndex m (ω,.principal))).mask⊆_
      rw [SourceCellMask.familyList_get_index]
      exact hm (ω,.principal)
    have hd' : 4*K*(K+2)≤d := by nlinarith only [hd,Nat.zero_le K]
    exact primaryPrincipalChild_phase_masses_at_dimension hK t R M hR hscale hd' hlarge
      e he a ha hwidth S hS hsum coords hnd count J₂ ρ hρ hρ' (ss) hs (tag i)
      (by omega) (by omega) hiK hiY hR₀ hτ hτ' i.1 i.2
      (primarySelectedLabel_spec coords count J₂ ρ hρ i) (k ω) P ω hmask hζ hbad J₀ hc.1 hc.2.1 hc.2.2
  refine ⟨fun i ω => (htrace i ω).trans_lt ENNReal.ofReal_lt_top,?_⟩
  have hterm (i : I) (hi : i∈chosen) (ω : ↥P.sites) :
      L i*(extendedTraceNorm (D i ω)).toReal≤G*(W i)^2*Y ω := by
    have hh := hmass i hi ω
    have hprod : Real.sqrt (m₁ i ω+m₂ i ω)*Real.sqrt (m₀ i ω)≤V*f i*Y ω :=
      sqrt_transition_product_le (mul_nonneg hV (hf₀ i)) (hH₀ ω) (hH₁ ω)
        (mul_nonneg hρ.le (primaryTransitionWidthConstant_nonneg _)) (Real.sqrt_nonneg ζ)
        (integral_nonneg fun ξ => mul_nonneg (sq_nonneg _) (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha ξ))
        (integral_nonneg fun ξ => mul_nonneg (sq_nonneg _) (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha ξ))
        hh.1 hh.2.1 hh.2.2
    have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htrace i ω)
    rw [ENNReal.toReal_ofReal (by positivity)] at hn
    have hL : 0≤L i :=
      pow_nonneg (add_nonneg (primaryGlobalLengthCost_nonneg _ _ _) (primaryGlobalLengthCost_nonneg _ _ _)) _
    have hPoly := primaryLength_pair_pow_le d A (some (tag i)) (some (tag i))
    have hY₀ : 0≤Y ω := add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hH₀ ω)) (Real.sqrt_nonneg _)
    calc
      _ ≤ L i*(α*Real.sqrt (m₁ i ω+m₂ i ω)*Real.sqrt (m₀ i ω)) := mul_le_mul_of_nonneg_left hn hL
      _ ≤ L i*(α*(V*f i*Y ω)) := by
        rw [mul_assoc α]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hα) hL
      _ ≤ ((2:ℝ)^A*primaryGlobalLengthCost d A (some (tag i))*
          primaryGlobalLengthCost d A (some (tag i)))*(α*(V*f i*Y ω)) :=
        mul_le_mul_of_nonneg_right hPoly (mul_nonneg hα (mul_nonneg (mul_nonneg hV (hf₀ i)) hY₀))
      _ = _ := by
        dsimp only [G,W]
        rw [mul_pow,Real.sq_sqrt (hf₀ i)]
        ring
  let B := Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTotalMass (1/8) A)
  let F := Real.sqrt (ρ*primaryTransitionWidthConstant J₀)+
    (Fintype.card ↥P.sites:ℝ)*Real.sqrt (Real.sqrt ζ)
  have hF : 0≤F := by dsimp only [F]; positivity
  have hG : 0≤G := mul_nonneg (mul_nonneg hα hV) (by positivity)
  have hYsum : (∑ ω : ↥P.sites,Y ω)=F := by
    dsimp only [Y]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,hH,mul_one]
    simp [F,nsmul_eq_mul]
  have hWsum := primarySelected_weighted_sqrt_sum coords count J₂ A ρ hρ hρ' t M S
  have hWsq : (∑ i∈chosen,(W i)^2)≤B^2 := by
    calc
      _ ≤ ∑ i : I,(W i)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ i : I,∑ j : I,W i*W j := by
        apply Finset.sum_le_sum
        intro i _
        rw [pow_two]
        exact Finset.single_le_sum (fun j _ => mul_nonneg (hW i) (hW j)) (Finset.mem_univ i)
      _ = (∑ i : I,W i)^2 := by
        simp_rw [←Finset.mul_sum]
        rw [←Finset.sum_mul,pow_two]
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => hW i)) hWsum 2
  change (∑ i∈chosen,∑ ω : ↥P.sites,L i*(extendedTraceNorm (D i ω)).toReal)≤G*B^2*F
  calc
    _ ≤ ∑ i∈chosen,∑ ω : ↥P.sites,(G*(W i)^2)*Y ω :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun ω _ => hterm i hi ω))
    _ = ∑ i∈chosen,G*(W i)^2*F := by
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.mul_sum,hYsum]
    _ = G*(∑ i∈chosen,(W i)^2)*F := by
      rw [←Finset.sum_mul,←Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWsq hG) hF

end
end HighDimPolya

end
end

/-! ## Primary Opposite Principal Total -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

section
variable {n K : ℕ} (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (hlarge : 8*retainedShiftExponent t M≤(K:ℝ))
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k) (hwidth : ∀ k,a (e k)≤1/(K:ℝ))
  (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup)
  (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  {τ : ℝ} (hτ : 0<τ) (hτ' : τ<1) (hR₀ : 0<R)
  (P : SourceAngularNet K (τ/2)) (m : ↥P.sites × SourceRadialBand → SourceCellMask K)
  (hm : ∀ q,tsupport (m q).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) q)

local notation "d" => ((n+K)+1)
local notation "I" => PrimarySelectedLeaf coords count J₂ ρ hρ
local notation "label" => primarySelectedLabel coords count J₂ ρ hρ
local notation "ss" => SourceCellMask.familyList m
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e (ss)

include hlarge hwidth hnd hρ' hτ hτ' hR₀ hm in
theorem primaryAllOppositePrincipal_weighted_cost
    (hcut : J₂<count) (h₁ : 8*((J₂+1)+K+3)≤d) (h₂ : K*((J₂+1)+K+3)≤d)
    (hY : ∀ k∈coords.take (J₂+1),∀ l,e l≠k)
    (A : ℕ) (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hpos : 0<volume Ω) (hf : volume Ω<⊤) :
    let k := fun ω : ↥P.sites => SourceCellMask.familyListIndex m (ω,.principal)
    let row := fun (i : I) ω => primaryCellChildIndex coords count J₂ ρ hρ e (ss) i.1 i.2 (some (k ω))
    let D := fun i j ω => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (actualRoughPositionData hΩ hf) (row i ω) (row j (P.opposite ω))
    let L := fun i j : I => (primaryGlobalLengthCost d 1 (some (label i))+
      primaryGlobalLengthCost d 1 (some (label j)))^A
    (∀ i j ω,IsTraceClass (D i j ω)) ∧
      (∑ i : I,∑ j : I,∑ ω : ↥P.sites,L i j*(extendedTraceNorm (D i j ω)).toReal)≤
        (64*τ*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)*radialWeylDensity d)*(2:ℝ)^A*
          (Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTotalMass (1/8) A))^2 := by
  dsimp only
  let k := fun ω : ↥P.sites => SourceCellMask.familyListIndex m (ω,.principal)
  let row := fun (i : I) ω => primaryCellChildIndex coords count J₂ ρ hρ e (ss) i.1 i.2 (some (k ω))
  let D := fun i j ω => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
    (U).fromOne.program (actualRoughPositionData hΩ hf) (row i ω) (row j (P.opposite ω))
  let L := fun i j : I => (primaryGlobalLengthCost d 1 (some (label i))+
    primaryGlobalLengthCost d 1 (some (label j)))^A
  let F := fun i : I => Real.sqrt (principalChildLabelFactor t M S (label i) ρ)
  let W := fun i : I => primaryGlobalLengthCost d A (some (label i))*F i
  let G := 64*τ*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)*radialWeylDensity d
  have hpair (i j : I) :
      (∀ ω : ↥P.sites,IsTraceClass (D i j ω)) ∧
        (∑ ω : ↥P.sites,L i j*(extendedTraceNorm (D i j ω)).toReal)≤G*L i j*F i*F j := by
    have hi := primarySelectedLabel_bounds coords count J₂ ρ hρ i
    have hj := primarySelectedLabel_bounds coords count J₂ ρ hρ j
    have hiY : ∀ k∈coords.take ((label i).1.1+1),∀ l,e l≠k :=
      fun k hk => hY k ((List.take_sublist_take_left (by omega)).subset hk)
    have hjY : ∀ k∈coords.take ((label j).1.1+1),∀ l,e l≠k :=
      fun k hk => hY k ((List.take_sublist_take_left (by omega)).subset hk)
    have hiK : K*((label i).1.1+1+K+3)≤d := (Nat.mul_le_mul_left K (by omega)).trans h₂
    have hjK : K*((label j).1.1+1+K+3)≤d := (Nat.mul_le_mul_left K (by omega)).trans h₂
    exact primaryCellOppositePrincipal_weighted_cost hK t R M hR hscale hd hlarge e he a ha hwidth
      S hS hsum coords hnd count J₂ ρ hρ hρ' hτ hτ' hR₀ P m hm (label i) (label j)
      (by omega) (by omega) (by omega) hiK (by omega) hjK hiY hjY i.1 j.1 i.2 j.2
      (primarySelectedLabel_spec coords count J₂ ρ hρ i)
      (primarySelectedLabel_spec coords count J₂ ρ hρ j) A Ω hΩ hpos hf
  refine ⟨fun i j ω => (hpair i j).1 ω,?_⟩
  have hG : 0≤G := mul_nonneg
    (mul_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (heatDeficit_bounds (by omega) hΩ hpos hf (by positivity : 0<((d:ℕ):ℝ)/2)).1.le)
    (radialWeylDensity_pos (by omega)).le
  have hW (i : I) : 0≤W i :=
    mul_nonneg (primaryGlobalLengthCost_nonneg d A _) (Real.sqrt_nonneg _)
  have hpoly (i j : I) :
      (∑ ω : ↥P.sites,L i j*(extendedTraceNorm (D i j ω)).toReal)≤
        (G*(2:ℝ)^A)*W i*W j := by
    apply (hpair i j).2.trans
    have h := primaryLength_pair_pow_le d A (some (label i)) (some (label j))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h hG) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans_eq
        (by dsimp only [W]; ring)
  let B := Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTotalMass (1/8) A)
  have hsum := primarySelected_weighted_sqrt_sum coords count J₂ A ρ hρ hρ' t M S
  change (∑ i : I,∑ j : I,∑ ω : ↥P.sites,L i j*(extendedTraceNorm (D i j ω)).toReal)≤_
  calc
    _ ≤ ∑ i : I,∑ j : I,(G*(2:ℝ)^A)*W i*W j :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpoly i j))
    _ = (G*(2:ℝ)^A)*(∑ i : I,W i)^2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul,← Finset.mul_sum,pow_two]
      ring
    _ ≤ (G*(2:ℝ)^A)*B^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => hW i)) hsum 2)
        (mul_nonneg hG (by positivity))

end
end HighDimPolya

end
end

/-! ## Primary Exceptional Rough -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

def primaryEarlyMain (J : ℕ) (p : PrimaryGlobalLabel) : Prop :=
  p.1.1 ≤ J ∧ p.2.1 ≤ J ∧ p.2.2 = true

theorem not_primaryEarlyMain (J : ℕ) (p : PrimaryGlobalLabel) :
    ¬primaryEarlyMain J p ↔ p.2.2 = false ∨ J < p.1.1 ∨ J < p.2.1 := by
  unfold primaryEarlyMain
  cases p.2.2 <;> simp; omega

structure PrimaryExceptionalRoughFactors where
  unrefined : ℝ
  residual : ℝ
  nonprincipal : ℝ
  opposite : ℝ
  bufferTail : ℝ
  diagonal : ℝ

def PrimaryExceptionalRoughFactors.total (b : PrimaryExceptionalRoughFactors) : ℝ :=
  b.unrefined + b.residual + 18*b.nonprincipal + b.opposite + b.bufferTail + b.diagonal

def primaryExceptionalRoughFactors (t : ℝ) (M : ℕ) (S : ℝ)
    (d K cells sites J₀ J₂ A : ℕ) (ρ τ ζ : ℝ) : PrimaryExceptionalRoughFactors :=
  let c := primaryShiftMajorantSliceConstant t M S
  let f := Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTotalMass (1/8) A)
  let masks := ((cells+1:ℕ):ℝ)
  ⟨(2:ℝ)^(A+1)*32*c*masks*primaryGlobalSelectedMassBound A d (J₂:ℝ)*primaryGlobalMassSumBound A d,
    (2:ℝ)^(A+1)*16*masks*Real.sqrt (2*c)*f*primaryGlobalMassSumBound A d*Real.sqrt (Real.sqrt ζ),
    16*(2:ℝ)^A*Real.sqrt (nonprincipalRelativeTail K τ (1+retainedShiftExponent t M))*f^2,
    64*τ*(2:ℝ)^A*f^2,
    32*(2:ℝ)^A*(Real.sqrt (400*ρ)*f+
      Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTailMass (1/8) A J₀))*f,
    32*(2:ℝ)^A*f^2*(Real.sqrt (ρ*primaryTransitionWidthConstant J₀)+(sites:ℝ)*Real.sqrt (Real.sqrt ζ))⟩

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (hlarge : 8*retainedShiftExponent t M≤(K:ℝ))
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k) (hwidth : ∀ k,a (e k)≤1/(K:ℝ))
  (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hD : coords.length=(n+K)+1)
  (count J₀ J₂ A : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  {τ : ℝ} (hτ : 0<τ) (hτ' : τ<1) (hR₀ : 0<R)
  (P : SourceAngularNet K (τ/2)) (m : ↥P.sites × SourceRadialBand → SourceCellMask K)
  (hm : ∀ q,tsupport (m q).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) q)

local notation "d" => ((n+K)+1)
local notation "ss" => SourceCellMask.familyList m
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e (ss)
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e (ss)
local notation "I₀" => PrimarySelectedLeaf coords count J₂ ρ hρ
local notation "tag" => primarySelectedLabel coords count J₂ ρ hρ
local notation "label" => primaryGlobalLeafCode coords count ρ hρ 0
local notation "embed" => primaryGraftedAngularEmbedding coords count J₂ ρ hρ e m
local notation "first" => (fun p : I₀ => primaryEarlyMain J₀ (tag p))

include hn hlarge hwidth hnd hD hρ' hτ hτ' hR₀ hm in
theorem primaryActualExceptionalRough_weighted_bound
    (hcut : J₂<count) (h₁ : 8*((J₂+1)+K+3)≤d) (h₂ : K*((J₂+1)+K+3)≤d)
    (hY : ∀ k∈coords.take (J₂+1),∀ l,e l≠k)
    (ht : nonprincipalRelativeTail K τ (1+retainedShiftExponent t M)≤1)
    {ζ : ℝ} (hζ : 0≤ζ)
    (hbad : sourceRetainedGaussian K (SourceCellMask.exceptionalSet (ss))≤ENNReal.ofReal ζ)
    (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hpos : 0<volume Ω) (hf : volume Ω<⊤) :
    let row := primaryCellOutputEquiv coords count J₂ ρ hρ e (ss)
    let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (actualRoughPositionData hΩ hf) (row i) (row j)
    let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
    let factors := primaryExceptionalRoughFactors t M S d K (ss).length (Fintype.card ↥P.sites) J₀ J₂ A ρ τ ζ
    (∀ i j, IsTraceClass (D i j)) ∧
    (∑ i : I, ∑ j : I,
      if ¬primaryGraftedGoodPair coords count J₂ ρ hρ e m P.opposite first i j then
        (L i+L j)^A*(extendedTraceNorm (D i j)).toReal else 0) ≤
      factors.total*(realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)*radialWeylDensity d) := by
  dsimp only
  let row := primaryCellOutputEquiv coords count J₂ ρ hρ e (ss)
  let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
    (U).fromOne.program (actualRoughPositionData hΩ hf) (row i) (row j)
  let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
  let cost := fun i j : I => (L i+L j)^A*(extendedTraceNorm (D i j)).toReal
  let norm := realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)*radialWeylDensity d
  let factors := primaryExceptionalRoughFactors t M S d K (ss).length (Fintype.card ↥P.sites) J₀ J₂ A ρ τ ζ
  let child := fun (p : I₀) (c : ↥P.sites × SourceRadialBand) =>
    primaryCellChildIndex coords count J₂ ρ hρ e (ss) p.1 p.2 (some (SourceCellMask.familyListIndex m c))
  let localCost := fun (p q : I₀) (left right : ↥P.sites × SourceRadialBand) =>
    (primaryGlobalLengthCost d 1 (some (tag p))+primaryGlobalLengthCost d 1 (some (tag q)))^A*
      (extendedTraceNorm (sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
        (U).fromOne.program (actualRoughPositionData hΩ hf) (child p left) (child q right))).toReal
  have hcost (i j : I) : 0 ≤ cost i j :=
    mul_nonneg (pow_nonneg (add_nonneg (primaryGlobalLengthCost_nonneg _ _ _)
      (primaryGlobalLengthCost_nonneg _ _ _)) _) ENNReal.toReal_nonneg
  have hlocal (p q : I₀) (left right : ↥P.sites × SourceRadialBand) :
      cost (embed (p,left)) (embed (q,right)) = localCost p q left right := by
    simp only [cost,L,D,row,localCost,child,primaryGraftedAngularEmbedding_fst,
      primaryGraftedAngularEmbedding_row,primarySelectedLabel_spec]
  have hs : SourceCellMask.DisjointFamily (ss) :=
    SourceCellMask.familyList_disjoint m _ (P.conical_pairwise (by nlinarith only [mul_pos hτ hR₀])) hm
  have hnorm : 0 ≤ norm :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (heatDeficit_bounds (by omega) hΩ hpos hf (by positivity : 0<((d:ℕ):ℝ)/2)).1.le)
      (radialWeylDensity_pos (by omega)).le
  have hu := primaryGraftedUnrefined_rough_weighted_cost hn hK t R M hR hscale hd e he a ha S hS hsum
    coords hnd hD count J₂ A ρ hρ hρ' (ss) (by omega) (by omega) Ω hΩ hpos hf
  have hr := primaryGraftedResidual_rough_weighted_cost hn hK t R M hR hscale hd e he a ha S hS hsum
    coords hnd hD count J₂ A ρ hρ hρ' (ss) hlarge hwidth h₁ h₂ hcut hY hs hζ hbad Ω hΩ hpos hf
  have hnp (flip : Bool) (r s : SourceRadialBand) (hnp' : r≠.principal ∨ s≠.principal) :
      (∑ p : I₀, ∑ q : I₀, ∑ ω : ↥P.sites,
        cost (embed (p,(ω,r))) (embed (q,(if flip then P.opposite ω else ω,s)))) ≤
          factors.nonprincipal*norm := by
    simp only [hlocal]
    exact ((primaryAllMatchedNonprincipal_weighted_cost hK t R M hR hscale hd hlarge e he a ha hwidth
      S hS hsum coords hnd count J₂ ρ hρ hρ' hτ hτ' hR₀ P m hm hcut h₁ h₂ hY flip r s hnp' ht A Ω hΩ hpos hf).2).trans_eq
      (by dsimp only [norm,factors,primaryExceptionalRoughFactors]; ring)
  have ho : (∑ p : I₀, ∑ q : I₀, ∑ ω : ↥P.sites,
      cost (embed (p,(ω,.principal))) (embed (q,(P.opposite ω,.principal)))) ≤ factors.opposite*norm := by
    simp only [hlocal]
    exact ((primaryAllOppositePrincipal_weighted_cost hK t R M hR hscale hd hlarge e he a ha hwidth S hS hsum
      coords hnd count J₂ ρ hρ hρ' hτ hτ' hR₀ P m hm hcut h₁ h₂ hY A Ω hΩ hpos hf).2).trans_eq
      (by dsimp only [norm,factors,primaryExceptionalRoughFactors]; ring)
  have hb : (∑ p : I₀, ∑ q : I₀, ∑ ω : ↥P.sites,
      if ¬first p ∨ ¬first q then cost (embed (p,(ω,.principal))) (embed (q,(ω,.principal))) else 0) ≤
      factors.bufferTail*norm := by
    have hh := (primaryEqualPrincipal_buffer_tail_weighted_cost hK t R M hR hscale hd hlarge e he a ha hwidth
      S hS hsum coords hnd count J₂ ρ hρ hρ' hτ hτ' hR₀ P m hm hcut h₁ h₂ hY J₀ A Ω hΩ hpos hf).2
    apply le_trans ?_ (hh.trans_eq (by dsimp only [norm,factors,primaryExceptionalRoughFactors]; ring))
    apply Finset.sum_le_sum
    intro p _
    apply Finset.sum_le_sum
    intro q _
    apply Finset.sum_le_sum
    intro ω _
    dsimp only
    by_cases ht : ¬first p ∨ ¬first q <;>
      simp only [not_primaryEarlyMain] at ht ⊢ <;>
      simp only [ht,ite_true,ite_false,hlocal,localCost,child,le_refl]
  have hdiag : (∑ p ∈ (Finset.univ : Finset I₀).filter first,∑ ω : ↥P.sites,
      cost (embed (p,(ω,.principal))) (embed (p,(ω,.principal)))) ≤ factors.diagonal*norm := by
    simp only [hlocal,primaryEarlyMain]
    exact ((primaryMainPrincipalDiagonals_weighted_cost hK t R M hR hscale hd hlarge e he a ha hwidth
      S hS hsum coords hnd count J₂ ρ hρ hρ' hτ hτ' hR₀ P m hm hcut h₁ h₂ hY J₀ hζ hbad A Ω hΩ hpos hf).2).trans_eq
      (by dsimp only [norm,factors,primaryExceptionalRoughFactors]; ring)
  have hrad : 0 ≤ factors.nonprincipal*norm := by
    apply mul_nonneg _ hnorm
    dsimp only [factors,primaryExceptionalRoughFactors]
    positivity
  refine ⟨hu.1,?_⟩
  apply (primaryGraftedExceptional_sum_le coords count J₂ ρ hρ e m P.opposite first cost hcost
    (factors.unrefined*norm) (factors.residual*norm) (factors.nonprincipal*norm) (factors.opposite*norm)
    (factors.bufferTail*norm) (factors.diagonal*norm) hrad hu.2 hr.2 hnp ho hb hdiag).trans_eq
  unfold PrimaryExceptionalRoughFactors.total
  ring

end
end HighDimPolya

end
end

/-! ## Primary Main Band Separator -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

@[simp] theorem abs_primaryLabelSign (sign : Bool) : |primaryLabelSign sign| = 1 := by
  cases sign <;> norm_num [primaryLabelSign]

theorem primaryLabelSign_mul_le_abs (sign : Bool) (x : ℝ) : primaryLabelSign sign*x ≤ |x| := by
  rcases primaryLabelSign_cases sign with hs | hs
  · simpa only [hs,one_mul] using le_abs_self x
  · simpa only [hs,neg_one_mul] using neg_le_abs x

structure PrimaryMainBandSeparator {d : ℕ} (axes : List (Fin d)) (ρ width : ℝ)
    (left right : Set (Ambient d)) where
  axis : Fin d
  axis_mem : axis ∈ axes
  sign : ℝ
  sign_abs : |sign| = 1
  cut : ℝ
  cut_abs : |cut| ≤ width
  left_bound : ∀ ξ ∈ left, cut+ρ/2 ≤ sign*ξ axis ∧ |ξ axis| ≤ width
  right_bound : ∀ ξ ∈ right, sign*ξ axis ≤ cut-ρ/2 ∧ |ξ axis| ≤ width

def PrimaryMainBandSeparator.reverse {d : ℕ} {axes : List (Fin d)} {ρ width : ℝ}
    {left right : Set (Ambient d)} (g : PrimaryMainBandSeparator axes ρ width left right) :
    PrimaryMainBandSeparator axes ρ width right left where
  axis := g.axis
  axis_mem := g.axis_mem
  sign := -g.sign
  sign_abs := by rw [abs_neg,g.sign_abs]
  cut := -g.cut
  cut_abs := by simpa only [abs_neg] using g.cut_abs
  left_bound := fun ξ hξ => ⟨by rw [neg_mul]; linarith only [(g.right_bound ξ hξ).1],
    (g.right_bound ξ hξ).2⟩
  right_bound := fun ξ hξ => ⟨by rw [neg_mul]; linarith only [(g.left_bound ξ hξ).1],
    (g.left_bound ξ hξ).2⟩

def PrimaryMainBandSeparator.restrict {d : ℕ} {axes : List (Fin d)} {ρ width : ℝ}
    {left right left' right' : Set (Ambient d)} (g : PrimaryMainBandSeparator axes ρ width left right)
    (hl : left' ⊆ left) (hr : right' ⊆ right) : PrimaryMainBandSeparator axes ρ width left' right' :=
  ⟨g.axis,g.axis_mem,g.sign,g.sign_abs,g.cut,g.cut_abs,
    fun ξ hξ => g.left_bound ξ (hl hξ),fun ξ hξ => g.right_bound ξ (hr hξ)⟩

section
variable {d : ℕ} (coords : List (Fin d)) (count J₂ J : ℕ) (ρ : ℝ) (hρ : 0<ρ)

local notation "T" => primaryGlobalFlatTree coords count ρ hρ
local notation "I₀" => PrimarySelectedLeaf coords count J₂ ρ hρ
local notation "tag" => primarySelectedLabel coords count J₂ ρ hρ
def primarySelectedParentSupport (p : I₀) : Set (Ambient d) :=
  {ξ : Ambient d | SourceCellMask.outputWeight (T) p.1 ξ ≠ 0}

local notation "X" => primarySelectedParentSupport coords count J₂ ρ hρ
local notation "W" => ((J:ℝ)+2)

theorem primaryEarlyMain_axis_support (hcut : J < count) (p : I₀) (hp : primaryEarlyMain J (tag p)) :
    ∃ axis : Fin d, coords[(tag p).1.1]? = some axis ∧ axis ∈ coords.take (J+1) ∧
      ∀ ξ ∈ X p,
        (∀ index < (tag p).1.1, ∀ k : Fin d, coords[index]? = some k → |ξ k| < 3/40-ρ+ρ/8) ∧
        3/40+((tag p).2.1:ℝ)+ρ-ρ/8 < primaryLabelSign (tag p).1.2*ξ axis ∧
        primaryLabelSign (tag p).1.2*ξ axis < 3/40+((tag p).2.1:ℝ)+1-ρ+ρ/8 ∧
        |ξ axis| ≤ W := by
  unfold primaryEarlyMain at hp
  obtain ⟨pre,axis,suffix,hcoords,hidx,_,hband⟩ := primaryGlobalMain_support coords count ρ hρ p.1
    (tag p) (primarySelectedLabel_spec coords count J₂ ρ hρ p) hp.2.2
  have hAxis : coords[(tag p).1.1]? = some axis := by
    rw [hidx]
    exact (congrArg (fun l : List (Fin d) => l[pre.length]?) hcoords).trans
      (by rw [List.getElem?_append_right le_rfl,Nat.sub_self]; simp)
  have htake : axis ∈ coords.take (J+1) :=
    List.mem_of_getElem? ((List.getElem?_take_of_lt (by omega : (tag p).1.1<J+1)).trans hAxis)
  refine ⟨axis,hAxis,htake,?_⟩
  intro ξ hξ
  obtain ⟨hlow,hbound,hhigh⟩ := hband ξ hξ
  have hu := hhigh (hp.2.1.trans_lt hcut)
  refine ⟨?_,hbound,hu,?_⟩
  · intro index hindex k hk
    rw [hcoords,List.getElem?_append_left (hidx ▸ hindex)] at hk
    exact hlow k (List.mem_of_getElem? hk)
  · have hpos : 0 ≤ primaryLabelSign (tag p).1.2*ξ axis := by
      linarith only [hbound,hρ,Nat.cast_nonneg (α := ℝ) (tag p).2.1]
    have hlimit : ((tag p).2.1:ℝ) ≤ J := by exact_mod_cast hp.2.1
    have hsign : |primaryLabelSign (tag p).1.2*ξ axis| = |ξ axis| := by
      rw [abs_mul,abs_primaryLabelSign,one_mul]
    rw [← hsign,abs_of_nonneg hpos]
    linarith only [hu,hlimit,hρ]

theorem primaryEarlyMain_separator (hcut : J < count) (p q : I₀)
    (hp : primaryEarlyMain J (tag p)) (hq : primaryEarlyMain J (tag q)) (hne : p ≠ q) :
    Nonempty (PrimaryMainBandSeparator (coords.take (J+1)) ρ W (X p) (X q)) := by
  have hJ : 0 ≤ (J:ℝ) := Nat.cast_nonneg _
  have earlier (left right : I₀) (hl : primaryEarlyMain J (tag left))
      (hr : primaryEarlyMain J (tag right)) (horder : (tag left).1.1 < (tag right).1.1) :
      Nonempty (PrimaryMainBandSeparator (coords.take (J+1)) ρ W (X left) (X right)) := by
    obtain ⟨i,hi,himem,hlBounds⟩ := primaryEarlyMain_axis_support coords count J₂ J ρ hρ hcut left hl
    obtain ⟨_,_,_,hrBounds⟩ := primaryEarlyMain_axis_support coords count J₂ J ρ hρ hcut right hr
    refine ⟨⟨i,himem,primaryLabelSign (tag left).1.2,abs_primaryLabelSign _,3/40,?_ ,?_ ,?_⟩⟩
    · rw [abs_of_pos (by norm_num : (0:ℝ)<3/40)]
      linarith only [hJ]
    · intro ξ hξ
      have hh := hlBounds ξ hξ
      exact ⟨by linarith only [hh.2.1,hρ,Nat.cast_nonneg (α := ℝ) (tag left).2.1],hh.2.2.2⟩
    · intro ξ hξ
      have hh := (hrBounds ξ hξ).1 (tag left).1.1 horder i hi
      exact ⟨by linarith only [primaryLabelSign_mul_le_abs (tag left).1.2 (ξ i),hh,hρ],
        by linarith only [hh,hJ,hρ]⟩
  rcases lt_trichotomy (tag p).1.1 (tag q).1.1 with hlt | heq | hgt
  · exact earlier p q hp hq hlt
  · obtain ⟨i,hi,himem,hpBounds⟩ := primaryEarlyMain_axis_support coords count J₂ J ρ hρ hcut p hp
    obtain ⟨k,hk,hkmem,hqBounds⟩ := primaryEarlyMain_axis_support coords count J₂ J ρ hρ hcut q hq
    have hik : i = k := Option.some.inj ((heq ▸ hi).symm.trans hk)
    subst k
    by_cases hsign : (tag p).1.2 = (tag q).1.2
    · have hlevel : (tag p).2.1 ≠ (tag q).2.1 := by
        intro eq
        apply hne
        apply primarySelectedLabel_injective coords count J₂ ρ hρ
        exact Prod.ext (Prod.ext heq hsign) (Prod.ext eq (hp.2.2.trans hq.2.2.symm))
      have separate (left right : I₀) (hleft : primaryEarlyMain J (tag left))
          (hright : primaryEarlyMain J (tag right))
          (hrow : (tag left).1.1 = (tag right).1.1)
          (hs : (tag left).1.2 = (tag right).1.2) (hlevel : (tag right).2.1 < (tag left).2.1) :
          Nonempty (PrimaryMainBandSeparator (coords.take (J+1)) ρ W (X left) (X right)) := by
        obtain ⟨i,hi,himem,hlBounds⟩ := primaryEarlyMain_axis_support coords count J₂ J ρ hρ hcut left hleft
        obtain ⟨k,hk,_,hrBounds⟩ := primaryEarlyMain_axis_support coords count J₂ J ρ hρ hcut right hright
        have hik : i = k := Option.some.inj ((hrow ▸ hi).symm.trans hk)
        subst k
        let cut := 3/40+((tag left).2.1:ℝ)
        refine ⟨⟨i,himem,primaryLabelSign (tag left).1.2,abs_primaryLabelSign _,cut,?_ ,?_ ,?_⟩⟩
        · have hn : ((tag left).2.1:ℝ) ≤ J := by exact_mod_cast hleft.2.1
          have hpos : 0 ≤ cut := by dsimp only [cut]; positivity
          rw [abs_of_nonneg hpos]
          dsimp only [cut]
          linarith only [hn]
        · intro ξ hξ
          have hh := hlBounds ξ hξ
          exact ⟨by dsimp only [cut]; linarith only [hh.2.1,hρ],hh.2.2.2⟩
        · intro ξ hξ
          have hh := hrBounds ξ hξ
          have hn : ((tag right).2.1:ℝ)+1 ≤ (tag left).2.1 := by
            exact_mod_cast (Nat.succ_le_of_lt hlevel)
          refine ⟨?_,hh.2.2.2⟩
          rw [hs]
          dsimp only [cut]
          linarith only [hh.2.2.1,hn,hρ]
      rcases lt_or_gt_of_ne hlevel with hl | hr
      · obtain ⟨gap⟩ := separate q p hq hp heq.symm hsign.symm hl
        exact ⟨gap.reverse⟩
      · exact separate p q hp hq heq hsign hr
    · have hs : primaryLabelSign (tag p).1.2 = -primaryLabelSign (tag q).1.2 := by
        generalize (tag p).1.2 = left at hsign ⊢
        generalize (tag q).1.2 = right at hsign ⊢
        cases left <;> cases right <;> simp_all [primaryLabelSign]
      refine ⟨⟨i,himem,primaryLabelSign (tag p).1.2,abs_primaryLabelSign _,0,by rw [abs_zero]; positivity,?_ ,?_⟩⟩
      · intro ξ hξ
        have hh := hpBounds ξ hξ
        exact ⟨by linarith only [hh.2.1,hρ,Nat.cast_nonneg (α := ℝ) (tag p).2.1],hh.2.2.2⟩
      · intro ξ hξ
        have hh := hqBounds ξ hξ
        refine ⟨?_,hh.2.2.2⟩
        rw [hs,neg_mul]
        linarith only [hh.2.1,hρ,Nat.cast_nonneg (α := ℝ) (tag q).2.1]
  · obtain ⟨gap⟩ := earlier q p hq hp hgt
    exact ⟨gap.reverse⟩

end
end HighDimPolya

end
end

/-! ## Primary Exceptional Rough Small -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Filter MeasureTheory Set
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

private theorem continuousAt_zero_small (f : ℝ → ℝ)
    (hf : ContinuousAt f 0) (hzero : f 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ radius > 0, ∀ x : ℝ, 0 ≤ x → x < radius → f x ≤ ε := by
  have hlim : Tendsto f (𝓝 0) (𝓝 0) := by
    simpa only [hzero] using (show Tendsto f (𝓝 0) (𝓝 (f 0)) from hf)
  obtain ⟨radius, hradius, hlt⟩ :=
    Metric.eventually_nhds_iff.mp ((tendsto_order.mp hlim).2 ε hε)
  exact ⟨radius,hradius,fun x hx hxr =>
    (hlt (by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hx] using hxr)).le⟩

theorem primaryExceptionalRoughFactors_small
    (t : ℝ) (M : ℕ) (S : ℝ) (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : ℕ, ∃ ρ₀ τ₀ : ℝ, 0 < ρ₀ ∧ 0 < τ₀ ∧
      ∀ ρ τ : ℝ, 0 < ρ → ρ < ρ₀ → 0 < τ → τ < τ₀ →
        ∃ K₀ : ℕ, ∀ K ≥ K₀, nonprincipalRelativeTail K τ (1+retainedShiftExponent t M) ≤ 1 ∧
          ∀ cells sites : ℕ, ∃ ζ₀ > 0, ∀ ζ : ℝ, 0 ≤ ζ → ζ < ζ₀ →
            ∃ J₂ d₀ : ℕ, J₀ < J₂ ∧ 32 ≤ d₀ ∧ 8*J₂ ≤ d₀ ∧
              ∀ d ≥ d₀, (primaryExceptionalRoughFactors t M S d K cells sites J₀ J₂ A ρ τ ζ).total ≤ ε := by
  let δ := ε/8
  have hδ : 0 < δ := by positivity
  let base := Real.sqrt (principalChildUniformMass t M S)
  let F := base*(4*primaryPolynomialTotalMass (1/8) A)
  have hF : 0 ≤ F :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num)
      (tsum_nonneg (fun p => primaryPolynomialLabelMass_nonneg _ _ _ _)))
  let w := 32*(2:ℝ)^A
  let tail := fun J : ℕ => (w*base*4*F)*primaryPolynomialTailMass (1/8) A J
  have htailLim : Tendsto tail atTop (𝓝 0) := by
    simpa only [tail,mul_zero] using
      (primaryPolynomialTailMass_tendsto (by norm_num : (0:ℝ)<1/8) A).const_mul (w*base*4*F)
  obtain ⟨J₀,hTail⟩ := eventually_atTop.mp ((tendsto_order.mp htailLim).2 δ hδ)
  let width := fun ρ : ℝ => w*(Real.sqrt (400*ρ)*F)*F+w*F^2*Real.sqrt (ρ*primaryTransitionWidthConstant J₀)
  have hwidth : ContinuousAt width 0 := by dsimp only [width]; fun_prop
  obtain ⟨ρ₀,hρ₀,hWidth⟩ := continuousAt_zero_small width hwidth
    (by simp [width]) hδ
  let opp := fun τ : ℝ => 64*τ*(2:ℝ)^A*F^2
  have hopp : ContinuousAt opp 0 := by dsimp only [opp]; fun_prop
  obtain ⟨τ₀,hτ₀,hOpp⟩ := continuousAt_zero_small opp hopp (by simp [opp]) hδ
  refine ⟨J₀,ρ₀,τ₀,hρ₀,hτ₀,?_⟩
  intro ρ τ hρ hρsmall hτ hτsmall
  let radial := 18*16*(2:ℝ)^A*F^2
  have hradial : 0 ≤ radial := by dsimp only [radial]; positivity
  have hrPos : 0 < radial+1 := by linarith
  obtain ⟨K₀,hK₀⟩ := nonprincipalRelativeTail_eventually_small hτ
    (div_pos hδ hrPos) (1+retainedShiftExponent t M)
  refine ⟨K₀,fun K hK => ⟨(hK₀ K hK).1,?_⟩⟩
  have hRad : radial*Real.sqrt (nonprincipalRelativeTail K τ (1+retainedShiftExponent t M)) ≤ δ := by
    apply (mul_le_mul_of_nonneg_left (hK₀ K hK).2 hradial).trans
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hrPos).mpr (by nlinarith only [hδ])
  intro cells sites
  let C := primaryShiftMajorantSliceConstant t M S
  let maskFactor := (2:ℝ)^(A+1)*16*((cells+1:ℕ):ℝ)*Real.sqrt (2*C)*F
  let mask := fun ζ : ℝ => (maskFactor*primaryGlobalAsymptoticSumConstant A+w*F^2*(sites:ℝ))*
    Real.sqrt (Real.sqrt ζ)
  have hmask : ContinuousAt mask 0 := by dsimp only [mask]; fun_prop
  obtain ⟨ζ₀,hζ₀,hMask⟩ := continuousAt_zero_small mask hmask (by simp [mask]) hδ
  refine ⟨ζ₀,hζ₀,?_⟩
  intro ζ hζ hζsmall
  obtain ⟨J₂,du,hJ,hd32,hdJ,hU⟩ := primaryGraftedUnrefined_scalar_small t M A cells J₀ S hδ
  obtain ⟨dm,hM⟩ := primaryGlobalMassSumBounds_eventually A
  refine ⟨J₂,max du dm,hJ,hd32.trans (le_max_left _ _),hdJ.trans (le_max_left _ _),?_⟩
  intro d hd
  let b := primaryExceptionalRoughFactors t M S d K cells sites J₀ J₂ A ρ τ ζ
  have hU' : b.unrefined ≤ δ := hU d ((le_max_left _ _).trans hd)
  have hMask' :
      (maskFactor*primaryGlobalMassSumBound A d+w*F^2*(sites:ℝ))*Real.sqrt (Real.sqrt ζ) ≤ δ := by
    apply le_trans _ (hMask ζ hζ hζsmall)
    unfold mask
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply add_le_add_left
    exact mul_le_mul_of_nonneg_left (hM d ((le_max_right _ _).trans hd)).2
      (by dsimp only [maskFactor]; positivity)
  have hWidth' : width ρ ≤ δ := hWidth ρ hρ.le hρsmall
  have hOpp' : opp τ ≤ δ := hOpp τ hτ.le hτsmall
  have hTail' : tail J₀ ≤ δ := (hTail J₀ le_rfl).le
  change b.total ≤ ε
  calc
    _ = b.unrefined+
        ((maskFactor*primaryGlobalMassSumBound A d+w*F^2*(sites:ℝ))*Real.sqrt (Real.sqrt ζ))+
        radial*Real.sqrt (nonprincipalRelativeTail K τ (1+retainedShiftExponent t M))+
        opp τ+width ρ+tail J₀ := by
      dsimp only [b,PrimaryExceptionalRoughFactors.total,primaryExceptionalRoughFactors,
        F,base,C,w,radial,maskFactor,opp,width,tail]
      ring
    _ ≤ ε := by dsimp only [δ] at *; linarith only [hU',hMask',hRad,hOpp',hWidth',hTail',hε]

theorem exists_primaryExceptionalRoughMasks
    (t : ℝ) (M : ℕ) (S : ℝ) (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : ℕ, ∃ ρ₀ τ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1/200 ∧ 0 < τ₀ ∧ τ₀ ≤ 1 ∧
      ∀ ρ τ : ℝ, 0 < ρ → ρ < ρ₀ → 0 < τ → τ < τ₀ →
        ∃ K₀ : ℕ, ∀ K ≥ K₀, 0 < K → ∀ R : ℝ, 0 < R →
          nonprincipalRelativeTail K τ (1+retainedShiftExponent t M) ≤ 1 ∧
          ∃ (P : SourceAngularNet K (τ/2)) (m : ↥P.sites × SourceRadialBand → SourceCellMask K) (ζ : ℝ),
            0 < ζ ∧ (∀ q, tsupport (m q).mask ⊆ P.conical ((1-τ)*R) ((1+τ)*R) q) ∧
            SourceCellMask.DisjointFamily (SourceCellMask.familyList m) ∧
            sourceRetainedGaussian K (SourceCellMask.exceptionalSet (SourceCellMask.familyList m)) ≤
              ENNReal.ofReal ζ ∧
            ∃ J₂ d₀ : ℕ, J₀ < J₂ ∧ 32 ≤ d₀ ∧ 8*J₂ ≤ d₀ ∧ ∀ d ≥ d₀,
              (primaryExceptionalRoughFactors t M S d K (SourceCellMask.familyList m).length
                (Fintype.card ↥P.sites) J₀ J₂ A ρ τ ζ).total ≤ ε := by
  obtain ⟨J₀,ρ₀,τ₀,hρ₀,hτ₀,hchoose⟩ := primaryExceptionalRoughFactors_small t M S A hε
  refine ⟨J₀,min ρ₀ (1/200),min τ₀ 1,lt_min hρ₀ (by norm_num),min_le_right _ _,
    lt_min hτ₀ (by norm_num),min_le_right _ _,?_⟩
  intro ρ τ hρ hρsmall hτ hτsmall
  have hτ' : τ<1 := hτsmall.trans_le (min_le_right _ _)
  obtain ⟨K₀,hK₀⟩ := hchoose ρ τ hρ (hρsmall.trans_le (min_le_left _ _))
    hτ (hτsmall.trans_le (min_le_left _ _))
  refine ⟨K₀,?_⟩
  intro K hK₀' hK R hR
  obtain ⟨P⟩ := sourceAngularNet_nonempty K (half_pos hτ)
  let cells := Fintype.card (↥P.sites × SourceRadialBand)
  obtain ⟨ζ₀,hζ₀,hζchoose⟩ := (hK₀ K hK₀').2 cells (Fintype.card ↥P.sites)
  let ζ := ζ₀/2
  have hζ : 0 < ζ := half_pos hζ₀
  have hl : 0 < (1-τ)*R := mul_pos (sub_pos.mpr hτ') hR
  have hlh : (1-τ)*R < (1+τ)*R := by nlinarith only [mul_pos hτ hR]
  let C := P.conical ((1-τ)*R) ((1+τ)*R)
  have hcover : sourceRetainedGaussian K (⋃ i,C i)ᶜ=0 :=
    (sourceRetainedGaussian_ac K) (P.volume_compl_conical hK hl hlh)
  obtain ⟨m,hm,hcore⟩ := SourceCellMask.exists_masks_on_open_cells C _ (P.isOpen_conical _ _) hcover hζ
  have hs := SourceCellMask.familyList_disjoint m C (P.conical_pairwise hlh) hm
  have hsmall := (measure_mono (SourceCellMask.exceptionalSet_subset_compl_cores m C
    (P.conical_pairwise hlh) hm)).trans_lt hcore
  refine ⟨(hK₀ K hK₀').1,P,m,ζ,hζ,hm,hs,hsmall.le,?_⟩
  simpa only [SourceCellMask.familyList,List.length_ofFn,cells] using hζchoose ζ hζ.le (by dsimp [ζ]; linarith)

end HighDimPolya

end
end
