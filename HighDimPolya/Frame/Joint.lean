/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Frame.Grafted
public import HighDimPolya.Pairing.Tail
import Mathlib.Tactic

/-! # A common frame for all estimates -/

/-! ## One frame for the heat gradient and Gaussian projection

The normalized gradient cost is bounded using the smooth heat
cutoff, not a separately supplied vector field or gradient estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

lemma smoothHeatGradient_normalized_norm_le {d : ℕ} (hd : 0<d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω)
    (hf : volume Ω<⊤) :
    (∫ x,‖smoothHeatGradient Ω x‖)/
      (realVolume Ω*heatDeficit Ω ((d:ℝ)/2))≤heatGradientL1Constant := by
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hH : 0<realVolume Ω*heatDeficit Ω ((d:ℝ)/2) :=
    mul_pos (realVolume_pos hp hf) (heatDeficit_bounds hd hs hp hf (half_pos hdR)).1
  apply (div_le_iff₀ hH).mpr
  exact (smoothHeatGradient_L1_le hd hs hp hf).trans_eq (by ring)

/-- Both nonnegative costs on one finite coordinate frame, with a
constant depending only on the fixed rate, projection rank and weights. -/
theorem exists_cyclic_smoothHeat_joint_cost {d k : ℕ} [NeZero d]
    {rate : ℝ} (hrate : 0<rate) (e : Fin k → Fin d) (he : Function.Injective e)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω)
    (hf : volume Ω<⊤) {β : Fin d → ℝ} (hβ : ∀ i,0≤β i) :
    let loss := heatDeficit Ω ((d:ℝ)/2)
    let H := realVolume Ω*loss
    let R := gaussianRateLossConstant rate*(k:ℝ)+(∑ i,β i)*heatGradientL1Constant
    ∃ s : Fin d,
      (∫ v,coordinateGaussianProjection rate (cyclicCoordinateFrame e s) v
        ∂fourierIntensityMeasure Ω)≤R*loss/(d:ℝ) ∧
      cyclicDirectionalCost volume (smoothHeatGradient Ω) β s≤R*H/Real.sqrt (d:ℝ) := by
  dsimp only
  obtain ⟨s,hprojection,hdirection⟩ := exists_cyclic_joint_gaussianRate_directional_cost
    hrate e he hs hp hf (smoothHeatGradient_integrable hs hf) hβ
  have hd : 0<d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hloss := (heatDeficit_bounds hd hs hp hf (half_pos hdR)).1.le
  have hH := mul_nonneg (realVolume_pos hp hf).le hloss
  have hβsum : 0≤∑ i,β i := Finset.sum_nonneg (fun i _ => hβ i)
  have hR : gaussianRateLossConstant rate*(k:ℝ)+(∑ i,β i)*
      (∫ x,‖smoothHeatGradient Ω x‖)/(realVolume Ω*heatDeficit Ω ((d:ℝ)/2))≤
      gaussianRateLossConstant rate*(k:ℝ)+(∑ i,β i)*heatGradientL1Constant := by
    have hh := mul_le_mul_of_nonneg_left (smoothHeatGradient_normalized_norm_le hd hs hp hf)
      hβsum
    rw [← mul_div_assoc] at hh
    exact add_le_add (le_refl _) hh
  refine ⟨s,?_,?_⟩
  · exact hprojection.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hR hloss) hdR.le)
  · exact hdirection.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hR hH) (Real.sqrt_nonneg _))

end HighDimPolya

end
end

/-! ## Cyclic Heat Frame Transport -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6100000

def cyclicIndexEquiv {d : ℕ} [NeZero d] (s : Fin d) : Fin d ≃ Fin d :=
  Equiv.ofBijective (fun i => s+i) (Finite.injective_iff_bijective.mp
    (cyclicCoordinateFrame_injective (e := id) Function.injective_id s))

def cyclicAmbientEquiv {d : ℕ} [NeZero d] (s : Fin d) : Ambient d ≃ₗᵢ[ℝ] Ambient d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (cyclicIndexEquiv s)

theorem cyclicAmbientEquiv_apply_add {d : ℕ} [NeZero d] (s k : Fin d) (x : Ambient d) :
    cyclicAmbientEquiv s x (s+k)=x k := by
  change x ((cyclicIndexEquiv s).symm ((cyclicIndexEquiv s) k))=x k
  rw [Equiv.symm_apply_apply]

theorem cyclicAmbientEquiv_coordinate {d : ℕ} [NeZero d] (s k : Fin d) :
    cyclicAmbientEquiv s (coordinate k)=coordinate (s+k) := by
  apply PiLp.ext
  intro j
  obtain ⟨l,rfl⟩ := (cyclicIndexEquiv s).surjective j
  change cyclicAmbientEquiv s (coordinate k) (s+l) = coordinate (s+k) (s+l)
  rw [cyclicAmbientEquiv_apply_add]
  simp only [coordinate,EuclideanSpace.single,PiLp.single_apply]
  have h : s+l=s+k ↔ l=k :=
    (cyclicCoordinateFrame_injective (e := id) Function.injective_id s).eq_iff
  simp only [h]

theorem ambientIsometry_volume_preimage {d : ℕ} (P : Ambient d ≃ₗᵢ[ℝ] Ambient d)
    {Ω : Set (Ambient d)} (hΩ : MeasurableSet Ω) : volume (P ⁻¹' Ω)=volume Ω :=
  P.measurePreserving.measure_preimage hΩ.nullMeasurableSet

theorem ambientIsometry_positionHeatAverage_preimage {d : ℕ} (P : Ambient d ≃ₗᵢ[ℝ] Ambient d)
    (Ω : Set (Ambient d)) (t : ℝ) (x : Ambient d) :
    positionHeatAverage (P ⁻¹' Ω) t x=positionHeatAverage Ω t (P x) := by
  unfold positionHeatAverage
  calc
    _ = ∫ y in P ⁻¹' Ω,freeHeatKernel d t (P x-P y) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        dsimp only
        rw [← map_sub]
        simp only [freeHeatKernel,P.norm_map]
    _ = _ := P.measurePreserving.setIntegral_preimage_emb
      P.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun y : Ambient d => freeHeatKernel d t (P x-y)) Ω

theorem ambientIsometry_heatDeficit_preimage {d : ℕ} (P : Ambient d ≃ₗᵢ[ℝ] Ambient d)
    {Ω : Set (Ambient d)} (hΩ : MeasurableSet Ω) (E : ℝ) :
    heatDeficit (P ⁻¹' Ω) E=heatDeficit Ω E := by
  have hcontent (t : ℝ) : freeHeatContent (P ⁻¹' Ω) t=freeHeatContent Ω t := by
    change (∫ x in P ⁻¹' Ω,positionHeatAverage (P ⁻¹' Ω) t x)=∫ x in Ω,positionHeatAverage Ω t x
    simp_rw [ambientIsometry_positionHeatAverage_preimage P Ω t]
    exact P.measurePreserving.setIntegral_preimage_emb P.toHomeomorph.toMeasurableEquiv.measurableEmbedding _ _
  simp only [heatDeficit,hcontent,realVolume,domainVolume,ambientIsometry_volume_preimage P hΩ]

theorem cyclicAmbient_smoothHeatGradient_preimage {d : ℕ} [NeZero d] (s : Fin d)
    {Ω : Set (Ambient d)} (_hΩ : MeasurableSet Ω) (hf : volume Ω<⊤) (x : Ambient d) (k : Fin d) :
    smoothHeatGradient (cyclicAmbientEquiv s ⁻¹' Ω) x k =
      smoothHeatGradient Ω (cyclicAmbientEquiv s x) (s+k) := by
  let P := cyclicAmbientEquiv s
  have he : smoothHeatPosition (P ⁻¹' Ω)=smoothHeatPosition Ω ∘ P := by
    funext y
    simp only [smoothHeatPosition,Function.comp_apply,ambientIsometry_positionHeatAverage_preimage]
  have hd := smoothHeatPosition_hasFDerivAt hf (P x)
  rw [← smoothHeatPosition_fderiv hf (P x)] at hd
  have hh := hd.comp x P.toLinearIsometry.toContinuousLinearMap.hasFDerivAt
  have he' : fderiv ℝ (smoothHeatPosition (P ⁻¹' Ω)) x (coordinate k) =
      fderiv ℝ (smoothHeatPosition Ω) (P x) (P (coordinate k)) := by
    rw [he]
    exact congrArg (fun f : Ambient d →L[ℝ] ℝ => f (coordinate k)) hh.fderiv
  rw [smoothHeatPosition_coordinate_derivative,show P (coordinate k)=coordinate (s+k) from
    cyclicAmbientEquiv_coordinate s k,smoothHeatPosition_coordinate_derivative] at he'
  exact he'

theorem cyclicAmbient_smoothGradientCost_preimage {d : ℕ} [NeZero d] (s : Fin d)
    {Ω : Set (Ambient d)} (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤) (β : Fin d → ℝ) :
    primaryCoordinateGradientCost (cyclicAmbientEquiv s ⁻¹' Ω) β =
      cyclicDirectionalCost volume (smoothHeatGradient Ω) β s := by
  let P := cyclicAmbientEquiv s
  unfold primaryCoordinateGradientCost cyclicDirectionalCost
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simp_rw [cyclicAmbient_smoothHeatGradient_preimage s hΩ hf]
  exact P.measurePreserving.integral_comp P.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y : Ambient d => |smoothHeatGradient Ω y (s+k)|)

theorem ambientIsometry_domainFourierIndicator_preimage {d : ℕ} (P : Ambient d ≃ₗᵢ[ℝ] Ambient d)
    (Ω : Set (Ambient d)) (v : Ambient d) :
    domainFourierIndicator (P ⁻¹' Ω) v=domainFourierIndicator Ω (P v) := by
  unfold domainFourierIndicator
  calc
    _ = ∫ y in P ⁻¹' Ω,conj (planeWave (P v) (P y)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        simp only [planeWave,P.inner_map_map]
    _ = _ := P.measurePreserving.setIntegral_preimage_emb
      P.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun y : Ambient d => conj (planeWave (P v) y)) Ω

theorem cyclicAmbient_projectionCost_preimage {d k : ℕ} [NeZero d] (s : Fin d)
    {Ω : Set (Ambient d)} (hΩ : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (rate : ℝ) (e : Fin k → Fin d) :
    (∫ v,coordinateGaussianProjection rate e v ∂fourierIntensityMeasure (cyclicAmbientEquiv s ⁻¹' Ω)) =
      ∫ v,coordinateGaussianProjection rate (cyclicCoordinateFrame e s) v ∂fourierIntensityMeasure Ω := by
  let P := cyclicAmbientEquiv s
  have hv := ambientIsometry_volume_preimage P hΩ
  have hm : MeasurableSet (P ⁻¹' Ω) := hΩ.preimage P.continuous.measurable
  have hp' : 0<volume (P ⁻¹' Ω) := hv ▸ hp
  have hf' : volume (P ⁻¹' Ω)<⊤ := hv ▸ hf
  rw [integral_fourierIntensityMeasure hm hp' hf',integral_fourierIntensityMeasure hΩ hp hf,
    show realVolume (P ⁻¹' Ω)=realVolume Ω from congrArg ENNReal.toReal hv]
  congr 1
  let g := fun x : Ambient d => ‖domainFourierIndicator Ω x‖^2*
    coordinateGaussianProjection rate (cyclicCoordinateFrame e s) x
  have hMP : MeasurePreserving P (angularFrequencyMeasure d) (angularFrequencyMeasure d) :=
    P.measurePreserving.smul_measure _
  calc
    _ = ∫ v,g (P v) ∂angularFrequencyMeasure d := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v => by
        dsimp only
        rw [ambientIsometry_domainFourierIndicator_preimage]
        simp only [g,coordinateGaussianProjection,cyclicCoordinateFrame,P,cyclicAmbientEquiv_apply_add,
          LinearIsometryEquiv.norm_map]
    _ = _ := hMP.integral_comp P.toHomeomorph.toMeasurableEquiv.measurableEmbedding g

end HighDimPolya

end
end

/-! ## Primary Grafted Joint Frame -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8600000

section
variable {n K k : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e) (a : Fin ((n+K)+1) → ℝ)
  (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hlen : coords.length=(n+K)+1)
  (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (ss : List (SourceCellMask K))

local notation "d" => ((n+K)+1)
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e ss
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss
local notation "row" => primaryCellOutputEquiv coords count J₂ ρ hρ e ss
local notation "label" => primaryGlobalLeafCode coords count ρ hρ 0

include hn hnd hlen hρ' in
theorem primaryGrafted_smoothCost_projection_frame (A : ℕ) (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2)
    (rate : ℝ) (hrate : 0<rate) (proj : Fin k → Fin d) (hproj : Function.Injective proj)
    (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    let loss := heatDeficit Ω (((d:ℕ):ℝ)/2)
    let C := gaussianRateLossConstant rate*(k:ℝ)+graftedSmoothSumBound t M S ρ hρ ss c hc A d*heatGradientL1Constant
    let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
    ∃ s : Fin d, ∃ hf' : volume (cyclicAmbientEquiv s ⁻¹' Ω)<⊤,
      let Ω' := cyclicAmbientEquiv s ⁻¹' Ω
      let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
        (U).fromOne.program (smoothHeatPositionData Ω' hf') (row i) (row j)
      volume Ω'=volume Ω ∧ heatDeficit Ω' (((d:ℕ):ℝ)/2)=loss ∧
      (∫ v,coordinateGaussianProjection rate proj v ∂fourierIntensityMeasure Ω')≤C*loss/((d:ℕ):ℝ) ∧
      (∀ i j,IsTraceClass (D i j)) ∧
      (∑ i : I,∑ j : I,(L i+L j)^A*(extendedTraceNorm (D i j)).toReal)≤
        radialWeylDensity d*(C*(realVolume Ω*loss)/Real.sqrt ((d:ℕ):ℝ)) := by
  dsimp only
  obtain ⟨β,hβ,hβsum,htrace⟩ := primaryGrafted_allSmooth_coefficients hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hlen count J₂ ρ hρ hρ' ss A c hc hc'
  let loss := heatDeficit Ω (((d:ℕ):ℝ)/2)
  let C := gaussianRateLossConstant rate*(k:ℝ)+graftedSmoothSumBound t M S ρ hρ ss c hc A d*heatGradientL1Constant
  let C₀ := gaussianRateLossConstant rate*(k:ℝ)+(∑ k,β k)*heatGradientL1Constant
  have hgrad : 0≤heatGradientL1Constant := mul_nonneg (by norm_num) heatGradientPointwiseConstant_nonneg
  have hC : C₀≤C := add_le_add_right (mul_le_mul_of_nonneg_right hβsum hgrad) _
  have hdpos : 0<d := by omega
  have hloss : 0≤loss := (heatDeficit_bounds hdpos hΩ hp hf (by positivity : 0<((d:ℕ):ℝ)/2)).1.le
  have hH : 0≤realVolume Ω*loss := mul_nonneg ENNReal.toReal_nonneg hloss
  let : NeZero d := ⟨by omega⟩
  obtain ⟨s,hProjection,hGradient⟩ := exists_cyclic_smoothHeat_joint_cost hrate proj hproj hΩ hp hf hβ
  let Ω' := cyclicAmbientEquiv s ⁻¹' Ω
  have hvol : volume Ω'=volume Ω := ambientIsometry_volume_preimage (cyclicAmbientEquiv s) hΩ
  have hf' : volume Ω'<⊤ := hvol ▸ hf
  have hΩ' : MeasurableSet Ω' := hΩ.preimage (cyclicAmbientEquiv s).continuous.measurable
  have hLoss : heatDeficit Ω' (((d:ℕ):ℝ)/2)=loss :=
    ambientIsometry_heatDeficit_preimage (cyclicAmbientEquiv s) hΩ _
  have hActual := htrace Ω' hΩ' hf'
  refine ⟨s,hf',hvol,hLoss,?_,hActual.1,?_⟩
  · rw [cyclicAmbient_projectionCost_preimage s hΩ hp hf]
    exact hProjection.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hloss) (by positivity))
  · apply hActual.2.trans
    rw [cyclicAmbient_smoothGradientCost_preimage s hΩ hf]
    apply mul_le_mul_of_nonneg_left _ (radialWeylDensity_pos hdpos).le
    exact hGradient.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hH) (Real.sqrt_nonneg _))

end
end HighDimPolya

end
end

/-! ## Primary Grafted Joint Energy -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9700000

private theorem cutoff_sum_le (length J value : ℕ) :
    (∑ i ∈ Finset.range length,if i ≤ J then value else 0) ≤ value*(J+1) := by
  rw [← Finset.sum_filter]
  have hsub : (Finset.range length).filter (fun i => i ≤ J) ⊆ Finset.range (J+1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
  calc
    _ ≤ ∑ _ ∈ Finset.range (J+1),value :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = _ := by simp [Nat.mul_comm]

theorem primarySelectedLeaf_card_le {d : ℕ} (coords : List (Fin d)) (count J : ℕ)
    (ρ : ℝ) (hρ : 0 < ρ) :
    Fintype.card (PrimarySelectedLeaf coords count J ρ hρ) ≤ 4*(J+1)^2 := by
  let f := fun p : Option PrimaryGlobalLabel => if primaryCellRefinementSelected J p then (1:ℕ) else 0
  let T := primaryGlobalFlatTree coords count ρ hρ
  let selected := fun i : T.Leaf =>
    primaryCellRefinementSelected J (primaryGlobalLeafCode coords count ρ hρ 0 i)
  have hcard : (∑ i : T.Leaf,if selected i then (1:ℕ) else 0) =
      (Finset.univ.filter selected).card := by
    simpa only [Nat.cast_id] using
      (Finset.sum_boole (R := ℕ) selected (Finset.univ : Finset T.Leaf))
  change Fintype.card {i // selected i} ≤ _
  rw [Fintype.card_subtype,← hcard]
  change (∑ i,f (primaryGlobalLeafCode coords count ρ hρ 0 i)) ≤ _
  rw [primaryGlobalLeafCode_sum]
  have hf : f none = 0 := by simp [f,primaryCellRefinementSelected]
  rw [hf,zero_add]
  have hrow (j : ℕ) :
      primaryGlobalLabelSum (fun p => f (some p)) (0+j) count ≤ if j ≤ J then 4*(J+1) else 0 := by
    have heq : primaryGlobalLabelSum (fun p => f (some p)) (0+j) count =
        ∑ l ∈ Finset.range (count+1),if j ≤ J ∧ l ≤ J then 4 else 0 := by
      unfold primaryGlobalLabelSum
      apply Finset.sum_congr rfl
      intro l _
      by_cases hj : j ≤ J <;> by_cases hl : l ≤ J <;>
        simp [f,primaryCellRefinementSelected,hj,hl]
    rw [heq]
    by_cases hj : j ≤ J
    · simpa only [hj,true_and,ite_true] using cutoff_sum_le (count+1) J 4
    · simp [hj]
  refine (Finset.sum_le_sum fun j _ => hrow j).trans ?_
  simpa only [pow_two,Nat.mul_assoc] using cutoff_sum_le coords.length J (4*(J+1))

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 32*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e) (a : Fin ((n+K)+1) → ℝ)
  (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hlen : coords.length=(n+K)+1)
  (count J : ℕ) (hJ : J+1 ≤ coords.length) (hdisj : ∀ i ∈ coords.take (J+1),∀ k,e k ≠ i)
  (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) {ν : Type*} [Fintype ν]
  (m : ν × SourceRadialBand → SourceCellMask K)

local notation "d" => ((n+K)+1)
local notation "ss" => SourceCellMask.familyList m
local notation "I" => PrimaryGraftedLeaf coords count J ρ hρ e (ss)
local notation "I₀" => PrimarySelectedLeaf coords count J ρ hρ
local notation "Ang" => I₀ × (ν × SourceRadialBand)
local notation "emb" => primaryGraftedAngularEmbedding coords count J ρ hρ e m
local notation "proj" => primaryPrefixProjection coords hJ e
local notation "U" => primaryCellRefinedTree coords count J ρ hρ e (ss)
local notation "row" => primaryCellOutputEquiv coords count J ρ hρ e (ss)
local notation "label" => primaryGlobalLeafCode coords count ρ hρ 0

include hn hnd hlen hJ hdisj hρ' in
theorem primaryGrafted_goodEnergy_smooth_jointFrame
    (A : ℕ) (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2)
    (opposite : ν → ν) (first : I₀ → Prop)
    (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {κ : Type*} (basis : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let hs : 16*shiftMajorantLiftExponent t M≤(K:ℝ) :=
      le_trans (by linarith only [shiftMajorantLiftExponent_nonneg t M]) hscale
    let loss := heatDeficit Ω (((d:ℕ):ℝ)/2)
    let C := gaussianRateLossConstant (1/16)*((J+1+K:ℕ):ℝ)+
      graftedSmoothSumBound t M S ρ hρ (ss) c hc A d*heatGradientL1Constant
    let B := primaryGraftedRowDistanceConstant J ρ (ss)*sourceShiftMidpointConstant t M S
    let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
    let cap : ℕ := 4*(J+1)^2*Fintype.card (ν × SourceRadialBand)
    ∃ shift : Fin d, ∃ hΩ' : MeasurableSet (cyclicAmbientEquiv shift ⁻¹' Ω),
      ∃ hf' : volume (cyclicAmbientEquiv shift ⁻¹' Ω)<⊤,
      let Ω' := cyclicAmbientEquiv shift ⁻¹' Ω
      let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hs hd e he a ha S hS hsum
        (U).fromOne.program (domainPositionData hΩ' hf') (row i) (row j)
      let smooth := fun i j : I => sourceActualPartitionBlock hK t R M hR hs hd e he a ha S hS hsum
        (U).fromOne.program (smoothHeatPositionData Ω' hf') (row i) (row j)
      volume Ω'=volume Ω ∧ heatDeficit Ω' (((d:ℕ):ℝ)/2)=loss ∧
      (∫ v,coordinateGaussianProjection (1/16) e v ∂fourierIntensityMeasure Ω')≤C*loss/((d:ℕ):ℝ) ∧
      (∀ i j,IsTraceClass (smooth i j)) ∧
      (∑ i : I,∑ j : I,(L i+L j)^A*(extendedTraceNorm (smooth i j)).toReal)≤
        radialWeylDensity d*(C*(realVolume Ω*loss)/Real.sqrt ((d:ℕ):ℝ)) ∧
      (∑ i : Ang,∑ j : Ang,if primaryAngularGoodPair opposite first i j
        then hilbertSchmidtEnergy (D (emb i) (emb j)) basis else 0) ≤
        (cap : ℝ≥0∞)^2 * ENNReal.ofReal
          (radialWeylDensity d*realVolume Ω*(B*(C*loss/((d:ℕ):ℝ)))) := by
  dsimp only
  have hs : 16*shiftMajorantLiftExponent t M≤(K:ℝ) :=
    le_trans (by linarith only [shiftMajorantLiftExponent_nonneg t M]) hscale
  have hinj := primaryPrefixProjection_injective coords hnd hJ e he hdisj
  obtain ⟨shift,hf',hvol,hLoss,hProjection,htrace,hSmooth⟩ :=
    primaryGrafted_smoothCost_projection_frame hn hK t R M hR hs hd e he a ha S hS hsum
      coords hnd hlen count J ρ hρ hρ' (ss) A c hc hc' (1/16) (by norm_num) (proj) hinj Ω hΩ hp hf
  let Ω' := cyclicAmbientEquiv shift ⁻¹' Ω
  have hΩ' : MeasurableSet Ω' := hΩ.preimage (cyclicAmbientEquiv shift).continuous.measurable
  have hp' : 0 < volume Ω' := hvol.symm ▸ hp
  have hProjInt := coordinateGaussianProjection_integrable (by norm_num : (0:ℝ)<1/16) (proj) hinj hΩ' hp' hf'
  have hretain := coordinateGaussianProjection_integrable (by norm_num : (0:ℝ)<1/16) e he hΩ' hp' hf'
  have hsmall := coordinateGaussianProjection_integrable (by norm_num : (0:ℝ)<3/32) (proj) hinj hΩ' hp' hf'
  have hEnergyProj := (integral_mono hsmall hProjInt (by
    intro v
    unfold coordinateGaussianProjection
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)))).trans hProjection
  refine ⟨shift,hΩ',hf',hvol,hLoss,?_,htrace,hSmooth,?_⟩
  · refine (integral_mono hretain hProjInt ?_).trans hProjection
    intro v
    unfold coordinateGaussianProjection primaryPrefixProjection
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left,Fin.addCases_right]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg _)
  let loss := heatDeficit Ω (((d:ℕ):ℝ)/2)
  let C := gaussianRateLossConstant (1/16)*((J+1+K:ℕ):ℝ)+
    graftedSmoothSumBound t M S ρ hρ (ss) c hc A d*heatGradientL1Constant
  let B := primaryGraftedRowDistanceConstant J ρ (ss)*sourceShiftMidpointConstant t M S
  let B₀ := radialWeylDensity d*realVolume Ω*(B*(C*loss/((d:ℕ):ℝ)))
  let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hs hd e he a ha S hS hsum
    (U).fromOne.program (domainPositionData hΩ' hf') (row i) (row j)
  let cap : ℕ := 4*(J+1)^2*Fintype.card (ν × SourceRadialBand)
  have hcount : Fintype.card Ang ≤ cap := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (primarySelectedLeaf_card_le coords count J ρ hρ)
  have hE (i j : Ang) : hilbertSchmidtEnergy (D (emb i) (emb j)) basis ≤ ENNReal.ofReal B₀ := by
    have hrow := primaryGrafted_selected_rowDistanceSq_le coords e count J hJ ρ hρ (ss) (emb j)
      (primarySelectedLabel coords count J ρ hρ j.1)
      (primarySelectedLabel_spec coords count J ρ hρ j.1)
      (primarySelectedLabel_bounds coords count J ρ hρ j.1)
    have hb := primaryGraftedRowDistanceConstant_nonneg J ρ (ss)
    have hvol' : realVolume Ω' = realVolume Ω := congrArg ENNReal.toReal hvol
    have hestimate := sourceActualPartitionBlock_domain_energy_projection_le hK t R M hR hscale hd
      e he a ha S hS hsum hΩ' hp' hf' (U).fromOne.program (row (emb i)) (row (emb j))
      (proj) hinj _ hb hrow basis
    refine hestimate.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hvol']
    have hcoef : 0 ≤ primaryGraftedRowDistanceConstant J ρ (ss) *
        (radialWeylDensity d * sourceShiftMidpointConstant t M S * realVolume Ω) := by
      exact mul_nonneg hb (mul_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le
        (sourceShiftMidpointConstant_nonneg t M S)) ENNReal.toReal_nonneg)
    have h := mul_le_mul_of_nonneg_left hEnergyProj hcoef
    dsimp only [B₀,B,C,loss]
    convert h using 1 <;> ring
  change (∑ i : Ang,∑ j : Ang,if primaryAngularGoodPair opposite first i j
    then hilbertSchmidtEnergy (D (emb i) (emb j)) basis else 0) ≤
      (cap : ℝ≥0∞)^2*ENNReal.ofReal B₀
  calc
    _ ≤ ∑ _ : Ang,∑ _ : Ang,ENNReal.ofReal B₀ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split
      · exact hE i j
      · exact bot_le
    _ = (Fintype.card Ang : ℝ≥0∞)^2*ENNReal.ofReal B₀ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_two,mul_assoc]
    _ ≤ _ := by
      have hh : (Fintype.card Ang : ℝ≥0∞) ≤ (cap : ℝ≥0∞) := by exact_mod_cast hcount
      exact mul_le_mul' (pow_le_pow_left hh 2) le_rfl

end
end HighDimPolya

end
end

/-! ## Primary Good All Labels Count Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 220000

universe u

local instance {label : Type*} [Fintype label] {family : label → Type*}
    [∀ idx, NormedAddCommGroup (family idx)]
    [∀ idx, InnerProductSpace ℂ (family idx)] [∀ idx, FiniteDimensional ℂ (family idx)] :
    FiniteDimensional ℂ (PiLp 2 family) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).injective

theorem primaryGraftedGoodActive_card_le {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0 < ρ) (retained : Fin K → Fin d) {ν : Type*} [Fintype ν]
    (masks : ν × SourceRadialBand → SourceCellMask K) (opposite : ν → ν)
    (first : PrimarySelectedLeaf coords count J₂ ρ hρ → Prop) {label : Type*} [Fintype label]
    (leaf : label → PrimaryGraftedLeaf coords count J₂ ρ hρ retained (SourceCellMask.familyList masks))
    (hleaf : Function.Injective leaf) :
    Fintype.card (PairedActiveGraphLabel (fun row col =>
      primaryGraftedGoodPair coords count J₂ ρ hρ retained masks opposite first (leaf row) (leaf col))) ≤
      4*(J₂+1)^2 * Fintype.card (ν × SourceRadialBand) := by
  let good := fun row col => primaryGraftedGoodPair coords count J₂ ρ hρ retained masks opposite first (leaf row) (leaf col)
  let embed := primaryGraftedAngularEmbedding coords count J₂ ρ hρ retained masks
  have hrep (row : PairedActiveGraphLabel good) :
      ∃ pair : PrimarySelectedLeaf coords count J₂ ρ hρ × (ν × SourceRadialBand),embed pair=leaf row.val := by
    obtain ⟨col,hpair⟩ := row.property
    obtain ⟨firstPair,_,hfirst,_,_⟩ := hpair
    exact ⟨firstPair,hfirst⟩
  let pick := fun row : PairedActiveGraphLabel good => Classical.choose (hrep row)
  have hinj : Function.Injective pick := by
    intro row col he
    apply Subtype.ext
    apply hleaf
    exact (Classical.choose_spec (hrep row)).symm.trans
      ((congrArg embed he).trans (Classical.choose_spec (hrep col)))
  have hcard := Fintype.card_le_of_injective pick hinj
  rw [Fintype.card_prod] at hcard
  exact hcard.trans (Nat.mul_le_mul_right _ (primarySelectedLeaf_card_le coords count J₂ ρ hρ))

theorem exists_primaryGoodFamily_manuscript_actual_count_average_all_labels {K : ℕ} {ρ τ R S : ℝ}
    (J : ℕ) (t : ℝ) (hK : 0<K) (hρ : 0<ρ) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R)
    (hS : (1:ℝ)/1000≤S) (hTau : ((J:ℝ)+2+S)*(2*τ)≤ρ/8)
    (net : SourceAngularNet K (τ/2)) (masks : ↥net.sites × SourceRadialBand → SourceCellMask K)
    (hm : ∀ cell,tsupport (masks cell).mask ⊆ net.conical ((1-τ)*R) ((1+τ)*R) cell) :
    ∃ az > 0, az≤1/(K:ℝ) ∧ ∃ C ≥ 0,
      ∀ {d : ℕ} (coords : List (Fin d)) (_ : coords.Nodup) (_ : J+1≤coords.length)
        (count J₂ : ℕ) (_ : J<count) (retained : Fin K → Fin d) (_ : Function.Injective retained)
        (_ : ∀ coord∈coords.take (J+1),∀ idx,retained idx≠coord)
        {label : Type u} [Fintype label] [LinearOrder label]
        (leaf : label → PrimaryGraftedLeaf coords count J₂ ρ hρ retained (SourceCellMask.familyList masks)),
        let good := fun row col => primaryGraftedGoodPair coords count J₂ ρ hρ retained masks net.opposite
          (fun point => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ point)) (leaf row) (leaf col)
        let support := fun idx => primaryGraftedOutputSupport coords count J₂ ρ hρ retained
          (SourceCellMask.familyList masks) (leaf idx)
        ∀ (E : ℝ) {threshold : ℝ}, 0<threshold → ∀ γ : ℝ, |γ| * (1+4/threshold)≤1/2 →
          ∀ {M : ℕ}, 2≤M →
          ∀ {spaces : label → Type u}
            [∀ idx,NormedAddCommGroup (spaces idx)] [∀ idx,InnerProductSpace ℂ (spaces idx)]
            [∀ idx,CompleteSpace (spaces idx)] [∀ idx,FiniteDimensional ℂ (spaces idx)],
            ∀ (sectionMap : ∀ idx,spaces idx →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict (support idx)))
              (reference : ∀ idx,spaces idx →L[ℂ] spaces idx) (href : ∀ idx,IsSelfAdjoint (reference idx))
              (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hop : IsSelfAdjoint operator)
              (_ : ∀ row col,¬good row col → pairedFiniteBlockEntry operator row col=0)
              (inclusive : Bool) {level ε cutoff : ℝ}, 0<level → 0<ε → 0<cutoff →
              let width := primaryPairedManuscriptWidths coords retained az
              let law := pairedCoordinateIndependentLaw width
              let weight := fun point idx => physicalShiftSection (sectionMap idx) E t R threshold γ retained M width point
              let global := fun point => pairedFiniteBlockDiagonal (weight point)
              let hglobal := fun point => pairedFiniteBlockDiagonal_isSelfAdjoint (weight point)
                (fun idx => physicalShiftSection_isSelfAdjoint (sectionMap idx) E t R threshold γ retained M width point)
              let base := pairedFiniteBlockDiagonal reference
              let hbase := pairedFiniteBlockDiagonal_isSelfAdjoint reference href
              let loss := fun point => pairedFinitePencilAbsDifference inclusive (base+operator) base
                (hbase.add hop) hbase level (global point) (hglobal point)
              Integrable loss law ∧
                (∫ point,loss point ∂law) ≤
                   ((4*cutoff⁻¹/level + 2*(1+cutoff^2)^2*(Fintype.card (PairedActiveGraphLabel good):ℝ)^2*ε/level^2) *
                       pairedActualEdgeTraceBudget operator good +
                     8*(pairedActualEdgeSquareBudget operator good/ε)/level)*C ∧
                (∀ᵐ point ∂law,∀ idx,(weight point idx).IsPositive ∧ IsUnit (weight point idx)) := by
  obtain ⟨az,haz,hazK,C,hC,havg⟩ :=
    exists_primaryGoodFamily_manuscript_actual_count_average J t hK hρ hτ hτ' hR hS hTau net masks hm
  refine ⟨az,haz,hazK,C,hC,?_⟩
  intro d coords hnodup hlength count J₂ hcount retained hretained hdisjoint label _ _ leaf good support
    E threshold hthreshold γ hγ M hM spaces _ _ _ _ sectionMap reference href operator hop hzero
    inclusive level ε cutoff hl hε hcut width law weight global hglobal base hbase loss
  let first := fun point => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ point)
  have hsymm : (∀ ⦃i j⦄, good i j → good j i) := fun _ _ hp =>
    primaryGraftedGoodPair_symmetric coords count J₂ ρ hρ retained masks net.opposite net.opposite_opposite first hp
  let active := pairedGraphActive good
  let localOp := pairedBlockCompress active operator
  let hlocalOp := pairedBlockCompress_isSelfAdjoint active operator hop
  let localRef := fun idx : PairedActiveGraphLabel good => reference idx.val
  let hrefLocal := fun idx : PairedActiveGraphLabel good => href idx.val
  let localWeight := fun point (idx : PairedActiveGraphLabel good) => weight point idx.val
  let hself := fun point idx => physicalShiftSection_isSelfAdjoint (sectionMap idx) E t R threshold γ retained M width point
  let localGlobal := fun point => pairedFiniteBlockDiagonal (localWeight point)
  let hlocalGlobal := fun point => pairedFiniteBlockDiagonal_isSelfAdjoint (localWeight point)
    (fun idx : PairedActiveGraphLabel good => hself point idx.val)
  let localBase := pairedFiniteBlockDiagonal localRef
  let hlocalBase := pairedFiniteBlockDiagonal_isSelfAdjoint localRef hrefLocal
  let localLoss := fun point => pairedFinitePencilAbsDifference inclusive (localBase+localOp) localBase
    (hlocalBase.add hlocalOp) hlocalBase level (localGlobal point) (hlocalGlobal point)
  have hneighbor := pairedActiveGraphRelation_has_neighbor good hsymm
  have hlocalZero (row col : PairedActiveGraphLabel good) (hbad : ¬pairedActiveGraphRelation good row col) :
      pairedFiniteBlockEntry localOp row col=0 := by
    dsimp only [localOp]
    rw [pairedBlockCompress_entry]
    exact hzero row.val col.val hbad
  have hav := havg coords hnodup hlength count J₂ hcount retained hretained hdisjoint
    (label := PairedActiveGraphLabel good) (fun idx => leaf idx.val) hneighbor E hthreshold γ hγ hM
    (spaces := fun idx => spaces idx.val) (fun idx => sectionMap idx.val) localRef hrefLocal
    localOp hlocalOp hlocalZero inclusive hl hε hcut
  have hreg : ∀ᵐ point ∂law,∀ idx,(weight point idx).IsPositive ∧ IsUnit (weight point idx) := by
    have hwidth (coord : Fin d) := primaryPairedManuscriptWidths_pos coords retained haz coord
    filter_upwards [ae_pairedCoordinateIndependentLaw_allowed width hwidth] with point hp idx
    exact physicalShiftSection_positive_unit_of_allowed (sectionMap idx) E t R hthreshold γ hγ retained hM
      width (fun coord => (hwidth coord).le) point hp
  have hsupport (row col : label) (hp : ¬active row ∨ ¬active col) : pairedFiniteBlockEntry operator row col=0 := by
    apply hzero row col
    intro hh
    rcases hp with hr | hc
    · exact hr ⟨col,hh⟩
    · exact hc ⟨row,hsymm hh⟩
  have heq : loss =ᵐ[law] localLoss := by
    filter_upwards [hreg] with point hp
    exact pairedFinitePencilAbsDifference_supported_add_eq_compress inclusive active reference (weight point)
      href (hself point) (fun idx => (hp idx).2) operator hop hsupport level
  have hi : Integrable localLoss law := hav.1
  refine ⟨hi.congr heq.symm,?_,hreg⟩
  rw [integral_congr_ae heq]
  rw [← pairedActualEdgeTraceBudget_active_compress operator good hsymm,
    ← pairedActualEdgeSquareBudget_active_compress operator good hsymm]
  exact hav.2.1

end HighDimPolya

end
end

/-! ## Primary Good Compact Count Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 220000

def pairedGoodCountCost (activeCount : ℕ) (ε cutoff level traceBudget squareBudget : ℝ) : ℝ :=
  (4*cutoff⁻¹/level + 2*(1+cutoff^2)^2*(activeCount:ℝ)^2*ε/level^2)*traceBudget +
    8*(squareBudget/ε)/level

theorem pairedGoodCountCost_nonneg (activeCount : ℕ) {ε cutoff level traceBudget squareBudget : ℝ}
    (hε : 0<ε) (hc : 0<cutoff) (hl : 0<level) (ht : 0 ≤ traceBudget) (hs : 0 ≤ squareBudget) :
    0≤pairedGoodCountCost activeCount ε cutoff level traceBudget squareBudget := by
  unfold pairedGoodCountCost
  positivity

theorem pairedGoodCountCost_le_of_budget_le (activeCount : ℕ)
    {ε cutoff lower upper traceSmall traceLarge squareSmall squareLarge : ℝ}
    (hε : 0<ε) (hc : 0<cutoff) (hl : 0<lower) (hlu : lower≤upper)
    (ht0 : 0 ≤ traceSmall) (hs0 : 0 ≤ squareSmall) (ht : traceSmall ≤ traceLarge) (hs : squareSmall ≤ squareLarge) :
    pairedGoodCountCost activeCount ε cutoff upper traceSmall squareSmall ≤
      pairedGoodCountCost activeCount ε cutoff lower traceLarge squareLarge := by
  let numerator := 2*(1+cutoff^2)^2*(activeCount:ℝ)^2*ε
  have hn : 0≤numerator := by dsimp only [numerator]; positivity
  have hh : 0<upper := hl.trans_le hlu
  have htcoef : 4*cutoff⁻¹/upper + numerator/upper^2 ≤ 4*cutoff⁻¹/lower + numerator/lower^2 :=
    add_le_add (div_le_div_of_nonneg_left (by positivity) hl hlu)
      (div_le_div_of_nonneg_left hn (pow_pos hl 2) (pow_le_pow_left₀ hl.le hlu 2))
  have htcoef0 : 0≤4*cutoff⁻¹/lower + numerator/lower^2 := by positivity
  have hsLarge : 0 ≤ squareLarge := hs0.trans hs
  have hscoef := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs hε.le) (by norm_num : (0:ℝ)≤8)
  exact add_le_add (mul_le_mul htcoef ht ht0 htcoef0)
    ((div_le_div_of_nonneg_right hscoef hh.le).trans
      (div_le_div_of_nonneg_left (by positivity : 0≤8*(squareLarge/ε)) hl hlu))

private theorem goodCompact_finiteLoss_congr {work : Type*} [NormedAddCommGroup work]
    [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    (inclusive : Bool) {left right left' right' : work →L[ℂ] work}
    (hl : IsSelfAdjoint left) (hr : IsSelfAdjoint right) (hl' : IsSelfAdjoint left') (hr' : IsSelfAdjoint right')
    (hel : left=left') (her : right=right') (level : ℝ) (weight : work →L[ℂ] work) (hw : IsSelfAdjoint weight) :
    pairedFinitePencilAbsDifference inclusive left right hl hr level weight hw =
      pairedFinitePencilAbsDifference inclusive left' right' hl' hr' level weight hw := by
  subst left'
  subst right'
  rfl

private theorem goodCompact_selfAdjoint_add {work : Type*}
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
    (left right : work →L[ℂ] work) (hl : IsSelfAdjoint left) (hr : IsSelfAdjoint right) :
    IsSelfAdjoint (left+right) := hl.add hr

theorem exists_primaryGoodFamily_manuscript_compact_count_average_all_labels {K : ℕ} {ρ τ R S : ℝ}
    (J : ℕ) (t : ℝ) (hK : 0<K) (hρ : 0<ρ) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R)
    (hS : (1:ℝ)/1000≤S) (hTau : ((J:ℝ)+2+S)*(2*τ)≤ρ/8)
    (net : SourceAngularNet K (τ/2)) (masks : ↥net.sites × SourceRadialBand → SourceCellMask K)
    (hm : ∀ cell,tsupport (masks cell).mask ⊆ net.conical ((1-τ)*R) ((1+τ)*R) cell) :
    ∃ (az : ℝ) (haz : 0 < az), az≤1/(K:ℝ) ∧ ∃ C ≥ 0,
      ∀ {d : ℕ} (coords : List (Fin d)) (_ : coords.Nodup) (_ : J+1≤coords.length)
        (count J₂ : ℕ) (_ : J<count) (retained : Fin K → Fin d) (_ : Function.Injective retained)
        (_ : ∀ coord∈coords.take (J+1),∀ idx,retained idx≠coord)
        {label : Type} [Fintype label] [LinearOrder label]
        (leaf : label → PrimaryGraftedLeaf coords count J₂ ρ hρ retained (SourceCellMask.familyList masks)),
        let good := fun row col => primaryGraftedGoodPair coords count J₂ ρ hρ retained masks net.opposite
          (fun point => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ point)) (leaf row) (leaf col)
        let support := fun idx => primaryGraftedOutputSupport coords count J₂ ρ hρ retained
          (SourceCellMask.familyList masks) (leaf idx)
        let spaces := PhysicalShiftBlockSpace support
        ∀ (E : ℝ) {threshold : ℝ} (hthreshold : 0<threshold) (γ : ℝ) (hγ : |γ| * (1+4/threshold)≤1/2)
          {M : ℕ} (hM : 2≤M) {indices : label → Type*} [∀ row, Countable (indices row)]
          (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
          (reference : ∀ row, spaces row →L[ℂ] spaces row) (_ : ∀ row, IsSelfAdjoint (reference row))
          (_ : ∀ row, extendedTraceNorm (reference row)<⊤)
          (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (_ : IsSelfAdjoint operator)
          (_ : ∀ row col, ¬good row col → pairedFiniteBlockEntry operator row col=0)
          (_ : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry operator row col)<⊤)
          (inclusive : Bool) {level ε cutoff : ℝ}, 0<level → 0<ε → 0<cutoff →
          let width := primaryPairedManuscriptWidths coords retained az
          let law := pairedCoordinateIndependentLaw width
          let weight := physicalShiftFullBlockWeight support E t R hthreshold γ hγ retained hM width
            (fun coord => (primaryPairedManuscriptWidths_pos coords retained (az := az) haz coord).le)
          let base := pairedFiniteBlockDiagonal reference
          let loss := fun point => |(pairedCompactCountAbove inclusive
            (pairedWeightedOperator (weight point) (base+operator)) level:ℝ) -
            pairedCompactCountAbove inclusive (pairedWeightedOperator (weight point) base) level|
          Integrable loss law ∧ (∫ point,loss point ∂law) ≤
            pairedGoodCountCost (Fintype.card (PairedActiveGraphLabel good)) ε cutoff (level/2)
              (pairedCompactEdgeTraceBudget operator good) (pairedCompactEdgeSquareBudget basis operator good)*C := by
  obtain ⟨az,haz,hazK,C,hC,hfinite⟩ :=
    exists_primaryGoodFamily_manuscript_actual_count_average_all_labels J t hK hρ hτ hτ' hR hS hTau net masks hm
  refine ⟨az,haz,hazK,C,hC,?_⟩
  intro d coords hnodup hlength count J₂ hcount retained hretained hdisjoint label _ _ leaf good support spaces
    E threshold hthreshold γ hγ M hM indices _ basis reference href hreftrace operator hop hzero hoptrace
    inclusive level ε cutoff hl hε hcut width law weight base loss
  have hw (coord : Fin d) : 0<width coord := primaryPairedManuscriptWidths_pos coords retained (az := az) haz coord
  let : IsProbabilityMeasure law := pairedCoordinateIndependentLaw_isProbability width hw
  have hbase : IsSelfAdjoint base := pairedBlockDiagonal_isSelfAdjoint reference href
  have hsum : IsSelfAdjoint (base+operator) := goodCompact_selfAdjoint_add base operator hbase hop
  have hbtrace : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry base row col)<⊤ :=
    pairedBlockDiagonal_entries_trace_lt_top reference hreftrace
  have hltrace (row col : label) : extendedTraceNorm (pairedFiniteBlockEntry (base+operator) row col)<⊤ := by
    rw [pairedBlockEntry_add]
    exact (extendedTraceNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hbtrace row col,hoptrace row col⟩)
  have htrace0 := pairedCompactEdgeTraceBudget_nonneg operator good
  have hsquare0 := pairedCompactEdgeSquareBudget_nonneg basis operator good
  apply integrable_physicalShiftBlockCompactLoss_le_of_finite support basis E t R threshold γ retained M width
    hthreshold hγ hM (fun coord => (hw coord).le) law (ae_pairedCoordinateIndependentLaw_allowed width hw)
    inclusive (base+operator) base hsum hbase hltrace hbtrace hl
    (mul_nonneg (pairedGoodCountCost_nonneg _ hε hcut (half_pos hl) htrace0 hsquare0) hC)
  intro cuts testLevel htest
  let sectionMap := fun row => pairedBasisInclusion (basis row) (cuts row)
  let referenceCut := fun row => isometricCompression (sectionMap row) (reference row)
  have hrefCut (row : label) : IsSelfAdjoint (referenceCut row) :=
    selfAdjoint_physicalSectionReference (support row) (sectionMap row) (reference row) (href row)
  let sectionOp := isometricCompression (pairedBlockSectionInclusion basis cuts) operator
  have hsectionOp := pairedBlockSection_compress_isSelfAdjoint basis cuts operator hop
  have hzeroCut (row col : label) (h : ¬good row col) : pairedFiniteBlockEntry sectionOp row col=0 :=
    pairedBlockSection_preserves_zero_entry basis cuts operator row col (hzero row col h)
  have htestpos := (half_pos hl).trans_le htest.1
  have hf := hfinite coords hnodup hlength count J₂ hcount retained hretained hdisjoint leaf
    E hthreshold γ hγ hM sectionMap referenceCut hrefCut sectionOp hsectionOp hzeroCut inclusive htestpos hε hcut
  have hright : isometricCompression (pairedBlockSectionInclusion basis cuts) base =
      pairedFiniteBlockDiagonal referenceCut := pairedBlockSection_compress_diagonal basis cuts reference
  have hleft : isometricCompression (pairedBlockSectionInclusion basis cuts) (base+operator) =
      pairedFiniteBlockDiagonal referenceCut+sectionOp :=
    (pairedBlockSection_compress_add basis cuts base operator).trans (congrArg (· + sectionOp) hright)
  have hpoint (point : Ambient d) :
      physicalShiftBlockFiniteLoss support basis E t R threshold γ retained M width inclusive cuts
        (base+operator) base hsum hbase testLevel point =
      pairedFinitePencilAbsDifference inclusive (pairedFiniteBlockDiagonal referenceCut+sectionOp)
        (pairedFiniteBlockDiagonal referenceCut) ((pairedFiniteBlockDiagonal_isSelfAdjoint referenceCut hrefCut).add hsectionOp)
        (pairedFiniteBlockDiagonal_isSelfAdjoint referenceCut hrefCut) testLevel
        (pairedFiniteBlockDiagonal (fun row => physicalShiftSection (sectionMap row) E t R threshold γ retained M width point))
        (pairedFiniteBlockDiagonal_isSelfAdjoint _ (fun row =>
          physicalShiftSection_isSelfAdjoint (sectionMap row) E t R threshold γ retained M width point)) := by
    unfold physicalShiftBlockFiniteLoss
    exact goodCompact_finiteLoss_congr inclusive _ _ _ _ hleft hright _ _ _
  simp_rw [hpoint]
  refine hf.2.1.trans ?_
  obtain ⟨htBudget,hsBudget⟩ := pairedBlockSection_goodBudgets_le basis cuts operator good hoptrace
  have htraceCut : 0≤pairedActualEdgeTraceBudget sectionOp good :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hsquareCut : 0≤pairedActualEdgeSquareBudget sectionOp good :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  exact mul_le_mul_of_nonneg_right
    (pairedGoodCountCost_le_of_budget_le _ hε hcut (half_pos hl) htest.1 htraceCut hsquareCut htBudget hsBudget) hC

end HighDimPolya

end
end

/-! ## Primary Joint Finite Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 220000

universe u

local instance primaryJointFiniteDimensional {label : Type*} [Fintype label] {family : label → Type*}
    [∀ idx, NormedAddCommGroup (family idx)]
    [∀ idx, InnerProductSpace ℂ (family idx)] [∀ idx, FiniteDimensional ℂ (family idx)] :
    FiniteDimensional ℂ (PiLp 2 family) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).injective

theorem exists_primaryJointFiniteAverage (t upperThreshold : ℝ) :
    ∃ D ≥ 0, ∃ d₀ ≥ 8, ∀ {K : ℕ} {ρ τ R S : ℝ}
    (J : ℕ) (_hK : 0<K) (_ : 1000≤K) (_ : R^2=(K:ℝ)/2) (_ : ρ≤1/200) (hρ : 0<ρ) (_hτ : 0<τ) (_hτ' : τ<1) (_hR : 0<R)
    (_hS : (1:ℝ)/1000≤S) (_hTau : ((J:ℝ)+2+S)*(2*τ)≤ρ/8)
    (net : SourceAngularNet K (τ/2)) (masks : ↥net.sites × SourceRadialBand → SourceCellMask K)
    (_hm : ∀ cell,tsupport (masks cell).mask ⊆ net.conical ((1-τ)*R) ((1+τ)*R) cell),
    ∃ az > 0, az≤1/(K:ℝ) ∧ ∃ C ≥ 0,
      ∀ {d : ℕ}, d₀≤d → az⁻¹≤(d:ℝ) → ∀ (coords : List (Fin d)) (_ : coords.Nodup) (_ : coords.length=d) (_ : J+1≤coords.length)
        (count J₂ : ℕ) (_ : J<count) (retained : Fin K → Fin d) (_ : Function.Injective retained)
        (_ : ∀ coord∈coords.take (J+1),∀ idx,retained idx≠coord)
        (_ : ∀ (pre suffix : List (Fin d)) (axis : Fin d), coords=pre++axis::suffix →
          (axis∈range retained ↔ d-K≤pre.length))
        {label : Type} [Fintype label] [LinearOrder label]
        (leaf : label → PrimaryGraftedLeaf coords count J₂ ρ hρ retained (SourceCellMask.familyList masks)),
        let good := fun row col => primaryGraftedGoodPair coords count J₂ ρ hρ retained masks net.opposite
          (fun point => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ point)) (leaf row) (leaf col)
        let support := fun idx => primaryGraftedOutputSupport coords count J₂ ρ hρ retained
          (SourceCellMask.familyList masks) (leaf idx)
        let code := fun idx => primaryGlobalLeafCode coords count ρ hρ 0 (leaf idx).1
        ∀ {lower threshold : ℝ}, 0<lower → lower≤threshold → 4*(1+4/lower)≤(d:ℝ) →
          threshold≤upperThreshold → ∀ (sign : Bool),
          ∀ {M : ℕ}, 2≤M →
          ∀ {spaces : label → Type}
            [∀ idx,NormedAddCommGroup (spaces idx)] [∀ idx,InnerProductSpace ℂ (spaces idx)]
            [∀ idx,CompleteSpace (spaces idx)] [∀ idx,FiniteDimensional ℂ (spaces idx)],
            ∀ (sectionMap : ∀ idx,spaces idx →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict (support idx)))
              (reference : ∀ idx,spaces idx →L[ℂ] spaces idx) (href : ∀ idx,IsSelfAdjoint (reference idx))
              (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hop : IsSelfAdjoint operator)
              (inclusive : Bool) {level ε cutoff : ℝ}, 0<level → 0<ε → 0<cutoff →
              (∀ row p, code row=some p → p.2.1=count → (6*Real.exp 8)*‖reference row‖≤level/2) →
              let width := primaryPairedManuscriptWidths coords retained az
              let law := (pairedCoordinateIndependentLaw width).prod (pairedCoordinateLaw 1)
              let weight := fun (p : Ambient d × ℝ) idx => physicalShiftSection (sectionMap idx) ((d:ℝ)/2)
                t R threshold (physicalCenterRealGamma d sign p.2) retained M width p.1
              let global := fun point => pairedFiniteBlockDiagonal (weight point)
              let hglobal := fun point => pairedFiniteBlockDiagonal_isSelfAdjoint (weight point)
                (fun idx => physicalShiftSection_isSelfAdjoint (sectionMap idx) ((d:ℝ)/2) t R threshold
                  (physicalCenterRealGamma d sign point.2) retained M width point.1)
              let base := pairedFiniteBlockDiagonal reference
              let hbase := pairedFiniteBlockDiagonal_isSelfAdjoint reference href
              let loss := fun point => pairedFinitePencilAbsDifference inclusive (base+operator) base
                (hbase.add hop) hbase level (global point) (hglobal point)
              Integrable loss law ∧
                (∫ point,loss point ∂law) ≤
                  2*(pairedGoodCountCost (Fintype.card (PairedActiveGraphLabel good)) ε cutoff level
                    (pairedActualEdgeTraceBudget operator good) (pairedActualEdgeSquareBudget operator good)*C) +
                  2*(∑ row,∑ col, if good row col then 0 else
                    D/level*primaryJointChargeFactor d K count (code row)*
                      (extendedTraceNorm (pairedFiniteBlockEntry operator row col)).toReal) := by
  obtain ⟨D,hD,d₀,h₀,hrow⟩ := exists_primaryJointRowAverage t upperThreshold
  refine ⟨D,hD,d₀,h₀,?_⟩
  intro K ρ τ R S J hK hK' hR2 hρ' hρ hτ hτ' hR hS hTau net masks hm
  obtain ⟨az,haz,hazK,C,hC,hfinite⟩ :=
    exists_primaryGoodFamily_manuscript_actual_count_average_all_labels.{0} J t hK hρ hτ hτ' hR hS hTau net masks hm
  refine ⟨az,haz,hazK,C,hC,?_⟩
  intro d hd had coords hnd hlen hlength count J₂ hcount retained hret hdisjoint haxes label _ _ leaf
    good support code lower threshold hlo hlt hdim htu sign M hM spaces _ _ _ _ sectionMap reference href
    operator hop inclusive level ε cutoff hl hε hcut htail width law weight global hglobal base hbase loss
  have haz' : az≤1/1000 := hazK.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hK'))
  have hw : ∀ i,0<width i := primaryPairedManuscriptWidths_pos coords retained haz
  have hd' : 0<d := by omega
  have ht := hlo.trans_le hlt
  let : IsProbabilityMeasure (pairedCoordinateIndependentLaw width) :=
    pairedCoordinateIndependentLaw_isProbability width hw
  let : IsProbabilityMeasure (pairedCoordinateLaw 1) :=
    pairedCoordinateLaw_isProbability (by norm_num : (0:ℝ)<1)
  have hs : (∀ ⦃i j⦄, good i j → good j i) := by
    intro i j h
    exact primaryGraftedGoodPair_symmetric coords count J₂ ρ hρ retained masks net.opposite net.opposite_opposite
      (fun point => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ point)) h
  let hweight := fun (p : Ambient d × ℝ) row => physicalShiftSection_isSelfAdjoint (sectionMap row)
    ((d:ℝ)/2) t R threshold (physicalCenterRealGamma d sign p.2) retained M width p.1
  have hmeas (row : label) : StronglyMeasurable (fun p => weight p row) :=
    physicalShiftSection_param_stronglyMeasurable (sectionMap row) _ _ _ _ retained M width (fun i => (hw i).le)
      (fun p : Ambient d × ℝ => physicalCenterRealGamma d sign p.2) Prod.fst
      ((show Continuous (physicalCenterRealGamma d sign) by unfold physicalCenterRealGamma; fun_prop).measurable.comp
        measurable_snd) measurable_fst
  have hunit : ∀ᵐ p ∂law, ∀ row, IsUnit (weight p row) := by
    filter_upwards [ae_physicalCenterProduct_parameters hd' hlo hlt hdim width hw sign] with p hp
    intro row
    exact (physicalShiftSection_positive_unit_of_allowed (sectionMap row) _ t R ht _ hp.1 retained hM
      width (fun i => (hw i).le) p.1 hp.2).2
  let major := pairedMaskMajorant good hs operator hop
  have hmajor (i : label) : IsSelfAdjoint (major i) :=
    (pairedMaskMajorant_positive good hs operator hop i).isSelfAdjoint
  let charge := fun row => D/level*primaryJointChargeFactor d K count (code row)
  have hcharge (i : label) : 0≤charge i :=
    mul_nonneg (div_nonneg hD hl.le) (zero_le_one.trans (primaryJointChargeFactor_basic _ _ _ _))
  refine integral_pairedMaskedFiniteLoss_le good hs reference href operator hop law inclusive level weight
    hmeas hweight hunit _ charge hcharge ?_ ?_
  · intro upper
    let ref := fun row => reference row + pairedSignedRowChange major upper row
    have hr (row : label) : IsSelfAdjoint (ref row) :=
      (href row).add (pairedSignedRowChange_selfAdjoint major hmajor upper row)
    let kept := pairedBlockMask good operator
    have hk := pairedBlockMask_isSelfAdjoint good hs operator hop
    have hzero (i j : label) (h : ¬good i j) : pairedFiniteBlockEntry kept i j=0 := by
      unfold kept; rw [pairedBlockMask_entry,ite_eq_right h]
    have hi : Integrable (fun p => pairedMaskedGoodLoss good hs reference href operator hop
        inclusive upper level (weight p) (hweight p)) law := by
      have hbase' := pairedFiniteBlockDiagonal_isSelfAdjoint ref hr
      exact integrable_pairedFinitePencilAbsDifference law inclusive _ _ (hbase'.add hk) hbase' level global
        (pairedFiniteBlockDiagonal_stronglyMeasurable hmeas) hglobal
    apply physicalCenter_joint_bound hd' hlo hlt hdim width hw sign _ hi
    intro x hx
    have hf := hfinite coords hnd hlength count J₂ hcount retained hret hdisjoint leaf
      ((d:ℝ)/2) ht _ hx hM sectionMap ref hr kept hk hzero inclusive hl hε hcut
    obtain ⟨het,hes⟩ := pairedBlockMask_goodBudgets good operator
    rw [← het,← hes]
    exact hf.2.1
  · intro upper row
    have h := hrow hd hK coords hnd hlen count J₂ ρ hρ hρ' retained haxes
      (SourceCellMask.familyList masks) (leaf row) R hR2 az haz haz' had hlo hlt hdim htu hM sign
      (sectionMap row) (reference row) (href row) (pairedSignedRowChange major upper row)
      (pairedSignedRowChange_selfAdjoint major hmajor upper row) inclusive hl (htail row)
    have he : extendedTraceNorm (pairedSignedRowChange major upper row) = extendedTraceNorm (major row) := by
      cases upper
      · exact extendedTraceNorm_neg _
      · rfl
    exact h.trans (le_of_eq (congrArg (fun x : ℝ≥0∞ => charge row*x.toReal) he))

end HighDimPolya

end
end

/-! ## Primary Joint Compact Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 220000

private theorem jointCompact_finiteLoss_congr {work : Type*} [NormedAddCommGroup work]
    [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    (inclusive : Bool) {left right left' right' : work →L[ℂ] work}
    (hl : IsSelfAdjoint left) (hr : IsSelfAdjoint right) (hl' : IsSelfAdjoint left') (hr' : IsSelfAdjoint right')
    (hel : left=left') (her : right=right') (level : ℝ) (weight : work →L[ℂ] work) (hw : IsSelfAdjoint weight) :
    pairedFinitePencilAbsDifference inclusive left right hl hr level weight hw =
      pairedFinitePencilAbsDifference inclusive left' right' hl' hr' level weight hw := by
  subst left'
  subst right'
  rfl

private theorem jointCompact_selfAdjoint_add {work : Type*}
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
    (left right : work →L[ℂ] work) (hl : IsSelfAdjoint left) (hr : IsSelfAdjoint right) :
    IsSelfAdjoint (left+right) := hl.add hr

theorem exists_primaryJointCompactAverage (t upperThreshold : ℝ) :
    ∃ D ≥ 0, ∃ d₀ ≥ 8, ∀ {K : ℕ} {ρ τ R S : ℝ}
    (J : ℕ) (_hK : 0<K) (_ : 1000≤K) (_ : R^2=(K:ℝ)/2) (_ : ρ≤1/200) (hρ : 0<ρ) (_hτ : 0<τ) (_hτ' : τ<1) (_hR : 0<R)
    (_hS : (1:ℝ)/1000≤S) (_hTau : ((J:ℝ)+2+S)*(2*τ)≤ρ/8)
    (net : SourceAngularNet K (τ/2)) (masks : ↥net.sites × SourceRadialBand → SourceCellMask K)
    (_hm : ∀ cell,tsupport (masks cell).mask ⊆ net.conical ((1-τ)*R) ((1+τ)*R) cell),
    ∃ (az : ℝ) (haz : 0<az), az≤1/(K:ℝ) ∧ ∃ C ≥ 0,
      ∀ {d : ℕ}, d₀≤d → az⁻¹≤(d:ℝ) → ∀ (coords : List (Fin d)) (_ : coords.Nodup) (_ : coords.length=d) (_ : J+1≤coords.length)
        (count J₂ : ℕ) (_ : J<count) (retained : Fin K → Fin d) (_ : Function.Injective retained)
        (_ : ∀ coord∈coords.take (J+1),∀ idx,retained idx≠coord)
        (_ : ∀ (pre suffix : List (Fin d)) (axis : Fin d), coords=pre++axis::suffix →
          (axis∈range retained ↔ d-K≤pre.length))
        {label : Type} [Fintype label] [LinearOrder label]
        (leaf : label → PrimaryGraftedLeaf coords count J₂ ρ hρ retained (SourceCellMask.familyList masks)),
        let good := fun row col => primaryGraftedGoodPair coords count J₂ ρ hρ retained masks net.opposite
          (fun point => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ point)) (leaf row) (leaf col)
        let support := fun idx => primaryGraftedOutputSupport coords count J₂ ρ hρ retained
          (SourceCellMask.familyList masks) (leaf idx)
        let code := fun idx => primaryGlobalLeafCode coords count ρ hρ 0 (leaf idx).1
        let spaces := PhysicalShiftBlockSpace support
        ∀ {lower threshold : ℝ} (hlo : 0<lower) (hlt : lower≤threshold), 4*(1+4/lower)≤(d:ℝ) →
          threshold≤upperThreshold → ∀ (sign : Bool),
          ∀ {M : ℕ} (hM : 2≤M) {indices : label → Type} [∀ row,Countable (indices row)]
          (basis : ∀ row, HilbertBasis (indices row) ℂ (spaces row))
          (reference : ∀ row, spaces row →L[ℂ] spaces row) (_ : ∀ row, IsSelfAdjoint (reference row))
          (_ : ∀ row, extendedTraceNorm (reference row)<⊤)
          (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (_ : IsSelfAdjoint operator)
          (_ : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry operator row col)<⊤)
          (inclusive : Bool) {level ε cutoff : ℝ}, 0<level → 0<ε → 0<cutoff →
          (∀ row p, code row=some p → p.2.1=count → (6*Real.exp 8)*‖reference row‖≤(level/2)/2) →
          let width := primaryPairedManuscriptWidths coords retained az
          let law := (pairedCoordinateIndependentLaw width).prod (pairedCoordinateLaw 1)
          let weight := fun p : Ambient d × ℝ => physicalParamFullBlockWeight support ((d:ℝ)/2) t R
            (hlo.trans_le hlt) retained hM width
            (fun coord => (primaryPairedManuscriptWidths_pos coords retained (az := az) haz coord).le)
            (physicalCenterRealGamma d sign p.2) p.1
          let base := pairedFiniteBlockDiagonal reference
          let loss := fun point => |(pairedCompactCountAbove inclusive
            (pairedWeightedOperator (weight point) (base+operator)) level:ℝ) -
            pairedCompactCountAbove inclusive (pairedWeightedOperator (weight point) base) level|
          Integrable loss law ∧ (∫ point,loss point ∂law) ≤
                  2*(pairedGoodCountCost (Fintype.card (PairedActiveGraphLabel good)) ε cutoff (level/2)
                    (pairedCompactEdgeTraceBudget operator good) (pairedCompactEdgeSquareBudget basis operator good)*C) +
                  2*(∑ row,∑ col, if good row col then 0 else
                    D/(level/2)*primaryJointChargeFactor d K count (code row)*
                      (extendedTraceNorm (pairedFiniteBlockEntry operator row col)).toReal) := by
  obtain ⟨D,hD,d₀,h₀,hfin⟩ := exists_primaryJointFiniteAverage t upperThreshold
  refine ⟨D,hD,d₀,h₀,?_⟩
  intro K ρ τ R S J hK hK' hR2 hρ' hρ hτ hτ' hR hS hTau net masks hm
  obtain ⟨az,haz,hazK,C,hC,hfinite⟩ := hfin J hK hK' hR2 hρ' hρ hτ hτ' hR hS hTau net masks hm
  refine ⟨az,haz,hazK,C,hC,?_⟩
  intro d hd had coords hnd hlen hlength count J₂ hcount retained hret hdisjoint haxes label _ _ leaf
    good support code spaces lower threshold hlo hlt hdim htu sign M hM indices _ basis reference href hreftrace
    operator hop hoptrace inclusive level ε cutoff hl hε hcut htail width law weight base loss
  have hw : ∀ i,0<width i := primaryPairedManuscriptWidths_pos coords retained haz
  have hd' : 0<d := by omega
  let : IsProbabilityMeasure (pairedCoordinateIndependentLaw width) :=
    pairedCoordinateIndependentLaw_isProbability width hw
  let : IsProbabilityMeasure (pairedCoordinateLaw 1) :=
    pairedCoordinateLaw_isProbability (by norm_num : (0:ℝ)<1)
  have hbase : IsSelfAdjoint base := pairedBlockDiagonal_isSelfAdjoint reference href
  have hsum : IsSelfAdjoint (base+operator) := jointCompact_selfAdjoint_add base operator hbase hop
  have hbtrace : ∀ row col, extendedTraceNorm (pairedFiniteBlockEntry base row col)<⊤ :=
    pairedBlockDiagonal_entries_trace_lt_top reference hreftrace
  have hltrace (row col : label) : extendedTraceNorm (pairedFiniteBlockEntry (base+operator) row col)<⊤ := by
    rw [pairedBlockEntry_add]
    exact (extendedTraceNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hbtrace row col,hoptrace row col⟩)
  have htrace0 := pairedCompactEdgeTraceBudget_nonneg operator good
  have hsquare0 := pairedCompactEdgeSquareBudget_nonneg basis operator good
  have hp := ae_physicalCenterProduct_parameters hd' hlo hlt hdim width hw sign
  apply integrable_physicalParamBlockCompactLoss_le_of_finite law support basis ((d:ℝ)/2) t R
    (hlo.trans_le hlt) retained hM width (fun i => (hw i).le)
    (fun p : Ambient d × ℝ => physicalCenterRealGamma d sign p.2) Prod.fst
    ((show Continuous (physicalCenterRealGamma d sign) by unfold physicalCenterRealGamma; fun_prop).measurable.comp
      measurable_snd) measurable_fst (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2)
    inclusive (base+operator) base hsum hbase hltrace hbtrace hl
  · apply add_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (pairedGoodCountCost_nonneg _ hε hcut (half_pos hl) htrace0 hsquare0) hC))
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    split
    · exact le_rfl
    exact mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans
      (primaryJointChargeFactor_basic _ _ _ _))) ENNReal.toReal_nonneg
  intro cuts testLevel htest
  let sectionMap := fun row => pairedBasisInclusion (basis row) (cuts row)
  let referenceCut := fun row => isometricCompression (sectionMap row) (reference row)
  have hrefCut (row : label) : IsSelfAdjoint (referenceCut row) :=
    selfAdjoint_physicalSectionReference (support row) (sectionMap row) (reference row) (href row)
  let sectionOp := isometricCompression (pairedBlockSectionInclusion basis cuts) operator
  have hsectionOp := pairedBlockSection_compress_isSelfAdjoint basis cuts operator hop
  have htestpos := (half_pos hl).trans_le htest.1
  have htailCut (row : label) (p : PrimaryGlobalLabel) (hc : code row=some p) (ht : p.2.1=count) :
      (6*Real.exp 8)*‖referenceCut row‖≤testLevel/2 :=
    (mul_le_mul_of_nonneg_left (norm_isometricCompression_le_operator (sectionMap row) (reference row))
      (by positivity : 0≤6*Real.exp 8)).trans ((htail row p hc ht).trans
        (div_le_div_of_nonneg_right htest.1 (by norm_num)))
  have hf := hfinite hd had coords hnd hlen hlength count J₂ hcount retained hret hdisjoint haxes leaf
    hlo hlt hdim htu sign hM sectionMap referenceCut hrefCut sectionOp hsectionOp inclusive htestpos hε hcut htailCut
  have hright : isometricCompression (pairedBlockSectionInclusion basis cuts) base =
      pairedFiniteBlockDiagonal referenceCut := pairedBlockSection_compress_diagonal basis cuts reference
  have hleft : isometricCompression (pairedBlockSectionInclusion basis cuts) (base+operator) =
      pairedFiniteBlockDiagonal referenceCut+sectionOp :=
    (pairedBlockSection_compress_add basis cuts base operator).trans (congrArg (· + sectionOp) hright)
  have hpoint (point : Ambient d × ℝ) :
      physicalShiftBlockFiniteLoss support basis ((d:ℝ)/2) t R threshold (physicalCenterRealGamma d sign point.2) retained M width inclusive cuts
        (base+operator) base hsum hbase testLevel point.1 =
      pairedFinitePencilAbsDifference inclusive (pairedFiniteBlockDiagonal referenceCut+sectionOp)
        (pairedFiniteBlockDiagonal referenceCut) ((pairedFiniteBlockDiagonal_isSelfAdjoint referenceCut hrefCut).add hsectionOp)
        (pairedFiniteBlockDiagonal_isSelfAdjoint referenceCut hrefCut) testLevel
        (pairedFiniteBlockDiagonal (fun row => physicalShiftSection (sectionMap row) ((d:ℝ)/2) t R threshold (physicalCenterRealGamma d sign point.2) retained M width point.1))
        (pairedFiniteBlockDiagonal_isSelfAdjoint _ (fun row =>
          physicalShiftSection_isSelfAdjoint (sectionMap row) ((d:ℝ)/2) t R threshold (physicalCenterRealGamma d sign point.2) retained M width point.1)) := by
    unfold physicalShiftBlockFiniteLoss
    exact jointCompact_finiteLoss_congr inclusive _ _ _ _ hleft hright _ _ _
  simp_rw [hpoint]
  refine hf.2.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  · obtain ⟨htBudget,hsBudget⟩ := pairedBlockSection_goodBudgets_le basis cuts operator good hoptrace
    have htraceCut : 0≤pairedActualEdgeTraceBudget sectionOp good :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hsquareCut : 0≤pairedActualEdgeSquareBudget sectionOp good :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonneg_right
      (pairedGoodCountCost_le_of_budget_le _ hε hcut (half_pos hl) htest.1 htraceCut hsquareCut htBudget hsBudget) hC
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split
    · exact le_rfl
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hD (half_pos hl) htest.1)
        (zero_le_one.trans (primaryJointChargeFactor_basic _ _ _ _)))
      (ENNReal.toReal_mono (hoptrace i j).ne (pairedBlockSection_entry_traceNorm_le basis cuts operator i j))
      ENNReal.toReal_nonneg
      (mul_nonneg (by positivity) (zero_le_one.trans (primaryJointChargeFactor_basic _ _ _ _)))

end HighDimPolya

end
end
