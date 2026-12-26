/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Frame.Joint
public import HighDimPolya.Scalar.Primitive
import Mathlib.Tactic

/-! # Joint loss and the signed bracket -/

/-! ## Primary Grafted Domain Costs -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option maxHeartbeats 850000

private theorem sum_embeddedPairs {α β C : Type*} [Fintype α] [Fintype β] [AddCommMonoid C]
    (embed : α ↪ β) (paired : α → α → Prop) [DecidableRel paired]
    (good : β → β → Prop) [DecidableRel good]
    (hgood : ∀ i j, good i j ↔ ∃ l r : α, embed l = i ∧ embed r = j ∧ paired l r)
    (cost : β → β → C) :
    (∑ i, ∑ j, if good i j then cost i j else 0) =
    ∑ i, ∑ j, if paired i j then cost (embed i) (embed j) else 0 := by
  classical
  let E : α × α ↪ β × β := embed.prodMap embed
  let F := fun pair : β × β => if good pair.1 pair.2 then cost pair.1 pair.2 else 0
  let G := fun pair : α × α => if paired pair.1 pair.2 then cost (embed pair.1) (embed pair.2) else 0
  change (∑ i : β, ∑ j : β, F (i,j)) = ∑ i : α, ∑ j : α, G (i,j)
  rw [← Fintype.sum_prod_type F, ← Fintype.sum_prod_type G]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map E)) (f := F)]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    rintro ⟨left,right⟩ _
    have heq : good (embed left) (embed right) ↔ paired left right := by
      rw [hgood]
      constructor
      · rintro ⟨l,r,hl,hr,hgood⟩
        rwa [embed.injective hl,embed.injective hr] at hgood
      · exact fun hgood => ⟨left,right,rfl,rfl,hgood⟩
    change (if good (embed left) (embed right) then cost (embed left) (embed right) else 0) = G (left,right)
    by_cases hp : paired left right
    · simp only [ite_eq_left (heq.mpr hp),G,ite_eq_left hp]
    · simp only [ite_eq_right (mt heq.mp hp),G,ite_eq_right hp]
  · rintro ⟨i,j⟩ _ hnot
    apply ite_eq_right
    intro hij
    obtain ⟨l,r,hl,hr,_⟩ := (hgood i j).mp hij
    apply hnot
    refine Finset.mem_map.mpr ⟨(l,r),Finset.mem_univ _,?_⟩
    change (embed l,embed r)=(i,j)
    exact Prod.ext hl hr

theorem primaryGraftedGoodPair_sum {d K : ℕ} (coords : List (Fin d)) (count J : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d)
    {ν : Type*} [Fintype ν] (m : ν × SourceRadialBand → SourceCellMask K)
    (opposite : ν → ν) (first : PrimarySelectedLeaf coords count J ρ hρ → Prop)
    {C : Type*} [AddCommMonoid C]
    (cost : PrimaryGraftedLeaf coords count J ρ hρ e (SourceCellMask.familyList m) →
      PrimaryGraftedLeaf coords count J ρ hρ e (SourceCellMask.familyList m) → C) :
    let embed := primaryGraftedAngularEmbedding coords count J ρ hρ e m
    (∑ i, ∑ j, if primaryGraftedGoodPair coords count J ρ hρ e m opposite first i j
      then cost i j else 0) =
    ∑ i, ∑ j, if primaryAngularGoodPair opposite first i j then cost (embed i) (embed j) else 0 := by
  exact sum_embeddedPairs (primaryGraftedAngularEmbedding coords count J ρ hρ e m)
    (primaryAngularGoodPair opposite first)
    (primaryGraftedGoodPair coords count J ρ hρ e m opposite first) (fun _ _ => Iff.rfl) cost

private theorem sum_subadd_filtered {ι : Type*} [Fintype ι]
    (good : ι → ι → Prop) [DecidableRel good] (weight total rough smooth : ι → ι → ℝ)
    (hw : ∀ i j, 1 ≤ weight i j) (hr : ∀ i j, 0 ≤ rough i j)
    (hs : ∀ i j, 0 ≤ smooth i j) (hadd : ∀ i j, total i j ≤ rough i j+smooth i j) :
    (∑ i,∑ j,if ¬good i j then weight i j*total i j else 0) ≤
        (∑ i,∑ j,if ¬good i j then weight i j*rough i j else 0)+(∑ i,∑ j,weight i j*smooth i j) ∧
      (∑ i,∑ j,if good i j then total i j else 0) ≤
        (∑ i,∑ j,rough i j)+(∑ i,∑ j,weight i j*smooth i j) := by
  constructor
  · simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have hweight := zero_le_one.trans (hw i j)
    split
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hadd i j) hweight
    · rw [zero_add]
      exact mul_nonneg hweight (hs i j)
  · simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have ht := mul_le_mul_of_nonneg_right (hw i j) (hs i j)
    rw [one_mul] at ht
    split
    · exact (hadd i j).trans (add_le_add le_rfl ht)
    · exact add_nonneg (hr i j) ((hs i j).trans ht)

def primaryGraftedRoughTraceCoefficient {K : ℕ} (t : ℝ) (M : ℕ) (S : ℝ)
    (ss : List (SourceCellMask K)) (d : ℕ) : ℝ :=
  64*primaryShiftMajorantSliceConstant t M S*
    (((ss.length+1:ℕ):ℝ)*primaryGlobalMassSumBound 0 d)^2

private theorem lengthCost_zero (d : ℕ) (p : Option PrimaryGlobalLabel) :
    primaryGlobalLengthCost d 0 p = 1 := by
  cases p <;> simp [primaryGlobalLengthCost]

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hD : coords.length=(n+K)+1)
  (count J : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (ss : List (SourceCellMask K))

local notation "d" => ((n+K)+1)
local notation "I" => PrimaryGraftedLeaf coords count J ρ hρ e ss
local notation "U" => primaryCellRefinedTree coords count J ρ hρ e ss
local notation "row" => primaryCellOutputEquiv coords count J ρ hρ e ss

include hn hnd hD hρ' in
theorem primaryGrafted_rough_trace_total
    (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    let rough := fun i j : I => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (actualRoughPositionData hΩ hf) (row i) (row j)
    (∑ i : I,∑ j : I,(extendedTraceNorm (rough i j)).toReal) ≤
      primaryGraftedRoughTraceCoefficient t M S ss d *
        (radialWeylDensity d*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)) := by
  dsimp only
  let mass := ∑ i : I,Real.sqrt ((U).fromOne.program.evaluate.sourceOutputMass t R M e a (row i))
  let scale := Real.sqrt (2*radialWeylDensity d*primaryShiftMajorantSliceConstant t M S)
  let bound := ((ss.length+1:ℕ):ℝ)*scale*primaryGlobalMassSumBound 0 d
  have hm : mass ≤ bound := by
    have ht := primaryGrafted_weighted_root_mass_bounds hn hK t R M hR hscale hd e he a ha
      S hS hsum coords hnd hD count J 0 ρ hρ hρ' ss (fun _ => False) 0 0
      (fun _ hf => hf.elim) (fun _ hf => hf.elim)
    rcases ht with ⟨ht,_⟩
    simpa only [mass,bound,scale,lengthCost_zero,one_mul] using ht
  have hm₀ : 0 ≤ mass := Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hα : 0≤realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2) := mul_nonneg ENNReal.toReal_nonneg
    (heatDeficit_bounds (by omega) hΩ hp hf (by positivity : 0<((d:ℕ):ℝ)/2)).1.le
  have ht := (primaryGrafted_rough_weighted_meeting hK t R M hR hscale hd e he a ha S hS hsum
    coords count J 0 ρ hρ ss Ω hΩ hp hf (fun _ => True)).2
  dsimp only at ht
  simp only [true_or,ite_true,pow_zero,one_mul,lengthCost_zero,Nat.zero_add,pow_one] at ht
  have hme : _ ≤ 32*(realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2))*mass^2 :=
    ht.trans_eq (by dsimp only [mass]; ring)
  refine hme.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm₀ hm 2) (mul_nonneg (by norm_num) hα)).trans_eq ?_)
  have hscaleSq : scale^2 = 2*radialWeylDensity d*primaryShiftMajorantSliceConstant t M S := by
    apply Real.sq_sqrt
    exact mul_nonneg (mul_nonneg (by norm_num) (radialWeylDensity_pos (by omega)).le)
      (primaryShiftMajorantSliceConstant_nonneg t M S)
  dsimp only [bound,primaryGraftedRoughTraceCoefficient]
  linear_combination 32*(realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2))*
    ((((ss.length+1:ℕ):ℝ)*primaryGlobalMassSumBound 0 d)^2)*hscaleSq

end

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 32*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (hlarge : 8*retainedShiftExponent t M≤(K:ℝ))
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k) (hwidth : ∀ k,a (e k)≤1/(K:ℝ))
  (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hD : coords.length=(n+K)+1)
  (count J₀ J A : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
  {τ : ℝ} (hτ : 0<τ) (hτ' : τ<1) (hR₀ : 0<R)
  (P : SourceAngularNet K (τ/2)) (m : ↥P.sites × SourceRadialBand → SourceCellMask K)
  (hm : ∀ q,tsupport (m q).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) q)

local notation "d" => ((n+K)+1)
local notation "ss" => SourceCellMask.familyList m
local notation "I" => PrimaryGraftedLeaf coords count J ρ hρ e (ss)
local notation "I₀" => PrimarySelectedLeaf coords count J ρ hρ
local notation "U" => primaryCellRefinedTree coords count J ρ hρ e (ss)
local notation "row" => primaryCellOutputEquiv coords count J ρ hρ e (ss)
local notation "label" => primaryGlobalLeafCode coords count ρ hρ 0
local notation "first" => (fun p : I₀ => primaryEarlyMain J₀ (primarySelectedLabel coords count J ρ hρ p))
local notation "good" => primaryGraftedGoodPair coords count J ρ hρ e m P.opposite (first)

set_option maxHeartbeats 2500000 in
include hn hlarge hwidth hnd hD hρ' hτ hτ' hR₀ hm in
theorem primaryGrafted_fullBlockCosts_jointFrame
    (hcut : J<count) (hJ : J+1≤coords.length) (h₁ : 8*((J+1)+K+3)≤d) (h₂ : K*((J+1)+K+3)≤d)
    (hY : ∀ k∈coords.take (J+1),∀ l,e l≠k)
    (ht : nonprincipalRelativeTail K τ (1+retainedShiftExponent t M)≤1)
    {ζ : ℝ} (hζ : 0≤ζ)
    (hbad : sourceRetainedGaussian K (SourceCellMask.exceptionalSet (ss))≤ENNReal.ofReal ζ)
    (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2)
    (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {κ : Type*} (basis : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    let hs : 16*shiftMajorantLiftExponent t M≤(K:ℝ) :=
      le_trans (by linarith only [shiftMajorantLiftExponent_nonneg t M]) hscale
    let loss := heatDeficit Ω (((d:ℕ):ℝ)/2)
    let scale := radialWeylDensity d*realVolume Ω*loss
    let C := gaussianRateLossConstant (1/16)*((J+1+K:ℕ):ℝ)+
      graftedSmoothSumBound t M S ρ hρ (ss) c hc A d*heatGradientL1Constant
    let B := primaryGraftedRowDistanceConstant J ρ (ss)*sourceShiftMidpointConstant t M S
    let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
    let cap : ℕ := 4*(J+1)^2*Fintype.card (↥P.sites × SourceRadialBand)
    let factors := primaryExceptionalRoughFactors t M S d K (ss).length (Fintype.card ↥P.sites) J₀ J A ρ τ ζ
    ∃ shift : Fin d, ∃ hΩ' : MeasurableSet (cyclicAmbientEquiv shift ⁻¹' Ω),
      ∃ hf' : volume (cyclicAmbientEquiv shift ⁻¹' Ω)<⊤,
      let Ω' := cyclicAmbientEquiv shift ⁻¹' Ω
      let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hs hd e he a ha S hS hsum
        (U).fromOne.program (domainPositionData hΩ' hf') (row i) (row j)
      volume Ω'=volume Ω ∧ heatDeficit Ω' (((d:ℕ):ℝ)/2)=loss ∧
      (∫ v,coordinateGaussianProjection (1/16) e v ∂fourierIntensityMeasure Ω')≤C*loss/((d:ℕ):ℝ) ∧
      (∀ i j,IsTraceClass (D i j)) ∧
      (∑ i : I,∑ j : I,if ¬good i j then (L i+L j)^A*(extendedTraceNorm (D i j)).toReal else 0) ≤
        (factors.total+C/Real.sqrt ((d:ℕ):ℝ))*scale ∧
      (∑ i : I,∑ j : I,if good i j then (extendedTraceNorm (D i j)).toReal else 0) ≤
        (primaryGraftedRoughTraceCoefficient t M S (ss) d+C/Real.sqrt ((d:ℕ):ℝ))*scale ∧
      (∑ i : I,∑ j : I,if good i j then hilbertSchmidtEnergy (D i j) basis else 0) ≤
        ENNReal.ofReal (((cap:ℝ)^2*B*C)*scale/((d:ℕ):ℝ)) := by
  dsimp only
  have hs : 16*shiftMajorantLiftExponent t M≤(K:ℝ) :=
    le_trans (by linarith only [shiftMajorantLiftExponent_nonneg t M]) hscale
  obtain ⟨shift,hΩ',hf',hvol,hloss,hProj,hSmoothClass,hSmooth,hEnergy⟩ :=
    primaryGrafted_goodEnergy_smooth_jointFrame hn hK t R M hR hscale hd e he a ha S hS hsum
      coords hnd hD count J hJ hY ρ hρ hρ' m A c hc hc' P.opposite (first) Ω hΩ hp hf basis
  let Ω' := cyclicAmbientEquiv shift ⁻¹' Ω
  have hp' : 0<volume Ω' := hvol.symm ▸ hp
  have hvol' : realVolume Ω'=realVolume Ω := congrArg ENNReal.toReal hvol
  obtain ⟨hRoughClass,hExceptional⟩ :=
    primaryActualExceptionalRough_weighted_bound hn hK t R M hR hs hd hlarge e he a ha hwidth
      S hS hsum coords hnd hD count J₀ J A ρ hρ hρ' hτ hτ' hR₀ P m hm
      hcut h₁ h₂ hY ht hζ hbad Ω' hΩ' hp' hf'
  have hRough := primaryGrafted_rough_trace_total hn hK t R M hR hs hd e he a ha S hS hsum
    coords hnd hD count J ρ hρ hρ' (ss) Ω' hΩ' hp' hf'
  rw [hvol',hloss] at hExceptional hRough
  let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hs hd e he a ha S hS hsum
    (U).fromOne.program (domainPositionData hΩ' hf') (row i) (row j)
  let rough := fun i j : I => sourceActualPartitionBlock hK t R M hR hs hd e he a ha S hS hsum
    (U).fromOne.program (actualRoughPositionData hΩ' hf') (row i) (row j)
  let smooth := fun i j : I => sourceActualPartitionBlock hK t R M hR hs hd e he a ha S hS hsum
    (U).fromOne.program (smoothHeatPositionData Ω' hf') (row i) (row j)
  let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
  have hsplit (i j : I) : D i j=rough i j+smooth i j := by
    dsimp only [D,rough,smooth,sourceActualPartitionBlock]
    exact (U).fromOne.program.evaluate.signedBlock_heat_split hΩ' hf' _ _ R _ e (row i) (row j)
  have hfinite (i j : I) : extendedTraceNorm (rough i j)+extendedTraceNorm (smooth i j)<⊤ :=
    ENNReal.add_lt_top.mpr ⟨hRoughClass i j,hSmoothClass i j⟩
  have hnorm (i j : I) : (extendedTraceNorm (D i j)).toReal ≤
      (extendedTraceNorm (rough i j)).toReal+(extendedTraceNorm (smooth i j)).toReal := by
    rw [hsplit]
    exact (ENNReal.toReal_mono (hfinite i j).ne (extendedTraceNorm_add_le _ _)).trans_eq
      (ENNReal.toReal_add (hRoughClass i j).ne (hSmoothClass i j).ne)
  have hw (i j : I) : 1≤(L i+L j)^A := by
    apply one_le_pow₀
    dsimp only [L]
    linarith only [primaryGlobalLengthCost_one_le d (label i.1),
      primaryGlobalLengthCost_one_le d (label j.1)]
  have hcost := sum_subadd_filtered (fun i j : I => good i j) (fun i j => (L i+L j)^A)
    (fun i j => (extendedTraceNorm (D i j)).toReal) (fun i j => (extendedTraceNorm (rough i j)).toReal)
    (fun i j => (extendedTraceNorm (smooth i j)).toReal)
    hw (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg) hnorm
  refine ⟨shift,hΩ',hf',hvol,hloss,hProj,fun i j => ?_,?_,?_,?_⟩
  · change IsTraceClass (D i j)
    rw [hsplit]
    exact (extendedTraceNorm_add_le _ _).trans_lt (hfinite i j)
  · exact hcost.1.trans ((add_le_add hExceptional hSmooth).trans_eq (by ring))
  · exact hcost.2.trans ((add_le_add hRough hSmooth).trans_eq (by ring))
  · rw [primaryGraftedGoodPair_sum]
    refine hEnergy.trans_eq ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring

end
end HighDimPolya

end
end

/-! ## Primary Grafted Cost Limits -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Classical
set_option maxHeartbeats 1400000

def primaryGraftedFrameCoefficient {K : ℕ} (t : ℝ) (M : ℕ) (S ρ : ℝ) (hρ : 0<ρ)
    (ss : List (SourceCellMask K)) (c : ℝ) (hc : 0<c) (A J d : ℕ) : ℝ :=
  gaussianRateLossConstant (1/16)*((J+1+K:ℕ):ℝ)+
    graftedSmoothSumBound t M S ρ hρ ss c hc A d*heatGradientL1Constant

private theorem massSumBound_nonneg (A d : ℕ) : 0 ≤ primaryGlobalMassSumBound A d := by
  unfold primaryGlobalMassSumBound
  have htail : 0 ≤ primaryCappedPolynomialDimensionError (1/16) A d := by
    unfold primaryCappedPolynomialDimensionError
    positivity
  exact add_nonneg (by positivity) (mul_nonneg (by norm_num)
    (add_nonneg (tsum_nonneg (fun p => primaryPolynomialLabelMass_nonneg _ _ _ _))
      (mul_nonneg htail (primaryGaussianPolynomialMass_nonneg _ _))))

theorem primaryGraftedCostCoefficients_eventually {K : ℕ} (t : ℝ) (M : ℕ) (S ρ : ℝ)
    (hρ : 0<ρ) (ss : List (SourceCellMask K)) (c : ℝ) (hc : 0<c)
    (A J cells : ℕ) {ε : ℝ} (hε : 0<ε) :
    let C := primaryGraftedFrameCoefficient t M S ρ hρ ss c hc A J
    let B := primaryGraftedRowDistanceConstant J ρ ss*sourceShiftMidpointConstant t M S
    let cap : ℕ := 4*(J+1)^2*cells
    ∃ fixed ≥ 0, ∃ d₀ : ℕ,∀ d≥d₀,
      C d/Real.sqrt (d:ℝ) ≤ ε ∧
      primaryGraftedRoughTraceCoefficient t M S ss d+C d/Real.sqrt (d:ℝ) ≤ fixed ∧
      (cap:ℝ)^2*B*C d ≤ fixed ∧ C d ≤ fixed := by
  dsimp only
  obtain ⟨smoothBound,hSmoothBound,dSmooth,hSmooth⟩ :=
    graftedSmoothSumBound_eventually t M S ρ hρ ss c hc A
  obtain ⟨dMass,hMass⟩ := primaryGlobalMassSumBounds_eventually 0
  let Cbar := gaussianRateLossConstant (1/16)*((J+1+K:ℕ):ℝ)+smoothBound*heatGradientL1Constant
  let Rbar := 64*primaryShiftMajorantSliceConstant t M S*
    (((ss.length+1:ℕ):ℝ)*primaryGlobalAsymptoticSumConstant 0)^2
  let B := primaryGraftedRowDistanceConstant J ρ ss*sourceShiftMidpointConstant t M S
  let cap : ℕ := 4*(J+1)^2*cells
  let Ebar := (cap:ℝ)^2*B*Cbar
  have hGrad : 0 ≤ heatGradientL1Constant := mul_nonneg (by norm_num) heatGradientPointwiseConstant_nonneg
  have hCbar : 0 ≤ Cbar := add_nonneg (mul_nonneg (gaussianRateLossConstant_pos (by norm_num)).le
    (Nat.cast_nonneg _)) (mul_nonneg hSmoothBound hGrad)
  have hRbar : 0 ≤ Rbar := by
    dsimp only [Rbar]
    positivity [primaryShiftMajorantSliceConstant_nonneg t M S]
  have hB : 0 ≤ B := mul_nonneg (primaryGraftedRowDistanceConstant_nonneg J ρ ss)
    (sourceShiftMidpointConstant_nonneg t M S)
  have hEbar : 0 ≤ Ebar := by dsimp only [Ebar]; positivity
  obtain ⟨dSqrt,hdSqrt,hSqrt⟩ := dimension_inverse_sqrt_small hCbar hε
  refine ⟨Rbar+ε+Ebar+Cbar,by positivity,max (max dSmooth dMass) dSqrt,?_⟩
  intro d hd
  have hdSmooth : dSmooth≤d := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hd)
  have hdMass : dMass≤d := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hd)
  have hdS : dSqrt≤d := (le_max_right _ _).trans hd
  have hC : primaryGraftedFrameCoefficient t M S ρ hρ ss c hc A J d ≤ Cbar := by
    unfold primaryGraftedFrameCoefficient
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hSmooth d hdSmooth) hGrad)
  have hroot : Real.sqrt ((d:ℝ)/2) ≤ Real.sqrt (d:ℝ) :=
    Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α := ℝ) d])
  have hrootPos : 0 < Real.sqrt ((d:ℝ)/2) := by
    apply Real.sqrt_pos.2
    have hdp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
    positivity
  have hsmall : primaryGraftedFrameCoefficient t M S ρ hρ ss c hc A J d/Real.sqrt (d:ℝ) ≤ ε :=
    (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg _)).trans
      ((div_le_div_of_nonneg_left hCbar hrootPos hroot).trans (hSqrt d hdS))
  have hR : primaryGraftedRoughTraceCoefficient t M S ss d ≤ Rbar := by
    dsimp only [primaryGraftedRoughTraceCoefficient,Rbar]
    have hmul := mul_le_mul_of_nonneg_left (hMass d hdMass).2
      (Nat.cast_nonneg (α := ℝ) (ss.length+1))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (massSumBound_nonneg 0 d)) hmul 2)
      (mul_nonneg (by norm_num) (primaryShiftMajorantSliceConstant_nonneg t M S))
  have hE : (cap:ℝ)^2*B*primaryGraftedFrameCoefficient t M S ρ hρ ss c hc A J d ≤ Ebar :=
    mul_le_mul_of_nonneg_left hC (by positivity)
  refine ⟨hsmall,?_,?_,?_⟩
  · exact (add_le_add hR hsmall).trans (by linarith only [hEbar,hCbar])
  · exact hE.trans (by linarith only [hRbar,hε,hCbar])
  · exact hC.trans (by linarith only [hRbar,hε,hEbar])

theorem exists_primaryGraftedCostRefinement
    (t : ℝ) (M : ℕ) (S : ℝ) (hS : 0<S) (A : ℕ) (c : ℝ) (hc : 0<c) {ε : ℝ} (hε : 0<ε) :
    ∃ (J₀ : ℕ) (ρ τ : ℝ) (hρ : 0<ρ),
      ρ<1/200 ∧ 0<τ ∧ τ<1 ∧ ((J₀:ℝ)+2+S)*(2*τ)≤ρ/8 ∧
      ∃ K₀ : ℕ, ∀ K≥K₀, ∃ (J : ℕ) (R ζ : ℝ)
      (P : SourceAngularNet K (τ/2)) (m : ↥P.sites × SourceRadialBand → SourceCellMask K),
      let ss := SourceCellMask.familyList m
      let C := primaryGraftedFrameCoefficient t M S ρ hρ ss c hc A J
      let B := primaryGraftedRowDistanceConstant J ρ ss*sourceShiftMidpointConstant t M S
      let cap : ℕ := 4*(J+1)^2*Fintype.card (↥P.sites × SourceRadialBand)
      J₀<J ∧
      1≤K ∧ 32*shiftMajorantLiftExponent t M≤(K:ℝ) ∧ 8*retainedShiftExponent t M≤(K:ℝ) ∧
      0<R ∧ R^2=(K:ℝ)/2 ∧
      nonprincipalRelativeTail K τ (1+retainedShiftExponent t M)≤1 ∧
      (∀ q,tsupport (m q).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) q) ∧
      SourceCellMask.DisjointFamily ss ∧ 0<ζ ∧
      sourceRetainedGaussian K (SourceCellMask.exceptionalSet ss)≤ENNReal.ofReal ζ ∧
      ∃ fixed ≥ 0, ∃ d₀ : ℕ,∀ d≥d₀,
        4*K*(K+3)≤d ∧ 8*((J+1)+K+3)≤d ∧ K*((J+1)+K+3)≤d ∧
        (primaryExceptionalRoughFactors t M S d K ss.length (Fintype.card ↥P.sites) J₀ J A ρ τ ζ).total+
          C d/Real.sqrt (d:ℝ) ≤ ε ∧
        primaryGraftedRoughTraceCoefficient t M S ss d+C d/Real.sqrt (d:ℝ) ≤ fixed ∧
        (cap:ℝ)^2*B*C d ≤ fixed ∧ C d ≤ fixed := by
  obtain ⟨J₀,ρ₀,τ₀,hρ₀,hρmax,hτ₀,hτmax,hchoose⟩ :=
    exists_primaryExceptionalRoughMasks t M S A (half_pos hε)
  let ρ := ρ₀/2
  have hρ : 0<ρ := half_pos hρ₀
  have hρsmall : ρ<ρ₀ := by dsimp only [ρ]; linarith
  let D := (J₀:ℝ)+2+S
  have hD : 0<D := by dsimp only [D]; positivity
  let τ := min (τ₀/2) (ρ/(16*D))
  have hτ : 0<τ := lt_min (half_pos hτ₀) (div_pos hρ (by positivity))
  have hτsmall : τ<τ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hangle : D*(2*τ)≤ρ/8 := by
    have hh := (le_div_iff₀ (show 0<16*D by positivity)).mp
      (min_le_right (τ₀/2) (ρ/(16*D)))
    nlinarith only [hh]
  obtain ⟨K₀,hKchoose⟩ := hchoose ρ τ hρ hρsmall hτ hτsmall
  obtain ⟨base,hbase⟩ := exists_nat_ge
    (max (32*shiftMajorantLiftExponent t M) (8*retainedShiftExponent t M))
  refine ⟨J₀,ρ,τ,hρ,hρsmall.trans_le hρmax,hτ,hτsmall.trans_le hτmax,hangle,
    max 1 (max K₀ base),?_⟩
  intro K hKmin
  have hK : 1≤K := (le_max_left _ _).trans hKmin
  have hK₀ : K₀≤K := (le_max_left _ _).trans ((le_max_right _ _).trans hKmin)
  have hbaseK : (base:ℝ)≤K := by
    exact_mod_cast (show base≤K from (le_max_right _ _).trans ((le_max_right _ _).trans hKmin))
  have hscale : 32*shiftMajorantLiftExponent t M≤(K:ℝ) :=
    (le_max_left _ _).trans (hbase.trans hbaseK)
  have hlarge : 8*retainedShiftExponent t M≤(K:ℝ) :=
    (le_max_right _ _).trans (hbase.trans hbaseK)
  let R := Real.sqrt ((K:ℝ)/2)
  have hR : 0<R := Real.sqrt_pos.2 (half_pos (Nat.cast_pos.mpr hK))
  obtain ⟨ht,P,m,ζ,hζ,hm,hs,hbad,J,dRef,hJ,_,_,hRef⟩ := hKchoose K hK₀ hK R hR
  obtain ⟨fixed,hfixed,dCosts,hCosts⟩ := primaryGraftedCostCoefficients_eventually t M S ρ hρ
    (SourceCellMask.familyList m) c hc A J (Fintype.card (↥P.sites × SourceRadialBand)) (half_pos hε)
  let d₀ := dRef+dCosts+4*K*(K+3)+8*((J+1)+K+3)+K*((J+1)+K+3)
  refine ⟨J,R,ζ,P,m,hJ,
    hK,hscale,hlarge,hR,Real.sq_sqrt (by positivity),ht,hm,hs,hζ,hbad,fixed,hfixed,d₀,?_⟩
  intro d hd
  have hdRef : dRef≤d := by dsimp only [d₀] at hd; omega
  have hdCosts : dCosts≤d := by dsimp only [d₀] at hd; omega
  obtain ⟨hSmooth,hTrace,hEnergy,hProj⟩ := hCosts d hdCosts
  have hExc := add_le_add (hRef d hdRef) hSmooth
  dsimp only [d₀] at hd
  exact ⟨by omega,by omega,by omega,hExc.trans_eq (by ring),hTrace,hEnergy,hProj⟩

end HighDimPolya

end
end

/-! ## Primary Grafted Uniform Costs -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option maxHeartbeats 2600000
universe u

theorem primaryExtremeLengthCost_sq {d K count : ℕ} (hK : K≤d/2) (hcount : d≤count^2)
    (p : Option PrimaryGlobalLabel) (hp : primaryOutputLabelExtreme d K count p) :
    1+(d:ℝ) ≤ 2*(primaryGlobalLengthCost d 1 p)^2 := by
  have hs (value : ℝ) (h : 1≤value) : value≤value^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤value by linarith)]
  have hl := primaryGlobalLengthCost_one_le d p
  cases p with
  | none =>
    have ht := hs _ hl
    simp only [primaryGlobalLengthCost,pow_one] at ht ⊢
    linarith only [ht,Nat.cast_nonneg (α := ℝ) d]
  | some p =>
    have ht := hs _ hl
    simp only [primaryGlobalLengthCost,pow_one] at ht ⊢
    rcases hp with hy | hn
    · have hd : (d:ℝ)≤2*(p.1.1:ℝ) := by exact_mod_cast (show d≤2*p.1.1 by omega)
      linarith only [hd,ht,Nat.cast_nonneg (α := ℝ) p.2.1]
    · have hd : (d:ℝ)≤(p.2.1:ℝ)^2 := by exact_mod_cast (show d≤p.2.1^2 by rwa [hn])
      have hle : (p.2.1:ℝ)^2≤(1+(p.1.1:ℝ)+(p.2.1:ℝ))^2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) p.1.1]) 2
      nlinarith only [hd,hle,ht,Nat.cast_nonneg (α := ℝ) p.1.1,Nat.cast_nonneg (α := ℝ) p.2.1]

theorem primaryExtremePair_weight_le {d K count : ℕ} (hK : K≤d/2) (hcount : d≤count^2)
    (p q : Option PrimaryGlobalLabel) (power extra : ℕ) :
    let L := primaryGlobalLengthCost d 1 p+primaryGlobalLengthCost d 1 q
    (if primaryOutputLabelExtreme d K count p ∨ primaryOutputLabelExtreme d K count q
      then (1+(d:ℝ))^extra else 1)*L^power ≤ (2:ℝ)^extra*L^(power+2*extra) := by
  dsimp only
  let L := primaryGlobalLengthCost d 1 p+primaryGlobalLengthCost d 1 q
  have hp := primaryGlobalLengthCost_one_le d p
  have hq := primaryGlobalLengthCost_one_le d q
  have hL : 1≤L := by dsimp only [L]; linarith
  have hL₀ : 0≤L := zero_le_one.trans hL
  have hweight :
      (if primaryOutputLabelExtreme d K count p ∨ primaryOutputLabelExtreme d K count q
      then (1+(d:ℝ))^extra else 1) ≤ (2*L^2)^extra := by
    split
    · apply pow_le_pow_left₀ (by positivity)
      rename_i hx
      rcases hx with hx | hx
      · exact (primaryExtremeLengthCost_sq hK hcount p hx).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (zero_le_one.trans hp) (le_add_of_nonneg_right (zero_le_one.trans hq)) 2) (by norm_num))
      · exact (primaryExtremeLengthCost_sq hK hcount q hx).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (zero_le_one.trans hq) (le_add_of_nonneg_left (zero_le_one.trans hp)) 2) (by norm_num))
    · apply one_le_pow₀
      nlinarith only [one_le_pow₀ hL (n := 2)]
  exact (mul_le_mul_of_nonneg_right hweight (pow_nonneg hL₀ _)).trans_eq (by
    rw [mul_pow,← pow_mul,pow_add]
    ring)

theorem exists_primaryGrafted_uniformBlockCosts
    (t : ℝ) (M : ℕ) (S : ℝ) (hS : 0<S) (A extra : ℕ) (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (J₀ : ℕ) (ρ τ : ℝ) (hρ : 0<ρ),
      ρ<1/200 ∧ 0<τ ∧ τ<1 ∧ ((J₀:ℝ)+2+S)*(2*τ)≤ρ/8 ∧
      ∃ K₀ : ℕ, ∀ K≥K₀, ∃ (J : ℕ) (R : ℝ) (hK : 1≤K) (hR : R^2=(K:ℝ)/2)
      (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
      (P : SourceAngularNet K (τ/2)) (m : ↥P.sites × SourceRadialBand → SourceCellMask K),
      J₀<J ∧ 0<R ∧
      (∀ q,tsupport (m q).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) q) ∧
      SourceCellMask.DisjointFamily (SourceCellMask.familyList m) ∧
      ∃ fixed ≥ 0, ∃ d₀ : ℕ, ∃ hd₀K : 4*K*(K+3)≤d₀,
        ∀ (n : ℕ) (_hn : 0<n), let d := (n+K)+1
        ∀ (hd₀ : d₀≤d) (e : Fin K → Fin d) (he : Function.Injective e)
          (a : Fin d → ℝ) (ha : ∀ k,0≤a k) (_hwidth : ∀ k,a (e k)≤1/(K:ℝ)) (hsum : ∑ k,a k≤S)
          (coords : List (Fin d)) (_hnd : coords.Nodup) (_hD : coords.length=d)
          (_hY : ∀ k∈coords.take (J+1),∀ l,e l≠k)
          (count : ℕ) (_hcut : J<count) (_hcount : d≤count^2)
          (Ω : Set (Ambient d)) (_hΩ : MeasurableSet Ω) (_hp : 0<volume Ω) (_hf : volume Ω<⊤)
          {κ : Type u} (basis : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))),
        let hd : 4*K*(K+3)≤d := hd₀K.trans hd₀
        let ss := SourceCellMask.familyList m
        let I := PrimaryGraftedLeaf coords count J ρ hρ e ss
        let label := primaryGlobalLeafCode coords count ρ hρ 0
        let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
        let extreme := fun i : I => primaryOutputLabelExtreme d K count (label i.1)
        let first := fun p : PrimarySelectedLeaf coords count J ρ hρ =>
          primaryEarlyMain J₀ (primarySelectedLabel coords count J ρ hρ p)
        let good := primaryGraftedGoodPair coords count J ρ hρ e m P.opposite first
        let loss := heatDeficit Ω (((d:ℕ):ℝ)/2)
        let scale := radialWeylDensity d*realVolume Ω*loss
        ∃ shift : Fin d, ∃ hΩ' : MeasurableSet (cyclicAmbientEquiv shift ⁻¹' Ω),
          ∃ hf' : volume (cyclicAmbientEquiv shift ⁻¹' Ω)<⊤,
          let Ω' := cyclicAmbientEquiv shift ⁻¹' Ω
          let U := primaryCellRefinedTree coords count J ρ hρ e ss
          let row := primaryCellOutputEquiv coords count J ρ hρ e ss
          let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
            U.fromOne.program (domainPositionData hΩ' hf') (row i) (row j)
          volume Ω'=volume Ω ∧ heatDeficit Ω' (((d:ℕ):ℝ)/2)=loss ∧
          (∫ v,coordinateGaussianProjection (1/16) e v ∂fourierIntensityMeasure Ω')≤fixed*loss/((d:ℕ):ℝ) ∧
          (∀ i j,IsTraceClass (D i j)) ∧
          (∑ i : I,∑ j : I,if ¬good i j then
            (if extreme i ∨ extreme j then (1+(d:ℝ))^extra else 1)*
              (L i+L j)^A*(extendedTraceNorm (D i j)).toReal else 0)≤ε*scale ∧
          (∑ i : I,∑ j : I,if good i j then (extendedTraceNorm (D i j)).toReal else 0)≤fixed*scale ∧
          (∑ i : I,∑ j : I,if good i j then hilbertSchmidtEnergy (D i j) basis else 0)≤
            ENNReal.ofReal (fixed*scale/(d:ℝ)) := by
  let δ := ε/(2:ℝ)^extra
  have hδ : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨J₀,ρ,τ,hρ,hρ',hτ,hτ',hangle,K₀,hchoose⟩ :=
    exists_primaryGraftedCostRefinement t M S hS (A+2*extra) c hc hδ
  refine ⟨J₀,ρ,τ,hρ,hρ',hτ,hτ',hangle,K₀,?_⟩
  intro K hK₀
  obtain ⟨J,R,ζ,P,m,hJ,hK,hscale,hlarge,hR₀,hR,ht,hm,hs,hζ,hbad,
      fixed,hfixed,d₀,hlimits⟩ := hchoose K hK₀
  have hscale16 : 16*shiftMajorantLiftExponent t M≤(K:ℝ) :=
    le_trans (by linarith only [shiftMajorantLiftExponent_nonneg t M]) hscale
  refine ⟨J,R,hK,hR,hscale16,P,m,hJ,hR₀,hm,hs,
    fixed,hfixed,max d₀ (4*K*(K+3)),le_max_right _ _,?_⟩
  intro n hn
  dsimp only
  intro hd₀ e he a ha hwidth hsum coords hnd hD hY count hcut hcount Ω hΩ hp hf κ basis
  let d := (n+K)+1
  obtain ⟨hd,h₁,h₂,hδbound,hTbound,hEbound,hPbound⟩ := hlimits d ((le_max_left _ _).trans hd₀)
  have hJ' : J+1≤coords.length := by rw [hD]; dsimp only [d] at h₁; omega
  obtain ⟨shift,hΩ',hf',hvol,hloss,hProj,hclass,hEx,hTrace,hEnergy⟩ :=
    primaryGrafted_fullBlockCosts_jointFrame hn hK t R M hR hscale hd hlarge e he a ha hwidth
      S hS hsum coords hnd hD count J₀ J (A+2*extra) ρ hρ hρ' hτ hτ' hR₀ P m hm
      hcut hJ' h₁ h₂ hY ht hζ.le hbad c hc hc' Ω hΩ hp hf basis
  let scale := radialWeylDensity d*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)
  have hscale₀ : 0 ≤ scale := mul_nonneg
    (mul_nonneg (radialWeylDensity_pos (by dsimp only [d]; omega)).le ENNReal.toReal_nonneg)
    (heatDeficit_bounds (by omega) hΩ hp hf (by positivity)).1.le
  have hKd : K≤d/2 := by
    have hsmall : 2*K≤4*K*(K+3) := by nlinarith [Nat.zero_le (K*K)]
    omega
  refine ⟨shift,hΩ',hf',hvol,hloss,?_,hclass,?_,?_,?_⟩
  · exact hProj.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPbound
      (heatDeficit_bounds (by omega) hΩ hp hf (by positivity)).1.le) (Nat.cast_nonneg _))
  · have htarget : (2:ℝ)^extra*(δ*scale) = ε*scale := by
      dsimp only [δ]
      field_simp
    refine (le_trans ?_ (mul_le_mul_of_nonneg_left
      (hEx.trans (mul_le_mul_of_nonneg_right hδbound hscale₀)) (by positivity : 0≤(2:ℝ)^extra))).trans_eq htarget
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    split
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (primaryExtremePair_weight_le hKd hcount _ _ A extra)
        ENNReal.toReal_nonneg
    · simp
  · exact hTrace.trans (mul_le_mul_of_nonneg_right hTbound hscale₀)
  · exact hEnergy.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hEbound hscale₀) (Nat.cast_nonneg _)))

end HighDimPolya

end
end

/-! ## Primary Supported Operators -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 250000

theorem exists_physicalBlockBasis {d : ℕ} {label : Type} (support : label → Set (Ambient d)) :
    ∃ indices : label → Type, (∀ i,Countable (indices i)) ∧
      Nonempty (∀ i,HilbertBasis (indices i) ℂ (PhysicalShiftBlockSpace support i)) := by
  have h (i : label) : ∃ (s : Set (PhysicalShiftBlockSpace support i)),
      ∃ b : HilbertBasis s ℂ (PhysicalShiftBlockSpace support i), ⇑b = Subtype.val :=
    exists_hilbertBasis ℂ _
  choose s b _ using h
  refine ⟨fun i => ↥(s i),fun i => ?_,⟨b⟩⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact hilbertBasis_countable_of_separable (b i)

section
variable {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ)
  (e : Fin K → Fin d) (ss : List (SourceCellMask K))

local notation "I" => (PrimaryGraftedLeaf coords count J₂ ρ hρ e ss)
local notation "support" => (primaryGraftedOutputSupport coords count J₂ ρ hρ e ss)

def primarySupportInclusion (i : I) :
    PhysicalShiftBlockSpace support i →ₗᵢ[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  zeroExtendL2 (μ := angularFrequencyMeasure d)
    (primaryGraftedOutputSupport_measurable coords count J₂ ρ hρ e ss i)

variable (t R : ℝ) (hRnz : R≠0) (M : ℕ) (width : Fin d → ℝ)
  (hmem : MemLp (fun ξ => Real.sqrt (sourceShiftMajorant ((d:ℝ)/2) t R e M width ξ))
    2 (angularFrequencyMeasure d))
  {Ω : Set (Ambient d)} (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤)
local notation "V" => (primarySupportInclusion coords count J₂ ρ hρ e ss)
local notation "refOp" => (fun i => primaryGraftedReferenceOperator coords count J₂ ρ hρ e ss i t R hRnz M width hmem hΩ hf)

def primarySupportedReference (i : I) := isometricCompression (V i) (refOp i)

theorem primarySupportedReference_properties (i : I) :
    let A := primarySupportedReference coords count J₂ ρ hρ e ss t R hRnz M width hmem hΩ hf i
    IsSelfAdjoint A ∧ extendedTraceNorm A<⊤ := by
  intro A
  let U := primaryCellRefinedTree coords count J₂ ρ hρ e ss
  let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss i
  let B := U.fromOne.program.evaluate.referenceFourierRow
    (fun ξ => Real.sqrt (sourceShiftMajorant ((d:ℝ)/2) t R e M width ξ)) hmem R hRnz e row
  let r := domainPositionData hΩ hf
  have ha : adjoint (refOp i) = refOp i := r.unitRowProduct_adjoint B B
  constructor
  · change IsSelfAdjoint (isometricCompression (V i) (refOp i))
    rw [isSelfAdjoint_iff',isometricCompression,adjoint_comp,adjoint_comp,adjoint_adjoint,ha,comp_assoc]
  · exact (extendedTraceNorm_cross_isometry_le (refOp i) (V i) (V i)).trans_lt
      (r.unitRowProduct_isTraceClass B B)

theorem primarySupportedReference_tail_gap (hK : 0<K) (hR : R^2=(K:ℝ)/2) (he : Function.Injective e)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hw : ∀ i,0≤width i)
    (S : ℝ) (hsum : ∑ i,width i≤S) (hcount : d≤count^2) (hρ' : ρ≤1/200)
    {level : ℝ} (hgap : (6*Real.exp 8)*(primaryTailMajorantConstant t M S*Real.exp (-(d:ℝ)/2))≤(level/2)/2)
    (i : I) (p : PrimaryGlobalLabel) (hc : primaryGlobalLeafCode coords count ρ hρ 0 i.1=some p)
    (htail : p.2.1=count) :
    (6*Real.exp 8)*‖primarySupportedReference coords count J₂ ρ hρ e ss t R hRnz M width hmem hΩ hf i‖≤(level/2)/2 := by
  have h := primaryGraftedTail_reference_selfAdjoint_and_norm_le coords count J₂ ρ hρ e ss i
    t R hRnz M width hmem hΩ hf hK hR he hscale hw S hsum hcount hρ' p hc htail
  exact (mul_le_mul_of_nonneg_left ((norm_isometricCompression_le_operator (V i) (refOp i)).trans h.2)
    (by positivity : 0≤6*Real.exp 8)).trans hgap

end
end HighDimPolya

end
end

/-! ## Joint Count Absorption -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Classical ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

private theorem joint_small_ratio {η : ℝ} (hη : 0<η) (B : ℝ) :
    ∃ n : ℕ, 0<n ∧ ∀ d≥n, B/(d:ℝ) ≤ η := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B/η)
  refine ⟨n+1,by omega,?_⟩
  intro d hd
  have hp : (0:ℝ)<d := Nat.cast_pos.mpr (by omega)
  have hl : B/η ≤ (d:ℝ) := hn.le.trans (by exact_mod_cast (show n≤d by omega))
  rw [div_le_iff₀ hp,mul_comm]
  exact (div_le_iff₀ hη).mp hl

theorem exists_jointGoodAbsorption (N : ℕ) {C F l η : ℝ} (hC : 0≤C) (hF : 0≤F)
    (hl : 0<l) (hη : 0<η) :
    ∃ ε > 0, ∃ cutoff > 0, ∃ d₀ : ℕ, ∀ d≥d₀, ∀ a≤N, ∀ {s level T Q : ℝ},
      0≤ s → l≤level → 0≤T → 0≤Q → T≤F*s → Q≤F*s/(d:ℝ) →
      2*(pairedGoodCountCost a ε cutoff level T Q*C) ≤ η*s := by
  have ht : 0<η/3 := by positivity
  obtain ⟨m,hm,h₁⟩ := joint_small_ratio ht (8*F*C/l)
  let cutoff := (m:ℝ)
  have hc : 0<cutoff := Nat.cast_pos.mpr hm
  obtain ⟨k,hk,h₂⟩ := joint_small_ratio ht (4*(1+cutoff^2)^2*(N:ℝ)^2*F*C/l^2)
  let ε := (k:ℝ)⁻¹
  have he : 0<ε := by unfold ε; positivity
  obtain ⟨d₀,_,h₃⟩ := joint_small_ratio ht (16*F*C/ε/l)
  refine ⟨ε,he,cutoff,hc,d₀,?_⟩
  intro d hd a ha s level T Q hs hlevel hT hQ hTF hQF
  have h := pairedGoodCountCost_le_of_budget_le a he hc hl hlevel hT hQ hTF hQF
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hC) (by norm_num : (0:ℝ)≤2)).trans ?_
  have h₂' : 4*(1+cutoff^2)^2*(a:ℝ)^2*F*C/l^2/(k:ℝ) ≤ η/3 := by
    refine le_trans ?_ (h₂ k le_rfl)
    have hac : (a:ℝ)≤N := by exact_mod_cast ha
    gcongr
  have hu : 8*F*C/l/cutoff + 4*(1+cutoff^2)^2*(a:ℝ)^2*F*C/l^2/(k:ℝ) +
      16*F*C/ε/l/(d:ℝ) ≤ η := by
    have h₁' : 8*F*C/l/cutoff ≤ η/3 := h₁ m le_rfl
    linarith only [h₁',h₂',h₃ d hd]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu hs)
  unfold pairedGoodCountCost ε
  ring

theorem exists_jointExceptionalAbsorption {D l η : ℝ} (hD : 0≤D) (hl : 0<l) (hη : 0<η) :
    ∃ δ > 0, ∀ {s level v : ℝ}, 0≤ s → l≤level → 0≤v → v≤δ*s →
      2*(D/level*v)≤η*s := by
  obtain ⟨m,hm,h⟩ := joint_small_ratio hη (2*D/l)
  refine ⟨(m:ℝ)⁻¹,by positivity,?_⟩
  intro s level v hs hl' hv hv'
  have hc := mul_le_mul (div_le_div_of_nonneg_left hD hl hl') hv' hv (div_nonneg hD hl.le)
  refine (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤2)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h m le_rfl) hs)
  ring

theorem supportedPartitionBlock_exceptional {label : Type*} [Fintype label] {spaces : label → Type*}
    [∀ i, NormedAddCommGroup (spaces i)] [∀ i, InnerProductSpace ℂ (spaces i)]
    [∀ i, CompleteSpace (spaces i)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : ∀ i, spaces i →ₗᵢ[ℂ] H) (D : label → label → H →L[ℂ] H)
    (good : label → label → Prop) (htrace : ∀ i j,IsTraceClass (D i j))
    (d K count : ℕ) (code : label → Option PrimaryGlobalLabel) {A : ℝ} (hA : 0≤A) :
    let L := fun i => primaryGlobalLengthCost d 1 (code i)
    let extreme := fun i => primaryOutputLabelExtreme d K count (code i)
    (∑ i,∑ j,if good i j then 0 else A*primaryJointChargeFactor d K count (code i)*
        (extendedTraceNorm (pairedFiniteBlockEntry (supportedPartitionBlock V D) i j)).toReal) ≤
      A*(∑ i,∑ j,if ¬good i j then (if extreme i ∨ extreme j then (1+(d:ℝ))^1 else 1)*
        (L i+L j)^8*(extendedTraceNorm (D i j)).toReal else 0) := by
  intro L extreme
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : good i j
  · simp [h]
  rw [ite_eq_right h,ite_eq_left h, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  have hp := primaryJointChargeFactor_pair d K count (code i) (code j)
  exact mul_le_mul hp
    (ENNReal.toReal_mono (ne_of_lt (htrace i j)) (supportedPartitionBlock_trace_le V D i j))
    ENNReal.toReal_nonneg ((zero_le_one.trans (primaryJointChargeFactor_basic _ _ _ _)).trans hp)

end HighDimPolya

end
end

/-! ## Primary Joint Loss -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 280000

variable {d K : ℕ} (coords : List (Fin d)) (count J : ℕ) (ρ : ℝ) (hρ : 0<ρ)
  (e : Fin K → Fin d) (ss : List (SourceCellMask K)) (t R : ℝ) (hRnz : R≠0)
  (M : ℕ) (width : Fin d → ℝ)
  (hmem : MemLp (fun ξ => Real.sqrt (sourceShiftMajorant ((d:ℝ)/2) t R e M width ξ))
    2 (angularFrequencyMeasure d))
  {Ω : Set (Ambient d)} (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤)

local notation "I" => (PrimaryGraftedLeaf coords count J ρ hρ e ss)
local notation "supp" => (primaryGraftedOutputSupport coords count J ρ hρ e ss)
local notation "incl" => (primarySupportInclusion coords count J ρ hρ e ss)
local notation "tree" => (primaryCellRefinedTree coords count J ρ hρ e ss)
local notation "row" => (primaryCellOutputEquiv coords count J ρ hρ e ss)
local notation "root" => (fun ξ => Real.sqrt (sourceShiftMajorant ((d:ℝ)/2) t R e M width ξ))

def primaryJointEntry (i j : I) :=
  (tree).fromOne.program.evaluate.signedBlock (domainPositionData hΩ hf) root hmem R hRnz e (row i) (row j)

local notation "entries" => (primaryJointEntry coords count J ρ hρ e ss t R hRnz M width hmem hΩ hf)

theorem primaryJointEntry_adjoint (i j : I) : adjoint (entries i j) = entries j i :=
  (tree).fromOne.program.evaluate.signedBlock_adjoint (domainPositionData hΩ hf) root hmem R hRnz e (row i) (row j)

def primaryActualJointLoss (hw : ∀ i,0≤width i) (hM : 2≤M)
    {threshold : ℝ} (ht : 0<threshold) (sign inclusive : Bool) (level : ℝ) (p : Ambient d × ℝ) : ℝ :=
  let ref := primarySupportedReference coords count J ρ hρ e ss t R hRnz M width hmem hΩ hf
  let base := pairedFiniteBlockDiagonal ref
  let op := supportedPartitionBlock incl entries
  let weight := physicalParamFullBlockWeight supp ((d:ℝ)/2) t R ht e hM width hw
    (physicalCenterRealGamma d sign p.2) p.1
  |(pairedCompactCountAbove inclusive (pairedWeightedOperator weight (base+op)) level:ℝ) -
      pairedCompactCountAbove inclusive (pairedWeightedOperator weight base) level|

end HighDimPolya

end
end

/-! ## Quantum Partition Signed Loss -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000
set_option maxRecDepth 5000

namespace IntegrableQuantumSymbol
variable {d K : ℕ} (q : IntegrableQuantumSymbol d) (Ω : Set (Ambient d))
  [IsFiniteMeasure (volume.restrict Ω)] (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)

def unitFactor := rankOneMultiplierFactor Ω (gradientLiftDirection R e)
  (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e)
  (fun _ => 1) q.val measurable_const (by intro ξ; norm_num) q.meas q.nonneg q.integrable

def unitCount (level : ℝ) : ℝ :=
  let A := q.unitFactor Ω R hR e
  compactInclusiveCount ((adjoint A).comp A) level

def unitRelative (level : ℝ) : ℝ := q.unitCount Ω R hR e level - q.freeCount Ω (fun _ => 1) level
end IntegrableQuantumSymbol

namespace FlatCutTree
variable {d K : ℕ} (T : FlatCutTree d) (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
  (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (q : IntegrableQuantumSymbol d)

def signedRelative (level : ℝ) : ℝ :=
  let S := T.fromOne.program.evaluate
  (∑ i,S.sideRelative Ω R hR e q false i level) -
    ∑ j : T.Node,S.sideRelative Ω R hR e q true (T.runInput .initial () j) level

theorem unit_sideWeight : T.fromOne.program.evaluate.sideWeight true (T.fromOne.embed ()) = fun _ => 1 := by
  funext ξ
  exact T.run_input_old .initial () () ξ

theorem signedRelative_balance {level : ℝ} (hl : 0<level) :
    let S := T.fromOne.program.evaluate
    (∑ i,S.sideCount Ω R hR e q true i level) - (∑ i,S.sideCount Ω R hR e q false i level) =
      q.unitRelative Ω R hR e level - T.signedRelative Ω R hR e q level := by
  intro S
  have he : S.sideRelative Ω R hR e q true (T.fromOne.embed ()) level = q.unitRelative Ω R hR e level := by
    unfold FlatPartitionSystem.sideRelative FlatPartitionSystem.sideCount FlatPartitionSystem.partitionQuantumFactor
      IntegrableQuantumSymbol.unitRelative IntegrableQuantumSymbol.unitCount IntegrableQuantumSymbol.unitFactor
    simp only [S,T.unit_sideWeight]
  rw [← S.sideRelative_balance Ω R hR e q hl,
    T.fromOne_input_sum (fun i => S.sideRelative Ω R hR e q true i level),he]
  unfold signedRelative
  dsimp only [S]
  ring

end FlatCutTree

section
variable {d K : ℕ} (coords : List (Fin d)) (count J : ℕ) (ρ : ℝ) (hρ : 0<ρ)
  (e : Fin K → Fin d) (ss : List (SourceCellMask K)) (t R : ℝ) (hR : R≠0)
  (M : ℕ) (width : Fin d → ℝ)
  (hmem : MemLp (fun ξ => Real.sqrt (sourceShiftMajorant ((d:ℝ)/2) t R e M width ξ))
    2 (angularFrequencyMeasure d))
  {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)] (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤)
  (hw : ∀ i,0≤width i) (hM : 2≤M)
  {threshold : ℝ} (ht : 0<threshold) (sign : Bool) (p : Ambient d × ℝ)
  (hscale : 2≤R^2*profileRatio t) (he : Function.Injective e)

theorem primaryActualJointLoss_eq_signed
    (hg : |physicalCenterRealGamma d sign p.2| * (1+4/threshold)≤1/2)
    (hr : p.1∈allowedFrequencyShifts width) {level : ℝ} (hl : 0<level) :
    let q := physicalQuantumSymbol ((d:ℝ)/2) t R hscale e he p.1 ht (physicalCenterRealGamma d sign p.2) hg
    let T := primaryCellRefinedTree coords count J ρ hρ e ss
    primaryActualJointLoss coords count J ρ hρ e ss t R hR M width hmem hΩ hf hw hM ht sign true level p =
      |q.unitRelative Ω R hR e level - T.signedRelative Ω R hR e q level| := by
  intro q T
  let S := T.fromOne.program.evaluate
  let row := primaryCellOutputEquiv coords count J ρ hρ e ss
  let s := primaryGraftedOutputSupport coords count J ρ hρ e ss
  let hs := primaryGraftedOutputSupport_measurable coords count J ρ hρ e ss
  have hout (i) (ξ) (h : ξ∉s i) : S.output ξ (row i)=0 := not_ne_iff.mp h
  let V := primarySupportInclusion coords count J ρ hρ e ss
  let b := fun ξ => Real.sqrt (sourceShiftMajorant ((d:ℝ)/2) t R e M width ξ)
  let U := physicalParamFullBlockWeight s ((d:ℝ)/2) t R ht e hM width hw (physicalCenterRealGamma d sign p.2) p.1
  let ref := primarySupportedReference coords count J ρ hρ e ss t R hR M width hmem hΩ hf
  let base := pairedFiniteBlockDiagonal ref
  let op := supportedPartitionBlock V
    (primaryJointEntry coords count J ρ hρ e ss t R hR M width hmem hΩ hf)
  let factor := fun side => supportedRowFactor (ι := FlatPartitionIndex T.fromOne.length)
    (n := K+1) Ω V (fun i => S.gramRow R hR e b hmem side (row i))
  have hmain : (factor true).comp (adjoint (factor true)) = base+op :=
    rotatedRowFactor_gram S row hΩ hf V b hmem R hR e
  have href : (factor false).comp (adjoint (factor false)) = base :=
    referenceRowFactor_gram S row hΩ hf V b hmem R hR e
  have hc (side : Bool) : (compactInclusiveCount
      (pairedWeightedOperator U ((factor side).comp (adjoint (factor side)))) level:ℝ) =
      ∑ i,S.sideCount Ω R hR e q side i level := by
    have h := physicalWeightedGram_count ((d:ℝ)/2) t R hscale e he p.1 ht _ hg hR hM width hw hr hmem
      S Ω row s hs hout side hl
    exact (congrArg (Nat.cast : ℕ → ℝ) h).trans (Nat.cast_sum _ _)
  change |(compactInclusiveCount (pairedWeightedOperator U (base+op)) level:ℝ) -
    compactInclusiveCount (pairedWeightedOperator U base) level| = _
  have ha := hc true
  have hb := hc false
  rw [hmain] at ha
  rw [href] at hb
  rw [ha,hb,T.signedRelative_balance Ω R hR e q hl]
end

end HighDimPolya

end
end

/-! ## Quantum Unit Bracket -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

namespace IntegrableQuantumSymbol
variable {d K : ℕ} (q : IntegrableQuantumSymbol d) (Ω : Set (Ambient d))
  [IsFiniteMeasure (volume.restrict Ω)] (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)

theorem unitFactor_compact : IsCompactOperator (q.unitFactor Ω R hR e) :=
  rankOneMultiplierFactor_isCompactOperator Ω (gradientLiftDirection R e)
    (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e)
    (fun _ => 1) q.val measurable_const (by intro ξ; norm_num) q.meas q.nonneg q.integrable

theorem unitFactor_coeFn (v : VectorDomainL2 Ω (K+1)) :
    (q.unitFactor Ω R hR e v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ =>
      (Real.sqrt (q.val ξ):ℂ)*partitionAmplitude Ω R e v ξ := by
  simpa only [one_mul] using! rankOneMultiplierFactor_coeFn Ω (gradientLiftDirection R e)
    (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e)
    (fun _ => 1) q.val measurable_const (by intro ξ; norm_num) q.meas q.nonneg q.integrable v

theorem unitCount_mono (q' : IntegrableQuantumSymbol d) (h : ∀ ξ,q.val ξ≤q'.val ξ)
    {level : ℝ} (hl : 0<level) :
    q.unitCount Ω R hR e level ≤ q'.unitCount Ω R hR e level := by
  let A := q.unitFactor Ω R hR e
  let B := q'.unitFactor Ω R hR e
  have hnorm (v : VectorDomainL2 Ω (K+1)) : ‖A v‖≤‖B v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [q.unitFactor_coeFn Ω R hR e v,q'.unitFactor_coeFn Ω R hR e v] with ξ ha hb
    change ‖q.unitFactor Ω R hR e v ξ‖≤‖q'.unitFactor Ω R hR e v ξ‖
    rw [ha,hb,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (h ξ)) (norm_nonneg _)
  have hcA : IsCompactOperator ((adjoint A).comp A) := (q.unitFactor_compact Ω R hR e).clm_comp (adjoint A)
  have hcB : IsCompactOperator ((adjoint B).comp B) := (q'.unitFactor_compact Ω R hR e).clm_comp (adjoint B)
  obtain ⟨V,hV,hd,hv⟩ := exists_pairedCompactCountAbove_trial true _ hcA
    (isPositive_adjoint_comp_self A).isSelfAdjoint hl
  refine Nat.cast_le.mpr (hd ▸ ?_ : pairedCompactCountAbove true ((adjoint A).comp A) level ≤
      pairedCompactCountAbove true ((adjoint B).comp B) level)
  apply finrank_le_pairedCompactCountAbove true _ hcB (isPositive_adjoint_comp_self B).isSelfAdjoint hl V
  intro v hm hn
  have h1 : level*‖v‖^2≤(⟪(adjoint A).comp A v,v⟫_ℂ).re := hv v hm hn
  change level*‖v‖^2≤(⟪(adjoint B).comp B v,v⟫_ℂ).re
  rw [comp_apply,adjoint_inner_left,← RCLike.re_eq_complex_re,inner_self_eq_norm_sq] at h1 ⊢
  exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (hnorm v) _)

end IntegrableQuantumSymbol

variable {d K : ℕ} (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
  (E t R : ℝ) (hR : R≠0) (hscale : 2≤R^2*profileRatio t)
  (e : Fin K → Fin d) (he : Function.Injective e) (r : Ambient d)
  {l : ℝ} (hl : 0<l) (γ : ℝ) (hg : |γ| *(1+4/l)≤1/2)

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem physicalQuantum_free_unit :
    (physicalQuantumSymbol E t R hscale e he r hl γ hg).freeCount Ω (fun _ => 1) l =
    (trialQuantumSymbol E t R hscale e he r).freeCount Ω (fun _ => 1) l := by
  unfold IntegrableQuantumSymbol.freeCount
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  let B : {x : ℝ // 0<x} := ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩
  have hh : |γ| *(1+4/l)/(1+B.val)<1 :=
    (div_le_self (by positivity) (by linarith [B.property] : 1≤1+B.val)).trans_lt
      (hg.trans_lt (by norm_num))
  have h := (realCorrectedProfile_threshold hl (liftedTrialSymbol_pos E t R e r ξ).le B γ hh).2.1
  simp only [IntegrableQuantumSymbol.freeIndicator,one_pow,mul_one]
  exact if_congr h rfl rfl

theorem physicalQuantum_unit_bracket :
    let q := trialQuantumSymbol E t R hscale e he r
    let Q := physicalQuantumSymbol E t R hscale e he r hl γ hg
    (0≤γ → q.unitRelative Ω R hR e l ≤ Q.unitRelative Ω R hR e l) ∧
    (γ≤0 → Q.unitRelative Ω R hR e l ≤ q.unitRelative Ω R hR e l) := by
  intro q Q
  have hfree : Q.freeCount Ω (fun _ => 1) l = q.freeCount Ω (fun _ => 1) l :=
    physicalQuantum_free_unit Ω E t R hscale e he r hl γ hg
  unfold IntegrableQuantumSymbol.unitRelative
  rw [hfree]
  have horder (ξ : Ambient d) := realCorrectedProfile_order (l := l) (γ := γ)
    (liftedTrialSymbol_pos E t R e r ξ).le ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩
  exact ⟨fun h => sub_le_sub_right (q.unitCount_mono Ω R hR e Q (fun ξ => (horder ξ).1 h) hl) _,
    fun h => sub_le_sub_right (Q.unitCount_mono Ω R hR e q (fun ξ => (horder ξ).2 h) hl) _⟩

end HighDimPolya

end
end

/-! ## Quantum Trial Lower -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {d K : ℕ} {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
  (ho : IsOpen Ω) (hf : volume Ω<⊤) {E : ℝ} (hE : 0<E)
  (t R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (he : Function.Injective e)
  (hscale : 2≤R^2*profileRatio t) (r : Ambient d)

theorem trialQuantum_unitRelative {l : ℝ} (hl : 0<l) :
    (trialQuantumSymbol E t R hscale e he r).unitRelative Ω R hR e l =
      (compactInclusiveCount (shiftedTrialScalarCompression Ω E t R hR e he hscale r) l:ℝ) -
      realVolume Ω * (∫ ξ, {η | l ≤ liftedTrialSymbol E t R e r η}.indicator
        (fun _ => (1 : ℝ)) ξ ∂angularFrequencyMeasure d) := by
  unfold IntegrableQuantumSymbol.unitRelative IntegrableQuantumSymbol.unitCount
  dsimp only
  rw [compactInclusiveCount_adjoint_products _ (IntegrableQuantumSymbol.unitFactor_compact _ _ _ _ _) hl]
  congr 1
  unfold IntegrableQuantumSymbol.freeCount
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  simp [IntegrableQuantumSymbol.freeIndicator,trialQuantumSymbol,Set.indicator]

include hE in
theorem quantumTrial_lower :
    (realDirichletCount ho hf E:ℝ)-weylTerm Ω E ≤
      (trialQuantumSymbol E t R hscale e he r).unitRelative Ω R hR e (profile t) := by
  rw [trialQuantum_unitRelative t R hR e he hscale r (profile_pos t)]
  exact shiftedTrial_relative_count_bound ho hf hE t R hR e he hscale r

end HighDimPolya

end
end
