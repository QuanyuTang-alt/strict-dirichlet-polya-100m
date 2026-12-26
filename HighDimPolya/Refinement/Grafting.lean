/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Refinement.Rough
import Mathlib.Tactic

/-! # Grafted rows and diagonal transitions -/

/-! ## Primary Grafted Root Mass -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3750000

lemma FlatPartitionSystem.sourceOutputMass_integrable {d K : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (P : FlatPartitionSystem d ι) (t R : ℝ) (M : ℕ)
    (e : Fin K → Fin d) (a : Fin d → ℝ) (ha : ∀ i,0≤a i)
    (hΓ : Integrable (sourceShiftMajorant ((d:ℝ)/2) t R e M a) (angularFrequencyMeasure d)) (i : ι) :
    Integrable (fun ξ => (P.output ξ i)^2*sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ)
      (angularFrequencyMeasure d) := by
  let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
  have hΓ₀ (ξ : Ambient d) : 0≤Γ ξ := sourceShiftMajorant_nonneg _ _ _ _ _ _ ha ξ
  apply hΓ.mono' (((P.output_measurable i).pow_const 2).mul
    (continuous_sourceShiftMajorant ((d:ℝ)/2) t R e M a ha).measurable).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ξ => by
    have h := P.output_bounds ξ i
    change ‖(P.output ξ i)^2*Γ ξ‖≤Γ ξ
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hΓ₀ ξ))]
    exact mul_le_of_le_one_left (hΓ₀ ξ) ((pow_le_pow_left₀ h.1 h.2 2).trans_eq (one_pow _))

theorem FlatCutTree.graftOutputEquiv_sourceMass_le_parent {d K : ℕ}
    (T : FlatCutTree d) (G : T.Leaf → FlatCutTree d) (i : T.Leaf) (j : (G i).Leaf)
    (t R : ℝ) (M : ℕ) (e : Fin K → Fin d) (a : Fin d → ℝ) (ha : ∀ l,0≤a l)
    (hΓ : Integrable (sourceShiftMajorant ((d:ℝ)/2) t R e M a) (angularFrequencyMeasure d)) :
    (T.bind G).fromOne.program.evaluate.sourceOutputMass t R M e a (T.graftOutputEquiv G ⟨i,j⟩)≤
      T.fromOne.program.evaluate.sourceOutputMass t R M e a (T.fromOne.leaves i) := by
  let U := T.bind G
  let Q := U.fromOne.program.evaluate
  let P := T.fromOne.program.evaluate
  unfold FlatPartitionSystem.sourceOutputMass
  apply integral_mono (Q.sourceOutputMass_integrable t R M e a ha hΓ _)
    (P.sourceOutputMass_integrable t R M e a ha hΓ _)
  intro ξ
  change ((T.bind G).fromOne.program.evaluate.output ξ (T.graftOutputEquiv G ⟨i,j⟩))^2*
    sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ≤_
  rw [T.graftOutputEquiv_weight G i j]
  have hw := (G i).fromOne.program.evaluate.output_bounds ξ ((G i).fromOne.leaves j)
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha ξ)
  exact mul_le_of_le_one_right (sq_nonneg _) ((pow_le_pow_left₀ hw.1 hw.2 2).trans_eq (one_pow _))

lemma primaryCellGraft_leaf_card_le {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (SourceCellMask K))
    (i : (primaryGlobalFlatTree coords count ρ hρ).Leaf) :
    Fintype.card (primaryCellGraft coords count J₂ ρ hρ e ss i).Leaf ≤ ss.length+1 := by
  let cardLeaf := fun (Q : FlatCutTree d) => Fintype.card Q.Leaf
  change cardLeaf (primaryCellGraft coords count J₂ ρ hρ e ss i)≤_
  unfold primaryCellGraft
  split
  · dsimp only [cardLeaf]
    exact (Fintype.card_congr (SourceCellMask.leafEquiv e ss)).symm.trans_le (by simp)
  · change Fintype.card Unit≤_
    simp

lemma primaryCellGraft_leaf_card_of_not_selected {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (SourceCellMask K))
    (i : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (hi : ¬primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i)) :
    Fintype.card (primaryCellGraft coords count J₂ ρ hρ e ss i).Leaf=1 := by
  let cardLeaf := fun (Q : FlatCutTree d) => Fintype.card Q.Leaf
  change cardLeaf (primaryCellGraft coords count J₂ ρ hρ e ss i)=_
  rw [show primaryCellGraft coords count J₂ ρ hρ e ss i=FlatCutTree.leaf by
    simp [primaryCellGraft,hi]]
  exact Fintype.card_unit

abbrev PrimaryGraftedLeaf {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (SourceCellMask K)) :=
  Σ i : (primaryGlobalFlatTree coords count ρ hρ).Leaf,
    (primaryCellGraft coords count J₂ ρ hρ e ss i).Leaf

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hD : coords.length=(n+K)+1)
  (count J₂ A : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (ss : List (SourceCellMask K))

local notation "d" => ((n+K)+1)
local notation "T" => primaryGlobalFlatTree coords count ρ hρ
local notation "G" => primaryCellGraft coords count J₂ ρ hρ e ss
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e ss
local notation "label" => primaryGlobalLeafCode coords count ρ hρ 0

include hn hK hR hscale hd he ha hS hsum hnd hD hρ' in
theorem primaryGrafted_weighted_root_mass_bounds
    (pick : Option PrimaryGlobalLabel → Prop) (b : ℝ) (m : ℕ)
    (hpick : ∀ p,pick (some p) →
      b≤((min p.1.1 (primaryRetainedPrefixCap d):ℕ):ℝ)+(p.2.1:ℝ)^2)
    (hcard : ∀ i : (T).Leaf,pick (label i) → Fintype.card (G i).Leaf ≤ m) :
    let Q := (U).fromOne.program.evaluate
    let W := fun i : I => primaryGlobalLengthCost d A (label i.1)*
      Real.sqrt (Q.sourceOutputMass t R M e a (primaryCellOutputEquiv coords count J₂ ρ hρ e ss i))
    let B := Real.sqrt (2*radialWeylDensity d*primaryShiftMajorantSliceConstant t M S)
    (∑ i : I,W i)≤((ss.length+1:ℕ):ℝ)*B*primaryGlobalMassSumBound A d ∧
    (∑ i : I,if pick (label i.1) then W i else 0)≤
      (m:ℝ)*B*primaryGlobalSelectedMassBound A d b := by
  dsimp only
  let Q := (U).fromOne.program.evaluate
  let W := fun i : I => primaryGlobalLengthCost d A (label i.1)*
    Real.sqrt (Q.sourceOutputMass t R M e a (primaryCellOutputEquiv coords count J₂ ρ hρ e ss i))
  let W₀ := fun i : (T).Leaf => primaryGlobalLengthCost d A (label i)*
    Real.sqrt ((T).fromOne.program.evaluate.sourceOutputMass t R M e a ((T).fromOne.leaves i))
  let B := Real.sqrt (2*radialWeylDensity d*primaryShiftMajorantSliceConstant t M S)
  have hd' : 4*K*(K+2)≤d := by nlinarith only [hd,Nat.zero_le K]
  have hΓ := (angular_sourceShiftMajorant_mass hK t R M hR hscale hd' e he a ha S hS hsum).1
  have hW₀ (i : (T).Leaf) : 0≤W₀ i :=
    mul_nonneg (primaryGlobalLengthCost_nonneg _ _ _) (Real.sqrt_nonneg _)
  have hW (i : I) : W i≤W₀ i.1 := by
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((T).graftOutputEquiv_sourceMass_le_parent G i.1 i.2 t R M e a ha hΓ))
      (primaryGlobalLengthCost_nonneg _ _ _)
  have hpLabel (i : (T).Leaf) :
      primaryGlobalOutputLabel coords count ρ hρ ((T).outputEquiv i)=label i := by
    change label ((T).outputEquiv.symm ((T).outputEquiv i))=_
    rw [Equiv.symm_apply_apply]
  have ho (i : (T).Leaf) : (T).outputEquiv i=(T).fromOne.leaves i := rfl
  have hfull := primaryGlobalActualOutput_sqrt_mass_sum hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hD count A ρ hρ hρ'
  dsimp only at hfull
  rw [←(T).outputEquiv.sum_comp
    (fun i => primaryGlobalLengthCost d A (primaryGlobalOutputLabel coords count ρ hρ i)*
      Real.sqrt ((T).fromOne.program.evaluate.sourceOutputMass t R M e a i))] at hfull
  have hfull' : (∑ i : (T).Leaf,W₀ i)≤B*primaryGlobalMassSumBound A d := by
    simp only [hpLabel] at hfull
    simpa only [ho,W₀,B] using hfull
  constructor
  · change (∑ i : I,W i)≤_
    rw [Fintype.sum_sigma]
    have hsum : (∑ i : (T).Leaf,∑ j : (G i).Leaf,W ⟨i,j⟩)≤
        ∑ i : (T).Leaf,((ss.length+1:ℕ):ℝ)*W₀ i := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _ : (G i).Leaf,W₀ i := Finset.sum_le_sum (fun j _ => hW ⟨i,j⟩)
        _ = (Fintype.card (G i).Leaf:ℝ)*W₀ i := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        _ ≤ _ := by
          have hc : (Fintype.card (G i).Leaf:ℝ)≤((ss.length+1:ℕ):ℝ) := by
            exact_mod_cast primaryCellGraft_leaf_card_le coords count J₂ ρ hρ e ss i
          exact mul_le_mul_of_nonneg_right hc (hW₀ i)
    apply hsum.trans
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hfull' (by positivity)).trans_eq (by ring)
  · let F := fun i : FlatPartitionIndex (T).fromOne.length =>
      if pick (primaryGlobalOutputLabel coords count ρ hρ i) then
        primaryGlobalLengthCost d A (primaryGlobalOutputLabel coords count ρ hρ i)*
          Real.sqrt ((T).fromOne.program.evaluate.sourceOutputMass t R M e a i) else 0
    have ht : (∑ i,F i)≤B*primaryGlobalSelectedMassBound A d b :=
      primaryGlobalActualOutput_selected_sqrt_mass_sum hn hK t R M hR hscale hd e he a ha
        S hS hsum coords hnd hD count A ρ hρ hρ' pick b hpick
    have ht' : (∑ i : (T).Leaf,if pick (label i) then W₀ i else 0)≤
        B*primaryGlobalSelectedMassBound A d b := by
      have hh := (T).outputEquiv.sum_comp F
      apply le_trans _ (hh.le.trans ht)
      apply Finset.sum_le_sum
      intro i _
      simp only [F,hpLabel,W₀]; exact le_rfl
    change (∑ i : I,if pick (label i.1) then W i else 0)≤_
    rw [Fintype.sum_sigma]
    have hbound :
        (∑ i : (T).Leaf,∑ j : (G i).Leaf,if pick (label i) then W ⟨i,j⟩ else 0)≤
          ∑ i : (T).Leaf,(m:ℝ)*(if pick (label i) then W₀ i else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : pick (label i)
      · simp only [ite_eq_left hi]
        calc
          _ ≤ ∑ _ : (G i).Leaf,W₀ i := Finset.sum_le_sum (fun j _ => hW ⟨i,j⟩)
          _ = (Fintype.card (G i).Leaf:ℝ)*W₀ i := by
            simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i hi) (hW₀ i)
      · simp [hi]
    apply hbound.trans
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg m)).trans_eq (by ring)

end
end HighDimPolya

end
end

/-! ## Primary Selected Rough Cost -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Filter
open scoped Real Classical ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem primaryGlobalActualRough_selected_sum {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hD : coords.length=(n+K)+1)
    (count A : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hpos : 0<volume Ω) (hf : volume Ω<⊤)
    (pick : Option PrimaryGlobalLabel → Prop) (b : ℝ)
    (hpick : ∀ p,pick (some p) →
      b≤((min p.1.1 (primaryRetainedPrefixCap ((n+K)+1)):ℕ):ℝ)+(p.2.1:ℝ)^2) :
    let d := (n+K)+1
    let T := primaryGlobalFlatTree coords count ρ hρ
    let label := primaryGlobalOutputLabel coords count ρ hρ
    let L := fun i => primaryGlobalLengthCost d 1 (label i)
    let D := fun i k => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      T.fromOne.program (actualRoughPositionData hs hf) i k
    (∀ i k,IsTraceClass (D i k)) ∧
    (∑ i,∑ k,if pick (label i) ∨ pick (label k) then
      (L i+L k)^A*(extendedTraceNorm (D i k)).toReal else 0)≤
      ((2:ℝ)^(A+1)*32*primaryShiftMajorantSliceConstant t M S*
        primaryGlobalSelectedMassBound A d b*primaryGlobalMassSumBound A d)*
        (realVolume Ω*heatDeficit Ω ((d:ℝ)/2)*radialWeylDensity d) := by
  dsimp only
  let d := (n+K)+1
  let T := primaryGlobalFlatTree coords count ρ hρ
  let P := T.fromOne.program.evaluate
  let ι := FlatPartitionIndex T.fromOne.length
  let label := primaryGlobalOutputLabel coords count ρ hρ
  let L := fun i => primaryGlobalLengthCost d 1 (label i)
  let select := fun i => pick (label i)
  let D := fun i k => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
    T.fromOne.program (actualRoughPositionData hs hf) i k
  let m := fun i => Real.sqrt (P.sourceOutputMass t R M e a i)
  let H := realVolume Ω*heatDeficit Ω ((d:ℝ)/2)
  let w := radialWeylDensity d
  let C := primaryShiftMajorantSliceConstant t M S
  let scale := Real.sqrt (2*w*C)
  have hH : 0≤H := mul_nonneg ENNReal.toReal_nonneg
    (heatDeficit_bounds (show 0<d by dsimp [d]; omega) hs hpos hf
      (show 0<(d:ℝ)/2 by dsimp [d]; positivity)).1.le
  have hw : 0≤w := (radialWeylDensity_pos (d := d) (by dsimp [d]; omega)).le
  have hC : 0≤C := primaryShiftMajorantSliceConstant_nonneg t M S
  have hrough (i k : ι) : extendedTraceNorm (D i k)≤ENNReal.ofReal (16*H*m i*m k) := by
    have hh := P.roughBlock_traceNorm_le (by omega) hs hpos hf
      _ (sourceShiftMajorantSqrtReal_memLp hK t R M hR hscale hd e he a ha S hS hsum)
      R (primaryBlock_radius_ne_zero hK R hR) e i k
    change extendedTraceNorm (P.roughBlock hs hf _ _ R (primaryBlock_radius_ne_zero hK R hR) e i k)≤_
    simpa only [sourceOutput_sqrt_mass P t R M e a ha,FlatPartitionSystem.sourceOutputMass,
      H,m,d,mul_assoc] using hh
  refine ⟨fun i k => (hrough i k).trans_lt ENNReal.ofReal_lt_top,?_⟩
  have hreal (i k : ι) : (extendedTraceNorm (D i k)).toReal≤(16*H)*m i*m k := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrough i k)
    rwa [ENNReal.toReal_ofReal (by dsimp [m]; positivity)] at hh
  have hsumCost := primaryRough_meeting_sum select A L m
    (fun i k => (extendedTraceNorm (D i k)).toReal) (16*H)
    (fun i => primaryGlobalLengthCost_one_le d (label i))
    (fun _ => Real.sqrt_nonneg _) (by positivity) (fun _ _ => ENNReal.toReal_nonneg) hreal
  simp only [L,primaryGlobalLengthCost_pow] at hsumCost
  apply hsumCost.trans
  let partialMass := ∑ i,if select i then primaryGlobalLengthCost d A (label i)*m i else 0
  let totalMass := ∑ i,primaryGlobalLengthCost d A (label i)*m i
  have hpartial : partialMass ≤ scale*primaryGlobalSelectedMassBound A d b :=
    primaryGlobalActualOutput_selected_sqrt_mass_sum hn hK t R M hR hscale hd e he a ha
      S hS hsum coords hnd hD count A ρ hρ hρ' pick b hpick
  have hfull : totalMass ≤ scale*primaryGlobalMassSumBound A d :=
    primaryGlobalActualOutput_sqrt_mass_sum hn hK t R M hR hscale hd e he a ha
      S hS hsum coords hnd hD count A ρ hρ hρ'
  have hfull_nonneg : 0≤totalMass :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (primaryGlobalLengthCost_nonneg _ _ _) (Real.sqrt_nonneg _))
  have hpartial_nonneg : 0≤partialMass := Finset.sum_nonneg (fun i _ => by
    split
    · exact mul_nonneg (primaryGlobalLengthCost_nonneg _ _ _) (Real.sqrt_nonneg _)
    · exact le_rfl)
  let factor := (2:ℝ)^(A+1)*(16*H)
  have hfactor : 0≤factor := by dsimp [factor]; positivity
  have hscale_sq : scale^2=2*w*C := Real.sq_sqrt (by positivity)
  calc
    factor*partialMass*totalMass ≤ factor*((scale*primaryGlobalSelectedMassBound A d b)*
        (scale*primaryGlobalMassSumBound A d)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hpartial hfull hfull_nonneg (hpartial_nonneg.trans hpartial)) hfactor
    _ = _ := by
      change _ = ((2:ℝ)^(A+1)*32*C*primaryGlobalSelectedMassBound A d b*
        primaryGlobalMassSumBound A d)*(H*w)
      linear_combination (factor*primaryGlobalSelectedMassBound A d b*
        primaryGlobalMassSumBound A d)*hscale_sq

theorem primaryGlobalActualRough_extreme_small (t : ℝ) (M A B : ℕ) (S : ℝ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ d₀ : ℕ,∀ (n K : ℕ) (_hn : 0<n) (hK : 1≤K) (R : ℝ)
      (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
      (hd : 4*K*(K+3)≤(n+K)+1),d₀≤(n+K)+1 →
      ∀ (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
      (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
      (hS : 0<S) (hsum : ∑ k,a k≤S)
      (coords : List (Fin ((n+K)+1))) (_hnd : coords.Nodup) (_hD : coords.length=(n+K)+1)
      (count : ℕ), (n+K)+1≤count^2 →
      ∀ (ρ : ℝ) (hρ : 0<ρ),ρ<1/200 →
      ∀ (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω)
      (_hpos : 0<volume Ω) (hf : volume Ω<⊤),
      let d := (n+K)+1
      let T := primaryGlobalFlatTree coords count ρ hρ
      let label := primaryGlobalOutputLabel coords count ρ hρ
      let L := fun i => primaryGlobalLengthCost d 1 (label i)
      let pick := primaryOutputLabelExtreme d K count
      let D := fun i k => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
        T.fromOne.program (actualRoughPositionData hs hf) i k
      (1+(d:ℝ))^B*(∑ i,∑ k,if pick (label i) ∨ pick (label k) then
        (L i+L k)^A*(extendedTraceNorm (D i k)).toReal else 0)≤
        ε*(realVolume Ω*heatDeficit Ω ((d:ℝ)/2)*radialWeylDensity d) := by
  let C := primaryShiftMajorantSliceConstant t M S
  let coeff := fun d : ℕ => (2:ℝ)^(A+1)*32*C*
    ((1+(d:ℝ))^B*primaryGlobalSelectedMassBound A d ((d:ℝ)/8))*primaryGlobalMassSumBound A d
  have hlim : Tendsto coeff atTop (𝓝 0) := by
    have h := ((primaryGlobalSelectedMassBound_extreme_tendsto A B).const_mul
      ((2:ℝ)^(A+1)*32*C)).mul (primaryGlobalMassSumBound_tendsto A)
    simpa only [coeff,mul_zero,zero_mul] using h
  obtain ⟨d₁,h₁⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  refine ⟨max d₁ 32,?_⟩
  intro n K hn hK R hR hscale hd hdim e he a ha hS hsum coords hnd hD count hcount
    ρ hρ hρ' Ω hs hpos hf
  dsimp only
  let d := (n+K)+1
  have hd₁ : d₁≤d := (le_max_left _ _).trans hdim
  have hd₂ : 32≤d := (le_max_right _ _).trans hdim
  have hKd : K≤d/2 := by
    have hgeom : 2*K≤4*K*(K+3) := by nlinarith [Nat.zero_le (K*K)]
    dsimp [d]
    omega
  have hactual := (primaryGlobalActualRough_selected_sum hn hK t R M hR hscale hd e he a ha S hS
    hsum coords hnd hD count A ρ hρ hρ' Ω hs hpos hf (primaryOutputLabelExtreme d K count)
    ((d:ℝ)/8) (primaryOutputLabelExtreme_decay hd₂ hKd hcount)).2
  let normalization := realVolume Ω*heatDeficit Ω ((d:ℝ)/2)*radialWeylDensity d
  have hnorm : 0≤normalization := mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (heatDeficit_bounds (show 0<d by dsimp [d]; omega) hs hpos hf
      (show 0<(d:ℝ)/2 by dsimp [d]; positivity)).1.le)
    (radialWeylDensity_pos (d := d) (by dsimp [d]; omega)).le
  have hscaled := mul_le_mul_of_nonneg_left hactual (show 0≤(1+(d:ℝ))^B by positivity)
  apply hscaled.trans
  calc
    _ = coeff d*normalization := by
      simp only [coeff,normalization,C,d]
      ring
    _ ≤ ε*normalization := mul_le_mul_of_nonneg_right (h₁ d hd₁).le hnorm

def primarySourceCutCount (d : ℕ) : ℕ := ⌈2*Real.sqrt (d:ℝ)⌉₊

lemma primarySourceCutCount_sq_ge (d : ℕ) : d≤(primarySourceCutCount d)^2 := by
  have hd : (0:ℝ)≤d := Nat.cast_nonneg _
  have hroot := Real.sqrt_nonneg (d:ℝ)
  have hceil : 2*Real.sqrt (d:ℝ)≤(primarySourceCutCount d:ℝ) := Nat.le_ceil _
  have hl : Real.sqrt (d:ℝ)≤(primarySourceCutCount d:ℝ) := by linarith only [hceil,hroot]
  have hp := (Real.sq_sqrt hd).symm.trans_le (pow_le_pow_left₀ hroot hl 2)
  exact_mod_cast hp

theorem primaryGlobalRough_tail_scalar_small (t : ℝ) (M A : ℕ) (S : ℝ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ J d₀ : ℕ,32≤d₀ ∧ 8*J≤d₀ ∧ ∀ d≥d₀,
      (2:ℝ)^(A+1)*32*primaryShiftMajorantSliceConstant t M S*
        primaryGlobalSelectedMassBound A d (J:ℝ)*primaryGlobalMassSumBound A d≤ε := by
  let C := (2:ℝ)^(A+1)*32*primaryShiftMajorantSliceConstant t M S
  let B := 4*primaryPolynomialTotalMass (1/32) A
  let F := 4*primaryPolynomialTotalMass (1/16) A
  have h_exp : Tendsto (fun J : ℕ => Real.exp (-(J:ℝ)/32)) atTop (𝓝 0) := by
    have h := (summable_primaryPolynomialCoordinate (by norm_num : (0:ℝ)<1/32) 0).tendsto_atTop_zero
    apply h.congr' (Eventually.of_forall fun J => ?_)
    simp only [pow_zero,one_mul]
    congr 1
    ring
  have hl : Tendsto (fun J : ℕ => C*(Real.exp (-(J:ℝ)/32)*B)*F) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using ((h_exp.mul_const B).const_mul C).mul_const F
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((tendsto_order.mp hl).2 ε hε)
  have hcap := ((primaryCappedPolynomialDimensionError_tendsto
    (by norm_num : (0:ℝ)<1/32) A).mul_const
      (primaryGaussianPolynomialMass (1/32) A)).const_add (primaryPolynomialTotalMass (1/32) A)
  have hselected : Tendsto (fun d => primaryGlobalSelectedMassBound A d (J:ℝ)) atTop
      (𝓝 (Real.exp (-(J:ℝ)/32)*B)) := by
    simpa only [primaryGlobalSelectedMassBound,B,zero_mul,add_zero,zero_add] using
      (primaryCenterPolynomialMass_tendsto A).add ((hcap.const_mul 4).const_mul (Real.exp (-(J:ℝ)/32)))
  have hcost := (hselected.const_mul C).mul (primaryGlobalMassSumBound_tendsto A)
  obtain ⟨d₁,hd₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp hcost).2 ε (hJ J le_rfl))
  refine ⟨J,max d₁ (max 32 (8*J)),?_,?_,?_⟩
  · omega
  · omega
  · intro d hd
    exact (hd₁ d ((le_max_left _ _).trans hd)).le

theorem primaryGlobalActualRough_tail_small (t : ℝ) (M A : ℕ) (S : ℝ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ J d₀ : ℕ,∀ (n K : ℕ) (_hn : 0<n) (hK : 1≤K) (R : ℝ)
      (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
      (hd : 4*K*(K+3)≤(n+K)+1),d₀≤(n+K)+1 →
      ∀ (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
      (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
      (hS : 0<S) (hsum : ∑ k,a k≤S)
      (coords : List (Fin ((n+K)+1))) (_hnd : coords.Nodup) (_hD : coords.length=(n+K)+1)
      (count : ℕ) (ρ : ℝ) (hρ : 0<ρ),ρ<1/200 →
      ∀ (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω)
      (_hpos : 0<volume Ω) (hf : volume Ω<⊤),
      let d := (n+K)+1
      let T := primaryGlobalFlatTree coords count ρ hρ
      let label := primaryGlobalOutputLabel coords count ρ hρ
      let L := fun i => primaryGlobalLengthCost d 1 (label i)
      let pick := primaryOutputLabelOutside J
      let D := fun i k => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
        T.fromOne.program (actualRoughPositionData hs hf) i k
      (∑ i,∑ k,if pick (label i) ∨ pick (label k) then
        (L i+L k)^A*(extendedTraceNorm (D i k)).toReal else 0)≤
        ε*(realVolume Ω*heatDeficit Ω ((d:ℝ)/2)*radialWeylDensity d) := by
  obtain ⟨J,d₀,hd₀,hJ,hsmall⟩ := primaryGlobalRough_tail_scalar_small t M A S hε
  refine ⟨J,d₀,?_⟩
  intro n K hn hK R hR hscale hd hdim e he a ha hS hsum coords hnd hD count ρ hρ hρ' Ω hs hpos hf
  dsimp only
  let d := (n+K)+1
  have hd32 : 32≤d := hd₀.trans hdim
  have hJd : J≤d/8 := by
    have hh : 8*J≤d := hJ.trans hdim
    omega
  have hactual := (primaryGlobalActualRough_selected_sum hn hK t R M hR hscale hd e he a ha S hS
    hsum coords hnd hD count A ρ hρ hρ' Ω hs hpos hf (primaryOutputLabelOutside J)
    (J:ℝ) (primaryOutputLabelOutside_decay hd32 hJd)).2
  have hnorm : 0≤realVolume Ω*heatDeficit Ω ((d:ℝ)/2)*radialWeylDensity d :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (heatDeficit_bounds (show 0<d by dsimp [d]; omega) hs hpos hf
        (show 0<(d:ℝ)/2 by dsimp [d]; positivity)).1.le)
      (radialWeylDensity_pos (d := d) (by dsimp [d]; omega)).le
  exact hactual.trans (mul_le_mul_of_nonneg_right (hsmall d hdim) hnorm)

end HighDimPolya

end
end

/-! ## Primary Grafted Unrefined Cost -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Real ENNReal Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hD : coords.length=(n+K)+1)
  (count J₂ A : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (ss : List (SourceCellMask K))

local notation "d" => ((n+K)+1)
local notation "T" => primaryGlobalFlatTree coords count ρ hρ
local notation "G" => primaryCellGraft coords count J₂ ρ hρ e ss
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e ss
local notation "label" => primaryGlobalLeafCode coords count ρ hρ 0

theorem primaryGrafted_rough_weighted_meeting (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω)
    (hpos : 0<volume Ω) (hf : volume Ω<⊤) (bad : I → Prop) :
    let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss
    let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (actualRoughPositionData hΩ hf) (row i) (row j)
    let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
    let W := fun i : I => primaryGlobalLengthCost d A (label i.1)*
      Real.sqrt ((U).fromOne.program.evaluate.sourceOutputMass t R M e a (row i))
    (∀ i j,IsTraceClass (D i j)) ∧
    (∑ i : I,∑ j : I,if bad i ∨ bad j then (L i+L j)^A*(extendedTraceNorm (D i j)).toReal else 0)≤
      (2:ℝ)^(A+1)*(16*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2))*
        (∑ i : I,if bad i then W i else 0)*(∑ i : I,W i) := by
  dsimp only
  let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss
  let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
    (U).fromOne.program (actualRoughPositionData hΩ hf) (row i) (row j)
  let Q := (U).fromOne.program.evaluate
  let mass := fun i : I => Real.sqrt (Q.sourceOutputMass t R M e a (row i))
  let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
  let α := 16*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)
  have hα : 0≤α := mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    (heatDeficit_bounds (by omega) hΩ hpos hf (by positivity : 0<((d:ℕ):ℝ)/2)).1.le
  have hTrace (i j : I) :
      extendedTraceNorm (D i j)≤ENNReal.ofReal (α*mass i*mass j) := by
    let b := fun ξ : Ambient d => Real.sqrt (sourceShiftMajorant (((d:ℕ):ℝ)/2) t R e M a ξ)
    have hB : MemLp b 2 (angularFrequencyMeasure d) :=
      sourceShiftMajorantSqrtReal_memLp hK t R M hR hscale hd e he a ha S hS hsum
    have hh := Q.roughBlock_traceNorm_le (by omega) hΩ hpos hf b hB R
      (primaryBlock_radius_ne_zero hK R hR) e (row i) (row j)
    change extendedTraceNorm (Q.roughBlock hΩ hf b hB R (primaryBlock_radius_ne_zero hK R hR)
      e (row i) (row j))≤_
    simpa only [b,mass,α,sourceOutput_sqrt_mass Q t R M e a ha,FlatPartitionSystem.sourceOutputMass]
      using hh
  refine ⟨fun i j => (hTrace i j).trans_lt ENNReal.ofReal_lt_top,?_⟩
  have hr (i j : I) : (extendedTraceNorm (D i j)).toReal≤α*mass i*mass j := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTrace i j)
    rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hα (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))] at hh
  have hh := primaryRough_meeting_sum bad A L mass (fun i j => (extendedTraceNorm (D i j)).toReal) α
    (fun i => primaryGlobalLengthCost_one_le _ _) (fun i => Real.sqrt_nonneg _) hα
    (fun _ _ => ENNReal.toReal_nonneg) hr
  simpa only [L,primaryGlobalLengthCost_pow] using hh

include hn hnd hD hρ' in
theorem primaryGrafted_rough_weighted_label_cost (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω)
    (hpos : 0<volume Ω) (hf : volume Ω<⊤)
    (pick : Option PrimaryGlobalLabel → Prop) (b : ℝ) (m : ℕ)
    (hpick : ∀ p,pick (some p) →
      b≤((min p.1.1 (primaryRetainedPrefixCap d):ℕ):ℝ)+(p.2.1:ℝ)^2)
    (hcard : ∀ i : (T).Leaf,pick (label i) → Fintype.card (G i).Leaf ≤ m) :
    let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss
    let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (actualRoughPositionData hΩ hf) (row i) (row j)
    let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
    let bad := fun i : I => pick (label i.1)
    (∀ i j,IsTraceClass (D i j)) ∧
    (∑ i : I,∑ j : I,if bad i ∨ bad j then (L i+L j)^A*(extendedTraceNorm (D i j)).toReal else 0)≤
      ((2:ℝ)^(A+1)*32*primaryShiftMajorantSliceConstant t M S*(m:ℝ)*((ss.length+1:ℕ):ℝ)*
        primaryGlobalSelectedMassBound A d b*primaryGlobalMassSumBound A d)*
          (realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)*radialWeylDensity d) := by
  dsimp only
  let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss
  let bad := fun i : I => pick (label i.1)
  let W := fun i : I => primaryGlobalLengthCost d A (label i.1)*
    Real.sqrt ((U).fromOne.program.evaluate.sourceOutputMass t R M e a (row i))
  let α := 16*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)
  let B := Real.sqrt (2*radialWeylDensity d*primaryShiftMajorantSliceConstant t M S)
  have hα : 0≤α := mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    (heatDeficit_bounds (by omega) hΩ hpos hf (by positivity : 0<((d:ℕ):ℝ)/2)).1.le
  have hh := primaryGrafted_rough_weighted_meeting hK t R M hR hscale hd e he a ha S hS hsum
    coords count J₂ A ρ hρ ss Ω hΩ hpos hf bad
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hm := primaryGrafted_weighted_root_mass_bounds hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hD count J₂ A ρ hρ hρ' ss pick b m hpick hcard
  have hcoef : 0≤(2:ℝ)^(A+1)*α := by positivity
  have hposW (i : I) : 0≤W i :=
    mul_nonneg (primaryGlobalLengthCost_nonneg _ _ _) (Real.sqrt_nonneg _)
  have htail : 0≤(m:ℝ)*B*primaryGlobalSelectedMassBound A d b :=
    (Finset.sum_nonneg (fun i _ => by split <;> first | exact hposW i | exact le_rfl)).trans hm.2
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left hm.2 hcoef) hm.1
    (Finset.sum_nonneg (fun i _ => hposW i)) (mul_nonneg hcoef htail)
  apply hp.trans_eq
  have heqB : B^2=2*radialWeylDensity d*primaryShiftMajorantSliceConstant t M S := by
    apply Real.sq_sqrt
    exact mul_nonneg (mul_nonneg (by norm_num) (radialWeylDensity_pos (by omega)).le)
      (primaryShiftMajorantSliceConstant_nonneg _ _ _)
  change (2:ℝ)^(A+1)*α*((m:ℝ)*B*primaryGlobalSelectedMassBound A d b)*
    ((((ss.length+1:ℕ):ℝ)*B)*primaryGlobalMassSumBound A d)=_
  dsimp only [α]
  linear_combination (2:ℝ)^(A+1)*(16*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2))*
    (m:ℝ)*((ss.length+1:ℕ):ℝ)*primaryGlobalSelectedMassBound A d b*primaryGlobalMassSumBound A d*heqB

include hn hnd hD hρ' in
theorem primaryGraftedUnrefined_rough_weighted_cost (hd32 : 32≤d) (hJ : J₂≤d/8)
    (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hpos : 0<volume Ω) (hf : volume Ω<⊤) :
    let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss
    let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (actualRoughPositionData hΩ hf) (row i) (row j)
    let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
    let bad := fun i : I => ¬primaryCellRefinementSelected J₂ (label i.1)
    (∀ i j,IsTraceClass (D i j)) ∧
    (∑ i : I,∑ j : I,if bad i ∨ bad j then (L i+L j)^A*(extendedTraceNorm (D i j)).toReal else 0)≤
      ((2:ℝ)^(A+1)*32*primaryShiftMajorantSliceConstant t M S*((ss.length+1:ℕ):ℝ)*
        primaryGlobalSelectedMassBound A d (J₂:ℝ)*primaryGlobalMassSumBound A d)*
          (realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)*radialWeylDensity d) := by
  let pick := fun p => ¬primaryCellRefinementSelected J₂ p
  have hpick (p : PrimaryGlobalLabel) (hp : pick (some p)) :
      (J₂:ℝ)≤((min p.1.1 (primaryRetainedPrefixCap d):ℕ):ℝ)+(p.2.1:ℝ)^2 := by
    apply primaryOutputLabelOutside_decay hd32 hJ p
    change J₂<p.1.1 ∨ J₂<p.2.1
    change ¬(p.1.1≤J₂ ∧ p.2.1≤J₂) at hp
    omega
  have hcard (i : (T).Leaf) (hi : pick (label i)) : Fintype.card (G i).Leaf≤1 :=
    (primaryCellGraft_leaf_card_of_not_selected coords count J₂ ρ hρ e ss i hi).le
  have hh := primaryGrafted_rough_weighted_label_cost hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hD count J₂ A ρ hρ hρ' ss Ω hΩ hpos hf pick (J₂:ℝ) 1 hpick hcard
  simpa only [Nat.cast_one,mul_one] using hh

include hn hnd hD hρ' in
theorem primaryGraftedExtreme_rough_weighted_cost (hd32 : 32≤d) (hcount : d≤count^2) (B : ℕ)
    (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hpos : 0<volume Ω) (hf : volume Ω<⊤) :
    let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss
    let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (actualRoughPositionData hΩ hf) (row i) (row j)
    let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
    let bad := fun i : I => primaryOutputLabelExtreme d K count (label i.1)
    (∀ i j,IsTraceClass (D i j)) ∧
    (1+((d:ℕ):ℝ))^B*(∑ i : I,∑ j : I,if bad i ∨ bad j then
      (L i+L j)^A*(extendedTraceNorm (D i j)).toReal else 0)≤
      ((2:ℝ)^(A+1)*32*primaryShiftMajorantSliceConstant t M S*((ss.length+1:ℕ):ℝ)^2*
        ((1+((d:ℕ):ℝ))^B*primaryGlobalSelectedMassBound A d (((d:ℕ):ℝ)/8))*primaryGlobalMassSumBound A d)*
          (realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)*radialWeylDensity d) := by
  have hKd : K≤d/2 := by
    have hh : 2*K≤4*K*(K+3) := by nlinarith [Nat.zero_le (K*K)]
    omega
  have hh := primaryGrafted_rough_weighted_label_cost hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hD count J₂ A ρ hρ hρ' ss Ω hΩ hpos hf (primaryOutputLabelExtreme d K count)
      (((d:ℕ):ℝ)/8) (ss.length+1) (primaryOutputLabelExtreme_decay hd32 hKd hcount)
      (fun i _ => primaryCellGraft_leaf_card_le coords count J₂ ρ hρ e ss i)
  refine ⟨hh.1,(mul_le_mul_of_nonneg_left hh.2 (by positivity)).trans_eq ?_⟩
  ring

end

theorem primaryGraftedUnrefined_scalar_small (t : ℝ) (M A cells J₀ : ℕ) (S : ℝ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ J₂ d₀ : ℕ,J₀<J₂ ∧ 32≤d₀ ∧ 8*J₂≤d₀ ∧ ∀ d≥d₀,
      (2:ℝ)^(A+1)*32*primaryShiftMajorantSliceConstant t M S*((cells+1:ℕ):ℝ)*
        primaryGlobalSelectedMassBound A d (J₂:ℝ)*primaryGlobalMassSumBound A d≤ε := by
  let m : ℝ := ((cells+1:ℕ):ℝ)
  let C := (2:ℝ)^(A+1)*32*primaryShiftMajorantSliceConstant t M S
  have hm : 0 < m := by dsimp [m]; positivity
  have hC : 0≤C :=
    mul_nonneg (by positivity) (primaryShiftMajorantSliceConstant_nonneg _ _ _)
  obtain ⟨J,d₁,hd₁,_,hsmall⟩ := primaryGlobalRough_tail_scalar_small t M A S (div_pos hε hm)
  let J₂ := max J (J₀+1)
  refine ⟨J₂,max d₁ (8*J₂),by dsimp [J₂]; omega,by omega,le_max_right _ _,?_⟩
  intro d hd
  have h₀ : 0≤primaryPolynomialTotalMass (1/32) A :=
    tsum_nonneg (fun p => primaryPolynomialLabelMass_nonneg _ _ _ _)
  have h₁ : 0≤primaryCappedPolynomialDimensionError (1/32) A d := by
    unfold primaryCappedPolynomialDimensionError
    positivity
  have h₂ : 0≤primaryGlobalMassSumBound A d := by
    have ht : 0≤primaryPolynomialTotalMass (1/16) A :=
      tsum_nonneg (fun p => primaryPolynomialLabelMass_nonneg _ _ _ _)
    have hE : 0≤primaryCappedPolynomialDimensionError (1/16) A d := by
      unfold primaryCappedPolynomialDimensionError
      positivity
    unfold primaryGlobalMassSumBound
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num)
      (add_nonneg ht (mul_nonneg hE (primaryGaussianPolynomialMass_nonneg _ _))))
  have hmon : primaryGlobalSelectedMassBound A d (J₂:ℝ)≤primaryGlobalSelectedMassBound A d (J:ℝ) := by
    unfold primaryGlobalSelectedMassBound
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num)
      (add_nonneg h₀ (mul_nonneg h₁ (primaryGaussianPolynomialMass_nonneg _ _))))
    have hJ : (J:ℝ)≤(J₂:ℝ) := Nat.cast_le.mpr (le_max_left J (J₀+1))
    exact Real.exp_le_exp.mpr (by linarith only [hJ])
  have hcore := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmon hC) h₂).trans
    (hsmall d ((le_max_left _ _).trans hd))
  calc
    _ = m*(C*primaryGlobalSelectedMassBound A d (J₂:ℝ)*primaryGlobalMassSumBound A d) := by
      dsimp only [m,C]
      ring
    _ ≤ m*(ε/m) := mul_le_mul_of_nonneg_left hcore hm.le
    _ = ε := by field_simp [hm.ne']

theorem primaryGraftedExtreme_scalar_tendsto (t : ℝ) (M A B cells : ℕ) (S : ℝ) :
    Tendsto (fun d : ℕ =>
      (2:ℝ)^(A+1)*32*primaryShiftMajorantSliceConstant t M S*((cells+1:ℕ):ℝ)^2*
        ((1+(d:ℝ))^B*primaryGlobalSelectedMassBound A d ((d:ℝ)/8))*primaryGlobalMassSumBound A d)
      atTop (𝓝 0) := by
  have hh := ((primaryGlobalSelectedMassBound_extreme_tendsto A B).const_mul
    ((2:ℝ)^(A+1)*32*primaryShiftMajorantSliceConstant t M S*((cells+1:ℕ):ℝ)^2)).mul
      (primaryGlobalMassSumBound_tendsto A)
  simpa only [mul_zero,zero_mul] using hh

end HighDimPolya

end
end

/-! ## Primary Grafted Residual Cost -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

def primaryGraftedResidualEmbedding {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (SourceCellMask K)) :
    PrimarySelectedLeaf coords count J₂ ρ hρ ↪ PrimaryGraftedLeaf coords count J₂ ρ hρ e ss where
  toFun i := ⟨i.1,cast (congrArg FlatCutTree.Leaf
    (primaryCellGraft_at_selected coords count J₂ ρ hρ e ss i.1 i.2).symm)
      (SourceCellMask.leafEquiv e ss none)⟩
  inj' := fun _ _ h => Subtype.ext (congrArg Sigma.fst h)

theorem primaryLabeledChild_residual_mass_at_dimension {d K : ℕ} (hK : 1≤K)
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+2)≤d)
    (hlarge : 8*retainedShiftExponent t M≤(K:ℝ))
    (e : Fin K → Fin d) (he : Function.Injective e)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (hwidth : ∀ k,a (e k)≤1/(K:ℝ))
    (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
    (coords : List (Fin d)) (hnd : coords.Nodup)
    (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (ss : List (SourceCellMask K)) (hs : SourceCellMask.DisjointFamily ss)
    (p : PrimaryGlobalLabel) (hpcount : p.2.1<count)
    (hd₁ : 8*((p.1.1+1)+K+3)≤d) (hd₂ : K*((p.1.1+1)+K+3)≤d)
    (hY : ∀ k∈coords.take (p.1.1+1),∀ l,e l≠k)
    (i : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (hp : primaryGlobalLeafCode coords count ρ hρ 0 i=some p)
    {ζ : ℝ} (hζ : 0≤ζ)
    (hbad : sourceRetainedGaussian K (SourceCellMask.exceptionalSet ss)≤ENNReal.ofReal ζ) :
    let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi none
    (primaryCellRefinedTree coords count J₂ ρ hρ e ss).fromOne.program.evaluate.sourceOutputMass t R M
      e a row≤radialWeylDensity d*principalChildLabelFactor t M S p ρ*Real.sqrt ζ := by
  obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ,0 < m ∧ d=((m+1)+(p.1.1+1))+K :=
    ⟨d-((p.1.1+1)+K+1),by omega,by omega⟩
  have hh := primaryLabeledChild_residual_mass hm hK t R M hR hscale hd hlarge hd₁ hd₂
    e he a ha hwidth S hS hsum coords hnd count J₂ ρ hρ hρ' ss hs p rfl hpcount hY i hi hp hζ hbad
  exact hh.trans_eq (by dsimp only [principalChildLabelFactor]; ring)

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hD : coords.length=(n+K)+1)
  (count J₂ A : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (ss : List (SourceCellMask K))

local notation "d" => ((n+K)+1)
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e ss
local notation "I₀" => PrimarySelectedLeaf coords count J₂ ρ hρ
local notation "tag" => primarySelectedLabel coords count J₂ ρ hρ
local notation "label" => primaryGlobalLeafCode coords count ρ hρ 0

include hn hnd hD hρ' in
theorem primaryGraftedResidual_rough_weighted_cost
    (hlarge : 8*retainedShiftExponent t M≤(K:ℝ)) (hwidth : ∀ k,a (e k)≤1/(K:ℝ))
    (h₁ : 8*((J₂+1)+K+3)≤d) (h₂ : K*((J₂+1)+K+3)≤d) (hcut : J₂<count)
    (hY : ∀ k∈coords.take (J₂+1),∀ l,e l≠k)
    (hs : SourceCellMask.DisjointFamily ss) {ζ : ℝ} (hζ : 0≤ζ)
    (hbad : sourceRetainedGaussian K (SourceCellMask.exceptionalSet ss)≤ENNReal.ofReal ζ)
    (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hpos : 0<volume Ω) (hf : volume Ω<⊤) :
    let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss
    let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (actualRoughPositionData hΩ hf) (row i) (row j)
    let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
    let bad := fun i : I => i ∈ Set.range (primaryGraftedResidualEmbedding coords count J₂ ρ hρ e ss)
    letI : DecidablePred bad := fun i => Classical.propDecidable (bad i)
    (∀ i j,IsTraceClass (D i j)) ∧
    (∑ i : I,∑ j : I,if bad i ∨ bad j then (L i+L j)^A*(extendedTraceNorm (D i j)).toReal else 0)≤
      ((2:ℝ)^(A+1)*16*((ss.length+1:ℕ):ℝ)*Real.sqrt (2*primaryShiftMajorantSliceConstant t M S)*
        (Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTotalMass (1/8) A))*
          primaryGlobalMassSumBound A d*Real.sqrt (Real.sqrt ζ))*
            (realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)*radialWeylDensity d) := by
  dsimp only
  let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss
  let Q := (U).fromOne.program.evaluate
  let emb := primaryGraftedResidualEmbedding coords count J₂ ρ hρ e ss
  let bad := fun i : I => i ∈ Set.range emb
  let : DecidablePred bad := fun i => Classical.propDecidable (bad i)
  let W := fun i : I => primaryGlobalLengthCost d A (label i.1)*
    Real.sqrt (Q.sourceOutputMass t R M e a (row i))
  let W₀ := fun i : I₀ => primaryGlobalLengthCost d A (some (tag i))*
    Real.sqrt (principalChildLabelFactor t M S (tag i) ρ)
  let w := radialWeylDensity d
  let C := primaryShiftMajorantSliceConstant t M S
  let F := Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTotalMass (1/8) A)
  let α := 16*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)
  have hw : 0≤w := (radialWeylDensity_pos (by omega)).le
  have hC : 0≤C := primaryShiftMajorantSliceConstant_nonneg t M S
  have hα : 0≤α := mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    (heatDeficit_bounds (by omega) hΩ hpos hf (by positivity : 0<((d:ℕ):ℝ)/2)).1.le
  have hMass (i : I₀) : Q.sourceOutputMass t R M e a (row (emb i))≤
      w*principalChildLabelFactor t M S (tag i) ρ*Real.sqrt ζ := by
    have htag := primarySelectedLabel_bounds coords count J₂ ρ hρ i
    have hP : (tag i).2.1<count := htag.2.trans_lt hcut
    have h₁' : 8*(((tag i).1.1+1)+K+3)≤d := by omega
    have h₂' : K*(((tag i).1.1+1)+K+3)≤d :=
      (Nat.mul_le_mul_left _ (by omega)).trans h₂
    have hY' : ∀ k∈coords.take ((tag i).1.1+1),∀ l,e l≠k :=
      fun k hk => hY k ((List.take_sublist_take_left (by omega)).subset hk)
    have hDim : 4*K*(K+2)≤d := by nlinarith only [hd,Nat.zero_le K]
    have hlabel := primarySelectedLabel_spec coords count J₂ ρ hρ i
    change (U).fromOne.program.evaluate.sourceOutputMass t R M e a
      (primaryCellChildIndex coords count J₂ ρ hρ e ss i.1 i.2 none)≤_
    exact primaryLabeledChild_residual_mass_at_dimension hK t R M hR hscale hDim hlarge
      e he a ha hwidth S hS hsum coords hnd count J₂ ρ hρ hρ' ss hs (tag i) hP h₁' h₂' hY'
      i.1 i.2 hlabel hζ hbad
  have hpoint (i : I₀) : W (emb i)≤(Real.sqrt w*Real.sqrt (Real.sqrt ζ))*W₀ i := by
    have hb := Real.sqrt_le_sqrt (hMass i)
    rw [Real.sqrt_mul (mul_nonneg hw (principalChildLabelFactor_nonneg t M S _ hρ.le)),
      Real.sqrt_mul hw] at hb
    have htag : label (emb i).1=some (tag i) := primarySelectedLabel_spec coords count J₂ ρ hρ i
    dsimp only [W,W₀]
    rw [htag]
    exact (mul_le_mul_of_nonneg_left hb (primaryGlobalLengthCost_nonneg _ _ _)).trans_eq (by ring)
  have hei : (∑ i : I,if bad i then W i else 0)=∑ i : I₀,W (emb i) := by
    have heq : (Finset.univ : Finset I).filter bad=(Finset.univ : Finset I₀).map emb := by
      ext i
      simp [bad]
    calc
      _ = ∑ i ∈ (Finset.univ : Finset I).filter bad,W i := (Finset.sum_filter _ _).symm
      _ = _ := by rw [heq,Finset.sum_map]
  have hpartial : (∑ i : I,if bad i then W i else 0)≤
      (Real.sqrt w*Real.sqrt (Real.sqrt ζ))*F := by
    rw [hei]
    apply (Finset.sum_le_sum fun i _ => hpoint i).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (primarySelected_weighted_sqrt_sum coords count J₂ A ρ hρ hρ' t M S)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have htotal : (∑ i : I,W i)≤((ss.length+1:ℕ):ℝ)*Real.sqrt (2*w*C)*primaryGlobalMassSumBound A d :=
    (primaryGrafted_weighted_root_mass_bounds hn hK t R M hR hscale hd e he a ha S hS hsum
      coords hnd hD count J₂ A ρ hρ hρ' ss (fun _ => False) 0 0
      (fun _ h => False.elim h) (fun _ h => False.elim h)).1
  have hh := primaryGrafted_rough_weighted_meeting hK t R M hR hscale hd e he a ha S hS hsum
    coords count J₂ A ρ hρ ss Ω hΩ hpos hf bad
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hW (i : I) : 0≤W i :=
    mul_nonneg (primaryGlobalLengthCost_nonneg _ _ _) (Real.sqrt_nonneg _)
  have hP₀ : 0≤(Real.sqrt w*Real.sqrt (Real.sqrt ζ))*F :=
    ((Finset.sum_nonneg fun i _ => hW (emb i)).trans_eq hei.symm).trans hpartial
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hpartial (by positivity)) htotal
    (Finset.sum_nonneg fun i _ => hW i) (mul_nonneg (by positivity) hP₀)).trans_eq
  have hsqrt : Real.sqrt w*Real.sqrt (2*w*C)=w*Real.sqrt (2*C) := by
    rw [show 2*w*C=w*(2*C) by ring,Real.sqrt_mul hw,← mul_assoc,Real.mul_self_sqrt hw]
  change (2:ℝ)^(A+1)*α*((Real.sqrt w*Real.sqrt (Real.sqrt ζ))*F)*
    (((ss.length+1:ℕ):ℝ)*Real.sqrt (2*w*C)*primaryGlobalMassSumBound A d)=_
  dsimp only [α]
  linear_combination (2:ℝ)^(A+1)*(16*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2))*
    Real.sqrt (Real.sqrt ζ)*F*((ss.length+1:ℕ):ℝ)*primaryGlobalMassSumBound A d*hsqrt

end
end HighDimPolya

end
end

/-! ## Primary Grafted Row Index -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

def SourceCellMask.familyListEquiv {K : ℕ} {ι : Type*} [Fintype ι]
    (m : ι → SourceCellMask K) : ι ≃ Fin (SourceCellMask.familyList m).length :=
  (Fintype.equivFin ι).trans (finCongr (by simp [SourceCellMask.familyList]))

theorem SourceCellMask.familyListEquiv_apply {K : ℕ} {ι : Type*} [Fintype ι]
    (m : ι → SourceCellMask K) (k : ι) :
    SourceCellMask.familyListEquiv m k = SourceCellMask.familyListIndex m k := rfl

section
variable {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
  (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d)
  {ι : Type*} [Fintype ι] (m : ι → SourceCellMask K)

local notation "ss" => SourceCellMask.familyList m
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e (ss)
local notation "I₀" => PrimarySelectedLeaf coords count J₂ ρ hρ
local notation "G" => primaryCellGraft coords count J₂ ρ hρ e (ss)
local notation "label" => primaryGlobalLeafCode coords count ρ hρ 0
local notation "row" => primaryCellOutputEquiv coords count J₂ ρ hρ e (ss)

def primaryGraftedSelectedFiber (p : I₀) : Option ι ≃ (G p.1).Leaf :=
  (Equiv.optionCongr (SourceCellMask.familyListEquiv m)).trans
    ((SourceCellMask.leafEquiv e (ss)).trans
      (Equiv.cast (congrArg FlatCutTree.Leaf
        (primaryCellGraft_at_selected coords count J₂ ρ hρ e (ss) p.1 p.2).symm)))

def primaryGraftedSelectedEmbedding : (I₀ × Option ι) ↪ I where
  toFun p := ⟨p.1.1, primaryGraftedSelectedFiber coords count J₂ ρ hρ e m p.1 p.2⟩
  inj' := by
    rintro ⟨p, j⟩ ⟨q, k⟩ eq
    have hpq : p = q := Subtype.ext (congrArg Sigma.fst eq)
    subst q
    have he : primaryGraftedSelectedFiber coords count J₂ ρ hρ e m p j =
        primaryGraftedSelectedFiber coords count J₂ ρ hρ e m p k :=
      eq_of_heq (Sigma.mk.inj_iff.mp eq).2
    rw [(primaryGraftedSelectedFiber coords count J₂ ρ hρ e m p).injective he]

def primaryGraftedAngularEmbedding : (I₀ × ι) ↪ I :=
  (show (I₀ × ι) ↪ (I₀ × Option ι) from
    ⟨fun p => (p.1, some p.2), fun _ _ h =>
      Prod.ext (congrArg (fun p : I₀ × Option ι => p.1) h)
        (Option.some.inj (congrArg (fun p : I₀ × Option ι => p.2) h))⟩).trans
      (primaryGraftedSelectedEmbedding coords count J₂ ρ hρ e m)

@[simp] theorem primaryGraftedAngularEmbedding_fst (p : I₀ × ι) :
    (primaryGraftedAngularEmbedding coords count J₂ ρ hρ e m p).1 = p.1.1 := rfl

theorem primaryGraftedAngularEmbedding_row (p : I₀ × ι) :
    row (primaryGraftedAngularEmbedding coords count J₂ ρ hρ e m p) =
      primaryCellChildIndex coords count J₂ ρ hρ e (ss) p.1.1 p.1.2
        (some (SourceCellMask.familyListIndex m p.2)) := rfl

theorem primaryGraftedSelectedEmbedding_none (p : I₀) :
    primaryGraftedSelectedEmbedding coords count J₂ ρ hρ e m (p, none) =
      primaryGraftedResidualEmbedding coords count J₂ ρ hρ e (ss) p := rfl

theorem primaryGrafted_selected_iff_mem_ranges (i : I) :
    primaryCellRefinementSelected J₂ (label i.1) ↔
      i ∈ Set.range (primaryGraftedResidualEmbedding coords count J₂ ρ hρ e (ss)) ∨
      i ∈ Set.range (primaryGraftedAngularEmbedding coords count J₂ ρ hρ e m) := by
  constructor
  · rcases i with ⟨parent, child⟩
    intro hi
    let p : I₀ := ⟨parent, hi⟩
    let equiv := primaryGraftedSelectedFiber coords count J₂ ρ hρ e m p
    obtain ⟨j, hj⟩ := equiv.surjective child
    have hr := congrArg (fun c : (G parent).Leaf => (⟨parent,c⟩ : I)) hj
    cases j with
    | none =>
      exact Or.inl ⟨p, (primaryGraftedSelectedEmbedding_none coords count J₂ ρ hρ e m p).symm.trans hr⟩
    | some k => exact Or.inr ⟨(p,k), hr⟩
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact p.2
    · exact p.1.2

theorem primaryGrafted_angular_not_residual (p : I₀ × ι) :
    primaryGraftedAngularEmbedding coords count J₂ ρ hρ e m p ∉
      Set.range (primaryGraftedResidualEmbedding coords count J₂ ρ hρ e (ss)) := by
  rintro ⟨q, hq⟩
  rw [← primaryGraftedSelectedEmbedding_none coords count J₂ ρ hρ e m q] at hq
  change primaryGraftedSelectedEmbedding coords count J₂ ρ hρ e m (q, none) =
    primaryGraftedSelectedEmbedding coords count J₂ ρ hρ e m (p.1, some p.2) at hq
  have ht : (q, (none : Option ι)) = (p.1, some p.2) :=
    (primaryGraftedSelectedEmbedding coords count J₂ ρ hρ e m).injective hq
  have hf : (none : Option ι) = some p.2 := congrArg (fun pair : I₀ × Option ι => pair.2) ht
  cases hf

end

theorem primarySelectedLabel_injective {d : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) : Function.Injective (primarySelectedLabel coords count J₂ ρ hρ) := by
  intro p q hpq
  let T := primaryGlobalFlatTree coords count ρ hρ
  let label := primaryGlobalOutputLabel coords count ρ hρ
  let tag := primarySelectedLabel coords count J₂ ρ hρ p
  have hl (i : PrimarySelectedLeaf coords count J₂ ρ hρ) :
      label (T.outputEquiv i.1) = some (primarySelectedLabel coords count J₂ ρ hρ i) := by
    change primaryGlobalLeafCode coords count ρ hρ 0 (T.outputEquiv.symm (T.outputEquiv i.1)) = _
    rw [Equiv.symm_apply_apply]
    exact primarySelectedLabel_spec coords count J₂ ρ hρ i
  let fiber := (Finset.univ : Finset (FlatPartitionIndex T.fromOne.length)).filter
    (fun i => label i = some tag)
  have hsize : fiber.card ≤ 1 := by
    have h := primaryGlobalOutputLabel_fiber coords count tag.1.1 tag.2.1 ρ hρ tag.1.2 tag.2.2
    have htag : ((tag.1.1,tag.1.2),(tag.2.1,tag.2.2)) = tag := by cases tag; rfl
    rw [htag] at h
    have he : fiber.card = (∑ i : FlatPartitionIndex T.fromOne.length,
        if label i = some tag then 1 else 0 : ℕ) := by
      simp only [fiber, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : label i = some tag <;> simp [hi]
    rw [he]
    exact h.trans_le (by split <;> omega)
  apply Subtype.ext
  apply T.outputEquiv.injective
  apply Finset.card_le_one_iff.mp hsize
  · simp [fiber, hl, tag]
  · simp [fiber, hl, tag, hpq]

theorem finite_exception_cost_cover {α β : Type*} [Fintype α] [Fintype β]
    (bad : α → Prop) [DecidablePred bad] (cost : α → ℝ) (hcost : ∀ a, 0 ≤ cost a)
    (enumerate : β → α) (cover : ∀ a, bad a → ∃ b, enumerate b = a) :
    (∑ a, if bad a then cost a else 0) ≤ ∑ b, cost (enumerate b) := by
  let lift := fun a : {a // bad a} => Classical.choose (cover a.1 a.2)
  have hlift (a : {a // bad a}) : enumerate (lift a) = a.1 :=
    Classical.choose_spec (cover a.1 a.2)
  have hinj : Function.Injective lift := by
    intro a b he
    apply Subtype.ext
    rw [← hlift a, ← hlift b, he]
  have hb : (∑ a : {a // bad a}, cost a.1) ≤ ∑ b, cost (enumerate b) := by
    classical
    apply Finset.sum_le_sum_of_injOn lift hinj.injOn
    · exact Finset.subset_univ _
    · intro a _
      rw [hlift]
    · intro b _ _
      exact hcost _
  have hu : (Finset.univ : Finset {a // bad a}) = (Finset.univ : Finset α).subtype bad := by
    ext a
    simp
  rw [hu, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter] at hb
  exact hb

end HighDimPolya

end
end

/-! ## Primary Exceptional Rough Cover -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

def primaryAngularGoodPair {α ν : Type*} (opposite : ν → ν) (first : α → Prop)
    (left right : α × (ν × SourceRadialBand)) : Prop :=
  (right.2.1 ≠ left.2.1 ∧ right.2.1 ≠ opposite left.2.1) ∨
    (right.2.1 = left.2.1 ∧ left.2.2 = .principal ∧ right.2.2 = .principal ∧
      first left.1 ∧ first right.1 ∧ left.1 ≠ right.1)

section
variable {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
  (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d)
  {ν : Type*} [Fintype ν] (m : ν × SourceRadialBand → SourceCellMask K)

local notation "ss" => SourceCellMask.familyList m
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e (ss)
local notation "I₀" => PrimarySelectedLeaf coords count J₂ ρ hρ
local notation "Ang" => I₀ × (ν × SourceRadialBand)
local notation "embed" => primaryGraftedAngularEmbedding coords count J₂ ρ hρ e m
local notation "residual" => primaryGraftedResidualEmbedding coords count J₂ ρ hρ e (ss)
local notation "label" => primaryGlobalLeafCode coords count ρ hρ 0

def primaryGraftedGoodPair (opposite : ν → ν) (first : I₀ → Prop)
    (i j : I) : Prop :=
  ∃ left right : Ang, embed left = i ∧ embed right = j ∧
    primaryAngularGoodPair opposite first left right

theorem primaryGraftedGoodPair_ne (opposite : ν → ν) (first : I₀ → Prop)
    {i j : I} (h : primaryGraftedGoodPair coords count J₂ ρ hρ e m opposite first i j) : i ≠ j := by
  intro hij
  obtain ⟨left,right,hl,hr,hgood⟩ := h
  have he := (embed).injective (hl.trans (hij.trans hr.symm))
  subst right
  simp [primaryAngularGoodPair] at hgood

private theorem sum_subtype_univ_filter {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : α → ℝ) :
    (∑ a : {a // p a}, f a.1) = ∑ a ∈ Finset.univ.filter p, f a := by
  have hu : (Finset.univ : Finset {a // p a}) = (Finset.univ : Finset α).subtype p := by
    ext a
    simp
  rw [hu,Finset.sum_subtype_eq_sum_filter]

abbrev MatchedNonprincipalCode :=
  {choice : Bool × (SourceRadialBand × SourceRadialBand) //
    choice.2.1 ≠ SourceRadialBand.principal ∨ choice.2.2 ≠ SourceRadialBand.principal}

theorem primaryGraftedExceptional_sum_le (opposite : ν → ν) (first : I₀ → Prop)
    (cost : I → I → ℝ) (hcost : ∀ i j, 0 ≤ cost i j)
    (unrefinedBound residualBound radialBound oppositeBound bufferBound diagonalBound : ℝ)
    (hradial : 0 ≤ radialBound)
    (hunrefined : (∑ i : I, ∑ j : I,
      if (¬primaryCellRefinementSelected J₂ (label i.1)) ∨
        (¬primaryCellRefinementSelected J₂ (label j.1)) then cost i j else 0) ≤ unrefinedBound)
    (hresidual : let bad := fun i : I => i ∈ Set.range (residual)
      letI : DecidablePred bad := fun i => Classical.propDecidable (bad i)
      (∑ i : I, ∑ j : I, if bad i ∨ bad j then cost i j else 0) ≤ residualBound)
    (hnp : ∀ (flip : Bool) (r s : SourceRadialBand),
      r ≠ .principal ∨ s ≠ .principal →
        (∑ p : I₀, ∑ q : I₀, ∑ ω : ν,
          cost (embed (p,(ω,r))) (embed (q,(if flip then opposite ω else ω,s)))) ≤ radialBound)
    (hopp : (∑ p : I₀, ∑ q : I₀, ∑ ω : ν,
      cost (embed (p,(ω,.principal))) (embed (q,(opposite ω,.principal)))) ≤ oppositeBound)
    (hbuffer : (∑ p : I₀, ∑ q : I₀, ∑ ω : ν,
      if (¬first p) ∨ (¬first q) then
        cost (embed (p,(ω,.principal))) (embed (q,(ω,.principal))) else 0) ≤ bufferBound)
    (hdiag : (∑ p ∈ (Finset.univ : Finset I₀).filter first, ∑ ω : ν,
      cost (embed (p,(ω,.principal))) (embed (p,(ω,.principal)))) ≤ diagonalBound) :
    (∑ i : I, ∑ j : I,
      if ¬primaryGraftedGoodPair coords count J₂ ρ hρ e m opposite first i j then cost i j else 0) ≤
      unrefinedBound + (residualBound + (18 * radialBound + (oppositeBound + (bufferBound + diagonalBound)))) := by
  classical
  let unref := fun i : I => ¬primaryCellRefinementSelected J₂ (label i.1)
  let resid := fun i : I => i ∈ Set.range (residual)
  let U := {pair : I × I // unref pair.1 ∨ unref pair.2}
  let R := {pair : I × I // resid pair.1 ∨ resid pair.2}
  let O := I₀ × (I₀ × ν)
  let B := {pair : I₀ × I₀ // (¬first pair.1) ∨ (¬first pair.2)} × ν
  let D := {p : I₀ // first p} × ν
  let fU : U → I × I := Subtype.val
  let fR : R → I × I := Subtype.val
  let fN : MatchedNonprincipalCode × O → I × I := fun pair =>
    let choice := pair.1.1
    let ω := pair.2.2.2
    (embed (pair.2.1,(ω,choice.2.1)),
      embed (pair.2.2.1,(if choice.1 then opposite ω else ω,choice.2.2)))
  let fO : O → I × I := fun pair =>
    (embed (pair.1,(pair.2.2,.principal)),embed (pair.2.1,(opposite pair.2.2,.principal)))
  let fB : B → I × I := fun pair =>
    (embed (pair.1.1.1,(pair.2,.principal)),embed (pair.1.1.2,(pair.2,.principal)))
  let fD : D → I × I := fun pair =>
    (embed (pair.1.1,(pair.2,.principal)),embed (pair.1.1,(pair.2,.principal)))
  let E := U ⊕ R ⊕ (MatchedNonprincipalCode × O) ⊕ O ⊕ B ⊕ D
  let enum : E → I × I := Sum.elim fU (Sum.elim fR (Sum.elim fN (Sum.elim fO (Sum.elim fB fD))))
  let test := fun pair : I × I => ¬primaryGraftedGoodPair coords count J₂ ρ hρ e m opposite first pair.1 pair.2
  let val := fun pair : I × I => cost pair.1 pair.2
  have covers : ∀ pair, test pair → ∃ index, enum index = pair := by
    rintro ⟨i,j⟩ hnot
    by_cases hu : unref i ∨ unref j
    · exact ⟨.inl ⟨(i,j),hu⟩,rfl⟩
    by_cases hr : resid i ∨ resid j
    · exact ⟨.inr (.inl ⟨(i,j),hr⟩),rfl⟩
    have hi : primaryCellRefinementSelected J₂ (label i.1) := not_not.mp (fun h => hu (.inl h))
    have hj : primaryCellRefinementSelected J₂ (label j.1) := not_not.mp (fun h => hu (.inr h))
    have hcases := primaryGrafted_selected_iff_mem_ranges coords count J₂ ρ hρ e m
    obtain ⟨⟨p,ω,r⟩,rfl⟩ := (hcases i).mp hi |>.resolve_left (fun h => hr (.inl h))
    obtain ⟨⟨q,ω',s⟩,rfl⟩ := (hcases j).mp hj |>.resolve_left (fun h => hr (.inr h))
    have hbad : ¬primaryAngularGoodPair opposite first (p,ω,r) (q,ω',s) :=
      fun h => hnot ⟨_,_,rfl,rfl,h⟩
    by_cases hequal : ω' = ω
    · subst ω'
      by_cases hband : r = .principal ∧ s = .principal
      · rcases hband with ⟨rfl,rfl⟩
        by_cases hfirst : (¬first p) ∨ (¬first q)
        · exact ⟨.inr (.inr (.inr (.inr (.inl (⟨(p,q),hfirst⟩,ω))))),rfl⟩
        have hp : first p := not_not.mp (fun h => hfirst (.inl h))
        have hq : first q := not_not.mp (fun h => hfirst (.inr h))
        have hsame : p = q := by
          by_contra hne
          exact hbad (.inr ⟨rfl,rfl,rfl,hp,hq,hne⟩)
        subst q
        exact ⟨.inr (.inr (.inr (.inr (.inr (⟨p,hp⟩,ω))))),rfl⟩
      · have hnp' : r ≠ .principal ∨ s ≠ .principal := not_and_or.mp hband
        exact ⟨.inr (.inr (.inl (⟨(false,r,s),hnp'⟩,p,q,ω))),rfl⟩
    · have he : ω' = opposite ω := by
        by_contra hne
        exact hbad (.inl ⟨hequal,hne⟩)
      subst ω'
      by_cases hband : r = .principal ∧ s = .principal
      · rcases hband with ⟨rfl,rfl⟩
        exact ⟨.inr (.inr (.inr (.inl (p,q,ω)))),rfl⟩
      · have hnp' : r ≠ .principal ∨ s ≠ .principal := not_and_or.mp hband
        exact ⟨.inr (.inr (.inl (⟨(true,r,s),hnp'⟩,p,q,ω))),rfl⟩
  have hu : (∑ index : U, val (fU index)) ≤ unrefinedBound := by
    change (∑ index : {pair : I × I // unref pair.1 ∨ unref pair.2}, val index.1) ≤ _
    rw [sum_subtype_univ_filter, Finset.sum_filter, Fintype.sum_prod_type]
    exact hunrefined
  have hr : (∑ index : R, val (fR index)) ≤ residualBound := by
    change (∑ index : {pair : I × I // resid pair.1 ∨ resid pair.2}, val index.1) ≤ _
    rw [sum_subtype_univ_filter, Finset.sum_filter, Fintype.sum_prod_type]
    apply le_trans ?_ hresidual
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    dsimp only [resid,val]
    by_cases h : i ∈ Set.range (residual) ∨ j ∈ Set.range (residual) <;> simp only [h,ite_true,ite_false,le_refl]
  have hnum : (Fintype.card MatchedNonprincipalCode : ℝ) ≤ 18 := by
    have hcard : Fintype.card SourceRadialBand = 3 := by decide
    have h := Fintype.card_subtype_le
      (fun choice : Bool × (SourceRadialBand × SourceRadialBand) =>
        choice.2.1 ≠ .principal ∨ choice.2.2 ≠ .principal)
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,hcard] at h
    exact_mod_cast h
  have hn : (∑ index : MatchedNonprincipalCode × O, val (fN index)) ≤ 18 * radialBound := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _ : MatchedNonprincipalCode, radialBound := by
        apply Finset.sum_le_sum
        intro choice _
        simpa only [O,Fintype.sum_prod_type,fN,val] using
          hnp choice.1.1 choice.1.2.1 choice.1.2.2 choice.2
      _ ≤ _ := by
        simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
          mul_le_mul_of_nonneg_right hnum hradial
  have ho : (∑ index : O, val (fO index)) ≤ oppositeBound := by
    simpa only [O,Fintype.sum_prod_type,val,fO] using hopp
  have hb : (∑ index : B, val (fB index)) ≤ bufferBound := by
    rw [Fintype.sum_prod_type]
    let pairCost := fun pair : I₀ × I₀ => ∑ ω : ν,
      cost (embed (pair.1,(ω,.principal))) (embed (pair.2,(ω,.principal)))
    change (∑ index : {pair : I₀ × I₀ // (¬first pair.1) ∨ (¬first pair.2)}, pairCost index.1) ≤ _
    rw [sum_subtype_univ_filter (fun pair => (¬first pair.1) ∨ (¬first pair.2)) pairCost,
      Finset.sum_filter,Fintype.sum_prod_type]
    simpa only [Finset.sum_ite_irrel,Finset.sum_const_zero,pairCost,Prod.fst,Prod.snd] using hbuffer
  have hdg : (∑ index : D, val (fD index)) ≤ diagonalBound := by
    rw [Fintype.sum_prod_type]
    let diagCost := fun p : I₀ => ∑ ω : ν, cost (embed (p,(ω,.principal))) (embed (p,(ω,.principal)))
    change (∑ index : {p : I₀ // first p}, diagCost index.1) ≤ _
    rw [sum_subtype_univ_filter first diagCost]
    exact hdiag
  have hmain := finite_exception_cost_cover test val (fun pair => hcost pair.1 pair.2) enum covers
  rw [Fintype.sum_prod_type] at hmain
  simp only [E,Fintype.sum_sum_type,enum,Sum.elim_inl,Sum.elim_inr] at hmain
  exact hmain.trans (add_le_add hu (add_le_add hr (add_le_add hn (add_le_add ho (add_le_add hb hdg)))))

end
end HighDimPolya

end
end

/-! ## Primary Leaf Cut Provenance -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

def primaryCutOn {d : ℕ} (ρ : ℝ) (hρ : 0<ρ) (i : Fin d) (a : FlatPathCut d) : Prop :=
  ∃ (σ : ℝ) (k : ℕ) (upper high : Bool),
    (σ=1 ∨ σ=-1) ∧ a=primaryTreeCut i σ ρ hρ k upper high

lemma primaryCutOn_treeCut {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (hσ : σ=1 ∨ σ=-1) (j : ℕ) (upper high : Bool) :
    primaryCutOn ρ hρ i (primaryTreeCut i σ ρ hρ j upper high) :=
  ⟨σ,j,upper,high,hσ,rfl⟩

theorem primaryRayBands_leafCuts_on_coordinate {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (hσ : σ=1 ∨ σ=-1) (start count : ℕ)
    (j : (primaryRayBandsTree i σ ρ hρ start count).Leaf)
    (a : FlatPathCut d) (ha : a∈(primaryRayBandsTree i σ ρ hρ start count).leafCuts j) :
    primaryCutOn ρ hρ i a := by
  induction count generalizing start with
  | zero => simp [primaryRayBandsTree,FlatCutTree.leafCuts] at ha
  | succ count ih =>
    rcases j with (j | j) | j
    · simp only [primaryRayBandsTree,FlatCutTree.leafCuts,primaryTreeCut_with_high,List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · exact primaryCutOn_treeCut i σ ρ hρ hσ _ _ _
      · exact primaryCutOn_treeCut i σ ρ hρ hσ _ _ _
      · exact ih (start+1) j ha
    · simp only [primaryRayBandsTree,FlatCutTree.leafCuts,primaryTreeCut_with_high,
        List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl <;> exact primaryCutOn_treeCut i σ ρ hρ hσ _ _ _
    · simp only [primaryRayBandsTree,FlatCutTree.leafCuts,primaryTreeCut_with_high,
        List.mem_cons,List.not_mem_nil,or_false] at ha
      subst a
      exact primaryCutOn_treeCut i σ ρ hρ hσ _ _ _

theorem primaryRayEntry_left_leafCuts_on_coordinate {d : ℕ} (i : Fin d) (σ ρ : ℝ)
    (hρ : 0<ρ) (hσ : σ=1 ∨ σ=-1) (count : ℕ) (next : FlatCutTree d)
    (j : (primaryRayBandsTree i σ ρ hρ 0 count).Leaf ⊕ Unit)
    (a : FlatPathCut d) (ha : a∈(primaryRayEntryTree i σ ρ hρ count next).leafCuts (.inl j)) :
    primaryCutOn ρ hρ i a := by
  cases j with
  | inl j =>
    simp only [primaryRayEntryTree,FlatCutTree.leafCuts,primaryTreeCut_with_high,List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · exact primaryCutOn_treeCut i σ ρ hρ hσ _ _ _
    · exact primaryCutOn_treeCut i σ ρ hρ hσ _ _ _
    · exact primaryRayBands_leafCuts_on_coordinate i σ ρ hρ hσ 0 count j a ha
  | inr j =>
    simp only [primaryRayEntryTree,FlatCutTree.leafCuts,primaryTreeCut_with_high,
      List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> exact primaryCutOn_treeCut i σ ρ hρ hσ _ _ _

lemma primaryGlobalLeafCode_offset_le {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (offset : ℕ) (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (p : PrimaryGlobalLabel) (hj : primaryGlobalLeafCode coords count ρ hρ offset j=some p) :
    offset≤p.1.1 := by
  induction coords generalizing offset with
  | nil => simp [primaryGlobalLeafCode] at hj
  | cons i coords ih =>
    rcases j with j | (j | j)
    · have h := congrArg (Option.map fun p : PrimaryGlobalLabel => p.1.1) hj
      cases j <;> exact le_of_eq (by simpa [primaryGlobalLeafCode,primaryRayEntryLeafCode] using h)
    · have h := congrArg (Option.map fun p : PrimaryGlobalLabel => p.1.1) hj
      cases j <;> exact le_of_eq (by simpa [primaryGlobalLeafCode,primaryRayEntryLeafCode] using h)
    · have h : primaryGlobalLeafCode coords count ρ hρ (offset+1) j=some p := hj
      exact (Nat.le_succ _).trans (ih (offset+1) j h)

theorem primaryGlobalLeaf_cut_provenance {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (offset : ℕ) (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (p : PrimaryGlobalLabel) (hj : primaryGlobalLeafCode coords count ρ hρ offset j=some p)
    (a : FlatPathCut d) (ha : a∈(primaryGlobalFlatTree coords count ρ hρ).leafCuts j) :
    ∃ k : Fin coords.length,offset+(k:ℕ)≤p.1.1 ∧ primaryCutOn ρ hρ (coords.get k) a := by
  induction coords generalizing offset with
  | nil => simp [primaryGlobalLeafCode] at hj
  | cons i coords ih =>
    let next := primaryGlobalFlatTree coords count ρ hρ
    let neg := primaryRayEntryTree i (-1) ρ hρ count next
    have headCut (h : offset≤p.1.1) (hc : primaryCutOn ρ hρ i a) :
        ∃ k : Fin (i::coords).length,offset+(k:ℕ)≤p.1.1 ∧
          primaryCutOn ρ hρ ((i::coords).get k) a :=
      ⟨⟨0,by simp⟩,by simpa using h,hc⟩
    have hidx := primaryGlobalLeafCode_offset_le (i::coords) count ρ hρ offset j p hj
    rcases j with j | (j | j)
    · exact headCut hidx
        (primaryRayEntry_left_leafCuts_on_coordinate i 1 ρ hρ (Or.inl rfl) count neg j a ha)
    · apply headCut hidx
      change a∈primaryTreeCut i 1 ρ hρ 0 false false::neg.leafCuts (.inl j) at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact primaryCutOn_treeCut i 1 ρ hρ (Or.inl rfl) _ _ _
      · exact primaryRayEntry_left_leafCuts_on_coordinate i (-1) ρ hρ (Or.inr rfl) count next j a ha
    · have htail : primaryGlobalLeafCode coords count ρ hρ (offset+1) j=some p := hj
      change a∈primaryTreeCut i 1 ρ hρ 0 false false::
        primaryTreeCut i (-1) ρ hρ 0 false false::next.leafCuts j at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact headCut hidx (primaryCutOn_treeCut i 1 ρ hρ (Or.inl rfl) _ _ _)
      rcases List.mem_cons.mp ha with rfl | ha
      · exact headCut hidx (primaryCutOn_treeCut i (-1) ρ hρ (Or.inr rfl) _ _ _)
      obtain ⟨k,hk,hc⟩ := ih (offset+1) j htail ha
      refine ⟨k.succ,?_ ,hc⟩
      simp only [Fin.val_succ]
      omega

end HighDimPolya

end
end

/-! ## The diagonal rough block vanishes on the stable path part

The localization is made by multiplying both scalar Fourier weights
by the stable-set indicator. The zero conclusion is proved on the actual
operator using its double kernel; zero is never used as a substitute for it.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
set_option backward.isDefEq.respectTransparency false

def flatPathStableSet {d : ℕ} (cuts : List (FlatPathCut d)) : Set (Ambient d) :=
  {ξ | ∀ a∈cuts,a.OffTransition ξ}

lemma flatPathCut_measurableSet {d : ℕ} (a : FlatPathCut d) :
    MeasurableSet {ξ | a.OffTransition ξ} := by
  exact (measurableSet_le a.coordinate_measurable measurable_const).union
    (measurableSet_le measurable_const a.coordinate_measurable)

theorem flatPathStableSet_measurable {d : ℕ} (cuts : List (FlatPathCut d)) :
    MeasurableSet (flatPathStableSet cuts) := by
  induction cuts with
  | nil =>
    have h : flatPathStableSet ([] : List (FlatPathCut d))=Set.univ := by
      ext ξ
      simp [flatPathStableSet]
    rw [h]
    exact MeasurableSet.univ
  | cons a cuts ih =>
    have h : flatPathStableSet (a::cuts)=
        {ξ | a.OffTransition ξ}∩flatPathStableSet cuts := by
      ext ξ
      simp [flatPathStableSet]
    rw [h]
    exact (flatPathCut_measurableSet a).inter ih

namespace FlatSplitPath
variable {d K : ℕ}

theorem fromCuts_stable_row_dot (cuts : List (FlatPathCut d)) (ξ η : Ambient d)
    (hξ : (fromCuts cuts).weight ξ≠0) (hη : (fromCuts cuts).weight η≠0)
    (hoξ : ξ∈flatPathStableSet cuts) (hoη : η∈flatPathStableSet cuts) :
    (∑ k,(fromCuts cuts).system.rotation ξ (fromCuts cuts).selected k*
      (fromCuts cuts).system.rotation η (fromCuts cuts).selected k)=1 := by
  calc
    _=∑ k,(fromCuts cuts).system.rotation ξ (fromCuts cuts).selected k*
        (fromCuts cuts).system.rotation ξ (fromCuts cuts).selected k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [fromCuts_rows_eq cuts η ξ hη hξ hoη hoξ k]
    _=1 := by
      simpa only [ite_true] using
        (fromCuts cuts).system.row_dot ξ (fromCuts cuts).selected (fromCuts cuts).selected

def stableDiagonalRoughBlock (cuts : List (FlatPathCut d)) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  (fromCuts cuts).system.roughBlock hs hf ((flatPathStableSet cuts).indicator b)
    (hb.indicator (flatPathStableSet_measurable cuts).nullMeasurableSet) R hR e
      (fromCuts cuts).selected (fromCuts cuts).selected

theorem stableDiagonalRoughBlock_eq_zero (cuts : List (FlatPathCut d)) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) :
    stableDiagonalRoughBlock cuts hs hf b hb R hR e=0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [stableDiagonalRoughBlock,FlatPartitionSystem.roughBlock_double_kernel]
  simp only [zero_apply,inner_zero_right]
  apply integral_eq_zero_of_ae
  apply Filter.Eventually.of_forall
  intro p
  dsimp only
  by_cases hξ : p.1∈flatPathStableSet cuts
  · by_cases hη : p.2∈flatPathStableSet cuts
    · by_cases hbξ : (fromCuts cuts).weight p.1=0
      · change (fromCuts cuts).system.output p.1 (fromCuts cuts).selected=0 at hbξ
        simp [hbξ]
      · by_cases hbη : (fromCuts cuts).weight p.2=0
        · change (fromCuts cuts).system.output p.2 (fromCuts cuts).selected=0 at hbη
          simp [hbη]
        · rw [fromCuts_stable_row_dot cuts p.1 p.2 hbξ hbη hξ hη]
          simp
    · simp [Set.indicator_of_notMem hη]
  · simp [Set.indicator_of_notMem hξ]

end FlatSplitPath
end HighDimPolya

end
end

/-! ## Flat Tree Stable Diagonal Rough -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Matrix MeasureTheory ContinuousLinearMap
open scoped Real InnerProductSpace ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2750000

theorem FlatSplitProgram.split_other_rowAtOrigin {d N : ℕ} (p : FlatSplitProgram d N)
    (k i : FlatPartitionIndex N) (hi : i≠k) (a : FlatPathCut d) (σ : ℝ) (ξ : Ambient d)
    (hr : (⟨N,p,i⟩ : FlatSplitPath d).RowAtOrigin σ ξ) :
    (⟨N+1,p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable,some i⟩ :
      FlatSplitPath d).RowAtOrigin σ ξ := by
  intro j
  change (p.evaluate.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable).rotation
    ξ (some i) j=(if j=some p.originalColumn then σ else 0)
  cases j with
  | none => rw [FlatPartitionSystem.split_row_unchanged_new _ _ _ _ _ _ _ _ _ hi]; rfl
  | some j =>
    rw [FlatPartitionSystem.split_row_unchanged _ _ _ _ _ _ _ _ _ hi]
    have h := hr j
    change p.evaluate.rotation ξ i j=(if j=p.originalColumn then σ else 0) at h
    rw [h]
    by_cases he : j=p.originalColumn
    · simp [he]
    · have hh : (some j : Option (FlatPartitionIndex N))≠some p.originalColumn :=
        fun hs => he (Option.some.inj hs)
      simp only [ite_eq_right he,ite_eq_right hh]

namespace FlatCutTree
variable {d : ℕ}

theorem run_other_rowAtOrigin (T : FlatCutTree d) {N : ℕ} (p : FlatSplitProgram d N)
    (k i : FlatPartitionIndex N) (hi : i≠k) (σ : ℝ) (ξ : Ambient d)
    (hr : (⟨N,p,i⟩ : FlatSplitPath d).RowAtOrigin σ ξ) :
    let v := T.run p k
    (⟨v.length,v.program,v.embed i⟩ : FlatSplitPath d).RowAtOrigin σ ξ := by
  induction T generalizing N with
  | leaf => exact hr
  | branch a high low ihh ihl =>
    let ps := p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable
    let ph := high.run ps (some k)
    let pl := low.run ph.program (ph.embed none)
    have hs := p.split_other_rowAtOrigin k i hi a σ ξ hr
    have hh := ihh ps (some k) (some i) (fun h => hi (Option.some.inj h)) hs
    have hn : ph.embed (some i)≠ph.embed none :=
      (high.run_embed_injective ps (some k)).ne (by simp)
    exact ihl ph.program (ph.embed none) (ph.embed (some i)) hn hh

theorem run_leaf_rowAtOrigin (T : FlatCutTree d) {N : ℕ} (p : FlatSplitProgram d N)
    (k : FlatPartitionIndex N) (j : T.Leaf) (σ : ℝ) (ξ : Ambient d)
    (hr : (⟨N,p,k⟩ : FlatSplitPath d).RowAtOrigin σ ξ)
    (hn : ∀ a∈T.leafCuts j,a.factor ξ≠0) (ho : ∀ a∈T.leafCuts j,a.OffTransition ξ) :
    let v := T.run p k
    (⟨v.length,v.program,v.leaves j⟩ : FlatSplitPath d).RowAtOrigin
      (σ*((T.leafCuts j).map FlatPathCut.endpointSign).prod) ξ := by
  induction T generalizing N σ with
  | leaf =>
    simpa only [run,leafCuts,List.map_nil,List.prod_nil,mul_one] using hr
  | branch a high low ihh ihl =>
    let ps := p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable
    let ph := high.run ps (some k)
    let pl := low.run ph.program (ph.embed none)
    cases j with
    | inl j =>
      let u := {a with high := true}
      have hu : u∈(FlatCutTree.branch a high low).leafCuts (.inl j) :=
        List.mem_cons_self
      have hs := (⟨N,p,k⟩ : FlatSplitPath d).step_rowAtOrigin u σ ξ hr (hn u hu) (ho u hu)
      have ht := ihh ps (some k) j (σ*u.endpointSign) hs
        (fun b hb => hn b (List.mem_cons_of_mem u hb))
        (fun b hb => ho b (List.mem_cons_of_mem u hb))
      have hne : ph.leaves j≠ph.embed none :=
        high.run_leaf_ne_other ps (some k) none (by simp) j
      have hh := low.run_other_rowAtOrigin ph.program (ph.embed none) (ph.leaves j) hne
        (σ*u.endpointSign*((high.leafCuts j).map FlatPathCut.endpointSign).prod) ξ ht
      simpa only [run,leafCuts,List.map_cons,List.prod_cons,mul_assoc] using hh
    | inr j =>
      let u := {a with high := false}
      have hu : u∈(FlatCutTree.branch a high low).leafCuts (.inr j) :=
        List.mem_cons_self
      have hs := (⟨N,p,k⟩ : FlatSplitPath d).step_rowAtOrigin u σ ξ hr (hn u hu) (ho u hu)
      have ht := high.run_other_rowAtOrigin ps (some k) none (by simp)
        (σ*u.endpointSign) ξ hs
      have hh := ihl ph.program (ph.embed none) j (σ*u.endpointSign) ht
        (fun b hb => hn b (List.mem_cons_of_mem u hb))
        (fun b hb => ho b (List.mem_cons_of_mem u hb))
      simpa only [run,leafCuts,List.map_cons,List.prod_cons,mul_assoc] using hh

theorem fromOne_leaf_rowAtOrigin (T : FlatCutTree d) (j : T.Leaf) (ξ : Ambient d)
    (hn : T.fromOne.program.evaluate.output ξ (T.fromOne.leaves j)≠0)
    (hs : ξ∈flatPathStableSet (T.leafCuts j)) :
    (⟨T.fromOne.length,T.fromOne.program,T.fromOne.leaves j⟩ : FlatSplitPath d).RowAtOrigin
      (((T.leafCuts j).map FlatPathCut.endpointSign).prod) ξ := by
  rw [T.fromOne_leaf_weight] at hn
  simpa only [fromOne,one_mul] using T.run_leaf_rowAtOrigin .initial () j 1 ξ
    (FlatSplitPath.initial_rowAtOrigin ξ) (flatTree_path_factor_ne_zero _ _ hn) hs

theorem fromOne_stable_leaf_row_dot (T : FlatCutTree d) (j : T.Leaf) (ξ η : Ambient d)
    (hn₁ : T.fromOne.program.evaluate.output ξ (T.fromOne.leaves j)≠0)
    (hn₂ : T.fromOne.program.evaluate.output η (T.fromOne.leaves j)≠0)
    (hs₁ : ξ∈flatPathStableSet (T.leafCuts j)) (hs₂ : η∈flatPathStableSet (T.leafCuts j)) :
    (∑ k,T.fromOne.program.evaluate.rotation ξ (T.fromOne.leaves j) k*
      T.fromOne.program.evaluate.rotation η (T.fromOne.leaves j) k)=1 := by
  calc
    _ = ∑ k,T.fromOne.program.evaluate.rotation ξ (T.fromOne.leaves j) k*
        T.fromOne.program.evaluate.rotation ξ (T.fromOne.leaves j) k := by
      apply Finset.sum_congr rfl
      intro k _
      have hl := T.fromOne_leaf_rowAtOrigin j ξ hn₁ hs₁ k
      have hr := T.fromOne_leaf_rowAtOrigin j η hn₂ hs₂ k
      exact congrArg (fun a => T.fromOne.program.evaluate.rotation ξ (T.fromOne.leaves j) k*a)
        (hr.trans hl.symm)
    _ = 1 := by simpa only [ite_true] using
      T.fromOne.program.evaluate.row_dot ξ (T.fromOne.leaves j) (T.fromOne.leaves j)

theorem stableLeafRoughBlock_eq_zero (T : FlatCutTree d) (j : T.Leaf) {K : ℕ}
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) :
    T.fromOne.program.evaluate.roughBlock hs hf ((flatPathStableSet (T.leafCuts j)).indicator b)
      (hb.indicator (flatPathStableSet_measurable (T.leafCuts j)).nullMeasurableSet) R hR e
        (T.fromOne.leaves j) (T.fromOne.leaves j)=0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [FlatPartitionSystem.roughBlock_double_kernel]
  simp only [zero_apply,inner_zero_right]
  apply integral_eq_zero_of_ae
  apply Filter.Eventually.of_forall
  intro p
  dsimp only
  by_cases hξ : p.1∈flatPathStableSet (T.leafCuts j)
  · by_cases hη : p.2∈flatPathStableSet (T.leafCuts j)
    · by_cases hn₁ : T.fromOne.program.evaluate.output p.1 (T.fromOne.leaves j)=0
      · simp [hn₁]
      · by_cases hn₂ : T.fromOne.program.evaluate.output p.2 (T.fromOne.leaves j)=0
        · simp [hn₂]
        · rw [T.fromOne_stable_leaf_row_dot j p.1 p.2 hn₁ hn₂ hξ hη]
          simp
    · simp [Set.indicator_of_notMem hη]
  · simp [Set.indicator_of_notMem hξ]

end FlatCutTree
end HighDimPolya

end
end

/-! ## Flat Rough Endpoint Weights -/

@[expose] public section
noncomputable section
namespace HighDimPolya.FlatPartitionSystem
open MeasureTheory
open scoped ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {d K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : FlatPartitionSystem d ι)

lemma liftedFourierRowBy_component_add (ref : Bool)
    (b c : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (hc : MemLp c 2 (angularFrequencyMeasure d)) (R : ℝ) (hR : R≠0)
    (e : Fin K → Fin d) (i : ι) :
    (S.liftedFourierRowBy ref (b+c) (hb.add hc) R hR e i).component=
      (S.liftedFourierRowBy ref b hb R hR e i).component+
        (S.liftedFourierRowBy ref c hc R hR e i).component := by
  funext j
  apply Lp.ext
  filter_upwards [(S.liftedFourierRowBy ref (b+c) (hb.add hc) R hR e i).component_coeFn j,
    (S.liftedFourierRowBy ref b hb R hR e i).component_coeFn j,
    (S.liftedFourierRowBy ref c hc R hR e i).component_coeFn j,
    Lp.coeFn_add ((S.liftedFourierRowBy ref b hb R hR e i).component j)
      ((S.liftedFourierRowBy ref c hc R hR e i).component j)] with ξ hsum hb' hc' h
  simp only [Pi.add_apply,hsum,h,hb',hc',liftedFourierRowBy_weight,liftedFourierRowBy_row,
    Complex.ofReal_add,add_mul]

def roughBlockOf {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (b c : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (hc : MemLp c 2 (angularFrequencyMeasure d)) (R : ℝ) (hR : R≠0)
    (e : Fin K → Fin d) (i j : ι) :
    Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d) :=
  let r := actualRoughPositionData hs hf
  r.unitRowProduct (S.liftedFourierRowBy false b hb R hR e i)
    (S.liftedFourierRowBy false c hc R hR e j)-
  r.unitRowProduct (S.liftedFourierRowBy true b hb R hR e i)
    (S.liftedFourierRowBy true c hc R hR e j)

theorem roughBlockOf_same {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι) :
    S.roughBlockOf hs hf b b hb hb R hR e i j=S.roughBlock hs hf b hb R hR e i j := rfl

theorem roughBlockOf_congr {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    {b₁ b₂ c₁ c₂ : Ambient d → ℝ} (hb₁ : MemLp b₁ 2 (angularFrequencyMeasure d))
    (hb₂ : MemLp b₂ 2 (angularFrequencyMeasure d)) (hc₁ : MemLp c₁ 2 (angularFrequencyMeasure d))
    (hc₂ : MemLp c₂ 2 (angularFrequencyMeasure d)) (h₁ : b₁=b₂) (h₂ : c₁=c₂)
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι) :
    S.roughBlockOf hs hf b₁ c₁ hb₁ hc₁ R hR e i j=
      S.roughBlockOf hs hf b₂ c₂ hb₂ hc₂ R hR e i j := by
  subst b₂
  subst c₂
  rfl

theorem roughBlockOf_add_left {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (b c a : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (hc : MemLp c 2 (angularFrequencyMeasure d)) (ha : MemLp a 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι) :
    S.roughBlockOf hs hf (b+c) a (hb.add hc) ha R hR e i j=
      S.roughBlockOf hs hf b a hb ha R hR e i j+S.roughBlockOf hs hf c a hc ha R hR e i j := by
  simp only [roughBlockOf,SignedPositionData.unitRowProduct]
  rw [S.liftedFourierRowBy_component_add false b c hb hc R hR e i,
    S.liftedFourierRowBy_component_add true b c hb hc R hR e i]
  simp only [SignedPositionData.rowProduct_add_left_rows]
  abel

theorem roughBlockOf_add_right {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (b c a : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (hc : MemLp c 2 (angularFrequencyMeasure d)) (ha : MemLp a 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι) :
    S.roughBlockOf hs hf a (b+c) ha (hb.add hc) R hR e i j=
      S.roughBlockOf hs hf a b ha hb R hR e i j+S.roughBlockOf hs hf a c ha hc R hR e i j := by
  simp only [roughBlockOf,SignedPositionData.unitRowProduct]
  rw [S.liftedFourierRowBy_component_add false b c hb hc R hR e j,
    S.liftedFourierRowBy_component_add true b c hb hc R hR e j]
  simp only [SignedPositionData.rowProduct_add_right_rows]
  abel

theorem roughBlockOf_traceNorm_le (hd : 0<d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (b c : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (hc : MemLp c 2 (angularFrequencyMeasure d)) (R : ℝ) (hR : R≠0)
    (e : Fin K → Fin d) (i j : ι) :
    extendedTraceNorm (S.roughBlockOf hs hf b c hb hc R hR e i j)≤
      ENNReal.ofReal ((16*realVolume Ω*heatDeficit Ω ((d:ℝ)/2))*
        Real.sqrt (∫ ξ,(b ξ*S.output ξ i)^2 ∂angularFrequencyMeasure d)*
        Real.sqrt (∫ ξ,(c ξ*S.output ξ j)^2 ∂angularFrequencyMeasure d)) :=
  actualRoughDifferenceBlock_traceNorm_le hd hs hp hf
    (S.fourierRow b hb R hR e i) (S.fourierRow c hc R hR e j)
    (S.referenceFourierRow b hb R hR e i) (S.referenceFourierRow c hc R hR e j) rfl rfl

end HighDimPolya.FlatPartitionSystem

end
end

/-! ## Flat Tree Diagonal Transition -/

@[expose] public section
noncomputable section
namespace HighDimPolya.FlatCutTree
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

theorem diagonal_rough_traceNorm_le_pathTransition {d K : ℕ} (hd : 0<d)
    (T : FlatCutTree d) (j : T.Leaf)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) :
    let Q := T.fromOne.program.evaluate
    let k := T.fromOne.leaves j
    let c := (flatPathStableSet (T.leafCuts j))ᶜ.indicator b
    extendedTraceNorm (Q.roughBlock hs hf b hb R hR e k k)≤
      ENNReal.ofReal ((32*realVolume Ω*heatDeficit Ω ((d:ℝ)/2))*
        Real.sqrt (∫ ξ,(c ξ*Q.output ξ k)^2 ∂angularFrequencyMeasure d)*
        Real.sqrt (∫ ξ,(b ξ*Q.output ξ k)^2 ∂angularFrequencyMeasure d)) := by
  dsimp only
  let Q := T.fromOne.program.evaluate
  let k := T.fromOne.leaves j
  let A := flatPathStableSet (T.leafCuts j)
  let g := A.indicator b
  let c := Aᶜ.indicator b
  have hA : MeasurableSet A := flatPathStableSet_measurable (T.leafCuts j)
  have hg : MemLp g 2 (angularFrequencyMeasure d) := hb.indicator hA.nullMeasurableSet
  have hc : MemLp c 2 (angularFrequencyMeasure d) := hb.indicator hA.compl.nullMeasurableSet
  let D := fun (x y : Ambient d → ℝ) (hx : MemLp x 2 (angularFrequencyMeasure d))
      (hy : MemLp y 2 (angularFrequencyMeasure d)) =>
    Q.roughBlockOf hs hf x y hx hy R hR e k k
  let M := fun w : Ambient d → ℝ => ∫ ξ,(w ξ*Q.output ξ k)^2 ∂angularFrequencyMeasure d
  let L := 16*realVolume Ω*heatDeficit Ω ((d:ℝ)/2)
  have hL : 0≤L := mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    (heatDeficit_bounds hd hs hp hf (by positivity)).1.le
  have hsplit : g+c=b := by
    funext ξ
    by_cases hξ : ξ∈A <;> simp [g,c,hξ]
  have heq : Q.roughBlock hs hf b hb R hR e k k=D c b hc hb+D g c hg hc := by
    have hzero : D g g hg hg=0 := by
      dsimp only [D]
      rw [Q.roughBlockOf_same]
      exact T.stableLeafRoughBlock_eq_zero j hs hf b hb R hR e
    have hr : D g b hg hb=D g g hg hg+D g c hg hc :=
      (Q.roughBlockOf_congr hs hf hg hg hb (hg.add hc) rfl hsplit.symm R hR e k k).trans
        (Q.roughBlockOf_add_right hs hf g c g hg hc hg R hR e k k)
    calc
      _ = D b b hb hb := (Q.roughBlockOf_same hs hf b hb R hR e k k).symm
      _ = D (g+c) b (hg.add hc) hb :=
        Q.roughBlockOf_congr hs hf hb (hg.add hc) hb hb hsplit.symm rfl R hR e k k
      _ = D g b hg hb+D c b hc hb :=
        Q.roughBlockOf_add_left hs hf g c b hg hc hb R hR e k k
      _ = _ := by rw [hr,hzero,zero_add,add_comm]
  have hMInt (w : Ambient d → ℝ) (hw : MemLp w 2 (angularFrequencyMeasure d)) :
      Integrable (fun ξ => (w ξ*Q.output ξ k)^2) (angularFrequencyMeasure d) := by
    have hh := (Q.weighted_output_memLp w hw k).integrable_norm_pow (by decide : (2:ℕ)≠0)
    simpa only [Real.norm_eq_abs,sq_abs] using hh
  have hM : M g≤M b := by
    apply integral_mono (hMInt g hg) (hMInt b hb)
    intro ξ
    by_cases hξ : ξ∈A
    · simp [g,hξ]
    · simp [g,hξ,sq_nonneg]
  have h₁ : extendedTraceNorm (D c b hc hb)≤
      ENNReal.ofReal (L*Real.sqrt (M c)*Real.sqrt (M b)) :=
    Q.roughBlockOf_traceNorm_le hd hs hp hf c b hc hb R hR e k k
  have h₂ : extendedTraceNorm (D g c hg hc)≤
      ENNReal.ofReal (L*Real.sqrt (M b)*Real.sqrt (M c)) := by
    apply (Q.roughBlockOf_traceNorm_le hd hs hp hf g c hg hc R hR e k k).trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) hL) (Real.sqrt_nonneg _))
  rw [heq]
  apply (extendedTraceNorm_add_le _ _).trans
  apply (add_le_add h₁ h₂).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  change L*Real.sqrt (M c)*Real.sqrt (M b)+L*Real.sqrt (M b)*Real.sqrt (M c)=
    (32*realVolume Ω*heatDeficit Ω ((d:ℝ)/2))*Real.sqrt (M c)*Real.sqrt (M b)
  dsimp only [L]
  ring

end HighDimPolya.FlatCutTree

end
end

/-! ## Source Diagonal Rough -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2850000

theorem SourceCellMask.cutTree_offTransition_of_endpoints {d K : ℕ} (e : Fin K → Fin d)
    (ss : List (SourceCellMask K)) (ξ : Ambient d)
    (h : ∀ s∈ss,s.mask (selectedCoordinates e ξ)=0 ∨ s.mask (selectedCoordinates e ξ)=1) :
    ∀ j : (SourceCellMask.cutTree e ss).Leaf,
      ξ∈flatPathStableSet ((SourceCellMask.cutTree e ss).leafCuts j) := by
  induction ss with
  | nil => intro j a ha; simp [SourceCellMask.cutTree,FlatCutTree.leafCuts] at ha
  | cons s ss ih =>
    have hcut (b : Bool) : (s.split.pathCut e b).OffTransition ξ := by
      change s.mask (selectedCoordinates e ξ) ≤ 1/2-1/8 ∨
        1/2+1/8 ≤ s.mask (selectedCoordinates e ξ)
      rcases h s List.mem_cons_self with hs | hs <;> rw [hs] <;> norm_num
    have htail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    intro j a ha
    cases j with
    | inl j =>
      simp only [SourceCellMask.cutTree,FlatCutTree.leafCuts,List.mem_cons,List.not_mem_nil,
        or_false] at ha
      subst a
      exact hcut true
    | inr j =>
      simp only [SourceCellMask.cutTree,FlatCutTree.leafCuts,List.mem_cons] at ha
      rcases ha with ha | ha
      · subst a
        exact hcut false
      · exact htail j a ha

theorem SourceCellMask.endpoints_of_notMem_exceptionalSet {K : ℕ}
    (ss : List (SourceCellMask K)) {z : Ambient K}
    (hz : z∉SourceCellMask.exceptionalSet ss) :
    ∀ s∈ss,s.mask z=0 ∨ s.mask z=1 := by
  intro s hs
  have hb := s.bounds z
  by_cases h0 : s.mask z=0
  · exact Or.inl h0
  by_cases h1 : s.mask z=1
  · exact Or.inr h1
  exact False.elim (hz (Or.inl ⟨s,hs,lt_of_le_of_ne hb.1 (fun h => h0 h.symm),
    lt_of_le_of_ne hb.2 h1⟩))

theorem primaryCellRefined_pathTransition_subset {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (SourceCellMask K))
    (i : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (j : (primaryCellGraft coords count J₂ ρ hρ e ss i).Leaf) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    let G := primaryCellGraft coords count J₂ ρ hρ e ss
    let U := primaryCellRefinedTree coords count J₂ ρ hρ e ss
    (flatPathStableSet (U.leafCuts (T.bindLeaf G i j)))ᶜ⊆
      (flatPathStableSet (T.leafCuts i))ᶜ ∪ selectedCoordinates e ⁻¹' SourceCellMask.exceptionalSet ss := by
  dsimp only
  let T := primaryGlobalFlatTree coords count ρ hρ
  let G := primaryCellGraft coords count J₂ ρ hρ e ss
  intro ξ hξ
  by_cases hprimary : ξ∈flatPathStableSet (T.leafCuts i)
  · apply Or.inr
    change selectedCoordinates e ξ∈SourceCellMask.exceptionalSet ss
    by_contra hmask
    apply hξ
    have hlocal : ∀ q : (G i).Leaf, ξ∈flatPathStableSet ((G i).leafCuts q) := by
      let stable := fun B : FlatCutTree d => ∀ q : B.Leaf,ξ∈flatPathStableSet (B.leafCuts q)
      change stable (G i)
      unfold G primaryCellGraft
      split
      · exact SourceCellMask.cutTree_offTransition_of_endpoints e ss ξ
          (SourceCellMask.endpoints_of_notMem_exceptionalSet ss hmask)
      · intro q a ha
        simp [FlatCutTree.leafCuts] at ha
    change ξ∈flatPathStableSet ((T.bind G).leafCuts (T.bindLeaf G i j))
    rw [T.bindLeaf_cuts]
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hprimary a h
    · exact hlocal j a h
  · exact Or.inl hprimary

theorem sourceActualLeafDiagonal_rough_traceNorm_le_transition {n K : ℕ}
    (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (T : FlatCutTree ((n+K)+1)) (j : T.Leaf)
    (Ω : Set (Ambient ((n+K)+1))) (hΩ : MeasurableSet Ω) (hpos : 0<volume Ω) (hf : volume Ω<⊤) :
    let d := (n+K)+1
    let Q := T.fromOne.program.evaluate
    let row := T.fromOne.leaves j
    let A := flatPathStableSet (T.leafCuts j)
    let mTransition := ∫ ξ in Aᶜ,(Q.output ξ row)^2*
      sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ ∂angularFrequencyMeasure d
    extendedTraceNorm (sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      T.fromOne.program (actualRoughPositionData hΩ hf) row row)≤
      ENNReal.ofReal ((32*realVolume Ω*heatDeficit Ω ((d:ℝ)/2))*
        Real.sqrt mTransition*Real.sqrt (Q.sourceOutputMass t R M e a row)) := by
  dsimp only
  let d := (n+K)+1
  let Q := T.fromOne.program.evaluate
  let row := T.fromOne.leaves j
  let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
  let b := fun ξ => Real.sqrt (Γ ξ)
  let A := flatPathStableSet (T.leafCuts j)
  have hA : MeasurableSet A := flatPathStableSet_measurable _
  have hb : MemLp b 2 (angularFrequencyMeasure d) :=
    sourceShiftMajorantSqrtReal_memLp hK t R M hR hscale hd e he a ha S hS hsum
  have hΓ (ξ : Ambient d) : 0≤Γ ξ := sourceShiftMajorant_nonneg _ _ _ _ _ _ ha ξ
  have heq : (∫ ξ,(Aᶜ.indicator b ξ*Q.output ξ row)^2 ∂angularFrequencyMeasure d)=
      ∫ ξ in Aᶜ,(Q.output ξ row)^2*Γ ξ ∂angularFrequencyMeasure d := by
    rw [← integral_indicator hA.compl]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro ξ
    change (Aᶜ.indicator b ξ*Q.output ξ row)^2=
      Aᶜ.indicator (fun η => (Q.output η row)^2*Γ η) ξ
    by_cases hξ : ξ∈Aᶜ
    · rw [indicator_of_mem hξ,indicator_of_mem hξ,mul_pow,show (b ξ)^2=Γ ξ from Real.sq_sqrt (hΓ ξ)]
      exact mul_comm _ _
    · simp [indicator_of_notMem hξ]
  have hh := T.diagonal_rough_traceNorm_le_pathTransition (by omega) j hΩ hpos hf b hb R
    (primaryBlock_radius_ne_zero hK R hR) e
  change extendedTraceNorm (Q.roughBlock hΩ hf b hb R (primaryBlock_radius_ne_zero hK R hR) e row row)≤
    ENNReal.ofReal ((32*realVolume Ω*heatDeficit Ω ((d:ℝ)/2))*
      Real.sqrt (∫ ξ,(Aᶜ.indicator b ξ*Q.output ξ row)^2 ∂angularFrequencyMeasure d)*
      Real.sqrt (∫ ξ,(b ξ*Q.output ξ row)^2 ∂angularFrequencyMeasure d)) at hh
  have hwhole : (∫ ξ,(b ξ*Q.output ξ row)^2 ∂angularFrequencyMeasure d)=
      Q.sourceOutputMass t R M e a row := sourceOutput_sqrt_mass Q t R M e a ha row
  rw [heq,hwhole] at hh
  change extendedTraceNorm (Q.roughBlock hΩ hf b hb R (primaryBlock_radius_ne_zero hK R hR) e row row)≤_
  exact hh

end HighDimPolya

end
end
