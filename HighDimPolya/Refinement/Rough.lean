/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Primary.Sums
public import HighDimPolya.Refinement.Radius
public import HighDimPolya.Resolvent.Weights
import Mathlib.Tactic

/-! # Refined rough terms and label costs -/

/-! ## Localized Gaussian Costs -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

lemma normalizedGaussianCut_mono {K : ℕ} {β : ℝ} (hβ : 0<β)
    {A B : Set (Ambient K)} (hAB : A⊆B) :
    normalizedGaussianCut β A≤normalizedGaussianCut β B := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact setIntegral_mono_set (integrable_volume_gaussian hβ).integrableOn
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
    (Filter.Eventually.of_forall hAB)

theorem SourceAngularNet.normalizedGaussianCut_conical {K : ℕ} {δ : ℝ}
    (P : SourceAngularNet K δ) (hK : 0<K) (l h : ℝ) (i : ↥P.sites × SourceRadialBand)
    {β : ℝ} (hβ : 0<β) :
    normalizedGaussianCut β (P.conical l h i)=
      (P.areaFraction i.1).toReal*normalizedGaussianCut β (i.2.region l h : Set (Ambient K)) := by
  let G := fun z : Ambient K => Real.exp (-β*‖z‖^2)
  let A := P.conical l h i
  let B : Set (Ambient K) := i.2.region l h
  have hG : Integrable G := integrable_volume_gaussian hβ
  have hA : (∫⁻ z in A,ENNReal.ofReal (G z))=ENNReal.ofReal (∫ z in A,G z) :=
    (ofReal_integral_eq_lintegral_ofReal hG.integrableOn
      (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))).symm
  have hB : (∫⁻ z in B,ENNReal.ofReal (G z))=ENNReal.ofReal (∫ z in B,G z) :=
    (ofReal_integral_eq_lintegral_ofReal hG.integrableOn
      (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))).symm
  have hh := P.conical_lintegral_eq_areaFraction hK l h i
    (fun r => ENNReal.ofReal (Real.exp (-β*r^2))) (by fun_prop)
  change (∫⁻ z in A,ENNReal.ofReal (G z))=P.areaFraction i.1*(∫⁻ z in B,ENNReal.ofReal (G z)) at hh
  rw [hA,hB] at hh
  have he := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (integral_nonneg (fun _ => (Real.exp_pos _).le)),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => (Real.exp_pos _).le))] at he
  change (∫ z in A,G z)/Real.sqrt π^K=(P.areaFraction i.1).toReal*((∫ z in B,G z)/Real.sqrt π^K)
  rw [he,mul_div_assoc]

theorem sourceRetainedGaussian_toReal_eq_normalizedGaussianCut {K : ℕ}
    {Z : Set (Ambient K)} (hZ : MeasurableSet Z) :
    (sourceRetainedGaussian K Z).toReal=normalizedGaussianCut 1 Z := by
  let G := fun z : Ambient K => Real.exp (-(1:ℝ)*‖z‖^2)
  have hπ : π^(-(K:ℝ)/2)=(Real.sqrt π^K)⁻¹ := by
    rw [show -(K:ℝ)/2= -((K:ℝ)/2) by ring,Real.rpow_neg Real.pi_nonneg,
      Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul Real.pi_nonneg]
    congr 2
    ring
  rw [sourceRetainedGaussian_density,withDensity_apply _ hZ,hπ]
  change (∫⁻ z in Z,ENNReal.ofReal ((Real.sqrt π^K)⁻¹*Real.exp (-‖z‖^2))).toReal=_
  simp only [show ∀ z : Ambient K,Real.exp (-‖z‖^2)=G z from by intro z; simp [G]]
  have hi : Integrable G := integrable_volume_gaussian (by norm_num : (0:ℝ)<1)
  have hpos (z : Ambient K) : 0≤(Real.sqrt π^K)⁻¹*G z :=
    mul_nonneg (by positivity) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _).integrableOn
      (Filter.Eventually.of_forall hpos),
    ENNReal.toReal_ofReal (integral_nonneg hpos),
    integral_const_mul]
  unfold normalizedGaussianCut
  ring

theorem normalizedGaussianCut_le_sqrt_retainedGaussian {K : ℕ}
    {β C : ℝ} (hβ : 3/4≤β) (hβ' : β≤1) (hC : (K:ℝ)*(1-β)≤C)
    {Z : Set (Ambient K)} (hZ : MeasurableSet Z) :
    normalizedGaussianCut β Z≤Real.exp C*Real.sqrt (sourceRetainedGaussian K Z).toReal := by
  let μ := (volume : Measure (Ambient K)).restrict Z
  let f := fun z : Ambient K => Real.exp (-(1/2:ℝ)*‖z‖^2)
  let g := fun z : Ambient K => Real.exp (-(β-1/2)*‖z‖^2)
  let α := 2*β-1
  let D := Real.sqrt π^K
  have hD : 0<D := by dsimp [D]; positivity
  have hα : 0<α := by dsimp [α]; linarith
  have hf (z : Ambient K) : (f z)^2=Real.exp (-(1:ℝ)*‖z‖^2) := by
    dsimp [f]
    rw [← Real.exp_natCast_mul]
    congr 1
    norm_num; ring
  have hg (z : Ambient K) : (g z)^2=Real.exp (-α*‖z‖^2) := by
    dsimp [g,α]
    rw [← Real.exp_natCast_mul]
    congr 1
    norm_num; ring
  have hfg (z : Ambient K) : f z*g z=Real.exp (-β*‖z‖^2) := by
    dsimp [f,g]
    rw [← Real.exp_add]
    congr 1
    ring
  have hfi : Integrable (fun z => (f z)^2) μ := by
    simp_rw [hf]
    exact (integrable_volume_gaussian (by norm_num : (0:ℝ)<1)).integrableOn
  have hgi : Integrable (fun z => (g z)^2) μ := by
    simp_rw [hg]
    exact (integrable_volume_gaussian hα).integrableOn
  have hCS := integral_nonneg_product_le_sqrt
    (μ := μ)
    (show Continuous f from by dsimp [f]; fun_prop).aestronglyMeasurable
    (show Continuous g from by dsimp [g]; fun_prop).aestronglyMeasurable hfi hgi
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hh := div_le_div_of_nonneg_right hCS.2 hD.le
  have he :
      Real.sqrt (∫ z,(f z)^2 ∂μ)*Real.sqrt (∫ z,(g z)^2 ∂μ)/D=
        Real.sqrt ((∫ z,(f z)^2 ∂μ)/D)*Real.sqrt ((∫ z,(g z)^2 ∂μ)/D) := by
    have hf₀ : 0≤∫ z,(f z)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
    have hg₀ : 0≤∫ z,(g z)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
    rw [Real.sqrt_div hf₀ D,Real.sqrt_div hg₀ D,div_mul_div_comm,
      ← pow_two (Real.sqrt D),Real.sq_sqrt hD.le]
  rw [he] at hh
  simp_rw [hf,hg,hfg] at hh
  change normalizedGaussianCut β Z≤Real.sqrt (normalizedGaussianCut 1 Z)*
    Real.sqrt (normalizedGaussianCut α Z) at hh
  have ha : normalizedGaussianCut α Z≤Real.exp (2*C) := by
    apply (normalizedGaussianCut_mono hα (subset_univ Z)).trans
    rw [normalizedGaussianCut,Measure.restrict_univ,
      normalized_retainedGaussian_integral K hα]
    apply retainedGaussian_rpow_le (by dsimp [α]; linarith) (by dsimp [α]; linarith)
    dsimp [α]
    nlinarith only [hC]
  have hs := Real.sqrt_le_sqrt ha
  have hs₀ : Real.sqrt (Real.exp (2*C))=Real.exp C := by
    rw [two_mul,Real.exp_add,← pow_two,Real.sqrt_sq (Real.exp_pos _).le]
  rw [hs₀] at hs
  rw [sourceRetainedGaussian_toReal_eq_normalizedGaussianCut hZ]
  exact hh.trans ((mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))

end HighDimPolya

end
end

/-! ## Primary Refined Child Mass -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem angular_weighted_sourceShiftMajorant_localized {n J K : ℕ} (hn : 0<n) (hK : 1≤K)
    (hρ : 1/2≤retainedRadialRate (((((n+1)+J)+K:ℕ):ℝ)/2) ((J+K)+1))
    (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+2)≤((n+1)+J)+K)
    (hβ : 0<retainedPrimaryShiftRate (((n+1)+J)+K) J K t M)
    (e : Fin K → Fin (((n+1)+J)+K)) (he : Function.Injective e)
    (a : Fin (((n+1)+J)+K) → ℝ) (ha : ∀ i,0≤a i)
    (hwidth : ∀ k,a (e k)≤1/(K:ℝ)) (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
    (g : Fin J → Fin ((n+1)+J)) (hg : Function.Injective g)
    (B : Set (Ambient J)) (hB : MeasurableSet B)
    (Z : Set (Ambient K)) (hZ : MeasurableSet Z)
    (w : Ambient (((n+1)+J)+K) → ℝ) (hw : Measurable w) (hw₁ : ∀ ξ,|w ξ|≤1)
    (hsupp : ∀ ξ,w ξ≠0 → ξ∈retainedPrimaryDomain e he g hg B Z) :
    let d := ((n+1)+J)+K
    let F := fun ξ => (w ξ)^2*sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ
    Integrable F (angularFrequencyMeasure d) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure d)≤
      radialWeylDensity d*retainedPrimaryShiftConstant t M S*
        normalizedGaussianCut (1/4) B*normalizedGaussianCut (retainedPrimaryShiftRate d J K t M) Z := by
  dsimp only
  let d := ((n+1)+J)+K
  let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
  let D := retainedPrimaryDomain e he g hg B Z
  let F := fun ξ => (w ξ)^2*Γ ξ
  have hD : MeasurableSet D := measurableSet_retainedPrimaryDomain e he g hg hB hZ
  have hΓ : Integrable Γ (angularFrequencyMeasure d) :=
    (angular_sourceShiftMajorant_mass hK t R M hR hscale hd e he a ha S hS hsum).1
  have hf₀ (ξ : Ambient d) : 0≤F ξ :=
    mul_nonneg (sq_nonneg _) (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _)
  have hle (ξ : Ambient d) : F ξ≤D.indicator Γ ξ := by
    by_cases hξ : ξ∈D
    · rw [indicator_of_mem hξ]
      have hw₂ := pow_le_pow_left₀ (abs_nonneg (w ξ)) (hw₁ ξ) 2
      rw [sq_abs,one_pow] at hw₂
      exact mul_le_of_le_one_left (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _) hw₂
    · rw [indicator_of_notMem hξ]
      have hz : w ξ=0 := by by_contra hz; exact hξ (hsupp ξ hz)
      simp [F,hz]
  have hFi : Integrable F (angularFrequencyMeasure d) := by
    have hFm := (hw.pow_const 2).mul
      (continuous_sourceShiftMajorant ((d:ℝ)/2) t R e M a ha).measurable
    apply (hΓ.indicator hD).mono' hFm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ξ => by
      change ‖F ξ‖≤D.indicator Γ ξ
      rw [Real.norm_of_nonneg (hf₀ ξ)]
      exact hle ξ
  refine ⟨hFi,(integral_mono hFi (hΓ.indicator hD) hle).trans ?_⟩
  rw [integral_indicator hD]
  exact angular_sourceShiftMajorant_localized hn hK hρ t R M hR hscale hd hβ e he a ha
    hwidth S hS hsum g hg B hB Z hZ

def SourceCellMask.localFactor {K : ℕ} (ss : List (SourceCellMask K)) :
    Option (Fin ss.length) → Ambient K → ℝ
  | none => SourceCellMask.residual ss
  | some j => (ss.get j).high

theorem SourceCellMask.outputWeight_transport {d : ℕ} {A B : FlatCutTree d} (h : A=B)
    (j : A.Leaf) (ξ : Ambient d) :
    SourceCellMask.outputWeight B (cast (congrArg FlatCutTree.Leaf h) j) ξ=
      SourceCellMask.outputWeight A j ξ := by
  subst B
  rfl

section ChildIndex
variable {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
  (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (SourceCellMask K))

local notation "T" => primaryGlobalFlatTree coords count ρ hρ
local notation "G" => primaryCellGraft coords count J₂ ρ hρ e ss
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss

theorem primaryCellGraft_at_selected (i : (T).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i)) :
    G i=SourceCellMask.cutTree e ss := by
  simp [primaryCellGraft,hi]

def primaryCellChildIndex (i : (T).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (j : Option (Fin ss.length)) : FlatPartitionIndex (U).fromOne.length :=
  primaryCellOutputEquiv coords count J₂ ρ hρ e ss
    ⟨i,cast (congrArg FlatCutTree.Leaf
      (primaryCellGraft_at_selected coords count J₂ ρ hρ e ss i hi).symm)
        (SourceCellMask.leafEquiv e ss j)⟩

theorem primaryCellChildIndex_weight (hs : SourceCellMask.DisjointFamily ss) (i : (T).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (j : Option (Fin ss.length)) (ξ : Ambient d) :
    (U).fromOne.program.evaluate.output ξ (primaryCellChildIndex coords count J₂ ρ hρ e ss i hi j)=
      SourceCellMask.outputWeight (T) i ξ*SourceCellMask.localFactor ss j (selectedCoordinates e ξ) := by
  have hweight := (T).graftOutputEquiv_weight G i
    (cast (congrArg FlatCutTree.Leaf
      (primaryCellGraft_at_selected coords count J₂ ρ hρ e ss i hi).symm)
        (SourceCellMask.leafEquiv e ss j)) ξ
  change (U).fromOne.program.evaluate.output ξ
    (primaryCellChildIndex coords count J₂ ρ hρ e ss i hi j)=
    SourceCellMask.outputWeight (T) i ξ*SourceCellMask.outputWeight (G i)
      (cast (congrArg FlatCutTree.Leaf
        (primaryCellGraft_at_selected coords count J₂ ρ hρ e ss i hi).symm)
          (SourceCellMask.leafEquiv e ss j)) ξ at hweight
  rw [hweight,SourceCellMask.outputWeight_transport
    (primaryCellGraft_at_selected coords count J₂ ρ hρ e ss i hi).symm]
  cases j with
  | none => rw [SourceCellMask.cutTree_residual]; rfl
  | some j => rw [SourceCellMask.cutTree_cell e ss hs]; rfl

end ChildIndex

section ChildMass
variable {n J K : ℕ} (hn : 0<n) (hK : 1≤K)
  (hρr : 1/2≤retainedRadialRate (((((n+1)+J)+K:ℕ):ℝ)/2) ((J+K)+1))
  (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+2)≤((n+1)+J)+K)
  (hβ : 0<retainedPrimaryShiftRate (((n+1)+J)+K) J K t M)
  (e : Fin K → Fin (((n+1)+J)+K)) (he : Function.Injective e)
  (a : Fin (((n+1)+J)+K) → ℝ) (ha : ∀ i,0≤a i)
  (hwidth : ∀ k,a (e k)≤1/(K:ℝ)) (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
  (g : Fin J → Fin ((n+1)+J)) (hg : Function.Injective g)
  (B : Set (Ambient J)) (hB : MeasurableSet B)
  (coords : List (Fin (((n+1)+J)+K))) (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ)
  (ss : List (SourceCellMask K)) (hs : SourceCellMask.DisjointFamily ss)

local notation "T" => primaryGlobalFlatTree coords count ρ hρ
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss
local notation "d" => (((n+1)+J)+K)
local notation "β" => retainedPrimaryShiftRate d J K t M
local notation "Y" => retainedFrameSplit g hg
local notation "Q" => retainedFrameSplit e he

include hn hK hρr hR hscale hd hβ he ha hwidth hS hsum hB hs in
theorem primaryCellChild_localized_mass (i : (T).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (j : Option (Fin ss.length))
    (hp : ∀ ξ,SourceCellMask.outputWeight (T) i ξ≠0 → ((Y) ((Q) ξ).2).1∈B)
    (Z : Set (Ambient K)) (hZ : MeasurableSet Z)
    (hz : ∀ z,SourceCellMask.localFactor ss j z≠0 → z∈Z) :
    let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi j
    let F := fun ξ => ((U).fromOne.program.evaluate.output ξ row)^2*
      sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ
    Integrable F (angularFrequencyMeasure d) ∧
      (∫ ξ,F ξ ∂angularFrequencyMeasure d)≤
        radialWeylDensity d*retainedPrimaryShiftConstant t M S*
          normalizedGaussianCut (1/4) B*normalizedGaussianCut β Z := by
  dsimp only
  let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi j
  let u := fun ξ => (U).fromOne.program.evaluate.output ξ row
  have hbound (ξ : Ambient d) : |u ξ|≤1 := by
    have h := (U).fromOne.program.evaluate.output_bounds ξ row
    change |(U).fromOne.program.evaluate.output ξ row|≤1
    rw [abs_of_nonneg h.1]
    exact h.2
  have hsupp : ∀ ξ,u ξ≠0 → ξ∈retainedPrimaryDomain e he g hg B Z := by
    intro ξ hξ
    change (U).fromOne.program.evaluate.output ξ
      (primaryCellChildIndex coords count J₂ ρ hρ e ss i hi j)≠0 at hξ
    rw [primaryCellChildIndex_weight coords count J₂ ρ hρ e ss hs i hi j ξ] at hξ
    have hxy := mul_ne_zero_iff.mp hξ
    have heq : ((Q) ξ).1=selectedCoordinates e ξ := by
      apply PiLp.ext
      intro k
      exact retainedFrameSplit_fst e he ξ k
    change ((Q) ξ).1∈Z ∧ (((Y) ((Q) ξ).2).1∈B ∧ ((Y) ((Q) ξ).2).2∈univ)
    exact ⟨heq.symm ▸ hz _ hxy.2,hp ξ hxy.1,mem_univ _⟩
  simpa only [Nat.cast_add,Nat.cast_one] using
    angular_weighted_sourceShiftMajorant_localized hn hK hρr t R M hR hscale hd hβ e he a ha
      hwidth S hS hsum g hg B hB Z hZ u ((U).fromOne.program.evaluate.output_measurable row) hbound hsupp

include hn hK hρr hR hscale hd hβ he ha hwidth hS hsum hB hs in
theorem primaryCellChild_conical_mass (i : (T).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (j : Fin ss.length)
    (hp : ∀ ξ,SourceCellMask.outputWeight (T) i ξ≠0 → ((Y) ((Q) ξ).2).1∈B)
    {δ : ℝ} (P : SourceAngularNet K δ) (l h : ℝ) (k : ↥P.sites × SourceRadialBand)
    (hm : tsupport (ss.get j).mask⊆P.conical l h k) :
    let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi (some j)
    let F := fun ξ => ((U).fromOne.program.evaluate.output ξ row)^2*
      sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ
    Integrable F (angularFrequencyMeasure d) ∧
      (∫ ξ,F ξ ∂angularFrequencyMeasure d)≤
        radialWeylDensity d*retainedPrimaryShiftConstant t M S*
          normalizedGaussianCut (1/4) B*
            ((P.areaFraction k.1).toReal*normalizedGaussianCut β (k.2.region l h : Set (Ambient K))) := by
  have hsupp (z : Ambient K) : SourceCellMask.localFactor ss (some j) z≠0 → z∈P.conical l h k := by
    intro hz
    apply hm (subset_tsupport (ss.get j).mask ?_)
    change (ss.get j).mask z≠0
    intro hh
    exact hz ((ss.get j).high_eq_zero hh)
  have hloc := primaryCellChild_localized_mass hn hK hρr t R M hR hscale hd hβ e he a ha hwidth
    S hS hsum g hg B hB coords count J₂ ρ hρ ss hs i hi (some j) hp (P.conical l h k)
    (P.isOpen_conical l h k).measurableSet hsupp
  dsimp only at hloc ⊢
  rw [P.normalizedGaussianCut_conical (by omega) l h k hβ] at hloc
  exact hloc

end ChildMass
end HighDimPolya

end
end

/-! ## Primary Retained Band Geometry -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

def retainedCoordinateOrder {n K : ℕ} (e : Fin K → Fin (n+K)) (he : Function.Injective e) :
    List (Fin (n+K)) :=
  List.ofFn (retainedFrameComplement e he)++List.ofFn e

lemma retainedFrameComplement_ne_selected {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) (j : Fin n) (k : Fin K) :
    retainedFrameComplement e he j≠e k := by
  intro h
  have hp : retainedFramePermutation e he (Fin.castAdd K j)=
      retainedFramePermutation e he (Fin.natAdd n k) := by
    rw [retainedFramePermutation_apply]
    exact h
  have hv := congrArg Fin.val ((retainedFramePermutation e he).injective hp)
  simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
  omega

lemma retainedCoordinateOrder_nodup {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) : (retainedCoordinateOrder e he).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_ofFn_ofInjective (retainedFrameComplement_injective e he),
    List.nodup_ofFn_ofInjective he,?_⟩
  intro i hi j hj
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hj
  exact retainedFrameComplement_ne_selected e he i j

lemma retainedCoordinateOrder_length {n K : ℕ} (e : Fin K → Fin (n+K))
    (he : Function.Injective e) : (retainedCoordinateOrder e he).length=n+K := by
  simp [retainedCoordinateOrder]

lemma retainedCoordinateOrder_prefix_not_selected {n K cutoff : ℕ}
    (e : Fin K → Fin (n+K)) (he : Function.Injective e) (hcut : cutoff≤n) :
    ∀ k∈(retainedCoordinateOrder e he).take cutoff,∀ l,e l≠k := by
  intro k hk l
  rw [retainedCoordinateOrder,List.take_append_of_le_length (by simpa only [List.length_ofFn] using hcut)]
    at hk
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hk)
  exact (retainedFrameComplement_ne_selected e he j l).symm

def retainedBandLower (p : PrimaryGlobalLabel) (ρ : ℝ) : ℝ :=
  if p.2.2 then (p.2.1:ℝ)+1/40 else 3/40+(p.2.1:ℝ)-ρ-ρ/8

def retainedBandUpper (p : PrimaryGlobalLabel) (ρ : ℝ) : ℝ :=
  if p.2.2 then (p.2.1:ℝ)+11/10 else 3/40+(p.2.1:ℝ)+ρ+ρ/8

def retainedBandBox (J : ℕ) (σ lo hi : ℝ) : Set (Ambient (J+1)) :=
  euclideanBox
    (Fin.lastCases (if σ=1 then lo else -hi) (fun _ : Fin J => -(1/10:ℝ)))
    (Fin.lastCases (if σ=1 then hi else -lo) (fun _ : Fin J => 1/10))

lemma measurableSet_retainedBandBox (J : ℕ) (σ lo hi : ℝ) :
    MeasurableSet (retainedBandBox J σ lo hi) := measurableSet_euclideanBox _ _

lemma mem_retainedBandBox {J : ℕ} {σ lo hi : ℝ} (hσ : σ=1 ∨ σ=-1) (u : Ambient (J+1)) :
    u∈retainedBandBox J σ lo hi ↔
      (∀ k : Fin J,|u k.castSucc|≤1/10) ∧ lo≤σ*u (Fin.last J) ∧ σ*u (Fin.last J)≤hi := by
  constructor
  · intro h
    constructor
    · intro k
      have hl := h.1 k.castSucc
      have hh := h.2 k.castSucc
      exact abs_le.mpr ⟨by simpa [retainedBandBox] using hl,by simpa [retainedBandBox] using hh⟩
    · have hl := h.1 (Fin.last J)
      have hh := h.2 (Fin.last J)
      rcases hσ with rfl | rfl
      · simp at hl hh ⊢
        exact ⟨hl,hh⟩
      · norm_num [retainedBandBox] at hl hh ⊢
        exact ⟨by linarith only [hh],by linarith only [hl]⟩
  · rintro ⟨hpre,hl,hh⟩
    constructor <;> intro k
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · rcases hσ with rfl | rfl
        · simpa [retainedBandBox] using hl
        · norm_num at hh ⊢
          linarith only [hh]
      · simpa [retainedBandBox] using (abs_le.mp (hpre k)).1
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · rcases hσ with rfl | rfl
        · simpa [retainedBandBox] using hh
        · norm_num at hl ⊢
          linarith only [hl]
      · simpa [retainedBandBox] using (abs_le.mp (hpre k)).2

lemma retainedBandBox_volume (J : ℕ) (σ : ℝ) {lo hi : ℝ} (hh : lo≤hi) :
    (volume (retainedBandBox J σ lo hi)).toReal=(1/5:ℝ)^J*(hi-lo) := by
  rw [retainedBandBox,volume_euclideanBox,ENNReal.toReal_prod,Fin.prod_univ_castSucc]
  have h₁ : (ENNReal.ofReal ((1/10:ℝ)-(-(1/10)))).toReal=1/5 := by
    norm_num
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,h₁,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  by_cases hσ : σ=1
  · simp only [hσ,ite_true,ENNReal.toReal_ofReal (sub_nonneg.mpr hh)]
  · simp only [hσ,ite_false]
    rw [show -lo-(-hi)=hi-lo by ring,ENNReal.toReal_ofReal (sub_nonneg.mpr hh)]

theorem normalizedGaussianCut_retainedBandBox {J : ℕ} {σ lo hi b : ℝ}
    (hσ : σ=1 ∨ σ=-1) (hb : 0≤b) (hlo : b≤lo) (hhi : lo≤hi) :
    normalizedGaussianCut (1/4) (retainedBandBox J σ lo hi)≤
      (hi-lo)*Real.exp (-(J:ℝ)/2-b^2/4) := by
  have hR (u : Ambient (J+1)) (hu : u∈retainedBandBox J σ lo hi) : b^2≤‖u‖^2 := by
    have ha := hlo.trans ((mem_retainedBandBox hσ u).mp hu).2.1
    have hb' : b≤|u (Fin.last J)| := by
      rcases hσ with rfl | rfl
      · exact ha.trans (by simp only [one_mul]; exact le_abs_self _)
      · exact ha.trans (by simp only [neg_one_mul]; exact neg_le_abs _)
    have hh := pow_le_pow_left₀ hb hb' 2
    rw [sq_abs] at hh
    apply hh.trans
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ _)
  have hv := euclideanBox_gaussian_mass
    (Fin.lastCases (if σ=1 then lo else -hi) (fun _ : Fin J => -(1/10:ℝ)))
    (Fin.lastCases (if σ=1 then hi else -lo) (fun _ : Fin J => 1/10))
    (show (0:ℝ)≤1/4 by norm_num) hR
  change (∫ u in retainedBandBox J σ lo hi,Real.exp (-(1/4:ℝ)*‖u‖^2))≤
    (volume (retainedBandBox J σ lo hi)).toReal*Real.exp (-(1/4:ℝ)*b^2) at hv
  have hπ : 1≤Real.sqrt π^(J+1) :=
    one_le_pow₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
  apply (div_le_div_of_nonneg_right hv (by positivity)).trans
  apply (div_le_self (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hπ).trans
  rw [retainedBandBox_volume J σ hhi,
    show -(J:ℝ)/2-b^2/4= -(J:ℝ)/2+(-(1/4:ℝ)*b^2) by ring,Real.exp_add]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (fifth_pow_le_exp J)
    (sub_nonneg.mpr hhi)) (Real.exp_pos (-(1/4:ℝ)*b^2)).le
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

theorem primaryGlobalLeaf_retainedBand_support {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (_hρ' : ρ<1/200)
    (p : PrimaryGlobalLabel) (hpcount : p.2.1<count)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (hj : primaryGlobalLeafCode coords count ρ hρ 0 j=some p) :
    ∃ (pre : List (Fin d)) (i : Fin d) (suffix : List (Fin d)),
      coords=pre++i::suffix ∧ p.1.1=pre.length ∧
      ∀ ξ : Ambient d,SourceCellMask.outputWeight (primaryGlobalFlatTree coords count ρ hρ) j ξ≠0 →
        (∀ k∈pre,|ξ k|≤1/10) ∧
          retainedBandLower p ρ≤primaryLabelSign p.1.2*ξ i ∧
            primaryLabelSign p.1.2*ξ i≤retainedBandUpper p ρ := by
  cases hp : p.2.2
  · obtain ⟨pre,i,suffix,hcoords,hidx,hsupp⟩ := primaryGlobalBuffer_support coords count ρ hρ j p hj hp
    refine ⟨pre,i,suffix,hcoords,hidx,?_⟩
    intro ξ hξ
    have hh := hsupp ξ hξ
    refine ⟨fun k hk => by linarith only [hh.1 k hk,hρ],?_,?_⟩
    · simpa [retainedBandLower,hp] using hh.2.1.le
    · simpa [retainedBandUpper,hp] using hh.2.2.le
  · obtain ⟨pre,i,suffix,hcoords,hidx,_,hsupp⟩ := primaryGlobalMain_support coords count ρ hρ j p hj hp
    refine ⟨pre,i,suffix,hcoords,hidx,?_⟩
    intro ξ hξ
    have hh := hsupp ξ hξ
    simp only [retainedBandLower,retainedBandUpper,hp,ite_true]
    exact ⟨fun k hk => by linarith only [hh.1 k hk,hρ],
      by linarith only [hh.2.1,hρ],by linarith only [hh.2.2 hpcount,hρ]⟩

theorem exists_primaryRetainedBand_chart_coordinates {n J K : ℕ}
    (e : Fin K → Fin ((n+(J+1))+K)) (he : Function.Injective e)
    (coords : List (Fin ((n+(J+1))+K))) (hnd : coords.Nodup) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (p : PrimaryGlobalLabel) (hJ : p.1.1=J) (hcount : p.2.1<count)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (hj : primaryGlobalLeafCode coords count ρ hρ 0 j=some p)
    (hY : ∀ i∈coords.take (J+1),∀ k,e k≠i) :
    ∃ (g : Fin (J+1) → Fin (n+(J+1))) (hg : Function.Injective g),
      (∀ k∈coords.take (J+1),∃ l,retainedFrameComplement e he (g l)=k) ∧
      (∀ ξ,SourceCellMask.outputWeight (primaryGlobalFlatTree coords count ρ hρ) j ξ≠0 →
        (retainedFrameSplit g hg ((retainedFrameSplit e he ξ).2)).1∈
          retainedBandBox J (primaryLabelSign p.1.2) (retainedBandLower p ρ) (retainedBandUpper p ρ)) := by
  obtain ⟨pre,i,suffix,hcoords,hidx,hsupp⟩ :=
    primaryGlobalLeaf_retainedBand_support coords count ρ hρ hρ' p hcount j hj
  have hlen : J=pre.length := hJ.symm.trans hidx
  let c : Fin (J+1) → Fin (pre.length+1) := Fin.cast (congrArg (·+1) hlen)
  let f := primaryPrefixCoordinates pre i ∘ c
  have hnd' : (pre++i::suffix).Nodup := hcoords ▸ hnd
  have hf : Function.Injective f :=
    (primaryPrefixCoordinates_injective pre i suffix hnd').comp (Fin.cast_injective _)
  have htake : coords.take (J+1)=pre++[i] := calc
    _ = coords.take (pre.length+1) := congrArg (fun r => coords.take (r+1)) hlen
    _ = _ := by
      rw [hcoords,show pre++i::suffix=(pre++[i])++suffix by simp]
      rw [List.take_append_of_le_length (by simp)]
      simp
  have hmem (k : Fin (J+1)) : f k∈coords.take (J+1) := by
    rw [htake]
    exact List.get_mem _ _
  have hex (k : Fin (J+1)) : ∃ l,retainedFrameComplement e he l=f k := by
    rcases retainedFrame_coordinate_cases e he (f k) with hx | ⟨l,hl⟩
    · exact hx
    · exact False.elim (hY _ (hmem k) l hl)
  choose g hcoord using hex
  have hg : Function.Injective g := by
    intro k l heq
    apply hf
    rw [← hcoord k,← hcoord l,heq]
  refine ⟨g,hg,?_,?_⟩
  · intro k hk
    rw [htake] at hk
    obtain ⟨l,hl,hkl⟩ := List.getElem_of_mem hk
    have hl' : l<J+1 := by
      simpa only [List.length_append,List.length_singleton,← hlen] using hl
    refine ⟨⟨l,hl'⟩,(hcoord ⟨l,hl'⟩).trans ?_⟩
    simpa only [f,c,Function.comp_apply,primaryPrefixCoordinates,List.get_eq_getElem,Fin.val_cast] using hkl
  intro ξ hξ
  let Q := retainedFrameSplit e he
  let U := (retainedFrameSplit g hg ((Q ξ).2)).1
  have hU (k : Fin (J+1)) : U k=ξ (f k) := by
    dsimp only [U,Q]
    rw [retainedFrameSplit_fst,retainedFrameSplit_snd,hcoord k]
  have hh := hsupp ξ hξ
  have hfirst (k : Fin J) : f k.castSucc=pre.get (Fin.cast hlen k) := by
    have he : c k.castSucc=(Fin.cast hlen k).castSucc := Fin.ext rfl
    change primaryPrefixCoordinates pre i (c k.castSucc)=_
    rw [he,primaryPrefixCoordinates_first]
  have hlast : f (Fin.last J)=i := by
    have he : c (Fin.last J)=Fin.last pre.length := Fin.ext hlen
    change primaryPrefixCoordinates pre i (c (Fin.last J))=_
    rw [he,primaryPrefixCoordinates_last]
  apply (mem_retainedBandBox (primaryLabelSign_cases p.1.2) U).mpr
  refine ⟨?_,?_,?_⟩
  · intro k
    rw [hU k.castSucc,hfirst]
    exact hh.1 _ (List.get_mem _ _)
  · rw [hU (Fin.last _),hlast]
    exact hh.2.1
  · rw [hU (Fin.last _),hlast]
    exact hh.2.2

theorem exists_primaryRetainedBand_chart {n J K : ℕ}
    (e : Fin K → Fin ((n+(J+1))+K)) (he : Function.Injective e)
    (coords : List (Fin ((n+(J+1))+K))) (hnd : coords.Nodup) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (p : PrimaryGlobalLabel) (hJ : p.1.1=J) (hcount : p.2.1<count)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (hj : primaryGlobalLeafCode coords count ρ hρ 0 j=some p)
    (hY : ∀ i∈coords.take (J+1),∀ k,e k≠i) :
    ∃ (g : Fin (J+1) → Fin (n+(J+1))) (hg : Function.Injective g),∀ ξ,
      SourceCellMask.outputWeight (primaryGlobalFlatTree coords count ρ hρ) j ξ≠0 →
        (retainedFrameSplit g hg ((retainedFrameSplit e he ξ).2)).1∈
          retainedBandBox J (primaryLabelSign p.1.2) (retainedBandLower p ρ) (retainedBandUpper p ρ) := by
  obtain ⟨g,hg,_,h⟩ := exists_primaryRetainedBand_chart_coordinates e he coords hnd count ρ hρ hρ'
    p hJ hcount j hj hY
  exact ⟨g,hg,h⟩

theorem normalizedGaussianCut_retainedLabel (p : PrimaryGlobalLabel)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) :
    normalizedGaussianCut (1/4) (retainedBandBox p.1.1 (primaryLabelSign p.1.2)
      (retainedBandLower p ρ) (retainedBandUpper p ρ))≤
      (if p.2.2 then 2 else 3*ρ)*Real.exp (-(p.1.1:ℝ)/2-(p.2.1:ℝ)^2/4) := by
  have hlo : (p.2.1:ℝ)≤retainedBandLower p ρ := by
    cases h : p.2.2 <;> simp [retainedBandLower,h]; linarith
  have hhi : retainedBandLower p ρ≤retainedBandUpper p ρ := by
    cases h : p.2.2 <;> simp [retainedBandLower,retainedBandUpper,h] <;> linarith
  apply (normalizedGaussianCut_retainedBandBox (primaryLabelSign_cases _) (Nat.cast_nonneg _) hlo hhi).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  cases h : p.2.2 <;> simp [retainedBandLower,retainedBandUpper,h] <;> linarith

end HighDimPolya

end
end

/-! ## Primary Labeled Refined Mass -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

def retainedLabelGaussianBound (p : PrimaryGlobalLabel) (ρ : ℝ) : ℝ :=
  (if p.2.2 then 2 else 3*ρ)*Real.exp (-(p.1.1:ℝ)/2-(p.2.1:ℝ)^2/4)

lemma retainedLabelGaussianBound_nonneg (p : PrimaryGlobalLabel) {ρ : ℝ} (hρ : 0≤ρ) :
    0≤retainedLabelGaussianBound p ρ := by
  unfold retainedLabelGaussianBound
  split <;> positivity

theorem SourceCellMask.isOpen_exceptionalSet {K : ℕ} (ss : List (SourceCellMask K)) :
    IsOpen (SourceCellMask.exceptionalSet ss) := by
  have hres : Continuous (SourceCellMask.residual ss) := by
    induction ss with
    | nil => exact continuous_const
    | cons s ss ih =>
      have hl : Continuous s.low :=
        (contDiff_flatSplitLow (1/2) (1/8) (n := 0)).continuous.comp s.smooth.continuous
      exact hl.mul ih
  let A := fun s : {s // s∈ss} => {z : Ambient K | 0<s.1.mask z ∧ s.1.mask z<1}
  have hA (s : {s // s∈ss}) : IsOpen (A s) :=
    (isOpen_lt continuous_const s.1.smooth.continuous).inter
      (isOpen_lt s.1.smooth.continuous continuous_const)
  have he : SourceCellMask.exceptionalSet ss=
      (⋃ s,A s) ∪ {z : Ambient K | SourceCellMask.residual ss z≠0} := by
    ext z
    simp [SourceCellMask.exceptionalSet,A,and_left_comm]
  rw [he]
  exact (isOpen_iUnion hA).union (isOpen_ne.preimage hres)

def retainedBandGaussianBound (K : ℕ) (τ C : ℝ) (r : SourceRadialBand) : ℝ :=
  if r=SourceRadialBand.principal then Real.exp C
  else 128*(64+C^4)*Real.exp C/(τ^4*(K:ℝ)^2)

theorem normalizedGaussianCut_sourceRadialBand {K : ℕ} (hK : 1≤K) {R τ β C : ℝ}
    (hR : 0<R) (hR₂ : R^2=(K:ℝ)/2) (hτ : 0<τ) (hτ' : τ<1)
    (hβ : 1/2≤β) (hβ' : β≤1) (hC : (K:ℝ)*(1-β)≤C) (r : SourceRadialBand) :
    normalizedGaussianCut β (r.region ((1-τ)*R) ((1+τ)*R) : Set (Ambient K))≤
      retainedBandGaussianBound K τ C r := by
  have hβ₀ : 0<β := by linarith
  by_cases hr : r=SourceRadialBand.principal
  · rw [retainedBandGaussianBound,ite_eq_left hr]
    apply (normalizedGaussianCut_mono hβ₀ (subset_univ _)).trans
    rw [normalizedGaussianCut,Measure.restrict_univ]
    exact normalized_retainedGaussian_le hβ hβ' hC
  · rw [retainedBandGaussianBound,ite_eq_right hr]
    have hlt : (1-τ)*R<(1+τ)*R := by nlinarith only [mul_pos hτ hR]
    apply (normalizedGaussianCut_mono hβ₀ (show (r.region ((1-τ)*R) ((1+τ)*R) : Set (Ambient K))⊆
      (SourceRadialBand.principal.region ((1-τ)*R) ((1+τ)*R))ᶜ from
      fun _ hz hp => Set.disjoint_left.mp (SourceRadialBand.region_pairwise hlt hr) hz hp)).trans
    exact source_nonprincipal_gaussian_bound hK hR hR₂ hτ hτ' hβ hβ' hC

section LabeledMass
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
local notation "prefactor" =>
  radialWeylDensity d*retainedPrimaryShiftConstant t M S*retainedLabelGaussianBound p ρ

include hn hK hR hscale hd hlarge hd₁ hd₂ he ha hwidth hS hsum hnd hρ' hs hpJ hpcount hY in
theorem primaryLabeledChild_localized_mass (i : (T).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (hp : primaryGlobalLeafCode coords count ρ hρ 0 i=some p)
    (j : Option (Fin ss.length)) (Z : Set (Ambient K)) (hZ : MeasurableSet Z)
    (hz : ∀ z,SourceCellMask.localFactor ss j z≠0 → z∈Z) :
    let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi j
    (U).fromOne.program.evaluate.sourceOutputMass t R M e a row≤
      prefactor*normalizedGaussianCut β Z := by
  obtain ⟨g,hg,hy⟩ := exists_primaryRetainedBand_chart e he coords hnd count ρ hρ hρ'
    p hpJ hpcount i hp hY
  let B := retainedBandBox J (primaryLabelSign p.1.2) (retainedBandLower p ρ) (retainedBandUpper p ρ)
  have hB : MeasurableSet B := measurableSet_retainedBandBox _ _ _ _
  have hh := retainedPrimaryShiftRate_bounds (J := J+1) (by omega : 0<K) t M hlarge hd₁ hd₂
  have hb : 0<β := (by norm_num : (0:ℝ)<3/4).trans_le hh.2.1
  have hloc := (primaryCellChild_localized_mass hn hK hh.1 t R M hR hscale hd hb e he a ha
    hwidth S hS hsum g hg B hB coords count J₂ ρ hρ ss hs i hi j hy Z hZ hz).2
  have hBmass : normalizedGaussianCut (1/4) B≤retainedLabelGaussianBound p ρ := by
    have hcut := congrArg (fun q => normalizedGaussianCut (1/4)
      (retainedBandBox q (primaryLabelSign p.1.2) (retainedBandLower p ρ) (retainedBandUpper p ρ))) hpJ
    change normalizedGaussianCut (1/4)
      (retainedBandBox J (primaryLabelSign p.1.2) (retainedBandLower p ρ) (retainedBandUpper p ρ))≤_
    rw [← hcut]
    exact normalizedGaussianCut_retainedLabel p ρ hρ hρ'
  have hfac : 0≤radialWeylDensity d*retainedPrimaryShiftConstant t M S :=
    mul_nonneg (radialWeylDensity_pos (by omega)).le (retainedPrimaryShiftConstant_nonneg _ _ _)
  simpa only [FlatPartitionSystem.sourceOutputMass,Nat.cast_add,Nat.cast_one] using
    hloc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBmass hfac)
      (normalizedGaussianCut_nonneg _ _))

include hn hK hR hscale hd hlarge hd₁ hd₂ he ha hwidth hS hsum hnd hρ' hs hpJ hpcount hY in
theorem primaryLabeledChild_conical_mass (i : (T).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (hp : primaryGlobalLeafCode coords count ρ hρ 0 i=some p)
    (j : Fin ss.length) {δ : ℝ} (P : SourceAngularNet K δ) (l h : ℝ)
    (k : ↥P.sites × SourceRadialBand) (hm : tsupport (ss.get j).mask⊆P.conical l h k) :
    let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi (some j)
    (U).fromOne.program.evaluate.sourceOutputMass t R M e a row≤
      prefactor*((P.areaFraction k.1).toReal*normalizedGaussianCut β (k.2.region l h : Set (Ambient K))) := by
  have hz (z : Ambient K) (hz : SourceCellMask.localFactor ss (some j) z≠0) :
      z∈P.conical l h k :=
    hm (subset_tsupport _ (show (ss.get j).mask z≠0 from fun hzero => hz ((ss.get j).high_eq_zero hzero)))
  have hh := primaryLabeledChild_localized_mass hn hK t R M hR hscale hd hlarge hd₁ hd₂ e he a ha
    hwidth S hS hsum coords hnd count J₂ ρ hρ hρ' ss hs p hpJ hpcount hY i hi hp (some j)
    (P.conical l h k) (P.isOpen_conical l h k).measurableSet hz
  have hrate := (retainedPrimaryShiftRate_bounds (J := J+1) (by omega : 0<K) t M hlarge hd₁ hd₂).2.1
  have hb : 0<β := (by norm_num : (0:ℝ)<3/4).trans_le hrate
  dsimp only at hh ⊢
  rw [P.normalizedGaussianCut_conical (by omega) l h k hb] at hh
  exact hh

include hn hK hR hscale hd hlarge hd₁ hd₂ he ha hwidth hS hsum hnd hρ' hs hpJ hpcount hY in
theorem primaryLabeledChild_residual_mass (i : (T).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (hp : primaryGlobalLeafCode coords count ρ hρ 0 i=some p)
    {ζ : ℝ} (hζ : 0≤ζ)
    (hbad : sourceRetainedGaussian K (SourceCellMask.exceptionalSet ss)≤ENNReal.ofReal ζ) :
    let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi none
    (U).fromOne.program.evaluate.sourceOutputMass t R M e a row≤
      prefactor*(Real.exp (1+retainedShiftExponent t M)*Real.sqrt ζ) := by
  let Z := SourceCellMask.exceptionalSet ss
  have hZ : MeasurableSet Z := (SourceCellMask.isOpen_exceptionalSet ss).measurableSet
  have hh := primaryLabeledChild_localized_mass hn hK t R M hR hscale hd hlarge hd₁ hd₂ e he a ha
    hwidth S hS hsum coords hnd count J₂ ρ hρ hρ' ss hs p hpJ hpcount hY i hi hp none Z hZ
    (fun _ hz => Or.inr hz)
  have hrs := (retainedPrimaryShiftRate_bounds (J := J+1) (by omega : 0<K) t M hlarge hd₁ hd₂).2
  have hcost := normalizedGaussianCut_le_sqrt_retainedGaussian hrs.1 hrs.2.1 hrs.2.2 hZ
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
  rw [ENNReal.toReal_ofReal hζ] at hm
  have hfac : 0≤prefactor :=
    mul_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le (retainedPrimaryShiftConstant_nonneg _ _ _))
      (retainedLabelGaussianBound_nonneg _ hρ.le)
  exact hh.trans (mul_le_mul_of_nonneg_left
    (hcost.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (Real.exp_pos _).le)) hfac)

include hn hK hR hscale hd hlarge hd₁ hd₂ he ha hwidth hS hsum hnd hρ' hs hpJ hpcount hY in
theorem primaryLabeledChild_conical_radial_bound (hR₀ : 0<R) {τ : ℝ} (hτ : 0<τ) (hτ' : τ<1)
    (i : (T).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (hp : primaryGlobalLeafCode coords count ρ hρ 0 i=some p)
    (j : Fin ss.length) {δ : ℝ} (P : SourceAngularNet K δ)
    (k : ↥P.sites × SourceRadialBand) (hm : tsupport (ss.get j).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) k) :
    let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi (some j)
    (U).fromOne.program.evaluate.sourceOutputMass t R M e a row≤
      prefactor*((P.areaFraction k.1).toReal*
        retainedBandGaussianBound K τ (1+retainedShiftExponent t M) k.2) := by
  have hh := primaryLabeledChild_conical_mass hn hK t R M hR hscale hd hlarge hd₁ hd₂ e he a ha
    hwidth S hS hsum coords hnd count J₂ ρ hρ hρ' ss hs p hpJ hpcount hY i hi hp j P
    ((1-τ)*R) ((1+τ)*R) k hm
  have hrs := (retainedPrimaryShiftRate_bounds (J := J+1) (by omega : 0<K) t M hlarge hd₁ hd₂).2
  have hβlo : 1/2≤β := (by norm_num : (1/2:ℝ)≤3/4).trans hrs.1
  have hrad := normalizedGaussianCut_sourceRadialBand hK hR₀ hR hτ hτ' hβlo hrs.2.1 hrs.2.2 k.2
  have hfac : 0≤prefactor :=
    mul_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le (retainedPrimaryShiftConstant_nonneg _ _ _))
      (retainedLabelGaussianBound_nonneg _ hρ.le)
  exact hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hrad ENNReal.toReal_nonneg) hfac)

end LabeledMass
end HighDimPolya

end
end

/-! ## Primary Opposite Principal Rough -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem primaryCellChild_mask_support {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (SourceCellMask K))
    (hs : SourceCellMask.DisjointFamily ss)
    (i : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (j : Fin ss.length) {Z : Set (Ambient K)} (hZ : tsupport (ss.get j).mask⊆Z)
    (ξ : Ambient d)
    (hξ : (primaryCellRefinedTree coords count J₂ ρ hρ e ss).fromOne.program.evaluate.output ξ
      (primaryCellChildIndex coords count J₂ ρ hρ e ss i hi (some j))≠0) :
    selectedCoordinates e ξ∈Z := by
  rw [primaryCellChildIndex_weight coords count J₂ ρ hρ e ss hs i hi (some j) ξ] at hξ
  apply hZ (subset_tsupport _ ?_)
  change (ss.get j).mask (selectedCoordinates e ξ)≠0
  intro hh
  exact (mul_ne_zero_iff.mp hξ).2 ((ss.get j).high_eq_zero hh)

section Rough
variable {n K : ℕ} (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
  (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ)
  (ss : List (SourceCellMask K)) (hs : SourceCellMask.DisjointFamily ss)

local notation "d" => ((n+K)+1)
local notation "T" => primaryGlobalFlatTree coords count ρ hρ
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss

include hs in
theorem primaryCellOppositePrincipal_rough_traceNorm_le
    {τ : ℝ} (hτ : 0<τ) (hτ' : τ<1) (hR₀ : 0<R)
    (P : SourceAngularNet K (τ/2)) (ω : ↥P.sites)
    (i j : (T).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (hj : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 j))
    (leftMask rightMask : Fin ss.length)
    (hl : tsupport (ss.get leftMask).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) (ω,.principal))
    (hr : tsupport (ss.get rightMask).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) (P.opposite ω,.principal))
    (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hpos : 0<volume Ω) (hf : volume Ω<⊤) :
    let row₁ := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi (some leftMask)
    let row₂ := primaryCellChildIndex coords count J₂ ρ hρ e ss j hj (some rightMask)
    let Q := (U).fromOne.program.evaluate
    extendedTraceNorm
      (sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
        (U).fromOne.program (actualRoughPositionData hΩ hf) row₁ row₂)≤
      ENNReal.ofReal ((64*τ*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2))*
        Real.sqrt (Q.sourceOutputMass t R M e a row₁)*
        Real.sqrt (Q.sourceOutputMass t R M e a row₂)) := by
  dsimp only
  let Q := (U).fromOne.program.evaluate
  let row₁ := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi (some leftMask)
  let row₂ := primaryCellChildIndex coords count J₂ ρ hρ e ss j hj (some rightMask)
  let b := fun ξ : Ambient d => Real.sqrt (sourceShiftMajorant (((d:ℕ):ℝ)/2) t R e M a ξ)
  have hb : MemLp b 2 (angularFrequencyMeasure d) :=
    sourceShiftMajorantSqrtReal_memLp hK t R M hR hscale hd e he a ha S hS hsum
  have hh := Q.roughBlock_traceNorm_le_oppositePrincipal (by omega) hΩ hpos hf b hb hτ hτ'
    hR₀ e row₁ row₂ P ω
    (primaryCellChild_mask_support coords count J₂ ρ hρ e ss hs i hi leftMask hl)
    (primaryCellChild_mask_support coords count J₂ ρ hρ e ss hs j hj rightMask hr)
  change extendedTraceNorm (Q.roughBlock hΩ hf b hb R hR₀.ne' e row₁ row₂)≤_
  simpa only [b,sourceOutput_sqrt_mass Q t R M e a ha,FlatPartitionSystem.sourceOutputMass] using hh

end Rough

theorem primaryLabeledChild_conical_radial_bound_at_dimension {d K : ℕ} (hK : 1≤K)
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
    (hR₀ : 0<R) {τ : ℝ} (hτ : 0<τ) (hτ' : τ<1)
    (i : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (hp : primaryGlobalLeafCode coords count ρ hρ 0 i=some p)
    (j : Fin ss.length) {δ : ℝ} (P : SourceAngularNet K δ)
    (k : ↥P.sites × SourceRadialBand) (hm : tsupport (ss.get j).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) k) :
    let row := primaryCellChildIndex coords count J₂ ρ hρ e ss i hi (some j)
    (primaryCellRefinedTree coords count J₂ ρ hρ e ss).fromOne.program.evaluate.sourceOutputMass t R M
      e a row≤radialWeylDensity d*retainedPrimaryShiftConstant t M S*retainedLabelGaussianBound p ρ*
        ((P.areaFraction k.1).toReal*retainedBandGaussianBound K τ (1+retainedShiftExponent t M) k.2) := by
  obtain ⟨m,hm₁,rfl⟩ : ∃ m : ℕ,0 < m ∧ d=((m+1)+(p.1.1+1))+K :=
    ⟨d-((p.1.1+1)+K+1),by omega,by omega⟩
  exact primaryLabeledChild_conical_radial_bound hm₁ hK t R M hR hscale hd hlarge hd₁ hd₂
    e he a ha hwidth S hS hsum coords hnd count J₂ ρ hρ hρ' ss hs p rfl hpcount hY hR₀ hτ hτ'
    i hi hp j P k hm

end HighDimPolya

end
end

/-! ## Primary Opposite Principal Cost -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

def SourceCellMask.familyListIndex {K : ℕ} {ι : Type*} [Fintype ι]
    (m : ι → SourceCellMask K) (i : ι) : Fin (SourceCellMask.familyList m).length :=
  Fin.cast (by simp [SourceCellMask.familyList]) (Fintype.equivFin ι i)

theorem SourceCellMask.familyList_get_index {K : ℕ} {ι : Type*} [Fintype ι]
    (m : ι → SourceCellMask K) (i : ι) :
    (SourceCellMask.familyList m).get (SourceCellMask.familyListIndex m i)=m i := by
  simp only [SourceCellMask.familyList,SourceCellMask.familyListIndex,List.get_ofFn]
  apply congrArg m
  apply (Fintype.equivFin ι).injective
  rw [Equiv.apply_symm_apply]; exact Fin.ext rfl

theorem SourceAngularNet.sum_areaFraction_toReal {K : ℕ} {δ : ℝ} (P : SourceAngularNet K δ)
    (hK : 0<K) : (∑ ω : ↥P.sites,(P.areaFraction ω).toReal)=1 := by
  have hs := P.sum_areaFraction hK
  have htop (ω : ↥P.sites) : P.areaFraction ω≠⊤ := by
    have hle : P.areaFraction ω≤1 :=
      (Finset.single_le_sum (f := P.areaFraction) (fun _ _ => bot_le) (Finset.mem_univ ω)).trans_eq hs
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  rw [← ENNReal.toReal_sum (fun ω _ => htop ω),hs,ENNReal.toReal_one]

def principalChildLabelFactor (t : ℝ) (M : ℕ) (S : ℝ) (p : PrimaryGlobalLabel) (ρ : ℝ) : ℝ :=
  retainedPrimaryShiftConstant t M S*retainedLabelGaussianBound p ρ*
    Real.exp (1+retainedShiftExponent t M)

lemma principalChildLabelFactor_nonneg (t : ℝ) (M : ℕ) (S : ℝ)
    (p : PrimaryGlobalLabel) {ρ : ℝ} (hρ : 0≤ρ) :
    0≤principalChildLabelFactor t M S p ρ :=
  mul_nonneg (mul_nonneg (retainedPrimaryShiftConstant_nonneg _ _ _)
    (retainedLabelGaussianBound_nonneg _ hρ)) (Real.exp_pos _).le

lemma sqrt_product_shared_area_le {u v w c₁ c₂ p : ℝ}
    (hw : 0≤w) (hc₁ : 0≤c₁) (hc₂ : 0≤c₂) (hp : 0≤p)
    (hu : u≤w*c₁*p) (hv : v≤w*c₂*p) :
    Real.sqrt u*Real.sqrt v≤w*Real.sqrt c₁*Real.sqrt c₂*p := by
  apply (mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
  rw [Real.sqrt_mul (mul_nonneg hw hc₁),Real.sqrt_mul (mul_nonneg hw hc₂),
    Real.sqrt_mul hw,Real.sqrt_mul hw]
  calc
    _ = (Real.sqrt w)^2*(Real.sqrt c₁*Real.sqrt c₂)*(Real.sqrt p)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hw,Real.sq_sqrt hp]; ring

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
local notation "T" => primaryGlobalFlatTree coords count ρ hρ
local notation "ss" => SourceCellMask.familyList m
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e (ss)

include hlarge hwidth hnd hρ' hτ hτ' hR₀ hm in
theorem primaryCellOppositePrincipal_weighted_cost
    (p q : PrimaryGlobalLabel) (hpc : p.2.1<count) (hqc : q.2.1<count)
    (hp₁ : 8*((p.1.1+1)+K+3)≤d) (hp₂ : K*((p.1.1+1)+K+3)≤d)
    (hq₁ : 8*((q.1.1+1)+K+3)≤d) (hq₂ : K*((q.1.1+1)+K+3)≤d)
    (hpy : ∀ k∈coords.take (p.1.1+1),∀ l,e l≠k)
    (hqy : ∀ k∈coords.take (q.1.1+1),∀ l,e l≠k)
    (i j : (T).Leaf)
    (hi : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i))
    (hj : primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 j))
    (hp : primaryGlobalLeafCode coords count ρ hρ 0 i=some p)
    (hq : primaryGlobalLeafCode coords count ρ hρ 0 j=some q)
    (A : ℕ) (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hpos : 0<volume Ω) (hf : volume Ω<⊤) :
    let k := fun ω : ↥P.sites => SourceCellMask.familyListIndex m (ω,.principal)
    let row₁ := fun ω => primaryCellChildIndex coords count J₂ ρ hρ e (ss) i hi (some (k ω))
    let row₂ := fun ω => primaryCellChildIndex coords count J₂ ρ hρ e (ss) j hj (some (k ω))
    let D := fun ω => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (actualRoughPositionData hΩ hf) (row₁ ω) (row₂ (P.opposite ω))
    let L := (primaryGlobalLengthCost d 1 (some p)+primaryGlobalLengthCost d 1 (some q))^A
    (∀ ω,IsTraceClass (D ω)) ∧
      (∑ ω : ↥P.sites,L*(extendedTraceNorm (D ω)).toReal)≤
        (64*τ*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)*radialWeylDensity d)*L*
          Real.sqrt (principalChildLabelFactor t M S p ρ)*Real.sqrt (principalChildLabelFactor t M S q ρ) := by
  dsimp only
  let k := fun ω : ↥P.sites => SourceCellMask.familyListIndex m (ω,.principal)
  let row₁ := fun ω => primaryCellChildIndex coords count J₂ ρ hρ e (ss) i hi (some (k ω))
  let row₂ := fun ω => primaryCellChildIndex coords count J₂ ρ hρ e (ss) j hj (some (k ω))
  let D := fun ω => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
    (U).fromOne.program (actualRoughPositionData hΩ hf) (row₁ ω) (row₂ (P.opposite ω))
  let Q := (U).fromOne.program.evaluate
  let μ₁ := fun ω => Q.sourceOutputMass t R M e a (row₁ ω)
  let μ₂ := fun ω => Q.sourceOutputMass t R M e a (row₂ ω)
  let W := radialWeylDensity d
  let c₁ := principalChildLabelFactor t M S p ρ
  let c₂ := principalChildLabelFactor t M S q ρ
  let G := 64*τ*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)
  let L := (primaryGlobalLengthCost d 1 (some p)+primaryGlobalLengthCost d 1 (some q))^A
  have hL : 0≤L := pow_nonneg (add_nonneg (primaryGlobalLengthCost_nonneg d 1 _)
    (primaryGlobalLengthCost_nonneg d 1 _)) _
  have hW : 0≤W := (radialWeylDensity_pos (by omega)).le
  have hG : 0≤G := mul_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (heatDeficit_bounds (by omega) hΩ hpos hf (by positivity : 0<((d:ℕ):ℝ)/2)).1.le
  have hs : SourceCellMask.DisjointFamily (ss) :=
    SourceCellMask.familyList_disjoint m _ (P.conical_pairwise (by nlinarith only [mul_pos hτ hR₀])) hm
  have hmask (ω : ↥P.sites) : tsupport ((ss).get (k ω)).mask⊆
      P.conical ((1-τ)*R) ((1+τ)*R) (ω,.principal) := by
    change tsupport ((ss).get (SourceCellMask.familyListIndex m (ω,.principal))).mask⊆_
    rw [SourceCellMask.familyList_get_index]
    exact hm (ω,.principal)
  have htrace (ω : ↥P.sites) :
      extendedTraceNorm (D ω)≤ENNReal.ofReal (G*Real.sqrt (μ₁ ω)*Real.sqrt (μ₂ (P.opposite ω))) :=
    primaryCellOppositePrincipal_rough_traceNorm_le hK t R M hR hscale hd e he a ha S hS hsum
      coords count J₂ ρ hρ (ss) hs hτ hτ' hR₀ P ω i j hi hj (k ω) (k (P.opposite ω))
      (hmask ω) (hmask (P.opposite ω)) Ω hΩ hpos hf
  have hd' : 4*K*(K+2)≤d := by nlinarith only [hd,Nat.zero_le K]
  have hmass₁ (ω : ↥P.sites) : μ₁ ω≤W*c₁*(P.areaFraction ω).toReal := by
    have hh := primaryLabeledChild_conical_radial_bound_at_dimension hK t R M hR hscale hd' hlarge
      e he a ha hwidth S hS hsum coords hnd count J₂ ρ hρ hρ' (ss) hs p hpc hp₁ hp₂ hpy hR₀ hτ hτ'
      i hi hp (k ω) P (ω,.principal) (hmask ω)
    simp only [retainedBandGaussianBound,ite_true] at hh
    exact hh.trans_eq (by dsimp only [W,c₁,principalChildLabelFactor]; ring)
  have hmass₂ (ω : ↥P.sites) : μ₂ (P.opposite ω)≤W*c₂*(P.areaFraction ω).toReal := by
    have hh := primaryLabeledChild_conical_radial_bound_at_dimension hK t R M hR hscale hd' hlarge
      e he a ha hwidth S hS hsum coords hnd count J₂ ρ hρ hρ' (ss) hs q hqc hq₁ hq₂ hqy hR₀ hτ hτ'
      j hj hq (k (P.opposite ω)) P (P.opposite ω,.principal) (hmask (P.opposite ω))
    simp only [retainedBandGaussianBound,ite_true,
      P.areaFraction_opposite (by omega : 0<K)] at hh
    exact hh.trans_eq (by dsimp only [W,c₂,principalChildLabelFactor]; ring)
  refine ⟨fun ω => (htrace ω).trans_lt ENNReal.ofReal_lt_top,?_⟩
  have hterm (ω : ↥P.sites) : L*(extendedTraceNorm (D ω)).toReal≤
      (G*W*L*Real.sqrt c₁*Real.sqrt c₂)*(P.areaFraction ω).toReal := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htrace ω)
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    have hprod := sqrt_product_shared_area_le hW
      (principalChildLabelFactor_nonneg _ _ _ _ hρ.le) (principalChildLabelFactor_nonneg _ _ _ _ hρ.le)
      ENNReal.toReal_nonneg (hmass₁ ω) (hmass₂ ω)
    calc
      _ ≤ L*(G*Real.sqrt (μ₁ ω)*Real.sqrt (μ₂ (P.opposite ω))) :=
        mul_le_mul_of_nonneg_left hh hL
      _ ≤ (L*G)*(W*Real.sqrt c₁*Real.sqrt c₂*(P.areaFraction ω).toReal) := by
        rw [show L*(G*Real.sqrt (μ₁ ω)*Real.sqrt (μ₂ (P.opposite ω)))=
          (L*G)*(Real.sqrt (μ₁ ω)*Real.sqrt (μ₂ (P.opposite ω))) by ring]
        exact mul_le_mul_of_nonneg_left hprod (mul_nonneg hL hG)
      _ = _ := by ring
  change (∑ ω : ↥P.sites,L*(extendedTraceNorm (D ω)).toReal)≤G*W*L*Real.sqrt c₁*Real.sqrt c₂
  apply (Finset.sum_le_sum fun ω _ => hterm ω).trans_eq
  rw [← Finset.mul_sum,P.sum_areaFraction_toReal (by omega),mul_one]

end
end HighDimPolya

end
end

/-! ## Uniform smallness of the rough contribution from buffers

The width precedes the dimension, lift coordinates, domain and cut
count. The complete actual blocks are those of the original program.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem primaryGlobalActualBuffer_rough_small (t : ℝ) (M A : ℕ) (S : ℝ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ ρ₀ : ℝ,0<ρ₀ ∧ ∃ d₀ : ℕ,∀ (ρ : ℝ) (hρ : 0<ρ),ρ<ρ₀ →
      ∀ (n K : ℕ) (_hn : 0<n) (hK : 1≤K) (R : ℝ)
      (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
      (hd : 4*K*(K+3)≤(n+K)+1),d₀≤(n+K)+1 →
      ∀ (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
      (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
      (hS : 0<S) (hsum : ∑ k,a k≤S)
      (coords : List (Fin ((n+K)+1))) (_hnd : coords.Nodup) (_hD : coords.length=(n+K)+1)
      (count : ℕ) (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω)
      (_hpos : 0<volume Ω) (hf : volume Ω<⊤),
      let T := primaryGlobalFlatTree coords count ρ hρ
      (∑ i,∑ k,
        primaryBufferLengthCost ((n+K)+1) A (primaryGlobalOutputLabel coords count ρ hρ i)*
        primaryGlobalLengthCost ((n+K)+1) A (primaryGlobalOutputLabel coords count ρ hρ k)*
        (extendedTraceNorm (sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
          T.fromOne.program (actualRoughPositionData hs hf) i k)).toReal)≤
        ε*realVolume Ω*heatDeficit Ω ((((n+K)+1:ℕ):ℝ)/2)*radialWeylDensity ((n+K)+1) := by
  let C := primaryShiftMajorantSliceConstant t M S
  have hC : 0≤C := primaryShiftMajorantSliceConstant_nonneg t M S
  obtain ⟨ρ₁,hρ₁,d₀,hd₀⟩ := primaryRoughBuffer_scalar_small A C hC hε
  refine ⟨min ρ₁ (1/200),lt_min hρ₁ (by norm_num),d₀,?_⟩
  intro ρ hρ hρsmall n K hn hK R hR hscale hd hdim e he a ha hS hsum coords hnd hD
    count Ω hs hpos hf
  have hρ' : ρ<1/200 := hρsmall.trans_le (min_le_right _ _)
  have hsmall := hd₀ ρ hρ.le (hρsmall.trans_le (min_le_left _ _)) ((n+K)+1) hdim
  have hactual := (primaryGlobalActualBuffer_rough_sum hn hK t R M hR hscale hd e he
    a ha S hS hsum coords hnd hD count A ρ hρ hρ' Ω hs hpos hf).2
  have hW : 0≤radialWeylDensity ((n+K)+1) :=
    (radialWeylDensity_pos (d := (n+K)+1) (by omega)).le
  have hVα : 0≤realVolume Ω*heatDeficit Ω ((((n+K)+1:ℕ):ℝ)/2) :=
    mul_nonneg ENNReal.toReal_nonneg
      (heatDeficit_bounds (show 0<(n+K)+1 by omega) hs hpos hf (by positivity)).1.le
  have hfactor := primaryRoughBuffer_sqrt_factor hW hC hρ.le
  have heq :
      (16*realVolume Ω*heatDeficit Ω ((((n+K)+1:ℕ):ℝ)/2))*
        Real.sqrt (3*ρ*radialWeylDensity ((n+K)+1)*C)*
        Real.sqrt (2*radialWeylDensity ((n+K)+1)*C)*
        primaryGlobalCappedSumBound A ((n+K)+1)*primaryGlobalMassSumBound A ((n+K)+1)=
      (16*(Real.sqrt (3*C)*Real.sqrt (2*C))*Real.sqrt ρ*
        primaryGlobalCappedSumBound A ((n+K)+1)*primaryGlobalMassSumBound A ((n+K)+1))*
          (realVolume Ω*heatDeficit Ω ((((n+K)+1:ℕ):ℝ)/2)*radialWeylDensity ((n+K)+1)) := by
    linear_combination
      (16*realVolume Ω*heatDeficit Ω ((((n+K)+1:ℕ):ℝ)/2)*
        primaryGlobalCappedSumBound A ((n+K)+1)*primaryGlobalMassSumBound A ((n+K)+1))*hfactor
  have hm := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hVα hW)
  exact hactual.trans ((le_of_eq heq).trans (hm.trans_eq (by ring)))

end HighDimPolya

end
end

/-! ## Primary Rough Label Costs -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem primaryRough_meeting_sum {ι : Type*} [Fintype ι] (select : ι → Prop)
    (A : ℕ) (L m : ι → ℝ) (r : ι → ι → ℝ) (H : ℝ)
    (hL : ∀ i,1≤L i) (hm : ∀ i,0 ≤ m i) (hH : 0≤H)
    (hr : ∀ i k,0≤r i k) (hb : ∀ i k,r i k≤H*m i*m k) :
    (∑ i,∑ k,if select i ∨ select k then (L i+L k)^A*r i k else 0)≤
      (2:ℝ)^(A+1)*H*(∑ i,if select i then (L i)^A*m i else 0)*
        (∑ i,(L i)^A*m i) := by
  let full := fun i => (L i)^A*m i
  let part := fun i => if select i then full i else 0
  have hfull (i : ι) : 0≤full i := mul_nonneg (pow_nonneg (by linarith [hL i]) _) (hm i)
  have hcoeff : 0≤(2:ℝ)^A*H := by positivity
  have hterm (i k : ι) :
      (if select i ∨ select k then (L i+L k)^A*r i k else 0)≤
        (2:ℝ)^A*H*(part i*full k+full i*part k) := by
    have hw : (L i+L k)^A≤(2:ℝ)^A*((L i)^A*(L k)^A) := by
      rw [← mul_pow,← mul_pow]
      apply pow_le_pow_left₀ (by linarith [hL i,hL k])
      nlinarith only [hL i,hL k,mul_nonneg (sub_nonneg.mpr (hL i)) (sub_nonneg.mpr (hL k))]
    have hmult : 0≤(2:ℝ)^A*((L i)^A*(L k)^A) := by
      have hi : 0≤L i := by linarith [hL i]
      have hk : 0≤L k := by linarith [hL k]
      positivity
    have hh : (L i+L k)^A*r i k≤(2:ℝ)^A*H*(full i*full k) :=
      (mul_le_mul hw (hb i k) (hr i k) hmult).trans_eq (by dsimp [full]; ring)
    by_cases hi : select i <;> by_cases hk : select k
    · simp only [part,hi,hk,true_or,ite_true]
      exact hh.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg (hfull i) (hfull k))) hcoeff)
    · simpa [part,hi,hk] using hh
    · simpa [part,hi,hk] using hh
    · simp [part,hi,hk]
  have hprod (left right : ι → ℝ) :
      (∑ i,∑ k,(2:ℝ)^A*H*(left i*right k))=
        (2:ℝ)^A*H*(∑ i,left i)*(∑ k,right k) := by
    simp_rw [← mul_assoc,← Finset.mul_sum]
    rw [← Finset.sum_mul,← Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hterm i k))).trans
  change (∑ i,∑ k,(2:ℝ)^A*H*(part i*full k+full i*part k))≤
    (2:ℝ)^(A+1)*H*(∑ i,part i)*(∑ i,full i)
  simp only [mul_add,Finset.sum_add_distrib,hprod,pow_succ]
  ring_nf; exact le_rfl

def primaryOutputIsBuffer : Option PrimaryGlobalLabel → Prop
  | none => False
  | some p => p.2.2=false

lemma primaryGlobalLengthCost_one_le (d : ℕ) (p : Option PrimaryGlobalLabel) :
    1≤primaryGlobalLengthCost d 1 p := by
  cases p with
  | none => simp [primaryGlobalLengthCost]
  | some p =>
    simp only [primaryGlobalLengthCost,pow_one]
    have hj : (0:ℝ)≤p.1.1 := Nat.cast_nonneg _
    have hn : (0:ℝ)≤p.2.1 := Nat.cast_nonneg _
    linarith

lemma primaryGlobalLengthCost_pow (d A : ℕ) (p : Option PrimaryGlobalLabel) :
    (primaryGlobalLengthCost d 1 p)^A=primaryGlobalLengthCost d A p := by
  cases p <;> simp [primaryGlobalLengthCost]

theorem primaryGlobalActualBuffer_rough_pair_small (t : ℝ) (M A : ℕ) (S : ℝ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ ρ₀ : ℝ,0<ρ₀ ∧ ∃ d₀ : ℕ,∀ (ρ : ℝ) (hρ : 0<ρ),ρ<ρ₀ →
      ∀ (n K : ℕ) (_hn : 0<n) (hK : 1≤K) (R : ℝ)
      (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
      (hd : 4*K*(K+3)≤(n+K)+1),d₀≤(n+K)+1 →
      ∀ (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
      (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
      (hS : 0<S) (hsum : ∑ k,a k≤S)
      (coords : List (Fin ((n+K)+1))) (_hnd : coords.Nodup) (_hD : coords.length=(n+K)+1)
      (count : ℕ) (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω)
      (_hpos : 0<volume Ω) (hf : volume Ω<⊤),
      let d := (n+K)+1
      let T := primaryGlobalFlatTree coords count ρ hρ
      let label := primaryGlobalOutputLabel coords count ρ hρ
      let L := fun i => primaryGlobalLengthCost d 1 (label i)
      let D := fun i k => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
        T.fromOne.program (actualRoughPositionData hs hf) i k
      (∀ i k,IsTraceClass (D i k)) ∧
      (∑ i,∑ k,if primaryOutputIsBuffer (label i) ∨ primaryOutputIsBuffer (label k) then
        (L i+L k)^A*(extendedTraceNorm (D i k)).toReal else 0)≤
        ε*realVolume Ω*heatDeficit Ω ((d:ℝ)/2)*radialWeylDensity d := by
  let C := primaryShiftMajorantSliceConstant t M S
  let factor := (2:ℝ)^(A+1)
  have hC := primaryShiftMajorantSliceConstant_nonneg t M S
  have hfactor : 0<factor := by dsimp [factor]; positivity
  obtain ⟨ρ₁,hρ₁,d₀,hd₀⟩ := primaryRoughBuffer_scalar_small A C hC
    (div_pos hε hfactor)
  refine ⟨min ρ₁ (1/200),lt_min hρ₁ (by norm_num),d₀,?_⟩
  intro ρ hρ hρsmall n K hn hK R hR hscale hd hdim e he a ha hS hsum coords hnd hD
    count Ω hs hpos hf
  dsimp only
  let d := (n+K)+1
  let T := primaryGlobalFlatTree coords count ρ hρ
  let P := T.fromOne.program.evaluate
  let ι := FlatPartitionIndex T.fromOne.length
  let label := primaryGlobalOutputLabel coords count ρ hρ
  let L := fun i => primaryGlobalLengthCost d 1 (label i)
  let select := fun i => primaryOutputIsBuffer (label i)
  let D := fun i k => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
    T.fromOne.program (actualRoughPositionData hs hf) i k
  let m := fun i => Real.sqrt (P.sourceOutputMass t R M e a i)
  let H := realVolume Ω*heatDeficit Ω ((d:ℝ)/2)
  let w := radialWeylDensity d
  have hH : 0≤H := mul_nonneg ENNReal.toReal_nonneg
    (heatDeficit_bounds (show 0<d by dsimp [d]; omega) hs hpos hf
      (show 0<(d:ℝ)/2 by dsimp [d]; positivity)).1.le
  have hw : 0≤w := (radialWeylDensity_pos (d := d) (by dsimp [d]; omega)).le
  have hrough (i k : ι) : extendedTraceNorm (D i k)≤ENNReal.ofReal (16*H*m i*m k) := by
    have hh := P.roughBlock_traceNorm_le (by omega) hs hpos hf
      _ (sourceShiftMajorantSqrtReal_memLp hK t R M hR hscale hd e he a ha S hS hsum)
      R (primaryBlock_radius_ne_zero hK R hR) e i k
    change extendedTraceNorm (P.roughBlock hs hf _ _ R (primaryBlock_radius_ne_zero hK R hR)
      e i k)≤_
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
  have hpart (i : ι) :
      (if select i then (L i)^A*m i else 0)=primaryBufferLengthCost d A (label i)*m i := by
    change (if primaryOutputIsBuffer (label i) then
      (primaryGlobalLengthCost d 1 (label i))^A*m i else 0)=_
    rw [primaryGlobalLengthCost_pow]
    cases label i <;> simp [primaryOutputIsBuffer,primaryBufferLengthCost,ite_mul]
  simp only [hpart] at hsumCost
  simp only [L,primaryGlobalLengthCost_pow] at hsumCost
  change (∑ i,∑ k,if select i ∨ select k then (L i+L k)^A*
    (extendedTraceNorm (D i k)).toReal else 0)≤_
  apply hsumCost.trans
  have hρ' : ρ<1/200 := hρsmall.trans_le (min_le_right _ _)
  have hb := primaryGlobalActualBuffer_sqrt_mass_sum hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hD.le count A ρ hρ hρ'
  have hg := primaryGlobalActualOutput_sqrt_mass_sum hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hD count A ρ hρ hρ'
  have hnonneg : 0≤∑ i,primaryGlobalLengthCost d A (label i)*m i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (primaryGlobalLengthCost_nonneg _ _ _) (Real.sqrt_nonneg _))
  have hbnonneg : 0≤Real.sqrt (3*ρ*w*C)*primaryGlobalCappedSumBound A d :=
    mul_nonneg (Real.sqrt_nonneg _) (primaryGlobalCappedSumBound_nonneg _ _)
  have hprod := mul_le_mul hb hg hnonneg hbnonneg
  have hbound := mul_le_mul_of_nonneg_left hprod (show 0≤factor*(16*H) by positivity)
  have hcoef := hd₀ ρ hρ.le (hρsmall.trans_le (min_le_left _ _)) d hdim
  have hnormalized := mul_le_mul_of_nonneg_right hcoef
    (show 0≤factor*(H*w) by positivity)
  have hroot := primaryRoughBuffer_sqrt_factor hw hC hρ.le
  calc
    _ ≤ factor*(16*H)*
        ((Real.sqrt (3*ρ*w*C)*primaryGlobalCappedSumBound A d)*
          (Real.sqrt (2*w*C)*primaryGlobalMassSumBound A d)) := by
      rw [mul_assoc (factor*(16*H))]
      exact hbound
    _ = (16*(Real.sqrt (3*C)*Real.sqrt (2*C))*Real.sqrt ρ*
          primaryGlobalCappedSumBound A d*primaryGlobalMassSumBound A d)*(factor*(H*w)) := by
      linear_combination (factor*(16*H)*primaryGlobalCappedSumBound A d*
        primaryGlobalMassSumBound A d)*hroot
    _ ≤ (ε/factor)*(factor*(H*w)) := hnormalized
    _ = ε*realVolume Ω*heatDeficit Ω ((d:ℝ)/2)*w := by
      rw [div_mul_eq_mul_div, mul_comm factor (H*w), ← mul_assoc, mul_div_cancel_right₀ _ hfactor.ne']
      dsimp [H]
      ring

end HighDimPolya

end
end

/-! ## Primary Selected Principal Decay -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

abbrev PrimarySelectedLeaf {d : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) :=
  {i : (primaryGlobalFlatTree coords count ρ hρ).Leaf //
    primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i)}

def primarySelectedLabel {d : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (i : PrimarySelectedLeaf coords count J₂ ρ hρ) : PrimaryGlobalLabel :=
  (primaryGlobalLeafCode coords count ρ hρ 0 i.1).get (by
    have hi := i.2
    generalize h : primaryGlobalLeafCode coords count ρ hρ 0 i.1=label at hi ⊢
    cases label <;> simp [primaryCellRefinementSelected] at hi ⊢)

theorem primarySelectedLabel_spec {d : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (i : PrimarySelectedLeaf coords count J₂ ρ hρ) :
    primaryGlobalLeafCode coords count ρ hρ 0 i.1=some (primarySelectedLabel coords count J₂ ρ hρ i) := by
  unfold primarySelectedLabel
  exact (Option.some_get _).symm

theorem primarySelectedLabel_bounds {d : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (i : PrimarySelectedLeaf coords count J₂ ρ hρ) :
    (primarySelectedLabel coords count J₂ ρ hρ i).1.1≤J₂ ∧
      (primarySelectedLabel coords count J₂ ρ hρ i).2.1≤J₂ := by
  have hi := i.2
  rw [primarySelectedLabel_spec coords count J₂ ρ hρ i] at hi
  exact hi

def principalChildUniformMass (t : ℝ) (M : ℕ) (S : ℝ) : ℝ :=
  2*retainedPrimaryShiftConstant t M S*Real.exp (1+retainedShiftExponent t M)

lemma principalChildUniformMass_nonneg (t : ℝ) (M : ℕ) (S : ℝ) :
    0≤principalChildUniformMass t M S :=
  mul_nonneg (mul_nonneg (by norm_num) (retainedPrimaryShiftConstant_nonneg _ _ _)) (Real.exp_pos _).le

lemma primaryLength_pair_pow_le (d A : ℕ) (p q : Option PrimaryGlobalLabel) :
    (primaryGlobalLengthCost d 1 p+primaryGlobalLengthCost d 1 q)^A≤
      (2:ℝ)^A*primaryGlobalLengthCost d A p*primaryGlobalLengthCost d A q := by
  have hp := primaryGlobalLengthCost_one_le d p
  have hq := primaryGlobalLengthCost_one_le d q
  have hb : primaryGlobalLengthCost d 1 p+primaryGlobalLengthCost d 1 q≤
      2*(primaryGlobalLengthCost d 1 p*primaryGlobalLengthCost d 1 q) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq),hp,hq]
  have hh := pow_le_pow_left₀ (add_nonneg (primaryGlobalLengthCost_nonneg d 1 p)
    (primaryGlobalLengthCost_nonneg d 1 q)) hb A
  rw [mul_pow,mul_pow,primaryGlobalLengthCost_pow,primaryGlobalLengthCost_pow,← mul_assoc] at hh
  exact hh

lemma principalChild_weighted_sqrt_le (d A : ℕ) (t : ℝ) (M : ℕ) (S : ℝ)
    (p : PrimaryGlobalLabel) {ρ : ℝ} (_hρ : 0≤ρ) (hρ' : ρ<1/200) :
    primaryGlobalLengthCost d A (some p)*Real.sqrt (principalChildLabelFactor t M S p ρ)≤
      Real.sqrt (principalChildUniformMass t M S)*primaryPolynomialLabelMass (1/8) A p.1.1 p.2.1 := by
  let q : ℝ := (1/8:ℝ)*(p.1.1:ℝ)+(1/8:ℝ)*(p.2.1:ℝ)^2
  have hw : (if p.2.2 then (2:ℝ) else 3*ρ)≤2 := by split <;> linarith only [hρ']
  have hb : principalChildLabelFactor t M S p ρ≤principalChildUniformMass t M S*Real.exp (-2*q) := by
    have he : Real.exp (-(p.1.1:ℝ)/2-(p.2.1:ℝ)^2/4)≤Real.exp (-2*q) := by
      apply Real.exp_le_exp.mpr
      dsimp [q]
      linarith only [Nat.cast_nonneg (α := ℝ) p.1.1]
    have hh := mul_le_mul hw he (Real.exp_pos _).le (by norm_num : (0:ℝ)≤2)
    have hg := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (retainedPrimaryShiftConstant_nonneg t M S))
      (Real.exp_pos (1+retainedShiftExponent t M)).le
    convert hg using 1 <;> simp only [principalChildLabelFactor,retainedLabelGaussianBound,principalChildUniformMass];
       ring
  have hh := primarySqrtMass_exp_le (principalChildUniformMass_nonneg t M S) hb
  apply (mul_le_mul_of_nonneg_left hh (primaryGlobalLengthCost_nonneg d A _)).trans_eq
  unfold primaryPolynomialLabelMass primaryGlobalLengthCost
  rw [show -q= -(1/8:ℝ)*(p.1.1:ℝ)-(1/8:ℝ)*(p.2.1:ℝ)^2 by dsimp [q]; ring]
  ring

theorem primarySelected_weighted_sqrt_sum {d : ℕ} (coords : List (Fin d)) (count J₂ A : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (t : ℝ) (M : ℕ) (S : ℝ) :
    (∑ i : PrimarySelectedLeaf coords count J₂ ρ hρ,
      primaryGlobalLengthCost d A (some (primarySelectedLabel coords count J₂ ρ hρ i))*
        Real.sqrt (principalChildLabelFactor t M S (primarySelectedLabel coords count J₂ ρ hρ i) ρ))≤
      Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTotalMass (1/8) A) := by
  let T := primaryGlobalFlatTree coords count ρ hρ
  let F := primaryPolynomialRowLabelMass (1/8) A
  let f := fun i : T.Leaf => F (primaryGlobalLeafCode coords count ρ hρ 0 i)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (PrimarySelectedLeaf coords count J₂ ρ hρ)))
    (fun i _ => principalChild_weighted_sqrt_le d A t M S (primarySelectedLabel coords count J₂ ρ hρ i) hρ.le hρ')
  rw [← Finset.mul_sum] at hsum
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have he (i : PrimarySelectedLeaf coords count J₂ ρ hρ) :
      primaryPolynomialLabelMass (1/8) A (primarySelectedLabel coords count J₂ ρ hρ i).1.1
        (primarySelectedLabel coords count J₂ ρ hρ i).2.1=f i.1 := by
    dsimp only [f]
    rw [primarySelectedLabel_spec coords count J₂ ρ hρ i]
    rfl
  simp_rw [he]
  have hsub : (∑ i : PrimarySelectedLeaf coords count J₂ ρ hρ,f i.1)≤∑ i : T.Leaf,f i := by
    let pred := fun i : T.Leaf => primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i)
    have huniv : (Finset.univ : Finset (PrimarySelectedLeaf coords count J₂ ρ hρ))=
        (Finset.univ : Finset T.Leaf).subtype pred := by ext i; simp
    rw [huniv,Finset.sum_subtype_eq_sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro i _ _
    cases h : primaryGlobalLeafCode coords count ρ hρ 0 i with
    | none => simp [f,F,primaryPolynomialRowLabelMass,h]
    | some p => simpa [f,F,primaryPolynomialRowLabelMass,h] using
        primaryPolynomialLabelMass_nonneg (1/8) A p.1.1 p.2.1
  apply hsub.trans
  have hb := primaryGlobalOutputLabel_weighted_bound coords count A ρ hρ (by norm_num : (0:ℝ)<1/8)
  rw [← T.outputEquiv.sum_comp
    (fun i => primaryPolynomialRowLabelMass (1/8) A (primaryGlobalOutputLabel coords count ρ hρ i))] at hb
  have hc (i : T.Leaf) :
      primaryGlobalOutputLabel coords count ρ hρ (T.outputEquiv i)=primaryGlobalLeafCode coords count ρ hρ 0 i := by
    change primaryGlobalLeafCode coords count ρ hρ 0 (T.outputEquiv.symm (T.outputEquiv i))=_
    rw [Equiv.symm_apply_apply]
  simpa only [f,F,hc] using hb

end HighDimPolya

end
end

/-! ## Primary Nonprincipal Matched Cost -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

def nonprincipalRelativeTail (K : ℕ) (τ C : ℝ) : ℝ :=
  128*(64+C^4)/(τ^4*(K:ℝ)^2)

def retainedBandRelativeBound (K : ℕ) (τ C : ℝ) (r : SourceRadialBand) : ℝ :=
  if r=SourceRadialBand.principal then 1 else nonprincipalRelativeTail K τ C

lemma retainedBandRelativeBound_nonneg (K : ℕ) (τ C : ℝ) (r : SourceRadialBand) :
    0≤retainedBandRelativeBound K τ C r := by
  unfold retainedBandRelativeBound nonprincipalRelativeTail
  split <;> positivity

lemma retainedBandGaussianBound_relative (K : ℕ) (τ C : ℝ) (r : SourceRadialBand) :
    retainedBandGaussianBound K τ C r=Real.exp C*retainedBandRelativeBound K τ C r := by
  by_cases hr : r=SourceRadialBand.principal
  · simp [retainedBandGaussianBound,retainedBandRelativeBound,hr]
  · simp only [retainedBandGaussianBound,retainedBandRelativeBound,ite_eq_right hr,
      nonprincipalRelativeTail]
    ring

lemma sqrt_relativeBand_mul_le_tail {K : ℕ} {τ C : ℝ} {r s : SourceRadialBand}
    (hnp : r≠SourceRadialBand.principal ∨ s≠SourceRadialBand.principal)
    (ht : nonprincipalRelativeTail K τ C≤1) :
    Real.sqrt (retainedBandRelativeBound K τ C r)*Real.sqrt (retainedBandRelativeBound K τ C s)≤
      Real.sqrt (nonprincipalRelativeTail K τ C) := by
  by_cases hr : r=SourceRadialBand.principal
  · have hs : s≠SourceRadialBand.principal := hnp.resolve_left (fun h => h hr)
    simp [retainedBandRelativeBound,hr,hs]
  by_cases hs : s=SourceRadialBand.principal
  · simp [retainedBandRelativeBound,hr,hs]
  simp only [retainedBandRelativeBound,ite_eq_right hr,ite_eq_right hs]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt ht)

theorem nonprincipalRelativeTail_eventually_small {τ ε : ℝ} (hτ : 0<τ) (hε : 0<ε) (C : ℝ) :
    ∃ K₀ : ℕ,∀ K≥K₀,nonprincipalRelativeTail K τ C≤1 ∧
      Real.sqrt (nonprincipalRelativeTail K τ C)≤ε := by
  let B := 128*(64+C^4)/τ^4
  let L := min (1:ℝ) ε
  have hB : 0≤B := by dsimp [B]; positivity
  have hL : 0<L := lt_min (by norm_num) hε
  obtain ⟨K₁,hK₁⟩ := exists_nat_gt (Real.sqrt B/L)
  refine ⟨max 1 K₁,?_⟩
  intro K hK
  have hKpos : (0:ℝ)<K := Nat.cast_pos.mpr (show 0<K by omega)
  have hKN : (K₁:ℝ)≤K := by exact_mod_cast (le_max_right 1 K₁).trans hK
  have hprod := (div_le_iff₀ hL).mp (hK₁.le.trans hKN)
  have hs : Real.sqrt (nonprincipalRelativeTail K τ C)=Real.sqrt B/(K:ℝ) := by
    have he : nonprincipalRelativeTail K τ C=B/(K:ℝ)^2 := by
      unfold nonprincipalRelativeTail
      dsimp only [B]
      ring
    rw [he,Real.sqrt_div hB,Real.sqrt_sq hKpos.le]
  have hsmall : Real.sqrt (nonprincipalRelativeTail K τ C)≤L := by
    rw [hs]
    exact (div_le_iff₀ hKpos).mpr (hprod.trans_eq (mul_comm _ _))
  refine ⟨?_,hsmall.trans (min_le_right _ _)⟩
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsmall.trans (min_le_left _ _)) 2
  rwa [Real.sq_sqrt (by unfold nonprincipalRelativeTail; positivity),one_pow] at hh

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
local notation "C" => (1+retainedShiftExponent t M)

include hlarge hwidth hnd hρ' hτ hτ' hR₀ hm in
theorem primaryMatchedBand_weighted_area_cost
    (hcut : J₂<count) (h₁ : 8*((J₂+1)+K+3)≤d) (h₂ : K*((J₂+1)+K+3)≤d)
    (hY : ∀ k∈coords.take (J₂+1),∀ l,e l≠k)
    (opposite : Bool) (r s : SourceRadialBand)
    (η : ℝ) (hη : Real.sqrt (retainedBandRelativeBound K τ C r)*
      Real.sqrt (retainedBandRelativeBound K τ C s)≤η)
    (A : ℕ) (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hpos : 0<volume Ω) (hf : volume Ω<⊤) :
    let k := fun (q : SourceRadialBand) (ω : ↥P.sites) => SourceCellMask.familyListIndex m (ω,q)
    let row := fun (q : SourceRadialBand) (i : I) ω =>
      primaryCellChildIndex coords count J₂ ρ hρ e (ss) i.1 i.2 (some (k q ω))
    let matchSite := fun ω : ↥P.sites => if opposite then P.opposite ω else ω
    let D := fun i j ω => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (actualRoughPositionData hΩ hf) (row r i ω) (row s j (matchSite ω))
    let L := fun i j : I => (primaryGlobalLengthCost d 1 (some (label i))+
      primaryGlobalLengthCost d 1 (some (label j)))^A
    let W := fun i : I => primaryGlobalLengthCost d A (some (label i))*
      Real.sqrt (principalChildLabelFactor t M S (label i) ρ)
    (∀ i j ω,IsTraceClass (D i j ω)) ∧
      (∀ i j ω,L i j*(extendedTraceNorm (D i j ω)).toReal≤
        ((16*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)*radialWeylDensity d)*(2:ℝ)^A*η)*
          W i*W j*(P.areaFraction ω).toReal) := by
  dsimp only
  let k := fun (q : SourceRadialBand) (ω : ↥P.sites) => SourceCellMask.familyListIndex m (ω,q)
  let row := fun (q : SourceRadialBand) (i : I) ω =>
    primaryCellChildIndex coords count J₂ ρ hρ e (ss) i.1 i.2 (some (k q ω))
  let matchSite := fun ω : ↥P.sites => if opposite then P.opposite ω else ω
  let D := fun i j ω => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
    (U).fromOne.program (actualRoughPositionData hΩ hf) (row r i ω) (row s j (matchSite ω))
  let Q := (U).fromOne.program.evaluate
  let L := fun i j : I => (primaryGlobalLengthCost d 1 (some (label i))+
    primaryGlobalLengthCost d 1 (some (label j)))^A
  let f := fun i : I => principalChildLabelFactor t M S (label i) ρ
  let W := fun i : I => primaryGlobalLengthCost d A (some (label i))*Real.sqrt (f i)
  let mass := fun q (i : I) ω => Q.sourceOutputMass t R M e a (row q i ω)
  let H := fun ω : ↥P.sites => (P.areaFraction ω).toReal
  let V := radialWeylDensity d
  let α := 16*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)
  let F := fun q => retainedBandRelativeBound K τ C q
  let G := (α*V)*(2:ℝ)^A*η
  have hη₀ : 0≤η := (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans hη
  have hα : 0≤α := mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    (heatDeficit_bounds (by omega) hΩ hpos hf (by positivity : 0<((d:ℕ):ℝ)/2)).1.le
  have hV : 0≤V := (radialWeylDensity_pos (by omega)).le
  have hH (ω : ↥P.sites) : 0≤H ω := ENNReal.toReal_nonneg
  have hf₀ (i : I) : 0≤f i := principalChildLabelFactor_nonneg _ _ _ _ hρ.le
  have hW (i : I) : 0≤W i :=
    mul_nonneg (primaryGlobalLengthCost_nonneg _ _ _) (Real.sqrt_nonneg _)
  have hmatch (ω : ↥P.sites) : H (matchSite ω)=H ω := by
    cases opposite <;> simp [matchSite,H,P.areaFraction_opposite (by omega : 0<K)]
  have htrace (i j : I) (ω : ↥P.sites) :
      extendedTraceNorm (D i j ω)≤ENNReal.ofReal (α*Real.sqrt (mass r i ω)*Real.sqrt (mass s j (matchSite ω))) := by
    let b := fun ξ : Ambient d => Real.sqrt (sourceShiftMajorant (((d:ℕ):ℝ)/2) t R e M a ξ)
    have hLp : MemLp b 2 (angularFrequencyMeasure d) :=
      sourceShiftMajorantSqrtReal_memLp hK t R M hR hscale hd e he a ha S hS hsum
    have hh := Q.roughBlock_traceNorm_le (by omega) hΩ hpos hf b hLp R
      (primaryBlock_radius_ne_zero hK R hR) e (row r i ω) (row s j (matchSite ω))
    change extendedTraceNorm (Q.roughBlock hΩ hf b hLp R (primaryBlock_radius_ne_zero hK R hR)
      e (row r i ω) (row s j (matchSite ω)))≤_
    simpa only [b,mass,α,sourceOutput_sqrt_mass Q t R M e a ha,FlatPartitionSystem.sourceOutputMass]
      using hh
  have hs : SourceCellMask.DisjointFamily (ss) :=
    SourceCellMask.familyList_disjoint m _ (P.conical_pairwise (by nlinarith only [mul_pos hτ hR₀])) hm
  have hd' : 4*K*(K+2)≤d := by nlinarith only [hd,Nat.zero_le K]
  have hmass (q : SourceRadialBand) (i : I) (ω : ↥P.sites) :
      mass q i ω≤V*(f i*F q)*H ω := by
    have hi := primarySelectedLabel_bounds coords count J₂ ρ hρ i
    have hiY : ∀ k∈coords.take ((label i).1.1+1),∀ l,e l≠k :=
      fun u hu => hY u ((List.take_sublist_take_left (by omega)).subset hu)
    have hiK : K*((label i).1.1+1+K+3)≤d := (Nat.mul_le_mul_left K (by omega)).trans h₂
    have hmask : tsupport ((ss).get (k q ω)).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) (ω,q) := by
      change tsupport ((ss).get (SourceCellMask.familyListIndex m (ω,q))).mask⊆_
      rw [SourceCellMask.familyList_get_index]
      exact hm (ω,q)
    have hh := primaryLabeledChild_conical_radial_bound_at_dimension hK t R M hR hscale hd' hlarge
      e he a ha hwidth S hS hsum coords hnd count J₂ ρ hρ hρ' (ss) hs (label i)
      (by omega) (by omega) hiK hiY hR₀ hτ hτ' i.1 i.2
      (primarySelectedLabel_spec coords count J₂ ρ hρ i) (k q ω) P (ω,q) hmask
    simp only [retainedBandGaussianBound_relative] at hh
    exact hh.trans_eq (by dsimp only [V,f,F,H,principalChildLabelFactor]; ring)
  refine ⟨fun i j ω => (htrace i j ω).trans_lt ENNReal.ofReal_lt_top,?_⟩
  have hterm (i j : I) (ω : ↥P.sites) :
      L i j*(extendedTraceNorm (D i j ω)).toReal≤(G*W i*W j)*H ω := by
    have hmass₂ : mass s j (matchSite ω)≤V*(f j*F s)*H ω := by
      simpa only [hmatch ω] using hmass s j (matchSite ω)
    have hprod := sqrt_product_shared_area_le hV
      (mul_nonneg (hf₀ i) (retainedBandRelativeBound_nonneg _ _ _ _))
      (mul_nonneg (hf₀ j) (retainedBandRelativeBound_nonneg _ _ _ _)) (hH ω) (hmass r i ω) hmass₂
    rw [Real.sqrt_mul (hf₀ i),Real.sqrt_mul (hf₀ j)] at hprod
    have hprod' : Real.sqrt (mass r i ω)*Real.sqrt (mass s j (matchSite ω))≤
        V*Real.sqrt (f i)*Real.sqrt (f j)*H ω*η := by
      apply hprod.trans
      rw [show V*(Real.sqrt (f i)*Real.sqrt (F r))*(Real.sqrt (f j)*Real.sqrt (F s))*H ω=
        (V*Real.sqrt (f i)*Real.sqrt (f j)*H ω)*(Real.sqrt (F r)*Real.sqrt (F s)) by ring]
      exact mul_le_mul_of_nonneg_left hη (by positivity)
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htrace i j ω)
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    have hL : 0≤L i j :=
      pow_nonneg (add_nonneg (primaryGlobalLengthCost_nonneg _ _ _) (primaryGlobalLengthCost_nonneg _ _ _)) _
    have hpoly := primaryLength_pair_pow_le d A (some (label i)) (some (label j))
    let X := V*Real.sqrt (f i)*Real.sqrt (f j)*H ω*η
    have hX : 0≤X := by dsimp only [X]; positivity
    calc
      _ ≤ L i j*(α*Real.sqrt (mass r i ω)*Real.sqrt (mass s j (matchSite ω))) :=
        mul_le_mul_of_nonneg_left hh hL
      _ ≤ L i j*(α*X) := by
        rw [mul_assoc α]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod' hα) hL
      _ ≤ ((2:ℝ)^A*primaryGlobalLengthCost d A (some (label i))*
            primaryGlobalLengthCost d A (some (label j)))*(α*X) :=
        mul_le_mul_of_nonneg_right hpoly (mul_nonneg hα hX)
      _ = _ := by dsimp only [G,W,X]; ring
  exact hterm

include hlarge hwidth hnd hρ' hτ hτ' hR₀ hm in
theorem primaryAllMatchedNonprincipal_weighted_cost
    (hcut : J₂<count) (h₁ : 8*((J₂+1)+K+3)≤d) (h₂ : K*((J₂+1)+K+3)≤d)
    (hY : ∀ k∈coords.take (J₂+1),∀ l,e l≠k)
    (opposite : Bool) (r s : SourceRadialBand)
    (hnp : r≠SourceRadialBand.principal ∨ s≠SourceRadialBand.principal)
    (ht : nonprincipalRelativeTail K τ C≤1)
    (A : ℕ) (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hpos : 0<volume Ω) (hf : volume Ω<⊤) :
    let k := fun (q : SourceRadialBand) (ω : ↥P.sites) => SourceCellMask.familyListIndex m (ω,q)
    let row := fun (q : SourceRadialBand) (i : I) ω =>
      primaryCellChildIndex coords count J₂ ρ hρ e (ss) i.1 i.2 (some (k q ω))
    let matchSite := fun ω : ↥P.sites => if opposite then P.opposite ω else ω
    let D := fun i j ω => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (actualRoughPositionData hΩ hf) (row r i ω) (row s j (matchSite ω))
    let L := fun i j : I => (primaryGlobalLengthCost d 1 (some (label i))+
      primaryGlobalLengthCost d 1 (some (label j)))^A
    (∀ i j ω,IsTraceClass (D i j ω)) ∧
      (∑ i : I,∑ j : I,∑ ω : ↥P.sites,L i j*(extendedTraceNorm (D i j ω)).toReal)≤
        (16*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)*radialWeylDensity d)*(2:ℝ)^A*
          Real.sqrt (nonprincipalRelativeTail K τ C)*
            (Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTotalMass (1/8) A))^2 := by
  dsimp only
  let k := fun (q : SourceRadialBand) (ω : ↥P.sites) => SourceCellMask.familyListIndex m (ω,q)
  let row := fun (q : SourceRadialBand) (i : I) ω =>
    primaryCellChildIndex coords count J₂ ρ hρ e (ss) i.1 i.2 (some (k q ω))
  let matchSite := fun ω : ↥P.sites => if opposite then P.opposite ω else ω
  let D := fun i j ω => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
    (U).fromOne.program (actualRoughPositionData hΩ hf) (row r i ω) (row s j (matchSite ω))
  let L := fun i j : I => (primaryGlobalLengthCost d 1 (some (label i))+
    primaryGlobalLengthCost d 1 (some (label j)))^A
  let W := fun i : I => primaryGlobalLengthCost d A (some (label i))*
    Real.sqrt (principalChildLabelFactor t M S (label i) ρ)
  let H := fun ω : ↥P.sites => (P.areaFraction ω).toReal
  let α := 16*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)
  let V := radialWeylDensity d
  let G := (α*V)*(2:ℝ)^A*Real.sqrt (nonprincipalRelativeTail K τ C)
  have hh := primaryMatchedBand_weighted_area_cost hK t R M hR hscale hd hlarge e he a ha hwidth
    S hS hsum coords hnd count J₂ ρ hρ hρ' hτ hτ' hR₀ P m hm hcut h₁ h₂ hY opposite r s
      (Real.sqrt (nonprincipalRelativeTail K τ C)) (sqrt_relativeBand_mul_le_tail hnp ht) A Ω hΩ hpos hf
  refine ⟨hh.1,?_⟩
  have hterm (i j : I) (ω : ↥P.sites) :
      L i j*(extendedTraceNorm (D i j ω)).toReal≤(G*W i*W j)*H ω := hh.2 i j ω
  have hW (i : I) : 0≤W i :=
    mul_nonneg (primaryGlobalLengthCost_nonneg _ _ _) (Real.sqrt_nonneg _)
  have hα : 0≤α := mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    (heatDeficit_bounds (by omega) hΩ hpos hf (by positivity : 0<((d:ℕ):ℝ)/2)).1.le
  have hV : 0≤V := (radialWeylDensity_pos (by omega)).le
  let B := Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTotalMass (1/8) A)
  have hsum := primarySelected_weighted_sqrt_sum coords count J₂ A ρ hρ hρ' t M S
  change (∑ i : I,∑ j : I,∑ ω : ↥P.sites,L i j*(extendedTraceNorm (D i j ω)).toReal)≤G*B^2
  calc
    _ ≤ ∑ i : I,∑ j : I,∑ ω : ↥P.sites,(G*W i*W j)*H ω :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun ω _ => hterm i j ω)))
    _ = ∑ i : I,∑ j : I,G*W i*W j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have h : (∑ ω : ↥P.sites,H ω)=1 := P.sum_areaFraction_toReal (by omega)
      rw [← Finset.mul_sum,h,mul_one]
    _ = G*(∑ i : I,W i)^2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul,← Finset.mul_sum,pow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => hW i)) hsum 2)
      (by dsimp only [G]; positivity)

end
end HighDimPolya

end
end

/-! ## Primary Selected Exceptional Decay -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2550000

lemma primarySelected_label_sum_le {d : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (f : Option PrimaryGlobalLabel → ℝ) (hf : ∀ p,0≤f p) :
    (∑ i : PrimarySelectedLeaf coords count J₂ ρ hρ,f (some (primarySelectedLabel coords count J₂ ρ hρ i)))≤
      ∑ i,f (primaryGlobalOutputLabel coords count ρ hρ i) := by
  let T := primaryGlobalFlatTree coords count ρ hρ
  let g := fun i : T.Leaf => f (primaryGlobalLeafCode coords count ρ hρ 0 i)
  have he (i : PrimarySelectedLeaf coords count J₂ ρ hρ) :
      f (some (primarySelectedLabel coords count J₂ ρ hρ i))=g i.1 := by
    dsimp only [g]
    rw [primarySelectedLabel_spec coords count J₂ ρ hρ i]
  simp_rw [he]
  have hsub : (∑ i : PrimarySelectedLeaf coords count J₂ ρ hρ,g i.1)≤∑ i : T.Leaf,g i := by
    let pred := fun i : T.Leaf => primaryCellRefinementSelected J₂ (primaryGlobalLeafCode coords count ρ hρ 0 i)
    have huniv : (Finset.univ : Finset (PrimarySelectedLeaf coords count J₂ ρ hρ))=
        (Finset.univ : Finset T.Leaf).subtype pred := by ext i; simp
    rw [huniv,Finset.sum_subtype_eq_sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hf _)
  apply hsub.trans_eq
  rw [←T.outputEquiv.sum_comp (fun i => f (primaryGlobalOutputLabel coords count ρ hρ i))]
  apply Finset.sum_congr rfl
  intro i _
  change f (primaryGlobalLeafCode coords count ρ hρ 0 i)=
    f (primaryGlobalLeafCode coords count ρ hρ 0 (T.outputEquiv.symm (T.outputEquiv i)))
  rw [Equiv.symm_apply_apply]

lemma principalChild_buffer_weighted_sqrt_le (d A : ℕ) (t : ℝ) (M : ℕ) (S : ℝ)
    (p : PrimaryGlobalLabel) (hp : p.2.2=false) {ρ : ℝ} (hρ : 0≤ρ) :
    primaryGlobalLengthCost d A (some p)*Real.sqrt (principalChildLabelFactor t M S p ρ)≤
      Real.sqrt (400*ρ)*Real.sqrt (principalChildUniformMass t M S)*
        primaryPolynomialLabelMass (1/8) A p.1.1 p.2.1 := by
  have heq : principalChildLabelFactor t M S p ρ =
      (400*ρ)*principalChildLabelFactor t M S p (1/400) := by
    simp [principalChildLabelFactor,retainedLabelGaussianBound,hp]
    ring
  rw [heq,Real.sqrt_mul (by positivity : 0≤400*ρ)]
  have h := mul_le_mul_of_nonneg_left
    (principalChild_weighted_sqrt_le d A t M S p (by norm_num : (0:ℝ)≤1/400)
      (by norm_num : (1/400:ℝ)<1/200)) (Real.sqrt_nonneg (400*ρ))
  convert h using 1 <;> ring

section
variable {d : ℕ} (coords : List (Fin d)) (count J₂ A : ℕ)
  (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (t : ℝ) (M : ℕ) (S : ℝ)

local notation "I" => PrimarySelectedLeaf coords count J₂ ρ hρ
local notation "tag" => primarySelectedLabel coords count J₂ ρ hρ
local notation "W" => (fun i : I => primaryGlobalLengthCost d A (some (tag i))*
  Real.sqrt (principalChildLabelFactor t M S (tag i) ρ))

theorem primarySelected_buffer_weighted_sqrt_sum :
    (∑ i : I,if (tag i).2.2=false then W i else 0)≤
      Real.sqrt (400*ρ)*Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTotalMass (1/8) A) := by
  let F := primaryPolynomialRowLabelMass (1/8) A
  have hF (p : Option PrimaryGlobalLabel) : 0≤F p := by
    cases p with
    | none => exact le_rfl
    | some p => exact primaryPolynomialLabelMass_nonneg (1/8) A p.1.1 p.2.1
  let G := Real.sqrt (400*ρ)*Real.sqrt (principalChildUniformMass t M S)
  have hG : 0≤G := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hterm (i : I) : (if (tag i).2.2=false then W i else 0)≤G*F (some (tag i)) := by
    by_cases hi : (tag i).2.2=false
    · rw [ite_eq_left hi]
      exact principalChild_buffer_weighted_sqrt_le d A t M S (tag i) hi hρ.le
    · rw [ite_eq_right hi]
      exact mul_nonneg hG (hF _)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [←Finset.mul_sum] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hG
  exact (primarySelected_label_sum_le coords count J₂ ρ hρ F hF).trans
    (primaryGlobalOutputLabel_weighted_bound coords count A ρ hρ (by norm_num : (0:ℝ)<1/8))

include hρ' in
theorem primarySelected_tail_weighted_sqrt_sum (J₀ : ℕ) :
    (∑ i : I,if J₀<(tag i).1.1 ∨ J₀<(tag i).2.1 then W i else 0)≤
      Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTailMass (1/8) A J₀) := by
  let F := primaryPolynomialRowTail (1/8) A J₀
  have hF (p : Option PrimaryGlobalLabel) : 0≤F p := by
    cases p with
    | none => exact le_rfl
    | some p => exact primaryPolynomialTailTerm_nonneg (1/8) A J₀ (p.1.1,p.2.1)
  let G := Real.sqrt (principalChildUniformMass t M S)
  have hG : 0≤G := Real.sqrt_nonneg _
  have hterm (i : I) : (if J₀<(tag i).1.1 ∨ J₀<(tag i).2.1 then W i else 0)≤G*F (some (tag i)) := by
    by_cases hi : J₀<(tag i).1.1 ∨ J₀<(tag i).2.1
    · simp only [F,primaryPolynomialRowTail,primaryPolynomialTailTerm,ite_eq_left hi]
      exact principalChild_weighted_sqrt_le d A t M S (tag i) hρ.le hρ'
    · rw [ite_eq_right hi]
      exact mul_nonneg hG (hF _)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [←Finset.mul_sum] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hG
  exact (primarySelected_label_sum_le coords count J₂ ρ hρ F hF).trans
    (primaryGlobalOutputLabel_tail_bound coords count A J₀ ρ hρ (by norm_num : (0:ℝ)<1/8))

end
end HighDimPolya

end
end

/-! ## Primary Matched Principal Exceptional -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

lemma sum_weighted_area_meeting_le {ι ν : Type*} [Fintype ι] [Fintype ν]
    (selected : ι → Prop) [DecidablePred selected]
    (W : ι → ℝ) (P : ν → ℝ) (cost : ι → ι → ν → ℝ) (G : ℝ)
    (hG : 0≤G) (hW : ∀ i,0≤W i) (hP : ∀ k,0≤P k) (hPsum : (∑ k,P k)=1)
    (hcost : ∀ i j k,cost i j k≤G*W i*W j*P k) :
    (∑ i,∑ j,∑ k,if selected i ∨ selected j then cost i j k else 0)≤
      2*G*(∑ i,if selected i then W i else 0)*(∑ j,W j) := by
  let V := fun i => if selected i then W i else 0
  have hterm (i j : ι) (k : ν) :
      (if selected i ∨ selected j then cost i j k else 0)≤
        G*(V i*W j+W i*V j)*P k := by
    by_cases hi : selected i <;> by_cases hj : selected j
    · simp only [V,hi,hj,true_or,ite_true]
      have hc := hcost i j k
      rw [mul_assoc G (W i) (W j)] at hc
      exact hc.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (hW i) (hW j))) hG) (hP k))
    · simpa only [V,hi,hj,true_or,ite_true,ite_false,mul_zero,add_zero,mul_assoc] using hcost i j k
    · simpa only [V,hi,hj,false_or,ite_true,ite_false,zero_mul,zero_add,mul_assoc] using hcost i j k
    · simp [V,hi,hj]
  have hprod (f g : ι → ℝ) :
      (∑ i,∑ j,G*(f i*g j))=G*(∑ i,f i)*(∑ j,g j) := by
    simp_rw [←mul_assoc,←Finset.mul_sum]
    rw [←Finset.sum_mul,←Finset.mul_sum]
  calc
    _ ≤ ∑ i,∑ j,∑ k,G*(V i*W j+W i*V j)*P k :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hterm i j k)))
    _ = ∑ i,∑ j,G*(V i*W j+W i*V j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [←Finset.mul_sum,hPsum,mul_one]
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,hprod]
      ring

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
local notation "ss" => SourceCellMask.familyList m
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e (ss)

include hlarge hwidth hnd hρ' hτ hτ' hR₀ hm in
theorem primaryEqualPrincipal_buffer_tail_weighted_cost
    (hcut : J₂<count) (h₁ : 8*((J₂+1)+K+3)≤d) (h₂ : K*((J₂+1)+K+3)≤d)
    (hY : ∀ k∈coords.take (J₂+1),∀ l,e l≠k)
    (J₀ A : ℕ) (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hpos : 0<volume Ω) (hf : volume Ω<⊤) :
    let k := fun ω : ↥P.sites => SourceCellMask.familyListIndex m (ω,.principal)
    let row := fun (i : I) ω =>
      primaryCellChildIndex coords count J₂ ρ hρ e (ss) i.1 i.2 (some (k ω))
    let D := fun i j ω => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (actualRoughPositionData hΩ hf) (row i ω) (row j ω)
    let L := fun i j : I => (primaryGlobalLengthCost d 1 (some (tag i))+
      primaryGlobalLengthCost d 1 (some (tag j)))^A
    let bad := fun i : I => (tag i).2.2=false ∨ J₀<(tag i).1.1 ∨ J₀<(tag i).2.1
    let B := Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTotalMass (1/8) A)
    (∀ i j ω,IsTraceClass (D i j ω)) ∧
      (∑ i : I,∑ j : I,∑ ω : ↥P.sites,
        if bad i ∨ bad j then L i j*(extendedTraceNorm (D i j ω)).toReal else 0)≤
      (32*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)*radialWeylDensity d)*(2:ℝ)^A*
        (Real.sqrt (400*ρ)*B+
          Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTailMass (1/8) A J₀))*B := by
  dsimp only
  let k := fun ω : ↥P.sites => SourceCellMask.familyListIndex m (ω,.principal)
  let row := fun (i : I) ω => primaryCellChildIndex coords count J₂ ρ hρ e (ss) i.1 i.2 (some (k ω))
  let D := fun i j ω => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
    (U).fromOne.program (actualRoughPositionData hΩ hf) (row i ω) (row j ω)
  let L := fun i j : I => (primaryGlobalLengthCost d 1 (some (tag i))+
    primaryGlobalLengthCost d 1 (some (tag j)))^A
  let bad := fun i : I => (tag i).2.2=false ∨ J₀<(tag i).1.1 ∨ J₀<(tag i).2.1
  let : DecidablePred bad := fun i => inferInstanceAs
    (Decidable ((tag i).2.2=false ∨ J₀<(tag i).1.1 ∨ J₀<(tag i).2.1))
  let W := fun i : I => primaryGlobalLengthCost d A (some (tag i))*
    Real.sqrt (principalChildLabelFactor t M S (tag i) ρ)
  let H := fun ω : ↥P.sites => (P.areaFraction ω).toReal
  let G := (16*realVolume Ω*heatDeficit Ω (((d:ℕ):ℝ)/2)*radialWeylDensity d)*(2:ℝ)^A
  let B := Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTotalMass (1/8) A)
  let E := Real.sqrt (400*ρ)*B+
    Real.sqrt (principalChildUniformMass t M S)*(4*primaryPolynomialTailMass (1/8) A J₀)
  have hG : 0≤G := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      (heatDeficit_bounds (by omega) hΩ hpos hf (by positivity : 0<((d:ℕ):ℝ)/2)).1.le)
    (radialWeylDensity_pos (by omega)).le) (by positivity)
  have hW (i : I) : 0≤W i :=
    mul_nonneg (primaryGlobalLengthCost_nonneg _ _ _) (Real.sqrt_nonneg _)
  have hArea : (∑ ω : ↥P.sites,H ω)=1 := P.sum_areaFraction_toReal (by omega)
  have hh := primaryMatchedBand_weighted_area_cost hK t R M hR hscale hd hlarge e he a ha hwidth
    S hS hsum coords hnd count J₂ ρ hρ hρ' hτ hτ' hR₀ P m hm hcut h₁ h₂ hY
      false .principal .principal 1 (by simp [retainedBandRelativeBound]) A Ω hΩ hpos hf
  refine ⟨hh.1,?_⟩
  have hterm (i j : I) (ω : ↥P.sites) :
      L i j*(extendedTraceNorm (D i j ω)).toReal≤G*W i*W j*H ω := by
    simpa only [G,mul_one,Bool.false_eq_true,ite_false] using hh.2 i j ω
  have hsum := primarySelected_weighted_sqrt_sum coords count J₂ A ρ hρ hρ' t M S
  have hBad : (∑ i : I,if bad i then W i else 0)≤E := by
    have hi (i : I) : (if bad i then W i else 0)≤
        (if (tag i).2.2=false then W i else 0)+
          (if J₀<(tag i).1.1 ∨ J₀<(tag i).2.1 then W i else 0) := by
      by_cases hb : (tag i).2.2=false <;> by_cases ht : J₀<(tag i).1.1 ∨ J₀<(tag i).2.1 <;>
        simp [bad,hb,ht,hW i]
    apply (Finset.sum_le_sum (fun i _ => hi i)).trans
    rw [Finset.sum_add_distrib]
    exact add_le_add ((primarySelected_buffer_weighted_sqrt_sum coords count J₂ A ρ hρ t M S).trans_eq
        (by dsimp only [B]; ring))
      (primarySelected_tail_weighted_sqrt_sum coords count J₂ A ρ hρ hρ' t M S J₀)
  change (∑ i : I,∑ j : I,∑ ω : ↥P.sites,
    if bad i ∨ bad j then L i j*(extendedTraceNorm (D i j ω)).toReal else 0)≤_
  apply (sum_weighted_area_meeting_le bad W H (fun i j ω => L i j*(extendedTraceNorm (D i j ω)).toReal)
    G hG hW (fun _ => ENNReal.toReal_nonneg) hArea hterm).trans
  have hB : 0≤B := (Finset.sum_nonneg fun i _ => hW i).trans hsum
  have hE : 0≤E := by
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB)
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (primaryPolynomialTailMass_nonneg _ _ _)))
  have h2G : 0≤2*G := mul_nonneg (by norm_num) hG
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hBad h2G) hsum
    (Finset.sum_nonneg fun i _ => hW i) (mul_nonneg h2G hE)
  exact h.trans_eq (by dsimp only [G,E,B]; ring)

end
end HighDimPolya

end
end
