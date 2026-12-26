/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Primary.Labels
import Mathlib.Tactic

/-! # Signed blocks and row trace estimates -/

/-! ## Mixed rows consume the proved compact-mask trace bounds

Every auxiliary column of the original evaluated program is retained.
The fixed finite-mask Fourier mass is independent of the domain, the
coordinate split levels, and the primary labels. No trace estimate is
assumed by the mixed-program predicate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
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
  (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)
  (δ : ℝ) (hδ : 0<δ) (ss : List (CompactFlatSplit K))

def primaryMixedTraceMass : ℝ :=
  primaryCoordinateTraceMass (n := n) (K := K) (J := J) (L := L) (b := b) (m := m)
    t M S c hc δ hδ+
  primaryExponentialTraceMass (n := n) (K := K) (J := J) (L := L) (b := b) (m := m)
    t M S c hc*compactSplitMomentMass ss

def mixedRefinementTraceConstant : ℝ :=
  primaryRotationTraceConstant t M S c δ hc hδ+
    primaryExponentialTraceConstant t M S c hc*compactSplitMomentMass ss

lemma primaryMixedTraceMass_factor :
    primaryMixedTraceMass (n := n) (K := K) (J := J) (L := L) (b := b) (m := m)
      t M S c hc δ hδ ss=
      radialWeylDensity ((n+K)+1)*mixedRefinementTraceConstant t M S c hc δ hδ ss*
        Real.exp (-(J:ℝ)/8-(b:ℝ)^2/16-(L:ℝ)/8-(m:ℝ)^2/16) := by
  unfold primaryMixedTraceMass primaryCoordinateTraceMass primaryExponentialTraceMass
    mixedRefinementTraceConstant
  ring

lemma primaryMixedTraceMass_nonneg :
    0 ≤ primaryMixedTraceMass (n := n) (K := K) (J := J) (L := L) (b := b) (m := m)
      t M S c hc δ hδ ss :=
  add_nonneg (primaryCoordinateTraceMass_nonneg t M S c hc δ hδ)
    (mul_nonneg (primaryExponentialTraceMass_nonneg t M S c hc)
      (compactSplitMomentMass_nonneg ss))

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryMixedFactor_coefficients
    (r : EndpointDifferenceTerm ((n+K)+1))
    (hr : IsMixedRotationFactor e ss δ r.active) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ i,0 ≤ β i) ∧
      (∑ i,β i) ≤ primaryMixedTraceMass (n := n) (K := K)
        (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ss ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        extendedTraceNorm (r.operator
          (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
            g h a ha S hS hsum ρ σ σ' Ω hf)) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  rcases hr with hr | ⟨s,hs,p,q,heq⟩
  · obtain ⟨β,hβ,hβsum,htrace⟩ := primaryCoordinateFactor_coefficients (b := b) (m := m)
      hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ'
      hρ hρ' hσ hσ' c hc hsmall δ hδ r hr
    refine ⟨β,hβ,hβsum.trans ?_,htrace⟩
    exact le_add_of_nonneg_right (mul_nonneg (primaryExponentialTraceMass_nonneg t M S c hc)
      (compactSplitMomentMass_nonneg ss))
  · obtain ⟨β,hβ,hβsum,htrace⟩ := primaryCompactSplitEntry_coefficients (b := b) (m := m)
      hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ'
      hρ hρ' hσ hσ' c hc hsmall s.mask s.smooth s.compact s.level s.width p q
    refine ⟨β,hβ,?_,?_⟩
    · rw [hβsum]
      apply (mul_le_mul_of_nonneg_left
        ((s.entry_moment_le p q).trans (compactSplitMomentMass_member_le ss s hs))
        (primaryExponentialTraceMass_nonneg t M S c hc)).trans
      exact le_add_of_nonneg_left (primaryCoordinateTraceMass_nonneg t M S c hc δ hδ)
    · intro Ω hΩ hf
      have hm := r.active.multiplier_eq_of_weight_eq
        (compactSplitEntryMask e s.mask s.smooth s.level s.width p q) heq
      have hop : r.operator
          (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
            g h a ha S hS hsum ρ σ σ' Ω hf)=
          EndpointDifferenceTerm.operator
          (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
            g h a ha S hS hsum ρ σ σ' Ω hf)
            ⟨r.left,compactSplitEntryMask e s.mask s.smooth s.level s.width p q,r.right⟩ := by
        simp only [EndpointDifferenceTerm.operator,hm]
      rw [hop]
      exact htrace r.left r.right Ω hΩ hf

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryMixedTerms_coefficients
    (rs : List (EndpointDifferenceTerm ((n+K)+1)))
    (hrs : ∀ r∈rs,IsMixedRotationFactor e ss δ r.active) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ i,0 ≤ β i) ∧
      (∑ i,β i) ≤ (rs.length:ℝ)*primaryMixedTraceMass
        (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ss ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        ((rs.map fun r => extendedTraceNorm (r.operator
          (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
            g h a ha S hS hsum ρ σ σ' Ω hf))).sum) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  induction rs with
  | nil =>
    refine ⟨fun _ => 0,fun _ => le_rfl,?_,?_⟩
    · simp
    · intro Ω hs hf
      simp [primaryCoordinateGradientCost]
  | cons r rs ih =>
    obtain ⟨β,hβ,hβsum,hβtrace⟩ := primaryMixedFactor_coefficients (b := b) (m := m)
      hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
      c hc hsmall δ hδ ss r (hrs r List.mem_cons_self)
    obtain ⟨γ,hγ,hγsum,hγtrace⟩ := ih (fun s hs => hrs s (List.mem_cons_of_mem _ hs))
    refine ⟨fun i => β i+γ i,fun i => add_nonneg (hβ i) (hγ i),?_,?_⟩
    · rw [Finset.sum_add_distrib]
      apply (add_le_add hβsum hγsum).trans_eq
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
    · intro Ω hs hf
      simp only [List.map_cons,List.sum_cons]
      apply (add_le_add (hβtrace Ω hs hf) (hγtrace Ω hs hf)).trans_eq
      rw [← ENNReal.ofReal_add (primaryCoordinateGradientCost_nonneg Ω β hβ)
        (primaryCoordinateGradientCost_nonneg Ω γ hγ),primaryCoordinateGradientCost_add]

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryMixedRow_factorCount_coefficients
    {N : ℕ} (p : FlatSplitProgram ((n+K)+1) N) (hp : p.UsesMixedSplits e ss δ)
    (i j : FlatPartitionIndex N) (φ ψ : EndpointUnitMask ((n+K)+1)) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ k,0 ≤ β k) ∧
      (∑ k,β k) ≤ ((p.rowFactors i j).length:ℝ)*primaryMixedTraceMass
        (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ss ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        let T := primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
          g h a ha S hS hsum ρ σ σ' Ω hf
        extendedTraceNorm (φ.multiplier.comp
          ((T.comp (p.rowMultiplier i j)-(p.rowMultiplier i j).comp T).comp ψ.multiplier)) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  let rs := (p.rowDifferenceTerms i j).map fun r => r.masked φ ψ
  have hrs : ∀ r∈rs,IsMixedRotationFactor e ss δ r.active := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact p.rowFactors_mixed e ss δ hp i j s.active
      (EndpointUnitMask.differenceTerms_active_mem _ s hs)
  obtain ⟨β,hβ,hβsum,hβtrace⟩ := primaryMixedTerms_coefficients (b := b) (m := m)
    hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
    c hc hsmall δ hδ ss rs hrs
  refine ⟨β,hβ,?_,?_⟩
  · apply hβsum.trans
    apply mul_le_mul_of_nonneg_right _ (primaryMixedTraceMass_nonneg t M S c hc δ hδ ss)
    exact_mod_cast (show rs.length ≤ (p.rowFactors i j).length by
      simp only [rs,List.length_map,FlatSplitProgram.rowDifferenceTerms,
        EndpointUnitMask.differenceTerms_length,le_refl])
  · intro Ω hs hf
    dsimp only
    let T := primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
      g h a ha S hS hsum ρ σ σ' Ω hf
    have heq :
        φ.multiplier.comp
          ((T.comp (p.rowMultiplier i j)-(p.rowMultiplier i j).comp T).comp ψ.multiplier)=
          ((rs.map fun r => r.operator T).sum) := by
      have hdifference := p.row_position_difference i j T
      change T.comp (p.rowMultiplier i j)-(p.rowMultiplier i j).comp T=
        ((p.rowDifferenceTerms i j).map fun r => r.operator T).sum at hdifference
      rw [hdifference]
      simp only [rs,List.map_map]
      induction p.rowDifferenceTerms i j with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons,List.sum_cons,add_comp,comp_add,ih]
        congr 1
        exact (r.masked_operator φ ψ T).symm
    rw [heq]
    apply le_trans _ (hβtrace Ω hs hf)
    induction rs with
    | nil => simp [extendedTraceNorm_zero]
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (extendedTraceNorm_add_le _ _).trans (add_le_add le_rfl ih)

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryMixedRow_coefficients
    {N : ℕ} (p : FlatSplitProgram ((n+K)+1) N) (hp : p.UsesMixedSplits e ss δ)
    (i j : FlatPartitionIndex N) (φ ψ : EndpointUnitMask ((n+K)+1)) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ k,0 ≤ β k) ∧
      (∑ k,β k) ≤ (N:ℝ)*primaryMixedTraceMass
        (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ss ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        let T := primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
          g h a ha S hS hsum ρ σ σ' Ω hf
        extendedTraceNorm (φ.multiplier.comp
          ((T.comp (p.rowMultiplier i j)-(p.rowMultiplier i j).comp T).comp ψ.multiplier)) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  obtain ⟨β,hβ,hβsum,htrace⟩ := primaryMixedRow_factorCount_coefficients (b := b) (m := m)
    hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
    c hc hsmall δ hδ ss p hp i j φ ψ
  refine ⟨β,hβ,hβsum.trans ?_,htrace⟩
  apply mul_le_mul_of_nonneg_right _ (primaryMixedTraceMass_nonneg t M S c hc δ hδ ss)
  exact_mod_cast p.rowFactors_length_le i j

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryMixedWholeRow_coefficients
    {N : ℕ} (p : FlatSplitProgram ((n+K)+1) N) (hp : p.UsesMixedSplits e ss δ)
    (i : FlatPartitionIndex N)
    (φ ψ : FlatPartitionIndex N → EndpointUnitMask ((n+K)+1)) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ k,0 ≤ β k) ∧
      (∑ k,β k) ≤ (N:ℝ)*((N:ℝ)+1)*primaryMixedTraceMass
        (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ss ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        let T := primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
          g h a ha S hS hsum ρ σ σ' Ω hf
        (∑ j,extendedTraceNorm ((φ j).multiplier.comp
          ((T.comp (p.rowMultiplier i j)-(p.rowMultiplier i j).comp T).comp
            (ψ j).multiplier))) ≤ ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  have hrows (j : FlatPartitionIndex N) :=
    primaryMixedRow_coefficients (b := b) (m := m) hn hK t R M hR hscale hd hJ hL
      e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' c hc hsmall δ hδ ss
      p hp i j (φ j) (ψ j)
  choose β hβ hβsum hβtrace using hrows
  let γ : Fin ((n+K)+1) → ℝ := fun k => ∑ j,β j k
  have hγ : ∀ k,0 ≤ γ k := fun k => Finset.sum_nonneg fun j _ => hβ j k
  refine ⟨γ,hγ,?_,?_⟩
  · dsimp only [γ]
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum fun j _ => hβsum j).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,flatPartitionIndex_card,Nat.cast_add,
      Nat.cast_one]
    ring
  · intro Ω hs hf
    dsimp only
    apply (Finset.sum_le_sum fun j _ => hβtrace j Ω hs hf).trans_eq
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      primaryCoordinateGradientCost_nonneg Ω (β j) (hβ j))]
    congr 1
    dsimp only [primaryCoordinateGradientCost,γ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryMixedRowPair_coefficients
    {N : ℕ} (p : FlatSplitProgram ((n+K)+1) N) (hp : p.UsesMixedSplits e ss δ)
    (i k : FlatPartitionIndex N) (φ ψ : EndpointUnitMask ((n+K)+1)) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ j,0 ≤ β j) ∧
      (∑ j,β j) ≤ (N:ℝ)*((N:ℝ)+1)*primaryMixedTraceMass
        (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ss ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        extendedTraceNorm (φ.multiplier.comp ((p.rowPairCommutator i k
          (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
            g h a ha S hS hsum ρ σ σ' Ω hf)).comp ψ.multiplier)) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  obtain ⟨β,hβ,hβsum,htrace⟩ := primaryMixedWholeRow_coefficients (b := b) (m := m)
    hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
    c hc hsmall δ hδ ss p hp k
    (fun j => φ.mul (EndpointUnitMask.product (p.rowFactors i j))) (fun _ => ψ)
  refine ⟨β,hβ,hβsum,?_⟩
  intro Ω hs hf
  have ht := htrace Ω hs hf
  have heq : φ.multiplier.comp ((p.rowPairCommutator i k
      (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
        g h a ha S hS hsum ρ σ σ' Ω hf)).comp ψ.multiplier)=
      ∑ j,(φ.mul (EndpointUnitMask.product (p.rowFactors i j))).multiplier.comp
        (((primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
          g h a ha S hS hsum ρ σ σ' Ω hf).comp (p.rowMultiplier k j)-
            (p.rowMultiplier k j).comp
              (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
                g h a ha S hS hsum ρ σ σ' Ω hf)).comp ψ.multiplier) := by
    simp only [FlatSplitProgram.rowPairCommutator,EndpointUnitMask.multiplier_mul]
    apply ContinuousLinearMap.ext
    intro u
    simp only [comp_apply,sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  rw [heq]
  exact (extendedTraceNorm_sum_le _ _).trans ht

end HighDimPolya

end
end

/-! ## Mixed trace coefficients depend on each row's ancestral depth

All columns of the original matrix remain in the operator. Structurally
inactive columns have a zero multiplier and receive zero coefficients.
The resulting mass is independent of the total size of the program.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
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
  (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)
  (δ : ℝ) (hδ : 0<δ) (ss : List (CompactFlatSplit K))

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryMixedRow_activeFactorCount_coefficients
    {N : ℕ} (p : FlatSplitProgram ((n+K)+1) N) (hp : p.UsesMixedSplits e ss δ)
    (i j : FlatPartitionIndex N) (φ ψ : EndpointUnitMask ((n+K)+1)) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ k,0 ≤ β k) ∧
      (∑ k,β k) ≤ (p.rowActiveFactorCount i j:ℝ)*primaryMixedTraceMass
        (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ss ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        let T := primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
          g h a ha S hS hsum ρ σ σ' Ω hf
        extendedTraceNorm (φ.multiplier.comp
          ((T.comp (p.rowMultiplier i j)-(p.rowMultiplier i j).comp T).comp ψ.multiplier)) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  cases hij : p.rowColumnActive i j with
  | false =>
    refine ⟨fun _ => 0,fun _ => le_rfl,?_,?_⟩
    · simp [FlatSplitProgram.rowActiveFactorCount,hij]
    · intro Ω hs hf
      dsimp only
      rw [p.rowMultiplier_inactive i j hij]
      simp [extendedTraceNorm_zero,primaryCoordinateGradientCost]
  | true =>
    simpa only [FlatSplitProgram.rowActiveFactorCount,hij,ite_true] using
      primaryMixedRow_factorCount_coefficients (b := b) (m := m)
        hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ'
        hρ hρ' hσ hσ' c hc hsmall δ hδ ss p hp i j φ ψ

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryMixedWholeRow_local_coefficients
    {N : ℕ} (p : FlatSplitProgram ((n+K)+1) N) (hp : p.UsesMixedSplits e ss δ)
    (i : FlatPartitionIndex N)
    (φ ψ : FlatPartitionIndex N → EndpointUnitMask ((n+K)+1)) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ k,0 ≤ β k) ∧
      (∑ k,β k) ≤ (p.rowDepth i:ℝ)*((p.rowDepth i:ℝ)+1)*primaryMixedTraceMass
        (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ss ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        let T := primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
          g h a ha S hS hsum ρ σ σ' Ω hf
        (∑ j,extendedTraceNorm ((φ j).multiplier.comp
          ((T.comp (p.rowMultiplier i j)-(p.rowMultiplier i j).comp T).comp
            (ψ j).multiplier))) ≤ ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  have hrows (j : FlatPartitionIndex N) :=
    primaryMixedRow_activeFactorCount_coefficients (b := b) (m := m) hn hK t R M hR hscale
      hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' c hc hsmall δ hδ ss
      p hp i j (φ j) (ψ j)
  choose β hβ hβsum hβtrace using hrows
  let γ : Fin ((n+K)+1) → ℝ := fun k => ∑ j,β j k
  have hγ : ∀ k,0 ≤ γ k := fun k => Finset.sum_nonneg fun j _ => hβ j k
  refine ⟨γ,hγ,?_,?_⟩
  · dsimp only [γ]
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum fun j _ => hβsum j).trans
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (primaryMixedTraceMass_nonneg t M S c hc δ hδ ss)
    exact_mod_cast p.rowActiveFactorCount_total_le i
  · intro Ω hs hf
    dsimp only
    apply (Finset.sum_le_sum fun j _ => hβtrace j Ω hs hf).trans_eq
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      primaryCoordinateGradientCost_nonneg Ω (β j) (hβ j))]
    congr 1
    dsimp only [primaryCoordinateGradientCost,γ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryMixedRowPair_local_coefficients
    {N : ℕ} (p : FlatSplitProgram ((n+K)+1) N) (hp : p.UsesMixedSplits e ss δ)
    (i k : FlatPartitionIndex N) (φ ψ : EndpointUnitMask ((n+K)+1)) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ j,0 ≤ β j) ∧
      (∑ j,β j) ≤ (p.rowDepth k:ℝ)*((p.rowDepth k:ℝ)+1)*primaryMixedTraceMass
        (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ss ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        extendedTraceNorm (φ.multiplier.comp ((p.rowPairCommutator i k
          (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
            g h a ha S hS hsum ρ σ σ' Ω hf)).comp ψ.multiplier)) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  obtain ⟨β,hβ,hβsum,htrace⟩ := primaryMixedWholeRow_local_coefficients (b := b) (m := m)
    hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
    c hc hsmall δ hδ ss p hp k
    (fun j => φ.mul (EndpointUnitMask.product (p.rowFactors i j))) (fun _ => ψ)
  refine ⟨β,hβ,hβsum,?_⟩
  intro Ω hs hf
  have ht := htrace Ω hs hf
  have heq : φ.multiplier.comp ((p.rowPairCommutator i k
      (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
        g h a ha S hS hsum ρ σ σ' Ω hf)).comp ψ.multiplier)=
      ∑ j,(φ.mul (EndpointUnitMask.product (p.rowFactors i j))).multiplier.comp
        (((primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
          g h a ha S hS hsum ρ σ σ' Ω hf).comp (p.rowMultiplier k j)-
            (p.rowMultiplier k j).comp
              (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
                g h a ha S hS hsum ρ σ σ' Ω hf)).comp ψ.multiplier) := by
    simp only [FlatSplitProgram.rowPairCommutator,EndpointUnitMask.multiplier_mul]
    apply ContinuousLinearMap.ext
    intro u
    simp only [comp_apply,sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  rw [heq]
  exact (extendedTraceNorm_sum_le _ _).trans ht

end HighDimPolya

end
end

/-! ## The partition rows tensored with the gradient lift

The finite coordinates are reindexed by `equivFin`, with exact sums.
Both row systems use the same scalar weight. Their norms and
kernel factors are proved from the evaluated orthogonal matrix and the
existing normalized gradient lift, not furnished as hypotheses.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
set_option backward.isDefEq.respectTransparency false

namespace FlatPartitionSystem
variable {d K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (S : FlatPartitionSystem d ι)

lemma row_dot (ξ : Ambient d) (i j : ι) :
    (∑ k,S.rotation ξ i k*S.rotation ξ j k)=if i=j then 1 else 0 := by
  have h := congr_fun (congr_fun (S.orthogonal ξ) i) j
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using h

def tensorRow (R : ℝ) (e : Fin K → Fin d) (i : ι) (ξ : Ambient d) :
    PiLp 2 (fun _ : Fin (Fintype.card (ι × Fin (K+1))) => ℂ) :=
  WithLp.toLp 2 fun n =>
    (S.rotation ξ i ((Fintype.equivFin (ι × Fin (K+1))).symm n).1:ℂ)*
      gradientLiftDirection R e ξ ((Fintype.equivFin (ι × Fin (K+1))).symm n).2

def referenceTensorRow (_S : FlatPartitionSystem d ι) (R : ℝ)
    (e : Fin K → Fin d) (i : ι) (ξ : Ambient d) :
    PiLp 2 (fun _ : Fin (Fintype.card (ι × Fin (K+1))) => ℂ) :=
  WithLp.toLp 2 fun n =>
    if ((Fintype.equivFin (ι × Fin (K+1))).symm n).1=i then
      gradientLiftDirection R e ξ ((Fintype.equivFin (ι × Fin (K+1))).symm n).2 else 0

theorem tensorRow_inner (R : ℝ) (e : Fin K → Fin d) (i j : ι) (ξ η : Ambient d) :
    ⟪S.tensorRow R e i ξ,S.tensorRow R e j η⟫_ℂ=
      ((∑ k,S.rotation ξ i k*S.rotation η j k:ℝ):ℂ)*
        ⟪gradientLiftDirection R e ξ,gradientLiftDirection R e η⟫_ℂ := by
  simp only [PiLp.inner_apply,tensorRow,RCLike.inner_apply',
    map_mul,Complex.conj_ofReal]
  rw [(Fintype.equivFin (ι × Fin (K+1))).symm.sum_comp
    (fun p : ι × Fin (K+1) =>
      (S.rotation ξ i p.1:ℂ)*conj (gradientLiftDirection R e ξ p.2)*
        ((S.rotation η j p.1:ℂ)*gradientLiftDirection R e η p.2))]
  rw [Fintype.sum_prod_type]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem referenceTensorRow_inner (R : ℝ) (e : Fin K → Fin d)
    (i j : ι) (ξ η : Ambient d) :
    ⟪S.referenceTensorRow R e i ξ,S.referenceTensorRow R e j η⟫_ℂ=
      (if i=j then 1 else 0 : ℂ)*
        ⟪gradientLiftDirection R e ξ,gradientLiftDirection R e η⟫_ℂ := by
  simp only [PiLp.inner_apply,referenceTensorRow,RCLike.inner_apply']
  rw [(Fintype.equivFin (ι × Fin (K+1))).symm.sum_comp
    (fun p : ι × Fin (K+1) =>
      conj (if p.1=i then gradientLiftDirection R e ξ p.2 else 0)*
        (if p.1=j then gradientLiftDirection R e η p.2 else 0)),Fintype.sum_prod_type]
  by_cases hij : i=j
  · subst j
    simp
  · simp [hij,Ne.symm hij]

lemma tensorRow_norm_sq (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)
    (i : ι) (ξ : Ambient d) : ‖S.tensorRow R e i ξ‖^2=1 := by
  have h := S.tensorRow_inner R e i i ξ ξ
  rw [S.row_dot ξ i i] at h
  simp only [ite_true,Complex.ofReal_one,one_mul,inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow,gradientLiftDirection_norm_sq R hR e ξ,RCLike.ofReal_one] at h
  change (↑(‖S.tensorRow R e i ξ‖^2):ℂ)=1 at h
  simpa only [Complex.ofReal_re,Complex.one_re] using congr_arg Complex.re h

lemma referenceTensorRow_norm_sq (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)
    (i : ι) (ξ : Ambient d) : ‖S.referenceTensorRow R e i ξ‖^2=1 := by
  have h := S.referenceTensorRow_inner R e i i ξ ξ
  simp only [ite_true,one_mul,inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow,gradientLiftDirection_norm_sq R hR e ξ,RCLike.ofReal_one] at h
  change (↑(‖S.referenceTensorRow R e i ξ‖^2):ℂ)=1 at h
  simpa only [Complex.ofReal_re,Complex.one_re] using congr_arg Complex.re h

lemma tensorRow_measurable (R : ℝ) (e : Fin K → Fin d) (i : ι) :
    Measurable (S.tensorRow R e i) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro n
  exact (Complex.continuous_ofReal.measurable.comp (S.rotation_measurable i _)).mul
    ((PiLp.continuous_apply 2 _ _).comp (continuous_gradientLiftDirection R e)).measurable

lemma referenceTensorRow_measurable (R : ℝ) (e : Fin K → Fin d) (i : ι) :
    Measurable (S.referenceTensorRow R e i) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro n
  by_cases hn : ((Fintype.equivFin (ι × Fin (K+1))).symm n).1=i
  · simp only [ite_true,hn]
    convert! ((PiLp.continuous_apply 2 _ _).comp
      (continuous_gradientLiftDirection R e)).measurable using 1
  · simpa only [referenceTensorRow,ite_eq_right hn] using (measurable_const (a := (0:ℂ)))

lemma weighted_output_memLp (b : Ambient d → ℝ)
    (hb : MemLp b 2 (angularFrequencyMeasure d)) (i : ι) :
    MemLp (fun ξ => b ξ*S.output ξ i) 2 (angularFrequencyMeasure d) := by
  apply hb.norm.mono' (hb.aestronglyMeasurable.mul
    (S.output_measurable i).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ξ => by
    change ‖b ξ*S.output ξ i‖≤‖b ξ‖
    rw [norm_mul,Real.norm_of_nonneg (S.output_bounds ξ i).1]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (S.output_bounds ξ i).2 (norm_nonneg _)

def fourierRow (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i : ι) :
    FourierUnitRowData d (Fintype.card (ι × Fin (K+1))) where
  weight := fun ξ => b ξ*S.output ξ i
  weight_memLp := S.weighted_output_memLp b hb i
  row := S.tensorRow R e i
  row_measurable := S.tensorRow_measurable R e i
  row_norm_sq := S.tensorRow_norm_sq R hR e i

def referenceFourierRow (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i : ι) :
    FourierUnitRowData d (Fintype.card (ι × Fin (K+1))) where
  weight := fun ξ => b ξ*S.output ξ i
  weight_memLp := S.weighted_output_memLp b hb i
  row := S.referenceTensorRow R e i
  row_measurable := S.referenceTensorRow_measurable R e i
  row_norm_sq := S.referenceTensorRow_norm_sq R hR e i

def roughBlock {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι) :=
  actualRoughDifferenceBlock hs hf
    (S.fourierRow b hb R hR e i) (S.fourierRow b hb R hR e j)
    (S.referenceFourierRow b hb R hR e i) (S.referenceFourierRow b hb R hR e j)

theorem roughBlock_traceNorm_le (hd : 0<d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι) :
    extendedTraceNorm (S.roughBlock hs hf b hb R hR e i j)≤
      ENNReal.ofReal ((16*realVolume Ω*heatDeficit Ω ((d:ℝ)/2))*
        Real.sqrt (∫ ξ,(b ξ*S.output ξ i)^2 ∂angularFrequencyMeasure d)*
          Real.sqrt (∫ ξ,(b ξ*S.output ξ j)^2 ∂angularFrequencyMeasure d)) :=
  actualRoughDifferenceBlock_traceNorm_le hd hs hp hf _ _ _ _ rfl rfl

theorem roughBlock_double_kernel {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι)
    (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ⟪v,S.roughBlock hs hf b hb R hR e i j u⟫_ℂ=
      ∫ p : Ambient d × Ambient d,
        ((b p.1*S.output p.1 i*(b p.2*S.output p.2 j):ℝ):ℂ)*
          (((∑ k,S.rotation p.1 i k*S.rotation p.2 j k:ℝ):ℂ)-
            (if i=j then 1 else 0 : ℂ))*
              ⟪gradientLiftDirection R e p.1,gradientLiftDirection R e p.2⟫_ℂ*
                (conj (v p.1)*u p.2)*
                  angularFourier (fun x => (roughHeatPosition Ω x:ℂ)) (p.1-p.2)
                    ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d) := by
  rw [roughBlock,actualRoughDifferenceBlock_double_kernel hs hf
    (S.fourierRow b hb R hR e i) (S.fourierRow b hb R hR e j)
    (S.referenceFourierRow b hb R hR e i) (S.referenceFourierRow b hb R hR e j) rfl rfl]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only [fourierRow,referenceFourierRow]
    rw [S.tensorRow_inner,S.referenceTensorRow_inner]
    ring

end FlatPartitionSystem
end HighDimPolya

end
end

/-! ## The normalized gradient column uses the mixed-row trace

Scalar row multipliers commute with the gradient coordinates. Consequently
the tensor-column commutator is the finite sum of the scalar commutators
with literal conjugate and ordinary gradient coordinates at the endpoints.
No derivative bound on the gradient column is inserted as a hypothesis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def gradientDirectionMask {d K : ℕ} (R : ℝ) (hR : R≠0)
    (e : Fin K → Fin d) (k : Fin (K+1)) : EndpointUnitMask d where
  weight := fun ξ => gradientLiftDirection R e ξ k
  measurable_weight :=
    ((PiLp.continuous_apply 2 _ k).comp (continuous_gradientLiftDirection R e)).measurable
  norm_le_one := fun ξ => by
    have hn : ‖gradientLiftDirection R e ξ‖=1 := by
      nlinarith only [gradientLiftDirection_norm_sq R hR e ξ,
        norm_nonneg (gradientLiftDirection R e ξ)]
    exact (PiLp.norm_apply_le _ k).trans_eq hn

lemma gradientDirectionMask_linfty {d K : ℕ} (R : ℝ) (hR : R≠0)
    (e : Fin K → Fin d) (k : Fin (K+1)) :
    (gradientDirectionMask R hR e k).linfty=
      directionCoordinateLp (gradientLiftDirection R e)
        (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e) k := by
  apply Lp.ext
  filter_upwards [(gradientDirectionMask R hR e k).linfty_actual,
    (show (directionCoordinateLp (gradientLiftDirection R e)
      (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e) k :
        Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
          fun ξ => gradientLiftDirection R e ξ k from MemLp.coeFn_toLp _)] with ξ h h'
  exact h.trans h'.symm

def endpointColumnCompression {d q : ℕ} (A : Fin q → EndpointUnitMask d)
    (T : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) :=
  ∑ z,(A z).conjugate.multiplier.comp (T.comp (A z).multiplier)

def gradientDirectionCompression {d K : ℕ} (R : ℝ) (hR : R≠0)
    (e : Fin K → Fin d)
    (T : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) :=
  endpointColumnCompression (gradientDirectionMask R hR e) T

lemma gradientDirectionCompression_fourier {d K : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) :
    gradientDirectionCompression R hR e (domainFourierProjection hs)=
      directionFourierCompression hs (directionCoordinateLp (gradientLiftDirection R e)
        (continuous_gradientLiftDirection R e) (gradientLiftDirection_norm_sq R hR e)) := by
  simp only [gradientDirectionCompression,endpointColumnCompression,directionFourierCompression]
  simp_rw [EndpointUnitMask.multiplier_conjugate]
  simp only [EndpointUnitMask.multiplier,gradientDirectionMask_linfty,boundedMultiplier_adjoint]

lemma endpointColumnCompression_commutator {d q : ℕ} (A : Fin q → EndpointUnitMask d)
    (T : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d))
    (Z : EndpointUnitMask d) :
    (endpointColumnCompression A T).comp Z.multiplier-
      Z.multiplier.comp (endpointColumnCompression A T)=
        ∑ z,(A z).conjugate.multiplier.comp
          ((T.comp Z.multiplier-Z.multiplier.comp T).comp (A z).multiplier) := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [endpointColumnCompression,comp_apply,sub_apply,sum_apply,map_sum,map_sub,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have hZ := congrArg (fun L : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
    Lp ℂ 2 (angularFrequencyMeasure d) => L u) (Z.multiplier_commute (A z))
  have hZstar := congrArg (fun L : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
    Lp ℂ 2 (angularFrequencyMeasure d) =>
      L (T ((A z).multiplier u))) (Z.multiplier_commute (A z).conjugate)
  change Z.multiplier ((A z).multiplier u)=(A z).multiplier (Z.multiplier u) at hZ
  change Z.multiplier ((A z).conjugate.multiplier (T ((A z).multiplier u)))=
    (A z).conjugate.multiplier (Z.multiplier (T ((A z).multiplier u))) at hZstar
  rw [hZstar,← hZ]

lemma FlatSplitProgram.rowPairCommutator_column {d q N : ℕ}
    (p : FlatSplitProgram d N) (i k : FlatPartitionIndex N)
    (A : Fin q → EndpointUnitMask d)
    (T : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) :
    p.rowPairCommutator i k (endpointColumnCompression A T)=
      ∑ z,(A z).conjugate.multiplier.comp
        ((p.rowPairCommutator i k T).comp (A z).multiplier) := by
  have hc (j : FlatPartitionIndex N) :
      (endpointColumnCompression A T).comp (p.rowMultiplier k j)-
        (p.rowMultiplier k j).comp (endpointColumnCompression A T)=
          ∑ z,(A z).conjugate.multiplier.comp
            ((T.comp (p.rowMultiplier k j)-(p.rowMultiplier k j).comp T).comp
              (A z).multiplier) :=
    endpointColumnCompression_commutator A T (EndpointUnitMask.product (p.rowFactors k j))
  simp only [rowPairCommutator]
  simp_rw [hc]
  apply ContinuousLinearMap.ext
  intro u
  simp only [sum_apply,comp_apply,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun L : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
    Lp ℂ 2 (angularFrequencyMeasure d) =>
      L ((T.comp (p.rowMultiplier k j)-(p.rowMultiplier k j).comp T) ((A z).multiplier u)))
        ((EndpointUnitMask.product (p.rowFactors i j)).multiplier_commute (A z).conjugate)

/-- The finite endpoint expansion is the tensor-row kernel factor.
This checks both the row order and the conjugation of the lift coordinates. -/
lemma FlatSplitProgram.gradient_rowPair_kernel {d K N : ℕ}
    (p : FlatSplitProgram d N) (i k : FlatPartitionIndex N)
    (R : ℝ) (e : Fin K → Fin d) (ξ η : Ambient d) :
    (∑ j : FlatPartitionIndex N,∑ z : Fin (K+1),
      (p.evaluate.rotation ξ i j:ℂ)*
        ((p.evaluate.rotation η k j:ℂ)-(p.evaluate.rotation ξ k j:ℂ))*
          conj (gradientLiftDirection R e ξ z)*gradientLiftDirection R e η z)=
      ⟪p.evaluate.tensorRow R e i ξ,p.evaluate.tensorRow R e k η⟫_ℂ-
        ⟪p.evaluate.referenceTensorRow R e i ξ,
          p.evaluate.referenceTensorRow R e k η⟫_ℂ := by
  rw [p.evaluate.tensorRow_inner,p.evaluate.referenceTensorRow_inner]
  have hdot : (∑ j,(p.evaluate.rotation ξ i j:ℂ)*(p.evaluate.rotation ξ k j:ℂ))=
      (if i=k then 1 else 0 : ℂ) := by
    have hr := congrArg Complex.ofReal (p.evaluate.row_dot ξ i k)
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul,apply_ite,Complex.ofReal_one,
      Complex.ofReal_zero] using hr
  rw [← hdot]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,PiLp.inner_apply,RCLike.inner_apply',
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro z _
  ring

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
  (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)
  (δ : ℝ) (hδ : 0<δ) (ss : List (CompactFlatSplit K))

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryMixedLiftedRowPair_local_coefficients
    {N : ℕ} (p : FlatSplitProgram ((n+K)+1) N) (hp : p.UsesMixedSplits e ss δ)
    (i k : FlatPartitionIndex N) (φ ψ : EndpointUnitMask ((n+K)+1)) (hR₀ : R≠0) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ j,0 ≤ β j) ∧
      (∑ j,β j) ≤ ((K:ℝ)+1)*(p.rowDepth k:ℝ)*((p.rowDepth k:ℝ)+1)*primaryMixedTraceMass
        (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ss ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        extendedTraceNorm (φ.multiplier.comp ((p.rowPairCommutator i k
          (gradientDirectionCompression R hR₀ e
            (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
              g h a ha S hS hsum ρ σ σ' Ω hf))).comp ψ.multiplier)) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  let A := gradientDirectionMask R hR₀ e
  have hrows (z : Fin (K+1)) :=
    primaryMixedRowPair_local_coefficients (b := b) (m := m) hn hK t R M hR hscale hd hJ hL
      e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ' c hc hsmall δ hδ ss
      p hp i k (φ.mul (A z).conjugate) ((A z).mul ψ)
  choose β hβ hβsum hβtrace using hrows
  let γ : Fin ((n+K)+1) → ℝ := fun j => ∑ z,β z j
  have hγ : ∀ j,0 ≤ γ j := fun j => Finset.sum_nonneg fun z _ => hβ z j
  refine ⟨γ,hγ,?_,?_⟩
  · dsimp only [γ]
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum fun z _ => hβsum z).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]
    ring
  · intro Ω hs hf
    have heq : φ.multiplier.comp ((p.rowPairCommutator i k
        (gradientDirectionCompression R hR₀ e
          (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
            g h a ha S hS hsum ρ σ σ' Ω hf))).comp ψ.multiplier)=
        ∑ z,(φ.mul (A z).conjugate).multiplier.comp
          ((p.rowPairCommutator i k
            (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
              g h a ha S hS hsum ρ σ σ' Ω hf)).comp ((A z).mul ψ).multiplier) := by
      rw [gradientDirectionCompression,p.rowPairCommutator_column]
      apply ContinuousLinearMap.ext
      intro u
      simp only [sum_apply,comp_apply,map_sum,EndpointUnitMask.multiplier_mul]
      rfl
    rw [heq]
    apply (extendedTraceNorm_sum_le _ _).trans
    apply (Finset.sum_le_sum fun z _ => hβtrace z Ω hs hf).trans_eq
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ =>
      primaryCoordinateGradientCost_nonneg Ω (β z) (hβ z))]
    congr 1
    dsimp only [primaryCoordinateGradientCost,γ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem primaryMixedLiftedRowPair_coefficients
    {N : ℕ} (p : FlatSplitProgram ((n+K)+1) N) (hp : p.UsesMixedSplits e ss δ)
    (i k : FlatPartitionIndex N) (φ ψ : EndpointUnitMask ((n+K)+1)) (hR₀ : R≠0) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ j,0 ≤ β j) ∧
      (∑ j,β j) ≤ ((K:ℝ)+1)*(N:ℝ)*((N:ℝ)+1)*primaryMixedTraceMass
        (n := n) (K := K) (J := J) (L := L) (b := b) (m := m) t M S c hc δ hδ ss ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (_hs : MeasurableSet Ω) (hf : volume Ω<⊤),
        extendedTraceNorm (φ.multiplier.comp ((p.rowPairCommutator i k
          (gradientDirectionCompression R hR₀ e
            (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
              g h a ha S hS hsum ρ σ σ' Ω hf))).comp ψ.multiplier)) ≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  obtain ⟨β,hβ,hβsum,htrace⟩ := primaryMixedLiftedRowPair_local_coefficients (b := b) (m := m)
    hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
    c hc hsmall δ hδ ss p hp i k φ ψ hR₀
  refine ⟨β,hβ,hβsum.trans ?_,htrace⟩
  apply mul_le_mul_of_nonneg_right _ (primaryMixedTraceMass_nonneg t M S c hc δ hδ ss)
  have hdepth : (p.rowDepth k:ℝ) ≤ N := by exact_mod_cast p.rowDepth_le k
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left hdepth (by positivity)) (add_le_add hdepth le_rfl)
      (by positivity) (by positivity)

end HighDimPolya

end
end

/-! ## The complete partition block and its heat decomposition

All rows, including buffers and auxiliary columns, belong to the same
evaluated orthogonal program. The scalar weights and normalized lift are
retained at both endpoints of the double Fourier kernel.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace FlatPartitionSystem
variable {d K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (S : FlatPartitionSystem d ι)

def signedBlock (r : SignedPositionData d)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι) :=
  r.unitRowProduct (S.fourierRow b hb R hR e i) (S.fourierRow b hb R hR e j)-
    r.unitRowProduct (S.referenceFourierRow b hb R hR e i)
      (S.referenceFourierRow b hb R hR e j)

theorem signedBlock_double_kernel (r : SignedPositionData d)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι)
    (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ⟪v,S.signedBlock r b hb R hR e i j u⟫_ℂ=
      ∫ p : Ambient d × Ambient d,
        ((b p.1*S.output p.1 i*(b p.2*S.output p.2 j):ℝ):ℂ)*
          (((∑ k,S.rotation p.1 i k*S.rotation p.2 j k:ℝ):ℂ)-
            (if i=j then 1 else 0 : ℂ))*
              ⟪gradientLiftDirection R e p.1,gradientLiftDirection R e p.2⟫_ℂ*
                (conj (v p.1)*u p.2)*
                  angularFourier (fun x => (r.value x:ℂ)) (p.1-p.2)
                    ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d) := by
  rw [signedBlock,sub_apply,inner_sub_right,r.unitRowProduct_double_kernel,
    r.unitRowProduct_double_kernel,← integral_sub
      (r.unitRowKernel_integrable _ _ u v) (r.unitRowKernel_integrable _ _ u v)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only [Pi.sub_apply,SignedPositionData.unitRowKernel,fourierRow,referenceFourierRow]
    rw [S.tensorRow_inner,S.referenceTensorRow_inner]
    ring

theorem signedBlock_add (r s q : SignedPositionData d)
    (hq : ∀ x,q.value x=r.value x+s.value x)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι) :
    S.signedBlock q b hb R hR e i j=
      S.signedBlock r b hb R hR e i j+S.signedBlock s b hb R hR e i j := by
  simp only [signedBlock,r.unitRowProduct_add s q hq]
  abel

theorem signedBlock_rough {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι) :
    S.signedBlock (actualRoughPositionData hs hf) b hb R hR e i j=
      S.roughBlock hs hf b hb R hR e i j := rfl

theorem signedBlock_heat_split {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι) :
    S.signedBlock (domainPositionData hs hf) b hb R hR e i j=
      S.roughBlock hs hf b hb R hR e i j+
        S.signedBlock (smoothHeatPositionData Ω hf) b hb R hR e i j := by
  rw [← S.signedBlock_rough hs hf b hb R hR e i j]
  apply S.signedBlock_add
  intro x
  dsimp only [domainPositionData,actualRoughPositionData,smoothHeatPositionData,roughHeatPosition]
  ring

theorem signedBlock_isTraceClass (r : SignedPositionData d)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι) :
    IsTraceClass (S.signedBlock r b hb R hR e i j) := by
  apply (extendedTraceNorm_sub_le _ _).trans_lt
  exact ENNReal.add_lt_top.mpr
    ⟨r.unitRowProduct_isTraceClass _ _,r.unitRowProduct_isTraceClass _ _⟩

def outputMask (i : ι) : EndpointUnitMask d :=
  EndpointUnitMask.ofReal (fun ξ => S.output ξ i) (S.output_measurable i)
    (fun ξ => by
      rw [Real.norm_of_nonneg (S.output_bounds ξ i).1]
      exact (S.output_bounds ξ i).2)

end FlatPartitionSystem

namespace FlatSplitProgram
variable {d K N : ℕ} (p : FlatSplitProgram d N)

def rowMask (i j : FlatPartitionIndex N) : EndpointUnitMask d :=
  EndpointUnitMask.product (p.rowFactors i j)

lemma rowMask_actual (i j : FlatPartitionIndex N) (ξ : Ambient d) :
    (p.rowMask i j).weight ξ=(p.evaluate.rotation ξ i j:ℂ) :=
  p.rowFactors_actual i j ξ

lemma rowMask_adjoint (i j : FlatPartitionIndex N) :
    adjoint (p.rowMask i j).multiplier=(p.rowMask i j).multiplier := by
  apply boundedMultiplier_real_adjoint _ _ (fun ξ => p.evaluate.rotation ξ i j)
  filter_upwards [(p.rowMask i j).linfty_actual] with ξ hξ
  rw [hξ,p.rowMask_actual]

lemma rowMultiplier_orthogonal (i k : FlatPartitionIndex N) :
    (∑ j,(p.rowMultiplier i j).comp (p.rowMultiplier k j))=
      if i=k then 1 else 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  have hrows : ∀ᵐ ξ ∂angularFrequencyMeasure d,∀ j : FlatPartitionIndex N,
      p.rowMultiplier i j (p.rowMultiplier k j u) ξ=
        (p.evaluate.rotation ξ i j:ℂ)*(p.evaluate.rotation ξ k j:ℂ)*u ξ := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [p.rowMultiplier_actual i j (p.rowMultiplier k j u),
      p.rowMultiplier_actual k j u] with ξ hij hkj
    rw [hij,hkj]
    ring
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun j => (p.rowMultiplier i j).comp (p.rowMultiplier k j) u),hrows,
      Lp.coeFn_zero ℂ 2 (angularFrequencyMeasure d)] with ξ hsum hξ hzero
  simp only [sum_apply] at hsum ⊢
  rw [hsum]
  simp only [Finset.sum_apply,comp_apply,hξ,← Finset.sum_mul,
    ← Complex.ofReal_mul,← Complex.ofReal_sum,p.evaluate.row_dot]
  by_cases hik : i=k
  · simp [hik]
  · simp only [ite_eq_right hik,Complex.ofReal_zero,zero_mul]
    change (0:ℂ)=(0 : Lp ℂ 2 (angularFrequencyMeasure d)) ξ
    exact hzero.symm

lemma rowPairCommutator_expansion (i k : FlatPartitionIndex N)
    (T : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) :
    p.rowPairCommutator i k T=
      (∑ j,(p.rowMultiplier i j).comp (T.comp (p.rowMultiplier k j)))-
        if i=k then T else 0 := by
  have ho := p.rowMultiplier_orthogonal i k
  apply ContinuousLinearMap.ext
  intro u
  have hoc := congrArg (fun L : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ]
    Lp ℂ 2 (angularFrequencyMeasure d) => L (T u)) ho
  simp only [sum_apply,comp_apply] at hoc
  simp only [rowPairCommutator,sum_apply,comp_apply,sub_apply,map_sub,
    Finset.sum_sub_distrib]
  rw [hoc]
  by_cases hik : i=k <;> simp [hik]

end FlatSplitProgram
end HighDimPolya

end
end

/-! ## The tensor-row block is the existing lifted row commutator

The finite coordinates are the rotation columns times the normalized
gradient coordinates. The reference row keeps the same two output weights.
The resulting equality identifies the smooth and rough estimates with the
complete block; it assumes no kernel or trace bound.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace FlatSplitProgram
variable {d K N : ℕ} (p : FlatSplitProgram d N)
  (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
  (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)
  (f : Lp ℂ 2 (angularFrequencyMeasure d))
  (hf : (f : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] fun ξ => (b ξ:ℂ))

include hf in
lemma fourierRow_component (i j : FlatPartitionIndex N) (z : Fin (K+1)) :
    (p.evaluate.fourierRow b hb R hR e i).component
      ((Fintype.equivFin (FlatPartitionIndex N × Fin (K+1))) (j,z))=
        ((p.rowMask i j).mul (gradientDirectionMask R hR e z)).multiplier
          ((p.evaluate.outputMask i).multiplier f) := by
  apply Lp.ext
  filter_upwards [(p.evaluate.fourierRow b hb R hR e i).component_coeFn
      ((Fintype.equivFin (FlatPartitionIndex N × Fin (K+1))) (j,z)),
    ((p.rowMask i j).mul (gradientDirectionMask R hR e z)).multiplier_actual
      ((p.evaluate.outputMask i).multiplier f),
    (p.evaluate.outputMask i).multiplier_actual f,hf] with ξ hcomp hmul hout hfx
  rw [hcomp,hmul,hout,hfx]
  simp only [FlatPartitionSystem.fourierRow,FlatPartitionSystem.tensorRow,PiLp.toLp_apply,
    Equiv.symm_apply_apply,EndpointUnitMask.mul,gradientDirectionMask,p.rowMask_actual,
    FlatPartitionSystem.outputMask,EndpointUnitMask.ofReal,Complex.ofReal_mul]
  ring

include hf in
lemma referenceFourierRow_component (i j : FlatPartitionIndex N) (z : Fin (K+1)) :
    (p.evaluate.referenceFourierRow b hb R hR e i).component
      ((Fintype.equivFin (FlatPartitionIndex N × Fin (K+1))) (j,z))=
        (if j=i then gradientDirectionMask R hR e z else EndpointUnitMask.zero).multiplier
          ((p.evaluate.outputMask i).multiplier f) := by
  apply Lp.ext
  filter_upwards [(p.evaluate.referenceFourierRow b hb R hR e i).component_coeFn
      ((Fintype.equivFin (FlatPartitionIndex N × Fin (K+1))) (j,z)),
    (if j=i then gradientDirectionMask R hR e z else EndpointUnitMask.zero).multiplier_actual
      ((p.evaluate.outputMask i).multiplier f),
    (p.evaluate.outputMask i).multiplier_actual f,hf] with ξ hcomp hmul hout hfx
  rw [hcomp,hmul,hout,hfx]
  simp only [FlatPartitionSystem.referenceFourierRow,FlatPartitionSystem.referenceTensorRow,
    PiLp.toLp_apply,Equiv.symm_apply_apply,FlatPartitionSystem.outputMask,EndpointUnitMask.ofReal,
    Complex.ofReal_mul]
  by_cases hji : j=i <;> simp [hji,gradientDirectionMask,EndpointUnitMask.zero,mul_comm]

lemma tensorProduct_endpoint (r : SignedPositionData d) (i k j : FlatPartitionIndex N)
    (z : Fin (K+1)) (g h : Lp ℂ 2 (angularFrequencyMeasure d)) :
    r.fourierProduct
      (((p.rowMask i j).mul (gradientDirectionMask R hR e z)).multiplier g)
      (((p.rowMask k j).mul (gradientDirectionMask R hR e z)).multiplier h)=
        (p.rowMultiplier i j).comp
          (((gradientDirectionMask R hR e z).conjugate.multiplier.comp
            ((r.fourierProduct g h).comp (gradientDirectionMask R hR e z).multiplier)).comp
              (p.rowMultiplier k j)) := by
  rw [r.fourierProduct_endpoints,EndpointUnitMask.multiplier_mul,
    EndpointUnitMask.multiplier_mul,adjoint_comp,p.rowMask_adjoint,
    ← EndpointUnitMask.multiplier_conjugate]
  rw [(gradientDirectionMask R hR e z).conjugate.multiplier_commute (p.rowMask i j),
    (p.rowMask k j).multiplier_commute (gradientDirectionMask R hR e z)]
  apply ContinuousLinearMap.ext
  intro u
  rfl

include hf in
theorem rotatedRowProduct_expansion (r : SignedPositionData d)
    (i k : FlatPartitionIndex N) :
    r.unitRowProduct (p.evaluate.fourierRow b hb R hR e i)
      (p.evaluate.fourierRow b hb R hR e k)=
        ∑ j,(p.rowMultiplier i j).comp
          ((gradientDirectionCompression R hR e
            (r.fourierProduct ((p.evaluate.outputMask i).multiplier f)
              ((p.evaluate.outputMask k).multiplier f))).comp (p.rowMultiplier k j)) := by
  rw [SignedPositionData.unitRowProduct,SignedPositionData.rowProduct,
    ← (Fintype.equivFin (FlatPartitionIndex N × Fin (K+1))).sum_comp
      (fun v => r.fourierProduct
        ((p.evaluate.fourierRow b hb R hR e i).component v)
        ((p.evaluate.fourierRow b hb R hR e k).component v)),
    Fintype.sum_prod_type]
  simp_rw [p.fourierRow_component b hb R hR e f hf,
    p.tensorProduct_endpoint R hR e]
  apply Finset.sum_congr rfl
  intro j _
  apply ContinuousLinearMap.ext
  intro u
  simp only [gradientDirectionCompression,endpointColumnCompression,sum_apply,comp_apply,map_sum]

include hf in
theorem referenceRowProduct_expansion (r : SignedPositionData d)
    (i k : FlatPartitionIndex N) :
    r.unitRowProduct (p.evaluate.referenceFourierRow b hb R hR e i)
      (p.evaluate.referenceFourierRow b hb R hR e k)=
        if i=k then gradientDirectionCompression R hR e
          (r.fourierProduct ((p.evaluate.outputMask i).multiplier f)
            ((p.evaluate.outputMask k).multiplier f)) else 0 := by
  rw [SignedPositionData.unitRowProduct,SignedPositionData.rowProduct,
    ← (Fintype.equivFin (FlatPartitionIndex N × Fin (K+1))).sum_comp
      (fun v => r.fourierProduct
        ((p.evaluate.referenceFourierRow b hb R hR e i).component v)
        ((p.evaluate.referenceFourierRow b hb R hR e k).component v)),
    Fintype.sum_prod_type]
  simp_rw [p.referenceFourierRow_component b hb R hR e f hf]
  have hentry (j : FlatPartitionIndex N) (z : Fin (K+1)) :
      r.fourierProduct
        ((if j=i then gradientDirectionMask R hR e z else EndpointUnitMask.zero).multiplier
          ((p.evaluate.outputMask i).multiplier f))
        ((if j=k then gradientDirectionMask R hR e z else EndpointUnitMask.zero).multiplier
          ((p.evaluate.outputMask k).multiplier f))=
        if j=i ∧ j=k then
          (gradientDirectionMask R hR e z).conjugate.multiplier.comp
            ((r.fourierProduct ((p.evaluate.outputMask i).multiplier f)
              ((p.evaluate.outputMask k).multiplier f)).comp
                (gradientDirectionMask R hR e z).multiplier) else 0 := by
    rw [r.fourierProduct_endpoints]
    by_cases hji : j=i <;> by_cases hjk : j=k <;>
      simp_all [EndpointUnitMask.multiplier_zero,EndpointUnitMask.multiplier_conjugate]
  simp_rw [hentry]
  by_cases hik : i=k
  · subst k
    simp only [and_self]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rfl
  · have hbad (j : FlatPartitionIndex N) : ¬(j=i ∧ j=k) :=
      fun h => hik (h.1.symm.trans h.2)
    simp only [ite_eq_right hik,ite_eq_right (hbad _),Finset.sum_const_zero]

include hf in
theorem signedBlock_eq_rowPairCommutator (r : SignedPositionData d)
    (i k : FlatPartitionIndex N) :
    p.evaluate.signedBlock r b hb R hR e i k=
      p.rowPairCommutator i k (gradientDirectionCompression R hR e
        (r.fourierProduct ((p.evaluate.outputMask i).multiplier f)
          ((p.evaluate.outputMask k).multiplier f))) := by
  rw [FlatPartitionSystem.signedBlock,p.rotatedRowProduct_expansion b hb R hR e f hf,
    p.referenceRowProduct_expansion b hb R hR e f hf,p.rowPairCommutator_expansion]

end FlatSplitProgram
end HighDimPolya

end
end

/-! ## The global primary program uses the local lifted trace

The selected row has the exact existing primary main weight. Its
polynomial complexity uses its own labels, regardless of the number
of other coordinates, bands, buffers or auxiliary inputs.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped ENNReal Classical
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
  (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)
  (ss : List (CompactFlatSplit K))
  (suffix : List (Fin ((n+K)+1))) (count : ℕ) (hm : m<count)

include hn hJ hL hg hh hρ' hσ hσ' hsmall hm in
theorem primaryGlobalLiftedRowPair_coefficients :
    let T := primaryGlobalFlatTree
      ((List.ofFn fun i : Fin L => h i.castSucc)++h (Fin.last L)::suffix) count ρ hρ
    ∃ k : T.Leaf,
      (∀ ξ,T.fromOne.program.evaluate.output ξ (T.fromOne.leaves k)=
        primaryBandMainWeight h m ρ σ' ξ) ∧
      ∀ (i : FlatPartitionIndex T.fromOne.length) (φ ψ : EndpointUnitMask ((n+K)+1)),
      ∃ β : Fin ((n+K)+1) → ℝ,(∀ j,0 ≤ β j) ∧
        (∑ j,β j) ≤ ((K:ℝ)+1)*((2*L+2*m+4:ℕ):ℝ)*((2*L+2*m+5:ℕ):ℝ)*
          primaryMixedTraceMass (n := n) (K := K) (J := J) (L := L) (b := b) (m := m)
            t M S c hc (ρ/8) (by positivity) ss ∧
        ∀ (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hf : volume Ω<⊤),
          extendedTraceNorm (φ.multiplier.comp
            ((T.fromOne.program.rowPairCommutator i (T.fromOne.leaves k)
              (gradientDirectionCompression R (by
                intro hz
                rw [hz] at hR
                have hK' : (0:ℝ)<K := Nat.cast_pos.mpr hK
                nlinarith) e
                (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
                  g h a ha S hS hsum ρ σ σ' Ω hf))).comp ψ.multiplier)) ≤
            ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  let T := primaryGlobalFlatTree
    ((List.ofFn fun i : Fin L => h i.castSucc)++h (Fin.last L)::suffix) count ρ hρ
  obtain ⟨k,hdepth,hweight⟩ :=
    primaryGlobalFlatTree_has_primary_weight h suffix count m hm ρ σ' hρ hσ'
  refine ⟨k,hweight,?_⟩
  intro i φ ψ
  have hR₀ : R≠0 := by
    intro hz
    rw [hz] at hR
    have hK' : (0:ℝ)<K := Nat.cast_pos.mpr hK
    nlinarith
  have hT := primaryGlobalFlatTree_mixed
    ((List.ofFn fun i : Fin L => h i.castSucc)++h (Fin.last L)::suffix) count ρ hρ e ss
  have hp := T.run_usesMixedSplits e ss (ρ/8) hT .initial (by trivial) ()
  obtain ⟨β,hβ,hβsum,htrace⟩ := primaryMixedLiftedRowPair_local_coefficients (b := b) (m := m)
    hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ' hσ hσ'
    c hc hsmall (ρ/8) (by positivity) ss T.fromOne.program hp i (T.fromOne.leaves k) φ ψ hR₀
  refine ⟨β,hβ,hβsum.trans ?_,htrace⟩
  apply mul_le_mul_of_nonneg_right _ (primaryMixedTraceMass_nonneg t M S c hc (ρ/8)
    (by positivity) ss)
  have hN : (T.fromOne.program.rowDepth (T.fromOne.leaves k):ℝ) ≤ ((2*L+2*m+4:ℕ):ℝ) := by
    exact_mod_cast hdepth
  have hN' : (T.fromOne.program.rowDepth (T.fromOne.leaves k):ℝ)+1 ≤
      ((2*L+2*m+5:ℕ):ℝ) := by
    have heq : ((2*L+2*m+5:ℕ):ℝ)=((2*L+2*m+4:ℕ):ℝ)+1 := by push_cast; ring
    rw [heq]
    linarith
  have ht := mul_le_mul hN hN' (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ (K:ℝ)+1)]

end HighDimPolya

end
end

/-! ## The primary trace estimates now apply to the complete block

The source majorant is the original one, and both main rows are selected in
one common program. Structural equalities identify their weights; all trace
estimates are proved. The conclusion includes both the rough heat remainder
and the deterministic smooth-gradient cost.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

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
  (c : ℝ) (hc : 0<c) (hsmall : 2*c≤1/4)
  (ss : List (CompactFlatSplit K))

include hK hR in
lemma primaryBlock_radius_ne_zero : R≠0 := by
  intro hz
  rw [hz] at hR
  have hK' : (0:ℝ)<K := Nat.cast_pos.mpr hK
  nlinarith

include hK hR hscale hd he ha hS hsum in
lemma sourceShiftMajorantSqrtReal_memLp :
    MemLp (fun ξ : Ambient ((n+K)+1) =>
      Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ))
        2 (angularFrequencyMeasure ((n+K)+1)) := by
  have ht := (sourceShiftMajorant_sqrt_memLp_two hK t R M hR hd e he
    a ha S hS hsum hscale).norm
  simpa only [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)] using ht

def sourceActualPartitionBlock {N : ℕ} (p : FlatSplitProgram ((n+K)+1) N)
    (r : SignedPositionData ((n+K)+1)) (i k : FlatPartitionIndex N) :=
  p.evaluate.signedBlock r
    (fun ξ => Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ))
    (sourceShiftMajorantSqrtReal_memLp hK t R M hR hscale hd e he a ha S hS hsum)
    R (primaryBlock_radius_ne_zero hK R hR) e i k

lemma FlatPartitionSystem.outputMask_eq_primary {d I : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (P : FlatPartitionSystem d ι)
    (g : Fin (I+1) → Fin d) (b : ℕ) (ρ σ : ℝ) (i : ι)
    (hi : ∀ ξ,P.output ξ i=primaryBandMainWeight g b ρ σ ξ) :
    (P.outputMask i).multiplier=primaryBandMainMultiplier g b ρ σ := by
  change boundedMultiplier (angularFrequencyMeasure d) (P.outputMask i).linfty=
    boundedMultiplier (angularFrequencyMeasure d) (primaryBandMainClass g b ρ σ)
  congr 1
  apply Lp.ext
  filter_upwards [(P.outputMask i).linfty_actual,primaryBandMainClass_actual g b ρ σ]
    with ξ ho hp
  rw [ho,hp]
  change (P.output ξ i:ℂ)=(primaryBandMainWeight g b ρ σ ξ:ℂ)
  rw [hi]

theorem sourceActualSmoothBlock_eq {N : ℕ} (p : FlatSplitProgram ((n+K)+1) N)
    (i k : FlatPartitionIndex N)
    (hi : ∀ ξ,p.evaluate.output ξ i=primaryBandMainWeight g b ρ σ ξ)
    (hk : ∀ ξ,p.evaluate.output ξ k=primaryBandMainWeight h m ρ σ' ξ)
    (Ω : Set (Ambient ((n+K)+1))) (hf : volume Ω<⊤) :
    sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      p (smoothHeatPositionData Ω hf) i k=
        p.rowPairCommutator i k
          (gradientDirectionCompression R (primaryBlock_radius_ne_zero hK R hR) e
            (primaryShiftSmoothPositionProduct (b := b) (m := m) hK t R M hR hscale hd e he
              g h a ha S hS hsum ρ σ σ' Ω hf)) := by
  let f := sourceShiftMajorantSqrtL2 hK t R M hR hd e he a ha S hS hsum hscale
  rw [sourceActualPartitionBlock,p.signedBlock_eq_rowPairCommutator _ _ R
    (primaryBlock_radius_ne_zero hK R hR) e f
      (sourceShiftMajorantSqrtL2_coeFn hK t R M hR hd e he a ha S hS hsum hscale)]
  rw [(smoothHeatPositionData Ω hf).fourierProduct_endpoints
    (p.evaluate.outputMask i) (p.evaluate.outputMask k) f f,
    p.evaluate.outputMask_eq_primary g b ρ σ i hi,
    p.evaluate.outputMask_eq_primary h m ρ σ' k hk,primaryBandMainMultiplier_adjoint]
  rfl

include hn hJ hL hg hh hρ hρ' hσ hσ' hsmall in
theorem sourceActualPartitionBlock_coefficients {N : ℕ}
    (p : FlatSplitProgram ((n+K)+1) N) (hp : p.UsesMixedSplits e ss (ρ/8))
    (i k : FlatPartitionIndex N)
    (hi : ∀ ξ,p.evaluate.output ξ i=primaryBandMainWeight g b ρ σ ξ)
    (hk : ∀ ξ,p.evaluate.output ξ k=primaryBandMainWeight h m ρ σ' ξ) :
    ∃ β : Fin ((n+K)+1) → ℝ,(∀ j,0≤β j) ∧
      (∑ j,β j)≤((K:ℝ)+1)*(p.rowDepth k:ℝ)*((p.rowDepth k:ℝ)+1)*
        primaryMixedTraceMass (n := n) (K := K) (J := J) (L := L) (b := b) (m := m)
          t M S c hc (ρ/8) (by positivity) ss ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hpos : 0<volume Ω)
        (hf : volume Ω<⊤),
        extendedTraceNorm (sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
          p (domainPositionData hs hf) i k)≤
          ENNReal.ofReal ((16*realVolume Ω*heatDeficit Ω ((((n+K)+1:ℕ):ℝ)/2))*
            Real.sqrt (∫ ξ,(Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ)*
              p.evaluate.output ξ i)^2 ∂angularFrequencyMeasure ((n+K)+1))*
            Real.sqrt (∫ ξ,(Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ)*
              p.evaluate.output ξ k)^2 ∂angularFrequencyMeasure ((n+K)+1)))+
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  obtain ⟨β,hβ,hβsum,htrace⟩ := primaryMixedLiftedRowPair_local_coefficients (b := b) (m := m)
    hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ'
    hρ hρ' hσ hσ' c hc hsmall (ρ/8) (by positivity) ss p hp i k
    EndpointUnitMask.one EndpointUnitMask.one (primaryBlock_radius_ne_zero hK R hR)
  refine ⟨β,hβ,hβsum,?_⟩
  intro Ω hs hpos hf
  have hsmooth := htrace Ω hs hf
  have hunit (A : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
      Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))) :
      (1 : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
        Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))).comp
          (A.comp (1 : Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)) →L[ℂ]
            Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1))))=A := by
    ext u
    rfl
  simp only [EndpointUnitMask.multiplier_one,hunit] at hsmooth
  rw [← sourceActualSmoothBlock_eq hK t R M hR hscale hd e he g h
    a ha S hS hsum ρ σ σ' p i k hi hk Ω hf] at hsmooth
  change extendedTraceNorm (p.evaluate.signedBlock (domainPositionData hs hf) _ _ R
    (primaryBlock_radius_ne_zero hK R hR) e i k)≤_
  rw [p.evaluate.signedBlock_heat_split hs hf]
  apply (extendedTraceNorm_add_le _ _).trans
  exact add_le_add (p.evaluate.roughBlock_traceNorm_le (by omega) hs hpos hf _ _ R
    (primaryBlock_radius_ne_zero hK R hR) e i k) hsmooth

include hn hJ hL hg hh hρ' hσ hσ' hsmall in
theorem primaryGlobalActualBlock_coefficients
    (coords suffixg suffixh : List (Fin ((n+K)+1))) (count : ℕ)
    (hb : b<count) (hm : m<count)
    (hcoordsG : coords=(List.ofFn fun i : Fin J => g i.castSucc)++g (Fin.last J)::suffixg)
    (hcoordsH : coords=(List.ofFn fun i : Fin L => h i.castSucc)++h (Fin.last L)::suffixh) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    ∃ (i k : FlatPartitionIndex T.fromOne.length) (β : Fin ((n+K)+1) → ℝ),
      (∀ ξ,T.fromOne.program.evaluate.output ξ i=primaryBandMainWeight g b ρ σ ξ) ∧
      (∀ ξ,T.fromOne.program.evaluate.output ξ k=primaryBandMainWeight h m ρ σ' ξ) ∧
      (∀ j,0≤β j) ∧
      (∑ j,β j)≤((K:ℝ)+1)*((2*L+2*m+4:ℕ):ℝ)*((2*L+2*m+5:ℕ):ℝ)*
        primaryMixedTraceMass (n := n) (K := K) (J := J) (L := L) (b := b) (m := m)
          t M S c hc (ρ/8) (by positivity) ss ∧
      ∀ (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hpos : 0<volume Ω)
        (hf : volume Ω<⊤),
        extendedTraceNorm (sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
          T.fromOne.program (domainPositionData hs hf) i k)≤
          ENNReal.ofReal ((16*realVolume Ω*heatDeficit Ω ((((n+K)+1:ℕ):ℝ)/2))*
            Real.sqrt (∫ ξ,(Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ)*
              primaryBandMainWeight g b ρ σ ξ)^2 ∂angularFrequencyMeasure ((n+K)+1))*
            Real.sqrt (∫ ξ,(Real.sqrt (sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ)*
              primaryBandMainWeight h m ρ σ' ξ)^2 ∂angularFrequencyMeasure ((n+K)+1)))+
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  let T := primaryGlobalFlatTree coords count ρ hρ
  have hgrows := primaryGlobalFlatTree_has_primary_weight g suffixg count b hb ρ σ hρ hσ
  have hhrows := primaryGlobalFlatTree_has_primary_weight h suffixh count m hm ρ σ' hρ hσ'
  rw [← hcoordsG] at hgrows
  rw [← hcoordsH] at hhrows
  obtain ⟨i,hdepthi,hweighti⟩ := hgrows
  obtain ⟨k,hdepthk,hweightk⟩ := hhrows
  have hp := T.run_usesMixedSplits e ss (ρ/8)
    (primaryGlobalFlatTree_mixed coords count ρ hρ e ss) .initial (by trivial) ()
  obtain ⟨β,hβ,hβsum,htrace⟩ := sourceActualPartitionBlock_coefficients (b := b) (m := m)
    hn hK t R M hR hscale hd hJ hL e he g hg h hh a ha S hS hsum ρ σ σ' hρ hρ'
      hσ hσ' c hc hsmall ss T.fromOne.program hp (T.fromOne.leaves i) (T.fromOne.leaves k)
      hweighti hweightk
  refine ⟨T.fromOne.leaves i,T.fromOne.leaves k,β,hweighti,hweightk,hβ,
    hβsum.trans ?_,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (primaryMixedTraceMass_nonneg t M S c hc (ρ/8)
      (by positivity) ss)
    have hN : (T.fromOne.program.rowDepth (T.fromOne.leaves k):ℝ)≤((2*L+2*m+4:ℕ):ℝ) := by
      exact_mod_cast hdepthk
    have hN' : (T.fromOne.program.rowDepth (T.fromOne.leaves k):ℝ)+1≤((2*L+2*m+5:ℕ):ℝ) := by
      have heq : ((2*L+2*m+5:ℕ):ℝ)=((2*L+2*m+4:ℕ):ℝ)+1 := by push_cast; ring
      rw [heq]
      linarith
    have ht := mul_le_mul hN hN' (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ)≤(K:ℝ)+1)]
  · intro Ω hs hpos hf
    simpa only [T,hweighti,hweightk] using htrace Ω hs hpos hf

end HighDimPolya

end
end

/-! ## The rough block uses the buffer mass gain

The operator is the signed tensor-row block already used in the heat
split. The other row is arbitrary in that same global program.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem FlatPartitionSystem.sourceOutputMass_le {d K : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (P : FlatPartitionSystem d ι)
    (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+2)≤d)
    (e : Fin K → Fin d) (he : Function.Injective e)
    (a : Fin d → ℝ) (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (i : ι) :
    (∫ ξ,(P.output ξ i)^2*sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure d)≤radialWeylDensity d*shiftMajorantMassConstant t M S := by
  have hΓ := angular_sourceShiftMajorant_mass hK t R M hR hscale hd e he a ha S hS hsum
  have hpoint (ξ : Ambient d) :
      (P.output ξ i)^2*sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ≤
        sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ := by
    apply mul_le_of_le_one_left (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _)
    exact (pow_le_pow_left₀ (P.output_bounds ξ i).1 (P.output_bounds ξ i).2 2).trans_eq (by norm_num)
  have hFi : Integrable (fun ξ => (P.output ξ i)^2*
      sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ) (angularFrequencyMeasure d) := hΓ.1.mono'
    (((P.output_measurable i).pow_const 2).mul
      (continuous_sourceShiftMajorant ((d:ℝ)/2) t R e M a ha).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => by
      change ‖(P.output ξ i)^2*sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ‖≤_
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
        (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _))]
      exact hpoint ξ)
  exact (integral_mono hFi hΓ.1 hpoint).trans hΓ.2

lemma sourceOutput_sqrt_mass {d K : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (P : FlatPartitionSystem d ι)
    (t R : ℝ) (M : ℕ) (e : Fin K → Fin d) (a : Fin d → ℝ) (ha : ∀ k,0≤a k)
    (i : ι) :
    (∫ ξ,(Real.sqrt (sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ)*P.output ξ i)^2
      ∂angularFrequencyMeasure d)=
    (∫ ξ,(P.output ξ i)^2*sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure d) := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    dsimp only
    rw [mul_pow,Real.sq_sqrt (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _)]
    ring

theorem primaryGlobalBuffer_roughBlock_traceNorm {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (i k : FlatPartitionIndex (primaryGlobalFlatTree coords count ρ hρ).fromOne.length)
    (p : PrimaryGlobalLabel)
    (hi : primaryGlobalOutputLabel coords count ρ hρ i=some p) (hp : p.2.2=false)
    (hretain : 4*(p.1.1+3)≤(n+K)+1)
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hpos : 0<volume Ω)
    (hf : volume Ω<⊤) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    extendedTraceNorm (sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      T.fromOne.program (actualRoughPositionData hs hf) i k)≤
      ENNReal.ofReal ((16*realVolume Ω*heatDeficit Ω ((((n+K)+1:ℕ):ℝ)/2))*
        Real.sqrt (3*ρ*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
          Real.exp (-(p.1.1:ℝ)/4-(p.2.1:ℝ)^2/8))*
        Real.sqrt (radialWeylDensity ((n+K)+1)*shiftMajorantMassConstant t M S)) := by
  let T := primaryGlobalFlatTree coords count ρ hρ
  have hbuffer := primaryGlobalOutputLabel_buffer_mass hn hK t R M hR hscale hd e he a ha S
    hS hsum coords hnd count ρ hρ hρ' i p hi hp hretain
  have hother := T.fromOne.program.evaluate.sourceOutputMass_le hK t R M hR hscale
    (by nlinarith only [hd]) e he a ha S hS hsum k
  have hrough := T.fromOne.program.evaluate.roughBlock_traceNorm_le (by omega) hs hpos hf
    _ (sourceShiftMajorantSqrtReal_memLp hK t R M hR hscale hd e he a ha S hS hsum)
    R (primaryBlock_radius_ne_zero hK R hR) e i k
  change extendedTraceNorm (T.fromOne.program.evaluate.roughBlock hs hf _ _
    R (primaryBlock_radius_ne_zero hK R hR) e i k)≤_
  apply hrough.trans
  apply ENNReal.ofReal_le_ofReal
  rw [sourceOutput_sqrt_mass _ t R M e a ha i,sourceOutput_sqrt_mass _ t R M e a ha k]
  have hα : 0≤16*realVolume Ω*heatDeficit Ω ((((n+K)+1:ℕ):ℝ)/2) := by
    have hh := (heatDeficit_bounds (show 0<(n+K)+1 by omega) hs hpos hf
      (show (0:ℝ)<(((n+K)+1:ℕ):ℝ)/2 by positivity)).1.le
    exact mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) hh
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbuffer) hα)
    (Real.sqrt_le_sqrt hother) (Real.sqrt_nonneg _)
      (mul_nonneg hα (Real.sqrt_nonneg _))

end HighDimPolya

end
end
