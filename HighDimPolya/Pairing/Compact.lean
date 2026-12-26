/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pencil.Orthogonal
import Mathlib.Tactic

/-! # Passing paired counts to compact operators -/

/-! ## Paired Compact Count Comparison -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace Set Filter
open scoped Classical InnerProductSpace lp Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]

def pairedCompactCountAbove (inclusive : Bool) (operator : work →L[ℂ] work) (level : ℝ) : ℕ :=
  Nat.card {idx : CompactEigenIndex operator // finiteAboveAccept inclusive level idx.1.re}

theorem pairedCompactCountAbove_inclusive (operator : work →L[ℂ] work) (level : ℝ) :
    pairedCompactCountAbove true operator level = compactInclusiveCount operator level := rfl

theorem pairedCompactCountAbove_strict (operator : work →L[ℂ] work) (level : ℝ) :
    pairedCompactCountAbove false operator level = compactStrictCount operator level := rfl

theorem pairedCompactCountAbove_indices_finite (inclusive : Bool) (operator : work →L[ℂ] work)
    (hc : IsCompactOperator operator) (hself : IsSelfAdjoint operator) {level : ℝ} (hl : 0<level) :
    {idx : CompactEigenIndex operator | finiteAboveAccept inclusive level idx.1.re}.Finite := by
  cases inclusive
  · exact compactStrictCount_finite operator hc hself hl
  · exact compactEigenbasis_threshold_finite operator hc hself hl

omit [CompleteSpace work] in
private theorem hilbertBasis_nonzero_coeff {ι : Type*} (basis : HilbertBasis ι ℂ work) (point : work) (hne : point≠0) :
    ∃ idx,⟪basis idx,point⟫_ℂ≠0 := by
  by_contra hx
  push Not at hx
  apply hne
  apply basis.repr.injective
  ext idx
  simp only [basis.repr_apply_apply,map_zero,FunLike.coe_zero,Pi.zero_apply,hx idx]

theorem exists_pairedCompactCountAbove_trial (inclusive : Bool) (operator : work →L[ℂ] work)
    (hc : IsCompactOperator operator) (hself : IsSelfAdjoint operator) {level : ℝ} (hl : 0<level) :
    ∃ trial : Submodule ℂ work, ∃ (_ : FiniteDimensional ℂ trial),
      Module.finrank ℂ trial = pairedCompactCountAbove inclusive operator level ∧
        ∀ point∈trial,point≠0 → finiteAboveAccept inclusive (level*‖point‖^2) (⟪operator point,point⟫_ℂ).re := by
  let indices := {idx : CompactEigenIndex operator // finiteAboveAccept inclusive level idx.1.re}
  let : Fintype indices := (pairedCompactCountAbove_indices_finite inclusive operator hc hself hl).fintype
  let basis := compactEigenbasis operator hc hself
  let family := fun idx : indices => basis idx.val
  have horth : Orthonormal ℂ family := basis.orthonormal.comp Subtype.val Subtype.val_injective
  let trial := Submodule.span ℂ (Set.range family)
  let : FiniteDimensional ℂ trial := FiniteDimensional.span_of_finite ℂ (Set.finite_range family)
  refine ⟨trial,inferInstance,?_,?_⟩
  · rw [pairedCompactCountAbove,Nat.card_eq_fintype_card]
    exact finrank_span_eq_card horth.linearIndependent
  intro point hp hne
  have hout (idx : CompactEigenIndex operator) (hi : ¬finiteAboveAccept inclusive level idx.1.re) :
      ⟪basis idx,point⟫_ℂ=0 := by
    have hsub : trial ≤ LinearMap.ker (innerSL ℂ (basis idx)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨high,rfl⟩
      change ⟪basis idx,basis high.val⟫_ℂ=0
      have hne' : idx≠high.val := fun he => hi (he ▸ high.property)
      exact ((orthonormal_iff_ite.mp basis.orthonormal) idx high.val).trans (ite_eq_right hne')
    exact hsub hp
  have hsum : HasSum (fun idx : CompactEigenIndex operator =>
      (idx.1.re-level)*‖⟪basis idx,point⟫_ℂ‖^2) ((⟪operator point,point⟫_ℂ).re-level*‖point‖^2) := by
    simpa only [sub_mul] using (compactEigenbasis_quadratic_hasSum operator hc hself point).sub
      ((hasSum_norm_sq_inner basis point).mul_left level)
  have hn (idx : CompactEigenIndex operator) : 0≤(idx.1.re-level)*‖⟪basis idx,point⟫_ℂ‖^2 := by
    by_cases hi : finiteAboveAccept inclusive level idx.1.re
    · have hh : level ≤ idx.1.re := by
        cases inclusive
        · exact le_of_lt hi
        · exact hi
      exact mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg _)
    · rw [hout idx hi,norm_zero,zero_pow (by norm_num : 2≠0),mul_zero]
  cases inclusive
  · obtain ⟨idx,hi⟩ := hilbertBasis_nonzero_coeff basis point hne
    have hh : level < idx.1.re := by
      by_contra hn
      exact hi (hout idx hn)
    have hpos := hsum.summable.tsum_pos hn idx
      (mul_pos (sub_pos.mpr hh) (pow_pos (norm_pos_iff.mpr hi) 2))
    rw [hsum.tsum_eq] at hpos
    exact sub_pos.mp hpos
  · have hpos : 0 ≤ ∑' idx : CompactEigenIndex operator,(idx.1.re-level)*‖⟪basis idx,point⟫_ℂ‖^2 :=
      tsum_nonneg hn
    rw [hsum.tsum_eq] at hpos
    exact sub_nonneg.mp hpos

theorem finrank_le_pairedCompactCountAbove (inclusive : Bool) (operator : work →L[ℂ] work)
    (hc : IsCompactOperator operator) (hself : IsSelfAdjoint operator) {level : ℝ} (hl : 0<level)
    (trial : Submodule ℂ work) [FiniteDimensional ℂ trial]
    (htrial : ∀ point∈trial,point≠0 → finiteAboveAccept inclusive (level*‖point‖^2) (⟪operator point,point⟫_ℂ).re) :
    Module.finrank ℂ trial ≤ pairedCompactCountAbove inclusive operator level := by
  let indices := {idx : CompactEigenIndex operator // finiteAboveAccept inclusive level idx.1.re}
  let : Fintype indices := (pairedCompactCountAbove_indices_finite inclusive operator hc hself hl).fintype
  let basis := compactEigenbasis operator hc hself
  let coeff : trial →ₗ[ℂ] (indices → ℂ) :=
    { toFun := fun point idx => ⟪basis idx.val,(point:work)⟫_ℂ
      map_add' := by intro left right; ext idx; exact inner_add_right _ _ _
      map_smul' := by intro scalar point; ext idx; exact inner_smul_right _ _ _ }
  have hi : Function.Injective coeff := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro point hp
    change point=0
    change coeff point=0 at hp
    have hz (idx : CompactEigenIndex operator) (hh : finiteAboveAccept inclusive level idx.1.re) :
        ⟪basis idx,(point:work)⟫_ℂ=0 := congrFun hp ⟨idx,hh⟩
    apply Subtype.val_injective
    by_contra hne
    have ht := htrial point point.property hne
    cases inclusive
    · have hsum : HasSum (fun idx : CompactEigenIndex operator =>
          (level-idx.1.re)*‖⟪basis idx,(point:work)⟫_ℂ‖^2)
          (level*‖(point:work)‖^2-(⟪operator (point:work),(point:work)⟫_ℂ).re) := by
        simpa only [sub_mul] using ((hasSum_norm_sq_inner basis (point:work)).mul_left level).sub
          (compactEigenbasis_quadratic_hasSum operator hc hself (point:work))
      have hn (idx : CompactEigenIndex operator) : 0≤(level-idx.1.re)*‖⟪basis idx,(point:work)⟫_ℂ‖^2 := by
        by_cases hgt : level < idx.1.re
        · rw [hz idx hgt,norm_zero,zero_pow (by norm_num : 2≠0),mul_zero]
        · exact mul_nonneg (sub_nonneg.mpr (le_of_not_gt hgt)) (sq_nonneg _)
      have hnonneg : 0 ≤ ∑' idx : CompactEigenIndex operator,(level-idx.1.re)*‖⟪basis idx,(point:work)⟫_ℂ‖^2 :=
        tsum_nonneg hn
      rw [hsum.tsum_eq] at hnonneg
      exact (not_lt_of_ge (sub_nonneg.mp hnonneg)) ht
    · exact (not_lt_of_ge ht) (compactEigenbasis_quadratic_lt_of_high_coeff_zero operator hc hself level
        (point:work) hne (fun idx hh => hz idx hh))
  have hd := coeff.finrank_le_finrank_of_injective hi
  simpa only [Module.finrank_fintype_fun_eq_card,pairedCompactCountAbove,Nat.card_eq_fintype_card] using hd

theorem pairedCompactCountAbove_le_of_norm_sub_le (inclusive : Bool)
    (left right : work →L[ℂ] work) (hcl : IsCompactOperator left) (hcr : IsCompactOperator right)
    (hsl : IsSelfAdjoint left) (hsr : IsSelfAdjoint right) {upper lower error : ℝ}
    (hu : 0<upper) (hl : 0<lower) (he : ‖left-right‖≤error) (hshift : lower+error≤upper) :
    pairedCompactCountAbove inclusive left upper ≤ pairedCompactCountAbove inclusive right lower := by
  obtain ⟨trial,hfinite,hcard,htrial⟩ := exists_pairedCompactCountAbove_trial inclusive left hcl hsl hu
  let := hfinite
  rw [← hcard]
  apply finrank_le_pairedCompactCountAbove inclusive right hcr hsr hl trial
  intro point hp hne
  have hleft := htrial point hp hne
  have hq : (⟪(left-right) point,point⟫_ℂ).re ≤ error*‖point‖^2 := by
    calc
      _ ≤ ‖⟪(left-right) point,point⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖(left-right) point‖*‖point‖ := norm_inner_le_norm _ _
      _ ≤ (‖left-right‖*‖point‖)*‖point‖ := mul_le_mul_of_nonneg_right ((left-right).le_opNorm point) (norm_nonneg _)
      _ = ‖left-right‖*‖point‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he (sq_nonneg _)
  simp only [sub_apply,inner_sub_left,Complex.sub_re] at hq
  have hn := mul_le_mul_of_nonneg_right hshift (sq_nonneg ‖point‖)
  rw [add_mul] at hn
  cases inclusive <;> simp only [finiteAboveAccept,Bool.false_eq_true,ite_false,ite_true] at hleft ⊢ <;>
    linarith only [hleft,hq,hn]

theorem exists_pairedCompactCountAbove_gap (inclusive : Bool)
    (operator : work →L[ℂ] work) (hc : IsCompactOperator operator) (hself : IsSelfAdjoint operator)
    {level : ℝ} (hl : 0<level)
    (hno : ∀ idx : CompactEigenIndex operator,idx.1.re ≠ level) :
    ∃ radius > 0, radius < level ∧
      pairedCompactCountAbove inclusive operator (level-radius) = pairedCompactCountAbove inclusive operator level ∧
      pairedCompactCountAbove inclusive operator (level+radius) = pairedCompactCountAbove inclusive operator level := by
  let high := (compactEigenbasis_threshold_finite operator hc hself (half_pos hl)).toFinset
  let factors := insert (level/2) (high.image (fun idx => |idx.1.re-level|/2))
  have hnonempty : factors.Nonempty := ⟨level/2,Finset.mem_insert_self _ _⟩
  let radius := factors.min' hnonempty
  have hr : 0 < radius := by
    change 0 < factors.min' hnonempty
    have hm := Finset.min'_mem factors hnonempty
    rcases Finset.mem_insert.mp hm with he | hm
    · rw [he]
      exact half_pos hl
    · obtain ⟨idx,_,he⟩ := Finset.mem_image.mp hm
      rw [← he]
      exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (hno idx)))
  have hsmall : radius ≤ level/2 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hside (idx : CompactEigenIndex operator) : idx.1.re < level-radius ∨ level+radius < idx.1.re := by
    by_cases hi : level/2 ≤ idx.1.re
    · have hmem : idx∈high :=
        (Set.Finite.mem_toFinset (compactEigenbasis_threshold_finite operator hc hself (half_pos hl))).mpr hi
      have hdist : radius ≤ |idx.1.re-level|/2 := Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨idx,hmem,rfl⟩))
      rcases lt_or_gt_of_ne (hno idx) with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt)] at hdist
        exact Or.inl (by linarith only [hlt,hdist])
      · rw [abs_of_pos (sub_pos.mpr hgt)] at hdist
        exact Or.inr (by linarith only [hgt,hdist])
    · exact Or.inl (by linarith only [lt_of_not_ge hi,hsmall])
  have haccept (idx : CompactEigenIndex operator) :
      (finiteAboveAccept inclusive (level-radius) idx.1.re ↔ finiteAboveAccept inclusive level idx.1.re) ∧
      (finiteAboveAccept inclusive (level+radius) idx.1.re ↔ finiteAboveAccept inclusive level idx.1.re) := by
    rcases hside idx with hlo | hhi
    · have hmid : idx.1.re < level := by linarith only [hlo,hr]
      have hh : idx.1.re < level+radius := by linarith only [hlo,hr]
      cases inclusive <;> simp [finiteAboveAccept,not_le_of_gt hlo,not_lt_of_gt hlo,
        not_le_of_gt hmid,not_lt_of_gt hmid,not_le_of_gt hh,not_lt_of_gt hh]
    · have hmid : level < idx.1.re := by linarith only [hhi,hr]
      have hh : level-radius < idx.1.re := by linarith only [hhi,hr]
      cases inclusive <;> simp [finiteAboveAccept,hhi,hmid,hh,hhi.le,hmid.le,hh.le]
  refine ⟨radius,hr,by linarith only [hsmall,hl],?_⟩
  constructor
  · have hEq : {idx : CompactEigenIndex operator | finiteAboveAccept inclusive (level-radius) idx.1.re} =
        {idx : CompactEigenIndex operator | finiteAboveAccept inclusive level idx.1.re} :=
      Set.ext fun idx => (haccept idx).1
    exact congrArg (fun indices : Set (CompactEigenIndex operator) => Nat.card indices) hEq
  · have hEq : {idx : CompactEigenIndex operator | finiteAboveAccept inclusive (level+radius) idx.1.re} =
        {idx : CompactEigenIndex operator | finiteAboveAccept inclusive level idx.1.re} :=
      Set.ext fun idx => (haccept idx).2
    exact congrArg (fun indices : Set (CompactEigenIndex operator) => Nat.card indices) hEq

theorem eventually_pairedCompactCountAbove_eq_of_tendsto {α : Type*} {filter : Filter α}
    (inclusive : Bool) (operators : α → work →L[ℂ] work) (limit : work →L[ℂ] work)
    (ht : Tendsto operators filter (𝓝 limit)) (hcl : IsCompactOperator limit) (hsl : IsSelfAdjoint limit)
    (hoperators : ∀ᶠ index in filter, IsCompactOperator (operators index) ∧ IsSelfAdjoint (operators index))
    {level : ℝ} (hl : 0<level) (hno : ∀ idx : CompactEigenIndex limit,idx.1.re ≠ level) :
    ∀ᶠ index in filter,pairedCompactCountAbove inclusive (operators index) level =
      pairedCompactCountAbove inclusive limit level := by
  obtain ⟨radius,hr,hlt,hlo,hhi⟩ := exists_pairedCompactCountAbove_gap inclusive limit hcl hsl hl hno
  have hnorm : ∀ᶠ index in filter,‖operators index-limit‖ < radius :=
    (tendsto_order.1 (tendsto_iff_norm_sub_tendsto_zero.mp ht)).2 radius hr
  filter_upwards [hnorm,hoperators] with index hn hop
  have hleft := pairedCompactCountAbove_le_of_norm_sub_le inclusive (operators index) limit hop.1 hcl
    hop.2 hsl hl (show 0 < level-radius by linarith only [hlt]) hn.le
    (show level-radius+radius≤level by linarith)
  have hright := pairedCompactCountAbove_le_of_norm_sub_le inclusive limit (operators index) hcl hop.1
    hsl hop.2 (show 0<level+radius from add_pos hl hr) hl
    (show ‖limit-operators index‖≤radius by rw [norm_sub_rev]; exact hn.le) le_rfl
  exact le_antisymm (hleft.trans_eq hlo) (hhi.symm.trans_le hright)

end HighDimPolya

end
end

/-! ## Paired Compact Threshold Limits -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Set Filter MeasureTheory
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work]
    [CompleteSpace work]

theorem exists_pairedCompactCountAbove_oneSided (operator : work →L[ℂ] work)
    (hc : IsCompactOperator operator) (hs : IsSelfAdjoint operator) {level : ℝ} (hl : 0<level) :
    ∃ radius > 0, radius < level ∧
      (∀ lower ∈ Icc (level-radius) level,
        pairedCompactCountAbove true operator lower = pairedCompactCountAbove true operator level) ∧
      (∀ upper ∈ Icc level (level+radius),
        pairedCompactCountAbove false operator upper = pairedCompactCountAbove false operator level) := by
  let high := (compactEigenbasis_threshold_finite operator hc hs (half_pos hl)).toFinset
  let near := high.filter fun idx : CompactEigenIndex operator => idx.1.re ≠ level
  let distances := insert (level/2) (near.image fun idx => |idx.1.re-level|/2)
  have hnonempty : distances.Nonempty := Finset.insert_nonempty _ _
  let radius := distances.min' hnonempty
  have hr : 0<radius := by
    have hm : radius ∈ distances := Finset.min'_mem distances hnonempty
    rcases Finset.mem_insert.mp hm with he | hm
    · rw [he]
      exact half_pos hl
    · obtain ⟨idx,hidx,he⟩ := Finset.mem_image.mp hm
      rw [← he]
      exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hidx).2))
  have hsmall : radius ≤ level/2 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hside (idx : CompactEigenIndex operator) (hne : idx.1.re ≠ level) :
      idx.1.re < level-radius ∨ level+radius < idx.1.re := by
    by_cases hhigh : level/2 ≤ idx.1.re
    · have hm : idx ∈ high :=
        (Set.Finite.mem_toFinset (compactEigenbasis_threshold_finite operator hc hs (half_pos hl))).mpr hhigh
      have hd : radius ≤ |idx.1.re-level|/2 := Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨idx,Finset.mem_filter.mpr ⟨hm,hne⟩,rfl⟩))
      rcases lt_or_gt_of_ne hne with hlo | hhi
      · rw [abs_of_neg (sub_neg.mpr hlo)] at hd
        exact Or.inl (by linarith only [hlo,hd])
      · rw [abs_of_pos (sub_pos.mpr hhi)] at hd
        exact Or.inr (by linarith only [hhi,hd])
    · exact Or.inl (by linarith only [lt_of_not_ge hhigh,hsmall])
  refine ⟨radius,hr,by linarith only [hsmall,hl],?_,?_⟩
  · intro lower hlow
    unfold pairedCompactCountAbove
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro idx
    change (lower ≤ idx.1.re ↔ level ≤ idx.1.re)
    by_cases he : idx.1.re = level
    · rw [he]
      exact iff_of_true hlow.2 le_rfl
    rcases hside idx he with hlo | hhi
    · exact iff_of_false (not_le_of_gt (hlo.trans_le hlow.1)) (by linarith only [hlo,hr])
    · exact iff_of_true (by linarith only [hhi,hr,hlow.2]) (by linarith only [hhi,hr])
  · intro upper hupp
    unfold pairedCompactCountAbove
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro idx
    change (upper < idx.1.re ↔ level < idx.1.re)
    by_cases he : idx.1.re = level
    · rw [he]
      exact iff_of_false (not_lt_of_ge hupp.1) (lt_irrefl level)
    rcases hside idx he with hlo | hhi
    · exact iff_of_false (by linarith only [hlo,hr,hupp.1]) (by linarith only [hlo,hr])
    · exact iff_of_true (hupp.2.trans_lt hhi) (by linarith only [hhi,hr])

theorem measurable_pairedCompactCountAbove_of_continuous {parameter : Type*}
    [TopologicalSpace parameter] [MeasurableSpace parameter] [OpensMeasurableSpace parameter]
    (inclusive : Bool) (operator : parameter → work →L[ℂ] work) (level : parameter → ℝ)
    (hop : Continuous operator) (hl : Continuous level)
    (hc : ∀ point, IsCompactOperator (operator point)) (hs : ∀ point, IsSelfAdjoint (operator point))
    (hpos : ∀ point, 0<level point) :
    Measurable (fun point => pairedCompactCountAbove inclusive (operator point) (level point)) := by
  have hnorm (point : parameter) {radius : ℝ} (hr : 0 < radius) :
      ∀ᶠ next in 𝓝 point, ‖operator next-operator point‖ < radius/2 := by
    apply ((hop.sub continuous_const).norm.continuousAt (x := point)).eventually_lt continuousAt_const
    change ‖operator point-operator point‖ < radius/2
    simpa only [sub_self,norm_zero] using half_pos hr
  cases inclusive
  · apply measurable_of_Ioi
    intro bound
    apply IsOpen.measurableSet
    rw [isOpen_iff_mem_nhds]
    intro point hp
    obtain ⟨radius,hr,_,_,hup⟩ :=
      exists_pairedCompactCountAbove_oneSided (operator point) (hc point) (hs point) (hpos point)
    have hlevel : ∀ᶠ next in 𝓝 point, level next < level point+radius/2 :=
      hl.continuousAt.eventually_lt continuousAt_const (lt_add_of_pos_right _ (half_pos hr))
    filter_upwards [hnorm point hr,hlevel] with next hn hm
    have hcomp := pairedCompactCountAbove_le_of_norm_sub_le false (operator point) (operator next)
      (hc point) (hc next) (hs point) (hs next) (add_pos (hpos point) hr) (hpos next)
      (show ‖operator point-operator next‖ ≤ radius/2 by rw [norm_sub_rev]; exact hn.le)
      (show level next+radius/2 ≤ level point+radius by linarith only [hm])
    rw [hup (level point+radius) ⟨le_add_of_nonneg_right hr.le,le_rfl⟩] at hcomp
    exact (show bound < _ from hp).trans_le hcomp
  · apply measurable_of_Iio
    intro bound
    apply IsOpen.measurableSet
    rw [isOpen_iff_mem_nhds]
    intro point hp
    obtain ⟨radius,hr,hsmall,hdown,_⟩ :=
      exists_pairedCompactCountAbove_oneSided (operator point) (hc point) (hs point) (hpos point)
    have hlevel : ∀ᶠ next in 𝓝 point, level point-radius/2 < level next :=
      continuousAt_const.eventually_lt hl.continuousAt (sub_lt_self _ (half_pos hr))
    filter_upwards [hnorm point hr,hlevel] with next hn hm
    have hcomp := pairedCompactCountAbove_le_of_norm_sub_le true (operator next) (operator point)
      (hc next) (hc point) (hs next) (hs point) (hpos next) (sub_pos.mpr hsmall)
      hn.le (show level point-radius+radius/2 ≤ level next by linarith only [hm])
    rw [hdown (level point-radius) ⟨le_rfl,sub_le_self _ hr.le⟩] at hcomp
    exact hcomp.trans_lt (show _ < bound from hp)

end HighDimPolya

end
end

/-! ## Paired Compact Isometry Count -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000

section Isometry
variable {piece work : Type*}
  [NormedAddCommGroup piece] [InnerProductSpace ℂ piece] [CompleteSpace piece]
  [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]

theorem pairedCompactCountAbove_isometry_extension_eq
    (inclusive : Bool) (operator : piece →L[ℂ] piece) (hc : IsCompactOperator operator)
    (hself : IsSelfAdjoint operator) (lift : piece →ₗᵢ[ℂ] work) {level : ℝ} (hl : 0<level) :
    pairedCompactCountAbove inclusive
        (lift.toContinuousLinearMap.comp (operator.comp (adjoint lift.toContinuousLinearMap))) level =
      pairedCompactCountAbove inclusive operator level := by
  let forward := lift.toContinuousLinearMap
  let back := adjoint forward
  let extended := forward.comp (operator.comp back)
  have hcExtended : IsCompactOperator extended := (hc.comp_clm back).clm_comp forward
  have hselfExtended : IsSelfAdjoint extended := hself.conj_adjoint forward
  have hgram : back.comp forward=1 := (forward.norm_map_iff_adjoint_comp_self).mp lift.norm_map
  have hround (point : piece) : back (forward point)=point :=
    congrArg (fun map : piece →L[ℂ] piece => map point) hgram
  have hquad (point : work) : (⟪extended point,point⟫_ℂ).re = (⟪operator (back point),back point⟫_ℂ).re := by
    change (⟪forward (operator (back point)),point⟫_ℂ).re = _
    rw [← adjoint_inner_right forward]
  have hnormBack : ‖back‖ ≤ 1 := by
    change ‖adjoint forward‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    apply opNorm_le_bound _ zero_le_one
    intro point
    change ‖lift point‖ ≤ 1*‖point‖
    rw [lift.norm_map,one_mul]
  apply le_antisymm
  · obtain ⟨trial,hfinite,hcard,htrial⟩ := exists_pairedCompactCountAbove_trial inclusive extended hcExtended hselfExtended hl
    let := hfinite
    let projected := back.toLinearMap.comp trial.subtype
    have hinj : Function.Injective projected := by
      apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro point hp
      change point=0
      change back (point:work)=0 at hp
      apply Subtype.val_injective
      by_contra hne
      have ht := htrial (point:work) point.property hne
      rw [hquad,hp,map_zero,inner_zero_left,Complex.zero_re] at ht
      have hpos : 0 < level*‖(point:work)‖^2 := mul_pos hl (pow_pos (norm_pos_iff.mpr hne) 2)
      cases inclusive
      · exact (not_lt_of_ge hpos.le) ht
      · exact (not_le_of_gt hpos) ht
    let image := LinearMap.range projected
    let equivalence := LinearEquiv.ofInjective projected hinj
    let : FiniteDimensional ℂ image := FiniteDimensional.of_injective equivalence.symm.toLinearMap equivalence.symm.injective
    calc
      _ = Module.finrank ℂ trial := hcard.symm
      _ = Module.finrank ℂ image := equivalence.finrank_eq
      _ ≤ _ := by
        apply finrank_le_pairedCompactCountAbove inclusive operator hc hself hl image
        intro point hpoint hne
        obtain ⟨source,rfl⟩ := hpoint
        have hn : (source:work)≠0 := fun he => hne (by change back (source:work)=0; rw [he,map_zero])
        have ht := htrial (source:work) source.property hn
        rw [hquad] at ht
        have hbound := mul_le_mul_of_nonneg_right hnormBack (norm_nonneg (source:work))
        rw [one_mul] at hbound
        have hcontract : ‖back (source:work)‖ ≤ ‖(source:work)‖ :=
          (back.le_opNorm _).trans hbound
        have hle := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcontract 2) hl.le
        cases inclusive
        · exact hle.trans_lt ht
        · exact hle.trans ht
  · obtain ⟨trial,hfinite,hcard,htrial⟩ := exists_pairedCompactCountAbove_trial inclusive operator hc hself hl
    let := hfinite
    let embedded := forward.toLinearMap.comp trial.subtype
    have hinj : Function.Injective embedded := lift.injective.comp Subtype.val_injective
    let image := LinearMap.range embedded
    let equivalence := LinearEquiv.ofInjective embedded hinj
    let : FiniteDimensional ℂ image := FiniteDimensional.of_injective equivalence.symm.toLinearMap equivalence.symm.injective
    calc
      _ = Module.finrank ℂ trial := hcard.symm
      _ = Module.finrank ℂ image := equivalence.finrank_eq
      _ ≤ _ := by
        apply finrank_le_pairedCompactCountAbove inclusive extended hcExtended hselfExtended hl image
        intro point hpoint hne
        obtain ⟨source,rfl⟩ := hpoint
        have hn : (source:piece)≠0 := fun he => hne (by change forward (source:piece)=0; rw [he,map_zero])
        change finiteAboveAccept inclusive (level*‖lift (source:piece)‖^2)
          (⟪extended (forward (source:piece)),forward (source:piece)⟫_ℂ).re
        rw [lift.norm_map,hquad,hround]
        exact htrial (source:piece) source.property hn

end Isometry

theorem pairedCompactCountAbove_eq_finiteEigenCountAbove
    {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
    [FiniteDimensional ℂ work] (inclusive : Bool) (operator : work →L[ℂ] work)
    (hself : IsSelfAdjoint operator) {level : ℝ} (hl : 0<level) :
    pairedCompactCountAbove inclusive operator level = finiteEigenCountAbove inclusive operator hself level := by
  let : LocallyCompactSpace work := LocallyCompactSpace.of_finiteDimensional_of_complete ℂ work
  have hc : IsCompactOperator operator := isCompactOperator_of_locallyCompactSpace_dom operator
  let pencil := (level:ℂ) • (1:work →L[ℂ] work)-operator
  let hpencil := (pairedRealScalarIdentity_isSelfAdjoint (H := work) level).sub hself
  have hquad (point : work) : finiteQuadraticReal pencil point =
      level*‖point‖^2-(⟪operator point,point⟫_ℂ).re := by
    have hs := (isSelfAdjoint_iff_isSymmetric.mp hself).apply_clm point point
    change (⟪point,(level:ℂ) • point-operator point⟫_ℂ).re = _
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,← hs,Complex.sub_re]
    change ((level:ℂ)*((‖point‖:ℝ):ℂ)^2).re - (⟪operator point,point⟫_ℂ).re = _
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  have hiff (point : work) :
      finiteAboveAccept inclusive (level*‖point‖^2) (⟪operator point,point⟫_ℂ).re ↔
        negativeInertiaAccept inclusive (finiteQuadraticReal pencil point) := by
    rw [hquad]
    cases inclusive <;> simp [negativeInertiaAccept,finiteAboveAccept,sub_neg]
  rw [← finiteNegativeInertia_scalar_sub_eq_countAbove inclusive operator hself level]
  apply le_antisymm
  · obtain ⟨trial,hfinite,hcard,htrial⟩ := exists_pairedCompactCountAbove_trial inclusive operator hc hself hl
    rw [← hcard]
    exact (finiteNegativeInertia_characterization inclusive pencil hpencil).1 trial
      (fun point hp hn => (hiff point).1 (htrial point hp hn))
  · obtain ⟨trial,htrial,hcard⟩ := (finiteNegativeInertia_characterization inclusive pencil hpencil).2
    rw [← hcard]
    exact finrank_le_pairedCompactCountAbove inclusive operator hc hself hl trial
      (fun point hp hn => (hiff point).2 (htrial point hp hn))

end HighDimPolya

end
end

/-! ## Paired Weighted Section Realization -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace Filter
open scoped InnerProductSpace Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

theorem exists_pairedWeightedSection_isometry {piece work : Type*}
    [NormedAddCommGroup piece] [InnerProductSpace ℂ piece] [CompleteSpace piece]
    [FiniteDimensional ℂ piece]
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
    (inclusion : piece →ₗᵢ[ℂ] work) (weight reference : work →L[ℂ] work)
    (hweight : weight.IsPositive) (hinj : Function.Injective weight) :
    let compressedWeight := isometricCompression inclusion weight
    let compressedReference := isometricCompression inclusion reference
    let project := inclusion.toContinuousLinearMap.comp (adjoint inclusion.toContinuousLinearMap)
    ∃ lift : piece →ₗᵢ[ℂ] work,
      lift.toContinuousLinearMap.comp
          ((pairedWeightedOperator compressedWeight compressedReference).comp (adjoint lift.toContinuousLinearMap)) =
        pairedWeightedOperator weight (project.comp (reference.comp project)) := by
  intro compressedWeight compressedReference project
  let embed := inclusion.toContinuousLinearMap
  let retract := adjoint embed
  let root := CFC.sqrt weight
  let localRoot := CFC.sqrt compressedWeight
  let inverse := Ring.inverse localRoot
  have hcompression : compressedWeight.IsPositive ∧ Function.Injective compressedWeight :=
    isometricCompression_positive_injective inclusion weight hweight hinj
  have hunit : IsUnit compressedWeight := ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
    ((LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr hcompression.2))
  have hroot : IsUnit localRoot :=
    (CFC.isUnit_sqrt_iff compressedWeight (nonneg_iff_isPositive.mpr hcompression.1)).2 hunit
  have hsq : root*root=weight := CFC.sqrt_mul_sqrt_self weight (nonneg_iff_isPositive.mpr hweight)
  have hsqLocal : localRoot*localRoot=compressedWeight :=
    CFC.sqrt_mul_sqrt_self compressedWeight (nonneg_iff_isPositive.mpr hcompression.1)
  have hself : IsSelfAdjoint root := (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg weight)).isSelfAdjoint
  have hselfLocal : IsSelfAdjoint localRoot :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg compressedWeight)).isSelfAdjoint
  have hinvSelf : IsSelfAdjoint inverse := hselfLocal.ringInverse
  have hinv : inverse*(compressedWeight*inverse)=1 := by
    rw [← hsqLocal]
    calc
      _ = (inverse*localRoot)*(localRoot*inverse) := by noncomm_ring
      _ = _ := by
        change (Ring.inverse localRoot*localRoot)*(localRoot*Ring.inverse localRoot)=1
        rw [Ring.inverse_mul_cancel _ hroot,Ring.mul_inverse_cancel _ hroot,one_mul]
  let forward := root.comp (embed.comp inverse)
  have hadj : adjoint forward = inverse.comp (retract.comp root) := by
    dsimp only [forward,retract]
    rw [adjoint_comp,adjoint_comp,isSelfAdjoint_iff'.mp hself,isSelfAdjoint_iff'.mp hinvSelf,comp_assoc]
  have hgram : (adjoint forward).comp forward = 1 := by
    apply ContinuousLinearMap.ext
    intro point
    rw [hadj]
    change inverse (retract (root (root (embed (inverse point))))) = point
    have ha : root (root (embed (inverse point))) = weight (embed (inverse point)) :=
      congrArg (fun op : work →L[ℂ] work => op (embed (inverse point))) hsq
    rw [ha]
    exact congrArg (fun op : piece →L[ℂ] piece => op point) hinv
  let lift : piece →ₗᵢ[ℂ] work := ⟨forward.toLinearMap,(forward.norm_map_iff_adjoint_comp_self).2 hgram⟩
  have hleft : forward.comp localRoot = root.comp embed := by
    apply ContinuousLinearMap.ext
    intro point
    change root (embed (inverse (localRoot point))) = root (embed point)
    have he : inverse (localRoot point) = point :=
      congrArg (fun op : piece →L[ℂ] piece => op point) (Ring.inverse_mul_cancel localRoot hroot)
    rw [he]
  have hright : localRoot.comp (adjoint forward) = retract.comp root := by
    have he := congrArg (fun op : piece →L[ℂ] work => adjoint op) hleft
    simpa only [adjoint_comp,isSelfAdjoint_iff'.mp hselfLocal,isSelfAdjoint_iff'.mp hself,retract] using he
  refine ⟨lift,?_⟩
  apply ContinuousLinearMap.ext
  intro point
  change forward (localRoot (retract (reference (embed (localRoot ((adjoint forward) point)))))) =
    root (embed (retract (reference (embed (retract (root point))))))
  have he := congrArg (fun op : work →L[ℂ] piece => op point) hright
  change localRoot ((adjoint forward) point) = retract (root point) at he
  rw [he]
  exact congrArg (fun op : piece →L[ℂ] work => op (retract (reference (embed (retract (root point)))))) hleft

theorem exists_pairedBasisWeightedSection_isometry {work ι : Type*}
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
    (basis : HilbertBasis ι ℂ work) (indices : Finset ι)
    (weight reference : work →L[ℂ] work) (hweight : weight.IsPositive) (hinj : Function.Injective weight) :
    let inclusion := pairedBasisInclusion basis indices
    let compressedWeight := isometricCompression inclusion weight
    let compressedReference := isometricCompression inclusion reference
    let project := pairedBasisProjection basis indices
    ∃ lift : pairedBasisSpan basis indices →ₗᵢ[ℂ] work,
      lift.toContinuousLinearMap.comp
          ((pairedWeightedOperator compressedWeight compressedReference).comp (adjoint lift.toContinuousLinearMap)) =
        pairedWeightedOperator weight (project.comp (reference.comp project)) := by
  intro inclusion compressedWeight compressedReference project
  have he : project=inclusion.toContinuousLinearMap.comp (adjoint inclusion.toContinuousLinearMap) :=
    pairedBasisProjection_eq_inclusion_comp_adjoint basis indices
  rw [he]
  exact exists_pairedWeightedSection_isometry inclusion weight reference hweight hinj

theorem tendsto_pairedBasisWeighted_double_of_trace {work ι α : Type*}
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
    (basis : HilbertBasis ι ℂ work) (weight reference : work →L[ℂ] work)
    (htrace : extendedTraceNorm reference < ⊤)
    {filter : Filter α} (sections : α → Finset ι) (hsections : Tendsto sections filter atTop) :
    Tendsto (fun index =>
      let project := pairedBasisProjection basis (sections index)
      pairedWeightedOperator weight (project.comp (reference.comp project))) filter
      (𝓝 (pairedWeightedOperator weight reference)) := by
  have hpost : Continuous (fun value : work →L[ℂ] work => pairedWeightedOperator weight value) := by
    unfold pairedWeightedOperator
    exact (continuous_const.mul continuous_id).mul continuous_const
  exact (hpost.tendsto reference).comp
    (tendsto_pairedBasisProjection_double_of_trace reference basis basis htrace sections sections hsections hsections)

end HighDimPolya

end
end

/-! ## Paired Basis Weighted Count Limit -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {work ι : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work]
    [CompleteSpace work]

def pairedBasisWeightedSection (basis : HilbertBasis ι ℂ work) (indices : Finset ι)
    (weight reference : work →L[ℂ] work) : pairedBasisSpan basis indices →L[ℂ] pairedBasisSpan basis indices :=
  let inclusion := pairedBasisInclusion basis indices
  pairedWeightedOperator (isometricCompression inclusion weight) (isometricCompression inclusion reference)

theorem pairedBasisWeightedSection_isSelfAdjoint (basis : HilbertBasis ι ℂ work) (indices : Finset ι)
    (weight reference : work →L[ℂ] work) (hweight : weight.IsPositive) (hinj : Function.Injective weight)
    (hreference : IsSelfAdjoint reference) : IsSelfAdjoint (pairedBasisWeightedSection basis indices weight reference) := by
  let inclusion := pairedBasisInclusion basis indices
  have hcompressed := (isometricCompression_positive_injective inclusion weight hweight hinj).1
  have href := hreference.conj_adjoint (adjoint inclusion.toContinuousLinearMap)
  rw [adjoint_adjoint] at href
  exact pairedWeightedOperator_isSelfAdjoint _ _ hcompressed href

theorem pairedBasisWeightedCount_realization (inclusive : Bool) (basis : HilbertBasis ι ℂ work)
    (indices : Finset ι) (weight reference : work →L[ℂ] work) (hweight : weight.IsPositive)
    (hinj : Function.Injective weight) (hreference : IsSelfAdjoint reference) {level : ℝ} (hl : 0<level) :
    let project := pairedBasisProjection basis indices
    let realized := pairedWeightedOperator weight (project.comp (reference.comp project))
    let sectionOp := pairedBasisWeightedSection basis indices weight reference
    let hsection := pairedBasisWeightedSection_isSelfAdjoint basis indices weight reference hweight hinj hreference
    IsCompactOperator realized ∧ IsSelfAdjoint realized ∧
      pairedCompactCountAbove inclusive realized level = finiteEigenCountAbove inclusive sectionOp hsection level := by
  intro project realized sectionOp hsection
  obtain ⟨lift, heq⟩ := exists_pairedBasisWeightedSection_isometry basis indices weight reference hweight hinj
  change lift.toContinuousLinearMap.comp (sectionOp.comp (adjoint lift.toContinuousLinearMap)) = realized at heq
  let : LocallyCompactSpace (pairedBasisSpan basis indices) :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℂ _
  have hcompact : IsCompactOperator sectionOp := isCompactOperator_of_locallyCompactSpace_dom sectionOp
  refine ⟨?_, ?_, ?_⟩
  · rw [← heq]
    exact (hcompact.comp_clm _).clm_comp _
  · rw [← heq]
    exact hsection.conj_adjoint lift.toContinuousLinearMap
  · rw [← heq, pairedCompactCountAbove_isometry_extension_eq inclusive sectionOp hcompact hsection lift hl]
    exact pairedCompactCountAbove_eq_finiteEigenCountAbove inclusive sectionOp hsection hl

theorem eventually_pairedBasisWeightedCount_eq {index : Type*} {filter : Filter index}
    (inclusive : Bool) (basis : HilbertBasis ι ℂ work)
    (sections : index → Finset ι) (hsections : Tendsto sections filter atTop)
    (weight reference : work →L[ℂ] work) (hweight : weight.IsPositive) (hinj : Function.Injective weight)
    (hreference : IsSelfAdjoint reference) (htrace : extendedTraceNorm reference < ⊤)
    {level : ℝ} (hl : 0<level)
    (hno : ∀ idx : CompactEigenIndex (pairedWeightedOperator weight reference), idx.1.re ≠ level) :
    ∀ᶠ idx in filter,
      finiteEigenCountAbove inclusive (pairedBasisWeightedSection basis (sections idx) weight reference)
        (pairedBasisWeightedSection_isSelfAdjoint basis (sections idx) weight reference hweight hinj hreference) level =
      pairedCompactCountAbove inclusive (pairedWeightedOperator weight reference) level := by
  let limit := pairedWeightedOperator weight reference
  let realized := fun idx =>
    let project := pairedBasisProjection basis (sections idx)
    pairedWeightedOperator weight (project.comp (reference.comp project))
  have hcompactRef := isCompactOperator_of_extendedTraceNorm_finite reference basis htrace
  have hcompact : IsCompactOperator limit :=
    ((hcompactRef.comp_clm (CFC.sqrt weight)).clm_comp (CFC.sqrt weight))
  have hroot : IsSelfAdjoint (CFC.sqrt weight) :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg weight)).isSelfAdjoint
  have hself : IsSelfAdjoint limit := by
    have hh := hreference.conj_adjoint (CFC.sqrt weight)
    rw [isSelfAdjoint_iff'.mp hroot] at hh
    exact hh
  have hreal (idx : index) := pairedBasisWeightedCount_realization inclusive basis (sections idx)
    weight reference hweight hinj hreference hl
  have hreal' : ∀ᶠ idx in filter, IsCompactOperator (realized idx) ∧ IsSelfAdjoint (realized idx) :=
    Eventually.of_forall fun idx => ⟨(hreal idx).1, (hreal idx).2.1⟩
  have hlim := eventually_pairedCompactCountAbove_eq_of_tendsto inclusive realized limit
    (tendsto_pairedBasisWeighted_double_of_trace basis weight reference htrace sections hsections)
    hcompact hself hreal' hl hno
  filter_upwards [hlim] with idx hcount
  exact (hreal idx).2.2.symm.trans hcount

end HighDimPolya

end
end

/-! ## Paired Compact Aligned Limits -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6100000

variable {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]

def pairedAlignedLevel (inclusive : Bool) (level error : ℝ) : ℝ :=
  if inclusive then level-error else level+error

theorem eventually_pairedCompactCountAbove_aligned_eq {index : Type*} {filter : Filter index}
    (inclusive : Bool) (operators : index → work →L[ℂ] work) (limit : work →L[ℂ] work)
    (hc : IsCompactOperator limit) (hs : IsSelfAdjoint limit)
    (hop : ∀ᶠ idx in filter, IsCompactOperator (operators idx) ∧ IsSelfAdjoint (operators idx))
    (error : index → ℝ) (ht : Tendsto error filter (𝓝 0))
    (herror : ∀ᶠ idx in filter, ‖operators idx-limit‖≤error idx) {level : ℝ} (hl : 0<level) :
    ∀ᶠ idx in filter,
      0<pairedAlignedLevel inclusive level (error idx) ∧
      pairedCompactCountAbove inclusive (operators idx) (pairedAlignedLevel inclusive level (error idx)) =
        pairedCompactCountAbove inclusive limit level := by
  obtain ⟨radius,hr,hrl,hdown,hup⟩ := exists_pairedCompactCountAbove_oneSided limit hc hs hl
  have hnear := (tendsto_order.1 ht).2 (radius/2) (half_pos hr)
  filter_upwards [hop,herror,hnear] with idx hop hbound hsmall
  have hnon := (norm_nonneg _).trans hbound
  have hrev : ‖limit-operators idx‖≤error idx := by rw [norm_sub_rev]; exact hbound
  cases inclusive
  · change 0<level+error idx ∧ pairedCompactCountAbove false (operators idx) (level+error idx) = _
    have hl' : 0<level+error idx := add_pos_of_pos_of_nonneg hl hnon
    have hup' := hup (level+error idx+error idx) ⟨by linarith only [hnon],by linarith only [hsmall]⟩
    have hleft := pairedCompactCountAbove_le_of_norm_sub_le false (operators idx) limit
      hop.1 hc hop.2 hs hl' hl hbound le_rfl
    have hright := pairedCompactCountAbove_le_of_norm_sub_le false limit (operators idx)
      hc hop.1 hs hop.2 (add_pos_of_pos_of_nonneg hl' hnon) hl' hrev le_rfl
    exact ⟨hl', le_antisymm hleft (hup'.symm.trans_le hright)⟩
  · change 0<level-error idx ∧ pairedCompactCountAbove true (operators idx) (level-error idx) = _
    have hl' : 0<level-error idx := by linarith only [hsmall,hrl,hl]
    have hl'' : 0<level-error idx-error idx := by linarith only [hsmall,hrl]
    have hdown' := hdown (level-error idx-error idx) ⟨by linarith only [hsmall],by linarith only [hnon]⟩
    have hleft := pairedCompactCountAbove_le_of_norm_sub_le true (operators idx) limit
      hop.1 hc hop.2 hs hl' hl'' hbound (by linarith only)
    have hright := pairedCompactCountAbove_le_of_norm_sub_le true limit (operators idx)
      hc hop.1 hs hop.2 hl hl' hrev (by linarith only)
    exact ⟨hl', le_antisymm (hleft.trans_eq hdown') hright⟩

theorem norm_pairedWeightedOperator_sub_le (weight left right : work →L[ℂ] work)
    (hweight : weight.IsPositive) :
    ‖pairedWeightedOperator weight left-pairedWeightedOperator weight right‖ ≤ ‖weight‖*‖left-right‖ := by
  let root := CFC.sqrt weight
  have hs : ‖root‖^2 = ‖weight‖ := by
    dsimp only [root]
    rw [CFC.norm_sqrt weight (nonneg_iff_isPositive.mpr hweight),Real.sq_sqrt (norm_nonneg _)]
  calc
    _ = ‖root*(left-right)*root‖ := by rw [mul_sub,sub_mul]; rfl
    _ ≤ ‖root*(left-right)‖*‖root‖ := norm_mul_le _ _
    _ ≤ (‖root‖*‖left-right‖)*‖root‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖weight‖*‖left-right‖ := by rw [← hs]; ring

theorem eventually_pairedBasisWeightedCount_aligned_eq {ι index : Type*} {filter : Filter index}
    (inclusive : Bool) (basis : HilbertBasis ι ℂ work) (sections : index → Finset ι)
    (weight reference : work →L[ℂ] work) (hweight : weight.IsPositive) (hinj : Function.Injective weight)
    (hreference : IsSelfAdjoint reference) (htrace : extendedTraceNorm reference < ⊤)
    (bound : ℝ) (hweightBound : ‖weight‖≤bound) (error : index → ℝ) (ht : Tendsto error filter (𝓝 0))
    (herror : ∀ᶠ idx in filter,
      let project := pairedBasisProjection basis (sections idx)
      bound*‖project.comp (reference.comp project)-reference‖ ≤ error idx)
    {level : ℝ} (hl : 0<level) :
    ∀ᶠ idx in filter,
      let sectionOp := pairedBasisWeightedSection basis (sections idx) weight reference
      let hsection := pairedBasisWeightedSection_isSelfAdjoint basis (sections idx) weight reference
        hweight hinj hreference
      finiteEigenCountAbove inclusive sectionOp hsection (pairedAlignedLevel inclusive level (error idx)) =
        pairedCompactCountAbove inclusive (pairedWeightedOperator weight reference) level := by
  let compressed := fun idx =>
    let project := pairedBasisProjection basis (sections idx)
    project.comp (reference.comp project)
  let realized := fun idx => pairedWeightedOperator weight (compressed idx)
  let limit := pairedWeightedOperator weight reference
  let root := CFC.sqrt weight
  have hcompactRef := isCompactOperator_of_extendedTraceNorm_finite reference basis htrace
  have hc : IsCompactOperator limit := (hcompactRef.comp_clm root).clm_comp root
  have hroot : IsSelfAdjoint root := (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg weight)).isSelfAdjoint
  have hs : IsSelfAdjoint limit := by
    have hh := hreference.conj_adjoint root
    rw [isSelfAdjoint_iff'.mp hroot] at hh
    exact hh
  have hop : ∀ᶠ idx in filter, IsCompactOperator (realized idx) ∧ IsSelfAdjoint (realized idx) :=
    Eventually.of_forall fun idx =>
      let hreal := pairedBasisWeightedCount_realization inclusive basis (sections idx) weight reference
        hweight hinj hreference hl
      ⟨hreal.1,hreal.2.1⟩
  have hbound : ∀ᶠ idx in filter, ‖realized idx-limit‖≤error idx := by
    filter_upwards [herror] with idx herr
    exact (norm_pairedWeightedOperator_sub_le weight (compressed idx) reference hweight).trans
      ((mul_le_mul_of_nonneg_right hweightBound (norm_nonneg _)).trans herr)
  filter_upwards [eventually_pairedCompactCountAbove_aligned_eq inclusive realized limit hc hs
    hop error ht hbound hl] with idx heq
  have hreal := pairedBasisWeightedCount_realization inclusive basis (sections idx) weight reference
    hweight hinj hreference heq.1
  exact hreal.2.2.symm.trans heq.2

end HighDimPolya

end
end

/-! ## Paired Compact Aligned Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Filter MeasureTheory
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000

private theorem integrable_integral_le_of_ae_stabilizes {parameter : Type*} [MeasurableSpace parameter]
    (μ : Measure parameter) (tests : ℕ → parameter → ℝ) (target : parameter → ℝ) {bound : ℝ}
    (hb : 0≤bound) (hn : ∀ point,0≤target point) (htn : ∀ idx point,0≤tests idx point)
    (hi : ∀ idx,Integrable (tests idx) μ) (hcost : ∀ idx,(∫ point,tests idx point ∂μ)≤bound)
    (heq : ∀ᵐ point ∂μ,∀ᶠ idx in atTop,tests idx point=target point) :
    Integrable target μ ∧ (∫ point,target point ∂μ)≤bound := by
  let lifted := fun idx point => ENNReal.ofReal (tests idx point)
  let result := fun point => ENNReal.ofReal (target point)
  have hm (idx : ℕ) : AEMeasurable (lifted idx) μ := (hi idx).aemeasurable.ennreal_ofReal
  have ht : ∀ᵐ point ∂μ, Tendsto (fun idx => lifted idx point) atTop (𝓝 (result point)) := by
    filter_upwards [heq] with point hpoint
    apply tendsto_const_nhds.congr'
    filter_upwards [hpoint] with idx he
    exact (congrArg ENNReal.ofReal he).symm
  have hmr : AEMeasurable result μ := aemeasurable_of_tendsto_metrizable_ae atTop hm ht
  have hbound (idx : ℕ) : (∫⁻ point,lifted idx point ∂μ) ≤ ENNReal.ofReal bound := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi idx) (Eventually.of_forall (htn idx))]
    exact ENNReal.ofReal_le_ofReal (hcost idx)
  have hfin : (∫⁻ point,result point ∂μ) ≤ ENNReal.ofReal bound := by
    calc
      _ = ∫⁻ point,liminf (fun idx => lifted idx point) atTop ∂μ :=
        lintegral_congr_ae (ht.mono fun _ hp => hp.liminf_eq.symm)
      _ ≤ liminf (fun idx => ∫⁻ point,lifted idx point ∂μ) atTop :=
        lintegral_liminf_le' hm
      _ ≤ _ := by
        rw [← liminf_const (f := atTop (α := ℕ)) (ENNReal.ofReal bound)]
        exact liminf_le_liminf (Eventually.of_forall hbound)
  have htop := hfin.trans_lt ENNReal.ofReal_lt_top
  have hreal (point : parameter) : (result point).toReal=target point := ENNReal.toReal_ofReal (hn point)
  refine ⟨(integrable_toReal_of_lintegral_ne_top hmr htop.ne).congr (Eventually.of_forall hreal),?_⟩
  calc
    _ = ∫ point,(result point).toReal ∂μ := integral_congr_ae (Eventually.of_forall fun point => (hreal point).symm)
    _ = (∫⁻ point,result point ∂μ).toReal :=
      integral_toReal hmr (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    _ ≤ _ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin).trans_eq (ENNReal.toReal_ofReal hb)

theorem integrable_abs_pairedCompactCountAbove_le_of_aligned_sections
    {parameter work : Type*} [MeasurableSpace parameter] [NormedAddCommGroup work]
    [InnerProductSpace ℂ work] [CompleteSpace work]
    (μ : Measure parameter) (inclusive : Bool)
    (left right : parameter → work →L[ℂ] work) (leftSections rightSections : ℕ → parameter → work →L[ℂ] work)
    {level bound : ℝ} (hl : 0<level) (hb : 0≤bound)
    (error : ℕ → ℝ) (ht : Tendsto error atTop (𝓝 0))
    (hlimit : ∀ᵐ point ∂μ, (IsCompactOperator (left point) ∧ IsSelfAdjoint (left point)) ∧
      IsCompactOperator (right point) ∧ IsSelfAdjoint (right point))
    (hsections : ∀ᵐ point ∂μ, ∀ᶠ idx in atTop,
      (IsCompactOperator (leftSections idx point) ∧ IsSelfAdjoint (leftSections idx point)) ∧
      IsCompactOperator (rightSections idx point) ∧ IsSelfAdjoint (rightSections idx point))
    (herror : ∀ᵐ point ∂μ, ∀ᶠ idx in atTop,
      ‖leftSections idx point-left point‖≤error idx ∧ ‖rightSections idx point-right point‖≤error idx) :
    let loss := fun point => |(pairedCompactCountAbove inclusive (left point) level:ℝ) -
      pairedCompactCountAbove inclusive (right point) level|
    let tests := fun idx point =>
      let threshold := pairedAlignedLevel inclusive level (error idx)
      |(pairedCompactCountAbove inclusive (leftSections idx point) threshold:ℝ) -
        pairedCompactCountAbove inclusive (rightSections idx point) threshold|
    (∀ idx,Integrable (tests idx) μ) → (∀ idx,(∫ point,tests idx point ∂μ)≤bound) →
      Integrable loss μ ∧ (∫ point,loss point ∂μ)≤bound := by
  intro loss tests hi hcost
  apply integrable_integral_le_of_ae_stabilizes μ tests loss hb
    (fun _ => abs_nonneg _) (fun _ _ => abs_nonneg _) hi hcost
  filter_upwards [hlimit,hsections,herror] with point hlim hcomp herr
  have hleft := eventually_pairedCompactCountAbove_aligned_eq inclusive
    (fun idx => leftSections idx point) (left point) hlim.1.1 hlim.1.2
    (hcomp.mono fun _ hp => hp.1) error ht (herr.mono fun _ hp => hp.1) hl
  have hright := eventually_pairedCompactCountAbove_aligned_eq inclusive
    (fun idx => rightSections idx point) (right point) hlim.2.1 hlim.2.2
    (hcomp.mono fun _ hp => hp.2) error ht (herr.mono fun _ hp => hp.2) hl
  filter_upwards [hleft,hright] with idx hleft hright
  dsimp only [tests,loss]
  rw [hleft.2,hright.2]

end HighDimPolya

end
end
